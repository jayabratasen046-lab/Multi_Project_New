const express = require('express');
const sqlite3 = require('sqlite3').verbose();
const path = require('path');
const http = require('http');
const { Server } = require('socket.io');
const nodemailer = require('nodemailer');
const ejs = require('ejs');
const crypto = require('crypto');
const fs = require('fs');
const multer = require('multer');
const { AsyncLocalStorage } = require('node:async_hooks');
const {
  closePrescriptionOcr,
  extractPrescriptionText,
  PrescriptionOcrError
} = require('./prescription-ocr');

const app = express();
// Express 4 does not catch rejected promises from async handlers, so one failed
// query would crash the whole process. Route them to the error handler instead.
for (const method of ['get', 'post', 'put', 'patch', 'delete', 'all', 'use']) {
  const original = app[method].bind(app);
  app[method] = (...args) => {
    if (method === 'get' && args.length === 1) return original(...args);
    return original(...args.map((handler) => (
      typeof handler === 'function' && handler.length < 4
        ? function asyncSafeHandler(req, res, next) {
          try {
            const outcome = handler.call(this, req, res, next);
            if (outcome && typeof outcome.catch === 'function') outcome.catch(next);
          } catch (error) {
            next(error);
          }
        }
        : handler
    )));
  };
}
const httpServer = http.createServer(app);
const io = new Server(httpServer, { cors: { origin: '*' } });
const PORT = process.env.PORT || 3000;
// Vercel functions can only write to /tmp; data is volatile and is never production patient data.
const DEMO_SERVERLESS = process.env.VERCEL === '1' || process.env.DEMO_SERVERLESS === '1';
const DATA_DIR = DEMO_SERVERLESS ? path.join(require('os').tmpdir(), 'msh-vercel-demo') : path.join(__dirname, '.data');
fs.mkdirSync(DATA_DIR, { recursive: true });
const DB_PATH = process.env.BIO_LAB_DB_PATH || path.join(DATA_DIR, 'demo.sqlite');
let biobankCheckInterval = null;
const ADMIN_SESSION_COOKIE = 'bio_lab_admin_session';
const ADMIN_SESSION_TTL_MS = 8 * 60 * 60 * 1000;
const NEAR_EXPIRY_DAYS = 45;
// Stateless signed sessions survive routing between Vercel function instances.
// Changing SESSION_SECRET invalidates every session. For sample-data demos only.
const sessionSigningKey = process.env.SESSION_SECRET || crypto.randomBytes(32).toString('hex');

app.set('view engine', 'ejs');
app.set('views', path.join(__dirname, 'views'));
app.use(express.static(path.join(__dirname, 'public')));
app.use(express.urlencoded({ extended: true }));
app.use(express.json());
app.locals.isVolatileDemo = DEMO_SERVERLESS;

const ipdReportDir = path.join(DATA_DIR, 'private-uploads', 'ipd-reports');
const opdPrescriptionDir = path.join(DATA_DIR, 'private-uploads', 'opd-prescriptions');
fs.mkdirSync(ipdReportDir, { recursive: true });
fs.mkdirSync(opdPrescriptionDir, { recursive: true });
const ipdReportUpload = multer({
  storage: multer.diskStorage({
    destination: (_req, _file, cb) => cb(null, ipdReportDir),
    filename: (_req, file, cb) => {
      const ext = path.extname(file.originalname || '.pdf').toLowerCase() || '.pdf';
      cb(null, `${Date.now()}-${Math.round(Math.random() * 1e9)}${ext}`);
    }
  }),
  limits: { fileSize: 15 * 1024 * 1024 },
  fileFilter: (_req, file, cb) => {
    const ok = file.mimetype === 'application/pdf' || /\.pdf$/i.test(file.originalname || '');
    cb(ok ? null : new Error('Only PDF files are allowed'), ok);
  }
});
const prescriptionScanExtensions = {
  'application/pdf': '.pdf',
  'image/jpeg': '.jpg',
  'image/png': '.png',
  'image/webp': '.webp'
};
const prescriptionScanUpload = multer({
  storage: multer.diskStorage({
    destination: (_req, _file, cb) => cb(null, opdPrescriptionDir),
    filename: (_req, file, cb) => {
      const extension = prescriptionScanExtensions[file.mimetype];
      cb(null, `${Date.now()}-${crypto.randomBytes(16).toString('hex')}${extension}`);
    }
  }),
  limits: { fileSize: 15 * 1024 * 1024 },
  fileFilter: (_req, file, cb) => {
    const accepted = Object.hasOwn(prescriptionScanExtensions, file.mimetype);
    cb(accepted ? null : new Error('Upload a PDF, JPEG, PNG, or WebP scan'), accepted);
  }
});

const removePrescriptionScan = async (storedFilename) => {
  if (!storedFilename) return true;
  const filePath = path.join(opdPrescriptionDir, path.basename(storedFilename));
  try {
    await fs.promises.unlink(filePath);
    return true;
  } catch (error) {
    if (error.code === 'ENOENT') return true;
    console.error('Failed to remove OPD prescription scan:', error);
    return false;
  }
};

const hasValidPrescriptionSignature = (file) => {
  const descriptor = fs.openSync(file.path, 'r');
  const header = Buffer.alloc(12);
  try {
    fs.readSync(descriptor, header, 0, header.length, 0);
  } finally {
    fs.closeSync(descriptor);
  }

  if (file.mimetype === 'application/pdf') return header.subarray(0, 5).toString() === '%PDF-';
  if (file.mimetype === 'image/jpeg') return header[0] === 0xff && header[1] === 0xd8;
  if (file.mimetype === 'image/png') return header.subarray(0, 8).equals(Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]));
  if (file.mimetype === 'image/webp') {
    return header.subarray(0, 4).toString() === 'RIFF' && header.subarray(8, 12).toString() === 'WEBP';
  }
  return false;
};

const db = new sqlite3.Database(DB_PATH);
const databaseContext = new AsyncLocalStorage();
let databaseAccessQueue = Promise.resolve();

const withDatabaseAccess = (operation) => {
  if (databaseContext.getStore()?.transaction) return operation();
  const previous = databaseAccessQueue;
  let release;
  databaseAccessQueue = new Promise((resolve) => {
    release = resolve;
  });
  return previous.then(operation).finally(release);
};

// Optional email transporter when SMTP settings provided
let mailTransporter = null;
if (process.env.SMTP_HOST && process.env.SMTP_USER) {
  mailTransporter = nodemailer.createTransport({
    host: process.env.SMTP_HOST,
    port: Number(process.env.SMTP_PORT || 587),
    secure: process.env.SMTP_SECURE === 'true',
    auth: {
      user: process.env.SMTP_USER,
      pass: process.env.SMTP_PASS
    }
  });
}

const sendAlertEmail = async (subject, text) => {
  if (!mailTransporter || !process.env.ALERT_EMAIL_TO) return false;
  try {
    await mailTransporter.sendMail({
      from: process.env.SMTP_FROM || process.env.SMTP_USER,
      to: process.env.ALERT_EMAIL_TO,
      subject,
      text
    });
    return true;
  } catch (err) {
    console.error('Failed to send alert email:', err);
    return false;
  }
};

const query = (sql, params = []) => withDatabaseAccess(() => new Promise((resolve, reject) => {
  db.all(sql, params, (err, rows) => {
    if (err) reject(err);
    else resolve(rows);
  });
}));

const run = (sql, params = []) => withDatabaseAccess(() => new Promise((resolve, reject) => {
  db.run(sql, params, function callback(err) {
    if (err) reject(err);
    else resolve({ id: this.lastID, changes: this.changes });
  });
}));

const withDatabaseTransaction = (operation) => withDatabaseAccess(() =>
  databaseContext.run({ transaction: true }, async () => {
    await run('BEGIN IMMEDIATE');
    try {
      const result = await operation();
      await run('COMMIT');
      return result;
    } catch (error) {
      try {
        await run('ROLLBACK');
      } catch (rollbackError) {
        throw new AggregateError([error, rollbackError], 'Database transaction failed and could not be rolled back');
      }
      throw error;
    }
  })
);

const closeDatabase = () => new Promise((resolve, reject) => {
  db.close((error) => (error ? reject(error) : resolve()));
});

const closeApp = async () => {
  if (biobankCheckInterval) {
    clearInterval(biobankCheckInterval);
    biobankCheckInterval = null;
  }
  await new Promise((resolve) => io.close(resolve));
  await closePrescriptionOcr();
};

const normalizePrice = (value) => {
  const parsed = Number(value);
  if (!Number.isFinite(parsed) || parsed < 0) {
    return 0;
  }
  return Math.round(parsed);
};

const normalizeNumber = (value) => {
  const parsed = Number(value);
  if (!Number.isFinite(parsed) || parsed < 0) {
    return 0;
  }
  return parsed;
};

const normalizeEmail = (value) => String(value || '').trim().toLowerCase();

const hashPassword = (password, salt = crypto.randomBytes(16).toString('hex')) => {
  const hash = crypto.scryptSync(password, salt, 64).toString('hex');
  return `${salt}:${hash}`;
};

const verifyPassword = (password, storedHash) => {
  if (typeof password !== 'string' || typeof storedHash !== 'string') return false;
  const [salt, expectedHash] = storedHash.split(':');
  if (!salt || !expectedHash) return false;
  const actualHash = crypto.scryptSync(password, salt, 64);
  const expected = Buffer.from(expectedHash, 'hex');
  return expected.length === actualHash.length && crypto.timingSafeEqual(actualHash, expected);
};

const getRequestCookies = (req) => Object.fromEntries(
  String(req.headers.cookie || '').split(';').map((part) => {
    const separator = part.indexOf('=');
    if (separator < 0) return ['', ''];
    return [part.slice(0, separator).trim(), part.slice(separator + 1).trim()];
  }).filter(([name]) => name)
);

const signSessionId = (payload) => crypto.createHmac('sha256', sessionSigningKey).update(payload).digest('hex');
const getSessionId = (req) => {
  const raw = getRequestCookies(req)[ADMIN_SESSION_COOKIE];
  if (!raw || raw.length > 1200) return null;
  const dot = raw.lastIndexOf('.');
  if (dot < 1) return null;
  const payload = raw.slice(0, dot);
  const signature = raw.slice(dot + 1);
  if (!/^[a-f0-9]{64}$/.test(signature)) return null;
  const expected = Buffer.from(signSessionId(payload), 'hex');
  const supplied = Buffer.from(signature, 'hex');
  if (supplied.length !== expected.length || !crypto.timingSafeEqual(supplied, expected)) return null;
  try {
    const session = JSON.parse(Buffer.from(payload, 'base64url').toString('utf8'));
    if (!Number.isInteger(session.userId) || session.userId < 1 ||
        !Number.isSafeInteger(session.expiresAt) || session.expiresAt <= Date.now()) return null;
    return session;
  } catch (_) { return null; }
};

// EMBEDDED_PREVIEW=1 lets sign-in work when the app is served inside a cross-site iframe
// (e.g. an HTTPS development preview panel), which drops SameSite=Lax cookies.
const sessionCookieAttributes = () => {
  if (process.env.EMBEDDED_PREVIEW === '1') return 'SameSite=None; Secure; Partitioned';
  const secure = process.env.VERCEL === '1' || process.env.NODE_ENV === 'production' ? '; Secure' : '';
  return `SameSite=Lax${secure}`;
};

const setAdminSessionCookie = (res, user) => {
  const session = { userId: user.id, expiresAt: Date.now() + ADMIN_SESSION_TTL_MS };
  const payload = Buffer.from(JSON.stringify(session)).toString('base64url');
  res.setHeader('Set-Cookie', `${ADMIN_SESSION_COOKIE}=${payload}.${signSessionId(payload)}; HttpOnly; Path=/; Max-Age=${ADMIN_SESSION_TTL_MS / 1000}; ${sessionCookieAttributes()}`);
};

const clearAdminSessionCookie = (res) => {
  res.setHeader('Set-Cookie', `${ADMIN_SESSION_COOKIE}=; HttpOnly; Path=/; Max-Age=0; ${sessionCookieAttributes()}`);
};

const createAdminSession = (res, user) => setAdminSessionCookie(res, user);

const requireAdmin = async (req, res, next) => {
  const session = getSessionId(req);
  if (!session) return res.redirect('/admin/login');
  try {
    const [user] = await query('SELECT id, name, email, is_active FROM admin_users WHERE id = ?', [session.userId]);
    if (!user || !user.is_active) {
      clearAdminSessionCookie(res);
      return res.redirect('/admin/login');
    }
    req.adminUser = user;
    next();
  } catch (error) { next(error); }
};

// Socket.IO is available for local Node hosting only. Vercel demo uses page refresh.
if (!DEMO_SERVERLESS) io.use(async (socket, next) => {
  const session = getSessionId({ headers: socket.handshake.headers });
  if (!session) return next(new Error('Administrator sign-in required'));
  try {
    const [user] = await query('SELECT id, name, email, is_active FROM admin_users WHERE id = ?', [session.userId]);
    if (!user || !user.is_active) return next(new Error('Administrator sign-in required'));
    socket.data.adminUser = user;
    return next();
  } catch (error) { return next(error); }
});

// Initialize before authentication or any business route on a cold-started function.
app.use((req, res, next) => {
  ensureDatabaseReady().then(() => next(), (error) => {
    console.error('Demo database startup failed:', error.message);
    res.status(503).send('Demo configuration is incomplete. Check Vercel environment variables and runtime logs.');
  });
});

app.use((req, res, next) => {
  if (req.path === '/' || req.path === '/health' || req.path === '/admin/login' || req.path === '/admin/setup') {
    return next();
  }
  if (req.path === '/admin/logout' && req.method === 'POST') return next();
  return requireAdmin(req, res, next);
});

// File uploads, prescription OCR and private scan retrieval need durable storage.
// Do not pretend these are reliable in a serverless sample-data demo.
app.use((req, res, next) => {
  if (DEMO_SERVERLESS && (/^\/opd\/\d+\/prescription-scan(?:\/remove)?$/.test(req.path) ||
      /^\/ipd\/\d+\/charges\/\d+\/report$/.test(req.path))) {
    return res.status(501).send('Private attachments and prescription OCR are unavailable in this temporary Vercel demo.');
  }
  next();
});

const IPD_DEPARTMENTS = ['Pathology', 'Radiology', 'Pharmacy', 'Inventory / Consumables', 'OT / Procedures', 'Ward / Nursing', 'Consultation'];
const IPD_WARDS = [
  'General Ward',
  'Medical Ward',
  'Surgical Ward',
  'Private Ward',
  'Semi-Private Ward',
  'ICU',
  'NICU',
  'PICU',
  'Emergency Ward',
  'Maternity Ward',
  'Pediatric Ward',
  'Isolation Ward',
  'Cardiac Care Unit',
  'Post-Operative Ward'
];
const IPD_STATUS_FLOW = ['Registered', 'Assessed', 'Orders Created', 'Charges Posted', 'Reconciled', 'Discharge Ordered', 'Clearance Pending', 'Cleared', 'Invoice Generated', 'Payment Settled', 'Discharged', 'Closed'];

const generateUHID = (patientId) => `UHID-${String(patientId).padStart(6, '0')}`;
const getLocalDateInputValue = (date = new Date()) => {
  const localDate = new Date(date.getTime() - date.getTimezoneOffset() * 60000);
  return localDate.toISOString().slice(0, 10);
};
const isValidDateInput = (value) => {
  if (!/^\d{4}-\d{2}-\d{2}$/.test(value || '')) return false;
  const parsed = new Date(`${value}T00:00:00.000Z`);
  return !Number.isNaN(parsed.getTime()) && parsed.toISOString().slice(0, 10) === value;
};
const addDaysToDateInput = (value, days) => {
  const date = new Date(`${value}T00:00:00.000Z`);
  date.setUTCDate(date.getUTCDate() + days);
  return date.toISOString().slice(0, 10);
};
const getInventoryExpiryStatus = (value) => {
  if (!value) return 'Not set';
  const date = String(value).slice(0, 10);
  if (!isValidDateInput(date)) return 'Invalid date';
  const today = getLocalDateInputValue();
  if (date < today) return 'Expired';
  if (date <= addDaysToDateInput(today, NEAR_EXPIRY_DAYS)) return 'Near expiry';
  return 'Valid';
};
class PharmacyWorkflowError extends Error {
  constructor(message, status = 400) {
    super(message);
    this.name = 'PharmacyWorkflowError';
    this.status = status;
  }
}
const roundCurrency = (value) => Math.round((Number(value) + Number.EPSILON) * 100) / 100;
const generatePharmacyInvoiceNumber = (id, date = new Date()) => {
  const dateCode = getLocalDateInputValue(date).replace(/-/g, '');
  return `PHARM-${dateCode}-${String(id).padStart(5, '0')}`;
};
const generatePharmacyProcurementNumber = (kind, id, date = new Date()) => {
  const dateCode = getLocalDateInputValue(date).replace(/-/g, '');
  return `PHARM-${kind}-${dateCode}-${String(id).padStart(4, '0')}`;
};
const getDateTimeLocalInputValue = (value) => {
  const date = new Date(value);
  if (Number.isNaN(date.getTime())) return '';
  const localDate = new Date(date.getTime() - date.getTimezoneOffset() * 60000);
  return localDate.toISOString().slice(0, 16);
};
const generateAdmissionId = (id, date = new Date()) => {
  const y = date.getFullYear();
  const m = String(date.getMonth() + 1).padStart(2, '0');
  const d = String(date.getDate()).padStart(2, '0');
  return `IPD-${y}${m}${d}-${String(id).padStart(4, '0')}`;
};
const generateOpdVisitId = (id, date = new Date()) => {
  const y = date.getFullYear();
  const m = String(date.getMonth() + 1).padStart(2, '0');
  const d = String(date.getDate()).padStart(2, '0');
  return `OPD-${y}${m}${d}-${String(id).padStart(4, '0')}`;
};

const getOpdVisitBundle = async (id) => {
  const [visit] = await query(`
    SELECT v.*, ('UHID-' || printf('%06d', p.id)) AS patient_uhid,
      p.name AS patient_name, p.dob AS patient_dob, p.gender AS patient_gender,
      p.phone AS patient_phone, p.email AS patient_email, d.name AS doctor_name, d.specialty AS doctor_specialty
    FROM opd_visits v
    JOIN patients p ON p.id = v.patient_id
    JOIN doctors d ON d.id = v.doctor_id
    WHERE v.id = ?
  `, [id]);
  if (!visit) return null;

  const [testRecord] = await query(
    'SELECT test_names, updated_by, updated_at FROM opd_visit_test_records WHERE opd_visit_id = ?',
    [id]
  );
  const orders = await query(`
    SELECT o.*, d.name AS order_doctor_name
    FROM orders o
    LEFT JOIN doctors d ON d.id = o.doctor_id
    WHERE o.opd_visit_id = ?
    ORDER BY o.order_date ASC, o.id ASC
  `, [id]);
  const labRows = await query(`
    SELECT o.id AS order_id, s.id AS sample_id, s.sample_code, s.status AS sample_status,
      s.collected_at, s.collector, r.id AS result_id, r.test_name, r.result, r.unit,
      r.status AS result_status, r.verified_by, r.verified_at
    FROM orders o
    LEFT JOIN samples s ON s.order_id = o.id
    LEFT JOIN results r ON r.sample_id = s.id
    WHERE o.opd_visit_id = ?
    ORDER BY o.id ASC, s.id ASC, r.id ASC
  `, [id]);

  const samples = new Map();
  const reports = [];
  for (const row of labRows) {
    if (row.sample_id == null) continue;
    if (!samples.has(row.sample_id)) {
      samples.set(row.sample_id, {
        id: row.sample_id,
        order_id: row.order_id,
        sample_code: row.sample_code,
        status: row.sample_status,
        collected_at: row.collected_at,
        collector: row.collector
      });
    }
    if (row.result_id != null) {
      reports.push({
        ...row,
        patient_name: visit.patient_name,
        sample_id: row.sample_id
      });
    }
  }

  const orderBundles = orders.map((order) => {
    const testNames = String(order.notes || '').split(' | ')[0].split(',').map((name) => name.trim()).filter(Boolean);
    const orderSamples = [...samples.values()].filter((sample) => sample.order_id === order.id);
    const verifiedTests = reports
      .filter((report) => report.order_id === order.id && report.result_status === 'Verified')
      .map((report) => report.test_name);
    return {
      ...order,
      testNames,
      samples: orderSamples,
      reports: reports.filter((report) => report.order_id === order.id),
      reportsReady: testNames.length > 0 && testNames.every((name) => verifiedTests.includes(name))
    };
  });

  return {
    visit,
    orders: orderBundles,
    recordedTests: testRecord
      ? {
          testNames: JSON.parse(testRecord.test_names),
          updatedBy: testRecord.updated_by,
          updatedAt: testRecord.updated_at
        }
      : null,
    reports,
    reportsReady: orderBundles.every((order) => order.reportsReady)
  };
};

const getIpdAdmissionBundle = async (admissionId) => {
  const [admission] = await query(`
    SELECT a.*, p.name AS patient_name, p.phone AS patient_phone, p.email AS patient_email, p.gender AS patient_gender, p.dob AS patient_dob,
           d.name AS doctor_name, d.specialty AS doctor_specialty
    FROM ipd_admissions a
    JOIN patients p ON p.id = a.patient_id
    LEFT JOIN doctors d ON d.id = a.doctor_id
    WHERE a.id = ?
  `, [admissionId]);
  if (!admission) return null;
  const [charges, payments, dailyCharts] = await Promise.all([
    query('SELECT * FROM ipd_charges WHERE admission_id = ? ORDER BY created_at ASC, id ASC', [admissionId]),
    query('SELECT * FROM ipd_payments WHERE admission_id = ? ORDER BY payment_date ASC, id ASC', [admissionId]),
    query(`
      SELECT c.*, d.name AS doctor_name, d.specialty AS doctor_specialty,
             CASE
               WHEN instr(c.charted_by, '@') > 0 THEN COALESCE(NULLIF(TRIM(u.name), ''), 'Administrator')
               ELSE COALESCE(NULLIF(TRIM(c.charted_by), ''), 'Administrator')
             END AS charted_by_name
      FROM ipd_daily_charts c
      LEFT JOIN doctors d ON d.id = c.doctor_id
      LEFT JOIN admin_users u ON lower(u.email) = lower(c.charted_by)
      WHERE c.admission_id = ?
      ORDER BY c.chart_date DESC, c.created_at DESC, c.id DESC
    `, [admissionId])
  ]);
  const grossTotal = charges.filter((c) => c.status !== 'Cancelled').reduce((sum, c) => sum + Number(c.amount || 0), 0);
  const postedTotal = charges.filter((c) => c.status === 'Posted' || c.status === 'Verified').reduce((sum, c) => sum + Number(c.amount || 0), 0);
  const pendingCharges = charges.filter((c) => c.status === 'Pending');
  const advanceTotal = payments.filter((p) => p.payment_type === 'Advance').reduce((sum, p) => sum + Number(p.amount || 0), 0);
  const settlementTotal = payments.filter((p) => p.payment_type === 'Settlement').reduce((sum, p) => sum + Number(p.amount || 0), 0);
  const refundTotal = payments.filter((p) => p.payment_type === 'Refund').reduce((sum, p) => sum + Number(p.amount || 0), 0);
  const tpaTotal = Number(admission.tpa_amount || 0) + payments.filter((p) => p.payment_type === 'TPA').reduce((sum, p) => sum + Number(p.amount || 0), 0);
  const discountTotal = Number(admission.discount_amount || 0);
  const netTotal = Math.max(grossTotal - discountTotal, 0);
  const paidTotal = Math.max(advanceTotal + settlementTotal + tpaTotal - refundTotal, 0);
  const dueTotal = Math.max(netTotal - paidTotal, 0);
  return {
    admission, charges, payments, dailyCharts,
    totals: { grossTotal, postedTotal, pendingChargesCount: pendingCharges.length, advanceTotal, settlementTotal, refundTotal, tpaTotal, discountTotal, netTotal, paidTotal, dueTotal }
  };
};

const parseIpdVital = (rawValue, label, integerOnly = false) => {
  const value = (rawValue || '').toString().trim();
  if (!value) return { value: null, error: null };
  const number = Number(value);
  if (!Number.isFinite(number) || number < 0 || (integerOnly && !Number.isInteger(number))) {
    return { value: null, error: `${label} must be a non-negative ${integerOnly ? 'whole ' : ''}number` };
  }
  return { value: number, error: null };
};

const isValidIpdDateTimeLocal = (value) => {
  if (!/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}$/.test(value || '')) return false;
  const parsed = new Date(value);
  return !Number.isNaN(parsed.getTime()) && getDateTimeLocalInputValue(parsed) === value;
};

const getIpdChartInput = (body) => {
  const chartDate = (body.chart_date || '').toString().trim();
  const department = (body.department || '').toString().trim();
  const progressNotes = (body.progress_notes || '').toString().trim();
  const plan = (body.plan || '').toString().trim() || null;
  const bloodPressure = (body.blood_pressure || '').toString().trim() || null;
  const parsedDate = /^\d{4}-\d{2}-\d{2}$/.test(chartDate) ? new Date(`${chartDate}T00:00:00.000Z`) : null;
  const temperature = parseIpdVital(body.temperature_c, 'Temperature');
  const pulse = parseIpdVital(body.pulse_bpm, 'Pulse', true);
  const respiratoryRate = parseIpdVital(body.respiratory_rate, 'Respiratory rate', true);
  const spo2 = parseIpdVital(body.spo2_percent, 'SpO2');
  const invalidVital = [temperature, pulse, respiratoryRate, spo2].find((vital) => vital.error);

  let error = null;
  if (!parsedDate || Number.isNaN(parsedDate.getTime()) || parsedDate.toISOString().slice(0, 10) !== chartDate) {
    error = 'Enter a valid chart date';
  } else if (!department || department.length > 100) {
    error = 'Enter a specialty or department (up to 100 characters)';
  } else if (!progressNotes || progressNotes.length > 10000 || (plan && plan.length > 10000)) {
    error = 'Progress notes are required and notes/plans must be 10,000 characters or fewer';
  } else if (bloodPressure && bloodPressure.length > 40) {
    error = 'Blood pressure must be 40 characters or fewer';
  } else if (invalidVital) {
    error = invalidVital.error;
  } else if (spo2.value !== null && spo2.value > 100) {
    error = 'SpO2 must be 100 or lower';
  }

  return {
    chartDate,
    department,
    progressNotes,
    plan,
    bloodPressure,
    temperature: temperature.value,
    pulse: pulse.value,
    respiratoryRate: respiratoryRate.value,
    spo2: spo2.value,
    error
  };
};

const normalizePhoneNumberForWhatsApp = (value) => {
  if (!value) return null;
  const digits = String(value).replace(/\D/g, '');
  if (!digits) return null;

  if (digits.length === 10) {
    return `91${digits}`;
  }

  if (digits.length === 11 && digits.startsWith('0')) {
    return `91${digits.slice(1)}`;
  }

  if (digits.length > 10 && !digits.startsWith('91')) {
    return `91${digits.replace(/^0+/, '')}`;
  }

  return digits;
};

const buildCollectionSummaryMessage = ({
  patientName,
  sampleCode,
  orderId,
  priority,
  barcode,
  collectedAt,
  notes
}) => {
  const collectedTime = collectedAt || new Date().toLocaleString('en-IN');
  return [
    'Eco Hospital Lab - Test Record Summary',
    '========================================',
    `Patient: ${patientName || 'N/A'}`,
    `Order ID: ${orderId || 'N/A'}`,
    `Sample Code: ${sampleCode || 'N/A'}`,
    `Priority: ${priority || 'Routine'}`,
    `Barcode: ${barcode || 'N/A'}`,
    `Collected At: ${collectedTime}`,
    `Notes: ${notes || 'No additional notes'}`,
    'Thank you for choosing Eco Hospital. Please retain this summary for your records.',
    'This message was prepared for WhatsApp delivery.'
  ].join('\n');
};

const renderWithLayout = async (res, view, data = {}) => {
  const viewPath = path.join(__dirname, 'views', `${view}.ejs`);
  const layoutPath = path.join(__dirname, 'views', 'layout.ejs');
  try {
    const viewHtml = await new Promise((resolve, reject) => {
      ejs.renderFile(viewPath, data, (err, html) => (err ? reject(err) : resolve(html)));
    });
    const html = await new Promise((resolve, reject) => {
      ejs.renderFile(layoutPath, { ...data, body: viewHtml }, (err, htmlContent) => (err ? reject(err) : resolve(htmlContent)));
    });
    res.send(html);
  } catch (err) {
    console.error('Layout render error:', err);
    res.status(500).send('Page render failed');
  }
};

const deletePatientCascade = async (patientId) => {
  const orders = await query('SELECT id FROM orders WHERE patient_id = ?', [patientId]);
  const prescriptionScans = await query(
    'SELECT prescription_scan_path FROM opd_visits WHERE patient_id = ? AND prescription_scan_path IS NOT NULL',
    [patientId]
  );
  for (const order of orders) {
    await run('DELETE FROM results WHERE sample_id IN (SELECT id FROM samples WHERE order_id = ?)', [order.id]);
    await run('DELETE FROM samples WHERE order_id = ?', [order.id]);
    await run('DELETE FROM orders WHERE id = ?', [order.id]);
  }
  await run('DELETE FROM opd_visits WHERE patient_id = ?', [patientId]);
  await run('DELETE FROM patients WHERE id = ?', [patientId]);
  for (const scan of prescriptionScans) await removePrescriptionScan(scan.prescription_scan_path);
};

const deleteDoctorCascade = async (doctorId) => {
  const orders = await query('SELECT id FROM orders WHERE doctor_id = ?', [doctorId]);
  const prescriptionScans = await query(
    'SELECT prescription_scan_path FROM opd_visits WHERE doctor_id = ? AND prescription_scan_path IS NOT NULL',
    [doctorId]
  );
  for (const order of orders) {
    await run('DELETE FROM results WHERE sample_id IN (SELECT id FROM samples WHERE order_id = ?)', [order.id]);
    await run('DELETE FROM samples WHERE order_id = ?', [order.id]);
    await run('DELETE FROM orders WHERE id = ?', [order.id]);
  }
  await run('DELETE FROM opd_visits WHERE doctor_id = ?', [doctorId]);
  await run('DELETE FROM doctors WHERE id = ?', [doctorId]);
  for (const scan of prescriptionScans) await removePrescriptionScan(scan.prescription_scan_path);
};

const createOrderRecord = async ({
  patient_id,
  doctor_id,
  billing_status = 'Unpaid',
  payment_mode = 'Cash',
  discount = 0,
  payment_locked = 0,
  opd_visit_id = null,
  notes = '',
  priority = 'Routine'
}) => {
  const orderResult = await run(
    'INSERT INTO orders (patient_id, doctor_id, billing_status, payment_mode, discount, payment_locked, opd_visit_id, notes, priority) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)',
    [patient_id, doctor_id, billing_status, payment_mode, discount, payment_locked, opd_visit_id, notes, priority]
  );
  return orderResult.id;
};

const getOrderTestNames = (notes) => String(notes || '')
  .split(' | ')[0]
  .split(',')
  .map((name) => name.trim())
  .filter(Boolean);

const initDb = async () => {
  await run(`CREATE TABLE IF NOT EXISTS admin_users (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT,
    email TEXT NOT NULL UNIQUE COLLATE NOCASE,
    password_hash TEXT NOT NULL,
    is_active INTEGER NOT NULL DEFAULT 1,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);
  const adminColumns = await query('PRAGMA table_info(admin_users)');
  if (!adminColumns.some((c) => c.name === 'name')) {
    await run('ALTER TABLE admin_users ADD COLUMN name TEXT');
  }

  // Patients
  await run(`CREATE TABLE IF NOT EXISTS patients (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    dob TEXT,
    gender TEXT,
    phone TEXT,
    email TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);

  // Doctors
  await run(`CREATE TABLE IF NOT EXISTS doctors (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    specialty TEXT,
    phone TEXT,
    email TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);

  await run(`CREATE TABLE IF NOT EXISTS opd_visits (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    visit_code TEXT UNIQUE,
    patient_id INTEGER NOT NULL,
    doctor_id INTEGER NOT NULL,
    visit_type TEXT NOT NULL DEFAULT 'Walk-in',
    visit_date TEXT NOT NULL,
    appointment_at TEXT,
    queue_number INTEGER NOT NULL,
    consultation_fee REAL NOT NULL DEFAULT 0,
    fee_status TEXT NOT NULL DEFAULT 'Pending',
    payment_mode TEXT NOT NULL DEFAULT 'Cash',
    status TEXT NOT NULL DEFAULT 'Waiting',
    chief_complaint TEXT,
    temperature_c REAL,
    pulse_bpm INTEGER,
    blood_pressure TEXT,
    spo2_percent REAL,
    assessment_notes TEXT,
    diagnosis TEXT,
    consultation_notes TEXT,
    review_notes TEXT,
    doctor_decision TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(patient_id) REFERENCES patients(id),
    FOREIGN KEY(doctor_id) REFERENCES doctors(id)
  )`);
  const opdVisitColumns = await query('PRAGMA table_info(opd_visits)');
  for (const column of [
    { name: 'prescription_scan_path', type: 'TEXT' },
    { name: 'prescription_scan_original_name', type: 'TEXT' },
    { name: 'prescription_scan_uploaded_at', type: 'TEXT' }
  ]) {
    if (!opdVisitColumns.some((existing) => existing.name === column.name)) {
      await run(`ALTER TABLE opd_visits ADD COLUMN ${column.name} ${column.type}`);
    }
  }
  await run('CREATE INDEX IF NOT EXISTS idx_opd_visits_date_status_queue ON opd_visits (visit_date, status, queue_number)');

  await run(`CREATE TABLE IF NOT EXISTS opd_visit_test_records (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    opd_visit_id INTEGER NOT NULL UNIQUE,
    test_names TEXT NOT NULL,
    updated_by TEXT,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(opd_visit_id) REFERENCES opd_visits(id)
  )`);

  // Orders (Test Orders)
  await run(`CREATE TABLE IF NOT EXISTS orders (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    patient_id INTEGER NOT NULL,
    doctor_id INTEGER NOT NULL,
    order_date TEXT DEFAULT CURRENT_TIMESTAMP,
    status TEXT DEFAULT 'Ordered',
    billing_status TEXT DEFAULT 'Unpaid',
    payment_mode TEXT DEFAULT 'Cash',
    discount INTEGER DEFAULT 0,
    payment_locked INTEGER DEFAULT 0,
    priority TEXT DEFAULT 'Routine',
    opd_visit_id INTEGER,
    notes TEXT,
    FOREIGN KEY(patient_id) REFERENCES patients(id),
    FOREIGN KEY(doctor_id) REFERENCES doctors(id),
    FOREIGN KEY(opd_visit_id) REFERENCES opd_visits(id)
  )`);

  const orderColumns = await query('PRAGMA table_info(orders)');
  const orderColumnsToAdd = [
    { name: 'payment_mode', type: "TEXT DEFAULT 'Cash'" },
    { name: 'discount', type: 'INTEGER DEFAULT 0' },
    { name: 'payment_locked', type: 'INTEGER DEFAULT 0' },
    { name: 'priority', type: "TEXT DEFAULT 'Routine'" },
    { name: 'opd_visit_id', type: 'INTEGER REFERENCES opd_visits(id)' }
  ];
  for (const column of orderColumnsToAdd) {
    if (!orderColumns.some((existingColumn) => existingColumn.name === column.name)) {
      await run(`ALTER TABLE orders ADD COLUMN ${column.name} ${column.type}`);
    }
  }
  await run('CREATE INDEX IF NOT EXISTS idx_orders_opd_visit_id ON orders (opd_visit_id)');

  // Samples
  await run(`CREATE TABLE IF NOT EXISTS samples (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    order_id INTEGER NOT NULL,
    sample_code TEXT NOT NULL UNIQUE,
    collected_at TEXT,
    status TEXT DEFAULT 'Collected',
    barcode TEXT,
    notes TEXT,
    FOREIGN KEY(order_id) REFERENCES orders(id)
  )`);

  const sampleColumns = await query('PRAGMA table_info(samples)');
  const sampleColumnsToAdd = [
    { name: 'created_at', type: 'TEXT DEFAULT CURRENT_TIMESTAMP' },
    { name: 'patient_name', type: 'TEXT' },
    { name: 'test_type', type: 'TEXT' },
    { name: 'priority', type: 'TEXT' },
    { name: 'collector', type: 'TEXT' },
    { name: 'order_id', type: 'INTEGER' },
    { name: 'barcode', type: 'TEXT' },
    { name: 'collected_at', type: 'TEXT' }
  ];
  // ensure biobank linkage column exists
  sampleColumnsToAdd.push({ name: 'biobank_id', type: 'INTEGER' });
  for (const column of sampleColumnsToAdd) {
    if (!sampleColumns.some((existingColumn) => existingColumn.name === column.name)) {
      await run(`ALTER TABLE samples ADD COLUMN ${column.name} ${column.type}`);
    }
  }

  // Results
  await run(`CREATE TABLE IF NOT EXISTS results (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    sample_id INTEGER NOT NULL,
    test_name TEXT NOT NULL,
    method TEXT,
    result TEXT NOT NULL,
    unit TEXT,
    status TEXT DEFAULT 'Pending',
    verified_by TEXT,
    verified_at TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(sample_id) REFERENCES samples(id)
  )`);

  // Inventory
  await run(`CREATE TABLE IF NOT EXISTS inventory (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    item_name TEXT NOT NULL,
    category TEXT,
    quantity REAL DEFAULT 0,
    unit TEXT,
    alert_level REAL DEFAULT 0,
    supplier TEXT,
    location TEXT,
    expiry_date TEXT,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);
  const inventoryColumns = await query('PRAGMA table_info(inventory)');
  if (!inventoryColumns.some((column) => column.name === 'expiry_date')) {
    await run('ALTER TABLE inventory ADD COLUMN expiry_date TEXT');
  }

  // Lab tests / billing master
  await run(`CREATE TABLE IF NOT EXISTS lab_tests (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL UNIQUE,
    price INTEGER NOT NULL DEFAULT 0,
    description TEXT,
    active INTEGER DEFAULT 1,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);

  // Biobank registry: links stem cell / long-term samples to patients
  await run(`CREATE TABLE IF NOT EXISTS biobank_registry (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    patient_id INTEGER NOT NULL,
    sample_id TEXT NOT NULL,
    collection_date TEXT,
    storage_location TEXT,
    viability_percent REAL,
    expiry_date TEXT,
    status TEXT DEFAULT 'Active',
    notes TEXT,
    notified_at TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(patient_id) REFERENCES patients(id)
  )`);

  // Activity log for realtime feed
  await run(`CREATE TABLE IF NOT EXISTS activity_log (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    title TEXT NOT NULL,
    details TEXT,
    type TEXT DEFAULT 'info',
    resource_type TEXT,
    resource_id INTEGER,
    user_name TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);

  const departmentTable = await query("SELECT name FROM sqlite_master WHERE type = 'table' AND name = 'ipd_departments'");
  await run(`CREATE TABLE IF NOT EXISTS ipd_departments (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL COLLATE NOCASE UNIQUE,
    sort_order INTEGER NOT NULL DEFAULT 0,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);
  if (departmentTable.length === 0) {
    for (const [index, name] of IPD_DEPARTMENTS.entries()) {
      await run('INSERT INTO ipd_departments (name, sort_order) VALUES (?, ?)', [name, index * 10]);
    }
  }

  await run(`CREATE TABLE IF NOT EXISTS ipd_admissions (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    uhid TEXT,
    admission_id TEXT UNIQUE,
    patient_id INTEGER NOT NULL,
    doctor_id INTEGER,
    admission_date TEXT DEFAULT CURRENT_TIMESTAMP,
    admission_type TEXT DEFAULT 'Planned',
    ward TEXT,
    bed_number TEXT,
    status TEXT DEFAULT 'Registered',
    chief_complaint TEXT,
    doctor_assessment TEXT,
    treatment_plan TEXT,
    discharge_ordered_at TEXT,
    discharge_ordered_by TEXT,
    clearance_status TEXT DEFAULT 'Pending',
    pending_charges_notes TEXT,
    final_invoice_no TEXT,
    advance_amount REAL DEFAULT 0,
    discount_amount REAL DEFAULT 0,
    tpa_amount REAL DEFAULT 0,
    payment_mode TEXT DEFAULT 'Cash',
    payment_status TEXT DEFAULT 'Pending',
    settled_amount REAL DEFAULT 0,
    discharge_summary TEXT,
    bed_released_at TEXT,
    discharged_at TEXT,
    closed_at TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(patient_id) REFERENCES patients(id),
    FOREIGN KEY(doctor_id) REFERENCES doctors(id)
  )`);

  await run(`CREATE TABLE IF NOT EXISTS ipd_charges (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    admission_id INTEGER NOT NULL,
    department TEXT NOT NULL,
    service_name TEXT NOT NULL,
    description TEXT,
    amount REAL NOT NULL DEFAULT 0,
    status TEXT DEFAULT 'Pending',
    charge_date TEXT DEFAULT CURRENT_TIMESTAMP,
    posted_by TEXT,
    verified_at TEXT,
    report_pdf TEXT,
    report_original_name TEXT,
    report_uploaded_at TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(admission_id) REFERENCES ipd_admissions(id)
  )`);

  await run(`CREATE TABLE IF NOT EXISTS ipd_payments (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    admission_id INTEGER NOT NULL,
    payment_type TEXT NOT NULL DEFAULT 'Advance',
    amount REAL NOT NULL DEFAULT 0,
    payment_mode TEXT DEFAULT 'Cash',
    reference TEXT,
    notes TEXT,
    recorded_by TEXT,
    payment_date TEXT DEFAULT CURRENT_TIMESTAMP,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(admission_id) REFERENCES ipd_admissions(id)
  )`);

  const ipdPaymentColumns = await query('PRAGMA table_info(ipd_payments)');
  if (!ipdPaymentColumns.some((column) => column.name === 'recorded_by')) {
    await run('ALTER TABLE ipd_payments ADD COLUMN recorded_by TEXT');
  }

  await run(`CREATE TABLE IF NOT EXISTS ipd_daily_charts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    admission_id INTEGER NOT NULL,
    patient_id INTEGER NOT NULL,
    chart_date TEXT NOT NULL,
    department TEXT NOT NULL,
    doctor_id INTEGER,
    temperature_c REAL,
    pulse_bpm REAL,
    blood_pressure TEXT,
    respiratory_rate REAL,
    spo2_percent REAL,
    progress_notes TEXT NOT NULL,
    plan TEXT,
    charted_by TEXT NOT NULL,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(admission_id) REFERENCES ipd_admissions(id),
    FOREIGN KEY(patient_id) REFERENCES patients(id),
    FOREIGN KEY(doctor_id) REFERENCES doctors(id)
  )`);

  const ipdAdmissionColumns = await query('PRAGMA table_info(ipd_admissions)');
  const ipdAdmissionColsToAdd = [
    { name: 'uhid', type: 'TEXT' },
    { name: 'admission_id', type: 'TEXT' },
    { name: 'admission_type', type: "TEXT DEFAULT 'Planned'" },
    { name: 'ward', type: 'TEXT' },
    { name: 'bed_number', type: 'TEXT' },
    { name: 'status', type: "TEXT DEFAULT 'Registered'" },
    { name: 'chief_complaint', type: 'TEXT' },
    { name: 'doctor_assessment', type: 'TEXT' },
    { name: 'treatment_plan', type: 'TEXT' },
    { name: 'discharge_ordered_at', type: 'TEXT' },
    { name: 'discharge_ordered_by', type: 'TEXT' },
    { name: 'clearance_status', type: "TEXT DEFAULT 'Pending'" },
    { name: 'pending_charges_notes', type: 'TEXT' },
    { name: 'final_invoice_no', type: 'TEXT' },
    { name: 'advance_amount', type: 'REAL DEFAULT 0' },
    { name: 'discount_amount', type: 'REAL DEFAULT 0' },
    { name: 'tpa_amount', type: 'REAL DEFAULT 0' },
    { name: 'payment_mode', type: "TEXT DEFAULT 'Cash'" },
    { name: 'payment_status', type: "TEXT DEFAULT 'Pending'" },
    { name: 'settled_amount', type: 'REAL DEFAULT 0' },
    { name: 'discharge_summary', type: 'TEXT' },
    { name: 'bed_released_at', type: 'TEXT' },
    { name: 'discharged_at', type: 'TEXT' },
    { name: 'closed_at', type: 'TEXT' },
    { name: 'updated_at', type: 'TEXT DEFAULT CURRENT_TIMESTAMP' }
  ];
  for (const col of ipdAdmissionColsToAdd) {
    if (!ipdAdmissionColumns.some((c) => c.name === col.name)) {
      await run(`ALTER TABLE ipd_admissions ADD COLUMN ${col.name} ${col.type}`);
    }
  }

  const ipdChargeColumns = await query('PRAGMA table_info(ipd_charges)');
  for (const col of [
    { name: 'report_pdf', type: 'TEXT' },
    { name: 'report_original_name', type: 'TEXT' },
    { name: 'report_uploaded_at', type: 'TEXT' }
  ]) {
    if (!ipdChargeColumns.some((c) => c.name === col.name)) {
      await run(`ALTER TABLE ipd_charges ADD COLUMN ${col.name} ${col.type}`);
    }
  }

  await run(`CREATE TABLE IF NOT EXISTS pharmacy_suppliers (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL COLLATE NOCASE UNIQUE,
    contact_person TEXT,
    phone TEXT,
    email TEXT,
    active INTEGER NOT NULL DEFAULT 1,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_purchase_requisitions (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    request_number TEXT UNIQUE,
    medicine_id INTEGER NOT NULL,
    supplier_id INTEGER NOT NULL,
    quantity_requested INTEGER NOT NULL,
    notes TEXT,
    status TEXT NOT NULL DEFAULT 'Pending',
    requested_by TEXT,
    approved_by TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(medicine_id) REFERENCES pharmacy_medicines(id),
    FOREIGN KEY(supplier_id) REFERENCES pharmacy_suppliers(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_medicines (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL COLLATE NOCASE UNIQUE,
    generic_name TEXT,
    strength TEXT,
    dosage_form TEXT,
    manufacturer TEXT,
    unit TEXT NOT NULL DEFAULT 'units',
    reorder_level INTEGER NOT NULL DEFAULT 0,
    active INTEGER NOT NULL DEFAULT 1,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_purchase_orders (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    order_number TEXT UNIQUE,
    requisition_id INTEGER NOT NULL UNIQUE,
    medicine_id INTEGER NOT NULL,
    supplier_id INTEGER NOT NULL,
    quantity_ordered INTEGER NOT NULL,
    quantity_received INTEGER NOT NULL DEFAULT 0,
    purchase_price REAL NOT NULL,
    mrp REAL NOT NULL,
    status TEXT NOT NULL DEFAULT 'Approved',
    ordered_by TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(requisition_id) REFERENCES pharmacy_purchase_requisitions(id),
    FOREIGN KEY(medicine_id) REFERENCES pharmacy_medicines(id),
    FOREIGN KEY(supplier_id) REFERENCES pharmacy_suppliers(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_batches (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    medicine_id INTEGER NOT NULL,
    batch_number TEXT NOT NULL,
    expiry_date TEXT NOT NULL,
    quantity INTEGER NOT NULL DEFAULT 0,
    purchase_price REAL NOT NULL DEFAULT 0,
    mrp REAL NOT NULL DEFAULT 0,
    supplier_id INTEGER,
    invoice_reference TEXT,
    received_at TEXT DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP,
    UNIQUE(medicine_id, batch_number),
    FOREIGN KEY(medicine_id) REFERENCES pharmacy_medicines(id),
    FOREIGN KEY(supplier_id) REFERENCES pharmacy_suppliers(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_stock_movements (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    medicine_id INTEGER NOT NULL,
    batch_id INTEGER NOT NULL,
    movement_type TEXT NOT NULL,
    quantity INTEGER NOT NULL,
    quantity_before INTEGER NOT NULL,
    quantity_after INTEGER NOT NULL,
    reference_type TEXT,
    reference_id INTEGER,
    notes TEXT,
    performed_by TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(medicine_id) REFERENCES pharmacy_medicines(id),
    FOREIGN KEY(batch_id) REFERENCES pharmacy_batches(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_goods_receipts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    purchase_order_id INTEGER NOT NULL,
    batch_id INTEGER NOT NULL,
    quantity_received INTEGER NOT NULL,
    supplier_invoice TEXT,
    discrepancy_note TEXT,
    received_by TEXT,
    received_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(purchase_order_id) REFERENCES pharmacy_purchase_orders(id),
    FOREIGN KEY(batch_id) REFERENCES pharmacy_batches(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_requests (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    source_type TEXT NOT NULL,
    opd_visit_id INTEGER,
    ipd_admission_id INTEGER,
    patient_id INTEGER NOT NULL,
    doctor_id INTEGER,
    medicine_id INTEGER NOT NULL,
    dosage TEXT,
    frequency TEXT,
    duration TEXT,
    quantity_requested INTEGER NOT NULL,
    quantity_dispensed INTEGER NOT NULL DEFAULT 0,
    instructions TEXT,
    status TEXT NOT NULL DEFAULT 'Pending',
    prescribed_by TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    updated_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(opd_visit_id) REFERENCES opd_visits(id),
    FOREIGN KEY(ipd_admission_id) REFERENCES ipd_admissions(id),
    FOREIGN KEY(patient_id) REFERENCES patients(id),
    FOREIGN KEY(doctor_id) REFERENCES doctors(id),
    FOREIGN KEY(medicine_id) REFERENCES pharmacy_medicines(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_sales (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    invoice_number TEXT UNIQUE,
    source_type TEXT NOT NULL,
    opd_visit_id INTEGER,
    ipd_admission_id INTEGER,
    patient_id INTEGER,
    doctor_id INTEGER,
    customer_name TEXT,
    customer_phone TEXT,
    payment_mode TEXT NOT NULL,
    payment_status TEXT NOT NULL,
    subtotal REAL NOT NULL DEFAULT 0,
    discount_total REAL NOT NULL DEFAULT 0,
    tax_total REAL NOT NULL DEFAULT 0,
    total_amount REAL NOT NULL DEFAULT 0,
    amount_paid REAL NOT NULL DEFAULT 0,
    balance_due REAL NOT NULL DEFAULT 0,
    returned_amount REAL NOT NULL DEFAULT 0,
    status TEXT NOT NULL DEFAULT 'Completed',
    sold_by TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(opd_visit_id) REFERENCES opd_visits(id),
    FOREIGN KEY(ipd_admission_id) REFERENCES ipd_admissions(id),
    FOREIGN KEY(patient_id) REFERENCES patients(id),
    FOREIGN KEY(doctor_id) REFERENCES doctors(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_sale_demands (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    sale_id INTEGER NOT NULL,
    medicine_id INTEGER NOT NULL,
    request_id INTEGER,
    quantity_requested INTEGER NOT NULL,
    quantity_dispensed INTEGER NOT NULL,
    shortage_quantity INTEGER NOT NULL DEFAULT 0,
    FOREIGN KEY(sale_id) REFERENCES pharmacy_sales(id),
    FOREIGN KEY(medicine_id) REFERENCES pharmacy_medicines(id),
    FOREIGN KEY(request_id) REFERENCES pharmacy_requests(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_sale_items (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    sale_id INTEGER NOT NULL,
    demand_id INTEGER NOT NULL,
    medicine_id INTEGER NOT NULL,
    batch_id INTEGER NOT NULL,
    quantity INTEGER NOT NULL,
    unit_price REAL NOT NULL,
    discount_percent REAL NOT NULL DEFAULT 0,
    tax_percent REAL NOT NULL DEFAULT 0,
    line_subtotal REAL NOT NULL,
    line_discount REAL NOT NULL,
    line_tax REAL NOT NULL,
    line_total REAL NOT NULL,
    returned_quantity INTEGER NOT NULL DEFAULT 0,
    FOREIGN KEY(sale_id) REFERENCES pharmacy_sales(id),
    FOREIGN KEY(demand_id) REFERENCES pharmacy_sale_demands(id),
    FOREIGN KEY(medicine_id) REFERENCES pharmacy_medicines(id),
    FOREIGN KEY(batch_id) REFERENCES pharmacy_batches(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_returns (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    sale_id INTEGER NOT NULL,
    sale_item_id INTEGER NOT NULL,
    quantity INTEGER NOT NULL,
    resalable INTEGER NOT NULL,
    refund_amount REAL NOT NULL,
    reason TEXT NOT NULL,
    processed_by TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(sale_id) REFERENCES pharmacy_sales(id),
    FOREIGN KEY(sale_item_id) REFERENCES pharmacy_sale_items(id)
  )`);
  await run(`CREATE TABLE IF NOT EXISTS pharmacy_quarantine (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    return_id INTEGER NOT NULL,
    medicine_id INTEGER NOT NULL,
    batch_id INTEGER NOT NULL,
    quantity INTEGER NOT NULL,
    reason TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'Quarantined',
    created_at TEXT DEFAULT CURRENT_TIMESTAMP,
    FOREIGN KEY(return_id) REFERENCES pharmacy_returns(id),
    FOREIGN KEY(medicine_id) REFERENCES pharmacy_medicines(id),
    FOREIGN KEY(batch_id) REFERENCES pharmacy_batches(id)
  )`);
  await run('CREATE INDEX IF NOT EXISTS idx_pharmacy_batches_medicine_expiry ON pharmacy_batches (medicine_id, expiry_date, quantity)');
  await run('CREATE INDEX IF NOT EXISTS idx_pharmacy_purchase_orders_status ON pharmacy_purchase_orders (status, created_at)');
  await run('CREATE INDEX IF NOT EXISTS idx_pharmacy_requests_opd_status ON pharmacy_requests (opd_visit_id, status)');
  await run('CREATE INDEX IF NOT EXISTS idx_pharmacy_requests_ipd_status ON pharmacy_requests (ipd_admission_id, status)');
  await run('CREATE INDEX IF NOT EXISTS idx_pharmacy_sales_created_at ON pharmacy_sales (created_at, source_type, payment_status)');

  // Admin identity configured by the owner; never publish fixed demo credentials.
  if (DEMO_SERVERLESS) {
    const email = normalizeEmail(process.env.DEMO_ADMIN_EMAIL);
    const password = process.env.DEMO_ADMIN_PASSWORD || '';
    if (!process.env.SESSION_SECRET || process.env.SESSION_SECRET.length < 32 ||
        !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) || password.length < 12) {
      throw new Error('Vercel demo requires SESSION_SECRET (32+ characters), DEMO_ADMIN_EMAIL and DEMO_ADMIN_PASSWORD (12+ characters).');
    }
    await run('INSERT OR IGNORE INTO admin_users (name, email, password_hash) VALUES (?, ?, ?)',
      ['Demo Administrator', email, hashPassword(password)]);
  }

  // Seed demo data if empty
  const patCount = await query('SELECT COUNT(*) AS count FROM patients');
  if (patCount[0].count === 0) {
    await run(`INSERT INTO patients (name, dob, gender, phone, email) VALUES
      ('Aisha Rahman', '1990-04-12', 'F', '555-1234', 'aisha@email.com'),
      ('Ravi Kapoor', '1985-09-22', 'M', '555-5678', 'ravi@email.com')
    `);
    await run(`INSERT INTO doctors (name, specialty, phone, email) VALUES
      ('Dr. Shah', 'Pathology', '555-0001', 'shah@email.com'),
      ('Dr. Mehta', 'Biochemistry', '555-0002', 'mehta@email.com')
    `);
    await run(`INSERT INTO orders (patient_id, doctor_id, status, billing_status, notes) VALUES
      (1, 1, 'Ordered', 'Paid', 'CBC and Lipid Panel'),
      (2, 2, 'Ordered', 'Unpaid', 'Thyroid Panel')
    `);
    await run(`INSERT INTO samples (order_id, sample_code, patient_name, test_type, priority, collector, status, notes) VALUES
      (1, 'LAB-2026-001', 'Aisha Rahman', 'CBC', 'Urgent', 'Nurse Mina', 'Collected', 'Blood draw completed at 09:00 AM'),
      (2, 'LAB-2026-002', 'Ravi Kapoor', 'Thyroid', 'Routine', 'Lab Tech Sita', 'Processing', 'Sample pending analyzer validation')
    `);
    await run(`INSERT INTO results (sample_id, test_name, method, result, unit, status, verified_by, verified_at) VALUES
      (1, 'CBC', 'Automated', 'Normal', 'N/A', 'Verified', 'Dr. Shah', '2026-05-23 10:30:00'),
      (2, 'Thyroid', 'Chemistry', 'Pending', 'N/A', 'Pending', NULL, NULL)
    `);
    await run(`INSERT INTO inventory (item_name, category, quantity, unit, alert_level, supplier, location) VALUES
      ('EDTA Tubes', 'Consumables', 500, 'tubes', 100, 'MediSupplies', 'Storage A'),
      ('Glucose Reagent', 'Reagent', 22, 'bottles', 10, 'LabChem', 'Chemistry Shelf'),
      ('Swabs', 'Consumables', 300, 'units', 50, 'LabChem', 'Storage B'),
      ('Collection Containers', 'Consumables', 200, 'units', 40, 'MediSupplies', 'Storage A'),
      ('Alcohol Prep Pads', 'Consumables', 400, 'pads', 100, 'LabChem', 'Storage C'),
      ('Safety Lancets', 'Consumables', 250, 'units', 50, 'MediSupplies', 'Storage A')
    `);
  }

  const requiredInventory = [
    ['EDTA Tubes', 'Consumables', 500, 'tubes', 100, 'MediSupplies', 'Storage A'],
    ['Swabs', 'Consumables', 300, 'units', 50, 'LabChem', 'Storage B'],
    ['Collection Containers', 'Consumables', 200, 'units', 40, 'MediSupplies', 'Storage A'],
    ['Alcohol Prep Pads', 'Consumables', 400, 'pads', 100, 'LabChem', 'Storage C'],
    ['Safety Lancets', 'Consumables', 250, 'units', 50, 'MediSupplies', 'Storage A']
  ];

  for (const [item_name, category, quantity, unit, alert_level, supplier, location] of requiredInventory) {
    const existing = await query('SELECT 1 FROM inventory WHERE item_name = ? LIMIT 1', [item_name]);
    if (existing.length === 0) {
      await run(
        'INSERT INTO inventory (item_name, category, quantity, unit, alert_level, supplier, location) VALUES (?, ?, ?, ?, ?, ?, ?)',
        [item_name, category, quantity, unit, alert_level, supplier, location]
      );
    }
  }

  const labTestCount = await query('SELECT COUNT(*) AS count FROM lab_tests');
  if (labTestCount[0].count === 0) {
    await run(`INSERT INTO lab_tests (name, price, description) VALUES
      ('CBC', 800, 'Complete Blood Count'),
      ('Lipid Panel', 900, 'Cholesterol and triglyceride analysis'),
      ('Thyroid', 650, 'Thyroid function panel'),
      ('Blood Sugar', 250, 'Glucose monitoring test'),
      ('PCR', 1500, 'Polymerase chain reaction test'),
      ('Urine Analysis', 300, 'Routine urine analysis')
    `);
  }
};

const broadcast = (event, payload) => { if (!DEMO_SERVERLESS) io.emit(event, payload); };

const createActivity = (title, details, type = 'info') => ({
  title,
  details,
  type,
  timestamp: new Date().toISOString()
});

const logActivity = async (title, details, type = 'info', resourceType = null, resourceId = null, userName = 'Lab System') => {
  await run(
    'INSERT INTO activity_log (title, details, type, resource_type, resource_id, user_name, created_at) VALUES (?, ?, ?, ?, ?, ?, CURRENT_TIMESTAMP)',
    [title, details, type, resourceType, resourceId, userName || 'Lab System']
  );
  broadcast('activity', createActivity(title, details, type));
};

const getRecentActivity = async (limit = 15) => {
  try {
    return await query('SELECT * FROM activity_log ORDER BY created_at DESC LIMIT ?', [limit]);
  } catch (err) {
    console.error('Activity fetch error:', err);
    return [];
  }
};

const consumeInventory = async (itemName, quantityUsed) => {
  try {
    const items = await query('SELECT * FROM inventory WHERE item_name LIKE ?', [`%${itemName}%`]);
    if (items && items.length > 0) {
      const item = items[0];
      const newQuantity = Math.max(0, Number(item.quantity) - quantityUsed);
      await run('UPDATE inventory SET quantity = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?', [newQuantity, item.id]);
      
      if (newQuantity <= Number(item.alert_level || 0)) {
        await logActivity('⚠️ Low Stock Alert', `${item.item_name} is at ${newQuantity}${item.unit ? ' ' + item.unit : ''} (Alert Level: ${item.alert_level})`, 'warning', 'inventory', item.id);
      }
      return true;
    }
    return false;
  } catch (err) {
    console.error('Inventory consumption error:', err);
    return false;
  }
};

const getInventoryExpiryCounts = async () => {
  const today = getLocalDateInputValue();
  const expiryThrough = addDaysToDateInput(today, NEAR_EXPIRY_DAYS);
  const [inventoryCounts, pharmacyBatchCounts] = await Promise.all([query(`
    SELECT
      COALESCE(SUM(CASE WHEN lower(trim(COALESCE(category, ''))) <> 'pharmacy' THEN 1 ELSE 0 END), 0) AS inventory,
      COALESCE(SUM(CASE WHEN lower(trim(COALESCE(category, ''))) = 'pharmacy' THEN 1 ELSE 0 END), 0) AS pharmacy
    FROM inventory
    WHERE expiry_date IS NOT NULL AND TRIM(expiry_date) <> ''
      AND date(expiry_date) BETWEEN date(?) AND date(?)
  `, [today, expiryThrough]), query(`
    SELECT COUNT(*) AS count FROM pharmacy_batches
    WHERE quantity > 0 AND date(expiry_date) BETWEEN date(?) AND date(?)
  `, [today, expiryThrough])]);
  return {
    inventory: Number(inventoryCounts[0].inventory || 0),
    pharmacy: Number(pharmacyBatchCounts[0].count || 0) + Number(inventoryCounts[0].pharmacy || 0)
  };
};

const emitDashboardUpdate = async () => {
  const [sampleCount, resultCount, inventoryCount, pendingCount, lowStockCount, urgentCount, recentSamples, recentResults, expiryCounts] = await Promise.all([
    query('SELECT COUNT(*) AS count FROM samples'),
    query('SELECT COUNT(*) AS count FROM results'),
    query('SELECT COUNT(*) AS count FROM inventory'),
    query('SELECT COUNT(*) AS count FROM results WHERE status = "Pending"'),
    query('SELECT COUNT(*) AS count FROM inventory WHERE quantity <= alert_level'),
    query("SELECT COUNT(*) AS count FROM samples WHERE priority IN ('Urgent', 'STAT')"),
    query(`SELECT * FROM samples ORDER BY CASE priority WHEN 'STAT' THEN 1 WHEN 'Urgent' THEN 2 ELSE 3 END, created_at DESC LIMIT 5`),
    query(`SELECT r.*, s.sample_code, s.patient_name, s.priority AS sample_priority FROM results r JOIN samples s ON s.id = r.sample_id ORDER BY CASE s.priority WHEN 'STAT' THEN 1 WHEN 'Urgent' THEN 2 ELSE 3 END, r.created_at DESC LIMIT 5`),
    getInventoryExpiryCounts()
  ]);

  broadcast('dashboard:update', {
    stats: {
      samples: sampleCount[0].count,
      results: resultCount[0].count,
      inventory: inventoryCount[0].count,
      pending: pendingCount[0].count,
      lowStock: lowStockCount[0].count,
      nearExpiryInventory: expiryCounts.inventory,
      nearExpiryPharmacy: expiryCounts.pharmacy,
      urgent: urgentCount[0].count
    },
    recentSamples,
    recentResults
  });
};

io.on('connection', (socket) => {
  console.log('Realtime client connected:', socket.id);
  socket.emit('realtime:connected', { message: 'Realtime activity feed connected.' });
});

let databaseReady;
const ensureDatabaseReady = () => {
  if (!databaseReady) databaseReady = initDb().catch((error) => { databaseReady = null; throw error; });
  return databaseReady;
};

const startApp = async () => {
  try {
    await ensureDatabaseReady();
    if (!httpServer.listening) {
      httpServer.listen(PORT, () => {
        console.log(`MSH Management running on http://localhost:${PORT}`);
      });
    }
    return httpServer;
  } catch (error) {
    console.error('Database initialization failed:', error);
    process.exit(1);
  }
};

if (require.main === module) {
  startApp();
}

// Default Express export is required for Vercel's automatic Express detection.
Object.assign(app, {
  app,
  httpServer,
  startApp,
  closeApp,
  closeDatabase,
  createOrderRecord,
  hashPassword,
  verifyPassword,
  normalizePhoneNumberForWhatsApp,
  buildCollectionSummaryMessage
});
module.exports = app;

// Health check
app.get('/health', async (req, res) => {
  try {
    await query('SELECT 1 AS ok');
    res.json({ status: 'ok', db: 'connected', mode: DEMO_SERVERLESS ? 'volatile-demo' : 'local-demo' });
  } catch (err) {
    res.status(500).json({ status: 'error', error: err.message });
  }
});

// Registration & Billing
app.get('/registration', async (req, res) => {
  const patients = await query('SELECT id, name, gender, dob, phone, created_at FROM patients ORDER BY id DESC LIMIT 30');
  res.render('registration', { patients });
});
app.post('/registration', async (req, res) => {
  const firstName = (req.body.first_name || '').toString().trim();
  const lastName = (req.body.last_name || '').toString().trim();
  const name = [firstName, lastName].filter(Boolean).join(' ') || (req.body.name || '').toString().trim();
  const { dob, gender, phone, email } = req.body;
  await run('INSERT INTO patients (name, dob, gender, phone, email) VALUES (?, ?, ?, ?, ?)', [name, dob, gender, phone, email]);
  await logActivity('👤 New Patient Registered', `Patient: ${name} (DOB: ${dob}, Gender: ${gender})`, 'success', 'patient');
  res.redirect('/registration');
});

app.get('/opd', async (req, res) => {
  const search = (req.query.search || '').toString().trim().slice(0, 120);
  const today = getLocalDateInputValue();
  const searchPattern = `%${search}%`;
  const phoneSearch = search.replace(/\D/g, '');
  const phoneSearchPattern = `%${phoneSearch}%`;
  const [patientResults, queue, upcomingVisits, doctors] = await Promise.all([
    search
      ? query(`
        SELECT id, name, dob, gender, phone, email
        FROM patients
        WHERE name LIKE ? COLLATE NOCASE
          OR COALESCE(phone, '') LIKE ?
          OR (? <> '' AND REPLACE(REPLACE(REPLACE(REPLACE(REPLACE(REPLACE(COALESCE(phone, ''), ' ', ''), '-', ''), '+', ''), '(', ''), ')', ''), '.', '') LIKE ?)
          OR ('UHID-' || printf('%06d', id)) LIKE ? COLLATE NOCASE
        ORDER BY id DESC
        LIMIT 25
      `, [searchPattern, searchPattern, phoneSearch, phoneSearchPattern, searchPattern])
      : query(`
        SELECT id, name, dob, gender, phone, email
        FROM patients
        ORDER BY id DESC
        LIMIT 1
      `),
    query(`
      SELECT v.id, v.visit_code, v.visit_type, v.visit_date, v.appointment_at, v.queue_number,
        v.fee_status, v.status, p.name AS patient_name, p.phone AS patient_phone,
        d.name AS doctor_name, d.specialty AS doctor_specialty
      FROM opd_visits v
      JOIN patients p ON p.id = v.patient_id
      JOIN doctors d ON d.id = v.doctor_id
      WHERE v.visit_date = ? AND v.status NOT IN ('Completed', 'Cancelled')
      ORDER BY v.queue_number ASC
    `, [today]),
    query(`
      SELECT v.id, v.visit_code, v.visit_type, v.visit_date, v.appointment_at, v.queue_number,
        v.fee_status, v.status, p.name AS patient_name, d.name AS doctor_name
      FROM opd_visits v
      JOIN patients p ON p.id = v.patient_id
      JOIN doctors d ON d.id = v.doctor_id
      WHERE v.visit_date > ? AND v.status = 'Scheduled'
      ORDER BY v.visit_date ASC, v.queue_number ASC
      LIMIT 20
    `, [today]),
    query('SELECT id, name, specialty FROM doctors ORDER BY name COLLATE NOCASE')
  ]);
  const selectedPatientId = Number(req.query.patient_id);
  const [selectedPatientRow] = Number.isInteger(selectedPatientId) && selectedPatientId > 0
    ? await query('SELECT id, name, dob, gender, phone, email FROM patients WHERE id = ?', [selectedPatientId])
    : [];
  const selectedPatient = selectedPatientRow
    ? { ...selectedPatientRow, uhid: generateUHID(selectedPatientRow.id) }
    : null;
  const patients = patientResults.map((patient) => ({ ...patient, uhid: generateUHID(patient.id) }));

  res.render('opd', {
    search,
    patients,
    selectedPatient,
    queue,
    upcomingVisits,
    doctors,
    today,
    msg: (req.query.msg || '').toString()
  });
});

app.get('/opd/visits/new', async (req, res) => {
  const patientId = Number(req.query.patient_id);
  if (!Number.isInteger(patientId) || patientId < 1) return res.status(400).send('Select a patient before booking an OPD visit');
  const [[patient], doctors] = await Promise.all([
    query('SELECT id, name, dob, gender, phone, email FROM patients WHERE id = ?', [patientId]),
    query('SELECT id, name, specialty FROM doctors ORDER BY name COLLATE NOCASE')
  ]);
  if (!patient) return res.status(404).send('Patient not found');
  res.render('opd-visit-new', {
    patient: { ...patient, uhid: generateUHID(patient.id) },
    doctors,
    today: getLocalDateInputValue(),
    currentDateTimeLocal: getDateTimeLocalInputValue(new Date()),
    msg: (req.query.msg || '').toString()
  });
});

app.get('/opd/patients/:patientId/visits', async (req, res) => {
  const patientId = Number(req.params.patientId);
  if (!Number.isInteger(patientId) || patientId < 1) return res.status(400).send('Invalid patient ID');
  const [patientRow] = await query('SELECT id, name, phone FROM patients WHERE id = ?', [patientId]);
  if (!patientRow) return res.status(404).send('Patient not found');

  const today = getLocalDateInputValue();
  const fromDate = (req.query.from || '').toString().trim();
  const toDate = (req.query.to || today).toString().trim();
  const isValidDate = (value) => {
    if (!/^\d{4}-\d{2}-\d{2}$/.test(value)) return false;
    const date = new Date(`${value}T00:00:00.000Z`);
    return !Number.isNaN(date.getTime()) && date.toISOString().slice(0, 10) === value;
  };
  const invalidDateRange = (fromDate && !isValidDate(fromDate)) ||
    !isValidDate(toDate) || toDate > today || (fromDate && fromDate > toDate);
  const patient = { ...patientRow, uhid: generateUHID(patientRow.id) };
  if (invalidDateRange) {
    return res.status(400).render('opd-visit-history', {
      patient,
      visits: [],
      fromDate,
      toDate,
      today,
      dateError: 'Enter a valid date range ending today or earlier.'
    });
  }

  const conditions = ['patient_id = ?', 'visit_date <= ?'];
  const params = [patientId, today];
  if (fromDate) {
    conditions.push('visit_date >= ?');
    params.push(fromDate);
  }
  conditions.push('visit_date <= ?');
  params.push(toDate);
  const visitRows = await query(
    `SELECT id FROM opd_visits WHERE ${conditions.join(' AND ')} ORDER BY visit_date DESC, id DESC`,
    params
  );
  const visits = await Promise.all(visitRows.map((visit) => getOpdVisitBundle(visit.id)));
  res.render('opd-visit-history', {
    patient,
    visits,
    fromDate,
    toDate,
    today,
    dateError: ''
  });
});

app.post('/opd/visits', async (req, res) => {
  const patientId = Number(req.body.patient_id);
  const doctorId = Number(req.body.doctor_id);
  const visitType = (req.body.visit_type || '').toString();
  const appointmentAtValue = (req.body.appointment_at || '').toString().trim();
  const consultationFee = Number(req.body.consultation_fee);
  const feeStatus = (req.body.fee_status || '').toString();
  const paymentMode = (req.body.payment_mode || '').toString();
  const chiefComplaint = (req.body.chief_complaint || '').toString().trim() || null;
  const isAppointment = visitType === 'Appointment';
  const appointmentDate = isAppointment && isValidIpdDateTimeLocal(appointmentAtValue)
    ? new Date(appointmentAtValue)
    : null;
  if (!Number.isInteger(patientId) || patientId < 1 || !Number.isInteger(doctorId) || doctorId < 1 ||
      !['Appointment', 'Walk-in'].includes(visitType) ||
      (isAppointment && (!appointmentDate || appointmentDate.getTime() < Date.now() - 60000)) ||
      !Number.isFinite(consultationFee) || consultationFee < 0 || consultationFee > 1000000 ||
      !['Paid', 'Pending', 'Waived'].includes(feeStatus) ||
      !['Cash', 'UPI', 'Card', 'Bank Transfer', 'Insurance', 'Other'].includes(paymentMode) ||
      (chiefComplaint && chiefComplaint.length > 5000)) {
    return res.redirect(`/opd/visits/new?patient_id=${Number.isInteger(patientId) ? patientId : ''}&msg=invalidVisit`);
  }

  const [[patient], [doctor]] = await Promise.all([
    query('SELECT id FROM patients WHERE id = ?', [patientId]),
    query('SELECT id FROM doctors WHERE id = ?', [doctorId])
  ]);
  if (!patient || !doctor) return res.redirect(`/opd/visits/new?patient_id=${patientId}&msg=invalidVisit`);

  const today = getLocalDateInputValue();
  const visitDate = appointmentDate ? appointmentAtValue.slice(0, 10) : today;
  const [queueRow] = await query('SELECT COALESCE(MAX(queue_number), 0) + 1 AS next_queue FROM opd_visits WHERE visit_date = ?', [visitDate]);
  const visitStatus = visitDate > today || (appointmentDate && appointmentDate.getTime() > Date.now())
    ? 'Scheduled'
    : 'Waiting';
  const created = await run(
    `INSERT INTO opd_visits
      (patient_id, doctor_id, visit_type, visit_date, appointment_at, queue_number, consultation_fee,
       fee_status, payment_mode, status, chief_complaint, updated_at)
     VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, CURRENT_TIMESTAMP)`,
    [
      patientId,
      doctorId,
      visitType,
      visitDate,
      appointmentDate ? appointmentDate.toISOString() : null,
      queueRow.next_queue,
      consultationFee,
      feeStatus,
      paymentMode,
      visitStatus,
      chiefComplaint
    ]
  );
  const visitCode = generateOpdVisitId(created.id, appointmentDate || new Date(`${visitDate}T12:00:00`));
  await run('UPDATE opd_visits SET visit_code = ? WHERE id = ?', [visitCode, created.id]);
  await logActivity('🏥 OPD Visit Booked', `${visitCode} booked for patient #${patientId}`, 'success', 'opd_visit', created.id, req.adminUser.email);
  res.redirect(`/opd/${created.id}?msg=visitCreated`);
});

app.get('/opd/:id/bill', async (req, res) => {
  const id = Number(req.params.id);
  if (!Number.isInteger(id) || id < 1) return res.status(400).send('Invalid OPD visit');
  const bundle = await getOpdVisitBundle(id);
  if (!bundle) return res.status(404).send('OPD visit not found');
  res.render('opd-bill', { visit: bundle.visit });
});

app.get('/opd/:id', async (req, res) => {
  const id = Number(req.params.id);
  if (!Number.isInteger(id) || id < 1) return res.status(400).send('Invalid OPD visit');
  const bundle = await getOpdVisitBundle(id);
  if (!bundle) return res.status(404).send('OPD visit not found');
  const [doctors, labTests, pharmacyMedicines, pharmacyRequests] = await Promise.all([
    query('SELECT id, name, specialty FROM doctors ORDER BY name COLLATE NOCASE'),
    query('SELECT id, name, price, description FROM lab_tests WHERE active = 1 ORDER BY name COLLATE NOCASE'),
    query('SELECT id, name, strength, dosage_form FROM pharmacy_medicines WHERE active = 1 ORDER BY name COLLATE NOCASE'),
    query(`SELECT r.*, m.name AS medicine_name, m.strength, m.dosage_form
      FROM pharmacy_requests r JOIN pharmacy_medicines m ON m.id = r.medicine_id
      WHERE r.source_type = 'OPD' AND r.opd_visit_id = ? ORDER BY r.created_at DESC, r.id DESC`, [id])
  ]);
  const displayStatus = bundle.visit.status === 'Consultation' && bundle.orders.length
    ? (bundle.reportsReady ? 'Review' : 'Testing')
    : bundle.visit.status;
  res.render('opd-visit', {
    bundle,
    doctors,
    labTests,
    pharmacyMedicines,
    pharmacyRequests,
    displayStatus,
    formatDateTimeLocal: getDateTimeLocalInputValue,
    today: getLocalDateInputValue(),
    msg: (req.query.msg || '').toString()
  });
});

app.post('/opd/:id/check-in', async (req, res) => {
  const id = Number(req.params.id);
  const [visit] = Number.isInteger(id) && id > 0
    ? await query('SELECT id, visit_date, status FROM opd_visits WHERE id = ?', [id])
    : [];
  if (!visit || visit.status !== 'Scheduled') return res.redirect('/opd?msg=invalidVisit');
  if (visit.visit_date > getLocalDateInputValue()) return res.redirect(`/opd/${id}?msg=visitNotDue`);
  await run("UPDATE opd_visits SET status = 'Waiting', updated_at = CURRENT_TIMESTAMP WHERE id = ?", [id]);
  await logActivity('✅ OPD Patient Checked In', `OPD visit #${id} checked in and added to the waiting queue`, 'info', 'opd_visit', id, req.adminUser.email);
  res.redirect(`/opd/${id}?msg=checkedIn`);
});

app.post('/opd/:id/start-assessment', async (req, res) => {
  const id = Number(req.params.id);
  const [visit] = Number.isInteger(id) && id > 0
    ? await query('SELECT id, status FROM opd_visits WHERE id = ?', [id])
    : [];
  if (!visit || visit.status !== 'Waiting') return res.redirect(`/opd/${id}?msg=invalidVisit`);
  await run("UPDATE opd_visits SET status = 'Assessment', updated_at = CURRENT_TIMESTAMP WHERE id = ?", [id]);
  await logActivity('🩺 OPD Assessment Started', `Pre-consultation assessment started for visit #${id}`, 'info', 'opd_visit', id, req.adminUser.email);
  res.redirect(`/opd/${id}?msg=assessmentStarted#pre-consultation`);
});

app.post('/opd/:id/assessment', async (req, res) => {
  const id = Number(req.params.id);
  const editMode = req.body.edit_mode === '1';
  const [visit] = Number.isInteger(id) && id > 0
    ? await query(`SELECT id, status, temperature_c, pulse_bpm, blood_pressure, spo2_percent, assessment_notes
      FROM opd_visits WHERE id = ?`, [id])
    : [];
  const canEditSavedAssessment = editMode && ['Consultation', 'Completed'].includes(visit?.status);
  if (!visit || (editMode ? !canEditSavedAssessment : visit.status !== 'Assessment')) {
    return res.redirect(`/opd/${id}?msg=invalidVisit#pre-consultation`);
  }
  const temperature = req.body.temperature_c === '' ? null : Number(req.body.temperature_c);
  const pulse = req.body.pulse_bpm === '' ? null : Number(req.body.pulse_bpm);
  const spo2 = req.body.spo2_percent === '' ? null : Number(req.body.spo2_percent);
  const bloodPressure = (req.body.blood_pressure || '').toString().trim() || null;
  const notes = (req.body.assessment_notes || '').toString().trim();
  if ((temperature !== null && (!Number.isFinite(temperature) || temperature < 25)) ||
      (pulse !== null && (!Number.isInteger(pulse) || pulse < 0 || pulse > 300)) ||
      (spo2 !== null && (!Number.isFinite(spo2) || spo2 < 0 || spo2 > 100)) ||
      (bloodPressure && bloodPressure.length > 40) || notes.length > 10000) {
    return res.redirect(`/opd/${id}?msg=invalidAssessment#pre-consultation`);
  }
  const values = [temperature, pulse, bloodPressure, spo2, notes || null];
  if (editMode) {
    const changedFields = [
      ['temperature_c', 'temperature', temperature],
      ['pulse_bpm', 'pulse', pulse],
      ['blood_pressure', 'blood pressure', bloodPressure],
      ['spo2_percent', 'SpO2', spo2],
      ['assessment_notes', 'assessment notes', notes || null]
    ].filter(([field, , value]) => String(visit[field] ?? '') !== String(value ?? ''))
      .map(([, label]) => label);
    await run(
      `UPDATE opd_visits
       SET temperature_c = ?, pulse_bpm = ?, blood_pressure = ?, spo2_percent = ?,
         assessment_notes = ?, updated_at = CURRENT_TIMESTAMP
       WHERE id = ?`,
      [...values, id]
    );
    await logActivity(
      '📝 OPD Assessment Edited',
      `Edited by ${req.adminUser.email}. Assessment fields updated for visit #${id}: ${changedFields.join(', ') || 'no field values changed'}`,
      'info',
      'opd_visit',
      id,
      req.adminUser.email
    );
    return res.redirect(`/opd/${id}?msg=assessmentUpdated#pre-consultation`);
  }
  await run(
    `UPDATE opd_visits
     SET temperature_c = ?, pulse_bpm = ?, blood_pressure = ?, spo2_percent = ?,
       assessment_notes = ?, status = 'Consultation', updated_at = CURRENT_TIMESTAMP
     WHERE id = ?`,
    [...values, id]
  );
  await logActivity('🩺 OPD Assessment Completed', `Pre-consultation assessment completed for visit #${id}`, 'info', 'opd_visit', id, req.adminUser.email);
  res.redirect(`/opd/${id}?msg=assessmentSaved#consultation`);
});

app.post('/opd/:id/fee', async (req, res) => {
  const id = Number(req.params.id);
  const feeStatus = (req.body.fee_status || '').toString();
  const paymentMode = (req.body.payment_mode || '').toString();
  const submittedFee = req.body.consultation_fee;
  const [visit] = Number.isInteger(id) && id > 0
    ? await query('SELECT id, status, consultation_fee, fee_status, payment_mode FROM opd_visits WHERE id = ?', [id])
    : [];
  const consultationFee = submittedFee === undefined ? Number(visit?.consultation_fee) : Number(submittedFee);
  if (!visit || visit.status === 'Completed' || visit.status === 'Cancelled' ||
      (submittedFee !== undefined && String(submittedFee).trim() === '') ||
      !Number.isFinite(consultationFee) || consultationFee < 0 || consultationFee > 1000000 ||
      !['Paid', 'Pending', 'Waived'].includes(feeStatus) ||
      !['Cash', 'UPI', 'Card', 'Bank Transfer', 'Insurance', 'Other'].includes(paymentMode)) {
    return res.redirect(`/opd/${id}?msg=invalidFee#visit-billing`);
  }
  await run('UPDATE opd_visits SET consultation_fee = ?, fee_status = ?, payment_mode = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?', [consultationFee, feeStatus, paymentMode, id]);
  await logActivity(
    '💳 OPD Consultation Fee Updated',
    `Visit #${id}: fee ₹${Number(visit.consultation_fee).toFixed(2)} → ₹${consultationFee.toFixed(2)}, status ${visit.fee_status} → ${feeStatus}, payment mode ${visit.payment_mode} → ${paymentMode}`,
    'info',
    'opd_visit',
    id,
    req.adminUser.email
  );
  res.redirect(`/opd/${id}?msg=feeUpdated#visit-billing`);
});

app.post('/opd/:id/prescription-scan', (req, res) => {
  prescriptionScanUpload.single('prescription_scan')(req, res, async (uploadError) => {
    if (uploadError) {
      const error = uploadError.code === 'LIMIT_FILE_SIZE'
        ? 'The scan must be 15 MB or smaller.'
        : 'Upload a PDF, JPEG, PNG, or WebP scan.';
      return res.status(400).json({ error });
    }

    const id = Number(req.params.id);
    if (!req.file) return res.status(400).json({ error: 'Choose a prescription scan first.' });
    if (!Number.isInteger(id) || id < 1) {
      await removePrescriptionScan(req.file.filename);
      return res.status(400).json({ error: 'Invalid OPD visit.' });
    }

    let visit;
    try {
      [visit] = await query(
        'SELECT id, status, prescription_scan_path FROM opd_visits WHERE id = ?',
        [id]
      );
    } catch (error) {
      await removePrescriptionScan(req.file.filename);
      console.error('Failed to find OPD visit for prescription scan:', error);
      return res.status(500).json({ error: 'The OPD visit could not be checked.' });
    }
    if (!visit) {
      await removePrescriptionScan(req.file.filename);
      return res.status(404).json({ error: 'OPD visit not found.' });
    }
    if (!['Consultation', 'Completed'].includes(visit.status)) {
      await removePrescriptionScan(req.file.filename);
      return res.status(409).json({ error: 'Prescription scans can only be attached during consultation.' });
    }
    let hasValidSignature;
    try {
      hasValidSignature = hasValidPrescriptionSignature(req.file);
    } catch (error) {
      await removePrescriptionScan(req.file.filename);
      console.error('Failed to validate OPD prescription scan:', error);
      return res.status(400).json({ error: 'The selected file could not be validated.' });
    }
    if (!hasValidSignature) {
      await removePrescriptionScan(req.file.filename);
      return res.status(400).json({ error: 'The selected file is not a valid PDF or image scan.' });
    }

    const scanUrl = `/opd/${id}/prescription-scan`;
    let attachmentSaved = false;
    try {
      await run(
        `UPDATE opd_visits
         SET prescription_scan_path = ?, prescription_scan_original_name = ?,
           prescription_scan_uploaded_at = CURRENT_TIMESTAMP, updated_at = CURRENT_TIMESTAMP
         WHERE id = ?`,
        [req.file.filename, path.basename(req.file.originalname || 'prescription-scan'), id]
      );
      attachmentSaved = true;
      if (visit.prescription_scan_path) await removePrescriptionScan(visit.prescription_scan_path);
      await logActivity(
        '📄 OPD Prescription Scan Attached',
        `Prescription scan attached to visit #${id}`,
        'info',
        'opd_visit',
        id,
        req.adminUser.email
      );
    } catch (error) {
      if (!attachmentSaved) await removePrescriptionScan(req.file.filename);
      console.error('Failed to attach OPD prescription scan:', error);
      return res.status(500).json({
        attached: attachmentSaved,
        ...(attachmentSaved ? { scanUrl, originalName: req.file.originalname } : {}),
        error: attachmentSaved
          ? 'Scan attached, but the activity log could not be updated.'
          : 'The prescription scan could not be attached.'
      });
    }

    try {
      const extracted = await extractPrescriptionText(req.file.path, req.file.mimetype === 'application/pdf');
      if (!extracted.rawText ||
          (!extracted.observations.length && !extracted.tests.length && !extracted.medications.length)) {
        return res.status(422).json({
          attached: true,
          scanUrl,
          originalName: req.file.originalname,
          error: 'Scan attached, but no medical observations, tests, or medicines were recognized. No other scan text was extracted.'
        });
      }
      return res.json({
        attached: true,
        scanUrl,
        originalName: req.file.originalname,
        structured: {
          observations: extracted.observations,
          tests: extracted.tests,
          medications: extracted.medications,
        },
        warning: 'Only medical observations, tests, and medicines are shown. OCR can misread handwriting; verify every item.'
      });
    } catch (error) {
      console.error('OPD prescription OCR failed:', error);
      return res.status(422).json({
        attached: true,
        scanUrl,
        originalName: req.file.originalname,
        error: error instanceof PrescriptionOcrError
          ? error.message
          : 'Scan attached, but text extraction failed. Enter the details manually.'
      });
    }
  });
});

app.post('/opd/:id/prescription-scan/remove', async (req, res) => {
  const id = Number(req.params.id);
  if (!Number.isInteger(id) || id < 1) return res.status(400).json({ error: 'Invalid OPD visit.' });

  let visit;
  try {
    [visit] = await query(
      'SELECT id, status, prescription_scan_path FROM opd_visits WHERE id = ?',
      [id]
    );
  } catch (error) {
    console.error('Failed to find OPD visit for prescription scan removal:', error);
    return res.status(500).json({ error: 'The OPD visit could not be checked.' });
  }
  if (!visit) return res.status(404).json({ error: 'OPD visit not found.' });
  if (!['Consultation', 'Completed'].includes(visit.status)) {
    return res.status(409).json({ error: 'Prescription scans can only be removed from a consultation.' });
  }
  if (!visit.prescription_scan_path) {
    return res.status(404).json({ error: 'There is no prescription scan attached to this visit.' });
  }

  const fileRemoved = await removePrescriptionScan(visit.prescription_scan_path);
  if (!fileRemoved) {
    return res.status(500).json({ error: 'The prescription scan could not be removed. Please try again.' });
  }

  let attachmentCleared = false;
  try {
    const result = await run(
      `UPDATE opd_visits
       SET prescription_scan_path = NULL, prescription_scan_original_name = NULL,
         prescription_scan_uploaded_at = NULL, updated_at = CURRENT_TIMESTAMP
       WHERE id = ? AND prescription_scan_path = ?`,
      [id, visit.prescription_scan_path]
    );
    if (!result.changes) {
      return res.status(409).json({ error: 'The attached scan changed. Refresh the visit and try again.' });
    }
    attachmentCleared = true;
    await logActivity(
      '📄 OPD Prescription Scan Removed',
      `Prescription scan removed from visit #${id}`,
      'info',
      'opd_visit',
      id,
      req.adminUser.email
    );
    return res.json({ removed: true });
  } catch (error) {
    console.error('Failed to remove OPD prescription scan record:', error);
    return res.status(500).json({
      removed: attachmentCleared,
      error: attachmentCleared
        ? 'Scan removed, but the activity log could not be updated.'
        : 'The scan file was removed, but its visit record could not be updated. Refresh and retry.'
    });
  }
});

app.get('/opd/:id/prescription-scan', async (req, res) => {
  const id = Number(req.params.id);
  if (!Number.isInteger(id) || id < 1) return res.status(400).send('Invalid OPD visit');
  const [visit] = await query(
    'SELECT prescription_scan_path, prescription_scan_original_name FROM opd_visits WHERE id = ?',
    [id]
  );
  if (!visit?.prescription_scan_path) return res.status(404).send('Prescription scan not found');
  const filePath = path.join(opdPrescriptionDir, path.basename(visit.prescription_scan_path));
  if (!fs.existsSync(filePath)) return res.status(404).send('Prescription scan file not found');
  return res.download(filePath, visit.prescription_scan_original_name || 'prescription-scan');
});

app.post('/opd/:id/consultation', async (req, res) => {
  const id = Number(req.params.id);
  const editMode = req.body.edit_mode === '1';
  const [visit] = Number.isInteger(id) && id > 0
    ? await query('SELECT id, status, diagnosis, consultation_notes FROM opd_visits WHERE id = ?', [id])
    : [];
  const diagnosis = (req.body.diagnosis || '').toString().trim();
  const notes = (req.body.consultation_notes || '').toString().trim();
  const allowedStatus = editMode
    ? visit?.status === 'Completed'
    : visit?.status === 'Consultation';
  if (!visit || !allowedStatus || diagnosis.length > 5000 || notes.length > 10000 ||
      (!diagnosis && !notes)) {
    return res.redirect(`/opd/${id}?msg=invalidConsultation#consultation`);
  }
  await run(
    'UPDATE opd_visits SET diagnosis = ?, consultation_notes = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
    [diagnosis || null, notes || null, id]
  );
  if (editMode) {
    const changedFields = [
      visit.diagnosis !== (diagnosis || null) ? 'diagnosis' : '',
      visit.consultation_notes !== (notes || null) ? 'consultation notes' : ''
    ].filter(Boolean);
    await logActivity(
      '📝 OPD Consultation Edited',
      `Edited by ${req.adminUser.email}. Consultation fields updated for completed visit #${id}: ${changedFields.join(', ') || 'no field values changed'}`,
      'info',
      'opd_visit',
      id,
      req.adminUser.email
    );
    return res.redirect(`/opd/${id}?msg=consultationUpdated#consultation`);
  }
  await logActivity('🩺 OPD Consultation Updated', `Doctor consultation saved for visit #${id}`, 'info', 'opd_visit', id, req.adminUser.email);
  res.redirect(`/opd/${id}?msg=consultationSaved#consultation`);
});

app.post('/opd/:id/tests', async (req, res) => {
  const id = Number(req.params.id);
  const [visit] = Number.isInteger(id) && id > 0
    ? await query('SELECT id, patient_id, doctor_id, status, diagnosis, consultation_notes FROM opd_visits WHERE id = ?', [id])
    : [];
  const submittedNames = Array.isArray(req.body.test_names)
    ? req.body.test_names
    : [req.body.test_names].filter(Boolean);
  const testNames = [...new Set(submittedNames.map((name) => String(name).trim()).filter(Boolean))];
  if (!visit || visit.status !== 'Consultation' || (!visit.diagnosis && !visit.consultation_notes) ||
      testNames.length === 0 || testNames.length > 25) {
    return res.redirect(`/opd/${id}?msg=invalidTests#test-orders`);
  }
  const placeholders = testNames.map(() => '?').join(', ');
  const activeTests = await query(
    `SELECT name FROM lab_tests WHERE active = 1 AND name IN (${placeholders})`,
    testNames
  );
  if (activeTests.length !== testNames.length) return res.redirect(`/opd/${id}?msg=invalidTests#test-orders`);

  const orderId = await createOrderRecord({
    patient_id: visit.patient_id,
    doctor_id: visit.doctor_id,
    opd_visit_id: id,
    billing_status: 'Unpaid',
    payment_mode: 'Cash',
    discount: 0,
    notes: testNames.join(', '),
    priority: 'Routine'
  });
  await logActivity('🧪 OPD Tests Ordered', `${testNames.join(', ')} ordered for OPD visit #${id}`, 'info', 'opd_visit', id, req.adminUser.email);
  await emitDashboardUpdate();
  res.redirect(`/opd/${id}?msg=testsOrdered#test-orders`);
});

app.post('/opd/:id/tests/record', async (req, res) => {
  const id = Number(req.params.id);
  const [visit] = Number.isInteger(id) && id > 0
    ? await query('SELECT id, status, diagnosis, consultation_notes FROM opd_visits WHERE id = ?', [id])
    : [];
  const [savedRecord] = visit
    ? await query('SELECT test_names FROM opd_visit_test_records WHERE opd_visit_id = ?', [id])
    : [];
  const submittedNames = Array.isArray(req.body.test_names)
    ? req.body.test_names
    : [req.body.test_names].filter(Boolean);
  const testNames = [...new Set(submittedNames.map((name) => String(name).trim()).filter(Boolean))];
  if (!visit || !['Consultation', 'Completed'].includes(visit.status) ||
      (!visit.diagnosis && !visit.consultation_notes) || testNames.length === 0 || testNames.length > 25) {
    return res.redirect(`/opd/${id}?msg=invalidTests#clinical-test-orders`);
  }

  const previousTestNames = savedRecord ? JSON.parse(savedRecord.test_names) : [];
  const activeTests = await query(
    `SELECT name FROM lab_tests WHERE active = 1 AND name IN (${testNames.map(() => '?').join(', ')})`,
    testNames
  );
  const activeTestNames = new Set(activeTests.map((test) => test.name));
  if (testNames.some((name) => !previousTestNames.includes(name) && !activeTestNames.has(name))) {
    return res.redirect(`/opd/${id}?msg=invalidTests#clinical-test-orders`);
  }

  await run(
    `INSERT INTO opd_visit_test_records (opd_visit_id, test_names, updated_by, updated_at)
     VALUES (?, ?, ?, CURRENT_TIMESTAMP)
     ON CONFLICT(opd_visit_id) DO UPDATE SET
       test_names = excluded.test_names,
       updated_by = excluded.updated_by,
       updated_at = CURRENT_TIMESTAMP`,
    [id, JSON.stringify(testNames), req.adminUser.email]
  );
  await logActivity(
    '📝 OPD Clinical Tests Saved',
    `Edited by ${req.adminUser.email}. Clinical-record tests for visit #${id}: ${previousTestNames.join(', ') || 'none'} → ${testNames.join(', ')}`,
    'info',
    'opd_visit',
    id,
    req.adminUser.email
  );
  await emitDashboardUpdate();
  res.redirect(`/opd/${id}?msg=recordedTestsSaved#clinical-test-orders`);
});

app.post('/opd/:id/orders/:orderId/tests', async (req, res) => {
  const id = Number(req.params.id);
  const orderId = Number(req.params.orderId);
  const bundle = Number.isInteger(id) && id > 0 ? await getOpdVisitBundle(id) : null;
  const order = bundle?.orders.find((item) => item.id === orderId);
  if (!bundle || bundle.visit.status === 'Cancelled' || !order) {
    return res.redirect(`/opd/${id}?msg=invalidTests#clinical-test-orders`);
  }
  if (order.billing_status !== 'Unpaid' || order.payment_locked ||
      order.samples.length > 0 || order.reports.length > 0) {
    return res.redirect(`/opd/${id}?msg=testsLocked#clinical-test-orders`);
  }

  const submittedNames = Array.isArray(req.body.test_names)
    ? req.body.test_names
    : [req.body.test_names].filter(Boolean);
  const testNames = [...new Set(submittedNames.map((name) => String(name).trim()).filter(Boolean))];
  if (testNames.length === 0 || testNames.length > 25) {
    return res.redirect(`/opd/${id}?msg=invalidTests#clinical-test-orders`);
  }
  const previousTestNames = order.testNames;
  const activeTests = await query(
    `SELECT name FROM lab_tests WHERE active = 1 AND name IN (${testNames.map(() => '?').join(', ')})`,
    testNames
  );
  const activeTestNames = new Set(activeTests.map((test) => test.name));
  if (testNames.some((name) => !previousTestNames.includes(name) && !activeTestNames.has(name))) {
    return res.redirect(`/opd/${id}?msg=invalidTests#clinical-test-orders`);
  }

  const noteParts = String(order.notes || '').split(' | ');
  const additionalNotes = noteParts.slice(1).join(' | ');
  const updatedNotes = [testNames.join(', '), additionalNotes].filter(Boolean).join(' | ');
  await run('UPDATE orders SET notes = ? WHERE id = ? AND opd_visit_id = ?', [updatedNotes, orderId, id]);
  await logActivity(
    '📝 OPD Requested Tests Edited',
    `Edited by ${req.adminUser.email}. Requested tests changed for visit #${id}, order #${orderId}: ${previousTestNames.join(', ')} → ${testNames.join(', ')}`,
    'info',
    'opd_visit',
    id,
    req.adminUser.email
  );
  await emitDashboardUpdate();
  res.redirect(`/opd/${id}?msg=testsUpdated#clinical-test-orders`);
});

app.post('/opd/:id/review', async (req, res) => {
  const id = Number(req.params.id);
  const editMode = req.body.edit_mode === '1';
  const bundle = Number.isInteger(id) && id > 0 ? await getOpdVisitBundle(id) : null;
  const reviewNotes = (req.body.review_notes || '').toString().trim();
  const decision = (req.body.doctor_decision || '').toString().trim();
  const allowedStatus = editMode
    ? bundle?.visit.status === 'Completed'
    : bundle?.visit.status === 'Consultation';
  if (!bundle || !allowedStatus ||
      (!bundle.visit.diagnosis && !bundle.visit.consultation_notes) ||
      (!editMode && !bundle.reportsReady) ||
      !decision || decision.length > 5000 || reviewNotes.length > 10000) {
    const message = bundle && !editMode && !bundle.reportsReady ? 'reportsPending' : 'invalidDecision';
    return res.redirect(`/opd/${id}?msg=${message}#doctor-decision`);
  }
  if (editMode) {
    const changedFields = [
      bundle.visit.review_notes !== (reviewNotes || null) ? 'report review notes' : '',
      bundle.visit.doctor_decision !== decision ? 'doctor decision' : ''
    ].filter(Boolean);
    await run(
      `UPDATE opd_visits
       SET review_notes = ?, doctor_decision = ?, updated_at = CURRENT_TIMESTAMP
       WHERE id = ?`,
      [reviewNotes || null, decision, id]
    );
    await logActivity(
      '📝 OPD Final Decision Edited',
      `Edited by ${req.adminUser.email}. Final decision fields updated for completed visit #${id}: ${changedFields.join(', ') || 'no field values changed'}`,
      'info',
      'opd_visit',
      id,
      req.adminUser.email
    );
    await emitDashboardUpdate();
    return res.redirect(`/opd/${id}?msg=decisionUpdated#doctor-decision`);
  }
  await run(
    `UPDATE opd_visits
     SET review_notes = ?, doctor_decision = ?, status = 'Completed', updated_at = CURRENT_TIMESTAMP
     WHERE id = ?`,
    [reviewNotes || null, decision, id]
  );
  await logActivity('✅ OPD Visit Completed', `Doctor decision recorded for OPD visit #${id}`, 'success', 'opd_visit', id, req.adminUser.email);
  await emitDashboardUpdate();
  res.redirect(`/opd/${id}?msg=visitCompleted#doctor-decision`);
});

// Test Order
app.get('/order/patients/:patientId/opd-orders', async (req, res) => {
  const patientId = Number(req.params.patientId);
  if (!Number.isInteger(patientId) || patientId < 1) {
    return res.status(400).json({ error: 'Invalid patient ID.' });
  }
  const [patient] = await query('SELECT id FROM patients WHERE id = ?', [patientId]);
  if (!patient) return res.status(404).json({ error: 'Patient not found.' });

  const [orders, labTests] = await Promise.all([
    query(`
      SELECT o.*, d.name AS doctor_name, ov.visit_code, ov.visit_date,
        ov.chief_complaint, ov.diagnosis, ov.consultation_notes
      FROM orders o
      LEFT JOIN doctors d ON d.id = o.doctor_id
      LEFT JOIN opd_visits ov ON ov.id = o.opd_visit_id
      WHERE o.patient_id = ? AND o.opd_visit_id IS NOT NULL
        AND COALESCE(o.status, '') != 'Cancelled'
      ORDER BY datetime(o.order_date) DESC, o.id DESC
    `, [patientId]),
    query('SELECT name, price FROM lab_tests')
  ]);
  const priceByName = new Map(labTests.map((test) => [test.name, Number(test.price) || 0]));
  res.json({
    orders: orders.map((order) => {
      const noteParts = String(order.notes || '').split(' | ');
      const testNames = getOrderTestNames(order.notes);
      return {
        ...order,
        test_items: testNames.map((name) => ({ name, price: priceByName.get(name) || 0 })),
        additional_notes: noteParts.slice(1).join(' | ')
      };
    })
  });
});
app.get('/order', async (req, res) => {
  const createdId = Number(req.query.created);
  const [patients, doctors, labTests, createdRows] = await Promise.all([
    query('SELECT * FROM patients ORDER BY name'),
    query('SELECT * FROM doctors ORDER BY name'),
    query('SELECT * FROM lab_tests WHERE active = 1 ORDER BY name'),
    Number.isInteger(createdId) && createdId > 0
      ? query(`
        SELECT o.*, p.name AS patient_name, d.name AS doctor_name
        FROM orders o
        LEFT JOIN patients p ON p.id = o.patient_id
        LEFT JOIN doctors d ON d.id = o.doctor_id
        WHERE o.id = ?
      `, [createdId])
      : Promise.resolve([])
  ]);

  const createdOrder = createdRows[0] || null;
  const createdFromOpd = Boolean(createdOrder?.opd_visit_id);
  res.render('order', {
    patients,
    doctors,
    labTests,
    createdOrder,
    createdFromOpd,
    settled: req.query.settled === '1',
    orderError: req.query.error || ''
  });
});
app.get('/order-dashboard', async (req, res) => {
  const orders = await query(`
    SELECT o.*, p.name as patient_name, p.phone as patient_phone, d.name as doctor_name,
      (SELECT COUNT(*) FROM samples s WHERE s.order_id = o.id) as samples_count
    FROM orders o
    LEFT JOIN patients p ON o.patient_id = p.id
    LEFT JOIN doctors d ON o.doctor_id = d.id
    ORDER BY CASE o.priority
      WHEN 'STAT' THEN 1
      WHEN 'Urgent' THEN 2
      ELSE 3
    END, o.order_date DESC
  `);
  res.render('order-dashboard', { orders });
});

app.get('/orders/:id/bill', async (req, res) => {
  const orderId = Number(req.params.id);
  if (!Number.isInteger(orderId)) return res.status(400).send('Invalid order id');

  const [order] = await query(`
    SELECT o.*, p.name AS patient_name, d.name AS doctor_name
    FROM orders o
    LEFT JOIN patients p ON o.patient_id = p.id
    LEFT JOIN doctors d ON o.doctor_id = d.id
    WHERE o.id = ?
  `, [orderId]);
  if (!order) return res.status(404).send('Order not found');

  const testNames = getOrderTestNames(order.notes);

  let items = [];
  if (testNames.length) {
    const placeholders = testNames.map(() => '?').join(', ');
    const rows = await query(`SELECT name, price FROM lab_tests WHERE name IN (${placeholders})`, testNames);
    const priceByName = new Map(rows.map((r) => [r.name, Number(r.price) || 0]));
    items = testNames.map((name) => ({ name, price: priceByName.get(name) || 0 }));
  }

  const subtotal = items.reduce((sum, item) => sum + item.price, 0);
  const discount = Math.max(0, Math.min(100, Number(order.discount) || 0));
  const discountAmount = Math.round((subtotal * discount) / 100);
  const payableAmount = subtotal - discountAmount;

  res.render('order-bill', { order, items, subtotal, discount, discountAmount, payableAmount });
});

app.post('/order', async (req, res) => {
  const existingOrderIdValue = (req.body.existing_order_id || '').toString().trim();
  const existingOrderId = Number(existingOrderIdValue);
  if (existingOrderIdValue) {
    const patientId = Number(req.body.patient_id);
    const doctorId = Number(req.body.doctor_id);
    const submittedNames = Array.isArray(req.body.test_names)
      ? req.body.test_names
      : [req.body.test_names].filter(Boolean);
    const testNames = [...new Set(submittedNames.map((name) => String(name).trim()).filter(Boolean))];
    const notes = (req.body.notes || '').toString().trim();
    const priority = (req.body.priority || '').toString();
    const billingStatus = (req.body.billing_status || '').toString();
    const paymentMode = (req.body.payment_mode || '').toString();
    const discount = Number(req.body.discount);
    const paymentLocked = req.body.payment_locked === 'on' ? 1 : 0;
    const [existingOrder] = Number.isInteger(existingOrderId) && existingOrderId > 0
      ? await query('SELECT * FROM orders WHERE id = ?', [existingOrderId])
      : [];
    if (!existingOrder || !existingOrder.opd_visit_id ||
        Number(existingOrder.patient_id) !== patientId ||
        existingOrder.billing_status !== 'Unpaid' || existingOrder.payment_locked ||
        existingOrder.status === 'Cancelled') {
      return res.redirect('/order?error=orderUnavailable');
    }

    const existingTestNames = getOrderTestNames(existingOrder.notes);
    const activeTests = testNames.length > 0
      ? await query(`SELECT name FROM lab_tests WHERE active = 1 AND name IN (${testNames.map(() => '?').join(', ')})`, testNames)
      : [];
    const activeTestNames = new Set(activeTests.map((test) => test.name));
    if (!Number.isInteger(patientId) || !Number.isInteger(doctorId) ||
        testNames.length === 0 || testNames.length > 25 ||
        testNames.some((name) => !existingTestNames.includes(name) && !activeTestNames.has(name)) ||
        !['Routine', 'Urgent', 'STAT'].includes(priority) ||
        !['Paid', 'Unpaid'].includes(billingStatus) ||
        !['Cash', 'UPI', 'Card', 'Bank Transfer', 'Insurance', 'Online', 'Other'].includes(paymentMode) ||
        !Number.isInteger(discount) || discount < 0 || discount > 100 || notes.length > 5000) {
      return res.redirect('/order?error=invalidOrder');
    }

    const finalBillingStatus = paymentLocked ? 'Paid' : billingStatus;
    const combinedNotes = [testNames.join(', '), notes].filter(Boolean).join(' | ');
    await run(
      `UPDATE orders
       SET doctor_id = ?, billing_status = ?, payment_mode = ?, discount = ?,
         payment_locked = ?, priority = ?, notes = ?
       WHERE id = ?`,
      [doctorId, finalBillingStatus, paymentMode, discount, paymentLocked, priority, combinedNotes, existingOrderId]
    );
    await logActivity('💳 OPD Test Order Updated', `Order #${existingOrderId} updated for billing`, 'success', 'order', existingOrderId);
    await emitDashboardUpdate();
    res.redirect(`/order?created=${existingOrderId}&updated=1${finalBillingStatus === 'Paid' ? '&settled=1' : ''}`);
    return;
  }

  const { patient_id, doctor_id, notes, priority = 'Routine' } = req.body;
  const billing_status = req.body.billing_status || 'Unpaid';
  let payment_mode = req.body.payment_mode || 'Cash';
  let discount = Number(req.body.discount || 0);
  const payment_locked = req.body.payment_locked === 'on' ? 1 : 0;

  if (payment_locked) {
    payment_mode = payment_mode || 'Cash';
  }

  discount = Number.isFinite(discount) ? Math.max(0, Math.min(100, Math.round(discount))) : 0;
  const testNames = Array.isArray(req.body.test_names)
    ? req.body.test_names
    : [req.body.test_names].filter(Boolean);
  const combinedNotes = [testNames.join(', '), notes].filter(Boolean).join(' | ');

  const orderId = await createOrderRecord({
    patient_id,
    doctor_id,
    billing_status,
    payment_mode,
    discount,
    payment_locked,
    notes: combinedNotes,
    priority
  });

  const [patient] = await query('SELECT name FROM patients WHERE id = ?', [patient_id]);
  const [doctor] = await query('SELECT name FROM doctors WHERE id = ?', [doctor_id]);
  const testList = testNames.join(', ');
  await logActivity('📋 Test Order Created', `Order #${orderId} - Patient: ${patient?.name || '?'}, Doctor: ${doctor?.name || '?'}, Tests: ${testList}`, 'success', 'order', orderId);
  broadcast('activity', createActivity('New test order', `Order #${orderId} created for ${patient?.name || 'patient'} and ${doctor?.name || 'doctor'}.`, 'success'));
  broadcast('order:new', {
    id: orderId,
    patient_name: patient?.name || '',
    doctor_name: doctor?.name || '',
    notes: combinedNotes,
    priority,
    order_date: new Date().toISOString(),
    status: 'Ordered',
    billing_status,
    payment_mode,
    discount,
    payment_locked,
    samples_count: 0
  });
  await emitDashboardUpdate();
  res.redirect(`/order?created=${orderId}`);
});

// Admin Access
app.get('/admin/login', async (req, res) => {
  const [accountCount] = await query('SELECT COUNT(*) AS count FROM admin_users');
  res.render('admin-auth', {
    setup: accountCount.count === 0,
    error: '',
    email: '',
    name: ''
  });
});

app.post('/admin/setup', async (req, res) => {
  const name = (req.body.name || '').toString().trim().slice(0, 120) || null;
  const email = normalizeEmail(req.body.email);
  const password = typeof req.body.password === 'string' ? req.body.password : '';
  const confirmPassword = typeof req.body.confirm_password === 'string' ? req.body.confirm_password : '';
  const [accountCount] = await query('SELECT COUNT(*) AS count FROM admin_users');

  if (accountCount.count > 0) return res.redirect('/admin/login');
  if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) {
    return res.status(400).render('admin-auth', { setup: true, error: 'Enter a valid email address.', email, name: name || '' });
  }
  if (password.length < 12 || password.length > 256) {
    return res.status(400).render('admin-auth', { setup: true, error: 'Choose a password between 12 and 256 characters.', email, name: name || '' });
  }
  if (password !== confirmPassword) {
    return res.status(400).render('admin-auth', { setup: true, error: 'The passwords do not match.', email, name: name || '' });
  }

  try {
    const created = await run(
      `INSERT INTO admin_users (name, email, password_hash)
       SELECT ?, ?, ? WHERE NOT EXISTS (SELECT 1 FROM admin_users)`,
      [name, email, hashPassword(password)]
    );
    if (!created.changes) return res.redirect('/admin/login');
    const [user] = await query('SELECT id, name, email FROM admin_users WHERE id = ?', [created.id]);
    createAdminSession(res, user);
    return res.redirect('/');
  } catch (error) {
    const message = error.code === 'SQLITE_CONSTRAINT' ? 'That admin account could not be created. Check the email and try again.' : 'Admin setup could not be completed.';
    return res.status(400).render('admin-auth', { setup: true, error: message, email, name: name || '' });
  }
});

app.post('/admin/login', async (req, res) => {
  const email = normalizeEmail(req.body.email);
  const password = typeof req.body.password === 'string' ? req.body.password : '';
  const [accountCount] = await query('SELECT COUNT(*) AS count FROM admin_users');
  if (accountCount.count === 0) return res.redirect('/admin/login');

  const [user] = await query('SELECT id, name, email, password_hash, is_active FROM admin_users WHERE email = ?', [email]);
  const validPassword = verifyPassword(password, user?.password_hash || hashPassword('invalid-placeholder-password'));
  if (!user || !user.is_active || !validPassword) {
    return res.status(401).render('admin-auth', {
      setup: false,
      error: 'Email or password is incorrect, or this account is inactive.',
      email
    });
  }

  createAdminSession(res, user);
  return res.redirect('/');
});

app.post('/admin/logout', (req, res) => {
  // Stateless cookies are cleared client-side; existing tokens expire in 8 hours.
  clearAdminSessionCookie(res);
  res.redirect('/admin/login');
});

app.get('/admin', async (req, res) => {
  const [patients, doctors, labTests, inventory, adminUsers, ipdAdmissions, ipdCharts, ipdCharges, ipdPayments, ipdDepartments] = await Promise.all([
    query('SELECT * FROM patients ORDER BY name'),
    query('SELECT * FROM doctors ORDER BY name'),
    query('SELECT * FROM lab_tests WHERE active = 1 ORDER BY name'),
    query('SELECT * FROM inventory ORDER BY updated_at DESC'),
    query('SELECT id, name, email, is_active, created_at FROM admin_users ORDER BY created_at ASC'),
    query(`
      SELECT a.*, p.name AS patient_name, p.phone AS patient_phone, d.name AS doctor_name
      FROM ipd_admissions a
      JOIN patients p ON p.id = a.patient_id
      LEFT JOIN doctors d ON d.id = a.doctor_id
      ORDER BY a.created_at DESC, a.id DESC
    `),
    query(`
      SELECT c.*, a.id AS admission_pk, a.admission_id AS admission_code, p.name AS patient_name, p.phone AS patient_phone, d.name AS doctor_name
      FROM ipd_daily_charts c
      JOIN ipd_admissions a ON a.id = c.admission_id
      JOIN patients p ON p.id = c.patient_id
      LEFT JOIN doctors d ON d.id = c.doctor_id
      ORDER BY c.chart_date DESC, c.created_at DESC, c.id DESC
    `),
    query(`
      SELECT c.*, a.id AS admission_pk, a.admission_id AS admission_code, a.status AS admission_status, a.closed_at, p.name AS patient_name, p.phone AS patient_phone
      FROM ipd_charges c
      JOIN ipd_admissions a ON a.id = c.admission_id
      JOIN patients p ON p.id = a.patient_id
      ORDER BY c.charge_date DESC, c.id DESC
    `),
    query(`
      SELECT pay.*, a.id AS admission_pk, a.admission_id AS admission_code, a.status AS admission_status, a.closed_at, p.name AS patient_name, p.phone AS patient_phone
      FROM ipd_payments pay
      JOIN ipd_admissions a ON a.id = pay.admission_id
      JOIN patients p ON p.id = a.patient_id
      ORDER BY pay.payment_date DESC, pay.id DESC
    `),
    query('SELECT id, name, sort_order FROM ipd_departments ORDER BY sort_order ASC, name COLLATE NOCASE ASC')
  ]);
  const msg = req.query.msg || '';
  res.render('admin', {
    patients,
    doctors,
    labTests,
    inventory,
    adminUsers,
    ipdAdmissions,
    ipdCharts,
    ipdCharges,
    ipdPayments,
    ipdDepartments,
    IPD_WARDS,
    IPD_DEPARTMENTS: ipdDepartments.map((department) => department.name),
    IPD_ORDER_DEPARTMENTS: ['Admission', ...ipdDepartments.map((department) => department.name)],
    generateUHID,
    formatDateTimeLocal: getDateTimeLocalInputValue,
    currentDateTimeLocal: getDateTimeLocalInputValue(new Date()),
    currentDate: getLocalDateInputValue(),
    currentUser: req.adminUser,
    msg
  });
});

// Patient EMR / profile view including Biobank registry
app.get('/patient/:id', async (req, res) => {
  const patientId = req.params.id;
  const [patient] = await query('SELECT * FROM patients WHERE id = ?', [patientId]);
  if (!patient) return res.status(404).send('Patient not found');

  const [biobankEntries, orders, samples, results, ipdAdmissions] = await Promise.all([
    query('SELECT * FROM biobank_registry WHERE patient_id = ? ORDER BY created_at DESC', [patientId]),
    query('SELECT o.* FROM orders o WHERE o.patient_id = ? ORDER BY o.order_date DESC LIMIT 10', [patientId]),
    query('SELECT s.* FROM samples s JOIN orders o ON s.order_id = o.id WHERE o.patient_id = ? ORDER BY s.created_at DESC LIMIT 10', [patientId]),
    query('SELECT r.* FROM results r JOIN samples s ON r.sample_id = s.id JOIN orders o ON s.order_id = o.id WHERE o.patient_id = ? ORDER BY r.created_at DESC LIMIT 10', [patientId]),
    query('SELECT * FROM ipd_admissions WHERE patient_id = ? ORDER BY created_at DESC LIMIT 20', [patientId])
  ]);

  res.render('patient', { patient, biobankEntries, orders, samples, results, ipdAdmissions, generateUHID });
});

// Biobank API
app.get('/api/biobank', async (req, res) => {
  try {
    const { patient_id, sample_id } = req.query;
    let rows;
    if (patient_id) {
      rows = await query('SELECT * FROM biobank_registry WHERE patient_id = ? ORDER BY created_at DESC', [patient_id]);
    } else if (sample_id) {
      rows = await query('SELECT * FROM biobank_registry WHERE sample_id = ? ORDER BY created_at DESC', [sample_id]);
    } else {
      rows = await query('SELECT * FROM biobank_registry ORDER BY created_at DESC LIMIT 200');
    }
    res.json({ ok: true, data: rows });
  } catch (err) {
    console.error('Biobank API error', err);
    res.status(500).json({ ok: false, error: 'Internal error' });
  }
});

app.get('/api/biobank/:id', async (req, res) => {
  try {
    const [row] = await query('SELECT * FROM biobank_registry WHERE id = ?', [req.params.id]);
    if (!row) return res.status(404).json({ ok: false, error: 'Not found' });
    res.json({ ok: true, data: row });
  } catch (err) {
    console.error('Biobank API error', err);
    res.status(500).json({ ok: false, error: 'Internal error' });
  }
});

// Manual trigger to run biobank checks (admin use)
app.get('/admin/biobank/check', async (req, res) => {
  try {
    // reuse scheduled logic: find expiring and low viability items
    const expiring = await query("SELECT * FROM biobank_registry WHERE expiry_date IS NOT NULL AND date(expiry_date) <= date('now','+30 days') AND (notified_at IS NULL)");
    const low = await query('SELECT * FROM biobank_registry WHERE viability_percent IS NOT NULL AND viability_percent < 70 AND (notified_at IS NULL)');
    for (const row of [...expiring, ...low]) {
      const message = row.expiry_date ? `Biobank sample ${row.sample_id} for patient ${row.patient_id} is expiring on ${row.expiry_date}` : `Biobank sample ${row.sample_id} has low viability ${row.viability_percent}%`;
      await logActivity('⚠️ Biobank Check', message, 'warning', 'biobank', row.id);
      broadcast('biobank:alert', { id: row.id, message, timestamp: Date.now() });
      await run('UPDATE biobank_registry SET notified_at = CURRENT_TIMESTAMP WHERE id = ?', [row.id]);
      if (mailTransporter) {
        await sendAlertEmail('Biobank Alert', message);
      }
    }
    res.redirect('/admin?msg=biobank_check');
  } catch (err) {
    console.error('Manual biobank check failed', err);
    res.redirect('/admin?msg=biobank_check_failed');
  }
});

// Renew biobank expiry (extend by days or set explicit date)
app.post('/biobank/renew', async (req, res) => {
  try {
    const { id, extend_days, new_date } = req.body;
    if (!id) return res.status(400).send('Missing id');
    if (new_date) {
      await run('UPDATE biobank_registry SET expiry_date = ?, notified_at = NULL WHERE id = ?', [new_date, id]);
    } else if (extend_days) {
      // compute new expiry by adding days to existing expiry or today
      const rows = await query('SELECT expiry_date FROM biobank_registry WHERE id = ?', [id]);
      const base = rows[0] && rows[0].expiry_date ? `date('${rows[0].expiry_date}', '+${extend_days} days')` : `date('now', '+${extend_days} days')`;
      // sqlite: use a direct update with date() expression
      await run(`UPDATE biobank_registry SET expiry_date = ${base}, notified_at = NULL WHERE id = ?`, [id]);
    }
    const [row] = await query('SELECT * FROM biobank_registry WHERE id = ?', [id]);
    await logActivity('🔁 Biobank Renewed', `Biobank ${row.sample_id} renewed until ${row.expiry_date || 'unknown'}`, 'success', 'biobank', id);
    broadcast('biobank:update', { id, sample_id: row.sample_id });
    res.redirect('back');
  } catch (err) {
    console.error('Biobank renew failed', err);
    res.redirect('back');
  }
});

app.post('/admin', async (req, res) => {
  const { action } = req.body;

  if (action === 'createPatient') return res.redirect('/registration');

  if (action === 'createAdminUser') {
    const name = (req.body.name || '').toString().trim().slice(0, 120) || null;
    const email = normalizeEmail(req.body.email);
    const password = typeof req.body.password === 'string' ? req.body.password : '';
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) || password.length < 12 || password.length > 256) {
      return res.redirect('/admin?msg=invalidAdminUser');
    }
    try {
      await run('INSERT INTO admin_users (name, email, password_hash) VALUES (?, ?, ?)', [name, email, hashPassword(password)]);
    } catch (error) {
      return res.redirect(`/admin?msg=${error.code === 'SQLITE_CONSTRAINT' ? 'duplicateAdminUser' : 'adminUserFailed'}`);
    }
  }

  if (action === 'updateAdminUser') {
    const adminUserId = Number(req.body.admin_user_id);
    const name = (req.body.name || '').toString().trim().slice(0, 120) || null;
    const email = normalizeEmail(req.body.email);
    const password = typeof req.body.password === 'string' ? req.body.password : '';
    if (!Number.isInteger(adminUserId) || !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) || (password && (password.length < 12 || password.length > 256))) {
      return res.redirect('/admin?msg=invalidAdminUser');
    }
    try {
      if (password) {
        await run('UPDATE admin_users SET name = ?, email = ?, password_hash = ? WHERE id = ?', [name, email, hashPassword(password), adminUserId]);
      } else {
        await run('UPDATE admin_users SET name = ?, email = ? WHERE id = ?', [name, email, adminUserId]);
      }
    } catch (error) {
      return res.redirect(`/admin?msg=${error.code === 'SQLITE_CONSTRAINT' ? 'duplicateAdminUser' : 'adminUserFailed'}`);
    }
  }

  if (action === 'toggleAdminUser') {
    const adminUserId = Number(req.body.admin_user_id);
    const [target] = await query('SELECT id, is_active FROM admin_users WHERE id = ?', [adminUserId]);
    if (!target || target.id === req.adminUser.id) return res.redirect('/admin?msg=adminUserProtected');
    if (target.is_active) {
      const [activeCount] = await query('SELECT COUNT(*) AS count FROM admin_users WHERE is_active = 1');
      if (activeCount.count <= 1) return res.redirect('/admin?msg=lastAdminProtected');
    }
    await run('UPDATE admin_users SET is_active = ? WHERE id = ?', [target.is_active ? 0 : 1, adminUserId]);
  }

  if (action === 'deleteAdminUser') {
    const adminUserId = Number(req.body.admin_user_id);
    const [target] = await query('SELECT id, is_active FROM admin_users WHERE id = ?', [adminUserId]);
    if (!target || target.id === req.adminUser.id) return res.redirect('/admin?msg=adminUserProtected');
    if (target.is_active) {
      const [activeCount] = await query('SELECT COUNT(*) AS count FROM admin_users WHERE is_active = 1');
      if (activeCount.count <= 1) return res.redirect('/admin?msg=lastAdminProtected');
    }
    await run('DELETE FROM admin_users WHERE id = ?', [adminUserId]);
  }

  if (action === 'createLabTest') {
    const { name, price, description } = req.body;
    await run(
      'INSERT INTO lab_tests (name, price, description) VALUES (?, ?, ?)',
      [name.trim(), normalizePrice(price), (description || '').trim()]
    );
  }

  if (action === 'createDoctor') {
    const { name, specialty, phone, email } = req.body;
    await run(
      'INSERT INTO doctors (name, specialty, phone, email) VALUES (?, ?, ?, ?)',
      [name.trim(), specialty.trim(), (phone || '').trim(), (email || '').trim()]
    );
  }

  if (action === 'createInventory') {
    const { item_name, category, quantity, unit, alert_level, supplier, location } = req.body;
    const expiryDate = String(req.body.expiry_date || '').trim();
    if (expiryDate && !isValidDateInput(expiryDate)) return res.status(400).send('Enter a valid expiry date');
    await run(
      'INSERT INTO inventory (item_name, category, quantity, unit, alert_level, supplier, location, expiry_date) VALUES (?, ?, ?, ?, ?, ?, ?, ?)',
      [item_name.trim(), category.trim(), normalizeNumber(quantity), unit.trim(), normalizeNumber(alert_level), supplier.trim(), location.trim(), expiryDate || null]
    );
    await emitDashboardUpdate();
  }

  if (action === 'createIpdDepartment') {
    const name = (req.body.department_name || '').toString().trim();
    if (!name || name.length > 100) return res.redirect('/admin?msg=invalidIpdDepartment#ipd-department-admin-controls');
    try {
      await run(
        'INSERT INTO ipd_departments (name, sort_order) VALUES (?, COALESCE((SELECT MAX(sort_order) + 10 FROM ipd_departments), 10))',
        [name]
      );
    } catch (error) {
      if (error.code === 'SQLITE_CONSTRAINT') return res.redirect('/admin?msg=duplicateIpdDepartment#ipd-department-admin-controls');
      throw error;
    }
    await logActivity('🏥 IPD Department Added', `${name} added to IPD departments`, 'success', 'ipd_department', null, req.adminUser.email);
  }

  if (action === 'updateIpdDepartment') {
    const departmentId = Number(req.body.department_id);
    const name = (req.body.department_name || '').toString().trim();
    if (!Number.isInteger(departmentId) || !name || name.length > 100) {
      return res.redirect('/admin?msg=invalidIpdDepartment#ipd-department-admin-controls');
    }
    const [department] = await query('SELECT id, name FROM ipd_departments WHERE id = ?', [departmentId]);
    if (!department) return res.redirect('/admin?msg=invalidIpdDepartment#ipd-department-admin-controls');
    try {
      await run('UPDATE ipd_departments SET name = ? WHERE id = ?', [name, departmentId]);
    } catch (error) {
      if (error.code === 'SQLITE_CONSTRAINT') return res.redirect('/admin?msg=duplicateIpdDepartment#ipd-department-admin-controls');
      throw error;
    }
    await run('UPDATE ipd_daily_charts SET department = ? WHERE department = ? COLLATE NOCASE', [name, department.name]);
    await run(
      `UPDATE ipd_charges SET department = ?
       WHERE department = ? COLLATE NOCASE
         AND admission_id IN (
           SELECT id FROM ipd_admissions
           WHERE closed_at IS NULL AND discharged_at IS NULL AND status NOT IN ('Discharged', 'Closed')
         )`,
      [name, department.name]
    );
    await logActivity('🏥 IPD Department Updated', `${department.name} renamed to ${name}; linked charts and open-admission charges were updated`, 'info', 'ipd_department', departmentId, req.adminUser.email);
  }

  if (action === 'deleteIpdDepartment') {
    const departmentId = Number(req.body.department_id);
    if (!Number.isInteger(departmentId)) return res.redirect('/admin?msg=invalidIpdDepartment#ipd-department-admin-controls');
    const [department] = await query('SELECT id, name FROM ipd_departments WHERE id = ?', [departmentId]);
    if (!department) return res.redirect('/admin?msg=invalidIpdDepartment#ipd-department-admin-controls');
    await run('DELETE FROM ipd_departments WHERE id = ?', [departmentId]);
    await logActivity('🗑️ IPD Department Removed', `${department.name} removed from selectable IPD departments; historical records were preserved`, 'warning', 'ipd_department', departmentId, req.adminUser.email);
  }

  if (action === 'createIpdAdmission') {
    const patientId = Number(req.body.patient_id);
    const doctorId = req.body.doctor_id ? Number(req.body.doctor_id) : null;
    const admissionType = (req.body.admission_type || '').toString().trim();
    const admissionDateValue = (req.body.admission_date || '').toString().trim();
    const ward = (req.body.ward || '').toString().trim() || null;
    const bedNumber = (req.body.bed_number || '').toString().trim() || null;
    const chiefComplaint = (req.body.chief_complaint || '').toString().trim() || null;
    const admissionDate = new Date(admissionDateValue);

    if (!Number.isInteger(patientId) || !['Planned', 'Emergency', 'Transfer'].includes(admissionType) ||
        !isValidIpdDateTimeLocal(admissionDateValue) ||
        (ward && !IPD_WARDS.includes(ward)) ||
        (ward && ward.length > 100) || (bedNumber && bedNumber.length > 100) ||
        (bedNumber && (!ward || !/^Bed (0[1-9]|[1-9]\d|100)$/.test(bedNumber))) ||
        (chiefComplaint && chiefComplaint.length > 5000) ||
        (req.body.doctor_id && !Number.isInteger(doctorId))) {
      return res.redirect('/admin?msg=invalidIpdAdmission');
    }

    const [patient] = await query('SELECT id FROM patients WHERE id = ?', [patientId]);
    const [doctor] = doctorId ? await query('SELECT id FROM doctors WHERE id = ?', [doctorId]) : [null];
    if (!patient || (doctorId && !doctor)) return res.redirect('/admin?msg=invalidIpdAdmission');

    const created = await run(
      `INSERT INTO ipd_admissions (patient_id, doctor_id, admission_date, admission_type, ward, bed_number, status, chief_complaint, updated_at)
       VALUES (?, ?, ?, ?, ?, ?, 'Registered', ?, CURRENT_TIMESTAMP)`,
      [patientId, doctorId, admissionDate.toISOString(), admissionType, ward, bedNumber, chiefComplaint]
    );
    const admissionCode = generateAdmissionId(created.id, admissionDate);
    await run(
      'UPDATE ipd_admissions SET uhid = ?, admission_id = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
      [generateUHID(patientId), admissionCode, created.id]
    );
    await logActivity('🏥 IPD Admission Created', `${admissionCode} created for patient #${patientId}`, 'success', 'ipd_admission', created.id, req.adminUser?.email);
    await emitDashboardUpdate();
  }

  if (action === 'updateIpdAdmission') {
    const admissionId = Number(req.body.admission_id);
    const doctorId = req.body.doctor_id ? Number(req.body.doctor_id) : null;
    const admissionType = (req.body.admission_type || '').toString().trim();
    const admissionDateValue = (req.body.admission_date || '').toString().trim();
    const ward = (req.body.ward || '').toString().trim() || null;
    const bedNumber = (req.body.bed_number || '').toString().trim() || null;
    const chiefComplaint = (req.body.chief_complaint || '').toString().trim() || null;
    const doctorAssessment = (req.body.doctor_assessment || '').toString().trim() || null;
    const treatmentPlan = (req.body.treatment_plan || '').toString().trim() || null;
    const dischargeSummary = (req.body.discharge_summary || '').toString().trim() || null;
    const finalInvoiceNo = (req.body.final_invoice_no || '').toString().trim() || null;
    const discountAmount = Number(req.body.discount_amount || 0);
    const tpaAmount = Number(req.body.tpa_amount || 0);
    const admissionDate = new Date(admissionDateValue);
    const [existingAdmission] = Number.isInteger(admissionId)
      ? await query('SELECT id, admission_type, status, closed_at FROM ipd_admissions WHERE id = ?', [admissionId])
      : [];

    if (!existingAdmission ||
        (!['Planned', 'Emergency', 'Transfer'].includes(admissionType) && admissionType !== existingAdmission.admission_type) ||
        !isValidIpdDateTimeLocal(admissionDateValue) ||
        (ward && ward.length > 100) || (bedNumber && bedNumber.length > 100) ||
        (bedNumber && !ward) || (chiefComplaint && chiefComplaint.length > 5000) ||
        (doctorAssessment && doctorAssessment.length > 10000) || (treatmentPlan && treatmentPlan.length > 10000) ||
        (dischargeSummary && dischargeSummary.length > 10000) || (finalInvoiceNo && finalInvoiceNo.length > 100) ||
        !Number.isFinite(discountAmount) || discountAmount < 0 || !Number.isFinite(tpaAmount) || tpaAmount < 0 ||
        (req.body.doctor_id && !Number.isInteger(doctorId))) {
      return res.redirect('/admin?msg=invalidIpdAdmission');
    }

    const [doctor] = doctorId ? await query('SELECT id FROM doctors WHERE id = ?', [doctorId]) : [null];
    if (doctorId && !doctor) {
      return res.redirect('/admin?msg=invalidIpdAdmission');
    }

    await run(
      `UPDATE ipd_admissions
       SET doctor_id = ?, admission_date = ?, admission_type = ?, ward = ?, bed_number = ?,
           chief_complaint = ?, doctor_assessment = ?, treatment_plan = ?, discharge_summary = ?,
           final_invoice_no = ?, discount_amount = ?, tpa_amount = ?,
           updated_at = CURRENT_TIMESTAMP
       WHERE id = ?`,
      [doctorId, admissionDate.toISOString(), admissionType, ward, bedNumber, chiefComplaint, doctorAssessment, treatmentPlan, dischargeSummary, finalInvoiceNo, discountAmount, tpaAmount, admissionId]
    );
    await refreshIpdPaymentState(admissionId, existingAdmission.status);
    await logActivity('✏️ IPD Admission Updated', `Admission #${admissionId} updated from Admin Access`, 'info', 'ipd_admission', admissionId, req.adminUser?.email);
    await emitDashboardUpdate();
  }

  if (action === 'deleteIpdAdmission') {
    const admissionId = Number(req.body.admission_id);
    if (!Number.isInteger(admissionId)) return res.redirect('/admin?msg=invalidIpdAdmission');

    const [admission] = await query('SELECT admission_id FROM ipd_admissions WHERE id = ?', [admissionId]);
    if (!admission) return res.redirect('/admin?msg=invalidIpdAdmission');
    const reportFiles = await query('SELECT report_pdf FROM ipd_charges WHERE admission_id = ? AND report_pdf IS NOT NULL', [admissionId]);
    await run('DELETE FROM ipd_daily_charts WHERE admission_id = ?', [admissionId]);
    await run('DELETE FROM ipd_payments WHERE admission_id = ?', [admissionId]);
    await run('DELETE FROM ipd_charges WHERE admission_id = ?', [admissionId]);
    await run('DELETE FROM ipd_admissions WHERE id = ?', [admissionId]);

    let reportCleanupFailed = false;
    for (const { report_pdf: reportFile } of reportFiles) {
      const reportPath = path.join(ipdReportDir, path.basename(reportFile));
      try {
        await fs.promises.unlink(reportPath);
      } catch (error) {
        if (error.code !== 'ENOENT') {
          reportCleanupFailed = true;
          console.error(`Failed to remove IPD report ${path.basename(reportFile)} after deleting admission #${admissionId}:`, error);
        }
      }
    }
    await logActivity('🗑️ IPD Admission Deleted', `${admission.admission_id || `Admission #${admissionId}`} and its linked workflow records were deleted`, 'warning', 'ipd_admission', admissionId, req.adminUser?.email);
    await emitDashboardUpdate();
    if (reportCleanupFailed) return res.redirect('/admin?msg=ipdReportCleanupFailed');
  }

  if (action === 'createIpdChart' || action === 'updateIpdChart') {
    const chart = getIpdChartInput(req.body);
    const chartId = action === 'updateIpdChart' ? Number(req.body.chart_id) : null;
    const doctorId = req.body.doctor_id ? Number(req.body.doctor_id) : null;
    if (chart.error || (req.body.doctor_id && !Number.isInteger(doctorId)) ||
        (action === 'updateIpdChart' && !Number.isInteger(chartId))) {
      return res.redirect('/admin?msg=invalidIpdChart');
    }

    const [existingChart] = chartId
      ? await query('SELECT admission_id, patient_id FROM ipd_daily_charts WHERE id = ?', [chartId])
      : [];
    if (chartId && !existingChart) return res.redirect('/admin?msg=invalidIpdChart');
    const admissionId = existingChart ? existingChart.admission_id : Number(req.body.admission_id);
    if (!Number.isInteger(admissionId)) return res.redirect('/admin?msg=invalidIpdChart');
    const [admission] = await query('SELECT id, patient_id FROM ipd_admissions WHERE id = ?', [admissionId]);
    const [doctor] = doctorId ? await query('SELECT id FROM doctors WHERE id = ?', [doctorId]) : [null];
    if (!admission || (doctorId && !doctor)) return res.redirect('/admin?msg=invalidIpdChart');

    const values = [
      chart.chartDate,
      chart.department,
      doctorId,
      chart.temperature,
      chart.pulse,
      chart.bloodPressure,
      chart.respiratoryRate,
      chart.spo2,
      chart.progressNotes,
      chart.plan
    ];
    if (existingChart) {
      await run(
        `UPDATE ipd_daily_charts
         SET chart_date = ?, department = ?, doctor_id = ?, temperature_c = ?, pulse_bpm = ?, blood_pressure = ?,
             respiratory_rate = ?, spo2_percent = ?, progress_notes = ?, plan = ?
         WHERE id = ? AND admission_id = ?`,
        [...values, chartId, admissionId]
      );
    } else {
      const created = await run(
        `INSERT INTO ipd_daily_charts
         (admission_id, patient_id, chart_date, department, doctor_id, temperature_c, pulse_bpm, blood_pressure, respiratory_rate, spo2_percent, progress_notes, plan, charted_by)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
        [
          admissionId,
          admission.patient_id,
          ...values,
          (req.adminUser.name || '').trim() || req.adminUser.email
        ]
      );
      await logActivity('🩺 Daily IPD Chart Added', `${chart.department} chart recorded for admission #${admissionId} on ${chart.chartDate}`, 'info', 'ipd_daily_chart', created.id, req.adminUser.email);
    }
    if (existingChart) {
      await logActivity('✏️ Daily IPD Chart Updated', `Daily chart #${chartId} updated from Admin Access`, 'info', 'ipd_daily_chart', chartId, req.adminUser.email);
    }
  }

  if (action === 'deleteIpdChart') {
    const chartId = Number(req.body.chart_id);
    if (!Number.isInteger(chartId)) return res.redirect('/admin?msg=invalidIpdChart');
    const [chart] = await query('SELECT id FROM ipd_daily_charts WHERE id = ?', [chartId]);
    if (!chart) return res.redirect('/admin?msg=invalidIpdChart');
    await run('DELETE FROM ipd_daily_charts WHERE id = ?', [chartId]);
    await logActivity('🗑️ Daily IPD Chart Deleted', `Daily chart #${chartId} deleted from Admin Access`, 'warning', 'ipd_daily_chart', chartId, req.adminUser.email);
  }

  if (action === 'createIpdCharge' || action === 'updateIpdCharge') {
    const isChargeUpdate = action === 'updateIpdCharge';
    const chargeId = isChargeUpdate ? Number(req.body.charge_id) : null;
    const department = (req.body.department || '').toString().trim();
    const serviceName = (req.body.service_name || '').toString().trim();
    const description = (req.body.description || '').toString().trim() || null;
    const amount = Number(req.body.amount);
    const status = (req.body.status || 'Pending').toString().trim();
    const chargeDateValue = (req.body.charge_date || '').toString().trim();
    const chargeDate = isValidIpdDateTimeLocal(chargeDateValue) ? new Date(chargeDateValue) : null;
    if ((isChargeUpdate && !Number.isInteger(chargeId)) || !department || department.length > 100 ||
        !serviceName || serviceName.length > 200 || (description && description.length > 5000) ||
        !Number.isFinite(amount) || amount < 0 ||
        !['Pending', 'Posted', 'Verified', 'Cancelled'].includes(status) || !chargeDate) {
      return res.redirect('/admin?msg=invalidIpdCharge');
    }

    const [existingCharge] = isChargeUpdate
      ? await query('SELECT admission_id FROM ipd_charges WHERE id = ?', [chargeId])
      : [];
    if (isChargeUpdate && !existingCharge) return res.redirect('/admin?msg=invalidIpdCharge');
    const admissionId = existingCharge ? existingCharge.admission_id : Number(req.body.admission_id);
    if (!Number.isInteger(admissionId)) return res.redirect('/admin?msg=invalidIpdCharge');
    const [admission] = await query('SELECT id, status, closed_at, discharged_at FROM ipd_admissions WHERE id = ?', [admissionId]);
    if (!admission) return res.redirect('/admin?msg=invalidIpdCharge');
    if (isClosedIpdAdmission(admission)) return res.redirect('/admin?msg=ipdClosedRecordProtected');

    const verifiedAt = status === 'Verified' ? new Date().toISOString() : null;
    if (isChargeUpdate) {
      await run(
        `UPDATE ipd_charges
         SET department = ?, service_name = ?, description = ?, amount = ?, status = ?, charge_date = ?, verified_at = ?
         WHERE id = ? AND admission_id = ?`,
        [department, serviceName, description, amount, status, chargeDate.toISOString(), verifiedAt, chargeId, admissionId]
      );
      await logActivity('✏️ IPD Order Updated', `${department}: ${serviceName} updated from Admin Access`, 'info', 'ipd_admission', admissionId, req.adminUser.email);
    } else {
      await run(
        `INSERT INTO ipd_charges (admission_id, department, service_name, description, amount, status, charge_date, posted_by, verified_at)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)`,
        [admissionId, department, serviceName, description, amount, status, chargeDate.toISOString(), req.adminUser.name || req.adminUser.email, verifiedAt]
      );
      await logActivity('📋 IPD Order Added', `${department}: ${serviceName} added to admission #${admissionId}`, 'info', 'ipd_admission', admissionId, req.adminUser.email);
    }
    await refreshIpdChargeStage(admissionId);
    await emitDashboardUpdate();
  }

  if (action === 'deleteIpdCharge') {
    const chargeId = Number(req.body.charge_id);
    if (!Number.isInteger(chargeId)) return res.redirect('/admin?msg=invalidIpdCharge');
    const [charge] = await query('SELECT id, admission_id, report_pdf FROM ipd_charges WHERE id = ?', [chargeId]);
    if (!charge) return res.redirect('/admin?msg=invalidIpdCharge');
    const [admission] = await query('SELECT status, closed_at, discharged_at FROM ipd_admissions WHERE id = ?', [charge.admission_id]);
    if (isClosedIpdAdmission(admission)) return res.redirect('/admin?msg=ipdClosedRecordProtected');
    await run('DELETE FROM ipd_charges WHERE id = ?', [chargeId]);
    let reportCleanupFailed = false;
    if (charge.report_pdf) {
      const reportPath = path.join(ipdReportDir, path.basename(charge.report_pdf));
      try {
        await fs.promises.unlink(reportPath);
      } catch (error) {
        if (error.code !== 'ENOENT') {
          reportCleanupFailed = true;
          console.error(`Failed to remove IPD report after deleting charge #${chargeId}:`, error);
        }
      }
    }
    await refreshIpdChargeStage(charge.admission_id);
    await emitDashboardUpdate();
    await logActivity('🗑️ IPD Charge Deleted', `Charge #${chargeId} deleted from Admin Access`, 'warning', 'ipd_admission', charge.admission_id, req.adminUser.email);
    if (reportCleanupFailed) return res.redirect('/admin?msg=ipdReportCleanupFailed');
  }

  if (action === 'createIpdPayment' || action === 'updateIpdPayment') {
    const isPaymentUpdate = action === 'updateIpdPayment';
    const paymentId = isPaymentUpdate ? Number(req.body.payment_id) : null;
    const paymentType = (req.body.payment_type || '').toString().trim();
    const amount = Number(req.body.amount);
    const paymentMode = (req.body.payment_mode || '').toString().trim();
    const reference = (req.body.reference || '').toString().trim() || null;
    const paymentDateValue = (req.body.payment_date || '').toString().trim();
    const paymentDate = isValidIpdDateTimeLocal(paymentDateValue) ? new Date(paymentDateValue) : null;
    if ((isPaymentUpdate && !Number.isInteger(paymentId)) ||
        !['Advance', 'Settlement', 'TPA', 'Refund'].includes(paymentType) ||
        !Number.isFinite(amount) || amount <= 0 || !paymentMode || paymentMode.length > 60 ||
        (reference && reference.length > 500) || !paymentDate) {
      return res.redirect('/admin?msg=invalidIpdPayment');
    }

    const [existingPayment] = isPaymentUpdate
      ? await query(`
        SELECT pay.id, pay.admission_id, a.status, a.closed_at, a.discharged_at
        FROM ipd_payments pay JOIN ipd_admissions a ON a.id = pay.admission_id
        WHERE pay.id = ?
      `, [paymentId])
      : [];
    if (isPaymentUpdate && !existingPayment) return res.redirect('/admin?msg=invalidIpdPayment');
    const admissionId = existingPayment ? existingPayment.admission_id : Number(req.body.admission_id);
    if (!Number.isInteger(admissionId)) return res.redirect('/admin?msg=invalidIpdPayment');
    const [admission] = existingPayment
      ? [existingPayment]
      : await query('SELECT id, status, closed_at, discharged_at FROM ipd_admissions WHERE id = ?', [admissionId]);
    if (!admission) return res.redirect('/admin?msg=invalidIpdPayment');
    if (isClosedIpdAdmission(admission)) return res.redirect('/admin?msg=ipdClosedRecordProtected');
    const previousStatus = admission.status;

    if (isPaymentUpdate) {
      await run(
        `UPDATE ipd_payments
         SET payment_type = ?, amount = ?, payment_mode = ?, reference = ?, notes = ?, payment_date = ?
         WHERE id = ? AND admission_id = ?`,
        [paymentType, amount, paymentMode, reference, reference, paymentDate.toISOString(), paymentId, admissionId]
      );
      await logActivity('✏️ IPD Payment Updated', `Payment #${paymentId} updated from Admin Access`, 'info', 'ipd_admission', admissionId, req.adminUser.email);
    } else {
      await run(
        `INSERT INTO ipd_payments (admission_id, payment_type, amount, payment_mode, reference, notes, recorded_by, payment_date)
         VALUES (?, ?, ?, ?, ?, ?, ?, ?)`,
        [admissionId, paymentType, amount, paymentMode, reference, reference, (req.adminUser.name || '').trim() || 'Administrator', paymentDate.toISOString()]
      );
      await logActivity('💳 IPD Payment Recorded', `${paymentType} ${amount} recorded for admission #${admissionId}`, 'success', 'ipd_admission', admissionId, req.adminUser.email);
    }
    await refreshIpdPaymentState(admissionId, previousStatus);
    await emitDashboardUpdate();
  }

  if (action === 'deleteIpdPayment') {
    const paymentId = Number(req.body.payment_id);
    if (!Number.isInteger(paymentId)) return res.redirect('/admin?msg=invalidIpdPayment');
    const [payment] = await query(`
      SELECT pay.id, pay.admission_id, a.status, a.closed_at, a.discharged_at
      FROM ipd_payments pay JOIN ipd_admissions a ON a.id = pay.admission_id
      WHERE pay.id = ?
    `, [paymentId]);
    if (!payment) return res.redirect('/admin?msg=invalidIpdPayment');
    if (isClosedIpdAdmission(payment)) return res.redirect('/admin?msg=ipdClosedRecordProtected');
    await run('DELETE FROM ipd_payments WHERE id = ?', [paymentId]);
    await refreshIpdPaymentState(payment.admission_id, payment.status);
    await emitDashboardUpdate();
    await logActivity('🗑️ IPD Payment Deleted', `Payment #${paymentId} deleted from Admin Access`, 'warning', 'ipd_admission', payment.admission_id, req.adminUser.email);
  }

  if (action === 'updateLabTest') {
    const { lab_test_id, name, price, description } = req.body;
    await run(
      'UPDATE lab_tests SET name = ?, price = ?, description = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
      [name.trim(), normalizePrice(price), (description || '').trim(), lab_test_id]
    );
  }

  if (action === 'updatePatient') {
    const { patient_id, name, dob, gender, phone, email } = req.body;
    await run(
      'UPDATE patients SET name = ?, dob = ?, gender = ?, phone = ?, email = ? WHERE id = ?',
      [name.trim(), dob, gender, (phone || '').trim(), (email || '').trim(), patient_id]
    );
  }

  if (action === 'updateDoctor') {
    const { doctor_id, name, specialty, phone, email } = req.body;
    await run(
      'UPDATE doctors SET name = ?, specialty = ?, phone = ?, email = ? WHERE id = ?',
      [name.trim(), specialty.trim(), (phone || '').trim(), (email || '').trim(), doctor_id]
    );
  }

  if (action === 'updateInventory') {
    const { inventory_id, item_name, category, quantity, unit, alert_level, supplier, location } = req.body;
    const expiryDate = String(req.body.expiry_date || '').trim();
    if (expiryDate && !isValidDateInput(expiryDate)) return res.status(400).send('Enter a valid expiry date');
    await run(
      'UPDATE inventory SET item_name = ?, category = ?, quantity = ?, unit = ?, alert_level = ?, supplier = ?, location = ?, expiry_date = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
      [item_name.trim(), category.trim(), normalizeNumber(quantity), unit.trim(), normalizeNumber(alert_level), supplier.trim(), location.trim(), expiryDate || null, inventory_id]
    );
    await emitDashboardUpdate();
  }

  if (action === 'deleteLabTest') {
    await run('DELETE FROM lab_tests WHERE id = ?', [req.body.lab_test_id]);
  }

  if (action === 'deletePatient') {
    await deletePatientCascade(req.body.patient_id);
  }

  if (action === 'deleteDoctor') {
    await deleteDoctorCascade(req.body.doctor_id);
  }

  if (action === 'deleteInventory') {
    await run('DELETE FROM inventory WHERE id = ?', [req.body.inventory_id]);
    await emitDashboardUpdate();
  }

  // Biobank registry management
  if (action === 'createBiobank') {
    const { patient_id, sample_id, collection_date, storage_location, viability_percent, expiry_date, status, notes } = req.body;
    const created = await run(
      `INSERT INTO biobank_registry (patient_id, sample_id, collection_date, storage_location, viability_percent, expiry_date, status, notes) VALUES (?, ?, ?, ?, ?, ?, ?, ?)`,
      [patient_id, sample_id.trim(), collection_date || null, (storage_location || '').trim(), normalizeNumber(viability_percent), expiry_date || null, status || 'Active', (notes || '').trim()]
    );
    const biobankId = created.id;
    // auto-link to samples with matching sample_code
    if (biobankId && sample_id) {
      await run('UPDATE samples SET biobank_id = ? WHERE sample_code = ?', [biobankId, sample_id.trim()]);
      await logActivity('🔗 Biobank Linked', `Biobank entry ${sample_id.trim()} linked to samples (biobank_id=${biobankId})`, 'info', 'biobank', biobankId);
      broadcast('biobank:update', { id: biobankId, sample_id: sample_id.trim(), patient_id });
    }
  }

  if (action === 'updateBiobank') {
    const { biobank_id, sample_id, collection_date, storage_location, viability_percent, expiry_date, status, notes } = req.body;
    await run(
      `UPDATE biobank_registry SET sample_id = ?, collection_date = ?, storage_location = ?, viability_percent = ?, expiry_date = ?, status = ?, notes = ?, created_at = created_at WHERE id = ?`,
      [sample_id.trim(), collection_date || null, (storage_location || '').trim(), normalizeNumber(viability_percent), expiry_date || null, status || 'Active', (notes || '').trim(), biobank_id]
    );
    // update linked sample reference
    if (sample_id) {
      await run('UPDATE samples SET biobank_id = ? WHERE sample_code = ?', [biobank_id, sample_id.trim()]);
      await logActivity('🔄 Biobank Updated', `Biobank #${biobank_id} updated and linked to sample ${sample_id.trim()}`, 'info', 'biobank', biobank_id);
      broadcast('biobank:update', { id: biobank_id });
    }
  }

  if (action === 'deleteBiobank') {
    const biobankIdToDelete = req.body.biobank_id;
    // unlink any samples
    await run('UPDATE samples SET biobank_id = NULL WHERE biobank_id = ?', [biobankIdToDelete]);
    await run('DELETE FROM biobank_registry WHERE id = ?', [biobankIdToDelete]);
    await logActivity('🗑️ Biobank Deleted', `Biobank entry ${biobankIdToDelete} removed and samples unlinked.`, 'warning', 'biobank', biobankIdToDelete);
  }

  // Redirect back to admin with a message flag for client-side toasts
  const ipdAdminAnchors = {
    createIpdDepartment: '#ipd-department-admin-controls',
    updateIpdDepartment: '#ipd-department-admin-controls',
    deleteIpdDepartment: '#ipd-department-admin-controls',
    createIpdAdmission: '#ipd-admin-controls',
    updateIpdAdmission: '#ipd-admin-controls',
    deleteIpdAdmission: '#ipd-admin-controls',
    createIpdChart: '#ipd-chart-admin-controls',
    updateIpdChart: '#ipd-chart-admin-controls',
    deleteIpdChart: '#ipd-chart-admin-controls',
    createIpdCharge: '#ipd-charge-admin-controls',
    updateIpdCharge: '#ipd-charge-admin-controls',
    deleteIpdCharge: '#ipd-charge-admin-controls',
    createIpdPayment: '#ipd-payment-admin-controls',
    updateIpdPayment: '#ipd-payment-admin-controls',
    deleteIpdPayment: '#ipd-payment-admin-controls'
  };
  res.redirect(`/admin?msg=${encodeURIComponent(action)}${ipdAdminAnchors[action] || ''}`);
});

// IPD Workflow
app.get('/ipd', async (req, res) => {
  const [admissions, patients, doctors] = await Promise.all([
    query(`
      SELECT a.*, p.name AS patient_name, p.phone AS patient_phone, d.name AS doctor_name, d.specialty AS doctor_specialty
      FROM ipd_admissions a
      JOIN patients p ON p.id = a.patient_id
      LEFT JOIN doctors d ON d.id = a.doctor_id
      ORDER BY a.created_at DESC, a.id DESC
    `),
    query('SELECT id, name, phone, dob, gender FROM patients ORDER BY name'),
    query('SELECT id, name, specialty FROM doctors ORDER BY name')
  ]);
  res.render('ipd', { admissions, patients, doctors, generateUHID, IPD_WARDS, selectedPatientId: Number(req.query.patient_id) || null });
});

app.post('/ipd/admissions', async (req, res) => {
  const patientId = Number(req.body.patient_id);
  const doctorId = req.body.doctor_id ? Number(req.body.doctor_id) : null;
  const admissionType = (req.body.admission_type || 'Planned').toString().trim() || 'Planned';
  const ward = (req.body.ward || '').toString().trim() || null;
  const bedNumber = (req.body.bed_number || '').toString().trim() || null;
  const chiefComplaint = (req.body.chief_complaint || '').toString().trim() || null;
  const admissionDateRaw = (req.body.admission_date || '').toString().trim();
  const admissionDate = admissionDateRaw ? new Date(admissionDateRaw).toISOString() : new Date().toISOString();

  if (!Number.isInteger(patientId)) return res.status(400).send('Valid patient is required');
  if (ward && !IPD_WARDS.includes(ward)) return res.status(400).send('Select a valid ward or department');
  if (bedNumber && (!ward || !/^Bed (0[1-9]|[1-9]\d|100)$/.test(bedNumber))) {
    return res.status(400).send('Select a valid bed for the chosen ward');
  }
  const [patient] = await query('SELECT id FROM patients WHERE id = ?', [patientId]);
  if (!patient) return res.status(400).send('Patient not found');
  if (doctorId) {
    const [doctor] = await query('SELECT id FROM doctors WHERE id = ?', [doctorId]);
    if (!doctor) return res.status(400).send('Doctor not found');
  }

  const created = await run(
    `INSERT INTO ipd_admissions (patient_id, doctor_id, admission_date, admission_type, ward, bed_number, status, chief_complaint, updated_at)
     VALUES (?, ?, ?, ?, ?, ?, 'Registered', ?, CURRENT_TIMESTAMP)`,
    [patientId, doctorId, admissionDate, admissionType, ward, bedNumber, chiefComplaint]
  );
  const id = created.id;
  const uhid = generateUHID(patientId);
  const admissionCode = generateAdmissionId(id, new Date(admissionDate));
  await run('UPDATE ipd_admissions SET uhid = ?, admission_id = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?', [uhid, admissionCode, id]);
  await logActivity('🏥 IPD Admission Created', `${admissionCode} created for patient #${patientId}`, 'success', 'ipd_admission', id, req.adminUser?.email);
  await emitDashboardUpdate();
  res.redirect(`/ipd/${id}`);
});

app.get('/ipd/:id', async (req, res) => {
  const id = Number(req.params.id);
  if (!Number.isInteger(id)) return res.status(400).send('Invalid admission');
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  const [doctors, departments, pharmacyMedicines, pharmacyRequests] = await Promise.all([
    query('SELECT id, name, specialty FROM doctors ORDER BY name'),
    query('SELECT name FROM ipd_departments ORDER BY sort_order ASC, name COLLATE NOCASE ASC'),
    query('SELECT id, name, strength, dosage_form FROM pharmacy_medicines WHERE active = 1 ORDER BY name COLLATE NOCASE'),
    query(`SELECT r.*, m.name AS medicine_name, m.strength, m.dosage_form
      FROM pharmacy_requests r JOIN pharmacy_medicines m ON m.id = r.medicine_id
      WHERE r.source_type = 'IPD' AND r.ipd_admission_id = ? ORDER BY r.created_at DESC, r.id DESC`, [id])
  ]);
  const ipdDepartmentNames = departments.map((department) => department.name);
  res.render('ipd-detail', {
    bundle,
    doctors,
    IPD_WARDS,
    IPD_DEPARTMENTS: ipdDepartmentNames,
    IPD_ORDER_DEPARTMENTS: ['Admission', ...ipdDepartmentNames],
    pharmacyMedicines,
    pharmacyRequests,
    IPD_STATUS_FLOW,
    generateUHID,
    chartDateToday: getLocalDateInputValue(),
    formatDateTimeLocal: getDateTimeLocalInputValue
  });
});

app.post('/ipd/:id/details', async (req, res) => {
  const id = Number(req.params.id);
  if (!Number.isInteger(id)) return res.status(400).send('Invalid admission');
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');

  const patientName = (req.body.patient_name || '').toString().trim();
  const patientDob = (req.body.patient_dob || '').toString().trim();
  const patientGender = (req.body.patient_gender || '').toString().trim();
  const patientPhone = (req.body.patient_phone || '').toString().trim();
  const patientEmail = (req.body.patient_email || '').toString().trim();
  const doctorIdValue = (req.body.doctor_id || '').toString().trim();
  const admissionType = (req.body.admission_type || '').toString().trim();
  const admissionDateValue = (req.body.admission_date || '').toString().trim();
  const ward = (req.body.ward || '').toString().trim() || null;
  const bedNumber = (req.body.bed_number || '').toString().trim() || null;
  const chiefComplaint = (req.body.chief_complaint || '').toString().trim() || null;

  if (!patientName || patientName.length > 120) {
    return res.status(400).send('Patient name is required and must be 120 characters or fewer');
  }
  if (patientDob) {
    const parsedDob = /^\d{4}-\d{2}-\d{2}$/.test(patientDob) ? new Date(`${patientDob}T00:00:00.000Z`) : null;
    if (!parsedDob || Number.isNaN(parsedDob.getTime()) || parsedDob.toISOString().slice(0, 10) !== patientDob) {
      return res.status(400).send('Enter a valid patient date of birth');
    }
  }
  if (patientGender && !['F', 'M', 'Other'].includes(patientGender) && patientGender !== bundle.admission.patient_gender) {
    return res.status(400).send('Select a valid patient gender');
  }
  if (patientPhone.length > 40) return res.status(400).send('Phone number must be 40 characters or fewer');
  if (patientEmail && (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(patientEmail) || patientEmail.length > 254)) {
    return res.status(400).send('Enter a valid patient email address');
  }
  if (!['Planned', 'Emergency', 'Transfer'].includes(admissionType) && admissionType !== bundle.admission.admission_type) {
    return res.status(400).send('Select a valid admission type');
  }
  if (!admissionDateValue || Number.isNaN(new Date(admissionDateValue).getTime())) {
    return res.status(400).send('Enter a valid admission date and time');
  }
  if ((ward && ward.length > 100) || (bedNumber && bedNumber.length > 100)) {
    return res.status(400).send('Ward and bed details must be 100 characters or fewer');
  }
  if (bedNumber && !ward) return res.status(400).send('Select or enter a ward before assigning a bed');
  if (chiefComplaint && chiefComplaint.length > 5000) {
    return res.status(400).send('Chief complaint must be 5,000 characters or fewer');
  }

  let doctorId = null;
  if (doctorIdValue) {
    doctorId = Number(doctorIdValue);
    if (!Number.isInteger(doctorId)) return res.status(400).send('Select a valid admitting doctor');
    const [doctor] = await query('SELECT id FROM doctors WHERE id = ?', [doctorId]);
    if (!doctor) return res.status(400).send('Selected doctor was not found');
  }

  await run(
    'UPDATE patients SET name = ?, dob = ?, gender = ?, phone = ?, email = ? WHERE id = ?',
    [patientName, patientDob || null, patientGender || null, patientPhone, patientEmail, bundle.admission.patient_id]
  );
  await run(
    `UPDATE ipd_admissions
     SET doctor_id = ?, admission_type = ?, admission_date = ?, ward = ?, bed_number = ?, chief_complaint = ?, updated_at = CURRENT_TIMESTAMP
     WHERE id = ?`,
    [doctorId, admissionType, new Date(admissionDateValue).toISOString(), ward, bedNumber, chiefComplaint, id]
  );
  await logActivity(
    '✏️ IPD Registration Details Updated',
    `Patient and admission details updated for ${bundle.admission.admission_id}`,
    'info',
    'ipd_admission',
    id,
    req.adminUser?.email
  );
  await emitDashboardUpdate();
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/daily-charts', async (req, res) => {
  const id = Number(req.params.id);
  if (!Number.isInteger(id)) return res.status(400).send('Invalid admission');
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');

  const chart = getIpdChartInput(req.body);
  const doctorIdValue = (req.body.doctor_id || '').toString().trim();
  if (chart.error) return res.status(400).send(chart.error);

  let doctorId = null;
  if (doctorIdValue) {
    doctorId = Number(doctorIdValue);
    if (!Number.isInteger(doctorId)) return res.status(400).send('Select a valid doctor');
    const [doctor] = await query('SELECT id FROM doctors WHERE id = ?', [doctorId]);
    if (!doctor) return res.status(400).send('Selected doctor was not found');
  }

  const created = await run(
    `INSERT INTO ipd_daily_charts
      (admission_id, patient_id, chart_date, department, doctor_id, temperature_c, pulse_bpm, blood_pressure, respiratory_rate, spo2_percent, progress_notes, plan, charted_by)
     VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
    [
      id,
      bundle.admission.patient_id,
      chart.chartDate,
      chart.department,
      doctorId,
      chart.temperature,
      chart.pulse,
      chart.bloodPressure,
      chart.respiratoryRate,
      chart.spo2,
      chart.progressNotes,
      chart.plan,
      (req.adminUser.name || '').trim() || 'Administrator'
    ]
  );
  await logActivity(
    '🩺 Daily IPD Chart Added',
    `${chart.department} chart recorded for ${bundle.admission.admission_id} on ${chart.chartDate}`,
    'info',
    'ipd_daily_chart',
    created.id,
    req.adminUser.email
  );
  res.redirect(`/ipd/${id}#daily-chart-${created.id}`);
});

const touchIpd = async (id, fields = {}, status) => {
  const sets = ['updated_at = CURRENT_TIMESTAMP'];
  const params = [];
  for (const [k, v] of Object.entries(fields)) { sets.push(`${k} = ?`); params.push(v); }
  if (status) { sets.push('status = ?'); params.push(status); }
  params.push(id);
  await run(`UPDATE ipd_admissions SET ${sets.join(', ')} WHERE id = ?`, params);
};

const isClosedIpdAdmission = (admission) => !admission || Boolean(admission.closed_at || admission.discharged_at) ||
  ['Discharged', 'Closed'].includes(admission.status);

const refreshIpdChargeStage = async (admissionId) => {
  const bundle = await getIpdAdmissionBundle(admissionId);
  if (!bundle || isClosedIpdAdmission(bundle.admission)) return;
  const activeCharges = bundle.charges.filter((charge) => charge.status !== 'Cancelled');
  const hasPostedCharges = activeCharges.some((charge) => ['Posted', 'Verified'].includes(charge.status));
  const nextStatus = hasPostedCharges
    ? 'Charges Posted'
    : activeCharges.length
      ? 'Orders Created'
      : (bundle.admission.doctor_assessment || bundle.admission.treatment_plan ? 'Assessed' : 'Registered');
  await touchIpd(admissionId, { clearance_status: 'Pending', pending_charges_notes: null }, nextStatus);
};

const refreshIpdPaymentState = async (admissionId, previousStatus) => {
  const bundle = await getIpdAdmissionBundle(admissionId);
  if (!bundle) return;
  const isSettled = bundle.totals.paidTotal > 0 && bundle.totals.dueTotal <= 0;
  let nextStatus;
  if (!isClosedIpdAdmission(bundle.admission) && isSettled) {
    nextStatus = 'Payment Settled';
  } else if (!isClosedIpdAdmission(bundle.admission) && previousStatus === 'Payment Settled') {
    if (bundle.admission.final_invoice_no) {
      nextStatus = 'Invoice Generated';
    } else if (bundle.admission.clearance_status === 'Cleared') {
      nextStatus = 'Cleared';
    } else if (bundle.charges.length && bundle.charges.every((charge) => ['Verified', 'Cancelled'].includes(charge.status))) {
      nextStatus = 'Reconciled';
    } else if (bundle.charges.some((charge) => ['Posted', 'Verified'].includes(charge.status))) {
      nextStatus = 'Charges Posted';
    } else if (bundle.charges.length) {
      nextStatus = 'Orders Created';
    } else if (bundle.admission.doctor_assessment || bundle.admission.treatment_plan) {
      nextStatus = 'Assessed';
    } else {
      nextStatus = 'Registered';
    }
  }
  const paymentStatus = isSettled ? 'Settled' : bundle.totals.paidTotal > 0 ? 'Partial' : 'Pending';
  await touchIpd(admissionId, {
    payment_status: paymentStatus,
    settled_amount: bundle.totals.paidTotal
  }, nextStatus);
};

app.post('/ipd/:id/assessment', async (req, res) => {
  const id = Number(req.params.id);
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  const assessment = (req.body.doctor_assessment || '').toString().trim() || null;
  const plan = (req.body.treatment_plan || '').toString().trim() || null;
  const nextStatus = ['Registered'].includes(bundle.admission.status) ? 'Assessed' : bundle.admission.status;
  await touchIpd(id, { doctor_assessment: assessment, treatment_plan: plan }, nextStatus);
  await logActivity('🩺 IPD Assessment Updated', `Assessment saved for ${bundle.admission.admission_id}`, 'info', 'ipd_admission', id, req.adminUser?.email);
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/orders', async (req, res) => {
  const id = Number(req.params.id);
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  const department = (req.body.department || '').toString().trim();
  const serviceName = (req.body.service_name || '').toString().trim();
  const description = (req.body.description || '').toString().trim() || null;
  const amount = Math.max(Number(req.body.amount || 0), 0);
  const status = ['Pending', 'Posted'].includes(req.body.status) ? req.body.status : 'Pending';
  if (!department || !serviceName) return res.status(400).send('Department and service name are required');
  await run(
    `INSERT INTO ipd_charges (admission_id, department, service_name, description, amount, status, charge_date, posted_by)
     VALUES (?, ?, ?, ?, ?, ?, CURRENT_TIMESTAMP, ?)`,
    [id, department, serviceName, description, amount, status, req.adminUser?.name || req.adminUser?.email || null]
  );
  const nextStatus = ['Registered', 'Assessed'].includes(bundle.admission.status) ? 'Orders Created' : bundle.admission.status;
  await touchIpd(id, {}, nextStatus);
  await logActivity('📋 IPD Order Added', `${department}: ${serviceName} added to ${bundle.admission.admission_id}`, 'info', 'ipd_admission', id, req.adminUser?.email);
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/charges/:chargeId/status', async (req, res) => {
  const id = Number(req.params.id);
  const chargeId = Number(req.params.chargeId);
  const status = (req.body.status || '').toString();
  if (!['Pending', 'Posted', 'Verified', 'Cancelled'].includes(status)) return res.status(400).send('Invalid status');
  const [charge] = await query('SELECT id FROM ipd_charges WHERE id = ? AND admission_id = ?', [chargeId, id]);
  if (!charge) return res.status(404).send('Charge not found');
  const verifiedAt = status === 'Verified' ? new Date().toISOString() : null;
  await run('UPDATE ipd_charges SET status = ?, verified_at = ? WHERE id = ?', [status, verifiedAt, chargeId]);
  const bundle = await getIpdAdmissionBundle(id);
  if (bundle) {
    const hasPosted = bundle.charges.some((c) => c.status === 'Posted' || c.status === 'Verified');
    const nextStatus = hasPosted && ['Registered', 'Assessed', 'Orders Created'].includes(bundle.admission.status) ? 'Charges Posted' : bundle.admission.status;
    await touchIpd(id, {}, nextStatus);
  }
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/charges/:chargeId/edit', async (req, res) => {
  const id = Number(req.params.id);
  const chargeId = Number(req.params.chargeId);
  const [charge] = await query('SELECT id FROM ipd_charges WHERE id = ? AND admission_id = ?', [chargeId, id]);
  if (!charge) return res.status(404).send('Charge not found');
  const department = (req.body.department || '').toString().trim();
  const serviceName = (req.body.service_name || '').toString().trim();
  const description = (req.body.description || '').toString().trim() || null;
  const amount = Math.max(Number(req.body.amount || 0), 0);
  const status = ['Pending', 'Posted', 'Verified', 'Cancelled'].includes(req.body.status) ? req.body.status : 'Pending';
  if (!department || !serviceName) return res.status(400).send('Department and service name are required');
  const chargeDateValue = (req.body.charge_date || '').toString().trim();
  const chargeDate = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}$/.test(chargeDateValue)
    ? new Date(chargeDateValue)
    : null;
  if (!chargeDate || Number.isNaN(chargeDate.getTime()) || getDateTimeLocalInputValue(chargeDate) !== chargeDateValue) {
    return res.status(400).send('Enter a valid order date and time');
  }
  const verifiedAt = status === 'Verified' ? new Date().toISOString() : null;
  await run(
    'UPDATE ipd_charges SET department = ?, service_name = ?, description = ?, amount = ?, status = ?, charge_date = ?, verified_at = ? WHERE id = ? AND admission_id = ?',
    [department, serviceName, description, amount, status, chargeDate.toISOString(), verifiedAt, chargeId, id]
  );
  const bundle = await getIpdAdmissionBundle(id);
  if (bundle) {
    const hasPosted = bundle.charges.some((c) => c.status === 'Posted' || c.status === 'Verified');
    const nextStatus = hasPosted && ['Registered', 'Assessed', 'Orders Created'].includes(bundle.admission.status) ? 'Charges Posted' : bundle.admission.status;
    await touchIpd(id, {}, nextStatus);
  }
  await logActivity('✏️ IPD Order Updated', `${department}: ${serviceName} updated`, 'info', 'ipd_admission', id, req.adminUser?.email);
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/charges/:chargeId/report', (req, res) => {
  ipdReportUpload.single('report_pdf')(req, res, async (err) => {
    const id = Number(req.params.id);
    const chargeId = Number(req.params.chargeId);
    if (err) return res.status(400).send(err.message || 'PDF upload failed');
    try {
      const [charge] = await query('SELECT id, report_pdf FROM ipd_charges WHERE id = ? AND admission_id = ?', [chargeId, id]);
      if (!charge) {
        if (req.file?.path) fs.unlink(req.file.path, () => {});
        return res.status(404).send('Charge not found');
      }
      if (!req.file) return res.status(400).send('PDF file is required');
      const signature = Buffer.alloc(5);
      const fd = fs.openSync(req.file.path, 'r');
      fs.readSync(fd, signature, 0, signature.length, 0);
      fs.closeSync(fd);
      if (signature.toString() !== '%PDF-') {
        fs.unlink(req.file.path, () => {});
        return res.status(400).send('The uploaded file is not a valid PDF');
      }
      if (charge.report_pdf) {
        const oldPath = path.join(ipdReportDir, path.basename(charge.report_pdf));
        if (oldPath.startsWith(`${ipdReportDir}${path.sep}`)) fs.unlink(oldPath, () => {});
      }
      await run(
        'UPDATE ipd_charges SET report_pdf = ?, report_original_name = ?, report_uploaded_at = CURRENT_TIMESTAMP, status = ?, verified_at = CURRENT_TIMESTAMP WHERE id = ? AND admission_id = ?',
        [req.file.filename, req.file.originalname || req.file.filename, 'Verified', chargeId, id]
      );
      await logActivity('📄 IPD Report Uploaded', `PDF report uploaded for charge #${chargeId}`, 'success', 'ipd_admission', id, req.adminUser?.email);
      return res.redirect(`/ipd/${id}`);
    } catch (e) {
      if (req.file?.path) fs.unlink(req.file.path, () => {});
      return res.status(500).send('Failed to upload PDF report');
    }
  });
});

app.get('/ipd/:id/charges/:chargeId/report', async (req, res) => {
  const [charge] = await query(
    'SELECT report_pdf, report_original_name FROM ipd_charges WHERE id = ? AND admission_id = ?',
    [Number(req.params.chargeId), Number(req.params.id)]
  );
  if (!charge?.report_pdf) return res.status(404).send('PDF report not found');
  const reportPath = path.join(ipdReportDir, path.basename(charge.report_pdf));
  return res.type('application/pdf').download(reportPath, charge.report_original_name || 'ipd-report.pdf');
});

app.post('/ipd/:id/reconcile', async (req, res) => {
  const id = Number(req.params.id);
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  const reconciliationStatus = (req.body.reconciliation_status || '').toString();
  const notes = (req.body.pending_charges_notes || '').toString().trim() || null;
  const allVerified = bundle.charges.length > 0 && bundle.charges.every((c) => c.status === 'Verified' || c.status === 'Cancelled');
  const nextStatus = reconciliationStatus === 'Reconciled' || allVerified ? 'Reconciled' : 'Charges Posted';
  await touchIpd(id, { pending_charges_notes: notes, clearance_status: nextStatus === 'Reconciled' ? 'Pending Clearance' : 'Pending' }, nextStatus);
  await logActivity('🧾 IPD Reconciled', `${bundle.admission.admission_id} reconciliation: ${nextStatus}`, 'info', 'ipd_admission', id, req.adminUser?.email);
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/discharge-order', async (req, res) => {
  const id = Number(req.params.id);
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  await touchIpd(id, {
    discharge_ordered_at: new Date().toISOString(),
    discharge_ordered_by: req.adminUser?.name || req.adminUser?.email || 'Doctor',
    clearance_status: 'Pending Clearance'
  }, 'Discharge Ordered');
  await logActivity('📤 IPD Discharge Ordered', `Discharge ordered for ${bundle.admission.admission_id}`, 'warning', 'ipd_admission', id, req.adminUser?.email);
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/clearance', async (req, res) => {
  const id = Number(req.params.id);
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  const pending = bundle.charges.filter((c) => c.status === 'Pending');
  if (pending.length > 0) {
    await touchIpd(id, { clearance_status: 'Pending Charges', pending_charges_notes: `Pending: ${pending.map((c) => c.service_name).join(', ')}` }, 'Charges Posted');
    return res.redirect(`/ipd/${id}`);
  }
  await touchIpd(id, { clearance_status: 'Cleared', pending_charges_notes: null }, 'Cleared');
  await logActivity('✅ IPD Clearance Complete', `All departments cleared for ${bundle.admission.admission_id}`, 'success', 'ipd_admission', id, req.adminUser?.email);
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/invoice', async (req, res) => {
  const id = Number(req.params.id);
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  const discountAmount = Math.max(Number(req.body.discount_amount || 0), 0);
  const tpaAmount = Math.max(Number(req.body.tpa_amount || 0), 0);
  const finalInvoiceNo = (req.body.final_invoice_no || '').toString().trim() || `INV-IPD-${String(id).padStart(5, '0')}`;
  await touchIpd(id, {
    discount_amount: discountAmount,
    tpa_amount: tpaAmount,
    final_invoice_no: finalInvoiceNo,
    clearance_status: bundle.admission.clearance_status === 'Cleared' ? 'Cleared' : bundle.admission.clearance_status
  }, 'Invoice Generated');
  await logActivity('🧾 IPD Invoice Generated', `Invoice ${finalInvoiceNo} generated for ${bundle.admission.admission_id}`, 'success', 'ipd_admission', id, req.adminUser?.email);
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/payment', async (req, res) => {
  const id = Number(req.params.id);
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  const paymentType = ['Advance', 'Settlement', 'TPA', 'Refund'].includes(req.body.payment_type) ? req.body.payment_type : 'Advance';
  const amount = Math.max(Number(req.body.amount || 0), 0);
  const paymentMode = (req.body.payment_mode || 'Cash').toString().trim() || 'Cash';
  const reference = (req.body.reference || '').toString().trim() || null;
  if (amount <= 0) return res.status(400).send('Payment amount must be greater than 0');
  await run(
    `INSERT INTO ipd_payments (admission_id, payment_type, amount, payment_mode, reference, notes, recorded_by, payment_date)
     VALUES (?, ?, ?, ?, ?, ?, ?, CURRENT_TIMESTAMP)`,
    [id, paymentType, amount, paymentMode, reference, reference, (req.adminUser?.name || '').trim() || 'Administrator']
  );
  await refreshIpdPaymentState(id, bundle.admission.status);
  await logActivity('💳 IPD Payment Recorded', `${paymentType} ${amount} recorded for ${bundle.admission.admission_id}`, 'success', 'ipd_admission', id, req.adminUser?.email);
  res.redirect(`/ipd/${id}`);
});

app.post('/ipd/:id/discharge', async (req, res) => {
  const id = Number(req.params.id);
  const bundle = await getIpdAdmissionBundle(id);
  if (!bundle) return res.status(404).send('IPD admission not found');
  const summary = (req.body.discharge_summary || '').toString().trim() || null;
  const now = new Date().toISOString();
  await touchIpd(id, {
    discharge_summary: summary,
    bed_released_at: bundle.admission.bed_released_at || now,
    discharged_at: bundle.admission.discharged_at || now,
    closed_at: now,
    clearance_status: bundle.admission.clearance_status === 'Cleared' ? 'Cleared' : bundle.admission.clearance_status,
    payment_status: bundle.totals.dueTotal <= 0 ? 'Settled' : bundle.admission.payment_status
  }, 'Closed');
  await logActivity('🏁 IPD Encounter Closed', `${bundle.admission.admission_id} discharged and closed`, 'success', 'ipd_admission', id, req.adminUser?.email);
  await emitDashboardUpdate();
  res.redirect(`/ipd/${id}`);
});

// Test Record (the legacy route redirects here)
app.get('/sample-collection', (req, res) => {
  res.redirect(301, `/test-record${req.originalUrl.slice('/sample-collection'.length)}`);
});

app.get('/test-record', async (req, res) => {
  const [orders, labTests, adminUsers, collectorRows] = await Promise.all([
    query(`
      SELECT o.id, o.priority, o.order_date, o.notes, p.name as patient_name, p.phone as patient_phone
      FROM orders o
      JOIN patients p ON o.patient_id = p.id
      ORDER BY o.id DESC
    `),
    query('SELECT name, description FROM lab_tests'),
    query("SELECT name, email, COALESCE(NULLIF(TRIM(name), ''), email) AS display_name FROM admin_users WHERE is_active = 1 ORDER BY display_name"),
    query("SELECT DISTINCT collector FROM samples WHERE collector IS NOT NULL AND TRIM(collector) <> '' ORDER BY collector")
  ]);
  const staffNames = [...new Set([
    ...adminUsers.map((u) => u.display_name || u.name || u.email),
    ...collectorRows.map((r) => r.collector)
  ].filter(Boolean))];

  const tatByCategory = {
    Hematology: 6,
    Biochemistry: 24,
    Serology: 24,
    Microbiology: 48,
    'Clinical Pathology': 12,
    Pathology: 48,
    Radiology: 4,
    Cardiology: 4,
    Neurology: 24,
    Endoscopy: 24,
    General: 24
  };

  const estimateHoursForTest = (testName) => {
    const row = labTests.find((t) => t.name === testName);
    const desc = String(row?.description || '');
    const match = desc.match(/Estimated price \(UMA master import,\s*([^)]+)\)/i);
    const category = match ? match[1].trim() : 'General';
    if (tatByCategory[category]) return tatByCategory[category];
    const n = testName.toLowerCase();
    if (n.includes('culture') || n.includes('biopsy') || n.includes('histopath')) return 72;
    if (n.includes('x-ray') || n.includes('ecg') || n.includes('usg') || n.includes('echo')) return 4;
    if (n.includes('cbc') || n.includes('hemoglobin') || n.includes('esr')) return 6;
    return 24;
  };

  const enrichedOrders = orders.map((o) => {
    const rawNotes = typeof o.notes === 'string' ? o.notes : '';
    const testPart = rawNotes.split(' | ')[0] || '';
    const testNames = testPart.split(',').map((s) => s.trim()).filter(Boolean);
    const estimatedHours = testNames.length ? Math.max(...testNames.map(estimateHoursForTest)) : 24;
    return { ...o, test_names: testNames, estimated_hours: estimatedHours };
  });

  let collectedSample = null;
  const collectedId = Number(req.query.collected);
  if (Number.isInteger(collectedId) && collectedId > 0) {
    const [sample] = await query(`
      SELECT s.*, o.notes AS order_notes, p.name AS patient_name, p.phone AS patient_phone
      FROM samples s
      LEFT JOIN orders o ON o.id = s.order_id
      LEFT JOIN patients p ON p.id = o.patient_id
      WHERE s.id = ?
    `, [collectedId]);
    if (sample) {
      const rawNotes = typeof sample.order_notes === 'string' ? sample.order_notes : '';
      const testPart = rawNotes.split(' | ')[0] || '';
      const testNames = testPart.split(',').map((s) => s.trim()).filter(Boolean);
      const estimatedHours = testNames.length ? Math.max(...testNames.map(estimateHoursForTest)) : 24;
      const collectedAt = sample.collected_at ? new Date(sample.collected_at) : new Date();
      const delivery = new Date((Number.isNaN(collectedAt.getTime()) ? Date.now() : collectedAt.getTime()) + estimatedHours * 60 * 60 * 1000);
      collectedSample = {
        ...sample,
        test_names: testNames,
        estimated_delivery: delivery.toISOString()
      };
    }
  }

  res.render('sample-collection', {
    orders: enrichedOrders,
    collectedSample,
    staffNames,
    selectedOrderId: Number(req.query.order_id) || null
  });
});
app.post(['/test-record', '/sample-collection'], async (req, res) => {
  const { order_id, sample_code, barcode, notes, priority, collected_at, collector } = req.body;
  const orderId = Number(order_id);
  if (!Number.isInteger(orderId) || orderId <= 0) {
    return res.status(400).send('Valid order is required');
  }
  const normalizedCode = String(sample_code || '').trim();
  if (!normalizedCode) {
    return res.status(400).send('Sample code is required');
  }
  const baseCode = normalizedCode;
  const existing = await query('SELECT id FROM samples WHERE sample_code = ?', [baseCode]);
  const uniqueCode = existing.length > 0 ? `${baseCode}-${Date.now()}` : baseCode;

  const [order] = await query('SELECT o.*, p.name as patient_name FROM orders o JOIN patients p ON o.patient_id = p.id WHERE o.id = ?', [orderId]);
  const samplePriority = priority || order?.priority || 'Routine';
  const collectedAt = collected_at || new Date().toISOString();

  const collectorName = String(collector || '').trim();
  const insertedSample = await run(
    'INSERT INTO samples (order_id, sample_code, barcode, notes, status, priority, collected_at, collector) VALUES (?, ?, ?, ?, ?, ?, ?, ?)',
    [orderId, uniqueCode, barcode, notes, 'Collected', samplePriority, collectedAt, collectorName]
  );
  // After inserting, try to link to a biobank entry matching the sample code
  try {
    const biobank = await query('SELECT id, storage_location, viability_percent FROM biobank_registry WHERE sample_id = ? LIMIT 1', [uniqueCode]);
    if (biobank && biobank.length > 0) {
      const b = biobank[0];
      await run('UPDATE samples SET biobank_id = ? WHERE sample_code = ?', [b.id, uniqueCode]);
      await logActivity('🔗 Biobank Auto-Link', `Sample ${uniqueCode} auto-linked to biobank entry ${b.id}`, 'info', 'biobank', b.id);
      broadcast('biobank:update', { id: b.id, sample_code: uniqueCode, patient_id: order?.patient_id });
    }
  } catch (err) {
    console.error('Biobank auto-link error', err);
  }
  
  // Consume consumable inventory items when sample is collected
  await Promise.all([
    consumeInventory('EDTA Tubes', 1),
    consumeInventory('Swabs', 1),
    consumeInventory('Collection Containers', 1)
  ]);

  await logActivity('Sample Collected', `Sample ${uniqueCode} (Barcode: ${barcode || 'N/A'}) collected for ${order?.patient_name || 'patient'} with ${samplePriority} priority. Consumables depleted.`, 'success', 'sample', orderId);
  
  broadcast('activity', createActivity('🧪 Sample Collected', `Sample ${uniqueCode} collected with ${samplePriority} priority. Consumables inventory adjusted.`, 'success'));
  const sampleTestNames = String(order?.notes || '').split(' | ')[0].split(',').map((s) => s.trim()).filter(Boolean);
  const sampleEstimatedHours = sampleTestNames.length ? 24 : 24;
  const sampleCollectedDate = new Date(collectedAt);
  const sampleEstimatedDelivery = new Date((Number.isNaN(sampleCollectedDate.getTime()) ? Date.now() : sampleCollectedDate.getTime()) + sampleEstimatedHours * 60 * 60 * 1000).toISOString();
  broadcast('sample:new', {
    sample_code: uniqueCode,
    order_id: orderId,
    patient_name: order?.patient_name || '',
    test_names: sampleTestNames,
    test_type: sampleTestNames.join(', '),
    priority: samplePriority,
    status: 'Collected',
    collector: collectorName,
    barcode: barcode || '',
    collected_at: collectedAt,
    estimated_delivery: sampleEstimatedDelivery,
    notes: notes || ''
  });
  await emitDashboardUpdate();
  res.redirect(`/test-record?collected=${insertedSample.id}`);
});

app.get('/', (req, res) => {
  renderWithLayout(res, 'welcome', {
    title: 'Welcome',
    current: 'home'
  });
});

app.get('/dashboard', async (req, res) => {
  const [sampleCount, resultCount, inventoryCount, pendingCount, lowStockCount, urgentCount, recentSamples, recentResults, recentActivity, expiryCounts] = await Promise.all([
    query('SELECT COUNT(*) AS count FROM samples'),
    query('SELECT COUNT(*) AS count FROM results'),
    query('SELECT COUNT(*) AS count FROM inventory'),
    query('SELECT COUNT(*) AS count FROM results WHERE status = "Pending"'),
    query('SELECT COUNT(*) AS count FROM inventory WHERE quantity <= alert_level'),
    query("SELECT COUNT(*) AS count FROM samples WHERE priority IN ('Urgent', 'STAT')"),
    query(`SELECT * FROM samples ORDER BY CASE priority WHEN 'STAT' THEN 1 WHEN 'Urgent' THEN 2 ELSE 3 END, created_at DESC LIMIT 5`),
    query(`SELECT r.*, s.sample_code, s.patient_name, s.priority AS sample_priority FROM results r JOIN samples s ON s.id = r.sample_id ORDER BY CASE s.priority WHEN 'STAT' THEN 1 WHEN 'Urgent' THEN 2 ELSE 3 END, r.created_at DESC LIMIT 5`),
    getRecentActivity(12),
    getInventoryExpiryCounts()
  ]);

  renderWithLayout(res, 'index', {
    title: 'Dashboard',
    current: 'dashboard',
    stats: {
      samples: sampleCount[0].count,
      results: resultCount[0].count,
      inventory: inventoryCount[0].count,
      pending: pendingCount[0].count,
      lowStock: lowStockCount[0].count,
      urgent: urgentCount[0].count,
      nearExpiryInventory: expiryCounts.inventory,
      nearExpiryPharmacy: expiryCounts.pharmacy
    },
    nearExpiryDays: NEAR_EXPIRY_DAYS,
    recentSamples,
    recentResults,
    recentActivity
  });
});

app.get('/samples', async (req, res) => {
  const validDate = (value) => {
    if (!/^\d{4}-\d{2}-\d{2}$/.test(value || '')) return false;
    const parsed = new Date(`${value}T00:00:00.000Z`);
    return !Number.isNaN(parsed.getTime()) && parsed.toISOString().slice(0, 10) === value;
  };
  const fromDate = String(req.query.from || '').trim();
  const toDate = String(req.query.to || '').trim();
  if ((fromDate && !validDate(fromDate)) || (toDate && !validDate(toDate))) {
    return res.status(400).send('Enter a valid report date');
  }
  if (fromDate && toDate && fromDate > toDate) {
    return res.status(400).send('Start date must be on or before end date');
  }

  const [labTests, statusRows, collectorRows] = await Promise.all([
    query('SELECT name, description FROM lab_tests'),
    query("SELECT DISTINCT status FROM samples WHERE status IS NOT NULL AND TRIM(status) <> '' ORDER BY status"),
    query("SELECT DISTINCT collector FROM samples WHERE collector IS NOT NULL AND TRIM(collector) <> '' ORDER BY collector")
  ]);
  const statuses = statusRows.map((row) => row.status);
  const collectors = collectorRows.map((row) => row.collector);
  const requestedStatus = String(req.query.status || 'all');
  const requestedCollector = String(req.query.collector || 'all');
  const requestedPriority = String(req.query.priority || 'all');
  const filters = {
    fromDate,
    toDate,
    status: statuses.includes(requestedStatus) ? requestedStatus : 'all',
    collector: collectors.includes(requestedCollector) ? requestedCollector : 'all',
    priority: ['all', 'Routine', 'Urgent', 'STAT'].includes(requestedPriority) ? requestedPriority : 'all',
    search: String(req.query.search || '').trim().slice(0, 120)
  };
  const conditions = [];
  const params = [];
  if (filters.fromDate) {
    conditions.push('date(COALESCE(s.collected_at, s.created_at)) >= date(?)');
    params.push(filters.fromDate);
  }
  if (filters.toDate) {
    conditions.push('date(COALESCE(s.collected_at, s.created_at)) <= date(?)');
    params.push(filters.toDate);
  }
  if (filters.status !== 'all') {
    conditions.push('s.status = ?');
    params.push(filters.status);
  }
  if (filters.collector !== 'all') {
    conditions.push('s.collector = ?');
    params.push(filters.collector);
  }
  if (filters.priority !== 'all') {
    conditions.push('s.priority = ?');
    params.push(filters.priority);
  }
  if (filters.search) {
    const term = `%${filters.search}%`;
    conditions.push(`(
      s.sample_code LIKE ? OR s.patient_name LIKE ? OR p.name LIKE ? OR p.phone LIKE ?
      OR s.test_type LIKE ? OR s.collector LIKE ? OR s.barcode LIKE ? OR s.notes LIKE ?
    )`);
    params.push(term, term, term, term, term, term, term, term);
  }
  const samples = await query(`
    SELECT s.*, o.notes AS order_notes, o.id AS linked_order_id, p.name AS order_patient_name, p.phone AS patient_phone
    FROM samples s
    LEFT JOIN orders o ON o.id = s.order_id
    LEFT JOIN patients p ON p.id = o.patient_id
    ${conditions.length ? `WHERE ${conditions.join(' AND ')}` : ''}
    ORDER BY CASE s.priority WHEN 'STAT' THEN 1 WHEN 'Urgent' THEN 2 ELSE 3 END,
      COALESCE(s.collected_at, s.created_at) DESC, s.id DESC
  `, params);

  const tatByCategory = {
    Hematology: 6,
    Biochemistry: 24,
    Serology: 24,
    Microbiology: 48,
    'Clinical Pathology': 12,
    Pathology: 48,
    Radiology: 4,
    Cardiology: 4,
    Neurology: 24,
    Endoscopy: 24,
    General: 24
  };
  const estimateHoursForTest = (testName) => {
    const row = labTests.find((t) => t.name === testName);
    const desc = String(row?.description || '');
    const match = desc.match(/Estimated price \(UMA master import,\s*([^)]+)\)/i);
    const category = match ? match[1].trim() : 'General';
    if (tatByCategory[category]) return tatByCategory[category];
    const n = testName.toLowerCase();
    if (n.includes('culture') || n.includes('biopsy') || n.includes('histopath')) return 72;
    if (n.includes('x-ray') || n.includes('ecg') || n.includes('usg') || n.includes('echo')) return 4;
    if (n.includes('cbc') || n.includes('hemoglobin') || n.includes('esr')) return 6;
    return 24;
  };

  const enrichedSamples = samples.map((s) => {
    const rawNotes = typeof s.order_notes === 'string' ? s.order_notes : '';
    const testPart = rawNotes.split(' | ')[0] || '';
    const testNames = testPart.split(',').map((v) => v.trim()).filter(Boolean);
    const estimatedHours = testNames.length ? Math.max(...testNames.map(estimateHoursForTest)) : 24;
    const collectedAt = s.collected_at ? new Date(s.collected_at) : (s.created_at ? new Date(s.created_at) : null);
    const baseTime = collectedAt && !Number.isNaN(collectedAt.getTime()) ? collectedAt.getTime() : Date.now();
    const estimatedDelivery = new Date(baseTime + estimatedHours * 60 * 60 * 1000).toISOString();
    return {
      ...s,
      patient_name: s.patient_name || s.order_patient_name || '—',
      test_names: testNames,
      estimated_delivery: estimatedDelivery
    };
  });

  res.render('samples', { samples: enrichedSamples, orders: [], filters, statuses, collectors });
});

app.post('/samples', async (req, res) => {
  const { order_id, sample_code, patient_name, test_type, collector, notes } = req.body;
  const priority = req.body.priority || 'Routine';
  const status = req.body.status || 'Received';
  const orderId = Number(order_id);
  if (!Number.isInteger(orderId) || orderId < 1 || !String(sample_code || '').trim()) {
    return res.status(400).send('Select a lab order and enter a sample code');
  }
  const [linkedOrder] = await query('SELECT id FROM orders WHERE id = ?', [orderId]);
  if (!linkedOrder) return res.status(400).send('The selected lab order does not exist');
  const [duplicateSample] = await query('SELECT id FROM samples WHERE sample_code = ?', [String(sample_code).trim()]);
  if (duplicateSample) return res.status(409).send('A sample with this code already exists');
  const result = await run(
    `INSERT INTO samples (order_id, sample_code, patient_name, test_type, priority, collector, status, notes)
     VALUES (?, ?, ?, ?, ?, ?, ?, ?)`,
    [order_id, sample_code, patient_name, test_type, priority, collector, status, notes]
  );
  const priorityLabel = priority;
  const statusLabel = status;
  await logActivity('📋 Sample Registered', `Sample ${sample_code} - ${patient_name} (Test: ${test_type}, Priority: ${priorityLabel}, Collector: ${collector || 'N/A'})`, 'success', 'sample', result.id);
  broadcast('activity', createActivity('New sample registered', `Sample ${sample_code} for ${patient_name} is now live.`, 'success'));
  broadcast('sample:new', {
    sample_code,
    patient_name,
    test_type,
    priority,
    status
  });
  await emitDashboardUpdate();
  res.redirect('/samples');
});

app.get('/results', async (req, res) => {
  const samples = await query(`
    SELECT s.id, s.sample_code, COALESCE(s.patient_name, p.name) AS patient_name, p.phone AS patient_phone
    FROM samples s
    LEFT JOIN orders o ON o.id = s.order_id
    LEFT JOIN patients p ON p.id = o.patient_id
    ORDER BY s.sample_code
  `);
  const results = await query(`
    SELECT r.*, s.sample_code, COALESCE(s.patient_name, p.name) AS patient_name, p.phone AS patient_phone, s.priority AS sample_priority
    FROM results r
    JOIN samples s ON s.id = r.sample_id
    LEFT JOIN orders o ON o.id = s.order_id
    LEFT JOIN patients p ON p.id = o.patient_id
    ORDER BY CASE s.priority WHEN 'STAT' THEN 1 WHEN 'Urgent' THEN 2 ELSE 3 END, r.created_at DESC
  `);
  res.render('results', { samples, results });
});

app.post('/results', async (req, res) => {
  const { sample_id, test_name, method, result, unit, verified_by } = req.body;
  const status = req.body.status || 'Pending';
  const sampleId = Number(sample_id);
  if (!Number.isInteger(sampleId) || sampleId < 1 || !String(test_name || '').trim() || !String(result || '').trim()) {
    return res.status(400).send('Select a sample and enter the test name and result');
  }
  if (!['Pending', 'Verified'].includes(status)) return res.status(400).send('Result status must be Pending or Verified');
  if (status === 'Verified' && !String(verified_by || '').trim()) {
    return res.status(400).send('Enter who verified the result before marking it Verified');
  }
  const [existingSample] = await query('SELECT id FROM samples WHERE id = ?', [sampleId]);
  if (!existingSample) return res.status(400).send('The selected sample does not exist');
  const isVerified = status === 'Verified';
  const resultData = await run(
    `INSERT INTO results (sample_id, test_name, method, result, unit, status, verified_by, verified_at)
     VALUES (?, ?, ?, ?, ?, ?, ?, ${isVerified ? 'CURRENT_TIMESTAMP' : 'NULL'})`,
    [sampleId, test_name, method, result, unit, status, isVerified ? verified_by : null]
  );
  const [sample] = await query('SELECT sample_code, patient_name FROM samples WHERE id = ?', [sample_id]);
  const statusLabel = status;
  await logActivity('✅ Result Entered', `Sample: ${sample?.sample_code || '?'}, Test: ${test_name}, Result: ${result} ${unit || ''}, Status: ${statusLabel}, Verified By: ${verified_by || 'Pending'}`, 'success', 'result', resultData.id);
  broadcast('activity', createActivity('Result entered', `Result for ${sample?.sample_code || 'sample'} has been recorded.`, 'success'));
  broadcast('result:new', {
    sample_code: sample?.sample_code || '',
    patient_name: sample?.patient_name || '',
    test_name,
    result,
    unit,
    status
  });
  await emitDashboardUpdate();
  res.redirect('/results');
});

app.get('/inventory', async (req, res) => {
  const validDate = (value) => {
    if (!/^\d{4}-\d{2}-\d{2}$/.test(value || '')) return false;
    const parsed = new Date(`${value}T00:00:00.000Z`);
    return !Number.isNaN(parsed.getTime()) && parsed.toISOString().slice(0, 10) === value;
  };
  const fromDate = String(req.query.from || '').trim();
  const toDate = String(req.query.to || '').trim();
  if ((fromDate && !validDate(fromDate)) || (toDate && !validDate(toDate))) {
    return res.status(400).send('Enter a valid report date');
  }
  if (fromDate && toDate && fromDate > toDate) {
    return res.status(400).send('Start date must be on or before end date');
  }

  const categories = (await query("SELECT DISTINCT category FROM inventory WHERE category IS NOT NULL AND TRIM(category) <> '' ORDER BY category"))
    .map((row) => row.category);
  const todayDate = getLocalDateInputValue();
  const expiryDateThrough = addDaysToDateInput(todayDate, NEAR_EXPIRY_DAYS);
  const requestedCategory = String(req.query.category || 'all');
  const requestedStock = String(req.query.stock || 'all');
  const requestedExpiry = String(req.query.expiry || 'all');
  const filters = {
    fromDate,
    toDate,
    category: categories.includes(requestedCategory) ? requestedCategory : 'all',
    stock: ['all', 'low', 'available'].includes(requestedStock) ? requestedStock : 'all',
    expiry: ['all', 'near', 'expired', 'valid', 'unset'].includes(requestedExpiry) ? requestedExpiry : 'all',
    search: String(req.query.search || '').trim().slice(0, 120)
  };
  const conditions = [];
  const params = [];
  if (filters.fromDate) {
    conditions.push('date(updated_at) >= date(?)');
    params.push(filters.fromDate);
  }
  if (filters.toDate) {
    conditions.push('date(updated_at) <= date(?)');
    params.push(filters.toDate);
  }
  if (filters.category !== 'all') {
    conditions.push('category = ?');
    params.push(filters.category);
  }
  if (filters.stock === 'low') conditions.push('quantity <= COALESCE(alert_level, 0)');
  if (filters.stock === 'available') conditions.push('quantity > COALESCE(alert_level, 0)');
  if (filters.expiry === 'near') {
    conditions.push('date(expiry_date) BETWEEN date(?) AND date(?)');
    params.push(todayDate, expiryDateThrough);
  }
  if (filters.expiry === 'expired') {
    conditions.push('date(expiry_date) < date(?)');
    params.push(todayDate);
  }
  if (filters.expiry === 'valid') {
    conditions.push('date(expiry_date) > date(?)');
    params.push(expiryDateThrough);
  }
  if (filters.expiry === 'unset') conditions.push("(expiry_date IS NULL OR TRIM(expiry_date) = '')");
  if (filters.search) {
    const term = `%${filters.search}%`;
    conditions.push('(item_name LIKE ? OR category LIKE ? OR supplier LIKE ? OR location LIKE ?)');
    params.push(term, term, term, term);
  }
  const inventory = await query(`
    SELECT * FROM inventory
    ${conditions.length ? `WHERE ${conditions.join(' AND ')}` : ''}
    ORDER BY updated_at DESC, id DESC
  `, params);
  res.render('inventory', { inventory, categories, filters, todayDate, expiryDateThrough, nearExpiryDays: NEAR_EXPIRY_DAYS });
});

app.post('/inventory', async (req, res) => {
  const { item_name, category, quantity, unit, alert_level, supplier, location } = req.body;
  const expiryDate = String(req.body.expiry_date || '').trim();
  if (expiryDate && !isValidDateInput(expiryDate)) return res.status(400).send('Enter a valid expiry date');
  const invResult = await run(
    `INSERT INTO inventory (item_name, category, quantity, unit, alert_level, supplier, location, expiry_date)
     VALUES (?, ?, ?, ?, ?, ?, ?, ?)`,
    [item_name, category, quantity, unit, alert_level, supplier, location, expiryDate || null]
  );
  await logActivity('📦 Inventory Added', `Item: ${item_name}, Category: ${category}, Qty: ${quantity} ${unit || ''}, Alert Level: ${alert_level}, Expiry: ${expiryDate || 'not set'}, Supplier: ${supplier}, Location: ${location}`, 'success', 'inventory', invResult.id);
  broadcast('activity', createActivity('Inventory updated', `${item_name} was added or refreshed in stock.`, 'success'));
  const [savedItem] = await query('SELECT * FROM inventory WHERE id = ?', [invResult.id]);
  broadcast('inventory:update', {
    ...savedItem,
    expiry_status: getInventoryExpiryStatus(savedItem.expiry_date)
  });
  await emitDashboardUpdate();
  res.redirect('/inventory');
});

const getPharmacyMedicineCatalog = async ({ includeInactive = false } = {}) => {
  const today = getLocalDateInputValue();
  return query(`
    SELECT m.*,
      COALESCE(SUM(CASE WHEN b.quantity > 0 AND date(b.expiry_date) >= date(?) THEN b.quantity ELSE 0 END), 0) AS available_quantity,
      MIN(CASE WHEN b.quantity > 0 AND date(b.expiry_date) >= date(?) THEN b.expiry_date END) AS next_expiry,
      MIN(CASE WHEN b.quantity > 0 AND date(b.expiry_date) >= date(?) THEN b.mrp END) AS next_mrp
    FROM pharmacy_medicines m
    LEFT JOIN pharmacy_batches b ON b.medicine_id = m.id
    WHERE (? = 1 OR m.active = 1)
    GROUP BY m.id
    ORDER BY m.name COLLATE NOCASE
  `, [today, today, today, includeInactive ? 1 : 0]);
};

const createPharmacyRequest = async (req, res, sourceType) => {
  const recordId = Number(req.params.id);
  const medicineId = Number(req.body.medicine_id);
  const quantity = Number(req.body.quantity);
  const dosage = String(req.body.dosage || '').trim().slice(0, 120);
  const frequency = String(req.body.frequency || '').trim().slice(0, 120);
  const duration = String(req.body.duration || '').trim().slice(0, 120);
  const instructions = String(req.body.instructions || '').trim().slice(0, 500);
  if (!Number.isInteger(recordId) || recordId < 1 || !Number.isInteger(medicineId) || medicineId < 1 ||
      !Number.isInteger(quantity) || quantity < 1 || quantity > 10000) {
    return res.status(400).send('Select a valid medicine and enter a whole-number quantity');
  }
  const [medicine] = await query('SELECT id FROM pharmacy_medicines WHERE id = ? AND active = 1', [medicineId]);
  if (!medicine) return res.status(400).send('The selected medicine is not active in Pharmacy Inventory');

  let patientId;
  let doctorId;
  if (sourceType === 'OPD') {
    const [visit] = await query(
      "SELECT id, patient_id, doctor_id, status FROM opd_visits WHERE id = ? AND status IN ('Consultation', 'Completed')",
      [recordId]
    );
    if (!visit) return res.status(400).send('A prescription can only be added to a consultation or completed OPD visit');
    patientId = visit.patient_id;
    doctorId = visit.doctor_id;
  } else {
    const [admission] = await query(
      `SELECT id, patient_id, doctor_id, status, discharged_at, closed_at
       FROM ipd_admissions WHERE id = ?`,
      [recordId]
    );
    if (!admission || isClosedIpdAdmission(admission)) return res.status(400).send('Select an active IPD admission');
    patientId = admission.patient_id;
    doctorId = admission.doctor_id;
  }

  await run(
    `INSERT INTO pharmacy_requests
      (source_type, opd_visit_id, ipd_admission_id, patient_id, doctor_id, medicine_id, dosage, frequency, duration, quantity_requested, instructions, prescribed_by)
     VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
    [sourceType, sourceType === 'OPD' ? recordId : null, sourceType === 'IPD' ? recordId : null,
      patientId, doctorId, medicineId, dosage || null, frequency || null, duration || null, quantity,
      instructions || null, req.adminUser?.email || null]
  );
  await logActivity('💊 Pharmacy Prescription Added', `${sourceType} medication request recorded for patient #${patientId}`, 'info', sourceType === 'OPD' ? 'opd_visit' : 'ipd_admission', recordId, req.adminUser?.email);
  res.redirect(sourceType === 'OPD' ? `/opd/${recordId}#pharmacy-prescription` : `/ipd/${recordId}#pharmacy-indent`);
};

app.get('/pharmacy', async (_req, res) => {
  const today = getLocalDateInputValue();
  const expiryThrough = addDaysToDateInput(today, NEAR_EXPIRY_DAYS);
  const [medicineCount, lowStockCount, nearExpiryCount, expiredCount, todaySales] = await Promise.all([
    query('SELECT COUNT(*) AS count FROM pharmacy_medicines WHERE active = 1'),
    query(`SELECT COUNT(*) AS count FROM pharmacy_medicines m
      WHERE COALESCE((SELECT SUM(b.quantity) FROM pharmacy_batches b
        WHERE b.medicine_id = m.id AND date(b.expiry_date) >= date(?)), 0) <= m.reorder_level`, [today]),
    query(`SELECT COUNT(*) AS count FROM pharmacy_batches
      WHERE quantity > 0 AND date(expiry_date) BETWEEN date(?) AND date(?)`, [today, expiryThrough]),
    query(`SELECT COUNT(*) AS count FROM pharmacy_batches
      WHERE quantity > 0 AND date(expiry_date) < date(?)`, [today]),
    query(`SELECT COALESCE(SUM(total_amount - returned_amount), 0) AS amount, COUNT(*) AS count
      FROM pharmacy_sales WHERE date(created_at) = date(?)`, [today])
  ]);
  res.render('pharmacy', {
    current: 'pharmacy',
    stats: {
      medicines: medicineCount[0].count,
      lowStock: lowStockCount[0].count,
      nearExpiry: nearExpiryCount[0].count,
      expired: expiredCount[0].count,
      todaySales: Number(todaySales[0].amount || 0),
      todayTransactions: todaySales[0].count
    },
    nearExpiryDays: NEAR_EXPIRY_DAYS
  });
});

app.get('/pharmacy/inventory', async (req, res) => {
  const today = getLocalDateInputValue();
  const expiryThrough = addDaysToDateInput(today, NEAR_EXPIRY_DAYS);
  const requestedExpiry = String(req.query.expiry || 'all');
  const filters = {
    expiry: ['all', 'near', 'expired', 'valid', 'unset'].includes(requestedExpiry) ? requestedExpiry : 'all',
    search: String(req.query.search || '').trim().slice(0, 120)
  };
  const conditions = [];
  const params = [];
  if (filters.expiry === 'near') {
    conditions.push('date(b.expiry_date) BETWEEN date(?) AND date(?)');
    params.push(today, expiryThrough);
  } else if (filters.expiry === 'expired') {
    conditions.push('date(b.expiry_date) < date(?)');
    params.push(today);
  } else if (filters.expiry === 'valid') {
    conditions.push('date(b.expiry_date) > date(?)');
    params.push(expiryThrough);
  } else if (filters.expiry === 'unset') {
    conditions.push("(b.expiry_date IS NULL OR TRIM(b.expiry_date) = '')");
  }
  if (filters.search) {
    const term = `%${filters.search}%`;
    conditions.push('(m.name LIKE ? OR b.batch_number LIKE ? OR COALESCE(s.name, \'\') LIKE ? OR COALESCE(b.invoice_reference, \'\') LIKE ?)');
    params.push(term, term, term, term);
  }
  const [medicines, batches, suppliers, movements, requisitions, purchaseOrders] = await Promise.all([
    getPharmacyMedicineCatalog({ includeInactive: true }),
    query(`SELECT b.*, m.name AS medicine_name, m.strength, m.dosage_form, s.name AS supplier_name
      FROM pharmacy_batches b
      JOIN pharmacy_medicines m ON m.id = b.medicine_id
      LEFT JOIN pharmacy_suppliers s ON s.id = b.supplier_id
      ${conditions.length ? `WHERE ${conditions.join(' AND ')}` : ''}
      ORDER BY date(b.expiry_date), m.name COLLATE NOCASE, b.id`, params),
    query('SELECT id, name, phone FROM pharmacy_suppliers WHERE active = 1 ORDER BY name COLLATE NOCASE'),
    query(`SELECT sm.*, m.name AS medicine_name, b.batch_number
      FROM pharmacy_stock_movements sm
      JOIN pharmacy_medicines m ON m.id = sm.medicine_id
      JOIN pharmacy_batches b ON b.id = sm.batch_id
      ORDER BY sm.id DESC LIMIT 50`),
    query(`SELECT r.*, m.name AS medicine_name, m.strength, s.name AS supplier_name
      FROM pharmacy_purchase_requisitions r
      JOIN pharmacy_medicines m ON m.id = r.medicine_id
      JOIN pharmacy_suppliers s ON s.id = r.supplier_id
      ORDER BY r.id DESC LIMIT 100`),
    query(`SELECT po.*, r.request_number, m.name AS medicine_name, m.strength,
        s.name AS supplier_name, (po.quantity_ordered - po.quantity_received) AS quantity_remaining
      FROM pharmacy_purchase_orders po
      JOIN pharmacy_purchase_requisitions r ON r.id = po.requisition_id
      JOIN pharmacy_medicines m ON m.id = po.medicine_id
      JOIN pharmacy_suppliers s ON s.id = po.supplier_id
      ORDER BY po.id DESC LIMIT 100`)
  ]);
  res.render('pharmacy-inventory', {
    current: 'pharmacy',
    medicines,
    batches,
    suppliers,
    todayDate: today,
    expiryDateThrough: expiryThrough,
    nearExpiryDays: NEAR_EXPIRY_DAYS,
    filters,
    movements,
    requisitions,
    purchaseOrders,
    msg: String(req.query.msg || ''),
    error: String(req.query.error || '')
  });
});

app.post('/pharmacy/suppliers', async (req, res) => {
  const name = String(req.body.name || '').trim().slice(0, 120);
  const contactPerson = String(req.body.contact_person || '').trim().slice(0, 120);
  const phone = String(req.body.phone || '').trim().slice(0, 40);
  const email = String(req.body.email || '').trim().slice(0, 254);
  if (!name) return res.status(400).send('Supplier name is required');
  await run(
    `INSERT INTO pharmacy_suppliers (name, contact_person, phone, email)
     VALUES (?, ?, ?, ?)
     ON CONFLICT(name) DO UPDATE SET contact_person = excluded.contact_person,
       phone = excluded.phone, email = excluded.email, active = 1`,
    [name, contactPerson || null, phone || null, email || null]
  );
  res.redirect('/pharmacy/inventory?msg=supplierSaved#suppliers');
});

app.post('/pharmacy/medicines', async (req, res) => {
  const name = String(req.body.name || '').trim().slice(0, 160);
  const genericName = String(req.body.generic_name || '').trim().slice(0, 160);
  const strength = String(req.body.strength || '').trim().slice(0, 80);
  const dosageForm = String(req.body.dosage_form || '').trim().slice(0, 80);
  const manufacturer = String(req.body.manufacturer || '').trim().slice(0, 120);
  const unit = String(req.body.unit || 'units').trim().slice(0, 40) || 'units';
  const reorderLevel = Number(req.body.reorder_level || 0);
  if (!name || !Number.isInteger(reorderLevel) || reorderLevel < 0 || reorderLevel > 1000000) {
    return res.status(400).send('Enter a medicine name and valid whole-number reorder level');
  }
  try {
    await run(
      `INSERT INTO pharmacy_medicines (name, generic_name, strength, dosage_form, manufacturer, unit, reorder_level)
       VALUES (?, ?, ?, ?, ?, ?, ?)`,
      [name, genericName || null, strength || null, dosageForm || null, manufacturer || null, unit, reorderLevel]
    );
  } catch (error) {
    if (error.code === 'SQLITE_CONSTRAINT') return res.status(409).send('A medicine with this name already exists');
    throw error;
  }
  await logActivity('💊 Pharmacy Medicine Created', `${name} added to Pharmacy Inventory`, 'success', 'pharmacy_medicine');
  res.redirect('/pharmacy/inventory?msg=medicineSaved#medicines');
});

app.post('/pharmacy/medicines/:id/update', async (req, res) => {
  const medicineId = Number(req.params.id);
  const name = String(req.body.name || '').trim().slice(0, 160);
  const genericName = String(req.body.generic_name || '').trim().slice(0, 160);
  const strength = String(req.body.strength || '').trim().slice(0, 80);
  const dosageForm = String(req.body.dosage_form || '').trim().slice(0, 80);
  const manufacturer = String(req.body.manufacturer || '').trim().slice(0, 120);
  const unit = String(req.body.unit || 'units').trim().slice(0, 40) || 'units';
  const reorderLevel = Number(req.body.reorder_level || 0);
  const active = req.body.active === '1' ? 1 : 0;
  if (!Number.isInteger(medicineId) || medicineId < 1 || !name ||
      !Number.isInteger(reorderLevel) || reorderLevel < 0 || reorderLevel > 1000000) {
    return res.status(400).send('Enter valid medicine details');
  }
  try {
    const result = await run(
      `UPDATE pharmacy_medicines SET name = ?, generic_name = ?, strength = ?, dosage_form = ?,
        manufacturer = ?, unit = ?, reorder_level = ?, active = ?, updated_at = CURRENT_TIMESTAMP
       WHERE id = ?`,
      [name, genericName || null, strength || null, dosageForm || null, manufacturer || null, unit, reorderLevel, active, medicineId]
    );
    if (!result.changes) return res.status(404).send('Medicine not found');
  } catch (error) {
    if (error.code === 'SQLITE_CONSTRAINT') return res.status(409).send('A medicine with this name already exists');
    throw error;
  }
  res.redirect('/pharmacy/inventory?msg=medicineUpdated#medicines');
});

app.post('/pharmacy/requisitions', async (req, res) => {
  const medicineId = Number(req.body.medicine_id);
  const supplierId = Number(req.body.supplier_id);
  const quantity = Number(req.body.quantity_requested);
  const notes = String(req.body.notes || '').trim().slice(0, 500);
  if (!Number.isInteger(medicineId) || medicineId < 1 || !Number.isInteger(supplierId) || supplierId < 1 ||
      !Number.isInteger(quantity) || quantity < 1 || quantity > 1000000) {
    return res.status(400).send('Select an active medicine and supplier and enter a valid requested quantity');
  }
  const [[medicine], [supplier]] = await Promise.all([
    query('SELECT id FROM pharmacy_medicines WHERE id = ? AND active = 1', [medicineId]),
    query('SELECT id FROM pharmacy_suppliers WHERE id = ? AND active = 1', [supplierId])
  ]);
  if (!medicine || !supplier) return res.status(400).send('The selected medicine or supplier is inactive');
  const created = await run(`INSERT INTO pharmacy_purchase_requisitions
    (medicine_id, supplier_id, quantity_requested, notes, requested_by)
    VALUES (?, ?, ?, ?, ?)`,
  [medicineId, supplierId, quantity, notes || null, req.adminUser?.email || null]);
  const requestNumber = generatePharmacyProcurementNumber('REQ', created.id);
  await run('UPDATE pharmacy_purchase_requisitions SET request_number = ? WHERE id = ?', [requestNumber, created.id]);
  await logActivity('📝 Pharmacy Purchase Requisition', `${requestNumber} · ${quantity} units requested`, 'info', 'pharmacy_requisition', created.id, req.adminUser?.email);
  res.redirect('/pharmacy/inventory?msg=requisitionSaved#requisitions');
});

app.post('/pharmacy/requisitions/:id/purchase-order', async (req, res) => {
  const requisitionId = Number(req.params.id);
  const quantity = Number(req.body.quantity_ordered);
  const purchasePrice = Number(req.body.purchase_price);
  const mrp = Number(req.body.mrp);
  if (!Number.isInteger(requisitionId) || requisitionId < 1 || !Number.isInteger(quantity) || quantity < 1 ||
      quantity > 1000000 || !Number.isFinite(purchasePrice) || purchasePrice < 0 ||
      !Number.isFinite(mrp) || mrp <= 0) {
    return res.status(400).send('Enter a valid order quantity, purchase price, and MRP');
  }
  try {
    const purchaseOrderId = await withDatabaseTransaction(async () => {
      const [requisition] = await query('SELECT * FROM pharmacy_purchase_requisitions WHERE id = ?', [requisitionId]);
      if (!requisition || requisition.status !== 'Pending') {
        throw new PharmacyWorkflowError('Only a pending purchase requisition can be approved into a purchase order', 409);
      }
      const created = await run(`INSERT INTO pharmacy_purchase_orders
        (requisition_id, medicine_id, supplier_id, quantity_ordered, purchase_price, mrp, status, ordered_by)
        VALUES (?, ?, ?, ?, ?, ?, 'Approved', ?)`,
      [requisition.id, requisition.medicine_id, requisition.supplier_id, quantity,
        roundCurrency(purchasePrice), roundCurrency(mrp), req.adminUser?.email || null]);
      const orderNumber = generatePharmacyProcurementNumber('PO', created.id);
      await run('UPDATE pharmacy_purchase_orders SET order_number = ? WHERE id = ?', [orderNumber, created.id]);
      await run(`UPDATE pharmacy_purchase_requisitions SET status = 'Approved', approved_by = ?, updated_at = CURRENT_TIMESTAMP
        WHERE id = ?`, [req.adminUser?.email || null, requisitionId]);
      return created.id;
    });
    await logActivity('📑 Pharmacy Purchase Order Approved', `Purchase order #${purchaseOrderId} created from requisition #${requisitionId}`, 'success', 'pharmacy_purchase_order', purchaseOrderId, req.adminUser?.email);
    return res.redirect('/pharmacy/inventory?msg=poCreated#purchase-orders');
  } catch (error) {
    if (error instanceof PharmacyWorkflowError) return res.status(error.status).send(error.message);
    throw error;
  }
});

app.post('/pharmacy/batches', async (req, res) => {
  const purchaseOrderId = Number(req.body.purchase_order_id);
  const batchNumber = String(req.body.batch_number || '').trim().slice(0, 80);
  const expiryDate = String(req.body.expiry_date || '').trim();
  const quantity = Number(req.body.quantity);
  const invoiceReference = String(req.body.invoice_reference || '').trim().slice(0, 120);
  const discrepancyNote = String(req.body.discrepancy_note || '').trim().slice(0, 500);
  const today = getLocalDateInputValue();
  if (!Number.isInteger(purchaseOrderId) || purchaseOrderId < 1 || !batchNumber || !invoiceReference ||
      !Number.isInteger(quantity) || quantity < 1 || quantity > 1000000 ||
      !isValidDateInput(expiryDate) || expiryDate <= today) {
    return res.status(400).send('Enter a valid purchase order, batch, future expiry date, quantity, and supplier invoice');
  }
  let receipt;
  try {
    receipt = await withDatabaseTransaction(async () => {
      const [purchaseOrder] = await query(`SELECT po.*, r.request_number
        FROM pharmacy_purchase_orders po
        JOIN pharmacy_purchase_requisitions r ON r.id = po.requisition_id
        WHERE po.id = ?`, [purchaseOrderId]);
      if (!purchaseOrder || !['Approved', 'Partially received'].includes(purchaseOrder.status)) {
        throw new PharmacyWorkflowError('Select an approved purchase order that still has quantity to receive');
      }
      const remainingOrderQuantity = Number(purchaseOrder.quantity_ordered) - Number(purchaseOrder.quantity_received);
      if (quantity > remainingOrderQuantity) {
        throw new PharmacyWorkflowError(`Only ${remainingOrderQuantity} units remain on this purchase order`);
      }
      const [existing] = await query(
        'SELECT * FROM pharmacy_batches WHERE medicine_id = ? AND batch_number = ?',
        [purchaseOrder.medicine_id, batchNumber]
      );
      let batchId;
      let previousQuantity = 0;
      if (existing) {
        const sameBatchDetails = existing.expiry_date === expiryDate &&
          Number(existing.purchase_price) === Number(purchaseOrder.purchase_price) &&
          Number(existing.mrp) === Number(purchaseOrder.mrp) &&
          Number(existing.supplier_id || 0) === Number(purchaseOrder.supplier_id);
        if (!sameBatchDetails) throw new PharmacyWorkflowError('This batch number already exists with different expiry, price, or supplier details', 409);
        batchId = existing.id;
        previousQuantity = Number(existing.quantity);
        await run('UPDATE pharmacy_batches SET quantity = quantity + ?, invoice_reference = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
          [quantity, invoiceReference, batchId]);
      } else {
        const created = await run(
          `INSERT INTO pharmacy_batches
            (medicine_id, batch_number, expiry_date, quantity, purchase_price, mrp, supplier_id, invoice_reference)
           VALUES (?, ?, ?, ?, ?, ?, ?, ?)`,
          [purchaseOrder.medicine_id, batchNumber, expiryDate, quantity, purchaseOrder.purchase_price,
            purchaseOrder.mrp, purchaseOrder.supplier_id, invoiceReference]
        );
        batchId = created.id;
      }
      const grn = await run(`INSERT INTO pharmacy_goods_receipts
        (purchase_order_id, batch_id, quantity_received, supplier_invoice, discrepancy_note, received_by)
        VALUES (?, ?, ?, ?, ?, ?)`,
      [purchaseOrderId, batchId, quantity, invoiceReference, discrepancyNote || null, req.adminUser?.email || null]);
      await run(`INSERT INTO pharmacy_stock_movements
        (medicine_id, batch_id, movement_type, quantity, quantity_before, quantity_after, reference_type, reference_id, notes, performed_by)
        VALUES (?, ?, 'GRN', ?, ?, ?, 'GRN', ?, ?, ?)`,
      [purchaseOrder.medicine_id, batchId, quantity, previousQuantity, previousQuantity + quantity, grn.id,
        discrepancyNote ? `${invoiceReference} · Discrepancy: ${discrepancyNote}` : invoiceReference,
        req.adminUser?.email || null]);

      const receivedAfter = Number(purchaseOrder.quantity_received) + quantity;
      const orderStatus = receivedAfter >= Number(purchaseOrder.quantity_ordered) ? 'Received' : 'Partially received';
      await run(`UPDATE pharmacy_purchase_orders SET quantity_received = ?, status = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?`,
        [receivedAfter, orderStatus, purchaseOrderId]);
      if (orderStatus === 'Received') {
        await run(`UPDATE pharmacy_purchase_requisitions SET status = 'Received', updated_at = CURRENT_TIMESTAMP
          WHERE id = ?`, [purchaseOrder.requisition_id]);
      }
      return { id: batchId, grnId: grn.id, orderNumber: purchaseOrder.order_number, orderStatus };
    });
  } catch (error) {
    if (error instanceof PharmacyWorkflowError) return res.status(error.status).send(error.message);
    throw error;
  }
  await logActivity('📦 Pharmacy Stock Received', `${receipt.orderNumber} · ${quantity} units of ${batchNumber} received through GRN #${receipt.grnId}`, 'success', 'pharmacy_batch', receipt.id, req.adminUser?.email);
  await emitDashboardUpdate();
  res.redirect('/pharmacy/inventory?msg=batchReceived#batches');
});

app.post('/opd/:id/pharmacy-prescriptions', (req, res) => createPharmacyRequest(req, res, 'OPD'));
app.post('/ipd/:id/pharmacy-prescriptions', (req, res) => createPharmacyRequest(req, res, 'IPD'));

app.get('/pharmacy/pos', async (req, res) => {
  const requestedSource = String(req.query.source_type || 'Counter').toUpperCase();
  const sourceType = ['COUNTER', 'OPD', 'IPD'].includes(requestedSource) ? requestedSource : 'COUNTER';
  const sourceId = Number(req.query.source_id) || null;
  const today = getLocalDateInputValue();
  const [opdVisits, ipdAdmissions, catalog] = await Promise.all([
    query(`SELECT DISTINCT v.id, v.visit_code, v.patient_id, v.visit_date, v.status,
        p.name AS patient_name, d.name AS doctor_name, 'UHID-' || printf('%06d', p.id) AS uhid
      FROM opd_visits v
      JOIN patients p ON p.id = v.patient_id
      JOIN doctors d ON d.id = v.doctor_id
      JOIN pharmacy_requests r ON r.opd_visit_id = v.id
      WHERE v.status <> 'Cancelled' AND r.status IN ('Pending', 'Partially dispensed')
      ORDER BY v.visit_date DESC, v.id DESC LIMIT 200`),
    query(`SELECT DISTINCT a.id, a.admission_id, a.patient_id, a.status,
        p.name AS patient_name, d.name AS doctor_name, 'UHID-' || printf('%06d', p.id) AS uhid
      FROM ipd_admissions a
      JOIN patients p ON p.id = a.patient_id
      LEFT JOIN doctors d ON d.id = a.doctor_id
      JOIN pharmacy_requests r ON r.ipd_admission_id = a.id
      WHERE a.status NOT IN ('Discharged', 'Closed') AND a.discharged_at IS NULL AND a.closed_at IS NULL
        AND r.status IN ('Pending', 'Partially dispensed')
      ORDER BY a.created_at DESC, a.id DESC LIMIT 200`),
    getPharmacyMedicineCatalog()
  ]);

  let sourceRecord = null;
  let pharmacyRequests = [];
  if (sourceId && sourceType !== 'COUNTER') {
    if (sourceType === 'OPD') {
      [sourceRecord] = await query(`SELECT v.id, v.visit_code, v.patient_id, v.doctor_id, v.visit_date,
          v.diagnosis, v.consultation_notes, p.name AS patient_name, p.phone AS patient_phone,
          d.name AS doctor_name, 'UHID-' || printf('%06d', p.id) AS uhid
        FROM opd_visits v JOIN patients p ON p.id = v.patient_id
        JOIN doctors d ON d.id = v.doctor_id
        WHERE v.id = ? AND v.status <> 'Cancelled'`, [sourceId]);
      if (sourceRecord) {
        pharmacyRequests = await query(`SELECT r.*, m.name AS medicine_name, m.strength, m.dosage_form, m.unit,
            (r.quantity_requested - r.quantity_dispensed) AS quantity_remaining,
            COALESCE((SELECT SUM(b.quantity) FROM pharmacy_batches b
              WHERE b.medicine_id = m.id AND date(b.expiry_date) >= date(?)), 0) AS available_quantity
          FROM pharmacy_requests r JOIN pharmacy_medicines m ON m.id = r.medicine_id
          WHERE r.source_type = 'OPD' AND r.opd_visit_id = ? AND r.status IN ('Pending', 'Partially dispensed')
          ORDER BY r.created_at, r.id`, [today, sourceId]);
      }
    } else {
      [sourceRecord] = await query(`SELECT a.id, a.admission_id, a.patient_id, a.doctor_id, a.status,
          a.treatment_plan, a.doctor_assessment, p.name AS patient_name, p.phone AS patient_phone,
          d.name AS doctor_name, 'UHID-' || printf('%06d', p.id) AS uhid
        FROM ipd_admissions a JOIN patients p ON p.id = a.patient_id
        LEFT JOIN doctors d ON d.id = a.doctor_id
        WHERE a.id = ? AND a.status NOT IN ('Discharged', 'Closed')
          AND a.discharged_at IS NULL AND a.closed_at IS NULL`, [sourceId]);
      if (sourceRecord) {
        pharmacyRequests = await query(`SELECT r.*, m.name AS medicine_name, m.strength, m.dosage_form, m.unit,
            (r.quantity_requested - r.quantity_dispensed) AS quantity_remaining,
            COALESCE((SELECT SUM(b.quantity) FROM pharmacy_batches b
              WHERE b.medicine_id = m.id AND date(b.expiry_date) >= date(?)), 0) AS available_quantity
          FROM pharmacy_requests r JOIN pharmacy_medicines m ON m.id = r.medicine_id
          WHERE r.source_type = 'IPD' AND r.ipd_admission_id = ? AND r.status IN ('Pending', 'Partially dispensed')
          ORDER BY r.created_at, r.id`, [today, sourceId]);
      }
    }
  }

  res.render('pharmacy-pos', {
    current: 'pharmacy',
    sourceType,
    sourceId: sourceId || '',
    sourceRecord,
    sourceError: sourceId && sourceType !== 'COUNTER' && !sourceRecord ? 'The selected patient visit or admission is not available for dispensing.' : '',
    opdVisits,
    ipdAdmissions,
    catalog,
    pharmacyRequests,
    nearExpiryDays: NEAR_EXPIRY_DAYS,
    today,
    error: String(req.query.error || '')
  });
});

app.post('/pharmacy/pos', async (req, res) => {
  const sourceType = String(req.body.source_type || '').toUpperCase();
  const sourceId = Number(req.body.source_id) || null;
  const paymentMode = String(req.body.payment_mode || '');
  const discountPercent = Number(req.body.discount_percent || 0);
  const taxPercent = Number(req.body.tax_percent || 0);
  const allowPartial = req.body.allow_partial === '1';
  const customerName = String(req.body.customer_name || '').trim().slice(0, 120);
  const customerPhone = String(req.body.customer_phone || '').trim().slice(0, 40);
  const medicineIds = Array.isArray(req.body.medicine_id) ? req.body.medicine_id : [req.body.medicine_id].filter(Boolean);
  const quantities = Array.isArray(req.body.quantity) ? req.body.quantity : [req.body.quantity].filter((value) => value !== undefined);
  const requestIds = Array.isArray(req.body.request_id) ? req.body.request_id : [req.body.request_id].filter((value) => value !== undefined);
  const errors = [];
  if (!['COUNTER', 'OPD', 'IPD'].includes(sourceType)) errors.push('Select Counter, OPD, or IPD sale');
  if (sourceType !== 'COUNTER' && (!Number.isInteger(sourceId) || sourceId < 1)) errors.push('Load a valid OPD visit or IPD admission first');
  if (!['Cash', 'UPI', 'Card', 'Approved credit'].includes(paymentMode)) errors.push('Select a valid payment mode');
  if (paymentMode === 'Approved credit' && sourceType === 'COUNTER') errors.push('Approved credit is only available for linked OPD/IPD sales');
  if (!Number.isFinite(discountPercent) || discountPercent < 0 || discountPercent > 100 ||
      !Number.isFinite(taxPercent) || taxPercent < 0 || taxPercent > 100) {
    errors.push('Discount and tax must be between 0 and 100 percent');
  }
  if (sourceType === 'COUNTER' && !customerName) errors.push('Customer name is required for a counter sale');
  if (!medicineIds.length || medicineIds.length !== quantities.length || medicineIds.length > 40) {
    errors.push('Add between 1 and 40 valid medicine lines');
  }
  const cart = medicineIds.map((medicineId, index) => ({
    medicineId: Number(medicineId),
    quantity: Number(quantities[index]),
    requestId: requestIds[index] ? Number(requestIds[index]) : null
  })).filter((item) => item.quantity !== 0 || sourceType === 'COUNTER');
  if (cart.some((item) => !Number.isInteger(item.medicineId) || item.medicineId < 1 ||
      !Number.isInteger(item.quantity) || item.quantity < (sourceType === 'COUNTER' ? 1 : 0) || item.quantity > 10000)) {
    errors.push('Medicine quantities must be whole numbers within the allowed range');
  }
  if (sourceType !== 'COUNTER' && (cart.some((item) => !Number.isInteger(item.requestId) || item.requestId < 1) ||
      new Set(cart.map((item) => item.requestId)).size !== cart.length)) {
    errors.push('Only unique outstanding prescriptions or indents can be dispensed from OPD/IPD');
  }
  if (errors.length) return res.status(400).send(errors.join('. '));

  try {
    const sale = await withDatabaseTransaction(async () => {
      let linkedRecord = null;
      if (sourceType === 'OPD') {
        [linkedRecord] = await query(`SELECT v.id, v.patient_id, v.doctor_id, v.status, p.name AS patient_name
          FROM opd_visits v JOIN patients p ON p.id = v.patient_id WHERE v.id = ?`, [sourceId]);
        if (!linkedRecord || linkedRecord.status === 'Cancelled') throw new PharmacyWorkflowError('The OPD visit is not available for dispensing');
      } else if (sourceType === 'IPD') {
        [linkedRecord] = await query(`SELECT a.id, a.patient_id, a.doctor_id, a.status, a.discharged_at, a.closed_at, p.name AS patient_name
          FROM ipd_admissions a JOIN patients p ON p.id = a.patient_id WHERE a.id = ?`, [sourceId]);
        if (!linkedRecord || isClosedIpdAdmission(linkedRecord)) throw new PharmacyWorkflowError('The IPD admission is closed or unavailable for dispensing');
      }

      const today = getLocalDateInputValue();
      const demands = [];
      let subtotal = 0;
      let discountTotal = 0;
      let taxTotal = 0;
      let shortageTotal = 0;
      for (const item of cart) {
        if (item.quantity === 0) continue;
        const [medicine] = await query('SELECT id, name FROM pharmacy_medicines WHERE id = ? AND active = 1', [item.medicineId]);
        if (!medicine) throw new PharmacyWorkflowError('A selected medicine is no longer active');
        if (sourceType !== 'COUNTER') {
          const [request] = await query(`SELECT * FROM pharmacy_requests WHERE id = ? AND medicine_id = ?
            AND source_type = ? AND ${sourceType === 'OPD' ? 'opd_visit_id' : 'ipd_admission_id'} = ?
            AND status IN ('Pending', 'Partially dispensed')`,
          [item.requestId, item.medicineId, sourceType, sourceId]);
          if (!request) throw new PharmacyWorkflowError('The selected prescription/indent is not outstanding for this patient');
          const remaining = Number(request.quantity_requested) - Number(request.quantity_dispensed);
          if (item.quantity > remaining) throw new PharmacyWorkflowError(`Requested quantity exceeds the remaining prescription for ${medicine.name}`);
          item.request = request;
        }
        const batches = await query(`SELECT id, batch_number, expiry_date, quantity, mrp
          FROM pharmacy_batches
          WHERE medicine_id = ? AND quantity > 0 AND date(expiry_date) >= date(?)
          ORDER BY date(expiry_date), datetime(received_at), id`, [item.medicineId, today]);
        const available = batches.reduce((sum, batch) => sum + Number(batch.quantity), 0);
        const dispensed = Math.min(item.quantity, available);
        if (!dispensed) throw new PharmacyWorkflowError(`No unexpired stock is available for ${medicine.name}`);
        if (dispensed < item.quantity && !allowPartial) {
          throw new PharmacyWorkflowError(`Only ${available} unexpired units of ${medicine.name} are available. Allow partial fulfilment or receive more stock.`);
        }
        let remainingToAllocate = dispensed;
        const allocations = [];
        for (const batch of batches) {
          if (remainingToAllocate === 0) break;
          const batchQuantity = Math.min(remainingToAllocate, Number(batch.quantity));
          allocations.push({ ...batch, quantity: batchQuantity });
          remainingToAllocate -= batchQuantity;
        }
        for (const allocation of allocations) {
          const lineSubtotal = roundCurrency(allocation.quantity * Number(allocation.mrp));
          const lineDiscount = roundCurrency(lineSubtotal * discountPercent / 100);
          const lineTax = roundCurrency((lineSubtotal - lineDiscount) * taxPercent / 100);
          allocation.lineSubtotal = lineSubtotal;
          allocation.lineDiscount = lineDiscount;
          allocation.lineTax = lineTax;
          allocation.lineTotal = roundCurrency(lineSubtotal - lineDiscount + lineTax);
          subtotal = roundCurrency(subtotal + lineSubtotal);
          discountTotal = roundCurrency(discountTotal + lineDiscount);
          taxTotal = roundCurrency(taxTotal + lineTax);
        }
        const shortage = item.quantity - dispensed;
        shortageTotal += shortage;
        demands.push({ ...item, medicine, dispensed, shortage, allocations });
      }
      if (!demands.length) throw new PharmacyWorkflowError('No prescription items were selected for dispensing');
      const totalAmount = roundCurrency(subtotal - discountTotal + taxTotal);
      if (totalAmount <= 0) throw new PharmacyWorkflowError('The sale total must be greater than zero');

      const paymentStatus = paymentMode === 'Approved credit' ? 'Credit' : 'Paid';
      const amountPaid = paymentStatus === 'Paid' ? totalAmount : 0;
      const balanceDue = roundCurrency(totalAmount - amountPaid);
      const saleResult = await run(`INSERT INTO pharmacy_sales
        (source_type, opd_visit_id, ipd_admission_id, patient_id, doctor_id, customer_name, customer_phone,
         payment_mode, payment_status, subtotal, discount_total, tax_total, total_amount, amount_paid, balance_due, status, sold_by)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      [sourceType, sourceType === 'OPD' ? sourceId : null, sourceType === 'IPD' ? sourceId : null,
        linkedRecord?.patient_id || null, linkedRecord?.doctor_id || null,
        sourceType === 'COUNTER' ? customerName : linkedRecord?.patient_name || null,
        sourceType === 'COUNTER' ? customerPhone || null : null,
        paymentMode, paymentStatus, subtotal, discountTotal, taxTotal, totalAmount, amountPaid, balanceDue,
        shortageTotal ? 'Partially fulfilled' : 'Completed', req.adminUser?.email || null]);
      const invoiceNumber = generatePharmacyInvoiceNumber(saleResult.id);
      await run('UPDATE pharmacy_sales SET invoice_number = ? WHERE id = ?', [invoiceNumber, saleResult.id]);

      for (const demand of demands) {
        const demandResult = await run(`INSERT INTO pharmacy_sale_demands
          (sale_id, medicine_id, request_id, quantity_requested, quantity_dispensed, shortage_quantity)
          VALUES (?, ?, ?, ?, ?, ?)`,
        [saleResult.id, demand.medicineId, demand.requestId, demand.quantity, demand.dispensed, demand.shortage]);
        for (const allocation of demand.allocations) {
          const [currentBatch] = await query('SELECT quantity FROM pharmacy_batches WHERE id = ?', [allocation.id]);
          const previousQuantity = Number(currentBatch?.quantity);
          if (!currentBatch || previousQuantity < allocation.quantity) {
            throw new PharmacyWorkflowError('Batch stock changed during checkout. Reload the POS and try again', 409);
          }
          const update = await run(`UPDATE pharmacy_batches SET quantity = quantity - ?, updated_at = CURRENT_TIMESTAMP
            WHERE id = ? AND quantity >= ?`, [allocation.quantity, allocation.id, allocation.quantity]);
          if (update.changes !== 1) throw new PharmacyWorkflowError('Batch stock changed during checkout. Reload the POS and try again', 409);
          await run(`INSERT INTO pharmacy_sale_items
            (sale_id, demand_id, medicine_id, batch_id, quantity, unit_price, discount_percent, tax_percent,
             line_subtotal, line_discount, line_tax, line_total)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
          [saleResult.id, demandResult.id, demand.medicineId, allocation.id, allocation.quantity, allocation.mrp,
            discountPercent, taxPercent, allocation.lineSubtotal, allocation.lineDiscount, allocation.lineTax, allocation.lineTotal]);
          await run(`INSERT INTO pharmacy_stock_movements
            (medicine_id, batch_id, movement_type, quantity, quantity_before, quantity_after, reference_type, reference_id, notes, performed_by)
            VALUES (?, ?, 'SALE', ?, ?, ?, 'SALE', ?, ?, ?)`,
          [demand.medicineId, allocation.id, -allocation.quantity, previousQuantity, previousQuantity - allocation.quantity,
            saleResult.id, invoiceNumber, req.adminUser?.email || null]);
        }
        if (demand.request) {
          const newDispensed = Number(demand.request.quantity_dispensed) + demand.dispensed;
          const requestStatus = newDispensed >= Number(demand.request.quantity_requested) ? 'Dispensed' : 'Partially dispensed';
          await run('UPDATE pharmacy_requests SET quantity_dispensed = ?, status = ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
            [newDispensed, requestStatus, demand.request.id]);
        }
      }

      if (sourceType === 'IPD') {
        const itemsDescription = demands.map((demand) => `${demand.medicine.name} × ${demand.dispensed}`).join(', ');
        await run(`INSERT INTO ipd_charges (admission_id, department, service_name, description, amount, status, posted_by)
          VALUES (?, 'Pharmacy', ?, ?, ?, 'Posted', ?)`,
        [sourceId, `Pharmacy POS ${invoiceNumber}`, itemsDescription, totalAmount, req.adminUser?.email || null]);
        if (paymentStatus === 'Paid') {
          await run(`INSERT INTO ipd_payments (admission_id, payment_type, amount, payment_mode, reference, notes, recorded_by)
            VALUES (?, 'Settlement', ?, ?, ?, ?, ?)`,
          [sourceId, totalAmount, paymentMode, invoiceNumber, 'Pharmacy POS sale', req.adminUser?.email || null]);
        }
      }
      return { id: saleResult.id, invoiceNumber, totalAmount, paymentStatus, sourceType, sourceId, shortageTotal };
    });

    if (sale.sourceType === 'IPD') {
      await refreshIpdChargeStage(sale.sourceId);
      await refreshIpdPaymentState(sale.sourceId, '');
    }
    await logActivity('🧾 Pharmacy POS Sale', `${sale.invoiceNumber} · ${sale.paymentStatus} · ₹${sale.totalAmount.toFixed(2)}${sale.shortageTotal ? ` · ${sale.shortageTotal} units pending` : ''}`, 'success', 'pharmacy_sale', sale.id, req.adminUser?.email);
    await emitDashboardUpdate();
    return res.redirect(`/pharmacy/sales/${sale.id}`);
  } catch (error) {
    if (error instanceof PharmacyWorkflowError) return res.status(error.status).send(error.message);
    throw error;
  }
});

app.get('/pharmacy/sales/:id', async (req, res) => {
  const saleId = Number(req.params.id);
  if (!Number.isInteger(saleId) || saleId < 1) return res.status(400).send('Invalid Pharmacy invoice');
  const [sale] = await query(`SELECT s.*, p.name AS patient_name, p.phone AS patient_phone,
      d.name AS doctor_name, v.visit_code, a.admission_id
    FROM pharmacy_sales s
    LEFT JOIN patients p ON p.id = s.patient_id
    LEFT JOIN doctors d ON d.id = s.doctor_id
    LEFT JOIN opd_visits v ON v.id = s.opd_visit_id
    LEFT JOIN ipd_admissions a ON a.id = s.ipd_admission_id
    WHERE s.id = ?`, [saleId]);
  if (!sale) return res.status(404).send('Pharmacy invoice not found');
  const [items, returns] = await Promise.all([
    query(`SELECT si.*, m.name AS medicine_name, m.strength, m.unit, b.batch_number, b.expiry_date
      FROM pharmacy_sale_items si
      JOIN pharmacy_medicines m ON m.id = si.medicine_id
      JOIN pharmacy_batches b ON b.id = si.batch_id
      WHERE si.sale_id = ? ORDER BY si.id`, [saleId]),
    query(`SELECT r.*, m.name AS medicine_name, b.batch_number
      FROM pharmacy_returns r
      JOIN pharmacy_sale_items si ON si.id = r.sale_item_id
      JOIN pharmacy_medicines m ON m.id = si.medicine_id
      JOIN pharmacy_batches b ON b.id = si.batch_id
      WHERE r.sale_id = ? ORDER BY r.id DESC`, [saleId])
  ]);
  res.render('pharmacy-receipt', { current: 'pharmacy', sale, items, returns, returned: req.query.returned === '1' });
});

app.post('/pharmacy/sales/:id/returns', async (req, res) => {
  const saleId = Number(req.params.id);
  const itemId = Number(req.body.sale_item_id);
  const quantity = Number(req.body.quantity);
  const resalable = req.body.resalable === '1';
  const reason = String(req.body.reason || '').trim().slice(0, 500);
  if (!Number.isInteger(saleId) || saleId < 1 || !Number.isInteger(itemId) || itemId < 1 ||
      !Number.isInteger(quantity) || quantity < 1 || !reason ||
      !['0', '1'].includes(String(req.body.resalable))) {
    return res.status(400).send('Enter a valid return quantity, stock disposition, and reason');
  }
  try {
    const result = await withDatabaseTransaction(async () => {
      const [sale] = await query('SELECT * FROM pharmacy_sales WHERE id = ?', [saleId]);
      const [item] = await query(`SELECT si.*, b.expiry_date, b.quantity AS batch_quantity
        FROM pharmacy_sale_items si JOIN pharmacy_batches b ON b.id = si.batch_id
        WHERE si.id = ? AND si.sale_id = ?`, [itemId, saleId]);
      if (!sale || !item) throw new PharmacyWorkflowError('Sale or sale item not found', 404);
      const remaining = Number(item.quantity) - Number(item.returned_quantity);
      if (quantity > remaining) throw new PharmacyWorkflowError(`Only ${remaining} units of this item remain eligible for return`);
      if (resalable && item.expiry_date < getLocalDateInputValue()) {
        throw new PharmacyWorkflowError('An expired batch cannot be returned to saleable stock. Quarantine it instead');
      }
      const refundAmount = roundCurrency((Number(item.line_total) / Number(item.quantity)) * quantity);
      const returnResult = await run(`INSERT INTO pharmacy_returns
        (sale_id, sale_item_id, quantity, resalable, refund_amount, reason, processed_by)
        VALUES (?, ?, ?, ?, ?, ?, ?)`,
      [saleId, itemId, quantity, resalable ? 1 : 0, refundAmount, reason, req.adminUser?.email || null]);
      const returnedQuantity = Number(item.returned_quantity) + quantity;
      await run('UPDATE pharmacy_sale_items SET returned_quantity = ? WHERE id = ?', [returnedQuantity, itemId]);

      const before = Number(item.batch_quantity);
      const after = resalable ? before + quantity : before;
      if (resalable) {
        await run('UPDATE pharmacy_batches SET quantity = quantity + ?, updated_at = CURRENT_TIMESTAMP WHERE id = ?',
          [quantity, item.batch_id]);
      } else {
        await run(`INSERT INTO pharmacy_quarantine (return_id, medicine_id, batch_id, quantity, reason)
          VALUES (?, ?, ?, ?, ?)`, [returnResult.id, item.medicine_id, item.batch_id, quantity, reason]);
      }
      await run(`INSERT INTO pharmacy_stock_movements
        (medicine_id, batch_id, movement_type, quantity, quantity_before, quantity_after, reference_type, reference_id, notes, performed_by)
        VALUES (?, ?, ?, ?, ?, ?, 'RETURN', ?, ?, ?)`,
      [item.medicine_id, item.batch_id, resalable ? 'RETURN' : 'QUARANTINE', resalable ? quantity : 0,
        before, after, returnResult.id, reason, req.adminUser?.email || null]);

      const returnedAmount = roundCurrency(Number(sale.returned_amount) + refundAmount);
      const balanceDue = roundCurrency(Math.max(Number(sale.balance_due) - refundAmount, 0));
      const [saleItems] = await query(`SELECT
          COALESCE(SUM(quantity), 0) AS quantity,
          COALESCE(SUM(returned_quantity), 0) AS returned_quantity
        FROM pharmacy_sale_items WHERE sale_id = ?`, [saleId]);
      const saleStatus = Number(saleItems.quantity) === Number(saleItems.returned_quantity)
        ? 'Returned'
        : 'Partially returned';
      const paymentStatus = returnedAmount >= Number(sale.total_amount)
        ? 'Refunded'
        : sale.payment_mode === 'Approved credit' ? 'Credit' : 'Partially refunded';
      await run(`UPDATE pharmacy_sales SET returned_amount = ?, balance_due = ?, status = ?, payment_status = ?
        WHERE id = ?`, [returnedAmount, balanceDue, saleStatus, paymentStatus, saleId]);

      if (sale.ipd_admission_id) {
        await run(`INSERT INTO ipd_charges (admission_id, department, service_name, description, amount, status, posted_by)
          VALUES (?, 'Pharmacy', ?, ?, ?, 'Posted', ?)`,
        [sale.ipd_admission_id, `Pharmacy return credit ${sale.invoice_number}`, reason, -refundAmount, req.adminUser?.email || null]);
        if (sale.payment_mode !== 'Approved credit') {
          await run(`INSERT INTO ipd_payments (admission_id, payment_type, amount, payment_mode, reference, notes, recorded_by)
            VALUES (?, 'Refund', ?, ?, ?, ?, ?)`,
          [sale.ipd_admission_id, refundAmount, sale.payment_mode, sale.invoice_number, `Pharmacy return: ${reason}`, req.adminUser?.email || null]);
        }
      }
      return { invoiceNumber: sale.invoice_number, refundAmount, ipdAdmissionId: sale.ipd_admission_id };
    });

    if (result.ipdAdmissionId) await refreshIpdPaymentState(result.ipdAdmissionId, '');
    await logActivity('↩️ Pharmacy Sale Return', `${result.invoiceNumber} · refund/credit ₹${result.refundAmount.toFixed(2)} · ${resalable ? 'restocked' : 'quarantined'}`, 'warning', 'pharmacy_sale', saleId, req.adminUser?.email);
    await emitDashboardUpdate();
    return res.redirect(`/pharmacy/sales/${saleId}?returned=1`);
  } catch (error) {
    if (error instanceof PharmacyWorkflowError) return res.status(error.status).send(error.message);
    throw error;
  }
});

app.get('/pharmacy/reports', async (req, res) => {
  const today = getLocalDateInputValue();
  const requestedFrom = String(req.query.from || today);
  const requestedTo = String(req.query.to || today);
  if (!isValidDateInput(requestedFrom) || !isValidDateInput(requestedTo)) {
    return res.status(400).send('Enter valid POS report dates');
  }
  if (requestedFrom > requestedTo) return res.status(400).send('Start date must be on or before end date');
  const requestedSource = String(req.query.source_type || 'all').toUpperCase();
  const requestedPayment = String(req.query.payment_status || 'all').toLowerCase();
  const requestedReturns = String(req.query.returns || 'all').toLowerCase();
  const filters = {
    from: requestedFrom,
    to: requestedTo,
    sourceType: ['all', 'OPD', 'IPD', 'COUNTER'].includes(requestedSource) ? requestedSource : 'all',
    paymentStatus: ['all', 'paid', 'credit', 'refunded'].includes(requestedPayment) ? requestedPayment : 'all',
    returns: ['all', 'none', 'partial', 'full'].includes(requestedReturns) ? requestedReturns : 'all',
    search: String(req.query.search || '').trim().slice(0, 120)
  };
  const conditions = ['date(s.created_at) BETWEEN date(?) AND date(?)'];
  const params = [filters.from, filters.to];
  if (filters.sourceType !== 'all') {
    conditions.push('s.source_type = ?');
    params.push(filters.sourceType);
  }
  if (filters.paymentStatus === 'paid') {
    conditions.push("s.payment_status IN ('Paid', 'Partially refunded', 'Refunded')");
  } else if (filters.paymentStatus === 'credit') {
    conditions.push("s.payment_status = 'Credit'");
  } else if (filters.paymentStatus === 'refunded') {
    conditions.push("s.returned_amount > 0");
  }
  if (filters.returns === 'none') conditions.push('s.returned_amount = 0');
  if (filters.returns === 'partial') conditions.push('s.returned_amount > 0 AND s.returned_amount < s.total_amount');
  if (filters.returns === 'full') conditions.push('s.returned_amount >= s.total_amount');
  if (filters.search) {
    const term = `%${filters.search}%`;
    conditions.push(`(s.invoice_number LIKE ? OR COALESCE(p.name, s.customer_name, '') LIKE ?
      OR COALESCE(p.phone, s.customer_phone, '') LIKE ?
      OR EXISTS (SELECT 1 FROM pharmacy_sale_items si JOIN pharmacy_medicines m ON m.id = si.medicine_id
        WHERE si.sale_id = s.id AND m.name LIKE ?))`);
    params.push(term, term, term, term);
  }
  const sales = await query(`SELECT s.*, p.name AS patient_name, p.phone AS patient_phone,
      d.name AS doctor_name, v.visit_code, a.admission_id,
      (SELECT group_concat(m.name || ' × ' || si.quantity, ', ')
        FROM pharmacy_sale_items si JOIN pharmacy_medicines m ON m.id = si.medicine_id
        WHERE si.sale_id = s.id) AS medicine_summary
    FROM pharmacy_sales s
    LEFT JOIN patients p ON p.id = s.patient_id
    LEFT JOIN doctors d ON d.id = s.doctor_id
    LEFT JOIN opd_visits v ON v.id = s.opd_visit_id
    LEFT JOIN ipd_admissions a ON a.id = s.ipd_admission_id
    WHERE ${conditions.join(' AND ')}
    ORDER BY datetime(s.created_at) DESC, s.id DESC`, params);
  const saleIds = sales.map((sale) => sale.id);
  let items = [];
  let returns = [];
  if (saleIds.length) {
    const placeholders = saleIds.map(() => '?').join(', ');
    [items, returns] = await Promise.all([
      query(`SELECT si.*, m.name AS medicine_name, m.strength, m.unit,
          b.batch_number, b.expiry_date
        FROM pharmacy_sale_items si
        JOIN pharmacy_medicines m ON m.id = si.medicine_id
        JOIN pharmacy_batches b ON b.id = si.batch_id
        WHERE si.sale_id IN (${placeholders}) ORDER BY si.id`, saleIds),
      query(`SELECT r.*, m.name AS medicine_name, b.batch_number
        FROM pharmacy_returns r
        JOIN pharmacy_sale_items si ON si.id = r.sale_item_id
        JOIN pharmacy_medicines m ON m.id = si.medicine_id
        JOIN pharmacy_batches b ON b.id = si.batch_id
        WHERE r.sale_id IN (${placeholders}) ORDER BY r.id DESC`, saleIds)
    ]);
  }
  const summary = sales.reduce((totals, sale) => {
    totals.gross += Number(sale.total_amount || 0);
    totals.refunds += Number(sale.returned_amount || 0);
    totals.net += Number(sale.total_amount || 0) - Number(sale.returned_amount || 0);
    totals.paid += Math.max(Number(sale.amount_paid || 0) - Number(sale.returned_amount || 0), 0);
    totals.due += Number(sale.balance_due || 0);
    return totals;
  }, { gross: 0, refunds: 0, net: 0, paid: 0, due: 0 });
  res.render('pharmacy-sales-report', {
    current: 'pharmacy',
    sales,
    items,
    returns,
    filters,
    summary: Object.fromEntries(Object.entries(summary).map(([key, value]) => [key, roundCurrency(value)]))
  });
});

app.get('/reports', async (req, res) => {
  const hasLegacyFilters = ['from', 'to', 'priority', 'verification', 'search']
    .some((key) => Object.prototype.hasOwnProperty.call(req.query, key));
  if (req.query.category !== 'lab' && !hasLegacyFilters) {
    return res.render('reports', {
      landing: true,
      reports: [],
      filters: {
        fromDate: '',
        toDate: '',
        priority: 'all',
        verification: 'all',
        search: ''
      }
    });
  }

  const validDate = (value) => {
    if (!/^\d{4}-\d{2}-\d{2}$/.test(value || '')) return false;
    const parsed = new Date(`${value}T00:00:00.000Z`);
    return !Number.isNaN(parsed.getTime()) && parsed.toISOString().slice(0, 10) === value;
  };
  const fromDate = String(req.query.from || '').trim();
  const toDate = String(req.query.to || '').trim();
  if ((fromDate && !validDate(fromDate)) || (toDate && !validDate(toDate))) {
    return res.status(400).send('Enter a valid report date');
  }
  if (fromDate && toDate && fromDate > toDate) {
    return res.status(400).send('Start date must be on or before end date');
  }
  const requestedPriority = String(req.query.priority || 'all');
  const requestedVerification = String(req.query.verification || 'all');
  const filters = {
    fromDate,
    toDate,
    priority: ['all', 'Routine', 'Urgent', 'STAT'].includes(requestedPriority) ? requestedPriority : 'all',
    verification: ['all', 'pending', 'verified'].includes(requestedVerification) ? requestedVerification : 'all',
    search: String(req.query.search || '').trim().slice(0, 120)
  };
  const conditions = [];
  const params = [];
  if (filters.fromDate) {
    conditions.push('date(COALESCE(s.collected_at, s.created_at)) >= date(?)');
    params.push(filters.fromDate);
  }
  if (filters.toDate) {
    conditions.push('date(COALESCE(s.collected_at, s.created_at)) <= date(?)');
    params.push(filters.toDate);
  }
  if (filters.priority !== 'all') {
    conditions.push('s.priority = ?');
    params.push(filters.priority);
  }
  if (filters.verification === 'pending') conditions.push("COALESCE(TRIM(r.verified_by), '') = ''");
  if (filters.verification === 'verified') conditions.push("COALESCE(TRIM(r.verified_by), '') <> ''");
  if (filters.search) {
    const term = `%${filters.search}%`;
    conditions.push(`(
      s.sample_code LIKE ? OR s.patient_name LIKE ? OR r.test_name LIKE ?
      OR s.test_type LIKE ? OR r.result LIKE ? OR r.verified_by LIKE ?
    )`);
    params.push(term, term, term, term, term, term);
  }
  const reports = await query(`
    SELECT s.sample_code, COALESCE(s.patient_name, p.name) AS patient_name,
      s.priority AS sample_priority, s.test_type, s.status, r.test_name, r.result,
      r.status AS result_status, r.verified_by, r.verified_at
    FROM samples s
    LEFT JOIN orders o ON o.id = s.order_id
    LEFT JOIN patients p ON p.id = o.patient_id
    LEFT JOIN results r ON r.sample_id = s.id
    ${conditions.length ? `WHERE ${conditions.join(' AND ')}` : ''}
    ORDER BY COALESCE(s.collected_at, s.created_at) DESC, s.id DESC, r.id DESC
  `, params);
  res.render('reports', { landing: false, reports, filters });
});

app.get('/reports/opd', async (req, res) => {
  const validDate = (value) => {
    if (!/^\d{4}-\d{2}-\d{2}$/.test(value || '')) return false;
    const parsed = new Date(`${value}T00:00:00.000Z`);
    return !Number.isNaN(parsed.getTime()) && parsed.toISOString().slice(0, 10) === value;
  };
  const fromDate = String(req.query.from || '').trim();
  const toDate = String(req.query.to || '').trim();
  if ((fromDate && !validDate(fromDate)) || (toDate && !validDate(toDate))) {
    return res.status(400).send('Enter a valid report date');
  }
  if (fromDate && toDate && fromDate > toDate) {
    return res.status(400).send('Start date must be on or before end date');
  }

  const [departmentRows, doctorRows, statusRows] = await Promise.all([
    query(`SELECT DISTINCT TRIM(specialty) AS specialty FROM doctors
      WHERE specialty IS NOT NULL AND TRIM(specialty) <> '' ORDER BY specialty`),
    query('SELECT id, name, specialty FROM doctors ORDER BY name, id'),
    query(`SELECT DISTINCT status FROM opd_visits
      WHERE status IS NOT NULL AND TRIM(status) <> '' ORDER BY status`)
  ]);
  const departments = departmentRows.map((row) => row.specialty);
  const statuses = statusRows.map((row) => row.status);
  const requestedDepartment = String(req.query.department || 'all').trim();
  const requestedDoctor = String(req.query.doctor || 'all').trim();
  const requestedStatus = String(req.query.status || 'all').trim();
  const requestedVisitType = String(req.query.visit_type || 'all').trim();
  const requestedFeeStatus = String(req.query.fee_status || 'all').trim();
  const filters = {
    fromDate,
    toDate,
    department: departments.includes(requestedDepartment) ? requestedDepartment : 'all',
    doctor: doctorRows.some((doctor) => String(doctor.id) === requestedDoctor) ? requestedDoctor : 'all',
    status: statuses.includes(requestedStatus) ? requestedStatus : 'all',
    visitType: ['all', 'Appointment', 'Walk-in'].includes(requestedVisitType) ? requestedVisitType : 'all',
    feeStatus: ['all', 'Paid', 'Pending', 'Waived'].includes(requestedFeeStatus) ? requestedFeeStatus : 'all',
    search: String(req.query.search || '').trim().slice(0, 120)
  };
  const conditions = [];
  const params = [];
  if (filters.fromDate) {
    conditions.push('date(v.visit_date) >= date(?)');
    params.push(filters.fromDate);
  }
  if (filters.toDate) {
    conditions.push('date(v.visit_date) <= date(?)');
    params.push(filters.toDate);
  }
  if (filters.department !== 'all') {
    conditions.push('TRIM(d.specialty) = ? COLLATE NOCASE');
    params.push(filters.department);
  }
  if (filters.doctor !== 'all') {
    conditions.push('v.doctor_id = ?');
    params.push(Number(filters.doctor));
  }
  if (filters.status !== 'all') {
    conditions.push('v.status = ?');
    params.push(filters.status);
  }
  if (filters.visitType !== 'all') {
    conditions.push('v.visit_type = ?');
    params.push(filters.visitType);
  }
  if (filters.feeStatus !== 'all') {
    conditions.push('v.fee_status = ?');
    params.push(filters.feeStatus);
  }
  if (filters.search) {
    const term = `%${filters.search}%`;
    conditions.push(`(
      v.visit_code LIKE ? OR p.name LIKE ? OR p.phone LIKE ? OR d.name LIKE ? OR d.specialty LIKE ?
      OR v.chief_complaint LIKE ? OR v.diagnosis LIKE ? OR v.consultation_notes LIKE ?
      OR COALESCE(t.test_names, '') LIKE ?
      OR EXISTS (
        SELECT 1 FROM orders o
        WHERE o.opd_visit_id = v.id AND COALESCE(o.status, '') <> 'Cancelled' AND o.notes LIKE ?
      )
    )`);
    params.push(term, term, term, term, term, term, term, term, term, term);
  }

  const visits = await query(`
    SELECT v.id, v.visit_code, v.visit_type, v.visit_date, v.appointment_at, v.queue_number,
      v.consultation_fee, v.fee_status, v.payment_mode, v.status, v.chief_complaint,
      v.temperature_c, v.pulse_bpm, v.blood_pressure, v.spo2_percent,
      v.assessment_notes, v.diagnosis, v.consultation_notes, v.review_notes, v.doctor_decision,
      ('UHID-' || printf('%06d', p.id)) AS patient_uhid, p.name AS patient_name, p.phone AS patient_phone,
      d.name AS doctor_name, d.specialty AS department,
      COALESCE(
        NULLIF(TRIM(t.test_names), ''),
        (SELECT group_concat(o.notes, '; ') FROM orders o
         WHERE o.opd_visit_id = v.id AND COALESCE(o.status, '') <> 'Cancelled'),
        ''
      ) AS requested_tests,
      COALESCE(
        (SELECT group_concat('#' || o.id, ', ') FROM orders o
         WHERE o.opd_visit_id = v.id AND COALESCE(o.status, '') <> 'Cancelled'),
        ''
      ) AS test_orders,
      COALESCE(
        (SELECT COALESCE(NULLIF(TRIM(u.name), ''), NULLIF(TRIM(a.user_name), ''), 'Unassigned')
         FROM activity_log a
         LEFT JOIN admin_users u ON lower(u.email) = lower(a.user_name)
         WHERE a.resource_type = 'opd_visit' AND a.resource_id = v.id
         ORDER BY a.id ASC LIMIT 1),
        'Unassigned'
      ) AS recorded_by
    FROM opd_visits v
    JOIN patients p ON p.id = v.patient_id
    JOIN doctors d ON d.id = v.doctor_id
    LEFT JOIN opd_visit_test_records t ON t.opd_visit_id = v.id
    ${conditions.length ? `WHERE ${conditions.join(' AND ')}` : ''}
    ORDER BY date(v.visit_date) DESC, v.queue_number DESC, v.id DESC
  `, params);

  res.render('opd-reports', { visits, departments, doctors: doctorRows, statuses, filters });
});

app.get('/reports/finance', async (req, res) => {
  const today = getLocalDateInputValue();
  const mode = req.query.mode === 'daily' ? 'daily' : 'range';
  const validDate = (value) => {
    if (!/^\d{4}-\d{2}-\d{2}$/.test(value || '')) return false;
    const parsed = new Date(`${value}T00:00:00.000Z`);
    return !Number.isNaN(parsed.getTime()) && parsed.toISOString().slice(0, 10) === value;
  };

  let fromDate;
  let toDate;
  if (mode === 'daily') {
    const selectedDate = String(req.query.date || req.query.from || today);
    if (!validDate(selectedDate)) return res.status(400).send('Enter a valid report date');
    fromDate = selectedDate;
    toDate = selectedDate;
  } else {
    fromDate = String(req.query.from || today);
    toDate = String(req.query.to || today);
    if (!validDate(fromDate) || !validDate(toDate)) return res.status(400).send('Enter a valid report date range');
    if (fromDate > toDate) return res.status(400).send('Start date must be on or before end date');
  }

  const requestedDepartment = String(req.query.department || 'all');
  const department = ['all', 'opd', 'ipd', 'pharmacy', 'lab'].includes(requestedDepartment) ? requestedDepartment : 'all';
  const requestedType = String(req.query.entry_type || 'all');
  const entryType = ['all', 'collection', 'charge', 'lab_order_value'].includes(requestedType) ? requestedType : 'all';
  const selectedUser = String(req.query.user || '');
  const search = String(req.query.search || '').trim().slice(0, 120);

  const loadOpdVisits = department === 'all' || department === 'opd';
  const loadIpdCharges = department === 'all' || department === 'ipd';
  const loadPharmacyCharges = department === 'all' || department === 'pharmacy';
  const loadIpdPayments = department === 'all' || department === 'ipd';
  const loadLabOrders = department === 'all' || department === 'lab';
  const [opdVisits, ipdCharges, pharmacyCharges, ipdPayments, labSamples, labTests] = await Promise.all([
    loadOpdVisits ? query(`
      SELECT v.id, v.visit_code, v.created_at, v.consultation_fee, v.fee_status, v.payment_mode,
             p.id AS patient_id, p.name AS patient_name, d.name AS doctor_name, d.specialty,
             COALESCE(
               (SELECT COALESCE(NULLIF(TRIM(u.name), ''), NULLIF(TRIM(al.user_name), ''), 'Unassigned')
                FROM activity_log al
                LEFT JOIN admin_users u ON lower(u.email) = lower(al.user_name)
                WHERE al.resource_type = 'opd_visit' AND al.resource_id = v.id
                ORDER BY al.id ASC LIMIT 1),
               'Unassigned'
             ) AS user_name
      FROM opd_visits v
      JOIN patients p ON p.id = v.patient_id
      JOIN doctors d ON d.id = v.doctor_id
      WHERE date(v.created_at) BETWEEN date(?) AND date(?)
      ORDER BY datetime(v.created_at) DESC, v.id DESC
    `, [fromDate, toDate]) : [],
    loadIpdCharges ? query(`
      SELECT c.id, c.department, c.service_name, c.description, c.amount, c.status, c.charge_date AS occurred_at,
             a.admission_id, p.id AS patient_id, p.name AS patient_name,
             CASE
               WHEN instr(COALESCE(c.posted_by, ''), '@') > 0 THEN COALESCE(NULLIF(TRIM(u.name), ''), 'Unassigned')
               ELSE COALESCE(NULLIF(TRIM(c.posted_by), ''), 'Unassigned')
             END AS user_name
      FROM ipd_charges c
      JOIN ipd_admissions a ON a.id = c.admission_id
      JOIN patients p ON p.id = a.patient_id
      LEFT JOIN admin_users u ON lower(u.email) = lower(c.posted_by)
      WHERE lower(TRIM(c.department)) <> 'pharmacy'
        AND date(c.charge_date) BETWEEN date(?) AND date(?)
      ORDER BY datetime(c.charge_date) DESC, c.id DESC
    `, [fromDate, toDate]) : [],
    loadPharmacyCharges ? query(`
      SELECT c.id, c.department, c.service_name, c.description, c.amount, c.status, c.charge_date AS occurred_at,
             a.admission_id, p.id AS patient_id, p.name AS patient_name,
             CASE
               WHEN instr(COALESCE(c.posted_by, ''), '@') > 0 THEN COALESCE(NULLIF(TRIM(u.name), ''), 'Unassigned')
               ELSE COALESCE(NULLIF(TRIM(c.posted_by), ''), 'Unassigned')
             END AS user_name
      FROM ipd_charges c
      JOIN ipd_admissions a ON a.id = c.admission_id
      JOIN patients p ON p.id = a.patient_id
      LEFT JOIN admin_users u ON lower(u.email) = lower(c.posted_by)
      WHERE lower(TRIM(c.department)) = 'pharmacy'
        AND date(c.charge_date) BETWEEN date(?) AND date(?)
      ORDER BY datetime(c.charge_date) DESC, c.id DESC
    `, [fromDate, toDate]) : [],
    loadIpdPayments ? query(`
      SELECT pay.id, pay.payment_type, pay.amount, pay.payment_mode, pay.reference, pay.payment_date AS occurred_at,
             a.admission_id, p.id AS patient_id, p.name AS patient_name,
             COALESCE(NULLIF(TRIM(pay.recorded_by), ''), 'Unassigned') AS user_name
      FROM ipd_payments pay
      JOIN ipd_admissions a ON a.id = pay.admission_id
      JOIN patients p ON p.id = a.patient_id
      WHERE date(pay.payment_date) BETWEEN date(?) AND date(?)
      ORDER BY datetime(pay.payment_date) DESC, pay.id DESC
    `, [fromDate, toDate]) : [],
    loadLabOrders ? query(`
      SELECT o.id AS order_id, o.order_date, o.billing_status, o.payment_mode, o.discount, o.notes,
             p.id AS patient_id, p.name AS patient_name,
             s.id AS sample_id, s.sample_code, s.test_type, s.collected_at, s.created_at AS sample_created_at,
             s.collector
      FROM samples s
      JOIN orders o ON o.id = s.order_id
      JOIN patients p ON p.id = o.patient_id
      WHERE date(COALESCE(s.collected_at, s.created_at)) BETWEEN date(?) AND date(?)
      ORDER BY datetime(COALESCE(s.collected_at, s.created_at)) DESC, s.id DESC
    `, [fromDate, toDate]) : [],
    loadLabOrders ? query('SELECT name, price FROM lab_tests') : []
  ]);

  const records = [];
  for (const visit of opdVisits) {
    const feeStatus = visit.fee_status || 'Pending';
    const feeAmount = Number(visit.consultation_fee || 0);
    const waived = feeStatus === 'Waived';
    const paid = feeStatus === 'Paid';
    records.push({
      key: `opd-fee-${visit.id}`,
      date: visit.created_at,
      department: 'OPD · Consultation',
      departmentKey: 'opd',
      kind: paid ? 'collection' : 'charge',
      kindLabel: paid ? 'Collection · OPD consultation fee' : 'Billed OPD consultation fee',
      patientName: visit.patient_name,
      patientId: visit.patient_id,
      reference: visit.visit_code,
      details: [visit.doctor_name, visit.specialty].filter(Boolean).join(' · '),
      amount: feeAmount,
      includedAmount: waived ? 0 : feeAmount,
      status: feeStatus,
      paymentMode: paid ? visit.payment_mode || '—' : '—',
      userNames: [visit.user_name || 'Unassigned']
    });
  }

  for (const charge of ipdCharges) {
    records.push({
      key: `ipd-charge-${charge.id}`,
      date: charge.occurred_at,
      department: `IPD · ${charge.department}`,
      departmentKey: 'ipd',
      kind: 'charge',
      kindLabel: 'Billed charge',
      patientName: charge.patient_name,
      patientId: charge.patient_id,
      reference: charge.admission_id,
      details: [charge.service_name, charge.description].filter(Boolean).join(' · '),
      amount: Number(charge.amount || 0),
      includedAmount: charge.status === 'Cancelled' ? 0 : Number(charge.amount || 0),
      status: charge.status || 'Pending',
      paymentMode: '—',
      userNames: [charge.user_name || 'Unassigned']
    });
  }

  for (const charge of pharmacyCharges) {
    records.push({
      key: `pharmacy-charge-${charge.id}`,
      date: charge.occurred_at,
      department: 'Pharmacy · IPD',
      departmentKey: 'pharmacy',
      kind: 'charge',
      kindLabel: 'Billed pharmacy charge',
      patientName: charge.patient_name,
      patientId: charge.patient_id,
      reference: charge.admission_id,
      details: [charge.service_name, charge.description].filter(Boolean).join(' · '),
      amount: Number(charge.amount || 0),
      includedAmount: charge.status === 'Cancelled' ? 0 : Number(charge.amount || 0),
      status: charge.status || 'Pending',
      paymentMode: '—',
      userNames: [charge.user_name || 'Unassigned']
    });
  }

  for (const payment of ipdPayments) {
    const refund = payment.payment_type === 'Refund';
    records.push({
      key: `ipd-payment-${payment.id}`,
      date: payment.occurred_at,
      department: 'IPD',
      departmentKey: 'ipd',
      kind: 'collection',
      kindLabel: refund ? 'Refund' : `Collection · ${payment.payment_type}`,
      patientName: payment.patient_name,
      patientId: payment.patient_id,
      reference: payment.admission_id,
      details: payment.reference || payment.payment_type,
      amount: Number(payment.amount || 0) * (refund ? -1 : 1),
      includedAmount: Number(payment.amount || 0) * (refund ? -1 : 1),
      status: payment.payment_type,
      paymentMode: payment.payment_mode || '—',
      userNames: [payment.user_name || 'Unassigned']
    });
  }

  const catalogPrices = new Map(labTests.map((test) => [test.name.trim().toLowerCase(), Number(test.price)]));
  const labOrders = new Map();
  for (const sample of labSamples) {
    let order = labOrders.get(sample.order_id);
    if (!order) {
      order = {
        orderId: sample.order_id,
        orderDate: sample.order_date,
        billingStatus: sample.billing_status,
        paymentMode: sample.payment_mode,
        discount: Number(sample.discount || 0),
        notes: sample.notes || '',
        patientName: sample.patient_name,
        patientId: sample.patient_id,
        samples: [],
        userNames: new Set()
      };
      labOrders.set(sample.order_id, order);
    }
    const collectedAt = sample.collected_at || sample.sample_created_at;
    order.samples.push({
      code: sample.sample_code,
      testType: sample.test_type,
      collectedAt
    });
    const collector = (sample.collector || '').trim();
    order.userNames.add(collector || 'Unassigned');
  }

  for (const order of labOrders.values()) {
    const orderedTests = order.notes.split(' | ')[0].split(',').map((name) => name.trim()).filter(Boolean);
    const testNames = orderedTests.length
      ? orderedTests
      : [...new Set(order.samples.flatMap((sample) => (sample.testType || '').split(',').map((name) => name.trim()).filter(Boolean)))];
    const hasCatalogPrices = testNames.length > 0 && testNames.every((name) => catalogPrices.has(name.toLowerCase()));
    const subtotal = hasCatalogPrices ? testNames.reduce((sum, name) => sum + catalogPrices.get(name.toLowerCase()), 0) : null;
    const catalogValue = subtotal === null ? null : Math.max(subtotal - Math.round((subtotal * order.discount) / 100), 0);
    const sortedSamples = order.samples.slice().sort((left, right) => new Date(left.collectedAt) - new Date(right.collectedAt));
    const collectionDates = [...new Set(order.samples.map((sample) => sample.collectedAt))].sort();
    records.push({
      key: `lab-order-${order.orderId}`,
      date: sortedSamples[0]?.collectedAt || order.orderDate,
      department: 'Lab · Test Record',
      departmentKey: 'lab',
      kind: 'lab_order_value',
      kindLabel: 'Catalog order value · not payment',
      patientName: order.patientName,
      patientId: order.patientId,
      reference: `Order #${order.orderId}`,
      details: [
        testNames.join(', ') || 'Test details unavailable',
        `${order.samples.length} sample${order.samples.length === 1 ? '' : 's'}: ${order.samples.map((sample) => sample.code).join(', ')}`,
        `Collected: ${collectionDates.map((date) => new Date(date).toLocaleString('en-IN', { dateStyle: 'short', timeStyle: 'short' })).join('; ')}`
      ].join(' · '),
      amount: catalogValue,
      includedAmount: catalogValue || 0,
      status: order.billingStatus || 'Unpaid',
      paymentMode: order.paymentMode || '—',
      userNames: [...order.userNames]
    });
  }

  const typeFilteredRecords = entryType === 'all' ? records : records.filter((record) => record.kind === entryType);
  const userFilteredRecords = selectedUser
    ? typeFilteredRecords.filter((record) => record.userNames.includes(selectedUser))
    : typeFilteredRecords;
  const normalizedSearch = search.toLowerCase();
  const filteredRecords = userFilteredRecords
    .filter((record) => !normalizedSearch || [
      record.department,
      record.kindLabel,
      record.patientName,
      record.reference,
      record.details,
      record.status,
      record.paymentMode,
      ...record.userNames
    ].join(' ').toLowerCase().includes(normalizedSearch))
    .sort((left, right) => new Date(right.date) - new Date(left.date));
  const financeUsers = [...new Set(records.flatMap((record) => record.userNames))]
    .sort((left, right) => left.localeCompare(right));
  const summary = filteredRecords.reduce((totals, record) => {
    if (record.kind === 'collection' && record.departmentKey === 'ipd') totals.ipdCollections += record.includedAmount;
    if (record.kind === 'collection' && record.departmentKey === 'opd') totals.opdCollections += record.includedAmount;
    if (record.kind === 'charge' && record.departmentKey === 'ipd') totals.ipdBilled += record.includedAmount;
    if (record.kind === 'charge' && record.departmentKey === 'opd') totals.opdBilled += record.includedAmount;
    if (record.kind === 'charge' && record.departmentKey === 'pharmacy') totals.pharmacyBilled += record.includedAmount;
    if (record.kind === 'lab_order_value') totals.labOrderValue += record.includedAmount;
    return totals;
  }, { ipdCollections: 0, opdCollections: 0, ipdBilled: 0, opdBilled: 0, pharmacyBilled: 0, labOrderValue: 0 });

  res.render('finance-reports', {
    records: filteredRecords,
    financeUsers,
    summary,
    filters: { mode, fromDate, toDate, department, entryType, user: selectedUser, search }
  });
});

app.post('/ai/suggest', async (req, res) => {
  const { page, prompt, context } = req.body || {};
  const normalizedPrompt = (prompt || '').trim();
  let response = 'AI assistant is ready. Tell me what you need.';

  if (!normalizedPrompt) {
    response = 'Enter a question or choose a quick action to get AI guidance for this page.';
  } else if (page === 'dashboard') {
    response = 'Use the dashboard to monitor urgent samples, low-stock alerts, and pending test results. Focus on STAT and urgent workflows first.';
  } else if (page === 'order') {
    response = `This order looks like it should be processed with ${context?.priority || 'Routine'} priority. Confirm the requested tests and attach notes for the lab team.`;
  } else if (page === 'test-record') {
    response = `Collect the sample using the available consumables and mark it ${context?.priority || 'Routine'} priority. Make sure the sample code is unique and the order details match.`;
  } else if (page === 'samples') {
    response = 'Review the samples queue and prioritize STAT and Urgent statuses. Keep the collection and processing steps moving to avoid delays.';
  } else if (page === 'results') {
    response = 'Enter results accurately and use verification notes to capture any abnormal findings. STAT samples should be finalized immediately.';
  } else if (page === 'inventory') {
    response = 'Monitor low-stock and reorder levels. Mark critical materials for restocking before quantities drop below alert thresholds.';
  } else if (page === 'reports') {
    response = 'Summarize the latest report findings with urgency and highlight any outstanding actions for clinicians.';
  } else if (page === 'admin') {
    response = 'Use admin controls to maintain patients, doctors, lab tests, and inventory. Keep master data accurate for smooth workflow execution.';
  }

  if (normalizedPrompt.toLowerCase().includes('urgent') || normalizedPrompt.toLowerCase().includes('stat')) {
    response = 'This should be handled as a high-priority workflow. Mark the order or sample as STAT if necessary and notify the lab team.';
  }

  res.json({ response });
});

// Scheduled job: check biobank entries for expiring or low viability items every hour
if (!DEMO_SERVERLESS) biobankCheckInterval = setInterval(async () => {
  try {
    const expiring = await query("SELECT * FROM biobank_registry WHERE expiry_date IS NOT NULL AND date(expiry_date) <= date('now','+30 days') AND (notified_at IS NULL)");
    for (const row of expiring) {
      const message = `Biobank sample ${row.sample_id} for patient ${row.patient_id} is expiring on ${row.expiry_date}`;
      await logActivity('⚠️ Biobank Expiry', message, 'warning', 'biobank', row.id);
      broadcast('biobank:alert', { id: row.id, message, timestamp: Date.now() });
      await run('UPDATE biobank_registry SET notified_at = CURRENT_TIMESTAMP WHERE id = ?', [row.id]);
    }

    const low = await query('SELECT * FROM biobank_registry WHERE viability_percent IS NOT NULL AND viability_percent < 70 AND (notified_at IS NULL)');
    for (const row of low) {
      const message = `Biobank sample ${row.sample_id} has low viability ${row.viability_percent}%`;
      await logActivity('⚠️ Biobank Low Viability', message, 'warning', 'biobank', row.id);
      broadcast('biobank:alert', { id: row.id, message, timestamp: Date.now() });
      await run('UPDATE biobank_registry SET notified_at = CURRENT_TIMESTAMP WHERE id = ?', [row.id]);
    }
  } catch (err) {
    console.error('Biobank scheduled check failed', err);
  }
}, 1000 * 60 * 60);
if (biobankCheckInterval) biobankCheckInterval.unref();

app.use((error, req, res, _next) => {
  console.error(`Request failed: ${req.method} ${req.originalUrl}`, error);
  if (res.headersSent) return res.end();
  const isConstraint = error && error.code === 'SQLITE_CONSTRAINT';
  res.status(isConstraint ? 400 : 500).send(isConstraint
    ? 'The request could not be saved because required or linked information is missing or duplicated.'
    : 'Something went wrong while processing this request. Please try again.');
});
