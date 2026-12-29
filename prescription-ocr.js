const path = require('node:path');
const fs = require('node:fs/promises');
const { createWorker } = require('tesseract.js');

const languageDataPath = path.join(
  __dirname,
  'node_modules',
  '@tesseract.js-data',
  'eng',
  '4.0.0_best_int'
);
const ocrCachePath = path.join(__dirname, 'private-uploads', 'tesseract-cache');
const maxPdfPages = 5;
let workerPromise;

class PrescriptionOcrError extends Error {}

const getWorker = () => {
  if (!workerPromise) {
    workerPromise = createWorker('eng', 1, {
      langPath: languageDataPath,
      cachePath: ocrCachePath,
      gzip: true
    }).catch((error) => {
      workerPromise = null;
      throw error;
    });
  }
  return workerPromise;
};

const prescriptionHeadings = [
  ['medications', /^(?:medications?|medicines?|prescription|drugs?|rx)\s*[:\-]?\s*(.*)$/i],
  ['tests', /^(?:investigations?|tests?|lab(?:oratory)?\s*(?:tests?|reports?)?|blood\s+reports?|urine\s+reports?)\s*[:\-]?\s*(.*)$/i],
  ['observations', /^(?:observations?|clinical(?:ly)?|examination|exam|findings|diagnosis|assessment|impression|history|medical\s+history|obstetric\s+history|menstrual\s+history|chief\s+complaints?|presenting\s+complaints?|complaints?|symptoms?|vitals?|vital\s+signs|allerg(?:y|ies)|c\/o|h\/o)\s*[:\-]?\s*(.*)$/i],
  ['ignore', /^(?:patient|name|age|sex|gender|dob|date|dr\.?|doctor|consultant|hospital|clinic|address|mobile|phone|telephone|email|appointment|timings?|signature|registration|uhid|mrn|opd|fee|amount|advice|instructions?|plan|management|follow[\s-]?up|review|notes?|remarks?)\s*[:\-]?\s*(.*)$/i]
];

const medicationPatterns = {
  dosage: /\b\d+(?:\.\d+)?\s*(?:tablets?|tabs?|capsules?|caps?|ml|millilit(?:er|re)s?|drops?|puffs?|sachets?|units?)\b/i,
  frequency: /\b(?:\d+\s*[-/]\s*\d+(?:\s*[-/]\s*\d+){0,2}|once\s+(?:a\s+day|daily)|twice\s+(?:a\s+day|daily)|thrice\s+(?:a\s+day|daily)|\d+\s*times?\s+(?:a\s+day|daily)|every\s+\d+\s*(?:hours?|hrs?)|OD|BD|BID|TDS|TID|QID|HS|SOS|PRN)\b/i,
  duration: /\b(?:for\s*)?(\d+(?:\.\d+)?\s*(?:days?|d|weeks?|wks?|months?|mos?))\b/i,
  instructions: /\b(?:after|before|with)\s+(?:food|meals?|breakfast|lunch|dinner)|at\s+bedtime|as\s+needed\b/i
};

const parseMedicationLine = (line) => {
  const cleanLine = line.replace(/^\s*(?:[-*•▪]\s*|\d+[.)]\s+)/, '').trim();
  const matches = Object.entries(medicationPatterns)
    .map(([field, pattern]) => ({ field, match: cleanLine.match(pattern) }))
    .filter(({ match }) => match)
    .sort((left, right) => left.match.index - right.match.index);
  const nameEnd = matches.length ? matches[0].match.index : cleanLine.length;
  const name = cleanLine.slice(0, nameEnd)
    .replace(/^(?:tab(?:let)?|cap(?:sule)?|syp(?:rup)?|inj(?:ection)?|oint(?:ment)?|cream)\.?\s*/i, '')
    .replace(/[\s,;:|–—-]+$/, '')
    .trim();
  const details = Object.fromEntries(matches.map(({ field, match }) => [
    field,
    field === 'duration' ? match[1].trim() : match[0].trim()
  ]));

  return {
    name,
    dosage: details.dosage || '',
    frequency: details.frequency || '',
    duration: details.duration || '',
    instructions: details.instructions || '',
    originalText: cleanLine
  };
};

const administrativeLinePattern = /^(?:mr|mrs|ms|miss|master|patient|name|age|sex|gender|dob|date|dr\.?|doctor|consultant|hospital|clinic|address|mobile|phone|ph\.?|tel(?:ephone)?|email|appointment|timings?|signature|registration|uhid|mrn|opd|fee|amount)\b/i;
const testLinePattern = /\b(?:usg|ultrasound|sonography|investigations?|blood\s+reports?|urine\s+reports?|reports?\s+pending|pending\s+(?:reports?|tests?)|cbc|rft|lft|ecg|x[\s-]?ray|mri|ct\s+scan|culture|biopsy|tests?)\b/i;
const observationLinePattern = /\b(?:c\/o|h\/o|complaints?|symptoms?|pain|fever|chills?|vomit(?:ing)?|nausea|headache|dizziness|tenderness|tender|guarding|swelling|bleeding|discharge|cough|breath|pulse|blood\s+pressure|\bbp\b|spo2|temperature|\btemp\b|weight|allerg(?:y|ies)|asthma|diabetes|hypertension|pregnan(?:t|cy)|lmp|examination|clinically|history|vitals?|maintain|chart|g\d+p\d+|[gpal]\d+(?:[gpal]\d+)*)\b/i;
const medicineFormPattern = /^(?:tab(?:let)?|cap(?:sule)?|syp(?:rup)?|inj(?:ection)?|oint(?:ment)?|cream|drops?|sachet)\b/i;
const administrativeValuePattern = /^(?:\+?[\d\s().-]{10,}|\d{1,2}[./-]\d{1,2}[./-]\d{2,4})$/;

const parsePrescriptionText = (text) => {
  const lines = String(text || '').replace(/\r/g, '').split('\n');
  const collected = {
    observations: [],
    tests: [],
    medications: [],
  };
  let section = null;

  for (const rawLine of lines) {
    const line = rawLine.replace(/^\s*(?:[-*•▪]\s*|\d+[.)]\s+)/, '').trim();
    if (!line) continue;

    if (administrativeLinePattern.test(line) ||
        /\b\d{1,2}\s*(?:years?|yrs?)\b/i.test(line) ||
        administrativeValuePattern.test(line)) {
      section = null;
      continue;
    }

    const heading = prescriptionHeadings
      .map(([field, pattern]) => ({ field, match: line.match(pattern) }))
      .find(({ match }) => match);
    if (heading) {
      section = heading.field;
      const headingValue = heading.match[1].trim();
      if (section !== 'ignore' && headingValue) {
        if (section === 'medications') collected.medications.push(parseMedicationLine(headingValue));
        else collected[section].push(headingValue);
      }
      continue;
    }

    const medication = parseMedicationLine(line);
    const isMedication = medicineFormPattern.test(line) || Boolean(
      medication.dosage || medication.frequency || medication.duration
    );
    if (testLinePattern.test(line)) collected.tests.push(line);
    else if (observationLinePattern.test(line)) collected.observations.push(line);
    else if (section === 'medications' || isMedication) collected.medications.push(medication);
    else if (section === 'tests') collected.tests.push(line);
    else if (section === 'observations') collected.observations.push(line);
  }

  const uniqueLines = (values) => [...new Map(
    values.map((value) => [value.toLowerCase(), value])
  ).values()].slice(0, 100);
  return {
    observations: uniqueLines(collected.observations),
    tests: uniqueLines(collected.tests),
    medications: collected.medications.slice(0, 50)
  };
};

const extractPrescriptionText = async (filePath, isPdf) => {
  const worker = await getWorker();
  const textPages = [];

  if (isPdf) {
    const { pdf } = await import('pdf-to-img');
    const document = await pdf(filePath, { scale: 1.8 });
    try {
      if (!document.length) throw new PrescriptionOcrError('The PDF has no readable pages.');
      if (document.length > maxPdfPages) {
        throw new PrescriptionOcrError(`The PDF has more than ${maxPdfPages} pages. Split it into smaller scans and try again.`);
      }
      for (let pageNumber = 1; pageNumber <= document.length; pageNumber += 1) {
        const pageImage = await document.getPage(pageNumber);
        const { data } = await worker.recognize(pageImage);
        textPages.push(data.text);
      }
    } finally {
      await document.destroy();
    }
  } else {
    const image = await fs.readFile(filePath);
    const { data } = await worker.recognize(image);
    textPages.push(data.text);
  }

  const rawText = textPages.join('\n').trim().slice(0, 15000);
  return { rawText, ...parsePrescriptionText(rawText) };
};

const closePrescriptionOcr = async () => {
  if (!workerPromise) return;
  const worker = await workerPromise;
  await worker.terminate();
  workerPromise = null;
};

module.exports = {
  PrescriptionOcrError,
  closePrescriptionOcr,
  extractPrescriptionText,
  parsePrescriptionText
};
