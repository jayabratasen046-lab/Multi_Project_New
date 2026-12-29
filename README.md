# MSH Management — Vercel sample-data demo

This is a **testing-only** adaptation of the uploaded `Multi_Project` Node/Express repository. **Not for production clinical use.** The uploaded ZIP had `server.js`, `prescription-ocr.js`, `package.json`, `package-lock.json`, `README.md` and `bio-lab.db`, but it had **no `views/` or `public/` folders**.

## What was repaired

- Recreated all 28 referenced EJS views/partials and a responsive CSS interface; basic patient registration, OPD bookings, test-order entry, sample collection, results, laboratory inventory, IPD admission, and pharmacy catalog/supplier entry are exposed.
- Preserved the original backend routes and data model for other areas, but advanced workflows (including full OPD/IPD chart editing, detailed administration, pharmacy dispensing/cart, prescription OCR and upload management) **have not had their original frontends restored** and may be inaccessible from the simplified UI.
- Exported the Express application in the form Vercel expects (`module.exports = app`), while retaining local `npm start`.
- Moved the SQLite database and upload directories to Vercel's writable `/tmp` in Vercel mode, and to ignored `.data/` locally.
- Uses a signed, expiring, stateless administrator cookie that functions across Vercel instances when `SESSION_SECRET` is stable.
- Seeds synthetic patients, doctors, lab samples, inventory and test catalog on fresh databases. Seeds the administrator from **environment variables** so the demo can be logged into after a cold start.
- Disables the in-process hourly alert loop and the Socket.IO event broadcasts on Vercel. **Realtime updates are unavailable there.**
- Excludes the uploaded `bio-lab.db` entirely. Its contents were **not** used to seed the deliverable.

## Critical limitations

**Vercel's `/tmp` filesystem is ephemeral and per function instance.** Data may disappear on cold starts, deployments, or routing to another instance, even between requests. This is suitable only for interactive feature inspection with fake data — not collaborative testing that needs stable records or real patients. Uploads are not durable; prescription-scan and IPD report attachment endpoints return a clear **501 Not Implemented** in Vercel mode. To keep records across visits, migrate SQLite to a hosted persistent database (and use persistent object storage and more complete session controls) before expanding beyond this temporary demo.

The repository originally had a checked-in `bio-lab.db` containing records, including an administrator. **Do not upload that database to GitHub or Vercel.** If the existing public GitHub repository has ever held real patient or account data, treat it as potentially exposed; making a commit to delete it does not remove it from Git history. Make the repository private, remove sensitive history properly, and follow relevant incident handling procedures.

## Deploy to Vercel from GitHub

1. Extract `Multi_Project_Vercel_Ready.zip` to a directory. The archive's files are at its **root**, including `server.js`, `views/`, `public/`, `vercel.json`, and `package.json`.
2. Replace the contents of your GitHub `Multi_Project` repository with these files. Do **not** add `node_modules`, `.data`, or any `.db` file. If `bio-lab.db` is tracked already, remove it from the latest Git commit (`git rm --cached bio-lab.db`, and remove its local copy). `.gitignore` now excludes these files going forward.
3. In [Vercel](https://vercel.com/new), choose **Add New → Project**, import `jayabratasen046-lab/Multi_Project`, and use root directory `./` (unless these files are under a subdirectory). Select the **Express** framework if Vercel detects it; otherwise use **Other** with default install and no build command or output directory.
4. **Before deploying**, configure these Environment Variables for Production (and Preview if needed):

   | Name | Example or instruction |
   |---|---|
   | `SESSION_SECRET` | Random secret of **at least 32 characters**, e.g. output of `openssl rand -hex 32` (do not commit it) |
   | `DEMO_ADMIN_EMAIL` | An email you control (not in source code) |
   | `DEMO_ADMIN_PASSWORD` | A new, private password with at least 12 characters |

   Vercel supplies `VERCEL=1` automatically. **Do not set `BIO_LAB_DB_PATH`.**
5. Click **Deploy**. The first deploy may be marked Production. When Vercel is finished, open `https://<project>.vercel.app/health` and verify `status: ok` and `mode: volatile-demo`. Go to `/admin/login` and sign in with the values from step 4. Try `/dashboard`, `/registration`, and `/order`.
6. If you need a custom domain, configure it in Vercel. Keep the demo private or restricted as appropriate; this is not designed as a public hospital system.

### Updating the GitHub repository using Git

From a directory **outside** the checkout, extract the release ZIP. Then:

```bash
git clone https://github.com/jayabratasen046-lab/Multi_Project.git
cd Multi_Project
# Copy the extracted ZIP files into this directory, overwriting existing files.
git rm --cached bio-lab.db    # only if this file is currently tracked
rm -f bio-lab.db             # remove original local data (not from Git history)
git add -A
git commit -m "Prepare MSH sample-data demo for Vercel"
git push origin main
```

If your GitHub repository uses another default branch, push to that branch instead.

### Run locally

```bash
npm ci
npm start
```

Open http://localhost:3000/admin/login, create a new local administrator, then sign in. Local data persists in `.data/demo.sqlite` (ignored by Git). Set `SESSION_SECRET` in the local environment for stable authentication across local restarts. For a local reproduction of the Vercel volatile-demo mode, set `DEMO_SERVERLESS=1` plus the three required admin environment variables first; it then uses an OS temporary directory.

### Verify

```bash
npm run check
DEMO_ADMIN_EMAIL='...' DEMO_ADMIN_PASSWORD='...' node scripts/smoke-test.js https://your-project.vercel.app
```

The smoke script tests HTTP routes and sign-in without submitting real records. **A successful local syntax check is not proof of a successful deployment**. Verify the actual Vercel build/runtime logs, authentication and links after connecting the repository.

## Limitations before real use

- Replace temporary SQLite with persistent hosted relational storage, migrate SQL, and add backups and access auditing.
- Replace the simplified screens with complete validated clinical workflows and permission rules.
- Use durable object storage for scans/attachments; the demo's `/tmp` uploads are not durable.
- Use stronger session revocation, CSRF protection and rate limiting; current stateless cookies cannot be server-side invalidated after logout before their 8-hour expiry.
- Integrate realtime events, scheduled jobs, rigorous end-to-end tests, security review and compliance checks.
- Do not store real patient information in this demo, even temporarily.

Vercel references: [Express deployments](https://vercel.com/docs/frameworks/backend/express) · [Vercel Function filesystems](https://vercel.com/docs/functions/runtimes).
