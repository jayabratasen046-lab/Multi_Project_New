#!/usr/bin/env node
// Public Vercel demo smoke test (read-only after signing in; synthetic data only).
const base = process.argv[2];
const email = process.env.DEMO_ADMIN_EMAIL;
const password = process.env.DEMO_ADMIN_PASSWORD;
if (!base || !/^https?:\/\//.test(base) || !email || !password) {
  console.error('Usage: DEMO_ADMIN_EMAIL=... DEMO_ADMIN_PASSWORD=... node scripts/smoke-test.js https://your-demo.vercel.app');
  process.exit(2);
}
const origin = new URL(base).origin;
const request = (endpoint, options = {}) => fetch(origin + endpoint, { redirect: 'manual', ...options });
(async () => {
  const health = await request('/health');
  if (!health.ok) throw new Error(`Health check returned ${health.status}`);
  const state = await health.json();
  if (state.status !== 'ok') throw new Error('Health status not OK');
  console.log('PASS /health:',state.mode);
  const unauth = await request('/dashboard');
  if (unauth.status !== 302) throw new Error(`Unexpected unauthenticated /dashboard: ${unauth.status}`);
  console.log('PASS dashboard redirects without login');
  const login = await request('/admin/login', { method: 'POST', headers: { 'content-type': 'application/x-www-form-urlencoded' }, body: new URLSearchParams({ email, password }) });
  if (login.status !== 302) throw new Error(`Sign-in failed: HTTP ${login.status}`);
  const cookie = (login.headers.get('set-cookie') || '').split(';')[0];
  if (!cookie.startsWith('bio_lab_admin_session=')) throw new Error('Sign-in did not return an administrator session cookie');
  console.log('PASS administrator sign-in');
  for (const route of ['/', '/dashboard', '/registration', '/opd', '/order', '/order-dashboard', '/test-record', '/samples', '/results', '/inventory', '/ipd', '/pharmacy', '/reports', '/admin']) {
    const response = await request(route, {headers:{Cookie:cookie}});
    const html = await response.text();
    if (!response.ok || !html.includes('MSH')) throw new Error(`Route ${route} failed: ${response.status}; ${html.slice(0,150)}`);
    console.log('PASS',route);
  }
  console.log('All smoke checks passed. Volatile data & advanced workflows were NOT tested.');
})().catch(err => { console.error('FAIL', err.message); process.exitCode = 1; });
