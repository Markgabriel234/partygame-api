'use strict';
/**
 * Party Game USA – Booking API (V4.3)
 * Endpoints:  POST /availability   POST /reserve   GET /health
 * Extras:     POST /webhooks/payment-confirmed   POST /admin/manual-bookings
 *
 * Runs locally (node server.js), on Render (long-running server) and on
 * Vercel (exports the Express app). See the DATABASE section before going live.
 */

const express = require('express');
const cors = require('cors');
const rateLimit = require('express-rate-limit');
const crypto = require('crypto');
const { DateTime } = require('luxon');

/* ------------------------------------------------------------------ */
/* 1. CONFIG – edit the catalog below to match your real GHL IDs        */
/* ------------------------------------------------------------------ */
const CONFIG = {
  BUSINESS_TZ: 'America/New_York',
  MANDATORY_BUFFER_MIN: 60, // post-event buffer, always applied
  DEPOSIT_CENTS: 10000, // flat $100 deposit
  HOLD_MINUTES: Number(process.env.HOLD_MINUTES) || 30,
  // Operating hours (24h clock, Eastern). Mon–Sat only (Sunday closed).
  HOURS: {
    truck: { open: 10, close: 21 }, // 10:00 AM – 9:00 PM
    venue: { open: 12, close: 21 }, // 12:00 PM – 9:00 PM (room, venue, combo)
  },
  BUFFER_CUTOFF_HOUR: 22, // event end + buffer must finish by 10 PM
  CHECKOUT_BASE_URL: process.env.CHECKOUT_BASE_URL || 'https://partygameusa.com/checkout',
};

/**
 * experience_id -> resources it occupies.
 *   room / venue = the shared "room" resource
 *   truck        = the "truck" resource
 *   combo        = BOTH "room" and "truck"
 * Replace these keys with the experience IDs your website/GHL sends.
 * If an unknown experience_id arrives, the request's `resources` array is used.
 */
const EXPERIENCES = {
  'game-truck': ['truck'],
  'game-room': ['room'],
  venue: ['room'],
  'ultimate-combo': ['room', 'truck'],
};

// Optional extra time (minutes) added to the event by add-ons / travel zones.
// Empty by default = no effect. Example: { 'vr-addon': 30 } / { 'zone-2': 30 }
const EXTRA_MINUTES = {};
const TRAVEL_BUFFER_MINUTES = {}; // only applied when the truck is involved

/* ------------------------------------------------------------------ */
/* 2. DATABASE – in-memory store for TESTING ONLY                       */
/* ------------------------------------------------------------------ */
/**
 * Everything below `store` is the ONLY code that touches data. To go to
 * production, re-implement these 7 async methods against Supabase/Postgres
 * (or MongoDB) and leave the rest of the file alone.
 *
 * Recommended Postgres/Supabase schema (this is what makes double-booking
 * impossible even with several server instances, e.g. Vercel serverless):
 *
 *   create extension if not exists btree_gist;
 *
 *   create table bookings (
 *     id text primary key,
 *     status text not null
 *       check (status in ('deposit_pending','confirmed','manual','cancelled','expired')),
 *     experience_id text not null, package_id text,
 *     start_at timestamptz not null, end_at timestamptz not null,
 *     buffer_minutes int not null default 60,
 *     hold_expires_at timestamptz,
 *     deposit_cents int, customer jsonb, details jsonb,
 *     created_at timestamptz default now()
 *   );
 *
 *   -- one row per resource a booking occupies (combo = 2 rows)
 *   create table booking_resources (
 *     booking_id text references bookings(id) on delete cascade,
 *     resource text not null check (resource in ('room','truck')),
 *     blocked tstzrange not null,   -- tstzrange(start_at, end_at + buffer)
 *     active boolean not null default true, -- set false on cancel/expired hold
 *     exclude using gist (resource with =, blocked with &&) where (active)
 *   );
 *
 *   create table idempotency_keys (
 *     key text primary key, response jsonb not null, created_at timestamptz default now()
 *   );
 *
 * The EXCLUDE constraint is the atomic lock: a second overlapping insert fails
 * with error code 23P01 -> map that to HTTP 409. The range [start, end+buffer)
 * overlap test is mathematically the same as the spec formula
 *   proposed_start < existing_end_plus_buffer AND existing_start < proposed_end_plus_buffer.
 * Run a scheduled job (pg_cron) to set active=false for holds past hold_expires_at.
 * Supabase JS:  const { createClient } = require('@supabase/supabase-js');
 *               const supabase = createClient(process.env.SUPABASE_URL, process.env.SUPABASE_SERVICE_KEY);
 * MongoDB: use a unique/transactional approach or keep Postgres for this part.
 */
const memory = { bookings: new Map(), idempotency: new Map() };

const isActive = (b, nowMs) =>
  b.status === 'confirmed' ||
  b.status === 'manual' ||
  (b.status === 'deposit_pending' && b.hold_expires_ms > nowMs); // expired holds free the slot

const store = {
  /** Active bookings (confirmed, manual, unexpired holds) touching any of `resources` near the window. */
  async listBlocking(resources, fromMs, toMs, nowMs) {
    return [...memory.bookings.values()].filter(
      (b) =>
        isActive(b, nowMs) &&
        b.resources.some((r) => resources.includes(r)) &&
        b.start_ms < toMs &&
        b.end_ms > fromMs
    );
  },
  async insert(entry) {
    memory.bookings.set(entry.id, entry);
  },
  async remove(id) {
    memory.bookings.delete(id);
  },
  async getById(id) {
    return memory.bookings.get(id) || null;
  },
  async setStatus(id, status) {
    const b = memory.bookings.get(id);
    if (b) b.status = status;
    return b || null;
  },
  async getIdempotent(key) {
    return memory.idempotency.get(key) || null;
  },
  async saveIdempotent(key, body) {
    memory.idempotency.set(key, body);
  },
};

/* ------------------------------------------------------------------ */
/* 3. LOCKING – per-resource mutex (single process)                     */
/* ------------------------------------------------------------------ */
/**
 * Serializes check-then-insert for the same resource inside ONE Node process.
 * It is NOT enough on its own across multiple instances (Vercel serverless,
 * scaled Render). There, rely on the Postgres EXCLUDE constraint above.
 * Locks are taken in sorted order so combo (room+truck) can never deadlock.
 */
const lockTails = new Map();
function acquire(key) {
  const prev = lockTails.get(key) || Promise.resolve();
  let release;
  const gate = new Promise((resolve) => (release = resolve));
  const tail = prev.then(() => gate);
  lockTails.set(key, tail);
  return prev.then(() => () => {
    release();
    if (lockTails.get(key) === tail) lockTails.delete(key);
  });
}
async function withResourceLocks(resources, fn) {
  const releases = [];
  try {
    for (const key of [...resources].sort()) releases.push(await acquire(key));
    return await fn();
  } finally {
    releases.reverse().forEach((release) => release());
  }
}

/* ------------------------------------------------------------------ */
/* 4. SCHEDULING LOGIC                                                  */
/* ------------------------------------------------------------------ */
class HttpError extends Error {
  constructor(status, message) {
    super(message);
    this.status = status;
  }
}

function normalizeResources(list) {
  const out = new Set();
  for (const raw of list) {
    const r = String(raw).toLowerCase().trim();
    if (['room', 'venue', 'game_room', 'game-room'].includes(r)) out.add('room');
    else if (r === 'truck') out.add('truck');
    else if (r === 'combo') {
      out.add('room');
      out.add('truck');
    } else throw new HttpError(400, `Unknown resource "${raw}"`);
  }
  return [...out].sort();
}

function resolveResources(experienceId, resources) {
  if (EXPERIENCES[experienceId]) return normalizeResources(EXPERIENCES[experienceId]);
  if (Array.isArray(resources) && resources.length) return normalizeResources(resources);
  throw new HttpError(400, `Unknown experience_id "${experienceId}" and no valid "resources" supplied`);
}

/** Validates the shared fields of /availability and /reserve's booking object. */
function parseSchedulingInput(src) {
  if (!src || typeof src !== 'object') throw new HttpError(400, 'Request body must be a JSON object');
  const { date, timezone, experience_id, duration_minutes, buffer_minutes, resources, extra_ids, travel_id } = src;

  if (typeof date !== 'string' || !/^\d{4}-\d{2}-\d{2}$/.test(date)) throw new HttpError(400, 'date must be YYYY-MM-DD');
  if (typeof experience_id !== 'string' || !experience_id) throw new HttpError(400, 'experience_id is required');
  if (!Number.isInteger(duration_minutes) || duration_minutes < 30 || duration_minutes > 720)
    throw new HttpError(400, 'duration_minutes must be an integer between 30 and 720');
  const bufferIn = buffer_minutes === undefined ? 0 : buffer_minutes;
  if (!Number.isInteger(bufferIn) || bufferIn < 0 || bufferIn > 240)
    throw new HttpError(400, 'buffer_minutes must be an integer between 0 and 240');
  if (extra_ids !== undefined && (!Array.isArray(extra_ids) || extra_ids.length > 30))
    throw new HttpError(400, 'extra_ids must be an array');
  if (timezone !== undefined && !DateTime.now().setZone(String(timezone)).isValid)
    throw new HttpError(400, 'timezone must be a valid IANA zone, e.g. America/New_York');
  // NOTE: `timezone` is the customer's zone (informational). All hours/slots are
  // computed in CONFIG.BUSINESS_TZ (Eastern), which is what the business operates in.

  const day = DateTime.fromISO(date, { zone: CONFIG.BUSINESS_TZ }).startOf('day');
  if (!day.isValid) throw new HttpError(400, 'date is not a valid calendar date');

  const res = resolveResources(experience_id, resources);
  const extraMin = (extra_ids || []).reduce((sum, id) => sum + (EXTRA_MINUTES[id] || 0), 0);
  const travelMin = res.includes('truck') && travel_id ? TRAVEL_BUFFER_MINUTES[travel_id] || 0 : 0;

  return {
    day,
    resources: res,
    durationMin: duration_minutes + extraMin,
    bufferMin: Math.max(CONFIG.MANDATORY_BUFFER_MIN, bufferIn) + travelMin,
  };
}

/** Hourly start times that satisfy operating hours + the 9 PM end / 10 PM buffer rule. */
function candidateStarts(day, resources, durationMin, bufferMin) {
  if (day.weekday === 7) return []; // Sunday closed
  const hours = resources.includes('room') ? CONFIG.HOURS.venue : CONFIG.HOURS.truck; // combo => room hours
  const hardClose = day.set({ hour: hours.close });
  const bufferCutoff = day.set({ hour: CONFIG.BUFFER_CUTOFF_HOUR });
  const out = [];
  for (let h = hours.open; h < hours.close; h++) {
    const start = day.set({ hour: h });
    const end = start.plus({ minutes: durationMin });
    if (end > hardClose || end.plus({ minutes: bufferMin }) > bufferCutoff) break; // later starts only end later
    out.push(start);
  }
  return out;
}

/** Spec formula: proposed_start < existing_end+buffer AND existing_start < proposed_end+buffer */
function overlaps(pStartMs, pEndMs, pBufferMin, existing) {
  const eBuf = Math.max(CONFIG.MANDATORY_BUFFER_MIN, existing.buffer_minutes || 0) * 60000;
  return pStartMs < existing.end_ms + eBuf && existing.start_ms < pEndMs + pBufferMin * 60000;
}

function parseStart(b) {
  let dt;
  if (b.start_iso) dt = DateTime.fromISO(String(b.start_iso), { setZone: true }).setZone(CONFIG.BUSINESS_TZ);
  else if (b.start_time)
    dt = DateTime.fromFormat(`${b.date} ${String(b.start_time).trim().toUpperCase()}`, 'yyyy-MM-dd h:mm a', {
      zone: CONFIG.BUSINESS_TZ,
      locale: 'en-US',
    });
  else throw new HttpError(400, 'booking.start_time (e.g. "12:00 PM") or booking.start_iso is required');
  if (!dt.isValid) throw new HttpError(400, 'Could not parse the requested start time');
  return dt;
}

const newBookingId = () => 'PGU-' + crypto.randomBytes(5).toString('hex').toUpperCase();

/**
 * HIGHLEVEL / PAYMENT HOOK – build the deposit checkout link.
 * Replace with a real call, e.g.:
 *   - HighLevel API (https://services.leadconnectorhq.com, Private Integration token in
 *     process.env.HL_TOKEN): create an invoice/order or payment link for DEPOSIT_CENTS and
 *     return its URL; also upsert the contact + create an opportunity in your bookings pipeline.
 *   - or Square/Stripe: create a payment link with metadata { booking_id } and return it.
 * Throwing here releases the hold and returns HTTP 502.
 */
async function createCheckoutUrl(entry) {
  const url = new URL(CONFIG.CHECKOUT_BASE_URL);
  url.searchParams.set('booking_id', entry.id);
  url.searchParams.set('amount_cents', String(CONFIG.DEPOSIT_CENTS));
  return url.toString();
}

/**
 * Lock -> (idempotency replay) -> validate slot -> conflict check -> insert. All atomic per resource.
 * Returns { code, body } so callers just send it.
 */
async function attemptPlace({ r, start, status, details, idempotencyKey, enforceHours = true }) {
  const startMs = start.toMillis();
  const endMs = start.plus({ minutes: r.durationMin }).toMillis();

  return withResourceLocks(r.resources, async () => {
    if (idempotencyKey) {
      const prior = await store.getIdempotent(idempotencyKey);
      if (prior) return { code: 200, body: prior }; // safe retry: same answer, no new hold
    }

    const now = Date.now();
    if (enforceHours) {
      const ok = candidateStarts(r.day, r.resources, r.durationMin, r.bufferMin).some((c) => c.toMillis() === startMs);
      if (!ok || startMs <= now)
        return { code: 422, body: { status: 'invalid_slot', message: 'Requested start is outside operating hours or in the past.' } };
    }

    const nearby = await store.listBlocking(r.resources, startMs - 86400000, endMs + 86400000, now);
    if (nearby.some((e) => overlaps(startMs, endMs, r.bufferMin, e)))
      return { code: 409, body: { status: 'conflict', message: 'That time is no longer available.' } };

    const entry = {
      id: newBookingId(),
      status,
      resources: r.resources,
      start_ms: startMs,
      end_ms: endMs,
      buffer_minutes: r.bufferMin,
      created_at: new Date().toISOString(),
      ...details,
    };
    if (status === 'deposit_pending') {
      entry.hold_expires_ms = now + CONFIG.HOLD_MINUTES * 60000;
      entry.deposit_cents = CONFIG.DEPOSIT_CENTS;
    }
    await store.insert(entry); // <- with Postgres, a 23P01 exclusion error here => return 409

    let body;
    if (status === 'deposit_pending') {
      try {
        body = {
          status: 'deposit_pending',
          booking_id: entry.id,
          deposit_cents: CONFIG.DEPOSIT_CENTS,
          hold_expires_at: new Date(entry.hold_expires_ms).toISOString(),
          checkout_url: await createCheckoutUrl(entry),
        };
      } catch (err) {
        await store.remove(entry.id); // release the hold
        console.error('Checkout creation failed:', err);
        throw new HttpError(502, 'Could not create checkout link. Please try again.');
      }
    } else {
      body = { status, booking_id: entry.id };
    }
    if (idempotencyKey) await store.saveIdempotent(idempotencyKey, body);
    return { code: 200, body };
  });
}

/* ------------------------------------------------------------------ */
/* 5. EXPRESS APP                                                       */
/* ------------------------------------------------------------------ */
const app = express();
app.set('trust proxy', 1); // Render/Vercel sit behind a proxy (needed for rate limiting)
app.use(express.json({ limit: '50kb' }));

// CORS: partygameusa.com (+www). Add more (GHL preview domain, staging) via ALLOWED_ORIGINS="https://a.com,https://b.com"
const allowedOrigins = new Set([
  'https://partygameusa.com',
  'https://www.partygameusa.com',
  ...(process.env.ALLOWED_ORIGINS || '').split(',').map((s) => s.trim()).filter(Boolean),
]);
app.use(
  cors({
    origin(origin, cb) {
      if (!origin) return cb(null, true); // server-to-server calls (GHL workflows, curl) send no Origin
      if (allowedOrigins.has(origin)) return cb(null, true);
      return cb(new HttpError(403, 'Origin not allowed'));
    },
    methods: ['GET', 'POST', 'OPTIONS'],
    allowedHeaders: ['Content-Type', 'x-api-key'],
    maxAge: 86400,
  })
);

app.use(rateLimit({ windowMs: 60000, limit: 60, standardHeaders: true, legacyHeaders: false }));

const safeEqual = (a, b) => {
  const x = Buffer.from(String(a || ''));
  const y = Buffer.from(String(b || ''));
  return x.length === y.length && crypto.timingSafeEqual(x, y);
};
// Optional shared secret for /availability and /reserve. Only use when calling from a server
// or GHL workflow – anything embedded in browser JS is public.
const requireApiKey = (req, _res, next) =>
  !process.env.API_KEY || safeEqual(req.get('x-api-key'), process.env.API_KEY)
    ? next()
    : next(new HttpError(401, 'Invalid API key'));

const wrap = (fn) => (req, res, next) => fn(req, res, next).catch(next);

app.get('/health', (_req, res) => res.json({ ok: true, version: '4.3' }));

// POST /availability
app.post(
  '/availability',
  requireApiKey,
  wrap(async (req, res) => {
    const r = parseSchedulingInput(req.body);
    const now = Date.now();
    const existing = await store.listBlocking(r.resources, r.day.minus({ days: 1 }).toMillis(), r.day.plus({ days: 2 }).toMillis(), now);

    const slots = candidateStarts(r.day, r.resources, r.durationMin, r.bufferMin).filter((start) => {
      const s = start.toMillis();
      const e = start.plus({ minutes: r.durationMin }).toMillis();
      return s > now && !existing.some((b) => overlaps(s, e, r.bufferMin, b));
    });

    res.json({ available_start_times: slots.map((s) => s.setLocale('en-US').toFormat('h:mm a')) });
  })
);

// POST /reserve   body: { idempotency_key, booking }
app.post(
  '/reserve',
  requireApiKey,
  wrap(async (req, res) => {
    const { idempotency_key, booking } = req.body || {};
    if (typeof idempotency_key !== 'string' || idempotency_key.length < 8 || idempotency_key.length > 200)
      throw new HttpError(400, 'idempotency_key (8-200 chars) is required');

    const r = parseSchedulingInput(booking);
    const start = parseStart(booking);

    const result = await attemptPlace({
      r,
      start,
      status: 'deposit_pending',
      idempotencyKey: idempotency_key,
      details: {
        experience_id: booking.experience_id,
        package_id: booking.package_id || null,
        extra_ids: booking.extra_ids || [],
        travel_id: booking.travel_id || null,
        customer: booking.customer || null, // { name, email, phone } – pass through to your DB/GHL
      },
    });
    res.status(result.code).json(result.body);
  })
);

// POST /webhooks/payment-confirmed  { booking_id }  -> turns a hold into a confirmed reservation.
// Point your payment provider / GHL workflow webhook here (header: x-webhook-secret).
app.post(
  '/webhooks/payment-confirmed',
  wrap(async (req, res) => {
    if (!process.env.PAYMENT_WEBHOOK_SECRET) throw new HttpError(503, 'PAYMENT_WEBHOOK_SECRET is not configured');
    if (!safeEqual(req.get('x-webhook-secret'), process.env.PAYMENT_WEBHOOK_SECRET)) throw new HttpError(401, 'Bad secret');
    const b = await store.getById(String((req.body || {}).booking_id || ''));
    if (!b) throw new HttpError(404, 'Booking not found');
    // A paid booking is confirmed even if the hold technically lapsed, provided the slot is still free.
    if (b.status === 'deposit_pending' && b.hold_expires_ms <= Date.now()) {
      const clash = (await store.listBlocking(b.resources, b.start_ms - 86400000, b.end_ms + 86400000, Date.now())).some(
        (e) => e.id !== b.id && overlaps(b.start_ms, b.end_ms, b.buffer_minutes, e)
      );
      if (clash) throw new HttpError(409, 'Hold expired and the slot was taken – refund required');
    }
    await store.setStatus(b.id, 'confirmed');
    // HIGHLEVEL HOOK: move the opportunity to "Booked/Confirmed" and trigger confirmation email/SMS here.
    res.json({ status: 'confirmed', booking_id: b.id });
  })
);

// POST /admin/manual-bookings  (header x-admin-key) – block time for phone/Bookeo/Square bookings.
// body: { experience_id | resources, date, start_time, duration_minutes, buffer_minutes?, note? }
app.post(
  '/admin/manual-bookings',
  wrap(async (req, res) => {
    if (!process.env.ADMIN_API_KEY) throw new HttpError(503, 'ADMIN_API_KEY is not configured');
    if (!safeEqual(req.get('x-admin-key'), process.env.ADMIN_API_KEY)) throw new HttpError(401, 'Bad admin key');
    const r = parseSchedulingInput(req.body);
    const start = parseStart(req.body);
    const result = await attemptPlace({
      r,
      start,
      status: 'manual',
      enforceHours: false, // manual bookings may sit outside normal hours, but still can't overlap
      details: { experience_id: req.body.experience_id, note: String(req.body.note || '').slice(0, 500) },
    });
    res.status(result.code).json(result.body);
  })
);

app.use((_req, res) => res.status(404).json({ error: 'Not found' }));

// eslint-disable-next-line no-unused-vars
app.use((err, _req, res, _next) => {
  if (err.type === 'entity.parse.failed') return res.status(400).json({ error: 'Invalid JSON body' });
  if (err instanceof HttpError) return res.status(err.status).json({ error: err.message });
  console.error(err);
  res.status(500).json({ error: 'Internal server error' });
});

/* Vercel imports the app; Render/local run the server. */
module.exports = app;
if (require.main === module) {
  const port = process.env.PORT || 3000;
  app.listen(port, () => console.log(`Party Game USA API listening on :${port}`));
}
