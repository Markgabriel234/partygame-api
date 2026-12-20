'use strict';
/**
 * Party Game USA – Booking API v4.4 (matches the V4.3 "Connected" frontend payloads)
 *
 *   POST /availability                 live hourly start times
 *   POST /reserve                      atomic hold -> deposit_pending + checkout_url
 *   POST /webhooks/payment-confirmed   provider/GHL event -> confirmed
 *   POST /admin/manual-bookings        block time for native/manual HighLevel bookings
 *   POST /admin/bookings/cancel        release all linked resources
 *   POST /admin/bookings/reschedule    move a booking; old time kept if the new one fails
 *   GET  /health
 *
 * 4.4.1: payment webhook can match a hold by customer email (HighLevel workflow), checkout link prefilled.
 * 4.4.2: webhook also reads HighLevel's customData object.
 * 4.4.3: after a new hold, the server forwards the booking details to HighLevel (env HL_INTAKE_WEBHOOK_URL)
 *        so the contact/opportunity fields and confirmation emails show the real booking.
 *
 * AUTHORITATIVE SCHEDULER: this API + its Postgres database. HighLevel calendars are a
 * mirror/record (see syncToHighLevel). Calendar count in HighLevel does not affect
 * double-booking protection; the database locks do.
 */

const express = require('express');
const cors = require('cors');
const rateLimit = require('express-rate-limit');
const crypto = require('crypto');
const { DateTime } = require('luxon');

/* ============================ 1. CONFIG ============================ */
const TZ = 'America/New_York';
const DAY_MS = 86400000;
const CONFIG = {
  MANDATORY_BUFFER_MIN: 60, // post-event turnaround on every resource the booking uses
  MIN_NOTICE_HOURS: 24, // from the actual start timestamp, all experiences
  DEPOSIT_CENTS: 10000,
  TAX_RATE: 0.08, // ESTIMATE – final tax is handled on the HL invoice
  HOLD_MINUTES: Number(process.env.HOLD_MINUTES) || 30,
  BUFFER_CUTOFF_HOUR: 22, // event end + buffer must finish by 10 PM
  BLACKOUT_DATES: new Set((process.env.BLACKOUT_DATES || '').split(',').map((s) => s.trim()).filter(Boolean)), // YYYY-MM-DD
  // Interim checkout: the generic HL payment link. A generic link CANNOT prove which booking was paid,
  // so confirmation must only ever come from the authenticated webhook below. Replace createCheckoutUrl()
  // with a booking-specific HL invoice/payment link when ready.
  CHECKOUT_BASE_URL:
    process.env.CHECKOUT_BASE_URL || 'https://link.starqualitymarketing.com/payment-link/6ad5ca3ec0e70c7fefb757a3',
  APPROVED_CHECKOUT_HOSTS: (process.env.APPROVED_CHECKOUT_HOSTS || 'link.starqualitymarketing.com')
    .split(',')
    .map((s) => s.trim())
    .filter(Boolean),
};

/* ---- Catalog: prices in USD (approved frontend prices). Open 7 days a week. ---- */
const pk = (hours, price, resources) => ({ hours, price, resources });
const EXPERIENCES = {
  truck: {
    name: 'Mobile Game Truck', resources: ['truck'], hours: [10, 21], delivery: true, bookable: true,
    packages: { truck_2: pk(2, 449), truck_3: pk(3, 599), truck_4: pk(4, 749) },
    addons: ['mobile_bounce'],
  },
  room: {
    name: 'Game Room Birthday Party', resources: ['room'], hours: [12, 21], delivery: false, bookable: true,
    // CONFIRM WITH VAN: Room 4h is $699 on the frontend but $749 was seen previously.
    packages: { room_2: pk(2, 399), room_3: pk(3, 549), room_4: pk(4, 699) },
    addons: ['tramp', 'backdrop', 'decor', 'vr', 'room_bounce'],
  },
  venue: { name: 'Private Venue Rental', resources: ['room'], hours: [12, 21], delivery: false, bookable: false, packages: {}, addons: [] },
  foam: {
    name: 'Foam Party', resources: ['foam'], hours: [10, 21], delivery: true, bookable: true,
    packages: { foam_2: pk(2, 750), foam_3: pk(3, 1125), foam_4: pk(4, 1500) }, addons: [],
  },
  combo: {
    name: 'Ultimate Combo', resources: ['room', 'truck'], hours: [12, 21], delivery: false, bookable: true, // BOTH resources
    packages: { ultimate_2: pk(2, 699), ultimate_3: pk(3, 899), ultimate_4: pk(4, 1099) },
    addons: ['tramp', 'backdrop', 'decor', 'vr', 'room_bounce'],
  },
  bounce: {
    // resources come from the specific inflatable chosen (package-level)
    name: 'Moon Bounce & Inflatable Rental', resources: [], hours: [12, 21], delivery: true, bookable: true,
    packages: {
      castle_6: pk(6, 270, ['inflatable_castle']),
      combo_inflatable_6: pk(6, 320, ['inflatable_combo']),
    },
    addons: ['generator', 'obstacle', 'water_slide'],
  },
  other: { name: 'Other Events & Inquiries', resources: [], hours: [10, 21], delivery: false, bookable: false, packages: {}, addons: [] },
};

const ADDONS = {
  vr: { price: 75 }, tramp: { price: 100 }, backdrop: { price: 100 }, decor: { price: 200 },
  mobile_bounce: { price: 320 }, room_bounce: { price: 100 }, generator: { price: 100 },
  obstacle: { price: null }, water_slide: { price: null }, // quote-only: never added to the total
};
const EXCLUSIVE = [['decor', 'backdrop']]; // mutually exclusive decorations

/**
 * Shared equipment consumed by add-ons, e.g. { mobile_bounce: ['moon_bounce'], room_bounce: ['moon_bounce'] }.
 * Left EMPTY on purpose: inventory/assignments must be confirmed with Van, not invented. If a truck/room
 * moon-bounce add-on uses the same physical inflatable as the standalone rentals, map it here.
 */
const ADDON_RESOURCES = {
  mobile_bounce: ['inflatable_combo'],
  room_bounce: ['inflatable_combo'],
};

const TRAVEL = { t0: 0, t1: 75, t2: 100, t3: 150, t4: null }; // t4 = beyond 49 miles: quote only

const KNOWN_RESOURCES = new Set(['truck', 'room', 'foam', 'inflatable_castle', 'inflatable_combo', ...Object.values(ADDON_RESOURCES).flat()]);

/* ============================ 2. STORES ============================ */
/**
 * All scheduling data goes through `store`. store.transaction(resources, fn) gives fn() a `tx`
 * with the same methods and guarantees nobody else can check-then-insert on those resources
 * at the same time:
 *   memory   -> per-resource mutex (single process, TESTING ONLY, lost on restart)
 *   postgres -> BEGIN + pg_advisory_xact_lock per resource (safe across instances) – used when DATABASE_URL is set
 */
const isActive = (b, nowMs) =>
  b.status === 'confirmed' || b.status === 'manual' || (b.status === 'deposit_pending' && b.hold_expires_ms > nowMs);

function createMemoryStore() {
  const bookings = new Map();
  const idem = new Map();
  const tails = new Map();
  const acquire = (key) => {
    const prev = tails.get(key) || Promise.resolve();
    let release;
    const gate = new Promise((r) => (release = r));
    const tail = prev.then(() => gate);
    tails.set(key, tail);
    return prev.then(() => () => {
      release();
      if (tails.get(key) === tail) tails.delete(key);
    });
  };
  const api = {
    kind: 'memory',
    async listBlocking(resources, fromMs, toMs, nowMs) {
      return [...bookings.values()].filter(
        (b) => isActive(b, nowMs) && b.resources.some((r) => resources.includes(r)) && b.start_ms < toMs && b.end_ms > fromMs
      );
    },
    async insert(e) { bookings.set(e.id, { ...e }); },
    async remove(id) { bookings.delete(id); },
    async getById(id) { return bookings.get(id) || null; },
    async getByExternalRef(ref) { return [...bookings.values()].find((b) => b.external_ref === ref) || null; },
    async findPendingByEmail(email) {
      const since = Date.now() - 24 * 3600000;
      return (
        [...bookings.values()]
          .filter((b) => b.status === 'deposit_pending' && b.customer && b.customer.email === email && Date.parse(b.created_at) > since)
          .sort((a, b) => (a.created_at < b.created_at ? 1 : -1))[0] || null
      );
    },
    async setStatus(id, status, patch = {}) {
      const b = bookings.get(id);
      if (!b) return null;
      Object.assign(b, patch, { status });
      return b;
    },
    async updateTimes(id, startMs, endMs) {
      const b = bookings.get(id);
      if (b) Object.assign(b, { start_ms: startMs, end_ms: endMs });
    },
    async getIdempotent(key) { return idem.get(key) || null; },
    async saveIdempotent(key, rec) { idem.set(key, rec); },
    async transaction(resources, fn) {
      const releases = [];
      try {
        for (const k of [...resources].sort()) releases.push(await acquire(k));
        return await fn(api);
      } finally {
        releases.reverse().forEach((r) => r());
      }
    },
  };
  return api;
}

function createPostgresStore(connectionString) {
  const { Pool } = require('pg'); // npm i pg
  const pool = new Pool({
    connectionString,
    max: 5,
    ssl: process.env.DATABASE_SSL === 'off' ? false : { rejectUnauthorized: false }, // Supabase/Render need SSL
  });
  const FIELDS = ['id', 'status', 'resources', 'start_ms', 'end_ms', 'buffer_minutes', 'hold_expires_ms', 'external_ref', 'created_at'];
  const toEntry = (row) =>
    row && {
      ...row.data,
      id: row.id, status: row.status, resources: row.resources,
      start_ms: Number(row.start_ms), end_ms: Number(row.end_ms), buffer_minutes: row.buffer_minutes,
      hold_expires_ms: row.hold_expires_ms == null ? null : Number(row.hold_expires_ms),
      external_ref: row.external_ref,
    };
  const methods = (db) => ({
    async listBlocking(resources, fromMs, toMs, nowMs) {
      const { rows } = await db.query(
        `select * from bookings
          where status in ('confirmed','manual','deposit_pending')
            and (status <> 'deposit_pending' or hold_expires_ms > $4)
            and resources && $1::text[]
            and start_ms < $3 and end_ms > $2`,
        [resources, fromMs, toMs, nowMs]
      );
      return rows.map(toEntry);
    },
    async insert(e) {
      const data = Object.fromEntries(Object.entries(e).filter(([k]) => !FIELDS.includes(k)));
      await db.query(
        `insert into bookings (id,status,resources,start_ms,end_ms,buffer_minutes,hold_expires_ms,external_ref,data)
         values ($1,$2,$3,$4,$5,$6,$7,$8,$9)`,
        [e.id, e.status, e.resources, e.start_ms, e.end_ms, e.buffer_minutes, e.hold_expires_ms || null, e.external_ref || null, data]
      );
    },
    async remove(id) { await db.query('delete from bookings where id=$1', [id]); },
    async getById(id) { return toEntry((await db.query('select * from bookings where id=$1', [id])).rows[0]); },
    async getByExternalRef(ref) { return toEntry((await db.query('select * from bookings where external_ref=$1', [ref])).rows[0]); },
    async findPendingByEmail(email) {
      const { rows } = await db.query(
        `select * from bookings
          where status='deposit_pending' and data->'customer'->>'email' = $1
            and created_at > now() - interval '24 hours'
          order by created_at desc limit 1`,
        [email]
      );
      return toEntry(rows[0]);
    },
    async setStatus(id, status, patch = {}) {
      const { rows } = await db.query(
        `update bookings set status=$2, data = data || $3::jsonb where id=$1 returning *`,
        [id, status, JSON.stringify(patch)]
      );
      return toEntry(rows[0]);
    },
    async updateTimes(id, startMs, endMs) {
      await db.query('update bookings set start_ms=$2, end_ms=$3 where id=$1', [id, startMs, endMs]);
    },
    async getIdempotent(key) {
      const { rows } = await db.query('select response from idempotency_keys where key=$1', [key]);
      return rows[0] ? rows[0].response : null;
    },
    async saveIdempotent(key, rec) {
      await db.query('insert into idempotency_keys (key,response) values ($1,$2) on conflict (key) do nothing', [key, JSON.stringify(rec)]);
    },
  });
  return {
    kind: 'postgres',
    ...methods(pool),
    async transaction(resources, fn) {
      const client = await pool.connect();
      try {
        await client.query('BEGIN');
        for (const r of [...resources].sort()) await client.query('select pg_advisory_xact_lock(hashtext($1))', [r]); // sorted => no deadlock
        const out = await fn(methods(client));
        await client.query('COMMIT');
        return out;
      } catch (err) {
        await client.query('ROLLBACK').catch(() => {});
        throw err;
      } finally {
        client.release();
      }
    },
  };
}

const store = process.env.DATABASE_URL ? createPostgresStore(process.env.DATABASE_URL) : createMemoryStore();
if (store.kind === 'memory') console.warn('WARNING: DATABASE_URL not set – using in-memory store (testing only, data lost on restart).');

/* ======================= 3. VALIDATION & PRICING ======================= */
class HttpError extends Error {
  constructor(status, message) {
    super(message);
    this.status = status;
  }
}
const str = (v, max = 300) => (typeof v === 'string' ? v.trim().slice(0, max) : '');

// Fields the booking page sends for the CRM (same keys the old intake webhook used). Money fields are
// recomputed by the server before forwarding; these are only descriptive labels from the browser.
const CRM_KEYS = [
  'first_name', 'last_name', 'email', 'phone', 'address1', 'city', 'state', 'postal_code', 'catalog_version',
  'experience_id', 'package_id', 'duration_hours', 'timezone', 'event_end_time', 'resources', 'extra_ids', 'quote_items',
  'travel_id', 'experience', 'experience_selected', 'package', 'addons', 'addons_detail', 'travel_distance', 'travel_fee',
  'event_start_iso', 'event_end_iso', 'duration_minutes', 'buffer_minutes', 'blocked_until_iso', 'balance_due_date',
  'balance_due_immediately', 'balance_invoice_requested', 'balance_invoice_status', 'event_date', 'event_start_time',
  'time_slot', 'guest_count', 'event_category', 'tax_exempt', 'parking_notes', 'special_notes', 'special_requests',
  'terms_agreed', 'source', 'tags', 'submitted_at', 'page_url', 'referrer',
];
function pickCrm(src) {
  const out = {};
  for (const k of CRM_KEYS) {
    const v = src[k];
    if (v === undefined || v === null) continue;
    if (Array.isArray(v)) out[k] = v.map((x) => str(String(x), 100)).join(', ');
    else if (typeof v !== 'object') out[k] = str(String(v), 500);
  }
  for (const k of Object.keys(src)) if (/^utm_/.test(k)) out[k] = str(String(src[k]), 200);
  return out;
}

/** Shared by /availability and /reserve. Everything authoritative comes from the catalog, never the browser. */
function parseScheduling(src) {
  if (!src || typeof src !== 'object') throw new HttpError(400, 'Request body must be a JSON object');
  const dateStr = src.date || src.event_date;
  if (typeof dateStr !== 'string' || !/^\d{4}-\d{2}-\d{2}$/.test(dateStr)) throw new HttpError(400, 'date must be YYYY-MM-DD');
  const day = DateTime.fromISO(dateStr, { zone: TZ }).startOf('day');
  if (!day.isValid) throw new HttpError(400, 'date is not a valid calendar date');
  if (src.timezone !== undefined && !DateTime.now().setZone(String(src.timezone)).isValid) throw new HttpError(400, 'invalid timezone');
  // `timezone` is informational: all hours and slots are computed in America/New_York (DST-aware).

  const exp = EXPERIENCES[src.experience_id];
  if (!exp) throw new HttpError(400, 'Unknown experience_id');
  if (!exp.bookable) throw new HttpError(422, 'This experience is quote-only and cannot be booked online');
  const pkg = exp.packages[src.package_id];
  if (!pkg) throw new HttpError(400, 'Unknown package_id for this experience');
  if (src.duration_minutes !== undefined && src.duration_minutes !== pkg.hours * 60) throw new HttpError(400, 'duration_minutes does not match package');

  const extras = [...new Set(Array.isArray(src.extra_ids) ? src.extra_ids.map(String) : [])];
  for (const id of extras) if (!exp.addons.includes(id)) throw new HttpError(400, `Add-on "${id}" is not available for ${exp.name}`);
  for (const pair of EXCLUSIVE) if (pair.every((id) => extras.includes(id))) throw new HttpError(400, `${pair.join(' and ')} cannot be combined`);

  let travelId = null;
  if (exp.delivery) {
    travelId = String(src.travel_id || '');
    if (!(travelId in TRAVEL)) throw new HttpError(400, 'travel_id is required for delivery experiences');
    if (TRAVEL[travelId] === null) throw new HttpError(422, 'Travel beyond 49 miles requires a quote – please call');
  }

  const bufferIn = src.buffer_minutes === undefined ? 0 : src.buffer_minutes;
  if (!Number.isInteger(bufferIn) || bufferIn < 0 || bufferIn > 240) throw new HttpError(400, 'invalid buffer_minutes');

  const resources = [...new Set([...(pkg.resources || exp.resources), ...extras.flatMap((id) => ADDON_RESOURCES[id] || [])])].sort();
  if (!resources.length) throw new HttpError(500, 'No resources mapped for this booking');

  return {
    dateStr, day, expId: src.experience_id, exp, pkgId: src.package_id, pkg, extras, travelId, resources,
    durationMin: pkg.hours * 60,
    bufferMin: Math.max(CONFIG.MANDATORY_BUFFER_MIN, bufferIn), // one post-event buffer, not stacked
  };
}

function priceBooking(r, taxExemptClaimed) {
  const lines = [{ name: r.pkgId, cents: r.pkg.price * 100 }];
  let pending = false;
  for (const id of r.extras) {
    if (ADDONS[id].price == null) pending = true;
    else lines.push({ name: id, cents: ADDONS[id].price * 100 });
  }
  if (r.travelId) lines.push({ name: `travel_${r.travelId}`, cents: TRAVEL[r.travelId] * 100 });
  const subtotal = lines.reduce((s, l) => s + l.cents, 0);
  const tax = taxExemptClaimed ? 0 : Math.round(subtotal * CONFIG.TAX_RATE);
  const total = subtotal + tax;
  return {
    lines, subtotal_cents: subtotal, tax_cents: tax, total_cents: total,
    deposit_cents: CONFIG.DEPOSIT_CENTS, balance_cents: Math.max(total - CONFIG.DEPOSIT_CENTS, 0),
    price_needs_confirmation: pending, tax_exempt_pending_verification: !!taxExemptClaimed,
  };
}

/* ======================= 4. SCHEDULING LOGIC ======================= */
/** Hourly starts that finish by closing, with buffer done by 10 PM, no blackout, and >= minStartMs (notice). */
function candidateStarts(day, hours, durationMin, bufferMin, minStartMs) {
  if (CONFIG.BLACKOUT_DATES.has(day.toISODate())) return [];
  const hardClose = day.set({ hour: hours[1] });
  const bufferCutoff = day.set({ hour: CONFIG.BUFFER_CUTOFF_HOUR });
  const out = [];
  for (let h = hours[0]; h < hours[1]; h++) {
    const start = day.set({ hour: h });
    const end = start.plus({ minutes: durationMin });
    if (end > hardClose || end.plus({ minutes: bufferMin }) > bufferCutoff) break;
    if (start.toMillis() >= minStartMs) out.push(start);
  }
  return out;
}
const minStart = (now) => now + CONFIG.MIN_NOTICE_HOURS * 3600000;

/** proposed_start < existing_end+buffer AND existing_start < proposed_end+buffer (checks before AND after). */
function overlaps(pStart, pEnd, pBufMin, e) {
  const eBuf = Math.max(CONFIG.MANDATORY_BUFFER_MIN, e.buffer_minutes || 0) * 60000;
  return pStart < e.end_ms + eBuf && e.start_ms < pEnd + pBufMin * 60000;
}

function parseStart(src, dateStr) {
  const label = src.start_time || src.event_start_time;
  const iso = src.start_iso || src.event_start_iso;
  let fromLabel = null;
  if (label) {
    fromLabel = DateTime.fromFormat(`${dateStr} ${String(label).trim().toUpperCase()}`, 'yyyy-MM-dd h:mm a', { zone: TZ, locale: 'en-US' });
    if (!fromLabel.isValid) throw new HttpError(400, 'Could not parse start time');
  }
  let fromIso = null;
  if (iso) {
    fromIso = DateTime.fromISO(String(iso), { setZone: true });
    if (!fromIso.isValid) throw new HttpError(400, 'Could not parse start_iso');
  }
  if (!fromLabel && !fromIso) throw new HttpError(400, 'start time is required');
  if (fromLabel && fromIso && fromLabel.toMillis() !== fromIso.toMillis()) throw new HttpError(400, 'start time and ISO timestamp disagree');
  return (fromLabel || fromIso).setZone(TZ);
}

const newBookingId = () => 'PGU-' + crypto.randomBytes(5).toString('hex').toUpperCase();

/** Interim checkout builder – restricted to approved HTTPS provider domains. Replace with booking-specific HL invoice/link. */
async function createCheckoutUrl(entry) {
  const url = new URL(CONFIG.CHECKOUT_BASE_URL);
  if (url.protocol !== 'https:' || !CONFIG.APPROVED_CHECKOUT_HOSTS.includes(url.hostname)) throw new Error('Checkout host not approved');
  url.searchParams.set('booking_id', entry.id);
  const c = entry.customer || {}; // prefill the HL checkout so the payment email matches the booking email
  if (c.email) url.searchParams.set('email', c.email);
  if (c.first_name) url.searchParams.set('first_name', c.first_name);
  if (c.last_name) url.searchParams.set('last_name', c.last_name);
  if (c.phone) url.searchParams.set('phone', c.phone);
  return url.toString();
}

/**
 * HIGHLEVEL MIRROR (outbound). Called after the database commit; failures are logged and must be reconciled,
 * never allowed to break the reservation. Events: hold_created | confirmed | cancelled | rescheduled.
 * With a Private Integration token (process.env.HL_TOKEN, API base https://services.leadconnectorhq.com):
 *   - upsert ONE contact and ONE opportunity per booking (never per resource) and ONE invoice for the balance
 *   - create one appointment per resource calendar (Combo = Truck calendar + Room calendar, linked by entry.id in the notes)
 *   - map entry.experience_id/package_id/extra_ids/travel_id to real HL calendar, staff and service IDs here
 * INBOUND (native/manual HL bookings blocking the website): in HL, add a workflow "Appointment created/updated/cancelled"
 * -> webhook POST /admin/manual-bookings (or /admin/bookings/cancel, /reschedule) with external_ref = HL appointment id.
 */
async function syncToHighLevel(event, entry) {
  // New hold -> send the booking details to the HighLevel intake (inbound webhook) so the contact, opportunity and
  // custom fields (and the confirmation email/SMS merge fields) hold the REAL booking. URL kept server-side in Render.
  if (event === 'hold_created' && process.env.HL_INTAKE_WEBHOOK_URL && entry.crm) {
    const p = entry.pricing || {};
    const usd = (c) => (Number(c || 0) / 100).toFixed(2);
    const payload = {
      ...entry.crm,
      booking_id: entry.id,
      subtotal: usd(p.subtotal_cents), tax: usd(p.tax_cents), total_event_price: usd(p.total_cents),
      deposit_due: usd(p.deposit_cents), remaining_balance: usd(p.balance_cents), // authoritative, from the server
      remaining_balance_cents: p.balance_cents || 0,
      price_needs_confirmation: p.price_needs_confirmation ? 'Yes' : 'No',
      payment_status: 'Deposit pending',
      source: (entry.crm && entry.crm.source) || 'Website Booking Form',
    };
    const res = await fetch(process.env.HL_INTAKE_WEBHOOK_URL, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(payload) });
    if (!res.ok) throw new Error('HL intake webhook returned ' + res.status);
  }
}
const fireSync = (event, entry) => syncToHighLevel(event, entry).catch((e) => console.error('HL sync failed', event, entry && entry.id, e.message));

/** lock -> idempotency replay -> slot validation -> conflict check -> insert -> checkout; atomic per resource set. */
async function attemptPlace({ resources, startMs, endMs, bufferMin, status, details, idempotencyKey, fingerprint, validate, externalRef }) {
  const result = await store.transaction(resources, async (tx) => {
    if (idempotencyKey) {
      const prior = await tx.getIdempotent(idempotencyKey);
      if (prior) {
        if (prior.fp !== fingerprint) return { code: 422, body: { status: 'idempotency_conflict', message: 'This idempotency_key was used for a different booking.' } };
        return { code: 200, body: prior.body };
      }
    }
    const now = Date.now();
    if (validate && !validate(now))
      return { code: 422, body: { status: 'invalid_slot', message: 'That start time is outside operating hours, inside the 24-hour notice window, or blacked out.' } };

    const nearby = await tx.listBlocking(resources, startMs - DAY_MS, endMs + DAY_MS, now);
    if (nearby.some((e) => overlaps(startMs, endMs, bufferMin, e)))
      return { code: 409, body: { status: 'conflict', message: 'That time is no longer available.' } };

    const entry = {
      id: newBookingId(), status, resources, start_ms: startMs, end_ms: endMs, buffer_minutes: bufferMin,
      external_ref: externalRef || null, created_at: new Date().toISOString(), ...details,
    };
    if (status === 'deposit_pending') entry.hold_expires_ms = now + CONFIG.HOLD_MINUTES * 60000;
    await tx.insert(entry);

    let body;
    if (status === 'deposit_pending') {
      try {
        body = {
          status: 'deposit_pending', booking_id: entry.id, deposit_cents: CONFIG.DEPOSIT_CENTS,
          hold_expires_at: new Date(entry.hold_expires_ms).toISOString(), checkout_url: await createCheckoutUrl(entry),
        };
      } catch (err) {
        await tx.remove(entry.id); // release the hold (Postgres also rolls back)
        console.error('Checkout creation failed:', err.message);
        throw new HttpError(502, 'Could not create checkout link. No booking was made.');
      }
    } else body = { status, booking_id: entry.id };
    if (idempotencyKey) await tx.saveIdempotent(idempotencyKey, { fp: fingerprint, body });
    return { code: 200, body, entry };
  });
  if (result.entry && status !== 'manual') fireSync('hold_created', result.entry); // manual bookings originate in HL: never echo them back
  return result;
}

/* ============================ 5. EXPRESS APP ============================ */
const app = express();
app.set('trust proxy', 1);
app.use(express.json({ limit: '50kb' }));

// CORS: partygameusa.com (+www). Add the GHL preview/funnel domain via ALLOWED_ORIGINS="https://a.com,https://b.com"
const allowedOrigins = new Set([
  'https://partygameusa.com', 'https://www.partygameusa.com',
  ...(process.env.ALLOWED_ORIGINS || '').split(',').map((s) => s.trim()).filter(Boolean),
]);
app.use(
  cors({
    origin(origin, cb) {
      if (!origin || allowedOrigins.has(origin)) return cb(null, true); // no Origin = server-to-server (GHL workflows, curl)
      return cb(new HttpError(403, 'Origin not allowed'));
    },
    methods: ['GET', 'POST', 'OPTIONS'],
    allowedHeaders: ['Content-Type', 'x-api-key'],
    maxAge: 86400,
  })
);
app.use(rateLimit({ windowMs: 60000, limit: 120, standardHeaders: true, legacyHeaders: false }));

const safeEqual = (a, b) => {
  const x = Buffer.from(String(a || ''));
  const y = Buffer.from(String(b || ''));
  return x.length === y.length && crypto.timingSafeEqual(x, y);
};
const wrap = (fn) => (req, res, next) => fn(req, res, next).catch(next);
const adminAuth = (req, _res, next) => {
  if (!process.env.ADMIN_API_KEY) return next(new HttpError(503, 'ADMIN_API_KEY is not configured'));
  return safeEqual(req.get('x-admin-key'), process.env.ADMIN_API_KEY) ? next() : next(new HttpError(401, 'Bad admin key'));
};

app.get('/health', (_req, res) => res.json({ ok: true, version: '4.4', store: store.kind }));

// ---- POST /availability (fails closed: any error => non-200, frontend shows "unavailable") ----
app.post('/availability', wrap(async (req, res) => {
  const r = parseScheduling(req.body);
  const now = Date.now();
  const existing = await store.listBlocking(r.resources, r.day.minus({ days: 1 }).toMillis(), r.day.plus({ days: 2 }).toMillis(), now);
  const slots = candidateStarts(r.day, r.exp.hours, r.durationMin, r.bufferMin, minStart(now)).filter((s) => {
    const a = s.toMillis();
    const b = s.plus({ minutes: r.durationMin }).toMillis();
    return !existing.some((e) => overlaps(a, b, r.bufferMin, e));
  });
  res.json({ available_start_times: slots.map((s) => s.setLocale('en-US').toFormat('h:mm a')) });
}));

// ---- POST /reserve  { idempotency_key, booking } ----
app.post('/reserve', wrap(async (req, res) => {
  const { idempotency_key, booking } = req.body || {};
  if (typeof idempotency_key !== 'string' || idempotency_key.length < 8 || idempotency_key.length > 200)
    throw new HttpError(400, 'idempotency_key (8-200 chars) is required');
  const r = parseScheduling(booking);
  const start = parseStart(booking, r.dateStr);
  const startMs = start.toMillis();
  const endMs = start.plus({ minutes: r.durationMin }).toMillis();

  const customer = { first_name: str(booking.first_name, 80), last_name: str(booking.last_name, 80), email: str(booking.email, 200).toLowerCase(), phone: str(booking.phone, 40) };
  if (!customer.first_name || !customer.last_name) throw new HttpError(400, 'Name is required');
  if (!/^[^@\s]+@[^@\s]+\.[^@\s]+$/.test(customer.email)) throw new HttpError(400, 'Valid email is required');
  if (customer.phone.replace(/\D/g, '').length < 10) throw new HttpError(400, 'Valid phone is required');
  if (booking.terms_agreed !== 'Yes') throw new HttpError(400, 'Terms must be accepted');
  if (r.exp.delivery && !(str(booking.address1) && str(booking.city) && str(booking.state) && str(booking.postal_code)))
    throw new HttpError(400, 'Event address is required for delivery experiences');

  const pricing = priceBooking(r, booking.tax_exempt === 'Yes'); // browser prices are ignored
  const fingerprint = crypto.createHash('sha256')
    .update(JSON.stringify([r.expId, r.pkgId, [...r.extras].sort(), r.travelId, startMs, customer.email]))
    .digest('hex');

  const result = await attemptPlace({
    resources: r.resources, startMs, endMs, bufferMin: r.bufferMin, status: 'deposit_pending',
    idempotencyKey: idempotency_key, fingerprint,
    validate: (now) => candidateStarts(r.day, r.exp.hours, r.durationMin, r.bufferMin, minStart(now)).some((c) => c.toMillis() === startMs),
    details: {
      experience_id: r.expId, package_id: r.pkgId, duration_min: r.durationMin, extra_ids: r.extras, travel_id: r.travelId,
      customer, pricing, crm: pickCrm(booking),
      event: {
        event_date: r.dateStr, event_start_time: str(booking.event_start_time, 20), guest_count: str(String(booking.guest_count || ''), 10),
        event_category: str(booking.event_category), address1: str(booking.address1), city: str(booking.city), state: str(booking.state, 2).toUpperCase(),
        postal_code: str(booking.postal_code, 10), parking_notes: str(booking.parking_notes, 500), special_notes: str(booking.special_notes, 500),
        special_requests: str(booking.special_requests, 1000),
      },
      source: str(booking.source, 100),
    },
  });
  res.status(result.code).json(result.body);
}));

// ---- POST /webhooks/payment-confirmed  { booking_id | email, amount_cents, payment_id } ----
// Called by the HighLevel workflow "Payment received" (product = Booking Deposit). Only this authenticated
// event confirms a booking – a browser redirect is NOT proof of payment.
// Auth: header x-webhook-secret (preferred) or ?secret= in the URL if the HL webhook action cannot send headers.
// Matching: booking_id if given, otherwise the newest unconfirmed hold (last 24h) with the same customer email.
app.post('/webhooks/payment-confirmed', wrap(async (req, res) => {
  if (!process.env.PAYMENT_WEBHOOK_SECRET) throw new HttpError(503, 'PAYMENT_WEBHOOK_SECRET is not configured');
  if (!safeEqual(req.get('x-webhook-secret') || req.query.secret, process.env.PAYMENT_WEBHOOK_SECRET)) throw new HttpError(401, 'Bad secret');
  const raw = req.body || {};
  const cd = raw.customData && typeof raw.customData === 'object' ? raw.customData : {};
  const body = { ...raw, ...cd }; // HighLevel nests "Custom Data" pairs under customData: accept both places
  if (Number(body.amount_cents) !== CONFIG.DEPOSIT_CENTS)
    throw new HttpError(422, `Deposit amount mismatch (fields received: ${Object.keys(body).slice(0, 40).join(', ')})`); // keys only, never values
  const email = str(body.email, 200).toLowerCase();
  let b = null;
  if (body.booking_id) b = await store.getById(String(body.booking_id));
  else if (email) b = await store.findPendingByEmail(email);
  if (!b) throw new HttpError(404, 'No matching booking – reconcile manually');
  const payment_id = String(body.payment_id || '');
  if (b.status === 'confirmed') return res.json({ status: 'confirmed', booking_id: b.id, duplicate: true }); // duplicate event
  if (b.status === 'cancelled') throw new HttpError(409, 'Booking was cancelled – refund/reconcile manually');

  const out = await store.transaction(b.resources, async (tx) => {
    const fresh = await tx.getById(b.id);
    if (fresh.status === 'deposit_pending' && fresh.hold_expires_ms <= Date.now()) {
      // late payment: only confirm if the slot is still free
      const clash = (await tx.listBlocking(fresh.resources, fresh.start_ms - DAY_MS, fresh.end_ms + DAY_MS, Date.now()))
        .some((e) => e.id !== fresh.id && overlaps(fresh.start_ms, fresh.end_ms, fresh.buffer_minutes, e));
      if (clash) return { code: 409, body: { status: 'late_payment_conflict', message: 'Hold expired and slot was taken – refund required' }, entry: null };
    }
    const updated = await tx.setStatus(fresh.id, 'confirmed', { payment_id: str(payment_id, 100), deposit_paid_at: new Date().toISOString() });
    return { code: 200, body: { status: 'confirmed', booking_id: fresh.id }, entry: updated };
  });
  if (out.entry) fireSync('confirmed', out.entry);
  res.status(out.code).json(out.body);
}));

// ---- POST /admin/manual-bookings: { resources[], date, start_time, duration_minutes, buffer_minutes?, note?, external_ref? } ----
app.post('/admin/manual-bookings', adminAuth, wrap(async (req, res) => {
  const b = req.body || {};
  const resources = [...new Set(Array.isArray(b.resources) ? b.resources.map(String) : [])].sort();
  if (!resources.length || resources.some((x) => !KNOWN_RESOURCES.has(x))) throw new HttpError(400, `resources must be from: ${[...KNOWN_RESOURCES].join(', ')}`);
  if (!Number.isInteger(b.duration_minutes) || b.duration_minutes < 30 || b.duration_minutes > 1440) throw new HttpError(400, 'invalid duration_minutes');
  const rawIso = b.start_iso ? DateTime.fromISO(String(b.start_iso), { setZone: true }).setZone(TZ) : null;
  const dateStr = /^\d{4}-\d{2}-\d{2}$/.test(String(b.date || '')) ? String(b.date) : rawIso && rawIso.isValid ? rawIso.toISODate() : '';
  if (!dateStr) throw new HttpError(400, 'date must be YYYY-MM-DD');
  const start = parseStart(b, dateStr);
  const startMs = start.toMillis();
  const externalRef = str(b.external_ref, 100) || null;
  const result = await attemptPlace({
    resources, startMs, endMs: startMs + b.duration_minutes * 60000,
    bufferMin: Math.max(CONFIG.MANDATORY_BUFFER_MIN, Number.isInteger(b.buffer_minutes) ? b.buffer_minutes : 0),
    status: 'manual', externalRef,
    idempotencyKey: externalRef ? `ext:${externalRef}` : null, fingerprint: externalRef ? `${startMs}:${resources.join(',')}` : null,
    details: { note: str(b.note, 500) }, // manual bookings may sit outside normal hours/notice but can never overlap
  });
  res.status(result.code).json(result.body);
}));

async function findBooking(body) {
  const b = body || {};
  const found = b.booking_id ? await store.getById(String(b.booking_id)) : b.external_ref ? await store.getByExternalRef(String(b.external_ref)) : null;
  if (!found) throw new HttpError(404, 'Booking not found');
  return found;
}

// ---- POST /admin/bookings/cancel { booking_id | external_ref } -> releases ALL linked resources ----
app.post('/admin/bookings/cancel', adminAuth, wrap(async (req, res) => {
  const b = await findBooking(req.body);
  const updated = await store.setStatus(b.id, 'cancelled', { cancelled_at: new Date().toISOString() });
  fireSync('cancelled', updated);
  res.json({ status: 'cancelled', booking_id: b.id }); // refunds/credits follow approved policy – handled outside this API
}));

// ---- POST /admin/bookings/reschedule { booking_id | external_ref, date, start_time } ----
// New time is secured on ALL resources first; on any failure the original reservation is untouched.
app.post('/admin/bookings/reschedule', adminAuth, wrap(async (req, res) => {
  const b = await findBooking(req.body);
  const dateStr = str(req.body.date, 10);
  if (!/^\d{4}-\d{2}-\d{2}$/.test(dateStr)) throw new HttpError(400, 'date must be YYYY-MM-DD');
  const start = parseStart(req.body, dateStr);
  const newStart = start.toMillis();
  const newEnd = newStart + (b.end_ms - b.start_ms);
  const day = DateTime.fromISO(dateStr, { zone: TZ }).startOf('day');

  const out = await store.transaction(b.resources, async (tx) => {
    const fresh = await tx.getById(b.id);
    if (!fresh || !['confirmed', 'manual', 'deposit_pending'].includes(fresh.status)) return { code: 409, body: { status: 'not_reschedulable' } };
    const exp = EXPERIENCES[fresh.experience_id];
    if (exp && !candidateStarts(day, exp.hours, fresh.duration_min, fresh.buffer_minutes, 0).some((c) => c.toMillis() === newStart))
      return { code: 422, body: { status: 'invalid_slot', message: 'Outside operating hours or blacked out.' } };
    const nearby = (await tx.listBlocking(fresh.resources, newStart - DAY_MS, newEnd + DAY_MS, Date.now())).filter((e) => e.id !== fresh.id);
    if (nearby.some((e) => overlaps(newStart, newEnd, fresh.buffer_minutes, e))) return { code: 409, body: { status: 'conflict', message: 'New time unavailable; original booking kept.' } };
    await tx.updateTimes(fresh.id, newStart, newEnd);
    return { code: 200, body: { status: 'rescheduled', booking_id: fresh.id }, entry: { ...fresh, start_ms: newStart, end_ms: newEnd } };
  });
  if (out.entry) fireSync('rescheduled', out.entry);
  res.status(out.code).json(out.body);
}));

app.use((_req, res) => res.status(404).json({ error: 'Not found' }));
// eslint-disable-next-line no-unused-vars
app.use((err, _req, res, _next) => {
  if (err.type === 'entity.parse.failed') return res.status(400).json({ error: 'Invalid JSON body' });
  if (err instanceof HttpError) return res.status(err.status).json({ error: err.message });
  console.error(err.message); // never log customer payloads
  res.status(500).json({ error: 'Internal server error' });
});

module.exports = app;
if (require.main === module) {
  const port = process.env.PORT || 3000;
  app.listen(port, () => console.log(`Party Game USA API v4.4 on :${port} (store: ${store.kind})`));
}
