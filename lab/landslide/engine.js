// Landslide, fast part for searching: tilts on fixed arrays, clean positions, a simulated person, blind shakers, the reset with the coin in the hand.
// Still missing: a test against tilt() in rules.js, and the merge into rules.js.
"use strict";
const clz = Math.clz32, L = require("./rules.js"), order = {cw: [0,2,1,3], ccw: [0,3,1,2]};
function engine(w, h, slot, bits = 16) {
  const N = w * h, row = new Int32Array(12), xn = new Int32Array(12), xf = new Int32Array(12), p = new Int32Array(12);
  const col = new Int32Array(12), yn = new Int32Array(12), yf = new Int32Array(12), q = new Int32Array(12), mask = new Int32Array(Math.max(w, h)), rx = new Int32Array(12), ry = new Int32Array(12);
  let nx = 0, ny = 0, cx = 0, cy = 0;
  const E = {w, h, slot, N, p, q, row, col, xn, yn, xf, yf, rx, ry};
  E.load = d => {
    const X = d.bars.filter(b => b.axis === "x").sort((a, b) => a.y - b.y || a.x - b.x), Y = d.bars.filter(b => b.axis === "y").sort((a, b) => a.x - b.x || a.y - b.y);
    nx = E.nx = X.length; ny = E.ny = Y.length; [cx, cy] = d.coin; let size = 1;
    X.forEach((b, i) => { row[i] = b.y; xn[i] = b.n; xf[i] = (1 << b.n) - 1; p[i] = b.x; size *= rx[i] = w - b.n + 1; });
    Y.forEach((b, i) => { col[i] = b.x; yn[i] = b.n; yf[i] = (1 << b.n) - 1; q[i] = b.y; size *= ry[i] = h - b.n + 1; });
    E.total = size * (N + 1);
  };
  const walls = t => {
    mask.fill(0);
    if (t < 2) for (let j = 0; j < ny; j++) { const b = 1 << col[j]; for (let r = q[j], e = r + yn[j]; r < e; r++) mask[r] |= b; }
    else for (let i = 0; i < nx; i++) { const b = 1 << row[i]; for (let x = p[i], e = x + xn[i]; x < e; x++) mask[x] |= b; }
  };
  const low = (m, a) => 32 - clz(m & (1 << a) - 1), high = (f, n) => f ? 31 - clz(f & -f) : n;
  E.tip = (t, reach) => {
    walls(t); let wait = true;
    if (t === 0) {
      for (let i = 0; i < nx; i++) { const y = row[i], a = p[i]; if (wait && y === cy && a > cx) { left(reach); wait = false; } const m = mask[y]; let u = low(m, a); if (a - u > reach) u = a - reach; p[i] = u; mask[y] = m | xf[i] << u; }
      if (wait) left(reach);
    } else if (t === 1) {
      for (let i = nx - 1; i >= 0; i--) { const y = row[i], a = p[i]; if (wait && y === cy && a < cx) { right(reach); wait = false; } const n = xn[i], m = mask[y]; let u = high(m >> a + n, w - n - a); if (u > reach) u = reach; p[i] = a + u; mask[y] = m | xf[i] << a + u; }
      if (wait) right(reach);
    } else if (t === 2) {
      if (cx === w) wait = false;
      for (let j = 0; j < ny; j++) { const x = col[j], a = q[j]; if (wait && x === cx && a > cy) { back(reach); wait = false; } const m = mask[x]; let u = low(m, a); if (a - u > reach) u = a - reach; q[j] = u; mask[x] = m | yf[j] << u; }
      if (wait) back(reach);
    } else {
      if (cx === w) wait = false;
      for (let j = ny - 1; j >= 0; j--) { const x = col[j], a = q[j]; if (wait && x === cx && a < cy) { front(reach); wait = false; } const n = yn[j], m = mask[x]; let u = high(m >> a + n, h - n - a); if (u > reach) u = reach; q[j] = a + u; mask[x] = m | yf[j] << a + u; }
      if (wait) front(reach);
    }
  };
  const left = reach => { const m = mask[cy]; let u = low(m, cx); if (cx - u > reach) u = cx - reach; cx = u; if (u < w) mask[cy] = m | 1 << u; };
  const right = reach => { if (cx === w) return; const m = mask[cy]; let u = high(m >> cx + 1, cy === slot ? w - cx : w - 1 - cx); if (u > reach) u = reach; cx += u; if (cx < w) mask[cy] = m | 1 << cx; };
  const back = reach => { const m = mask[cx]; let u = low(m, cy); if (cy - u > reach) u = cy - reach; cy = u; mask[cx] = m | 1 << u; };
  const front = reach => { const m = mask[cx]; let u = high(m >> cy + 1, h - 1 - cy); if (u > reach) u = reach; cy += u; mask[cx] = m | 1 << cy; };
  E.cup = () => { cx = w; cy = slot; };
  /** Put the bars of the lanes anywhere they fit. False when they never do. */
  E.one = () => { mask.fill(0);
    const row1 = () => { for (let i = 0, x = 0, y = -1; i < nx; i++) { if (row[i] !== y) { y = row[i]; x = 0; } while (x + xn[i] <= w && mask[y] & xf[i] << x) x++; if (x + xn[i] > w) return false; p[i] = x; x += xn[i]; } return true; };
    const up = j => { if (j === ny) return row1(); for (let y = j && col[j-1] === col[j] ? q[j-1] + yn[j-1] : 0; y + yn[j] <= h; y++) { q[j] = y; for (let r = y; r < y + yn[j]; r++) mask[r] |= 1 << col[j]; const ok = up(j + 1); for (let r = y; r < y + yn[j]; r++) mask[r] ^= 1 << col[j]; if (ok) return true; } return false; };
    nx = E.nx; ny = E.ny; cx = w; cy = slot; return up(0); };
  /** True when somebody who may hold every piece can lead the coin from position v to the slot. Otherwise the
   *  coin sits in a pocket that it can never have entered. Everything seen goes into the set. */
  E.linked = (v, pocket) => { const todo = [v]; pocket.add(v); let wy = [], wx = [], s = 1; for (let j = ny - 1; j >= 0; j--) { wy[j] = s; s *= ry[j]; } for (let i = nx - 1; i >= 0; i--) { wx[i] = s; s *= rx[i]; }
    const R = new Int32Array(h), M = new Int32Array(w), add = u => { if (!pocket.has(u)) { pocket.add(u); todo.push(u); } };
    while (todo.length) { const v = todo.pop(); E.set(v); R.fill(0); M.fill(0);
      if (cx === w - 1 && cy === slot) return true;
      for (let i = 0; i < nx; i++) { R[row[i]] |= xf[i] << p[i]; for (let x = p[i]; x < p[i] + xn[i]; x++) M[x] |= 1 << row[i]; } for (let j = 0; j < ny; j++) { M[col[j]] |= yf[j] << q[j]; for (let y = q[j]; y < q[j] + yn[j]; y++) R[y] |= 1 << col[j]; }
      if (cx && !(R[cy] >> cx - 1 & 1)) add(v - s); if (cx < w - 1 && !(R[cy] >> cx + 1 & 1)) add(v + s); if (cy && !(M[cx] >> cy - 1 & 1)) add(v - w * s); if (cy < h - 1 && !(M[cx] >> cy + 1 & 1)) add(v + w * s);
      R[cy] |= 1 << cx; M[cx] |= 1 << cy;
      for (let i = 0; i < nx; i++) { const a = p[i], b = a + xn[i], m = R[row[i]]; if (a && !(m >> a - 1 & 1)) add(v - wx[i]); if (b < w && !(m >> b & 1)) add(v + wx[i]); }
      for (let j = 0; j < ny; j++) { const a = q[j], b = a + yn[j], m = M[col[j]]; if (a && !(m >> a - 1 & 1)) add(v - wy[j]); if (b < h && !(m >> b & 1)) add(v + wy[j]); } }
    return false; };
  E.out = () => cx === w; E.coin = () => [cx, cy]; E.away = () => cx === w ? 0 : w - cx + Math.abs(slot - cy);
  E.get = () => { let v = cx === w ? N : cy * w + cx; for (let i = 0; i < nx; i++) v = v * rx[i] + p[i]; for (let j = 0; j < ny; j++) v = v * ry[j] + q[j]; return v; };
  E.set = v => {
    for (let j = ny - 1; j >= 0; j--) { const r = ry[j], u = Math.floor(v / r); q[j] = v - u * r; v = u; }
    for (let i = nx - 1; i >= 0; i--) { const r = rx[i], u = Math.floor(v / r); p[i] = v - u * r; v = u; }
    if (v === N) { cx = w; cy = slot; } else { cx = v % w; cy = v / w | 0; }
  };
  E.board = () => { const bars = []; for (let i = 0; i < nx; i++) bars.push({axis: "x", x: p[i], y: row[i], n: xn[i]}); for (let j = 0; j < ny; j++) bars.push({axis: "y", x: col[j], y: q[j], n: yn[j]}); return {w, h, slot, coin: [cx, cy], bars}; };
  // Clean graph: hash table with open addressing; positions, four followers, tilts still needed.
  const H = 1 << bits, key = new Float64Array(H), val = new Int32Array(H), used = new Int32Array(H), at = new Float64Array(H), next = new Int32Array(4 * H), dist = new Int32Array(H), head = new Int32Array(H), link = new Int32Array(4 * H), todo = new Int32Array(H), seen = new Int8Array(H);
  let stamp = 0;
  /** Number of positions, 0 when there are more than limit. stuck in E.stuck, tilts in E.left. early: stop when the coin can leave in fewer tilts. */
  E.clean = (start, limit = 20000, early = 0) => {
    stamp++; let n = 0;
    const find = v => { let k = (v * 0.6180339887498949 % 1) * H | 0; while (used[k] === stamp) { if (key[k] === v) return val[k]; k = k + 1 & H - 1; } used[k] = stamp; key[k] = v; at[n] = v; val[k] = n; dist[n] = -1; head[n] = -1; return n++; };
    for (const v of start) find(v);
    let edge = n, depth = 0;
    for (let k = 0; k < n; k++) {
      if (k === edge) { depth++; edge = n; }
      if (n > limit) return 0;
      E.set(at[k]); seen[k] = E.away();
      if (cx === w) { if (depth < early) return 0; next[4*k] = next[4*k+1] = next[4*k+2] = next[4*k+3] = k; continue; }
      for (let t = 0; t < 4; t++) { if (t) E.set(at[k]); E.tip(t, 99); next[4*k+t] = find(E.get()); }
    }
    let m = 0;
    for (let k = 0; k < n; k++) { if (!seen[k]) { dist[k] = 0; todo[m++] = k; } else for (let t = 0; t < 4; t++) { const u = next[4*k+t]; if (u !== k) { link[4*k+t] = head[u]; head[u] = 4*k+t; } } }
    for (let i = 0; i < m; i++) for (let e = head[todo[i]]; e >= 0; e = link[e]) { const k = e >> 2; if (dist[k] < 0) { dist[k] = dist[todo[i]] + 1; todo[m++] = k; } }
    E.stuck = n - m; E.size = n; return n;
  };
  E.next = next; E.left = dist; E.seen = seen; E.at = at;
  return E;
}
// The simulated person on the graph that E.clean has just built.
const F = require("../flush-drawers/rules.js"), noise = Float64Array.from({length: 1024}, (_, k) => -F.ln(-F.ln((k + .5) / 1024)));
function person(E, dice, limit = 3000, start = 0) {
  const {next, seen, left} = E, count = E.count ||= new Uint8Array(1 << 20), memory = [start]; count.fill(0, 0, E.size); count[start] = 1;
  const look = (s, last, depth) => { if (!left[s]) return -5; let best = seen[s] + (count[s] ? 3 : 0); if (depth) for (let t = 0; t < 4; t++) { const u = next[4*s+t]; if (u === s || t >> 1 === last) continue; const x = look(u, t >> 1, depth - 1) + .3; if (x < best) best = x; } return best; };
  let s = start, last = -1, k = 0;
  while (left[s] && k < limit) {
    const depth = 1 + dice(2); let any = false; for (let t = 0; t < 4; t++) if (next[4*s+t] !== s && t >> 1 !== last) any = true;
    let best = Infinity, pick = -1, side = 0;
    for (let t = 0; t < 4; t++) { const u = next[4*s+t]; if (u === s || any && t >> 1 === last) continue; const v = look(u, t >> 1, depth) + (count[u] ? 3 : 0) - noise[dice(1024)]; if (v < best) { best = v; pick = u; side = t >> 1; } }
    if (pick < 0) return limit;
    s = pick; last = side; k++; memory.push(s); count[s]++; if (memory.length > 10) count[memory.shift()]--;
  }
  return k;
}
function effort(E, runs = 200) { const die = F.random(9), a = []; for (let i = 0; i < runs; i++) { const k = person(E, die); a.push(k); if (k >= 3000) return null; } a.sort((x, y) => x - y); return [a[runs * .1 | 0], a[runs * .5 | 0], a[runs * .9 | 0], a[runs - 1]]; }
// Shakers: 0 any side, 1 back and forth, 2 and 3 round, 4 to 7 towards a corner; 8 to 15 the same with full strokes; 16 to 18 roll the box over its corners like a wheel, one way, the other way, either way.
const ring = [[2,3,1,0], [3,2,0,1]], corner = [[0,2],[1,2],[1,3],[0,3]];
const side = (m, t, die) => { if (m === 0) return die(4); const r = die(100); if (m === 1) return r < 80 ? t ^ 1 : (t < 2 ? 2 : 0) + (r & 1); if (m < 4) return r < 80 ? ring[m - 2][t] : die(4); const c = corner[m - 4]; return r < 80 ? c[r & 1] : c[r & 1] ^ 1; };
/** From one stop over the corner to the next: clean, with a few loose steps of both sides, or with both sides pulling until nothing moves. */
function roll(E, a, b, die) { const mix = die(3); if (mix === 1) for (let j = 1 + die(6); j; j--) E.tip(die(2) ? a : b, 1 + die(2)); else if (mix) for (let v = -1;;) { E.tip(a, 99); E.tip(b, 99); const u = E.get(); if (u === v) break; v = u; E.tip(die(2) ? a : b, 1 + die(5)); } E.tip(b, 99); }
function share(E, v, m, runs, strokes, die, most = runs) { let out = 0; const full = m > 7, k = m & 7; for (let n = 0; n < runs; n++) { E.set(v); let t = die(4); for (let i = 0; i < strokes; i++) { if (m > 15) { const u = ring[m < 18 ? (die(10) ? m - 16 : 17 - m) : die(2)][t]; roll(E, t, u, die); t = u; } else { t = side(k, t, die); E.tip(t, full ? 99 : 1 + die(5)); } if (E.out()) { if (++out > most) return 1; break; } } } return out / runs; }
// Reset in two steps: coin in the hand, k rounds of side tips bring the bars home; then the coin goes in and the left side goes down.
/** All the bars-only work for the layout that engine E holds: clean tips, all legal layings, clean and loose resets. */
function rack(E) {
  const {w, h, p, q, row, col, xn, yn, xf, yf, rx, ry} = E, M = new Int32Array(Math.max(w, h)), R = new Int32Array(h), wx = new Int32Array(12), wy = new Int32Array(12); let bits = new Uint8Array(1 << 20), stack = new Int32Array(1 << 16), nx = 0, ny = 0, size = 1;
  const B = {};
  B.load = () => { nx = E.nx; ny = E.ny; size = 1; for (let j = ny - 1; j >= 0; j--) { wy[j] = size; size *= ry[j]; } for (let i = nx - 1; i >= 0; i--) { wx[i] = size; size *= rx[i]; } };
  B.get = () => { let v = 0; for (let i = 0; i < nx; i++) v += p[i] * wx[i]; for (let j = 0; j < ny; j++) v += q[j] * wy[j]; return v; };
  B.set = v => { for (let j = ny - 1; j >= 0; j--) { const t = v / ry[j] | 0; q[j] = v - t * ry[j]; v = t; } for (let i = nx - 1; i >= 0; i--) { const t = v / rx[i] | 0; p[i] = v - t * rx[i]; v = t; } };
  B.tip = (t, reach) => {
    M.fill(0);
    if (t < 2) { for (let j = 0; j < ny; j++) for (let r = q[j], e = r + yn[j]; r < e; r++) M[r] |= 1 << col[j]; } else for (let i = 0; i < nx; i++) for (let x = p[i], e = x + xn[i]; x < e; x++) M[x] |= 1 << row[i];
    if (t === 0) for (let i = 0; i < nx; i++) { const y = row[i], a = p[i], m = M[y]; let u = 32 - clz(m & (1 << a) - 1); if (a - u > reach) u = a - reach; p[i] = u; M[y] = m | xf[i] << u; }
    else if (t === 1) for (let i = nx - 1; i >= 0; i--) { const y = row[i], a = p[i], n = xn[i], m = M[y], f = m >> a + n; let u = f ? 31 - clz(f & -f) : w - n - a; if (u > reach) u = reach; p[i] = a + u; M[y] = m | xf[i] << a + u; }
    else if (t === 2) for (let j = 0; j < ny; j++) { const x = col[j], a = q[j], m = M[x]; let u = 32 - clz(m & (1 << a) - 1); if (a - u > reach) u = a - reach; q[j] = u; M[x] = m | yf[j] << u; }
    else for (let j = ny - 1; j >= 0; j--) { const x = col[j], a = q[j], n = yn[j], m = M[x], f = m >> a + n; let u = f ? 31 - clz(f & -f) : h - n - a; if (u > reach) u = reach; q[j] = a + u; M[x] = m | yf[j] << a + u; }
  };
  /** Every legal laying at rest on the left side. */
  B.layings = () => { const out = [];
    const up = (j, v) => { if (j === ny) return across(0, v); for (let y = j && col[j] === col[j-1] ? q[j-1] + yn[j-1] : 0; y <= h - yn[j]; y++) { q[j] = y; for (let r = y; r < y + yn[j]; r++) R[r] |= 1 << col[j]; up(j + 1, v + y * wy[j]); for (let r = y; r < y + yn[j]; r++) R[r] ^= 1 << col[j]; } };
    const across = (i, v) => { if (i === nx) { out.push(v); return; } const y = row[i]; for (let x = i && row[i-1] === y ? p[i-1] + xn[i-1] : 0; x <= w - xn[i]; x++) { if (R[y] & xf[i] << x || x && !(R[y] >> x - 1 & 1)) continue; p[i] = x; R[y] |= xf[i] << x; across(i + 1, v + x * wx[i]); R[y] ^= xf[i] << x; } };
    R.fill(0); up(0, 0); return out; };
  /** Sizes of the set of positions after each clean tip. */
  B.clean = (order, k) => { let now = new Set(B.layings()); const sizes = [now.size]; for (let i = 1; i < 4 * k && now.size > 1; i++) { const next = new Set(); for (const v of now) { B.set(v); B.tip(order[i & 3], 99); next.add(B.get()); } now = next; sizes.push(now.size); } return {sizes, now}; };
  /** The same when between two stops both sides may pull in any mix of single-cell steps. */
  B.any = (order, k, cap = 4e6) => {
    const need = (size >> 3) + 1; if (bits.length < need) bits = new Uint8Array(need); let now = B.layings(); const sizes = [now.length];
    for (let i = 1; i < 4 * k; i++) { const a = order[i + 3 & 3], b = order[i & 3], rest = [], all = []; let top = 0;
      const add = v => { if (bits[v >> 3] >> (v & 7) & 1) return; bits[v >> 3] |= 1 << (v & 7); all.push(v); if (top === stack.length) { const s = new Int32Array(2 * top); s.set(stack); stack = s; } stack[top++] = v; };
      for (const v of now) add(v);
      while (top && all.length < cap) { const v = stack[--top]; B.set(v); R.fill(0); M.fill(0); for (let i = 0; i < nx; i++) { R[row[i]] |= xf[i] << p[i]; for (let x = p[i]; x < p[i] + xn[i]; x++) M[x] |= 1 << row[i]; } for (let j = 0; j < ny; j++) { M[col[j]] |= yf[j] << q[j]; for (let y = q[j]; y < q[j] + yn[j]; y++) R[y] |= 1 << col[j]; }
        let still = true; for (let s = 0; s < 2; s++) { const t = s ? b : a;
          if (t < 2) { for (let i = 0; i < nx; i++) { const u = t ? p[i] + xn[i] : p[i] - 1; if (u >= 0 && u < w && !(R[row[i]] >> u & 1)) { add(v + (t ? wx[i] : -wx[i])); if (s) still = false; } } }
          else for (let j = 0; j < ny; j++) { const u = t > 2 ? q[j] + yn[j] : q[j] - 1; if (u >= 0 && u < h && !(M[col[j]] >> u & 1)) { add(v + (t > 2 ? wy[j] : -wy[j])); if (s) still = false; } } }
        if (still) rest.push(v); }
      const full = top > 0; for (const v of all) bits[v >> 3] = 0; if (full) return {sizes, now: [0, 0], full}; now = rest; sizes.push(now.length); if (now.length === 1 && i > 3) break; }
    return {sizes, now};
  };
  return B;
}
/** All ways to put bars of the given lengths into lanes, order counts. */
function packs(lanes, room, lens) {
  const kinds = [...new Set(lens)].sort((a, b) => b - a), have = kinds.map(k => lens.filter(x => x === k).length), out = [], now = Array.from({length: lanes}, () => []);
  const go = (l, free) => { if (l === lanes) { if (have.every(x => !x)) out.push(now.map(x => x.slice())); return; } go(l + 1, room); kinds.forEach((k, i) => { if (have[i] && k <= free) { have[i]--; now[l].push(k); go(l, free - k); now[l].pop(); have[i]++; } }); };
  go(0, room); return out;
}
/** Aligned layings with the uprights at rest on side t (2 back, 3 front) and the across bars anywhere; with the coin too if asked. */
function rests(E, t, coin) {
  const {w, h, N, p, q, row, col, xn, yn, yf, rx, ry} = E, M = new Int32Array(w), out = [], nx = E.nx, ny = E.ny, back = t === 2, wy = []; let s = 1; for (let j = ny - 1; j >= 0; j--) { wy[j] = s; s *= ry[j]; }
  const across = (i, v) => { if (i === nx) return put(v); const y = row[i]; for (let x = i && row[i-1] === y ? p[i-1] + xn[i-1] : 0; x <= w - xn[i]; x++) { p[i] = x; for (let c = x; c < x + xn[i]; c++) M[c] |= 1 << y; across(i + 1, v * rx[i] + x); for (let c = x; c < x + xn[i]; c++) M[c] ^= 1 << y; } };
  const put = v => { if (!coin) return up(0, v * s, -1, 0); let k = 1; for (let i = 0; i < nx; i++) k *= rx[i]; for (let c = 0; c < N; c++) { const x = c % w, y = c / w | 0; if (M[x] >> y & 1) continue; M[x] |= 1 << y; up(0, (c * k + v) * s, x, y); M[x] ^= 1 << y; } };
  const up = (i, v, cx, cy) => { if (i === ny) { if (cx >= 0 && (back ? cy && !(M[cx] >> cy - 1 & 1) : cy < h - 1 && !(M[cx] >> cy + 1 & 1))) return; out.push(v); return; }
    const j = back ? i : ny - 1 - i, x = col[j], n = yn[j]; let lo = 0, hi = h - n; if (back) { if (j && col[j-1] === x) lo = q[j-1] + yn[j-1]; } else if (j < ny - 1 && col[j+1] === x) hi = q[j+1] - n;
    for (let y = lo; y <= hi; y++) { if (M[x] & yf[j] << y || (back ? y && !(M[x] >> y - 1 & 1) : y < h - n && !(M[x] >> y + n & 1))) continue; q[j] = y; M[x] |= yf[j] << y; up(i + 1, v + y * wy[j], cx, cy); M[x] ^= yf[j] << y; } };
  M.fill(0); across(0, 0); return out;
}
module.exports = {L, engine, person, effort, share, rack, packs, rests, order};
