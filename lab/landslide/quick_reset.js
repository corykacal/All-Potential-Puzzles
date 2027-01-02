// Landslide: does a box have a reset, and can a start be lost? Exact answers from the lanes, without listing every laying.
// Still missing: the run over all layouts and the note with the proofs.
"use strict";
// Sides: 0 left, 1 right, 2 back, 3 front. Corners: 0 left back, 1 right back, 2 left front, 3 right front.
const SIDES = "LRBF", CORNER = [[0,2], [1,2], [0,3], [1,3]], clz = Math.clz32;
function quick(w, h, slot, bits = 16) {
  const I = (n = 16) => new Int32Array(n), row = I(), xn = I(), p = I(), rx = I(), wx = I(), x0 = I(h + 1), col = I(), yn = I(), q = I(), ry = I(), wy = I(), y0 = I(w + 1), M = I(Math.max(w, h)), N = w * h;
  let nx = 0, ny = 0, size = 1, cx = -1, cy = 0;                                       // cx = -1 no coin in play, cx = w coin outside
  const Q = {w, h, slot};
  /** x: for every row the lengths from left to right. y: for every column the lengths from back to front. */
  Q.load = (x, y) => { nx = ny = 0; for (let r = 0; r < h; r++) { x0[r] = nx; for (const n of x[r]) { row[nx] = r; xn[nx] = n; rx[nx++] = w - n + 1; } } for (let c = 0; c < w; c++) { y0[c] = ny; for (const n of y[c]) { col[ny] = c; yn[ny] = n; ry[ny++] = h - n + 1; } }
    x0[h] = nx; y0[w] = ny; size = 1; for (let j = ny - 1; j >= 0; j--) { wy[j] = size; size *= ry[j]; } for (let i = nx - 1; i >= 0; i--) { wx[i] = size; size *= rx[i]; } return Q; };
  // A laying is one number: places of the bars, and the cell of the coin in front when it is in play.
  const get = () => { let v = cx < 0 ? 0 : (cx === w ? N : cy * w + cx) * size; for (let i = 0; i < nx; i++) v += p[i] * wx[i]; for (let j = 0; j < ny; j++) v += q[j] * wy[j]; return v; };
  const set = (v, coin) => { if (coin) { const c = Math.floor(v / size); v -= c * size; if (c === N) { cx = w; cy = slot; } else { cx = c % w; cy = c / w | 0; } } else cx = -1; for (let i = 0; i < nx; i++) { const a = v / wx[i] | 0; p[i] = a; v -= a * wx[i]; } for (let j = 0; j < ny; j++) { const a = v / wy[j] | 0; q[j] = a; v -= a * wy[j]; } };
  const down = (m, a) => 32 - clz(m & (1 << a) - 1), up = (m, b, end) => { const f = m >> b; return f ? b + 31 - clz(f & -f) : end; };
  /** Everything slides to side t as far as it goes. Bars and coin move in the order of their lane, so nothing jumps. */
  const tip = t => {
    M.fill(0); let k = 0; const coin = cx >= 0 && cx < w;
    if (t < 2) { for (let j = 0; j < ny; j++) for (let r = q[j], e = r + yn[j]; r < e; r++) M[r] |= 1 << col[j]; if (coin) while (k < nx && (row[k] < cy || row[k] === cy && p[k] < cx)) k++; else k = nx; }
    else { for (let i = 0; i < nx; i++) for (let c = p[i], e = c + xn[i]; c < e; c++) M[c] |= 1 << row[i]; if (coin) while (k < ny && (col[k] < cx || col[k] === cx && q[k] < cy)) k++; else k = ny; }
    const L = i => { const r = row[i]; M[r] |= (1 << xn[i]) - 1 << (p[i] = down(M[r], p[i])); }, R = i => { const r = row[i]; M[r] |= (1 << xn[i]) - 1 << (p[i] = up(M[r], p[i] + xn[i], w) - xn[i]); };
    const B = j => { const c = col[j]; M[c] |= (1 << yn[j]) - 1 << (q[j] = down(M[c], q[j])); }, F = j => { const c = col[j]; M[c] |= (1 << yn[j]) - 1 << (q[j] = up(M[c], q[j] + yn[j], h) - yn[j]); };
    if (t === 0) { for (let i = 0; i < k; i++) L(i); if (coin) M[cy] |= 1 << (cx = down(M[cy], cx)); for (let i = k; i < nx; i++) L(i); }
    else if (t === 1) { for (let i = nx - 1; i >= k; i--) R(i); if (coin) { const e = up(M[cy], cx + 1, w); if (e === w && cy === slot) cx = w; else M[cy] |= 1 << (cx = e - 1); } for (let i = k - 1; i >= 0; i--) R(i); }
    else if (t === 2) { for (let j = 0; j < k; j++) B(j); if (coin) M[cx] |= 1 << (cy = down(M[cx], cy)); for (let j = k; j < ny; j++) B(j); }
    else { for (let j = ny - 1; j >= k; j--) F(j); if (coin) M[cx] |= 1 << (cy = up(M[cx], cy + 1, h) - 1); for (let j = k - 1; j >= 0; j--) F(j); }
  };
  // Layings at rest in a corner. Line by line from the corner: an upright may begin only behind a covered cell or the wall, an across bar and the coin likewise.
  const first = I(), left = I(), need = I(), till = I(), was = I(); let found = [], most = 0, sx = 0, sy = 0, purse = 0, px = 0, py = 0;
  const line = (u, above) => {
    if (u === h) { if (!purse) { let v = cx < 0 ? 0 : ((sy ? h - 1 - py : py) * w + (sx ? w - 1 - px : px)) * size; for (let i = 0; i < nx; i++) v += (sx ? w - xn[i] - p[i] : p[i]) * wx[i]; for (let j = 0; j < ny; j++) v += (sy ? h - yn[j] - q[j] : q[j]) * wy[j]; found.push(v); } return; }
    let busy = 0, may = 0, must = 0; const room = h - u;
    for (let k = 0; k < w; k++) { const t = till[k] - u; if (t > 0) { busy |= 1 << k; if (need[k] > room - t) return; } else if (left[k]) { if (need[k] > room) return; if (need[k] === room) must |= 1 << k; if (above >> k & 1) may |= 1 << k; } }
    if (must & ~may) return;
    const r = sy ? h - 1 - u : u, a = x0[r], b = x0[r + 1];
    for (let s = may & ~must, all = s;; s = s - 1 & all) { const go = s | must;
      for (let g = go; g; g &= g - 1) { const k = 31 - clz(g & -g), j = first[k], n = yn[j]; q[j] = u; was[j] = till[k]; till[k] = u + n; need[k] -= n; left[k]--; first[k] += sy ? -1 : 1; }
      across(sx ? b - 1 : a, b - a, 0, busy | go, u, above);
      for (let g = go; g; g &= g - 1) { const k = 31 - clz(g & -g); first[k] -= sy ? -1 : 1; left[k]++; const j = first[k]; need[k] += yn[j]; till[k] = was[j]; }
      if (!s || found.length >= most) return; }
  };
  const across = (i, rest, x, m, u, above) => {
    if (!rest) line(u + 1, m); else { const n = xn[i], f = (1 << n) - 1; for (let a = x; a + n <= w; a++) if (!(m & f << a) && (!a || m >> a - 1 & 1)) { p[i] = a; across(sx ? i - 1 : i + 1, rest - 1, a + n, m | f << a, u, above); if (found.length >= most) return; } }
    if (purse) for (let a = x; a < w; a++) if (!(m >> a & 1) && above >> a & 1 && (a ? m >> a - 1 & 1 : !sx || (sy ? h - 1 - u : u) !== slot)) { purse = 0; px = a; py = u; across(i, rest, a + 1, m | 1 << a, u, above); purse = 1; if (found.length >= most) return; }
  };
  /** Layings that neither side of corner c changes, at most `limit` of them. With the coin in the box if asked: at the slot it does not rest on the right side, it leaves. */
  Q.rest = (c, limit = Infinity, coin = false) => { sx = c & 1; sy = c >> 1; found = []; most = limit; purse = coin ? 1 : 0; cx = coin ? 0 : -1;
    for (let k = 0; k < w; k++) { const c = sx ? w - 1 - k : k, a = y0[c], b = y0[c + 1]; first[k] = sy ? b - 1 : a; left[k] = b - a; till[k] = 0; let s = 0; for (let j = a; j < b; j++) s += yn[j]; need[k] = s; }
    line(0, (1 << w) - 1); return found; };
  /** Rounds of a corner's two sides that settle every laying: one more than the smaller number of rows or columns with bars. */
  Q.rounds = () => { let r = 0, c = 0; for (let i = 0; i < h; i++) if (x0[i + 1] > x0[i]) r++; for (let i = 0; i < w; i++) if (y0[i + 1] > y0[i]) c++; return Math.min(r, c) + 1; };
  const rhythm = c => { const [a, b] = CORNER[c]; return (SIDES[a] + SIDES[b]).repeat(Q.rounds()); };
  // Positions met so far, in the order in which they were met.
  const H = 1 << bits, key = new Float64Array(H), val = I(H), used = I(H), at = new Float64Array(H), low = I(H), step = new Int8Array(H), leak = new Int8Array(H), stack = I(H), path = I(H); let stamp = 0, count = 0;
  const find = v => { let k = Math.imul(v, 0x9E3779B1) >>> 32 - bits; while (used[k] === stamp) { if (key[k] === v) return val[k]; k = k + 1 & H - 1; } used[k] = stamp; key[k] = v; at[count] = v; val[k] = count; return count++; };
  /** Groups of positions that no tip leaves, the coin outside not counted. Depth first, so the first complete group is such a group: a bad box shows early. null when there are too many positions. */
  Q.sinks = (starts, limit = Infinity, coin = false) => { stamp++; count = 0; const out = []; let top = 0, deep = 0;
    const open = v => { const old = count, k = find(v); if (k === old) { low[k] = k; step[k] = leak[k] = 0; stack[top++] = path[deep++] = k; } return k; };
    for (const s of starts) { if (coin && s >= N * size) continue; open(s);
      while (deep) { const k = path[deep - 1], t = step[k]++; if (count > H >> 1) return null;
        if (t < 4) { set(at[k], coin); tip(t); if (cx === w) { leak[k] = 1; continue; } const old = count, u = open(get()); if (u === old) continue; if (low[u] < 0) leak[k] = 1; else if (u < low[k]) low[k] = u; continue; }
        const up = --deep ? path[deep - 1] : -1;
        if (low[k] < k) { if (low[k] < low[up]) low[up] = low[k]; leak[up] |= leak[k]; continue; }
        const from = stack.lastIndexOf(k, top - 1); if (!leak[k]) out.push(Array.from(stack.subarray(from, top), i => at[i])); for (let i = from; i < top; i++) low[stack[i]] = -1; top = from; if (up >= 0) leak[up] = 1; if (out.length >= limit) return out; } }
    return out; };
  Object.defineProperty(Q, "met", {get: () => count}); Object.defineProperty(Q, "size", {get: () => size});
  const run = (v, word, coin) => { set(v, coin); for (const ch of word) { if (cx === w) break; tip(SIDES.indexOf(ch)); } return get(); };
  Q.run = run;
  /** The coin lies in front of the slot of the laying v. Tip left, which brings it in when the last cell of its row is free, then along the word. The number of the position, or one past all others when the coin is out. */
  Q.enter = (v, word) => { set(v); tip(0); cy = slot; cx = down(M[slot], w); for (const ch of word) { if (cx === w) break; tip(SIDES.indexOf(ch)); } return get(); };
  /** {word} that brings the bars from every laying to one, or {why} there is none. */
  Q.reset = () => {
    const rests = []; for (let c = 0; c < 4; c++) { const a = rests[c] = Q.rest(c); if (!a.length) return {why: "no laying"}; if (a.length === 1) return {word: rhythm(c), corner: c}; }
    const c = rests.reduce((b, a, i) => a.length < rests[b].length ? i : b, 0), ends = Q.sinks(rests[c], 2); if (!ends) return {why: "too big"}; if (ends.length > 1) return {why: "two groups", proof: ends};
    // One group is left. Every laying can be brought to the corner, so one laying of the group at rest there has to merge with each other one.
    const calm = rhythm(c), group = ends[0], num = new Map(group.map((v, i) => [v, i])), n = group.length, next = group.map(v => [0,1,2,3].map(t => { set(v); tip(t); return num.get(get()); })), core = rests[c].filter(v => num.has(v)), home = core[0], merge = new Map();
    for (const t of core) if (t !== home) { const a = num.get(home), b = num.get(t), from = new Map([[a * n + b, null]]), todo = [a * n + b]; let word = null; for (const k of todo) { const x = k / n | 0, y = k % n; if (x === y) { word = ""; for (let u = k, f; f = from.get(u); u = f[0]) word = SIDES[f[1]] + word; break; } for (let s = 0; s < 4; s++) { const u = next[x][s] * n + next[y][s]; if (!from.has(u)) { from.set(u, [k, s]); todo.push(u); } } } if (word === null) return {why: "a pair", proof: [home, t]}; merge.set(t, word); }
    // Put the word together: first everything into the group, then one laying after the other onto home.
    const lead = v => { const from = new Map([[v, null]]), todo = [v]; for (const k of todo) { if (k === home) { let s = ""; for (let u = k, f; f = from.get(u); u = f[0]) s = SIDES[f[1]] + s; return s; } for (let t = 0; t < 4; t++) { set(k); tip(t); const u = get(); if (!from.has(u)) { from.set(u, [k, t]); todo.push(u); } } } };
    let word = calm, now = new Set(rests[c]); const go = s => { word += s; const a = new Set(); for (const v of now) a.add(run(v, s)); now = a; };
    while (now.size > 1) { const t = [...now].find(v => v !== home); go((now.has(home) && merge.has(t) ? merge.get(t) : lead(t)) + calm); } return {word, group: n}; };
  return Q;
}
module.exports = {quick, SIDES, CORNER};
// Use: node quick_reset.js 4322/4322 7 from to [fewest tilts of the farthest position, 6]
// One part of the list of search.js, for the reset that holds one corner down. Prints how many fillings pass each gate and the numbers of those that pass all, with their corners.
if (require.main === module) {
  const {engine, packs} = require("./engine.js"), [spec, side, from, to, FAR = 6] = process.argv.slice(2), W = +side, Q = quick(W, W, W - 1, 18), E = engine(W, W, W - 1, 18), [X, Y] = spec.split("/").map(l => packs(W, W, [...l].map(Number))), total = X.length * Y.length, end = Math.min(+to, total), c = {seen: 0, laid: 0, corner: 0, inside: 0, flow: 0, far: 0, free: 0}, list = [];
  let step = 1000003; while (total % step === 0) step += 2;
  const load = (x, y) => { let i = 0, j = 0; x.forEach((l, r) => l.forEach(n => { E.row[i] = r; E.xn[i] = n; E.xf[i] = (1 << n) - 1; E.rx[i++] = W - n + 1; })); y.forEach((l, k) => l.forEach(n => { E.col[j] = k; E.yn[j] = n; E.yf[j] = (1 << n) - 1; E.ry[j++] = W - n + 1; })); E.nx = i; E.ny = j; E.total = Q.size * (W * W + 1); };
  for (let k = +from; k < end; k++) {
    const id = k * step % total, x = X[id / Y.length | 0], y = Y[id % Y.length]; c.seen++; Q.load(x, y);
    const homes = []; let laid = true; for (let i = 0; i < 4 && laid; i++) { const r = Q.rest(i, 2); laid = r.length > 0; if (r.length === 1) homes.push([i, r[0]]); } if (!laid) continue; c.laid++; if (!homes.length) continue; c.corner++;
    // The coin goes into the slot, then left and back. A start is lost when a group of positions without a way out can be reached.
    const cup = W * W * Q.size, starts = homes.map(([i, v]) => [i, Q.enter(v, "B")]).filter(([, v]) => v < cup); if (!starts.length) continue; c.inside++;
    const kept = starts.filter(([, v]) => { const a = Q.sinks([v], 1, true); return a && !a.length; }); if (!kept.length) continue; c.flow++;
    load(x, y); const deep = kept.filter(([, v]) => { const n = E.clean([v], 65000, 0); let far = 0; for (let i = 0; i < n; i++) if (E.left[i] > far) far = E.left[i]; return far >= +FAR; }); if (!deep.length) continue; c.far++;
    // No dead end from any handling: no group without a way out holds a position that single steps lead to from the slot. Steps lead on inside a group, so one member is enough.
    const traps = Q.sinks(Q.rest(0, Infinity, true), Infinity, true); if (!traps || traps.some(g => E.linked(g[0], new Set()))) continue; c.free++; list.push(id + ":" + deep.map(([i]) => i).join(""));
  }
  console.log(JSON.stringify({spec, side: W, total, from: +from, to: end, c, list: list.join(" ")}));
}
