// STILL MISSING: effort, closing and quality inside the search, bonus locks, stored kits.
// Drawers kits: one print with four graded locks, from a seed.
//
//   make(seed, options) -> kit     design(kit, level) -> one lock     solve(design) -> {path, depth, states}
//
// Three upper drawers carry three 4 by 4 windows each, three equal lower drawers
// carry the pegs. A lock is a choice of which upper drawers are turned over and
// where the gem sits. Everything is repeatable: no clock, no Math.random.
(() => {
  "use strict";
  const R = typeof require === "function" ? require("./rules.js") : globalThis.CrossedRules;

  // ---- Windows ------------------------------------------------------------
  // A window is a 16 bit number. Bit u*4+v is set where the peg may stand with
  // the upper drawer at stop u and the lower drawer at stop v.

  const near = R.neighbours(4), cells = w => Array.from({length: 16}, (_, k) => w >> k & 1);
  const bits = x => { let c = 0; for (; x; x &= x - 1) c++; return c; };

  /** Corners in the outline of a window's opening. The rim counts as wall. Long straight walls have few. */
  function turns(w) {
    const open = (u, v) => u < 0 || v < 0 || u > 3 || v > 3 ? 0 : w >> u * 4 + v & 1;
    let t = 0;
    for (let u = 0; u < 5; u++) for (let v = 0; v < 5; v++) {
      const a = open(u - 1, v - 1), b = open(u - 1, v), c = open(u, v - 1), d = open(u, v), s = a + b + c + d;
      if (s === 1 || s === 3) t++; else if (s === 2 && a === d) t += 2;
    }
    return t;
  }

  /** Walls one cell in size that stand alone on the rim. They read as noise. */
  const bumps = w => near.filter((list, k) => !(w >> k & 1) && list.every(n => w >> n & 1)).length;

  /** Every window worth printing, with its price for looking busy. Shut is open in both poses, every wall
   *  reaches the rim through shared edges, nothing touches only at a corner and no opening is cut off. */
  const price = new Float32Array(65536).fill(1e6), windows = [];
  for (let w = 9; w < 65536; w += 2) if (w & 8) {
    let seen = 9;
    const todo = [0, 3], r = cells(w);
    while (todo.length) for (const n of near[todo.pop()]) if (r[n] && !(seen >> n & 1)) { seen |= 1 << n; todo.push(n); }
    if (seen !== w || R.corners(r, 4) || !R.anchored(r, 4)) continue;
    windows.push(w);
    price[w] = .25 * Math.max(0, turns(w) - 10) + .5 * bumps(w);
  }

  // ---- Positions ----------------------------------------------------------
  // A position is a 12 bit number: lower stops, then upper stops, two bits each.

  const mirror = Uint8Array.from({length: 16}, (_, x) => (x & 1) << 3 | (x & 2) << 1 | (x & 4) >> 1 | x >> 3);
  /** columns[w*4+v]: upper stops the window allows when the lower drawer stands at v. */
  const columns = new Uint8Array(65536 * 4);
  for (const w of windows) for (let k = 0; k < 16; k++) columns[w * 4 + k % 4] |= (w >> k & 1) << (k >> 2);
  /** From stop p inside the allowed stops a: how many pushes, and how far each goes. Index (a<<2|p)*4. */
  const count = new Uint8Array(64), far = new Int8Array(256);
  for (let a = 0; a < 16; a++) for (let p = 0; p < 4; p++) if (a >> p & 1) {
    const k = a << 2 | p;
    for (let q = p - 1; q >= 0 && a >> q & 1; q--) far[k * 4 + count[k]++] = q - p;
    for (let q = p + 1; q < 4 && a >> q & 1; q++) far[k * 4 + count[k]++] = q - p;
  }

  const upper = [0, 1, 2].map(() => new Uint8Array(64)), lower = [0, 1, 2].map(() => new Uint8Array(64));
  const distance = new Int16Array(4096), order = new Int16Array(4096), open = new Int16Array(3);
  /** Pushes out of position number s, as entries off[s] to off[s+1]: where to, and by which drawer. */
  const number = new Int16Array(4096), off = new Int32Array(4097), to = new Int16Array(73728), by = new Uint8Array(73728);
  const [mark1, mark2] = [1, 2].map(seed => { const dice = R.random(seed); return Int32Array.from({length: 4096}, () => dice(2 ** 32)); });
  let print1 = 0, print2 = 0;

  /** What each upper drawer may do for every setting of the lower ones, as printed. */
  function load(K) {
    for (let i = 0; i < 3; i++) {
      const a = K[i * 3] * 4, b = K[i * 3 + 1] * 4, c = K[i * 3 + 2] * 4, out = upper[i];
      for (let p = 0, x = 0; p < 4; p++) for (let q = 0; q < 4; q++) {
        const both = columns[a + p] & columns[b + q];
        for (let r = 0; r < 4; r++) out[x++] = both & columns[c + r];
      }
    }
  }

  /** Walk every position reachable from shut with flips f, bit i for upper drawer i. Returns how many.
   *  open[g] becomes the fewest pulls that open lower drawer g, or -1. With keep, the pushes are stored too. */
  function walk(K, f, keep) {
    for (let j = 0; j < 3; j++) {
      const a = K[j], b = K[3 + j], c = K[6 + j], out = lower[j];
      for (let p = 0, y = 0; p < 16; p += 4) {
        const one = f & 1 ? mirror[a >> p & 15] : a >> p & 15;
        for (let q = 0; q < 16; q += 4) {
          const two = one & (f & 2 ? mirror[b >> q & 15] : b >> q & 15);
          for (let r = 0; r < 16; r += 4) out[y++] = two & (f & 4 ? mirror[c >> r & 15] : c >> r & 15);
        }
      }
    }
    const [U0, U1, U2] = upper, [L0, L1, L2] = lower, t0 = f & 1 ? 63 : 0, t1 = f & 2 ? 63 : 0, t2 = f & 4 ? 63 : 0;
    distance.fill(-1); open.fill(-1); distance[0] = order[0] = number[0] = print1 = print2 = 0;
    let n = 1, e = 0;
    for (let h = 0; h < n; h++) {
      const s = order[h], d = distance[s] + 1, x = s >> 6, y = s & 63;
      if (keep) off[h] = e;
      if (open[0] < 0 && x >> 4 === 3) open[0] = d - 1;
      if (open[1] < 0 && (x >> 2 & 3) === 3) open[1] = d - 1;
      if (open[2] < 0 && (x & 3) === 3) open[2] = d - 1;
      for (let i = 0; i < 6; i++) {
        let k, w;
        if (i === 0) { k = U0[x ^ t0] << 2 | y >> 4; w = 16; }
        else if (i === 1) { k = U1[x ^ t1] << 2 | y >> 2 & 3; w = 4; }
        else if (i === 2) { k = U2[x ^ t2] << 2 | y & 3; w = 1; }
        else if (i === 3) { k = L0[y] << 2 | x >> 4; w = 1024; }
        else if (i === 4) { k = L1[y] << 2 | x >> 2 & 3; w = 256; }
        else { k = L2[y] << 2 | x & 3; w = 64; }
        for (let q = k << 2, z = q + count[k]; q < z; q++) {
          const t = s + far[q] * w;
          if (distance[t] < 0) { distance[t] = d; number[t] = n; order[n++] = t; print1 = print1 + mark1[t] | 0; print2 = print2 + mark2[t] | 0; }
          if (keep) { to[e] = t; by[e++] = i; }
        }
      }
    }
    if (keep) { off[n] = e; for (let q = 0; q < e; q++) to[q] = number[to[q]]; }
    return n;
  }

  // ---- Search -------------------------------------------------------------

  const want = [{depth: [10, 12], states: [40, 80]}, {depth: [17, 19], states: [70, 120]},
    {depth: [26, 28], states: [105, 190]}, {depth: [30, 36], states: [130, 260]}];
  const log2 = Float64Array.from({length: 4097}, (_, k) => k ? R.ln(k) / R.ln(2) : -1), cold = Float64Array.from({length: 1024}, (_, k) => R.ln((k + .5) / 1024));
  const score = new Float64Array(4), flips = new Int8Array(4), gems = new Int8Array(4);

  /** The best lock for each level among all 24, by depth, size and first pulls. */
  function levels(K) {
    load(K); score.fill(-100);
    for (let f = 0; f < 8; f++) {
      const n = walk(K, f);
      let free = 0;
      for (let i = 0; i < 3; i++) free += (upper[i][f >> i & 1 ? 63 : 0] >> 1 & 1) + (lower[i][0] >> 1 & 1);
      for (let g = 0; g < 3; g++) if (open[g] > 0) {
        const d = open[g], base = (free < 2 ? -5 : 0) + ((lower[g][0] & 6) === 2 ? 0 : -5);
        for (let t = 0; t < 4; t++) {
          const {depth: [a, b], states: [lo, hi]} = want[t];
          const s = base - (d < a ? a - d : d > b ? d - b : 0) - 8 * (n < lo ? log2[lo] - log2[n] : n > hi ? log2[n] - log2[hi] : 0);
          if (s > score[t]) { score[t] = s; flips[t] = f; gems[t] = g; }
        }
      }
    }
    return score[0] + score[1] + score[2] + score[3];
  }

  const close = new Map();
  const similar = w => { if (!close.has(w)) close.set(w, windows.filter(x => x !== w && bits(x ^ w) < 3)); return close.get(w); };

  function search(seed, trials, hot, cool) {
    const dice = R.random(seed), K = Int32Array.from({length: 9}, () => windows[dice(windows.length)]);
    const looks = () => { let p = 0; for (const w of K) p -= price[w]; return p; };
    let now = levels(K) + looks(), best = now, keep = K.slice(), heat = hot;
    const fall = 1 + R.ln(cool / hot) / trials;
    for (let it = 0; it < trials; it++, heat *= fall) {
      const k = dice(9), old = K.slice();
      K[k] = dice(20) ? similar(K[k])[dice(similar(K[k]).length)] : windows[dice(windows.length)];
      if (!dice(4)) { const k = dice(9), list = similar(K[k]); K[k] = list[dice(list.length)]; }
      const need = now + heat * cold[dice(1024)];
      let s = looks();
      if (s >= need) s += levels(K); else s = -Infinity;
      if (s >= need) { now = s; if (s > best) { best = s; keep = K.slice(); } } else K.set(old);
    }
    return {K: keep, score: best};
  }

  // ---- Kits ---------------------------------------------------------------

  /** Openings of each window, as printed, that the given flips can reach. */
  function used(K, list) {
    const out = new Int32Array(9);
    load(K);
    for (const f of new Set(list)) for (let h = walk(K, f) - 1; h >= 0; h--) for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) {
      const v = order[h] >> 10 - 2 * j & 3;
      out[i * 3 + j] |= 1 << (order[h] >> 4 - 2 * i & 3) * 4 + (f >> i & 1 ? 3 - v : v);
    }
    return out;
  }

  function make(seed, {trials = 200000} = {}) {
    const {K} = search(seed, trials, 3, .2);
    levels(K);
    const chosen = [...flips].map((f, t) => [f, gems[t]]);
    used(K, flips).forEach((w, k) => { if (price[w] < 1e6) K[k] = w; });
    const kit = {kind: "drawers", nx: 3, ny: 3, m: 4, home: [0, 0, 0, 0, 0, 0], seed, gem: 0,
      bars: [0, 1, 2].map(i => ({rules: [0, 1, 2].map(j => cells(K[i * 3 + j]))})), levels: []};
    for (const [f, gem] of chosen) {
      const level = {pose: [f & 1, f >> 1 & 1, f >> 2], start: [0, 0, 0, 0, 0, 0], gem}, d = R.design(kit, level), answer = R.solve(d);
      kit.levels.push({...level, depth: answer.depth, states: answer.states, effort: R.effort(d)[1]});
    }
    kit.gem = kit.levels[0].gem;
    return kit;
  }

  const api = {make, design: R.design, solve: R.solve};
  globalThis.CrossedKitDrawers = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
