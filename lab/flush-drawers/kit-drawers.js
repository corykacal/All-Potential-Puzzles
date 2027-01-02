// STILL MISSING: on many seeds a level misses its depth or effort, no bonus locks, no test file.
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

  // ---- How it plays -------------------------------------------------------
  // The measures of rules.js, number for number, on the flat lists that walk leaves behind.

  const left = new Int16Array(4096), line = new Int16Array(4096), on = new Uint8Array(4096), away = new Int16Array(4096), part = new Int16Array(4096), reach = new Int16Array(4096);
  const trail = new Int16Array(4096), mover = new Int8Array(4096);

  /** Fewest pulls from each of n positions to lower drawer g wide open. */
  function aim(n, g) {
    let t = 0;
    left.fill(-1, 0, n);
    for (let s = 0; s < n; s++) if ((order[s] >> 10 - 2 * g & 3) === 3) { left[s] = 0; line[t++] = s; }
    for (let h = 0; h < t; h++) for (let s = line[h], q = off[s]; q < off[s + 1]; q++) if (left[to[q]] < 0) { left[to[q]] = left[s] + 1; line[t++] = to[q]; }
  }

  /** quality of rules.js, after aim. */
  function quality(n, g, tries = 4, deep = 3) {
    const dice = R.random(5), shift = 10 - 2 * g;
    let live = 0, dull = 0, counter = 0, steps = 0;
    for (let k = 0; k < tries; k++) {
      on.fill(0, 0, n); away.fill(-1, 0, n); part.fill(-1, 0, n);
      let len = 1, t = 0, parts = 0, run = 0, longest = 0;
      on[0] = 1; trail[0] = 0; mover[0] = -1;
      for (let s = 0; left[s] > 0;) {
        let good = 0, q = off[s];
        for (; q < off[s + 1]; q++) if (left[to[q]] === left[s] - 1) good++;
        good = dice(good);
        for (q = off[s]; ; q++) if (left[to[q]] === left[s] - 1 && good-- === 0) break;
        if ((order[to[q]] >> shift & 3) < (order[s] >> shift & 3)) counter++;
        s = to[q]; on[s] = 1; trail[len] = s; mover[len++] = by[q];
      }
      for (; t < len; t++) { away[trail[t]] = 0; line[t] = trail[t]; }
      for (let h = 0; h < t; h++) for (let s = line[h], q = off[s]; q < off[s + 1]; q++) if (away[to[q]] < 0) { away[to[q]] = away[s] + 1; line[t++] = to[q]; }
      for (let i = 0; i < n; i++) if (!on[i] && part[i] < 0) {
        const c = parts++;
        let z = 1;
        reach[c] = 0; part[i] = c; line[0] = i;
        for (let h = 0; h < z; h++) {
          const s = line[h];
          if (away[s] > reach[c]) reach[c] = away[s];
          for (let q = off[s]; q < off[s + 1]; q++) if (!on[to[q]] && part[to[q]] < 0) { part[to[q]] = c; line[z++] = to[q]; }
        }
      }
      for (let i = 1; i < len - 1; i++) {
        const s = trail[i];
        let q = off[s];
        for (; q < off[s + 1]; q++) { const u = to[q]; if (by[q] !== mover[i] && !on[u] && left[u] >= left[s] && reach[part[u]] >= deep) break; }
        steps++;
        if (q < off[s + 1]) { live++; run = 0; } else if (++run > longest) longest = run;
      }
      dull += longest;
    }
    return {live: steps ? live / steps : 0, dull: dull / tries, counter: counter / tries};
  }

  const log2 = Float64Array.from({length: 4097}, (_, k) => k ? R.ln(k) / R.ln(2) : -1);
  const noise = Float64Array.from({length: 1024}, (_, k) => -R.ln(-R.ln((k + .5) / 1024)));
  const plain = new Float64Array(4096), worth = new Float64Array(4096), visits = new Uint8Array(4096), memory = new Int16Array(3001);

  let seed = 0;
  /** play of rules.js from position number s, with its dice written out. plain holds the visible distance, or -5 at the goal. */
  function play(s, limit) {
    let last = -1, pushes = 0;
    memory[0] = s; visits[s] = 1; worth[s] = plain[s] + (plain[s] > -5 ? 3 : 0);
    while (plain[s] > -5 && pushes < limit) {
      seed = seed + 0x6D2B79F5 | 0;
      let x = Math.imul(seed ^ seed >>> 15, 1 | seed), best = Infinity, pick = -1, other = false;
      x = x + Math.imul(x ^ x >>> 7, 61 | x) ^ x;
      const deep = (x ^ x >>> 14) < 0, end = off[s + 1];
      for (let q = off[s]; q < end; q++) if (by[q] !== last) { other = true; break; }
      for (let q = off[s]; q < end; q++) {
        const a = to[q], i = by[q];
        if (other && i === last) continue;
        let value = worth[a];
        if (plain[a] > -5) for (let r = off[a], z = off[a + 1]; r < z; r++) {
          const j = by[r];
          if (j === i) continue;
          const b = to[r];
          let w = worth[b];
          if (deep && plain[b] > -5) for (let p = off[b], y = off[b + 1]; p < y; p++) if (by[p] !== j) { const v = worth[to[p]] + .3; if (v < w) w = v; }
          w += .3;
          if (w < value) value = w;
        }
        seed = seed + 0x6D2B79F5 | 0;
        x = Math.imul(seed ^ seed >>> 15, 1 | seed);
        x = x + Math.imul(x ^ x >>> 7, 61 | x) ^ x;
        value += (visits[a] ? 3 : 0) - noise[(x ^ x >>> 14) >>> 22];
        if (value < best) { best = value; pick = q; }
      }
      if (pick < 0) { pushes = limit; break; }
      s = to[pick]; last = by[pick]; memory[++pushes] = s;
      if (visits[s]++ === 0 && plain[s] > -5) worth[s] = plain[s] + 3;
      if (pushes > 9) { const old = memory[pushes - 10]; if (--visits[old] === 0) worth[old] = plain[old]; }
    }
    for (let k = Math.max(0, pushes - 10); k <= pushes && k < 3001; k++) { visits[memory[k]] = 0; worth[memory[k]] = plain[memory[k]]; }
    return pushes;
  }

  const games = new Int32Array(1000);
  /** Pulls of several simulated people from position s. */
  function several(s, runs, limit) { seed = 9; for (let k = 0; k < runs; k++) games[k] = play(s, limit); return games.subarray(0, runs); }
  /** Opening drawer g from shut. */
  function opening(n, g, runs, limit = 3000) {
    for (let s = 0; s < n; s++) { const v = order[s] >> 10 - 2 * g & 3; worth[s] = plain[s] = v === 3 ? -5 : 3 - v; }
    return several(0, runs, limit);
  }
  /** Shutting everything again from the end of the shortest solution. */
  function closing(n, g, runs, limit = 3000) {
    let end = 0;
    while ((order[end] >> 10 - 2 * g & 3) !== 3) end++;
    for (let s = 0; s < n; s++) { let sum = 0; for (let k = order[s]; k; k >>= 2) sum += k & 3; worth[s] = plain[s] = sum || -5; }
    return several(end, runs, limit);
  }
  const middle = list => list.sort()[list.length >> 1];
  /** The middle of a few games in doublings. The mean of logarithms wavers less than the middle one of 24. */
  const typical = list => { let sum = 0; for (const x of list) sum += log2[x]; return sum / list.length; };

  // ---- Search -------------------------------------------------------------

  /** What each level aims for: fewest pulls, positions, pulls a simulated person needs, steps that seem to lead back. */
  const want = [{depth: [10, 12], states: [44, 100], effort: [30, 60], counter: 1}, {depth: [17, 19], states: [72, 170], effort: [70, 110], counter: 2},
    {depth: [26, 28], states: [108, 270], effort: [200, 300], counter: 3}, {depth: [30, 36], states: [132, 350], effort: [400, 550], counter: 3}];
  const cold = Float64Array.from({length: 1024}, (_, k) => R.ln((k + .5) / 1024));
  const outside = (x, [a, b]) => x < a ? a - x : x > b ? x - b : 0, doublings = (x, [a, b]) => x < a ? log2[a] - log2[x] : x > b ? log2[x] - log2[b] : 0;

  const close = new Map();
  /** Windows that differ in one or two cells. */
  const similar = w => { if (!close.has(w)) close.set(w, windows.filter(x => x !== w && bits(x ^ w) < 3)); return close.get(w); };

  /** Four locks as [flips, gem place], all with different flips. */
  function shuffle(dice) {
    const flips = [0, 1, 2, 3, 4, 5, 6, 7];
    return [0, 1, 2, 3].map(() => [flips.splice(dice(flips.length), 1)[0], dice(3)]);
  }
  /** Give one level another gem place or other flips, trading with the level that has them. */
  function swap(dice, locks) {
    const out = locks.map(l => l.slice()), t = dice(4);
    if (dice(2)) out[t][1] = (out[t][1] + 1 + dice(2)) % 3;
    else { const f = dice(8), other = out.find(l => l[0] === f); if (other) other[0] = out[t][0]; out[t][0] = f; }
    return out;
  }

  const stats = {walks: 0, looks: 0, quality: 0, effort: 0};
  /** How far windows K are from a good kit: 0 is perfect, worse is lower. care says how much to look at: 0 depth,
   *  size and first pulls, 1 also choices and dead openings, 2 also effort with that many runs. Gives up below need. */
  function judge(K, locks, care, runs, need, memo, used) {
    let s = 0;
    for (const w of K) s -= price[w];
    if (s < need) return -Infinity;
    load(K); stats.walks++;
    const size = [], key = [];
    for (let t = 3; t >= 0; t--) {
      const [f, g] = locks[t], n = size[t] = walk(K, f);
      let free = 0;
      for (let i = 0; i < 3; i++) free += (upper[i][f >> i & 1 ? 63 : 0] >> 1 & 1) + (lower[i][0] >> 1 & 1);
      s -= (open[g] < 0 ? 30 : outside(open[g], want[t].depth)) + 8 * doublings(n, want[t].states) + (free < 2 ? 4 : 0) + ((lower[g][0] & 6) === 2 ? 0 : 5);
      if (s < need) return -Infinity;
      key[t] = f + ',' + g + ',' + t + ',' + print1 + ',' + print2;
    }
    if (!care) return s;
    used.fill(0); stats.looks++;
    const found = [];
    for (let t = 0; t < 4; t++) {
      const [f, g] = locks[t], n = size[t];
      let m = memo.get(key[t]);
      if (!m) {
        stats.quality++;
        walk(K, f, true);
        m = {used: new Uint16Array(9), part: -25, effort: {}};
        for (let h = 0; h < n; h++) for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) {
          const v = order[h] >> 10 - 2 * j & 3;
          m.used[i * 3 + j] |= 1 << (order[h] >> 4 - 2 * i & 3) * 4 + (f >> i & 1 ? 3 - v : v);
        }
        aim(n, g);
        if (left[0] > 0) { const q = quality(n, g); m.part = -12 * Math.max(0, .72 - q.live) / .72 - .8 * Math.max(0, q.dull - 4) - 2 * Math.max(0, 1 - q.counter / want[t].counter); }
        memo.set(key[t], m);
      }
      found[t] = m;
      for (let k = 0; k < 9; k++) used[k] |= m.used[k];
      s += m.part;
      if (s < need) return -Infinity;
    }
    for (let k = 0; k < 9; k++) s -= .4 * bits(K[k] & ~used[k]);
    if (care < 2 || s < need) return s < need ? -Infinity : s;
    for (let t = 0; t < 4; t++) {
      const m = found[t], [f, g] = locks[t], n = size[t];
      if (m.part <= -25) return -Infinity;
      if (m.effort[runs] === undefined) {
        stats.effort++;
        walk(K, f, true);
        const [lo, hi] = want[t].effort, final = runs > 99, a = final ? log2[middle(opening(n, g, runs))] : typical(opening(n, g, runs, hi * 4));
        const b = final ? log2[middle(closing(n, g, runs))] : typical(closing(n, g, runs >> 1, hi * 4));
        m.effort[runs] = -6 * Math.max(0, log2[lo] - a, a - log2[hi]) - 6 * Math.max(0, b - a - log2[3] + 1);
      }
      s += m.effort[runs];
      if (s < need) return -Infinity;
    }
    return s;
  }

  /** Anneal from windows K and four locks. Hot moves accept worse kits, cool ones hardly. */
  function anneal(dice, {K, locks}, trials, hot, cool, care, runs, memo) {
    const used = new Uint16Array(9), fall = trials ? 1 + R.ln(cool / hot) / trials : 1;
    let now = judge(K, locks, care, runs, -Infinity, memo, used), best = {K: K.slice(), locks, score: now}, heat = hot;
    K = K.slice();
    for (let it = 0; it < trials; it++, heat *= fall) {
      const old = K.slice(), was = locks;
      if (!dice(12)) locks = swap(dice, locks);
      else {
        const k = dice(9), list = dice(20) ? similar(K[k]) : windows;
        K[k] = list[dice(list.length)];
        if (!dice(4)) { const k = dice(9), list = similar(K[k]); K[k] = list[dice(list.length)]; }
      }
      const need = now + heat * cold[dice(1024)];
      let s = judge(K, locks, care, runs, need, memo, used);
      if (s < need) { K = old; locks = was; continue; }
      // Wall up what nobody can reach. No lock notices.
      if (care) for (let k = 0; k < 9; k++) if (used[k] !== K[k] && price[used[k]] < 1e6) { s += .4 * bits(K[k] & ~used[k]) + price[K[k]] - price[used[k]]; K[k] = used[k]; }
      now = s;
      if (s > best.score) best = {K: K.slice(), locks, score: s};
    }
    return best;
  }

  // ---- Kits ---------------------------------------------------------------

  /** Rounds of the search: how many kits take part, trials for each, heat from and to, what judge looks at, simulated people. */
  const rounds = [[8, 30000, 3, .3, 0, 0], [4, 20000, 1, .5, 1, 0], [3, 8000, 1, .5, 2, 12], [1, 40000, .7, .25, 2, 24], [1, 2000, .25, .08, 2, 200]];

  function make(seed, {plan = rounds, log} = {}) {
    const dice = R.random(seed), memo = new Map();
    let field = Array.from({length: plan[0][0]}, () => ({K: Int32Array.from({length: 9}, () => windows[dice(windows.length)]), locks: shuffle(dice)}));
    for (const [size, ...round] of plan) {
      field = field.slice(0, size).map(one => anneal(dice, one, ...round, memo)).sort((a, b) => b.score - a.score);
      log?.(field[0].score, {...stats}, field);
    }
    const best = field[0];
    // The first level lies as printed: turn over what it has turned over.
    const {K} = best, first = best.locks[0][0];
    for (let k = 0; k < 9; k++) if (first >> (k / 3 | 0) & 1) K[k] = [0, 4, 8, 12].reduce((w, p) => w | mirror[K[k] >> p & 15] << p, 0);
    const kit = {kind: "drawers", nx: 3, ny: 3, m: 4, home: [0, 0, 0, 0, 0, 0], seed, gem: best.locks[0][1],
      bars: [0, 1, 2].map(i => ({rules: [0, 1, 2].map(j => cells(K[i * 3 + j]))})), levels: []};
    for (const [flips, gem] of best.locks) {
      const f = flips ^ first, level = {pose: [f & 1, f >> 1 & 1, f >> 2], start: [0, 0, 0, 0, 0, 0], gem}, d = R.design(kit, level), answer = R.solve(d);
      kit.levels.push({...level, depth: answer ? answer.depth : -1, states: answer ? answer.states : 0, effort: answer ? R.effort(d)[1] : -1});
    }
    return kit;
  }

  const api = {make, design: R.design, solve: R.solve};
  globalThis.CrossedKitDrawers = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
