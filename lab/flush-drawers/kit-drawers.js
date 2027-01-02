// STILL MISSING: on some seeds a level misses its depth or effort; stored kits are from an older search; no bonus locks.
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
    if (seen !== w || !(w & 18) || !(w & 132) || R.corners(r, 4) || !R.anchored(r, 4)) continue;
    windows.push(w);
    price[w] = .1 * Math.max(0, turns(w) - 10) + .3 * Math.max(0, turns(w) - 12) + .5 * bumps(w);
  }

  // ---- Positions ----------------------------------------------------------
  // A position is a 12 bit number: lower stops, then upper stops, two bits each.

  const mirror = Uint8Array.from({length: 16}, (_, x) => (x & 1) << 3 | (x & 2) << 1 | (x & 4) >> 1 | x >> 3);
  /** columns[w*4+v]: upper stops the window allows when the lower drawer stands at v. */
  const columns = new Uint8Array(65536 * 4);
  for (let w = 0; w < 65536; w++) for (let k = 0; k < 16; k++) columns[w * 4 + k % 4] |= (w >> k & 1) << (k >> 2);
  /** From stop p inside the allowed stops a: how many pushes, and how far each goes. Index (a<<2|p)*4. */
  const count = new Uint8Array(64), far = new Int8Array(256);
  for (let a = 0; a < 16; a++) for (let p = 0; p < 4; p++) if (a >> p & 1) {
    const k = a << 2 | p;
    for (let q = p - 1; q >= 0 && a >> q & 1; q--) far[k * 4 + count[k]++] = q - p;
    for (let q = p + 1; q < 4 && a >> q & 1; q++) far[k * 4 + count[k]++] = q - p;
  }

  const upper = [0, 1, 2].map(() => new Uint8Array(64)), lower = [0, 1, 2].map(() => new Uint8Array(64));
  let held = null;
  const distance = new Int16Array(4096), order = new Int16Array(4096), open = new Int16Array(3);
  /** Pushes out of position number s, as entries off[s] to off[s+1]: where to, and by which drawer. */
  const number = new Int16Array(4096), off = new Int32Array(4097), to = new Int16Array(73728), by = new Uint8Array(73728);
  const [mark1, mark2] = [1, 2].map(seed => { const dice = R.random(seed); return Int32Array.from({length: 4096}, () => dice(2 ** 32)); });
  let print1 = 0, print2 = 0;

  /** Take up nine windows, K[i*3+j] for upper drawer i and lower drawer j. Work out what each upper drawer may do for
   *  every setting of the lower ones, as printed. */
  function load(K) {
    held = K;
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
  function walk(f, keep) {
    for (let j = 0; j < 3; j++) {
      const a = held[j], b = held[3 + j], c = held[6 + j], out = lower[j];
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

  /** quality of rules.js, after aim. drawers counts those that take part. */
  function quality(n, g, tries = 4, deep = 3) {
    const dice = R.random(5), shift = 10 - 2 * g;
    let live = 0, dull = 0, counter = 0, steps = 0, moved = 0;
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
        s = to[q]; on[s] = 1; trail[len] = s; mover[len++] = by[q]; moved |= 1 << by[q];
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
    return {live: steps ? live / steps : 0, dull: dull / tries, counter: counter / tries, drawers: bits(moved)};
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
  // One print holds 24 locks. Every trial changes windows, looks at all 24 and takes the four that suit the levels best.

  /** What each level aims for: fewest pulls, positions, pulls a simulated person needs, steps that seem to lead back. */
  const want = [{depth: [10, 12], states: [44, 100], effort: [30, 60], counter: 1}, {depth: [17, 19], states: [72, 170], effort: [70, 110], counter: 2},
    {depth: [26, 28], states: [108, 270], effort: [200, 300], counter: 3}, {depth: [30, 36], states: [132, 350], effort: [400, 550], counter: 3}];
  const cold = Float64Array.from({length: 1024}, (_, k) => R.ln((k + .5) / 1024));
  const outside = (x, [a, b]) => x < a ? a - x : x > b ? x - b : 0, doublings = (x, [a, b]) => Math.max(0, log2[a] - x, x - log2[b]);

  const close = new Map();
  /** Windows that differ in one or two cells. */
  const similar = w => { if (!close.has(w)) close.set(w, windows.filter(x => x !== w && bits(x ^ w) < 3)); return close.get(w); };

  // Lock l is flips * 3 + gem place. cost[l*4+t] is how badly it suits level t, as far as anybody has looked.
  const cost = new Float64Array(96), base = new Float64Array(96), known = new Uint8Array(24), chosen = new Int8Array(4), row = new Float64Array(32), low = new Float64Array(4);
  const size = new Int16Array(8), mark = new Int32Array(16), used = new Uint16Array(9);

  /** The cheapest four locks with different flips, one per level, go into chosen. Returns their cost, or limit when none is cheaper.
   *  It costs 2 when some upper drawer never gets turned over. */
  function choose(limit) {
    low.fill(Infinity);
    for (let f = 0; f < 8; f++) for (let t = 0; t < 4; t++) {
      const c = Math.min(cost[f * 12 + t], cost[f * 12 + 4 + t], cost[f * 12 + 8 + t]);
      row[f * 4 + t] = c;
      if (c < low[t]) low[t] = c;
    }
    let best = limit, a = -1, b, c, d;
    for (let i = 0; i < 8; i++) {
      const x = row[i * 4 + 3];
      if (x + low[0] + low[1] + low[2] < best) for (let j = 0; j < 8; j++) {
        const y = x + row[j * 4 + 2];
        if (j !== i && y + low[0] + low[1] < best) for (let k = 0; k < 8; k++) {
          const z = y + row[k * 4 + 1];
          if (k !== i && k !== j && z + low[0] < best) for (let m = 0; m < 8; m++) if (m !== i && m !== j && m !== k) {
            const s = z + row[m * 4] + ((i ^ j | i ^ k | i ^ m) === 7 ? 0 : 2);
            if (s < best) { best = s; a = m; b = k; c = j; d = i; }
          }
        }
      }
    }
    if (a >= 0) [a, b, c, d].forEach((f, t) => { let g = 0; while (cost[f * 12 + g * 4 + t] !== row[f * 4 + t]) g++; chosen[t] = f * 3 + g; });
    return best;
  }

  const stats = [0, 0, 0, 0, 0, 0];
  /** How far windows K are from a good kit: 0 is perfect. care says how much to look at: 0 depth, size and first pulls,
   *  1 also choices and dead openings, 3 also rough effort, 5 also exact effort. Gives up at limit. */
  function judge(K, care, limit, memo) {
    let s = 0;
    for (const w of K) s += price[w];
    if (s >= limit) return Infinity;
    load(K); stats[0]++; known.fill(0);
    for (let f = 0; f < 8; f++) {
      const n = size[f] = walk(f);
      let free = 0, twin = false;
      mark[f] = print1; mark[8 + f] = print2;
      for (let e = 0; e < f; e++) if (mark[e] === print1 && mark[8 + e] === print2) twin = true; // the flip changes nothing
      for (let i = 0; i < 3; i++) free += (upper[i][f >> i & 1 ? 63 : 0] >> 1 & 1) + (lower[i][0] >> 1 & 1);
      for (let g = 0; g < 3; g++) for (let t = 0; t < 4; t++) base[f * 12 + g * 4 + t] = cost[f * 12 + g * 4 + t] = twin || open[g] < 0 ? 100 : outside(open[g], want[t].depth)
        + 8 * doublings(log2[n], want[t].states) + (free < 2 ? 4 : 0) + ((lower[g][0] & 6) === 2 ? 0 : 5);
    }
    for (let done = false; !done;) {
      const sum = choose(limit - s);
      if (s + sum >= limit) return Infinity;
      if (!care) return s + sum;
      // Look closer at a chosen lock, cheap questions and short solutions first, then choose again.
      done = true;
      for (let c = 1; c <= care && done; c++) for (let t = 0; t < 4 && done; t++) if (known[chosen[t]] < c) { look(chosen[t], c, care, memo); done = false; }
      if (done) s += sum;
    }
    used.fill(0);
    for (const l of chosen) { const m = memo.get(name(l)); for (let k = 0; k < 9; k++) used[k] |= m.used[k]; }
    for (let k = 0; k < 9; k++) s += .4 * bits(K[k] & ~used[k]);
    return s < limit ? s : Infinity;
  }

  const name = l => l + ',' + mark[l / 3 | 0] + ',' + mark[8 + (l / 3 | 0)];
  /** Ask question c about lock l and put the answer into its cost: 1 choices, 2 effort of opening from 16 games, 3 of closing
   *  from 8 games, 4 and 5 the same from 200 games. Same positions, same answer, so remember it. When exact numbers will
   *  follow, rough ones only rule out what is clearly wrong. */
  function look(l, c, care, memo) {
    const f = l / 3 | 0, g = l % 3, n = size[f], key = name(l);
    let m = memo.get(key);
    if (!m) memo.set(key, m = {used: new Uint16Array(9), part: null, log: [0, 0, 0, 0, 0, 0]});
    if (c < 2 ? !m.part : !m.log[c]) {
      walk(f, true); stats[c]++;
      if (c < 2) {
        for (let h = 0; h < n; h++) for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) {
          const v = order[h] >> 10 - 2 * j & 3;
          m.used[i * 3 + j] |= 1 << (order[h] >> 4 - 2 * i & 3) * 4 + (f >> i & 1 ? 3 - v : v);
        }
        aim(n, g);
        const q = quality(n, g);
        m.part = want.map((w, t) => 12 * Math.max(0, .72 - q.live) / .72 + .8 * Math.max(0, q.dull - 4) + Math.max(0, 1 - q.counter / w.counter) + 1.5 * Math.max(0, (t ? 6 : 5) - q.drawers));
      } else {
        const cap = Math.max(200, 2 * open[g] * open[g]);
        m.log[c] = c === 2 ? typical(opening(n, g, 16, cap)) : c === 3 ? typical(closing(n, g, 8, cap)) : log2[middle((c === 4 ? opening : closing)(n, g, 200))];
      }
    }
    const exact = c > 3, a = m.log[exact ? 4 : 2], b = m.log[exact ? 5 : 3], slack = care > 3 && !exact ? .4 : 0;
    for (let t = 0; t < 4; t++) cost[l * 4 + t] = base[l * 4 + t] + m.part[t]
      + (c > 1 ? 6 * Math.max(0, doublings(a, want[t].effort) - slack) : 0) + (c === 3 || c === 5 ? 6 * Math.max(0, b - a - log2[3] + 1 - slack) : 0);
    known[l] = c;
  }

  /** Anneal from windows K. Hot moves accept worse kits, cool ones hardly. */
  function anneal(dice, K, trials, hot, cool, care, memo) {
    const fall = trials ? 1 + R.ln(cool / hot) / trials : 1;
    let now = judge(K, care, Infinity, memo), best = {K: K.slice(), locks: [...chosen], score: now}, heat = hot;
    K = K.slice();
    for (let it = 0; it < trials; it++, heat *= fall) {
      const old = K.slice();
      do {
        const k = dice(9), list = dice(20) ? similar(K[k]) : windows;
        K[k] = list[dice(list.length)];
      } while (!dice(3));
      const s = judge(K, care, now - heat * cold[dice(1024)], memo);
      if (s === Infinity) { K = old; continue; }
      now = s;
      if (s < best.score) {
        best = {K: K.slice(), locks: [...chosen], score: s};
        // Wall up what nobody can reach. No level notices.
        if (care) for (let k = 0; k < 9; k++) if (used[k] !== K[k] && price[used[k]] < 1e6) { best.score += price[used[k]] - price[K[k]] - .4 * bits(K[k] & ~used[k]); best.K[k] = used[k]; }
      }
    }
    return best;
  }

  // ---- Kits ---------------------------------------------------------------

  /** Rounds of the search: how many kits take part, trials for each, heat from and to, how much judge looks at. */
  const rounds = [[8, 10000, 3, .3, 0], [4, 8000, 1, .5, 1], [3, 4000, 1, .5, 3], [1, 12000, .7, .25, 3], [1, 6000, .4, .08, 5]];

  function make(seed, {plan = rounds, log} = {}) {
    const dice = R.random(seed), memo = new Map();
    let field = Array.from({length: plan[0][0]}, () => ({K: Int32Array.from({length: 9}, () => windows[dice(windows.length)])}));
    for (const [count, ...round] of plan) {
      field = field.slice(0, count).map(one => anneal(dice, one.K, ...round, memo)).sort((a, b) => a.score - b.score);
      log?.(-field[0].score, [...stats], field);
    }
    const {K, locks} = field[0], first = locks[0] / 3 | 0;
    // The first level lies as printed: turn over what it has turned over.
    for (let k = 0; k < 9; k++) if (first >> (k / 3 | 0) & 1) K[k] = [0, 4, 8, 12].reduce((w, p) => w | mirror[K[k] >> p & 15] << p, 0);
    const kit = {kind: "drawers", nx: 3, ny: 3, m: 4, home: [0, 0, 0, 0, 0, 0], seed, gem: locks[0] % 3,
      bars: [0, 1, 2].map(i => ({rules: [0, 1, 2].map(j => cells(K[i * 3 + j]))})), levels: []};
    for (const l of locks) {
      const f = (l / 3 | 0) ^ first, level = {pose: [f & 1, f >> 1 & 1, f >> 2], start: [0, 0, 0, 0, 0, 0], gem: l % 3}, d = R.design(kit, level), answer = R.solve(d);
      kit.levels.push({...level, depth: answer ? answer.depth : -1, states: answer ? answer.states : 0, effort: answer ? R.effort(d)[1] : -1});
    }
    return kit;
  }

  /** The quick numbers for one level of a kit, as the search sees them: null when it cannot be opened. */
  function measure(kit, level, runs = 200) {
    const g = level.gem, f = level.pose.reduce((s, p, i) => s | p << i, 0);
    load(kit.bars.flatMap(b => b.rules.map(r => r.reduce((w, x, k) => w | x << k, 0))));
    const n = walk(f, true), depth = open[g];
    if (depth < 0) return null;
    aim(n, g);
    return {depth, states: n, ...quality(n, g), effort: middle(opening(n, g, runs)), closing: middle(closing(n, g, runs))};
  }

  const api = {make, measure, design: R.design, solve: R.solve};
  globalThis.CrossedKitDrawers = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
