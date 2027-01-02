// STILL MISSING: on many seeds one level misses a goal by a little; only the first good kits are stored so far.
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
    price[w] = .4 * Math.max(0, turns(w) - 12) + .35 * bumps(w);
  }

  // ---- Positions ----------------------------------------------------------
  // A position is a 12 bit number: lower stops, then upper stops, two bits each, drawer 0 first. What the three upper or the
  // three lower drawers may do is a 12 bit number too: four bits for the stops of drawer 0, the next four for drawer 1.

  const mirror = Uint8Array.from({length: 16}, (_, x) => (x & 1) << 3 | (x & 2) << 1 | (x & 4) >> 1 | x >> 3);
  /** columns[w*4+v]: upper stops the window allows when the lower drawer stands at v. */
  const columns = new Uint8Array(65536 * 4);
  for (let w = 0; w < 65536; w++) for (let k = 0; k < 16; k++) columns[w * 4 + k % 4] |= (w >> k & 1) << (k >> 2);
  /** From stop p inside the allowed stops a, index a<<2|p: how many pushes, how far each goes, and all their goals as bits. */
  const count = new Uint8Array(64), far = new Int8Array(256), goals = new Uint8Array(64);
  for (let a = 0; a < 16; a++) for (let p = 0; p < 4; p++) if (a >> p & 1) {
    const k = a << 2 | p;
    for (let q = p - 1; q >= 0 && a >> q & 1; q--) { far[k * 4 + count[k]++] = q - p; goals[k] |= 1 << q; }
    for (let q = p + 1; q < 4 && a >> q & 1; q++) { far[k * 4 + count[k]++] = q - p; goals[k] |= 1 << q; }
  }

  const rows = new Uint16Array(24), cols = new Uint16Array(36), side = new Uint16Array(12);
  /** upper[x]: what the upper drawers may do while the lower ones stand at x. lower[y] the other way round. */
  const upper = new Uint16Array(64), lower = new Uint16Array(64);

  /** Take up nine windows, K[i*3+j] for upper drawer i and lower drawer j. */
  function load(K) {
    for (let i = 0; i < 3; i++) for (let u = 0; u < 4; u++) {
      let a = 0, b = 0;
      for (let j = 0; j < 3; j++) {
        const w = K[i * 3 + j], r = w >> u * 4 & 15;
        a |= r << 4 * j; b |= mirror[r] << 4 * j; cols[i * 12 + j * 4 + u] = columns[w * 4 + u] << 4 * i;
      }
      rows[i * 8 + u] = a; rows[i * 8 + 4 + u] = b;
    }
  }

  /** Turn over upper drawer i where bit i of f is set, and fill upper and lower. */
  function lay(f) {
    const a = f & 1 ? 3 : 0, b = f & 2 ? 15 : 12, c = f & 4 ? 27 : 24, d = f & 1 ? 4 : 0, e = f & 2 ? 12 : 8, g = f & 4 ? 20 : 16;
    for (let k = 0; k < 12; k++) side[k] = cols[k ^ a] | cols[12 + (k ^ b - 12)] | cols[24 + (k ^ c - 24)];
    for (let p = 0, k = 0; p < 4; p++) for (let q = 0; q < 4; q++) {
      const one = side[p] & side[4 + q], two = rows[d + p] & rows[e + q];
      for (let r = 0; r < 4; r++, k++) { upper[k] = one & side[8 + r]; lower[k] = two & rows[g + r]; }
    }
  }

  const order = new Int16Array(9 * 4096), open = new Int16Array(3), seen = new Uint8Array(4096);
  const ends = Uint8Array.from({length: 64}, (_, x) => (x >> 4 === 3 ? 1 : 0) | ((x >> 2 & 3) === 3 ? 2 : 0) | ((x & 3) === 3 ? 4 : 0));
  /** For the 24 goals, six drawers by four stops: what to cut out of a position and what to put in. */
  const place = Uint8Array.from({length: 24}, (_, b) => b < 12 ? 4 - 2 * (b >> 2) : 16 - 2 * (b >> 2));
  const cut = Int32Array.from(place, p => ~(3 << p)), put = Int32Array.from(place, (p, b) => (b & 3) << p);
  const rest = Int32Array.from({length: 64}, (_, done) => [0, 1, 2, 3, 4, 5].reduce((m, i) => done >> i & 1 ? m : m | 15 << 4 * i, 0));

  /** Every position reachable from shut with flips f, listed in order from place (f+1)*4096 on. Returns how many.
   *  open[g] becomes the fewest pulls that open lower drawer g, or -1. */
  function sweep(f) {
    lay(f); seen.fill(0); open.fill(-1);
    const start = f + 1 << 12;
    let n = start + 1, need = 7;
    order[start] = 0; seen[0] = 64;
    for (let h = start, depth = 0; h < n; depth++) for (const end = n; h < end; h++) {
      const s = order[h], x = s >> 6, y = s & 63, a = upper[x], b = lower[y];
      if (ends[x] & need) for (let g = 0; g < 3; g++) if (ends[x] & need & 1 << g) { open[g] = depth; need ^= 1 << g; }
      // All stops a drawer can slide to are found from the first of them, so seen also notes, by drawer, what is done.
      let todo = (goals[(a & 15) << 2 | y >> 4] | goals[(a >> 4 & 15) << 2 | y >> 2 & 3] << 4 | goals[a >> 8 << 2 | y & 3] << 8
        | goals[(b & 15) << 2 | x >> 4] << 12 | goals[(b >> 4 & 15) << 2 | x >> 2 & 3] << 16 | goals[b >> 8 << 2 | x & 3] << 20) & rest[seen[s] & 63];
      while (todo) {
        const k = 31 - Math.clz32(todo), t = s & cut[k] | put[k], old = seen[t];
        todo ^= 1 << k; seen[t] = old | 64 | 1 << (k >> 2);
        order[n] = t; n += old - 1 >>> 31;
      }
    }
    return n - start;
  }

  /** Pushes out of position number s, as entries off[s] to off[s+1]: where to, and by which drawer. */
  const number = new Int16Array(4096), off = new Int32Array(4097), to = new Int16Array(73728), by = new Uint8Array(73728);

  /** The same with every push written down, in the order of rules.js. The list starts at place 0. */
  function walk(f) {
    lay(f); number.fill(-1); open.fill(-1); order[0] = number[0] = 0;
    let n = 1, e = 0;
    for (let h = 0, depth = 0; h < n; depth++) for (const end = n; h < end; h++) {
      const s = order[h], x = s >> 6, y = s & 63;
      off[h] = e;
      for (let g = 0; g < 3; g++) if (open[g] < 0 && ends[x] >> g & 1) open[g] = depth;
      for (let i = 0; i < 6; i++) {
        const j = i % 3, p = 4 - 2 * j, k = ((i < 3 ? upper[x] : lower[y]) >> 4 * j & 15) << 2 | (i < 3 ? y : x) >> p & 3;
        for (let q = k << 2, z = q + count[k]; q < z; q++) {
          const t = s + far[q] * (1 << (i < 3 ? p : p + 6));
          if (number[t] < 0) { number[t] = n; order[n++] = t; }
          to[e] = number[t]; by[e++] = i;
        }
      }
    }
    off[n] = e;
    return n;
  }

  const [mark1, mark2] = [1, 2].map(seed => { const dice = R.random(seed); return Int32Array.from({length: 4096}, () => dice(2 ** 32)); });
  /** A name for the n positions listed from place a on, whatever their order. */
  function print(a, n) {
    let p = 0, q = 0;
    for (; n--; a++) { p = p + mark1[order[a]] | 0; q = q + mark2[order[a]] | 0; }
    return p + "," + q;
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

  // What a person sees from a pull is the best of some twenty positions. Nearly always one of the best four decides, so keep
  // those: which positions, what each is worth, and what the first is worth when it was seen a moment ago.
  const best4 = new Int16Array(73728 * 8), fresh = new Float64Array(73728 * 8), stale = new Float64Array(73728 * 2), listed = new Uint8Array(73728 * 2);
  function list(q, deep) {
    const a = to[q], i = by[q], e = q * 2 + deep, o = e * 4;
    let k0 = a, k1 = -1, k2 = -1, k3 = -1, v0 = plain[a], v1 = Infinity, v2 = Infinity, v3 = Infinity, old = v0 + 3;
    if (v0 > -5) for (let r = off[a], end = off[a + 1]; r < end; r++) {
      const b = to[r], j = by[r], c = plain[b], first = off[b];
      if (j === i) continue;
      // Position b itself, then what lies behind it.
      for (let p = first - 1, last = deep && c > -5 ? off[b + 1] : first; p < last; p++) {
        const k = p < first ? b : to[p], v = p < first ? c + .3 : plain[k] + .3 + .3;
        if (v >= v3 || p >= first && by[p] === j) continue;
        if (k === k0) { if (v < v0) { v0 = v; old = p < first ? c + 3 + .3 : plain[k] + 3 + .3 + .3; } }
        else if (v < v0) {
          if (k !== k1) { if (k !== k2) { k3 = k2; v3 = v2; } k2 = k1; v2 = v1; }
          k1 = k0; v1 = v0; k0 = k; v0 = v; old = p < first ? c + 3 + .3 : plain[k] + 3 + .3 + .3;
        }
        else if (k === k1) { if (v < v1) v1 = v; }
        else if (v < v1) { if (k !== k2) { k3 = k2; v3 = v2; } k2 = k1; v2 = v1; k1 = k; v1 = v; }
        else if (k === k2) { if (v < v2) v2 = v; }
        else if (v < v2) { k3 = k2; v3 = v2; k2 = k; v2 = v; }
        else { k3 = k; v3 = v; }
      }
    }
    best4[o] = k0; best4[o + 1] = k1; best4[o + 2] = k2; best4[o + 3] = k3;
    fresh[o] = v0; fresh[o + 1] = v1; fresh[o + 2] = v2; fresh[o + 3] = v3;
    stale[e] = old; listed[e] = 1;
  }
  /** The same the long way, for when all four were just seen. */
  function survey(q, deep) {
    const a = to[q], i = by[q];
    let value = worth[a];
    for (let r = off[a], z = off[a + 1]; r < z; r++) {
      const j = by[r], b = to[r];
      if (j === i) continue;
      let w = worth[b];
      if (deep && plain[b] > -5) for (let p = off[b], y = off[b + 1]; p < y; p++) if (by[p] !== j) { const v = worth[to[p]] + .3; if (v < w) w = v; }
      w += .3;
      if (w < value) value = w;
    }
    return value;
  }

  let seed = 0;
  /** play of rules.js from position number s, with its dice written out. plain holds the visible distance, or -5 at the goal. */
  function play(s, limit) {
    let last = -1, pushes = 0;
    memory[0] = s; visits[s] = 1; worth[s] = plain[s] + (plain[s] > -5 ? 3 : 0);
    while (plain[s] > -5 && pushes < limit) {
      seed = seed + 0x6D2B79F5 | 0;
      let x = Math.imul(seed ^ seed >>> 15, 1 | seed), best = Infinity, pick = -1;
      x = x + Math.imul(x ^ x >>> 7, 61 | x) ^ x;
      const deep = (x ^ x >>> 14) >>> 31, start = off[s], end = off[s + 1], other = start < end && (by[start] !== last || by[end - 1] !== last);
      for (let q = start; q < end; q++) {
        if (other && by[q] === last) continue;
        const e = q * 2 + deep, o = e * 4;
        if (!listed[e]) list(q, deep);
        let value = fresh[o];
        if (visits[best4[o]]) {
          let z = o + 1;
          while (z < o + 4 && best4[z] >= 0 && visits[best4[z]]) z++;
          value = z === o + 4 ? survey(q, deep) : Math.min(stale[e], fresh[z]);
        }
        seed = seed + 0x6D2B79F5 | 0;
        x = Math.imul(seed ^ seed >>> 15, 1 | seed);
        x = x + Math.imul(x ^ x >>> 7, 61 | x) ^ x;
        value += (visits[to[q]] ? 3 : 0) - noise[(x ^ x >>> 14) >>> 22];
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
    listed.fill(0, 0, off[n] * 2);
    return several(0, runs, limit);
  }
  /** Shutting everything again from the end of the shortest solution. */
  function closing(n, g, runs, limit = 3000) {
    let end = 0;
    while ((order[end] >> 10 - 2 * g & 3) !== 3) end++;
    for (let s = 0; s < n; s++) { let sum = 0; for (let k = order[s]; k; k >>= 2) sum += k & 3; worth[s] = plain[s] = sum || -5; }
    listed.fill(0, 0, off[n] * 2);
    return several(end, runs, limit);
  }
  const middle = list => list.sort()[list.length >> 1];
  /** The middle of a few games in doublings. The mean of logarithms wavers less than the middle one of 24. */
  const typical = list => { let sum = 0; for (const x of list) sum += log2[x]; return sum / list.length; };

  // ---- Search -------------------------------------------------------------
  // One print holds 24 locks. Every trial changes windows, looks at all 24 and takes the four that suit the levels best.

  /** What each level aims for: fewest pulls, positions, pulls a simulated person needs, steps that seem to lead back. */
  const want = [{depth: [10, 12], states: [44, 100], effort: [30, 60], counter: 1}, {depth: [16, 20], states: [72, 170], effort: [70, 110], counter: 1},
    {depth: [26, 28], states: [108, 270], effort: [200, 300], counter: 2}, {depth: [30, 36], states: [132, 350], effort: [400, 550], counter: 3}];
  const cold = Float64Array.from({length: 1024}, (_, k) => R.ln((k + .5) / 1024));
  const outside = (x, [a, b]) => x < a ? a - x : x > b ? x - b : 0, doublings = (x, [a, b]) => Math.max(0, log2[a] - x, x - log2[b]);

  /** What a depth or a number of positions costs at level t, index x*4+t. Missing the depth at all costs extra: nothing else makes up for it. */
  const wrongDepth = Float64Array.from({length: 16384}, (_, k) => { const x = outside(k >> 2, want[k & 3].depth); return x && x + 1.5; });
  const wrongSize = Float64Array.from({length: 16388}, (_, k) => 8 * doublings(log2[k >> 2], want[k & 3].states));

  const close = new Map();
  /** Windows that differ in one or two cells. */
  const similar = w => { if (!close.has(w)) close.set(w, windows.filter(x => x !== w && bits(x ^ w) < 3)); return close.get(w); };

  // Lock l is flips * 3 + gem place. cost[l*4+t] is how badly it suits level t, as far as anybody has looked.
  const cost = new Float64Array(96), base = new Float64Array(96), known = new Uint8Array(24), chosen = new Int8Array(4), row = new Float64Array(32), low = new Float64Array(4);
  const size = new Int16Array(8), fewest = new Int16Array(24), prints = new Array(8), used = new Uint16Array(9);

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
  /** How far windows K are from a good kit: 0 is perfect. With no games it looks at depth, size and first pulls, with one
   *  also at choices and dead openings, with more also at the effort of that many simulated people. Gives up at limit. */
  function judge(K, games, limit, memo) {
    const care = games < 2 ? games : games < 64 ? 3 : 5;
    let s = 0;
    for (const w of K) s += price[w];
    if (s >= limit) return Infinity;
    load(K); stats[0]++; known.fill(0);
    prints.fill("");
    for (let f = 0; f < 8; f++) {
      const n = size[f] = sweep(f), first = (bits(upper[0] & 0x222) + bits(lower[0] & 0x222) < 2 ? 4 : 0);
      let twin = false;
      fewest.set(open, f * 3);
      // A flip that changes nothing does not count as another lock.
      for (let e = 0; e < f; e++) if (size[e] === n && fewest[e * 3] === open[0] && fewest[e * 3 + 1] === open[1] && fewest[e * 3 + 2] === open[2] && set(e) === set(f)) twin = true;
      for (let g = 0; g < 3; g++) for (let t = 0, k = f * 12 + g * 4; t < 4; t++, k++) base[k] = cost[k] = twin || open[g] < 0 ? 100
        : wrongDepth[open[g] * 4 + t] + wrongSize[n * 4 + t] + first + ((lower[0] >> 4 * g & 6) === 2 ? 0 : 5);
    }
    for (let done = false; !done;) {
      const sum = choose(limit - s);
      if (s + sum >= limit) return Infinity;
      if (!games) return s + sum;
      // Look closer at a chosen lock, cheap questions and short solutions first, then choose again.
      done = true;
      for (let c = 1; c <= care && done; c++) for (let t = 0; t < 4 && done; t++) if (known[chosen[t]] < c) { look(chosen[t], c, games, memo); done = false; }
      if (done) s += sum;
    }
    used.fill(0);
    for (const l of chosen) { const m = memo.get(name(l)); for (let k = 0; k < 9; k++) used[k] |= m.used[k]; }
    for (let k = 0; k < 9; k++) s += .4 * bits(K[k] & ~used[k]);
    return s < limit ? s : Infinity;
  }

  const set = f => prints[f] ||= print(f + 1 << 12, size[f]), name = l => l + ',' + set(l / 3 | 0);
  /** Ask question c about lock l and put the answer into its cost: 1 choices, 2 effort of opening, 3 of closing. Many games
   *  cost much, so they only follow, as questions 4 and 5, when a few games have not already ruled the lock out.
   *  Same positions, same answer, so remember it. */
  function look(l, c, games, memo) {
    const f = l / 3 | 0, g = l % 3, n = size[f], key = name(l), exact = c > 3, runs = games < 64 || exact ? games : 16, shut = runs < 64 ? runs >> 1 : runs;
    let m = memo.get(key);
    if (!m) memo.set(key, m = {used: new Uint16Array(9), part: null, open: [], shut: []});
    const ask = c < 2 ? !m.part : c % 2 ? !m.shut[shut] : !m.open[runs];
    if (ask) {
      walk(f); stats[c]++;
      if (c < 2) {
        for (let h = 0; h < n; h++) for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) {
          const v = order[h] >> 10 - 2 * j & 3;
          m.used[i * 3 + j] |= 1 << (order[h] >> 4 - 2 * i & 3) * 4 + (f >> i & 1 ? 3 - v : v);
        }
        aim(n, g);
        const q = quality(n, g);
        m.part = want.map((w, t) => 12 * Math.max(0, .72 - q.live) / .72 + (q.live < .7 ? 1 : 0) + .8 * Math.max(0, q.dull - 4) + (q.dull > 4 ? 1 : 0) + Math.max(0, 1 - q.counter / w.counter) + 1.5 * Math.max(0, (t ? 6 : 5) - q.drawers));
      } else {
        const cap = Math.max(200, 2 * open[g] * open[g]);
        if (c % 2) m.shut[shut] = shut < 64 ? typical(closing(n, g, shut, cap)) : log2[middle(closing(n, g, shut))];
        else m.open[runs] = runs < 64 ? typical(opening(n, g, runs, cap)) : log2[middle(opening(n, g, runs))];
      }
    }
    const a = m.open[runs], b = m.shut[shut], slack = games > 63 && !exact ? .4 : 0;
    for (let t = 0; t < 4; t++) cost[l * 4 + t] = base[l * 4 + t] + m.part[t]
      + (c > 1 ? miss(doublings(a, want[t].effort) - slack) : 0) + (c === 3 || c === 5 ? miss(b - a - log2[7] + log2[5] - slack) : 0);
    known[l] = c;
  }

  /** What x doublings beside the mark cost. A tenth too much is still fine, more is a fault. */
  const miss = x => x > 0 ? 6 * x + (x > .13 ? 1 : 0) : 0;

  /** Anneal from windows K. Hot moves accept worse kits, cool ones hardly. */
  function anneal(dice, K, trials, hot, cool, games, memo) {
    const fall = trials ? 1 + R.ln(cool / hot) / trials : 1;
    let now = judge(K, games, Infinity, memo), best = {K: K.slice(), locks: [...chosen], score: now}, heat = hot;
    K = K.slice();
    for (let it = 0; it < trials; it++, heat *= fall) {
      const old = K.slice();
      do {
        const k = dice(9), list = dice(20) ? similar(K[k]) : windows;
        K[k] = list[dice(list.length)];
      } while (!dice(3));
      const s = judge(K, games, now - heat * cold[dice(1024)], memo);
      if (s === Infinity) { K = old; continue; }
      now = s;
      if (s < best.score) {
        best = {K: K.slice(), locks: [...chosen], score: s};
        // Wall up what nobody can reach. No level notices.
        if (games) for (let k = 0; k < 9; k++) if (used[k] !== K[k] && price[used[k]] < 1e6) { best.score += price[used[k]] - price[K[k]] - .4 * bits(K[k] & ~used[k]); best.K[k] = used[k]; }
      }
    }
    return best;
  }

  // ---- Kits ---------------------------------------------------------------

  /** Rounds of the search: how many kits take part, trials for each, heat from and to, games for judge. */
  const rounds = [[8, 6000, 3, .3, 0], [6, 6000, 1, .5, 1], [4, 14000, 1, .45, 8], [2, 25000, .6, .3, 8], [1, 45000, .4, .15, 24], [1, 4000, .3, .08, 200]];

  /** One print from a seed: four graded levels, and under extras the other locks of the same print that play well. */
  function make(seed, {plan = rounds, log} = {}) {
    const dice = R.random(seed), memo = new Map();
    let field = Array.from({length: plan[0][0]}, () => ({K: Int32Array.from({length: 9}, () => windows[dice(windows.length)])}));
    for (const [count, ...round] of plan) {
      field = field.slice(0, count).map(one => anneal(dice, one.K, ...round, memo)).sort((a, b) => a.score - b.score);
      log?.(-field[0].score, [...stats], field);
    }
    while (field[0].score > 90) field = [anneal(dice, field[0].K, 4000, 3, .3, 1, memo)]; // some level cannot be opened yet
    const {K, locks} = field[0], first = locks[0] / 3 | 0;
    // The first level lies as printed: turn over what it has turned over.
    for (let k = 0; k < 9; k++) if (first >> (k / 3 | 0) & 1) K[k] = [0, 4, 8, 12].reduce((w, p) => w | mirror[K[k] >> p & 15] << p, 0);
    const kit = {kind: "drawers", nx: 3, ny: 3, m: 4, home: [0, 0, 0, 0, 0, 0], seed, gem: locks[0] % 3,
      bars: [0, 1, 2].map(i => ({rules: [0, 1, 2].map(j => cells(K[i * 3 + j]))})), levels: [], extras: []};
    const lock = l => { const f = (l / 3 | 0) ^ first; return {pose: [f & 1, f >> 1 & 1, f >> 2], start: [0, 0, 0, 0, 0, 0], gem: l % 3}; };
    for (const l of locks) {
      const level = lock(l), d = R.design(kit, level), {depth, states} = R.solve(d);
      kit.levels.push({...level, depth, states, effort: R.effort(d)[1]});
    }
    const seen = new Set(locks.map(l => measure(kit, lock(l), 1).id));
    for (let l = 0; l < 24; l++) {
      const level = lock(l), q = measure(kit, level);
      if (!q || seen.has(q.id) || q.depth < 8 || q.states < 4 * q.depth || q.live < .7 || q.dull > 4 || q.movers < 2 || q.closing > 1.5 * q.effort) continue;
      seen.add(q.id);
      kit.extras.push({...level, depth: q.depth, states: q.states, effort: q.effort});
    }
    kit.extras.sort((a, b) => a.effort - b.effort || a.depth - b.depth);
    return kit;
  }

  /** The quick numbers for one level of a kit, as the search sees them: null when it cannot be opened. movers counts the
   *  drawers that give a little at first, gives the stops the gem drawer moves before it catches. Equal ids play the same. */
  function measure(kit, level, runs = 200) {
    const g = level.gem, f = level.pose.reduce((s, p, i) => s | p << i, 0);
    load(kit.bars.flatMap(b => b.rules.map(r => r.reduce((w, x, k) => w | x << k, 0))));
    const n = walk(f), depth = open[g], id = g + "," + print(0, n), free = lower[0] >> 4 * g;
    if (depth < 0) return null;
    aim(n, g);
    return {depth, states: n, ...quality(n, g), effort: middle(opening(n, g, runs)), closing: middle(closing(n, g, runs)),
      movers: new Set(by.subarray(0, off[1])).size, gives: free & 2 ? free & 4 ? free & 8 ? 3 : 2 : 1 : 0, id};
  }

  const api = {make, measure, design: R.design, solve: R.solve};
  globalThis.CrossedKitDrawers = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
