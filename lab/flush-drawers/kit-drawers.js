// STILL MISSING: a search plan that keeps every promise for most seeds. The stored kits are older and break some of them.
// Drawers kits: one chest with an opener and four graded locks, from a seed.
//
//   make(seed, options) -> kit     design(kit, level) -> one lock     solve(design) -> {path, depth, states}
//   measure(kit, level) -> how it plays, with the chance that careless pulling opens it
//
// Two side bars carry three 4 by 4 windows each, three equal lower drawers carry the pegs, and the ruby lies in the
// middle one. Each bar goes in with its ring on the right or on the left and with either face up. That makes eight
// locks, because a mirror image plays the same. Every level starts with everything shut, and from one level to the
// next only one bar is laid anew. Everything is repeatable: no clock, no Math.random.
//
// What the search asks of a kit, and test_kit_drawers.js of every stored one:
//   The opener takes 4 to 7 pulls. The levels take at least 8, 12, 22 and 22, and a simulated person needs about 30 to 60,
//   70 to 120, 180 to 300 and 335 to 590, at least a quarter more from level to level.
//   Pulling without thought opens them within 60 pulls with a chance of at most 50, 10, 2 and 2 %.
//   A wrong pull tempts on 70 % of the steps and never fewer than every fifth one. There are four times as many positions
//   as pulls. Shutting everything again takes at most one and a half times the opening.
//   Two things give way at first, and the ruby drawer moves one stop and catches. On levels 3 and 4 it may wait a little.
//   Two levels in a row share at most three quarters of their pulls.
//   All eight locks open, and laying a bar anew halfway never saves a pull against the easiest lock.
//   Every opening is used, walls hold to the rim by whole edges, and nothing meets only at a corner.
// pulled says how many stops each side bar comes out at most, over all eight locks.
(() => {
  "use strict";
  const R = typeof require === "function" ? require("./rules.js") : globalThis.CrossedRules;

  // ---- Windows ------------------------------------------------------------
  // A window is a 16 bit number. Bit u*4+v is set where the peg may stand with
  // the side bar pulled out to stop u and the lower drawer at stop v.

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

  /** Every window worth printing, with its price for looking busy. Shut is open with either face up, every wall
   *  reaches the rim through shared edges, nothing touches only at a corner and no opening is cut off. */
  const price = new Float64Array(65536).fill(1e6), windows = [];
  for (let w = 9; w < 65536; w += 2) if (w & 8) {
    let seen = 9;
    const todo = [0, 3], r = cells(w);
    while (todo.length) for (const n of near[todo.pop()]) if (r[n] && !(seen >> n & 1)) { seen |= 1 << n; todo.push(n); }
    if (seen !== w || !(w & 18) || !(w & 132) || R.corners(r, 4) || !R.anchored(r, 4)) continue;
    windows.push(w);
    price[w] = .4 * Math.max(0, turns(w) - 12) + .35 * bumps(w);
  }

  // ---- Positions ----------------------------------------------------------
  // A position is a ten bit number, two bits for the stop of each drawer: side bar 0, side bar 1, then the lower drawers.
  // Side bars count outwards from shut on either side. What the side bars may do is an 8 bit number, four bits for the
  // stops of each. What the lower drawers may do is a 12 bit number.
  //
  // Lock l: bit 0 turns side bar 0 over, bit 1 turns side bar 1 over, bit 2 puts side bar 1 in from the left.

  const RUBY = 3, mirror = Uint8Array.from({length: 16}, (_, x) => (x & 1) << 3 | (x & 2) << 1 | (x & 4) >> 1 | x >> 3);
  /** A window with the other face of its bar up. */
  const turned = w => mirror[w & 15] | mirror[w >> 4 & 15] << 4 | mirror[w >> 8 & 15] << 8 | mirror[w >> 12] << 12;
  /** columns[w*4+v]: stops the window allows the side bar when the lower drawer stands at v. */
  const columns = new Uint8Array(65536 * 4);
  for (let w = 0; w < 65536; w++) for (let k = 0; k < 16; k++) columns[w * 4 + k % 4] |= (w >> k & 1) << (k >> 2);
  /** From stop p inside the allowed stops a, index a<<2|p: how many pulls there are, how far each goes, and all their
   *  goals as bits. far lists the way back first, as rules.js does, and after place 256 the way out first. */
  const count = new Uint8Array(64), far = new Int8Array(512), goals = new Uint8Array(64);
  for (let a = 0; a < 16; a++) for (let p = 0; p < 4; p++) if (a >> p & 1) {
    const k = a << 2 | p, back = [], out = [];
    for (let q = p - 1; q >= 0 && a >> q & 1; q--) back.push(q - p);
    for (let q = p + 1; q < 4 && a >> q & 1; q++) out.push(q - p);
    count[k] = back.length + out.length;
    far.set([...back, ...out], k * 4); far.set([...out, ...back], 256 + k * 4);
    for (const d of [...back, ...out]) goals[k] |= 1 << p + d;
  }

  const wide = new Uint8Array(384), deep = new Uint16Array(24);
  /** upper[y]: what the side bars may do while the lower drawers stand at y. lower[x] the other way round. */
  const upper = new Uint8Array(64), lower = new Uint16Array(16);

  /** Take up six windows, three for each side bar, in the two ways bar 0 and the four ways bar 1 go in. */
  function load(K) {
    for (let p = 0; p < 6; p++) {
      const face = p & 1, v = face ? 3 : 0, i = p < 2 ? 0 : 3, left = p > 3;
      const a = K[left ? i + 2 : i], b = K[i + 1], c = K[left ? i : i + 2];
      for (let k = 0; k < 64; k++) wide[p * 64 + k] = columns[a * 4 + (k >> 4 ^ v)] & columns[b * 4 + (k >> 2 & 3 ^ v)] & columns[c * 4 + (k & 3 ^ v)];
      const A = face ? turned(a) : a, B = face ? turned(b) : b, C = face ? turned(c) : c;
      for (let u = 0; u < 4; u++) deep[p * 4 + u] = A >> u * 4 & 15 | (B >> u * 4 & 15) << 4 | (C >> u * 4 & 15) << 8;
    }
  }

  /** Lay the bars for lock l: fill upper and lower. */
  function lay(l) {
    const a = l & 1, b = 2 + (l >> 1);
    for (let k = 0; k < 64; k++) upper[k] = wide[a * 64 + k] | wide[b * 64 + k] << 4;
    for (let k = 0; k < 16; k++) lower[k] = deep[a * 4 + (k >> 2)] & deep[b * 4 + (k & 3)];
  }

  const order = new Int16Array(9 * 1024), seen = new Uint8Array(1024);
  /** For the 20 goals, five drawers by four stops: what to cut out of a position and what to put in. */
  const cut = Int32Array.from({length: 20}, (_, b) => ~(3 << 8 - 2 * (b >> 2))), put = Int32Array.from({length: 20}, (_, b) => (b & 3) << 8 - 2 * (b >> 2));
  const rest = Int32Array.from({length: 32}, (_, done) => [0, 1, 2, 3, 4].reduce((m, i) => done >> i & 1 ? m : m | 15 << 4 * i, 0));
  /** Fewest pulls until the ruby drawer stands open, or -1, and until it first moves. */
  let open = -1, stirs = -1, top = 0;

  /** Every position reachable from shut in lock l, listed in order from place (l+1)*1024 on. Returns how many. */
  function sweep(l) {
    lay(l); seen.fill(0); open = stirs = -1; top = 0;
    const start = l + 1 << 10;
    let n = start + 1;
    order[start] = 0; seen[0] = 32;
    for (let h = start, depth = 0; h < n; depth++) for (const end = n; h < end; h++) {
      const s = order[h], a = upper[s & 63], b = lower[s >> 6];
      if ((s & 12) > top) { if (!top) stirs = depth; top = s & 12; }
      if (open < 0 && (s & 12) === 12) open = depth;
      // All stops a drawer can slide to are found from the first of them, so seen also notes, by drawer, what is done.
      let todo = (goals[(a & 15) << 2 | s >> 8] | goals[a >> 4 << 2 | s >> 6 & 3] << 4 | goals[(b & 15) << 2 | s >> 4 & 3] << 8
        | goals[(b >> 4 & 15) << 2 | s >> 2 & 3] << 12 | goals[b >> 8 << 2 | s & 3] << 16) & rest[seen[s] & 31];
      while (todo) {
        const k = 31 - Math.clz32(todo), t = s & cut[k] | put[k], old = seen[t];
        todo ^= 1 << k; seen[t] = old | 32 | 1 << (k >> 2);
        order[n] = t; n += old - 1 >>> 31;
      }
    }
    return n - start;
  }

  /** Pulls out of position number s, as entries off[s] to off[s+1]: where to, and by which drawer. */
  const tier = new Int16Array(1025), number = new Int16Array(1024), off = new Int32Array(1025), to = new Int16Array(15360), by = new Uint8Array(15360);

  let tiers = 0;
  /** The same with every pull written down, in the order of rules.js. The list starts at place 0. */
  function walk(l) {
    lay(l); number.fill(-1); open = -1; order[0] = number[0] = 0;
    let n = 1, e = 0;
    let depth = 0;
    for (let h = 0; h < n; depth++) for (const end = tier[depth] = n; h < end; h++) {
      const s = order[h], a = upper[s & 63], b = lower[s >> 6];
      off[h] = e;
      if (open < 0 && (s & 12) === 12) open = depth;
      for (let i = 0; i < 5; i++) {
        const p = 8 - 2 * i, k = ((i < 2 ? a >> 4 * i : b >> 4 * i - 8) & 15) << 2 | s >> p & 3;
        // rules.js counts the stops of a bar from the left the other way round.
        for (let q = k * 4 + (i === 1 && l > 3 ? 256 : 0), z = q + count[k]; q < z; q++) {
          const t = s + far[q] * (1 << p);
          if (number[t] < 0) { number[t] = n; order[n++] = t; }
          to[e] = number[t]; by[e++] = i;
        }
      }
    }
    off[n] = e; tiers = depth;
    return n;
  }

  const [mark1, mark2] = [1, 2].map(seed => { const dice = R.random(seed); return Int32Array.from({length: 1024}, () => dice(2 ** 32)); });
  /** A name for the n positions listed from place a on, whatever their order. */
  function print(a, n) {
    let p = 0, q = 0;
    for (; n--; a++) { p = p + mark1[order[a]] | 0; q = q + mark2[order[a]] | 0; }
    return p + "," + q;
  }

  // ---- How it plays -------------------------------------------------------
  // The measures of rules.js, number for number, on the flat lists that walk leaves behind.

  const left = new Int16Array(1024), line = new Int16Array(1024), on = new Uint8Array(1024), away = new Int16Array(1024), part = new Int16Array(1024), reach = new Int16Array(1024);
  const trail = new Int16Array(1024), mover = new Int8Array(1024);

  /** Fewest pulls from each of n positions to the ruby drawer wide open. */
  function aim(n) {
    let t = 0;
    left.fill(-1, 0, n);
    for (let s = 0; s < n; s++) if ((order[s] & 12) === 12) { left[s] = 0; line[t++] = s; }
    for (let h = 0; h < t; h++) for (let s = line[h], q = off[s]; q < off[s + 1]; q++) if (left[to[q]] < 0) { left[to[q]] = left[s] + 1; line[t++] = to[q]; }
  }

  /** quality of rules.js, after aim. drawers counts those that take part. */
  function quality(n, tries = 4, astray = 3) {
    const dice = R.random(5);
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
        if ((order[to[q]] & 12) < (order[s] & 12)) counter++;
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
        for (; q < off[s + 1]; q++) { const u = to[q]; if (by[q] !== mover[i] && !on[u] && left[u] >= left[s] && reach[part[u]] >= astray) break; }
        steps++;
        if (q < off[s + 1]) { live++; run = 0; } else if (++run > longest) longest = run;
      }
      dull += longest;
    }
    return {live: steps ? live / steps : 0, dull: dull / tries, counter: counter / tries, drawers: bits(moved)};
  }

  /** All shortest solutions, after aim, as one net. For each position on them the next ones, and 2 * drawer + 1 for a pull
   *  outwards or 2 * drawer. The start comes first, and every pull leads further down the list. */
  function ways(n) {
    const net = [];
    part.fill(-1, 0, n); part[0] = line[0] = 0;
    for (let h = 0, z = 1; h < z; h++) {
      const s = line[h], next = [];
      for (let q = off[s]; q < off[s + 1]; q++) if (left[to[q]] === left[s] - 1) {
        if (part[to[q]] < 0) { part[to[q]] = z; line[z++] = to[q]; }
        next.push(part[to[q]], by[q] * 2 + (order[to[q]] > order[s] ? 1 : 0));
      }
      net.push(next);
    }
    return net;
  }

  const shared = new Uint8Array(1 << 20);
  /** The most pulls that a solution out of net a and one out of net b have in common, in the same order. Also with the left
   *  and the right drawer swapped, because a mirrored solution feels the same. */
  function alike(a, b) {
    const m = b.length;
    let most = 0;
    for (const swap of [0, 12]) {
      for (let s = a.length; s--;) for (let t = m; t--;) {
        const x = a[s], y = b[t];
        let v = 0;
        for (let p = 0; p < x.length; p += 2) { const w = shared[x[p] * m + t]; if (w > v) v = w; }
        for (let r = 0; r < y.length; r += 2) {
          const w = shared[s * m + y[r]], pull = swap && (y[r + 1] >> 1) % 2 === 0 && y[r + 1] > 3 ? swap - y[r + 1] + 2 * (y[r + 1] & 1) : y[r + 1];
          if (w > v) v = w;
          for (let p = 0; p < x.length; p += 2) if (x[p + 1] === pull) { const u = shared[x[p] * m + y[r]] + 1; if (u > v) v = u; }
        }
        shared[s * m + t] = v;
      }
      if (shared[0] > most) most = shared[0];
    }
    return most;
  }

  const edge = new Int32Array(1025), goal = new Int16Array(15360), hand = new Uint8Array(15360), rush = new Int16Array(1024);
  const share = new Float64Array(6144), alone = new Float64Array(6144), crowds = [new Float64Array(6144), new Float64Array(6144)];

  /** The chance that pulling without thought opens the ruby drawer within so many pulls, for the luckiest of four habits.
   *  Each pulls any drawer but the one just moved. Habits 1 and 3 pull until it catches, 2 and 3 pull the ruby out
   *  whenever it gives. No dice: the chance of every position is followed from pull to pull. */
  function luck(n, pulls) {
    let most = 0;
    for (let habit = 0; habit < 4; habit++) {
      let e = 0;
      for (let s = 0; s < n; s++) {
        const at = s * 6, tally = [0, 0, 0, 0, 0];
        edge[s] = e; rush[s] = -1;
        if ((order[s] & 12) === 12) continue;
        for (let q = off[s], z = off[s + 1]; q < z; q++) {
          const i = by[q], outward = order[to[q]] > order[s];
          if (habit & 1 && q + 1 < z && by[q + 1] === i && order[to[q + 1]] > order[s] === outward) continue;
          goal[e] = to[q]; hand[e++] = i; tally[i]++;
          if (habit & 2 && i === RUBY && outward) rush[s] = to[q];
        }
        const all = e - edge[s];
        for (let i = 0; i < 6; i++) {
          const mine = i < 5 ? tally[i] : 0, others = all - mine;
          share[at + i] = others && (rush[s] < 0 || i === RUBY) ? 1 / others : 0;
          alone[at + i] = others || rush[s] >= 0 || !mine ? 0 : 1 / mine;
        }
      }
      edge[n] = e;
      let [now, then] = crowds, sum = 0;
      now.fill(0, 0, n * 6); now[5] = 1;
      for (let t = 0; t < pulls; t++) {
        // After t pulls nothing lies beyond tier t.
        const near = t < tiers ? tier[t] : n;
        then.fill(0, 0, n * 6);
        for (let s = 0; s < near; s++) {
          const at = s * 6, b = edge[s + 1];
          const all = now[at] * share[at] + now[at + 1] * share[at + 1] + now[at + 2] * share[at + 2] + now[at + 3] * share[at + 3] + now[at + 4] * share[at + 4] + now[at + 5] * share[at + 5];
          for (let q = edge[s]; q < b; q++) { const i = hand[q], x = now[at + i]; then[goal[q] * 6 + i] += all - x * share[at + i] + x * alone[at + i]; }
          if (rush[s] >= 0) { // the ruby comes out, unless it was the last to move and something else can
            let x = share[at + RUBY] ? 0 : now[at + RUBY];
            for (let i = 0; i < 6; i++) if (i !== RUBY) x += now[at + i];
            then[rush[s] * 6 + RUBY] += x;
          }
        }
        for (let s = 0; s < n; s++) if ((order[s] & 12) === 12) { sum += then[s * 6 + RUBY]; then[s * 6 + RUBY] = 0; }
        [now, then] = [then, now];
      }
      if (sum > most) most = sum;
    }
    return most;
  }

  const log2 = Float64Array.from({length: 4097}, (_, k) => k ? R.ln(k) / R.ln(2) : -1);
  const noise = Float64Array.from({length: 1024}, (_, k) => -R.ln(-R.ln((k + .5) / 1024)));
  const plain = new Float64Array(1024), worth = new Float64Array(1024), visits = new Uint8Array(1024), memory = new Int16Array(3001);

  // What a person sees from a pull is the best of some twenty positions. Nearly always one of the best four decides, so keep
  // those: which positions, what each is worth, and what the first is worth when it was seen a moment ago.
  const best4 = new Int16Array(15360 * 8), fresh = new Float64Array(15360 * 8), stale = new Float64Array(15360 * 2), listed = new Uint8Array(15360 * 2);
  function list(q, further) {
    const a = to[q], i = by[q], e = q * 2 + further, o = e * 4;
    let k0 = a, k1 = -1, k2 = -1, k3 = -1, v0 = plain[a], v1 = Infinity, v2 = Infinity, v3 = Infinity, old = v0 + 3;
    if (v0 > -5) for (let r = off[a], end = off[a + 1]; r < end; r++) {
      const b = to[r], j = by[r], c = plain[b], first = off[b];
      if (j === i) continue;
      // Position b itself, then what lies behind it.
      for (let p = first - 1, last = further && c > -5 ? off[b + 1] : first; p < last; p++) {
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
  function survey(q, further) {
    const a = to[q], i = by[q];
    let value = worth[a];
    for (let r = off[a], z = off[a + 1]; r < z; r++) {
      const j = by[r], b = to[r];
      if (j === i) continue;
      let w = worth[b];
      if (further && plain[b] > -5) for (let p = off[b], y = off[b + 1]; p < y; p++) if (by[p] !== j) { const v = worth[to[p]] + .3; if (v < w) w = v; }
      w += .3;
      if (w < value) value = w;
    }
    return value;
  }

  let seed = 0;
  /** play of rules.js from position number s, with its dice written out. plain holds the visible distance, or -5 at the goal. */
  function play(s, limit) {
    let last = -1, pulls = 0;
    memory[0] = s; visits[s] = 1; worth[s] = plain[s] + (plain[s] > -5 ? 3 : 0);
    while (plain[s] > -5 && pulls < limit) {
      seed = seed + 0x6D2B79F5 | 0;
      let x = Math.imul(seed ^ seed >>> 15, 1 | seed), best = Infinity, pick = -1;
      x = x + Math.imul(x ^ x >>> 7, 61 | x) ^ x;
      const further = (x ^ x >>> 14) >>> 31, start = off[s], end = off[s + 1], other = start < end && (by[start] !== last || by[end - 1] !== last);
      for (let q = start; q < end; q++) {
        if (other && by[q] === last) continue;
        const e = q * 2 + further, o = e * 4;
        if (!listed[e]) list(q, further);
        let value = fresh[o];
        if (visits[best4[o]]) {
          let z = o + 1;
          while (z < o + 4 && best4[z] >= 0 && visits[best4[z]]) z++;
          value = z === o + 4 ? survey(q, further) : Math.min(stale[e], fresh[z]);
        }
        seed = seed + 0x6D2B79F5 | 0;
        x = Math.imul(seed ^ seed >>> 15, 1 | seed);
        x = x + Math.imul(x ^ x >>> 7, 61 | x) ^ x;
        value += (visits[to[q]] ? 3 : 0) - noise[(x ^ x >>> 14) >>> 22];
        if (value < best) { best = value; pick = q; }
      }
      if (pick < 0) { pulls = limit; break; }
      s = to[pick]; last = by[pick]; memory[++pulls] = s;
      if (visits[s]++ === 0 && plain[s] > -5) worth[s] = plain[s] + 3;
      if (pulls > 9) { const old = memory[pulls - 10]; if (--visits[old] === 0) worth[old] = plain[old]; }
    }
    for (let k = Math.max(0, pulls - 10); k <= pulls && k < 3001; k++) { visits[memory[k]] = 0; worth[memory[k]] = plain[memory[k]]; }
    return pulls;
  }

  const games = new Int32Array(1000);
  /** Pulls of several simulated people from position s. */
  function several(s, runs, limit) { seed = 9; for (let k = 0; k < runs; k++) games[k] = play(s, limit); return games.subarray(0, runs); }
  /** Opening the ruby drawer from shut. */
  function opening(n, runs, limit = 3000) {
    for (let s = 0; s < n; s++) { const v = order[s] >> 2 & 3; worth[s] = plain[s] = v === 3 ? -5 : 3 - v; }
    listed.fill(0, 0, off[n] * 2);
    return several(0, runs, limit);
  }
  /** Shutting everything again from the end of the shortest solution. */
  function closing(n, runs, limit = 3000) {
    let end = 0;
    while ((order[end] & 12) !== 12) end++;
    for (let s = 0; s < n; s++) { let sum = 0; for (let k = order[s]; k; k >>= 2) sum += k & 3; worth[s] = plain[s] = sum || -5; }
    listed.fill(0, 0, off[n] * 2);
    return several(end, runs, limit);
  }
  const middle = list => list.sort()[list.length >> 1];
  /** The middle of a few games in doublings. The mean of logarithms wavers less than the middle one of 24. */
  const typical = list => { let sum = 0; for (const x of list) sum += log2[x]; return sum / list.length; };

  // ---- Search -------------------------------------------------------------
  // One print holds eight locks. Every trial changes windows, looks at all eight and takes the four that suit the levels best.

  /** What each level aims for: fewest pulls, positions, pulls a simulated person needs, steps that seem to lead back, and
   *  the chance that careless pulling opens it within PULLS pulls. */
  const PULLS = 60;
  const goalsFor = [{depth: [8, 12], states: [40, 140], effort: [30, 60], counter: 1, luck: .5}, {depth: [12, 19], states: [60, 200], effort: [70, 120], counter: 1, luck: .1},
    {depth: [22, 30], states: [88, 300], effort: [180, 300], counter: 2, luck: .02}, {depth: [22, 40], states: [88, 400], effort: [335, 590], counter: 3, luck: .02}];
  const cold = Float64Array.from({length: 1024}, (_, k) => R.ln((k + .5) / 1024));
  const outside = (x, [a, b]) => x < a ? a - x : x > b ? x - b : 0, doublings = (x, [a, b]) => Math.max(0, log2[a] - x, x - log2[b]);
  let want, wrongDepth, wrongSize, luckiest;
  /** How far a depth is from what level t needs, and what a number of positions costs there, index x*4+t. */
  function setGoals(list) {
    want = list;
    luckiest = want.map(w => R.ln(w.luck) / R.ln(2));
    wrongDepth = Float64Array.from({length: 4096}, (_, k) => outside(k >> 2, want[k & 3].depth));
    wrongSize = Float64Array.from({length: 4100}, (_, k) => { const n = k >> 2, [a, b] = want[k & 3].states; return n < a ? 8 * (log2[a] - log2[n]) : n > b ? 4 * (log2[n] - log2[b]) : 0; });
  }
  setGoals(goalsFor);

  const close = new Map();
  /** Windows that differ in one or two cells. */
  const similar = w => { if (!close.has(w)) close.set(w, windows.filter(x => x !== w && bits(x ^ w) < 3)); return close.get(w); };

  let ALIKE = .75;
  const EASY = {depth: [4, 7], effort: 20};
  const tune = {slide: 1, copy: 8, ease: .5, dead: 3, two: 3, side: .2, still: 3, stuck: 4, firm: 1.5, price: 1, stray: .4, watch: null};
  /** From one level to the next one bar is laid anew. 1 where both would be. */
  const change = Float64Array.from({length: 64}, (_, k) => { const d = k >> 3 ^ k & 7; return d & 1 && d & 6 ? 1 : 0; });
  /** 1 where a bar only goes to the other side. That often leaves the solution as it was. */
  const slid = Float64Array.from({length: 64}, (_, k) => (k >> 3 ^ k & 7) === 4 ? 1 : 0);
  // pair[i*8+j] is the cost of locks i and j in a row, and same[i*8+j] is 0 before they are compared, 1 when they differ enough, 2 when not.
  const pair = new Float64Array(64), same = new Uint8Array(64), ease = new Float64Array(8), hard = new Uint8Array(8);

  // cost[l*4+t] is how badly lock l suits level t and faults[l*4+t] how many rules it breaks there, as far as anybody has
  // looked. base and first hold what the shape of the lock alone gives.
  const cost = new Float64Array(32), base = new Float64Array(32), faults = new Uint8Array(32), first = new Uint8Array(32), known = new Uint8Array(8), chosen = new Int8Array(5), low = new Float64Array(4);
  const size = new Int16Array(8), fewest = new Int16Array(8), prints = new Array(8), used = new Uint16Array(6);

  /** The cheapest four locks that may follow one another go into chosen, with an easy opener before them as the fifth. Returns their cost, or limit when none is cheaper.
   *  Rings on both sides are easier to tell apart, so levels that differ from the others in that cost a little. */
  function choose(limit) {
    low.fill(Infinity);
    for (let k = 0; k < 32; k++) if (cost[k] < low[k & 3]) low[k & 3] = cost[k];
    let best = limit;
    const c1 = low[0], c2 = c1 + low[1], c3 = c2 + low[2];
    for (let i = 0; i < 8; i++) {
      const x = cost[i * 4 + 3];
      if (x + c3 < best) for (let j = 0; j < 8; j++) if (j !== i) {
        const y = x + cost[j * 4 + 2] + pair[i * 8 + j];
        if (y + c2 < best) for (let k = 0; k < 8; k++) if (k !== i && k !== j) {
          const z = y + cost[k * 4 + 1] + pair[j * 8 + k];
          if (z + c1 < best) for (let m = 0; m < 8; m++) if (m !== i && m !== j && m !== k) {
            const away = (i >> 2) + (j >> 2) + (k >> 2) + (m >> 2), v = z + cost[m * 4] + pair[k * 8 + m] + tune.side * Math.min(away, 4 - away);
            if (v < best) for (let o = 0; o < 8; o++) if (o !== i && o !== j && o !== k && o !== m) {
              const w = v + ease[o] + tune.two * change[m * 8 + o];
              if (w < best) { best = w; chosen[0] = m; chosen[1] = k; chosen[2] = j; chosen[3] = i; chosen[4] = o; }
            }
          }
        }
      }
    }
    return best;
  }

  const stats = [0, 0, 0, 0, 0, 0, 0];
  /** How far windows K are from a good kit: 0 is perfect. With no games it looks at depth, size and first pulls, with one
   *  also at choices, careless luck and dead openings, with more also at the effort of that many simulated people. Gives up at limit. */
  function judge(K, games, limit, memo) {
    const care = games < 2 ? games : games < 64 ? 4 : 6, firm = games < 64 ? tune.firm : 4;
    let s = 0;
    for (const w of K) s += tune.price * price[w];
    if (s >= limit) return Infinity;
    load(K); stats[0]++; known.fill(0); prints.fill(""); same.fill(0);
    for (let k = 0; k < 64; k++) pair[k] = tune.two * change[k] + tune.slide * slid[k];
    for (let l = 0; l < 8; l++) {
      const n = size[l] = sweep(l), still = bits(upper[0] & 0x22) + bits(lower[0] & 0x222) < 2 ? 1 : 0, gives = lower[0] >> 4 & 6;
      let twin = false;
      fewest[l] = open;
      // A bar laid the wrong way must not give a chest that cannot be opened.
      if (open < 0) s += tune.dead * (1.5 - (top >> 2) * .25);
      // A turn that changes nothing does not count as another lock.
      for (let e = 0; e < l; e++) if (size[e] === n && fewest[e] === open && set(e) === set(l)) twin = true;
      // Somebody who has never seen the chest should open it within a minute.
      const far = twin || open < 0 ? 100 : outside(open, EASY.depth);
      hard[l] = (far ? 1 : 0) + (far < 100 ? still : 0);
      ease[l] = far > 99 ? 100 : tune.ease * far + tune.still * still + firm * hard[l];
      for (let t = 0, k = l * 4; t < 4; t++, k++) {
        // The ruby drawer should give one stop and catch. On the last two levels it may wait for a few other pulls.
        const lost = twin || open < 0, x = lost ? 0 : wrongDepth[open * 4 + t], stuck = gives === 2 || !(gives & 2) && t > 1 && stirs < 5 ? 0 : 1;
        faults[k] = first[k] = lost ? 1 : (x ? 1 : 0) + (n < 4 * open ? 1 : 0) + still + stuck;
        base[k] = cost[k] = lost ? 100 : x + wrongSize[n * 4 + t] + tune.still * still + tune.stuck * stuck + firm * first[k];
      }
    }
    for (let done = false; !done;) {
      // Compare with the very number choose was given: adding s back may round to just below the limit.
      const room = limit - s, sum = choose(room);
      if (sum >= room) return Infinity;
      if (!games) return s + sum;
      // Look closer at a chosen lock, cheap questions and short solutions first, then choose again.
      done = true;
      for (let c = 1; c <= care && done; c++) {
        for (let t = 0; t < 4 && done; t++) if (known[chosen[t]] < c) { look(chosen[t], c, games, memo, firm); done = false; }
        // Once all four are known to offer choices, compare those that follow one another.
        for (let t = 1; t < 4 && done && c === 1; t++) if (!same[chosen[t] * 8 + chosen[t - 1]]) { compare(chosen[t], chosen[t - 1], memo, firm); done = false; }
      }
      if (done) s += sum;
    }
    used.fill(0);
    for (let l = 0; l < 8; l++) for (let h = l + 1 << 10, end = h + size[l]; h < end; h++) for (let i = 0; i < 2; i++) for (let j = 0; j < 3; j++) {
      const s = order[h], v = s >> 4 - 2 * j & 3, u = s >> 8 - 2 * i & 3;
      used[i * 3 + (i && l > 3 ? 2 - j : j)] |= 1 << u * 4 + (l >> i & 1 ? 3 - v : v);
    }
    for (let k = 0; k < 6; k++) if (price[used[k]] > 1e5) s += tune.stray * bits(K[k] & ~used[k]);
    return s < limit ? s : Infinity;
  }

  /** Two levels in a row should not be solved by nearly the same pulls. */
  function compare(i, j, memo, firm) {
    const like = alike(memo.get(name(i)).ways, memo.get(name(j)).ways) / Math.max(fewest[i], fewest[j]), k = i * 8 + j, l = j * 8 + i;
    same[k] = same[l] = like > ALIKE ? 2 : 1;
    pair[k] = pair[l] = tune.two * change[k] + tune.copy * Math.max(0, like - ALIKE) + (like > ALIKE ? firm : 0);
  }

  const set = l => prints[l] ||= print(l + 1 << 10, size[l]), name = l => l + "," + set(l);
  /** Ask question c about lock l and put the answer into its cost: 1 choices, 2 careless luck, 3 effort of opening, 4 of
   *  closing. Many games cost much, so they only follow, as questions 5 and 6, when a few games have not already ruled the
   *  lock out. Same positions, same answer, so remember it. */
  function look(l, c, games, memo, firm = 4) {
    const n = size[l], key = name(l), exact = c > 4, runs = games < 64 || exact ? games : 16, shut = runs < 64 ? runs >> 1 : runs, out = c === 2 || c === 5;
    let m = memo.get(key);
    if (!m) memo.set(key, m = {part: null, bad: 0, luck: 1, open: [], shut: []});
    // Two hundred games, once played, say more than a few.
    if (c === 1 ? !m.part : c === 4 ? m.luck > 0 : out ? !(m.open[200] || m.open[runs]) : !(m.shut[200] || m.shut[shut])) {
      walk(l); stats[c]++;
      if (c === 1) {
        aim(n);
        const q = quality(n);
        m.ways = ways(n);
        m.bad = (q.live < .7 ? 1 : 0) + (q.dull > 4 ? 1 : 0);
        m.part = want.map((w, t) => 12 * Math.max(0, .72 - q.live) / .72 + .8 * Math.max(0, q.dull - 4) + Math.max(0, 1 - q.counter / w.counter) + 1.5 * Math.max(0, (t ? 5 : 4) - q.drawers));
      } else if (c === 4) m.luck = R.ln(Math.max(1e-9, luck(n, PULLS))) / R.ln(2);
      else {
        const cap = Math.max(200, 2 * open * open);
        if (out) m.open[runs] = runs < 64 ? typical(opening(n, runs, cap)) : log2[middle(opening(n, runs))];
        else m.shut[shut] = shut < 64 ? typical(closing(n, shut, cap)) : log2[middle(closing(n, shut))];
      }
    }
    const a = m.open[200] || m.open[runs], b = m.shut[200] || m.shut[shut];
    const slack = games > 63 && !m.open[200] ? .4 : 0, loose = games > 63 && !(m.open[200] && m.shut[200]) ? .4 : 0;
    for (let t = 0, k = l * 4; t < 4; t++, k++) {
      // Doublings beside the mark. A tenth too much effort still passes, and so does closing up to half again the opening.
      const x = c > 1 ? Math.max(0, doublings(a, want[t].effort) - slack) : 0, y = c > 2 ? Math.max(0, b - a - log2[3] + log2[2] - loose) : 0;
      const z = c > 3 ? Math.max(0, m.luck - luckiest[t]) : 0;
      faults[k] = first[k] + m.bad + (x > .13 ? 1 : 0) + (y > 0 ? 1 : 0) + (z > 0 ? 1 : 0);
      cost[k] = base[k] + m.part[t] + 6 * (x + y) + 2 * z + firm * (faults[k] - first[k]);
    }
    known[l] = c;
  }

  /** Openings that no lock reaches are walled up. No lock notices. Where that would leave a bad window, it stays as it is. */
  const filled = K => K.map((w, k) => price[used[k]] < 1e6 ? used[k] : w);
  /** Rules broken by windows K, which judge has just looked at. */
  function broken(K) {
    let sum = 0;
    for (let t = 0; t < 4; t++) sum += faults[chosen[t] * 4 + t] + (t ? change[chosen[t] * 8 + chosen[t - 1]] + (same[chosen[t] * 8 + chosen[t - 1]] === 2 ? 1 : 0) : 0);
    sum += hard[chosen[4]] + change[chosen[0] * 8 + chosen[4]];
    for (let l = 0; l < 8; l++) if (fewest[l] < 0) sum++;
    for (let k = 0; k < 6; k++) if (used[k] !== K[k] && price[used[k]] === 1e6) sum++;
    return sum;
  }

  /** Names of the broken rules, for experiments. */
  function why(K, memo, games) {
    const out = [], shut = games < 64 ? games >> 1 : games;
    for (let t = 0; t < 4; t++) {
      const l = chosen[t], m = memo.get(name(l)) || {}, n = size[l], put = s => out.push(s + (t + 1));
      if (wrongDepth[fewest[l] * 4 + t]) put(fewest[l] < want[t].depth[0] ? "short" : "long");
      if (n < 4 * fewest[l]) put("few");
      lay(l);
      const gives = lower[0] >> 4 & 6, still = bits(upper[0] & 0x22) + bits(lower[0] & 0x222) < 2;
      if (still) put("still");
      if (first[l * 4 + t] > (wrongDepth[fewest[l] * 4 + t] ? 1 : 0) + (n < 4 * fewest[l] ? 1 : 0) + still) put(gives & 2 ? "free" : "stuck");
      if (m.bad) put("dull");
      if (m.open?.[games]) { const a = m.open[200] || m.open[games], x = doublings(a, want[t].effort); if (x > .13) put(a < log2[want[t].effort[0]] ? "easy" : "hard"); const b = m.shut[200] || m.shut[shut]; if (b && b - a > log2[3] - log2[2]) put("closing"); }
      if (m.luck < 1 && m.luck > luckiest[t]) put("luck");
      if (t && change[l * 8 + chosen[t - 1]]) put("both");
      if (t && same[l * 8 + chosen[t - 1]] === 2) put("same");
    }
    if (hard[chosen[4]]) out.push("opener"); if (change[chosen[0] * 8 + chosen[4]]) out.push("bothO");
    for (let l = 0; l < 8; l++) if (fewest[l] < 0) out.push("dead");
    for (let k = 0; k < 6; k++) if (used[k] !== K[k] && price[used[k]] === 1e6) out.push("stray");
    return out;
  }

  const paid = new Uint8Array(8192), queue = new Int32Array(8192);
  /** Can laying the bars anew halfway save pulls? That is possible whenever both are shut, if all pegs fit. The drawers
   *  stay where they are. Counted from shut, against the easiest of the eight locks. */
  function cheats() {
    const shut = [], sides = [];
    for (let l = 0; l < 8; l++) { lay(l); shut.push(lower[0]); sides.push([upper.slice(), lower.slice()]); }
    const least = Math.min(...fewest);
    let n = 8;
    paid.fill(0);
    for (let l = 0; l < 8; l++) { queue[l] = l << 10; paid[l << 10] = 1; }
    for (let h = 0, depth = 0; h < n && depth < least; depth++) {
      for (const end = n; h < end; h++) {
        const x = queue[h], s = x & 1023, [up, low] = sides[x >> 10], may = up[s & 63] | low[s >> 6] << 8;
        for (let i = 0; i < 5; i++) {
          const p = 8 - 2 * i, all = goals[(may >> 4 * i & 15) << 2 | s >> p & 3];
          for (let q = 0; q < 4; q++) if (all >> q & 1) {
            const z = x & ~(3 << p) | q << p;
            if (paid[z]) continue;
            paid[z] = 1; queue[n++] = z;
            if (z & 960) continue;
            for (let l = 0; l < 8; l++) { const y = l << 10 | z & 1023; if (!paid[y] && shut[l] >> (z >> 4 & 3) & shut[l] >> 4 + (z >> 2 & 3) & shut[l] >> 8 + (z & 3) & 1) { paid[y] = 1; queue[n++] = y; } }
          }
        }
      }
      if (depth + 1 < least) for (let k = h; k < n; k++) if ((queue[k] & 12) === 12) return true;
    }
    return false;
  }

  /** Do the chosen locks keep every rule when two hundred games are played, and is each level clearly harder than the last? */
  function sure(memo) {
    for (const c of [5, 6]) for (let t = 0; t < 4; t++) { look(chosen[t], c, 200, memo); if (faults[chosen[t] * 4 + t]) return false; }
    for (let t = 1; t < 4; t++) {
      const [a, b] = [chosen[t - 1], chosen[t]];
      if (fewest[b] < fewest[a] || memo.get(name(b)).open[200] - memo.get(name(a)).open[200] < log2[5] - log2[4]) return false;
    }
    walk(chosen[4]);
    return middle(opening(size[chosen[4]], 200)) <= EASY.effort && !cheats();
  }

  /** Anneal from windows K. Hot moves accept worse kits, cool ones hardly. With eight to sixty games it stops at the first kit
   *  that keeps every rule. */
  function anneal(dice, K, trials, hot, cool, games, memo) {
    const fall = trials ? 1 + R.ln(cool / hot) / trials : 1;
    let now = judge(K, games, Infinity, memo), best = {K: K.slice(), locks: [...chosen], score: now}, heat = hot;
    K = K.slice();
    for (let it = 0; it < trials; it++, heat *= fall) {
      const old = K.slice();
      do {
        const k = dice(6), list = dice(20) ? similar(K[k]) : windows;
        K[k] = list[dice(list.length)];
      } while (!dice(3));
      const s = judge(K, games, now - heat * cold[dice(1024)], memo);
      if (s === Infinity) { K = old; continue; }
      now = s;
      const wrong = games > 7 && games < 64 ? broken(K) : 9;
      tune.watch?.(it, wrong, s, K, memo, games);
      if (!wrong) {
        const good = sure(memo);
        if (good && !tune.watch?.(it, -1, s, K)) return {K: filled(K), locks: [...chosen], score: s, met: it + 1};
        if (!good) tune.watch?.(it, -2, s, K);
        now = judge(K, games, Infinity, memo);
      }
      if (s < best.score) {
        best = {K: K.slice(), locks: [...chosen], score: s};
        best.K = filled(K);
      }
    }
    return best;
  }

  // ---- Kits ---------------------------------------------------------------

  /** Rounds of the search: how many kits take part, trials for each, heat from and to, games for judge. */
  const rounds = [[8, 6000, 3, .3, 0], [6, 6000, 1, .5, 1], ...Array.from({length: 12}, () => [1, 16000, 1.2, .6, 16]), [1, 2500, .25, .08, 200]];

  /** One print from a seed: four graded levels, and under extras the other locks of the same print that play well. */
  function make(seed, {plan = rounds, goals = goalsFor, log} = {}) {
    setGoals(goals);
    const dice = R.random(seed), memo = new Map();
    let field = Array.from({length: plan[0][0]}, () => ({K: Int32Array.from({length: 6}, () => windows[dice(windows.length)])}));
    for (const [count, ...round] of plan) if (!field[0].met || round[3] > 63) {
      const met = field[0].met;
      field = field.slice(0, count).map(one => anneal(dice, one.K, ...round, memo)).sort((a, b) => a.score - b.score);
      if (met) field[0].met = met;
      log?.(field, [...stats]);
    }
    while (field[0].score > 90) field = [anneal(dice, field[0].K, 4000, 3, .3, 1, memo)]; // some level cannot be opened yet
    return dress(seed, field[0].K, field[0].locks);
  }

  /** The kit for windows K with these locks as its levels. The first level lies as printed, and as many levels as possible
   *  have a ring on each side. */
  function dress(seed, K, locks) {
    const away = locks.filter(l => l > 3).length, swap = away < 3, first = locks[4] & 3;
    K = [...K];
    if (swap) [K[3], K[5]] = [K[5], K[3]];
    for (let k = 0; k < 6; k++) if (first >> (k / 3 | 0) & 1) K[k] = turned(K[k]);
    const kit = {kind: "drawers", nx: 2, ny: 3, m: 4, home: [0, 0, 0, 0, 0], seed, gem: 1,
      pulled: [0, 0],
      bars: [0, 3].map(i => ({rules: [0, 1, 2].map(j => cells(K[i + j]))})), opener: null, levels: [], extras: []};
    load(K);
    for (let l = 0; l < 8; l++) for (let h = l + 1 << 10, end = h + sweep(l); h < end; h++) for (const i of [0, 1]) kit.pulled[i] = Math.max(kit.pulled[i], order[h] >> 8 - 2 * i & 3);
    const lock = l => { l ^= first | (swap ? 4 : 0); return {pose: [l & 1, l >> 1], start: [0, l > 3 ? 3 : 0, 0, 0, 0], gem: 1}; };
    const done = new Set();
    const graded = (level, q) => ({...level, depth: q.depth, states: q.states, effort: q.effort, luck: +q.luck.toFixed(4)});
    for (const l of locks) { const level = lock(l), q = measure(kit, level); done.add(q.id); kit.levels.push(graded(level, q)); }
    kit.opener = kit.levels.pop();
    for (let l = 0; l < 8; l++) {
      const level = lock(l), q = measure(kit, level);
      if (!q || done.has(q.id) || q.depth < 8 || q.states < 4 * q.depth || q.live < .7 || q.dull > 4 || q.movers < 2 || q.closing > 1.5 * q.effort || q.luck > .5) continue;
      done.add(q.id);
      kit.extras.push(graded(level, q));
    }
    kit.extras.sort((a, b) => a.effort - b.effort || a.depth - b.depth);
    return kit;
  }

  /** The quick numbers for one level of a kit, as the search sees them: null when it cannot be opened. movers counts the
   *  drawers that give a little at first, gives the stops the ruby drawer moves before it catches, stirs the pulls until it
   *  first moves. luck is the chance that careless pulling opens it within a minute or so. Equal ids play the same. */
  function measure(kit, {pose: [a, b]}, runs = 200) {
    if (a > 1) { a ^= 2; b ^= 2; } // a mirror image plays the same
    const l = a | b << 1, free = (load(kit.bars.flatMap(bar => bar.rules.map(r => r.reduce((w, x, k) => w | x << k, 0)))), sweep(l), lower[0] >> 4), moves = stirs;
    if (open < 0) return null;
    const n = walk(l), depth = open, id = print(0, n);
    aim(n);
    return {depth, states: n, ...quality(n), luck: luck(n, PULLS), effort: middle(opening(n, runs)), closing: middle(closing(n, runs)),
      movers: new Set(by.subarray(0, off[1])).size, gives: free & 2 ? free & 4 ? free & 8 ? 3 : 2 : 1 : 0, stirs: moves, id};
  }

  const api = {why, like: x => { ALIKE = x; }, EASY, alike, ways, pair, same, ease, hard, dress, load, sweep: l => { const n = sweep(l); return [n, open, top, stirs]; }, similar, price, tune, setGoals, anneal, judge, cheats, broken, windows, chosen, size, fewest, make, measure, design: R.design, solve: R.solve, goals: goalsFor, rounds};
  globalThis.CrossedKitDrawers = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
