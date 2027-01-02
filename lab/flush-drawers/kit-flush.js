// A seed becomes one printable Flush puzzle with four graded levels.
// Still missing: final choice by the full measures, tuning, better stored kits. The output format is final.
//
// One print has two upper bars with two 5 by 5 windows each. Every window is a
// small maze with a round pocket in the middle. Each upper bar fits in four
// ways, and turning the whole puzzle changes nothing, so the two bars make four
// different puzzles: bar 1 stays as printed and bar 2 takes pose 0, 1, 2 or 3.
// Those are the four levels.
//
// Windows are kept as 25-bit masks. Bit u*5+v is 1 where the pin may stand.
(() => {
  "use strict";
  if (typeof require === "function" && !globalThis.CrossedRules) require("./rules.js");
  const R = globalThis.CrossedRules, M = 5, ALL = (1 << 25) - 1;

  // ---- Windows ------------------------------------------------------------

  const open = (w, u, v) => u >= 0 && v >= 0 && u < M && v < M ? w >> (u * M + v) & 1 : 0;
  const LEFT = [0, 1, 2, 3, 4].reduce((s, u) => s | 15 << u * M, 0), RIGHT = LEFT << 1;
  const RIM = Array.from({length: 25}, (_, k) => k).reduce((s, k) => k < 5 || k > 19 || k % 5 === 0 || k % 5 === 4 ? s | 1 << k : s, 0);
  /** Cells of inside that hang together with seed through shared edges. */
  function flood(seed, inside) {
    let a = seed & inside, b;
    do { b = a; a = (a | a << M | a >> M | (a & LEFT) << 1 | (a & RIGHT) >> 1) & ALL & inside; } while (a !== b);
    return a;
  }
  /** One connected maze around the middle, and every wall joined to the rim. Then no two cells meet only at a corner. */
  const sound = w => flood(1 << 12, w) === w && flood(RIM, ~w & ALL) === (~w & ALL);
  const map = (w, f) => { let r = 0; for (let k = 0; k < 25; k++) if (w >> k & 1) r |= 1 << f(k / M | 0, k % M); return r; };
  const flipU = w => map(w, (u, v) => (4 - u) * M + v), flipV = w => map(w, (u, v) => u * M + 4 - v), swap = w => map(w, (u, v) => v * M + u);

  /** Lengths of the straight pieces of the outline, in order. */
  function sides(w) {
    const next = new Map(), out = [];
    for (let u = 0; u < M; u++) for (let v = 0; v < M; v++) if (open(w, u, v)) {
      if (!open(w, u, v - 1)) next.set(u * 6 + v, u * 6 + v + 6);
      if (!open(w, u + 1, v)) next.set(u * 6 + v + 6, u * 6 + v + 7);
      if (!open(w, u, v + 1)) next.set(u * 6 + v + 7, u * 6 + v + 1);
      if (!open(w, u - 1, v)) next.set(u * 6 + v + 1, u * 6 + v);
    }
    const first = next.keys().next().value, steps = [];
    for (let s = first; steps.length < next.size; s = next.get(s)) steps.push(next.get(s) - s);
    const turn = steps.findIndex((d, i) => d !== steps[(i || steps.length) - 1]);
    for (let i = 0; i < steps.length; i++) {
      if (steps[(turn + i) % steps.length] === steps[(turn + i + steps.length - 1) % steps.length]) out[out.length - 1]++; else out.push(1);
    }
    return out;
  }
  /** Small is a clean maze. Counts outline corners and pairs of short sides, which are bumps and staircases. The pocket makes two such pairs itself. */
  function clutter(w) {
    const s = sides(w), bumps = s.filter((x, i) => x === 1 && s[(i + 1) % s.length] === 1).length;
    return .12 * Math.max(0, bumps - 2) + .03 * Math.max(0, s.length - 10);
  }

  let library;
  /** Every sound window whose pocket opens only towards u=1, and for each the ones that differ in one or two cells. */
  function windows() {
    if (library) return library;
    const free = [], list = [], at = new Map();
    for (let k = 0; k < 25; k++) if (![7, 11, 12, 13, 17].includes(k)) free.push(k);
    for (let x = 0; x < 1 << 20; x++) {
      let w = 1 << 12 | 1 << 7;
      for (let i = 0; i < 20; i++) if (x >> i & 1) w |= 1 << free[i];
      if (sound(w)) { at.set(w, list.length); list.push(w); }
    }
    const near = list.map(w => {
      const out = [];
      for (let a = 0; a < 25; a++) {
        if (at.has(w ^ 1 << a)) out.push(at.get(w ^ 1 << a));
        for (let b = a + 1; b < 25; b++) if (at.has(w ^ 1 << a ^ 1 << b)) out.push(at.get(w ^ 1 << a ^ 1 << b));
      }
      return out;
    });
    // The second bar opens towards v=1 or v=3, and the other poses flip it
    const turned = [list.map(swap)];
    turned[1] = turned[0].map(flipV); turned[2] = turned[0].map(flipU); turned[3] = turned[1].map(flipU);
    return library = {list, near, turned, mess: list.map(clutter)};
  }

  // ---- Fast search of one assembly ------------------------------------------

  // Positions live in a 7^4 array with a blocked border, so a slide needs no range check.
  const STEP = [343, 49, 7, 1], place = s => (s[0] + 1) * 343 + (s[1] + 1) * 49 + (s[2] + 1) * 7 + s[3] + 1;
  const ok = new Uint8Array(2401), far = new Int16Array(2401), order = new Int16Array(700), id = new Int16Array(2401);
  const left = new Int16Array(700), mark = new Int32Array(3500), to = new Int16Array(12000), by = new Int8Array(12000);
  const bits = Array.from({length: 32}, (_, x) => [0, 1, 2, 3, 4].filter(i => x >> i & 1));
  const HOME = place([2, 2, 2, 2]), ENDS = [];
  for (let k = 0; k < 16; k++) ENDS.push(place([k & 8 ? 4 : 0, k & 4 ? 4 : 0, k & 2 ? 4 : 0, k & 1 ? 4 : 0]));

  // The cell of each window a position stands on, as a bit: bar 1 over lower bar 1 and 2, then bar 2
  const CELL = [[0, 2], [0, 3], [1, 2], [1, 3]].map(([i, j]) => Int32Array.from({length: 2401}, (_, s) => { const u = (s / STEP[i] | 0) % 7 - 1, v = (s / STEP[j] | 0) % 7 - 1; return u < 0 || v < 0 || u > 4 || v > 4 ? 0 : 1 << u * M + v; }));

  /** Fewest pushes from home to every position. Returns how many positions can be reached. */
  function spread(a, b, c, d) {
    ok.fill(0); far.fill(-1);
    for (let x = 0; x < M; x++) for (let y = 0; y < M; y++) {
      const p = bits[a >> x * M & c >> y * M & 31], q = bits[b >> x * M & d >> y * M & 31], base = (x + 1) * 343 + (y + 1) * 49 + 8;
      for (let i = 0; i < p.length; i++) for (let j = 0; j < q.length; j++) ok[base + p[i] * 7 + q[j]] = 1;
    }
    let head = 0, n = 1;
    far[HOME] = 0; order[0] = HOME;
    while (head < n) {
      const s = order[head++], e = far[s] + 1;
      for (let i = 0; i < 4; i++) {
        const w = STEP[i];
        for (let t = s - w; ok[t]; t -= w) if (far[t] < 0) { far[t] = e; order[n++] = t; }
        for (let t = s + w; ok[t]; t += w) if (far[t] < 0) { far[t] = e; order[n++] = t; }
      }
    }
    return n;
  }
  /**
   * All pushes between the reached positions, as flat lists. Positions are numbered by distance from home, home is 0.
   * The pushes of bar i at position h are to[mark[h*5+i]] up to to[mark[h*5+i+1]].
   */
  function link(n) {
    let e = 0;
    for (let h = 0; h < n; h++) { id[order[h]] = h; left[h] = far[order[h]]; }
    for (let h = 0; h < n; h++) {
      const s = order[h];
      for (let i = 0; i < 4; i++) {
        const w = STEP[i];
        mark[h * 5 + i] = e;
        for (let t = s - w; ok[t]; t -= w) { to[e] = id[t]; by[e++] = i; }
        for (let t = s + w; ok[t]; t += w) { to[e] = id[t]; by[e++] = i; }
      }
      mark[h * 5 + 4] = e;
    }
  }

  const best = new Uint8Array(700), came = new Uint8Array(700), away = new Int16Array(700), deep = new Uint8Array(700), todo = new Int16Array(700), stack = new Int16Array(700);
  /**
   * Same meaning as quality in rules.js, but for all shortest solutions together, so there is no luck in it.
   * live is the share of steps with a tempting wrong push, dull the longest run of steps without.
   */
  function tempt(n, start) {
    const d = left[start];
    let q = 1, m = 0, live = 0, dull = 0, run = 0, i = 1;
    best.fill(0, 0, n); came.fill(0, 0, n); away.fill(-1, 0, n); deep.fill(0, 0, n);
    todo[0] = start; best[start] = 1;
    while (m < q) {
      const x = todo[m++];
      for (let e = mark[x * 5]; e < mark[x * 5 + 4]; e++) { const y = to[e]; if (left[y] === left[x] - 1) { came[y] |= 1 << by[e]; if (!best[y]) { best[y] = 1; todo[q++] = y; } } }
    }
    const count = q;
    for (let k = 0; k < count; k++) away[todo[k]] = 0;
    m = 0;
    while (m < q) { const x = todo[m++]; for (let e = mark[x * 5]; e < mark[x * 5 + 4]; e++) if (away[to[e]] < 0) { away[to[e]] = away[x] + 1; todo[q++] = to[e]; } }
    // A wrong push counts when that part of the maze leads at least three pushes away from every shortest solution
    let top = 0;
    for (let k = q - 1; k >= count && away[todo[k]] > 2; k--) { deep[todo[k]] = 1; stack[top++] = todo[k]; }
    while (top) { const x = stack[--top]; for (let e = mark[x * 5]; e < mark[x * 5 + 4]; e++) { const y = to[e]; if (!best[y] && !deep[y]) { deep[y] = 1; stack[top++] = y; } } }
    for (let l = d - 1; l > 0; l--) {
      let good = 0, all = 0;
      for (; i < count && left[todo[i]] === l; i++) {
        const x = todo[i];
        all++;
        for (let e = mark[x * 5]; e < mark[x * 5 + 4]; e++) { const y = to[e]; if (came[x] !== 1 << by[e] && !best[y] && deep[y] && left[y] >= l) { good++; break; } }
      }
      live += good / all;
      if (good * 2 >= all) run = 0; else if (++run > dull) dull = run;
    }
    return {live: d > 1 ? live / (d - 1) : 0, dull};
  }

  // The player of rules.js, but the look ahead is worked out once for every position and ignores what was seen
  // recently. Values are counted in tenths. A push of value x is taken with weight e^(-x/10).
  const WEIGHT = new Float64Array(160).fill(148.4131591025766);
  for (let i = 1; i < 160; i++) WEIGHT[i] = WEIGHT[i - 1] * .9048374180359595;
  const STALE = .02;
  const seen = new Int16Array(700), look = [new Int16Array(2800), new Int16Array(2800)], pull = [new Float64Array(12000), new Float64Array(12000)];
  const recent = new Int16Array(10), visits = new Uint8Array(700), low = new Int16Array(4);
  /** Typical number of pushes of a simulated player, the median of some runs. */
  function guess(n, start, runs, dice, limit) {
    for (let h = 0; h < n; h++) { const s = order[h]; seen[h] = h ? 10 * (Math.abs((s / 343 | 0) - 3) + Math.abs((s / 49 | 0) % 7 - 3) + Math.abs((s / 7 | 0) % 7 - 3) + Math.abs(s % 7 - 3)) : -50; }
    for (let k = 0; k < 2; k++) for (let h = 0; h < n; h++) {
      for (let i = 0; i < 4; i++) {
        low[i] = 999;
        if (h) for (let e = mark[h * 5 + i]; e < mark[h * 5 + i + 1]; e++) { const x = (k ? look[0][to[e] * 4 + i] : seen[to[e]]) + 3; if (x < low[i]) low[i] = x; }
      }
      for (let l = 0; l < 4; l++) { let x = seen[h]; for (let i = 0; i < 4; i++) if (i !== l && low[i] < x) x = low[i]; look[k][h * 4 + l] = x; }
    }
    for (let k = 0; k < 2; k++) for (let e = mark[n * 5 - 1] - 1; e >= 0; e--) pull[k][e] = WEIGHT[look[k][to[e] * 4 + by[e]] + 50];
    const took = [];
    for (let r = 0; r < runs; r++) {
      let s = start, last = -1, p = 0, head = 0, kept = 1;
      visits.fill(0, 0, n); recent[0] = s; visits[s] = 1;
      while (s && p < limit) {
        const w = pull[dice(2)], a = mark[s * 5], b = mark[s * 5 + 4];
        // The bar just pushed rests, unless nothing else can move. What was seen in the last ten pushes is less attractive.
        let c = b, d = b, all = 0, e;
        if (last >= 0) { c = mark[s * 5 + last]; d = mark[s * 5 + last + 1]; if (c === a && d === b) c = d = b; }
        for (e = a; e < c; e++) all += visits[to[e]] ? w[e] * STALE : w[e];
        for (e = d; e < b; e++) all += visits[to[e]] ? w[e] * STALE : w[e];
        let x = dice(1073741824) / 1073741824 * all;
        for (e = a === c ? d : a; ; ) {
          x -= visits[to[e]] ? w[e] * STALE : w[e];
          if (x < 0) break;
          const next = e + 1 === c ? d : e + 1;
          if (next >= b) break;
          e = next;
        }
        s = to[e]; last = by[e]; p++;
        if (kept === 10) { visits[recent[head]]--; recent[head] = s; head = (head + 1) % 10; } else recent[kept++] = s;
        visits[s]++;
      }
      took.push(p);
    }
    return took.sort((x, y) => x - y)[runs >> 1];
  }

  // ---- A kit ----------------------------------------------------------------

  const DEFAULTS = {trials: 200000, tuning: 20000, runs: 40, depth: [10, 18, 25, 30], effort: [22, 130, 300, 600]};
  const chance = Float64Array.from({length: 1024}, (_, k) => -R.ln((k + .5) / 1024));

  /** The four windows of pose p. A genome is two windows of bar 1, two of bar 2 with their pocket sides, and the pose of each level. */
  function assembly(g, p) {
    const {list, turned} = windows(), c = turned[p ^ g[4]][g[2]], d = turned[p ^ g[5]][g[3]];
    return p < 2 ? [list[g[0]], list[g[1]], c, d] : [list[g[0]], list[g[1]], d, c];
  }

  /**
   * How far a genome is from four good levels, 0 is perfect. Stops early above limit.
   * Every start has all bars at end stops, so each pin begins in a corner.
   */
  function cost(g, o, limit, full, report) {
    const {mess} = windows(), starts = [];
    let sum = mess[g[0]] + mess[g[1]] + mess[g[2]] + mess[g[3]];
    for (let l = 3; l >= 0; l--) {
      const n = spread(...assembly(g, g[6 + l])), want = o.depth[l];
      let gap = Infinity, start = -1;
      for (const s of ENDS) if (far[s] > 0 && Math.abs(far[s] - want) < gap) { gap = Math.abs(far[s] - want); start = s; }
      if (start < 0) { starts[l] = HOME; sum += 12 + .3 * Math.abs(far[order[n - 1]] - want); if (sum > limit) return sum; continue; }
      const depth = far[start];
      sum += .5 * gap + 3 * Math.max(0, R.ln(4 * depth / n));
      if (sum > limit) return sum;
      link(n);
      const {live, dull} = tempt(n, id[start]);
      sum += 14 * Math.max(0, .76 - live) + 1.2 * Math.max(0, dull - 3);
      if (sum > limit) return sum;
      starts[l] = start;
      if (report) report[l] = STEP.map(w => (start / w | 0) % 7 - 1);
    }
    if (full) for (let l = 0; l < 4; l++) {
      const n = spread(...assembly(g, g[6 + l]));
      link(n);
      const pushes = guess(n, id[starts[l]], o.runs, R.random(1), 4 * o.effort[l]);
      // The fast player needs a little longer than the one in rules.js, this line was fitted on 63 puzzles
      sum += 3 * Math.max(0, Math.abs(.134 + .916 * R.ln(pushes) - R.ln(o.effort[l])) - .1);
      if (sum > limit) return sum;
    }
    return sum;
  }

  /** The four windows as printed: bar 1 as it lies, bar 2 in pose 0. */
  const printed = g => assembly(g, 0);
  /** Openings of the printed windows that a pin enters in at least one of the four levels. */
  function visited(g) {
    const all = [0, 0, 0, 0];
    for (let p = 0; p < 4; p++) {
      const n = spread(...assembly(g, p)), here = [0, 0, 0, 0];
      for (let h = 0; h < n; h++) { const s = order[h]; for (let k = 0; k < 4; k++) here[k] |= CELL[k][s]; }
      for (let k = 0; k < 4; k++) {
        // Turning a bar over twice puts it back, so the same turn leads from the level to the print
        const bar2 = k > 1, back = bar2 && p > 1 ? 5 - k : k;
        let w = here[k];
        if (bar2 && p & 1) w = flipV(w);
        if (bar2 && p & 2) w = flipU(w);
        all[back] |= w;
      }
    }
    return all;
  }
  /** Fills what no level can reach, except where that would leave a loose piece of wall. */
  function filled(w, used) {
    if (sound(w & used)) return w & used;
    for (let k = 0; k < 25; k++) if (w >> k & 1 && !(used >> k & 1) && sound(w ^ 1 << k)) w ^= 1 << k;
    return w;
  }

  /** One print with four levels. The same seed and options always give the same kit. */
  function make(seed, options = {}) {
    const o = {...DEFAULTS, ...options}, {list, near} = windows(), dice = R.random(seed), poses = [0, 1, 2, 3];
    for (let i = 3; i; i--) { const j = dice(i + 1); [poses[i], poses[j]] = [poses[j], poses[i]]; }
    let keep = [dice(list.length), dice(list.length), dice(list.length), dice(list.length), dice(2), dice(2), ...poses];
    for (const full of [false, true]) {
      const trials = full ? o.tuning : o.trials, hot = full ? 1 : 3;
      let now = keep, value = cost(now, o, Infinity, full), least = value;
      for (let i = 0; i < trials; i++) {
        const heat = hot * (1 - i / trials) ** 2 + .05, g = now.slice(), r = dice(60);
        if (r < 2) g[4 + r] ^= 1;
        else if (r === 2) { const a = 6 + dice(4), b = 6 + dice(4); [g[a], g[b]] = [g[b], g[a]]; }
        else if (r === 3) [g[0], g[1]] = [g[1], g[0]];
        else { const j = dice(4); g[j] = near[g[j]][dice(near[g[j]].length)]; }
        const limit = value + heat * chance[dice(1024)], x = cost(g, o, limit, full);
        if (x <= limit) { now = g; value = x; if (x < least) { least = x; keep = g; } }
      }
      if (o.log) o.log(full, least, keep);
    }
    const starts = [], used = visited(keep), table = w => Array.from({length: 25}, (_, k) => w >> k & 1);
    cost(keep, o, Infinity, false, starts);
    const rules = printed(keep).map((w, k) => table(filled(w, used[k])));
    const kit = {kind: "flush", nx: 2, ny: 2, m: M, home: [2, 2, 2, 2], seed, options, bars: [{rules: rules.slice(0, 2)}, {rules: rules.slice(2)}], levels: []};
    for (let l = 0; l < 4; l++) {
      const level = {pose: [0, keep[6 + l]], start: starts[l] || [2, 2, 2, 2]}, d = R.design(kit, level), answer = R.solve(d);
      level.depth = answer.depth; level.states = answer.states; level.effort = R.effort(d)[1];
      kit.levels.push(level);
    }
    kit.levels.sort((a, b) => a.effort - b.effort);
    return kit;
  }

  const api = {make, design: R.design, solve: R.solve, windows, sound, clutter, inside: {spread, link, tempt, guess, cost, assembly, far, order, id, ENDS, STEP, DEFAULTS, mark}};
  globalThis.FlushKit = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
