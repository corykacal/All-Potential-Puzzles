// A seed becomes one printable Flush puzzle with four graded levels.
// Still missing: effort inside the search, a deeper fourth level, tuning. The output format is final.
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
    return library = {list, near, turned};
  }

  // ---- Fast search of one assembly ------------------------------------------

  // Positions live in a 7^4 array with a blocked border, so a slide needs no range check.
  const STEP = [343, 49, 7, 1], place = s => (s[0] + 1) * 343 + (s[1] + 1) * 49 + (s[2] + 1) * 7 + s[3] + 1;
  const ok = new Uint8Array(2401), far = new Int16Array(2401), order = new Int16Array(700), id = new Int16Array(2401);
  const from = new Int32Array(700), to = new Int16Array(12000), by = new Int8Array(12000);
  const bits = Array.from({length: 32}, (_, x) => [0, 1, 2, 3, 4].filter(i => x >> i & 1));
  const HOME = place([2, 2, 2, 2]), ENDS = [];
  for (let k = 0; k < 16; k++) ENDS.push(place([k & 8 ? 4 : 0, k & 4 ? 4 : 0, k & 2 ? 4 : 0, k & 1 ? 4 : 0]));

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
  /** All pushes between the reached positions, as flat lists. */
  function link(n) {
    let e = 0;
    for (let h = 0; h < n; h++) id[order[h]] = h;
    for (let h = 0; h < n; h++) {
      from[h] = e;
      for (let i = 0; i < 4; i++) for (const w of [-STEP[i], STEP[i]]) for (let t = order[h] + w; ok[t]; t += w) { to[e] = id[t]; by[e++] = i; }
    }
    from[n] = e;
  }

  const on = new Uint8Array(700), away = new Int16Array(700), deep = new Uint8Array(700), todo = new Int16Array(700), path = new Int16Array(120), bar = new Int8Array(120);
  /** Same meaning as quality in rules.js, measured on one shortest solution: share of steps with a tempting wrong push, longest run without. */
  function tempt(n, start, dice) {
    const left = h => far[order[h]];
    let s = start, t = 0, q = 0, m = 0;
    on.fill(0, 0, n); away.fill(-1, 0, n); deep.fill(0, 0, n);
    path[0] = s; bar[0] = -1; on[s] = 1;
    while (left(s) > 0) {
      let c = 0, pick = -1;
      for (let e = from[s]; e < from[s + 1]; e++) if (left(to[e]) === left(s) - 1 && dice(++c) === 0) pick = e;
      s = to[pick]; path[++t] = s; bar[t] = by[pick]; on[s] = 1;
    }
    for (let i = 0; i <= t; i++) { away[path[i]] = 0; todo[q++] = path[i]; }
    while (m < q) { const x = todo[m++]; for (let e = from[x]; e < from[x + 1]; e++) if (away[to[e]] < 0) { away[to[e]] = away[x] + 1; todo[q++] = to[e]; } }
    q = m = 0;
    for (let h = 0; h < n; h++) if (away[h] > 2) { deep[h] = 1; todo[q++] = h; }
    while (m < q) { const x = todo[m++]; for (let e = from[x]; e < from[x + 1]; e++) if (!on[to[e]] && !deep[to[e]]) { deep[to[e]] = 1; todo[q++] = to[e]; } }
    let live = 0, run = 0, dull = 0;
    for (let i = 1; i < t; i++) {
      const x = path[i];
      let yes = false;
      for (let e = from[x]; e < from[x + 1] && !yes; e++) yes = by[e] !== bar[i] && !on[to[e]] && deep[to[e]] === 1 && left(to[e]) >= left(x);
      if (yes) { live++; run = 0; } else if (++run > dull) dull = run;
    }
    return {live: t > 1 ? live / (t - 1) : 0, dull};
  }

  // ---- A kit ----------------------------------------------------------------

  const DEFAULTS = {trials: 200000, depth: [10, 18, 28, 40]};

  /** The four windows of pose p. A genome is two windows of bar 1, two of bar 2 with their pocket sides, and the pose of each level. */
  function assembly(g, p) {
    const {list, turned} = windows(), c = turned[p ^ g[4]][g[2]], d = turned[p ^ g[5]][g[3]];
    return p < 2 ? [list[g[0]], list[g[1]], c, d] : [list[g[0]], list[g[1]], d, c];
  }

  /** How far a genome is from four good levels. Every start has all bars at end stops, so each pin begins in a corner. */
  function cost(g, want, dice, report) {
    let sum = 0;
    for (let l = 0; l < 4; l++) {
      const n = spread(...assembly(g, g[6 + l]));
      let gap = Infinity, start = -1;
      for (const s of ENDS) if (far[s] > 0 && Math.abs(far[s] - want[l]) < gap) { gap = Math.abs(far[s] - want[l]); start = s; }
      if (start < 0) { sum += 12 + .3 * Math.abs(far[order[n - 1]] - want[l]); continue; }
      link(n);
      const {live, dull} = tempt(n, id[start], dice);
      sum += .5 * gap + 12 * Math.max(0, .75 - live) + Math.max(0, dull - 3.5) + 3 * Math.max(0, R.ln(4 * far[start] / n));
      if (report) report[l] = STEP.map(w => (start / w | 0) % 7 - 1);
    }
    return sum;
  }

  /** One print with four levels. The same seed and options always give the same kit. */
  function make(seed, options = {}) {
    const {trials, depth} = {...DEFAULTS, ...options}, {list, near, turned} = windows(), dice = R.random(seed), poses = [0, 1, 2, 3];
    for (let i = 3; i; i--) { const j = dice(i + 1); [poses[i], poses[j]] = [poses[j], poses[i]]; }
    let now = [dice(list.length), dice(list.length), dice(list.length), dice(list.length), dice(2), dice(2), ...poses];
    let value = cost(now, depth, dice), best = value, keep = now;
    for (let i = 0; i < trials; i++) {
      const heat = 2 * (1 - i / trials) ** 2 + .05, g = now.slice(), r = dice(60);
      if (r < 2) g[4 + r] ^= 1;
      else if (r < 4) { const a = 6 + dice(4), b = 6 + dice(4); [g[a], g[b]] = [g[b], g[a]]; }
      else { const j = dice(4); g[j] = near[g[j]][dice(near[g[j]].length)]; }
      const x = cost(g, depth, dice);
      if (x <= value - heat * -R.ln((dice(1 << 20) + 1) / (1 << 20)) || x <= value) { now = g; value = x; if (x < best) { best = x; keep = g; } }
    }
    const starts = [], table = w => Array.from({length: 25}, (_, k) => w >> k & 1);
    cost(keep, depth, dice, starts);
    const kit = {kind: "flush", nx: 2, ny: 2, m: M, home: [2, 2, 2, 2], seed,
      bars: [[list[keep[0]], list[keep[1]]], [turned[keep[4]][keep[2]], turned[keep[5]][keep[3]]]].map(pair => ({rules: pair.map(table)})), levels: []};
    for (let l = 0; l < 4; l++) {
      const level = {pose: [0, keep[6 + l]], start: starts[l] || [2, 2, 2, 2]}, d = R.design(kit, level), answer = R.solve(d);
      level.depth = answer.depth; level.states = answer.states; level.effort = R.effort(d)[1];
      kit.levels.push(level);
    }
    kit.levels.sort((a, b) => a.effort - b.effort);
    return kit;
  }

  const api = {make, design: R.design, solve: R.solve, windows, sound};
  globalThis.FlushKit = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
