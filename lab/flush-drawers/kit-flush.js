// A seed becomes one printable Flush puzzle with four graded levels.
// Still missing: levels 3 and 4 stay near 20 pushes instead of 28 and 40, most seeds miss an effort band, and some seeds end at the same kit.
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
  const BACK = Array.from({length: 32}, (_, x) => (x & 1) << 4 | (x & 2) << 2 | x & 4 | x >> 2 & 2 | x >> 4), ROWS = [0, 5, 10, 15, 20];
  const flipU = w => ROWS.reduce((r, k) => r | (w >> k & 31) << 20 - k, 0), flipV = w => ROWS.reduce((r, k) => r | BACK[w >> k & 31] << k, 0);
  const swap = w => { let r = 0; for (let k = 0; k < 25; k++) if (w >> k & 1) r |= 1 << k % M * M + (k / M | 0); return r; };
  const count = w => { let n = 0; for (; w; w &= w - 1) n++; return n; };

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
  // The 16 starts with every bar at an end stop, then the 64 with one bar half way. Only level 1 may use those, or a hard print would have no easy level.
  const HOME = place([2, 2, 2, 2]), STARTS = [];
  for (let k = 0; k < 16; k++) STARTS.push(place([k & 8 ? 4 : 0, k & 4 ? 4 : 0, k & 2 ? 4 : 0, k & 1 ? 4 : 0]));
  for (let i = 0; i < 4; i++) for (let k = 0; k < 16; k++) { const s = [k & 4 ? 4 : 0, k & 2 ? 4 : 0, k & 1 ? 4 : 0]; s.splice(i, 0, k & 8 ? 3 : 1); STARTS.push(place(s)); }
  const LN = Float64Array.from({length: 1000}, (_, k) => k ? R.ln(k) : 0), LN4 = R.ln(4);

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
    return {live: d > 1 ? live / (d - 1) : 0, dull, count};
  }

  // Turning the whole puzzle, turning one lower bar or exchanging the two lower bars gives the same puzzle again. Image k of every position.
  const IMAGE = Array.from({length: 16}, (_, k) => Int16Array.from({length: 2401}, (_, s) => {
    let [a, b, c, d] = STEP.map(w => (s / w | 0) % 7);
    if (k & 1) [c, d] = [d, c];
    return (a * 343) + (k & 2 ? 6 - b : b) * 49 + (k & 4 ? 6 - c : c) * 7 + (k & 8 ? 6 - d : d);
  }));
  const road = [0, 1, 2, 3].map(() => new Int16Array(700)), size = [0, 0, 0, 0], stamp = new Int32Array(2401);
  let stamps = 0;
  /** How much of the shortest solutions two levels have in common, after the best of these turns. At 1 one level gives the other away. */
  function alike(i, j) {
    const a = road[i], b = road[j], n = size[i], m = size[j];
    let most = 0;
    stamps++;
    for (let x = 0; x < n; x++) stamp[a[x]] = stamps;
    for (const turn of IMAGE) { let c = 0; for (let x = 0; x < m; x++) if (stamp[turn[b[x]]] === stamps) c++; if (c > most) most = c; }
    return most / Math.min(n, m);
  }

  // The player of rules.js, but the look ahead is worked out once for every position and ignores what was seen
  // recently. Values are counted in tenths. A push of value x is taken with weight e^(-x/10), and with much less
  // when it leads to a position seen in the last ten pushes.
  const WEIGHT = new Float64Array(160).fill(148.4131591025766);
  for (let i = 1; i < 160; i++) WEIGHT[i] = WEIGHT[i - 1] * .9048374180359595;
  const STALE = new Float64Array(16).fill(.02); STALE[0] = 1;
  const seen = new Int16Array(700), look = [new Int16Array(2800), new Int16Array(2800)], near = new Int16Array(4);
  const first = new Int32Array(2802), next = new Int16Array(48000), pull = [new Float64Array(48000), new Float64Array(48000)];
  const recent = new Int16Array(10), visits = new Uint8Array(700), sum = new Float64Array(40);
  /**
   * Typical number of pushes of a simulated player, the median of some runs.
   * Gives up with Infinity as soon as the answer is surely outside low to high, and never plays longer than high.
   */
  function guess(n, start, runs, dice, low, high) {
    for (let h = 0; h < n; h++) { const s = order[h]; seen[h] = h ? 10 * (Math.abs((s / 343 | 0) - 3) + Math.abs((s / 49 | 0) % 7 - 3) + Math.abs((s / 7 | 0) % 7 - 3) + Math.abs(s % 7 - 3)) : -50; }
    for (let k = 0; k < 2; k++) for (let h = 0; h < n; h++) {
      for (let i = 0; i < 4; i++) {
        near[i] = 999;
        if (h) for (let e = mark[h * 5 + i]; e < mark[h * 5 + i + 1]; e++) { const x = (k ? look[0][to[e] * 4 + i] : seen[to[e]]) + 3; if (x < near[i]) near[i] = x; }
      }
      for (let l = 0; l < 4; l++) { let x = seen[h]; for (let i = 0; i < 4; i++) if (i !== l && near[i] < x) x = near[i]; look[k][h * 4 + l] = x; }
    }
    // One list of pushes for every position and the bar pushed last. That bar rests, unless nothing else can move.
    let z = 0;
    for (let q = 0; q <= n * 4; q++) {
      const h = q < n * 4 ? q >> 2 : start, a = mark[h * 5], b = mark[h * 5 + 4];
      let c = b, d = b;
      first[q] = z;
      if (q < n * 4) { c = mark[h * 5 + (q & 3)]; d = mark[h * 5 + (q & 3) + 1]; if (d - c === b - a) c = d = b; }
      for (let e = a; e < b; e++) if (e < c || e >= d) { const t = next[z] = to[e] * 4 + by[e]; pull[0][z] = WEIGHT[look[0][t] + 50]; pull[1][z++] = WEIGHT[look[1][t] + 50]; }
    }
    first[n * 4 + 1] = z;
    const took = [], half = runs >> 1;
    let over = 0, under = 0;
    for (let r = 1; r <= runs; r++) {
      let q = n * 4, p = 0, head = 0;
      visits.fill(0, 0, n); recent.fill(699); visits[699] = 9;
      recent[9] = start; visits[start] = 1;
      while (q > 3 && p < high) {
        // One random number decides how far to look ahead and which push to take
        const luck = dice(4294967296), w = pull[luck & 1], a = first[q], m = first[q + 1] - a;
        let all = 0, i = 0;
        for (let k = 0; k < m; k++) sum[k] = all += w[a + k] * STALE[visits[next[a + k] >> 2]];
        const x = luck / 4294967296 * all;
        while (i < m - 1 && sum[i] <= x) i++;
        q = next[a + i]; p++;
        visits[recent[head]]--; visits[recent[head] = q >> 2]++;
        if (++head === 10) head = 0;
      }
      if (q > 3) over++; else if (p < low) under++;
      took.push(q > 3 ? Infinity : p);
      // More than half, or three standard deviations more than half of the games so far
      if (Math.max(over, under) > Math.min(half, r / 2 + 1.5 * Math.sqrt(r))) return Infinity;
    }
    return took.sort((x, y) => x - y)[half];
  }

  // ---- A kit ----------------------------------------------------------------

  const DEFAULTS = {
    // The search in stages: runs, trials per run, heat at the start, levels that are played by the simulated player, games per level.
    // Every stage goes on with the best results of the one before.
    stages: [[1, 40000, 2, 0, 0], [1, 30000, 1, 2, 24], [1, 8000, .5, 4, 40], [1, 1500, .2, 4, 160]],
    finals: 8, // kits tried with the full measures
    depth: [10, 17, 23, 28], effort: [21, 130, 300, 610], // what the four levels aim for
    gap: .7, fit: 4, live: 14, dull: 1.5, idle: .3, same: 8, half: .5, again: 4, looks: 1, taste: .15 // prices
  };
  const chance = Float64Array.from({length: 1024}, (_, k) => -R.ln((k + .5) / 1024));

  /** The four windows of pose p. A genome is two windows of bar 1, two of bar 2 with their pocket sides, the pose of each level and its start. */
  function assembly(g, p) {
    const {list, turned} = windows(), c = turned[p ^ g[4]][g[2]], d = turned[p ^ g[5]][g[3]];
    return p < 2 ? [list[g[0]], list[g[1]], c, d] : [list[g[0]], list[g[1]], d, c];
  }

  // Prices of one level. Deeper is better up to the goal, and a level far too short or too long for its place is worse still.
  const shape = (o, l, depth, states) => o.gap * Math.max(0, o.depth[l] - depth) + 2 * o.gap * Math.max(0, depth - o.depth[l] - 2) + 3 * Math.max(0, LN4 + LN[depth] - LN[states]);
  const choice = (o, live, dull) => o.live * Math.max(0, .76 - live) + o.dull * Math.max(0, dull - 3);
  const play = (o, l, pushes) => o.fit * Math.min(1, Math.max(0, Math.abs(R.ln(pushes / o.effort[l])) - .1));
  // The fast player needs longer than the one in rules.js. This line was fitted on 87 puzzles, its spread is a tenth.
  const real = pushes => .96 * R.ln(pushes) - .03, GROW = [1];
  for (let k = 1; k < 40; k++) GROW[k] = GROW[k - 1] * 1.05;
  const middle = effort => { let m = 1; while (real(m) < R.ln(effort)) m++; return m; };

  /**
   * How far a genome is from four good levels, 0 is perfect. Stops early above limit.
   * Every start has all bars at end stops, so each pin begins in a corner. Level 1 may have one bar half way.
   * The simulated player is slow, so only the first few levels ask for him and only when all else is good.
   */
  function cost(g, o, mess, limit, players, games, luck, report) {
    const starts = [], used = [0, 0, 0, 0];
    let sum = mess[0][g[0]] + mess[1][g[1]] + mess[2][g[2]] + mess[3][g[3]];
    for (let l = 3; l >= 0; l--) {
      const p = g[6 + l], n = spread(...assembly(g, p));
      let least = Infinity, start = -1;
      // The player's wishes may have chosen a start already, otherwise the one with the best depth is taken
      const own = l < players ? g[10 + l] : -1, all = own >= 0 && far[STARTS[own]] > 0 ? own + 1 : l ? 16 : 80;
      for (let k = all === own + 1 ? own : 0; k < all; k++) {
        const s = STARTS[k];
        if (far[s] > 0) { const x = shape(o, l, far[s], n) + (k > 15 ? o.half : 0); if (x < least) { least = x; start = s; } }
      }
      // Without such a start the farthest position has to do, at a price that makes the search leave quickly
      if (start < 0) { start = order[n - 1]; least = 12 + .3 * Math.abs(far[start] - o.depth[l]); }
      starts[l] = start;
      sum += least;
      if (sum > limit) return sum;
      link(n);
      const {live, dull, count: many} = tempt(n, id[start]);
      for (let x = 0; x < many; x++) road[l][x] = order[todo[x]];
      size[l] = many;
      sum += choice(o, live, dull);
      if (sum > limit) return sum;
      note(used, p, n);
    }
    for (let i = 0; i < 4; i++) for (let j = 0; j < i; j++) sum += o.same * Math.max(0, alike(i, j) - .5);
    const now = assembly(g, 0);
    for (let k = 0; k < 4; k++) sum += o.idle * count(now[k] & ~used[k]);
    for (let l = 0; l < players && sum <= limit; l++) {
      const n = spread(...assembly(g, g[6 + l])), goal = o.middle[l];
      // Only games that could still keep the price under the limit are of interest
      const room = Math.min(1.1, .1 + (limit - sum) / o.fit), wide = GROW[Math.ceil(room * 21.4) + 1];
      link(n);
      const pushes = guess(n, id[starts[l]], games, R.random(luck), goal / wide, goal * wide);
      sum += pushes < Infinity ? o.fit * Math.min(1, Math.max(0, Math.abs(real(pushes) - R.ln(o.effort[l])) - .1)) : room < 1.1 ? Infinity : o.fit;
    }
    if (report) { report.starts = starts.map(s => STEP.map(w => (s / w | 0) % 7 - 1)); report.used = used; }
    return sum;
  }
  /** Gives every level the pose and the start that suit it best, by playing all of them. */
  function arrange(g, o, games) {
    const price = [0, 1, 2, 3].map(() => []), best = [0, 1, 2, 3].map(() => []);
    for (let p = 0; p < 4; p++) {
      const n = spread(...assembly(g, p));
      link(n);
      for (let l = 0; l < 4; l++) price[p][l] = 12;
      STARTS.forEach((s, k) => {
        if (far[s] < 1) return;
        const {live, dull} = tempt(n, id[s]), soft = k > 15, half = soft ? o.half : 0;
        // A start with a bar half way is only for level 1 and only worth a short game
        if (soft && shape(o, 0, far[s], n) + choice(o, live, dull) + half >= price[p][0]) return;
        const pushes = guess(n, id[s], games, R.random(k), 0, soft ? 4 * o.middle[0] : 3000);
        for (let l = 0; l < (soft ? 1 : 4); l++) {
          const x = shape(o, l, far[s], n) + choice(o, live, dull) + half + (pushes < Infinity ? o.fit * Math.max(0, Math.abs(real(pushes) - R.ln(o.effort[l])) - .1) : 12);
          if (x < price[p][l]) { price[p][l] = x; best[p][l] = k; }
        }
      });
    }
    let least = Infinity, pick;
    for (let k = 0; k < 256; k++) {
      const a = [k & 3, k >> 2 & 3, k >> 4 & 3, k >> 6], x = price[a[0]][0] + price[a[1]][1] + price[a[2]][2] + price[a[3]][3];
      if (x < least && new Set(a).size === 4) { least = x; pick = a; }
    }
    return [...g.slice(0, 6), ...pick, ...pick.map((p, l) => best[p][l] ?? -1)];
  }
  /** Adds to used, for each window as printed, the openings a pin enters in pose p. Needs spread of that pose. */
  function note(used, p, n) {
    let a = 0, b = 0, c = 0, d = 0;
    for (let h = 0; h < n; h++) { const s = order[h]; a |= CELL[0][s]; b |= CELL[1][s]; c |= CELL[2][s]; d |= CELL[3][s]; }
    // Turning a bar over twice puts it back, so the same turn leads from the level to the print
    if (p & 1) { c = flipV(c); d = flipV(d); }
    if (p & 2) [c, d] = [flipU(d), flipU(c)];
    used[0] |= a; used[1] |= b; used[2] |= c; used[3] |= d;
  }
  /** Fills what no level can reach, except where that would leave a loose piece of wall. */
  function filled(w, used) {
    if (sound(w & used)) return w & used;
    for (let k = 0; k < 25; k++) if (w >> k & 1 && !(used >> k & 1) && sound(w ^ 1 << k)) w ^= 1 << k;
    return w;
  }

  /** The kit of a genome, with the full measures of rules.js, and its price. */
  function build(g, o, mess, limit) {
    const report = {}, table = w => Array.from({length: 25}, (_, k) => w >> k & 1);
    let price = cost(g, {...o, fit: 0}, mess, Infinity, 4, 1, 0, report);
    const rules = assembly(g, 0).map((w, k) => table(filled(w, report.used[k])));
    const bars = [{rules: rules.slice(0, 2)}, {rules: rules.slice(2)}], levels = [];
    for (let l = 0; l < 4; l++) {
      const level = {pose: [0, g[6 + l]], start: report.starts[l]}, d = R.design({nx: 2, ny: 2, m: M, home: [2, 2, 2, 2], bars}, level), q = R.quality(d);
      Object.assign(level, {depth: q.depth, states: q.states, effort: R.effort(d)[1], live: Math.round(q.live * 100) / 100, dull: q.dull});
      price += choice(o, q.live, q.dull) + play(o, l, level.effort);
      if (price > limit) return {price};
      levels.push(level);
    }
    return {price, bars, levels: levels.sort((a, b) => a.effort - b.effort || a.depth - b.depth)};
  }

  /** One print with four levels. The same seed and options always give the same kit. */
  function make(seed, options = {}) {
    const o = {...DEFAULTS, ...options}, {list, mess: clean} = windows(), dice = R.random(seed), poses = [0, 1, 2, 3];
    // Every seed has four clean windows in mind and likes to stay near them, or all seeds would end at the same few kits
    const mess = [0, 1, 2, 3].map(() => {
      let theme = dice(list.length);
      for (let i = 0; i < 4; i++) { const t = dice(list.length); if (clean[t] < clean[theme]) theme = t; }
      return Float64Array.from(list, (w, i) => o.looks * clean[i] + o.taste * count(w ^ list[theme]));
    });
    o.middle = o.effort.map(middle);
    const near = windows().near, finals = [];
    let luck = 0, pool = Array.from({length: o.stages[0][0]}, () => {
      for (let i = 3; i; i--) { const j = dice(i + 1); [poses[i], poses[j]] = [poses[j], poses[i]]; }
      return [dice(list.length), dice(list.length), dice(list.length), dice(list.length), dice(2), dice(2), ...poses, -1, -1, -1, -1];
    });
    for (const [runs, trials, hot, players, games] of o.stages) {
      finals.length = 0;
      pool = pool.slice(0, runs).map(start => {
        let now = players ? arrange(start, o, 100) : start, value = cost(now, o, mess, Infinity, players, games * o.again, luck++), keep = now, least = value;
        for (let i = 0; i < trials; i++) {
          const rest = 1 - i / trials, heat = hot * rest * rest + .05, g = now.slice(), r = dice(60);
          if (r < 2) g[4 + r] ^= 1;
          else if (r < 4) { const a = 6 + dice(4), b = 6 + dice(4); [g[a], g[b], g[a + 4], g[b + 4]] = [g[b], g[a], g[b + 4], g[a + 4]]; }
          else if (r === 4) [g[0], g[1]] = [g[1], g[0]];
          else if (r < 8 && players) { const l = dice(players); g[10 + l] = dice(l ? 17 : 81) - 1; }
          else { const j = dice(4); g[j] = near[g[j]][dice(near[g[j]].length)]; }
          const limit = value + heat * chance[dice(1024)];
          let x = cost(g, o, mess, limit, players, games, luck++);
          // A good result with few games may be luck, so it has to stand a longer test, and only that one is remembered
          if (x <= limit && players) x = cost(g, o, mess, limit, players, games * o.again, luck++);
          if (x > limit) continue;
          now = g; value = x;
          if (x < least) { least = x; keep = g; }
          // Keep the best few for the slow measures
          if ((finals.length < o.finals || x < finals[finals.length - 1].x) && !finals.some(f => f.g.join() === g.join())) {
            finals.push({g, x}); finals.sort((a, b) => a.x - b.x); finals.length = Math.min(finals.length, o.finals);
          }
        }
        return {keep, least};
      }).sort((a, b) => a.least - b.least).map(r => r.keep);
    }
    let found = {price: Infinity};
    for (const f of [...finals, {g: pool[0]}]) { const kit = build(f.g, o, mess, found.price); if (kit.price < found.price) found = kit; }
    return {kind: "flush", nx: 2, ny: 2, m: M, home: [2, 2, 2, 2], seed, options, bars: found.bars, levels: found.levels};
  }

  const api = {make, design: R.design, solve: R.solve, windows, sound, clutter};
  globalThis.FlushKit = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
