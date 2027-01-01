// Crossed sliders: rules, poses, shortest solutions and a simulated player.
// One plain script for the browser and Node. It needs nothing else, and it
// uses no clock, no Math.random and no Math.log, so a seed means the same
// puzzle on every machine.
//
// Upper bars 0..nx-1 slide in x. Lower bars 0..ny-1 slide in y and carry one
// pin per window. Every bar stops at 0..m-1. A table r for upper bar i over
// lower bar j is a flat array of m*m zeros and ones, and r[u*m+v] is 1 when
// the pin may stand there with the upper bar at u and the lower bar at v.
// One move is one push of one bar, any distance, ending on a stop.
(() => {
  "use strict";

  // ---- Repeatable numbers -------------------------------------------------

  /** n => a whole number from 0 to n-1. The same seed gives the same list everywhere. */
  function random(seed) {
    let s = seed | 0;
    return n => {
      s = s + 0x6D2B79F5 | 0;
      let t = Math.imul(s ^ s >>> 15, 1 | s);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return Math.floor(((t ^ t >>> 14) >>> 0) / 4294967296 * n);
    };
  }

  /** Natural logarithm from + - * / alone. Browsers may round Math.log differently. */
  function ln(x) {
    let k = 0;
    while (x < .75) { x *= 2; k--; }
    while (x > 1.5) { x /= 2; k++; }
    const t = (x - 1) / (x + 1), q = t * t;
    let sum = 0;
    for (let i = 23; i > 0; i -= 2) sum = sum * q + 1 / i;
    return k * 0.6931471805599453 + 2 * t * sum;
  }

  // ---- Windows ------------------------------------------------------------

  /** Cells that share an edge with each cell of an m by m window. */
  const nextTo = {};
  function neighbours(m) {
    return nextTo[m] ||= Array.from({length: m * m}, (_, k) => {
      const u = k / m | 0, v = k % m, out = [];
      if (u) out.push(k - m);
      if (u < m - 1) out.push(k + m);
      if (v) out.push(k - 1);
      if (v < m - 1) out.push(k + 1);
      return out;
    });
  }

  /** True when every wall reaches the window's edge through shared edges, so the bar is one sturdy piece. */
  function anchored(r, m) {
    const near = neighbours(m), seen = new Uint8Array(m * m), todo = [];
    for (let k = 0; k < m * m; k++) if (!r[k] && near[k].length < 4) { seen[k] = 1; todo.push(k); }
    while (todo.length) for (const n of near[todo.pop()]) if (!r[n] && !seen[n]) { seen[n] = 1; todo.push(n); }
    for (let k = 0; k < m * m; k++) if (!r[k] && !seen[k]) return false;
    return true;
  }

  /** How many times two walls or two openings touch only at a corner. Fewer reads as a cleaner maze. */
  function corners(r, m) {
    let count = 0;
    for (let u = 0; u < m - 1; u++) for (let v = 0; v < m - 1; v++) {
      const a = r[u * m + v], b = r[u * m + v + 1], c = r[u * m + m + v], d = r[u * m + m + v + 1];
      if (a === d && b === c && a !== b) count++;
    }
    return count;
  }

  // ---- Poses --------------------------------------------------------------

  /** One upper bar's windows, front to back order of lower bars, after it is put in the other way.
   *  0 as printed, 1 turned over front to back, 2 turned over end for end, 3 half a turn flat. */
  function pose(rules, p, m) {
    const ny = rules.length;
    return rules.map((_, j) => {
      const from = rules[p > 1 ? ny - 1 - j : j];
      return Array.from({length: m * m}, (_, k) => {
        const u = k / m | 0, v = k % m;
        return from[(p > 1 ? m - 1 - u : u) * m + (p & 1 ? m - 1 - v : v)];
      });
    });
  }

  /** The assembled puzzle for one level of a kit. Solvers read only rule, never pose. */
  function design(kit, level) {
    const l = typeof level === "number" ? kit.levels[level] : level;
    const d = {kind: kit.kind, nx: kit.nx, ny: kit.ny, m: kit.m, home: kit.home.slice(),
      rule: kit.bars.flatMap((bar, i) => pose(bar.rules, l.pose[i], kit.m)),
      pose: l.pose.slice(), start: (l.start || kit.home).slice()};
    if (kit.kind === "drawers") d.gem = l.gem ?? kit.gem;
    return d;
  }

  // ---- Positions ----------------------------------------------------------

  /** Every position as one number in base m, upper bars first, and which of them are legal. */
  function space(d) {
    const n = d.nx + d.ny, step = Array.from({length: n}, (_, i) => d.m ** (n - 1 - i)), size = d.m ** n;
    const ok = new Uint8Array(size).fill(1), at = new Uint8Array(n);
    for (let s = 0; s < size; s++) {
      for (let i = 0; i < n; i++) at[i] = (s / step[i] | 0) % d.m;
      for (let i = 0; i < d.nx && ok[s]; i++) for (let j = 0; j < d.ny; j++)
        if (!d.rule[i * d.ny + j][at[i] * d.m + at[d.nx + j]]) { ok[s] = 0; break; }
    }
    return {n, m: d.m, step, size, ok};
  }
  const code = (g, list) => list.reduce((s, v, i) => s + v * g.step[i], 0);
  const stops = (g, s) => g.step.map(w => (s / w | 0) % g.m);
  const won = (d, list) => d.kind === "drawers" ? list[d.nx + d.gem] === d.m - 1 : list.every((v, i) => v === d.home[i]);

  /** Fewest pushes from the sources to every position. order lists them nearest first. */
  function search(g, sources) {
    const distance = new Int32Array(g.size).fill(-1), from = new Int32Array(g.size).fill(-1), order = [];
    for (const s of sources) if (g.ok[s] && distance[s] < 0) { distance[s] = 0; order.push(s); }
    for (let head = 0; head < order.length; head++) {
      const s = order[head];
      for (let i = 0; i < g.n; i++) {
        const w = g.step[i], at = (s / w | 0) % g.m;
        for (let v = at - 1, t = s - w; v >= 0 && g.ok[t]; v--, t -= w)
          if (distance[t] < 0) { distance[t] = distance[s] + 1; from[t] = s; order.push(t); }
        for (let v = at + 1, t = s + w; v < g.m && g.ok[t]; v++, t += w)
          if (distance[t] < 0) { distance[t] = distance[s] + 1; from[t] = s; order.push(t); }
      }
    }
    return {distance, from, order};
  }

  /** A shortest solution as [bar, from stop, to stop] steps, or null. Lower bars follow the upper ones. */
  function solve(d) {
    const g = space(d), start = code(g, d.start);
    if (!g.ok[start]) return null;
    const found = search(g, [start]), goal = found.order.find(s => won(d, stops(g, s)));
    if (goal === undefined) return null;
    const path = [];
    for (let s = goal; s !== start; s = found.from[s]) {
      const a = stops(g, found.from[s]), b = stops(g, s), i = a.findIndex((v, k) => v !== b[k]);
      path.unshift([i, a[i], b[i]]);
    }
    return {path, depth: path.length, states: found.order.length};
  }

  /** Follow a solution one unit at a time. Returns the last position, or throws where a step is blocked. */
  function replay(d, path) {
    const g = space(d), at = d.start.slice();
    if (!g.ok[code(g, at)]) throw Error("The start is blocked");
    path.forEach(([i, a, b], k) => {
      if (at[i] !== a) throw Error("Step " + (k + 1) + " starts from the wrong stop");
      while (at[i] !== b) {
        at[i] += b > at[i] ? 1 : -1;
        if (!g.ok[code(g, at)]) throw Error("Step " + (k + 1) + " is blocked");
      }
    });
    return at;
  }

  // ---- How it plays -------------------------------------------------------

  /** Every position a player can reach from the start, each with its [position, bar] pushes. */
  function graph(d) {
    const g = space(d), order = search(g, [code(g, d.start)]).order, id = new Int32Array(g.size).fill(-1);
    order.forEach((s, k) => { id[s] = k; });
    const at = order.map(s => stops(g, s)), win = at.map(list => won(d, list));
    const next = order.map((s, k) => {
      const out = [];
      for (let i = 0; i < g.n; i++) for (const e of [-1, 1])
        for (let v = at[k][i] + e, t = s + e * g.step[i]; v >= 0 && v < g.m && g.ok[t]; v += e, t += e * g.step[i]) out.push([id[t], i]);
      return out;
    });
    const left = new Int32Array(order.length).fill(-1), todo = [];
    win.forEach((w, k) => { if (w) { left[k] = 0; todo.push(k); } });
    for (let head = 0; head < todo.length; head++) for (const [t] of next[todo[head]])
      if (left[t] < 0) { left[t] = left[todo[head]] + 1; todo.push(t); }
    // What a player can see of the distance to the goal
    const seen = at.map(list => d.kind === "drawers" ? d.m - 1 - list[d.nx + d.gem]
      : list.reduce((sum, v, i) => sum + Math.abs(v - d.home[i]), 0));
    return {size: order.length, at, next, win, left, seen};
  }

  let noise;
  /** Pushes a simulated person needs. They remember ten positions, look two or
   *  three pushes ahead and sometimes misjudge. Nobody has compared this with
   *  real people, so use it only to put puzzles in order. */
  function play(G, dice, limit = 3000) {
    noise ||= Array.from({length: 1024}, (_, k) => -ln(-ln((k + .5) / 1024)));
    const {next, win, seen} = G, count = new Uint8Array(G.size), memory = [0];
    count[0] = 1;
    const look = (s, last, depth) => {
      if (win[s]) return -5;
      let best = seen[s] + (count[s] ? 3 : 0);
      if (depth) for (const [t, i] of next[s]) if (i !== last) {
        const x = look(t, i, depth - 1) + .3;
        if (x < best) best = x;
      }
      return best;
    };
    let s = 0, last = -1, pushes = 0;
    while (!win[s] && pushes < limit) {
      const depth = 1 + dice(2), other = next[s].filter(x => x[1] !== last);
      let best = Infinity, pick = null;
      for (const x of other.length ? other : next[s]) {
        const value = look(x[0], x[1], depth) + (count[x[0]] ? 3 : 0) - noise[dice(1024)];
        if (value < best) { best = value; pick = x; }
      }
      if (!pick) return limit;
      [s, last] = pick;
      pushes++;
      memory.push(s); count[s]++;
      if (memory.length > 10) count[memory.shift()]--;
    }
    return pushes;
  }

  /** Pushes the simulated person needs: the quickest tenth, the middle and the slowest tenth. */
  function effort(d, runs = 200, seed = 9) {
    const G = graph(d), dice = random(seed), all = Array.from({length: runs}, () => play(G, dice)).sort((a, b) => a - b);
    return [.1, .5, .9].map(p => all[Math.min(runs - 1, Math.floor(p * runs))]);
  }

  /** What makes a solution worth finding, averaged over a few shortest ones.
   *  live: share of steps with a wrong push that leads at least three pushes astray.
   *  dull: longest run of steps without one. counter: steps that look like going backwards. */
  function quality(d, tries = 4, deep = 3) {
    const G = graph(d), {next, left, seen, size} = G, depth = left[0], dice = random(5);
    let live = 0, dull = 0, counter = 0, steps = 0;
    if (depth < 1) return {depth, states: size, live: 0, dull: 0, counter: 0};
    for (let k = 0; k < tries; k++) {
      const path = [0], bar = [-1], on = new Uint8Array(size);
      on[0] = 1;
      for (let s = 0; left[s] > 0;) {
        const good = next[s].filter(x => left[x[0]] === left[s] - 1), pick = good[dice(good.length)];
        if (seen[pick[0]] > seen[s]) counter++;
        s = pick[0]; on[s] = 1; path.push(s); bar.push(pick[1]);
      }
      const away = new Int32Array(size).fill(-1), todo = path.slice();
      for (const s of path) away[s] = 0;
      for (let h = 0; h < todo.length; h++) for (const [t] of next[todo[h]]) if (away[t] < 0) { away[t] = away[todo[h]] + 1; todo.push(t); }
      const part = new Int32Array(size).fill(-1), reach = [];
      for (let i = 0; i < size; i++) if (!on[i] && part[i] < 0) {
        const c = reach.length, list = [i];
        part[i] = c; reach.push(0);
        for (let h = 0; h < list.length; h++) {
          if (away[list[h]] > reach[c]) reach[c] = away[list[h]];
          for (const [t] of next[list[h]]) if (!on[t] && part[t] < 0) { part[t] = c; list.push(t); }
        }
      }
      let run = 0, longest = 0;
      for (let t = 1; t < path.length - 1; t++) {
        const s = path[t];
        steps++;
        if (next[s].some(([u, i]) => i !== bar[t] && !on[u] && left[u] >= left[s] && reach[part[u]] >= deep)) { live++; run = 0; }
        else if (++run > longest) longest = run;
      }
      dull += longest;
    }
    return {depth, states: size, live: steps ? live / steps : 0, dull: dull / tries, counter: counter / tries};
  }

  const api = {random, ln, neighbours, anchored, corners, pose, design, space, code, stops, won, search, solve, replay, graph, play, effort, quality};
  globalThis.CrossedRules = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
