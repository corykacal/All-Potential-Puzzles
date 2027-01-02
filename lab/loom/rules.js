// Loom: a maze card slides under a few beads on cross rods. Each bead can only move
// across, the card only along, and a pin under each bead stands in the maze. Goal: get
// the card out at the other side. Rules, shortest solutions and measures.
(() => {
  "use strict";
  const Crossed = typeof require === "function" ? require("../flush-drawers/rules.js") : globalThis.CrossedRules;
  const range = n => Array.from({length: n}, (_, i) => i);

  // ---- A card -------------------------------------------------------------
  // card = {map, rods}. The map is drawn with one line per row and one line
  // between rows:
  //     -o-o o-      "-" joins two columns. The first and last one are openings in the
  //       | |        card's edges. The left edge goes in first.
  //      o-o-o       "|" joins two rows.
  // rods lists how many columns behind the first bead each bead stands, such as [0, 2, 4].

  /** A map as zeros and ones: across[row*(length+1)+edge] and down[row*length+column]. */
  function roads(map) {
    const length = map[0].length - 1 >> 1, rows = map.length + 1 >> 1;
    return {length, rows,
      across: Uint8Array.from(range(rows * (length + 1)), k => map[2 * (k / (length + 1) | 0)][2 * (k % (length + 1))] === "-" ? 1 : 0),
      down: Uint8Array.from(range((rows - 1) * length), k => map[2 * (k / length | 0) + 1][2 * (k % length) + 1] === "|" ? 1 : 0)};
  }
  /** The way back from lists to a drawing. */
  function draw({length, rows, across, down}) {
    return range(2 * rows - 1).map(r => r % 2
      ? range(length).map(c => " " + (down[(r >> 1) * length + c] ? "|" : " ")).join("") + " "
      : range(length + 1).map(e => (across[(r >> 1) * (length + 1) + e] ? "-" : " ") + (e < length ? "o" : "")).join(""));
  }

  /** The card as slider 0 and the beads as sliders 1 and up. At stop 0 the card is fully out on
   *  the entry side. Bead i is over column c - 1 - rods[i]. Beside the card a bead could go anywhere,
   *  but it has to come in by its opening, so the model leaves it there and counts no push for it.
   *  lock: a latch has dropped in behind the card at this stop. The card starts there and never goes back past it. */
  function weave({map, rods, start, lock = 0}) {
    const {length, rows, across, down} = map.across ? map : roads(map), last = length + Math.max(...rods) + 1;
    // Beads wait in front of the first opening unless the card says otherwise
    const door = Math.max(0, range(rows).findIndex(r => across[r * (length + 1)]));
    return {stops: [last + 1, ...rods.map(() => rows)], start: [lock, ...(start || rods.map(() => door))],
      won: list => list[0] === last, far: list => last - list[0],
      // May the card go from stop c to c+1 while bead i is on this row? May bead i go from this row to the next?
      pass: (c, i, row) => { const edge = c - rods[i]; return c >= lock && (edge < 0 || edge > length || across[row * (length + 1) + edge] === 1); },
      turn: (c, i, row) => { const at = c - 1 - rods[i]; return at >= 0 && at < length && down[row * length + at] === 1; }};
  }

  // ---- Positions ----------------------------------------------------------
  // A puzzle is {stops, start, won, far} with either pass and turn (a card) or rules,
  // a list of {a, b, t}: sliders a and b may stand at stops u and v when t[u*stops[b]+v] is 1.

  /** Every position as one number. free holds two bits per slider: can it step down, can it step up? */
  function space(p) {
    const {stops} = p, n = stops.length, step = Array(n).fill(1);
    // Two bits each in a 32-bit number
    if (n > 16) throw Error("At most 16 sliders");
    for (let i = n - 2; i >= 0; i--) step[i] = step[i + 1] * stops[i + 1];
    const size = step[0] * stops[0], ok = new Uint8Array(size).fill(1), free = new Uint32Array(size);
    const at = (s, i) => (s / step[i] | 0) % stops[i];
    if (p.rules) {
      for (const {a, b, t} of p.rules) for (let s = 0; s < size; s++) if (!t[at(s, a) * stops[b] + at(s, b)]) ok[s] = 0;
      for (let s = 0; s < size; s++) if (ok[s]) for (let i = 0; i < n; i++) {
        const v = at(s, i);
        if (v && ok[s - step[i]]) free[s] |= 1 << 2 * i;
        if (v < stops[i] - 1 && ok[s + step[i]]) free[s] |= 2 << 2 * i;
      }
    } else for (let s = 0; s < size; s++) {
      const c = s / step[0] | 0;
      let go = c < stops[0] - 1;
      for (let i = 1; i < n; i++) {
        const v = at(s, i);
        if (go && !p.pass(c, i - 1, v)) go = false;
        if (v < stops[i] - 1 && p.turn(c, i - 1, v)) { free[s] |= 2 << 2 * i; free[s + step[i]] |= 1 << 2 * i; }
      }
      if (go) { free[s] |= 2; free[s + step[0]] |= 1; }
    }
    return {n, step, size, ok, free, stops};
  }
  const code = (g, list) => list.reduce((s, v, i) => s + v * g.step[i], 0);
  const read = (g, s) => g.step.map((w, i) => (s / w | 0) % g.stops[i]);

  /** Every position a player can reach, each with its [position, slider] pushes. One push moves one
   *  slider any distance and ends on a stop. Same form as in flush-drawers. */
  function graph(p, g = space(p)) {
    const id = new Int32Array(g.size).fill(-1), order = [code(g, p.start)], next = [];
    if (!g.ok[order[0]]) throw Error("The start is blocked");
    id[order[0]] = 0;
    for (let h = 0; h < order.length; h++) {
      const out = [];
      for (let i = 0; i < g.n; i++) for (const e of [0, 1]) {
        const w = e ? g.step[i] : -g.step[i], bit = 1 << 2 * i + e;
        for (let s = order[h]; g.free[s] & bit;) {
          s += w;
          if (id[s] < 0) { id[s] = order.length; order.push(s); }
          out.push([id[s], i]);
        }
      }
      next.push(out);
    }
    const at = order.map(s => read(g, s)), win = at.map(p.won), left = new Int32Array(order.length).fill(-1), todo = [];
    win.forEach((w, k) => { if (w) { left[k] = 0; todo.push(k); } });
    for (let h = 0; h < todo.length; h++) for (const [t] of next[todo[h]]) if (left[t] < 0) { left[t] = left[todo[h]] + 1; todo.push(t); }
    return {size: order.length, at, next, win, left, seen: at.map(p.far || (() => 0))};
  }

  /** Ways to load a card so that the latch shuts it in for good: the rows of the beads in each of them.
   *  Before the latch drops every move can be taken back, and so can every move after it. Only the
   *  step into the lock is one-way, so it is enough to look at the positions right after that step. */
  function traps(card) {
    const shut = space(weave(card)), from = weave({...card, lock: 0}), open = space(from), w = open.step[0], {lock} = card;
    const flood = (g, todo, limit) => {
      const on = new Uint8Array(g.size);
      for (const s of todo) on[s] = 1;
      for (let h = 0; h < todo.length; h++) for (let i = 0; i < g.n; i++) for (const e of [0, 1]) if (g.free[todo[h]] >> 2 * i + e & 1) {
        const t = todo[h] + (e ? g.step[i] : -g.step[i]);
        if (t < limit && !on[t]) { on[t] = 1; todo.push(t); }
      }
      return on;
    };
    const safe = flood(shut, range(w).map(k => shut.size - w + k), shut.size), load = flood(open, [code(open, from.start)], lock * w);
    return range(w).filter(k => load[(lock - 1) * w + k] && open.free[(lock - 1) * w + k] & 2 && !safe[lock * w + k]).map(k => read(open, k).slice(1));
  }

  /** A shortest solution as [slider, from stop, to stop] pushes, or null. */
  function solve(p, G = graph(p)) {
    if (G.left[0] < 0) return null;
    const path = [];
    for (let s = 0; G.left[s] > 0;) {
      const [t, i] = G.next[s].find(x => G.left[x[0]] === G.left[s] - 1);
      path.push([i, G.at[s][i], G.at[t][i]]);
      s = t;
    }
    return path;
  }

  /** Follow pushes one step at a time. Returns the last position, or throws where a step is blocked. */
  function replay(p, path) {
    const g = space(p), at = p.start.slice();
    path.forEach(([i, from, to], k) => {
      if (at[i] !== from) throw Error("Step " + (k + 1) + " starts from the wrong stop");
      while (at[i] !== to) {
        const e = to > at[i] ? 1 : 0;
        if (!(g.free[code(g, at)] & 1 << 2 * i + e)) throw Error("Step " + (k + 1) + " is blocked");
        at[i] += e ? 1 : -1;
      }
    });
    return at;
  }

  // ---- How it plays ---------------------------------------------------------

  /** Pushes the simulated person of flush-drawers needs: the quickest tenth, the middle, the slowest tenth. */
  function effort(G, runs = 200, seed = 9) {
    const dice = Crossed.random(seed), all = Array.from({length: runs}, () => Crossed.play(G, dice)).sort((a, b) => a - b);
    return [.1, .5, .9].map(p => all[Math.min(runs - 1, Math.floor(p * runs))]);
  }

  /** The measures of flush-drawers, taken from a graph. They average a few shortest solutions.
   *  live: share of steps with a wrong push that leads at least three pushes astray.
   *  dull: longest run of steps without one. counter: steps that look like going backwards. */
  function quality(G, tries = 4, deep = 3) {
    const {next, left, seen, size} = G, depth = left[0], dice = Crossed.random(5);
    let live = 0, dull = 0, counter = 0, steps = 0;
    if (depth < 1) return {depth, states: size, live: 0, dull: 0, counter: 0};
    for (let k = 0; k < tries; k++) {
      const path = [0], last = [-1], on = new Uint8Array(size);
      on[0] = 1;
      for (let s = 0; left[s] > 0;) {
        const good = next[s].filter(x => left[x[0]] === left[s] - 1), pick = good[dice(good.length)];
        if (seen[pick[0]] > seen[s]) counter++;
        s = pick[0]; on[s] = 1; path.push(s); last.push(pick[1]);
      }
      const away = new Int32Array(size).fill(-1), todo = path.slice(), part = new Int32Array(size).fill(-1), reach = [];
      for (const s of path) away[s] = 0;
      for (let h = 0; h < todo.length; h++) for (const [t] of next[todo[h]]) if (away[t] < 0) { away[t] = away[todo[h]] + 1; todo.push(t); }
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
        steps++;
        if (next[path[t]].some(([u, i]) => i !== last[t] && !on[u] && left[u] >= left[path[t]] && reach[part[u]] >= deep)) { live++; run = 0; }
        else if (++run > longest) longest = run;
      }
      dull += longest;
    }
    return {depth, states: size, live: steps ? live / steps : 0, dull: dull / tries, counter: counter / tries};
  }

  const api = {range, roads, draw, weave, space, code, read, graph, traps, solve, replay, effort, quality, random: Crossed.random, play: Crossed.play};
  globalThis.LoomRules = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
