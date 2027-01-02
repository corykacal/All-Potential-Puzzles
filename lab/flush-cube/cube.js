// Flush Cube: plates along x, y and z that hold each other, solved when the block is a cube.
//
// A design is {n, m, home, pairs, lanes}. Every bar stops at 0..m-1 and home is
// the stop where it is flat. pairs[k] = [a, b] are two bars that touch: bar a
// has lanes cut into it and bar b carries the peg that runs in them. The peg is
// in cell (i, j) when bar a is at stop i and bar b at stop j. lanes[k].u[i * m + j]
// is 1 when a lane leads from cell (i, j) to (i + 1, j), lanes[k].v when one
// leads to (i, j + 1). One move is one push of one bar, any distance, ending on
// a stop. Nothing here uses a clock or Math.random, so a seed means the same
// puzzle everywhere.
"use strict";
const R = require("../flush-drawers/rules.js");

/** Which bars touch. Bars are listed x, y, z. With two mazes the y plate stays plain. */
const LAYOUT = {
  two: {n: 3, pairs: [[0, 1], [2, 0]]},
  three: {n: 3, pairs: [[0, 1], [1, 2], [2, 0]]},
};

/** Every position as one number in base m, first bar most significant. out[i][s] says whether
 *  bar i can go one stop further out from position s. */
function space(d) {
  const {n, m} = d, step = Array.from({length: n}, (_, i) => m ** (n - 1 - i)), size = m ** n;
  const out = step.map(w => Uint8Array.from({length: size}, (_, s) => +((s / w | 0) % m < m - 1)));
  d.pairs.forEach(([a, b], k) => {
    const {u, v} = d.lanes[k], p = step[a], q = step[b];
    for (let s = 0; s < size; s++) {
      const c = (s / p | 0) % m * m + (s / q | 0) % m;
      if (!u[c]) out[a][s] = 0;
      if (!v[c]) out[b][s] = 0;
    }
  });
  return {n, m, step, size, out};
}
const code = (g, list) => list.reduce((s, v, i) => s + v * g.step[i], 0);
const stops = (g, s) => g.step.map(w => (s / w | 0) % g.m);

/** All positions within reach of home, home first and the farthest last, with every push as
 *  [position, bar]. left counts the pushes to home, seen how far the bars are from flat. */
function graph(d) {
  const g = space(d), home = code(g, d.home), id = new Int32Array(g.size).fill(-1), order = [], left = [], next = [];
  id[home] = 0; order.push(home); left.push(0);
  for (let h = 0; h < order.length; h++) {
    const s = order[h], out = [];
    for (let i = 0; i < g.n; i++) {
      const w = g.step[i], free = g.out[i], reach = [];
      for (let t = s - w, v = (s / w | 0) % g.m; v > 0 && free[t]; v--, t -= w) reach.push(t);
      for (let t = s; free[t];) reach.push(t += w);
      for (const t of reach) {
        if (id[t] < 0) { id[t] = order.length; order.push(t); left.push(left[h] + 1); }
        out.push([id[t], i]);
      }
    }
    next.push(out);
  }
  const at = order.map(s => stops(g, s));
  const seen = at.map(list => list.reduce((sum, v, i) => sum + Math.abs(v - d.home[i]), 0));
  return {n: g.n, size: order.length, at, next, left, seen, win: at.map((_, k) => k === 0), depth: left[left.length - 1]};
}
const find = (G, list) => { const key = list.join(); return G.at.findIndex(x => x.join() === key); };

/** A shortest solution from a position, as [bar, from stop, to stop] steps. */
function solve(d, start = d.start, G = graph(d)) {
  let s = find(G, start);
  if (s < 0) return null;
  const path = [];
  while (G.left[s]) {
    const [t, i] = G.next[s].find(x => G.left[x[0]] === G.left[s] - 1);
    path.push([i, G.at[s][i], G.at[t][i]]);
    s = t;
  }
  return path;
}

/** Follow a solution one unit at a time. Returns the last position, or throws where a step is blocked. */
function replay(d, start, path) {
  const g = space(d), at = start.slice();
  path.forEach(([i, a, b], k) => {
    if (at[i] !== a) throw Error("Step " + (k + 1) + " starts from the wrong stop");
    while (at[i] !== b) {
      const e = b > at[i] ? 1 : -1, low = at.map((v, j) => j === i && e < 0 ? v - 1 : v);
      if (!g.out[i][code(g, low)]) throw Error("Step " + (k + 1) + " is blocked");
      at[i] += e;
    }
  });
  return at;
}

// ---- Scrambling and pushing in, worked out exactly instead of sampled -------

/** Scramble by hand: from the cube, push anything except the bar you just pushed (unless
 *  nothing else moves). Returns the chance of each position after that many pushes. */
function scramble(G, pushes) {
  const {n, size, next} = G, wide = n + 1;
  let now = new Float64Array(size * wide);
  now[n] = 1; // the last slot means that no bar was pushed yet
  const ways = next.map(all => Array.from({length: wide}, (_, last) => {
    const other = all.filter(x => x[1] !== last);
    return other.length ? other : all;
  }));
  for (let k = 0; k < pushes; k++) {
    const then = new Float64Array(size * wide);
    for (let s = 0; s < size; s++) for (let last = 0; last < wide; last++) {
      const p = now[s * wide + last], out = ways[s][last];
      if (!p) continue;
      if (!out.length) then[s * wide + last] += p;
      else for (const [t, i] of out) then[t * wide + i] += p / out.length;
    }
    now = then;
  }
  return Float64Array.from({length: size}, (_, s) => now.subarray(s * wide, s * wide + wide).reduce((a, b) => a + b, 0));
}

/** The same after endless scrambling that picks any push at all: pushes can be undone, so each
 *  position comes up as often as it has pushes. Quick to work out, so the maker uses this one. */
function settled(G) {
  const all = G.next.reduce((sum, out) => sum + out.length, 0);
  return Float64Array.from(G.next, out => out.length / all);
}

/** What pushing only inwards can do from every position. Such a push always makes less stick out,
 *  so going through the positions in that order settles every sequence exactly, without trials.
 *  any: some sequence of inward pushes, each of any length, closes the cube.
 *  full: some order closes it with every bar pushed as far in as it goes.
 *  luck: the chance to close it with random inward pushes until none is left. */
function inward(G) {
  const any = new Uint8Array(G.size), full = new Uint8Array(G.size), luck = new Float64Array(G.size);
  for (const s of Array.from({length: G.size}, (_, k) => k).sort((a, b) => G.seen[a] - G.seen[b])) {
    if (G.win[s]) { any[s] = full[s] = luck[s] = 1; continue; }
    const ways = G.next[s].filter(x => G.seen[x[0]] < G.seen[s]), end = Array(G.n).fill(-1);
    for (const [t, i] of ways) {
      any[s] |= any[t]; luck[s] += luck[t] / ways.length;
      if (end[i] < 0 || G.seen[t] < G.seen[end[i]]) end[i] = t;
    }
    for (const t of end) if (t >= 0) full[s] |= full[t];
  }
  return {any, full, luck};
}
/** The three shares of the scrambles in `chance` that pushing inwards closes. */
function blind(G, chance, I = inward(G)) {
  const share = list => chance.reduce((sum, p, s) => sum + p * list[s], 0);
  return {any: share(I.any), full: share(I.full), luck: share(I.luck)};
}

/** The value that a share p of the chances stays at or below. */
function quantile(values, chance, p) {
  const order = Array.from(values.keys()).sort((a, b) => values[a] - values[b]);
  let sum = 0;
  for (const s of order) if ((sum += chance[s]) >= p - 1e-9) return values[s];
  return values[order[order.length - 1]];
}

// ---- How it plays ---------------------------------------------------------------

/** The same positions with another one first, because the simulated player starts at number 0. */
function from(G, s) {
  const to = k => k === 0 ? s : k === s ? 0 : k, all = k => G.next[k].map(([t, i]) => [to(t), i]);
  return {size: G.size, next: G.left.map((_, k) => all(to(k))), win: G.win.map((_, k) => G.win[to(k)]), seen: G.seen.map((_, k) => G.seen[to(k)])};
}
/** Pushes the simulated person of rules.js needs from a position: quickest tenth, middle, slowest tenth. */
function effort(G, s, runs = 200, seed = 9) {
  const V = from(G, s), dice = R.random(seed), all = Array.from({length: runs}, () => R.play(V, dice)).sort((a, b) => a - b);
  return [.1, .5, .9].map(p => all[Math.min(runs - 1, Math.floor(p * runs))]);
}

/** What makes the way home worth finding, averaged over a few shortest ones, as in rules.js.
 *  live: share of steps with a wrong push that leads at least three pushes astray.
 *  dull: longest run of steps without one. counter: steps that move a bar away from flat. */
function quality(G, start = G.size - 1, tries = 4, deep = 3) {
  const {next, left, seen, size} = G, dice = R.random(5);
  let live = 0, dull = 0, counter = 0, steps = 0;
  for (let k = 0; k < tries && left[start] > 0; k++) {
    const path = [start], bar = [-1], on = new Uint8Array(size);
    on[start] = 1;
    for (let s = start; left[s] > 0;) {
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
  return {live: steps ? live / steps : 0, dull: dull / tries, counter: counter / tries};
}

/** How many straight lanes it takes to draw one maze. A calm maze needs few. */
function strokes({u, v}, m) {
  let n = 0;
  for (let i = 0; i < m; i++) for (let j = 0; j < m; j++) {
    if (u[i * m + j] && !(i && u[(i - 1) * m + j])) n++;
    if (v[i * m + j] && !(j && v[i * m + j - 1])) n++;
  }
  return n;
}

/** The numbers we compare designs with. mixed: pushes back to the cube after a hand scramble of
 *  20 and of 60 pushes, as [easy tenth, middle, hard tenth]. blind: the shares of those scrambles
 *  that pushing inwards closes, see above. effort: from the start and from a typical scramble. */
function measure(d, runs = 200) {
  const G = graph(d), start = d.start ? find(G, d.start) : G.size - 1, mixed = {}, blinds = {};
  for (const k of [20, 60]) {
    const chance = scramble(G, k);
    mixed[k] = [.1, .5, .9].map(p => quantile(G.left, chance, p));
    blinds[k] = blind(G, chance);
  }
  const typical = G.left.findIndex(x => x === mixed[60][1]);
  return {depth: G.left[start], states: G.size, mixed, blind: blinds, ...quality(G, start),
    effort: effort(G, start, runs), typical: effort(G, typical, runs),
    strokes: d.lanes.map(l => strokes(l, d.m))};
}

module.exports = {R, LAYOUT, space, code, stops, graph, find, solve, replay, scramble, settled, inward, blind, quantile, from, effort, quality, strokes, measure};
