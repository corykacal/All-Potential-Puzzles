// Flush Cube: bars along x, y and z that hold each other, solved when the block is a cube.
// Still missing: the printed parts, tuned examples and the written verdict.
//
// A design is {n, m, home, pairs, rule}. Every bar stops at 0..m-1 and home is
// the stop where it is flat. pairs[k] = [a, b] are two bars that touch: bar a
// has a maze in its side and bar b carries the pin in it. rule[k][u * m + v] is
// 1 when the pin may stand there with bar a at stop u and bar b at stop v.
// One move is one push of one bar, any distance, ending on a stop. Nothing here
// uses a clock or Math.random, so a seed means the same puzzle everywhere.
"use strict";
const R = require("../flush-drawers/rules.js");

/** Which bars touch. three: one bar per direction. six: two per direction.
 *  Bars are listed x, y, z (three) or x, x, y, y, z, z (six). In both, the maze
 *  of each pair lies in a face of the cube, where the player can see it. */
const LAYOUT = {
  three: {n: 3, pairs: [[0, 1], [1, 2], [2, 0]]},
  six: {n: 6, pairs: [0, 1].flatMap(i => [0, 1].flatMap(j => [[i, 4 + j], [2 + i, j], [4 + i, 2 + j]]))},
};

/** Every position as one number in base m, first bar most significant, and which are legal. */
function space(d) {
  const {n, m} = d, step = Array.from({length: n}, (_, i) => m ** (n - 1 - i)), size = m ** n;
  const ok = new Uint8Array(size).fill(1);
  d.pairs.forEach(([a, b], k) => {
    const r = d.rule[k], p = step[a], q = step[b];
    for (let s = 0; s < size; s++) if (!r[(s / p | 0) % m * m + (s / q | 0) % m]) ok[s] = 0;
  });
  return {n, m, step, size, ok};
}
const code = (g, list) => list.reduce((s, v, i) => s + v * g.step[i], 0);
const stops = (g, s) => g.step.map(w => (s / w | 0) % g.m);

/** All positions within reach of home, home first, with every push as [position, bar]. */
function graph(d) {
  const g = space(d), home = code(g, d.home), id = new Int32Array(g.size).fill(-1), order = [], left = [], next = [];
  if (!g.ok[home]) return null;
  id[home] = 0; order.push(home); left.push(0);
  for (let h = 0; h < order.length; h++) {
    const s = order[h], out = [];
    for (let i = 0; i < g.n; i++) {
      const w = g.step[i], at = (s / w | 0) % g.m;
      for (const e of [-1, 1]) for (let v = at + e, t = s + e * w; v >= 0 && v < g.m && g.ok[t]; v += e, t += e * w) {
        if (id[t] < 0) { id[t] = order.length; order.push(t); left.push(left[h] + 1); }
        out.push([id[t], i]);
      }
    }
    next.push(out);
  }
  const at = order.map(s => stops(g, s));
  const seen = at.map(list => list.reduce((sum, v, i) => sum + Math.abs(v - d.home[i]), 0));
  return {size: order.length, at, next, left, seen, win: at.map((_, k) => k === 0), depth: left[left.length - 1]};
}

/** A shortest solution from a position, as [bar, from stop, to stop] steps. */
function solve(d, start, G = graph(d)) {
  const key = start.join();
  let s = G.at.findIndex(list => list.join() === key);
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

const middle = (list, p = .5) => list.slice().sort((a, b) => a - b)[Math.min(list.length - 1, Math.floor(p * list.length))];

/** Scramble by hand: push something, never the same bar twice in a row. Returns the position reached. */
function scramble(G, dice, pushes) {
  let s = 0, last = -1;
  for (let k = 0; k < pushes; k++) {
    const all = G.next[s], other = all.filter(x => x[1] !== last), from = other.length ? other : all;
    if (!from.length) break;
    [s, last] = from[dice(from.length)];
  }
  return s;
}

/** Push whatever moves inwards, always as far as it helps. Returns the pushes used,
 *  or -1 when stuck. With kicks, a stuck player makes one random push and goes on. */
function greedy(G, dice, s, kicks = false, limit = 5000) {
  for (let k = 0; k < limit; k++) {
    if (G.win[s]) return k;
    const inward = G.next[s].filter(x => G.seen[x[0]] < G.seen[s]);
    if (!inward.length && !kicks) return -1;
    const from = inward.length ? inward : G.next[s];
    s = from[dice(from.length)][0];
  }
  return limit;
}

/** Push anything, never the same bar twice in a row, until it happens to be solved. */
function blind(G, dice, s, limit = 20000) {
  let last = -1;
  for (let k = 0; k < limit; k++) {
    if (G.win[s]) return k;
    const other = G.next[s].filter(x => x[1] !== last), from = other.length ? other : G.next[s];
    [s, last] = from[dice(from.length)];
  }
  return limit;
}

/** The numbers we compare designs with. Starts are hand scrambles of the given length. */
function measure(d, {pushes = 40, runs = 400, seed = 7} = {}) {
  const G = graph(d), dice = R.random(seed), starts = Array.from({length: runs}, () => scramble(G, dice, pushes));
  const away = starts.map(s => G.left[s]);
  const tries = starts.map(s => greedy(G, dice, s)), kicked = starts.map(s => greedy(G, dice, s, true));
  return {
    depth: G.depth, states: G.size,
    scrambled: [.1, .5, .9].map(p => middle(away, p)),
    greedy: tries.filter((x, k) => x >= 0 && away[k]).length / Math.max(1, away.filter(x => x).length),
    kicked: middle(kicked), blind: middle(starts.map(s => blind(G, dice, s))),
  };
}

module.exports = {R, LAYOUT, space, code, stops, graph, solve, replay, scramble, greedy, blind, measure, middle};
