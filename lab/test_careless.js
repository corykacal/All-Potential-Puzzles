// Checks careless.js against cases worked out by hand and against the laws of research/puzzles/careless_play.md.
// Still missing: the sampled players of Drawers and Landslide, and Loom and Flush Cube.
// Run from the repository root: node --test lab/test_careless.js
// A computer can check the numbers only. Whether people fiddle like these players, only people can show.
"use strict";
const test = require("node:test"), assert = require("node:assert/strict");
const A = require("./careless.js"), {random} = require("./flush-drawers/rules.js");

const near = (x, y, what, slack = 1e-7) => assert.ok(Math.abs(x - y) <= slack * Math.max(1, Math.abs(y)), `${what}: ${x}, not ${y}`);
/** A puzzle from a list of pairs of positions that one move joins. Every move can be undone. */
function puzzle(pairs, start, goal) {
  const next = new Map(), add = (a, b) => (next.get(a) || next.set(a, []).get(a)).push(b);
  for (const [a, b] of pairs) { add(a, b); add(b, a); }
  return A.chart({start, goal: s => s === goal, moves: s => next.get(s)});
}
const path = (from, L, names = i => from + i) => Array.from({length: L}, (_, i) => [names(i), names(i + 1)]);
const mean = (c, habit = {}) => A.mean(A.walk(c, habit)).mean[0];

test("a corridor of three moves, worked out by hand", () => {
  // From the closed end the first move is forced, then one of two moves goes on: 1/4 is out after 3 moves.
  // Two more moves allow one step back, at the end (1/2 1/2 1/2) or in the middle (1/2 1/2 1/2 1/2).
  const c = puzzle(path(0, 3), 0, 3), w = A.walk(c);
  assert.deepEqual(A.within(w, [2, 3, 4, 5]), [0, 1 / 4, 1 / 4, 1 / 4 + 1 / 8 + 1 / 16]);
  near(mean(c), 9, "mean");
  near(mean(c, {back: "step"}), 3, "mean without going straight back");
  assert.equal(A.everywhere(w, 5)[0], 7 / 16);
});

test("one wrong turn for ever, worked out by hand", () => {
  const c = A.chart({start: "start", goal: s => s === "out", moves: s => s === "start" ? ["out", "pit"] : []}), m = A.mean(A.walk(c));
  assert.deepEqual([m.mean[0], m.ever[0]], [Infinity, 1 / 2]);
  near(A.mean(A.guided(c)).mean[0], 1, "the guided player never enters the pit");
});

test("the player who half sees the way, worked out by hand", () => {
  // Two moves from the way out there is one move. One move from it the weights are 1 + 25 and 1.
  // So h1 = 1 + h2 / 27 and h2 = 1 + h1, which gives h2 = 27 / 13.
  near(A.mean(A.guided(puzzle(path(0, 2), 0, 2))).mean[0], 27 / 13, "mean");
  // Without a bonus the walk picks any neighbour, and a large bonus makes it straight.
  near(A.mean(A.guided(puzzle(path(0, 6), 0, 6), 0)).mean[0], 36, "no bonus");
  near(A.mean(A.guided(puzzle(path(0, 6), 0, 6), 1e12)).mean[0], 6, "endless bonus");
});

/** A connected room with positions first, first + 1 and so on: a random tree with some moves added. */
function room(dice, first, size, more) {
  const pairs = [], has = new Set(), add = (a, b) => { const k = Math.min(a, b) * 1e4 + Math.max(a, b); if (a !== b && !has.has(k)) { has.add(k); pairs.push([a, b]); } };
  for (let i = 1; i < size; i++) add(first + i, first + dice(i));
  for (let i = 0; i < more; i++) add(first + dice(size), first + dice(size));
  return pairs;
}
/** The voltage at every position when one unit of current enters at s and leaves at z: by elimination, not with the tool. */
function voltage(pairs, s, z) {
  const ids = [...new Set(pairs.flat())].filter(v => v !== z), at = new Map(ids.map((v, i) => [v, i])), n = ids.length;
  const M = ids.map((v, i) => { const r = new Float64Array(n + 1); r[n] = v === s ? 1 : 0; return r; });
  for (const [a, b] of pairs) for (const [x, y] of [[a, b], [b, a]]) if (x !== z) { M[at.get(x)][at.get(x)]++; if (y !== z) M[at.get(x)][at.get(y)]--; }
  for (let i = 0; i < n; i++) {
    let p = i; for (let j = i; j < n; j++) if (Math.abs(M[j][i]) > Math.abs(M[p][i])) p = j;
    [M[i], M[p]] = [M[p], M[i]];
    for (let j = 0; j < n; j++) if (j !== i && M[j][i]) { const f = M[j][i] / M[i][i]; for (let k = i; k <= n; k++) M[j][k] -= f * M[i][k]; }
  }
  return v => v === z ? 0 : M[at.get(v)][n] / M[at.get(v)][at.get(v)];
}

test("the laws of the note on random mazes: voltages, passages, dead ends", () => {
  const dice = random(11);
  for (let k = 0; k < 40; k++) {
    // Two rooms that share position 100: the start 0 is in the first, the goal 999 hangs on the second.
    const size = 3 + dice(12), join = dice(size), before = room(dice, 0, size, dice(10)).map(p => p.map(v => v === join ? 100 : v));
    const after = room(dice, 100, 2 + dice(12), dice(10)), z = 101, start = join === 0 ? 100 : 0, all = [...before, ...after], V = voltage(all, start, z), h = mean(puzzle(all, start, z)), edges = all.length;
    near(h, all.reduce((sum, [a, b]) => sum + V(a) + V(b), 0), "the mean is the sum of the voltages at both ends of every pair");
    assert.ok(h <= 2 * edges * V(start) + 1e-6);
    // A passage of L moves where the rooms meet, at the start and in front of the goal.
    const L = 1 + dice(9), at = (pairs, v, far) => [...pairs, ...path(0, L, i => i === 0 ? v : i === L ? far : 2000 + i)];
    const middle = [...at(before, 100, 3000), ...after.map(p => p.map(v => v === 100 ? 3000 : v))], R = V(100);
    near(mean(puzzle(middle, start, z)) - h, L * L + 2 * L * (before.length + R), "passage in the middle");
    near(mean(puzzle(at(all, start, 3000), 3000, z)) - h, L * L + 2 * L * V(start), "passage at the start");
    near(mean(puzzle(at(all, z, 3000), start, 3000)) - h, L * L + 2 * L * edges, "passage in front of the goal");
    // A dead end, here a room with moves of its own, at any position.
    const hang = [...new Set(all.flat())].filter(v => v !== z)[dice(new Set(all.flat()).size - 1)], dead = room(dice, 5000, 2 + dice(6), dice(5));
    near(mean(puzzle([...all, ...dead.map(p => p.map(v => v === 5000 ? hang : v))], start, z)) - h, 2 * dead.length * V(hang), "dead end");
  }
});

test("the bound on the chance within N moves", () => {
  // All positions of a room, weighted by their moves, in front of a passage of L moves that ends at the goal.
  const dice = random(5); let close = 0;
  for (let k = 0; k < 30; k++) {
    const pairs = room(dice, 0, 4 + dice(30), dice(60)), L = 1 + dice(8), c = puzzle([...pairs, ...path(0, L, i => i === 0 ? 0 : 900 + i)], 0, 900 + L);
    const inside = Array.from(c.at.keys()).filter(v => c.at[v] < 900), w = A.walk(c, {}, inside), load = inside.map(v => c.off[v + 1] - c.off[v]), sum = load.reduce((a, b) => a + b, 0);
    assert.equal(sum, 2 * pairs.length + 1);
    for (const N of [5, 20, 100, 400]) {
      const chance = A.everywhere(w, N).reduce((s, p, i) => s + p * load[i] / sum, 0), bound = N / (L * sum);
      assert.ok(chance <= bound + 1e-12, `${chance} is above ${bound}`);
      if (L > 1 && N > 20 && bound < .5) close = Math.max(close, chance / bound);
    }
  }
  assert.ok(close > .7, `the bound is never close: ${close}`);
});
