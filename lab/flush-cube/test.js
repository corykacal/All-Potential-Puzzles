// Tests for Flush Cube. node lab/flush-cube/test.js
//
// The player here knows the mazes only. It shares no code with the solver it checks, so the two
// can disagree, and for every check there is a case that must fail.
"use strict";
const assert = require("node:assert"), C = require("./cube.js"), M = require("./make.js");

/** The lanes of maze k as a set of steps between cells, each written in both directions. */
const steps = new Map();
function lanes(d, k) {
  const L = d.lanes[k];
  if (!steps.has(L)) {
    const set = new Set(), both = (a, b) => set.add(a + ">" + b).add(b + ">" + a);
    for (let i = 0; i < d.m; i++) for (let j = 0; j < d.m; j++) {
      if (L.u[i * d.m + j]) both([i, j], [i + 1, j]);
      if (L.v[i * d.m + j]) both([i, j], [i, j + 1]);
    }
    steps.set(L, set);
  }
  return steps.get(L);
}
/** May this plate go to this stop in one push? Walks there stop by stop. In every maze that the
 *  plate takes part in, as the plate with the lanes or as the one with the peg, a lane must lead on. */
function free(d, at, bar, to) {
  if (to === at[bar]) return false;
  for (let now = at; now[bar] !== to;) {
    const next = now.map((v, i) => i === bar ? v + Math.sign(to - v) : v);
    if (d.pairs.some(([a, b], k) => (a === bar || b === bar) && !lanes(d, k).has([now[a], now[b]] + ">" + [next[a], next[b]]))) return false;
    now = next;
  }
  return true;
}
/** Is this maze one tree that holds the home cell? Then it cuts no loose piece out of the plate. */
function tree(d, k) {
  const set = lanes(d, k), seen = new Set(["0,0"]);
  for (const at of seen) for (const step of set) if (step.startsWith(at + ">")) seen.add(step.split(">")[1]);
  const cells = new Set([...set].map(step => step.split(">")[0]));
  return [...cells].every(c => seen.has(c)) && set.size / 2 === seen.size - 1;
}
const pushes = (d, at) => at.flatMap((_, bar) => Array.from({length: d.m}, (_, to) => [bar, to]).filter(([b, to]) => free(d, at, b, to)));
const after = (at, [bar, to]) => at.map((v, i) => i === bar ? to : v);

/** Every position by flooding from the cube, with its pushes back to it. */
function flood(d) {
  const left = new Map([[d.home.join(), 0]]), todo = [d.home];
  for (const at of todo) for (const p of pushes(d, at)) {
    const next = after(at, p), key = next.join();
    if (!left.has(key)) { left.set(key, left.get(at.join()) + 1); todo.push(next); }
  }
  return left;
}
/** Push random bars inwards, sometimes as far as they go, until none moves. Did the cube close? */
function shove(d, at, dice, far) {
  for (;;) {
    const ways = pushes(d, at).filter(([b, to]) => to < at[b]);
    if (!ways.length) return at.every(v => v === 0);
    const pick = ways[dice(ways.length)][0], own = ways.filter(([b]) => b === pick);
    at = after(at, far ? own.reduce((x, y) => x[1] < y[1] ? x : y) : own[dice(own.length)]);
  }
}

const TRIES = 40, COUNT = 60;
for (const [level, goal] of M.LEVELS.entries()) {
  const d = M.make(goal, 1), G = C.graph(d), left = flood(d), dice = C.R.random(77 + level);
  assert.equal(left.size, G.size);
  G.at.forEach((at, s) => assert.equal(left.get(at.join()), G.left[s]));
  const path = C.solve(d);
  assert.equal(path.length, left.get(d.start.join()));
  assert.deepEqual(path.reduce((at, [bar, from, to]) => {
    assert(at[bar] === from && free(d, at, bar, to));
    return after(at, [bar, to]);
  }, d.start), d.home);
  assert(d.lanes.every((_, k) => tree(d, k)));
  assert(!tree({...d, m: 2, lanes: [{u: [1, 1, 0, 0], v: [1, 0, 1, 0]}]}, 0)); // a ring must not pass

  // Nobody closes a handed out scramble by pushing inwards. On scrambles that were not filtered
  // the same player must win now and then, about as often as the exact sum says.
  const kept = M.scrambles(d, 5, COUNT), all = M.scrambles(d, 6, 400, 60, true), won = [0, 0];
  for (const at of [d.start, ...kept.list]) for (let k = 0; k < TRIES; k++) for (const far of [0, 1]) assert(!shove(d, at, dice, far));
  for (const at of all.list) for (let k = 0; k < TRIES; k++) won[k % 2] += shove(d, at, dice, k % 2);
  const rate = won.map(x => x / (all.list.length * TRIES / 2)), exact = C.blind(G, C.scramble(G, 60));
  assert(rate[0] > 0 && rate[1] > 0 && rate[1] <= exact.any + .06);
  console.log(`level ${level}: ${G.size} positions, ${path.length} pushes, inward pushes close ${(100 * exact.any).toFixed(0)}% of hand scrambles` +
    ` (trials: ${rate.map(x => (100 * x).toFixed(0)).join("% and ")}%), 0 of ${kept.list.length + 1} handed out`);
}
console.log("all good");
