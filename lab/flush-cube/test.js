// Tests for Flush Cube. node lab/flush-cube/test.js
//
// The player here knows the mazes only. It shares no code with the solver it checks, so the two
// can disagree, and for every check there is a case that must fail.
"use strict";
const assert = require("node:assert"), C = require("./cube.js"), M = require("./make.js");

/** May this bar go to this stop in one push? Walks there stop by stop through the mazes. */
function free(d, at, bar, to) {
  const now = at.slice();
  if (to === now[bar]) return false;
  while (now[bar] !== to) {
    now[bar] += Math.sign(to - now[bar]);
    for (let k = 0; k < d.pairs.length; k++) if (!d.rule[k][now[d.pairs[k][0]] * d.m + now[d.pairs[k][1]]]) return false;
  }
  return true;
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
  assert.equal(M.flaws(d), 0);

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
