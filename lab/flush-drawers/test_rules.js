"use strict";
// Checks for the shared rules. Run from the repository root:
//   node --test lab/flush-drawers/test_rules.js
const test = require("node:test"), assert = require("node:assert"), R = require("./rules.js");

const bits = s => [...s].map(Number), dice = R.random(7);
const window_ = (m, share) => Array.from({length: m * m}, () => dice(100) < share ? 0 : 1);

/** A design with the home position open. */
function sample(kind, nx, ny, m, share) {
  const mid = kind === "flush" ? (m - 1) / 2 : 0, home = Array(nx + ny).fill(mid);
  const rule = Array.from({length: nx * ny}, () => { const r = window_(m, share); r[mid * m + mid] = 1; return r; });
  return {kind, nx, ny, m, home, rule, pose: Array(nx).fill(0), start: home.slice(), gem: ny - 1};
}

/** A second solver that shares no code with the first. It walks lists of stops with sets of strings. */
function slow(d) {
  const legal = at => { for (let i = 0; i < d.nx; i++) for (let j = 0; j < d.ny; j++) if (!d.rule[i * d.ny + j][at[i] * d.m + at[d.nx + j]]) return false; return true; };
  let edge = [d.start], depth = 0;
  const seen = new Map([[d.start.join(), 0]]);
  while (edge.length) {
    const next = [];
    depth++;
    for (const at of edge) for (let i = 0; i < at.length; i++) for (const e of [1, -1]) {
      const to = at.slice();
      for (to[i] += e; to[i] >= 0 && to[i] < d.m && legal(to); to[i] += e)
        if (!seen.has(to.join())) { seen.set(to.join(), depth); next.push(to.slice()); }
    }
    edge = next;
  }
  return seen;
}

test("the solver agrees with a second solver on 120 random puzzles", () => {
  let solved = 0;
  for (let k = 0; k < 120; k++) {
    const d = [["flush", 2, 2, 5], ["drawers", 2, 2, 4], ["drawers", 3, 2, 3]][k % 3], p = sample(...d, 30), all = slow(p);
    if (p.kind === "flush") p.start = [...all.keys()][all.size - 1].split(",").map(Number);
    const seen = slow(p), wins = [...seen].filter(([s]) => R.won(p, s.split(",").map(Number))).map(x => x[1]), answer = R.solve(p);
    if (!wins.length) { assert.equal(answer, null); continue; }
    solved++;
    assert.equal(answer.depth, Math.min(...wins));
    assert.equal(answer.states, seen.size);
    assert.ok(R.won(p, R.replay(p, answer.path)));
  }
  assert.ok(solved > 40, solved + " solved");
});

test("putting bars in the other way is the same as turning the solid bar", () => {
  const m = 5, rules = [window_(m, 40), window_(m, 40)];
  // Pin positions of every open cell on the bar itself, with x along the bar and y across it
  const holes = list => new Set(list.flatMap((r, j) => r.flatMap((v, k) => v ? [[(j * 2 - 1) * 20 - (k / m | 0) + 2, k % m - 2].join()] : [])));
  const turn = [(x, y) => [x, y], (x, y) => [x, -y], (x, y) => [-x, y], (x, y) => [-x, -y]];
  for (let p = 0; p < 4; p++) {
    const turned = new Set([...holes(rules)].map(s => turn[p](...s.split(",").map(Number)).map(x => x + 0).join()));
    assert.deepEqual([...holes(R.pose(rules, p, m))].sort(), [...turned].sort());
    assert.deepEqual(R.pose(R.pose(rules, p, m), p, m), rules);
  }
  assert.deepEqual(R.pose(R.pose(rules, 1, m), 2, m), R.pose(rules, 3, m));
});

test("walls must reach the edge through shared sides", () => {
  assert.ok(R.anchored(bits("1111110111111111"), 4) === false);
  assert.ok(R.anchored(bits("1011101111111111"), 4));
  assert.ok(R.anchored(bits("0111101111111111"), 4) === false, "a corner does not count");
  assert.equal(R.corners(bits("0110"), 2), 1);
  assert.equal(R.corners(bits("0010"), 2), 0);
});

test("the version 1 puzzles keep their depths and sizes", () => {
  const fs = require("fs"), path = require("path"), home = path.join(__dirname, "../../handoff/flush-drawers/mech");
  if (!fs.existsSync(home)) return;
  for (const [name, depth, states] of [["f1", 45, 228], ["d1", 24, 75], ["d2", 30, 216]]) {
    const d = JSON.parse(fs.readFileSync(path.join(home, name + ".json"), "utf8"));
    d.gem ??= d.ny - 1;
    if (d.kind === "flush") { const g = R.space(d), all = R.search(g, [R.code(g, d.home)]).order; d.start = R.stops(g, all[all.length - 1]); }
    else d.start = d.home.slice();
    const answer = R.solve(d);
    assert.deepEqual([answer.depth, answer.states], [depth, states], name);
  }
});

test("the logarithm is right and the simulated player repeats", () => {
  for (const x of [1e-9, .001, .3, .75, 1, 1.5, 2.7, 1e6]) assert.ok(Math.abs(R.ln(x) - Math.log(x)) < 1e-13 * Math.max(1, Math.abs(Math.log(x))));
  const p = sample("drawers", 2, 2, 4, 20);
  assert.deepEqual(R.effort(p, 30), R.effort(p, 30));
});
