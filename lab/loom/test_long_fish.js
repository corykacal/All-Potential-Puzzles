// node --test lab/loom/test_long_fish.js
"use strict";
const test = require("node:test"), assert = require("node:assert/strict"), R = require("./rules.js"), L = require("./long_fish.js");

/** Fewest pushes and the limit from the sets of lanes. */
const look = card => { const p = R.weave(card), G = R.graph(p); return {p, G, pushes: G.left[0], limit: 2 * L.sets(p) - 1}; };
/** The card needs exactly this many pushes, that is also the limit, and the solution really gets it out. */
function exact(card, want) {
  const {p, G, pushes, limit} = look(card);
  assert.equal(pushes, want);
  assert.equal(limit, want);
  assert.equal(R.replay(p, R.solve(p, G))[0], p.stops[0] - 1);
}

test("floats in bands of their own need exactly twice the product of their lanes, less one", () => {
  for (const lanes of [[1], [3], [7], [3, 3], [5, 3], [3, 7], [1, 5], [3, 3, 3], [3, 5, 3], [5, 3, 5]])
    for (const gap of [0, 1, 2, 3]) exact(L.nested(lanes, gap), L.nestedPushes(lanes));
});

test("one mouth and one corridor: the way out grows with the rows to the power of the floats", () => {
  const found = {};
  for (const [floats, lanes, gap, blocks = 1] of [[1, 5, 1], [2, 3, 1], [2, 3, 2], [2, 5, 2], [2, 9, 2], [2, 9, 3], [2, 5, 2, 3], [3, 3, 1], [3, 3, 2], [3, 5, 2], [3, 5, 3], [3, 7, 2], [3, 5, 2, 2]]) {
    const card = L.stairs(floats, lanes, gap, blocks), {p, G, pushes, limit} = look(card);
    assert.ok(pushes > L.stairsOver(floats, lanes, blocks) && pushes <= limit, [floats, lanes, gap, blocks, pushes].join(" "));
    assert.equal(R.replay(p, R.solve(p, G))[0], p.stops[0] - 1);
    found[[floats, lanes, gap, blocks]] = pushes;
  }
  assert.deepEqual([[3, 3, 2, 1], [3, 5, 2, 1], [3, 7, 2, 1]].map(k => found[k]), [93, 361, 901]);
});

test("no card needs more pushes than twice its sets of lanes, less one", () => {
  const dice = R.random(4), open = n => Uint8Array.from(R.range(n), () => dice(5) ? 1 : 0);
  let solved = 0;
  for (let n = 0; n < 400; n++) {
    const length = 3 + dice(4), rows = 2 + dice(3), rods = R.range(1 + dice(3)).map(i => i * (1 + dice(2)));
    const {pushes, limit} = look({map: {length, rows, across: open(rows * (length + 1)), down: open((rows - 1) * length)}, rods, start: rods.map(() => dice(rows))});
    assert.ok(pushes <= limit);
    if (pushes > 0) solved++;
  }
  assert.ok(solved > 100, solved + " of 400 cards can be solved");
});

test("this check fails when the folds are not one inside the other", () => {
  const good = L.nested([3, 3]), want = L.nestedPushes([3, 3]);
  const same = {...good, map: L.carve({length: 4, rows: 6}, [0, 3].map(y => [[-1, y], [3, y], [3, y + 1], [0, y + 1], [0, y + 2], [4, y + 2]]))};
  assert.throws(() => exact(same, want));
  assert.equal(look(same).pushes, 7);
});
