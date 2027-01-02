// node --test lab/loom/test.js
"use strict";
const test = require("node:test"), assert = require("node:assert/strict"), R = require("./rules.js"), C = require("./classics.js");

// A 6 by 6 level with one car per lane, found by search.
const level = {side: 6, cars: [[0, 2, 2, 0], [0, 0, 2, 0], [0, 4, 2, 2], [1, 0, 2, 4], [1, 2, 3, 1], [1, 4, 3, 2]]
  .map(([down, lane, length, at]) => ({down: !!down, lane, length, at}))};

test("one bar per ring has the same position graph as Chinese rings", () => {
  for (let n = 1; n <= 6; n++) assert.equal(C.compare(C.rings(n), C.ringsGraph(n)), "", n + " rings");
});

test("one card has the same position graph as the Tower of Hanoi with neighbour moves", () => {
  for (const n of [2, 3, 4, 5]) for (const shift of [0, 1, 2]) {
    const original = C.hanoiGraph(n);
    assert.equal(original.size, 3 ** n + 2);
    assert.equal(C.compare(C.hanoi(n, shift), original), "", n + " discs, rods " + shift + " columns apart");
  }
});

test("one bar per car has the same position graph as a sliding block level", () => {
  const p = C.cars(level);
  assert.equal(C.compare(p, C.carsGraph(level)), "");
  assert.equal(R.graph(p).left[0], 12);
});

test("beads at any distances get through exactly the maps that one bead gets through", () => {
  const dice = R.random(3), count = {through: 0, stuck: 0};
  for (let k = 0; k < 600; k++) {
    const rows = 2 + dice(4), length = 3 + dice(6), density = 4 + dice(4), rods = [0];
    while (rods.length < 2 + dice(3)) rods.push(rods.at(-1) + dice(4));
    const map = {rows, length, across: Uint8Array.from({length: rows * (length + 1)}, () => +(dice(10) < density)),
      down: Uint8Array.from({length: (rows - 1) * length}, () => +(dice(10) < density))};
    for (const edge of [0, length]) { const door = dice(rows); for (let r = 0; r < rows; r++) map.across[r * (length + 1) + edge] = +(r === door); }
    const alone = R.graph(R.weave({map, rods: [0]})).left[0] >= 0, all = R.graph(R.weave({map, rods})).left[0] >= 0;
    assert.equal(all, alone, R.draw(map).join("\n") + "\n" + rods);
    count[alone ? "through" : "stuck"]++;
  }
  assert.ok(count.through > 100 && count.stuck > 100, JSON.stringify(count));
});

test("solutions replay one stop at a time", () => {
  for (const p of [C.rings(4), C.hanoi(4), C.cars(level)]) {
    const path = R.solve(p);
    assert.ok(p.won(R.replay(p, path)));
    assert.equal(path.length, R.graph(p).left[0]);
  }
});

test("a single wrong cell is noticed", () => {
  // Every cell of the four ring tables, flipped one at a time. Some cells can never be reached, so a few flips change nothing.
  let caught = 0, silent = 0;
  const count = C.rings(4).rules.length;
  for (let r = 0; r < count; r++) for (let k = 0; k < 16; k++) {
    const p = C.rings(4);
    p.rules[r].t[k] ^= 1;
    let verdict;
    try { verdict = C.compare(p, C.ringsGraph(4)); } catch (e) { verdict = e.message; }
    verdict ? caught++ : silent++;
  }
  assert.deepEqual([caught, silent], [53, 11]);
  // Opening the crossing of ring 2 for every stop of ring 1 is the clearest mistake
  const p = C.rings(3);
  for (let v = 0; v < 4; v++) p.rules[0].t[4 + v] = 1;
  assert.notEqual(C.compare(p, C.ringsGraph(3)), "");
});
