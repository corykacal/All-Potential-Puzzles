"use strict";
// Checks for the Flush generator and the stored kits. Run from the repository root:
//   node --test lab/flush-drawers/test_kit_flush.js
// Everything here is checked in the model. How a maze feels and how long a person needs, only a print can show.
const test = require("node:test"), assert = require("node:assert/strict");
const K = require("./kit-flush.js"), kits = require("./kits-flush.json"), R = globalThis.CrossedRules;

// ---- A second solver. It reads the printed windows and turns the bar itself, and shares no code with rules.js ----

/** May the pin of lower bar j stand at stop v when upper bar i is at stop u? The bar is turned, not the table. */
const free = (kit, level, i, j, u, v) => {
  const p = level.pose[i], end = p === 2 || p === 3, over = p === 1 || p === 3;
  return kit.bars[i].rules[end ? 1 - j : j][(end ? 4 - u : u) * 5 + (over ? 4 - v : v)] === 1;
};
const legal = (kit, level, at) => [0, 1].every(i => [0, 1].every(j => free(kit, level, i, j, at[i], at[2 + j])));
/** Every position the start leads to, with its fewest pushes. */
function walk(kit, level) {
  const seen = new Map([[level.start.join(""), 0]]);
  for (const [key, steps] of seen) for (let b = 0; b < 4; b++) for (const e of [1, -1]) {
    const to = [...key].map(Number);
    for (to[b] += e; to[b] >= 0 && to[b] < 5 && legal(kit, level, to); to[b] += e) if (!seen.has(to.join(""))) seen.set(to.join(""), steps + 1);
  }
  return seen;
}

// ---- Printing rules, also written again from scratch ----

const AROUND = [[1, 0], [-1, 0], [0, 1], [0, -1]];
/** What is wrong with one window. Cells outside the 5 by 5 field are the solid rim. */
function faults(rule, along) {
  const at = (u, v) => u < 0 || v < 0 || u > 4 || v > 4 ? 0 : rule[u * 5 + v], out = [];
  const spread = (list, value) => {
    const got = new Set(list.map(String));
    for (const k of got) { const [u, v] = k.split(",").map(Number); for (const [a, b] of AROUND) { const x = u + a, y = v + b; if (x >= -1 && y >= -1 && x < 6 && y < 6 && at(x, y) === value) got.add([x, y].join()); } }
    return got;
  };
  const walls = spread([[-1, -1]], 0), paths = spread([[2, 2]], 1);
  for (let u = 0; u < 5; u++) for (let v = 0; v < 5; v++) if (!(at(u, v) ? paths : walls).has([u, v].join())) out.push((at(u, v) ? "cut off opening " : "loose wall ") + u + v);
  for (let u = 0; u < 4; u++) for (let v = 0; v < 4; v++) if (at(u, v) === at(u + 1, v + 1) && at(u + 1, v) === at(u, v + 1) && at(u, v) !== at(u + 1, v)) out.push("corner contact " + u + v);
  const doors = AROUND.filter(([a, b]) => at(2 + a, 2 + b));
  if (at(2, 2) !== 1 || doors.length !== 1 || !doors[0][along]) out.push("pocket");
  return out;
}

const levels = kits.flatMap(kit => kit.levels.map((level, l) => ({kit, level, name: `seed ${kit.seed} level ${l + 1}`})));

test("every stored level has the stated shortest solution, and a second solver agrees", () => {
  assert.ok(kits.length > 0);
  for (const {kit, level, name} of levels) {
    const answer = K.solve(K.design(kit, level)), seen = walk(kit, level);
    assert.equal(answer.depth, level.depth, name);
    assert.equal(answer.states, level.states, name);
    assert.equal(seen.get("2222"), level.depth, name);
    assert.equal(seen.size, level.states, name);
    // Replay the answer here, one stop at a time
    const at = level.start.slice();
    for (const [b, from, to] of answer.path) {
      assert.equal(at[b], from, name);
      while (at[b] !== to) { at[b] += Math.sign(to - at[b]); assert.ok(legal(kit, level, at), name + " is blocked"); }
    }
    assert.deepEqual(at, [2, 2, 2, 2], name);
  }
});

test("every window can be printed and every opening is used", () => {
  for (const kit of kits) {
    const used = kit.bars.map(b => b.rules.map(() => new Set()));
    for (const level of kit.levels) for (const key of walk(kit, level).keys()) {
      const at = [...key].map(Number);
      for (let i = 0; i < 2; i++) for (let j = 0; j < 2; j++) {
        const p = level.pose[i], end = p === 2 || p === 3, over = p === 1 || p === 3;
        used[i][end ? 1 - j : j].add((end ? 4 - at[i] : at[i]) * 5 + (over ? 4 - at[2 + j] : at[2 + j]));
      }
    }
    kit.bars.forEach((bar, i) => bar.rules.forEach((rule, j) => {
      assert.deepEqual(faults(rule, i), [], `seed ${kit.seed} bar ${i + 1} window ${j + 1}`);
      assert.equal(used[i][j].size, rule.reduce((s, x) => s + x), `seed ${kit.seed} bar ${i + 1} window ${j + 1} has an opening nobody can reach`);
    }));
  }
});

test("every level starts as a clear mess, offers real choices and is harder than the one before", () => {
  // Typical pushes of the simulated player. A tenth outside is allowed.
  const band = [[15, 30], [100, 170], [220, 400], [500, 750]];
  for (const {kit, level, name} of levels) {
    const l = kit.levels.indexOf(level), d = K.design(kit, level), q = R.quality(d);
    // All bars at end stops. Only the first level may have one bar half way, and nothing starts at home.
    assert.ok(level.start.every(x => x >= 0 && x < 5 && x !== 2) && level.start.filter(x => x % 4).length <= (l ? 0 : 1), name + " start");
    assert.ok(q.live >= .695 && q.dull <= 4, `${name} has too few tempting steps`);
    assert.deepEqual([level.live, level.dull], [Math.round(q.live * 100) / 100, q.dull], name);
    assert.equal(R.effort(d)[1], level.effort, name);
    assert.ok(level.effort >= band[l][0] * .9 && level.effort <= band[l][1] * 1.1, `${name} takes ${level.effort} pushes`);
  }
});

/** The positions on any shortest solution of a level. */
function road(kit, level) {
  const there = walk(kit, level), back = walk(kit, {...level, start: [2, 2, 2, 2]});
  return [...there].filter(([key, steps]) => steps + back.get(key) === level.depth).map(([key]) => [...key].map(Number));
}
/**
 * The largest share of the shorter road that the other one passes too. The same puzzle looks different when it is
 * turned or mirrored, so this tries the lower bars in both orders and three of the four bars both ways round.
 */
function alike(a, b) {
  const at = new Set(a.map(x => x.join("")));
  return Math.max(...Array.from({length: 16}, (_, k) => b.filter(([p, q, r, s]) => {
    if (k & 1) [r, s] = [s, r];
    return at.has([p, k & 2 ? 4 - q : q, k & 4 ? 4 - r : r, k & 8 ? 4 - s : s].join(""));
  }).length)) / Math.min(a.length, b.length);
}
test("no level gives the solution of another one away", () => {
  for (const kit of kits) {
    assert.equal(new Set(kit.levels.map(l => l.pose.join())).size, 4);
    assert.ok(kit.levels.every(l => l.pose[0] === 0));
    const roads = kit.levels.map(level => road(kit, level));
    for (let i = 0; i < 4; i++) for (let j = 0; j < i; j++) assert.ok(alike(roads[i], roads[j]) <= .75, `seed ${kit.seed} levels ${j + 1} and ${i + 1} are too much alike`);
  }
});

test("a seed always gives the same kit, and a stored kit can be made again", () => {
  const quick = {stages: [[2, 1500, 2, 0, 0], [1, 1000, 1, 2, 16], [1, 300, .5, 4, 24]], finals: 2};
  assert.deepEqual(K.make(11, quick), K.make(11, quick));
  assert.notDeepEqual(K.make(11, quick).bars, K.make(12, quick).bars);
  assert.deepEqual(K.make(kits[0].seed, kits[0].options), kits[0]);
});

test("the checks notice a bad kit", () => {
  const bad = structuredClone(kits[0]), rule = bad.bars[0].rules[0], mask = r => r.reduce((s, x, k) => s | x << k, 0);
  assert.ok(K.sound(mask(rule)));
  // A wall in the middle of an opened field is loose, and a second door spoils the pocket
  rule.fill(1); rule[6] = 0;
  assert.ok(faults(rule, 0).includes("loose wall 11") && faults(rule, 0).includes("pocket"));
  assert.ok(!K.sound(mask(rule)));
  // A solution with one push left out no longer fits
  const d = K.design(kits[0], kits[0].levels[1]), path = K.solve(d).path;
  assert.throws(() => R.replay(d, path.filter((_, k) => k !== 1)));
  // A level that is only another one mirrored, with its lower bars exchanged, is found out
  const way = road(kits[0], kits[0].levels[3]);
  assert.equal(alike(way, way.map(([p, q, r, s]) => [p, 4 - q, 4 - s, r])), 1);
  // Closing the only door of a pocket leaves nothing to solve
  const shut = structuredClone(kits[0]);
  shut.bars[0].rules[0][7] = shut.bars[0].rules[0][17] = 0;
  assert.equal(K.solve(K.design(shut, shut.levels[0])), null);
  assert.equal(walk(shut, shut.levels[0]).has("2222"), false);
});
