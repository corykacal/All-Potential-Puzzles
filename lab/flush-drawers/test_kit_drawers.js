"use strict";
// Checks for the Drawers generator and the stored kits. Run from the repository root:
//   node --test lab/flush-drawers/test_kit_drawers.js
// Everything here is checked in the model. How a cabinet feels and how long a person needs, only a print can show.
const test = require("node:test"), assert = require("node:assert/strict");
const K = require("./kit-drawers.js"), kits = require("./kits-drawers.json"), R = globalThis.CrossedRules;
const levels = kits.flatMap(kit => kit.levels.map((level, l) => ({kit, level, l, name: `seed ${kit.seed} level ${l + 1}`})));
const extras = kits.flatMap(kit => kit.extras.map((level, l) => ({kit, level, l, name: `seed ${kit.seed} extra ${l + 1}`})));

// ---- A second solver. It turns the drawer itself, not the table, and shares no code with rules.js ----

/** May the pin of lower drawer j stand at stop v when upper drawer i is at stop u? */
const free = (kit, level, i, j, u, v) => kit.bars[i].rules[j][u * 4 + (level.pose[i] ? 3 - v : v)] === 1;
const legal = (kit, level, at) => [0, 1, 2].every(i => [0, 1, 2].every(j => free(kit, level, i, j, at[i], at[3 + j])));
const spell = at => at.reduce((s, x) => s * 4 + x, 0), stops = s => [5, 4, 3, 2, 1, 0].map(k => (s >> 2 * k) & 3);
/** Fewest pulls to all 4096 positions. No queue: sweep the whole table until a sweep changes nothing. */
function table(kit, level) {
  const ok = Array.from({length: 4096}, (_, s) => legal(kit, level, stops(s))), pulls = new Array(4096).fill(Infinity);
  pulls[spell(level.start)] = 0;
  for (let changed = true; changed;) {
    changed = false;
    for (let s = 0; s < 4096; s++) if (pulls[s] < Infinity) for (let w = 1; w < 4096; w *= 4) for (const e of [1, -1])
      for (let v = (s / w | 0) % 4 + e, t = s + e * w; v >= 0 && v < 4 && ok[t]; v += e, t += e * w)
        if (pulls[t] > pulls[s] + 1) { pulls[t] = pulls[s] + 1; changed = true; }
  }
  return pulls;
}
const reached = pulls => pulls.flatMap((x, s) => x < Infinity ? [s] : []);
const fewest = (level, pulls) => Math.min(...reached(pulls).filter(s => stops(s)[3 + level.gem] === 3).map(s => pulls[s]));

// ---- Printing rules, also written again from scratch ----

const AROUND = [[1, 0], [-1, 0], [0, 1], [0, -1]];
/** What is wrong with one window. Cells outside the 4 by 4 field are the solid rim. */
function faults(rule) {
  const at = (u, v) => u < 0 || v < 0 || u > 3 || v > 3 ? 0 : rule[u * 4 + v], out = [];
  const spread = (list, value) => {
    const got = new Set(list.map(String));
    for (const k of got) { const [u, v] = k.split(",").map(Number); for (const [a, b] of AROUND) { const x = u + a, y = v + b; if (x > -2 && y > -2 && x < 5 && y < 5 && at(x, y) === value) got.add([x, y].join()); } }
    return got;
  };
  const walls = spread([[-1, -1]], 0), paths = spread([[0, 0], [0, 3]], 1);
  for (let u = 0; u < 4; u++) for (let v = 0; v < 4; v++) if (!(at(u, v) ? paths : walls).has([u, v].join())) out.push((at(u, v) ? "cut off opening " : "loose wall ") + u + v);
  for (let u = 0; u < 3; u++) for (let v = 0; v < 3; v++) if (at(u, v) === at(u + 1, v + 1) && at(u + 1, v) === at(u, v + 1) && at(u, v) !== at(u + 1, v)) out.push("corner contact " + u + v);
  for (const v of [0, 3]) {
    if (!at(0, v)) out.push("shut is blocked when " + (v ? "turned over" : "as printed"));
    if (!AROUND.some(([a, b]) => at(a, v + b))) out.push("start pocket of one cell at " + v);
  }
  return out;
}
/** Openings of a whole print that no level ever reaches. */
function idle(kit) {
  const used = new Set();
  for (const level of kit.levels) for (const s of reached(table(kit, level))) { const at = stops(s); for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) used.add([i, j, at[i] * 4 + (level.pose[i] ? 3 - at[3 + j] : at[3 + j])].join()); }
  return kit.bars.flatMap((b, i) => b.rules.flatMap((r, j) => r.flatMap((x, k) => x && !used.has([i, j, k].join()) ? [[i, j, k].join()] : [])));
}

test("stored kits open in the stated number of pulls, by two solvers", () => {
  assert.ok(kits.length > 0);
  for (const {kit, level, name} of [...levels, ...extras]) {
    const answer = K.solve(K.design(kit, level)), pulls = table(kit, level);
    assert.equal(answer.depth, level.depth, name); assert.equal(answer.states, level.states, name);
    assert.equal(fewest(level, pulls), level.depth, name); assert.equal(reached(pulls).length, level.states, name);
  }
});

test("solutions replay stop by stop and bring out the gem drawer", () => {
  for (const {kit, level, name} of [...levels, ...extras]) {
    const at = [0, 0, 0, 0, 0, 0], {path} = K.solve(K.design(kit, level));
    assert.ok(legal(kit, level, at), name);
    for (const [bar, from, to] of path) {
      assert.equal(at[bar], from, name); assert.notEqual(from, to, name);
      while (at[bar] !== to) { at[bar] += Math.sign(to - at[bar]); assert.ok(legal(kit, level, at), name + " hits a wall"); }
    }
    assert.equal(at[3 + level.gem], 3, name); assert.equal(path.length, level.depth, name);
  }
});

test("every window can be printed and every opening is needed", () => {
  for (const kit of kits) {
    kit.bars.forEach((bar, i) => bar.rules.forEach((r, j) => assert.deepEqual(faults(r), [], `seed ${kit.seed} upper ${i} window ${j}`)));
    assert.deepEqual(idle(kit), [], `seed ${kit.seed} has openings no level reaches`);
  }
});

test("levels differ, and each upper drawer is turned over in some level", () => {
  for (const kit of kits) {
    assert.equal(kit.levels.length, 4); assert.deepEqual(kit.levels[0].pose, [0, 0, 0]);
    assert.equal(new Set(kit.levels.map(l => l.pose.join())).size, 4, `seed ${kit.seed}`);
    for (const i of [0, 1, 2]) assert.ok(kit.levels.some(l => l.pose[i]), `seed ${kit.seed} upper ${i}`);
  }
});

test("the first pulls tell something: two drawers give way, the gem drawer gives one stop and catches", () => {
  for (const {kit, level, name} of levels) {
    const try1 = (bar, by) => legal(kit, level, [0, 0, 0, 0, 0, 0].map((x, k) => k === bar ? by : x));
    assert.ok([0, 1, 2, 3, 4, 5].filter(bar => try1(bar, 1)).length > 1, name);
    assert.ok(try1(3 + level.gem, 1), name); assert.ok(!try1(3 + level.gem, 2), name);
  }
});

const DEPTH = [[10, 12], [16, 20], [26, 28], [30, 36]], EFFORT = [[30, 60], [70, 110], [200, 300], [400, 550]];
/** Real choices all along, no dull stretch, and shutting everything again is no second puzzle. */
function plays({kit, level, name}) {
  const d = K.design(kit, level), q = R.quality(d), shut = {...d, kind: "flush", start: R.replay(d, R.solve(d).path)};
  assert.equal(R.effort(d)[1], level.effort, name);
  assert.ok(q.live >= .7, `${name}: choices ${q.live}`); assert.ok(q.dull <= 4, `${name}: dull ${q.dull}`);
  assert.ok(R.effort(shut)[1] <= 1.5 * level.effort, `${name}: closing`);
  assert.ok(level.states >= 4 * level.depth, `${name}: ${level.states} positions`);
}
test("four levels climb and play well", () => {
  for (const one of levels) {
    const {level, l, name} = one;
    plays(one);
    assert.ok(level.depth >= DEPTH[l][0] && level.depth <= DEPTH[l][1], `${name}: depth ${level.depth}`);
    assert.ok(level.effort >= .9 * EFFORT[l][0] && level.effort <= 1.1 * EFFORT[l][1], `${name}: effort ${level.effort}`);
  }
});

test("bonus locks play well too and are none of the levels", () => {
  for (const one of extras) { plays(one); assert.ok(one.level.depth >= 8, one.name); }
  for (const kit of kits) {
    const all = [...kit.levels, ...kit.extras].map(l => l.pose.join("") + l.gem);
    assert.equal(new Set(all).size, all.length, `seed ${kit.seed}`);
  }
});

test("the quick numbers of the search are those of rules.js, for any windows", () => {
  const dice = R.random(77);
  const same = (kit, level, runs) => {
    const d = R.design(kit, level), quick = K.measure(kit, level, runs), answer = R.solve(d);
    assert.equal(quick === null, answer === null);
    if (!answer) return 0;
    const q = R.quality(d), shut = {...d, kind: "flush", start: R.replay(d, answer.path)};
    assert.deepEqual([quick.depth, quick.states, quick.live, quick.dull, quick.counter, quick.effort, quick.closing], [answer.depth, answer.states, q.live, q.dull, q.counter, R.effort(d, runs)[1], R.effort(shut, runs)[1]]);
    return 1;
  };
  for (const {kit, level} of levels) same(kit, level, 20);
  let opened = 0;
  for (let k = 0; k < 300; k++) {
    const window = () => Array.from({length: 16}, (_, c) => +(c === 0 || c === 3 || dice(20) < 15 + k % 4));
    opened += same({...kits[0], bars: [0, 1, 2].map(() => ({rules: [0, 1, 2].map(window)}))}, {pose: [dice(2), dice(2), dice(2)], start: [0, 0, 0, 0, 0, 0], gem: dice(3)}, 20);
  }
  assert.ok(opened > 100);
});

test("the same seed gives the same kit, and even a hasty search gives one that opens", () => {
  const plan = [[2, 400, 3, .5, 0], [1, 300, 1, .5, 1], [1, 60, 1, .5, 12]], hasty = [[1, 30, 3, 1, 0]];
  assert.deepEqual(K.make(5, {plan}), K.make(5, {plan}));
  assert.notDeepEqual(K.make(5, {plan}).bars, K.make(6, {plan}).bars);
  for (let seed = 1; seed < 13; seed++) { const kit = K.make(seed, {plan: hasty}); for (const level of kit.levels) assert.equal(fewest(level, table(kit, level)), level.depth); }
  assert.deepEqual(K.make(kits[0].seed), kits[0]);
});

test("a spoiled kit is caught", () => {
  const bad = structuredClone(kits[0]), level = bad.levels[3], path = K.solve(K.design(bad, level)).path;
  // Close the opening the solution passes last, in the printed table.
  const at = R.replay(K.design(bad, level), path), j = level.gem;
  bad.bars[0].rules[j][at[0] * 4 + (level.pose[0] ? 3 - at[3 + j] : at[3 + j])] = 0;
  assert.throws(() => R.replay(K.design(bad, level), path));
  assert.notEqual(fewest(level, table(bad, level)), level.depth);
  assert.ok(faults([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]).includes("loose wall 11"));
  assert.ok(faults([1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1]).some(x => x.startsWith("corner contact")));
});
