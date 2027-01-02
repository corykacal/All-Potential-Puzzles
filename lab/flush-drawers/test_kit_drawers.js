"use strict";
// Checks for the Drawers generator and the stored kits. Run from the repository root:
//   node --test lab/flush-drawers/test_kit_drawers.js
// Everything here is checked in the model. How the chest feels and how long a person needs, only a print can show.
const test = require("node:test"), assert = require("node:assert/strict");
const K = require("./kit-drawers.js"), kits = require("./kits-drawers.json"), R = globalThis.CrossedRules;

// ---- The chest once more, from the printed tables. Nothing here is shared with rules.js or the generator ----
// Stops count outwards from shut: side bar 0, side bar 1, then the three drawers, the ruby in the middle one.
// A pose says how a side bar lies: 1 with its other face up, 2 put in from the left, 3 both.

const RUBY = 3, PULLS = 60, WAYS = [0, 1].flatMap(a => [0, 1, 2, 3].map(b => [a, b]));
const stops = s => [8, 6, 4, 2, 0].map(k => s >> k & 3), number = at => at.reduce((s, x) => 4 * s + x, 0), opened = s => stops(s)[RUBY] === 3;
const free = (kit, pose, i, j, u, v) => kit.bars[i].rules[pose[i] > 1 ? 2 - j : j][4 * u + (pose[i] % 2 ? 3 - v : v)] === 1;
const fits = (kit, pose, at) => [0, 1].every(i => [0, 1, 2].every(j => free(kit, pose, i, j, at[i], at[2 + j])));

/** Every pull from position s: which one, to what position, and 1 for outwards or -1. */
function pulls(kit, pose, s) {
  const out = [];
  for (let i = 0; i < 5; i++) for (const way of [-1, 1]) {
    const at = stops(s);
    for (at[i] += way; at[i] >= 0 && at[i] < 4 && fits(kit, pose, at); at[i] += way) out.push([i, number(at), way]);
  }
  return out;
}

/** One way of laying the bars: the fewest pulls from shut to every position in reach, and the pulls on from there. */
function explore(kit, pose) {
  const far = new Map([[0, 0]]), on = new Map(); // a Map also walks through what is added on the way
  for (const [s, d] of far) { on.set(s, pulls(kit, pose, s)); for (const [, t] of on.get(s)) if (!far.has(t)) far.set(t, d + 1); }
  const end = [...far].find(([s]) => opened(s));
  return {far, on, depth: end ? end[1] : Infinity};
}

/** Fewest pulls to the open ruby drawer for somebody who may lay the bars anew, for nothing, whenever both are shut. The
 *  drawers stay where they are, and their pegs have to fit. */
function relaid(kit) {
  const seen = new Set(WAYS.map((_, w) => w * 1024));
  for (let front = [...seen], depth = 0; front.length; depth++) {
    for (const x of front) if (x % 1024 < 64) WAYS.forEach((pose, w) => { const y = w * 1024 + x % 1024; if (!seen.has(y) && fits(kit, pose, stops(x % 1024))) { seen.add(y); front.push(y); } });
    if (front.some(x => opened(x % 1024))) return depth;
    const next = [];
    for (const x of front) for (const [, t] of pulls(kit, WAYS[x >> 10], x % 1024)) { const y = (x >> 10) * 1024 + t; if (!seen.has(y)) { seen.add(y); next.push(y); } }
    front = next;
  }
  return Infinity;
}

/** The chance that pulling without thought opens the ruby drawer within PULLS pulls, for the luckiest of four habits. None
 *  moves the same drawer twice in a row if another can move. Habits 1 and 3 pull until it catches, 2 and 3 pull the ruby out
 *  whenever it gives. Everybody is followed at once, so there are no dice. */
function careless({on}) {
  const list = [...on.keys()], place = new Map(list.map((s, k) => [s, 6 * k]));
  return Math.max(...[0, 1, 2, 3].map(habit => {
    const after = list.flatMap(s => [0, 1, 2, 3, 4, 5].map(last => {
      if (opened(s)) return [place.get(s)];
      let may = on.get(s);
      if (habit & 1) may = may.filter(([i, , way], k) => may[k + 1]?.[0] !== i || may[k + 1][2] !== way);
      if (may.some(([i]) => i !== last)) may = may.filter(([i]) => i !== last);
      const out = habit & 2 ? may.filter(([i, , way]) => i === RUBY && way > 0) : [];
      return (out.length ? out.slice(-1) : may).map(([i, t]) => place.get(t) + i);
    }));
    let now = new Float64Array(after.length);
    now[5] = 1;
    for (let k = 0; k < PULLS; k++) {
      const then = new Float64Array(after.length);
      for (let a = 0; a < after.length; a++) if (now[a]) for (const b of after[a]) then[b] += now[a] / after[a].length;
      now = then;
    }
    return now.reduce((sum, x, a) => opened(list[a / 6 | 0]) ? sum + x : sum, 0);
  }));
}

/** How alike two levels are, from 0 to 1: the most pulls, by drawer and direction, that a shortest solution of one has in
 *  common and in order with one of the other, out of the longer solution. Left and right may be swapped, as in a mirror. */
function alike(a, b) {
  const [next, then] = [a, b].map(({on}) => {
    const left = new Map([...on.keys()].filter(opened).map(s => [s, 0]));
    for (const [s, d] of left) for (const [, t] of on.get(s)) if (!left.has(t)) left.set(t, d + 1);
    return s => on.get(s).filter(([, t]) => left.get(t) === left.get(s) - 1);
  });
  return Math.max(...[i => i, i => i > 1 ? 6 - i : i].map(swap => {
    const memo = new Map(), most = (s, t) => {
      const key = s * 1024 + t;
      if (!memo.has(key)) memo.set(key, Math.max(0, ...next(s).map(([, x]) => most(x, t)), ...then(t).map(([, y]) => most(s, y)),
        ...next(s).flatMap(([i, x, way]) => then(t).filter(([j, , other]) => j === swap(i) && way === other).map(([, y]) => 1 + most(x, y)))));
      return memo.get(key);
    };
    return most(0, 0);
  })) / Math.max(a.depth, b.depth);
}

/** What is wrong with one window. Cells outside its 4 by 4 field are the solid rim. */
function flaws(rule) {
  const at = (u, v) => u < 0 || v < 0 || u > 3 || v > 3 ? 0 : rule[u * 4 + v], around = [[1, 0], [-1, 0], [0, 1], [0, -1]], out = [];
  const grow = (first, kind) => {
    const got = new Set(first.map(String));
    for (const k of got) { const [u, v] = k.split(",").map(Number); for (const [a, b] of around) { const x = u + a, y = v + b; if (x > -2 && y > -2 && x < 5 && y < 5 && at(x, y) === kind) got.add(x + "," + y); } }
    return got;
  };
  const walls = grow([[-1, -1]], 0), paths = grow([[0, 0], [0, 3]], 1);
  for (let u = 0; u < 4; u++) for (let v = 0; v < 4; v++) if (!(at(u, v) ? paths : walls).has(u + "," + v)) out.push((at(u, v) ? "cut off opening " : "loose wall ") + u + v);
  for (let u = 0; u < 3; u++) for (let v = 0; v < 3; v++) if (at(u, v) === at(u + 1, v + 1) && at(u + 1, v) === at(u, v + 1) && at(u, v) !== at(u + 1, v)) out.push("corner contact " + u + v);
  for (const v of [0, 3]) {
    if (!at(0, v)) out.push("shut is blocked with " + (v ? "the other face" : "the printed face") + " up");
    if (!around.some(([a, b]) => at(a, v + b))) out.push("start pocket of one cell at " + v);
  }
  return out;
}

// ---- Every promise about a kit ----

const EFFORT = [[27, 66], [63, 132], [160, 330], [300, 650]], DEPTH = [8, 12, 22, 22], LUCK = [.5, .1, .02, .02], ALIKE = .75, EXTRA = {depth: 8, luck: .5}, EASY = {depth: [4, 7], effort: 20};

/** Everything that is wrong with a kit. Empty when it keeps all promises. */
function complaints(kit) {
  const out = [], need = (ok, text) => { if (!ok) out.push(text); };
  need([kit.nx, kit.ny, kit.m, kit.gem, kit.levels.length].join() === "2,3,4,1,4", "form");
  kit.bars.forEach((bar, i) => bar.rules.forEach((r, j) => flaws(r).forEach(x => out.push(`window ${i}${j}: ${x}`))));
  const all = WAYS.map(pose => explore(kit, pose)), name = ([a, b]) => a > 1 ? [a ^ 2, b ^ 2].join() : [a, b].join(); // a mirror image plays the same

  // Whichever way the bars are laid, the chest can be opened, and laying them anew halfway is no short cut.
  all.forEach(({depth}, w) => need(depth < Infinity, `cannot be opened with the bars laid ${WAYS[w]}`));
  need(relaid(kit) === Math.min(...all.map(x => x.depth)), "laying the bars anew halfway is a short cut");
  // Every opening is used, and the kit says how far each bar comes out.
  const used = new Set(), most = [0, 0];
  all.forEach(({far}, w) => { for (const s of far.keys()) { const at = stops(s); for (const i of [0, 1]) { most[i] = Math.max(most[i], at[i]); for (const j of [0, 1, 2]) used.add([i, WAYS[w][i] > 1 ? 2 - j : j, 4 * at[i] + (WAYS[w][i] % 2 ? 3 - at[2 + j] : at[2 + j])].join()); } } });
  kit.bars.forEach((bar, i) => bar.rules.forEach((r, j) => r.forEach((x, k) => need(!x || used.has([i, j, k].join()), `window ${i}${j}: nobody reaches opening ${k}`))));
  need(String(kit.pulled) === String(most), `bars come out ${most} stops, not ${kit.pulled}`);

  // The opener is won in a minute, and from one level to the next only one bar is laid anew.
  const locks = [...kit.levels, ...kit.extras, kit.opener], ladder = [kit.opener, ...kit.levels], where = ({pose: [a, b]}) => 4 * a + b;
  need(new Set(locks.map(l => name(l.pose))).size === locks.length, "the same lock twice");
  for (let t = 1; t < 5; t++) {
    const a = ladder[t - 1], b = ladder[t];
    need([0, 1].some(i => a.pose[i] === b.pose[i]), `level ${t} lays both bars anew`);
    need(b.effort >= 1.25 * a.effort && b.depth >= a.depth, `level ${t} is not clearly harder than the one before`);
    if (t > 1) { const like = alike(all[where(a)], all[where(b)]); need(like <= ALIKE, `level ${t} is ${like} like level ${t - 1}`); }
  }
  locks.forEach((level, t) => {
    const easy = level === kit.opener, say = text => out.push(`${easy ? "opener" : t < 4 ? "level " + (t + 1) : "extra " + (t - 3)}: ${text}`), want = (ok, text) => { if (!ok) say(text); };
    want(level.gem === 1 && String(level.start) === String([level.pose[0] > 1 ? 3 : 0, level.pose[1] > 1 ? 3 : 0, 0, 0, 0]), "does not start with everything shut");
    const mine = explore(kit, level.pose), {far, on, depth} = mine;
    if (depth === Infinity) return say("cannot be opened");
    want(depth === level.depth && far.size === level.states, `opens in ${depth} pulls with ${far.size} positions, not ${level.depth} and ${level.states}`);
    const chance = careless(mine), d = R.design(kit, level), q = R.quality(d), effort = R.effort(d)[1];
    want(Math.abs(chance - level.luck) < 1e-4, `careless pulling opens it with chance ${chance}, not ${level.luck}`);
    want(effort === level.effort, `effort ${effort}, not ${level.effort}`);
    want(new Set(on.get(0).map(([i]) => i)).size > 1, "only one thing moves at first");
    if (easy) { want(depth >= EASY.depth[0] && depth <= EASY.depth[1] && effort <= EASY.effort, `takes ${depth} pulls and effort ${effort}`); return; }
    want(chance <= (LUCK[t] ?? EXTRA.luck), "careless pulling opens it too often");
    want(depth >= (DEPTH[t] ?? EXTRA.depth), "too few pulls");
    if (t < 4) want(effort >= EFFORT[t][0] && effort <= EFFORT[t][1], `effort ${effort} is out of place`);
    // Real choices all along, no dull stretch, room to get lost, and shutting everything again is no second puzzle.
    want(q.live >= .7, `choices on ${q.live} of the steps`); want(q.dull <= 4, `dull for ${q.dull} pulls`); want(far.size >= 4 * depth, "few positions");
    const shut = R.effort({...d, kind: "flush", home: d.start, start: R.replay(d, R.solve(d).path)})[1];
    want(shut <= 1.5 * effort, `shutting takes ${shut}`);
    // The ruby drawer moves one stop and catches, so a player feels what blocks it. On the last two levels it may wait a little.
    const ruby = on.get(0).filter(([i]) => i === RUBY).length, stirs = [...far].find(([s]) => stops(s)[RUBY])[1];
    if (t < 4) want(ruby === 1 || ruby === 0 && t > 1 && stirs < 5, "the ruby drawer does not catch at once");
  });
  return out;
}

test("the stored kits keep every promise", () => {
  assert.ok(kits.length > 0);
  for (const kit of kits) assert.deepEqual(complaints(kit), [], "seed " + kit.seed);
});

test("solutions replay stop by stop and bring out the ruby drawer", () => {
  for (const kit of kits) for (const level of [kit.opener, ...kit.levels, ...kit.extras]) {
    // rules.js counts the stops of a bar on the left the other way round.
    const at = [0, 0, 0, 0, 0], out = (bar, v) => bar < 2 && level.pose[bar] > 1 ? 3 - v : v, {path, depth} = K.solve(K.design(kit, level));
    for (const [bar, from, to] of path) {
      assert.equal(at[bar], out(bar, from)); assert.notEqual(from, to);
      while (at[bar] !== out(bar, to)) { at[bar] += Math.sign(out(bar, to) - at[bar]); assert.ok(fits(kit, level.pose, at), "hits a wall"); }
    }
    assert.equal(at[RUBY], 3); assert.equal(path.length, level.depth); assert.equal(depth, level.depth);
  }
});

test("the quick numbers of the search are those of rules.js, for any windows", () => {
  const dice = R.random(77);
  let open = 0;
  for (let k = 0; k < 400; k++) {
    const window = () => Array.from({length: 16}, (_, c) => +(c === 0 || c === 3 || dice(20) < 11 + k % 5)), pose = [dice(4), dice(4)];
    const kit = {kind: "drawers", nx: 2, ny: 3, m: 4, home: [0, 0, 0, 0, 0], gem: 1, bars: [0, 1].map(() => ({rules: [window(), window(), window()]}))};
    const level = {pose, start: [pose[0] > 1 ? 3 : 0, pose[1] > 1 ? 3 : 0, 0, 0, 0], gem: 1}, quick = K.measure(kit, level, 20), d = R.design(kit, level), answer = R.solve(d), mine = explore(kit, pose);
    assert.equal(quick === null, answer === null); assert.equal(answer ? answer.depth : Infinity, mine.depth);
    if (!answer) continue;
    const q = R.quality(d), shut = {...d, kind: "flush", home: d.start, start: R.replay(d, answer.path)};
    // A mirror image is measured the other way round, so only what does not hang on the order of pulls has to agree there.
    assert.deepEqual([quick.depth, quick.states], [answer.depth, answer.states]);
    assert.ok(Math.abs(quick.luck - careless(mine)) < 1e-9);
    if (pose[0] < 2) assert.deepEqual([quick.live, quick.dull, quick.counter, quick.effort, quick.closing], [q.live, q.dull, q.counter, R.effort(d, 20)[1], R.effort(shut, 20)[1]]);
    open++;
  }
  assert.ok(open > 100);
});

test("the same seed gives the same kit, and even a hasty search gives one that opens", () => {
  const plan = [[2, 400, 3, .5, 0], [1, 300, 1, .5, 1], [1, 60, 1, .5, 12]], hasty = [[1, 30, 3, 1, 0]];
  assert.deepEqual(K.make(5, {plan}), K.make(5, {plan}));
  assert.notDeepEqual(K.make(5, {plan}).bars, K.make(6, {plan}).bars);
  for (let seed = 1; seed < 13; seed++) { const kit = K.make(seed, {plan: hasty}); for (const level of kit.levels) assert.equal(explore(kit, level.pose).depth, level.depth); }
  assert.deepEqual(K.make(kits[0].seed), kits[0]);
});

test("a spoiled kit is refused", () => {
  const refuse = (spoil, reason) => { const kit = structuredClone(kits[0]); spoil(kit); assert.ok(complaints(kit).some(x => x.includes(reason)), reason); };
  // Wall up the opening through which the last level is won, as a bad print would.
  refuse(kit => {
    const {pose} = kit.levels[3], far = explore(kit, pose).far;
    for (const s of far.keys()) if (opened(s)) { const u = stops(s)[0]; kit.bars[0].rules[1][4 * u + (pose[0] % 2 ? 0 : 3)] = u ? 0 : 1; }
  }, "level 4");
  refuse(kit => { kit.bars[1].rules = kit.bars[1].rules.map(() => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]); }, "too often");
  refuse(kit => { kit.bars[0].rules[0] = [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]; }, "loose wall 11");
  refuse(kit => { kit.levels[1] = {...kit.levels[0]}; }, "the same lock twice");
  refuse(kit => { kit.levels[2].depth--; }, "level 3: opens in");
  refuse(kit => { kit.levels[3].luck /= 2; }, "level 4: careless pulling opens it with chance");
  refuse(kit => { kit.pulled[0]++; }, "bars come out");
  refuse(kit => { [kit.opener, kit.levels[0]] = [kit.levels[0], kit.opener]; }, "opener: takes");
  assert.ok(flaws([1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1]).some(x => x.startsWith("corner contact")));
});
