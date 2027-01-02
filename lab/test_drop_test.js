// Checks drop_test.js on puzzles small enough to judge by eye. One of them must fail the drop test.
// node lab/test_drop_test.js
"use strict";
const assert = require("node:assert/strict");
const {test, heap, rests, groups, turns, mass} = require("./drop_test.js");
const S = globalThis.PuzzleSolid, G = globalThis.PuzzleGeometry, {rect, difference, union, stack} = S;
const part = (name, regions) => { const mesh = stack(regions), b = G.bounds(mesh.v); return G.part(name, mesh, "#528fb5", b.lo.map((x, i) => x + b.size[i] / 2)); };
const solid = (regions, name = "x") => globalThis.PuzzleCheck.world(part(name, regions));

// A tray, a slab with a channel through it, and a pin that has to slide through the channel.
// The slab lies in the tray just as well after half a turn. low is the front side of the channel.
function toy(low, notch) {
  const whole = rect(12, 1.3, 28, 18.7);
  const tray = part("Tray", [{region: rect(0, 0, 40, 20), z0: 0, z1: 2}, {region: union(difference(rect(0, 0, 40, 20), rect(1, 1, 39, 19)), ...(notch ? [rect(11.5, .5, 15, 4)] : [])), z0: 2, z1: 8}]);
  const cut = notch ? difference(whole, rect(11, 1, 15.3, 4.3)) : whole;
  const slab = part("Slab", [{region: cut, z0: 2.3, z1: 4}, {region: difference(cut, rect(11, low, 29, low + 4)), z0: 4, z1: 7}]);
  const pin = part("Pin", [{region: rect(4, low + .5, 7, low + 3.5), z0: 4.3, z1: 9}]);
  const rig = {start: 0, solution: ["through"], won: s => s === 1, pose: s => ({Pin: {dx: 29 * s}}),
    moves: s => s ? [] : [{id: "through", to: 1, path: [{}, {Pin: {dx: 29}}]}], blocked: () => []};
  return {id: "toy", result: {parts: [tray, slab, pin], rig, startText: "", winText: ""}};
}
const about = (r, text) => r.list.find(x => x.what.startsWith(text));

assert.equal(turns.length, 24);
// The one that must fail: nobody sees the mistake until the pin meets the slab.
const bad = test(toy(5, false));
assert.equal(about(bad, "Slab half a turn").verdict, "FAILURE");
assert.match(about(bad, "Slab half a turn").why, /Pin meets Slab/);
assert.ok(bad.failures.length);
// A notch and a post put it right, and a channel in the middle makes the mistake impossible to make.
const good = test(toy(5, true));
assert.equal(about(good, "Slab half a turn").verdict, "stopped");
const even = test(toy(8, false));
assert.equal(about(even, "Slab half a turn"), undefined);
for (const r of [good, even]) assert.deepEqual(r.failures.filter(x => x.what.startsWith("Slab half")), []);

// A rule that finds no solution is a failure, a longer or shorter one is only another level.
const rule = test(toy(8, false), () => [{what: "a", depth: null}, {what: "b", depth: 3}, {what: "c", depth: "stopped"}]).rule.map(x => x.verdict);
assert.deepEqual(rule, ["FAILURE", "other", "stopped"]);

// Resting: a brick lies on six faces, the wide ones most often. A leaning column falls off its foot.
const brick = solid([{region: rect(0, 0, 10, 20), z0: 0, z1: 30}]), six = rests(brick);
assert.equal(six.length, 6);
assert.ok(Math.abs(six.reduce((n, r) => n + r.share, 0) - 1) < 1e-6);
assert.ok(Math.abs(six[0].down[0]) > .999 && Math.abs(six[5].down[2]) > .999);
assert.ok(mass(brick).c.every((x, i) => Math.abs(x - [5, 10, 15][i]) < 1e-9) && Math.abs(mass(brick).volume - 6000) < 1e-6);
const lean = {...brick, v: brick.v.map(([x, y, z]) => [x + z, y, z])};
assert.ok(rests(lean).every(r => Math.abs(r.down[2]) < .99), "a leaning column cannot stand");

// Alike: a turned copy is the same part, a mirror image is not.
const ell = solid([{region: rect(0, 0, 20, 5), z0: 0, z1: 3}, {region: rect(0, 0, 5, 5), z0: 3, z1: 9}, {region: rect(0, 0, 3, 3), z0: 9, z1: 12}], "a");
const copy = {...ell, name: "b", v: ell.v.map(([x, y, z]) => [z + 4, x, y])}, mirror = {...ell, name: "c", v: ell.v.map(([x, y, z]) => [x, -y, z]), f: ell.f.map(([a, b, c]) => [a, c, b])};
assert.deepEqual(groups([ell, copy, mirror]), [["a", "b"], ["c"]]);

// The heap: the same seed gives the same heap, everything stands on the table, nothing overlaps or has a name.
const pile = [brick, ell, lean].map((p, i) => ({...p, name: "part " + i})), one = heap(pile, 3);
assert.deepEqual(one, heap(pile, 3));
assert.notDeepEqual(one.answer, heap(pile, 4).answer);
for (const p of one.parts) assert.ok(Math.abs(G.bounds(p.v).lo[2]) < 1e-9 && p.name === "" && p.color === one.parts[0].color);
assert.deepEqual(one.parts.flatMap((p, i) => one.parts.slice(i + 1).filter(q => globalThis.PuzzleCheck.overlap(p, q))), []);

console.log("Drop test: the toy puzzle that must fail does, its two repairs pass, and resting, sorting and shuffling hold.");
