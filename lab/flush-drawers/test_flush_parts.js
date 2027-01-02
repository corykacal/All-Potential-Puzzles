// Unfinished: strength of pegs and walls is not computed here yet.
//
// The printable solids of Flush against the rules, on the sample kit.
//   node --test lab/flush-drawers/test_flush_parts.js
// A computer can check shapes, gaps and motion. Only a print can show how the
// click feels, whether long bars warp and how strong a layer bond really is.
"use strict";
const test = require("node:test"), assert = require("node:assert/strict");
require("../../docs/geometry.js");
const G = globalThis.PuzzleGeometry, C = require("../../classics/lib/check.js"), R = require("./rules.js");
const {parts} = require("./flush-parts.js"), S = globalThis.PuzzleSolid;
const kit = require("./sample-flush.json"), mid = (kit.m - 1) / 2, levels = kit.levels.map((_, l) => parts(kit, l)), {q} = levels[0];
// The same parts without springs and clicks. Everything else must clear everywhere.
const plain = levels.map((_, l) => parts(kit, l, {click: 0, snap: 0}));
const role = (made, r) => made.parts.filter(p => p.role === r);
const by = (part, stop) => ({[part.role === "upper" ? "dx" : "dy"]: (stop - mid) * q.pitch});
const range = n => Array.from({length: n}, (_, k) => k);
/** Is a point in one of the boxes where a spring bends? */
const sprung = p => q.springs.some(s => p.every((x, k) => x > s.lo[k] - .15 && x < s.hi[k] + .15));
const line = (a, b, n) => Array.from({length: n + 1}, (_, k) => a + (b - a) * k / n);

/** The same part in the world with every face moved outward by d. */
function grow(part, d) {
  const {v, f} = G.assemble(part), normals = v.map(() => []);
  for (const [a, b, c] of f) {
    const [p, r] = [b, c].map(k => v[k].map((x, i) => x - v[a][i]));
    const n = [p[1] * r[2] - p[2] * r[1], p[2] * r[0] - p[0] * r[2], p[0] * r[1] - p[1] * r[0]], l = Math.hypot(...n);
    for (const k of [a, b, c]) if (!normals[k].some(o => (o[0] * n[0] + o[1] * n[1] + o[2] * n[2]) / l > .9999)) normals[k].push(n.map(x => x / l));
  }
  // Each corner goes where its faces meet again, in the least squares sense.
  const moved = v.map((p, k) => {
    const A = [0, 1, 2].map(i => [0, 1, 2].map(j => normals[k].reduce((s, n) => s + n[i] * n[j], i === j ? 1e-6 : 0)));
    const b = [0, 1, 2].map(i => normals[k].reduce((s, n) => s + n[i] * d, 0));
    const det = M => M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
    return p.map((x, i) => x + det(A.map((row, r) => row.map((y, c) => c === i ? b[r] : y))) / det(A));
  });
  return {name: part.name, role: part.role, index: part.index, v: moved, f};
}

/** All parts with every face moved by d. The lid lies on the tray, so it moves up by both. */
const sized = (made, d) => made.parts.map(p => {
  const big = grow(p, d);
  return p.role === "lid" ? {...big, v: big.v.map(([x, y, z]) => [x, y, z + 2 * d])} : big;
});

/** Every step from a cell where a peg may stand, legal or not. */
const steps = rule => rule.flatMap((open, k) => !open ? [] : [[1, 0], [-1, 0], [0, 1], [0, -1]].map(([du, dv]) => {
  const u = k / kit.m | 0, v = k % kit.m, a = u + du, b = v + dv;
  return {u, v, du, dv, legal: a >= 0 && b >= 0 && a < kit.m && b < kit.m && !!rule[a * kit.m + b]};
}));
/** Steps that bump into something although the rules allow them, or get through although they forbid them. */
function wrong(upper, lower, rule, {slop = 0, legal = true, walls = true} = {}) {
  const hit = (s, e, side) => C.overlap(upper, lower, {dy: (s.v + s.dv * e - mid) * q.pitch + side * Math.abs(s.du)},
    {poseA: {dx: (s.u + s.du * e - mid) * q.pitch + side * Math.abs(s.dv)}});
  return steps(rule).filter(s => s.legal ? legal && s.du + s.dv > 0 && line(0, 1, 18).some(e => hit(s, e, 0))
    : walls && [-slop, 0, slop].some(side => !line(.3, .7, 4).some(e => hit(s, e, side))));
}
const windows = (made, design, options) => role(made, "upper").flatMap((a, i) => role(made, "lower").flatMap((b, j) =>
  wrong(a, b, design.rule[i * kit.ny + j], options).map(s => ({i, j, ...s}))));

test("every part is one closed solid, fits a 180 mm bed and prints without supports", () => {
  for (const made of levels) for (const p of made.parts) {
    assert.ok(G.check(p) > 1000, p.name);
    assert.ok(Math.max(p.size[0], p.size[1]) <= 176, p.name + " is too large");
    if (made !== levels[0] && p.role !== "upper") continue;
    const low = Math.min(...p.v.map(v => v[2]));
    for (const t of p.f) {
      const [a, b, c] = t.map(k => p.v[k]), u = b.map((x, i) => x - a[i]), w = c.map((x, i) => x - a[i]);
      const n = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]], l = Math.hypot(...n);
      if (l < 1e-3 || a[2] + b[2] + c[2] < 3 * low + .01) continue; // slivers, and the face on the bed
      assert.ok(n[2] / l > -.72, p.name + " hangs over at " + a.map(x => x.toFixed(1)));
    }
  }
});

test("all bar ends are level with the frame at home", () => {
  for (const made of levels) {
    const box = p => G.bounds(G.assemble(p).v), frame = box(role(made, "tray")[0]), lid = box(role(made, "lid")[0]);
    for (const side of ["lo", "hi"]) {
      for (const k of [0, 1]) assert.ok(Math.abs(frame[side][k] - lid[side][k]) < .05);
      for (const p of role(made, "upper")) assert.ok(Math.abs(box(p)[side][0] - frame[side][0]) < .05, p.name);
      for (const p of role(made, "lower")) assert.ok(Math.abs(box(p)[side][1] - frame[side][1]) < .05, p.name);
    }
  }
});

test("nothing touches at home or at the start of any level, also with parts 0.2 mm larger", () => {
  kit.levels.forEach((level, l) => {
    const made = levels[l].parts, large = sized(plain[l], .1);
    const start = Object.fromEntries(made.filter(p => p.index !== null).map(p => [p.name, by(p, level.start[p.role === "upper" ? p.index : kit.nx + p.index])]));
    for (const set of [made, large]) for (const pose of [{}, start]) assert.deepEqual(C.collisions(set, pose), []);
  });
});

test("every legal step slides freely and every wall blocks, also with parts 0.2 mm larger or smaller", () => {
  const bars = d => ({parts: sized(levels[0], d)}), design = R.design(kit, kit.levels[0]);
  assert.deepEqual(windows(levels[0], design), []);
  assert.deepEqual(windows(bars(.1), design, {walls: false}), []);
  assert.deepEqual(windows(bars(-.1), design, {legal: false, slop: q.clear + .2}), []);
  // The other levels use the same solids, turned over or around.
  for (const l of [1, 2, 3]) assert.deepEqual(windows(levels[l], R.design(kit, kit.levels[l]), {legal: false}), []);
});

test("one print serves every level, and the holes show how each upper bar lies", () => {
  for (const made of levels) made.parts.forEach((p, k) => assert.deepEqual([p.v, p.f], [levels[0].parts[k].v, levels[0].parts[k].f], p.name));
  const [a, b] = role(levels[0], "lower");
  assert.deepEqual([a.v, a.f], [b.v, b.f]);
  const pin = {name: "Pin", ...S.layers([{z0: 0, z1: q.top, region: S.disc(0, 0, .9, 16)}])}, x = -q.holes[0], y = -q.holes[1];
  const corners = [[-x, -y], [-x, y], [x, -y], [x, y]]; // front left, back left, front right, back right
  kit.levels.forEach((level, l) => role(levels[l], "upper").forEach((p, i) => corners.forEach(([dx, dy], pose) =>
    assert.equal(!C.overlap(p, pin, {dx, dy: dy + q.cy[i]}), pose === level.pose[i], `level ${l}, bar ${i}, corner ${pose}`))));
});

test("the bars slide and stay in the frame while the lid is on", () => {
  const made = plain[0].parts, [tray] = role(plain[0], "tray"), [lid] = role(plain[0], "lid");
  for (const p of made.filter(p => p.index !== null)) {
    for (const stop of line(0, 4, 32)) for (const wall of [tray, lid]) assert.equal(C.overlap(wall, p, by(p, stop)), null, p.name);
    const over = p.role === "upper" ? [lid] : role(plain[0], "upper"), under = p.role === "upper" ? role(plain[0], "lower") : [tray];
    assert.ok(over.some(o => C.overlap(o, p, {dz: q.lift + .2})), p.name + " lifts out");
    assert.ok(under.some(o => C.overlap(o, p, {dz: -q.lift - .2})), p.name + " drops out");
  }
});

test("nothing but the stop springs touches a bar on its way, and they are free at every stop", () => {
  const walls = [...role(levels[0], "tray"), ...role(levels[0], "lid")], hit = (p, pose) => walls.map(w => C.overlap(w, p, pose)).find(Boolean);
  for (const p of levels[0].parts.filter(p => p.index !== null)) {
    for (const stop of range(kit.m)) assert.equal(hit(p, by(p, stop)), undefined, p.name + " rubs at stop " + stop);
    for (const stop of [.25, .5, .75, 1.5, 2.5, 3.5]) assert.ok(sprung(hit(p, by(p, stop)).point), p.name + " touches something else at " + stop);
  }
});

test("the lid drops on, slides shut, clicks, and cannot lift or tilt off", () => {
  const real = levels[0].parts, open = {dx: q.slip}, shut = made => made.find(p => p.role === "lid");
  for (const set of [plain[0].parts, sized(plain[0], .1)]) for (const p of set) if (p.role !== "lid") {
    const way = [...line(12, 0, 24).map(dz => ({...open, dz})), ...line(q.slip, 0, 24).map(dx => ({dx}))];
    assert.equal(C.sweep(p, shut(set), way), null, p.name);
  }
  // The click is the only thing in the way, and it is free at both ends.
  const [tray] = role(levels[0], "tray"), lid = shut(real);
  for (const p of real) if (p !== lid) for (const dx of [0, q.slip]) assert.equal(C.overlap(p, lid, {dx}), null, p.name);
  const hit = C.overlap(tray, lid, {dx: q.slip / 2});
  assert.ok(hit && Math.hypot(hit.point[0], hit.point[1]) < 3, "the bump does nothing");
  // Lifting, and lifting one side while the other stays down.
  const H = q.Hx, tilt = 1.2 / (2 * H);
  assert.ok(C.overlap(tray, lid, {dz: 1}));
  for (const [axis, pivot] of [[[0, 1, 0], [-H, 0, q.zA]], [[0, -1, 0], [H, 0, q.zA]], [[1, 0, 0], [0, -H, q.zA]], [[-1, 0, 0], [0, H, q.zA]]])
    assert.ok([1, -1].some(s => C.overlap(tray, lid, {axis, pivot, rotate: s * tilt, dz: .1})));
});

test("a window with one wall missing is caught", () => {
  const design = R.design(kit, kit.levels[0]), broken = structuredClone(kit);
  const wall = steps(design.rule[0]).find(s => !s.legal && s.u + s.du >= 0 && s.u + s.du < kit.m && s.v + s.dv >= 0 && s.v + s.dv < kit.m);
  broken.bars[0].rules[0][(wall.u + wall.du) * kit.m + wall.v + wall.dv] = 1;
  assert.ok(windows(parts(broken, 0), design, {legal: false}).some(s => s.i === 0 && s.j === 0));
});
