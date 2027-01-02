"use strict";
// Checks for the printable solids of Drawers. Run from the repository root:
//   node --test lab/flush-drawers/test_drawers_parts.js
//
// Everything is measured on the solids a slicer would get. Strength figures are
// estimates for PLA. Warping, friction and the feel of the click need a print.
const test = require("node:test"), assert = require("node:assert");
const D = require("./drawers-parts.js"), R = require("./rules.js"), {shift} = require("./dump.js");
const C = require("../../classics/lib/check.js"), G = globalThis.PuzzleGeometry;
const kit = require("./sample-drawers.json"), {nx, ny, m} = kit;

const range = n => Array.from({length: n}, (_, i) => i);
const made = kit.levels.map((_, n) => ({...D.parts(kit, n), design: R.design(kit, n)}));
// The same print with every upper drawer turned over, so both sides of every maze get checked.
const flipped = (() => { const level = {...kit.levels[0], pose: [1, 1, 1]}; return {...D.parts(kit, level), design: R.design(kit, level)}; })();
const pick = (set, role, index = null) => set.parts.find(p => p.role === role && p.index === index);

/** Poses of all parts with every drawer at its stop in the list. Stops may be fractions. */
const poses = (set, at) => Object.fromEntries(set.parts.map(p => {
  const k = p.role === "upper" ? p.index : p.role === "lower" ? nx + p.index : p.role === "gem" ? nx + set.design.gem : 0;
  const [dx, dy, dz] = shift(set.design, set.q, p, at[k]);
  return [p.name, {dx, dy, dz}];
}));

/** Move every surface of a part outward by d, as a printer that lays down too much plastic does. Negative d shrinks it. */
function grow(part, d) {
  const {v, f, name} = C.world(part), at = v.map(() => []);
  for (const t of f) {
    const n = G.normal(...t.map(i => v[i]));
    for (const i of t) if (!at[i].some(o => G.dot(o, n) > .999)) at[i].push(n);
  }
  return {...part, center: undefined, name, f, v: v.map((p, i) => {
    // Least squares for "moves d along each normal", with a little damping where surfaces nearly agree.
    const A = [0, 1, 2].map(r => [0, 1, 2].map(c => at[i].reduce((s, n) => s + n[r] * n[c], r === c ? 1e-3 : 0))), b = [0, 1, 2].map(r => at[i].reduce((s, n) => s + n[r] * d, 0));
    const det = a => a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0]) + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]);
    const full = det(A), by = [0, 1, 2].map(c => det(A.map((row, r) => row.map((x, k) => k === c ? b[r] : x))) / full);
    return p.map((x, k) => x + by[k]);
  })};
}
const resize = (set, d) => ({...set, parts: set.parts.map(p => grow(p, d))});

/** Push every peg one stop from every open cell in all four directions. Open neighbours must be free all the way,
 *  walls must stop it within reach millimetres. Returns what went wrong. */
function pushes(set, design = set.design, reach = 1.6) {
  const bad = [], P = set.q.pitch;
  let free = 0, walls = 0;
  for (const i of range(nx)) for (const j of range(ny)) {
    const U = pick(set, "upper", i), L = pick(set, "lower", j), rule = design.rule[i * ny + j];
    const open = (u, v) => u >= 0 && v >= 0 && u < m && v < m && rule[u * m + v];
    for (const u of range(m)) for (const v of range(m)) if (open(u, v)) for (const [a, b] of [[1, 0], [0, 1], [-1, 0], [0, -1]]) {
      const go = open(u + a, v + b), far = go ? P : reach;
      if (go && a + b < 0) continue; // the same step was checked from the other end
      const hit = C.sweep(U, L, range(go ? 13 : 9).map(k => [{dx: (u * P + a * far * k / (go ? 12 : 8)) * set.q.sx}, {dy: (v * P + b * far * k / (go ? 12 : 8)) * set.q.sy}]));
      if (go) free++; else walls++;
      if (!go !== !!hit || hit && hit.index === 0) bad.push([i, j, u, v, a, b]);
    }
  }
  return {bad, free, walls};
}

/** Every drawer along its whole travel against the cabinet and the lid, and the gem with its drawer. */
function travel(set) {
  const bad = [], frame = [pick(set, "tray"), pick(set, "lid")];
  for (const p of set.parts) if (["upper", "lower", "gem"].includes(p.role)) for (const f of frame) {
    const hit = C.sweep(f, p, range(37).map(k => poses(set, Array(nx + ny).fill(k / 12))[p.name]));
    if (hit) bad.push([p.name, f.name, hit.index / 12, hit.point.map(x => +x.toFixed(2))]);
  }
  return bad;
}

test("every part of every level is one closed solid", () => {
  for (const {parts} of made) {
    assert.deepEqual(parts.map(p => p.role), ["tray", "lower", "lower", "lower", "upper", "upper", "upper", "lid", "gem"]);
    assert.equal(new Set(parts.map(p => p.name)).size, parts.length);
    for (const p of parts) assert.ok(G.check(p) > 1000, p.name);
  }
});

test("one print serves every level", () => {
  const bed = ({parts}) => JSON.stringify(parts.map(p => [p.name, p.v, p.f])), first = bed(made[0]);
  for (const set of [...made.slice(1), flipped]) assert.ok(bed(set) === first);
  const lower = made[0].parts.filter(p => p.role === "lower").map(p => JSON.stringify([p.v, p.f]));
  assert.equal(new Set(lower).size, 1, "lower drawers are interchangeable");
});

test("nothing overlaps at any position of a solution", () => {
  for (const set of made) {
    const at = set.design.start.slice(), list = [at.slice()];
    for (const [k, , to] of R.solve(set.design).path) { at[k] = to; list.push(at.slice()); }
    assert.equal(at[nx + set.design.gem], m - 1);
    for (const s of list) assert.deepEqual(C.collisions(set.parts, poses(set, s)), [], s.join());
  }
});

test("pegs run freely where the rules are open and stop at every wall", t => {
  for (const set of [made[0], flipped]) {
    const {bad, free, walls} = pushes(set);
    assert.deepEqual(bad, []);
    t.diagnostic(free + " open steps, " + walls + " walls");
  }
});

test("a drawer put in the wrong way up is noticed", () => {
  assert.ok(pushes(made[0], flipped.design).bad.length > 20);
});

test("drawers and gem slide between cabinet and lid", () => {
  for (const set of [made[0], made[1], made[3], flipped]) assert.deepEqual(travel(set), []);
});
