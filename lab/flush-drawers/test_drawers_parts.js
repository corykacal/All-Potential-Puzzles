"use strict";
// Checks for the printable solids of Drawers. Run from the repository root:
//   node --test lab/flush-drawers/test_drawers_parts.js
//
// Everything is measured on the solids a slicer would get, with the exact sweeps
// of lab/engine. Forces are estimates for PLA. Warping, friction and the feel of
// the click need a print. Whole solutions, printing and assembly are checked by
//   node lab/engine/check.js lab/flush-drawers/drawers 0 --level 0
const test = require("node:test"), assert = require("node:assert");
const {straight, turn, resting} = require("../engine/sweep.js");
const D = require("./drawers-parts.js"), R = require("./rules.js"), {shift} = require("./dump.js");
const G = globalThis.PuzzleGeometry;
const kit = require("./sample-drawers.json"), kits = require("./kits-drawers.json"), {nx, ny, m} = kit;

const range = n => Array.from({length: n}, (_, i) => i);

/** One level with everything shut: solids in place, the same solids on the print bed, sizes and rules. */
function make(kit, level, settings) {
  const {parts, q} = D.parts(kit, level, settings);
  return {q, design: R.design(kit, level), bed: parts, parts: parts.map(p => ({name: p.name, role: p.role, index: p.index, v: G.assemble(p).v, f: p.f}))};
}
const levels = range(kit.levels.length).map(n => make(kit, n)), first = levels[0];
// The same print with every upper drawer turned over, so both sides of every maze get checked.
const flipped = make(kit, {...kit.levels[0], pose: [1, 1, 1]});

const pick = (set, role, index = null) => set.parts.find(p => p.role === role && p.index === index);
const way = (set, part, stops) => shift(set.design, set.q, part, stops); // how far a part moves for so many stops
const at = (set, part, stop) => { const [dx, dy, dz] = way(set, part, stop); return {dx, dy, dz}; };

/** Move every surface outward by d, as a printer that lays down too much plastic does. Negative d shrinks the parts. */
function resize(set, d) {
  const det = (a, b, c) => G.dot(a, G.cross(b, c));
  return {...set, parts: set.parts.map(({v, f, ...rest}) => {
    const sides = v.map(() => []);
    for (const t of f) {
      const n = G.normal(...t.map(i => v[i]));
      for (const i of t) if (!sides[i].some(o => G.dot(o, n) > .999)) sides[i].push(n);
    }
    return {...rest, f, v: v.map((p, i) => {
      // Least squares for "moves d along each normal", with a little damping where surfaces nearly agree.
      const A = [0, 1, 2].map(r => [0, 1, 2].map(c => sides[i].reduce((s, n) => s + n[r] * n[c], r === c ? 1e-3 : 0)));
      const b = [0, 1, 2].map(r => sides[i].reduce((s, n) => s + n[r] * d, 0));
      return p.map((x, c) => x + det(...A.map((col, k) => k === c ? b : col)) / det(...A)); // A is symmetric
    })};
  })};
}
const larger = resize(first, .1), smaller = resize(first, -.1);

/** Push every peg one stop from every open cell in all four directions, with the other drawer up to `off` stops away
 *  from its stop. Open neighbours must be free all the way. A wall must stop the peg within 1.7 mm. */
function pushes(set, {design = set.design, off = [0]} = {}) {
  const bad = [];
  let free = 0, walls = 0;
  for (const i of range(nx)) for (const j of range(ny)) {
    const U = pick(set, "upper", i), L = pick(set, "lower", j), rule = design.rule[i * ny + j];
    const open = (u, v) => u >= 0 && v >= 0 && u < m && v < m && rule[u * m + v];
    for (const u of range(m)) for (const v of range(m)) if (open(u, v)) for (const [a, b] of [[1, 0], [0, 1], [-1, 0], [0, -1]]) {
      const go = open(u + a, v + b), [A, B, s, t] = a ? [U, L, u, v] : [L, U, v, u];
      if (go && a + b < 0) continue; // the same step was checked from the other end
      for (const o of go ? off : [0]) {
        const hit = straight(A, B, way(set, A, a + b), {poseA: at(set, A, s), poseB: at(set, B, t + o)});
        if (go) free++; else walls++;
        if (go ? hit.width : hit.width < 2 || hit.at > 1.7) bad.push([i, j, u, v, a, b, o, hit.width, hit.at]);
      }
    }
  }
  return {bad, free, walls};
}

test("every part of every level is one closed solid", () => {
  for (const {bed} of [...levels, ...kits.map(k => make(k, 0))]) {
    assert.deepEqual(bed.map(p => p.role), ["tray", "lower", "lower", "lower", "upper", "upper", "upper", "lid", "gem"]);
    assert.equal(new Set(bed.map(p => p.name)).size, bed.length);
    for (const p of bed) assert.ok(G.check(p) > 1000, p.name);
  }
});

test("one print serves every level", () => {
  const solids = set => JSON.stringify(set.bed.map(p => [p.name, p.v, p.f]));
  for (const set of [...levels.slice(1), flipped]) assert.ok(solids(set) === solids(first));
  const lower = first.bed.filter(p => p.role === "lower").map(p => JSON.stringify([p.v, p.f]));
  assert.equal(new Set(lower).size, 1, "lower drawers are interchangeable");
});

test("nothing overlaps shut or at the end of a solution", () => {
  const seen = new Set(); // levels share most of their positions
  for (const set of levels) {
    const end = R.replay(set.design, R.solve(set.design).path), {gem, pose} = set.design;
    assert.equal(end[nx + gem], m - 1);
    for (const stops of [Array(nx + ny).fill(0), end]) {
      const placed = set.parts.map(p => {
        const stop = {upper: stops[p.index], lower: stops[nx + p.index], gem: stops[nx + gem]}[p.role] ?? 0;
        return {...p, pose: at(set, p, stop), key: [p.name, stop, {upper: pose[p.index], gem}[p.role]].join()};
      });
      placed.forEach((a, k) => placed.slice(k + 1).forEach(b => {
        if (seen.size === seen.add(a.key + " " + b.key).size) return;
        assert.equal(resting(a, b, {poseA: a.pose, poseB: b.pose}), 0, a.name + " in " + b.name);
      }));
    }
  }
  // With every drawer turned over some pegs stand where the rules say wall, and only those overlap.
  for (const i of range(nx)) for (const j of range(ny))
    assert.equal(resting(pick(flipped, "lower", j), pick(flipped, "upper", i)) > 2, !flipped.design.rule[i * ny + j][0]);
});

test("pegs run freely where the rules are open and stop at every wall", t => {
  for (const set of [first, flipped]) {
    const {bad, free, walls} = pushes(set);
    assert.deepEqual(bad, []);
    t.diagnostic(free + " open steps, " + walls + " walls");
  }
});

test("the same with parts 0.2 mm larger or smaller and drawers left 0.4 mm off their stops", () => {
  assert.deepEqual(pushes(larger, {off: [-.4 / 9, .4 / 9]}).bad, []);
  assert.deepEqual(pushes(smaller).bad, []);
});

test("a drawer put in the wrong way up is noticed", () => {
  assert.ok(pushes(first, {design: flipped.design}).bad.length > 20);
});

test("drawers slide, stay flat and cannot leave", () => {
  for (const set of [first, larger, smaller]) for (const p of set.parts) if (p.role === "upper" || p.role === "lower") {
    const tray = pick(set, "tray"), lid = pick(set, "lid"), [x, y] = way(set, p, .25);
    for (const f of [tray, lid]) assert.equal(straight(p, f, way(set, p, m - 1)).width, 0, p.name + " runs along " + f.name);
    const shut = straight(p, tray, [-x, -y, 0]);
    assert.ok(shut.width > 4 && shut.at < .6, p.name + " ends flush when it is pushed in");
    if (p.role === "upper") { // a lower drawer is held by its pegs, which the tests above push against every wall
      const out = straight(p, tray, [x, y, 0], {poseA: at(set, p, m - 1)});
      assert.ok(out.width > 3 && out.at < .8, p.name + " stays in the cabinet");
    }
    for (const s of range(m)) {
      const up = straight(p, lid, [0, 0, 9], {poseA: at(set, p, s)});
      assert.ok(up.width > 3, p.name + " is held down at stop " + s);
    }
  }
});

test("the gem slides with its drawer and comes out only at the last stop", () => {
  for (const gem of range(ny)) {
    const set = make(kit, {...kit.levels[0], gem}), g = pick(set, "gem"), lid = pick(set, "lid"), others = set.parts.filter(p => p !== g && p !== lid);
    assert.equal(straight(g, lid, way(set, g, m - 1)).width, 0);
    const lift = (s, by = [0, 0, 45]) => straight(g, lid, by, {poseA: at(set, g, s)});
    for (const s of [0, .5, 1, 1.5, 2, 2.5]) assert.ok(lift(s).width > 2, "held at stop " + s);
    for (const s of [0, 1, 2]) for (const axis of [[1, 0, 0], [0, 1, 0]]) for (const angle of [-1, 1]) {
      const pose = at(set, g, s), pivot = [set.q.cx[gem], set.q.gemY + pose.dy, 20];
      const hits = [lid, ...others].map(p => turn(g, p, {axis, pivot, angle}, {poseA: pose, poseB: p.role === "lower" && p.index === gem ? pose : null}));
      assert.ok(hits.some(hit => hit.width > 1 && hit.at < .12), "cannot be tipped out at stop " + s);
    }
    assert.equal(lift(m - 1).width, 0);
    for (const p of others) assert.equal(straight(g, p, [0, 0, 45], {poseA: at(set, g, m - 1), poseB: p.role === "lower" ? at(set, p, m - 1) : null}).width, 0);
  }
});

test("the lid slides on from the back, clicks, and is held on all other sides", () => {
  const plain = make(kit, 0, {snap: 0});
  for (const [set, low, high] of [[plain, 0, 0], [first, .3, .8], [larger, .3, 1], [smaller, .2, .7]]) {
    const lid = pick(set, "lid"), tray = pick(set, "tray"), off = straight(lid, tray, [0, 190, 0]);
    assert.ok(off.width >= low && off.width <= high, "bends the strips by " + off.width + " mm");
    for (const by of [[0, -4, 0], [4, 0, 0], [-4, 0, 0], [0, 0, 4]]) {
      const hit = straight(lid, tray, by);
      assert.ok(hit.width > 1 && hit.at < .8, "held against " + by);
    }
  }
});

test("the gem is too large for the small parts gauge", t => {
  // Narrowest tube that lets the gem through: for every direction, the widest distance across its shadow.
  const {v} = pick(first, "gem");
  let tube = Infinity;
  for (const k of range(800)) {
    const z = (k + .5) / 800, r = Math.sqrt(1 - z * z), a = k * 2.399963, d = [r * Math.cos(a), r * Math.sin(a), z];
    let across = 0;
    for (const p of v) for (const o of v) { const s = G.sub(p, o), along = G.dot(s, d); across = Math.max(across, G.dot(s, s) - along * along); }
    tube = Math.min(tube, Math.sqrt(across));
  }
  t.diagnostic("needs a tube of " + tube.toFixed(1) + " mm");
  assert.ok(tube > 31.7);
});

/** Force in newtons that breaks a maze wall when a peg pushes against it, the worst of every open cell and direction.
 *  Flat finite elements with 1 mm cells on the cut through the middle of the drawer, held at its edges. */
function wallForce({v, f}, {q, rules, i}) {
  const {lo, hi} = G.bounds(v), z = (lo[2] + hi[2]) / 2, NX = Math.round(hi[0] - lo[0]), NY = Math.round(hi[1] - lo[1]), w = 2 * NY + 6, n = 2 * (NX + 1) * (NY + 1);
  const cross = range(NY).map(() => []), solid = range(NX).map(() => new Uint8Array(NY)), X = a => lo[0] + a + .5, Y = b => lo[1] + b + .5;
  for (const t of f) {
    const p = [];
    for (const k of [0, 1, 2]) {
      const a = v[t[k]], b = v[t[(k + 1) % 3]], s = (z - a[2]) / (b[2] - a[2]);
      if (a[2] < z !== b[2] < z) p.push([a[0] + (b[0] - a[0]) * s, a[1] + (b[1] - a[1]) * s]);
    }
    if (p.length) for (const b of range(NY)) if (p[0][1] < Y(b) !== p[1][1] < Y(b)) cross[b].push(p[0][0] + (p[1][0] - p[0][0]) * (Y(b) - p[0][1]) / (p[1][1] - p[0][1]));
  }
  for (const a of range(NX)) for (const b of range(NY)) solid[a][b] = cross[b].filter(x => x < X(a)).length % 2;
  // Stiffness of one square cell in plane stress. Corners in the order (0,0) (1,0) (1,1) (0,1).
  const E = 2800, nu = .35, D = [[1, nu, 0], [nu, 1, 0], [0, 0, (1 - nu) / 2]].map(r => r.map(x => x * E / (1 - nu * nu)));
  const strain = (a, b) => {
    const dx = [b - 1, 1 - b, b, -b], dy = [a - 1, -a, a, 1 - a];
    return [dx.flatMap(x => [x, 0]), dy.flatMap(y => [0, y]), dx.flatMap((x, k) => [dy[k], x])];
  };
  const stress = B => D.map(r => range(8).map(c => r.reduce((s, x, k) => s + x * B[k][c], 0))), K = range(8).map(() => Array(8).fill(0)), g = .5 / Math.sqrt(3);
  for (const a of [.5 - g, .5 + g]) for (const b of [.5 - g, .5 + g]) {
    const B = strain(a, b), T = stress(B);
    for (const r of range(8)) for (const c of range(8)) K[r][c] += q.high / 4 * (B[0][r] * T[0][c] + B[1][r] * T[1][c] + B[2][r] * T[2][c]);
  }
  const ids = (a, b) => [[a, b], [a + 1, b], [a + 1, b + 1], [a, b + 1]].flatMap(([c, d]) => [2 * (c * (NY + 1) + d), 2 * (c * (NY + 1) + d) + 1]);
  const held = id => { const node = id >> 1, a = Math.floor(node / (NY + 1)), b = node % (NY + 1); return a === 0 || a === NX || id % 2 && (b === 0 || b === NY); };
  const L = new Float64Array(n * w); // one column after another, from the diagonal down
  for (const a of range(NX)) for (const b of range(NY)) if (solid[a][b]) ids(a, b).forEach((r, k, all) => all.forEach((c, l) => { if (r >= c && !held(r) && !held(c)) L[c * w + r - c] += K[k][l]; }));
  for (let c = 0; c < n; c++) { // Cholesky
    if (!L[c * w]) L[c * w] = 1;
    const d = Math.sqrt(L[c * w]), last = Math.min(w, n - c);
    for (let k = 0; k < last; k++) L[c * w + k] /= d;
    for (let r = 1; r < last; r++) { const x = L[c * w + r]; if (x) for (let k = r, o = (c + r) * w - r; k < last; k++) L[o + k] -= x * L[c * w + k]; }
  }
  let worst = Infinity;
  rules.forEach((rule, j) => range(m * m).filter(k => rule[k]).forEach(k => [[1, 0], [-1, 0], [0, 1], [0, -1]].forEach(([ex, ey]) => {
    const px = q.cx[j] - q.sx * Math.floor(k / m) * q.pitch, py = q.cy[i] + q.mid * q.pitch + q.sy * (k % m) * q.pitch, near = [];
    for (const a of range(NX)) for (const b of range(NY)) {
      const along = (X(a) - px) * ex + (Y(b) - py) * ey, side = (X(a) - px) * ey + (Y(b) - py) * ex;
      if (solid[a][b] && along > 0 && along < q.pitch && Math.abs(side) < 1) near.push([along, a, b]);
    }
    if (!near.length) return;
    const from = Math.min(...near.map(x => x[0])), met = near.filter(x => x[0] < from + .6), u = new Float64Array(n);
    for (const [, a, b] of met) ids(a, b).forEach((id, l) => { if (!held(id)) u[id] += 40 * (l % 2 ? ey : ex) / met.length / 4; });
    for (let c = 0; c < n; c++) { const x = u[c] /= L[c * w]; if (x) for (let l = 1; l < w && c + l < n; l++) u[c + l] -= L[c * w + l] * x; }
    for (let c = n - 1; c >= 0; c--) { let x = u[c]; for (let l = 1; l < w && c + l < n; l++) x -= L[c * w + l] * u[c + l]; u[c] = x / L[c * w]; }
    const T = stress(strain(.5, .5));
    for (const a of range(NX)) for (const b of range(NY)) if (solid[a][b] && Math.hypot(X(a) - px - ex * from, Y(b) - py - ey * from) > 2) {
      const all = ids(a, b), [sx, sy, sh] = T.map(r => r.reduce((s, x, l) => s + x * u[all[l]], 0));
      worst = Math.min(worst, 40 * 50 / Math.sqrt(sx * sx - sx * sy + sy * sy + 3 * sh * sh)); // PLA gives way at about 50 MPa along its lines
    }
  })));
  return worst;
}

test("pegs hold 40 N, maze walls 60 N, and no drawer jams on an off-centre pull", t => {
  const {q} = first, peg = 22 * Math.PI * q.pin ** 3 / 32 / (q.lift + q.high - .8); // pushed at its tip, 22 MPa across the layers
  t.diagnostic("a peg holds " + peg.toFixed(0) + " N");
  assert.ok(q.pin >= 5 && peg >= 40);
  const force = [first, ...kits.map(k => make(k, 0))].flatMap(set => range(nx).map(i => wallForce(pick(set, "upper", i), {q, i, rules: range(ny).map(j => set.design.rule[i * ny + j])})));
  t.diagnostic("the weakest walls of each side drawer hold " + force.map(x => x.toFixed(0)).join(", ") + " N");
  assert.ok(Math.min(...force) >= 60);
  // A pull on the edge of a bar locks when its guide is shorter than width times friction. Friction is 0.35.
  for (const role of ["upper", "lower"]) {
    const axis = role === "upper" ? 0 : 1, b = G.bounds(pick(first, role, 0).v), c = G.bounds(pick(first, "tray").v), out = way(first, pick(first, role, 0), m - 1)[axis];
    const guide = Math.min(...[0, out].map(s => Math.min(b.hi[axis] + s, c.hi[axis]) - Math.max(b.lo[axis] + s, c.lo[axis]))), margin = guide / .7 / (b.hi[1 - axis] - b.lo[1 - axis]) * 2;
    t.diagnostic(role + " drawer: margin " + margin.toFixed(1));
    assert.ok(margin >= 1.5);
  }
});
