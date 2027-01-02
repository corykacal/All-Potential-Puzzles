// Geometry checks on the real solids. node verify.js [layout.json]
"use strict";
const { load } = require("./trapdoor_cad.js"), { layout, solver } = require("./rules.js");
(async () => {
  const cad = await load(), L = layout(process.argv[2]), S = solver(L), n = L.n;
  const A = cad.buildParts(L), B = cad.buildParts(L, { detent: false }), d = A.dims, p = d.pitch, tol = 1e-4, rep = {}, bad = [];
  const P = A.parts, F = B.parts, vol = (a, b) => a.intersect(b).volume();
  const put = (set, k, s) => set[k].solid.translate(set[k].move(k[0] === "h" ? [s, s, 0, 0] : [0, 0, s, s]));
  const hit = (tag, v) => { rep[tag] = rep[tag] || { tests: 0, worst_mm3: 0 }; rep[tag].tests++; rep[tag].worst_mm3 = Math.max(rep[tag].worst_mm3, +v.toFixed(5)); if (v > tol) bad.push([tag, v]); };
  for (const q of Object.values(P)) if (q.solid.status() !== "NoError" || q.solid.decompose().length !== 1) bad.push(["solid", q.name]);
  const fixed = ["stand", "deck", "lid", "well", "key0", "key1", "key2", "key3"], plates = ["h0", "h1", "v0", "v1"];
  for (let i = 0; i < fixed.length; i++) for (let j = 0; j < i; j++) hit("fixed pairs", vol(P[fixed[i]].solid, P[fixed[j]].solid));
  // complete by pairs: every station of every plate against everything fixed, then partway with the spring nubs removed
  for (const k of plates) for (let s = 0; s < n; s++) { const m = put(P, k, s); for (const f of fixed) hit("plate at stop vs fixed", vol(m, P[f].solid)); hit("marble in well vs plate", vol(P.marble.solid.translate(d.ballRest), m)); }
  for (const k of plates) for (let s = -0.03; s <= n - 1 + 0.03; s += 0.25) { const m = put(F, k, s); for (const f of fixed) hit("plate mid-move vs fixed", vol(m, P[f].solid)); }
  let nub = 0; for (const k of plates) for (const t of [0.3, 0.5]) nub = Math.max(nub, vol(put(P, k, 1 + t), P.deck.solid)); rep.nub_overlap_midmove_mm3 = +nub.toFixed(2);
  const grid = [...Array(4 * (n - 1) + 1).keys()].map(i => i / 4);
  for (const a of grid) for (const b of grid) { hit("h0 vs h1", vol(put(F, "h0", a), put(F, "h1", b))); hit("v0 vs v1", vol(put(F, "v0", a), put(F, "v1", b))); }
  // crossings: every reachable state and every reachable move, projected on each h/v pair
  const { q } = S.bfs(L.start), seen = new Set(); let moves = 0, minGap = 9;
  for (const u of q) for (const v of S.next(u)) { moves++; for (const i of [0, 1]) for (const j of [0, 1]) for (const t of [0, 0.25, 0.5, 0.75]) {
    const a = u[i] + t * (v[i] - u[i]), b = u[2 + j] + t * (v[2 + j] - u[2 + j]), key = [i, j, a, b].join(); if (seen.has(key)) continue; seen.add(key);
    const H = put(P, "h" + i, a), V = put(P, "v" + j, b); hit("reachable h x v", vol(H, V)); if (!t) minGap = Math.min(minGap, H.minGap(V, 1));
  } }
  rep.reachable_states = q.length; rep.reachable_moves = moves / 2; rep.min_gap_h_v_mm = +minGap.toFixed(3);
  // and the rules are really enforced: every closed edge between neighbouring cells must collide
  let closed = 0, leaks = 0; const has = (e, a, b) => e.some(x => JSON.stringify(x) === JSON.stringify([a, b]) || JSON.stringify(x) === JSON.stringify([b, a]));
  for (const i of [0, 1]) for (const j of [0, 1]) for (let c = 0; c < n; c++) for (let r = 0; r < n; r++) for (const [dc, dr] of [[1, 0], [0, 1]]) {
    if (c + dc >= n || r + dr >= n || has(L.mazes[`h${i}v${j}`].edges, [c, r], [c + dc, r + dr])) continue;
    closed++; if (vol(put(F, "h" + i, n - 1 - c - dc / 2), put(F, "v" + j, r + dr / 2)) < 1) leaks++;
  }
  rep.closed_edges = closed; rep.closed_edges_not_blocked = leaks; if (leaks) bad.push(["leak", leaks]);
  // full solution replay, all ten solids at quarter steps
  const path = S.path(L.start, L.home); rep.solution_clicks = path && path.length - 1;
  if (path) for (let k = 0; k + 1 < path.length; k++) for (const t of [0, 0.25, 0.5, 0.75]) {
    const s = path[k].map((x, i) => x + t * (path[k + 1][i] - x)), m = plates.map((z, i) => F[z].solid.translate(F[z].move(s)));
    for (let a = 0; a < 4; a++) for (let b = 0; b < a; b++) hit("solution replay", vol(m[a], m[b]));
  }
  // marble route at home: straight drop, then the run to the dish
  const H = plates.map(z => P[z].solid.translate(P[z].move(L.home))), all = [...H, ...fixed.map(f => P[f].solid)];
  const gz = y => d.dishZ + d.ballD / 2 + (y - d.dishY) * d.tan + 0.35;
  for (let z = d.ballRest[2]; z > gz(0); z -= 0.5) for (const s of all) hit("marble drop", vol(P.marble.solid.translate([0, 0, z]), s));
  for (let y = 0; y >= d.dishY; y -= 1) for (const s of all) hit("marble run", vol(P.marble.solid.translate([0, y, gz(y) + (1 / Math.cos(Math.atan(d.tan)) - 1) * 9.5]), s));
  // assembly: straight down, one part at a time, at the start position
  const home = L.start, fix = (k, s) => P[k].solid.translate(P[k].move(s)), seq = [["stand"], ["deck"], ["v0"], ["v1"], ["h0"], ["h1"], ["lid", "well"]], done = [];
  for (const g of seq) { for (let z = 0; z <= 30; z += 0.5) for (const a of g) for (const b of done) hit("assembly drop", vol(fix(a, home).translate([0, 0, z]), b)); g.forEach(a => done.push(fix(a, home))); }
  for (let z = 0; z <= 15; z += 0.5) hit("well up into lid", vol(P.well.solid.translate([0, 0, -z - 0.001]), P.lid.solid));
  for (let i = 0; i < 4; i++) { const k = P["key" + i], c = k.axis, spin = a => k.solid.translate([-c.x, -c.y, 0]).rotate([0, 0, a]).translate([c.x, c.y, 0]);
    for (let z = 0; z <= 25; z += 0.5) for (const b of done) hit("key insert", vol(spin(90).translate([0, 0, z]), b));
    for (let a = 0; a <= 90; a += 10) for (const b of done) hit("key turn", vol(spin(a), b));
    let v = 0; for (const b of done) v += vol(k.solid.translate([0, 0, 1]), b); if (v < 1) bad.push(["key does not hold", i]); }
  // things held down
  for (const k of plates) { let v = 0; for (const s of [0, 2, 4]) v = vol(put(F, k, s).translate([0, 0, 1]), P.lid.solid); rep["lift 1mm blocked " + k] = v > 1; }
  // overhangs beyond 45 degrees in print pose, by height
  rep.overhang = {};
  for (const q of [...Object.values(P).filter(q => !q.bought && !/key[123]/.test(q.name)).map(q => [q.name, cad.printPose(q)]), ["ball_half", A.extra.ball_half]]) {
    const m = q[1].getMesh(), V = (i, c) => m.vertProperties[m.triVerts[i] * m.numProp + c], by = {};
    for (let t = 0; t < m.numTri; t++) { const a = [0, 1, 2].map(k => [0, 1, 2].map(c => V(3 * t + k, c))), u = a[1].map((x, c) => x - a[0][c]), w = a[2].map((x, c) => x - a[0][c]);
      const N = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]], l = Math.hypot(...N), z = (a[0][2] + a[1][2] + a[2][2]) / 3;
      if (z > 0.05 && N[2] / l < -0.72) { const k = z.toFixed(1); by[k] = (by[k] || 0) + l / 2; } }
    rep.overhang[q[0]] = Object.fromEntries(Object.entries(by).filter(e => e[1] > 0.5).map(([k, v]) => [k, +v.toFixed(1)]));
  }
  console.log(JSON.stringify(rep, null, 1)); console.log(bad.length ? "FAIL " + JSON.stringify(bad.slice(0, 12)) + bad.length : "PASS");
})();
