// Checks on the real solids, for one layout. node verify.js [layout.json]   (marble hold and release: marble_check.py)
"use strict";
const { load } = require("./build.js"), { layout, solver } = require("./rules.js");
(async () => {
  const cad = await load(), L = layout(process.argv[2]), S = solver(L), n = L.n, tol = 2e-3;
  const A = cad.buildParts(L), P = A.parts, F = cad.buildParts(L, { detent: false }).parts, d = A.dims, rep = {}, bad = [];
  const vol = (a, b) => a.intersect(b).volume(), plates = ["h0", "h1", "v0", "v1"], fixed = ["stand", "deck", "lid", "key0", "key1", "key2", "key3"];
  const put = (set, k, s) => set[k].solid.translate(set[k].move([s, s, s, s]));
  const clear = (tag, v) => { const r = rep[tag] = rep[tag] || { tests: 0, worst_mm3: 0 }; r.tests++; r.worst_mm3 = Math.max(r.worst_mm3, +v.toFixed(4)); if (v > tol) bad.push([tag, +v.toFixed(3)]); };
  const block = (tag, v, need = 1) => { const r = rep[tag] = rep[tag] || { tests: 0, least_mm3: 1e9 }; r.tests++; r.least_mm3 = Math.min(r.least_mm3, +v.toFixed(2)); if (v < need) bad.push([tag, +v.toFixed(3)]); };
  for (const q of Object.values(P)) if (q.solid.status() !== "NoError" || q.solid.decompose().length !== 1) bad.push(["solid", q.name]);
  for (let i = 0; i < fixed.length; i++) for (let j = 0; j < i; j++) clear("fixed parts clear each other", vol(P[fixed[i]].solid, P[fixed[j]].solid));
  // plates against the housing: at each stop with springs, in between without (the springs flex there)
  for (const k of plates) {
    for (let s = 0; s < n; s++) for (const f of fixed) clear("plate at each stop, springs relaxed", vol(put(P, k, s), P[f].solid));
    for (let s = 0; s <= n - 1; s += 0.125) for (const f of fixed) clear("plate between stops", vol(put(F, k, s), P[f].solid));
    for (let s = 0; s < n - 1; s++) block("click: spring nub meets the wall half way", vol(put(P, k, s + 0.5), P.deck.solid), 0.3);
    for (const s of [-0.5, n - 0.5]) block("end stop half a step past each end", vol(put(F, k, s), P.deck.solid), 5);
  }
  for (let a = 0; a <= n - 1; a += 0.5) for (let b = 0; b <= n - 1; b += 0.5) { clear("h0 and h1 apart", vol(put(F, "h0", a), put(F, "h1", b))); clear("v0 and v1 apart", vol(put(F, "v0", a), put(F, "v1", b))); }
  rep.least_gap_plate_to_lid_or_stand_mm = 9;
  for (const k of plates) for (let s = 0; s <= n - 1; s += 0.25) for (const f of ["lid", "stand", "key0", "key1", "key2", "key3"]) {
    const g = put(F, k, s).minGap(P[f].solid, 2); rep.least_gap_plate_to_lid_or_stand_mm = Math.min(rep.least_gap_plate_to_lid_or_stand_mm, +g.toFixed(3)); if (g < 0.25) bad.push(["plate too close to " + f, k + "@" + s]);
  }
  // every reachable state and move; every closed edge
  const { q } = S.bfs(L.start), seen = new Set(); let moves = 0, gap = 9;
  for (const u of q) for (const v of S.next(u)) { moves++; for (const i of [0, 1]) for (const j of [0, 1]) for (const t of [0, 0.25, 0.5, 0.75]) {
    const a = u[i] + t * (v[i] - u[i]), b = u[2 + j] + t * (v[2 + j] - u[2 + j]), key = [i, j, a, b].join(); if (seen.has(key)) continue; seen.add(key);
    const H = put(F, "h" + i, a), V = put(F, "v" + j, b); clear("pins in mazes, all reachable states and moves", vol(H, V)); if (!t) gap = Math.min(gap, H.minGap(V, 1));
    if (!t) block("v plate cannot lift 1 mm", vol(H, V.translate([0, 0, 1])));
  } }
  rep.reachable = { states: q.length, moves: moves / 2, least_gap_pin_to_plate_mm: +gap.toFixed(3) };
  const has = (e, a, b) => e.some(x => JSON.stringify(x) === JSON.stringify([a, b]) || JSON.stringify(x) === JSON.stringify([b, a]));
  for (const i of [0, 1]) for (const j of [0, 1]) for (let c = 0; c < n; c++) for (let r = 0; r < n; r++) for (const [dc, dr] of [[1, 0], [0, 1]]) {
    if (c + dc >= n || r + dr >= n || has(L.mazes[`h${i}v${j}`].edges, [c, r], [c + dc, r + dr])) continue;
    block("closed maze edge stops the pin", vol(put(F, "h" + i, n - 1 - c - dc / 2), put(F, "v" + j, r + dr / 2)));
  }
  const way = S.path(L.start, L.home); rep.solution_clicks = way ? way.length - 1 : null; if (!way) bad.push(["no solution"]);
  for (const k of ["h0", "h1"]) for (let s = 0; s < n; s++) block("h plate cannot lift 1 mm", vol(put(F, k, s).translate([0, 0, 1]), P.lid.solid));
  // marble: resting on the closed jaws, then the way out at home
  const pose = (k, s) => P[k].solid.translate(P[k].move(s)), ball = (x, y, z) => P.marble.solid.translate([x, y, z]);
  const home = [...plates.map(k => pose(k, L.home)), ...fixed.map(f => P[f].solid)], g = d.dishZ + d.rb - d.dishY * d.tan + 0.3;
  for (let z = d.restZ; z > g; z -= 0.5) for (const s of home) clear("marble drops clear at home", vol(ball(0, 0, z), s));
  for (let y = 0; y >= d.dishY + 3; y -= 1) for (const s of home) clear("marble rolls out clear", vol(ball(0, y, g + y * d.tan), s));
  // assembly straight down, with all pins at the start holes and again with all at home
  for (const at of [L.start, L.home]) { const done = [P.stand.solid]; for (const k of ["deck", "v0", "v1", "h0", "h1", "lid"]) { const s = pose(k, at); for (let z = 0; z <= 24; z += 0.75) for (const b of done) clear("assembly, straight down", vol(s.translate([0, 0, z]), b)); done.push(s); } }
  // wrong plates: swapped with its twin, or upside down, must leave something standing proud
  const other = { h0: "h1", h1: "h0", v0: "v1", v1: "v0" };
  for (const k of plates) for (let s = 0; s < n; s++) {
    const t = P[other[k]].move([s, s, s, s]), z = k[0] === "h" ? d.zh + d.hT / 2 : d.z0 + d.vT / 2, hull = P.deck.solid.add(P.lid.solid);
    block("twin in the wrong bay does not seat", vol(F[k].solid.rotate([0, 0, 180]).translate(t), hull), 20);
    for (const r of [[180, 0, 0], [0, 180, 0]]) block("upside down plate does not seat", vol(F[k].solid.translate([0, 0, -z]).rotate(r).translate([0, 0, z]).translate(P[k].move([s, s, s, s])), hull), 20);
  }
  // keys
  const shell = ["stand", "deck", "lid"].map(k => P[k].solid);
  for (let i = 0; i < 4; i++) {
    const c = P["key" + i].axis, turn = (set, a) => set["key" + i].solid.translate([-c.x, -c.y, 0]).rotate([0, 0, a]).translate([c.x, c.y, 0]);
    for (let z = 0; z <= 24; z += 0.75) for (const b of shell) clear("key goes in", vol(turn(F, 90).translate([0, 0, z]), b));
    for (let a = 0; a <= 90; a += 7.5) for (const b of shell) clear("key turns (fingers flexed)", vol(turn(F, a), b));
    for (const a of [0, 90]) clear("key clicked in, fingers relaxed", vol(turn(P, a), P.lid.solid));
    for (const a of [20, 45, 70]) block("key click: fingers pressed in between", vol(turn(P, a), P.lid.solid), 0.3);
    block("locked key cannot lift 1 mm", vol(turn(F, 0).translate([0, 0, 1]), P.stand.solid));
  }
  console.log(JSON.stringify(rep, null, 1).replace(/\{\n\s+/g, "{ ").replace(/,\n\s{3,}/g, ", ").replace(/\n\s+\}/g, " }"));
  const by = {}; for (const [k, v] of bad) (by[k] = by[k] || []).push(v);
  console.log(bad.length ? "FAIL " + Object.entries(by).map(([k, v]) => `${k}: ${v.length} (e.g. ${v.slice(0, 4)})`).join("; ") : "PASS");
  process.exitCode = bad.length ? 1 : 0;
})();
