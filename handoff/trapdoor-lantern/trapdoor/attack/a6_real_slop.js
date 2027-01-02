// Attack 1b: real solids. How far can a loose plate yaw, shift, lift and pitch; do blocked moves stay blocked at those extremes?
"use strict";
const path = require("path"), { load } = require("./cad_v1/trapdoor_cad.js"), { layout, solver } = require("./cad_v1/rules.js");
const name = process.argv[2], L = layout(path.join(__dirname, "../logic/samples", name + ".json")), n = L.n, N = n - 1, S = solver(L);
(async () => {
  const cad = await load(), B = cad.buildParts(L, { detent: false }), d = B.dims, P = B.parts, at = k => k * d.pitch - d.half, vol = (a, b) => a.intersect(b).volume();
  const mid = { h0: [0, 34, d.zh + 2], h1: [0, -34, d.zh + 2], v0: [-34, 0, d.z0 + 1.8], v1: [34, 0, d.z0 + 1.8] };
  const pose = (k, s, o = {}) => { const m = mid[k], M = P[k].solid.translate(m.map(x => -x)).rotate([o.rx || 0, o.ry || 0, o.rz || 0]).translate(m); return M.translate(k[0] === "h" ? [at(s) + (o.a || 0), o.l || 0, o.z || 0] : [o.l || 0, -at(s) + (o.a || 0), o.z || 0]); };
  const fixed = P.deck.solid.add(P.lid.solid), free = (k, s, o) => vol(pose(k, s, o), fixed) < 0.01;
  const max = f => { let lo = 0, hi = 6; if (!f(0)) return -1; for (let i = 0; i < 12; i++) { const m = (lo + hi) / 2; f(m) ? lo = m : hi = m; } return +lo.toFixed(3); };
  const lim = {};
  for (const k of ["h0", "v0"]) for (const s of [0, N]) { const z = 0.02; lim[k + "@" + s] = { yaw_deg: [max(a => free(k, s, { rz: a, z })), max(a => free(k, s, { rz: -a, z }))], side_mm: [max(a => free(k, s, { l: a, z })), max(a => free(k, s, { l: -a, z }))], lift_mm: max(a => free(k, s, { z: a + 0.001 })), pitch_deg: max(a => free(k, s, { [k[0] === "h" ? "ry" : "rx"]: a, z: 0.2 })), roll_deg: max(a => free(k, s, { [k[0] === "h" ? "rx" : "ry"]: a, z: 0.2 })), past_end_mm: [max(a => free(k, s, { a, z })), max(a => free(k, s, { a: -a, z }))] }; }
  console.log(name, JSON.stringify(lim));
  // every blocked move at reachable states, pushed halfway, with both plates at random slop extremes
  const Y = Math.max(...Object.values(lim).flatMap(x => x.yaw_deg)), has = (e, a, b) => e.some(x => [x, [x[1], x[0]]].some(y => JSON.stringify(y) === JSON.stringify([a, b])));
  let r = 11; const R = () => ((r = r * 48271 % 2147483647) / 2147483647) < .5 ? -1 : 1; let least = 1e9, tests = 0, seen = new Set(), slip = 1e9;
  for (const s of S.bfs(L.start).q) for (let a = 0; a < 4; a++) for (const q of [-1, 1]) for (const o of [0, 1]) {
    const t = s.slice(); t[a] += q; if (t[a] < 0 || t[a] >= n) continue; const [i, j] = a < 2 ? [a, o] : [o, a - 2], c = [N - s[i], s[2 + j]], e = [N - t[i], t[2 + j]];
    if (has(L.mazes[`h${i}v${j}`].edges, c, e)) continue; const key = [i, j, c, e].join(); if (seen.has(key)) continue; seen.add(key);
    for (let k = 0; k < 24; k++) { // worst corner: all yaw, or all shift, lifted h over dropped v
      const y = k % 2, h = pose("h" + i, (s[i] + t[i]) / 2, { rz: y * Y * R(), l: (1 - y) * 0.3 * R(), z: 0.4, a: 0.25 * R() }), v = pose("v" + j, (s[2 + j] + t[2 + j]) / 2, { rz: y * Y * R(), l: (1 - y) * 0.3 * R(), a: 0.25 * R() });
      tests++; least = Math.min(least, vol(h, v)); }
  }
  console.log(name, "blocked edges", seen.size, "slop poses", tests, "least overlap mm3", least.toFixed(1));
})();
