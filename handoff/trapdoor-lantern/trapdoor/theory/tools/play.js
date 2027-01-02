// Trapdoor: real play of the current plates against deck and lid, springs left out.  node play.js [ends]   (edge_retract.md)
// yaw and tilts in degrees, side and lift in mm, at the first station, mid travel and the last. v plates lift more only because the h plates are left out.
"use strict";
const path = require("path"), C = path.join(__dirname, "../../cad/"), { load } = require(C + "build.js"), L = JSON.parse(require("fs").readFileSync(C + "layouts/medium.json")), n = L.n;
(async () => {
  const cad = await load(), B = cad.buildParts(L, { detent: false }), d = B.dims, P = B.parts, at = k => k * d.pitch - d.half, vol = (a, b) => a.intersect(b).volume();
  const names = Object.keys(P), fixed = names.filter(k => !/^[hv][01]$|marble/.test(k)).map(k => P[k].solid).reduce((a, b) => a.add(b));
  const mid = { h0: [0, d.Ay, d.zh + d.hT / 2], v0: [-d.Ax, 0, d.z0 + d.vT / 2] };
  const pose = (k, s, o = {}) => { const m = mid[k], M = P[k].solid.translate(m.map(x => -x)).rotate([o.rx || 0, o.ry || 0, o.rz || 0]).translate(m); return M.translate(k[0] === "h" ? [at(s), o.l || 0, o.z || 0] : [o.l || 0, -at(s), o.z || 0]); };
  const free = (k, s, o) => vol(pose(k, s, o), fixed) < 0.01, max = f => { let lo = 0, hi = 6; if (!f(0)) return -1; for (let i = 0; i < 11; i++) { const m = (lo + hi) / 2; f(m) ? lo = m : hi = m; } return +lo.toFixed(3); };
  console.log({ pitch: d.pitch, slotR: d.slotR, pinD: d.pinD, soften: d.soften, pocketR: d.pocketR, sq: d.sq, half: d.half, Ax: d.Ax, Ay: d.Ay, guide: d.guide });
  for (const k of ["h0", "h1", "v0", "v1"]) { const go = g => max(a => { const t = k[0] === "h" ? [g * (d.half + a), 0, .02] : [0, g * (d.half + a), .02]; return P[k].solid.translate(t).intersect(fixed).volume() < 0.01; }); console.log(k, "goes past its end stations by", go(1), go(-1), "mm"); }
  if (process.argv[2] === "ends") return;
  for (const k of ["h0", "v0"]) for (const s of [0, 1.5, n - 1]) { const z = 0.02; console.log(k, s, { yaw: [max(a => free(k, s, { rz: a, z })), max(a => free(k, s, { rz: -a, z }))], side: [max(a => free(k, s, { l: a, z })), max(a => free(k, s, { l: -a, z }))], lift: max(a => free(k, s, { z: a + .001 })), rx: max(a => free(k, s, { rx: a, z: .2 })), ry: max(a => free(k, s, { ry: a, z: .2 })) }); }
})();
