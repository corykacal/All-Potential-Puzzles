/* node build.js layout.json outdir
   Writes outdir/stl (assembled pose), outdir/print (bed pose) and the three motion files for shared/check.py:
     rest.json   printed shapes, every station of the solution, and the moves that must be blocked
     moves.json  the whole solution and the gem's trip, with springs drawn pressed in
     build.json  assembly order                                                                                        */
"use strict";
const fs = require("fs"), path = require("path"), S = require("./solids.js"), H = require("./housing.js"), { D, bearing, mod, stl } = S;
async function kit(L) {
  const K = await S.kernel(), P = {}, F = {};
  P.base = H.base(K, L); P.core = S.core(K, L); P.ring = S.ring(K, L); P.roof = H.roof(K, L); P.door = H.door(K, L);
  for (let i = 0; i < 4; i++) P["wheel" + i] = S.wheel(K, L, i); for (let j = 0; j < 3; j++) P["bar" + j] = S.bar(K, L, j);
  for (let i = 0; i < 4; i++) F["wheel" + i + "_seat"] = S.wheel(K, L, i, "seat"); for (let j = 0; j < 3; j++) { F["bar" + j + "_seat"] = S.bar(K, L, j, "seat"); F["bar" + j + "_flex"] = S.bar(K, L, j, true); }
  F.core_flex = S.core(K, L, true); F.ring_flex = S.ring(K, L, true); for (let i = 0; i < 4; i++) F["wheel" + i + "_flex"] = S.wheel(K, L, i, true);
  const gem = K.M.sphere(D.gemR, 96).translate([D.pocketR, 0, 3 * D.pitch + D.gemR + 0.02]).rotate([0, 0, bearing(L.pocket[0])]);
  // bed poses
  const down = m => m.translate([0, 0, -m.boundingBox().min[2]]), B = {};
  for (const n in P) B[n] = down(n.startsWith("wheel") ? P[n].rotate([180, 0, 0]) : n === "roof" ? P[n].rotate([180, 0, 0]) : n.startsWith("bar") ? P[n].rotate([0, 0, -60 * L.sites[+n[3]]]).rotate([0, 90, 0]) : n === "core" ? P[n].rotate([0, 0, -S.coreAt(L)]).rotate([90, 0, 0]).rotate([0, 0, 90]) : P[n]);
  return { K, P, F, gem, B };
}
module.exports = { kit };
if (require.main === module) (async () => {
  const L = JSON.parse(fs.readFileSync(process.argv[2])), out = process.argv[3], { P, F, gem, B } = await kit(L);
  for (const d of ["stl", "print"]) fs.mkdirSync(path.join(out, d), { recursive: true });
  for (const [n, m] of [...Object.entries(P), ...Object.entries(F), ["gem", gem]]) fs.writeFileSync(path.join(out, "stl", n + ".stl"), stl(m));
  for (const [n, m] of Object.entries(B)) fs.writeFileSync(path.join(out, "print", n + ".stl"), stl(m));
  const files = require("./motion.js").plans(L); for (const n in files) fs.writeFileSync(path.join(out, "stl", n + ".json"), JSON.stringify(files[n]));
  for (const n in P) { const b = B[n].boundingBox(); console.log(n.padEnd(7), "bodies", P[n].decompose().length, "volume", (P[n].volume() / 1000).toFixed(1).padStart(6), "cm3  bed", b.max.map((v, k) => (v - b.min[k]).toFixed(1)).join(" x ")); }
  console.log("total", (Object.values(P).reduce((a, m) => a + m.volume(), 0) / 1000).toFixed(0), "cm3 solid");
})();
