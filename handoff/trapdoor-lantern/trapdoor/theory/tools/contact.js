// Lantern: where does a tooth really meet a rim block when the bar stands off its stop?  node contact.js layout.json
// Edge_retract.md part B needs the contact angle for every bar offset up to half a click (4 mm), from the CAD solids.
"use strict";
const fs = require("fs"), path = require("path"), C = path.join(__dirname, "../../../lantern/final/cad"), { kit } = require(C + "/build.js"), mod = (x, y) => ((x % y) + y) % y;
(async () => {
  const L = JSON.parse(fs.readFileSync(process.argv[2])), { P } = await kit(L), step = 8, off = [0, 1, 2, 3, 3.5, 4, 4.5, 5], out = {};
  for (let i = 0; i < 4; i++) for (let j = 0; j < 3; j++) for (let b = 0; b < 3; b++) for (const up of [1, -1]) {
    const t = L.teeth[i][j]; if (!(t >> b & 1) || b + up < 0 || b + up > 2 || t >> (b + up) & 1) continue;                  // a tooth, none at the next height on this side
    for (let w = 0; w < 6; w++) for (const g of [1, -1]) {
      const rim = v => L.solid[i] >> mod(L.sites[j] - v, 6) & 1; if (!rim(w) || rim(w + g)) continue;                          // a rim block with a gap beside it
      const meets = (dz, phi) => P["wheel" + i].rotate([0, 0, 60 * w + g * phi]).intersect(P["bar" + j].translate([0, 0, step * b + up * dz])).volume() > 1e-3;
      for (const dz of off) { let lo = 0, hi = 60; if (!meets(dz, lo)) hi = 0; else for (let k = 0; k < 12; k++) { const m = (lo + hi) / 2; meets(dz, m) ? lo = m : hi = m; } (out[dz] = out[dz] || []).push(hi); }
      break; } }
  for (const dz of off) console.log(`bar ${dz} mm off its stop: contact from ${Math.min(...out[dz]).toFixed(2)} to ${Math.max(...out[dz]).toFixed(2)} degrees before the station, ${out[dz].length} cases`);
})();
