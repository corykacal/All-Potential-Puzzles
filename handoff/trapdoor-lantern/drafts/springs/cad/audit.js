/* node audit.js layout.json : all 216 wheel/bar crossings (4 wheels x 3 bars x 6 turns x 3 heights) and the steps between them,
   exact solids against the rule table. A legal crossing must be clear; a step between two legal ones clear on the way; a step into a forbidden one must jam. */
"use strict";
const fs = require("fs"), { D } = require("./solids.js"), S = require("./solids.js"), { blocked } = require("./motion.js");
(async () => {
  const L = JSON.parse(fs.readFileSync(process.argv[2])), K = await S.kernel(); let cells = 0, forb = 0, steps = 0, bad = 0;
  for (let i = 0; i < 4; i++) { const W = S.wheel(K, L, i, true); for (let j = 0; j < 3; j++) { const B = S.bar(K, L, j, true);
    const hit = (w, b) => W.rotate([0, 0, 60 * w]).intersect(B.translate([0, 0, D.step * b])).volume();
    for (let w = 0; w < 6; w++) for (let b = 0; b < 3; b++) { const no = blocked(L, i, j, w, b); cells++; forb += no; const v = hit(w, b); if (no ? v < 1 : v > 0.01) { bad++; console.log("cell", i, j, w, b, no, v); } if (no) continue;
      for (const [dw, db] of [[1, 0], [0, 1]]) { if (b + db > 2) continue; steps++; const stop = blocked(L, i, j, w + dw, b + db); let v = 0; for (let q = 1; q < 12; q++) v = Math.max(v, hit(w + dw * q / 12, b + db * q / 12)); if (stop ? v < 1 : v > 0.01) { bad++; console.log("step", i, j, w, b, dw, db, stop, v); } } }
  } }
  console.log(process.argv[2].split("/").pop(), `${cells} crossings (${forb} forbidden), ${steps} steps, ${bad} disagree with the rule table`); process.exitCode = bad ? 1 : 0;
})();
