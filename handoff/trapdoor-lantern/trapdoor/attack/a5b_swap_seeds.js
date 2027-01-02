// Attack 5b: one pair of plates put back in the wrong bays (turned 180, fits perfectly). Many seeds, plus real-solid proof on medium.
"use strict";
const T = require("../logic/trapdoor.js"), { solver, layout } = require("./cad_v1/rules.js"), path = require("path"), { load } = require("./cad_v1/trapdoor_cad.js");
(async () => {
  const t0 = Date.now(), c = { seeds: 0, same: 0, unsolvable: 0, easier: 0, ringsLie: 0 }; const ex = [];
  for (let seed = 1; seed < 400 && Date.now() - t0 < 200000; seed++) for (const lv of [1, 2]) { const L = T.generate(seed, lv), S = solver(L), N = L.n - 1, h = L.home, g = [h[0], h[1], N - h[3], N - h[2]], p = S.path(L.start, h).length - 1, q = S.path(L.start, g), same = g.join() === h.join();
    c.seeds++; if (same) c.same++; else { c.ringsLie++; if (!q) c.unsolvable++; else if (q.length - 1 < p / 2) c.easier++; } ex.push(`${seed}/${lv}:${p}->${same ? "same" : q ? q.length - 1 : "never"}`); }
  console.log(JSON.stringify(c), ex.slice(0, 16).join(" "));
  const L = layout(path.join(__dirname, "../logic/samples/medium.json")), cad = await load(), A = cad.buildParts(L), d = A.dims, P = A.parts, at = k => k * d.pitch - d.half;
  const low = s => { const pl = [P.h0.solid.translate([at(s[0]), 0, 0]), P.h1.solid.translate([at(s[1]), 0, 0]), P.v1.solid.rotate([0, 0, 180]).translate([0, -at(s[2]), 0]), P.v0.solid.rotate([0, 0, 180]).translate([0, -at(s[3]), 0])];
    let z = d.ballRest[2]; for (; z > d.standH; z -= .25) if (pl.some(p => P.marble.solid.translate([0, 0, z]).intersect(p).volume() > .01)) break; return +(d.ballRest[2] - z).toFixed(2); };
  console.log("medium, v plates swapped: marble sinks", low([1, 1, 1, 1]), "mm with all four rings filled;", low([1, 1, 2, 2]), "mm at", [1, 1, 2, 2], "with no ring filled (18.3 = falls through)");
})();
