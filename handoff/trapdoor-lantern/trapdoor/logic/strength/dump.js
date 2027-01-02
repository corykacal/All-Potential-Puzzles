// node strength/dump.js <layout.json> <tag> [dims JSON] -> strength/build_<tag>/model.json
// Feeds attack/a3_walls.py (finite elements) with real slices of the version 1 plates.
"use strict";
const fs = require("fs"), path = require("path"), from = path.join(__dirname,"../../attack/cad_v1");
const { load } = require(path.join(from,"trapdoor_cad.js")), { layout, solver } = require(path.join(from,"rules.js"));
(async () => {
  const [file, tag, dims="{}"] = process.argv.slice(2), L = layout(path.resolve(file));
  const cad = await load(), A = cad.buildParts(L,JSON.parse(dims)), d = A.dims, plans = {}, slots = {}, S = solver(L);
  for (const k in L.mazes) slots[k] = cad.slot2D(d,L.mazes[k].edges,0,0).toPolygons();
  for (const k of ["h0","h1"]) plans[k] = A.parts[k].solid.slice(d.zh+2).toPolygons();
  const out = path.join(__dirname,"build_"+tag);
  fs.mkdirSync(out,{recursive:true});
  fs.writeFileSync(path.join(out,"model.json"),JSON.stringify({name:tag,layout:L,dims:d,slots,plans,reach:S.bfs(L.start).q}));
  console.log(tag,"bridges",JSON.stringify(A.bridges),"pin",d.pinD,"slot",2*d.slotR,"wall",+(d.pitch-2*d.slotR).toFixed(2));
})();
