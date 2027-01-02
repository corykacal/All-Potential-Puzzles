// node dump.js medium|hard -> build_<name>/{*.stl (assembled, plates at centre station), model.json}
"use strict";
const fs = require("fs"), path = require("path"), { load } = require("./cad_v1/trapdoor_cad.js"), { layout, solver } = require("./cad_v1/rules.js");
(async () => {
  const name = process.argv[2], tag = process.argv[3] || name, dims = JSON.parse(process.argv[4] || "{}"), L = layout(path.join(__dirname, "../logic/samples", name + ".json")), cad = await load(), S = solver(L);
  const out = path.join(__dirname, "build_" + tag); fs.mkdirSync(out, { recursive: true });
  const A = cad.buildParts(L, dims), d = A.dims, slots = {}, plans = {};
  for (const p of Object.values(A.parts)) fs.writeFileSync(path.join(out, p.name + ".stl"), cad.stl(p.solid));
  for (const k in L.mazes) slots[k] = cad.slot2D(d, L.mazes[k].edges, 0, 0).toPolygons();          // pin-cell frame, y north
  for (const k of ["h0", "h1", "v0", "v1"]) { const z = k[0] === "h" ? d.zh + 2 : d.z0 + 1.8; plans[k] = A.parts[k].solid.slice(z).toPolygons(); }
  plans.lid = A.parts.lid.solid.slice(d.zl + 2.1).toPolygons();
  const { q } = S.bfs(L.start);
  fs.writeFileSync(path.join(out, "model.json"), JSON.stringify({ name: tag, layout: L, dims: d, slots, plans, reach: q, bridges: A.bridges, path: S.path(L.start, L.home) }));
  console.log(name, "states", q.length, "bridges", JSON.stringify(A.bridges), JSON.stringify(d));
})();
