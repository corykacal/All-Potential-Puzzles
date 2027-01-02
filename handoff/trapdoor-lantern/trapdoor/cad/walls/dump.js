// node walls/dump.js medium [tag] ['{"pitch":10}'] -> walls/<tag>/{h0,h1.stl (centre station), model.json} for walls2d.py / walls3d.py
"use strict";
const fs = require("fs"), path = require("path"), { load } = require("../build.js"), { layout, solver } = require("../rules.js");
(async () => {
  const name = process.argv[2], tag = process.argv[3] || name, dims = JSON.parse(process.argv[4] || "{}"), L = layout(path.join(__dirname, "../layouts", name + ".json")), c = await load();
  const out = path.join(__dirname, tag); fs.mkdirSync(out, { recursive: true });
  const A = c.buildParts(L, dims), d = A.dims, plans = {};
  for (const k of ["h0", "h1"]) { fs.writeFileSync(path.join(out, k + ".stl"), c.stl(A.parts[k].solid)); plans[k] = A.parts[k].solid.slice(d.zh + 2).toPolygons(); }
  // spring arm span in x on each plate (not held there), and where the plate is really guided
  const arm = [c.ARMH.tip - 2, c.ARMH.root + 2]; d.armSpan = { h0: arm, h1: [-arm[1], -arm[0]] }; d.held = d.yEdge - 1.6;
  let t = 0; for (const p of Object.values(A.parts)) if (!p.bought) t += p.solid.volume() / 1000;
  fs.writeFileSync(path.join(out, "model.json"), JSON.stringify({ name: tag, layout: L, dims: d, plans, reach: solver(L).bfs(L.start).q }));
  console.log(tag, "cm3", t.toFixed(0), "size", d.size.map(x => x.toFixed(0)).join("x"));
})();
