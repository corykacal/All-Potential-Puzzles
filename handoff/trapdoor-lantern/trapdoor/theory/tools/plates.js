// write the four sliding plates of a layout as STL at mid travel, for test_edge_retract.py --solids:  node plates.js layout.json outdir
"use strict";
const fs = require("fs"), path = require("path"), C = path.join(__dirname, "../../cad"), { load } = require(C + "/build.js");
(async () => {
  const [, , file, out] = process.argv, L = JSON.parse(fs.readFileSync(file)), cad = await load(), P = cad.buildParts(L).parts; fs.mkdirSync(out, { recursive: true });
  for (const k of ["h0", "h1", "v0", "v1"]) {
    const m = P[k].solid.getMesh(), n = m.triVerts.length / 3, b = Buffer.alloc(84 + 50 * n); b.writeUInt32LE(n, 80);
    for (let t = 0; t < n; t++) for (let c = 0; c < 3; c++) for (let x = 0; x < 3; x++) b.writeFloatLE(m.vertProperties[m.numProp * m.triVerts[3 * t + c] + x], 84 + 50 * t + 12 + 12 * c + 4 * x);
    fs.writeFileSync(path.join(out, k + ".stl"), b);
  }
})();
