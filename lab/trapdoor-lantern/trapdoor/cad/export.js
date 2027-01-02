"use strict";
const fs = require("fs"), path = require("path"), { load } = require("./trapdoor_cad.js"), { layout } = require("./rules.js");
(async () => {
  const cad = await load(), L = layout(process.argv[2]), out = path.join(__dirname, "out"), b = cad.buildParts(L);
  fs.mkdirSync(out, { recursive: true }); for (const f of fs.readdirSync(out)) if (f.endsWith(".stl")) fs.unlinkSync(path.join(out, f));
  const rep = { layout: L, size: b.dims.size, bridges: b.bridges, dims: b.dims, parts: {} };
  const one = (n, s) => { fs.writeFileSync(path.join(out, n + ".stl"), cad.stl(s)); const q = s.boundingBox(); rep.parts[n] = { size: q.max.map((v, i) => +(v - q.min[i]).toFixed(2)), cm3: +(s.volume() / 1000).toFixed(1) }; };
  for (const p of Object.values(b.parts)) { if (p.bought || /key[123]/.test(p.name)) continue; one(p.name === "key0" ? "key_x4" : p.name, cad.printPose(p)); }
  for (const k in b.extra) one(k === "ball_half" ? "optional_ball_half_x2" : "optional_ball_peg", b.extra[k]);
  // assembled meshes for the renderer
  const scene = { dims: b.dims, layout: L, parts: {} };
  for (const p of Object.values(b.parts)) { const m = p.solid.getMesh(); scene.parts[p.name] = { v: Array.from(m.vertProperties, v => +v.toFixed(3)), t: Array.from(m.triVerts), np: m.numProp, color: p.color, explode: p.explode, kind: p.kind }; }
  fs.writeFileSync(path.join(__dirname, "renders/scene.js"), "window.SCENE=" + JSON.stringify(scene));
  fs.writeFileSync(path.join(out, "manifest.json"), JSON.stringify(rep, null, 1));
  const { layout: _, dims, ...r } = rep; console.log(JSON.stringify(r, null, 0)); console.log(JSON.stringify(dims));
  for (const p of Object.values(b.parts)) console.log(p.name, p.solid.status(), p.solid.decompose().length, p.solid.genus());
})();
