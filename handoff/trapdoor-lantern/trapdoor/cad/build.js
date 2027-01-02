// Assembles the kit: buildParts(layout, dims) -> { dims, parts }, plus STL writing and print poses.
"use strict";
const { TrapdoorCAD, KEY } = require("./trapdoor_cad.js");
const COLORS = { housing: "#394e61", h: "#ffc226", v: "#e5402f", ball: "#f2f5f7", key: "#51677c" };
function kit(wasm) {
  const T = TrapdoorCAD(wasm), F = require("./trapdoor_fixed.js")(T, KEY), { M, at } = T;
  function buildParts(layout, dims = {}) {
    const d = T.measure(layout, dims), parts = {};
    const add = (name, solid, o) => { parts[name] = { name, solid, move: () => [0, 0, 0], explode: 0, flip: false, kind: "fixed", color: COLORS.housing, ...o }; };
    add("stand", F.stand(d), { explode: -48 });
    add("deck", F.deck(d), {});
    for (const j of [0, 1]) add(`v${j}`, T.vPlate(d, layout, j).solid, { kind: "v", color: COLORS.v, explode: 34, move: s => [0, -at(d, s[2 + j]), 0] });
    for (const i of [0, 1]) add(`h${i}`, T.hPlate(d, layout, i).solid, { kind: "h", color: COLORS.h, explode: 62, move: s => [at(d, s[i]), 0, 0] });
    add("lid", F.lid(d), { explode: 96 });
    // the key is modelled with its lugs along x (insert); locked is a quarter turn on
    const k = F.keyPart(d);
    F.keyAt(d).forEach((c, i) => add(`key${i}`, k.rotate([0, 0, 90]).translate([c.x, c.y, 0]), { kind: "key", color: COLORS.key, explode: 128, flip: true, axis: c }));
    add("marble", M.sphere(d.rb, 96), { kind: "ball", color: COLORS.ball, explode: 120, bought: true, move: () => d.ballRest });
    return { dims: d, parts };
  }
  const printPose = part => {
    const s = part.flip ? part.solid.rotate([180, 0, 0]) : part.solid, b = s.boundingBox();
    return s.translate([-(b.min[0] + b.max[0]) / 2, -(b.min[1] + b.max[1]) / 2, -b.min[2]]);
  };
  const stl = solid => {
    const m = solid.getMesh(), n = m.numTri, buf = Buffer.alloc(84 + 50 * n), V = m.vertProperties, k = m.numProp;
    buf.writeUInt32LE(n, 80);
    for (let i = 0; i < n; i++) {
      const p = [0, 1, 2].map(c => { const v = m.triVerts[3 * i + c] * k; return [V[v], V[v + 1], V[v + 2]]; });
      const u = p[1].map((a, c) => a - p[0][c]), w = p[2].map((a, c) => a - p[0][c]);
      const N = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]], L = Math.hypot(...N) || 1;
      let o = 84 + 50 * i;
      for (const q of [N.map(a => a / L), ...p]) for (const a of q) { buf.writeFloatLE(a, o); o += 4; }
    }
    return buf;
  };
  return { ...T, ...F, buildParts, printPose, stl };
}
async function load() { const w = await (await import("manifold-3d")).default(); w.setup(); return kit(w); }
module.exports = { kit, load, COLORS };
