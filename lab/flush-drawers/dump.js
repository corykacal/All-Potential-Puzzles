"use strict";
// Write one assembled level as plain solids for checkers and pictures.
//   node lab/flush-drawers/dump.js kit.json level out.json
// Levels count from 0. The file holds the design, the print settings and every
// part twice: v is the assembled pose in world coordinates with each bar at its
// home stop, bed is the pose on the print bed. Both share the same faces f.
const fs = require("fs");
require("../../docs/geometry.js");
const G = globalThis.PuzzleGeometry, R = require("./rules.js");

/** Solids of one level in world coordinates. settings overrides print dimensions. */
function dump(kit, level, settings = {}) {
  const maker = require(kit.kind === "flush" ? "./flush-parts.js" : "./drawers-parts.js");
  const {parts, q} = maker.parts(kit, level, settings);
  return {design: R.design(kit, level), q, parts: parts.map(p => {
    const volume = G.check(p);
    return {name: p.name, role: p.role, index: p.index ?? null, color: p.color, size: p.size, volume,
      f: p.f, v: G.assemble(p).v, bed: p.v};
  })};
}

/** Millimetres to add to a part when its bar stands at stop s. The gem rides in its drawer. Other parts stay where they are. */
function shift(design, q, part, s) {
  const by = k => (s - design.home[k]) * q.pitch;
  if (part.role === "upper") return [by(part.index) * q.sx, 0, 0];
  if (part.role === "lower") return [0, by(design.nx + part.index) * q.sy, 0];
  if (part.role === "gem") return [0, by(design.nx + design.gem) * q.sy, 0];
  return [0, 0, 0];
}

module.exports = {dump, shift};
if (require.main === module) {
  const [file, level, out] = process.argv.slice(2), kit = JSON.parse(fs.readFileSync(file, "utf8"));
  const made = dump(kit, +level);
  fs.writeFileSync(out, JSON.stringify(made));
  for (const p of made.parts) console.log(p.name.padEnd(14), p.size.map(x => x.toFixed(1)).join(" x "), "mm ", (p.volume / 1000).toFixed(1), "cm3");
}
