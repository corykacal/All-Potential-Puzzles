"use strict";
// Outlines of every maze in the finished kits of Flush and Drawers, as JSON. Used by crossbar_walls.py.
const path = require("path"), dir = path.join(__dirname, "flush-drawers");
require(path.join(dir, "window.js"));
const W = globalThis.CrossedWindow, out = [];
for (const kind of ["flush", "drawers"]) require(path.join(dir, "kits-" + kind + ".json")).forEach((kit, n) => kit.bars.forEach((bar, i) => bar.rules.forEach((rule, j) =>
  out.push({kind, kit: n, bar: i, maze: j, m: kit.m, rule,
    shape: W.outline(rule, kit.m, kind === "flush" ? {pocket: {cell: kit.home[0] * kit.m + kit.home[kit.nx], radius: 5}} : {})}))));
console.log(JSON.stringify(out));
