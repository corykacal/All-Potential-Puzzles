// Draws start.png and win.png: one puzzle as a player first meets it and the
// same puzzle solved, with the same camera and scale.
//
//   node lab/flush-cube/pictures.js [seed] [level]
"use strict";
const fs = require("node:fs"), path = require("node:path");
const {load} = require("../engine/load.js"), {picture, move} = require("../engine/look.js");
const [seed = 1, level = 1] = process.argv.slice(2).map(Number);
const {result} = load(__dirname, {seed, level, size: 1, set: {}});
const show = name => result.parts.map(p => move(PuzzleCheck.world(p), result.rig.show[name][p.name]));
const frames = {start: show("start"), win: show("win")};
// A ghost with the points of both and no faces makes both pictures fit the same box.
const ghost = {name: "ghost", color: "#ffffff", v: Object.values(frames).flatMap(list => list.flatMap(p => p.v)), f: []};
for (const [name, parts] of Object.entries(frames)) {
  fs.writeFileSync(path.join(__dirname, name + ".png"), picture([{parts: [...parts, ghost]}], {tilt: 33, yaw: -128, width: 900}));
}
