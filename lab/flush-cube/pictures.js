// Draws start.png and win.png: one puzzle as a player first meets it and the same puzzle solved, made from
// the real parts, with the same camera and scale.
//
//   node lab/flush-cube/pictures.js [seed] [level]
"use strict";
const fs = require("node:fs"), path = require("node:path"), zlib = require("node:zlib");
const {load} = require("../engine/load.js"), {picture, move, png} = require("../engine/look.js");
const [seed = 3, level = 1, tilt = 34, yaw = -132] = process.argv.slice(2).map(Number);
const {result} = load(__dirname, {seed, level, size: 1, set: {}});
const show = name => result.parts.map(p => move(PuzzleCheck.world(p), result.rig.show[name][p.name]));
const frames = {start: show("start"), win: show("win")};
// A ghost with the points of both and no faces makes both pictures fit the same box.
const ghost = {name: "ghost", color: "#ffffff", v: Object.values(frames).flatMap(list => list.flatMap(p => p.v)), f: []};

/** The quick picture tool leaves the two upright sides dark. Lift dark colours without changing their hue. */
function brighten(file) {
  const w = file.readUInt32BE(16), h = file.readUInt32BE(20), data = [];
  for (let at = 8; at < file.length;) {
    const size = file.readUInt32BE(at);
    if (file.toString("latin1", at + 4, at + 8) === "IDAT") data.push(file.subarray(at + 8, at + 8 + size));
    at += size + 12;
  }
  const raw = zlib.inflateSync(Buffer.concat(data)), rgb = new Uint8Array(3 * w * h);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    const from = y * (3 * w + 1) + 1 + 3 * x, top = Math.max(raw[from], raw[from + 1], raw[from + 2], 1) / 255, more = top ** -.42;
    for (let c = 0; c < 3; c++) rgb[3 * (y * w + x) + c] = Math.min(255, Math.round(raw[from + c] * more));
  }
  return png(w, h, rgb);
}
for (const [name, parts] of Object.entries(frames)) {
  const file = brighten(picture([{parts: [...parts, ghost]}], {tilt, yaw, width: 900}));
  fs.writeFileSync(path.join(__dirname, name + ".png"), file);
  console.log(name + ".png", Math.round(file.length / 1024), "KB");
}
