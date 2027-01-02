// node scene.js layout.json outdir : writes outdir/stl/scene.json for shared/render.mjs (stills: hero, high, mid, exploded, mono, section)
"use strict";
const fs = require("fs"), { bearing } = require("./solids.js"), { plans, walk, pose } = require("./motion.js");
const matte = color => ({ color, roughness: 0.62, metalness: 0, clearcoat: 0 });
const PAINT = { base: "#394e61", roof: "#394e61", ring: "#2f4152", core: "#8fa0ad", door: "#e5302a", wheel: "#f6c21c", bar: "#2f62dc", gem: "#e5302a" };
const L = JSON.parse(fs.readFileSync(process.argv[2])), out = process.argv[3], S = walk(L), names = ["base", "core", "ring", "roof", "door", "wheel0", "wheel1", "wheel2", "wheel3", "bar0", "bar1", "bar2", "gem"];
const files = Object.fromEntries(names.map(n => [n, n + ".stl"])), parts = Object.fromEntries(names.map(n => [n, matte(PAINT[n.replace(/\d/, "")])])); parts.gem.roughness = 0.25;
// camera azimuth = lantern bearing + 90. Seen from between two bars that flank the gem's first pocket, 30 deg above the table.
const az = g => bearing(g) + 90, mid = S[S.findIndex(s => s.floor === 2)], start = pose(L, S[0]), end = pose(L, S.at(-1), 5);
// hero and win share height and zoom; the hero leans up to 12 deg towards the door so that it shows too
const gap = ((L.exit - L.pocket[0] + 9) % 6 - 3) * 60, near = Math.abs(gap) === 60; // marble and door side by side: one camera between them for both pictures
const lean = near ? gap / 2 : Math.max(-12, Math.min(12, gap)), back = near ? gap / 2 : lean;
const up = (n, z, r = 0, a = 0) => [n, { t: [r * Math.cos(a), r * Math.sin(a), z] }], boom = Object.fromEntries([up("roof", 112), up("ring", 118), up("core", 258), up("gem", 300), up("door", 0, 30, Math.PI / 180 * bearing(L.exit)), ...[3, 2, 1, 0].map((i, k) => up("wheel" + i, 18 + 26 * k)), ...[0, 1, 2].map(j => up("bar" + j, 40, 46, Math.PI / 3 * L.sites[j]))]);
const mono = Object.fromEntries(names.map(n => [n, matte("#c9ccd0")]));
fs.writeFileSync(out + "/stl/scene.json", JSON.stringify({ dir: ".", motion: "rest.json", parts, size: [1100, 1400], samples: 64, exposure: 1.12, background: ["#f6f3ea", "#d7dde2"], shots: [
  { name: "hero", state: start, camera: { azimuth: az(L.pocket[0]) + lean, elevation: 22, target: [0, 0, 47], zoom: 1.1 } }, { name: "high", state: start, camera: { azimuth: az(L.pocket[0]) - 14, elevation: 42 } },
  { name: "mid", state: pose(L, mid), camera: { azimuth: az(L.pocket[0] + mid.g) + 6 , elevation: 26 } }, { name: "win", state: end, camera: { azimuth: az(L.exit) - back, elevation: 22, target: [0, 0, 47], zoom: 1.1 } },
  { name: "exploded", state: boom, size: [900, 1900], camera: { azimuth: az(L.pocket[0]) + 8, elevation: 16 } } ] }));
fs.writeFileSync(out + "/stl/mono.json", JSON.stringify({ dir: ".", motion: "rest.json", parts: mono, size: [1100, 1400], samples: 64, exposure: 1.12, background: ["#f6f3ea", "#d7dde2"], shots: [{ name: "mono", state: start, camera: { azimuth: az(L.pocket[0]) + lean, elevation: 22, target: [0, 0, 47], zoom: 1.1 } }, { name: "mono_win", state: end, camera: { azimuth: az(L.exit) - back, elevation: 22, target: [0, 0, 47], zoom: 1.1 } }] }));
