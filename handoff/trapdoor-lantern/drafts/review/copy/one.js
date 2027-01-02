// node one.js layout.json outdir part[,part..]  : rebuild only some parts while designing
"use strict";
const fs = require("fs"), S = require("./solids.js"), H = require("./housing.js");
(async () => { const L = JSON.parse(fs.readFileSync(process.argv[2])), K = await S.kernel(), down = m => m.translate([0, 0, -m.boundingBox().min[2]]);
  for (const n of process.argv[4].split(",")) for (const fx of /base|bar|roof|door/.test(n) ? [false] : [false, true]) { const k = +n.at(-1), m = n === "base" ? H.base(K, L) : n === "roof" ? H.roof(K, L) : n === "door" ? H.door(K, L) : n === "core" ? S.core(K, L, fx) : n === "ring" ? S.ring(K, L, fx) : n[0] === "w" ? S.wheel(K, L, k, fx) : S.bar(K, L, k);
    fs.writeFileSync(`${process.argv[3]}/stl/${n}${fx ? "_flex" : ""}.stl`, S.stl(m)); console.log(n, fx ? "flex" : "", "bodies", m.decompose().length, "genus", m.genus(), m.volume().toFixed(0));
    if (!fx) fs.writeFileSync(`${process.argv[3]}/print/${n}.stl`, S.stl(down(n[0] === "w" || n === "roof" ? m.rotate([180, 0, 0]) : n.startsWith("bar") ? m.rotate([0, 0, -60 * L.sites[k]]).rotate([0, 90, 0]) : n === "core" ? m.rotate([0, 0, -S.coreAt(L)]).rotate([90, 0, 0]).rotate([0, 0, 90]) : m))); } })();
