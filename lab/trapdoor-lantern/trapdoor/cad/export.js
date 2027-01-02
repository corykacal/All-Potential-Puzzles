// node export.js [layout.json]  ->  out/ (print pose STLs, manifest), asm/ (assembled STLs, motion.json, scene.json)
"use strict";
const fs = require("fs"), path = require("path"), { load, COLORS } = require("./build.js"), { solver, layout } = require("./rules.js");
const fresh = n => { const p = path.join(__dirname, n); fs.mkdirSync(p, { recursive: true }); for (const f of fs.readdirSync(p)) if (/\.(stl|json)$/.test(f)) fs.unlinkSync(path.join(p, f)); return p; };
(async () => {
  const cad = await load(), L = layout(process.argv[2]), out = fresh("out"), asm = fresh("asm"), S = solver(L);
  const b = cad.buildParts(L), plain = cad.buildParts(L, { detent: false }), d = b.dims, P = b.parts;
  const man = { layout: L, dims: d, size: d.size.map(x => +x.toFixed(1)), parts: {}, total_cm3: 0 };
  for (const p of Object.values(P)) {
    fs.writeFileSync(path.join(asm, p.name + ".stl"), cad.stl(p.solid));
    if (plain.parts[p.name].solid.volume() !== p.solid.volume()) fs.writeFileSync(path.join(asm, p.name + "_plain.stl"), cad.stl(plain.parts[p.name].solid));
    if (p.bought) continue;
    const v = p.solid.volume() / 1000; man.total_cm3 += v;
    if (/key[123]/.test(p.name)) continue;
    const q = cad.printPose(p), x = q.boundingBox(), n = p.name === "key0" ? "key_x4" : p.name;
    fs.writeFileSync(path.join(out, n + ".stl"), cad.stl(q));
    man.parts[n] = { size: x.max.map((a, i) => +(a - x.min[i]).toFixed(1)), cm3: +v.toFixed(1) };
  }
  man.total_cm3 = +man.total_cm3.toFixed(1);
  fs.writeFileSync(path.join(out, "manifest.json"), JSON.stringify(man, null, 1));
  // ---- motion.json for shared/check.py: spring nubs are left off because they flex as they pass
  const t = a => ({ t: a.map(x => +x.toFixed(4)) }), plates = ["h0", "h1", "v0", "v1"], keys = [0, 1, 2, 3].map(k => `key${k}`);
  const pose = (s, ball) => ({ ...Object.fromEntries(plates.map(n => [n, t(P[n].move(s))])), marble: t(ball || d.ballRest) });
  const way = S.path(L.start, L.home), under = [0, 0, d.dishZ + (1 - d.dishY) * d.tan + d.rb + 0.25], low = [0, d.dishY + 3, d.dishZ + 3 * d.tan + d.rb + 0.4];
  const states = way.map((s, k) => ({ label: k ? (k === way.length - 1 ? "home" : `step${k}`) : "start", poses: pose(s) }));
  const turned = Object.fromEntries(keys.map(k => [k, { rz: 90, about: [P[k].axis.x, P[k].axis.y, 0] }]));
  const sweeps = way.slice(1).map((s, k) => ({ label: `move ${k + 1}`, from: states[k].label, to: states[k + 1].label, steps: 20 }));
  // the marble leaves only at home: straight down, then along the trough to the dish
  states.push({ label: "nearly", poses: pose(way[way.length - 2]) }, { label: "under", poses: pose(L.home, under) }, { label: "won", poses: pose(L.home, low) }, { label: "keys_in", poses: { ...pose(L.start), ...turned } });
  sweeps.push({ label: "marble drops", from: "home", to: "under", steps: 40 }, { label: "marble rolls", from: "under", to: "won", steps: 80 }, { label: "keys turn", from: "keys_in", to: "start", steps: 30 });
  const must = [];
  way.forEach((s, k) => {
    const ok = new Set(S.next(s).map(String));
    for (let a = 0; a < 4; a++) for (const e of [-1, 1]) {
      const q = s.slice(); q[a] += e; if (ok.has(String(q))) continue;
      must.push({ label: `${states[k].label} ${plates[a]}${e > 0 ? "+" : "-"}`, from: states[k].label, to: pose(q), steps: 8 });
    }
  });
  for (const k of [2, 9]) if (way[k]) must.push({ label: `marble held at step${k}`, from: `step${k}`, to: pose(way[k], under), steps: 20, by: undefined });
  const down = [0, 0, -1], rest = pose(L.start, [0, 0, d.restZ]);
  const assembly = [["deck", 20], ["v0", 30], ["v1", 30], ["h0", 30], ["h1", 30], ["lid", 30], ...keys.map(k => [k, 40]), ["marble", 30]].map(([part, distance]) => ({ part, direction: down, distance, state: "keys_in" }));
  const parts = Object.fromEntries(Object.values(P).map(p => [p.name, fs.existsSync(path.join(asm, p.name + "_plain.stl")) ? p.name + "_plain.stl" : p.name + ".stl"]));
  const touch = [["stand", "deck"], ["deck", "lid"], ["deck", "v0"], ["deck", "v1"], ["deck", "h0"], ["deck", "h1"], ["marble", "h0"], ["marble", "h1"], ["marble", "v0"], ["marble", "v1"], ["marble", "stand"], ["marble", "deck"], ["marble", "lid"], ...keys.flatMap(k => [[k, "lid"], [k, "stand"], [k, "deck"]])];
  fs.writeFileSync(path.join(asm, "motion.json"), JSON.stringify({ parts, states, sweeps, must_collide: must, assembly, allow_contact: touch, min_clearance: 0.25 }));
  // ---- scene.json for shared/render.mjs
  const matte = c => ({ color: c, roughness: 0.9, clearcoat: 0 }), paint = Object.fromEntries(Object.values(P).map(p => [p.name, matte(p.color)]));
  const boom = { ...pose(L.start) }; for (const p of Object.values(P)) { const m = p.name === "marble" ? d.ballRest : p.move(L.start); boom[p.name] = t([m[0], m[1], m[2] + p.explode * 1.25]); }
  const grey = Object.fromEntries(Object.keys(P).map(n => [n, matte("#c9cccf")]));
  const scene = (parts, shots) => ({ dir: ".", motion: "motion.json", parts, size: [1500, 1100], samples: 48, background: ["#f7f4ee", "#e4e0d8"], camera: { azimuth: -28, elevation: 48, fov: 26 }, states: [{ label: "exploded", poses: boom }], shots });
  const stl = Object.fromEntries(Object.values(P).map(p => [p.name, p.name + ".stl"]));
  fs.writeFileSync(path.join(asm, "view.json"), JSON.stringify({ parts: stl, states }));
  const write = (n, s) => fs.writeFileSync(path.join(asm, n), JSON.stringify({ ...s, motion: "view.json" }, null, 1));
  write("scene.json", scene(paint, [{ name: "hero", state: "start" }, { name: "top", state: "start", camera: { azimuth: 0, elevation: 89 } }, { name: "won", state: "won" }, { name: "jaws", state: "nearly", camera: { azimuth: -12, elevation: 52, zoom: 2.6, target: [0, 0, d.restZ - 4] }, hide: [] }, { name: "exploded", state: "exploded", camera: { azimuth: -28, elevation: 22 } }]));
  write("scene_mono.json", scene(grey, [{ name: "mono", state: "start" }]));
  console.log(JSON.stringify(man.parts)); console.log("total", man.total_cm3, "cm3  size", man.size.join(" x "), " moves", way.length - 1, " blocks", must.length);
})();
