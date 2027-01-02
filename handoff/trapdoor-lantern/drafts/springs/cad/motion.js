/* Motion plans for shared/check.py, written from the solver's own path in the layout JSON. Nothing here looks at the solids. */
"use strict";
const { D, bearing, mod } = require("./solids.js"), { floorAt } = require("./housing.js");
const W = [0, 1, 2, 3], B = [0, 1, 2], rad = a => a * Math.PI / 180;
const blocked = (L, i, j, w, b) => ((L.solid[i] >> mod(L.sites[j] - w, 6)) & (L.teeth[i][j] >> b) & 1) === 1;

// one pose record per click of the solution, with turns unwrapped so a sweep goes the short way round
function walk(L) {
  let turn = [0, 0, 0, 0], g = 0, out = [], old = L.clickPath[0];
  for (const p of L.clickPath) {
    const f = old[7]; W.forEach(i => { const d = mod(p[i] - old[i] + 3, 6) - 3; turn[i] += d; if (i === f) g += d; }); // the gem turns with the wheel that holds it
    out.push({ turn: [...turn], bars: p.slice(4, 7), before: f, floor: p[7], g }); old = p;
  } return out;
}
const gemAt = (L, f, g) => {
  const a = rad(bearing(L.pocket[0] + g)), c = Math.cos(a), s = Math.sin(a), z0 = 3 * D.pitch + D.gemR + 0.02, seat = D.gemR / Math.cos(Math.atan2(D.floorIn - D.floorOut, D.gemRestR - D.exitR)) + 0.03;
  const at = (r, z) => ({ rz: 60 * g, t: [(r - D.pocketR) * c, (r - D.pocketR) * s, z - z0] });
  return f < 4 ? at(D.pocketR, (3 - f) * D.pitch + D.gemR + 0.02) : f === 4 ? at(D.pocketR, floorAt(D.pocketR) + seat) : at(D.gemRestR, D.floorOut + seat); };
const pose = (L, s, f = s.floor) => ({ ...Object.fromEntries(W.map(i => ["wheel" + i, { rz: 60 * s.turn[i] }])), ...Object.fromEntries(B.map(j => ["bar" + j, { t: [0, 0, D.step * s.bars[j]] }])), gem: gemAt(L, f, s.g) });

function plans(L) {
  const S = walk(L), names = ["base", "core", "ring", "roof", "door", ...W.map(i => "wheel" + i), ...B.map(j => "bar" + j), "gem"];
  const files = flex => Object.fromEntries(names.map(n => [n, n + (flex && !/base|gem|roof|door/.test(n) ? "_flex" : !flex && /wheel|bar/.test(n) ? "_seat" : "") + ".stl"]));
  // pairs that are meant to touch: the stack of hubs, the springs, and the gem with whatever it lies on
  const touch = [["wheel0", "wheel1"], ["wheel1", "wheel2"], ["wheel2", "wheel3"], ["wheel3", "base"], ["wheel0", "roof"], ...W.map(i => ["wheel" + i, "core"]), ...B.map(j => ["bar" + j, "base"]), ...names.slice(0, -1).map(n => ["gem", n])];
  const states = S.map((s, k) => ({ label: "s" + k, poses: pose(L, s, s.floor === 4 ? 5 : s.floor) })), end = S[S.length - 1];
  // 1. printed shapes: free at every station, and the clicks really hold
  const nudge = (k, part, p) => ({ ...states[k].poses, [part]: p }), rest = { parts: files(false), states, allow_contact: touch, must_collide: [] };
  for (const j of B) for (const k of [0, 1, 2].map(b => S.findIndex(s => s.bars[j] === b)).filter(k => k >= 0)) for (const d of [1, -1]) if (S[k].bars[j] + d >= 0 && S[k].bars[j] + d < 3)
    rest.must_collide.push({ label: `click bar${j} ${S[k].bars[j]}${d > 0 ? "+" : "-"}`, from: "s" + k, to: nudge(k, "bar" + j, { t: [0, 0, D.step * S[k].bars[j] + 1.5 * d] }), by: ["bar" + j, "base"] });
  for (const i of W) for (const d of [1, -1]) rest.must_collide.push({ label: `click wheel${i} ${d > 0 ? "+" : "-"}`, from: "s0", to: nudge(0, "wheel" + i, { rz: 30 * d }), by: ["wheel" + i, "core"] });
  // 2. springs pressed: every click of the solution, every fall, and every different blocked move met on the way
  const sweeps = [], seen = new Set(), stops = [];
  for (let k = 1; k < S.length; k++) {
    const a = S[k - 1], b = S[k], carried = pose(L, b, b.before); sweeps.push({ label: `click ${k}`, from: "s" + (k - 1), to: carried });
    for (let f = b.before; f < b.floor; f++) sweeps.push({ label: `fall ${f + 1} after click ${k}`, from: pose(L, b, f), to: pose(L, b, f + 1) });
    if (b.floor === 4) sweeps.push({ label: "gem rolls out", from: pose(L, b, 4), to: "s" + k });
  }
  S.forEach((s, k) => {
    for (const i of W) for (const d of [1, -1]) for (const j of B) { const w = mod(s.turn[i], 6), key = `wheel${i} ${w}>${mod(w + d, 6)} by bar${j}@${s.bars[j]}`; if (!blocked(L, i, j, w + d, s.bars[j]) || seen.has(key)) continue; seen.add(key);
      stops.push({ label: key, from: "s" + k, to: nudge(k, "wheel" + i, { rz: 60 * s.turn[i] + 30 * d }), by: ["wheel" + i, "bar" + j] }); }
    for (const j of B) for (const d of [1, -1]) { const b = s.bars[j], t = b + d, to = nudge(k, "bar" + j, { t: [0, 0, D.step * (b + d / 2)] });
      if (t < 0 || t > 2) { const key = `bar${j} ${d > 0 ? "top" : "bottom"} stop`; if (!seen.has(key)) { seen.add(key); stops.push({ label: key, from: "s" + k, to, by: ["bar" + j, d > 0 ? "roof" : "base"] }); } continue; }
      for (const i of W) { const w = mod(s.turn[i], 6), key = `bar${j} ${b}>${t} by wheel${i}@${w}`; if (!blocked(L, i, j, w, t) || seen.has(key)) continue; seen.add(key); stops.push({ label: key, from: "s" + k, to, by: ["bar" + j, "wheel" + i] }); } }
  });
  const moves = { parts: files(true), states, sweeps, must_collide: stops, allow_contact: touch };
  // 3. assembly, ticks in line at the start
  const down = (part, distance) => ({ part, direction: [0, 0, -1], distance }), build = { parts: files(true), states: [states[0]], allow_contact: touch, assembly: [down("door", 60), ...[3, 2, 1, 0].map(i => down("wheel" + i, 170)),
    ...B.map(j => ({ part: "bar" + j, direction: [-Math.cos(rad(60 * L.sites[j])), -Math.sin(rad(60 * L.sites[j])), 0], distance: 40 })), down("ring", 155), down("roof", 110), down("core", 190), down("gem", 90)] };
  return { rest, moves, build };
}
module.exports = { plans, walk, pose, gemAt, blocked };
