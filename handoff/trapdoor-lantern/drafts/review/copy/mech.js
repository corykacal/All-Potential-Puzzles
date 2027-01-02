/* Spring numbers, straight from dims.js: every flexure is a cantilever of rectangular section.
   strain = 1.5 t d / L^2, force = E b t^3 d / (4 L^3). PLA E 3000 MPa, PETG 2100 MPa. Rule of thumb: PLA under 1% in daily use, 2% once.
   Worked three times: as drawn, every face 0.15 mm fatter, every face 0.2 mm thinner. */
"use strict";
const D = require("./dims.js"), rad = a => a * Math.PI / 180, mu = 0.25, lean = rad(45), fr = Math.atan(mu), barN = 0.12;
const beam = (E, t, b, L, d) => d <= 0 ? { e: 0, N: 0 } : { e: 150 * t * d / L ** 2, N: E * b * t ** 3 * d / (4 * L ** 3) };
function report(name, E, g) { // g: how far every printed face stands proud
  const t = x => x + 2 * g, out = [];
  // wheel click: two leaves on opposite flats; the hexagon's corner pushes each out as the wheel turns by a
  const R = D.hexCut + g, flat = D.hexAF / 2 + g, half = D.hexAF / 2 + D.leafGap - g, psi = Math.acos(flat / R), pre = Math.max(0, flat - half); let best = 0, pull = 0;
  const torque = (a, s1) => { let M = 0; for (const s of [1, -1]) { const th = psi - a, x = s * R * Math.sin(th), d = R * Math.cos(th) - half; if (d > 0) M += E * t(D.leafB) * t(D.leafT) ** 3 * d / (4 * (x - D.leafRoot) ** 3) * (R * Math.sin(th) + s1 * mu * R * Math.cos(th)); } return M; };
  for (let q = 0; q < 200; q++) { const a = psi * q / 200; best = Math.max(best, torque(a, 1)); if (torque(a, -1) > 0) pull = a; }
  const leaf = beam(E, t(D.leafT), D.leafB, -D.leafRoot, R - half);
  out.push(`wheel: strain ${leaf.e.toFixed(2)}%, ${(best / D.rimR).toFixed(2)} N at the rim, homes within ${(pull * 180 / Math.PI).toFixed(0)} deg, resting squeeze ${pre.toFixed(2)} mm`);
  // bar click: ridge in a groove. Fatter parts bite deeper
  const bite = D.bump + 2 * g, b = beam(E, t(D.tongueT), t(D.ringH), D.tongueL, bite);
  out.push(`bar: strain ${b.e.toFixed(2)}%, push ${(b.N * Math.tan(lean + fr)).toFixed(1)} N, holds ${(b.N * Math.tan(lean - fr)).toFixed(2)} N (bar weighs ${barN} N)`);
  // latches
  const hook = D.latchBite + 2 * g - 0, l = beam(E, t(D.latchT), t(D.ringH), D.latchL, hook); out.push(`ring latch: strain ${l.e.toFixed(2)}%, catches ${(D.latchBite + 2 * g).toFixed(2)} mm`);
  const reach = D.barb - D.snapFit + 2 * g, c = beam(E, t(D.armT), t(D.hexAF), D.throat, reach);
  out.push(`core arm: strain ${c.e.toFixed(2)}% once, catches ${reach.toFixed(2)} mm a side, ${(2 * c.N * Math.tan(lean / 2 + fr)).toFixed(0)} N to push in; clearance in the throat ${(D.snapFit - 2 * g).toFixed(2)} mm, hexagon ${(D.hexFit - 2 * g).toFixed(2)}`);
  console.log(name); for (const x of out) console.log("  " + x);
}
for (const [m, E] of [["PLA", 3000], ["PETG", 2100]]) for (const [n, g] of [["as drawn", 0], ["0.15 fatter", 0.15], ["0.2 thinner", -0.2]]) report(`${m}, ${n}`, E, g);
console.log("marble, first fall before the click (deg):", [7.8, 8, 8.15].map(r => `${2 * r} mm ${((2 * D.holeQ + 2 * (D.holeR - r) + 2 * r - Math.sqrt(4 * r * r - D.cheekEnd ** 2)) / D.pocketR * 180 / Math.PI).toFixed(1)}`).join(", "));
