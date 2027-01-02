/* Spring numbers, straight from dims.js: every flexure is a cantilever of rectangular section.
   strain = 1.5 t d / L^2, force = E b t^3 d / (4 L^3). PLA E 3000 MPa, PETG 2100 MPa. Rule of thumb: PLA under 1% in daily use, 2% once. */
"use strict";
const D = require("./dims.js"), rad = a => a * Math.PI / 180, E = { PLA: 3000, PETG: 2100 }, mu = 0.25;
const beam = (t, b, L, d) => ({ strain: 150 * t * d / L ** 2, N: Object.fromEntries(Object.entries(E).map(([k, e]) => [k, e * b * t ** 3 * d / (4 * L ** 3)])) });
const show = (name, r, note) => console.log(name.padEnd(30), `strain ${r.strain.toFixed(2)}%`, ` force PLA ${r.N.PLA.toFixed(1)} N, PETG ${r.N.PETG.toFixed(1)} N`, note || "");
// wheel click: two leaves on opposite flats; the hexagon's corner pushes each out as the wheel turns by a
const R = D.hexCut, half = D.hexAF / 2 + D.leafGap, psi = Math.acos(D.hexAF / 2 / R); let best = 0, at = 0, pull = 0;
const torque = (a, sgn) => { let M = 0; for (const s of [1, -1]) { const th = psi - a, x = s * R * Math.sin(th), d = R * Math.cos(th) - half; if (d <= 0) continue; const F = E.PLA * D.leafB * D.leafT ** 3 * d / (4 * (x - D.leafRoot) ** 3); M += F * (R * Math.sin(th) + sgn * mu * R * Math.cos(th)); } return M; }; // +: torque to turn on, -: torque that turns it home
for (let q = 0; q < 200; q++) { const a = psi * q / 200, t = torque(a, 1); if (t > best) { best = t; at = a; } if (torque(a, -1) > 0) pull = a; }
show("wheel leaf, hexagon corner", beam(D.leafT, D.leafB, -D.leafRoot, R - half), `turn torque at most ${best.toFixed(0)} N mm = ${(best / D.rimR).toFixed(1)} N at the rim (PLA, friction ${mu}); pulls itself home within ${(pull * 180 / Math.PI).toFixed(0)} deg of a click`);
const bt = beam(D.tongueT, D.ringH, D.tongueL, D.bump), lean = rad(45), f = Math.atan(mu), vol = 9.0; // bar volume cm3
show("bar tongue, out of a groove", bt, `push ${(bt.N.PLA * Math.tan(lean + f)).toFixed(1)} N to click; holds ${(bt.N.PLA * Math.tan(lean - f)).toFixed(1)} N in PLA, ${(bt.N.PETG * Math.tan(lean - f)).toFixed(1)} N in PETG; the heaviest bar weighs ${(vol * 1.24 * 9.81 / 1000).toFixed(2)} N`);
show("ring latch, once per assembly", beam(D.latchT, D.ringH, D.latchL, D.latchBite));
show("core arm, lower, once", beam(D.armT, D.hexAF, D.throat + 0.2, D.barb)); show("core arm, upper (roof release)", beam(D.armT, D.hexAF, D.roofTop - (D.roofZ + D.roofSocket) + 0.25, D.barb));
show("marble gate finger", beam(D.fingerT, D.fingerW, D.fingerBump - D.fingerRoot, D.gemR - D.gateR), "bends across the layers"); show("marble gate finger, 16.3 marble", beam(D.fingerT, D.fingerW, D.fingerBump - D.fingerRoot, 8.15 - D.gateR));
