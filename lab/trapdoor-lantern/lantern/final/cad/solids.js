/* Solids of the Gemfall lantern, built from a layout JSON ({solid, teeth, pocket, sites, top, exit}). Exact CSG.
   Everything is returned in assembled coordinates at the start (all wheels at 0, all bars at their lowest stop).
   flex = true draws the same part with its springs pressed in, for sweeps: a rigid checker cannot bend them. */
"use strict";
const D = require("./dims.js"), { kernel, bent, rad, mod, stl } = require("./kernel.js");
const bearing = g => 60 * g + 30;

// The rule-bearing outline of a wheel: a solid site stops a tooth whose centre comes within D.contact of it, face to face.
function rimOutline(K, solid) {
  const u = a => [Math.cos(rad(a)), Math.sin(rad(a))], apex = D.toothW / 2 / Math.sin(rad(D.contact)); let blocks = null;
  for (let k = 0; k < 6; k++) if ((solid >> k) & 1) { const c = u(60 * k).map(v => v * apex), w = K.poly([c, ...[-D.contact, D.contact].map(e => u(60 * k + e).map((v, i) => c[i] + 90 * v))]); blocks = blocks ? blocks.add(w) : w; }
  return blocks ? K.circle(D.gapR).add(blocks.intersect(K.circle(D.rimR))) : K.circle(D.gapR);
}

function wheel(K, L, i, flex = false) {
  const { circle, rect, poly, slot, ex, thin, cyl, lathe, blend, soft, many } = K, pk = bearing(L.pocket[i]), top = D.pitch, low = top - D.discT, p = D.pocketR, q = D.holeQ, m = D.mouth;
  // floor disc; grip flutes only mark the outer edge of the rim blocks; a tick at site 1 lines the wheels up for assembly
  let out = soft(rimOutline(K, L.solid[i]), 1.0, 0.8);
  for (let a = 3; a < 360; a += 6) out = out.subtract(circle(2.6, (D.rimR + 2.15) * Math.cos(rad(a)), (D.rimR + 2.15) * Math.sin(rad(a))));
  const edge = ((L.solid[i] >> 1) & 1) ? D.rimR : D.gapR; out = soft(out, 0.3).subtract(poly([[edge + 1, -1.9], [edge - 0.9, 0], [edge + 1, 1.9]]).rotate(60));
  const R = D.rimR, disc = ex(out, low, top).intersect(lathe([[0, low], [R - 0.7, low], [R + 0.01, low + 0.71], [R + 0.01, top - 0.71], [R - 0.7, top], [0, top]])).rotate([0, 0, -pk]);
  // from here the gem pocket lies on +x. Two cheeks push the gem along; their front edges keep it in and leave it in view.
  const hole = slot(D.holeR, p, q), outer = slot(D.holeR + D.basketT, p, q), sides = rect(p - 4.7, 60, m, 60).add(rect(p - 4.7, 60, -60, -m));
  const cheeks = soft(outer.subtract(hole).add(outer.intersect(rect(D.lipX, 60, -60, 60))).intersect(sides).intersect(circle(D.toothTip - 0.4)), 0.5, 0.3);
  const funnel = blend(ex(hole, low, low + 1), thin(slot(D.holeR - 0.75, p, q), low - 1.1)); // no ledge where the front edges begin
  const basket = ex(cheeks, D.cheekEnd, low + 0.01).subtract(funnel), fins = many(D.fins.map(a => ex(rect(a === 180 ? 11 : a % 90 ? 13.1 : 9, D.finR, -D.finT / 2, D.finT / 2), D.finEnd, low + 0.01).rotate([0, 0, a])));
  // hub: a collar on the gem side, and on the far side a block that carries the two click leaves
  const b0 = D.blockW, y0 = D.hexAF / 2 + D.leafGap, y1 = y0 + D.leafT, root = D.leafRoot, far = root - 2.3, tip = D.leafTip, rc = D.bore + D.hubT;
  const collar = circle(rc).add(circle(9.8).subtract(outer.add(circle(rc)))).intersect(rect(tip + 0.8, 60, -60, 60));
  const block = soft(rect(far, -4, -b0, b0).add(rect(far, root, -y1, y1)), 0.01, 0.5), f = bent(D.hexCut - D.hexAF / 2 + 0.12, -root);
  const leaf = s => { const n = flex ? 14 : 1, xs = Array.from({ length: n + 1 }, (_, k) => root + (tip - root) * k / n), d = x => (flex ? f(x - root) : 0); return poly([[far, s * y0], ...xs.map(x => [x, s * (y0 + d(x))]), ...xs.reverse().map(x => [x, s * (y1 + d(x))]), [far, s * y1]]); };
  const slit = s => rect(root, tip + 0.8, Math.min(s * b0, s * (y1 + D.leafSlit)), Math.max(s * b0, s * (y1 + D.leafSlit)));
  const hub = many([ex(collar, 0, low + 0.01), ex(block, top - D.leafB, top), ex(circle(rc + 0.9).intersect(rect(-60, -tip - 0.4, -60, 60)), 0, top - D.leafB + 0.01)]);
  let s = many([disc.subtract(ex(slit(1).add(slit(-1)), low - 1, top + 1)).subtract(ex(hole, low - 1, top + 1)), hub, basket, fins])
    .subtract(many([cyl(D.bore, -1, top + 1), cyl(D.bore + 0.4, -0.01, 0.4, D.bore), ex(rect(-6.6, 0, -b0, b0).subtract(soft(rect(-20, -5.6, -b0, b0), 0.6)), -1, top + 1)])); // square bite: no knife edge where the slits meet the bore
  s = s.add(ex(leaf(1).add(leaf(-1)), top - D.leafB, top));
  for (let k = 0; k <= i; k++) s = s.subtract(cyl(0.9, low - 1, low + 0.7).translate([21, 0, 0]).rotate([0, 0, 180 - 6 * i + 12 * k])); // dimples underneath: 1 = top wheel
  return s.rotate([0, 0, pk]).translate([0, 0, (3 - i) * D.pitch]);
}

function bar(K, L, j) {
  const { M, rect, poly, soft, ex, thin, bevel, blend, cyl } = K, w = D.toothW / 2, f = D.footW / 2, sp = D.spineW / 2, h = D.toothH / 2, cs = [];
  for (let i = 0; i < 4; i++) for (let b = 0; b < 3; b++) if ((L.teeth[i][j] >> b) & 1) cs.push((3 - i) * D.pitch + D.discMid - b * D.step);
  let face = rect(-sp, sp, D.footLow + 1, D.headTop - 1).add(rect(-f, f, D.footLow, D.footLow + D.footH)).add(rect(-f, f, D.headTop - D.headH, D.headTop)); // front view
  for (const c of cs) face = face.add(rect(-w, w, c - h, c + h));
  const depth = D.barOut - D.barIn, tip = D.barOut - D.toothTip, parts = [bevel(soft(face, 0.5, 0.6), 0, depth, D.frontBevel)];
  for (const c of cs) { const t = rect(-w, w, c - h, c + h); parts.push(blend(ex(t, depth - 1, tip - 0.8), thin(t.offset(-0.7, "Miter"), tip - 0.002))); }
  let s = M.union(parts); const g = D.bump + 0.1; // three grooves across the front, one per stop
  for (let b = 0; b < 3; b++) { const z = D.bumpZ - b * D.step; s = s.subtract(ex(poly([[-g - 0.02, -0.02], [g + 0.02, -0.02], [0.1, g], [-0.1, g]]), -10, 10).rotate([90, 0, 90]).translate([0, z, 0])); }
  for (let k = 0; k <= j; k++) s = s.subtract(cyl(0.9, 0, 1).rotate([-90, 0, 0]).translate([2.6 * (k - j / 2), D.headTop - 0.7, depth - 2.2])); // dimples on the head: bar 1, 2, 3
  return s.rotate([90, 0, 90]).mirror([1, 0, 0]).translate([D.barOut, 0, 0]).rotate([0, 0, 60 * L.sites[j]]);
}

// Hexagon core with a corner towards the gem hole. Printed lying on a flat, so the snap arms bend in the strong direction.
function core(K, L, flex = false) {
  const { M, circle, poly, ex, dense } = K, hex = K.hexagon(D.hexAF).intersect(circle(D.hexCut)), z0 = -D.socket + 0.1, z1 = D.roofZ + D.roofSocket - 0.1, x0 = D.armGap / 2, x1 = D.armX, xb = x1 + D.barb;
  // one arm seen from the side: x against distance u from its root; `len` is where it catches
  const arm = (len, pts) => { const o = [[x0, -3], [x1, -3], [x1, len], [xb, len], ...pts, [x0, len]], f = bent(D.barb + 0.05, len); return flex ? dense(o, 1).map(([x, u]) => [x - f(u), u]) : o; };
  const pair = (o, up, z) => { const c = poly(o); return ex(c.add(c.mirror([1, 0])), -D.hexAF / 2, D.hexAF / 2).rotate([90 * up, 0, 0]).translate([0, 0, z]); };
  const a = D.throat + 0.2, b = D.roofTop - z1 + 0.15;
  const low = pair(arm(a, [[xb, a + 1.3], [x1 - 0.35, a + 4.9], [x0 + 0.25, a + 4.9]]), -1, z0), high = pair(arm(b, [[xb + 0.15, b + 1.5], [xb - 0.1, b + 3.6], [x1, b + 5.8], [x0 + 1.15, b + 6.8], [x0 + 0.5, b + 6.8]]), 1, z1);
  const c = D.snapCut, clip = ex(poly([[c, 0], [0, c], [-c, 0], [0, -c]]), -60, 200);
  return M.union([ex(hex, z0, z1), M.union(low, high).intersect(clip).subtract(ex(circle(20), z0 + 0.01, z1 - 0.01))]).rotate([0, 0, bearing(L.top)]);
}

// Click ring. Tongues are bands cut free at one end; the outer wall behind them is the back stop and the visible surface.
function ring(K, L, flex = false) {
  const { circle, band, ex, poly, many, lathe } = K, deg = mm => mm / 39 * 180 / Math.PI, r0 = D.ringIn, o = D.ringOut, H = D.ringH, parts = [];
  let c = circle(o).subtract(circle(r0)); const P = (a, r) => [r * Math.cos(rad(a)), r * Math.sin(rad(a))];
  for (let k = 0; k < 3; k++) for (const [at, len, t, press] of [[0, D.tongueL, D.tongueT, D.bump + 0.15], [D.latchAt, D.latchL, D.latchT, D.latchBite + 0.05]]) {
    const B = 120 * k + at, tip = B - 4.5, root = B + deg(len), f = bent(flex ? press : 0, len), n = 24, pts = Array.from({ length: n + 1 }, (_, i) => { const a = root + 3 + (tip - root - 3) * i / n; return [a, f((root - a) / deg(1))]; });
    c = c.subtract(band(r0 - 1, r0 + t + D.tongueGap, tip - 1.6, root)).add(poly([...pts.map(([a, d]) => P(a, r0 + d)), ...pts.reverse().map(([a, d]) => P(a, r0 + t + d))]));
    const put = (p, w, cut) => { let s = ex(poly(p), -w, w).rotate([90, 0, 0]); if (cut) s = s.intersect(ex(poly(cut), 0, 60).rotate([90, 0, 90])); parts.push(s.translate([f(len), 0, 0]).rotate([0, 0, B])); };
    if (!at) { const x = D.barOut - D.bump, e = r0 + 0.4 - x; put([[x, D.bumpZ - 0.1], [x, D.bumpZ + 0.1], [r0 + 0.3, D.bumpZ + e], [r0 + 0.3, D.bumpZ - e]], 2.5); } // ridge that drops into the bar's grooves
    else { const x = r0 - D.ringFit - D.latchBite; put([[x, -3.2], [r0 + 0.3, -3.2], [r0 + 0.3, -8.6], [r0 - 0.1, -8.3], [x, -6.6]], 2.7, [[-2.7, -9], [2.7, -9], [2.7, -3.2 - 2.7 + D.hookFlat], [D.hookFlat, -3.2], [-D.hookFlat, -3.2], [-2.7, -3.2 - 2.7 + D.hookFlat]]); } // hook: ramp below, gable above
  }
  return many([ex(c, -H, 0), ...parts]).intersect(lathe([[20, -H], [o - 0.5, -H], [o, 0.5 - H], [o, -0.5], [o - 0.5, 0], [20, 0]]));
}
module.exports = { D, kernel, stl, bearing, rimOutline, wheel, bar, core, ring, rad, mod };
