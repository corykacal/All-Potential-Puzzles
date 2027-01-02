/* Solids of the Gemfall lantern, built from a layout JSON ({solid, teeth, pocket, sites, top, exit}). Exact CSG.
   Everything is returned in assembled coordinates at the start (all wheels at 0, all bars at their lowest stop).
   flex = true draws the same part with its springs pressed in, for sweeps: a rigid checker cannot bend them. */
"use strict";
const D = require("./dims.js"), { kernel, bent, rad, mod, stl } = require("./kernel.js");
const bearing = g => 60 * g + 30, coreAt = L => bearing(L.top) - 60; // the core's handle stands clear of the marble hole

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
  // hub: a collar on the gem side, and on the far side a block that carries the two click leaves. Nothing else may touch a leaf: its lower edge hangs free
  const b0 = D.blockW, root = D.leafRoot, tip = D.leafTip, rc = D.bore + D.hubT, lean = Math.tan(rad(D.leafTilt)), t = D.leafT, y0 = D.hexAF / 2 - D.leafPre, y1 = y0 - root * lean + t;
  const collar = circle(rc).add(circle(9.8).subtract(outer.add(circle(rc)))).intersect(rect(tip + 0.9, 60, -60, 60));
  const press = flex === "seat" ? D.leafPre : flex ? D.hexCut - y0 + 0.12 : 0, f = bent(press, -root), face = x => y0 - x * lean + (press ? f(x - root) : 0);
  const block = soft(rect(-30, -4, -b0, b0).add(rect(-30, root, -y1, y1)).intersect(circle(D.blockR)), 0.01, 0.5);
  const leaf = s => { const n = press ? 20 : 1, xs = Array.from({ length: n + 1 }, (_, k) => root - 1 + (tip - root + 1) * k / n); return poly([...xs.map(x => [x, s * face(x)]), ...xs.reverse().map(x => [x, s * (face(x) + t)])]); };
  const slit = s => rect(root, tip + 0.9, Math.min(s * b0, s * D.leafOut), Math.max(s * b0, s * D.leafOut));
  const hub = many([ex(collar, 0, low + 0.01), ex(block, top - D.leafB, top), ex(circle(rc + 0.9).intersect(rect(-60, -tip - 0.4, -b0, b0)), 0, top - D.leafB + 0.01)]);
  let s = many([disc.subtract(ex(slit(1).add(slit(-1)), low - 1, top + 1)).subtract(ex(hole, low - 1, top + 1)), hub, basket, fins])
    .subtract(many([cyl(D.bore, -1, top + 1), cyl(D.bore + 0.4, -0.01, 0.4, D.bore), ex(rect(-6.6, 0, -b0, b0).subtract(soft(rect(-20, -5.6, -b0, b0), 0.6)), -1, top + 1)])); // square bite: no knife edge where the slits meet the bore
  s = s.add(ex(leaf(1).add(leaf(-1)), top - D.leafB, top));
  for (let k = 0; k <= i; k++) s = s.subtract(cyl(0.9, low - 1, low + 0.7).translate([21, 0, 0]).rotate([0, 0, 180 - 6 * i + 12 * k])); // dimples underneath: 1 = top wheel
  return s.rotate([0, 0, pk]).translate([0, 0, (3 - i) * D.pitch]);
}

function bar(K, L, j, flex = false) {
  const { M, rect, circle, poly, soft, ex, thin, bevel, blend, cyl } = K, w = D.toothW / 2, f = D.footW / 2, sp = D.spineW / 2, h = D.toothH / 2, cs = [];
  for (let i = 0; i < 4; i++) for (let b = 0; b < 3; b++) if ((L.teeth[i][j] >> b) & 1) cs.push((3 - i) * D.pitch + D.discMid - b * D.step);
  const tl = D.clipT / 2, zr = D.clipTop, zn = D.noseZ, cn = D.noseRest + D.clipPre - D.clipIn; // middle line of a click leaf: clipRoot at zr, cn at the nose
  const gapTip = cn - tl - D.clipPre - (D.noseRest + D.noseR - D.niche) - D.clipGap, thick = D.barOut - D.barIn;  // half width of the spine where a pressed leaf comes closest
  let face = poly([[-sp, zr + 1], [-sp, D.headTop - 1], [sp, D.headTop - 1], [sp, zr + 1], [D.clipRoot - tl - 1.1, zr - 1], [gapTip, zn - 3], [gapTip, D.footLow + 1], [-gapTip, D.footLow + 1], [-gapTip, zn - 3], [1.1 + tl - D.clipRoot, zr - 1]]).add(rect(-D.clipRoot - tl, D.clipRoot + tl, zr, zr + 1.9)).add(rect(-f, f, D.footLow, D.footLow + D.footH)).add(rect(-w, w, D.padTop - 2, D.headTop)).add(rect(-D.padW / 2, D.padW / 2, D.padTop - D.padH, D.padTop)); // front view: spine, foot, head, thumb pad
  for (const c of cs) face = face.add(rect(-w, w, c - h, c + h));
  const depth = D.barOut - D.barIn, tip = D.barOut - D.toothTip, parts = [bevel(soft(face, 0.5, 0.6), 0, depth, D.frontBevel)];
  for (const c of cs) { const t = rect(-w, w, c - h, c + h); parts.push(blend(ex(t, depth - 1, tip - 0.8), thin(t.offset(-0.7, "Miter"), tip - 0.002))); }
  // the two click leaves, full depth: a strip with a round nose. Only the edge on the bed is broken, by 0.3
  const press = flex === "seat" ? D.clipPre : flex ? D.noseRest + D.clipPre + D.noseR - D.niche + 0.05 : 0, give = bent(press, zr - zn), y = z => D.clipRoot + (cn - D.clipRoot) * (zr - z) / (zr - zn) - give(zr - z);
  const zs = Array.from({ length: 25 }, (_, k) => zr + 1 - (zr + 1 - zn + 1.6) * k / 24), strip = poly([...zs.map(z => [y(z) - tl, z]), ...zs.reverse().map(z => [y(z) + tl, z])]);
  const clip = soft(strip.add(circle(D.noseR, y(zn) + D.clipIn, zn).intersect(rect(y(zn), 60, -60, 60))), 0.05, 0.4);
  for (const m of [clip, clip.mirror([1, 0])]) parts.push(ex(m.offset(-0.25), 0, 0.3), ex(m, 0.25, thick));
  let s = M.union(parts);
  for (let k = 0; k < 4; k++) s = s.subtract(ex(poly([[-0.9, -0.02], [0.9, -0.02], [0, 0.88]]), -7, 7).rotate([90, 0, 90]).translate([0, D.padTop - D.padH / 2 + 2.6 * (k - 1.5), 0])); // thumb ribs
  for (let k = 0; k <= j; k++) s = s.subtract(cyl(0.9, 0, 1).rotate([-90, 0, 0]).translate([2.6 * (k - j / 2), D.headTop - 0.7, depth - 2.2])); // dimples on the head: bar 1, 2, 3
  return s.rotate([90, 0, 90]).mirror([1, 0, 0]).translate([D.barOut, 0, 0]).rotate([0, 0, 60 * L.sites[j]]);
}

// Hexagon core with the carrying ring on top. Printed lying on a flat, so the snap arms bend in the strong direction.
function core(K, L, flex = false) {
  const { M, X, circle, rect, poly, ex, dense, bevel } = K, hex = K.hexagon(D.hexAF).intersect(circle(D.hexCut)), z0 = -D.socket + 0.1, T = D.roofTop, x0 = D.armGap / 2, x1 = D.armX, xb = x1 + D.barb, h = D.hexAF / 2;
  // one arm seen from the side: x against distance u from its root; `len` is where it catches
  const a = D.throat + 0.1 + D.seatPlay, f = bent(D.barb + 0.05, a), o = [[x0, -3], [x1, -3], [x1, a], [xb, a], [xb, a + 1.3], [x1 - 0.35, a + 5], [x0 + 0.25, a + 5], [x0, a]];
  const arm = poly(flex ? dense(o, 1).map(([x, u]) => [x - f(u), u]) : o), c = D.snapCut;
  const arms = ex(arm.add(arm.mirror([1, 0])), -h, h).rotate([-90, 0, 0]).translate([0, 0, z0]).intersect(ex(poly([[c, 0], [0, c], [-c, 0], [0, -c]]), -60, z0 + 0.01)); 
  const end = z0 - a - 5, lead = D.leafPre + 0.7, nose = ex(rect(-20, 20, -h, h), end + lead, 1).add(K.blend(K.thin(rect(-20, 20, lead - h, h - lead), end), K.thin(rect(-20, 20, -h, h), end + lead))); // the tip spreads the wheel leaves
  const e = D.handleEye, r = e + D.handleBar, zc = e + 2.6, loop = X.hull([circle(r, 0, zc), rect(-r, r, 0, 3)]).intersect(rect(-r, r, 0, 60)).subtract(circle(e, 0, zc));
  const handle = bevel(loop, -h, D.handleUp, 1.2, 1.2).rotate([90, 0, 0]).mirror([0, 1, 0]).translate([0, 0, T]);
  return M.union([ex(hex, z0, T - 0.3), ex(hex.intersect(rect(-9, 9, -h, D.handleUp)), T - 0.4, T + 2), arms.intersect(nose), handle]).rotate([0, 0, coreAt(L)]);
}

// Ring. Latch tongues are bands cut free at one end; the outer wall behind them is the back stop and the visible surface. A flat pad keeps each bar in.
function ring(K, L, flex = false) {
  const { circle, band, ex, poly, many, lathe } = K, deg = mm => mm / 39 * 180 / Math.PI, r0 = D.ringIn, o = D.ringOut, H = D.ringH, parts = [];
  let c = circle(o).subtract(circle(r0)); const P = (a, r) => [r * Math.cos(rad(a)), r * Math.sin(rad(a))];
  for (let k = 0; k < 3; k++) for (const [at, len, t, press] of [[D.latchAt, D.latchL, D.latchT, D.latchBite + 0.05]]) {
    const B = 120 * k + at, tip = B - 4.5, root = B + deg(len), f = bent(flex ? press : 0, len), n = 24, pts = Array.from({ length: n + 1 }, (_, i) => { const a = root + 3 + (tip - root - 3) * i / n; return [a, f((root - a) / deg(1))]; });
    c = c.subtract(band(r0 - 1, r0 + t + D.latchGap, tip - 1.6, root)).add(poly([...pts.map(([a, d]) => P(a, r0 + d)), ...pts.reverse().map(([a, d]) => P(a, r0 + t + d))]));
    const put = (p, w, cut) => { let s = ex(poly(p), -w, w).rotate([90, 0, 0]); if (cut) s = s.intersect(ex(poly(cut), 0, 60).rotate([90, 0, 90])); parts.push(s.translate([f(len), 0, 0]).rotate([0, 0, B])); };
    { const x = r0 - D.ringFit - D.latchBite; put([[x, -3.2], [r0 + 0.3, -3.2], [r0 + 0.3, -8.6], [r0 - 0.1, -8.3], [x, -6.6]], 2.7, [[-2.7, -9], [2.7, -9], [2.7, -3.2 - 2.7 + D.hookFlat], [D.hookFlat, -3.2], [-D.hookFlat, -3.2], [-2.7, -3.2 - 2.7 + D.hookFlat]]); } // hook: ramp below, gable above
  }
  for (let k = 0; k < 3; k++) { const d = r0 + 1 - D.padX; parts.push(ex(poly([[D.padX, 0], [D.padX, d - H], [r0 + 1, -H], [r0 + 1, 0]]), -D.padHalf, D.padHalf).rotate([90, 0, 0]).rotate([0, 0, 120 * k])); }
  return many([ex(c, -H, 0), ...parts]).intersect(lathe([[20, -H], [o - 0.5, -H], [o, 0.5 - H], [o, -0.5], [o - 0.5, 0], [20, 0]]));
}
module.exports = { D, kernel, stl, bearing, coreAt, rimOutline, wheel, bar, core, ring, rad, mod };
