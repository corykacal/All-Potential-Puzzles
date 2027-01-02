/* Trapdoor version 2: parametric solids. Units mm. World x east, y north, z up; origin on
   the marble axis, z=0 on the table. Layout rows run south, so they are flipped here.
   const cad = TrapdoorCAD(wasm); cad.buildParts(layout, dims)
   h0 and v0 are modelled; h1 and v1 are the same outline turned 180 degrees. */
"use strict";
const DEFAULTS = {
  pitch: 9.5, pinD: 4, pinClear: 0.4, soften: 0.8,     // maze: pin stem in slot
  capR: 3.6, capCyl: 0.9, capDome: 0.8,                // round head on every pin
  roundClear: 0.4, squareClear: 0.25,                  // home and start holes, both let a head through
  ballD: 16, jawR: 8.4, jawLip: 0.8, nestR: 8.65,      // marble, jaws, posts
  ch: 3.4, cv: 2.4, peek: 15.5,                        // half gaps between the plate pairs; length of the v gap shown beside the marble
  vT: 3, vGap: 0.3, hIn: 2.5, hT: 5, lidGap: 0.4, lidT: 3.2, floorT: 1.8,
  stripIn: 9, stripW: 3.4, guide: 0.3,
  knobR: 6.2, knobH: 8.5, gripX: 6.2, gripY: 7,
  armT: 1.5, armCut: 2.2, click: 1.8, armWall: 2.6,    // spring arm and notch depth
  lidRib: [1.5, 2.7], corner: 9, slope: 5, dishOut: 11, dishR: 13, inset: 1, detent: true,
};
const KEY = { r: 2.6, R: 4.2, w: 3.6, head: 5.5, sink: 1.8, proud: 1.2, shelf: 2.6, lug: 1.4, gap: 0.35 };

function TrapdoorCAD(wasm) {
  const { Manifold: M, CrossSection: C } = wasm;
  const box = (x0, x1, y0, y1, z0, z1) => M.cube([x1 - x0, y1 - y0, z1 - z0]).translate([x0, y0, z0]);
  const cyl = (x, y, z0, z1, r, r2 = r, s = 64) => M.cylinder(z1 - z0, r, r2, s).translate([x, y, z0]);
  const disc = (x, y, r, s = 48) => C.circle(r, s).translate([x, y]);
  const rect = (x0, x1, y0, y1) => C.square([x1 - x0, y1 - y0]).translate([x0, y0]);
  const ext = (cs, z0, z1) => cs.extrude(z1 - z0).translate([0, 0, z0]);
  const spin = (pts, s = 96) => M.revolve(new C([pts]), s);
  const rrect = (hx, hy, r, s = 64) => C.hull([[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([a, b]) => disc(a * (hx - r), b * (hy - r), r, s)));
  const outR = (cs, r) => cs.offset(-r, "Round", 2, 48).offset(r, "Round", 2, 48);   // round outside corners
  const inR = (cs, r) => cs.offset(r, "Round", 2, 48).offset(-r, "Round", 2, 48);    // round inside corners
  const turn = (q, k) => k ? q.rotate([0, 0, 180]) : q;
  // Straight prism of a convex outline with 45 degree chamfers a (bottom) and b (top).
  const bevel = (cs, z0, z1, a, b) => {
    const sl = (c, z) => ext(c, z, z + 0.001), parts = [ext(cs, z0 + a, z1 - b)];
    if (a) parts.push(M.hull([sl(cs.offset(-a, "Round"), z0), sl(cs, z0 + a)]));
    if (b) parts.push(M.hull([sl(cs, z1 - b - 0.001), sl(cs.offset(-b, "Round"), z1 - 0.001)]));
    return M.union(parts);
  };
  // Chamfer made of 0.2 mm steps, which is what the printer makes anyway. Works for any outline.
  const openTop = (cs, z0, z1, c) => {
    const parts = [ext(cs, z0, z1 + 1)];
    for (let k = 0; 0.2 * k < c - 1e-6; k++) parts.push(ext(cs.offset(c - 0.2 * k, "Round", 2, 32), z1 - 0.2 * (k + 1), z1 + 1));
    return M.union(parts);
  };
  // Domed round head: cylinder to zc, then a shallow dome of height h.
  const dome = (r, zc, h, k = 10) => {
    const R = (r * r + h * h) / (2 * h), out = [];
    for (let i = 0; i <= k; i++) { const x = r * (1 - i / k); out.push([x, zc + Math.sqrt(R * R - x * x) - (R - h)]); }
    return out;
  };

  function measure(layout, dims = {}) {
    const d = { ...DEFAULTS, ...dims }, p = d.pitch, half = (layout.n - 1) / 2 * p;
    d.n = layout.n; d.half = half; d.rb = d.ballD / 2;
    d.slotR = d.pinD / 2 + d.pinClear;
    d.pocketR = d.capR + d.roundClear; d.sq = d.capR + d.squareClear;
    d.stripOut = d.stripIn + d.stripW;
    d.Ax = half + (d.sq + d.slotR + 2.2) / 2;                       // pin columns
    d.Ay = d.stripOut + 0.5 + d.capR + half;                        // maze centre rows
    d.yEdge = d.Ay + half + d.slotR + d.armWall + d.armCut + d.armT; // outer edge of the h plates
    d.lipIn = d.Ay + half + d.capR + 0.5;
    d.wallY = d.yEdge + d.guide; d.hy = d.wallY + d.click + 1.7;
    d.hOut = d.Ax + half + d.sq + 1.85;                             // plain end of an h plate
    d.hTabIn = d.Ax + half + d.slotR + 2.6;                         // body end on the grip side
    d.kh = d.Ax + half + d.capR + 0.45 + d.gripX; d.hTab = d.kh + d.gripX + 0.6;
    d.kv = d.hOut + half + 0.6 + d.knobR;
    d.vEnd = d.kv + d.knobR + 2.9; d.wallX = d.vEnd + d.guide; d.hx = d.wallX + 2.2;
    d.kvy = -(half + d.knobR + 1.5);                                // v knob, plate frame
    d.vy = d.Ay + d.pinD / 2 + 2.6; d.ledge = d.vy + half + 0.35;
    d.rib = [d.Ax + 5.9, d.Ax + 4.0];                               // floor ribs, different for v0 and v1
    d.vSlab = d.Ax + 12.9;
    d.key = [d.hx - 9.4, d.hy - 7.3];
    // heights
    const t = Math.tan(d.slope * Math.PI / 180);
    d.tan = t; d.dishY = -(d.hy + d.dishOut); d.dishZ = 1.8;
    d.standH = Math.ceil((d.dishZ + (1 - d.dishY) * t + d.ballD + 1.2) * 5) / 5;
    d.z0 = d.standH + d.floorT; d.zv = d.z0 + d.vT; d.zh = d.zv + d.vGap;
    d.zj = d.zh + d.hIn; d.zm = d.zh + d.hT; d.zl = d.zm + d.lidGap; d.zt = d.zl + d.lidT;
    d.restZ = d.zj + Math.sqrt(d.rb ** 2 - d.ch ** 2);
    d.ballRest = [0, 0, d.restZ]; d.ballOut = [0, d.dishY, d.dishZ + d.rb];
    d.postTop = d.restZ + 3;
    d.size = [2 * d.hx, d.hy - d.dishY + d.dishR + 2, d.restZ + d.rb];
    return d;
  }
  const at = (d, k) => k * d.pitch - d.half;
  const cellAt = (d, i, j, c, r) => [(j ? 1 : -1) * d.Ax + at(d, c), (i ? -1 : 1) * d.Ay - at(d, r)];

  function slot2D(d, edges, i, j) {
    const pt = ([c, r]) => disc(...cellAt(d, i, j, c, r), d.slotR);
    return C.union(edges.map(([a, b]) => C.hull([pt(a), pt(b)])));
  }
  // Square start hole and round home hole of one maze.
  function holes2D(d, layout, i, j) {
    const cell = q => cellAt(d, i, j, d.n - 1 - q[i], q[2 + j]), [hx, hy] = cell(layout.home), [sx, sy] = cell(layout.start);
    const same = Math.hypot(hx - sx, hy - sy) < 0.1;
    return { round: disc(hx, hy, d.pocketR, 72), square: same ? null : rrect(d.sq, d.sq, 0.7, 24).translate([sx, sy]) };
  }

  // Spring arm lying along x on an outer edge at y = e, nub facing +y. Root and tip may run either way.
  function arm(d, e, root, tip, z0, z1) {
    const s = Math.sign(tip - root), [a, b] = [Math.min(root, tip + s * 1.3), Math.max(root, tip + s * 1.3)], r = d.armCut / 2, yc = e - d.armT - r;
    const end = tip + s * 0.65;
    const cut = C.union([C.hull([disc(root, yc, r, 24), disc(end, yc, r, 24)]), rect(Math.min(tip, tip + s * 1.3), Math.max(tip, tip + s * 1.3), yc, e + 4)]);
    return { cut: ext(cut, z0 - 1, z1 + 1), nub: ext(nub2D(d, tip - s * 2.2, e, 0), z0, z1), at: tip - s * 2.2, span: [a, b] };
  }
  const nub2D = (d, x, e, grow) => {
    const h = d.guide + d.click - 0.15;
    const c = C.hull([disc(0, h - 0.7, 0.7, 24), rect(-h - 0.25, h + 0.25, -0.6, 0)]);
    return (grow ? c.offset(grow, "Round", 2, 24) : c).translate([x, e]);
  };
  const ARMH = { root: 4, tip: -27 }, ARMV = { root: -8, tip: 22 };

  // ---- h plates ----
  function jawCut(d, x, z0) {       // round bite; above a thin lip the wall stays clear of a marble standing on the lower plates
    const r = d.rb, chord = z => Math.sqrt(Math.max(0, r * r - (r - z) ** 2)), zl = d.vGap + d.jawLip, grow = d.jawR - chord(zl) + 0.12;
    const pts = [[0, -1], [d.jawR, -1], [d.jawR, d.jawLip]];
    for (let k = 0; k <= 6; k++) { const z = d.jawLip + 0.001 + (d.hIn - d.jawLip) * k / 6; pts.push([chord(z + d.vGap) + grow, z]); }
    pts.push([pts.at(-1)[0] + 0.3, d.hIn + 0.3], [0, d.hIn + 0.3]);
    return spin(pts).translate([x, 0, z0]);
  }
  function hPlate(d, layout, i) {
    const s = i ? -1 : 1, z0 = d.zh, z1 = d.zm, a = arm(d, d.yEdge, ARMH.root, ARMH.tip, z0, z1);
    const plan = inR(outR(C.union([rect(-d.hTabIn, d.hOut, d.ch, d.yEdge), rect(-d.hTab, -d.hTabIn + 2, d.Ay - 8, d.Ay + 8)]), 1.6), 2.5);
    const step = d.stripIn + 1.4;
    let b = ext(plan, z0, z1).subtract(box(-199, 199, -1, step, z0 + d.hIn, z1 + 1));
    // guide rib under the lid, at a different offset on each plate
    const gy = d.yEdge - d.lidRib[i];
    for (const [x0, x1] of [[ARMH.root + 2.2, d.hOut - 2.6], [-d.hTabIn + 1.6, ARMH.tip - 1.9]])
      if (x1 - x0 > 2) b = b.add(bevel(rect(x0, x1, gy, gy + 1.5), z1 - 0.2, z1 + 1.5, 0, 0.4));
    const grip = bevel(rrect(d.gripX, d.gripY, 2.6, 32), z1 - 1, z1 + d.knobH, 0, 1);
    const ribs = M.union([-3.4, 0, 3.4].map(x => box(x - 0.7, x + 0.7, -20, 20, z1 + d.knobH - 1.2, z1 + 30)));
    b = b.add(grip.subtract(ribs).translate([-d.kh, d.Ay, 0])).subtract(a.cut);
    if (d.detent) b = b.add(a.nub);
    b = turn(b, i).subtract(jawCut(d, -at(d, layout.home[i]), z0));
    const mazes = [0, 1].map(j => slot2D(d, layout.mazes[`h${i}v${j}`].edges, i, j)), h = [0, 1].map(j => holes2D(d, layout, i, j));
    const all = C.union([...mazes, ...h.flatMap(x => x.square ? [x.round, x.square] : [x.round])]);
    const slots = d.soften ? inR(all, d.soften) : all;
    b = b.subtract(openTop(slots, z0 - 1, z1, 0.4));
    for (const x of h) b = b.subtract(openTop(x.square ? C.union([x.round, x.square]) : x.round, z1 - 0.4, z1, 0.8));
    b = b.subtract(M.union(Array.from({ length: i + 1 }, (_, k) => cyl(s * (d.hOut - 4 - 3 * k), s * 7, z0 - 1, z0 + 0.6, 1, 1, 20))));
    return { solid: b, slots };
  }

  // ---- v plates: knob, arm, plate and two capped pins in one piece ----
  function vPlate(d, layout, j) {
    const s = j ? 1 : -1, z0 = d.z0, z1 = d.zv, e = d.vSlab;
    const plan = inR(outR(C.union([rect(-e, -d.cv, -d.vy, d.vy), rect(-d.vEnd, -e + 3, d.kvy - 6, d.kvy + 6)]), 1.6), 3);
    // arm() lies along x with its nub to +y; turn it 90 degrees so the nub faces west
    const a = arm(d, e, ARMV.root, ARMV.tip, z0, z1), w = q => q.rotate([0, 0, 90]);
    let b = ext(plan, z0, z1).subtract(w(a.cut));
    if (d.detent) b = b.add(w(a.nub));
    b = b.subtract(box(-d.rib[j] - 1.5, -d.rib[j] + 1.5, -99, 99, z0 - 1, z0 + 1.7));
    const c = d.capR, zc = d.zm + 0.05, r = d.pinD / 2;
    const pin = spin([[0, z1 - 0.5], [r, z1 - 0.5], [r, zc], [c, zc + c - r], ...dome(c, zc + c - r + d.capCyl, d.capDome)], 64);
    const zk = d.zm + d.knobH, knob = spin([[0, z1 - 0.5], [d.knobR, z1 - 0.5], ...dome(d.knobR, zk - 1.3, 1.3)], 96);
    b = M.union([b, pin.translate([-d.Ax, d.Ay, 0]), pin.translate([-d.Ax, -d.Ay, 0]), knob.translate([-d.kv, d.kvy, 0])]);
    b = turn(b, j);
    const hy = at(d, layout.home[2 + j]);         // bite sits under the marble when the plate is home
    const gap = C.union([disc(0, hy, d.jawR, 96), rect(-d.peek, d.peek, hy - 3, hy + 3)]);
    b = b.subtract(M.union([ext(gap, z0 - 1, z1 + 1), cyl(0, hy, z0 - 0.01, z1 - 1, d.jawR + d.vT - 1, d.jawR, 96)]));
    return { solid: b };
  }
  return { M, C, box, cyl, disc, rect, ext, spin, rrect, outR, inR, turn, bevel, openTop, dome, measure, at, cellAt, slot2D, holes2D, arm, nub2D, hPlate, vPlate, ARMH, ARMV };
}
module.exports = { TrapdoorCAD, DEFAULTS, KEY };
