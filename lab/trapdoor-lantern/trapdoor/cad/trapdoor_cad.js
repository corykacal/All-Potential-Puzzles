/* Trapdoor: parametric solids. Units mm. World x east, y north, z up; origin on
   the marble axis, z=0 on the table. Layout y runs south, so rows are flipped here.
   const cad = TrapdoorCAD(wasm); cad.buildParts(layout, dims) */
"use strict";
const DEFAULTS = {
  pitch: 8, pinD: 5, pinClear: 0.4, soften: 0.7,      // maze
  ballD: 16, holeR: 9, wellR: 8.6,                    // marble and trapdoor
  guide: 0.3, vGap: 0.3, lidGap: 0.4,                 // running clearances
  vT: 3.6, hT: 4, lidT: 3.6, deckT: 2.4,              // thicknesses
  seam: 1.6, lip: 1.2, edgeWall: 2.4, midWall: 3,       // ribs and walls
  knob: 12, knobRise: 7, band: 2.8, skin: 5,          // rails and body
  slope: 4.5, dishOut: 13, corner: 14, inset: 2,      // stand
  detent: true, tuck: 3.1,                            // spring arms hidden under the lid
  ringW: 2.2, ringT: 1.2, studH: 0.6, pinProud: 1.2,    // marks; colour change planes sit at studH and ringH
};

function TrapdoorCAD(wasm) {
  const { Manifold: M, CrossSection: C } = wasm;
  const box = (x0, x1, y0, y1, z0, z1) => M.cube([x1 - x0, y1 - y0, z1 - z0]).translate([x0, y0, z0]);
  const cyl = (x, y, z0, z1, r, r2 = r, s = 64) => M.cylinder(z1 - z0, r, r2, s).translate([x, y, z0]);
  const disc = (x, y, r, s = 48) => C.circle(r, s).translate([x, y]);
  const rect = (x0, x1, y0, y1) => C.square([x1 - x0, y1 - y0]).translate([x0, y0]);
  const ext = (cs, z0, z1) => cs.extrude(z1 - z0).translate([0, 0, z0]);
  const rrect = (hx, hy, r) => C.hull([[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([a, b]) => disc(a * (hx - r), b * (hy - r), r, 64)));
  // Straight prism with 45 degree chamfers of size a (bottom) and b (top).
  const bevel = (cs, z0, z1, a, b) => {
    const sl = (c, z) => ext(c, z, z + 0.001), parts = [];
    if (a) parts.push(M.hull([sl(cs.offset(-a, "Round"), z0), sl(cs, z0 + a)]));
    parts.push(ext(cs, z0 + a, z1 - b));
    if (b) parts.push(M.hull([sl(cs, z1 - b - 0.001), sl(cs.offset(-b, "Round"), z1 - 0.001)]));
    return M.union(parts);
  };

  function measure(layout, dims = {}) {
    const d = { ...DEFAULTS, ...dims }, p = d.pitch, half = (layout.n - 1) / 2 * p;
    d.n = layout.n; d.half = half;
    d.slotR = d.pinD / 2 + d.pinClear;
    d.ringR = d.slotR + d.ringW;                           // home halo
    d.haloZ = d.pinProud + 0.6; d.ringH = d.haloZ + d.ringT;
    d.cone = d.holeR + Math.max(d.vT, d.hT) - d.lip;       // widest part of a bite
    d.seamHalf = d.seam / 2 + d.guide;
    d.barHalf = Math.max(d.cone + 1.8, d.wellR + 4.2);     // lid crossbar carrying the well
    d.Ax = half + d.slotR + d.midWall / 2;                 // pin columns
    d.Ay = d.barHalf + 0.4 + d.ringR + half;               // maze centre rows
    d.hx = d.Ax + half + d.slotR + d.edgeWall;             // h plate half length
    d.winX = d.hx + half + 0.6;
    d.winY = d.Ay + half + d.ringR + 0.4;
    d.slotHalf = d.knob / 2 + 0.35;
    d.rail = Math.max(d.winX, d.winY) + d.band + d.slotHalf; // knob centre line, all sides
    d.edge = d.rail + d.slotHalf + d.tuck - 0.35;                   // outer edge of all plates
    d.wall = d.edge + d.guide;
    d.body = d.wall + d.skin;
    d.vy = Math.min(d.winX - 0.8 - half, d.Ay + 8);        // v plate half length
    d.post = Math.max(d.winX, d.vy + half + 0.6);          // corner blocks start here
    d.key = d.body - 11;
    // heights
    const ball = d.ballD / 2, t = Math.tan(d.slope * Math.PI / 180);
    d.tan = t; d.dishY = -(d.body - d.inset + d.dishOut); d.dishZ = 2;
    d.standH = Math.ceil((d.dishZ + (1 - d.dishY) * t + d.ballD + 1.4) * 2) / 2;
    d.z0 = d.standH + d.deckT;                             // v plates rest here
    d.zh = d.z0 + d.vT + d.vGap;                           // h plates rest here
    d.zl = d.zh + d.hT + d.lidGap;                         // lid underside
    d.zt = d.zl + d.lidT;
    d.ballRest = [0, 0, d.zh + d.hT + ball];
    d.ballOut = [0, d.dishY, d.dishZ + ball];
    d.size = [2 * d.body, d.body - d.dishY + d.dishOut + 4, d.zh + d.hT + d.ballD + 1];
    return d;
  }

  const at = (d, k) => (k * d.pitch) - d.half;
  const cellXY = (d, side, c, r) => [side * d.Ax + at(d, c), -at(d, r)];   // y relative to Ay centre

  function slot2D(d, edges, cx, cy) {
    const pt = ([c, r]) => disc(cx + at(d, c), cy - at(d, r), d.slotR);
    const u = C.union(edges.map(([a, b]) => C.hull([pt(a), pt(b)])));
    return d.soften ? u.offset(d.soften, "Round", 2, 48).offset(-d.soften, "Round", 2, 48) : u;
  }

  const bite = (d, x, y, z0, T) => M.union([
    cyl(x, y, z0 - 1, z0 + d.lip + 0.001, d.holeR, d.holeR, 96),
    cyl(x, y, z0 + d.lip, z0 + T + 0.5, d.holeR, d.holeR + T - d.lip + 0.5, 96),
  ]);

  // Two spring arms on an outer edge lying along +x at y = edge; nub faces +y.
  const ARM = { root: 10.5, tip: 30, t: 1.6, cut: 1.2, nubR: 1.6, out: 1.05 };
  const arms = (d, z0, z1) => {
    const cut = [], nub = [];
    for (const s of [-1, 1]) {
      const X = (a, b) => s > 0 ? [a, b] : [-b, -a];
      cut.push(box(...X(ARM.root, ARM.tip + ARM.cut), d.edge - ARM.t - ARM.cut, d.edge - ARM.t, z0 - 1, z1 + 1));
      cut.push(box(...X(ARM.tip, ARM.tip + ARM.cut), d.edge - ARM.t - ARM.cut, d.edge + 1, z0 - 1, z1 + 1));
      const e = ARM.out - ARM.nubR;
      nub.push(cyl(s * (ARM.tip - 1.8), d.edge + e, z0, z1, ARM.nubR, ARM.nubR, 32)
        .intersect(box(-99, 99, d.edge - ARM.t / 2, d.edge + 5, z0, z1)));
    }
    return { cut: M.union(cut), nub: M.union(nub) };
  };
  const grooves = (d, z0, z1) => {
    const g = [];
    for (const s of [-1, 1]) for (let k = 0; k < d.n; k++)
      g.push(cyl(s * (ARM.tip - 1.8) + at(d, k), d.edge + ARM.out - ARM.nubR, z0, z1, ARM.nubR + 0.25, ARM.nubR + 0.25, 32));
    return M.union(g);
  };
  const pips = (k, x, y, z, dx) => M.union(Array.from({ length: k }, (_, i) => cyl(x + i * dx, y, z - 0.6, z + 0.6, 1.2, 1.2, 24)));

  // ---- plates, built in their own frame (centre station), deck-local z ----
  function hPlate(d, layout, i) {
    const s = i ? -1 : 1, z0 = d.zh, z1 = z0 + d.hT, hi = d.seamHalf;
    const home = at(d, layout.home[i]);
    // Work in a frame where the outer edge is +y, then turn h1 by 180 degrees.
    const cy = d.Ay, Y = y => s * y;
    const mazes = [0, 1].map(j => {
      const e = layout.mazes[`h${i}v${j}`].edges;
      return { j, e, cx: (j ? 1 : -1) * d.Ax, cs: slot2D(d, e, (j ? 1 : -1) * d.Ax, Y(cy)) };
    });
    const slots = C.union(mazes.map(m => m.cs));
    const ys = [Y(hi), Y(d.edge)].sort((a, b) => a - b);
    const plan = rect(-d.hx, d.hx, ys[0], ys[1]);
    const a = arms(d, z0, z1), turn = q => i ? q.rotate([0, 0, 180]) : q;
    let body = ext(plan.subtract(slots), z0, z1).subtract(bite(d, -home, 0, z0, d.hT));
    // knob
    const k = bevel(rrect(8, d.knob / 2, 2.2), z1 - 1, d.zt + d.knobRise, 0, 1);
    const grip = M.union([-4, 0, 4].map(x => box(x - 0.8, x + 0.8, -20, 20, d.zt + d.knobRise - 1.2, d.zt + 30)));
    body = body.add(k.subtract(grip).translate([0, Y(d.rail), 0]));
    if (d.detent !== null) body = body.subtract(turn(a.cut));
    if (d.detent) body = body.add(turn(a.nub));
    // marks: ring round home, four studs round start
    const marks = [];
    for (const m of mazes) {
      const cell = q => [m.cx + at(d, d.n - 1 - q[i]), Y(cy) - at(d, q[2 + m.j])];
      const [hX, hY] = cell(layout.home), [sX, sY] = cell(layout.start);
// Halo: an unbroken ring the pin passes under, standing on whatever wall surrounds the cell.
      const halo = disc(hX, hY, d.ringR, 72).subtract(disc(hX, hY, d.slotR + 0.05, 72));
      const feet = disc(hX, hY, d.ringR + 0.5, 72).subtract(disc(hX, hY, d.slotR + 0.05, 72)).subtract(slots).intersect(plan)
        .offset(-0.45, "Round", 2, 24).offset(0.45, "Round", 2, 24);
      marks.push(ext(halo, z1 + d.haloZ, z1 + d.ringH), ext(feet, z1 - 0.2, z1 + d.haloZ + 0.01));
      for (const a1 of [-1, 1]) for (const b1 of [-1, 1])
        marks.push(cyl(sX + a1 * d.pitch / 2, sY + b1 * d.pitch / 2, z1 - 0.2, z1 + d.studH, 1.1, 0.8, 24));
    }
    body = body.add(M.union(marks));
    // A loop in the maze would free an island: tie it back with a footbridge above the pins.
    const bridges = [];
    const pz = z1 + d.pinProud + 0.4;
    const banned = new Set([layout.start, layout.home].flatMap(q => mazes.map(m => `${m.j}:${d.n - 1 - q[i]},${q[2 + m.j]}`)));
    for (let guard = 0; guard < 40; guard++) {
      const comps = body.decompose();
      if (comps.length < 2) break;
      const owner = (x, y) => comps.findIndex(c => !c.intersect(box(x - 0.15, x + 0.15, y - 0.15, y + 0.15, z0 + 1, z0 + 2)).isEmpty());
      let done = false;
      for (const pass of [0, 1]) {
        for (const m of mazes) for (const [A, B] of m.e) {
          if (!pass && (banned.has(`${m.j}:${A}`) || banned.has(`${m.j}:${B}`))) continue;
          const mx = m.cx + (at(d, A[0]) + at(d, B[0])) / 2, my = Y(cy) - (at(d, A[1]) + at(d, B[1])) / 2;
          const along = A[1] === B[1], off = d.pitch / 2, u = along ? [0, off] : [off, 0];
          const p0 = owner(mx + u[0], my + u[1]), p1 = owner(mx - u[0], my - u[1]);
          if (p0 < 0 || p1 < 0 || p0 === p1) continue;
          const L = d.pitch / 2 + 1.1, W = 1.4, S = d.slotR + 0.1;
          const b = along ? box(mx - W, mx + W, my - L, my + L, z1 - 0.2, pz + 1).subtract(box(mx - 9, mx + 9, my - S, my + S, z1 - 1, pz))
            : box(mx - L, mx + L, my - W, my + W, z1 - 0.2, pz + 1).subtract(box(mx - S, mx + S, my - 9, my + 9, z1 - 1, pz));
          body = body.add(b); bridges.push([m.j, A, B]); done = true; break;
        }
        if (done) break;
      }
      if (!done) break;
    }
    body = body.subtract(pips(i + 1, -d.hx + 6, Y(d.edge - 9), z0, 4));
    return { solid: body, bridges, slots };
  }

  function vPlate(d, layout, j) {
    const s = j ? 1 : -1, z0 = d.z0, z1 = z0 + d.vT, up = d.zh + d.hT;
    const X = (a, b) => [s * a, s * b].sort((p, q) => p - q);
    const home = -at(d, layout.home[2 + j]);
    let body = box(...X(d.seamHalf, d.edge), -d.vy, d.vy, z0, z1);
    const inner = d.winX + 0.9;
    body = M.union([body,
      box(...X(inner, d.edge), -ARM.root + 1.5, ARM.root - 1.5, z0, up),
      box(...X(inner, d.edge), d.vy - 6, d.vy, z0, up),
      box(...X(inner, d.edge), -d.vy, -d.vy + 6, z0, up)]);
    body = body.subtract(bite(d, 0, -home, z0, d.vT));
    const pinTop = d.zh + d.hT + d.pinProud;
    for (const q of [1, -1]) body = body.add(M.union([
      cyl(s * d.Ax, q * d.Ay, z1 - 0.5, pinTop - 0.8, d.pinD / 2), cyl(s * d.Ax, q * d.Ay, pinTop - 0.8, pinTop, d.pinD / 2, d.pinD / 2 - 0.8)]));
    const zk = d.zt + d.knobRise;
    const knob = bevel(disc(0, 0, d.knob / 2, 72), up - 1, zk, 0, 1).subtract(M.sphere(11, 96).translate([0, 0, zk + 9.6]));
    body = body.add(knob.translate([s * d.rail, 0, 0]));
    const a = arms(d, z0, z1), turn = q => q.rotate([0, 0, j ? -90 : 90]);
    if (d.detent !== null) body = body.subtract(turn(a.cut));
    if (d.detent) body = body.add(turn(a.nub));
    body = body.subtract(pips(j + 1, s * (d.edge - 9) - (j ? 4 : 0), d.vy - 12, z0, 4));
    return { solid: body };
  }

  // ---- fixed parts ----
  const key2D = (r, R, w, ang) => disc(0, 0, r).add(rect(-R, R, -w / 2, w / 2).intersect(disc(0, 0, R))).rotate(ang);
  const corners = d => [[1, 1], [-1, 1], [-1, -1], [1, -1]].map(([a, b]) => ({ x: a * d.key, y: b * d.key, ang: a * b > 0 ? -45 : 45 }));
  const KEY = { r: 3.4, R: 5.6, w: 4.6, head: 6.8, shelf: 3, lug: 1.6 };

  function deck(d) {
    const z = d.standH, top = d.zl, out = rrect(d.body, d.body, d.corner);
    let b = ext(out, z, top);
    const P = d.post, W = d.wall;
    b = b.subtract(M.union([
      box(-P, P, -W, W, d.zh, top + 1), box(-W, W, -P, P, d.z0, top + 1),
      box(-P, P, -P, P, d.z0, top + 1)]));
    b = b.add(M.union([1, -1].map(q => box(-d.seam / 2, d.seam / 2, ...(q > 0 ? [d.cone, P + 0.5] : [-P - 0.5, -d.cone]), d.z0 - 0.2, d.z0 + d.vT - 0.1))));
    const g = grooves(d, d.z0, top + 1);
    b = b.subtract(M.union([0, 90, 180, 270].map(r => g.rotate([0, 0, r]))));
    b = b.subtract(cyl(0, 0, z - 1, d.z0 + 1, d.holeR + 0.6, d.holeR + 0.6, 96));
    for (const c of corners(d)) b = b.subtract(ext(key2D(KEY.r + 0.4, KEY.R + 0.4, KEY.w + 0.8, c.ang).translate([c.x, c.y]), z - 1, top + 1));
    b = b.subtract(M.union([[1, 1], [-1, 1], [-1, -1], [1, -1]].map(([a, e]) => cyl(a * (P + 3.4), e * (P + 3.4), top - 3.4, top + 1, 2.2, 2.2, 32))));
    b = b.subtract(M.union(dowels(d).map(([x, y]) => cyl(x, y, z - 1, z + 3, 3.25))));
    // matching assembly pips
    const Y = d.edge - 9;
    b = b.subtract(M.union([pips(1, -P + 4, Y, d.zh, 4), pips(2, -P + 4, -Y, d.zh, 4), pips(1, -Y, P - 6, d.z0, 4), pips(2, Y - 4, P - 6, d.z0, 4)]));
    return b;
  }
  const dowels = d => [[9, 30], [-9, 30]].map(([x]) => [x > 0 ? 40 : -40, 0]);

  function lid(d) {
    const z = d.zl, top = d.zt, B = d.barHalf;
    let b = bevel(rrect(d.body, d.body, d.corner), z, top, 0, 1.6);
    const win = rrect(d.winX, (d.winY - B) / 2, 2.5), wy = (d.winY + B) / 2;
    const flare = (cs, x, y) => M.union([ext(cs, z - 1, top + 1), M.hull([ext(cs, top - 1.2, top - 1.199), ext(cs.offset(1.3, "Round"), top + 0.1, top + 0.101)])]).translate([x, y, 0]);
    b = b.subtract(M.union([flare(win, 0, wy), flare(win, 0, -wy)]));
    const e = d.half + 0.35;
    const hs = rrect(8 + e, d.slotHalf, 2.4), vs = C.hull([disc(0, -d.half, d.slotHalf, 72), disc(0, d.half, d.slotHalf, 72)]);
    const fl = (cs, x, y) => M.union([ext(cs, z - 1, top + 1), M.hull([ext(cs, top - 0.8, top - 0.799), ext(cs.offset(0.9, "Round"), top + 0.1, top + 0.101)])]).translate([x, y, 0]);
    b = b.subtract(M.union([fl(hs, 0, d.rail), fl(hs, 0, -d.rail), fl(vs, d.rail, 0), fl(vs, -d.rail, 0)]));
    // seam rib guiding the inner edges of both h plates
    b = b.add(M.union([1, -1].map(q => box(...(q > 0 ? [d.wellR + 4.6, d.winX + 0.2] : [-d.winX - 0.2, -d.wellR - 4.6]), -d.seam / 2, d.seam / 2, d.zh + 0.3, z + 0.2))));
    // pegs into the deck corners
    b = b.add(M.union([[1, 1], [-1, 1], [-1, -1], [1, -1]].map(([a, q]) => cyl(a * (d.post + 3.4), q * (d.post + 3.4), z - 2.8, z + 0.2, 1.7, 1.95, 32))));
    // well seat, open from below
    const S = d.wellR + 3.8;
    b = b.subtract(M.union([cyl(0, 0, z - 1, top + 1, d.wellR + 2.5, d.wellR + 2.5, 96), box(-S - 0.2, S + 0.2, -S - 0.2, S + 0.2, z - 1, z + 1.7)]));
    for (const c of corners(d)) {
      b = b.subtract(ext(key2D(KEY.r + 0.4, KEY.R + 0.4, KEY.w + 0.8, c.ang).translate([c.x, c.y]), z - 1, top + 1));
      b = b.subtract(cyl(c.x, c.y, top - (KEY.head + 0.25 - KEY.r), top + 0.001, KEY.r, KEY.head + 0.25));
    }
    return b;
  }

  function well(d) {
    const z = d.zl + 0.1, top = d.zh + d.hT + d.ballD + 1, S = d.wellR + 3.8, ro = d.wellR + 2.2;
    let b = box(-S, S, -S, S, z, z + 1.4).add(bevel(disc(0, 0, ro, 96), z, top, 0, 0.8));
    b = b.subtract(M.union([cyl(0, 0, z - 1, top + 1, d.wellR, d.wellR, 96), cyl(0, 0, top - 1, top + 0.01, d.wellR, d.wellR + 1, 96)]));
    // sight slits, much narrower than the marble
    const sl = C.hull([disc(0, 0, 2.6), disc(0, 30, 2.6)]);
    for (const a of [45, 135]) b = b.subtract(ext(sl, -20, 20).rotate([90, 0, 0]).translate([0, 0, d.zt + 3.6]).rotate([0, 0, a]));
    return b;
  }

  function stand(d) {
    const o = d.body - d.inset, H = d.standH, out = rrect(o, o, d.corner - d.inset), w = 2.4;
    let b = bevel(out, 0, H, 1.2, 0).subtract(ext(rrect(o - w, o - w, d.corner - d.inset - w), 1.6, H + 1));
    const cor = corners(d).map(c => cyl(c.x, c.y, 0.5, H, 8.4)), lim = bevel(out, 0, H, 1.2, 0);
    const dish = bevel(C.hull([disc(0, d.dishY, 17, 96), rect(-17, 17, -o - 1, -o + 3)]), 0, 10, 1.2, 1);
    b = M.union([b, ...cor.map(c => c.intersect(lim)), box(-12.3, 12.3, -o + 1, 13, 0.5, H), dish,
      box(-o + 1, -12, -1, 1, 0.5, H), box(12, o - 1, -1, 1, 0.5, H),
      ...dowels(d).map(([x, y]) => cyl(x, y, 1, H, 4.5)), ...dowels(d).map(([x, y]) => cyl(x, y, H - 0.5, H + 1.9, 3, 2.7))]);
    // marble run: a sloping half pipe open to the top, ending in the dish
    const R = 9.5, S = (y, z) => M.sphere(R, 64).translate([0, y, z]);
    const y0 = 1, a = S(y0, d.dishZ + (y0 - d.dishY) * d.tan + R), q = S(d.dishY, d.dishZ + R), up = [0, 0, 40];
    b = b.subtract(M.hull([a, q, a.translate(up), q.translate(up)]));
    b = b.subtract(M.hull([M.sphere(22, 128).translate([0, d.dishY, d.dishZ + 22]), M.sphere(22, 128).translate([0, d.dishY, 70])]).intersect(cyl(0, d.dishY, 0, 60, 14.6, 14.6, 96)));
    const zs = H - KEY.shelf, rr = KEY.r + 0.4, R2 = KEY.R + 0.4;
    for (const c of corners(d)) {
      let cav = M.union([
        ext(key2D(rr, R2, KEY.w + 0.8, c.ang), zs - 3, H + 1),
        cyl(0, 0, zs - (R2 - rr), zs + 0.001, R2, rr), cyl(0, 0, zs - 8, zs - (R2 - rr) + 0.001, R2)]);
      b = b.subtract(cav.translate([c.x, c.y, 0]));
    }
    return b;
  }

  function keyPart(d) {
    const top = d.zt - 0.05, zs = d.standH - KEY.shelf - 0.25, rise = KEY.R - KEY.r;
    const b = zs - rise - KEY.lug, turn = pts => M.revolve(new C([pts]), 72);
    const lug = turn([[0, b], [KEY.R - 0.6, b], [KEY.R, b + 0.6], [KEY.R, zs - rise], [1, zs - rise + KEY.R - 1], [0, zs - rise + KEY.R - 1]])
      .intersect(box(-9, 9, -KEY.w / 2, KEY.w / 2, 0, 99));
    const shaft = turn([[0, b], [KEY.r, b], [KEY.r, top - KEY.head + KEY.r], [KEY.head, top], [0, top]]);
    return M.union([shaft, lug])
      .subtract(box(-5.4, 5.4, -1, 1, top - 1.4, top + 1));
  }

  function buildParts(layout, dims = {}) {
    const d = measure(layout, dims), parts = {}, I = { rot: [0, 0, 0] };
    const add = (name, solid, o) => { parts[name] = { name, solid, move: () => [0, 0, 0], explode: 0, print: I, kind: "fixed", ...o }; };
    add("stand", stand(d), { explode: -55, color: "stand" });
    add("deck", deck(d), { explode: 0, color: "deck" });
    const bridges = {};
    for (const j of [0, 1]) add(`v${j}`, vPlate(d, layout, j).solid, { kind: "v", explode: 42, color: "v", move: s => [0, -at(d, s[2 + j]), 0] });
    for (const i of [0, 1]) {
      const r = hPlate(d, layout, i); bridges[`h${i}`] = r.bridges;
      add(`h${i}`, r.solid, { kind: "h", explode: 78, color: "h", move: s => [at(d, s[i]), 0, 0] });
    }
    add("well", well(d), { explode: 106, color: "well" });
    add("lid", lid(d), { explode: 132, color: "lid", print: { rot: [180, 0, 0] } });
    const k = keyPart(d);
    corners(d).forEach((c, i) => add(`key${i}`, k.rotate([0, 0, c.ang + 90]).translate([c.x, c.y, 0]), { explode: 176, color: "key", kind: "key", print: { rot: [180, 0, 0] }, axis: c }));
    add("marble", M.sphere(d.ballD / 2, 96), { kind: "ball", explode: 165, color: "ball", bought: true, move: () => d.ballRest });
    const g = M.sphere(d.ballD / 2, 128);
    const hole = cyl(0, 0, -5, 5, 2.6, 2.6, 40);
    return { dims: d, parts, bridges, extra: { ball_half: g.subtract(hole).intersect(box(-20, 20, -20, 20, 0, 20)), ball_peg: cyl(0, 0, 0, 9.6, 2.5, 2.5, 40) } };
  }
  const printPose = part => {
    let s = part.solid.rotate(part.print.rot); const b = s.boundingBox();
    return s.translate([-(b.min[0] + b.max[0]) / 2, -(b.min[1] + b.max[1]) / 2, -b.min[2]]);
  };
  const stl = solid => {
    const m = solid.getMesh(), n = m.numTri, buf = Buffer.alloc(84 + 50 * n), V = m.vertProperties, k = m.numProp;
    buf.writeUInt32LE(n, 80);
    for (let i = 0; i < n; i++) {
      const p = [0, 1, 2].map(c => { const v = m.triVerts[3 * i + c] * k; return [V[v], V[v + 1], V[v + 2]]; });
      const u = p[1].map((a, c) => a - p[0][c]), w = p[2].map((a, c) => a - p[0][c]);
      let N = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]]; const L = Math.hypot(...N) || 1;
      let o = 84 + 50 * i;
      for (const q of [N.map(a => a / L), ...p]) for (const a of q) { buf.writeFloatLE(a, o); o += 4; }
    }
    return buf;
  };
  return { buildParts, measure, printPose, stl, slot2D, at, ARM };
}
async function load() {
  const Module = (await import("manifold-3d")).default; const w = await Module(); w.setup(); return TrapdoorCAD(w);
}
module.exports = { TrapdoorCAD, DEFAULTS, load };
