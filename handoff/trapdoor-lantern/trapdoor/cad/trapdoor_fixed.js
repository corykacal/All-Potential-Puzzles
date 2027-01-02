/* Trapdoor version 2: the parts that are the same for every puzzle of one size. */
"use strict";
module.exports = (T, KEY) => {
  const { M, C, box, cyl, disc, rect, ext, spin, rrect, outR, inR, turn, bevel, at } = T;
  const both = q => M.union([q, q.rotate([0, 0, 180])]), both2 = q => C.union([q, q.rotate(180)]);
  const four = f => M.union([[1, 1], [-1, 1], [-1, -1], [1, -1]].map(([a, b]) => f(a, b)));
  const key2D = (r, R, w, ang) => disc(0, 0, r, 40).add(rect(-R, R, -w / 2, w / 2).intersect(disc(0, 0, R, 40))).rotate(ang);
  const keyAt = d => [[1, 1], [-1, 1], [-1, -1], [1, -1]].map(([a, b]) => ({ x: a * d.key[0], y: b * d.key[1] }));
  const pegAt = (d, a, b) => [a * (d.key[0] - 7.5), b * (d.key[1] + 3.1)];
  const g = KEY.gap;

  function deck(d) {
    const z = d.standH, top = d.zl, far = 199;
    const reach = -d.kvy + 6 + d.half + 0.6;                                  // how far a v arm swings
    const blocks = both2(C.union([rect(d.hOut + d.half + 0.35, far, reach, far), rect(-far, -d.hTabIn - d.half - 0.35, d.Ay + 8.6, far)]));
    const low = inR(outR(rect(-d.wallX, d.wallX, -d.ledge, d.ledge).subtract(blocks), 1), 3.2), high = inR(outR(rect(-d.wallX, d.wallX, -d.wallY, d.wallY).subtract(blocks), 1), 3.2);
    let b = bevel(rrect(d.hx, d.hy, d.corner), z, top, 0.6, 0).subtract(M.union([ext(low, d.z0, top + 1), ext(high, d.zh, top + 1)]));
    // floor ribs: each v plate has a groove at its own offset, so it only sits in its own bay
    b = b.add(M.union([box(-d.rib[0] - 1.2, -d.rib[0] + 1.2, -d.ledge - 0.5, d.ledge + 0.5, d.z0 - 0.2, d.z0 + 1.4), box(d.rib[1] - 1.2, d.rib[1] + 1.2, -d.ledge - 0.5, d.ledge + 0.5, d.z0 - 0.2, d.z0 + 1.4)]));
    // notched rail for the v spring arms
    const e = d.vSlab + d.guide;
    b = b.add(both(box(-e - 3.2, -e, d.kvy + 6 + d.half + 3.5, d.ledge + 0.5, d.z0 - 0.2, d.zv)));
    const notch = (edge, x, z0) => M.union(Array.from({ length: d.n }, (_, k) => ext(T.nub2D(d, x + at(d, k), edge, 0.16), z0, top + 1)));
    const ah = T.arm(d, d.yEdge, T.ARMH.root, T.ARMH.tip, 0, 1).at, av = T.arm(d, d.vSlab, T.ARMV.root, T.ARMV.tip, 0, 1).at;
    b = b.subtract(both(M.union([notch(d.yEdge, ah, d.zh), notch(d.vSlab, av, d.z0).rotate([0, 0, 90])])));
    // marble hole with the two peep slots
    b = b.subtract(ext(C.union([disc(0, 0, d.jawR + 1.1, 96), rect(-d.peek - 0.6, d.peek + 0.6, -3.4, 3.4)]), z - 1, d.z0 + 1));
    for (const k of keyAt(d)) b = b.subtract(ext(key2D(KEY.r + g, KEY.R + g, KEY.w + 2 * g, 0).translate([k.x, k.y]), z - 1, top + 1));
    b = b.subtract(four((p, q) => cyl(...pegAt(d, p, q), z - 1, z + 2.6, 1.55, 1.55, 32)));
    return b.add(four((p, q) => cyl(...pegAt(d, p, q), top - 0.5, top + 1, 1.2, 1, 32)));
  }

  function windows(d) {             // lid openings of the north side; the south side is the same turned round
    const x0 = -(d.hTabIn + d.half + 0.6), x1 = d.hOut + d.half + 0.6, v0 = -d.kvy - d.half - d.knobR - 0.5, v1 = -d.kvy + d.half + d.knobR + 0.5;
    return C.union([rect(x0, x1, d.stripOut, d.lipIn), rect(-(d.kh + d.gripX + d.half + 0.5), x0 + 3, d.Ay - 7.6, d.Ay + 7.6),
      rect(x1 - 0.5, d.kv + d.knobR + 0.5, v0, v1), rect(x1 - 3, x1 + 1, d.stripOut, v1)]);
  }
  function lid(d) {
    const z = d.zl, top = d.zt, chX = d.hTabIn + d.half - 6;
    let b = bevel(rrect(d.hx, d.hy, d.corner), z, top, 0, 0.6);
    const win = outR(inR(windows(d), 2), 2.2), chan = rrect(chX, d.stripIn, 4);
    b = b.subtract(M.union([T.openTop(both2(win), z - 1, top, 0.8), T.openTop(chan, z - 1, top, 0.8)]));
    // long slope on the outer long edges, so the lid does not hide the front row of a maze
    const w = 2.4, bar = (y0, y1, z0) => box(-(d.hTabIn + d.half + 1.1), d.hOut + d.half + 1.1, y0, y1, z0, z0 + 0.01);
    b = b.subtract(both(M.hull([bar(d.lipIn - 3, d.lipIn, top - w), bar(d.lipIn - 3, d.lipIn + w, top)])));
    // four low posts hold the marble and leave all four sides open
    const ring = disc(0, 0, d.nestR + 3, 96).subtract(disc(0, 0, d.nestR, 96));
    const wedge = a => C.hull([disc(0, 0, 0.01, 8), ...[a - 15, a, a + 15].map(t => disc(20 * Math.cos(t * Math.PI / 180), 20 * Math.sin(t * Math.PI / 180), 0.01, 8))]);
    const posts = outR(C.union([45, 135, 225, 315].map(a => ring.intersect(wedge(a)))), 0.9);
    b = b.add(M.union([ext(posts, z, d.postTop - 0.8), ...[0, 1, 2, 3].map(k => ext(posts.offset(-0.2 * (k + 1), "Round", 2, 24), d.postTop - 0.8, d.postTop - 0.6 + 0.2 * k))]));
    // grooves under the long edges guide the h plates; the two offsets differ
    for (const i of [0, 1]) { const y = d.yEdge - d.lidRib[i], q = box(-(d.hTabIn + d.half - 1.1), d.hOut + d.half - 2.1, y - d.guide, y + 1.5 + d.guide, z - 1, z + 1.5); b = b.subtract(turn(q, i)); }
    for (const k of keyAt(d)) {
      b = b.subtract(ext(key2D(KEY.r + g, KEY.R + g, KEY.w + 2 * g, 0).translate([k.x, k.y]), z - 1, top + 1));
      const seat = C.union([disc(0, 0, KEY.head + 0.25, 64), ...[45, 135, 225, 315].map(a => disc(KEY.head - 0.15, 0, 0.95, 24).rotate(a))]);
      b = b.subtract(ext(seat.translate([k.x, k.y]), top - KEY.sink, top + 1));
    }
    return b.subtract(four((p, q) => cyl(...pegAt(d, p, q), z - 1, z + 1.25, 1.45, 1.45, 32)));
  }

  // Quarter-turn key. Two spring fingers in the head drop into notches every 90 degrees.
  function keyPart(d) {
    const top = d.zt + KEY.proud, seat = d.zt - KEY.sink, zs = d.standH - KEY.shelf - 0.3, rise = KEY.R - KEY.r, b = zs - rise - KEY.lug;
    const lug = spin([[0, b], [KEY.R - 0.5, b], [KEY.R, b + 0.5], [KEY.R, zs - rise], [1, zs - rise + KEY.R - 1], [0, zs - rise + KEY.R - 1]], 64).intersect(box(-9, 9, -KEY.w / 2, KEY.w / 2, 0, 99));
    const shaft = cyl(0, 0, b, seat + 0.5, KEY.r, KEY.r, 48);
    const H = KEY.head, slit = [];
    for (const a of [45, 225]) {              // finger tip at angle a, root 90 degrees earlier
      const arc = Array.from({ length: 19 }, (_, k) => disc(H - 1.65, 0, 0.35, 12).rotate(a - 92 + 5.4 * k));
      for (let k = 0; k + 1 < arc.length; k++) slit.push(C.hull([arc[k], arc[k + 1]]));
      slit.push(rect(H - 2, H + 2, 0, 0.7).rotate(a + 4.5));
    }
    const nubs = [45, 225].map(a => disc(H - 0.15, 0, 0.75, 24).rotate(a));
    const head2 = C.union([disc(0, 0, H, 72), ...(d.detent ? nubs : [])]).subtract(C.union(slit));
    let q = M.union([shaft, lug, ext(head2, seat, top)]);
    return q.subtract(box(-2.25, 2.25, -0.8, 0.8, top - 1.3, top + 1));
  }

  function stand(d) {
    const ox = d.hx - d.inset, oy = d.hy - d.inset, H = d.standH, w = 2, rc = d.corner - d.inset;
    const out = rrect(ox, oy, rc), inn = rrect(ox - w, oy - w, rc - w), lim = bevel(out, 0, H, 1, 0);
    const skirt = ext(out.subtract(inn), 0, H).intersect(lim);
    // open sides: wide round-cornered cut-outs from the top, so nothing needs support
    const gap = (hx, z0) => inR(outR(C.union([rect(-hx, hx, z0, 60)]), 5), 1);
    const cut = M.union([ext(gap(ox - 22, 7), -99, 99).rotate([90, 0, 0]), ext(gap(oy - 21, 7), -99, 99).rotate([90, 0, 90])]);
    let b = skirt.subtract(cut);
    b = b.add(M.union(keyAt(d).map(k => cyl(k.x, k.y, 0, H, 6.9))).intersect(lim));
    b = b.add(four((p, q) => cyl(...pegAt(d, p, q), 0, H, 3.4, 3.4, 40)).intersect(lim));
    b = b.add(four((p, q) => cyl(...pegAt(d, p, q), H - 0.5, H + 2, 1.3, 1.1, 32)));
    // marble run: shaft under the jaws, half pipe to the front, round dish
    const R = 9.5, zr = y => d.dishZ + (y - d.dishY) * d.tan, slab = (y0, y1, z) => box(-R - 1.8, R + 1.8, y0, y1, 0, z);
    b = b.add(M.union([slab(-10.5, 12.4, H - 0.3), M.hull([slab(-10.6, -10.4, H - 0.3), slab(-26, -25, zr(-25) + 9)]), M.hull([slab(-26, -25, zr(-25) + 9), slab(-oy + 0.5, -oy + 1.5, zr(-oy) + 9)])]));
    b = b.add(M.union([box(-ox + 1, -R, -2.5, 2.5, 0, 2.4), box(R, ox - 1, -2.5, 2.5, 0, 2.4), box(-2.5, 2.5, 12, oy - 1, 0, 2.4)]));
    b = b.add(bevel(C.hull([disc(0, d.dishY, d.dishR + 2, 96), rect(-d.dishR - 2, d.dishR + 2, -oy - 0.5, -oy + 1.5)]), 0, 8.6, 1, 0.8));
    const S = (y, z) => M.sphere(R, 64).translate([0, y, z]), a = S(1, zr(1) + R), q = S(d.dishY, d.dishZ + R), up = [0, 0, 50];
    b = b.subtract(M.hull([a, q, a.translate(up), q.translate(up)]));
    const bowl = M.sphere(20, 128).translate([0, d.dishY, d.dishZ + 20]);
    b = b.subtract(M.hull([bowl, bowl.translate([0, 0, 40])]).intersect(cyl(0, d.dishY, 0, 60, d.dishR, d.dishR, 96)));
    const zs = H - KEY.shelf, rr = KEY.r + g, R2 = KEY.R + g;
    for (const k of keyAt(d)) b = b.subtract(M.union([ext(key2D(rr, R2, KEY.w + 2 * g, 0), zs - 3, H + 1),
      cyl(0, 0, zs - (R2 - rr), zs + 0.001, R2, rr, 48), cyl(0, 0, zs - 6.5, zs - (R2 - rr) + 0.001, R2, R2, 48)]).translate([k.x, k.y, 0]));
    return b;
  }
  return { deck, lid, stand, keyPart, keyAt };
};
