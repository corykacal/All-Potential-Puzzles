/* Base and roof of the Gemfall lantern. The gem goes in through the chimney in the roof and comes out of the door in the base. */
"use strict";
const { D, bearing } = require("./solids.js"), { bent, rad } = require("./kernel.js");
const hexHole = K => K.hexagon(D.hexAF + 2 * D.hexFit).intersect(K.circle(D.hexCut + D.hexFit));
const tick = (K, r, z0, z1) => K.ex(K.poly([[r + 0.1, -1.6], [r - 1.6, 0], [r + 0.1, 1.6]]), z0, z1).rotate([0, 0, 60]); // lines up with the wheel ticks
// bar guide: a slot the bar's head and foot slide in
const guide = (K, out) => K.rect(D.barIn - 0.3, out, -D.footW / 2 - D.endFit, D.footW / 2 + D.endFit);

const slope = (D.floorOut - D.floorIn) / (D.gemRestR - D.exitR), floorAt = x => D.floorIn + slope * (x - D.exitR);

function base(K, L) {
  const { M, rect, poly, slot, ex, thin, cyl, lathe, many, blend, circle } = K, bot = -D.baseH, R = D.baseR, F = D.footR, r1 = D.ringIn - D.ringFit, st = -D.ringH - 0.3, G = D.gemRestR, sill = D.floorOut + D.lip;
  const body = lathe([[0, bot], [F - 0.8, bot], [F, bot + 0.8], [F, bot + 3.2], [F - 0.4, bot + 3.9], [F - 1.2, bot + 4.3], [R + 0.7, bot + 5.2], [R + 0.15, bot + 6.2], [R, bot + 7.4], [R, st - 0.5], [R - 0.5, st], [r1, st], [r1, -0.7], [r1 - 0.7, 0], [0, 0]]);
  // gem channel with the door on +x: straight drop, sloping floor, round cup outside where the gem comes to rest
  // the tunnel has level ceilings on 45 deg shoulders (one short bridge each): high inside, low under the click ring
  const q = D.holeQ + 0.4, w = D.doorHalf, v = D.doorFlat, tunnel = (x0, x1) => { const c = floorAt(x0) + 8.3 + w * Math.SQRT2, p = [[w, bot], [w, c - w], [v, c - v], [v, c - v + 0.3]]; return ex(poly([...p, ...[...p].reverse().map(([x, y]) => [-x, y])]), x0, x1).rotate([90, 0, 90]); };
  const under = ex(rect(-5, 80, -30, 30), -80, 0).rotate([0, -Math.atan(slope) * 180 / Math.PI, 0]).translate([0, 0, floorAt(0)]);
  const drop = many([ex(slot(D.exitHole, D.exitR, q), -40, 1), blend(thin(slot(D.exitHole, D.exitR, q), -1.2), ex(slot(D.exitHole, D.exitR, q + 0.7).intersect(rect(D.exitR - 6, D.exitR + 5, -40, 40)), -40, -2))]).subtract(under);
  const cup = cyl(9.9, bot, sill - 0.6).add(cyl(9.9, sill - 0.6, sill, 9.3)).translate([G, 0, 0]).intersect(lathe([[30, bot - 0.01], [G + 9.1, bot - 0.01], [G + 9.9, bot + 0.8], [G + 9.9, 20], [30, 20]]));
  let s = body.add(cup.rotate([0, 0, bearing(L.exit)])).subtract(many([tunnel(D.exitR, D.lintelR).add(tunnel(D.lintelR - 0.01, G)).subtract(under), drop, ex(rect(D.baseR - 0.5, 60, -6.5, 6.5), D.floorOut + 12, st + 0.01), M.sphere(9.2, 96).translate([G, 0, D.floorOut + 9.2])]).rotate([0, 0, bearing(L.exit)]));
  // bar niches, open to the outside: that is how the bars go in, and where their feet show
  for (const a of L.sites) s = s.subtract(ex(guide(K, 60), D.slotLow, 5).rotate([0, 0, 60 * a]));
  // core socket, throat for the snap arms, and the pocket below it where they spring open
  const tx = D.armX + D.snapFit, ty = D.hexAF / 2 + D.snapFit, zc = -D.socket - D.throat, hex = hexHole(K);
  s = s.subtract(many([ex(hex, -D.socket, 1), blend(thin(hex.offset(0.5, "Miter"), 0), thin(hex, -0.5)), ex(rect(-tx, tx, -ty, ty), zc - 1, 1 - D.socket), cyl(D.snapR + 0.3, -60, zc)]).rotate([0, 0, bearing(L.top)]));
  // pockets for the ring hooks, each with a notch for the tip of a small screwdriver
  for (let k = 0; k < 3; k++) { const x = r1 - D.latchBite - 0.35; const n = D.hookFlat; s = s.subtract(ex(poly([[-3.1, -8.2], [3.1, -8.2], [3.1, n - 6.1], [n, -3], [n, 1], [-n, 1], [-n, -3], [-3.1, n - 6.1]]), x, 60).rotate([90, 0, 90]).rotate([0, 0, 120 * k + D.latchAt])); }
  for (let j = 0; j < 3; j++) for (let k = 0; k <= j; k++) s = s.subtract(cyl(0.9, -0.7, 1).translate([29.6, 2.6 * (k - j / 2), 0]).rotate([0, 0, 60 * L.sites[j]])); // slot for bar 1, 2, 3
  return s.subtract(tick(K, r1, -0.8, 1));
}

function roof(K, L, flex = false) {
  const { M, circle, rect, poly, slot, ex, thin, cyl, lathe, many, blend, soft, bevel } = K, z = D.roofZ, R = D.roofR, E = D.eaveR, T = D.roofTop, px = D.pocketR, B = D.bossR, up = r => z + (r - B) * 1.04;
  const arc = (r, a0, a1, n) => Array.from({ length: n + 1 }, (_, i) => { const a = rad(a0 + (a1 - a0) * i / n); return [r * Math.cos(a), r * Math.sin(a)]; });
  const e0 = up(E), cs = D.slotTop - 3.4, shoulder = arc(7, 0, 72, 12).map(([x, y]) => [R - 7 + x, cs + y]), last = shoulder.at(-1);
  const crown = Array.from({ length: 12 }, (_, i) => { const t = (i + 1) / 12; return [last[0] + (13 - last[0]) * t, last[1] + (T - 1 - last[1]) * (0.5 * t + 0.5 * t * t)]; });
  const body = lathe([[0, z], [B, z], [E, e0], [E, e0 + 1.4], [E - 0.3, e0 + 2.1], [E - 1, e0 + 2.6], [R + 0.6, e0 + 3.3], [R + 0.1, e0 + 4.1], [R, e0 + 5], ...shoulder, ...crown, [12.2, T - 0.3], [11.5, T], [0, T]]);
  const collar = cyl(D.collarR, z + 12, T - 1).add(cyl(D.collarR, T - 1, T, D.collarR - 1)).translate([px, 0, 0]);
  // ring handle across the chimney's bearing, pointed inside so it prints without support
  const e = D.ringEye, w = D.ringBar, half = p => poly([...p, ...[...p].reverse().map(([x, y]) => [-x, y])]), outer = half([[e + w, -e - 4], ...arc(e + w, 0, 90, 24)]), eye = half([[e, -e - 9], ...arc(e, 0, 45, 9), [1.5, e * Math.SQRT2 - 1.5]]);
  const loop = bevel(soft(outer.subtract(eye), 0.01), -D.ringDepth / 2, D.ringDepth / 2, 1, 1).rotate([90, 0, 90]).translate([0, 0, T + e - 0.6]).intersect(ex(rect(-9, 9, -40, 40), T - 2, 200));
  let s = many([body, collar, loop]);
  // gem hole: funnel lip on top; at the bottom the same slot and lip as every other hole, because a gem may wait here
  // and the same distance between the edges that could pinch it
  const rt = D.tunnelR, lip = slot(D.holeR, px, D.holeQ), clip = rect(px - 6, px + 4, -40, 40), e1 = D.cheekEnd - D.roofGap;
  s = s.subtract(many([cyl(rt, z + 8, T + 1).translate([px, 0, 0]), cyl(rt, T - 1.6, T + 0.01, rt + 1.61).translate([px, 0, 0]), ex(lip, z - 1, z + 12), blend(thin(lip, z + 12), thin(circle(rt, px), z + 15)),
    blend(thin(slot(D.holeR, px, D.holeQ + e1).intersect(clip), z - 0.002), thin(lip.intersect(clip), z + e1))]));
  // two spring fingers in the wall of the hole: the gem clicks in past them and cannot fall back out
  const fw = D.fingerW / 2, f0 = D.fingerRoot, f1 = D.fingerTop, zb = D.fingerBump, g = D.gateR, zone = h => rect(px - h, px + h, 0, 40), wall = circle(rt + D.fingerT, px).subtract(circle(rt, px)), press = bent(D.gemR + 0.05 - g, zb - f0);
  const cut = ex(circle(rt + D.fingerT + D.fingerGap, px).subtract(circle(rt - 0.5, px)).intersect(zone(fw + 0.7)), f0, T + 2);
  const nub = blend(ex(rect(px - fw + 0.6, px + fw - 0.6, g, g + 0.05), zb - 0.5, zb + 0.5), ex(rect(px - fw + 0.6, px + fw - 0.6, rt + 0.2, rt + 0.5), zb - 1.5, zb + 1.9));
  let finger = ex(wall.intersect(zone(fw)), f0 - 0.01, f1).add(nub);
  if (flex) finger = finger.refineToLength(1.5).warp(v => { v[1] += press(v[2] - f0); });
  for (const side of [false, true]) { const m = x => (side ? x.mirror([0, 1, 0]) : x); s = s.subtract(m(cut)).add(m(finger)); }
  // core socket and throat
  const tx = D.armX + D.snapFit, ty = D.hexAF / 2 + D.snapFit, zs = z + D.roofSocket, hex = hexHole(K);
  s = s.subtract(many([ex(hex, z - 1, zs), blend(thin(hex.offset(0.6, "Miter"), z - 0.002), thin(hex, z + 0.6)), ex(rect(-tx, tx, -ty, ty), zs - 1, T + 0.01)])).rotate([0, 0, bearing(L.top)]);
  // bar guides. Under the eave each one opens to the outside in a pointed arch: the eave can then print without support, and the heads show.
  // A deeper, narrower slot inwards is for the one tooth that can rise above the top wheel.
  const gable = (half, h, flat, x0, x1) => ex(poly([[-half, z - 1], [half, z - 1], [half, h], [flat, h + half - flat], [-flat, h + half - flat], [-half, h]]), x0, x1).rotate([90, 0, 90]), hw = D.footW / 2 + D.endFit;
  const cut3 = many([ex(guide(K, D.barOut + 0.35), z - 1, D.slotTop), gable(hw, z + 9.8, 0.01, D.barOut, 60), gable(D.toothW / 2 + D.endFit, D.topZ - D.pitch + D.discMid + 2 * D.step + D.toothH / 2 + 0.4, 3, D.gapR, D.barIn)]);
  for (const a of L.sites) s = s.subtract(cut3.rotate([0, 0, 60 * a]));
  return s.subtract(tick(K, E, e0 - 2, e0 + 8));
}
module.exports = { base, roof, floorAt };
