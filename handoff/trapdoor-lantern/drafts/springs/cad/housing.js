/* Base, door and roof of the Gemfall lantern. The gem goes in through the hole in the roof and comes out of the door in the base. */
"use strict";
const { D, bearing, coreAt } = require("./solids.js");
const hexHole = K => K.hexagon(D.hexAF + 2 * D.hexFit).intersect(K.circle(D.hexCut + D.hexFit));
const tick = (K, r, z0, z1) => K.ex(K.poly([[r + 0.1, -1.6], [r - 1.6, 0], [r + 0.1, 1.6]]), z0, z1).rotate([0, 0, 60]); // lines up with the wheel ticks
// bar guide: a slot the bar's head and foot slide in
const guide = (K, out) => K.rect(D.barIn - 0.3, out, -D.footW / 2 - D.endFit, D.footW / 2 + D.endFit);

const slope = (D.floorOut - D.floorIn) / (D.gemRestR - D.exitR), floorAt = x => D.floorIn + slope * (x - D.exitR);

// the way out, lying on +x. Level ceilings on 45 deg shoulders (one short bridge each): high inside, low under the click ring
function way(K, drop = 0) {
  const { rect, poly, ex } = K, bot = -D.baseH - 1, w = D.doorHalf, v = D.doorFlat, tunnel = (x0, x1) => { const c = floorAt(x0) + 8.3 + w * Math.SQRT2, p = [[w, bot], [w, c - v - 1.15 * (w - v)], [v, c - v], [v, c - v + 0.3]]; return ex(poly([...p, ...[...p].reverse().map(([x, y]) => [-x, y])]), x0, x1).rotate([90, 0, 90]); };
  const under = ex(rect(-5, 80, -30, 30), -80, 0).rotate([0, -Math.atan(slope) * 180 / Math.PI, 0]).translate([0, 0, floorAt(0) - drop]);
  return { under, open: tunnel(D.exitR, D.lintelR).add(tunnel(D.lintelR - 0.01, 60)).subtract(under) };
}
// door seen from above: flange in the base, neck, and the face outside it
const doorPlan = (K, g, face = 60) => K.rect(D.doorIn - g, D.doorNeck + g, -D.flangeW - g, D.flangeW + g).add(K.rect(D.doorIn - g, D.doorFace + g, -D.neckW - g, D.neckW + g)).add(K.rect(D.doorFace - g, face, -D.faceW - g, D.faceW + g));

function door(K, L) {
  const { M, rect, circle, poly, ex, cyl, lathe, many, soft } = K, bot = -D.baseH, G = D.gemRestR, C = D.cupR, sill = D.floorOut + D.lip, st = -D.ringH - 0.6, t = D.doorTop, f = D.faceW;
  const inner = ex(doorPlan(K, 0, D.doorFace + 0.5), bot, st), tongue = ex(rect(D.doorIn, D.ringIn, -7, 7).intersect(circle(D.ringIn - 0.2)), st - 0.01, -0.9); // the tongue fills the slot behind the ring
  const arch = soft(poly([[-f, bot], [f, bot], [f, t - f + 5], [5, t], [-5, t], [-f, t - f + 5]]), 1, 0), face = ex(arch, D.doorFace, D.doorOut).rotate([90, 0, 90]);
  const cup = cyl(C, bot, sill - 0.6).add(cyl(C, sill - 0.6, sill, C - 0.6)).translate([G, 0, 0]).intersect(lathe([[30, bot - 0.01], [G + C - 0.8, bot - 0.01], [G + C, bot + 0.8], [G + C, 20], [30, 20]])).intersect(ex(rect(D.doorFace, 60, -30, 30), -60, 0));
  return many([inner, tongue, face, cup]).subtract(way(K, 0.2).open.intersect(ex(rect(0, G, -30, 30), -60, 5).add(ex(rect(0, 60, -30, 30), sill, 5)))).subtract(M.sphere(9.2, 96).translate([G, 0, D.floorOut + 9]).intersect(ex(rect(0, 60, -D.doorHalf, D.doorHalf), -60, D.floorOut + 9))).rotate([0, 0, bearing(L.exit)]);
}

function base(K, L) {
  const { rect, poly, slot, ex, thin, cyl, lathe, many, blend } = K, bot = -D.baseH, R = D.baseR, F = D.footR, r1 = D.ringIn - D.ringFit, st = -D.ringH - 0.3;
  const body = lathe([[0, bot], [F - 0.8, bot], [F, bot + 0.8], [F, bot + 3.2], [F - 0.4, bot + 3.9], [F - 1.2, bot + 4.3], [R + 0.7, bot + 5.2], [R + 0.15, bot + 6.2], [R, bot + 7.4], [R, st - 0.5], [R - 0.5, st], [r1, st], [r1, -0.7], [r1 - 0.7, 0], [0, 0]]);
  // gem channel: straight drop, sloping floor, and the slot the door drops into
  const q = D.holeQ + 0.5, { under, open } = way(K);
  const drop = many([ex(slot(D.exitHole, D.exitR, q), -40, 1), blend(thin(slot(D.exitHole, D.exitR, q), -1.2), ex(slot(D.exitHole, D.exitR, q + 0.7).intersect(rect(D.exitR - 6, D.exitR + 5, -40, 40)), -40, -2))]).subtract(under);
  let s = body.subtract(many([open, drop, ex(doorPlan(K, D.doorFit), bot - 1, 1)]).rotate([0, 0, bearing(L.exit)]));
  // bar niches, open to the outside: that is how the bars go in, and where their feet show
  // and in their side walls three notches for the noses of the click leaves
  const n0 = D.niche, tn = Math.tan(D.nickA * Math.PI / 180), nick = z => ex(poly([[n0 - 0.5, D.nickW + 0.5 / tn], [n0 + D.nickW * tn, 0], [n0 - 0.5, -D.nickW - 0.5 / tn]].map(([x, y]) => [y, x])).add(poly([[n0 - 0.5, D.nickW + 0.5 / tn], [n0 + D.nickW * tn, 0], [n0 - 0.5, -D.nickW - 0.5 / tn]].map(([x, y]) => [y, -x]))), D.barIn - 0.3, 60).rotate([0, 90, 0]).translate([0, 0, z]);
  for (const a of L.sites) s = s.subtract(many([ex(guide(K, 60), D.slotLow, 5), ...[0, 1, 2].map(k => nick(D.noseZ + k * D.step))]).rotate([0, 0, 60 * a]));
  // core socket, throat for the snap arms, and the pocket below it where they spring open
  const tx = D.armX + D.snapFit, ty = D.hexAF / 2 + D.snapFit, zc = -D.socket - D.throat, hex = hexHole(K);
  s = s.subtract(many([ex(hex, -D.socket, 1), blend(thin(hex.offset(0.5, "Miter"), 0), thin(hex, -0.5)), ex(rect(-tx, tx, -ty, ty), zc - 1, 1 - D.socket), cyl(D.snapR + 0.3, -60, zc)]).rotate([0, 0, coreAt(L)]));
  // pockets for the ring hooks, each with a notch for the tip of a small screwdriver
  for (let k = 0; k < 3; k++) { const x = r1 - D.latchBite - 0.35; const n = D.hookFlat; s = s.subtract(ex(poly([[-3.1, -8.2], [3.1, -8.2], [3.1, n - 6.1], [n, -3], [n, 1], [-n, 1], [-n, -3], [-3.1, n - 6.1]]), x, 60).rotate([90, 0, 90]).rotate([0, 0, 120 * k + D.latchAt])); }
  for (let j = 0; j < 3; j++) for (let k = 0; k <= j; k++) s = s.subtract(cyl(0.9, -0.7, 1).translate([29.6, 2.6 * (k - j / 2), 0]).rotate([0, 0, 60 * L.sites[j]])); // slot for bar 1, 2, 3
  return s.subtract(tick(K, r1, -0.8, 1));
}

// Slim cap. Printed with its flat top on the bed, so everything that faces down in use needs no support.
function roof(K, L) {
  const { rect, circle, poly, slot, ex, thin, cyl, lathe, many, blend } = K, z = D.roofZ, T = D.roofTop, R = D.roofR, px = D.pocketR, hex = hexHole(K), w = D.toothW / 2 + D.endFit;
  const under = R - D.roofLow, body = lathe([[0, z - D.roofGap], [D.seatR, z - D.roofGap], [D.seatR, z], [D.roofLow, z], [R, z + under], [R, T - R + D.roofFlat], [D.roofFlat, T], [0, T]]);
  // marble hole: a plain hole. At the bottom the same slot as every floor, flared along the turn so that a marble waiting here cannot be pinched
  const rt = D.tunnelR, lip = slot(D.holeR, px, D.holeQ), clip = rect(px - 6, px + 4, -40, 40), e1 = D.cheekEnd - D.roofGap;
  const hole = many([ex(lip, z - 1, z + 9), blend(thin(lip, z + 8.9), thin(circle(rt, px), z + 10)), cyl(rt, z + 9.9, T + 1).translate([px, 0, 0]), cyl(rt, T - 1, T + 0.01, rt + 1.01).translate([px, 0, 0]),
    blend(thin(slot(D.holeR, px, D.holeQ + e1).intersect(clip), z - 0.002), thin(lip.intersect(clip), z + e1))]).rotate([0, 0, bearing(L.top)]);
  // bars run right through; the deeper slot inwards is for the one tooth that can rise above the top wheel
  const guide = ex(rect(D.barIn - 0.3, D.barOut + 0.35, -w, w), z - 1, T + 1).add(blend(thin(rect(D.barIn - 0.3, D.barOut + 0.35, -w - 0.5, w + 0.5), z - 0.002), thin(rect(D.barIn - 0.3, D.barOut + 0.35, -w, w), z + 0.5))).add(ex(rect(D.gapR, D.barIn, -w, w), z - 1, D.topZ - D.pitch + D.discMid + 2 * D.step + D.toothH / 2 + 0.3));
  // where the slope of the cap meets a bar slot, a V below the bar lets the wall grow in from both sides when printed
  const v0 = T - (D.barOut + 0.35 - D.roofFlat) - 0.9, vee = ex(poly([[-w, T + 1], [-w, v0], [0, v0 - w], [w, v0], [w, T + 1]]), D.barOut, 60).rotate([90, 0, 90]);
  return body.subtract(many([hole, many([ex(hex, z - 1, T + 1), blend(thin(hex.offset(0.5, "Miter"), T), thin(hex, T - 0.8))]).rotate([0, 0, coreAt(L)]), ...L.sites.map(a => guide.add(vee).rotate([0, 0, 60 * a]))])).subtract(tick(K, R, z, T));
}
module.exports = { base, door, roof, floorAt };
