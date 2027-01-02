/* Solids for Lantern C and a collision audit on them. node geometry.js layout.json [outdir]
   z=0 is the top of the bottom end plate; wheel 0 is the top wheel. Millimetres.

   PARTS (13 printed + 16 mm marble + two M4x16 self-tapping screws). Overall 93 dia x 140 tall, standing on either end.
   4 wheels  72 dia rim 4.5 high on the bed, gaps in the rim are the rules; 62 dia body 17.6 high; 11 mm radius boss 0.3 proud
             so neighbours touch only near the hub; 16.7 bore; 17 dia through pocket at radius 20, always half a station off the
             bars; an 11 mm wide open-topped window shows the 16 mm marble and cannot pass it. Prints rim down, no supports.
   3 bars    12 wide x 5.6 thick, teeth 10 x 4.5 x 5.1 pointing inward, 18 mm ears at both ends. Print on the flat outer face.
   2 plates  86 dia x 8, three slots, three 26 mm legs, one gem hole; the same shape top and bottom except for the hole's bearing.
             Print legs up. The hex pocket needs a 14 mm bridge.
   1 core    16 dia shaft, 12 mm hex ends, 3.4 pilots. Print upright.  2 hoops 93 dia x 8.  1 plug closes whichever gem hole is on top.
   MOTION    wheel 60 deg per click; bar 6 mm per click, 12 mm stroke. Contact half-width is 3/4 click on both axes, inside the
             (1/2, 1) window of crossbar_retract.md; free stations keep 15 deg and 1.5 mm of room.
   RETENTION wheels: between plates on the core. Bars: ears stop them on the plates at both ends of the stroke, slot shoulders stop
             them going in, hoops stop them coming out. Bars would fall under gravity, so each has three 0.6 mm click grooves per end;
             the matching sprung bump on the hoop is NOT modelled and needs a test print.
   ASSEMBLY  1 screw the exit plate to the core (hex indexes it). 2 drop on wheels 3,2,1,0 with start grooves in line. 3 screw on the
             top plate. 4 push the bars in radially, heads down on the top plate. 5 slide a hoop over each end and glue it to the plate rim.
             6 marble in the top hole, plug on.                                                                                    */
"use strict";
const fs = require("fs"), path = require("path");
const D = { step: 6, pitch: 18, wheel: 17.6, boss: 17.9, bodyR: 31, rimR: 36, rimH: 4.5, toothH: 4.5, toothW: 10, toothTip: 31.5, solidHalf: 36.5, pocketR: 20, pocketD: 17, marble: 16, coreR: 8, bore: 8.35, window: 11, barIn: 36.6, barOut: 42.2, barW: 12, plateR: 43, plateH: 8, slotW: 12.7, slotIn: 36.3, toothSlotW: 10.8, toothSlotIn: 31.1, earW: 18, earH: 4, hoopIn: 43.3, hoopOut: 46.5, leg: 26, hexAF: 12 };
async function kit(L) {
  const Module = (await import("manifold-3d")).default, W = await Module(); W.setup(); const { Manifold: M, CrossSection: X } = W;
  const cyl = (r, h, z = 0) => M.cylinder(h, r, r, 96).translate([0, 0, z]), box = (x0, x1, w, z0, z1) => M.cube([x1 - x0, w, z1 - z0]).translate([x0, -w / 2, z0]);
  const wedge = (a0, a1, r, h) => { const p = [[0, 0]]; for (let k = 0; k <= 16; k++) { const a = (a0 + (a1 - a0) * k / 16) * Math.PI / 180; p.push([r * Math.cos(a), r * Math.sin(a)]); } return M.extrude(new X([p], "NonZero"), h); };
  const wheel = i => { let s = cyl(D.bodyR, D.wheel).add(cyl(11, D.boss)), ring = cyl(D.rimR, D.rimH), arcs = null;
    for (let k = 0; k < 6; k++) if ((L.solid[i] >> k) & 1) { const q = wedge(60 * k - D.solidHalf, 60 * k + D.solidHalf, 60, D.rimH); arcs = arcs ? arcs.add(q) : q; if ((L.solid[i] >> ((k + 1) % 6)) & 1) arcs = arcs.add(wedge(60 * k, 60 * k + 60, 60, D.rimH)); }
    if (arcs) s = s.add(ring.intersect(arcs)); const a = 60 * (L.pocket[i] + .5);
    s = s.subtract(cyl(D.bore, 30, -5)).subtract(cyl(D.pocketD / 2, 30, -5).translate([D.pocketR, 0, 0]).rotate([0, 0, a])).subtract(box(D.pocketR, 40, D.window, D.rimH, 30).rotate([0, 0, a]));
    return s.subtract(box(D.bodyR - 1.5, 40, 3, D.rimH, 30).rotate([0, 0, 60])); }; // start line groove
  const bar = j => { const zb = -D.plateH, zt = L.K0 * D.pitch + .2 + D.plateH; // b = 0 pose: head rests on the top plate
    let s = box(D.barIn, D.barOut, D.barW, zb - 12 - D.earH, zt + D.earH).add(box(D.barIn, D.barOut, D.earW, zt, zt + D.earH)).add(box(D.barIn, D.barOut, D.earW, zb - 12 - D.earH, zb - 12));
    for (let i = 0; i < 4; i++) for (let b = 0; b < 3; b++) if ((L.teeth[i][j] >> b) & 1) { const c = (3 - i) * D.pitch + D.rimH / 2 - b * D.step; s = s.add(box(D.toothTip, D.barIn + 1, D.toothW, c - D.toothH / 2, c + D.toothH / 2)); }
    for (let b = 0; b < 3; b++) for (const z of [zt - D.plateH / 2, zb + D.plateH / 2]) s = s.subtract(M.cylinder(20, .6, .6, 24, true).rotate([90, 0, 0]).translate([D.barOut, 0, z - b * D.step])); // click grooves for the hoop
    return s.rotate([0, 0, 60 * L.sites[j]]); };
  // one end plate, modelled as the bottom; the top is the same shape turned over with its own gem hole
  const plate = g => { let s = cyl(D.plateR, D.plateH, -D.plateH); for (const q of L.sites) s = s.subtract(box(D.slotIn, 60, D.slotW, -20, 5).rotate([0, 0, 60 * q])).subtract(box(D.toothSlotIn, 60, D.toothSlotW, -20, 5).rotate([0, 0, 60 * q]));
    for (const q of [1, 3, 5]) s = s.add(wedge(60 * q - 9, 60 * q + 9, 42, D.leg).subtract(cyl(33, D.leg + 2, -1)).translate([0, 0, -D.plateH - D.leg]));
    const hex = M.cylinder(D.plateH + 2, (D.hexAF + .3) / Math.sqrt(3), undefined, 6).translate([0, 0, -6]); // blind floor 2 mm carries the screw head
    return s.subtract(hex).subtract(cyl(2.2, 20, -15)).subtract(cyl(D.pocketD / 2 + .2, 30, -20).translate([D.pocketR, 0, 0]).rotate([0, 0, 60 * (g + .5)])); };
  const H = 4 * D.pitch + .2, over = (s, h) => s.rotate([180, 0, 0]).translate([0, 0, h]);
  const core = cyl(D.coreR, H).add(M.cylinder(H + 11.6, D.hexAF / Math.sqrt(3), undefined, 6).translate([0, 0, -5.8])).subtract(cyl(1.7, 20, -6)).subtract(cyl(1.7, 20, H - 12));
  const hoop = z => cyl(D.hoopOut, D.plateH, z).subtract(cyl(D.hoopIn, D.plateH + 2, z - 1));
  L.K0 = 4; const gTop = ((-L.top - 1) % 6 + 6) % 6; // mirrored bearing when the plate is turned over about x
  let top = over(plate(gTop), H);
  const parts = { bottom_plate: plate(L.exit), top_plate: top, core, hoop_bottom: hoop(-D.plateH), hoop_top: hoop(H),
    plug: cyl(8.5, 7.5, H + .5).add(cyl(10.5, 3, H + D.plateH)).add(box(-1.5, 1.5, 16, H + D.plateH, H + D.plateH + 12)).translate([D.pocketR, 0, 0]).rotate([0, 0, 60 * (L.top + .5)]) };
  for (let i = 0; i < 4; i++) parts["wheel" + i] = wheel(i).translate([0, 0, (3 - i) * D.pitch]); for (let j = 0; j < 3; j++) parts["bar" + j] = bar(j);
  return { W, M, parts, D, H };
}
const pose = (K, name, w, b) => { const p = K.parts[name]; return name.startsWith("wheel") ? p.rotate([0, 0, 60 * w[+name[5]]]) : name.startsWith("bar") ? p.translate([0, 0, D.step * b[+name[3]]]) : p; };
async function main() {
  const L = JSON.parse(fs.readFileSync(process.argv[2])), K = await kit(L), out = { layout: path.basename(process.argv[2]) }, vol = (a, b) => a.intersect(b).volume();
  // 1 every wheel x bar cell: solids overlap iff the rule forbids it, and the swept half steps agree
  let cells = 0, wrong = 0, edges = 0, edgeWrong = 0; const bad = (i, j, w, b) => (L.solid[i] >> (((L.sites[j] - w) % 6 + 6) % 6)) & (L.teeth[i][j] >> b) & 1;
  const hit = (i, j, w, b) => { const ws = [0, 0, 0, 0], bs = [0, 0, 0]; ws[i] = w; bs[j] = b; return vol(pose(K, "wheel" + i, ws, bs), pose(K, "bar" + j, ws, bs)) > 1e-3; };
  for (let i = 0; i < 4; i++) for (let j = 0; j < 3; j++) for (let w = 0; w < 6; w++) for (let b = 0; b < 3; b++) { cells++; if (hit(i, j, w, b) !== !!bad(i, j, w, b)) wrong++;
    const w2 = (w + 1) % 6; edges++; const jam = !!(bad(i, j, w, b) | bad(i, j, w2, b)); if ([.25, .5, .75].some(t => hit(i, j, w + t, b)) !== jam) edgeWrong++;
    if (b < 2) { edges++; const jm = !!(bad(i, j, w, b) | bad(i, j, w, b + 1)); if ([.25, .5, .75].some(t => hit(i, j, w, b + t)) !== jm) edgeWrong++; } }
  Object.assign(out, { cells, wrong, edges, edgeWrong });
  // 2 static fit at the start, all bar heights: nothing overlaps except allowed pairs tested above
  const names = Object.keys(K.parts); out.fit = []; for (const b of [0, 1, 2]) for (let a = 0; a < names.length; a++) for (let c = a + 1; c < names.length; c++) { const A = names[a], B = names[c]; if (A.startsWith("bar") !== B.startsWith("bar") && (A + B).includes("wheel") && b) continue; const v = vol(pose(K, A, L.start.w, [b, b, b]), pose(K, B, L.start.w, [b, b, b])); if (v > 1e-3) out.fit.push([A, B, b, +v.toFixed(2)]); }
  // 3 bar stops: one more step than allowed must hit a plate
  out.stopLow = vol(K.parts.bar0.translate([0, 0, -1]), K.parts.top_plate) > 1e-3; out.stopHigh = vol(K.parts.bar0.translate([0, 0, 13]), K.parts.bottom_plate) > 1e-3;
  // 4 assembly: bars enter radially at the start pose, hoops then slide on from the ends
  out.radialInsert = [0, 1, 2].every(j => { const a = L.sites[j] * Math.PI / 3; for (let d = 0; d <= 16; d += 1) { const q = K.parts["bar" + j].translate([d * Math.cos(a), d * Math.sin(a), 0]); for (const n of names) if (!n.startsWith("bar") && !n.startsWith("hoop") && vol(q, K.parts[n]) > 1e-3) return false; } return true; });
  out.hoopSlides = [["hoop_top", 1], ["hoop_bottom", -1]].every(([h, s]) => { for (let d = 0; d <= 44; d += 2) for (const n of names) if (!n.startsWith("hoop") && vol(K.parts[h].translate([0, 0, s * d]), K.parts[n]) > 1e-3) return false; return true; });
  out.barCaptive = [0, 1, 2].every(j => { const a = L.sites[j] * Math.PI / 3; return vol(K.parts["bar" + j].translate([2 * Math.cos(a), 2 * Math.sin(a), 0]), K.parts.hoop_top) > 1e-3; });
  // 5 the gem: clear in its pocket at every drop, through the exit, and held by the window
  const ball = (ang, z) => K.M.sphere(D.marble / 2, 64).translate([D.pocketR, 0, z + D.marble / 2]).rotate([0, 0, ang]); out.gem = true; out.pathClear = true; let fl = 0;
  L.clickPath.forEach((s, k) => { const w = s.slice(0, 4), b = s.slice(4, 7), P = names.map(n => pose(K, n, w, b)); if (k % 4 === 0) for (let i = 0; i < 4; i++) for (let j = 0; j < 3; j++) if (vol(P[names.indexOf("wheel" + i)], P[names.indexOf("bar" + j)]) > 1e-3) out.pathClear = false;
    while (fl < s[7]) { const ang = 60 * (L.pocket[fl] + w[fl] + .5), z0 = (3 - fl) * D.pitch; for (let d = 0; d <= 1; d += .125) { const g = ball(ang, z0 + .01 - d * (fl === 3 ? 44 : 18)); if (P.some(p => vol(p, g) > 1e-3)) out.gem = false; } fl++; } });
  out.windowHolds = vol(ball(60 * (L.pocket[0] + .5), 54.01).translate([4 * Math.cos(Math.PI / 3 * (L.pocket[0] + .5)), 4 * Math.sin(Math.PI / 3 * (L.pocket[0] + .5)), 0]), K.parts.wheel0) > 1;
  out.shells = names.map(n => [n, K.parts[n].decompose().length, Math.round(K.parts[n].volume() / 100) / 10 + " cm3"]);
  console.log(JSON.stringify(out));
  if (process.argv[3]) { fs.mkdirSync(process.argv[3], { recursive: true }); for (const n of names) { const m = K.parts[n].getMesh(), t = m.numTri, B = Buffer.alloc(84 + 50 * t); B.writeUInt32LE(t, 80); for (let q = 0; q < t; q++) for (let c = 0; c < 3; c++) for (let x = 0; x < 3; x++) B.writeFloatLE(m.vertProperties[m.triVerts[3 * q + c] * m.numProp + x], 84 + 50 * q + 12 + 12 * c + 4 * x); fs.writeFileSync(path.join(process.argv[3], n + ".stl"), B); } }
}
module.exports = { kit, D }; if (require.main === module) main();
