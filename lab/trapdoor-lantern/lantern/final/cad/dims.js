/* Every dimension of the Gemfall lantern, in millimetres and degrees. One table, no numbers hidden in the solids.
   Frame: z = 0 is the floor the bottom wheel stands on. Bar j stands at bearing 60*sites[j]; gem pockets, the roof hole and the
   door always sit half a station (30 deg) away from the bars, so a bar never stands in front of a resting gem. */
"use strict";
const D = {
  // gem: a 16 mm glass marble
  gemR: 8, gemAccept: [15.6, 16.3],
  // stations: 60 deg per wheel click, `step` per bar click, `pitch` = 3 steps per storey
  step: 8, pitch: 24,
  // wheel = a floor disc with a hole, a hub, and a basket hanging under the hole
  discT: 5.25, rimR: 31.8, gapR: 26.1, contact: 45,     // a tooth meets a rim block exactly `contact` deg = 3/4 station off centre
  pocketR: 16.4, holeR: 8.35, holeQ: 0.5,               // the hole is a slot 2*holeQ longer along the turn: the marble falls about 9 deg before the click
  basketT: 2.4, mouth: 6.8,                             // cheeks that push the gem, and half the width of their open front
  cheekEnd: 5.6,                                        // cheeks stop this far above the floor below: too far from the hole's edge to pinch a sinking gem
  finT: 1.6, finR: 21, finEnd: 1, fins: [90, 135, 180, 225, 270], // fins under each disc leave no room for the gem to climb back up when the lantern is upside down
  bore: 6.55, hubT: 1.5,
  // core: hexagon lying flat on the bed; its flats face the bars
  hexAF: 11, hexCut: 6.25, hexFit: 0.15,
  // wheel click: two flat leaves riding on opposite flats of the hexagon
  leafT: 1.5, leafB: 15, leafRoot: -15.2, leafTip: 3.6, leafGap: 0.05, leafSlit: 1.35, blockW: 4.6,
  // bars
  toothW: 11.4, toothH: 5.25, toothTip: 26.6, barIn: 32.4, barOut: 37.8, spineW: 7,
  footW: 13, footH: 7.6, headH: 9, endFit: 0.3, stopFit: 0.3,
  footLow: -23.6, headRise: 18.2,                        // both at the lowest stop
  // click ring: a double-walled hoop; three inner tongues click the bars, three latch it to the base
  ringIn: 38.55, ringOut: 42.7, ringH: 9, ringFit: 0.3, tongueT: 1.5, latchT: 1.4, tongueGap: 1.3, tongueL: 18, latchL: 20,
  bump: 0.65, latchBite: 0.9, hookFlat: 1.3, latchAt: 65,
  // base, gem channel, door and cup
  baseR: 42.7, footR: 45.4, baseH: 31.4, exitR: 16.75, exitHole: 8.6, doorHalf: 8.5, doorFlat: 3.9, lintelR: 36.4, gemRestR: 44, floorIn: -24.2, floorOut: -29.3, lip: 4.8,
  // roof: flat where it holds the gem down, then a 44 deg cone so it never hides the top storey
  roofGap: 0.4, bossR: 29.5, roofR: 41.5, eaveR: 43.5, roofH: 42.6, ringEye: 8, ringBar: 4.5, ringDepth: 6.5,
  // gem hole in the roof with two spring fingers that let the gem in and not out
  tunnelR: 8.6, collarR: 12.7, fingerT: 1.5, fingerW: 6, fingerGap: 1.0, fingerRoot: -23, fingerBump: -4.7, fingerTop: -1.2, gateR: 7.7, // heights from the top of the roof
  // core ends: shoulder, throat, and two arms that snap open behind it
  socket: 8, roofSocket: 16, throat: 16.2, armT: 1.6, armGap: 3.6, barb: 1.15, snapCut: 8.67, snapR: 6.3, frontBevel: 0.6, snapFit: 0.2, // |x| + |y| < snapCut: 45 deg corners, so the arms print lying down and pass the hexagon
};
// derived
D.armX = D.armGap / 2 + D.armT;                          // outer face of a snap arm
D.topZ = 4 * D.pitch;                                    // top face of the top wheel
D.roofZ = D.topZ + D.roofGap;                            // underside of the roof
D.roofTop = D.roofZ + D.roofH; D.headTop = D.roofZ + D.headRise; for (const k of ["fingerRoot", "fingerBump", "fingerTop"]) D[k] += D.roofTop;
D.discMid = D.pitch - D.discT / 2;                       // rim height inside a storey
D.slotLow = D.footLow - D.stopFit; D.slotTop = D.headTop + 2 * D.step + D.stopFit;
D.bumpZ = -D.ringH / 2;                                  // height of the click bumps
D.carry = D.holeR - D.gemR + D.holeQ;         // how far the gem can roll in its basket, each way
D.lipX = D.pocketR - (D.holeR - D.gemR) + Math.sqrt(D.gemR ** 2 - (D.mouth - D.carry) ** 2); // front lips just let it do that
D.bulge = D.lipX - Math.sqrt(D.gemR ** 2 - D.mouth ** 2) + D.gemR;                           // furthest out the gem can lean
module.exports = D;
if (require.main === module) console.log(D);
