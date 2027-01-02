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
  pocketR: 16.4, holeR: 8.35, holeQ: 0.3,               // the hole is a slot 2*holeQ longer along the turn. Together with the accepted marbles it keeps every drop within 10 deg of a click
  basketT: 2.4, mouth: 6.8,                             // cheeks that push the gem, and half the width of their open front
  cheekEnd: 5.6,                                        // cheeks stop this far above the floor below: too far from the hole's edge to pinch a sinking gem
  finT: 1.6, finR: 21, finEnd: 1, fins: [90, 135, 180, 225, 270], // fins under each disc leave no room for the gem to climb back up when the lantern is upside down
  bore: 6.8, hubT: 1.5,
  // core: hexagon lying flat on the bed; its flats face the bars
  hexAF: 11, hexCut: 6.35, hexFit: 0.25,
  // wheel click: two flat leaves pressing on opposite flats of the hexagon. Printed leafPre too far in and leafTilt degrees too steep:
  // the axle spreads them, and they then lie flat against it. Four extrusion lines thick. See ../springs/springs.md
  leafT: 1.7, leafB: 17, leafRoot: -22, leafTip: 3.6, leafPre: 0.6, leafTilt: 3, leafOut: 8.7, leafEndGap: 0.6, blockW: 4.3, blockR: 25.4,
  // bars
  toothW: 11.4, toothH: 5.25, toothTip: 26.6, barIn: 32.4, barOut: 37.8, spineW: 7,
  footW: 10.6, footH: 2.4, endFit: 0.3, stopFit: 0.3,
  footLow: -23.6, headUp: 3, padW: 17.4, padH: 13,       // the head stands headUp above the roof at the lowest stop; the thumb pad meets the roof at the highest
  // bar click: two leaves on the bar's lower end, three lines thick, whose round noses rest in notches in the side walls of the niche.
  // nick* are the notches: half width at the wall, flank angle from the sliding direction. Heights are the bar's own, at its lowest stop
  clipT: 1.3, clipTop: 2.3, clipRoot: 4.55, clipIn: 0.9, noseZ: -18.5, noseR: 1.5, clipPre: 0.4, clipGap: 0.45, nickW: 2.8, nickA: 28,
  // ring: a hoop that shuts the bars in, with a flat pad in front of each, and three tongues that latch it to the base
  ringIn: 39, ringOut: 43.15, ringH: 9, ringFit: 0.3, latchT: 1.4, latchGap: 1.3, latchL: 20, padX: 38.1, padHalf: 4.5,
  latchBite: 0.9, hookFlat: 1.3, latchAt: 60,
  // base, gem channel, door and cup
  baseR: 43.15, footR: 45.8, baseH: 31.4, exitR: 16.75, exitHole: 8.6, doorHalf: 8.5, doorFlat: 3.9, lintelR: 36.9, gemRestR: 44, floorIn: -24.2, floorOut: -29.3, lip: 4.8,
  // door: an upright frame with the cup, dropped into a T slot in the base and shut in by the click ring
  doorIn: 36.9, doorNeck: 39.4, doorFace: 43.45, doorOut: 45.7, flangeW: 11.3, neckW: 9.9, faceW: 12.6, doorFit: 0.25, doorTop: -2.5, cupR: 9.9,
  // roof: a slim cap, printed top down. It rests on a small ring over the top hub; bars run right through it.
  roofGap: 0.4, roofH: 17.6, roofR: 42.5, roofFlat: 32.5, roofLow: 39.6, seatR: 9.6, tunnelR: 8.6,
  // core: goes in last, from above. Its handle presses the cap down, its two arms catch under the base: one catch holds everything
  handleEye: 6, handleBar: 4.3, handleUp: 3.5, seatPlay: 0.5,
  socket: 8, throat: 16.2, armT: 1.6, armGap: 3.8, barb: 1.3, snapCut: 8.67, snapR: 6.3, frontBevel: 1, snapFit: 0.3, // |x| + |y| < snapCut: 45 deg corners, so the arms print lying down
};
// derived
D.armX = D.armGap / 2 + D.armT;                          // outer face of a snap arm
D.topZ = 4 * D.pitch;                                    // top face of the top wheel
D.roofZ = D.topZ + D.roofGap;                            // underside of the roof
D.roofTop = D.roofZ + D.roofH; D.headTop = D.roofTop + D.headUp; D.padTop = D.roofZ - D.stopFit - 2 * D.step; // bar heights at the lowest stop
D.discMid = D.pitch - D.discT / 2;                       // rim height inside a storey
D.slotLow = D.footLow - D.stopFit;
D.niche = D.footW / 2 + D.endFit;                        // half width of a bar niche
D.noseRest = D.niche + D.nickW * Math.tan(D.nickA * Math.PI / 180) - D.noseR / Math.cos(D.nickA * Math.PI / 180); // centre of a nose resting in its notch
D.carry = D.holeR - D.gemR + D.holeQ;         // how far the gem can roll in its basket, each way
D.lipX = D.pocketR - (D.holeR - D.gemR) + Math.sqrt(D.gemR ** 2 - (D.mouth - D.carry) ** 2); // front lips just let it do that
D.bulge = D.lipX - Math.sqrt(D.gemR ** 2 - D.mouth ** 2) + D.gemR;                           // furthest out the gem can lean
module.exports = D;
if (require.main === module) console.log(D);
