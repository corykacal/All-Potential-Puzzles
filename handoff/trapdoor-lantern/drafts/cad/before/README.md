# Gemfall lantern: printable parts

A marble drops through four turning floors while three sliding bars block the floors and are blocked by them. 12 printed parts and one glass marble sold as 16 mm (15.6 to 16.3 mm). No glue, no screws. Foot 92 mm, height 164 mm (164.4 to the tip of a raised bar). **Nothing has been printed yet.**

![start](renders/hero.png) ![solved](renders/win.png)

| Part | Colour in the pictures | Job |
|---|---|---|
| base | slate | holds everything; marble channel inside |
| door | teal | frame and cup of the exit; drops into the base, shut in by the click ring |
| core | teal | hexagon axle with the carrying ring; its two arms catch under the base |
| ring | teal | snaps onto the base; its tongues click the bars |
| roof | slate | slim cap with a plain marble hole; the bars run through it |
| wheel0 to wheel3 | yellow | floors, 0 on top |
| bar0 to bar2 | blue | sliders with teeth and a ribbed thumb pad; the heads above the roof show their height |

**Assemble:** door into the base, wheels 3, 2, 1, 0 with their rim ticks in line, bars in from the side, click ring, roof, then the core from above until it clicks. Drop the marble in the roof hole. To open, squeeze the two arms together from below with small pliers and lift the carrying ring.

**Print:** 0.2 mm layers, no supports, in the poses that `build.js` writes. About 340 cm3 of outer volume before infill.

## Run
```
L=../logic/layouts/seed5_medium.json; O=out/seed5_medium; S=../../../shared
node build.js $L $O                       # stl/ assembled, print/ bed pose, and three motion files
for p in rest moves build; do python3 $S/check.py $O/stl --motion $O/stl/$p.json --quiet; done
python3 $S/printability.py $O/print
node audit.js $L                          # every wheel/bar crossing against the rule table
python3 gem_check.py $O/stl $L            # marble, measured on the STLs
node mech.js                              # springs at three print sizes
node scene.js $L $O; node $S/render.mjs $O/stl/scene.json --out renders
```
`dims.js` holds every dimension. `require("./build.js").kit(layout)` returns all solids: `P` parts, `F` the same with springs pressed in, `B` bed poses, `gem`. `out/` can be deleted and rebuilt.

## Checked by computer
One board per level (`seed3_easy`, `seed5_medium`, `seed2_hard`, `seed1_expert`). `./check_all.sh LAYOUT` repeats it.
- Every station of the solution is free of overlap and every click holds. Every solution click and every fall is clear, every blocked move met on the way jams, both bar stops hold, and the parts go together in the order above. Free moving pairs keep at least 0.25 mm.
- All 216 wheel/bar crossings of each board, and every step between them, agree with the rule table.
- All 12 parts pass the print check without supports. Longest bridge 10.5 mm, thinnest wall 1.2 to 1.6 mm.

## Marble
Measured on the STLs for 15.6, 16 and 16.3 mm marbles.
- It has dropped to the next floor 9.5, 8 and 7 degrees before the click. Three drops add up to less than 30 degrees, the limit for saving no hand move between stations (`trapdoor/theory/edge_retract.md`, Theorem 5). The exit opens 9 to 12 degrees early, under its own limit of 15.
- **A pinch remains, now narrower.** Just before it drops, for up to 2 degrees, the marble spans the edge of the hole and the cheek behind it. Turning back in that moment can jam at friction 0.3. Turning on always frees it. A ball passing between two edges must cross this position, so no hole, lip or cheek shape removes it; only lower friction does. The 16.3 mm marble shows no such zone between floors at half-degree steps.
- Upside down it can climb a floor only within 5 degrees of an alignment. Before its first drop it can fall back out of the roof hole. That is a restart, not a win.

## Springs (calculated)
| PLA | as drawn | faces 0.15 mm fatter | faces 0.2 mm thinner |
|---|---|---|---|
| Wheel click at the rim | 1.3 N, 0.7% strain | 3.5 N, 1.2% | 0.2 N, 0.3% |
| Push a bar to its next click | 4.6 N, 0.5% | 11.6 N, 0.8% | 0.7 N, 0.2% |
| Bar held (it weighs 0.12 N) | 1.6 N | 4.2 N | 0.26 N |
| Core catch, per side | 1.0 mm, 0.9% once | 1.3 mm, 1.4% once | 0.6 mm, 0.4% once |

Everything still clicks and holds at both ends, but not equally well. Thin prints feel faint, fat ones make the bars stiff. In fat prints the hexagon is a light press fit (-0.05 mm) and wheels rest against their springs. Print the ring, one bar and the base first. PETG gives about 70% of the forces.

## Weak points
- The hexagon has 0.25 mm of play a side so that it goes in, which lets the axle and all wheels together twist about 4 degrees. Wheels keep their alignment to each other.
- The roof rests on the top wheel's hub. Pressing down on it while turning adds drag.
- Above about 40 degrees the top floor hides most of a marble standing under it.
- The slits of the wheel springs show as dark lines on the floors.
