# Friction check of the puzzles in the lab

**Status.** Sums on shapes, no second reading. Nothing was printed. It was read from the shape code of each puzzle on 2 January 2027, and none of the proposed changes are in it. The puzzles in `lab/engine/` have their own friction part in their READMEs.

**Short answer.** Shape Snake, Punchcard, Loom, Gear Maze, Landslide, Bridges, the next form of Flush Cube and the bars of Lantern stick or may stick. Flush, Drawers, Crosstown and Trapdoor slide well, but their flat plates need more height to allow for warping.

The rules behind the sums are in [when friction stops a move](friction.md). The same check for finished puzzles is in [the website audit](friction_audit_site.md). The programs are packed in [lab/engine/sim](../../lab/engine/sim/README.md).

**How to read the numbers.** "Locks at" is the friction at which a move stops working however hard you push. Plan for 0.5, worst case 0.6, waxed 0.25. So a move that locks at 0.6 or more is safe, and one that locks below 0.5 will stick. **C** = computed from the shapes. **E** = estimated. "e" is how far the finger is off the middle line of the guide.

## Table

| # | Puzzle | Move | Locks at, intended place | Locks at, worst place | Verdict | Exact change | What the change could weaken |
|---|---|---|---|---|---|---|---|
| 1 | Shape Snake | Pull one joint open by one cube (18 mm) | 0.65 C, middle joint | 0.22 C, worst joint, if the cord stretches to twice its length (E) | **sticks** | `shape-snake/snake-mesh.js`: `stretch` 1.25 to 1.12 gives 1.15 and 0.45. Also use a cord that stretches 120 % (worst joint 0.67) and wax it | The pull that closes the snake drops to about half |
| 2 | Punchcard (its README already says do not print) | Push a slider (70.5 wide, only 15.9 long, moves the short way) | 0.72 C, close beside the bar (11 off) | 0.27 C at its end; 0.50 at 16 off | **sticks** | `punchcard-mesh.js`: `MARGIN` 2.25 to 6 gives 0.73 at 16 off | Tray grows 22.5 mm. Longer bar makes the known leaning fault worse |
| 3 | Punchcard | Push the bar along | 0.60 C at 20 off | 0.27 C at one end; 0.39 in the last stop, where only 15.6 mm of shoe is held | **sticks** | let each shoe reach 14 mm further back: 0.70 at 20 off (`SHOE` 24 to 38, second shoe end only) | Needs a longer channel at the last stop |
| 4 | Loom | Card pushes a bead that stands more than 0.6 mm off its row | 0.38 E | 0.27 at 0.8 mm off, 0.20 at 1.2 mm off E | **sticks** | `loom-mesh.js`: `s.pin=s.lane/2-2*c` to `-3*c`, so the play goes from 0.6 to 0.9 | Pin 5.2 to 4.6 mm thick. The walls still stop it |
| 5 | Gear Maze | Push a puck by its knob through a gear's doorway | 0.43 C, low on the knob | 0.24 C, top of the knob | **sticks** | `gears-mesh.js` `token()`: knob start 15.4 to 12.9 and end 23 to 18 (low push then 0.60); `top=z.lip-.1` to `-.3`. Or tell people to turn the gears, not push the pucks | Knob is harder to grab |
| 6 | Flush Cube, next form (`plates.js`, not built) | Push a plate by its knob | 0.71 C when flush | 0.61, 0.50, 0.39 C when 10, 20, 30 mm out | **sticks** | do not use the knob as the handle: `proud` 3 to 0.6, and a finger hollow in each end face (pushing the end: above 1.5) | The knob's colour shows less |
| 7 | Landslide | Everything that slides when the box is tipped onto its 30 degree stop | 0.58 C, tipped straight | 0.52 C at 10 degrees off line, 0.45 at 20 | **sticks** at 0.6; at 0.5 only 7 % of the weight is left to move it | `landslide-mesh.js`: `rock.angle` 30 to 40 gives 0.84, 0.72, 0.61 | Foot 38.4 to 51.0 mm high, so the box stands less steady. No stop changes |
| 8 | Landslide | Coin crosses the joint into the cup | its 45 degree edge on an upward step locks at 0.41 C | same | tight | `cup()`: keel floor `z1:Z.floor` to `Z.floor-.3`, so the step can only go down | nothing |
| 9 | Landslide | Pieces under the 2 mm lid, which spans 203 mm | gap 0.5 C, lid sag 0.25 to 0.5 E | | tight | `Z.lid` 11.9 to 12.4, `Z.lip` 14.1 to 14.6, `Z.rim` 16.4 to 16.9 | Pieces can rise 1.0 mm. Run `check.js` again for the keel, post and door stops |
| 10 | Landslide | Bar wedges between posts | 0.99 C, 3 cells | 0.75 C, 2 cells | fine | none | |
| 11 | Lantern | Slide a bar with the thumb | never locks as a slider C | needs 7.5 N at 0.5 and 10 N at 0.6, on rungs that are flush, so the thumb must press about 25 N E | **sticks in the hand** E | `lantern/final/cad/solids.js`: groove and ridge flanks 45 to 33 degrees (half width times 1.54) gives 4.3 N; add a thumb ledge 2 to 3 mm high | Click holds less, but a bar weighs only 0.11 N |
| 12 | Lantern | 4 wheels of 24 mm under a roof gap of 0.4; the 120.2 mm core is printed lying | 0.1 mm too tall on each wheel uses it all C | | tight | `dims.js`: `roofGap` .4 to 1.0 | A marble could sit under the roof. Run `gem_check.py` again |
| 13 | Lantern | Turn a wheel | 4.85 C, 1.8 N at the rim | | fine. At 0.5 the click only pulls home from 1.8 degrees (14 at 0.25) | wax the hexagon | |
| 14 | Lantern | Turn a wheel back with the marble half fallen | below 0.3 near 10 to 11.5 degrees (from its own README) | | tight, already known. Turning on frees it | none | |
| 15 | Shape Snake | A cube slides between two cubes | gap 0.2 per side C | | tight | `gap` .2 to .4 | Slack in the tray 1.6 to 2.6 mm |
| 16 | Flush | Push a bar | 3.1 lower, 3.8 upper C | 2.4, 2.9 C at the corner | fine; **height gap tight**: 0.2 above and below a plate 166 x 51 x 6 | `flush-parts.js`: `lift` .4 to .8 | Bars can rise 0.4 more. Run `test_flush_parts` and `check.js` again. Do not raise `clear` alone |
| 17 | Drawers | Pull a drawer | 4.1 to 6.1 C | same | fine; **height gap tight**, plate 176 x 42 x 5 | `drawers-parts.js`: `lift` .4 to .8 | as above |
| 18 | Drawers | Lift the gem | 1.7 C, pinched on both sides | 0.42 C, by one edge of the crown | tight | taper the upper half of the gem's base by 0.8 mm | nothing; the neck in the slot holds it |
| 19 | Flush Cube (first mesh) | Push a plate | 1.35, 1.15, 0.96 C for 3, 4, 5 stops | 1.03, 0.88, 0.73 C at the corner | fine; **click stiff**: 8 to 13 N at 0.5, 11 to 18 N at 0.6 | `flush-cube-mesh.js` `bar()`: slit end 16 to 20 gives 6 N, and strain 0.89 to 0.52 % | Click holds half as hard. Too long for 6 stops |
| 20 | Trapdoor | Slide a plate | 1.62, 1.71 (h), 1.01, 0.96 (v) C | 1.23, 1.28, 0.91, 0.87 C | fine; click 3.0 and 2.0 N at 0.5 | none | |
| 21 | Trapdoor | Pull the last plate back with the marble in the jaws | jams 0.9 to 1.6 mm from home at 0.3, up to 2.6 mm at 0.5 (from its own README) | | tight, already known. Pushing home frees it | no shape cure; use a steel marble and keep the springs | |
| 22 | Trapdoor | Flat plates in height gaps of 0.3 and 0.4 | | | tight | `trapdoor_cad.js`: `vGap` .3 to .5 | The jaws move in height. Run `marble_check.py` and `verify.js` again |
| 23 | Loom | Push a bead on its rod | 1.18 C at its top edge | 0.70 C at the tip of its pin | fine | none | |
| 24 | Loom | Push the card, first 16 mm inside the frame | 1.0 C at 8 off when the card lies flat; **0.41 C** if it lifts against the 45 degree rails | 0.38 C flat, 0.16 C lifted, at its corner (24 mm in: 0.57 and 0.24; fully in: 1.52 and 0.63) | **sticks** if it lifts | `loom-mesh.js` `frame()`: in `lean`, `s.c*Math.SQRT2` to `s.c*2`, so the straight side wall takes the load before the slope does. Slope the frame's mouth by 0.6 to 1 mm (the rails are cut square) | Card can rise 0.6, not 0.42; only 0.2 is then left below the beads. Check how deep the pins sit |
| 25 | Crosstown | Push a bar | 3.2, 2.5, 5.4 C | 1.5, 1.8, 2.6 C | fine; **height gap tight**: 0.2 around frames 134 x 52 x 4 | `crosstown-mesh.js`: `bar` 4 to 3.6 | Rails and click fingers 10 % thinner |
| 26 | Gear Maze | Turn a gear | 3.4 C, smallest gear; through 4 gears the push is about 4.2 times E | | fine; gap on the post is only 0.15 per side | `bearing` .15 to .3, with puck clearance .8 to 1.0 | Notches miss by 1.15 mm, not 0.85 |
| 27 | Pockets | Peg clicks in and out | flank 32 degrees on a spring, so no lock; 2 to 6 N C | prying one edge tips it out before it binds E | fine | none. Decide the 0.18 play after a test print | More play cuts the 0.43 mm that blocks a wrong peg |
| 28 | Bridges | Push a ring of 12 pucks | push grows 5.6 times at 0.3 and 17.8 times at 0.5 C | | **sticks**, already dropped | carry the pucks on one driven ring | |
| 29 | Tilt cube | Only balls roll; no printed parts yet | | | not checked | | |

Keyed Cube was not studied, because a later design replaced it.

## Working, so that someone can check it

- **Sliders.** Locks at L / (2e). L is the guided length, e the finger's distance off the middle line. Flush: L 121.4 and 147.7, e 19.5. Trapdoor: L 72.0, e 22.2 and 21.0; L 70.7, e 35.1 and 37. Loom card: L 16, e 8 gives 1.0.
- **Shape Snake.** The cord turns 90 degrees at 21 to 29 corners, and each corner multiplies its pull by e^(friction x 1.57). The longest straight run is 19 cubes. At 0.5, 33 % of joints need the cord to stretch to more than twice its length; with `stretch` 1.12 it is 1 %. Typical pull is 3.0 times the resting pull at 0.3 and 3.6 times at 0.5; the worst is 5.6 times.
- **Landslide.** Box tipped by a, gravity off the lane by b: it locks at tan a x cos b / (1 + tan a x sin b). A coin that drifts 1 mm meets a post at 18 degrees: 0.47 at a 30 degree tip, 0.63 at 40. Tipping over a corner gives only 0.29 to 0.37, so the rules should say "tip to a side". Bars in a row each slide by their own weight, so the push does not add up. The tray is 208 x 208 mm and can warp. Foot height from `rock.radius` 60 and the angle.
- **Punchcard.** The slider is held over 15.9 mm only. 15.9 / (2 x 16) = 0.50. With `MARGIN` 6 it is held over 23.4 mm.
- **Loom.** The rod's middle is 11.2 up and the card meets the pin at 3.8 to 5.8 up, so a push also twists the bead (10.4 long). It slides only if (side push) x (1 - 1.23 x friction) is more than 3.56 x friction x (forward push). The side push comes from the rounded wall end (radius 0.7), which gets steeper the further the bead is off its row.
- **Gear Maze.** The puck tips over its lower edge: half its guided width divided by the height of the push.
- **Flush Cube, next form.** From the balance of turning forces (knob at 80, next plate's face at 66, ridge at 47.5), it locks at (66 - p) / 93.5, where p is how far out it is.
- **Flush Cube click.** Spring 13 long, 1.25 thick, 8.4 wide: 2.8 N at 0.5 mm of bend, 4.5 N at 0.8. Two to four springs at once on a 45 degree flank multiply it by 3 at 0.5 and 4 at 0.6.
- **Flush click.** Leaf 1.6 N, so 4.8 N to push at 0.5. A bar pulls itself home only within 1.7 mm of a stop at 0.5 and 1.3 mm at 0.6. Drawers have no click.
- **Lantern.** Wheel leaf 1.1 N at the rim, bar tongue 2.5 N (`mech.js`). 2.5 x tan(45 + atan 0.5) = 7.5 N.
- **Flat plates.** Long flat plates warp 0.3 to 0.5 mm (E), so they want 0.4 or more above and below. That is why rows 16, 17, 22 and 25 ask for height.

## Compared with `lab/engine/friction.js`

Run on five puzzles, one size each, 4 to 7 moves each. Its finger places are the middles of the faces a finger can reach, because these puzzles name none yet.

| Puzzle | The tool says | This note | Agree? |
|---|---|---|---|
| Crosstown, level 1 | no jam in 5 moves | 1.5 or more | yes |
| Landslide, level 0, tipped | 4 moves need a 28 degree tip at 0.5 | 26.6 degrees from the plain rule; the stop is at 30 | yes. Only 2 degrees are left, and none at 0.6 |
| Punchcard, level 2, sliders | 0.79, 1.00, 1.22 near the middle | 0.72 beside the bar | yes |
| Punchcard, bar | tips over when pushed at the top of its back, 24 mm up | not computed | new. It fits the leaning fault in the README |
| Loom, level 1, bead 1 to 3 | 1.18 | 1.18 | yes, the same |
| Loom, beads 1 to 2 and 3 to 2 | 0.37 | 1.18 | **no, not explained** |
| Loom, card to 3, 11 off | 0.54 | 1.55 flat, 0.64 lifted | roughly, if the card lifts |
| Loom, card to 2 and to 8 | 0.03 and 0.07, 9 and 11 off | above 0.6 | **no, not explained** |

So the Loom card and those two bead moves are open. Settle them before Loom is printed.

Not compared: Gear Maze, where the tool ran past 70 seconds, and Flush Cube, where it stopped with an error in `flush-cube-mesh.js` at line 118 (`rules` was undefined). The cause was not looked for. Shape Snake, Flush, Drawers, Lantern and Trapdoor were worked out by hand only.
