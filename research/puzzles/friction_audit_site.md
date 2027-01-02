# Friction check of the puzzles on the website

**Status.** Sums on shapes, no second reading. Nothing was printed, so every verdict comes from shapes and friction values. It describes the files in `docs/` on 2 January 2027, and none of the proposed changes are in it.

**Since then.** The website now has the wider Dials pin and cap, the 40 degree Tilt, the finger dishes in Sliders and Ferry, the softer Interlocks edges, the Roll advice and the 2.5 mm Snake cord. The table below describes the shapes before those changes. The Dials limits were worked out again: 1.60 at 1 mm up the cap, 0.91 at 4 mm and 0.58 at 8 mm with two discs, and 1.16, 0.75 and 0.51 with three.

**Short answer.** Two puzzles stick. Tilt needs a tilt of about 40 degrees, and the page shows 9. In Dials the pin locks when it is pushed high on its cap. Ferry, Sliders, Interlocks and Snake are tight. Roll and Relay are fine.

The rules behind the sums are in [when friction stops a move](friction.md). The same check for unfinished puzzles is in [the lab audit](friction_audit_lab.md). The programs are packed in [lab/engine/sim](../../lab/engine/sim/README.md).

**How to read it.** "Locks at" is the critical friction: above that value no push is strong enough. Dry printed PLA needs at least **0.6**. Plan for 0.5, and 0.6 at worst. Candle wax brings it to about 0.25. Each number is marked **C** (computed from the built parts) or **E** (estimated). All levels from easiest to hardest and all three sizes were built with the gaps the page uses when no test print is entered.

| Puzzle | Move | Intended finger place | Worst likely place | Verdict | Exact change | What it could weaken |
| --- | --- | --- | --- | --- | --- | --- |
| **Tilt** | Pucks slide when the tray is tipped | At the tip the page shows (9 degrees) locks at **0.16** C. At 40 degrees: 0.84 C | 40 degrees, aimed 15 degrees off line: 0.67 C | **Sticks** as shown and as worded. Fine at 40 degrees | `tilt.js`, `pose`: `Math.PI/20` to `Math.PI/4.5`. `tilt.js`, `print`: replace "Try a gentle tilt on each axis" with "Tip it steeply, about 40 degrees, and tap the edge". `play-steps.js`, tilt step 2: say the same | Nothing in the print. Pucks topple only at 56 to 65 degrees C. Look at the picture at 40 degrees, it may leave the view |
| **Dials**, 3 discs (Hard, Expert) | Push the pin along the slots | Middle of its cap: **0.53** C | Top edge of its cap: **0.36** C | **Sticks** at the top edge, tight at the middle | `fastener.js`: `flange=5` to `6.4`, `grip=6` to `8`. `dials.js`: `hub=13` to `12.5`, and the 13 in `fitSpindle` too. Gives 0.75 and 0.51 C. `play-steps.js`: "push the cap low down" | Flange to hub is 0.6 mm without the smaller hub, 1.1 mm with it. The pin still leaves only at the gates. Flange and grip were built without faults on a copy, the smaller hub was not |
| **Dials**, 2 discs (Easy, Medium) | Same | 0.64 C | **0.41** C | Fine at the middle, sticks at the top edge | Same change. Gives 0.91 and 0.58 C | Same |
| **Dials** | Turn a disc with warped discs in the stack | No lock, drag only | Discs are 123 to 163 mm wide C. A bow over 0.6 mm is squeezed between flange and cap E | Tight E | `fastener.js`: `pinPlay=.6` to `.8`, `axialPlay=0.45` to `0.6` (not built) | Pin leans no more than now if the flange is widened too |
| **Dials** | Turn a disc by its horns | 12 or more C | Near the spindle cap: 2.8 C | Fine | None | |
| **Ferry** | Slide a tile into the gap | Side guides, 1 mm off the middle: 3.6 or more C | 3 mm from the edge: 0.96 C. Very edge: 0.53 C | No lock, but **tight**: in 69 of 69 moves there is no room behind the tile, so only skin friction on a flat top moves it | `corners.js`, `tile`: add two rings after the top one, `[G.rectangle(w-4,h-4,2),height],[G.rectangle(w-5,h-5,2),height-1.2]`. That is a dish 1.2 mm deep for the fingertip | Nothing. Outline and height stay the same. Parts built without faults on a copy |
| **Ferry** | Same, gap | 0.25 mm beside the wall, the tightest on the page C | The page says "needs no gap setting, wide at every size". That is wrong | Tight | `print-fit.js`, `rules`: add `ferry:p=>({gap:{share:p.side===4?2:1.5}})`. Gives 0.75, as in Sliders | Tiles can turn a little more. No stop depends on the gap |
| **Sliders** | Slide a plain bar | 1 mm off the middle: 1.0 or more C | 3 mm from its edge: **0.45** small, **0.47** medium, **0.12** large C | Tight. The bar turns askew and catches. Push the middle and it goes | `sliders.js`, `piece`: give plain bars the same dish, `else rings.push([G.rectangle(w-4,d-4,2),h],[G.rectangle(w-5,d-5,2),h-1.2])`. It also leads the finger to the middle | Nothing. A keeps its raised grip, so it still feels different |
| **Interlocks** | Join two groups | Two hands, push in line: no lock | One finger at the far edge: **0.33** Hard, 0.50 Medium and Expert, 0.75 Easy C | Tight. The pieces have square edges with no lead-in, so they catch first | `blocks.js`: `G.blocks(pose,pitch,gap)` to `G.bevel(G.blocks(pose,pitch,gap),undefined,undefined,.6)`. This slopes the bed side only. The other edges need a new 0.6 mm chamfer in `geometry.js` | Seams show a little more. No stop depends on the edges. Parts built without faults on a copy |
| **Roll** | Roll the die over an edge | Press on top 5 mm from the leading edge with about 1 N: rolls if friction is above 0.25 to 0.29 C, finger place and press E | Push its side: needs 0.56 to 0.60 near the top, 1.0 at the middle C | Fine on top. **Slides instead of rolling** when pushed on the side | `play-steps.js`, roll step 2: add "Press on top, near the edge you roll toward, and push that way". Tell people **not to wax** this one | Nothing |
| **Snake** | Pull a joint open by one cube | No lock. Pull about 3 times the cord tension, 15 to 30 N E | Same | Tight for small hands E | `snake.js`, `defaults`: `cord:3` to `cord:2.5` | The cord closes joints with about 30 % less force E. The bore shrinks with the cord, so the fit stays |
| **Snake** | Turn a joint | No lock. About 2 N between two fingers E | Next to other cubes: 0.5 mm of air, 1.2 mm chamfers C | Fine | None | |
| **Relay** | Ring through the gaps | 0.86, 1.05 and 1.29 mm of air (small, medium, large) C | Nothing is guided, so nothing can lock | Fine | None | |

## Working, so that someone can check it

Gaps used (the page default when no test print is entered): Interlocks 0.5, Tilt 0.5 per side, Sliders 0.75, Ferry 0.5, Dials pin 0.5 and axle 0.4, Snake 0.25 per side.

**Tilt.** A flat part starts at the angle whose tangent is the friction. tan 9 = 0.16, tan 27 = 0.5, tan 31 = 0.6, tan 40 = 0.84. Aimed 15 degrees off line the puck also rubs on the side wall: friction = tan t cos 15 / (1 + tan t sin 15), which is 0.67 at 40 degrees, and at 0.6 the puck needs 37 degrees. Pucks are 12, 14 and 17 mm wide and 8 mm high, so they slide before they topple. Round pucks cannot jam across a lane. With wax (0.25) they start at 14 degrees, still more than the picture shows.

**Dials, pin.** Nothing but the flange below and the cap above keeps the pin upright. Pushed at height h above the cap's foot it leans, the front of the cap and the back of the flange press on the discs, and both drag. Locks at = (a + b) / (2 (h + half the stack)). a and b are the reaches of the two rims beside the slot: sqrt(5.1^2 - 2.3^2) + sqrt(5.0^2 - 2.3^2) = 8.99 mm. Stack 6 mm (2 discs) or 9 mm (3). Cap 8 mm high, so h = 4 at the middle and 8 at the top edge. At h = 2 it is 0.90 and 0.69, so "push low" helps at once. Size makes no difference. With flange 6.4 and grip 8 the sum is 12.69 mm.

**Dials, slots out of line.** The pin turns a disc back by itself when the slot is off by up to about 0.5 mm more than the gap (E). Beyond that it stops at the corner and the player turns the disc. That is normal play.

**Ferry and Sliders, side guides.** Locks at = L / (2 e). L runs from the last touching corner on one side to the first on the other, e is the finger's distance from the middle line. Every step of the shown solutions was walked at five places (Ferry 304 moves per size, Sliders 571, six seeds, four levels). Shortest L: Ferry 7.2, 14.7 and 19.7 mm. Sliders 3.3, 5.3 and 2.0 mm. At 10 to 35 of 100 places in Sliders one side has no neighbour at all, so the bar can turn askew. This is a catch and not a lock: the player can straighten the bar. Bar A was counted with the plain bars. Its grip keeps the finger nearer the middle.

**Ferry and Sliders, flat tops.** A finger that presses on a flat top moves the part only if skin on plastic grips better than plastic on plastic, however hard it presses. That is 0.5 to 0.6 needed, and dry skin gives roughly 0.5 to 1 (E, no source checked). Ferry never has room behind the tile. Sliders has an empty cell behind the bar in 45 of 101 moves, where a fingertip can push the end.

**Interlocks.** Same rule with L = engaged depth and e = half the width of the smaller group. Seed 42, every level: depth is 1 cell for the first two joins of Hard, 2 or 3 cells elsewhere. Medium slides only upward, across the layer lines. Groups of loose pieces can close a slot by up to the full gap, so hold the group squeezed together. Large custom boxes have faces up to 240 mm wide, which bow (E).

**Roll.** The die tips when push x height > weight x half the edge, and slides when push > friction x weight. Pushed 3 mm below the top edge it needs 0.60, 0.58 and 0.56. A press on top near the leading edge holds the die down and tips it at once. Wax makes this puzzle worse.

**Snake.** The cord turns through 25 corner cubes. Each quarter turn divides the pull by exp(1.57 x friction), so only the two or three nearest cubes feed a joint. Opening one joint by a whole cube stretches that cord to about 0.7 to 0.8, from 0.25. After letting go some tension is left at the joint, so it closes by itself. Cord stiffness (5 to 10 N at 25 %) and cord on PLA 0.3 are guesses.

**Relay.** The smallest air over the whole route comes from the page's own `minClearance`. No part has a guide, a ramp or a stop to wedge in.

## Also seen

- No springs, detents or ramps that lift a part in any of the eight. No row is pushed round a bend, except the cord in Snake.
- Lead-ins: Sliders and Ferry have 1.5 and 1.4 mm round corners and a 0.4 mm slope at the bed. Snake has 1.2 mm chamfers. Dials slots have 0.8 mm eased corners. Interlocks has none.
- Ferry is no longer in the page's list. Old links and kits still open it.
- Advice to wax belongs in Tilt, Sliders, Ferry and Dials. Not in Roll.

## Not checked

- `lab/engine/friction.js` needs a rig, and of these eight only Snake has one. A rig made from the solution pictures was tried, but those runs did not finish. So there is no second opinion on these numbers.
- No finger force was measured. All forces in newtons are estimates.
- Proposed changes were built on a copy only. The tests of the website were not run with them.
