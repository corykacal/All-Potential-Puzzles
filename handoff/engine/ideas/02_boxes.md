# 02 · Boxes, locks and crossing sliders

**Bet: STRONGBOX.** Runner-up HOURGLASS, third MAZE IRIS.

All three turn the Crossbar theorem into a mechanism you can watch working. Numbers come from exhaustive search of ideal solids or grids. **Nothing has been meshed, printed or handled by a person.**

| | Fewest moves (exact) | Reachable positions | Random play needs |
|---|---|---|---|
| STRONGBOX, levels 1 to 4 | 7, 12, 18, 27 | 9,900, 5,535, 5,681, 2,033 | about 240, 920, 8,300, 11,500 |
| HOURGLASS, one board | 14 (6 flips, 8 twists) | 14,372 | about 1,900 |
| MAZE IRIS, one board | 24 | 412 | about 19,000 |

One move is one part moved any distance without letting go, or one flip. STRONGBOX counts stop when all guards are clear. The lid then slides off.

**What was checked**
- STRONGBOX, as solid boxes (rails only in the take-apart test, click springs nowhere): every stop matches the rule tables, also with parts 0.2 mm fat or thin per side. Half clicks, third clicks and moving several sides at once reach nothing new on any level. In 40 trial cubes only the lid could leave first, only past all three guards, and the rest then came apart. That needs the lid's side teeth at most 9 mm right of centre. Further out, a guard stops guarding.
- HOURGLASS: a second program working in millimetres agrees on the minimum and finds no dead ends.
- MAZE IRIS: a second program agrees on all move counts and on how far slot walls hang.

Files are in `/home/user/swarm/scratch/boxes/`. Cube: `asm2levels.py` (level tables), `geom.py` (solid model), `look_L2.png`, `look_L4.png`. Hourglass: `hour_check.py` (board and checker), `hour8.c` (generator). Iris: `iris3.c` (generator), `iris_check.py`, `j3.txt` (last board is the one quoted).

---

## 1. STRONGBOX

*A cube whose six sides all slide. Each side is the lock on the next one. Get the lid off.*

**First ten seconds.** A 72 mm box with a marble rattling inside, visible through a round window in each side. The top has a pencil-box thumb grip. Push it: it clicks along, then stops dead where a step in its edge meets a neighbour's tooth. So push the neighbour.

**Win.** The lid slides right off and the marble tips out. Three guards must be clear at once: Right fully back, so its short tooth lines up with a tunnel under the lid, and Front and Back each dropped at least one click.

**Parts: 9 printed, plus the marble or your own treasure.**
- Core tray, upright. Its two side walls are separate flat panels pressed into slots, because a horizontal dovetail cannot be printed in an upright wall.
- Six sides, 72 x 60 x 6 mm, outer face down, dovetail rail up, a springy tongue for the clicks.
- Order: panels, Bottom, Right and Left slide on, Back and Front drop in from above, lid last from the right. Rails stop sides lifting off. Neighbours stop them sliding off.

**What blocks a move.** Each side has five stops, 6 mm apart. At each of the cube's 12 edges, one tooth stands in a stepped bay cut in the neighbouring side. Travel ends when a step meets the tooth.

**Insight and depth.** Lid and bottom are fenced by left and right, those by front and back, those by lid and bottom. So there is no natural first side, and parking one guard takes away what the next one needs. On level 3 the guards alone cost 5, 1 and 1 moves, the worst pair 14, all three 18. About five of six sides can move at any time. Every step matters: remove any one and level 4 falls from 27 to between 3 and 22. The seed recuts the 12 bays, so a new puzzle is six new sides on the old core.

**Theory in the hands.** `crossbar.md`: each edge is one crossing, its rule table cut as a staircase, felt as the dead stop. `crossbar_retract.md`: no cheating by half clicks or double pushes. `three_clocks.md`: easy goals that are hard together.

**Prior art.** [Super CUBI](https://karakuri.gr.jp/en/products/rf-4) also slides all six panels (324 moves), by a hidden mechanism. [US4872682A](https://patents.google.com/patent/US4872682) has sliding cube faces that do not block neighbours. [Ziggu puzzles](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/html/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.html) chain pieces through pairwise mazes. I found no cube with visible edge locks in a ring.

**Biggest risk.** Six sliding fits and click springs that bind or feel mushy. Check: sweep real meshes, rails included, through the same poses. Then print one corner. Also, the home position looks crenellated, not smooth, so it is a weak reset cue.

**Scores.** Face value 7, hardware 10, win 10, feel 8, reset 8, depth 9, procedural 10, printable 7.

---

## 2. HOURGLASS

*Flip it and three bars crash down and lock wheels. Twist the wheels that are free. Get the marble to the bottom.*

**First ten seconds.** A marble sits above three notched wheels, each with one hole. Flip it: bars and marble clack to the other end. Twist a wheel: it clicks round until a tooth stops it.

**Win.** The marble drops through the third wheel and clonks into the bottom cup. Both ends are alike, so the next flip starts the next puzzle (5 moves to get home on this board).

**Parts: 13 printed, plus a 16 mm marble. About 90 mm across, 106 mm tall.**
- Bottom cap with a square axle, three wheels (72 mm), two fixed spacers, three toothed bars, three housings, top cap. All print flat or upright. Narrow slits in the housings show the bars but keep fingers off.
- Order: wheels and spacers go down the axle, marble in, each bar sits in its housing, housings push in from the side, top cap presses on and traps everything.

**What blocks a move.** A bar falls until a tooth lands on solid rim. A wheel turns until a tooth standing in a notch meets its wall. When a notch comes under a resting tooth, that bar drops in and locks the wheel. Bars never touch each other, so a flip has one outcome.

**Insight and depth.** You cannot move one bar, only all of them. So use one way up to prepare the wheels for the other way up. About 2.4 of 3 wheels are free on average, and removing any one bar cuts 14 moves to between 6 and 10. From every position you can still win and still get home. The solver allows two loopholes: laying it on its side so everything freezes, and spinning past a notch faster than a bar can fall. The minimum stays 14. If a player could nudge each bar separately it would be 11 (5 on an earlier board, so the generator must test this). The seed changes notches, teeth and hole angles.

**Theory in the hands.** `crossbar.md` on a cylinder: tooth against notch. `tilt_depth.md`: one command moves everything to its stop, heard as the clack. `handoff.md`: two mechanisms keep resetting each other. Wheel angle is a circle, which the proof in `crossbar_retract.md` does not cover.

**Prior art.** [US4822049A](https://patents.google.com/patent/US4822049) passes a ball through stacked discs, with nothing locking them. [US2181116A](https://patents.google.com/patent/US2181116) has hidden gravity tumblers that block each other. [US5944311A](https://patents.google.com/patent/US5944311) has hidden pendulums gating rods. LANTERN and US4357016 are the hand-moved relatives. I found none with visible falling bars.

**Biggest risk.** A bar that sticks makes flips random. Check: a drop simulation of one bar in its housing, friction 0.2 to 0.5, all tilts. Only a print settles it.

**Scores.** Face value 9, hardware 9, win 10, feel 9, reset 10, depth 8, procedural 9, printable 6.

---

## 3. MAZE IRIS

*A box shut by three blades, like a camera shutter. Each blade's knob is caught in a small maze, and all three mazes turn together.*

**First ten seconds.** Grab the ring: it turns a click or two and stops. Pull a knob: a blade slides back and a crack opens over the treasure.

**Win.** All three blades are out at once, the 48 mm pit is open, and you take what is inside.

**Parts (8 printed, all flat), about 150 mm across.**
- Base with pit, three radial grooves and a rim. Three blades with upright posts. One slotted ring, 6 mm thick. Three mushroom knobs.
- Order: blades into grooves, ring down over the posts, knobs pressed on. The knobs hold ring and blades down.

**What blocks a move.** Turning the ring drags its slots past all three posts, so any one slot wall stops it. A knob moves in or out only where its slot has a branch.

**Insight and depth.** A turn that helps one knob spoils another, so each blade must wait in the right side branch. The blades alone take 2, 1 and 3 moves, pairs take 4, 8 and 8, all three take 24. About four moves are open on average. The seed recuts the slots. My first boards (up to 30 moves) left long hanging walls and a floppy ring. The generator now keeps three solid spokes, lets no wall hang more than two cells, and still reaches 24. Only 412 positions, so it is the shallowest of the three.

**Theory in the hands.** `three_clocks.md` and `height_bounds.md`: one shared clock, three private tracks. `crossbar.md`: post against slot wall. `dial_transfer.md` turned inside out: in Dials several discs share one pin, here one disc drives three.

**Prior art.** Iris boxes are popular prints ([ring box](https://makerworld.com/en/models/1646954-mechanical-iris-ring-box), [gift box](https://www.printables.com/model/344266-spring-loaded-iris-gift-box)). [Shutter Puzzle Box](https://www.artofplay.com/products/shutter-puzzle-box) and a [3D labyrinth box](https://www.printables.com/model/1021017-3d-labyrinth-puzzle-box) are relatives. [US766118A](https://patents.google.com/patent/US766118A/en) has slotted discs on a pin (1904). I found no iris driven by a maze. Most of these I know only from search listings.

**Biggest risk.** A hard push bends a slot wall and a post skips. By beam formula, a 20 mm wall 3.5 mm wide and 6 mm deep bends about 0.4 mm at 10 N, which is fine, but 30 mm bends 1.4 mm. Check: a stress run on the real ring.

**Scores.** Face value 9, hardware 9, win 9, feel 8, reset 6 (closing it is the puzzle in reverse), depth 7, procedural 9, printable 8.

---

## Killed

- **CLACK** (crossing bars that fall when the frame is tipped): closest runner-up, but only 74 to 135 rest positions, so mindless tipping wins. Its falling bars live on in HOURGLASS.
- **TRAPDOOR as proposed**: good, but the only reset is to reverse it. Absorbed by the other three.
- **Square lid with a maze window at each corner**: works, but four mazes read slower than three on one ring.
- **Gift box with four crossing bolts**: the same graph as TRAPDOOR.
- **Two trapdoors as an airlock**: absorbed by HOURGLASS.
- **FLUSH** (rods through a cube, or a crate of 12 rods): contacts are buried, so play is blind probing.
- **Crossing DRAWERS**: same buried contacts, and [Zigzaggu Drawers](https://i.materialise.com/en/shop/item/zigzaggu-drawers) exists (page not read).
- **Filing cabinet that swaps jewels**: plastic cannot simply enforce "every visit swaps".
- **Double doors with crossbars** (from Handoff): less to do than the cube.
- **Padlock with a sliding shackle**: every slider meets only the shackle, so it is shallow.
- **Vault of concentric rings and claws**: merged into MAZE IRIS.
- **Lid on four pegs in four mazes**: one moving part, so just a flat maze.
- **Cam Bank lever box**: "exactly one of three" cannot be read at a glance.
- **Exchange machine**: 38 parts.
- **Railway lever frame**: the goal needs explaining.
- **Flip-and-slide portcullis**: a flat, weaker HOURGLASS.
- **Cube of 12 sliding edge bars**: too few meetings to be hard.
- **Crown of vertical sliders**: only relative heights matter, so no depth.
- **Cube with gravity tumblers**: a jagged cube does not stand.
- **Sliding-door marble maze**: too close to Tilt.
- **Nested sleeves**: hidden pins.
- **Skeleton key through wards**: a common cylinder maze.
- **Night Line bars**: Chinese Rings, one long corridor.

Prior-art searches were a few queries per finalist, not a clearance search, and the shared page-reading budget ran out.
