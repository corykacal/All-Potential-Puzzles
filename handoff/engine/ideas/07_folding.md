# Folding, hinged and chained puzzles

**My bet is TURNCOAT:** a brick of twelve hinged cubes, covered in studs, that refolds into the same brick with every stud hidden inside. It prints flat in one piece, needs no assembly and uses a hinge people already print. It improves on SHAPE SNAKE with fewer, chunkier parts and a start that already looks like the answer.

**Nothing here has been printed.** Move and shape counts come from small solvers in `/home/user/swarm/scratch/folding/`. Strengths are hand estimates. Links marked * are pages I found but could not properly read, mostly because the shared page-fetch budget ran out. Check them before claiming that anything here is new.

| Bar (1-10) | TURNCOAT | OVERHAND | GIMBAL LOCK |
| --- | ---: | ---: | ---: |
| 1. Face value | 8 (9 with its box) | 8 | 7 |
| 2. Enforced by hardware | 9 | 9 | 9 |
| 3. Win unmistakable | 9 | 10 | 8 |
| 4. Feels good | 9 | 8 | 9 |
| 5. Easy reset | 10 | 9 | 9 |
| 6. Real depth | 8 | 9 | 8 |
| 7. Procedural | 9 | 8 | 9 |
| 8. Printable and assemble-able | 8 | 8 | 7 |

## 1. TURNCOAT

**A brick covered in studs. Refold it and every stud goes inside.**

**First ten seconds.** A 52 x 52 x 78 mm brick of twelve cubes bristles with pyramid studs and matching pits. One end swings open like a book, then another part does. Beside it stands a plain box exactly the brick's size, and the studs stop the brick going in.

**Goal and win.** Fold the chain back into a brick with nothing sticking out. All 32 outside faces end up inside, so the finished brick is smooth all over and drops into its box.

**Parts.** One print, no assembly: twelve 26 mm cubes and eleven captive links, laid out as a flat 3 x 4 or 2 x 6 slab one cube tall. Each link is a 9 mm wide dogbone with two cone pivots 7 mm apart, one in each cube, 3.5 mm in from both faces, with 0.35 mm gaps. It folds 90° on one pivot, then 90° on the other, so the cubes shut flush both ways. The cones trap the link. 3.5 mm chamfers on all cube edges give the hinge room and keep the first layers from fusing. The box prints standing on its closed end.

**Moves.** Swing everything beyond one hinge. Cubes block cubes, and a stud that meets anything but its own pit holds the joint 3 mm open.

**Insight and depth.** You must wreck a brick that already looks finished. The obvious plan, turning every hinge over, fails: 3 or 4 of the 11 must stay as they were. Of 177,147 hinge settings exactly two are bricks, one rough and one smooth. Six to eleven others fall one cube short. A careful solver tries about 220 partial foldings; the route takes 16-18 quarter swings. The seed sets the chain's path and hinge edges. Difficulty is 8, 12 or 16 cubes, the number of near misses, and how many stud shapes give matching clues.

**Theory.** `false_twin.md`: same parts, same box, two packings, both in your hands. `packing.md`: marks on faces show which packing you hold; here the marks are studs. `folding.md`: every swing is swept for collisions. `human.md`: progress starts with a step back.

**Prior art.** [Storer's Hinged Cubes](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzHingedCubes.html) (8 cubes; its [patent](https://patents.google.com/patent/US8393623B2/en) may still be in force), [VERSO](https://makerworld.com/en/models/3356034-verso-parametric-folding-cube) (this joint, no puzzle goal), [infinity cube](https://www.wikiwand.com/en/articles/Infinity_cube). I found none that starts as the wrong brick.

**Biggest risk.** Play adding up over eleven links. Four example chains, swept with the two-pivot hinge, studs and chamfers, all solve, even with only 0.05 mm of clearance left. Next: sweep the final meshes with worst-case pivot play.

## 2. OVERHAND

**A snake whose head fits its tail. The ring only ever closes as a knot.**

**First ten seconds.** A zigzag of chunky elbows on a springy cord, 27 cm at full stretch, with a peg at one end and a socket at the other. Twist any bar: it rides up, turns, and clicks home half a turn later. Anyone will try to plug the head into the tail.

**Goal and win.** Close the loop. The peg snaps in, the chain goes stiff, and the ring is a trefoil knot about 80 mm across that stands on its own.

**Parts.** Twelve L-shaped elbows of octagonal bar, 15.8 mm across flats, each printed lying flat. About 60 cm of 2.5 mm elastic cord runs through a 4 mm bore. Each joint sits mid-arm: a 2 mm V-ridge on one face and a groove on the other, which seat in two positions only. Thread the elbows in numbered order, tightening each section as you go, and knot the cord in pockets at both ends. The cord keeps everything together.

**Moves.** Turn everything beyond one joint by half a turn. Bars block bars. At any other angle the ridge stands proud and springs on. The peg needs 5 mm of straight travel, so a crooked, forced closure does not hold.

**Insight and depth.** First, the arms in each direction must cancel (2 + 7 = 5 + 4). Second, no ordinary ring exists: the head must pass through the snake's own loop. Eleven joints give 2,048 shapes. 1,972 avoid hitting themselves, all can be reached, and exactly two close: the left-handed and right-handed trefoil. The nearest wrong shape misses by 36 mm. From the longest zigzag eight joints must turn, and only about 1 order in 700-900 gets through. The seed sets arm lengths. Difficulty is 8 arms (a plain ring, 5 turns at most), 10 (6), 12 (this knot, 11) or 16 (32,768 shapes; all four closures are trefoils).

**Theory.** `topology.md`: a knot test decides which rings are kept. `packing.md`: its counting test becomes the arm sums. `rolling_mission.md`: half turns only flip signs, so the solver is exact. `folding.md`: chains in space can lock, so every turn is swept.

**Prior art.** Trefoils from a [Rubik's Snake](https://medcraveonline.com/IRATJ/shortest-paths-of-trefoil-knot-designs-using-rubikrsquos-snakes.html)*, [snake cubes](https://www.jaapsch.net/puzzles/snakecube.htm), a static [lattice trefoil](https://mathgrrl.com/hacktastic/2014/01/day-153-stick-and-lattice-trefoil-knots/), the proof that [12 sticks is the minimum](https://arxiv.org/pdf/1512.03582), and an [Elastic Knot Puzzle](https://www.instructables.com/The-Elastic-Knot-Puzzle)*. I found no puzzle whose only closed shape is a knot.

**Biggest risk.** Joints must lift to turn. My first ring locked solid once they lifted 2 mm, so lift is now part of the generator; this ring passes at 2 to 4 mm. Next: sweep the real elbow meshes, then print three elbows to judge the click.

## 3. GIMBAL LOCK

**Nested rings that want to lie flat, and every axle is a key.**

**First ten seconds.** Three rings and a centre disc hang nested in a frame at odd right angles, like a seized gyroscope. Flick one and it swings and clicks at each quarter turn. It plainly wants to be flat.

**Goal and win.** Everything flat: a 122 mm disc with one smooth domed face. A ring that is flat but upside down leaves a visible step.

**Parts.** One print, flat and already solved, no assembly: frame, three rings and centre disc, about 17 mm tall, with outer radii of about 61, 51, 41, 31 and 21 mm, 0.45 mm gaps and 45° chamfers. Each 5-6 mm axle belongs to the inner ring and runs out through the wall of the ring around it. It ends in a one-sided flag 5.5 mm long and 3.2 mm thick. The flag keeps the axle in, and it is also the key.

**Moves.** Turn any ring a quarter turn. It carries the flags of the ring inside it past the wall of the ring outside it, through keyhole slots. An upright flag always passes. A sideways flag overlaps the slot edge by 2.5 mm, so it passes only where that side of the slot has been widened.

**Insight and depth.** You have to disturb rings that are already flat. In one example two parts are flat, one is a quarter turn off and one a half turn. Unblocked, that is 3 turns; here it is 19, and flat rings are disturbed four times. Four moving parts give 256 positions, all reachable, with three or four moves open at a time, so it is no corridor. The farthest start I found takes 22 turns, or 35 with finer three-part keyholes. Any position you can reach can be undone, so scrambling is just playing. The seed sets the keyholes. Difficulty is turns from flat, number of rings, and how often flat rings must be disturbed.

**Theory.** `crossbar.md`: any "these two positions may not meet" rule between two parts can be cut as relief; here the pairs are neighbouring rings. `handoff.md`: two parts that keep forcing each other to reset. `human.md`: forced setbacks measure difficulty.

**Prior art.** [Gimbal Fidget](https://makerworld.com/models/3240371) (prints in place, no locks or goal), [US5286026](https://patents.google.com/patent/US5286026) (rings turned to match a pattern), [US4826171](https://patents.google.com/patent/US4826171) (take-apart nesting rings), [US3970314](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/3970314)* (interengaging rings), [Inward Ring](https://www.puzzlemaster.ca/browse/inventors/18744-inward-ring/quicklook)*. I found no keyed gimbal, but the search was short.

**Biggest risk.** Flags printed inside their keyholes may fuse, and the 31 mm ring's flag grazes the back of its keyhole, which needs 0.3 mm more depth or a rounded tip. Check every gap in the flat pose, sweep each quarter turn, and look for floating islands in the slicer.

## Joints: what I would trust

Strengths are hand estimates for PLA, not tests.

| Joint | How it prints | Strength and verdict |
| --- | --- | --- |
| Captive link, two cone pivots (TURNCOAT) | In place. In the flat slab every link lies lengthwise along the layers, so a pull never peels them. Only links on a bottom edge start on the bed; the rest start over a 0.35-0.4 mm gap. | **Use.** About 350 N straight pull, but only about 1.5 N·m of twist, or 10 N pushed sideways at the end of six cubes. Print the links solid, and make a two-cube twist test the first print. |
| V-ridge faces on elastic cord (OVERHAND) | Elbows lie flat, layers along both arms, ridges and grooves at 45°. | **Use.** The cord stretches before anything breaks. The cord grips at every corner, so tension is set section by section. Each turn stretches the shortest section by about 11%. |
| Keyed axle through a ring wall (GIMBAL LOCK) | In place, axle lying down so layers run along it, 45° roof over the hole. | **Use with care.** A blocked flag feels only about the force of your finger. Fusing is the danger, not breaking. |
| Double-ended snap pin, printed lying down | Flat, separately. | **Fallback** for OVERHAND without cord, though it loses the springy click. |
| Knuckle hinge in the chamfer groove | In place, every knuckle attached to its own cube, nothing floating. | **Easier to print than the link**, but it stands 2-3 mm proud of the outer face, so the brick could never be smooth. |
| Ball joint | In place or snapped in. | **Reject.** It turns any way, so nothing lines up exactly. |
| Upright pins, thin PLA living hinges, strap hinges | Layers cross the pin, or the strip flexes. | **Reject.** They shear or crack. |

## Exact data for a builder

### TURNCOAT

Cells are numbered x + 2(y + 2z) in the studded 2 x 2 x 3 brick and listed along the chain. For each hinge, let n be the axis joining the two cubes (x = 0, y = 1, z = 2). Digits 0 and 2 put the hinge line along axis n + 1, and digits 1 and 3 along axis n + 2, counted modulo 3. Digits 0 and 1 use the edge on the positive side of the remaining axis, and 2 and 3 the negative side. In the goal, 0 means the hinge stays shut and 2 means it flips half a turn. Studs are 3 mm tall 45° pyramids with an 8 mm base, and pits are 0.3 mm larger.

| Cells along the chain | Hinges | Goal |
| --- | --- | --- |
| 4 8 10 11 9 5 1 3 7 6 2 0 | 11110130113 | 02220220202 |
| 2 3 7 11 9 5 1 0 4 8 10 6 | 22111222312 | 20220220220 |
| 5 9 11 7 3 2 6 10 8 4 0 1 | 01012321222 | 02202202202 |
| 6 10 8 4 0 1 5 9 11 7 3 2 | 31322211122 | 02202202202 |

- **Generator filters.** Exactly two bricks; all 32 faces swap; no cube has both hinges on one edge; studs meet their pits nearly head-on; the smooth brick is reachable. A 48 second run kept 35 of 1,494,749 random chains, and 11 of those can carry all 16 studs.
- **Keep the reachability check.** In a separate run, 1 of 41 full inside-out chains could not be folded from rough to smooth.
- **Print pose.** Each of these four chains has at least 156 flat layouts with no stud facing the bed. The tightest are 3 x 4 or 2 x 6 cubes.

### OVERHAND

Each arm is sign, axis, then length in 9 mm units. Joints sit mid-arm, and the bite is in the middle of the first arm. Bars may be at most 17.1 mm corner to corner.

| Level | Arms |
| --- | --- |
| 8 | +x5 +y5 +z3 -y2 -x3 -z3 -x2 -y3 |
| 10 | -x5 +y5 +x3 -z2 +x4 -y2 +z5 -x2 -z3 -y3 |
| 12, trefoil | -z6 +x2 -y4 +z4 +y7 -z2 -x5 -y5 +x7 +y2 +z4 -x4 |
| 16, trefoil | +x5 +y2 +z4 -x4 -z6 +x2 -y4 +z4 +y9 -z2 -x6 -y4 +z3 -y3 +x3 -z3 |

- **Checked with** a 2.25 mm lift at every joint and 5.4 mm of straight travel into the bite. The bars were modelled as round and the elbows as plain corners.
- **16 arms is only partly checked.** The search stopped after 5,000 reachable shapes, which included two of the four closures.
- **Ring to avoid:** -z6 +x3 -y4 +z4 +y6 -z2 -x6 -y4 +x8 +y2 +z4 -x5. It looks fine on paper but locks when joints lift 1.8 mm.

### GIMBAL LOCK

Parts are listed from the outermost moving ring to the centre disc. Angles are relative to the ring outside. The key codes are decoded in `comp()` in each program.

| Keyholes | Start | Shortest | Unblocked | Keys |
| --- | --- | ---: | ---: | --- |
| Sturdy, `gimbal3_full.c` | 180 0 90 0 | 19 | 3 | 21:05 30:48 21:19 |
| Three-part, `gimbal2_full.c` | 90 0 270 0 | 28 | 2 | 1:0641 1:0114 0:4140 |

The swept flag check covers only the sturdy slots. The generator should require all 256 positions to be reachable, as both examples do.

### Programs

- **TURNCOAT:** `turncoat.c`, `reallink24.c`, `human12.c`, `flatpose.c`, `invert.c`
- **OVERHAND:** `lift2.c`, `loosen.c`, `ladder2.c`
- **GIMBAL LOCK:** `gimbal2_full.c`, `gimbal3_full.c`, `keyhole.py`
- **SHAPESHIFTER:** `twoshape.c`, `twoshape2.c`

## Ideas I killed

- **SHAPESHIFTER**, one 32-cube snake that is a flat heart or a 4 x 4 x 2 block. This is the best runner-up and the direct improvement on SHAPE SNAKE: I found 2 chains that make each shape in exactly one way. But it means stringing about 27 parts, and the block stage is blind trial.
- **STOWAWAY**, a flat chain that folds into its own square case. It is the easiest print, but there is too little choice at each hinge.
- **GAP CHAIN**, bars whose folded hinges leave gaps to fill. It is arithmetic, not a puzzle for the hands.
- **CARPENTER'S RULER**, folded to fit a short case. It can only be solved by trying sums.
- **JACKKNIFE**, blades that block each other in a handle. It has great face value, but the rules are hidden between the blades.
- **EMBRACE**, two snakes that slide together into a cube. Two floppy chains are fiddly to hold.
- **CLICK SNAKE**, a snake cube with keyed joints. It is still one long search.
- **BALL SNAKE**, a snake that folds into a ball. The curved skin gives away every joint.
- **Inside-out 2 x 2 x 2 cube.** The answer is always "flip every hinge", so it is only a TURNCOAT starter.
- **Thick flexagon maze.** Thick panels bind.
- **Kaleidocycle.** It rotates for ever and has nothing to solve.
- **Rubik's Magic relative.** It needs strap hinges, which do not last in PLA.
- **Map or stamp folding.** Rigid hinges cannot wrap around several layers.
- **PETALS**, overlapping flaps. It is shallow once you have seen it.
- **BREATHE**, a maze of rotating squares. It collapses into a plain maze.
- **Hinged-dissection marble maze.** The marble escapes at the open seams.
- **REVOLVING DOORS.** From memory it already exists as ThinkFun's TurnStile, and it belongs to the maze lens.
- **TANGLE CUBE**, a closed loop of elbows. It flops and jams.
- **Thick origami with branching folds.** Panel thickness fights the hinges.
- **Knot snake with four-position joints.** It has hundreds of closures, so no insight.
