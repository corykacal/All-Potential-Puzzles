# Puzzle ideas not built yet: turning, tipping, rolling and folding

Seventeen designs for the [puzzle engine](../../lab/engine/README.md), ready for a builder. Ideas with sliding parts, locks and tracks are in [the other half](puzzle_ideas_sliding.md). Dropped ideas and general lessons are in [dead ends](puzzle_dead_ends.md).

**How to read the numbers.** *Computed* means a complete search of the rule, or a simulation where that is said. *Estimate* means arithmetic or judgement. **Nothing here has been printed or played.** No design has a tested 3D model. Programs named `like_this.py` are in `lab/engine/search/`, and its README says how to run them. "Aimless" is the median number of moves for random play.

**Links.** Objects marked * are known only from a search listing or title. No list is a clearance search.

| Idea | Goal at a glance | Hardest start (computed) | Main risk |
|---|---|---|---|
| [Moonstone](#moonstone) | One cap is upside down | 23 turns | Caps wobble |
| [Clean Break](#clean-break) | Mend a heart | 17 or 20 flips | Halves catch at the cut |
| [Egg](#egg) | Make it smooth | 19 turns | Loose slices |
| [Ribbon Cube](#ribbon-cube) | Join the ribbon | 21 to 38 turns | Small pins |
| [Word Tower](#word-tower) | Spell the word | 25 to 41 turns | Soft stop |
| [Elbow Room](#elbow-room) | Get the marble out | 14 moves | Marble pinches |
| [Three's a Crowd](#threes-a-crowd) | Line up three bites | 14 turns | Soft clicks |
| [Gimbal Lock](#gimbal-lock) | Lie flat | 19 to 35 turns | Parts fuse |
| [Hourglass](#hourglass) | Marble to the bottom | 14 moves | Bar sticks |
| [Peppermill](#peppermill) | Sort the shafts | 15 to 18 turn-overs | Stacked size errors |
| [Flipside](#flipside) | Marble to the cup | 24 crossings | Bulk |
| [Comeback](#comeback) | A wheel that stays put | 49 slides | Weak signal |
| [Somersault](#somersault) | Push the ring off | 44 rolls | Turning corners |
| [About Face](#about-face) | Lift the bar out | 42 moves | Binding |
| [Two-Step](#two-step) | Bar into the empty nest | 34 moves | Binding |
| [Turncoat](#turncoat) | Hide every stud | 16 to 18 swings | Play adds up |
| [Overhand](#overhand) | Plug head into tail | 12 half turns | Joints must lift |

## Moonstone

A smooth solid cut into six caps that get in each other's way. One is upside down. Put it right.

- **Block.** Caps turn in place by quarter turns. Each of a cap's four sides is a lobe (reaches over the seam) or a bite (stops short). A seam has room for one lobe. Ten lobes on twelve seams leave two holes, which wander like the gap of a fifteen puzzle. Two lobes overlap 5 mm.
- **Rests on** [crossbar.md](../universal/crossbar.md), [ferry.md](ferry.md), [human.md](../background/human.md), [twin_family.md](twin_family.md).
- **Computed.** All 4,096 patterns: deepest 23 quarter turns, in a set of 120 positions. The start below needs 20, has 1,056 shortest solutions, and every one first undoes the five good caps. Aimless play 482 turns. In that set, "one cap wrong" starts exist at every even number from 2 to 20. Lobes on two storeys reached 59 turns. No legal turn is tighter than the 2 degree seam gap, and lobes worn 3 degrees narrower opened no cheat. About 72% of random tilts of the outer solid pass the 4 mm step rule.
- **Data.** Caps R L F B U D. Lobe strings `1000 1000 1010 1110 1000 1100`. Sides in order: R: F U B D. L: F D B U. F: U R D L. B: U L D R. U: R F L B. D: R B L F. Side q has a lobe when digit (q minus turn, modulo 4) is 1. Turns when solved `3 0 0 3 2 1`, at the start `3 0 0 3 0 1`. Solution: `L- F+ U+ D+ B+ R- R- B+ B+ L- U+ D+ L- B+ D+ F- R- L- D+ R-`. Run `moonstone_example.py`, and `moonstone_census.cpp` for every pattern.
- **Sizes (estimate).** 13 parts: rounded cube core 32 mm, six caps, six snap pins. 62 mm across flats, 86 mm corner to corner. Cap undersides cut to 45 degrees, seam gap 1.2 mm. Each cap goes straight in along its axis. Test every outer shape, because a teardrop hid a wrong cap.
- **Biggest risk.** Play of 0.2 mm tilts a cap 0.5 degrees. Next check: sweep the real meshes with caps tilted 1 degree, then print one cap and one socket.
- **Similar.** [Keister's locking discs](https://patents.google.com/patent/US3637215), [Spin-Out](https://jaapsch.net/puzzles/spinout.htm), [WitEden Super 3x3x3](https://twistypuzzles.com/cgi-bin/puzzle.cgi?pkey=2747). Close cousin of Ribbon Cube and of the built [Moonlock](../../lab/engine/moonlock/README.md). Build one of Moonstone and Ribbon Cube.

## Clean Break

A broken heart cut like a pie into eight uneven slices. Find a crack that runs straight across, flip one half over, and mend it.

- **Block.** Slices slide round a hub. A slice lying across the cut has its tongue through both flanges, like a bolt through a hasp, so the halves cannot twist.
- **Rests on** [rotations.md](../background/rotations.md), [human.md](../background/human.md), [weave_puzzle.md](weave_puzzle.md), [twin_family.md](twin_family.md).
- **Computed.** Widths in degrees round the ring:

| Widths | Positions | Hardest | Shortest solutions | Joints that must be undone |
|---|---:|---:|---:|---:|
| 30 30 30 30 60 30 30 120 | 288 | 17 flips | 26 | 6 on the route shown, at least 5 on any |
| 30 30 30 60 30 30 60 90 | 2,400 | 20 | 90 | 5 on the route shown |
| 30 30 30 60 60 60 90 (easy) | 72 | 11 | 9 | 2 on the route shown |

- **Data.** `clean_break_profile.py` for these sets, `clean_break_census.cpp` for all others.
- **Sizes (estimate).** 13 parts: two half hubs, eight slices, axle, two clips. Pebble 88 mm wide and 32 mm thick in the middle. A flat 14 mm medallion wobbles more than twice as much. Click every 30 degrees. Each half hub ends in a round flange with two slots that line up only when the object is flat.
- **Biggest risk.** With 0.25 mm per cut face the ring may sit only 0.65 degrees off. A 0.8 mm chamfer widens that to about 2.7. Next check: sweep every legal flip with the ring 1 degree off.
- **Similar.** [Brain Ball](https://jaapsch.net/puzzles/brain.htm) (13 equal slices), [Square-1](https://en.wikipedia.org/wiki/Square-1_(puzzle)), its [one-layer relatives](https://twistypuzzles.com/cgi-bin/puzzle.cgi?pkey=6945). Uneven widths and the outline as the goal are what differ.

## Egg

A smooth egg that one flip turns jagged. Twist the pointed half, twist the blunt half, or flip one side half a turn.

- **Block.** Slices differ in width. One lying across the cut is a solid bar joining both sides.
- **Rests on** [rotations.md](../background/rotations.md), [partial_actions.md](../boards/partial_actions.md).
- **Computed by two programs** (`egg_search.cpp`, `egg_check.py`). A flip is legal in 10 to 19% of positions.

| Widths, pointed / blunt (degrees) | Positions | Hardest | Shortest solutions |
|---|---:|---:|---:|
| 60 60 120 120 / 60 60 120 120 | 1,080 | 7 turns | 8 |
| 60 60 60 180 / 60 60 120 120 | 2,520 | 11 | 8 |
| 45 45 45 45 180 / 45 90 90 135 | 12,800 | 19 | 4 |

- **Sizes (estimate).** 10 to 12 parts, 62 mm wide, 83 mm tall. Two half cores with dovetail rails, 7 to 9 slices, one 8 mm axle. 45 degree steps allow 80 width sets on the same cores.
- **Biggest risk.** 0.3 mm of play at a rail 19 mm out lifts the rim about 0.5 mm. Next check: sweep one flip with every slice at its worst tilt.
- **Similar.** Square-1, [Puck](https://jaapsch.net/puzzles/puck.htm), [Rubik's Cheese](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzRubikCheese.html), [Junior Morphegg](https://www.printables.com/model/172153-junior-morphegg-puzzle), [twisty joints for any shape](https://www.cs.columbia.edu/~cxz/publications/twisty.pdf).

## Ribbon Cube

A raised ribbon runs round a cube, but it is broken. Turn the six faces until it joins up.

- **Block.** Where the ribbon crosses an edge, one face carries it over as a 14 mm wide strap. Sharp corners of the next face hit the strap, rounded ones pass. The stop is about 6 mm deep, the strongest of the corner-and-scoop locks.
- **Rests on** [crossbar.md](../universal/crossbar.md), [handoff.md](../departure/handoff.md), [crossbar_retract.md](../universal/crossbar_retract.md).
- **Computed.** The example reaches 1,632 of 4,096 poses, average 12.8 quarter turns, at most 21, with 2.4 of six faces free. A harder one averages 20.6, at most 38. A player who only makes visible progress solves 1.2%. Of 157,875 random designs 19% had a single win. Half-turned faces shorten some designs, so keep only those where they do not (7 of 24 in one run).
- **Data.** Straps `12 8 12 0 0 8`, ribbon ends `12 12 12 9 9 9`, sharp corners `15 15 14 15 11 15`. Bit codes are decoded in `ribbon_cube_search.cpp`. Lazy play: `progress_only.cpp`.
- **Sizes (estimate).** 13 parts: 44 mm hollow core, six plates 44 mm square and 7 mm thick, six snap pins with square necks. 62 mm overall. Ribbon height is not settled.
- **Biggest risk.** Click strips take the whole twist, about 1.2% strain. Next check: a beam calculation, then a sweep.
- **Similar.** [Irreversible Cube](https://twistypuzzles.com/cgi-bin/puzzle.cgi?pkey=3964), [maze cube](https://www.randelshofer.ch/rubik/virtual_cubes/rubik/picture_cubes/maze_cube.html)*.

## Word Tower

Eight turning bars form a tower that spells a four-letter word, one letter on each side.

- **Block.** Each side has five cells. Flat cells draw the letter, scooped cells are its background. A sharp edge passes only where the neighbour shows a scoop, and all five levels must clear at once.
- **Rests on** [comb_fit.md](comb_fit.md), [crossbar.md](../universal/crossbar.md), [handoff.md](../departure/handoff.md).
- **Computed.** All 65,536 poses searched. LOVE at two settings averages 12 turns (at most 25) and 28 (at most 41). WORK to PLAY takes 21. About five of eight bars are free. A visible-progress player solves 6.4% and 2.2%. The rule held with bars 0.3 mm undersize and 0.6 mm further apart, and failed at 0.9 mm.
- **Data.** `data/word_tower_love_12.txt`, `data/word_tower_love_28.txt` and `data/word_tower_work_play_21.txt`, made by `word_tower_search.cpp` in about a second.
- **Sizes (estimate).** 10 parts, 60 x 60 x 90 mm. Bars 18 mm square, printed standing, scoops with 45 degree roofs. Gaps of 2 mm between cells are needed to read the letters. The stop is then 1.6 mm deep and a bar rocks about 16 degrees.
- **Biggest risk.** A soft stop, and a scrambled tower may not look like letters. Render all 26 letters early.
- **Similar.** [Turning tower blocks](https://www.babipur.co.uk/collections/toys-learning-puzzle-toys/products/bajo-four-towers-turning-blocks)*, [Spinning Word Puzzle](https://embed-3dwarehouse-classic.sketchup.com/model/88036e1251fc778e33d9eeb165d0d1e2/Spinning-Word-Puzzle)*.

## Elbow Room

A caged marble is handed from wheel to wheel until it reaches the way out.

- **Block.** Wheels overlap. One turns only if every neighbour shows it a bite or its mouth. A marble halfway across jams both wheels. The wall closes every other mouth. This is the rule of the built Moonlock with a cargo.
- **Rests on** [crossbar.md](../universal/crossbar.md), [rotations.md](../background/rotations.md), [handoff.md](../departure/handoff.md).
- **Computed by two programs.** Five wheels: one shortest solution, 14 moves with four hand-offs, 2,940 positions, about 8 choices each. Without the locks it takes 4. Six wheels: 15 against 6, and 6,096 positions. Single-click states are the whole puzzle: in every collision-free pose tested on a 2 degree grid, one disc of each pair was within 30 degrees of showing its bite.
- **Data.** Wheels 0 to 4 at lattice points (0,0) (1,0) (0,1) (-1,1) (1,1). Directions 0 to 5 are (1,0) (0,1) (-1,1) (-1,0) (0,-1) (1,-1). Bites `101100 101110 111000 101010 110110`, first digit the mouth. Start turned `0 5 2 1 2`. The marble enters wheel 4 from direction 2 and leaves wheel 1 in direction 0. `elbow_room_check.py` prints both solutions and holds the six-wheel board.
- **Sizes (estimate).** 8 parts and a 16 mm marble, 165 x 107 x 32 mm. Wheels 56 mm wide, 21 mm tall, overlapping 5.25 mm, roof slot 12 mm. Bite clearance 0.8 mm at 28 mm radius allows about 2 degrees of click error. Round horn tips by 1 mm.
- **Biggest risk.** The marble pinches as a rim swings in. A 0.6 mm trough in the floor holds it until about 22 degrees of tip. Next check: a 2D sweep of rim against marble.
- **Similar.** [US4754972](https://patents.google.com/patent/US4754972)*, [US5292126](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/5292126)*.

## Three's a Crowd

Three gears in a triangle can never turn. Knock out some teeth and sometimes they can. Line up three bites and the marble drops.

- **Block.** A tooth pushes the tooth in front of it. Two neighbours driven by the same gear clash where they meet, unless a gap is passing.
- **Rests on** [rotor_interface.md](../travel/rotor_interface.md), [gear_map.md](../tracks/gear_map.md), [rotations.md](../background/rotations.md).
- **Computed with real tooth outlines.** Starter: 2,750 positions, farthest 14 turns, no dead ends, random clicking about 6,400 clicks. Expert: 1,123 positions, farthest 44, of which 80 can only be solved by holding a gear between clicks. Holding gears opens shortcuts: 11 random scrambles then took 2 to 9 turns (median 4) and 2 to 11 (median 8), by a longer search that is not kept. Moves were identical for backlash 0.2 to 0.7 mm. None of 427 random kits stuck between clicks.
- **Data.** Tooth masks, in the order of `three_crowd_gears.cpp`. Starter `000101100011001 100111111111111 100101010110101`. Expert `100110101111010 100111011001111 100111010101111`. Centres 36.2 mm apart, root diameter 30.2, pressure angle 20 to 25, bite radius 8.5 centred 20.9 mm from the axle, module 2.4, 15 tooth places, gears 41 mm across and 8 mm thick.
- **Biggest risk.** Soft clicks, and a marble resting on a half-open hole. Add the marble to the contact simulation, then print three gears on a pegboard.
- **Similar.** [Illegal Gear Triangle](https://i.materialise.com/forum/t/illegal-gear-triangle-by-oskar/291), [Unstuck Gears](https://i.materialise.com/forum/t/unstuck-gears-by-oskar/3926), [Tri-Gears](https://www.puzzleforge.com/wp/?p=157)*.

## Gimbal Lock

Three rings and a centre disc hang nested in a frame at odd right angles. Make it lie flat.

- **Block.** Each axle ends in a one-sided flag that passes the wall of the ring outside it through a keyhole. An upright flag always passes. A sideways flag overlaps the slot by 2.5 mm unless that side is widened.
- **Rests on** [crossbar.md](../universal/crossbar.md), [handoff.md](../departure/handoff.md), [human.md](../background/human.md).
- **Computed.** All 256 positions reachable, 3 or 4 moves open at a time. Farthest start found: 22 turns with sturdy keyholes, 35 with three-part ones.

| Keyholes | Start, outermost ring first | Shortest | With nothing blocking | Keys | Program |
|---|---|---:|---:|---|---|
| Sturdy | 180 0 90 0 | 19 | 3 | `21:05 30:48 21:19` | `gimbal_lock_sturdy.c` |
| Three-part | 90 0 270 0 | 28 | 2 | `1:0641 1:0114 0:4140` | `gimbal_lock_fine.c` |

- **Key codes** are decoded in `comp()` of each program. Angles are relative to the ring outside. Only the sturdy slots had the flag swept (`gimbal_lock_keyhole.py`).
- **Sizes (estimate).** One print, already solved. Outer radii 61, 51, 41, 31 and 21 mm, 17 mm tall, gaps 0.45 mm, axles 5 to 6 mm, flag 5.5 long and 3.2 thick. The 31 mm ring needs 0.3 mm more keyhole depth or a rounded flag.
- **Biggest risk.** Flags printed inside their keyholes may fuse. Check every gap flat, then look for islands in a slicer.
- **Similar.** [Gimbal Fidget](https://makerworld.com/models/3240371), [US5286026](https://patents.google.com/patent/US5286026), [US4826171](https://patents.google.com/patent/US4826171), [US3970314](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/3970314)*.

## Hourglass

Flip it and three bars crash down and lock wheels. Twist the free wheels. Get the marble to the bottom.

- **Block.** A bar falls until a tooth lands on solid rim. A wheel turns until a tooth standing in a notch meets its wall. Bars never touch each other, so a flip has one outcome.
- **Rests on** [crossbar.md](../universal/crossbar.md), [tilt_depth.md](../tilt/tilt_depth.md), [handoff.md](../departure/handoff.md). The proof in [crossbar_retract.md](../universal/crossbar_retract.md#wheels-as-well-as-sliders) covers wheels turned one at a time, but not flips.
- **Computed by two programs.** 14 moves (6 flips, 8 twists), no dead ends, 5 moves home, 2.4 of 3 wheels free. The minimum stays 14 if the toy is laid on its side, if a wheel is spun past a notch faster than a bar falls, or if wheels can rest between clicks. Resting between clicks and fast spins together cut it to 11 (one program, `hourglass_half.py`), so the wheels need a detent that never rests halfway. Without any one bar: 8, 6 or 10. Aimless 1,868. Positions: 4,276 with plain hands. If a fast twist may skip a notch, the search counts 14,372 and the checker 14,972, because they model fast hands a little differently. Nudging each bar separately would allow 11, and 5 on an earlier board, so the generator must test that.
- **Data.** 9 clicks a turn. Rims `u-uuuuuu- u-uu-uu-- uu-uuuu-u` (u = notch). Bars `T.T.T....TT TT....TT..T .T.TTT....T` (T = tooth). Holes at `2 2 7`. Programs `hourglass_search.c`, `hourglass_check.py`. In the checker wheels are 6 mm thick every 26 mm, teeth 5 mm tall on a 6.5 mm raster, bar travel 13 mm.
- **Sizes (estimate).** 13 parts and a 16 mm marble. 90 mm across, 106 mm tall, wheels 72 mm.
- **Biggest risk.** A bar that sticks makes flips random. Next check: drop one bar in its housing at friction 0.2 to 0.5 and every tilt.
- **Similar.** [US4822049](https://patents.google.com/patent/US4822049), [US2181116](https://patents.google.com/patent/US2181116), [US5944311](https://patents.google.com/patent/US5944311). US4357016 is moved by hand.

## Peppermill

Twist the waist, turn it over, hear it all fall. Sort the shafts. A classic made procedural, not an invention.

- **Block.** A barrel lying across the waist stops the twist. Each shaft falls on its own, so order cannot matter. There is always one barrel too many, and it pushes another out of the far end.
- **Rests on** [three_clocks.md](../travel/three_clocks.md), [crossbar_retract.md](../universal/crossbar_retract.md).
- **Computed.**

| Shafts x barrels each | Positions | Hardest | Average |
|---|---:|---:|---:|
| 3 x 3 | 33,600 | 15 turn-overs | 10 |
| 4 x 3 | 9.6 million | 16 | 12 |
| 5 x 3 | 5.4 billion | 18 | 14 |

- Held level, with every shaft lined up by hand, 3 x 3 falls in at most 4 twists. Of 17 uneven layouts 16 had no dead end, but they were shallower (5 to 12). Keep exactly one spare barrel: with two on even shafts the scrambles tried could not be sorted. Programs `peppermill_even.cpp` (counts up to symmetry, so 980 for 3 x 3) and `peppermill_uneven.cpp`.
- **Sizes (estimate).** 17 parts for four shafts. Drums 45 mm across and 50 mm tall, 13 barrels 15 x 15 mm, click ring, centre bolt. The pile must end 0.3 to 0.7 mm below the rim, with 1.2 mm chamfers.
- **Biggest risk.** Three barrels' size errors add up at the waist. Next check: a tolerance sweep, then a drop simulation of one shaft.
- **Similar.** [Atomic Chaos or Kaos](https://www.jaapsch.net/puzzles/chaos.htm), patent [US5176382](https://patents.google.com/patent/US5176382).

## Flipside

A marble maze with a second maze on its back. Its bridges tip as you cross, and both sides share them.

- **Block.** The raised end of a bridge stands 7.5 mm proud under a bar in the lid, leaving 10 mm for a 16 mm marble. Low on one side is high on the other.
- **Rests on** [reconfiguration.md](../background/reconfiguration.md), [handoff.md](../departure/handoff.md). Each bridge is an antiparallel 2-toggle, [PSPACE-complete in general](https://erikdemaine.org/papers/Toggles_FUN2018/paper.pdf).
- **Computed by two programs.** Four bridges: all 288 positions can be solved, the 16 bridge settings are 16 puzzles from 2 to 24 crossings, the longest with about 15 turn-overs. Aimless about 4,300 crossings. Three bridges give 14.
- **Simulated in 2D.** With a 5 mm step the marble walked through. With 7.5 mm and bridges 34 to 40 mm long the right way worked at every tilt from 15 to 60 degrees, and the wrong way failed in all 14 attitudes tried.
- **Data.** Landings 0 to 8 row by row. For each, the lane to the right, then the lane down: `aABAbBcAd*BA`. Lower case is a bridge, A or B is open on that face only, `*` on both. Holes at 0, 2, 4, 6. Start at 0 on face A with each bridge low at its first landing. Cup at 8 on face B. Programs `flipside_search.cpp`, `flipside_check.py`.
- **Sizes (estimate).** 8 parts and a 16 mm marble, 130 mm square, 52 mm thick. Each hole needs a wedge opposite, so the marble lands beside it.
- **Biggest risk.** Bulk, and a lid height good to 0.3 mm. Next check: sweep the marble through every doorway of the mesh.
- **Similar.** [Switched Maze](https://www.shapeways.com/model/504723/switched-maze.html), [hysteresis mazes](https://clickmazes.com/hk/new-hk.htm).

## Comeback

A wheel that always rolls back to the same side, until its six weights are in the one order that lets it rest anywhere.

- **Block.** Six weights slide round a ring of bays with one empty bay and one lay-by. Only a neighbour can move into the empty bay.
- **Rests on** [embodiments.md](../background/embodiments.md), Wilson's theorem on sliding puzzles, and a result on [equiangular polygons](https://research.tue.nl/nl/publications/nothing-new-about-equiangular-polygons/): weights 1 to n round a regular ring balance only if n has two different prime factors.
- **Computed.** Of the 924 sets of six from 1 to 12, 140 have one answer and its mirror image, and all 140 use the lay-by. 5,040 positions, all reachable, two balance, farthest 49 slides. With mass error 0.5% and play 0.2 mm the answer rests anywhere 100% of the time and the nearest wrong order 0.8%. At 1% and 0.4 mm that is 91% and 7%.
- **Data.** Weights 3 7 9 10 11 12 units of 1.7 g, each counted whole with its foot. Bays 30 mm from the axle on a triangular grid, so the pull is 0, 1, 1.7, 2 steps and never nearly nothing. Answer round the ring: empty, 3, 7, 12, 11, 9, with the 10 in the lay-by between the empty bay and the 3. Programs `comeback_count.py`, `comeback_noise.py`.
- **Sizes (estimate).** 8 parts. Wheel 134 mm across and 50 mm wide, 75 g. Towers 8 to 43 mm tall on 24 mm feet.
- **Biggest risk.** One step pulls 51 g mm against a rolling drag of about 33 g mm, if the drag arm is 0.2 mm, which is a guess to measure. It needs a hard table.
- **Similar.** [Egg of Columbus](https://en.wikipedia.org/wiki/Egg_of_Columbus_(mechanical_puzzle)), [US4489944](https://patents.google.com/patent/US4489944).

## Somersault

A six-legged jack sits in a ring over a board of pits. Push the ring and the jack somersaults into the next pit. Land the short leg in the shallow pit at the edge and the ring slides off.

- **Block.** A leg too long for a pit stops the ring after 15 to 19 of its 30 mm. The ridge between pits sits between two legs like a gear tooth. Shut lanes have no groove. One lap round four pits turns the jack a third of a turn.
- **Rests on** [rolling_mission.md](rolling_mission.md), [physics.md](../background/physics.md) (Four Corners), [comb_fit.md](comb_fit.md), [human.md](../background/human.md).
- **Computed.** 35,618 random 3D crossings never broke the rule.

| Board | Positions | Rolls from the pit beside the door | Of which lead away | Aimless |
|---|---:|---:|---:|---:|
| 3 x 3 starter | 49 | 13 | 6 | 61 |
| 3 x 3 longest | 44 | 19 | 9 | 95 |
| 4 x 4, two special legs | 282 (farthest 44) | 41 | 20 | 599 |

- **Data.** Pits numbered from the bottom left, row by row, bottom row first. `r` takes only the short leg, `m` the middle or short one, `.` any.
  - Starter `. r . / . . . / . . .`, lane 1-4 shut, door at 1. Start pit 2, short leg east. Route 2 5 4 7 6 3 4 5 8 7 4 5 2 1.
  - Longest `. r r / . . . / . . .`, lanes 1-2 and 4-5 shut, door at 2. Start pit 5, short leg up. Route 5 8 7 4 3 6 7 4 1 0 3 6 7 4 3 6 7 8 5 2.
  - 4 x 4 `. m r m / m . . . / . . . . / m . . .`, lanes 2-3, 3-7, 4-5, 9-10, 10-11 shut, door at 2. Start pit 6, short leg north, middle leg up. Route 6 5 9 13 12 8 9 13 12 8 9 5 6 10 14 13 9 8 4 0 1 5 6 10 14 13 9 8 12 13 14 10 6 5 9 8 12 13 14 10 6 2.
  - Heights from the axle: board top -7 mm, pit floors -23.6, -20.6, -17.6. Each pit is two crossed slots 8.6 wide, pitch 30. Ridges 3 wide on top, growing 0.18 mm a side per mm of depth. Legs 6 thick and 23, 20 or 17 long. Posts stop 3.5 mm from the leg lines. Feet at (±9.5, ±9.5), neck 4.4, foot about 7.5. Ball 14, ring 58 across. Programs `somersault_search.cpp`, `somersault_check.py`.
- **Biggest risk.** The jack can rest 12 degrees off upright and catch a side slot. Flare the mouths and click into dimples on the ball. Rerun the 3D test with friction 0.3 to 0.4.
- **Similar.** [Crossteaser](https://www.jaapsch.net/puzzles/crosstsr.htm), [O'Gear](https://www.puzzlemad.co.uk/2014/08/cast-ogear-and-bonus-gift.html), [rolling-cube puzzles](https://erikdemaine.org/papers/DiceRolling_CCCG2007/).

## About Face

A bar with a fat end and a thin end walks in a plate of curved slots. Get each foot over its own hole and lift it out. Two parts, no assembly, the safest print in this note.

- **Block.** Every slot is an arc whose radius is the bar's length. One foot stands while the other swings, or both slide. Lips hold the cone feet down except at matching holes.
- **Rests on** [rotations.md](../background/rotations.md), [rolling_mission.md](rolling_mission.md), [handoff.md](../departure/handoff.md).
- **Computed.** 72 standing places, 2.6 choices each. From the IN holes the exit is 5 moves away the wrong way round and 37 the right way. From "wrong way round on OUT" it is 41, aimless 575. Of twelve independent loops eleven change nothing and one turns the bar round. The move list is the same for any play from 0.05 to 0.8 mm. 62 million random nudges on two boards found nothing outside it.
- **Data.** Nodes on a 38 mm triangular grid, numbered for q from -2 to 2, then r from -2 to 2, with |q + r| at most 2, at 38 x (q + r/2, 0.866 r) mm. OUT is nodes 12 (big) and 7 (small), IN is 4 (big) and 3 (small). Slots as from-to/centre: 0-4/1, 0-1/4, 1-5/4, 2-6/5, 3-8/7, 4-9/5, 4-1/5, 5-2/1, 7-12/8, 7-8/12, 7-3/8, 8-13/12, 10-11/6, 10-6/5, 12-16/13, 13-9/8, 14-18/17, 15-11/10, 17-18/14, 17-14/13, 18-15/14. Board 156 mm across flats, 8 thick. Slots 5.7 wide, spreading at 45 degrees to 12.7. Feet 12 and 10 on 5 mm necks. Smallest island stands on 184 square mm. Program `about_face_search.cpp`. Its search is timed, so another computer may find another board.
- **Biggest risk.** Binding when both feet slide but the finger pushes one end. Next check: a push simulation at friction 0.3, then print four slots.
- **Similar.** [US1635022](https://patents.google.com/patent/US1635022) (1927), [Tandem Maze Too](https://i.materialise.com/forum/t/tandem-maze-too-by-oskar/3658).

## Two-Step

The same walking bar with another goal: a bar-shaped nest two swings away. Build this or About Face. The best version may be About Face's body with these nests.

- **Rests on** [two_cells.md](two_cells.md), [motion.md](../background/motion.md), [crossbar_retract.md](../universal/crossbar_retract.md).
- **Computed.** 84 placements, all reachable. 35 moves by the step rule, 34 in a full-motion check with the real grooves. 17 real choices, aimless 240. A first model that moved one foot at a time said 73 and was wrong.
- **Data.** Places (q, r) on a triangular grid, 28 mm apart, |q|, |r|, |q + r| at most 2. Start on (1,0) (0,1), finish on (-1,1) (0,1). Grooves as centre: from to. (-2,0): (-1,-1) (-1,0). (-1,-1): (-1,0) (-2,0). (-1,0): (-2,1) (-2,0). (-1,0): (-2,0) (-1,-1). (-1,1): (-2,2) (-2,1). (-1,1): (-2,1) (-1,0). (-1,2): (-2,2) (-1,1). (0,-2): (1,-2) (0,-1). (0,-1): (-1,-1) (0,-2). (0,0): (1,0) (0,1). (0,0): (1,-1) (1,0). (0,1): (-1,1) (0,0). (0,2): (-1,2) (0,1). (1,-1): (0,0) (0,-1). (1,0): (2,-1) (2,0). (1,1): (0,2) (0,1). (1,2): (0,2) (1,1). (2,-3): (2,-2) (1,-2). (2,-1): (1,0) (1,-1). (2,1): (1,1) (2,0). (3,-2): (2,-1) (2,-2). Program `two_step_search.cpp`.
- **Sizes (estimate).** 6 parts, board 134 x 119 mm, nests 3 mm deep.
- **Biggest risk.** In 23 of the 35 moves both feet slide. Push one end along the whole route at friction 0.3.
- **Similar.** [Tandem Maze](https://i.materialise.com/forum/t/tandem-maze-replica-by-oskar/3653), [US596633](https://patents.google.com/patent/US596633) (1898).

## Turncoat

A brick of twelve hinged cubes covered in studs. Refold it into the same brick with every stud hidden inside.

- **Block.** Cubes block cubes, and a stud that meets anything but its own pit holds the joint 3 mm open.
- **Rests on** [false_twin.md](false_twin.md), [packing.md](../background/packing.md), [folding.md](../background/folding.md), [human.md](../background/human.md).
- **Computed.** Of 177,147 hinge settings exactly two are bricks, one rough and one smooth. Six to eleven fall one cube short. Turning every hinge over fails: 3 or 4 of 11 stay as they were. The route takes 16 to 18 quarter swings. All four chains solve with the two-pivot hinge, studs and chamfers swept, even at 0.05 mm of clearance. A 48 second search kept 35 of 1,494,749 chains. In another run 1 of 41 could not be folded from rough to smooth, so keep that test.
- **Data.** Cells are x + 2(y + 2z) in the 2 x 2 x 3 brick. For each hinge let n be the axis joining the cubes (x = 0, y = 1, z = 2). Digits 0 and 2 put the hinge line along axis n + 1, 1 and 3 along n + 2, modulo 3. Digits 0 and 1 use the edge on the positive side of the remaining axis, 2 and 3 the negative. In the goal 0 is shut and 2 is flipped half a turn.

| Cells along the chain | Hinges | Goal |
|---|---|---|
| 4 8 10 11 9 5 1 3 7 6 2 0 | 11110130113 | 02220220202 |
| 2 3 7 11 9 5 1 0 4 8 10 6 | 22111222312 | 20220220220 |
| 5 9 11 7 3 2 6 10 8 4 0 1 | 01012321222 | 02202202202 |
| 6 10 8 4 0 1 5 9 11 7 3 2 | 31322211122 | 02202202202 |

- Each chain has at least 156 flat layouts with no stud facing the bed. Programs `turncoat_check.c`, `turncoat_swing.c`.
- **Sizes (estimate).** One print, no assembly, flat as 3 x 4 or 2 x 6 cubes. Cubes 26 mm, chamfers 3.5. Links 9 mm wide with two cone pivots 7 mm apart, 3.5 mm in from both faces, gaps 0.35. Studs 3 mm tall, 45 degrees, 8 mm base, pits 0.3 larger. Brick 52 x 52 x 78 mm, plus a box it fits only when smooth. The swing test used 24 mm cubes and 11 mm stud bases, so repeat it at the final size.
- **Biggest risk.** Play adding up over eleven links. Strength by hand sum: 350 N in straight pull but only 1.5 N m of twist. Print a two-cube twist test first.
- **Similar.** [Storer's Hinged Cubes](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzHingedCubes.html), whose [patent](https://patents.google.com/patent/US8393623B2/en) may be in force, [VERSO](https://makerworld.com/en/models/3356034-verso-parametric-folding-cube), [infinity cube](https://www.wikiwand.com/en/articles/Infinity_cube).

## Overhand

A snake of twelve elbows on an elastic cord. Plug its head into its tail. The ring only ever closes as a trefoil knot.

- **Block.** Turn everything beyond one joint by half a turn. Bars block bars. At any other angle a 2 mm ridge stands proud and springs on.
- **Rests on** [topology.md](../background/topology.md), [packing.md](../background/packing.md), [rolling_mission.md](rolling_mission.md), [folding.md](../background/folding.md).
- **Computed.** 2,048 shapes, 1,972 avoid themselves and all those can be reached. Exactly two close, the left and right trefoil. The nearest wrong shape misses by 36 mm. Eight joints must turn from the longest zigzag, and about 1 order in 700 to 900 works. Lift 2.25 mm at every joint and 5.4 mm of straight travel into the bite were modelled, with round bars and plain corners. The 16-arm search stopped after 5,000 shapes, so it is only partly checked.
- **Data.** Sign, axis, length in 9 mm units. Joints sit mid-arm. Bars at most 17.1 mm corner to corner.

| Arms | Chain | Hardest |
|---|---|---:|
| 8 | +x5 +y5 +z3 -y2 -x3 -z3 -x2 -y3 | 5 |
| 10 | -x5 +y5 +x3 -z2 +x4 -y2 +z5 -x2 -z3 -y3 | 6 |
| 12, trefoil | -z6 +x2 -y4 +z4 +y7 -z2 -x5 -y5 +x7 +y2 +z4 -x4 | 12 |
| 16, trefoil | +x5 +y2 +z4 -x4 -z6 +x2 -y4 +z4 +y9 -z2 -x6 -y4 +z3 -y3 +x3 -z3 | |

- **Ring to avoid:** -z6 +x3 -y4 +z4 +y6 -z2 -x6 -y4 +x8 +y2 +z4 -x5. It locks when joints lift 1.8 mm. Program `overhand.c`.
- **Sizes (estimate).** Octagonal bar 15.8 mm across flats, each elbow printed lying flat, 60 cm of 2.5 mm elastic in a 4 mm bore. Ring about 80 mm across.
- **Biggest risk.** Joints must lift to turn. Sweep the real elbows, then print three to judge the click.
- **Similar.** [Trefoils from a Rubik's Snake](https://medcraveonline.com/IRATJ/shortest-paths-of-trefoil-knot-designs-using-rubikrsquos-snakes.html)*, [snake cubes](https://www.jaapsch.net/puzzles/snakecube.htm), [twelve sticks are the minimum](https://arxiv.org/pdf/1512.03582), [Elastic Knot Puzzle](https://www.instructables.com/The-Elastic-Knot-Puzzle)*.
