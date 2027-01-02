# 05 Interlock: three-dimensional assembly

**My bet: NO LAST PIECE.** Nothing has been printed yet. "Play" means the gap per side between printed parts. All numbers come from small programs in `/home/user/swarm/scratch/interlock/`: `outlines.cpp` and `order_final.py` (1), `snug_ladder.cpp` and `snug_fit.py` (2), `stopper_flush.cpp` and `stopper_turn.cpp` (3).

## 1. NO LAST PIECE

*A chunky three-piece heart jigsaw. Any two join perfectly; the third never goes in.*

**First ten seconds.** You see three thick shards, plainly a broken heart. You slide two together, bring up the third, and it stops dead.

**Goal and win.** One whole heart, every seam closed. To reset, pull any two pieces apart and all three open like a flower.

**Parts.** Three pieces, 92 x 84 x 14 mm together. Each has an 8 mm layer with tabs and a plain 6 mm layer that roofs its neighbours' tabs. Print tabs down: 10 mm bridges, no supports, nothing to assemble. Every seam has a tab from each side under the other's roof, so nothing lifts out.

**Moves.** Slide the pieces on a table. A seam's tabs point along the line between its two pieces' centres. One piece entering alone would have to follow two tab directions at once, so the tab sides stop it. When all three close together, every tab runs straight.

**Insight and depth.** There is no last piece. With five or six pieces this becomes a readable rule. Where three pieces meet, two parallel tab directions mean the piece they share goes in last; three different ones mean all three go in together. In a typical five-piece puzzle all 8 touching pairs join, 1 is a right start, and 5 of 43 partial builds can be finished. Searching every partial build proves solvability and measures difficulty: pieces, how many move at once, share of dead ends. The seed changes outline (heart, cat, star, initials), cut and tab directions.

**Repo theory.** `packing.md`: plain convex cells always let some group slide out (site separation lemma), so tabs must do the locking. `false_twin.md`: fitting is not getting there; here a perfect pair can be a wrong start. `cage_tolerance.md`: test a lock with loose parts.

**Prior art.** All-at-once assembly is old: [Coffin](https://puzzleworld.org/PuzzlingWorld/chap12.htm) (not opened), [Bell 2024](https://archive.bridgesmathart.org/2024/bridges2024-187.html), the four-piece [Almost Impossible Heart](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzAlmostImpossibleHeart.html). Closest is a [SIGGRAPH 2026 generator](https://sutd-cgl.github.io/supp/Publication/projects/2026-SIGGRAPH-CoordinateMotion/index.html) for 3D shapes (paper not read). I found no flat jigsaw ordered by tab angles, but searched too little to claim a first.

**Biggest risk.** Loose plastic letting a piece sneak in. At 0.35 mm play, for a heart, cat head and star, all three close freely together while each alone stays trapped, even tilted (under 2 mm of movement against 8 mm tabs; a random search, not a proof). One piece may run 2.4 mm ahead at first contact, so hands should manage. In a simplified flat model of bigger sets, looseness rescued a dead end in 19 of 66 four-piece puzzles, 1 of 129 five-piece and 0 of 74 six-piece, so the generator should run that cheap check every time.

**Scores.** Face 10, hardware 10, win 10, feel 9, reset 9, depth 7 (5 with three pieces), procedural 8, printable 10.

## 2. SNUG

*Three faces have slipped off a cube. Slide them back until it is a perfect cube.*

**First ten seconds.** A solid block has three faces sticking out by 21 mm. One pushes in, the next jams. A window in each face shows why: a dot caught in a small maze.

**Goal and win.** A plain 72 mm cube with no lip under your thumb. All faces fully out is the start, so playing is also scrambling.

**Parts (10).** One 60 mm core, three 12 mm face plates, three headed pins, three keys (a headed bar with two round pegs). Plates print inner side down, so each maze is a slotted floor on the bed under an open window; core on its base, keys on their heads, pins lying down, no supports. Assemble it solved: lay each plate on the core, press its key straight in through the plate's straight slot, then press a pin through each maze's home corner into the edge of the next plate. Heads are wider than slots, so everything stays captive.

**Moves.** Each plate slides only along its key. Moving it drags its maze past one pin and its own pin through another maze. Either pin hitting a slot wall stops it.

**Insight and depth.** Nearly closed is a trap. Each plate has 4 stops: 64 positions, all searched. The seed draws the mazes. Asked for 8, 14, 20, 28 and 36 clicks, the generator found 9, 15, 21, 29 and 35. In the 21-click one, every position on the single shortest route offers another way to go. It gets within 2 clicks of closed, then must be reopened by 6 of its 9 steps. Random play averages about 560 clicks. Difficulty = clicks, forced reopening, wrong turnings.

**Repo theory.** `crossbar.md`: every pair of sliders can carry its own rule as local relief (proved for two crossing families; a closed triangle of three is my extension). `handoff.md`: mechanisms force each other to reset, felt as a face you must push back out. `human.md`: forced setback measures difficulty.

**Prior art.** Not a new mechanism: [Winter's patent](https://patents.google.com/patent/US6241248) (studs in channels, no frame, a captive variant), [Schaefer's Maze Burr](https://allardspuzzlingtimes.blogspot.com/2011/06/cocobolo-maze-burr.html), [Oskar's Cube](https://demonstrations.wolfram.com/MazesOnACubeGivenBySixViews/) (not opened). Mine is the captive three-face form and its generator, merging FLUSH and TRAPDOOR without frame or marble.

**Biggest risk.** Rattle, which would spoil "flush". A small linear program gives a closed worst case of 0.6 to 1.0 mm sideways and 0.4 to 0.8 mm of lift. A 1 mm voxel test found no overlap in any position. Friction and click feel need a print. The mazes sit 9 mm deep, so seeing all of one means tilting the cube.

**Scores.** Face 8, hardware 10, win 9, feel 8, reset 10, depth 9, procedural 10, printable 8.

## 3. STOPPER

*Four chunky blocks and a box with a ragged hole. Get them all in so the last one seals the hole flush.*

**First ten seconds.** You see an odd-shaped hole and blocks that clearly belong inside. One matches the hole, so you save it for last. That may be the mistake.

**Goal and win.** The hole is gone and the top is flat under your palm. Turn the box over and the last block drops out, ready for the next game.

**Parts (6).** A box about 55 x 55 x 67 mm on a 16 mm grid, a floor plate, and four blocks of 4 to 9 cells. Print the box hole side down, so its thick rim sits on the bed. The floor is pressed into the open bottom for good. The generator keeps only blocks that can stand with every cell supported, so nothing needs supports.

**Moves.** Lower blocks through the hole, then slide them sideways under the rim. The rim is a full 16 mm deep, so only the right outline passes. Walls and other blocks stop everything else.

**Insight and depth.** Having room is not the same as having a way in. In the best finds, 22 to 99 finished arrangements exist on paper and exactly one can be assembled, in 6 or 7 slides. Two or three of the four blocks could each plug the hole. The search tested 9,343 four-block sets and kept 175, which need 2 to 8 slides. The seed changes blocks and hole. Difficulty = slides, impossible arrangements, plausible stoppers and number of blocks.

**Repo theory.** `false_twin.md` opens with "Can four copies fill a box? Can they get there?", and here that is the whole game. `packing.md` separates endpoint tests from insertion tests, and the generator works the same way: list every fit, then prove which one has a route.

**Prior art.** A busy genre: [Pack 3](https://cubicdissection.com/collections/packing-puzzles/products/pack-3), [Yamamoto's packing puzzles](https://puzzlemad.co.uk/2019/05/osanoris-packing-heaven-and-hell.html) and [Wishing Well](https://puzzlemaster.ca/browse/wood/13992-wishing-well/quicklook), found by search and mostly not opened. [BurrTools](https://burrtools.sourceforge.net/gui-doc/ConceptsandDefinitions.html) already solves such puzzles. I would claim only the generator.

**Biggest risk.** Turning a block inside the box could open a shortcut. I re-solved 19 puzzles (8 with three blocks, 11 with four) with quarter turns allowed, and each still had exactly one way in. Tilted in-between moves are unchecked; a random motion search on the chosen design is the cheap test.

**Scores.** Face 10, hardware 10, win 10, feel 7, reset 8, depth 8, procedural 10, printable 9.

## Killed ideas

- **SNUG as three bars with no core:** wobbled 1.3 to 1.9 mm when closed and hid its mazes in 30 mm wells; the face version replaced it.
- **Inside Out** (a knobbly brick that rebuilds smooth): in 162 packings at most 2 of 6 sides turned knobbly.
- **Pierced Heart** (an arrow through sliding heart halves): up to 42 moves, but never more than 8 mm of retreat, so a corridor.
- **Twin Halves** (a heart from two identical halves): 4 slides solid, 9 with hidden voids, all one staircase.
- **Pearl** (four identical pieces round a marble): one trick, and the seed changes nothing.
- **Ship in a Bottle:** poking parts through a cage is fiddly.
- **Hatch** (a beak in an eggshell crack): LANTERN with a mascot and hard curved shells.
- **Breathing Cube** (toothed faces that turn): only 4,096 settings to match, too close to Crossgrain.
- **Ouroboros** (a chain that bites its tail): belongs with the folding ideas.
- **Lean on Me** (planks that hold each other up): the cardboard-box-flap trick, with only two orders.
- **Hollow Heart** (the same pieces fill a heart or its surround): pleasant, but flat and needs two trays.
- **Three Cubes Make One** (3, 4, 5 into 6): beautiful, but one fixed puzzle.
- **Puzzle ring:** the bands need supports and the motion is hard to prove.
- **Parity Box** (Slothouber-Graatsma): a great known insight that every seed repeats.
- **Kumiki animal or broken vase:** lovely to look at, trial and error to build.
- **Nested gimbal rings:** in my version the rings barely affect each other.
- **Three Shadows** (one block, three holes): the goal needs explaining.
- **Screw-together heart:** feels great, but there is no puzzle.
- **Three sliding shards on a base:** same position graph as SNUG with more parts.
- **Suitcase** (fit one more block): merged into STOPPER.
- **Lid That Won't Close:** Ferry in 3D, with hidden blocks that are fiddly to poke.
- **Two-piece pyramid style solids:** the pieces do not show what to build.
