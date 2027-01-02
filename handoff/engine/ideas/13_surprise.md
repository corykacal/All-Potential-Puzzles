# 13 · Theorems you can feel

Nothing here has been printed. Counts come from small programs in `/home/user/swarm/scratch/surprise/`. Sizes, friction and feel are design estimates.

| Score, 1 to 10 | Face value | Hardware | Win | Feel | Reset | Depth | Seeds | Print |
|---|---|---|---|---|---|---|---|---|
| **ROUND THE BLOCK** | 8 | 10 | 9 | 8 | 10 | 8 | 9 | 9 |
| **ALL RISE** | 9 | 10 | 10 | 8 | 9 | 8 | 10 | 9 |
| **COMEBACK** | 7 | 9 | 8 | 9 | 10 | 8 | 9 | 7 |

My bet is ROUND THE BLOCK.

## 1. ROUND THE BLOCK

**Half-moons can only turn round the block they lean on. Sort them into two whole flowers.**

**First ten seconds.** Eight half-moons lie in the streets between four square blocks. You push one. It slides along its block, reaches the corner and swings round it like a door. You try to turn it the other way and it jams.

**Goal and win.** Two blocks are home, one ridged on top, one plain. Four half-moons are ridged, four plain. A home block with its own four moons is a complete round flower, and the relief runs on from block to petals. Playing on scrambles it.

**Parts (10).**
- Board, 122 mm square, printed flat. Blocks 32 mm, streets 16 mm. Every wall leans out 1.6 mm at 45 degrees as a lip.
- Eight half-moons, 15.2 mm radius, printed base down, edges bevelled to match, finger knob on top.
- One stepped plug.

Push the moons up from below, knob first, through a D-shaped hole in an outer street, then glue in the plug. The D makes each one face its block. Even at a crossing, nothing over 14.6 mm in radius can rise between the lips.

**Moves and what blocks them.** Slide straight on, or swing round a corner of the block you lean on. You may stop halfway, nose in a crossing. I searched every position and angle of one moon at a corner, a T and a crossing. The wrong turn stops after 2 degrees at a corner and 11 at a T, and opens only if the moon loses over 3 mm of radius. Print tolerance cannot break the rule.

**Insight and depth.** Going round keeps your block. Only going straight changes it. The deeper trick is to lean half out into a crossing. That frees half your street, and a full flower can turn round its block with no empty street at all (6 moves for a quarter turn).

| 2 x 2 blocks, 8 moons (a move is one moon, slid any distance) | Positions | Farthest start | Average |
|---|---|---|---|
| All alike | 3,649 | 9 moves | 5.2 |
| Two kinds | 255,430 | 11 | 7.9 |
| Two kinds, one street shut | 98,560 | 12 | 8.9 |
| Two kinds, two shut | 31,920 | 13 to 16 | 9.6 to 11.1 |
| Two kinds, three shut | 7,840 | 19 | 12.9 |
| Two kinds, four shut, so no street is empty | 1,120 | 26 | 17.5 |
| Every petal has its own place | 147,127,680 | at most 15 | |

Every seating on every one of these boards is reachable, so no spill or refill can spoil it, unlike a Rubik's Cube. Seeds change the start, the shut streets and the markings. Difficulty is the distance of the start.

**Theory.** The half-disc is the simplest [moving sofa](https://en.wikipedia.org/wiki/Moving_sofa_problem): it fills a corridor and still turns the corner. Wilson's theorem on sliding puzzles, [extended to tiles that turn](https://www.ms.uky.edu/~dhje223/Puzzle.pdf). Repo: `rotations.md`, `algebra.md`.

**Prior art.** I found no sliding puzzle with half-disc pieces, and [Rob's sliding page](https://robspuzzlepage.com/sliding.htm) describes none. Relatives: [no-left-turn mazes](https://www.clickmazes.com/noleft/new-noleft.htm), [printed sofa demos](https://3dprint.com/168718/moving-sofa-problem-3d-printing/), and petal-sorting phone games such as [Bloom Sort](https://apps.apple.com/us/app/bloom-sort/id6472342841), which suggest the goal reads.

**Biggest risk.** A moon sticking at a corner, or tipping out from under a lip. Check: repeat the search at one crossing with tilt added, and test one-finger pushes at friction 0.4. Then print one crossing and one moon.

## 2. ALL RISE

**Three knobs ride one bar, each in its own little maze. Nobody goes up unless everybody can.**

**First ten seconds.** Three small mazes sit side by side, open at the top, with a bar across them and a knob in each. You push the bar up. It clicks up a few levels and stops dead, because one knob is under a ceiling. You nudge that knob along and the bar moves again.

**Goal and win.** Lift the bar off the top. It comes away in your hand, knobs and all. Taking it back down to the foot is the next puzzle.

**Parts (9).**
- Plate, about 124 x 110 x 8 mm, grooves up (5.8 mm wide, 4 mm deep, 8 mm pitch), side edges bevelled.
- Bar, front face down, a slot per knob, two 50 mm legs hooking round the plate's edges.
- Three stems (5 mm pin, 9 mm coned collar), pin down. Three press-on heads. Foot strip.

Push the stems through the bar from behind and press on the heads. Slide the bar onto the plate from below, then glue on the foot. Collars trap the stems, hooks hold the bar, and only the top is open. A sprung finger clicks at each level.

**Moves and what blocks them.** The bar moves one level if every pin has open groove. A knob slides sideways only where its groove runs across. One pin against one wall stops everything.

**Insight and depth.** Alone, each knob on the 3-knob plate needs one dog-leg: up, down, up. Together they need 14 changes of direction, because every detour drags the others down. The trick is to park a knob in a long open shaft while the others make their detours.

| Plate | Bar steps | Changes of direction | Joint positions |
|---|---|---|---|
| 2 knobs | 29 | 12 | 74 |
| 3 knobs | 49 | 14 | 230 |
| 4 knobs | 72 | 24 | 191 |

The 3-knob route has 18 real choices, and 64 positions are dead ends. Seeds change mazes, knobs and levels, and hill climbing found that plate in 18 seconds. A second solver agreed on the larger two.

**Theory.** The mountain climbers' theorem: climbers can always reach the top while staying level, if someone will go down. `height_bounds.md` proves it for tracks that do not branch, and `embodiments.md` bounds how crooked the bar may sit. This would build item 45 in `manifestations.md`.

**Prior art.** William Hu's [Simultaneous Maze](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSimultaneousMaze.html) (2014, 42 made) is close: an acrylic maze is worked past three keys at once, partly out of sight. Here everything is visible and every seed is measured. See also [Dual Maze](https://cubicdissection.com/products/dual-maze).

**Biggest risk.** The wide bar jams when pushed at one end. A drawer estimate says it binds beyond 62 mm from the middle at friction 0.4, about where the bar ends. Check: a friction calculation on the real outline. Longer legs are cheap.

## 3. COMEBACK

**A wheel that always rolls back to the same side, until its six weights are in the one order that lets it rest anywhere.**

**First ten seconds.** You stand the wheel on a table and let go. It rolls back, swings and stops with the same side down. Inside, six weights, short to tall, click from bay to bay round a ring with one empty bay and one lay-by.

**Goal and win.** Stop it coming back. Solved, it stays at any angle and rolls away straight. Sliding scrambles it again. The win is not fuzzy: the bays lie on a triangular grid and the weights are whole units, so the pull is 0, 1, 1.7, 2 steps and so on, never nearly nothing.

**Parts (8).**
- Wheel, 134 mm across and 50 mm wide, printed open side up, 45 degree lips round the channels.
- Six weights, 24 mm feet, towers 8 to 43 mm tall, printed foot down.
- One plug.

Push each weight up through a round hole under the lay-by, top first, and glue in the plug. Lips hold the feet, and sprung fingers hold each weight in its bay.

**Moves and what blocks them.** Only a neighbour can slide into the empty bay. Walls stop weights passing except at the lay-by.

**Insight and depth.** I expect people to leave the lay-by empty. That is the trap. A weight parked out there pulls 1.7 times as hard, and the answer needs it. Of the 924 sets of six from 1 to 12, 140 have a single answer and its mirror image. All 140 use the lay-by.

Of 5,040 positions, all reachable, two balance. The farthest is 49 slides away. Seeds change the weights and the lay-bys. Seven weights and two lay-bys give 40,320, with as few as 10 answers.

**Theory.** Two combined. Wilson's theorem makes every order reachable. [The other](https://research.tue.nl/nl/publications/nothing-new-about-equiangular-polygons/) (there in polygon form) says weights 1 to n round a regular ring can balance only if n has two different prime factors, so six is the first. Repo: `embodiments.md`.

**Prior art.** [Egg of Columbus](https://en.wikipedia.org/wiki/Egg_of_Columbus_(mechanical_puzzle)) puzzles also prove themselves by balancing, such as [this 1983 egg](https://patents.google.com/patent/US4489944). Four searches found no sliding puzzle judged by balance.

**Biggest risk.** The signal. One step pulls 51 g·mm. Rolling drag is about 33 g·mm if its lever arm is 0.2 mm, a guess to measure. In simulation, weights matched to 0.5% with 0.2 mm of play gave the right verdict on every answer and on 99% of the six closest impostors. At 1% and 0.4 mm that fell to 91% and 93%. Check: centre of mass from the mesh, then print a rim and one weight. It needs a hard table.

## Exact data for a builder

- **ROUND THE BLOCK.** Work in squares one street wide. A street is two squares, a crossing is one, and a moon covers two in a line. It slides one square at a time if the next is free. When its middle is at a corner of its own block, it may swing round that corner if the square beyond is free. Half-way stops count. My first solver allowed only whole-street moves and gave 63 moves for the board with three streets shut; with half-way stops it is 19. Finer stops than these could only shorten a solution. The last row of the table still uses whole-street moves, hence "at most". Search outwards from the solved board and deal a position at the distance you want.
- **ALL RISE, 3 knobs.** Each knob starts bottom left. Bottom row is level 1. The plate is open above the whole top row, so reaching it frees the bar.

```
o  o  o  o     o--o--o  o     o  o  o--o
|  |  |  |           |  |     |  |  |  |
o--o--o  o     o--o  o  o     o--o  o  o
   |  |  |     |  |  |  |     |  |  |  |
o  o  o--o     o  o  o  o     o  o--o  o
|     |  |     |  |  |  |           |  |
o--o  o  o     o  o  o  o     o--o  o  o
|  |     |     |  |  |  |     |  |  |  |
o  o--o  o     o  o  o  o     o  o  o  o
|     |  |     |  |  |  |     |  |  |  |
o  o  o--o     o  o  o  o     o  o  o  o
|  |           |  |  |  |     |  |  |  |
o--o--o--o     o  o  o  o     o  o--o  o
|  |  |  |     |  |  |  |     |        |
o  o  o  o     o  o--o--o     o  o--o--o
```

  Route (A2 means slide knob A to column 2): up 4, C2, down 3, C3, up 3, A2, down 1, A3, down 1, A4, up 4, B2, down 4, A3, up 1, A2, up 1, A1, down 3, C2, up 3, C1, down 4, B3, up 4, C2, down 3, C3, up 3, A2, down 1, A3, down 1, A4, up 5. Showpiece version: wrap the plate round a column, and the bar becomes a ring to get off the tower.
- **COMEBACK.** Weights 3, 7, 9, 10, 11, 12 units of 1.7 g, each counted whole with its foot. Bays 30 mm from the axle. Answer round the ring: empty, 3, 7, 12, 11, 9, with the 10 in the lay-by between the empty bay and the 3. An easier goal for beginners: an arrow cut through the hub has to come to rest upright (about 1 position in 70).
- **Why COMEBACK is not fuzzy.** `12_toy.md` dropped a plate that balances when solved, for a fuzzy win. Bays on a triangular grid, whole-unit weights and a rolling test are my fix.
- **Programs.** `moon_se2.c`, `moon_se2b.c`, `moon_se2c.c` (turning rule), `moon_cells4.c` (depth, checked against `moon_cells3.c`), `moon_ring.py` (full ring turns), `moon_group.py`, `moon_marked.c` (marked moons), `allrise3.py`, `allrise_check.py`, `comeback_count.py`, `comeback_final.py`.

## Killed

**Tested by program**
- **Plank bridge** (two ledges, a gap wider than any plank): best of the rest. With planks 5, 7, 8, 10 and gap 14, one pile in about 20,000 stands. Loose parts, much the same trick each time, and rough faces let 24 piles stand.
- **Square peg** (a four-pin tile on a wandering groove, and every smooth loop holds a square): five random loops held 3, 1, 3, 1 and 3 squares, always odd as the theorem says. Only 5 to 25 places take three pins, so one sweep finds it. A lovely desk toy, too shallow.
- **Cog that comes home turned**: 28 to 38 half-laps deep, but only about 50 to 85 positions. A wheel cannot roll while it touches two suns, so each change-over needs a loose radial slot.
- **One block through many windows**: on three random convex lumps, at most three windows needed different views, because the small end fits the big holes. Better as a goal for SHAPE SNAKE: fold it into the one solid that passes all three holes.
- **Awkward sofa through three rooms**: best of 1,949 boards needed only 3 changes of turning direction.
- **Two half-moons into a round bay**: two separate walks, 398 positions.
- **Loose weights on a hexagon**: only 60 different orders to try. Grew into COMEBACK.

**Killed by thinking**
- **Picture that falls when any pin is pulled**: the goal needs words, and reset means rewinding cord.
- **Coprime gears that line up once in a blue moon**: one crank, no decisions.
- **Rational tangle box**: the last crossing always shows, so undoing it greedily works. Cords bind.
- **Dirac belt, closed trick plait**: not rotating the block is an honour rule.
- **Tricky six** (place three pucks and the rest are right): a wonderful theorem, one board, no seeds.
- **Fifteen puzzle with secret twins**: a one-time trick.
- **Hamming lock**: at most seven tries.
- **Geared Lights Out**: springs at every node, too near Quilt and Toggles.
- **Twenty-seven bricks, squares in a square, squared rectangles**: loose packings with little to vary.
- **Marble anywhere and the rest still fits**: good but well trodden, loose pieces.
- **Two squares removed, dominoes cover the rest**: overlaps Breakwater.
- **False twin** (same look, only one comes apart): already in the repo, and the locked twin can only be printed in place.
- **Parts that only move all at once**: one trick, fiddly to rebuild.
- **Two-piece cube with a hidden screw axis**: quick once found, awkward overhangs.
- **Self-righting egg**: a blind maze, and a glass marble shifts too little weight.
- **Mobile that hangs level**: dangling hooks.
- **Wobbly table theorem**: solved in ten seconds by turning it.
- **Rolling body with a chosen path**: uncertain physics, only one choice to make.
- **Bracing a floppy grid**: any brace that is not wasted helps, so greedy play always wins.
- **Chain folding into a square**: overlaps SHAPE SNAKE.
- **Untangling a net of elastics**: a nest of rubber bands.
- **Four-colour rotors**: the goal needs explaining, near Loop.
- **Open combination lock**: the same recipe every time after the first.
- **Whack-a-mole pins**: pushing one in lifts another, so all-in is impossible.
- **Discs with exactly one hole open**: an optical toy, near Blackout.
- **Burnt pancakes**: loose discs or an honour rule.
- **Vanishing-area block**: the hidden sliver is as thin as print clearance.
- **Three-knife frame**: one trick.
- **Comb tiles that never clash**: near Blackout and Crossgrain.
- **Fair split of a necklace**: the win needs counting.
- **Möbius maze**: weak idea, and it cannot print without supports.
- **Needle turning among posts**: any open triangle turns it round.
- **Odd gear rings that lock**: [Unstuck Gears](https://i.materialise.com/forum/t/unstuck-gears-by-oskar/3926) and [IQ Gears](https://gamesbysmart.com/en/iq-gears.html) already do it well.
