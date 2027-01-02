# 03 · Gravity, marbles and things that fall

**The bet is TUMBLE.** You play it only by turning it over. Two separate programs agree on its depth. In a rigid-body simulation of the four-tile board, every tile landed where the solver said in 1,514 moves out of 1,514, at normal plastic friction (0.2 to 0.4).

Three things to know before judging:
- **Nothing here has been printed.** All the physics is flat, two-dimensional simulation.
- **My own hourglass lock lost.** Falling bars that block each other end up in different places depending on how fast you turn. HOURGLASS in `02_boxes.md` avoids that because its bars never touch, so back that one.
- **"None found" is not "none exists".** The shared web-fetch budget ran out for part of the search.

---

## 1. TUMBLE

*A picture frame whose tiles you can see but not touch. Turn the frame until the ring is whole.*

**First ten seconds.** Through the windows of a flat disc you see a ring drawn on four tiles, in the wrong places. Picking it up already plays it: tiles rattle down and a bar slides across with a clack.

**Win.** The disc stands on its flat foot and the ring is unbroken.

**Parts: 7.** Back, front, bar, four tiles (18 x 18 x 7 mm). About 100 x 15 mm, all printed flat. Everything drops in from the front: bar into its recess, tiles into two shafts. The front then presses onto six pegs and traps the lot. Load it solved, scramble by turning.

**Moves, and what blocks them.** The shafts run above and below the bar, which has two open pockets and a solid end. Tip left or right and the bar slides, carrying whatever is in its pockets. Stand it up either way and the tiles fall. Shaft walls stop sideways moves. A tile lying across the bar's edge locks the bar.

**Insight.** Only the bar can change a tile's shaft. Go over by the left: one tile drops while its neighbour stays in the bar. Come back by the right, tip left, and the pair has swapped. A four-action wiggle swaps a diagonal pair, a six-action one swaps the other side, and those three mend any picture.

| Board | Positions | Hardest | Average |
|---|---:|---:|---:|
| 2 shafts, 4 tiles | 336 | 20 actions | 10 |
| 2 shafts, 5 tiles | 1,440 | 28 | 16 |
| 2 shafts, 6 tiles | 11,520 | 37 | 23 |
| 3 shafts, 7 tiles | 80,640 | 82 | 53 |

An action is "over by the left", "over by the right", or "rock the bar across and back". Aimless turning takes about 680 actions on four tiles, 16,700 on six. Someone who lays it flat and lines tiles up by hand still needs up to 6 and 14 bar moves.

**Seed.** Shaft heights, pockets, tile count, picture, scramble distance. Of 17,000 random layouts, 97% had no dead end, and the solver drops the rest.

**Theory in the hands.** `three_clocks.md`: one turn moves every shaft at once. `handoff.md`: the fall decides what the bar carries, the bar decides where it falls next. `crossbar_retract.md`: positions between stops buy nothing.

**Prior art.** [Atomic Chaos](https://www.jaapsch.net/puzzles/chaos.htm) pours balls between tubes, but you twist it by hand. [Clockwiser](https://obscuritory.com/puzzle/clockwiser/) is a computer puzzle with falling blocks. I found no hands-free tile frame.

**Biggest risk.** The seams where tiles cross the bar. Square mouths jammed in simulation. Flared ones fixed it, except for 8 jams in 470 moves at friction 0.5. Next check: a tile crossing a 0.3 mm step while the frame leans back. Early play can also feel like shaking, so start people on four tiles.

**Scores.** Face value 8, hardware 9, win 9, feel 9, reset 10, depth 9, procedural 9, printable 9.

---

## 2. PEPPERMILL

*Twist the waist, turn it over, hear it all fall. Sort the shafts.*

**A classic made procedural, not an invention.** See prior art.

**First ten seconds.** Two drums joined at the waist. Slots show mixed-up barrels: smooth, ringed, waisted, six-sided. Twist: click. Turn it over: everything clatters through.

**Win.** Every shaft holds one kind, and the odd barrel stands alone on top.

**Parts: 17 for four shafts.** Two identical drums (45 mm across, 50 mm tall), 13 barrels (15 x 15 mm), a click ring, a centre bolt. Drums print mouth up, barrels upright, ring and bolt flat. Fill one drum with 12 barrels, stand the odd one on top, lay the ring, lower the second drum over it, and push the bolt down the middle until it snaps. The bolt holds the drums and the drums hold the barrels.

**Moves, and what blocks them.** Twist any number of clicks, then turn over. A barrel lying across the waist stops the twist dead. Each shaft falls on its own, so falling order cannot matter. Turning back undoes the last turn.

**Insight and depth.** There is always one barrel too many. Turn over and it enters the shaft you chose and pushes another out of the far end. So any two shafts act as one ring of seven barrels, with a third as a siding.

| Shafts x barrels | Positions | Hardest | Average |
|---|---:|---:|---:|
| 3 x 3 | 33,600 | 15 turn-overs | 10 |
| 4 x 3 | 9.6 million | 16 | 12 |
| 5 x 3 | 5.4 billion | 18 | 14 |

Held level, with every shaft lined up by hand before each twist, the 3 x 3 falls in at most 4 twists. Narrow slots and a fourth shaft make that tedious, not impossible.

**Seed.** Shaft count and depth, uneven floors, barrel kinds, scramble distance. Of 17 layouts tried, 16 had no dead end. Uneven floors change the play but make it shallower (5 to 12 turn-overs).

**Theory in the hands.** `three_clocks.md`: one turn moves every shaft. `crossbar_retract.md`: half-way gives nothing.

**Prior art.** [Atomic Chaos, also called Kaos](https://www.jaapsch.net/puzzles/chaos.htm), by Christoph Hausammann, has six tubes of different lengths, coloured balls and the same twist-and-pour. Its patent, [US5176382](https://patents.google.com/patent/US5176382), is listed as expired. New here: equal shafts with one spare, shapes instead of colours, seeds.

**Biggest risk.** Three barrels' size errors add up at the waist. The pile must end 0.3 to 0.7 mm below the rim, with 1.2 mm chamfers. Check: a tolerance sweep, then a drop simulation of one shaft.

**Scores.** Face value 8, hardware 8, win 8, feel 9, reset 10, depth 9, procedural 7, printable 9.

---

## 3. FLIPSIDE

*A marble maze with a second maze on its back. Its bridges tip as you cross them, and both sides share them.*

**First ten seconds.** A marble under a lattice, and a few see-saws. Roll onto the low end of one: it tips, clunk, and the way back is now a step. Drop through a hole, turn the board over, and there is another maze with the same bridges seen from below.

**Win.** The marble clonks into the ringed cup. Roll it out and play on from wherever the bridges lie, or set them with a pencil to match a card.

**Parts: 8 for a 3 x 3 board, plus a 16 mm marble.** Two walled plates, four identical bridges, two lattice lids. About 130 mm square and 52 mm thick. Plates print floor down, lids flat, bridges on their side. Bridges lie in half-round notches in one plate, and the second plate presses on from behind and traps the axles. Marble in, lids press onto the walls.

**Moves, and what blocks them.** The low end is flush. The raised end stands 7.5 mm proud under a bar in the lid, leaving 10 mm for a 16 mm marble. Low on this side is high on the other, so turning over reverses every bridge.

**That step height matters.** With a 5 mm step the simulated marble pushed the bridge down and walked through. At 7.5 mm, with bridges 34 to 40 mm long, the right way worked at every tilt tried from 15 to 60 degrees. The wrong way failed in all 14 attitudes tried, up to 90 degrees and upside down included.

**Insight and depth.** To use a bridge you first have to tip it from the other side. Four bridges give 24 crossings and about 15 turn-overs. All 288 positions can be solved, so a knock never spoils it, and the 16 bridge settings are 16 puzzles from 2 to 24 crossings. Three bridges give 14. Aimless rolling takes about 4,300 crossings. The seed changes walls, holes and bridges.

**Theory in the hands.** `reconfiguration.md`, stateful passages: crossing changes what can be crossed. Each bridge is the "antiparallel 2-toggle", [PSPACE-complete in general](https://erikdemaine.org/papers/Toggles_FUN2018/paper.pdf). `handoff.md`: two mazes keep resetting each other.

**Prior art.** [Switched Maze](https://www.shapeways.com/model/504723/switched-maze.html) has a ball that swings levers to open and close gates. Oskar's [hysteresis mazes](https://clickmazes.com/hk/new-hk.htm) and [Rob's route-finding page](https://robspuzzlepage.com/routefind.htm) cover relatives. I found no two-sided maze with shared bridges.

**Biggest risk.** Bulk, and a lid height good to 0.3 mm. Each hole also needs a wedge opposite, so the marble lands beside it. Check: sweep the marble through every doorway of the real mesh.

**Scores.** Face value 8, hardware 8, win 9, feel 8, reset 7, depth 9, procedural 9, printable 5.

---

## Numbers for whoever builds these

Programs are in `/home/user/swarm/scratch/gravity/`. The physics ones use pymunk, which sits in `pydeps/` there.

- **TUMBLE boards.** Two shafts: room for 1 tile above the bar and 2 below (3 below for six tiles), bar = pocket, pocket, solid. The fifth tile is a blank. Three shafts: 1 above, 2 below, four pockets, one blank. Solver `shuttle3.cpp`, second model `shuttle_cheat.py`.
- **TUMBLE sizes as simulated** (`shuttle_phys.py`, four-tile board only). Shaft 18.9 wide, walls 2.4, mouths flared 0.7 x 1.8. Lower shaft 36.4 deep, bar 18.2 in an 18.6 gap, upper shaft 18.4. Tile corners cut 2.5 x 1.5. Bar 7.5 to 9.5 g. Keep the windows near 12 mm so fingers cannot push the tiles (my estimate, not simulated). Tested at 0.25 to 1.5 s per quarter turn, leaning back up to 35 degrees.
- **PEPPERMILL.** `canon.cpp` (even shafts), `drums.cpp` (uneven), `mill_cheat.cpp` (held level). Keep exactly one spare: with two on even shafts, the scrambles I tried could not be sorted.
- **FLIPSIDE, four bridges.** Landings 0 to 8 row by row. For each landing list the lane to the right, then the lane down: `aABAbBcAd*BA`. Lower case is a bridge, `A` or `B` is open on that face only, `*` on both. Holes at 0, 2, 4, 6. Start at 0 on A with each bridge low at its first landing. Cup at 8 on B. `twoface2.cpp`, `flipside_check2.py`, bridge physics `bridge2.py`.

## Killed

- **One Grain** (hourglass with one marble and loose bars that block each other; 14 quarter turns each way, and spinning it clockwise resets it): in simulation 16% of quarter turns ended differently from the solver, and the steadier boards fell to plain spinning.
- **Two-way Think-a-Dot** (marble flips flags, turn it over): up to 20 turns deep, but 200 mm tall, no undo and no visible progress.
- **Long and short grains** (get them all to the bottom): the best goal of the lot, but the waist locks so often that the boards I found need only 1 to 7 turns.
- **One-sided bridges**: FLIPSIDE but thinner, with linked axles, and only 8 to 12 crossings on a 3 x 3 board.
- **Turntables in a tray**: simulated, and the answer is always a simple path of 8 steps or fewer.
- **Wobbly paving stones**: the same flaw.
- **Ball props a door open**: friction varies, so players could move some doors and not others.
- **Tip gently for the ball, steeply for the floor**: one trick, then every floor repeats it.
- **Egg that stands up when the marble is home**: lovely finish, no puzzle. Use it as another puzzle's ending.
- **Cone hourglass with a half-turn rotor**: flat slices foul the rotor.
- **Gravity clutch** (only the lower half turns): you can hold it any way you like, so it blocks nothing.
- **Rolling combination lock**: one method opens every seed.
- **Gumball ring stack**: a straight path down.
- **Geared Ferris wheels**: long, repetitive, no decisions.
- **Hanging pendulum gates**: the only state is which way is down, so it becomes dexterity.
- **Knotted marble tube**: a good fidget without a puzzle.
- **Balance mobile**: loose bits, and it exists.
- **Coin-sorting hourglass with sidings**: gentle tilts sort it freely.
- **Left-right climbing ladder**: a memorised rhythm.
- **Blind full-tilt maze**: fails as soon as a player stops the marble halfway.
- **Tumbler cube**: One Grain in 3D with the pins hidden.
- **Gravity pins over a sliding plate**: almost every move is forced.
