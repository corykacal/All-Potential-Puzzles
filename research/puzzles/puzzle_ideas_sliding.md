# Puzzle ideas not built yet: sliding, locks and tracks

Twelve designs for the [puzzle engine](../../lab/engine/README.md), ready for a builder. Ideas that turn, tip, roll or fold are in [the other half](puzzle_ideas_turning.md). Dropped ideas and general lessons are in [dead ends](puzzle_dead_ends.md).

**How to read the numbers.** *Computed* means a complete search of the rule, or a simulation where that is said. *Estimate* means arithmetic or judgement. **Nothing here has been printed or played.** No design has a tested 3D model. Programs named `like_this.py` are in `lab/engine/search/`, and its README says how to run them. "Aimless" is the median number of moves for random play.

**Links.** Objects marked * are known only from a search listing or title. No list is a clearance search.

| Idea | Goal at a glance | Hardest start (computed) | Main risk |
|---|---|---|---|
| [Strongbox](#strongbox) | Slide the lid off | 27 moves | Six sliding fits |
| [Maze Iris](#maze-iris) | Open the shutter | 24 | A wall bends |
| [Snug](#snug) | Close the cube | 35 clicks | Rattle |
| [Lift](#lift) | Raise the plate off | 35 | Binds like a drawer |
| [All Rise](#all-rise) | Lift the bar off | 49 to 72 steps | Wide bar jams |
| [Locksmith](#locksmith) | Seat the key | 18 strokes | Pegs jam |
| [Bearings](#bearings) | Pull the core out | 11 moves, 23 when lost | Pin rides over a corner |
| [Talon](#talon) | Free the stone | 3 changes of direction | One insight |
| [Roundhouse](#roundhouse) | Park the cars so the cords join | 24 turns | Catching at the table |
| [Clover](#clover) | Each height in its leaf | 20 moves | Slack |
| [Crown](#crown) | Match the skyline | 41 | Tall posts tip |
| [Pinwheels](#pinwheels) | Knob into the empty seat | 27 to 59 | A wheel creeps |

**Overlap.** Lift, All Rise and the built [Key Bunch](../../lab/engine/keybunch/README.md) obey one law, several parts at one height. Build at most one more of them.

## Strongbox

A cube whose six sides all slide. Each side is the lock on the next one. Get the lid off.

- **Block.** Each side has five stops, 6 mm apart. At each of the 12 edges a tooth stands in a stepped bay cut in the neighbouring side. Lid and bottom are fenced by left and right, those by front and back, those by lid and bottom.
- **Rests on** [crossbar.md](../universal/crossbar.md), [crossbar_retract.md](../universal/crossbar_retract.md), [three_clocks.md](../travel/three_clocks.md).
- **Computed.** A move is one side, any distance. Levels 1 to 4 need 7, 12, 18 and 27 moves until all three guards are clear (Right fully back, Front and Back each dropped at least one click). Positions 9,900, 5,535, 5,681 and 2,033. Aimless about 240, 920, 8,300 and 11,500. About five of six sides can move at any time. Remove any one side on level 4 and 27 falls to between 3 and 22. Solid boxes, 0.2 mm fat or thin per side, gave the same stops. Half clicks, third clicks and several sides at once reached nothing new. In 40 trial cubes only the lid could leave first. That needs the lid's side teeth at most 9 mm right of centre.
- **Data.** Twelve rows per level, one per edge, in the order lid by right and left, bottom by right and left, right by back and front, left by back and front, back by lid and bottom, front by lid and bottom. First name moves toward the edge. Each row gives the furthest click allowed, by the second side's stop -2 to 2.
  - Level 1 `[2,2,2,-1,2] [2,2,2,2,2] [2,2,2,2,2] [2,2,2,2,2] [2,2,2,2,2] [2,2,2,2,2] [2,-1,2,2,2] [2,-1,2,2,2] [2,2,2,2,2] [2,2,2,2,2] [2,2,2,2,2] [2,2,0,2,2]`
  - Level 2 `[2,2,2,2,2] [2,2,2,2,2] [2,2,0,-1,2] [2,2,2,-1,2] [2,2,2,2,2] [2,2,2,0,2] [2,2,2,2,2] [2,2,2,-1,2] [2,2,2,2,2] [2,2,2,2,2] [2,2,0,2,2] [0,-1,2,2,2]`
  - Level 3 `[2,2,2,-1,2] [2,0,0,2,2] [2,2,2,-1,2] [2,2,2,-1,2] [2,1,2,2,2] [2,2,2,-1,2] [1,2,2,2,2] [2,2,1,2,2] [2,2,2,2,2] [1,2,2,2,2] [2,2,2,2,2] [2,0,2,2,2]`
  - Level 4 `[2,2,0,2,2] [0,-1,2,2,2] [2,2,2,-1,2] [2,-1,2,2,2] [2,2,2,2,2] [2,2,2,2,2] [2,2,2,-1,2] [2,0,2,2,2] [2,2,0,2,2] [2,-1,2,2,2] [2,2,2,0,0] [2,2,2,-1,2]`
  - New cubes: `strongbox_search.c`, which uses the same rows.
- **Sizes (estimate).** 9 parts, 72 mm box, sides 72 x 60 x 6 mm with a dovetail rail and a click tongue. The tray's two side walls are separate flat panels, because a level dovetail cannot be printed in an upright wall. Order: panels, bottom, right and left slide on, back and front drop in, lid last from the right.
- **Biggest risk.** Six fits that bind or feel mushy. Next check: sweep real meshes with rails, then print one corner. Home looks ragged, so it is a weak reset cue.
- **Similar.** [Super CUBI](https://karakuri.gr.jp/en/products/rf-4), [US4872682](https://patents.google.com/patent/US4872682), [Ziggu puzzles](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/html/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.html).

## Maze Iris

A box shut by three blades, like a camera shutter. Each blade's knob is caught in a small maze, and all three mazes turn together.

- **Block.** Turning the ring drags its slots past all three posts, so any one wall stops it. A knob moves in or out only where its slot has a branch.
- **Rests on** [three_clocks.md](../travel/three_clocks.md), [height_bounds.md](../travel/height_bounds.md), [crossbar.md](../universal/crossbar.md), [dial_transfer.md](../tracks/dial_transfer.md) turned inside out.
- **Computed by two programs.** All three blades out takes 24 moves, 412 positions, about four moves open. Pairs take 4, 8 and 8, single blades 2, 1 and 3. Aimless about 19,000. Earlier boards reached 30 moves but left long loose walls.
- **Data.** `data/maze_iris_24.txt`: 24 clicks round, 4 rows, outermost row first, `-` and `|` are slot. Programs `maze_iris_search.c`, `maze_iris_check.py`. The generator keeps three solid spokes and lets no wall hang more than two cells.
- **Sizes (estimate).** 8 flat parts, 150 mm across, ring 6 mm thick, pit 48 mm. By beam formula a 20 mm wall 3.5 wide and 6 deep bends 0.4 mm at 10 N, and a 30 mm one 1.4 mm.
- **Biggest risk.** A hard push bends a wall and a post skips. Next check: a stress run on the real ring. Closing it is the puzzle in reverse, so reset is slow.
- **Similar.** [Iris ring box](https://makerworld.com/en/models/1646954-mechanical-iris-ring-box), [iris gift box](https://www.printables.com/model/344266-spring-loaded-iris-gift-box), [Shutter Puzzle Box](https://www.artofplay.com/products/shutter-puzzle-box)*, [US766118](https://patents.google.com/patent/US766118A/en) (1904).

## Snug

Three faces have slipped off a cube. Slide them back until it is a perfect cube.

- **Block.** Each plate slides only along its key. Moving it drags its maze past one pin and its own pin through another maze.
- **Rests on** [crossbar.md](../universal/crossbar.md) (proved for two crossing families, the closed triangle of three is an extension), [handoff.md](../departure/handoff.md), [human.md](../background/human.md).
- **Computed.** Four stops per plate, 64 positions. Asked for 8, 14, 20, 28 and 36 clicks, the generator found 9, 15, 21, 29 and 35. The 21-click one gets within 2 clicks of closed, then must be reopened by 6 of its 9 steps. Aimless about 560 clicks. A 1 mm voxel test found no overlap in any of the 64 positions (`snug_fit.py`).
- **Worst rattle when closed (computed by linear program).** 0.6 to 1.0 mm sideways and 0.4 to 0.8 mm of lift, for play of 0.1 to 0.3 mm.
- **Data.** A 21-click example from `snug_search.cpp`. One maze per pair of plates, `@` is both closed. Stops of the first plate run right, those of the second run down, from closed to fully out. Route digits are the stops of X, Y and Z, 3 = fully out.

```
X-Y       Y-Z       Z-X
@-o-o-o   @ o-o-o   @-o-o o
      |   | | | |     |
o-o-o-o   o o o-o   o-o o o
|         | | | |   | | | |
o-o o o   o o o o   o-o-o-o
| | | |   | |   |     |   |
o o-o-o   o-o o-o   o o o-o
333 233 232 231 131 121 021 020 010 011 111 211 212 213 313 303 203 202 201 101 001 000
```
- **Sizes.** 72 mm cube: 60 mm core, three 12 mm plates, stops 7 mm apart, three headed pins, three keys. Mazes sit 9 mm deep.
- **Biggest risk.** Rattle would spoil "flush". Print one plate, key and pin.
- **Similar.** [US6241248](https://patents.google.com/patent/US6241248), [Maze Burr](https://allardspuzzlingtimes.blogspot.com/2011/06/cocobolo-maze-burr.html), [Oskar's Cube](https://demonstrations.wolfram.com/MazesOnACubeGivenBySixViews/)*.

## Lift

Three carved posts hold one plate. It rises only when all three let it.

- **Block.** To raise or lower the plate, all three pins need an upright groove. To turn a post, its pin needs a level groove.
- **Rests on** [height_bounds.md](../travel/height_bounds.md), [embodiments.md](../background/embodiments.md), [human.md](../background/human.md).
- **Computed by two programs.** 35 moves (18 lifts, 17 turns), 8 changes between up and down, all 1,296 positions connected. Each post alone takes 7. Of 301 simulated players who mostly lifted, one got out within 20,000 moves. One search reached 127 moves.
- **Data.** `data/lift_35.txt`: posts, headings and levels on the first line, then per post the level grooves and the upright grooves, lowest level first, 1 = open. `lift_check.py` draws them. New ones: `lift_search.cpp`.
- **Sizes (estimate).** 8 parts. Posts 30 mm thick and 95 mm tall, groove roofs at 45 degrees, levels 12 mm, one pin per hole at the lower edge of a 12 mm plate, knob in the middle.
- **Biggest risk.** By the drawer rule the plate jams if lifted more than about 17 mm off centre at friction 0.35. 0.35 mm of play gives under 3 mm of tilt across the posts against 12 mm levels. Next check: a friction and tilt sweep, then one post and a collar.
- **Similar.** [Simultaneous Maze](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSimultaneousMaze.html).

## All Rise

Three knobs ride one bar, each in its own little maze. Nobody goes up unless everybody can.

- **Block.** The bar moves one level only if every pin has open groove. A knob slides sideways only where its groove runs across.
- **Rests on** [height_bounds.md](../travel/height_bounds.md) (the mountain climbers' theorem), [embodiments.md](../background/embodiments.md). It would build item 45 of [manifestations.md](../background/manifestations.md).
- **Computed.**

| Knobs | Bar steps | Changes of direction | Positions |
|---|---:|---:|---:|
| 2 | 29 | 12 | 74 |
| 3 | 49 | 14 | 230 |
| 4 | 72 | 24 | 191 |

- The three-knob route has 18 real choices and 64 positions are dead ends. Each knob alone needs one dog-leg. Two programs agree on the larger two.
- **Data.** The three and four knob plates are drawn in `all_rise_check.py`, which prints their routes. Three-knob route (A2 = slide knob A to column 2): up 4, C2, down 3, C3, up 3, A2, down 1, A3, down 1, A4, up 4, B2, down 4, A3, up 1, A2, up 1, A1, down 3, C2, up 3, C1, down 4, B3, up 4, C2, down 3, C3, up 3, A2, down 1, A3, down 1, A4, up 5. New plates: `all_rise_search.py`.
- **Sizes (estimate).** 9 parts, plate 124 x 110 x 8 mm, grooves 5.8 wide and 4 deep at 8 mm pitch, pins 5 mm with 9 mm coned collars, bar legs 50 mm. A plate wrapped round a column would be a showpiece.
- **Biggest risk.** The bar binds if pushed beyond 62 mm from the middle at friction 0.4, about where it ends. Lengthen the legs.
- **Similar.** Simultaneous Maze above, [Dual Maze](https://cubicdissection.com/products/dual-maze).

## Locksmith

Every slot recuts the key. Cut it to fit the last one.

- **Block.** Each of five pegs stands left or right in its own lane. At a mouth, square rail ends stop a peg on that side. Deeper in, 30 degree ramps push it across.
- **Rests on** [comb_fit.md](comb_fit.md), [hidden_state.md](../background/hidden_state.md), [human.md](../background/human.md), [model_contract.md](../background/model_contract.md), [handoff.md](../departure/handoff.md).
- **Computed by two programs.** Players are simulated, with perfect memory.

| Example | Pegs, slots, depth | Strokes | Key shapes in play | Reasons by lane | Never generalises |
|---|---|---:|---:|---:|---:|
| Easy | 4, 2, 3 | 6 | 8 | 9 | 61 |
| Medium | 5, 3, 3 | 12 | 25 | 14 | 354 |
| Hard | 5, 3, 4 | 18 | 32 | 33 | 1,078 |

- In all three the shortest solution is unique, every slot is needed, nothing traps the player and every solution gets two pegs worse at some point (three in Easy).
- **Data.** L or R is where a peg stands. For each slot, one word per lane from top to bottom: `l` rail on the left, `r` on the right, `.` none.
  - Easy: start LLRL, home LLRR. A `... lr. ..r rl.` B `l.r ... rl. r..`
  - Medium: start RLLLR, home RLRRL. A `.rl ..l l.. ... .l.` B `... r.. lr. ... ...` C `r.. ..l r.r .rl .r.`
  - Hard: start LLLLL, home RRLRR. A `.... .... ..r. .rl. ....` B `.r.l lr.. ...l ...r ..l.` C `lr.. .... r.l. r..l r...`
  - Programs `locksmith_check.py`, `locksmith_search.c`, `locksmith_sizes.py`.
- **Sizes.** Stroke 4.0 mm, rails 4.3, grooves 4.7, key 17 x 34 x 62 mm in two halves, pegs 12 mm, slot 17.6, block 85 x 41 x 50 mm. This survives 0.2 mm errors by arithmetic, with 0.1 mm to spare when rails press from both sides. Pegs sit 0.5 mm below the face.
- **Biggest risk.** Pegs that jam or click badly. Slide the 2D peg outline down every lane, then print a one-lane coupon.
- **Similar.** [Hysteresis Key](https://puzzlemaster.ca/browse/novelty/16501-hysteresis-key), [Tern Key](https://cubicdissection.com/products/tern-key-2009), [Labyschloss](https://kubiyagames.com/products/labyschloss-lock-maze).

## Bearings

The maze is inside, the map is outside, and the map is turned the wrong way. Get the core out. Only three parts.

- **Block.** A pin on the core runs in a groove inside the tower. The pointer on the knob moves over a relief map that can be lifted and turned to 12 angles.
- **Rests on** [hidden_state.md](../background/hidden_state.md), and rows `returning_dial` and `reader_bound` of [families.csv](../families.csv).
- **Computed.** 60 cells by 12 angles, 720 positions. Three mazes take about 11 moves with the map right, 16 to 23 on average when lost but playing perfectly, and about 90 to 130 with no map. The example: 11.0 on average (at most 14), 22.8 when lost, 89 without the map.
- **Data.** The example maze is drawn in `bearings_check.py`. New ones: `bearings_search.c`.
- **Sizes (estimate).** 83 mm across. Groove 2.8 mm deep, 12 columns by 5 rows, 12 teeth at the foot, 12 notches at the rim, 11 of them dead ends. The ring lifts 4 mm and needs 3.
- **Biggest risk.** The pin riding over a corner. Ask for 1.5 mm of overlap at full play. By arithmetic 2.8 mm leaves 1.8 at worst and 2.4 leaves 1.4. The pointer arm may snap if dropped.
- **Read first.** [US5259619](https://patents.google.com/patent/US5259619), [US20100109240](https://patents.justia.com/patent/20100109240) and the [Mapping Challenge](https://www.revomaze.co.uk/phpBB3/viewtopic.php?p=57881), none of them read yet.
- **Similar.** [Revomaze](https://boingboing.net/2018/04/06/watch-how-to-solve-a-maze-hidd.html), [US4065132](https://patents.google.com/patent/US4065132), [touch-only bottle maze](https://incoherency.co.uk/blog/stories/partypuzzling.html).

## Talon

Five claws hold a stone. One ring moves them all. Make all five let go at once.

- **Block.** Each peg rides its own two-lane track. One tooth pushes it to the open lane and another pushes it back, whichever way the ring turns.
- **Rests on** [three_clocks.md](../travel/three_clocks.md), [sacrifice.md](sacrifice.md), [hidden_state.md](../background/hidden_state.md), and row `drive_latch` of [families.csv](../families.csv).
- **Computed by two programs.** 121 states, worst start three changes of direction and 33 clicks. Without one claw it needs one or two. Random swings about 2,900 on average. A full turn wipes every memory, so nothing traps the player. 42% of random rings cannot be solved and 39% need no reversal. A ring of K claws [never needs more than K minus two](../travel/claw_ring.md), so three is the most for five claws.
- **Data.** 12 clicks a turn. Each claw lets go and grabs at boundaries `(8,2) (0,9) (4,3) (9,10) (3,8)`. Programs `talon_search.py`, `talon_check.py`.
- **Sizes (estimate).** About nine flat parts, 140 mm across.
- **Biggest risk.** One strong insight, then routine. Also a peg hopping lanes at a gap. Sweep peg against track for a full turn each way at 0.2 mm error.
- **Similar.** Hysteresis Key above, [combination locks](https://en.wikipedia.org/wiki/Rotary_combination_lock).

## Roundhouse

A round puck with a turntable, three dead-end grooves and four captive sliders. Park them so the raised cords run unbroken.

- **Block.** A slider lying across the table's edge jams against the groove wall. Turns click every 60 degrees.
- **Rests on** [rotations.md](../background/rotations.md), [ferry.md](ferry.md), [human.md](../background/human.md), [twin_family.md](twin_family.md).
- **Computed.** Lengths in units of 15 mm. Grooves 3 3 3, table 2, sliders 1 1 2 2: 7,680 positions, 24 table turns to park all, average 13.9, about six choices. Grooves 2 2 1, table 3, sliders 2 1 2 1: 1,056 positions, 17 turns, average 10.1. The large one's hardest starts need no step back, so it rewards planning.
- **Win signal.** Chosen cord crossings work: 10.8% of valid patterns make every one of the 56 wrong parkings break at least two cords (`roundhouse_cords.py`). Smooth relief and random ripples hid some wrong parkings, with steps under 1 mm.
- **Data.** Both boards with homes and deepest starts: `roundhouse_goal.py`, solver `roundhouse.py`.
- **Sizes (estimate).** 7 flat parts, 132 mm base, 45 degree dovetails.
- **Biggest risk.** A click 1 degree off shifts the edge 0.26 mm against 0.35 mm of clearance. Chamfer the slider ends and sweep with the table 1 degree off.
- **Similar.** [Train shunting puzzles](https://en.wikipedia.org/wiki/Train_shunting_puzzle), [Back Spin](https://www.jaapsch.net/puzzles/backspin.htm). Unread: [US332211](https://patents.google.com/patent/US332211), [US442445](https://patents.google.com/patent/US442445).

## Clover

One knob joins three loops of posts into one long loop and splits them again. Get each height home.

- **Block.** Each leaf passes under its own arch. A post taller than the arch stops. Between clicks the rotor faces solid wall.
- **Rests on** [weave_puzzle.md](weave_puzzle.md), [hand_trial.md](hand_trial.md) (Night Line), [rotations.md](../background/rotations.md).
- **Computed.** 17,153,136 arrangements, all solvable, longest 20 moves, average 13.8, about nine choices. The best of 16 fixed rhythms solved 0.7% of mixes. At least 90% of random runs were unsolved after 20,000 moves. Shaped doorways were worse: one rhythm solved 24%. Mixing by hand gets only about eight moves deep, so make the arches one lift-off collar.
- **Data.** 18 posts, six each of 6, 11 and 16 mm. Each leaf holds four outer posts and two in the rotor. Programs `clover_rhythm.cpp`, `clover_full.cpp` (a long run), `clover_sizes.py`.
- **Sizes (computed in 2D).** Foot 13.7 mm, leaf circle radius 13.9, rotor radius 24.1, leaf slack 1.38 mm, joined loop slack 4.33 to 6.66 mm, board about 103 mm.
- **Biggest risk.** Posts off centre at the rotor's edge stop the knob. Next check: a 2D contact simulation from the worst slack.
- **Similar.** [Trio](https://www.jaapsch.net/puzzles/trio.htm), [Orb-It](https://jaapsch.net/puzzles/orb.htm), [Astrolabacus](https://www.jaapsch.net/puzzles/astrolab.htm).

## Crown

A ring of posts and a revolving door. Short posts slip through it, tall ones must ride it. Match every post to the rim beside it.

- **Block.** Four posts stand on a turntable with a handle across it. Tall posts are about 5 mm too tall for its opening. Half a turn swaps the four end for end.
- **Rests on** [rotations.md](../background/rotations.md), [hand_switch.md](hand_switch.md).
- **Computed.** 16 posts (six low, six middle, four tall) reach 1,453,452 of 1,681,680 orders, longest 41 moves, about six choices. The average is 22 to 23, depending on the hill. Without the barrier the same ring never needs more than 19. Assemble it solved, because play cannot reach every order.
- **Data.** `crown_full 0001112222111000 1`: heights 0, 1, 2 round the ring, where the first four posts stand on the table and heights up to 1 pass.
- **Sizes (estimate).** 19 parts, base 106 x 84 mm, table 56 mm across.
- **Biggest risk.** A tall post pushed near its top tips and binds. Statics puts the limit 23 mm above the groove floor for a 13.7 mm foot at friction 0.3, and tall posts reach 21. Print one tall post and 50 mm of groove.
- **Similar.** [Top Spin](https://jaapsch.net/puzzles/topspin.htm), US332211 above, [US753266](https://patents.google.com/patent/US753266) (1904).

## Pinwheels

Every wheel you pass turns behind you. Walk there and back and nothing has changed. Walk round a block and everything has. Get the knob into the empty seat.

- **Block.** The knob's foot carries the wheel beside it a quarter turn, like a Geneva drive. At a shut corner the slot is only a dimple and the foot stops after 0.8 mm.
- **Rests on** [tangles.md](../words/tangles.md) (echo, reprise), [algebra.md](../background/algebra.md) (badges), [handoff.md](../departure/handoff.md), [lane_plate.md](../universal/lane_plate.md).
- **Computed.** The four and eight wheel boards were solved by two programs. The five wheel board was not kept, and `pinwheels_check.py` holds another one (66 positions, 24 to 28).

| Wheels | Positions | Shortest trip, either way | Aimless |
|---|---:|---:|---:|
| 4 | 64 | 27 | 230 |
| 5 | 104 | 27 to 31 | 370 |
| 8 | 1,872 | 39 to 59 | 4,900 |

- With any one of the eight wheels always open, the shortest trip falls to between 11 and 21.
- **Data.** Corners run top left, top right, bottom right, bottom left. O open, x shut. "21S" is the street going down from row 2, column 1, E goes right.
  - 4 wheels: `post OOOx post / OxxO post OxOO / post OxxO post`. Filled 01S 10E 20E 21S 22E 22S 30E. Seats 30 (start) and 31.
  - 8 wheels: `OxxO post OOxx post / post xOxO post OOOx / OxOO post xxOO post / post xxOO post xxOO`. Filled 00S 01S 02S 11S 14S 21S 23S 31S 32S 34S 40E. Seats 41 (start) and 00.
  - Every wheel block needs one filled side, so that its roof hangs from a post or the border. Programs `pinwheels_search.cpp`, `pinwheels_check.py`, `pinwheels_eight_check.py`.
- **Sizes (estimate).** 8 parts and 99 mm square, or 15 parts and 127 mm. Streets 28 mm long and 5.8 wide, wheels 35.6, foot 8.4, clearance 0.35. Dials sit 3.5 mm down.
- **Biggest risk.** An idle wheel creeps when shaken. In a 2D check without friction a wheel 12 degrees off still straightened itself. Add a springy tongue and run a 3D interference check.
- **Similar.** [Turnstile](https://mypuzzlecollection.blogspot.com/2014/01/turnstile.html), [Zahnradlaby](https://mypuzzlecollection.blogspot.com/2013/04/zahnradlaby-double-gear-maze.html).
