# 14 · Two theories in one object

## Thirty pairs

Names in the first column are claim ids in `research/families.csv`.

| Pair | What the player gets that neither gives alone | Object that makes it obvious | Verdict |
|---|---|---|---|
| wire + handoff | You pin the maze, and the maze pins you | A loose block of channels over low walls, with a knob through both | **KEEP: GIVE WAY** |
| handoff + bay | Nobody passes until somebody gives way | The same block, two knobs in each other's seats | **KEEP: GIVE WAY at full strength** |
| echo + badges | Only walking *round* something changes anything | A knob in streets, and a wheel that turns as you pass it | **KEEP: PINWHEELS** |
| cells + capsule | You are back at the same spot, standing the other way round | A bar on two feet in curved grooves | **KEEP: TWO-STEP** |
| badges + comb_fit | The key is at its own lock, turned the wrong way | A geared key that rolls round blocks | Reserve: 32 to 92 steps, but the key must cross from rack to rack |
| crossbar + tilt_router | One flip moves every bolt at once | An hourglass with falling pins | Killed: 3 to 5 flips |
| crossbar + hand_motion | One turn moves the walls for every spoke | A wheel that rolls once its spokes are in | Killed: no spoke ever had to come back out |
| wire + lane_plate | The pin has a maze of its own | A maze tube with a wandering pin | Killed: the pin had to move only 6 to 8 times |
| ring_swap + badges | One twist makes two necklaces one | A bead track | Good, but CLOVER in `04_loops.md` has it |
| sync + bay | All wheels turn together, and a marble hops when pockets meet | Meshed pocket wheels | Reject: too close to Zahnradlaby |
| three_clocks + hand_motion | One handle, three mazes | A cube on a three-way arm | Reject: Oskar's Cube does this (from memory) |
| bay + badges | Park every car nose in | A shunting yard | Reject: a known genre |
| capsule + wire | You can turn only where there is room | A long token in narrow streets | Folded into TWO-STEP |
| exchange + crossbar | One clamp sets the difficulty | Stops on a slider box | A feature, not a puzzle |
| inverse_growth + handoff | Where you put home decides how many ways there are to win | A movable seat | A feature, not a puzzle |
| ferry_cut + handoff | Nearly there means go back | Any of my three | Used as a rule for the generator |
| tilt_beacon + echo | One ritual clears any mess | A tray with a fixed order of tilts | Not needed: my three reset by playing on |
| drive_latch + echo | Doors fall shut behind you | A marble maze with flaps | Reject: one-way doors can trap you |
| hand_gap + wire | Pull any one pin and the ring drops | A cord wound round pins | Reject: needs explaining, slow to rewind |
| gear_map + ring_swap | Beads come back upside down | A Moebius bead track | Reject: hard to print, a gimmick |
| last_domino + cam_bank | It opens only on the third lap | A lap-counting dial | Reject: counting, not thinking |
| spindle + echo | Discs swap and their cords braid | A corded spinner | Reject: undoing the last crossing always works |
| rope_memory + lane_plate | Your leash remembers where you went | A knob on a cord round posts | Reject: pulling it tight gives the answer away |
| sleeve + comb_fit | A ring of rockers must close | Linked levers | Reject: many loose parts |
| twin + ferry | The same pieces pack loose or locked | A small box of blocks | Reject here: it spills |
| night + crossbar | Pins you cannot see | A closed slider box | Reject: blind guessing |
| incline + tilt_router | Rough and smooth pucks part ways | A tilting slope | Reject: friction does not repeat |
| turn_orders + exchange | A switch changes how many laps you need | A looped dial | Reject: nobody could see the rule |
| power_period + lane_plate | Two levers sort any row | A lever box | Reject: an abstract scramble |
| mirror_light + sync | Peepholes line up | Stacked discs | Reject: Blackout and Dials do this |

## The three, and how sure I am

**I would bet on GIVE WAY.** Nothing here has been printed, meshed in 3D or played. Step counts come from complete searches, and a second program agrees on every board listed. "Random play" stands in for a person: it picks any legal move that does not return to its last 12 positions. Difficulty is both numbers together, because length alone misleads. Feel scores are guesses.

| Score, 1 to 10 | Face value | Hardware | Win | Feel | Reset | Depth | Seeds | Print |
|---|---|---|---|---|---|---|---|---|
| **GIVE WAY** | 9 | 10 | 9 | 8 | 10 | 9 | 10 | 9 |
| **PINWHEELS** | 7 | 8 | 8 | 8 | 10 | 9 | 10 | 7 |
| **TWO-STEP** | 9 | 9 | 8 | 6 | 10 | 7 | 8 | 8 |

Pictures, in one colour, are in `/home/user/swarm/scratch/combine/`: `giveway_two.png` (start and solved), `giveway_one.png`, `pinwheels.png`, `twostep.png`.

None of the three is a brand-new principle. Each has relatives, named below.

## 1. GIVE WAY

*Two knobs are sitting in each other's seats. Push a knob, or push the maze. Each keeps blocking the other.*

**First ten seconds.** A square frame holds a raised block one step too small for its opening, so a gap shows along two sides. Channels are cut through the block. A round knob perches on a square seat, and a square knob on a round one. You push a knob. It slides a step and hits a low wall on the floor below. You push the block. It clacks across the gap, and now a different wall is in the way.

**Goal and win.** Each knob drops into its own seat with a clunk. The wrong shape cannot drop. Every move can be undone, so any muddle is a fair start.

**Parts (7).** Base (printed walls up), block (flat), rim (lip down), two feet (foot down), two knobs (top down). 134 mm square, small board 119. All from above: feet on the floor, block over their necks, then knobs and rim pressed on. The rim overlaps the block by 2 mm wherever it slides. Feet and knobs are wider than the channels.

**Moves and what blocks them.** Push a knob one step, or the block one step. Knobs ride along unless a wall or a finger holds them. Walls stop feet, channel edges stop necks, and the frame stops the block after exactly one step. Letting everything slide at once, with the block twisting up to 10 degrees, opened no shortcut.

**Insight and depth.** One channel joins the two seats, and two knobs cannot pass in it. Passing needs a side channel, and a wall closes that until the block moves. But a knob against a wall pins the block. So you park one knob where it frees the block for the other.

| Board | Walls | Steps to trade places | With the walls removed | Positions | Random play |
|---|---|---|---|---|---|
| Small, 4 x 4 | 5 | 24 | 6 | 960 | about 2,100 |
| Middle, 5 x 5 | 11 | 51 | 6 | 2,396 | about 6,700 |
| Showpiece, 5 x 5 | 11 | 92 | 10 | 2,400 | about 15,000 |

Take any one wall out of the showpiece and 92 drops to between 10 and 73. Seeds set channels, walls and seats. With one knob the small board takes 13 steps, and others up to 61.

**Theory.** `handoff.md` (handoff): two easy mechanisms keep resetting each other. `rotations.md` (bay): pieces swap only where there is an opening. `wire_projection.md` (wire): count gates crossed under any motion, my shortcut test. `human.md` (ferry_cut): make the player undo progress.

**Prior art.** [Minotaurus](https://mypuzzlecollection.blogspot.com/2013/11/minotaurus.html) has two pegs and a maze layer that slides left and right. [Crossroad Maze](https://puzzlemaster.ca/browse/novelty/16458-crossroad-maze) has two pegs, two sliding layers and 62 set-ups of 7 to 67 moves. A pin through turning maze discs goes back to [US766118](https://patents.google.com/patent/US766118) (1904). In a limited search I found no layer loose in both directions and no seats that show the goal.

**Biggest risk.** Pushing a knob may drag the block along. On paper the block just holds, so give it a light click at each stop. Cheapest check: simulate one push with friction 0.2 to 0.4.

## 2. PINWHEELS

*Every wheel you pass turns behind you. Walk there and back and nothing has changed. Walk round a block and everything has.*

**First ten seconds.** A tile like a tiny street map. A knob stands in a round seat. On the small board an empty seat waits next door, but the street between is filled in. You push the knob, and a little dial in the block beside it turns as you go. At the next corner you stop dead, because that block's dial has no arm pointing at you.

**Goal and win.** The knob drops into the empty seat. That is the next start, because the way back is just as hard.

**Parts (8, or 15 with eight wheels).** Base (printed posts up), wheels (dial down), roof (top down), foot (foot down), knob (top down). The tile is 99 mm square, or 127 with eight wheels. From above: wheels on pivots, dials as drawn, foot in the start seat, then roof and knob pressed on. The roof holds the wheels down, and the foot is wider than the streets.

**Moves and what blocks them.** Push the knob one street. Its foot rides in a slot of the wheel beside it and carries it a quarter turn, like a Geneva drive. At a shut corner the slot is only a dimple, and the foot stops after 0.8 mm. Dials sit 3.5 mm down in small windows to keep fingers off.

**Insight and depth.** A lap round a wheel leaves it as it was. A lap round a plain block turns each wheel beside it a quarter. So you stop asking "which way?" and start asking "round what?".

| Board | Positions | Shortest trip, either way | Random play |
|---|---|---|---|
| 4 wheels | 64 | 27 | about 230 |
| 5 wheels | 104 | 27 to 31 | about 370 |
| 8 wheels | 1,872 | 39 to 59, depending on how the wheels stand | about 4,900 |

On the eight-wheel board, leaving any one wheel always open cuts the shortest trip to between 11 and 21, so every wheel earns its place. Seeds set the wheels, filled streets and seats.

**Theory.** `tangles.md` (echo, reprise): you can return to the same place having changed what you can do. `algebra.md` (badges): a hidden record shuffles while the board looks the same. `handoff.md`: the traveller is also the key. `lane_plate.md` (lane_plate): any reversible rule can be cut in plastic.

**Prior art.** The principle is ThinkFun's [Turnstile](https://mypuzzlecollection.blogspot.com/2014/01/turnstile.html) (Steve Hayton, 2011), where tokens push gates a quarter turn as they pass. [Zahnradlaby](https://mypuzzlecollection.blogspot.com/2013/04/zahnradlaby-double-gear-maze.html) turns geared mazes under two balls. Three other hunters here considered turnstiles and dropped them. Mine is one captive knob, covered wheels and as few as 8 parts.

**Biggest risk.** An idle wheel could creep if the tile is shaken, and that would change the puzzle. In a 2D check without friction, a wheel 12 degrees off still straightened itself. A springy tongue under each wheel should help. Cheapest check: a 3D interference run on one wheel, foot and roof.

## 3. TWO-STEP

*A bar that walks on two feet. The empty nest is two swings away, and getting there takes 34 moves.*

**This overlaps with ABOUT FACE in `09_rolling.md`.** We found the same walking bar separately. Build one, not both. Theirs has two parts, no assembly, and a bar that lifts out. Mine has a goal you can read from across a room, and its win is the next start. The best version may be their body with my nests.

**First ten seconds.** A hexagonal board is covered in curved grooves. A bar lies in a bar-shaped nest, and an empty nest shares one end with it. You lift the bar, swing one end, and it stops where no groove goes on. Then you find that both ends can slide at once.

**Goal and win.** The bar drops 3 mm into the empty nest and lies still.

**Parts (6).** Board about 134 x 119 mm (printed grooves up, 45 degree lips), bar (top down), two cone feet (wide end down), two floor plugs (flat). The feet go up through two holes under the start nest, the bar presses onto their stems, and the plugs close the holes. The lips hold the feet in.

**Moves and what blocks them.** Every groove is an arc whose radius is the length of the bar. So one foot can stand while the other swings, or both can slide. Groove walls block everything else.

**Insight and depth.** You keep returning to the same spot, but the other way round or with one foot out of place. A foot can pass only where its partner has somewhere to go. There are 84 placements and all can be reached. The route has 17 real choices, and random play needs about 240 moves. Seeds choose the arcs and nests.

My first model said 73 moves and was wrong, because it moved one foot at a time. The corrected model says 35. A full-motion check with the real groove shape says 34.

**Theory.** `two_cells.md` (cells): back on the same spot, another way up. `motion.md` (capsule): turning a rod end for end needs room. `crossbar_retract.md` (contact_cube): a step model must include parts that move together. My first one did not.

**Prior art.** [Tandem Maze](https://i.materialise.com/forum/t/tandem-maze-replica-by-oskar/3653) links two balls. [Tandem Maze Too](https://i.materialise.com/forum/t/tandem-maze-too-by-oskar/3658) swaps two bars with thick and thin ends. In [US596633](https://patents.google.com/patent/US596633) (1898) joined bars swing from hole to hole in a ball.

**Biggest risk.** In 23 of the 35 moves both feet slide, and a finger on one end may jam the bar. Cheapest check, not done: push one end along the whole route with friction 0.3.

## Lessons other builders can use

- **Check full motion, not only steps.** That took TWO-STEP from 73 moves to 34.
- **Take the obstacles away and count again.** One 91-step GIVE WAY board still needed 48 steps with no walls at all. Most of it was walking.
- **Remove every wall that does nothing.** The small board went from 12 walls to 5 and kept its 13 steps.
- **Look at a one-colour picture early.** Mine showed corner caps that looked like knobs, and wheels nobody could see. Both are gone.
- **Long tongues flex.** The solid part of a slotted block is a set of tongues. Capped at three steps they give under 1 mm sideways for a firm 10 N push. One uncapped board gave 4 mm. `lidflex.py` checks any board.
- **A piece of fence can touch the edge at most once.** Twice would cut the floor in two. So a fence cannot hang in an open frame. It has to stand on a floor.

## Exact data for a builder

Everything is in `/home/user/swarm/scratch/combine/`.

**GIVE WAY.** Files `GW_small.txt`, `GW_middle.txt`, `GW_showpiece.txt` and `GW_oneknob61.txt`. Worked solutions end in `_solution.txt`. Sizes: step 15 mm, channels 8, walls 3 thick and 5 high, feet 11.2, round knob 12.8, square knob 11, seats 1.5 deep.

R = round seat, S = square seat, `---` and `|` = channel. On the floor, `.` = a place a foot can stand, and `|` or `-` between dots = low wall. The block's top left junction sits over the floor's top left place, or one to the right, or one down, or both.

Small, 24 steps:

```
CHANNELS IN THE BLOCK   LOW WALLS ON THE FLOOR
o   o---o   o           .   .   .   .   .
|   |       |
o   o---o   o           .   .   .   .   .
|   |       |
o---o---o---o           .   .   .   . | .
|       |                       -   -
o   S---o---R           .   .   . | .   .

                        .   .   . | .   .
```

Showpiece, 92 steps:

```
CHANNELS IN THE BLOCK       LOW WALLS ON THE FLOOR
o   o   o   o---o           .   .   .   .   .   .
|   |   |   |   |           -
o   o   o---o   o           .   . | .   .   .   .
|   |   |   |
o---o---o   o---o           . | . | .   .   .   .
|   |   |                       -   -   -
o   o   R---o---S           . | . | .   .   .   .
|   |           |
o   o   o---o---o           . | .   .   .   .   .

                            .   . | .   .   .   .
```

**PINWHEELS.** Corners are listed top left, top right, bottom right, bottom left. O = open, x = shut. "21S" = the street going down from row 2, column 1 is filled in, and E means going right.

- 4 wheels: `post OOOx post / OxxO post OxOO / post OxxO post`. Filled: 01S 10E 20E 21S 22E 22S 30E. Seats: 30 (start) and 31.
- 8 wheels: `OxxO post OOxx post / post xOxO post OOOx / OxOO post xxOO post / post xxOO post xxOO`. Filled: 00S 01S 02S 11S 14S 21S 23S 31S 32S 34S 40E. Seats: 41 (start) and 00.
- Sizes: streets 28 mm long and 5.8 wide, wheels 35.6, foot 8.4, clearance 0.35.
- Generator rule: every wheel block needs at least one filled side, so its roof hangs from a post or the border.

**TWO-STEP.** Places (q, r) on a triangular grid, 28 mm apart, which is also the bar's length between feet, with |q|, |r| and |q + r| at most 2. Start with the feet on (1,0) and (0,1). Finish on (-1,1) and (0,1). Grooves as centre: from to:
(-2,0): (-1,-1) (-1,0). (-1,-1): (-1,0) (-2,0). (-1,0): (-2,1) (-2,0). (-1,0): (-2,0) (-1,-1). (-1,1): (-2,2) (-2,1). (-1,1): (-2,1) (-1,0). (-1,2): (-2,2) (-1,1). (0,-2): (1,-2) (0,-1). (0,-1): (-1,-1) (0,-2). (0,0): (1,0) (0,1). (0,0): (1,-1) (1,0). (0,1): (-1,1) (0,0). (0,2): (-1,2) (0,1). (1,-1): (0,0) (0,-1). (1,0): (2,-1) (2,0). (1,1): (0,2) (0,1). (1,2): (0,2) (1,1). (2,-3): (2,-2) (1,-2). (2,-1): (1,0) (1,-1). (2,1): (1,1) (2,0). (3,-2): (2,-1) (2,-2).

**Programs.** `twoknob5.cpp` searches GIVE WAY boards, `twofinal.py` prunes and re-checks them, and `gwsolve.py` writes the solutions. `twistframe.cpp` and `twoshift.cpp` are the full-motion checks. `wheels6.cpp` and `verify_pw8.py` do PINWHEELS. `walkhc3.cpp` and `walkcheck3.cpp` do TWO-STEP.
