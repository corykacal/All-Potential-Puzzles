# 09 · Rolling, turning, and coming back turned

Nothing here has been meshed, sliced or printed. Every count comes from small programs in `/home/user/swarm/scratch/rolling/`. Sizes and feel are design estimates. "Random play" means moving at random but never straight back, and it shows how far blind fiddling gets.

| Score, 1 to 10 | Face value | Hardware | Win | Feel | Reset | Depth | Seeds | Print |
|---|---|---|---|---|---|---|---|---|
| **SOMERSAULT** | 8 | 10 | 9 | 9 | 8 | 7 | 9 | 7 |
| **THREE'S A CROWD** | 8 | 9 | 10 | 9 | 10 | 7 | 9 | 8 |
| **ABOUT FACE** | 8 | 10 | 10 | 7 | 9 | 7 | 9 | 10 |

My bet is SOMERSAULT. ABOUT FACE is the safest print.

## 1. SOMERSAULT

**You are one push from the way out, pointing the wrong way. You will come back to this same pit, turned.**

**First ten seconds.** A chunky six-legged jack sits in a ring over a board of pits. You push the ring and the jack somersaults: its front leg drops into the next pit. One pit, at the open edge, is shallow. You push towards it, a leg hits the floor and the ring stops halfway. One leg is shorter than the rest.

**Goal and win.** Land the short leg in the shallow pit, and the ring slides off the edge into your hand. Slide it back and tumble it about to scramble.

**Parts (5).**
- Board, printed flat, pits up, 19 mm thick, 96 mm square for 3 x 3 pits or 126 mm for 4 x 4. Thin ridges part the pits. T-grooves with 45-degree lips run past them both ways.
- Ring, 58 mm across, two halves, each printed on its split face. Four inner posts hold the jack's 14 mm ball. Four feet point down.
- Jack, two halves, each printed on its flat waist. Legs are 6 mm thick and 23 mm long. The special ones are 20 and 17.

Glue the jack, drop its ball into the lower ring half, press the upper half on, and slide the feet into the two grooves that open at the edge. The grooves hold the ring and the ring holds the jack.

**Moves and what blocks them.** One push, one pit. The ridge sits between two legs like a gear tooth, so each pit is exactly a quarter turn. A leg too long for a pit stops the ring after 15 to 19 of its 30 mm. A shut lane has no groove. Random shoves and twists of the full 3D shapes, 35,618 crossings in all, never broke the rule.

**Insight and depth.** The leg pointing the way you push is the one that lands. One lap round four pits brings you back with the jack a third of a turn round. Three laps undo it. So laps are how you aim the short leg.

| Board | Positions | Best start in the pit beside the door | Rolls on that route that lead away | Random play, median |
|---|---|---|---|---|
| 3 x 3, short leg, starter | 49 | 13 rolls | 6 | 61 rolls |
| 3 x 3, short leg, longest found | 44 | 19 | 9 | 95 |
| 4 x 4, short and middle legs, three pit depths | 282 | 41 | 20 | 599 |

On all three the route ends in the pit where it began. Fiddling beats a 3 x 3 in a minute or two, so the 4 x 4 is the real puzzle. Seeds change pit depths, shut lanes and the door. Difficulty is the number of rolls and how many lead away.

**Theory.** `rolling_mission.md` and Four Corners in `physics.md`: a lap turns whatever rolls. `comb_fit.md`: legs 3 mm apart in length can be told apart with 0.35 mm of play. `human.md`: moves that lead away are the hard ones. Together they make a key you can only re-aim by travelling.

**Prior art.** Three searches found no jack tumbling in a sliding ring. Relatives: [Crossteaser](https://www.jaapsch.net/puzzles/crosstsr.htm) (six-armed pieces rolled by slots), [O'Gear](https://www.puzzlemad.co.uk/2014/08/cast-ogear-and-bonus-gift.html), [Hedgehog Escape](https://logicaltoys.co.nz/products/popular-playthings-hedgehog-escape-1), [Dodecahedral Holonomy Maze](https://hackaday.com/2022/02/13/complicated-calculated-solution-to-3d-printed-puzzle), and papers on [rolling-cube puzzles](https://erikdemaine.org/papers/DiceRolling_CCCG2007/). Against KEYED CUBE: nothing is loose, nothing can be lifted to cheat, and the key is a leg length you can see.

**Biggest risk.** Changing direction. The jack can rest 12 degrees off upright and catch the mouth of a side slot. Flare the mouths, and let sprung pads in the posts click into dimples on the ball. The ring may also bind if pushed at its rim. Check: rerun the 3D test on the real meshes with a straight push and friction 0.3 to 0.4, then print a 2 x 2 board.

## 2. THREE'S A CROWD

**Three ordinary gears in a triangle can never turn. Knock out some teeth and sometimes they can. Line up three bites and the marble drops.**

**First ten seconds.** Three fat gears sit in a triangle with a marble caged behind them. Each has a big half-moon bite. You turn one. It clicks round and drags a neighbour with it, then everything locks. You try another.

**Goal and win.** Bring all three bites to the middle, where they make one round hole. Turn the toy over and the marble falls through to the other cage. That is also the next start. Spin the gears to scramble.

**Parts (5 prints, one 16 mm marble).**
- Three gears, printed flat, 41 mm across, 8 mm thick, module 2.4, with 15 places for teeth. The bite replaces two teeth and the seed removes others. Two springy tongues cut into each web click on the axle.
- Two spiders, each a marble cage printed cap down, with three arms rising at 45 degrees to fluted axle stubs. One has pegs, the other sockets.

Gears go onto one spider, the marble into its cage, and the second spider presses on through the bores. It all stays captive, about 77 x 72 x 45 mm.

**Moves and what blocks them.** One click is one tooth. A tooth pushes the tooth in front of it, and that is the only rule. Touching gears turn opposite ways, so two neighbours driven by the same gear clash where they meet, unless a gap is passing. A gear whose bite is elsewhere covers at least 2 mm of the marble's path.

**Insight and depth.** You need a routine that moves one gear on by a tooth and brings the other two home: "you came back but you have turned", in gears. Difficulty is the length of that routine for the most stubborn gear.

| Kit | Positions | Routine for the most stubborn gear | Farthest start | 11 random scrambles, if gears may be held between clicks |
|---|---|---|---|---|
| Starter | 2,750 | 3 turns | 14 turns | 2 to 9, median 4 |
| Expert | 1,123 | 11 turns | 44 | 2 to 11, median 8 |

A turn is one gear, one way, any distance. The starter kit has no dead ends, and random clicking needs about 6,400 clicks. In the expert kit, 80 positions can only be solved by holding a gear between clicks.

**Theory.** `rotor_interface.md` (every visible hand comes back, yet one shaft has gone round), `gear_map.md` (play in a joint changes which loops exist), `rotations.md` (blocked turns).

**Prior art.** Oskar van Deventer's [Illegal Gear Triangle](https://i.materialise.com/forum/t/illegal-gear-triangle-by-oskar/291) has three odd gears that all turn together, with no goal stated. His [Unstuck Gears](https://i.materialise.com/forum/t/unstuck-gears-by-oskar/3926) asks you to place ten gears so that all turn. I know [Tri-Gears](https://www.puzzleforge.com/wp/?p=157) by title only. Hunters 01 and 08 dropped this idea for half-meshed jams and designs that cannot be undone. With real tooth outlines, 427 random kits never stuck between clicks, and the example kits' moves were identical for backlash from 0.2 to 0.7 mm.

**Biggest risk.** Soft clicks, because holding a gear between clicks opens the shortcuts in the last column. Also, a marble resting on a half-open hole could jam the gears, so let it hang in the lower cage while you play. Check: add the marble to the contact simulation, then print three gears on a pegboard.

## 3. ABOUT FACE

**Five moves bring you to the way out, the wrong way round. The right way round takes 37.**

**First ten seconds.** A bar with a fat end and a thin end is caught in a plate of curved slots. At the edge are a big and a small hole marked OUT. You swing one end, then the other, and the bar walks. Soon it stands on the holes with its feet on the wrong ones.

**Goal and win.** Fat foot on the big hole, thin foot on the small one, and the bar lifts out. A second pair of holes, marked IN, lets you drop it back at once.

**Parts (2).**
- Board, a hexagon 156 mm across flats and 8 mm thick, printed flat. Slots are 5.7 mm wide at the top and spread at 45 degrees to 12.7 mm, so no supports. In the example no piece floats: the smallest island stands on 184 square mm.
- Walker, one piece, printed upside down on its flat top. The feet are cones, 12 and 10 mm wide, on 5 mm necks, 38 mm apart.

There is no assembly. The slot lips hold the feet down everywhere except at matching holes.

**Moves and what blocks them.** Swing one foot while the other stands, or slide both at once, like a ladder round a corner. Every slot is an arc whose radius is the length of the bar. I listed every move the plastic allows, and the list is the same for any play from 0.05 to 0.8 mm. Then 62 million random nudges on two boards found no place outside it.

**Insight and depth.** A round trip brings the bar home either unchanged or end for end. The example has twelve independent loops. Eleven change nothing. One turns you round. So you stop wandering and start testing loops. There are 72 standing places, counting both ways round, with 2.6 choices at each. From "wrong way round on the OUT holes" the exit is 41 moves away, and random play needs about 575. Seeds draw new slots. Difficulty is the distance and the number of loops that do nothing.

**Theory.** `rotations.md`: carry a label along each path and ask what closed paths do to it. `rolling_mission.md`: come back facing another way. `handoff.md`: take away the turning loop and no amount of walking helps.

**Prior art.** The idea is old. In [US1635022](https://patents.google.com/patent/US1635022) (1927) a rider with one fat and one thin pin turns over at an H-shaped passage. [Tandem Maze Too](https://i.materialise.com/forum/t/tandem-maze-too-by-oskar/3658), also by van Deventer, swaps two thick-and-thin bars in a see-through maze with a hidden turning space. I did not find slots of a single radius, so that the bar walks, or a generator that proves which loops turn you.

**Biggest risk.** Binding when both feet must slide at once but the finger pushes one end. Check: a push simulation with friction 0.3 on each such move, then print one cluster of four slots. It is also the least lively of the three.

## For other hunters

- **MOONSTONE (01) could have a marble exit.** I reached the same lock separately, with a marble inside the ball that falls out when one corner's bites line up. Kit `f 6 7 f b a`, bites 3 3 2: 1,216 positions, farthest 20 turns. In 1.5 billion small random turns of the real shapes it never left the allowed positions. See `elbow.cpp`.
- **Any bar that can travel both ways through a crossing can also be twisted there.** That killed my early jacks. The ring with four feet is the fix.

## Exact data for a builder

**SOMERSAULT.** Heights from the axle: board top -7 mm, pit floors -23.6, -20.6 and -17.6. Each pit is two crossed slots 8.6 mm wide, pitch 30. Ridges are 3 mm wide on top and widen 0.18 mm a side per mm of depth. Posts stop 3.5 mm from the leg lines. Feet at (±9.5, ±9.5), neck 4.4, foot about 7.5. Pits are numbered from the bottom left, row by row. `m` takes the middle or short leg, `r` only the short one, `.` any.
- Starter: `. r . / . . . / . . .` (bottom row first), lane 1-4 shut, door at 1. Start in pit 2, short leg east. Route: 2 5 4 7 6 3 4 5 8 7 4 5 2 1.
- Longest 3 x 3: `. r r / . . . / . . .`, lanes 1-2 and 4-5 shut, door at 2. Start in pit 5, short leg up. Route: 5 8 7 4 3 6 7 4 1 0 3 6 7 4 3 6 7 8 5 2.
- 4 x 4: `. m r m / m . . . / . . . . / m . . .`, lanes 2-3, 3-7, 4-5, 9-10 and 10-11 shut, door at 2. Start in pit 6, short leg north, middle leg up. Route: 6 5 9 13 12 8 9 13 12 8 9 5 6 10 14 13 9 8 4 0 1 5 6 10 14 13 9 8 12 13 14 10 6 5 9 8 12 13 14 10 6 2.
- Solver `jack5.cpp`, longest routes `jack3.cpp`, starts beside the door `nextdoor.py`, cheat tests `jack3d.cpp` and `jack3d3.cpp`, pit depths `somersault4.cpp`.

**THREE'S A CROWD.** Centres 36.2 mm apart, root diameter 30.2, pressure angle 20 to 25, bite radius 8.5 centred 20.9 mm from the axle. Tooth masks, in the programs' order:
- Starter: `000101100011001 100111111111111 100101010110101`
- Expert: `100110101111010 100111011001111 100111010101111`
- `gapkit.cpp` (moves and clearances), `gapturn2.cpp` (holding between clicks), `gapclean.cpp` (kits with no dead ends), `gapblind.cpp` (random clicking).

**ABOUT FACE.** Nodes sit on a 38 mm triangular grid. Number them in this order: q from -2 to 2, then r from -2 to 2, keeping |q + r| ≤ 2. The place is 38 x (q + r/2, 0.866 r) mm. OUT is nodes 12 (big) and 7 (small). IN is 4 (big) and 3 (small), chosen so that no other pair of holes lets the bar out.
- Slots as from-to/centre: 0-4/1, 0-1/4, 1-5/4, 2-6/5, 3-8/7, 4-9/5, 4-1/5, 5-2/1, 7-12/8, 7-8/12, 7-3/8, 8-13/12, 10-11/6, 10-6/5, 12-16/13, 13-9/8, 14-18/17, 15-11/10, 17-18/14, 17-14/13, 18-15/14.
- `./walker13 2 16 1 1 0` searches for boards and prints the route, loops, islands and nudge test. The search is timed, so a slower machine may find another board.

## Killed

**Tested by program**
- **SHUT THE DRAWERS** (push one in, another pops out): 16 pushes click to click, but 5 once a drawer may stop between clicks.
- **Jack between floor and roof**: it can be twisted at every crossing, and closed lanes cut the roof into loose islands.
- **Jack in crossed grilles**: it cannot roll at all, only shift about 2 mm.
- **Sofa out of a house**: 4,856 floor plans and never a forced detour.
- **Star walk** (a pin among notched wheels): 26 steps, but about two choices each and some 20 parts.
- **Ring on a grooved ball**: only 24 positions and 13 moves.
- **Trapped-marble ball**: the same lock as MOONSTONE, so passed on above.
- **Thin slots for ABOUT FACE**: 47 moves instead of 45, not worth an extra rule.

**Killed by thinking**
- **Loose KEYED CUBE**: a cube you can pick up is an honour rule.
- **Gear rolling down toothed lanes**: you just keep going round, and it loses mesh at junctions.
- **Planets swapping suns**: a gear cannot touch two suns and still roll.
- **Planetary or row-shift gear alignment**: plain arithmetic once you see it.
- **Geneva-wheel odometer**: counting, not choosing.
- **Two-hand clock with a reversing lever**: one loop, repeated.
- **Camshaft table** (make all followers flat): each cam can be set on its own.
- **One-crank marble clockwork**: no decisions.
- **Lost-motion ring stack**: a combination lock with one trick.
- **Nested gyroscope rings**: every ring turns freely, so nothing blocks.
- **Ball on spherical gears**: the mesh is too risky to print.
- **Helical-track cylinder**: Revomaze territory, and blind.
- **Nuts on a two-way screw**: shallow.
- **Commutator winding wheels**: nobody would guess the goal.
- **Turnstile puck**: [ThinkFun Turnstile](https://mypuzzlecollection.blogspot.com/2014/01/turnstile.html) exists.
- **Crossing carousels**: twisty-puzzle territory, covered by others.
- **Sliding puzzle or shuttle on a ball**: Henry Segerman has done both.
- **Rolling tetrahedron**: each place fixes the way up, so there is no surprise.
- **Rolling cones, kaleidocycle**: pretty, with nothing to decide.
