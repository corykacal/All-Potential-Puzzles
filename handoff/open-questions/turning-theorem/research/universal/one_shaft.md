# Puzzles around one shaft

Status: read a second time, with repairs listed under [Second reading](#second-reading). The results for a plain shaft and for threads of one lead are in Lean. The results for mixed threads are written proofs, and the case of four parts also rests on a table made by a program. What is missing is listed under [Open](#open).

Rings, drums, nested sleeves, lock dials and maze cylinders have one thing in common. All their parts turn about one axis and slide along it. **For such puzzles whole clicks are enough.** Continuous turning and sliding, with many parts at once and at different speeds, reaches nothing that a search by clicks misses. The same holds when every sloped face climbs like one and the same thread. It can fail when a thread meets level faces or a second thread. Then more stops can be needed. There are always finitely many, and they are found by solving linear equations.

| Result | Status | Where |
|---|---|---|
| A motion on the shaft is a sliding motion of the unrolled puzzle | lean | `run_iff_unrolled` |
| Whole clicks and whole slides of groups reach everything | lean | `run_iff_clicks`, `run_iff_rounded` |
| The steps keep the count of full turns | lean | `unrolled_iff_clicks` |
| A search by clicks is complete | lean | `search_complete` |
| Two places that both fit, with no motion between them | lean | `sealed_pockets` |
| The same with gaps between printed parts | lean | `printed_iff_clicks` |
| Single parts are enough when all of them are full rings or short bent blocks | lean | `single_clicks`, `run_iff_single` |
| Two parts that only turn together | lean | `clutch_needs_both` |
| Any threads and level faces have a finite list of stops | written. The idea is known, only the step to a shaft is added | [below](#any-threads-have-a-finite-list-of-stops) |
| One matched thread and level faces, up to four parts, need no stop between clicks | written, with a computed table | [below](#a-matched-thread-and-level-faces) |
| Five such parts can need a half click | written, and checked by two programs | [below](#five-parts-can-need-half-a-click) |

The Lean file is [`CylinderMotion.lean`](../../proofs/CylinderMotion.lean). It builds on `GridMotion.lean`. The program is [`one_shaft.py`](../../lab/one_shaft.py) with [`test_one_shaft.py`](../../lab/test_one_shaft.py).

## The model

Cut a full turn into N equal **clicks** and the shaft into equal **layers**. Cut the space around the shaft into **rings** at every radius where the pattern of some part changes. Inside one ring no pattern changes with the radius. In every ring a part fills some cells. A cell is one click wide, one layer high and as thick as the ring. The pattern may be different in every ring, and it may be infinite, like a housing. So a part can be a ring with teeth, a drum with a maze in its side, or a sleeve with windows. Two sleeves, one inside the other, may touch. They are in different rings, so they do not block each other there. The walls of a cell point straight at the axis. A peg with parallel walls is covered by the section on [gaps](#gaps-between-printed-parts).

A part has a place. The place says how far the part is turned and how far it has slid. Turning by N clicks gives the same place again. An arrangement is **clear** when no point lies inside two parts. Faces may touch. A **motion** gives every part a place at every time. The places change continuously, and every arrangement on the way is clear. Parts that are fixed, like the housing, stay at whole places.

An arrangement is **whole** when every part is turned by whole clicks and has slid by whole layers. A **whole step** turns one group of parts by one click or slides one group by one layer.

**Threads.** The top and bottom faces of the cells may also climb like a screw thread. Let every sloped face in the puzzle climb L layers in a full turn. L is a whole number, and a left-handed thread has a negative one. Then measure heights from the thread and not from the table. In these readings the faces are level, and the part that turns along the thread does not change its height. The only difference is that the same place has a reading L layers lower after a full turn. A plain shaft has L = 0. For a thread, the first kind of whole step is a click along the thread.

**Unrolling.** Write the turn as a number on a line and let every pattern repeat after N clicks. Turning about the one axis adds the same angle to every point of the part, so in this picture a turn is a slide. This is the only fact about turning that is used. It fails for a part that can turn about a second axis.

## Whole clicks are enough

**Theorem (lean).** Take finitely many parts on one shaft, with a plain shaft or one common lead L. Let g and h be whole arrangements.

1. A motion leads from g to h exactly when whole steps lead from g to h. On the way only the arrangements after each step have to be clear. The motion between them is then clear by itself.
2. If the two ends are not whole, the same is true after every reading is rounded down.
3. If the turns are kept as numbers on the line, the steps also end with the same number of full turns for every part as the motion.

*How it is proved.* A place on the circle has at most one reading in a stretch shorter than a full turn. So a moving place can be followed without a jump for a short time, and by the usual argument about time without gaps for all times. Any two readings of one place differ by full turns. So every motion becomes a motion of the unrolled puzzle, and the other way round. Two parts overlap on the shaft exactly when some copies of their cells overlap on the unrolled plane. That gives one distance rule for every pair of cells and every number of full turns between them. `GridMotion.lean` shows for all such rules that rounding every reading down turns a motion into whole steps, one direction at a time. It allows infinitely many cells, which is needed here. The part that is done again is the converse, because parts only meet inside one ring.

**The number of full turns is not a hidden setting.** Which motions are open depends only on the places. The count of full turns is an extra reading for those who want it, for example for a dial that drags the next one along.

## What a solver can use

**Corollary (lean, `search_complete`).** For every puzzle around one shaft this search is complete and never wrong.

- A state is a turn from 0 to N - 1 and a layer for every part.
- A move turns a group of free parts by one click, or slides it by one layer.
- A move is allowed when no cell of the grid is used by two parts afterward.

With m moving parts and a housing that leaves each of them at most H heights, there are at most (N H)^m states. Nothing between two clicks has to be looked at. The groups are needed in general, but see [below](#when-single-parts-are-enough). `search` in the program does this. On 60 random puzzles in which something moves, with leads from -1 to 2, a search by half clicks and half layers found the same whole arrangements. The theorem can also say no: `sealed_pockets` is a pin that fits into two closed pockets and can't get from one to the other.

## Gaps between printed parts

Printed parts are smaller than their cells, so a part can rest a little off its click. Cut every click and every layer into fine pieces, as fine as you like, and let every part be made of these pieces. Let it stay inside its full cells. In every ring, let there be one radius where every part, a little way in and out, contains each of its cells trimmed by its own trim on all sides. The **gap** of two parts is the sum of their trims.

**Theorem (lean, `printed_iff_clicks`).** Let m parts move. If m + 1 gaps are less than one cell, in the turn and in the height, then the printed parts reach exactly the same whole arrangements as the full cells.

The gap between two rings, measured along the radius, does not count, as long as every part stays centered on the axis.

*Other shapes (written).* The parts don't have to be made of fine pieces. A part that lies inside its full cells and contains the trimmed cells around the one radius is enough, for example a peg with parallel walls. It is never blocked more than the full cells and never less than the trimmed cells, and by the theorem these two reach the same whole arrangements.

*In degrees.* A gap of g mm at the radius r mm is an angle of 2 arcsin(g / 2r), close to 57.3 g / r degrees. One click is 360 / N degrees. So the same gap in mm takes the largest share of a click at the smallest radius. It is enough that, at the smallest radius r where parts meet,

**(m + 1) times 2 arcsin(g / 2r) is less than 360 / N degrees, and (m + 1) g is less than the height of a layer.**

The first condition says almost exactly that (m + 1) g is less than 2πr / N, the length of one click at that radius. The angle is larger than g / r by less than one part in ten thousand in the table below. For thick rings it is enough to test one radius in each ring, if all parts of the ring still have their cells there. The outermost such radius is best.

On a thread measure the height of the gap straight up along the shaft. It is larger than the gap at right angles to the sloped face, by the factor √(1 + s²), where s is the slope of the thread at that radius.

| Clicks in a turn | Smallest radius | Gap | One click | One gap | Moving parts covered |
|---:|---:|---:|---:|---:|---:|
| 12 | 10 mm | 0.4 mm | 30° | 2.29° | 12 |
| 12 | 20 mm | 0.4 mm | 30° | 1.15° | 25 |
| 24 | 15 mm | 0.4 mm | 15° | 1.53° | 8 |
| 36 | 20 mm | 0.4 mm | 10° | 1.15° | 7 |

The table assumes layers of at least the matching height, for example more than 5.2 mm in the first row. Beyond the last column nothing is claimed in either direction. Tilting in the gaps and shifting sideways off the axis are not covered.

## When single parts are enough

Call a part **bent block** when it fills some clicks in a row, some layers in a row, and any set of rings. If it fills all N clicks it is a full ring.

**Theorem (lean, `single_clicks`).** On a plain shaft let every moving part be a bent block. Add up the lengths of those that are not full rings. If the sum is less than N clicks, every group step can be replaced by steps of single parts, at most one for every part.

*Proof in words.* A full ring turns in its own place, so it can always go first. In a slide along the shaft the block that is furthest ahead can go first. In a turn, a block that cannot go alone pushes another block of the group, which starts where the first one ends. Follow the chain of pushes. If nobody could go first, the chain would come back to a block it had already used. Then the blocks on it, each counted once, would fill one or more full turns. That is N clicks at least.

**The bound cannot be raised (lean, `clutch_needs_both`).** Let one layer of a housing be open all round. Put a tab of one click into it and a second part that fills the other N - 1 clicks. Neither part can move alone, and both can turn together. The lengths add up to exactly N. For N = 2 both parts are single cells, which is the smallest example. It is a dog clutch without play. `test_single_blocks` tries random blocks in two rings and two layers. None of 871 puzzles with a sum below N needed a group. With a sum of exactly N, 69 of 213 did.

Parts that are not blocks can also be hooked together along the shaft, as in `hook_needs_groups` of `GridMotion.lean`.

## Which threads are covered

| Faces in the puzzle | Are whole clicks enough? |
|---|---|
| Walls along the shaft and level faces | Yes. This is the plain shaft |
| Walls along the shaft and threads of one lead, also with several starts | Yes, with clicks along the thread |
| One thread and level faces that can touch | No. One part may have to turn while another slides. From five parts on a half click can be needed too |
| Two threads of different leads | No. Two parts are enough to need a stop between clicks |

A nut with flat ends is in the third row as soon as its end can touch a flat face. If flat ends never touch, leave them out of the cells and use the second row.

With mixed faces it is also no longer enough to look at the ends of a step. A pin can fit into a slot at two places one click apart and be blocked between them.

### A nut and a bolt

A nut can turn but not slide, because level faces hold it. A bolt can slide but not turn, because it is keyed to the frame. A thread joins them. When the nut turns by one click, the bolt slides by one layer. In this one motion neither part can move alone, and they cannot turn together or slide together. So no whole step of a group is possible, although the puzzle moves. This is the lead screw of any vise.

### Two threads, two parts

Let a pin of one part run in a slot of the other. The top and bottom of the pin are level, and its two sides climb along a thread of two layers a click. The slot is exactly as wide as the pin. It starts one layer up and comes down along a thread of two layers a click. Halfway between two clicks it meets a level slot, and the pin leaves along that. Write the turn in clicks and the height in layers. The pin goes from (0, 1) to (-1/2, 0) and on to (0, 0). Both ends are whole. Seen along the two leads the pin is a rectangle in a slot shaped like an L, so it can only follow the slot, and the corner at half a click is the only stop that matters between the ends. The shape of the pin is important. A pin with walls along the shaft and one full cell in size would slip straight down from (0, 1) to (0, 0), because the two arms of its slot overlap. In general, two leads that differ by k layers a click meet at multiples of 1/k of a click.

## Any threads have a finite list of stops

That finitely many places are enough is known for all rigid parts, also when they turn about many axes (Schwartz and Sharir 1983). On a shaft the list is simple, because unrolling makes every turn a slide. Motions of parts that only slide have been searched along corners, edges and cells since the 1980s, see [Earlier results](#earlier-results). So the idea of the proof below is not original. The proof is written out because the next section builds on it.

Here the parts turn and slide as before, but the cells can be any polygons. Unroll each ring and let its cross section be made of finitely many convex polygons. Their sides can be walls along the shaft, level faces, or threads of any leads. Let only finitely many different cross sections occur, and let a housing keep the height of every part within bounds. One part is the frame and stands still. With n parts an arrangement is a list of 2(n - 1) numbers.

Two polygons of different parts overlap when the difference of the two places lies inside a certain open convex polygon, whose sides have the directions of the sides of the two. So every side gives one linear equation between the places of two parts. It says that two faces lie in one plane or on one thread. Call it a **contact**. Every pair of polygons and every full turn between them gives its own contacts. For every moving part add the contacts "turned by a whole number of clicks" and "at a whole layer", whether parts touch there or not. They only serve to cut the space into bounded pieces.

A **stop** is a clear arrangement fixed by 2(n - 1) independent contacts.

**Theorem (written, a known idea carried over to a shaft).** Up to full turns there are finitely many stops. If a motion joins two stops, a chain of straight moves from stop to stop joins them. In each straight move 2(n - 1) - 1 independent contacts stay as they are, so all parts move at fixed ratios of speed. Every clear arrangement that is not a stop can go straight to one.

*Proof.* The contacts are planes in the space of arrangements, and only finitely many meet any bounded region. They cut the space into faces of all dimensions. Every face is a bounded convex set because of the added contacts. On one face every contact keeps its sign, so a polygon pair overlaps on the whole face or nowhere on it. Hence the clear arrangements are a union of faces. This union is closed, since overlapping is an open condition. So with every face it contains the whole closure of the face, its edges and its corners. The corners are stops.

Take a motion between two stops. It runs through finitely many closed clear faces. The times spent in each of them form a closed set, and these sets cover the whole time, which is connected. So there is a chain of these closed faces from the start to the end in which each one meets the next. The common part of two closed faces is a union of faces, so it contains a stop. In one closed face, a bounded convex polytope, any two corners are joined by edges. Put the edges together. Along an edge all but one of the independent contacts stay as they are. A clear arrangement inside a face goes straight to a corner of its face. ∎

So all stops are found by solving small systems of linear equations. No search through angles is needed. The list can be long, because every choice of 2(n - 1) contacts has to be tried.

What differs from Hopcroft and Wilfong: they ask that all parts stay in touch and that all sides run along two directions. Here sides have any direction, parts need not touch, and a part can go all the way around. The added contacts at whole clicks and layers take the place of their demand to touch.

## A matched thread and level faces

Let the puzzle have walls along the shaft at whole clicks, level faces at whole layers, and one thread that climbs exactly **one layer in one click**. A puzzle with one thread can often be brought to this form. Choose the click as the turn in which the thread climbs one layer. A full turn and all walls must still come out at whole clicks. All corners of the cells are at whole places, so the contacts say that a difference of turns, of heights, or of height minus turn is a whole number.

**Theorem (written, with a computed table).** With at most four parts, the frame included, every motion between two whole arrangements can be replaced by a chain of straight moves between whole arrangements. Every arrangement on each move is clear.

*Proof.* By Cramer's rule a stop fixed by contacts with determinant d has readings that are multiples of 1/d. The program went through all choices of contacts. For two and three parts every d is 0 or 1. So every stop is whole, and the theorem above gives the claim.

For four parts d is 0, 1 or 2, and 2 occurs for exactly six choices. In each of them the six pairs of parts have one contact each, two pairs of each kind, and the two pairs of one kind have no part in common. Up to whole shifts these choices have 192 stops that are not whole. The program checked two facts for all of them. Each pair of parts is on exactly one contact and strictly between all others. If one of the six contacts is given up and the other five are kept, the next stop is whole in both directions.

Let v be such a half stop on the chain, with the whole stops w before it and w' after it. Near v, each pair of parts is clear on its contact, or on its contact and one side of it, or everywhere, because it is near no other contact. So the clear arrangements near v are found by choosing for each of the six contacts one of "equal", "at least", "at most" and "free", independently. If w and w' lie on one line through v, the straight move from w to w' runs through v and is clear. Otherwise w and w' give up two different contacts. Then both contacts can be given up together near v. The face spanned by the two directions is clear, and its closure contains w and w'. It is convex, so the straight move from w to w' is clear. ∎

For three parts the straight moves have 15 directions. In nine of them one part or both move by a turn, a slide or a click along the thread. In the other six the two parts move in two different ways at once, and the difference is the third way. The nut and the bolt are one of these.

### Five parts can need half a click

D is the frame. The parts A, B, C and E are joined by pins in slots. Every pin is one square cell, and every slot is the track of its pin. The slots are straight or have one square corner, so here a pin can only follow its slot. Each slot has a ring of its own. Every part starts at (0, 0), and N is at least 4.

| Pin and slot between | Kind | Meaning |
|---|---|---|
| A and D | thread | A is at (a, a) with a from 0 to 1 |
| B and D | level | B is at (-b, 0) with b from 0 to 1 |
| C and D | along the shaft | C is at (0, c) with c from 0 to 1 |
| B and C | thread | b = c |
| E and B | along the shaft | E has the turn of B |
| E and C | level | E has the height of C |
| E and A | a slot with one corner | E minus A runs from (0, 0) to (-1, 0) and on to (-1, -1) |

So E is at (-b, b), and E minus A is (-a - b, b - a). On the first leg of the last slot b = a, and a + b is at most 1. On the second leg a + b = 1, and b is at most a. So a goes from 0 to 1 while b goes from 0 to 1/2 and back to 0. There is no other motion. At both ends all parts are at whole places. At the end only A has moved, by one click along its thread. It could not do this alone, because the corner of the last slot is in the way. B, C and E have to step aside by half a click or half a layer and come back. They turn round exactly there, so a search that stops only at whole clicks and checks its moves finds nothing.

`arrangements(*FIVE)` in the program computes the whole set of arrangements from the slots. It is exactly these two straight pieces. `test_pins_as_polygons` finds the same from the areas of the pins and slots alone. So four in the theorem cannot be replaced by five.

The five parts can be solid nested sleeves. Give every joint its own stretch of the shaft, five layers high. No two parts ever shift against each other by more than one click or one layer. So where a pin passes through a sleeve that it does not act on, a window of three clicks and three layers is large enough. With N at least 4 some wall is left beside every window, and every sleeve stays in one piece. How to put the sleeves together is not treated.

## Which puzzles are covered

**Covered**, as long as their parts are made of cells as above:

- drums and rings that turn on a common shaft and shift along it, with or without teeth and windows,
- the Babylon Tower and its relatives, where rings turn and balls move up and down in their grooves, if each ball is replaced by a cell. The balls are parts that are carried round by the rings,
- barrel puzzles with turning drums and plungers that slide along the same axis,
- dial padlocks, whose shackle slides along the shaft through the gates of the dials, and dials that pick each other up by pegs,
- maze cylinders with level passages and passages along the shaft, also when several nested sleeves each have a maze,
- nuts, screws and sleeves with threads of one lead, without level faces that touch.

**Not covered:**

- any part that can turn about a second axis, like a cube, a pyramid or a cylinder puzzle with half turns across its axis,
- parts that move toward the shaft or away from it, like the fence of a safe that drops into the wheels, or a ball pushed out by a cam,
- gears on parallel shafts,
- springs, gravity, tilting in the gaps and shifting sideways off the axis.

## Earlier results

- `GridMotion.lean` and Alpert, Bauer, Kahle, MacPherson and Spendlove, [Homology of configuration spaces of hard squares in a rectangle](https://arxiv.org/abs/2010.14480), Theorem 3.5. The space of placements of equal squares in a rectangle shrinks onto the whole placements. That keeps loops, which is more than reachability.
- Wawrykow, [A discrete model for surface configuration spaces](https://arxiv.org/abs/2504.10406), does this for equal squares on a torus and on surfaces with more handles, with at most one hole. A cylinder is not treated there.
- Hopcroft and Wilfong, [Reducing multiple object motion planning to graph searching](https://doi.org/10.1137/0215055), SIAM Journal on Computing 15 (1986). Flat parts with sides along two directions only translate. If a motion between two corners of the space of touching arrangements stays in touch, then there is one along the edges. Only a summary of the abstract was read.
- Hopcroft and Wilfong, [Motion of objects in contact](https://doi.org/10.1177/027836498600400403), International Journal of Robotics Research 4 (1986). Two objects that can go from one touching position to another can do so without losing touch, also when they turn. It has no list of stops. Aronov, de Berg, van der Stappen, Švestka and Vleugels, [Motion planning for multiple robots](https://link.springer.com/content/pdf/10.1007/PL00009476.pdf) (1999), say that it needs a space that can be shrunk to a point. Places around a shaft are not such a space. Only summaries of the 1986 paper were read.
- Schweikard and Schwarzer, [Detecting geometric infeasibility](https://research.uni-luebeck.de/en/publications/detecting-geometric-infeasibility/), Artificial Intelligence 105 (1998). A complete search for the motions of many parts that only translate. It walks through the cells cut out by planes in the space of arrangements. With unrolling this is the nearest earlier result to the finite list of stops. Only a summary of the abstract was read.
- Schwartz and Sharir, [On the piano movers' problem II](https://www.math.tau.ac.il/~michas/ss2.pdf) (1983). Finitely many cells for all rigid parts, turning included (`finite_motion_map` in `index/known.md`).
- Bell, [An initial attempt at a mathematical treatment of translational coordinate-motion puzzles](https://archive.bridgesmathart.org/2024/bridges2024-187.pdf), Bridges 2024. Puzzles in which several parts have to slide at once at fixed ratios, like the nut and the bolt here. Turning is left out.
- [Wheels as well as sliders](crossbar_retract.md#wheels-as-well-as-sliders) treats wheels and sliders that block each other at fixed stations. There the space keeps its loops too. Parts that carry each other round, groups, and the distance between two moving parts are not part of that model.

No earlier result was found for parts of any shape on a shaft, for threads, or for the numbers four and five above. That says only that the searches found none. Searched were combinations of hard squares or rods with cylinder, ring, annulus and periodic strip, coaxial rings, screw and helical motion planning, combination locks, barrel puzzles and maze cylinders. The second search added parts that only translate, spaces cut by planes, assembly planning and squares on a torus.

## Open

- How small can the steps between stops get for a matched thread, level faces and n parts? The answer is 1 for n at most 4 and at most 1/2 for n = 5.
- Does the space of arrangements on a shaft keep its loops when it is reduced to whole steps? For equal squares on flat surfaces it does.
- Which puzzles with parts that also move toward the shaft are covered by clicks?

## Second reading

The Lean file was read word by word and run again, with no axioms beyond the three usual ones. The examples and the table for four parts were rebuilt with separate programs.

| Claim | Verdict |
|---|---|
| Motion on the shaft and motion of the unrolled puzzle, for any number of parts (`run_iff_unrolled`) | right. Every part is unrolled by itself, and the distance rule is then checked for all full turns at once |
| From real solids to cells | right after repair. Radii where sleeves touch must not count as rings. Full rings and cells that touch along an edge cause no trouble |
| Whole clicks and the complete search | right. `sealed_pockets` shows that the answer can also be no |
| The count of full turns is kept | right, but no Lean theorem said it. Now `unrolled_iff_clicks` |
| The gap rule in degrees | right after repair, and the table is right. The rule in mm ignored the small difference between arc and chord. A layer of exactly 5.2 mm is not enough, it has to be higher. Sideways shifts and sloped faces were not mentioned |
| Single parts are enough below one full turn, and can fail at exactly one | right, but only for full rings and bent blocks. The index entry had left that out. No exception in 2420 random puzzles of a separate program, nor in the 871 of the added test |
| Two leads that differ by k layers a click | right after repair. A square pin of one cell escapes, a pin with slanted sides does not |
| Finitely many stops | right, but overstated as a result of this note. The idea is known |
| Four parts with one matched thread and level faces | right. The table came out the same: 6 rigid sets of contacts with determinant 2, 192 half stops, all simple |
| Five parts can need half a click | right. Found again from the areas of pins and slots for N = 3, 4 and 6 |

Repairs in the Lean file: two added theorems and a clearer header. No statement was changed. Added tests: `test_pins_as_polygons` and `test_single_blocks`.

Not checked: the two papers of Hopcroft and Wilfong and the work of Schweikard and Schwarzer in full, and whether the five sleeves can be put together.
