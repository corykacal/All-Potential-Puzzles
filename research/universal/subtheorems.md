# What the universal theorem still lacks

The strongest result for the plate box is a correspondence between **ways
of solving**. Fix both physical endpoints, including all hidden parts.
Every abstract path class between their readings has a physical representative,
and two representatives deform into one another exactly when their readings
do. This is stronger than deciding whether a goal is reachable. It allows
changes of timing. A rod may need time to move while the display waits.

[The map](../../INDEX.md) explains the step codes and evidence levels.
See the [sliding proof](plate_paths.md), the [extension to free rotations](plate_turns.md)
and the [bound against shortcuts](plate_turn_bounds.md).

## What the earlier review established

The [original collection of checks](https://github.com/corykacal/All-Potential-Puzzles/blob/419888b29bbe223d8bffdfdf90a91bcfa97664ac/research/unified/STATUS.md)
distinguished written reviews from drafts and finite experiments. In that
collection the distance result depended on measuring travel through windows,
the hidden-part design needed a correction, and part of the proof about
immediate departure was still conditional. The main claim about combining
rules, topology and price in four moving parts remained unconfirmed.

The current evidence differs by model.

| Question | Evidence and limit |
|---|---|
| Can a single loose body carry the topology? | The [reviewed construction](one_body.md) covers every nonempty finite complex of dimension at most two, hence every finitely presented fundamental group. Lean checks the ideal contact model. The true rotations and the topological conclusion have a written proof. |
| Can a physical measurement give exact solution prices? | [Two loose movers](loose_distance.md) suffice for command graphs with a windowed meter. Counting all raw travel at nominal prices can fail. |
| Can the player act without knowing the full state? | The [corrected hidden-part design](hidden_parts.md) preserves the stated strategy costs under ideal guides and restrictions on prices. The [departure criterion](departure_criterion.md) now has a written review of both halves. |
| Can one compact mechanism do all of this? | The [combined construction](one_machine.md) remains a draft. A bound on the number of moving bodies alone leaves the complexity of their surfaces and the precision of their coordinates unspecified. |

## The theorem we are after

**For puzzles.** Compile a finite rule system into a closed box. Between
prescribed full arrangements, a play with exactly $k$ displayed changes
should exist precisely when the puzzle admits a solution with $k$ moves.
Preserve relations between solutions as well as their lengths. Account for
the description size of the solids and a range of manufacturing errors.
For directed moves specify the irreversible mechanism and how it resets.

**For motion in space.** The same for anything that rigid parts can do, with travel, hidden information and waiting included.

## What is settled

| Part of the puzzle theorem | Where |
|---|---|
| A finite puzzle is a machine of two-position pieces with rules on at most three pieces exactly when its moves can be reversed. A move may change many parts at once | `UniversalPuzzle.lean` `machine_iff_undoable` |
| The size follows a circuit that checks one move | `UniversalPuzzle.lean` `small_machine`, `CompactMachine.lean` |
| Reversible and one-way puzzles are one theorem. One box of solid blocks with one latch plays every puzzle with at most N positions, and the latch is needed exactly when some move can't be reversed | [OneLatch.lean](../../proofs/OneLatch.lean) `one_latch`, `every_puzzle`, `one_way_needed`. The latch rule is assumed there |
| One machine plays all puzzles of a given size after its switches are set | `UniversalPuzzle.lean` `one_box`, `CircuitBox.lean`, `SlimBox.lean` |
| Every list of such rules is a closed box of loose blocks that can be put together. Solutions keep their exact lengths | `PlatesOnRods.lean` |
| One fixed box plays everything on n plates when one loose key is exchanged | `UniversalBox.lean` |
| Continuous sliding and small gaps between printed parts preserve reachability between whole arrangements | `GridMotion.lean` |
| Reading all plates in the sliding box preserves the full clause complex and all solution classes with fixed endpoints | `SlidingPlates.lean`, `PlateHomotopy.lean`, `PlatePaths.lean` |
| Unrestricted turns preserve these classes from correct assembly for every sufficiently small independent trim of a fixed cover | [The free-motion proof](plate_turns.md), written. `PlateTurns.lean` checks the locking and roll inequalities. `PlateReverse.lean` and `PlateTilt.lean` check parts of the two obstructions |
| A finite simplicial complex given by its faces can be embedded as a strong deformation retract in such a box | [The face construction and part count](plate_turns.md#building-a-prescribed-space) |
| The inverse of the longest dimension is the right order of clearance to prevent loss of nominal classes. A calibrated graph display also gives contractible solution components at every budget for sufficiently small controlled trim | [The geometric bound](plate_turn_bounds.md) and [the travel proof](plate_turns.md#solution-families-at-a-travel-budget), written |
| For reversible graphs a box with a number of movers linear in picture size and gate count keeps the reduced solution word, including under controlled trimming | `NoIdleLoops.lean` and the [continuous graph proof](plate_paths.md#reading-a-reversible-puzzle-graph), written |
| The machine can have exactly the loops of the puzzle, in logic | `NoIdleLoops.lean` `exact_iff_undoable`, `LoopsKept.lean` |
| The player can play every solution without seeing the hidden pieces | `BlindPlay.lean` |
| Limits. Rules on two pieces are not enough, some hidden work is unavoidable, and the number of switches is exact | `PuzzleLimits.lean`, `SwitchCount.lean`, `OneKey.lean` |

`PlatesOnRods.lean` is the solid version of `machine_iff_undoable`. Its theorem `box_iff_undoable` takes one half of `machine_iff_undoable` as a hypothesis, and the two files were joined in one run of Lean.

**One small solid box for all reversible puzzles.** This follows from the files above. `machine_box` of `PlatesOnRods.lean` turns every list of short rules into a box with one plate for each piece and one rod for each rule. The list of `one_slim_box` therefore gives one box with at most 165 M parts, where M = N (log N + 1), N = 2 n + 3 g + 1, and g gates check a move between two pictures of n bits. The switches are plates too. They are set once and then left alone. The step that is not written out in Lean is that the other plates and the rods can do everything while the switches rest. It is part of item 5. `OneLatch.lean` proves a related restriction for its own construction.

## What is missing

### 1. A physical realization of the latch law

- **Statement.** Realize a latch that can slide in at any time and can be pulled out only while its release button is in. Account for the reset and the legal motions of the added parts.
- **Why it is needed.** Every motion of passive rigid parts subject only to collision constraints can be run backward. Directed moves require a physical source of asymmetry.
- **Status.** [OneLatch.lean](../../proofs/OneLatch.lean) proves the discrete construction with that rule, preserving the exact number of visible changes. [FallingLatch.lean](../../proofs/FallingLatch.lean) realizes the rule in whole cubes with three dominoes, one of which falls whenever it can (`falling_latch`). The falling part is the source of irreversibility. Joining it to the plates of the box, its tolerances, its reset and its interaction with continuous motion are open.
- **Published?** Self-closing doors and doors with an opening and a closing path simulate every finite gadget, one-way ones included (`door_gadgets`, `motion_gadgets`). There a token walks through many copies of the door and lengths are not counted. No source was found for one latch in all, exact lengths and solid parts.
- **Beyond puzzles.** One asymmetric rule suffices in the model. The number of physical parts needed to enforce it is a separate question.

### 2. A useful clearance for parts that turn

- **Statement.** Take the box of plates and rods with a gap below a stated width. Motions that may tilt and turn the parts reach the same whole arrangements as whole steps.
- **Why it is needed.** Real parts are never held exactly. A rod is thinner than its window and can tilt.
- **Status.** [Settled for each fixed design](plate_turns.md) on the components reached from correct assembly. The sufficient threshold for independent face retreats is computable. [An end-for-end installation](plate_turns.md#a-rod-installed-end-for-end) can add a component. A single positive fraction of a cell fails across all sizes. [A long plate](plate_turns.md#why-the-gap-must-depend-on-the-design) can tilt across a full stroke at trim 5/(8m+2) with m rods. [Pure sliding](plate_paths.md#a-sharp-bound-for-trimming-boxes) has a sharp uniform bound.
- **First step.** The [inverse length bound](plate_turn_bounds.md) already rules out shortcuts, even with rough material. For a cover by cells and face-adjacent pairs, determine whether the same order of clearance excludes additional solution classes.

What is known about turning in general:

- Finitely many rigid parts always have a finite map, also when they turn. The space of arrangements splits into finitely many connected cells, and it can be computed which cells touch (`finite_motion_map`). So every such mechanism already is a finite reversible puzzle. Its positions are the cells, and a move passes from a cell to a touching one. By `box_iff_undoable` a box of blocks that only slide plays the same graph. This is a short deduction and has not been written out. It covers jumbling puzzles such as the Helicopter Cube, robot arms and hinged chains, as long as the number of rigid parts is finite.
- The general map is far too large to use, and it says nothing about the fewest moves of a hand.
- A puzzle jumbles when its turns get blocked halfway and no finite number of extra cuts opens them. For two overlapping turning discs it is known when that happens (`two_disc_jumbling`). For solids no theorem was found (`jumbling_solids`).

What a puzzle version would add: a finite list of stops read directly from the axes and cuts, namely the angles at which another turn becomes possible, a proof that every motion is a walk between these stops, and a bound on their number. Then a jumbling puzzle could be solved and redesigned like any other graph.

### 3. How much of a solution a meter must see

- **Statement.** Different ways to solve stay different when the parts turn. The stronger question is whether one can fix the graph progress intervals for every budget before choosing the trims.
- **Why it is needed.** It would let the same calibrated meter work on every copy of the box at every budget.
- **Status.** Ordinary classes agree for [free rigid motion](plate_turns.md). With a [finite choice of progress intervals](plate_turns.md#solution-families-at-a-travel-budget), each affordable reduced walk gives one contractible component at every budget. A fixed selection works along any given ray of trim rates. [Arbitrary surface detail](plate_turns.md#arbitrary-fine-detail) can add loops with or without turning.
- **First step.** Determine whether the exceptional progress levels in the product argument can fill an interval as the ratios of small trims vary.
- **Published?** Shapes of solution spaces of rules on three switches are known to be universal (`solution_topology`). The [plate box](plate_turns.md#building-a-prescribed-space) implements them with loose rigid solids. The graph meter also constrains prices.

### 4. Full shape at small size

- **Statement.** Holes of every dimension are kept, and the size follows a circuit that checks the legal positions.
- **Status.** Written proof if a circuit checks whole faces (`compact_topology`). Open if only single positions are checked. For general circuits the test for a face is as hard as proving that a formula has no solution.
- **Needed for.** The theorem about motion in space. The puzzle theorem can do with item 3.

### 5. One small box for everything, one-way moves included

- **Statement.** One box of solid blocks with one latch plays every puzzle, reversible or not, whose moves are described by a circuit with g gates on pictures of n bits. Its size grows like (n + g) log (n + g). The switches are set once and rest during the play.
- **Why it is needed.** The box of `one_latch` has about 3 N^2 parts for N positions. That is small for small puzzles and hopeless for a Rubik's Cube. This box would be small for both, and it would put the finished parts of the puzzle theorem into one statement.
- **Status.** A construction, not written in Lean yet. Keep two pictures of the position. While the latch is out the first one is read and has to be complete, and while it is in the second one is. The other picture can be changed freely, and when it is complete the circuit has to allow the move from the first to the second. While the button is in both pictures are complete and equal. A picture is complete when its bits agree with a second copy of them and a flag is off. So two complete pictures are never one move apart. A circuit of a few gates per bit checks all this, and `circuit_box` of `PlatesOnRods.lean` turns it into a box.
- **First step.** Repeat the proof of `latch_plays` with pictures in place of rows, then use the universal circuit of `CircuitBox.lean`.

### 6. One statement in one file

- **Statement.** The puzzle theorem above, with size, solids, one-way moves and limits together.
- **Status.** `one_latch` joins exact lengths, solids, assembly and one-way moves. Small size, loops and limits stand in separate files with their own copies of the definitions. Items 3 and 5 come first.

### 7. What a hand needs

Handles through the wall, a joint for the two halves of a plate, friction and force. `PlatesOnRods.lean` treats none of them. They need a model and a printed trial more than a theorem.

### Later, for motion in space

- **Travel.** How far things move, with loose parts (`windowed_distance`, `true_prices_loose`, step E), and the sharp number of travel meters (step C).
- **Hidden information.** The closed box for hidden information with loose parts (`opaque_box`, step B).
- **Departure.** Leaving every hidden position in time (`departure_all_dimensions`, step D). Both halves of the proof passed a second reading after small repairs, see `departure_criterion_section2_review.md` and `departure_criterion_review.md`.
- **Everything at once.** One machine with all properties and small size (`all_at_once`, step A).

## Limits that belong to the theorem

- **The number of parts has to grow.** With a fixed number of rigid parts one decides in polynomial time whether two arrangements are joined (`few_bodies_easy`). For puzzles given by circuits the same question is PSPACE-complete. So no fast recipe can turn every small circuit into a small machine with, say, 100 parts, unless P = PSPACE. This does not touch `CircuitBox.lean`, `SlimBox.lean` or `PlatesOnRods.lean`, where the number of parts grows with the description. It does not touch `one_maze` either. That machine has three bars, and its size follows the number of positions.
- **Most puzzles are not small.** Some puzzles on n switches need more than 2^n/(3 n) rules on three pieces (`SwitchCount.lean`).
- **Solids alone are reversible.** No box of loose solids plays a one-way move, whatever its parts are (`one_way_needed`). One latch is enough for all of them (`one_latch`).
- **Switches.** A machine that plays all puzzles with N positions needs N (N - 1) switches, and half of them if all moves are reversible (`switches_least`, `least_switches`).

## How far along

This is a count of parts and not of difficulty. It was made before the results above on solution classes and free turns were added. The rows on different ways to solve and on parts that turn are due for a recount.

| Part of the puzzle theorem | Done |
|---|---|
| Logic with exact lengths | 1 |
| Small size from a description of the moves | 1 |
| One machine for all puzzles of a size | 1 |
| Limits | 1 |
| Solid parts and assembly | 1 |
| Continuous sliding and small gaps | 1 |
| Reversible and one-way together | 1 |
| Different ways to solve stay different | 1/2 |
| Parts that turn | 0 |
| One statement | 0 |

That is 7.5 of 10. So the puzzle theorem is about **75 percent** done. A fair range is 65 to 85, because the open parts may be harder than the finished ones.

The theorem about motion in space is about **25 percent** done, with a range of 15 to 35. It needs the puzzle theorem, the cells of item 2 written out, full shape at small size, travel, hidden information, departure, one machine for everything, and turning with gaps. Parts of each exist as written proofs with conditions. Forces and timing have not been started.

## Strongest next theorem

**Conjecture for reversible rules with specified relations.** Start from a
finite simple graph whose vertices have distinct bit strings and whose
validity and adjacency tests are given by circuits. Supply a finite list of
closed walks. Attach a disk along each listed walk to specify which loops
may be contracted. Call the resulting space $K$. This lets the same four
moves describe either a loop that matters or the boundary of a filled square.

Construct a closed mechanism of loose rigid solids and a reading to $K$
with all the following properties in the same construction.

1. Every edge walk can be executed with waits. The reading is a homotopy
   equivalence on the union of components reached from the intended seats.
   Between prescribed seats it identifies paths exactly up to the specified
   relations and cancellations.
2. Specify the physical observations used to measure travel. In each class
   between seats the minimum measured travel equals the length of its shortest
   edge representative. Include the description of the meter in the size.
3. Bound construction time, number of movers, total geometric features
   and coordinate bit lengths by a polynomial in the picture length,
   circuit sizes and total encoded length of the listed walks.
4. Keep the conclusions for independent inward trims of a specified cover
   up to an explicit inverse-polynomial fraction of a cell. Allow unrestricted
   simultaneous rotations and translations relative to the housing.

The [graph construction](plate_paths.md#reading-a-reversible-puzzle-graph)
already handles a circuit description without attached disks. The
[face construction](plate_turns.md#building-a-prescribed-space) realizes
arbitrary finite simplicial complexes given explicitly. Those two results
leave open the cost and size of implementing specified relations together.

**First test.** For the cell and face-adjacent-pair cover, prove a quantitative
bound that rules out newly created classes, or exhibit a family where they
appear below every inverse-polynomial bound. The [present estimate](plate_turn_bounds.md)
controls loss of old classes. The [small-trim retraction](plate_turns.md#small-clearances-with-independent-face-retreats)
controls both directions but gives no useful size dependence. A second test
is to fill just one specified square and verify the least cost in every
surviving class.

## Is the theorem new?

- [Kapovich and Millson](https://arxiv.org/abs/math/9803150) establish universality for planar linkages. [Schnider and Weber, Lemma 2.5](https://arxiv.org/pdf/2307.03446#page=8) establish homotopy universality for cubical solution spaces of three-literal clauses. These precedents matter when assessing claims about prescribed topology alone.
- The specific contribution here is the passage from short clauses to the actual plate-and-rod solids, with a reading on continuous poses, a proof that it detects solution classes, and explicit limits on what assembly and clearance can change. A claim of historical priority would require comparison of the precise physical models.
- The bare statement that every finite reversible puzzle is a machine with small rules follows in a few lines from published lemmas. Gopalan, Kolaitis, Maneva and Papadimitriou ([2006](https://arxiv.org/abs/cs/0609072), Lemma 3.5) cut long rules into rules on three switches and keep connections. Take one switch for each position, allow two switches together only for joined positions, and read the first switch that is on.
- No source was found for the size that follows a circuit, for the solid boxes with exact lengths, for the exact list of puzzles that rules on two pieces can play, for the least hidden work, for the exact number of switches and for play without seeing the hidden pieces. The searches and the nearest results are in `universal_puzzle_prior.md` and in `index/known.md`.
- No source was found for the single latch in `OneLatch.lean`. The nearest result says that doors which close behind a walker simulate every finite gadget, one-way ones included (`door_gadgets`). There a walker passes through many doors, and lengths are not counted.
- "No source was found" is the outcome of a targeted search and not a proof of priority.
