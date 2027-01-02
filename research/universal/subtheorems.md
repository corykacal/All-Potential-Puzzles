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
| **One small solid box for everything.** For all n and g one box with one latch is every puzzle whose moves g gates describe on pictures of n bits, one-way moves included. It has at most 163 M loose blocks with M = N (log N + 1) and N = 2 n + 3 g + 1, and it can be put together. Without the latch the same box is the puzzle with every move made reversible, so the latch is needed exactly when some move is one-way | [SmallLatch.lean](../../proofs/SmallLatch.lean) `one_small_latch`, `small_latch`, `every_puzzle`, `cube_latch`. The latch rule is assumed there |
| **Raw parts.** Plates, blockers ("never both in"), three-way rods ("one of these three is in") and one latch make every finite puzzle. Neither kind of rod can be left out, and the latch can't either | [BuildingBlocks.lean](../../proofs/BuildingBlocks.lean) `kit_of_four`, [RodKinds.lean](../../proofs/RodKinds.lean) `two_kinds`, `one_way_needed` |
| What every other kit of such rods can make. A kit makes all reversible puzzles exactly when it makes a ring of five positions | `RodKinds.lean` `kit_iff`, `ring_decides` |
| The smallest one-way part is a ratchet with three stops. Parts that go in once and never come out are enough exactly when no one-way move lies on a closed solution | [SmallestRatchet.lean](../../proofs/SmallestRatchet.lean) `part_iff`, `three_stops_enough`, [OneTimeParts.lean](../../proofs/OneTimeParts.lean) `three_kinds` |
| A start and goals. The box gets a door that opens exactly when the puzzle is solved, or a plate that comes out of the box. The fewest moves are the same | [GoalDoor.lean](../../proofs/GoalDoor.lean) `goal_door`, `take_apart` |
| One machine plays all puzzles of a given size after its switches are set | `UniversalPuzzle.lean` `one_box`, `CircuitBox.lean`, `SlimBox.lean` |
| Every list of such rules is a closed box of loose blocks that can be put together. Solutions keep their exact lengths | `PlatesOnRods.lean` |
| One fixed box plays everything on n plates when one loose key is exchanged | `UniversalBox.lean` |
| Continuous sliding and small gaps between printed parts preserve reachability between whole arrangements | `GridMotion.lean` |
| Reading all plates in the sliding box preserves the full clause complex and all solution classes with fixed endpoints | `SlidingPlates.lean`, `PlateHomotopy.lean`, `PlatePaths.lean` |
| Unrestricted turns preserve these classes from correct assembly for every sufficiently small independent trim of a fixed cover | [The free-motion proof](plate_turns.md), written. `PlateTurns.lean` checks the locking and roll inequalities. `PlateReverse.lean` and `PlateTilt.lean` check parts of the two obstructions |
| A finite simplicial complex given by its faces can be embedded as a strong deformation retract in such a box | [The face construction and part count](plate_turns.md#building-a-prescribed-space) |
| The inverse of the longest dimension is the right order of clearance to prevent loss of nominal classes. A calibrated graph display also gives contractible solution components at every budget for sufficiently small controlled trim | [The geometric bound](plate_turn_bounds.md) and [the travel proof](plate_turns.md#solution-families-at-a-travel-budget), written |
| For reversible graphs a box with a number of movers linear in picture size and gate count keeps the reduced solution word, including under controlled trimming | `NoIdleLoops.lean` and the [continuous graph proof](plate_paths.md#reading-a-reversible-puzzle-graph), written |
| The machine can have exactly the loops of the puzzle, in logic and at small size | `NoIdleLoops.lean` `exact_iff_undoable`, `LoopsKept.lean`, [SmallLoops.lean](../../proofs/SmallLoops.lean) `small_rods`, `circuit_keeps_loops` |
| The solid box has exactly the loops of the puzzle when its blocks slide by whole cubes. 94 n + 10 g + 117 parts are enough, and one box with 41 N^2 + 294 N + 147 parts serves all reversible puzzles on N positions | [SolidLoops.lean](../../proofs/SolidLoops.lean) `box_loops`, `every_puzzle`, `small_box`, `one_solid_box` |
| Endless puzzles. Without an endless rail one gets exactly the finite puzzles, with one rail the puzzles along a road of bounded width, and with two rails every reversible puzzle with countably many positions | [EndlessParts.lean](../../proofs/EndlessParts.lean) `made_zero`, `made_one`, `made_two`, [EndlessRails.lean](../../proofs/EndlessRails.lean) `three_rails` for one-way puzzles that a program lists |
| A short box can need a very long solution. 8 N - 14 blocks make the Chinese rings with N rings, whose hardest task has 2^N - 1 moves | [LongSolutions.lean](../../proofs/LongSolutions.lean) `rule_box` |
| The player can play every solution without seeing the hidden pieces | `BlindPlay.lean` |
| Limits. Rules on two pieces are not enough, some hidden work is unavoidable, and the number of switches is exact | `PuzzleLimits.lean`, `SwitchCount.lean`, `OneKey.lean` |

`PlatesOnRods.lean` is the solid version of `machine_iff_undoable`. Its theorem `box_iff_undoable` takes one half of `machine_iff_undoable` as a hypothesis, and the two files were joined in one run of Lean.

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

### 5. One box that has everything at once

- **Statement.** One small box of solid blocks is a given puzzle with its exact lengths, has exactly its loops, and plays one-way moves with one latch.
- **Why it is needed.** `SmallLatch.lean` has small size, solids, exact lengths and one-way moves in one box. `SolidLoops.lean` has small size, solids, exact lengths and loops in another box. Nobody has shown that one box does both.
- **First step.** Give the exact machine of `NoIdleLoops.lean` a latch, and say what a loop is when some moves are one-way. Without the latch the box should have exactly the loops of the puzzle in which every move is reversible.

### 6. One statement in one file

- **Statement.** The puzzle theorem above, with size, solids, loops, one-way moves, goals and limits together.
- **Status.** `one_small_latch` joins exact lengths, small size, solids, assembly, one-way moves and the need for the latch. Loops, goals and the limits on rods stand in separate files. Item 5 comes first.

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

This is a count of parts and not of difficulty.

| Part of the puzzle theorem | Done |
|---|---|
| Logic with exact lengths | 1 |
| Raw parts, and none of them can be left out | 1 |
| Small size from a description of the moves | 1 |
| One machine for all puzzles of a size | 1 |
| Limits | 1 |
| Solid parts and assembly | 1 |
| Continuous sliding and small gaps | 1 |
| Reversible and one-way together, also at small size | 1 |
| Different ways to solve stay different while parts slide | 1 |
| Parts that turn a little inside their gaps | 1/2 |
| A latch made of solid parts | 1/2 |
| One statement | 1/2 |

That is 10.5 of 12. So the puzzle theorem is about **85 percent** done, and a fair range is 75 to 90. The half for turning stands for the written proofs in [plate_turns.md](plate_turns.md), which nobody has checked a second time and which Lean has checked only in parts. The half for the latch stands for `FallingLatch.lean`, which is not joined to the box yet.

The theorem about motion in space is about **35 percent** done, with a range of 20 to 45. The results on turning plates and on prescribed shapes of solution spaces moved it up. It still needs full shape at small size from a circuit, travel, hidden information, departure and turning with useful gaps, all in one machine. Parts of each exist as written proofs with conditions. Forces and timing have barely been started.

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
- No source was found for the single latch in `OneLatch.lean` and `SmallLatch.lean`. The nearest result says that doors which close behind a walker simulate every finite gadget, one-way ones included (`door_gadgets`). There a walker passes through many doors, and lengths are not counted.
- "No source was found" is the outcome of a targeted search and not a proof of priority.
