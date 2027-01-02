# The universal puzzle theorem in full

This page states the theorem exactly, lists every step toward it with its proof and its status, and describes what is still missing. It is meant for someone who wants to finish the proof. [Any puzzle as a box of sliding parts](puzzles.md) tells the same story without the details, and [the progress page](subtheorems.md) keeps the count of what is done.

**In one paragraph.** A finite puzzle has positions, moves and a goal. The theorem says that every such puzzle is a closed box of loose solid parts, and that the box is the puzzle: the same positions, the same solutions, the same lengths, and the same ways to tell two solutions apart. If every move can be reversed, parts that only block each other are enough. If some move is one-way, one part that falls by itself is enough, and without such a part it can't be done. The box is small when the rules of the puzzle are simple, and it still works when the parts are a little too small and can turn. Most of this is proved. Three things are not finished: one box with all properties together, the falling part inside the big box, and a checked proof for real parts that can turn a little.

**Contents.** [1 Status words](#1-status-words) · [2 The theorem](#2-the-theorem) · [3 What is proved today](#3-what-is-proved-today) · [4 Definitions](#4-definitions) · [5 The steps](#5-the-steps) · [6 What is missing](#6-what-is-missing-in-the-order-to-close-it) · [7 Unfinished and unfiled work](#7-unfinished-and-unfiled-work) · [8 Motion in space](#8-the-larger-theorem-about-motion-in-space) · [9 Earlier work](#9-what-comes-from-earlier-work) · [10 How to check the proofs](#10-how-to-check-the-proofs) · [11 Easy mistakes](#11-easy-mistakes)

## 1. Status words

| Word | Means |
| --- | --- |
| **Lean** | Lean 4.12.0 accepts the statement from its core library. No `sorry`. Only the axioms `propext`, `Classical.choice` and `Quot.sound`. The file is in [proofs](../../proofs) |
| **Lean, unfiled** | The same, but the file is not in `proofs/` yet |
| **Reviewed** | A proof on paper that had an independent second reading |
| **Written** | A complete proof on paper without a second reading |
| **Draft** | An argument with a known gap |
| **Computed** | True in the cases that a program went through |
| **Missing** | Nobody has an argument |

A Lean proof makes a statement certain. It doesn't make the statement say what one hopes. So this page spells out what each theorem assumes and what it doesn't say.

## 2. The theorem

### Setting

Let Z be a puzzle with a finite set P of positions, at least one. A move leads from one position to a different one. Moves may be one-way. Two moves between the same two positions count as one.

Every position has its own picture of n bits, and different positions have different pictures. A circuit of g NAND gates **checks a move** if it gives three answers about any two pictures x and y:

- does x show a position,
- does y show a position,
- and if they show two different positions, does a move lead from the first to the second?

Every finite puzzle has such a circuit. A puzzle with simple rules has a small one, however many positions it has. For the stickers of a Rubik's Cube 144 bits are enough.

### Target statement

There is a constant c such that every puzzle Z as above is a closed box of loose solid parts, with a table that reads a position of Z from the places of the parts. The box has all of these properties at the same time.

1. **Positions.** Every full arrangement shows a position, and every position is shown.
2. **Exact counts.** For every number k and every two full arrangements a and b: the box can be played from a to b with exactly k changes of the shown position if and only if Z has a walk of exactly k moves from the position of a to the position of b.
3. **Exact solutions.** Two plays from a to b can be deformed into each other if and only if they show the same moves in the same order, after moves that are taken back at once have been removed.
4. **One-way moves.** All parts only block each other, except for one part that falls whenever it can. This part is left out if every move of Z can be reversed.
5. **Size.** The box has at most c (n + g + 1) parts, and it is at most c (n + g + 1) cells long, wide and high.
6. **Real motion.** Properties 1 to 4 hold when all parts may slide and turn at the same time, and when every part is a little smaller than its place. The gap may be any positive number below a bound that shrinks at most like a fixed power of 1 / (n + g + 1).
7. **Assembly.** Every part is one connected block, the walls too, and the box can be put together from outside.
8. **One box for all.** For each n and g there is one box with at most c (n + g + 1) log (n + g + 2) parts for all these puzzles. Some of its parts are switches. They are set once for each puzzle and then stay where they are.

The theorem also says what is impossible.

9. **Limits.**
   - Without a part that moves by itself, a box plays only puzzles whose moves can all be reversed.
   - Rules on two two-place pieces are not enough for every puzzle, and rules on three are.
   - For every n some puzzle on n two-place pieces needs more than 2^n / (3n) rules on three pieces, whatever hidden pieces are used.
   - One box for all puzzles with N positions needs N(N − 1) switches, and half of them if all moves can be reversed. Here the table must be the same for every puzzle.

A start and a goal do not appear because the statement holds for every start and every goal. So the box can be solved exactly when the puzzle can, the shortest solutions are equally long, and a dead end of the box is a dead end of the puzzle.

### The same target in Lean

[UniversalTarget.lean](../../proofs/UniversalTarget.lean) writes the theorem as one Lean proposition, for parts that slide by whole cells and with a latch rule that the player keeps (`SlidingTarget`). It covers properties 1, 2, 3, 5 and 7, and property 4 with the rule in place of the falling part. `LogicTarget` is the same for a list of rules before any blocks are built. Both are definitions and not theorems. They are the goals of [gap A](#gap-a-one-small-list-of-rules-with-one-latch-and-exact-solutions) and [gap B](#gap-b-from-the-list-to-blocks-with-a-one-way-plate). Property 6 needs real numbers and rotations and has no Lean statement yet.

## 3. What is proved today

No single box has all the properties yet. This table shows how far each one is.

| Property | Every move can be reversed | Some move is one-way |
| --- | --- | --- |
| 1 Positions, 2 Exact counts | **Lean** | **Lean**, if the player keeps the latch rule |
| 3 Exact solutions | **Lean** | **Written** for a list of rules, with finite checks. No box |
| 4 Solid parts only | **Lean** | The falling part alone: **Lean**. Inside the box: **draft** |
| 5 Size c (n + g + 1) | **Lean**, also together with 3 | **Lean**, without 3 |
| 6 Sliding of many parts at once | Which arrangements can be reached: **Lean**. Exact solutions: **Lean** for the plates, **written** for the puzzle | Missing |
| 6 Small gaps, parts slide | Which arrangements can be reached: **Lean** | Missing |
| 6 Small gaps, parts turn | **Written**, twice, by different proofs | Missing |
| 7 Assembly | **Lean** | **Lean** without the falling part |
| 8 One box for all | **Lean**, if the player leaves the switches alone. Without 3 at this size, and with 3 at a size of about 41N² for N positions | **Lean**, same condition. Without 3 |
| 9 Limits | **Lean** | **Lean** |

Three theorems carry most of this. In all three, one part slides at a time by one cell, and nothing turns.

**Theorem 1 (reversible puzzles, exact solutions, small).** *Lean.* Let every move of Z be reversible, and let a circuit of g NAND gates check a move between pictures of n bits. Then there is a closed box of 94n + 10g + 117 loose solid parts with properties 1, 2, 3 and 7. (`small_box` in [SolidLoops](../../proofs/SolidLoops.lean).)

**Theorem 2 (all puzzles, one latch, small).** *Lean.* Here several pictures may show the same position, and every picture shows one. The circuit says whether two different pictures show the same position or whether Z has a move from the first to the second. Then there is a closed box of at most 14n + 10g + 7 loose solid parts with two special plates, the latch and the button. If the player takes the latch out only while the button is in, the box has properties 1, 2 and 7. Without this rule the same box is the puzzle with every move made reversible. So the rule is needed exactly when some move can't be reversed. (`small_latch` in [SmallLatch](../../proofs/SmallLatch.lean).)

- *One box for all of them.* For each n and g there is one such box with at most 163M parts. Here M = L (⌊log₂ L⌋ + 1) and L = 2n + 3g + 1. At most 6M of the parts are switch plates, and the player leaves them alone. (`one_small_latch`, same file.)
- *Few positions.* For puzzles with at most N positions, N ≥ 3, one box of 3N² + 4N − 8 parts is enough. (`one_latch` in [OneLatch](../../proofs/OneLatch.lean).)

**Theorem 3 (only reversible puzzles without a latch).** *Lean.* If a box of loose solid parts has property 2 for Z, and the player may slide every part both ways and no part moves by itself, then every move of Z can be reversed. The parts may have any shape. (`undoable_of_box` in [PlatesOnRods](../../proofs/PlatesOnRods.lean), `one_way_needed` in OneLatch.)

**The distance between Theorem 1 and Theorem 2** is the main gap in logic. The first has exact solutions and no one-way moves. The second has one-way moves and no exact solutions: in its box every change of the picture is a click of the latch, so going somewhere and coming back is not the same as waiting. [Gap A](#gap-a-one-small-list-of-rules-with-one-latch-and-exact-solutions) has a machine that should do both.

## 4. Definitions

The Lean files repeat these definitions under their own names. The table at the end of this section says where each one is.

**Puzzle.** A set P of positions and a relation "move" between them, such that no position moves to itself. The theorems that build something ask for finitely many positions and at least one. A puzzle is **reversible** if the way back of every move is a move too.

**Walk.** A list of k moves, each starting where the last one ended. A walk from the start to the goal is a solution. A walk is the list of its positions.

**Two-place pieces and rules.** A state gives every piece one of two places, false or true. A **rule** is a list of pairs of a piece and a place. It holds if at least one of the pairs is true. So "A is in, or B is out, or C is in" is a rule on three pieces. A state is **legal** if all rules hold. A **step** changes one piece and leads from a legal state to a legal state.

**Machine.** A list of rules and a table that reads a position of the puzzle from each state. Pieces that the table doesn't use are hidden. A play is a list of steps. A play **shows a move** when the position that is read changes.

**The machine is the puzzle.** There are two strengths, and they must not be mixed up.

- *Exact counts.* Every position is shown. For every k and every two legal states s and t, a play with exactly k changes of the reading leads from s to t if and only if the puzzle has a walk of exactly k moves between their positions. So hidden pieces never block a solution and never give a shortcut.
- *Exact solutions.* In addition, every walk can be played move by move. And two plays from s to t can be deformed into each other if and only if they show the same walk, after moves that are taken back at once have been removed. Exact solutions imply exact counts.

**Deforming a play.** Two small changes are allowed, and any number of them. A step that is taken back at once may be put in or left out, if both steps are allowed. Two steps may change their order, if the player may make them in both orders. The ends stay as they are. With one-way steps these words need care, and [Easy mistakes](#11-easy-mistakes) says why.

Here the puzzle counts as a graph. Four positions in a ring give a play around the ring that can't be shrunk, even if the four moves are two independent flips. `LoopsKept.lean` has a second version for puzzles that are sets of settings. There the ring of two independent flips is filled. Both versions have their own theorems.

**Solid, box, arrangement.** A solid is a set of unit cubes of the grid Z³. A box has a hollow, finitely many parts, and a rule that says which parts are seen. Everything outside the hollow is wall. An **arrangement** shifts every part by whole numbers. It is a **full arrangement** if all parts lie in the hollow and no two share a cube. Every shift counts, not only the ones that the builder had in mind. A **slide** moves one part by one cube. A **push** moves a group of parts together by one cube.

**Plates and rods.** The main construction gives every piece one plate and every rule one rod.

- Plate i is flat and lies in layer 3i + 1 or in layer 3i + 2 of its chamber. These two layers are its two places.
- A rod runs through all chambers, through windows in the plates. It has four places: left or right, and down or up. Down left stands for the first pair of its rule, down right for the second, and both upper places for the third.
- In each place the rod has an arm that fits only if the piece of that pair is in the place that the rule names.
- So a rod always rests on a true pair of its rule. All rods fit somewhere exactly when all rules hold.
- From any true pair the rod can slide to any other true pair. So the rods never get in the way.

The picture of the whole proof for solids is in these five lines. `fits_iff` in PlatesOnRods says that there are no other full arrangements at all.

**Latch and button.** Two plates of the box. The **latch rule**: the latch plate may go in at any time, and it may come out only while the button plate is in.

**House rule.** A rule that the player keeps and that the blocks don't enforce. In `one_small_latch` and `one_latch` there are two: the latch rule, and that the switches stay where they are.

**Falling part.** A part that the hand doesn't move by itself. After every push it goes down as far as it can.

| Word | Lean |
| --- | --- |
| Puzzle, reversible, walk of k moves | `Puzzle`, `Undoable`, `Route` in UniversalPuzzle, PlatesOnRods and OneLatch |
| List of moves | `Solution` in NoIdleLoops |
| Rule, legal, at most three pairs | `Rule`, `Holds`, `Meets`, `Short` |
| Exact counts for a machine | `UniversalPuzzle.Plays`. It also bounds the number of hidden steps |
| Exact solutions for a machine | `NoIdleLoops.Exact` |
| The same with filled squares | `LoopsKept.SameLoops` |
| Box, full arrangement, slide, push | `Box`, `Box.Fits`, `Slide`, `Push` in PlatesOnRods |
| A box that is a set of positions of plates | `Box.Same` |
| Exact counts for a box with a table | `Box.Plays` |
| A group push gains nothing | `Box.Single` |
| Walls and parts are connected and the hollow is closed | `Box.Made` |
| The box can be taken apart | `Lifts`, `box_opens` |
| Exact counts for a box with a latch rule | `Becomes` in OneLatch and SmallLatch |
| Exact solutions for a box | `Exact` in SolidLoops. With a latch rule: `Same` in UniversalTarget |
| Continuous sliding | `Glide` and `Continuum` in GridMotion, `Path` in PlatePaths |

## 5. The steps

Steps L are about rules, S about solids, W about one-way moves, M about motion and X about limits. Every Lean file below was run again in January 2027 with Lean 4.12.0. Each was accepted, without `sorry` and with the three standard axioms.

### How the proof goes

**From a puzzle to rules (L1, L2).** The machine keeps two pictures of the position. A pointer says which of them is shown. The other one is hidden and can be changed bit by bit. When it is finished, rules on three pieces check with the circuit that the two pictures are equal or joined by a move. Only then can the pointer turn. One step of one piece, the pointer, changes the whole picture that is seen. So a move that changes many things at once, like a turn of the Rubik's Cube, is one step.

**Exact solutions (L5).** Fix what is shown. The hidden states that are left form a room without loops: everything in it can be shrunk to one state. Two rooms are joined by a passage for each move. If there is exactly one passage for each pair of a move and its reverse, then the whole space of states is the graph of the puzzle with every position blown up to a room. The circuit therefore has to accept only one order of the two pictures, and a comparison of bits picks the order.

**From rules to blocks (S1 to S4).** One plate for each piece and one rod for each rule, as in the definitions.

**One-way moves (W1).** The machine of L2 already has a pointer between two pictures. Now the latch plate is this pointer. While it is out the first picture is read, and while it is in the second one is read. Pushing the latch in goes from the first picture to the second, and the circuit has to allow this move. The button goes in only when both pictures agree. So before the latch can come out again, the first picture has to become equal to the second. Taking the latch out never changes what is read, and nothing ever goes back along a one-way move.

**Limits (X1 to X5).** Slides run backward. Rules on two pieces always allow the majority of three legal states, and this shrinks every loop. The rest is counting.

### Steps in logic

| | Statement | Status | Where |
| --- | --- | --- | --- |
| L1 | A finite puzzle with at least one position is a machine with rules on at most three pieces, with exact counts, if and only if it is reversible | Lean | `machine_iff_undoable` in [UniversalPuzzle](../../proofs/UniversalPuzzle.lean) |
| L2 | If a circuit of g gates checks a move between pictures of n bits, then 4n + 3g + 4 pieces and 10n + 7g + 3 rules are enough. A play with k moves needs at most (k + 3)(4n + 6g + 6) steps | Lean | `small_machine`, same file |
| L3 | If a circuit of g gates checks a single **position** of n two-place pieces, where a move changes one piece, then 16n + 16g + 9 hidden pieces and 20n + 24g + 10 rules are enough | Lean | `circuit_machine` in [CompactMachine](../../proofs/CompactMachine.lean) |
| L4 | For every n and g there is one list of rules with switches for all reversible puzzles with such a circuit. With L = 2n + 3g + 1 and M = L (⌊log₂ L⌋ + 1) it has at most 6M switches, 49M other pieces and 110M rules | Lean | `one_slim_box` in [SlimBox](../../proofs/SlimBox.lean) |
| L5 | Exact solutions at small size: 28n + 3g + 37 pieces and 66n + 7g + 80 rules, or 19n + 3g + 19 and 45n + 7g + 38 if every picture shows a position | Lean | `small_exact`, `small_exact_pictures` in [NoIdleLoops](../../proofs/NoIdleLoops.lean) |
| L6 | A finite puzzle has a machine with exact solutions if and only if it is reversible | Lean | `exact_iff_undoable`, same file |
| L7 | The machine of L2 doesn't have exact solutions as soon as the puzzle has a move | Lean | `right_not_exact`, same file |
| L8 | Splitting long rules and adding rods keep the loops, in the version with filled squares | Lean | `split_keeps_loops`, `rods_keep_loops` in [LoopsKept](../../proofs/LoopsKept.lean) |
| L9 | A player can play every solution without ever seeing the hidden pieces. The same list of pushes works from every hidden state | Lean | `blind_play`, `blind_box` in [BlindPlay](../../proofs/BlindPlay.lean) |
| L10 | Which rods are needed. "Never both in" and "one of these three is in" are enough together for every reversible puzzle, and neither is enough alone. With one latch they make every finite puzzle | Lean | `kit_iff`, `two_kinds` in [RodKinds](../../proofs/RodKinds.lean), `kit_of_four` in [BuildingBlocks](../../proofs/BuildingBlocks.lean) |
| L11 | The machine with pointer and latch has exact counts, exact solutions, one-way moves and size c (n + g + 1) together | Written, with finite checks | [Gap A](#gap-a-one-small-list-of-rules-with-one-latch-and-exact-solutions) |

L9 is proved for the machine of L2 and not for the one of L5. Nobody has shown both for one machine.

### Steps for solids

| | Statement | Status | Where |
| --- | --- | --- | --- |
| S1 | The full arrangements of the box of plates and rods are exactly: every plate in one of its two layers, every rod on a true pair of its rule | Lean | `fits_iff` in [PlatesOnRods](../../proofs/PlatesOnRods.lean) |
| S2 | If a list of short rules is the same puzzle as a set R of positions of its visible pieces, then its box is so too. Pushing groups gains nothing. Walls and parts are connected. With K plates and m rods the outside measures 8m + K + 3 by 3K + 2m + 3 by K + 7 cells | Lean | `rules_box`, same file |
| S3 | If a list of short rules is the puzzle Z with exact counts, then its box is so too, with one plate for each piece and one rod for each rule | Lean | `machine_box`, same file |
| S4 | A finite puzzle with at least one position is a closed box of loose solid blocks if and only if it is reversible | Lean | `box_iff_undoable` in [JoinedBoxes](../../proofs/JoinedBoxes.lean). The theorem of this name in PlatesOnRods has half of it as a hypothesis |
| S5 | If a circuit of g gates checks a position of n pieces, and a move changes one piece, 37n + 40g + 19 blocks are enough | Lean | `circuit_box` in JoinedBoxes |
| S6 | After one level cut every piece is connected and can be lifted straight up when its turn has come. The cut also halves every plate | Lean | `box_opens` in PlatesOnRods |
| S7 | For every list of short rules: every walk of the plates can be played in the box, and two plays deform into each other if and only if the walks of the plates do. With L5 this gives Theorem 1 | Lean | `box_loops`, `small_box` in [SolidLoops](../../proofs/SolidLoops.lean) |
| S8 | The same holds while some plates have to stay where they are. One box with 41N² + 294N + 147 blocks has the exact solutions of every reversible puzzle on N positions, if its switches rest | Lean | `box_loops_under`, `one_solid_box`, same file |
| S9 | One fixed box for every set of positions of n plates. Only one loose key is exchanged. The key grows with 2^n | Lean | `universal_box` in [UniversalBox](../../proofs/UniversalBox.lean) |
| S10 | Hidden work has a price. If every piece is named in at most d rules, a solution with k moves can be played with at most (2d + 1)k pushes, hidden ones included | Lean. That no fewer are enough is open | `few_pushes_each` in [HiddenWork](../../proofs/HiddenWork.lean) |
| S11 | A start and goals. The box has a door that opens exactly when the puzzle is solved, after the same least number of moves | Lean | `goal_door` in [GoalDoor](../../proofs/GoalDoor.lean) |

### Steps for one-way moves

| | Statement | Status | Where |
| --- | --- | --- | --- |
| W1 | Theorem 2 above: a small box with one latch, and one box for all n and g | Lean | `small_latch`, `one_small_latch` in [SmallLatch](../../proofs/SmallLatch.lean) |
| W2 | One box with one latch for all puzzles with at most N positions, with 3N² + 4N − 8 parts. Every finite puzzle is such a box | Lean | `one_latch`, `every_puzzle` in [OneLatch](../../proofs/OneLatch.lean) |
| W3 | For **every** box of S2 and every house rule about what is seen, plays of the box under this rule are plays of its plates under this rule | Lean | `slides_iff`, same file. Use it again for new boxes |
| W4 | Three blocks, one of them falling, are a latch: the bolt goes in at any time and comes out only while the button is in | Lean | `falling_latch` in [FallingLatch](../../proofs/FallingLatch.lean) |
| W5 | Any box gets a latch that enforces itself if a chamber with a falling pawl and a lifter does what `Keeps` says. Turned upside down, the same box is reversible | Lean | `upright`, `turned_over` in [LatchBox](../../proofs/LatchBox.lean) |
| W6 | The drawn chamber does what `Keeps` says | Started in Lean: pawl and lifter have two places each (`pawl_place`, `lifter_place`). The whole statement is computed for 2 to 4 plates and at most 2 rods | `ChamberWorks`, same file. [Gap C](#gap-c-the-falling-part-inside-the-box) |
| W7 | Which one-way parts are enough for every puzzle. Exactly those with a turn that can't be taken back, after which the part can still get back to where it was. A ratchet with three stops is the smallest | Lean | `part_iff`, `three_stops_enough` in [SmallestRatchet](../../proofs/SmallestRatchet.lean) |
| W8 | Parts that go in once and never come out are enough exactly when no one-way move lies on a closed walk. The number needed is the largest number of one-way moves on a walk | Lean | `three_kinds` in [OneTimeParts](../../proofs/OneTimeParts.lean) |
| W9 | Falling parts pay for one-way moves. If a play with a fall returns to its start, a part held by the hand went up in it. Without such a lift a play has at most as many falls as there are cells of height to lose | Lean | `return_law`, `falls_at_most` in [FallCount](../../proofs/FallCount.lean) |
| W10 | A button that may be pressed at any time makes the latch useless | Lean, unfiled | `free_button` in LatchNeeds.lean |

### Steps for real motion

| | Statement | Status | Where |
| --- | --- | --- | --- |
| M1 | Let solids made of unit cubes slide continuously, many at once and at any speeds. They reach a whole arrangement exactly when pushes by whole cubes do | Lean | `glide_iff_whole` in [GridMotion](../../proofs/GridMotion.lean), `glide_route` in JoinedBoxes |
| M2 | The same for parts that are too small by a gap on all sides, if (number of moving parts + 1) times the gap is less than one cell | Lean | `printed_iff_whole` in GridMotion |
| M3 | The same for every number of parts with one gap below a quarter of a cell, if the housing guides the parts: of any two moving parts that can touch, at most one moves along each axis | Lean | `guided_iff_whole` in [GuidedGaps](../../proofs/GuidedGaps.lean). Its use for plates and rods is not in the file |
| M4 | The space of all sliding positions of the box is known exactly. Read all plates. Two motions with the same ends can be deformed into each other if and only if the motions of the plates can, and every motion of the plates occurs | Lean | `sliding_iff` in [SlidingPlates](../../proofs/SlidingPlates.lean), `plate_equivalence` in [PlateHomotopy](../../proofs/PlateHomotopy.lean), `path_classes`, `every_class` in [PlatePaths](../../proofs/PlatePaths.lean) |
| M5 | The box of S7 has exact solutions for continuous sliding, when the position of the puzzle is read | Written | `plate_graph` in [Plate paths](plate_paths.md#reading-a-reversible-puzzle-graph) |
| M6 | Turning is allowed too, if the gaps are smaller than some positive number that depends on the design and the box was put together as planned | Written | [Plate turns](plate_turns.md). Lean checks single inequalities in `PlateTurns`, `PlateReverse`, `PlateTilt` and `PlateMargin` |
| M7 | With turning, no forbidden position is shown and no two solutions merge, if every part is trimmed by at most 1 / (1,000,000 L) of a cell. Here L = max(8, 8m + N + 2, 3N + m + 2, N + 5) for N plates and m rods | Written | [The bound](plate_turn_bounds.md). It doesn't exclude additional solutions |
| M8 | With turning, exact counts hold for a looseness of at most 1 / (400 D) of a cell, D = 8m + 3N + 9 | Written, unfiled | free_motion_box.md. The last step is in Lean: `settled_route` in SettledPlay.lean |
| M9 | A single gap for boxes of every size is impossible when parts turn. A long plate tilts across a whole step at a trim of 5 / (8m + 2) | Written | [Plate turns](plate_turns.md#why-the-gap-must-depend-on-the-design) |

### Limits

| | Statement | Status | Where |
| --- | --- | --- | --- |
| X1 | Theorem 3 above: without a latch rule and without a part that moves by itself, only reversible puzzles | Lean | `undoable_of_box`, `one_way_needed` |
| X2 | A puzzle has a machine with rules on two pieces and exact counts if and only if it is reversible and every closed walk shrinks, when all triangles and all squares of moves may be filled. A ring of n ≥ 3 positions has one only for n ≤ 4 | Lean | `two_piece_iff`, `ring_iff` in [PuzzleLimits](../../proofs/PuzzleLimits.lean) |
| X3 | So three is the least number. The Rubik's Cube needs rules on three pieces | Lean | `three_is_least`, `rubik_iff`, same file |
| X4 | For every n ≥ 1 there is a set of positions of n pieces that needs more than 2^n / (3n) rules on three pieces, whatever hidden pieces are used | Lean | `some_set_needs_many_rules` in [SwitchCount](../../proofs/SwitchCount.lean) |
| X5 | One machine for all reversible puzzles on N positions with one fixed table for each setting needs exactly N(N − 1)/2 switches. With one-way moves and a latch the number is N(N − 1). If the table may change with the puzzle, ⌈log₂ N⌉ switches are enough | Lean | `least_switches` in SwitchCount, `switches_least` in OneLatch, `free_labels` in [FreeLabels](../../proofs/FreeLabels.lean) |
| X6 | Some hidden work can't be avoided. If the shown positions are joined and no hidden piece ever has to move, then all hidden pieces can be left out | Lean | `hidden_work_iff`, `no_hidden_piece` in PuzzleLimits |
| X7 | Solutions can be long, and not longer than this. A box that is a puzzle on the pictures of its N plates never needs more than 2^N − 1 moves. The Chinese rings with N ≥ 3 rings are a box of 8N − 14 blocks whose hardest task needs exactly 2^N − 1 | Lean | `plates_bound`, `rule_box` in [LongSolutions](../../proofs/LongSolutions.lean) |
| X8 | Endless puzzles, as rules without solid parts. No endless part is needed exactly if the puzzle is finite. One is enough exactly if the positions lie along an endless road of bounded width. Two are enough for every reversible puzzle with countably many positions | Lean | `made_zero`, `made_one`, `two_endless_enough` in [EndlessParts](../../proofs/EndlessParts.lean) |

## 6. What is missing, in the order to close it

Gaps A to C finish the theorem for parts that slide by whole cells. Gaps D to F carry it over to real motion. Gap G puts everything into one statement. The order is a recommendation: A and B decide the shape of the final machine, and C can be done at the same time because it works for any box of plates and rods.

### Gap A. One small list of rules with one latch and exact solutions

**Missing statement.** `LogicTarget` in [UniversalTarget](../../proofs/UniversalTarget.lean). Every puzzle whose moves are checked by a circuit of g gates on pictures of n bits, one-way moves included, is a list of at most c (n + g + 1) pieces and rules with exact solutions, if the player keeps the latch rule. For a reversible puzzle no rule is needed.

**Why it comes first.** It is the only place where small size, one-way moves and exact solutions meet. The boxes of `small_latch` and `one_latch` don't have exact solutions. In them every change of the picture is a click of the latch. So a move and its reverse can't be shrunk to waiting. And if a position has two pictures, there is a loop in which nothing is shown.

**Best idea: a pointer for moves that go both ways, and the latch only for one-way moves.** This is a written proof with finite checks and has had no second reading.

*Pieces.* Two pictures of n bits. A second copy of every bit, its twin. A flag for each picture: while the flag is out, the picture is locked, which means that its bits agree with their twins. A pointer S, the latch L, the button B, one piece for each gate, and one piece d.

*Two conditions on pairs of pictures.* T(x, y): the puzzle has the move from x to y and the move back, and x comes before y in the order of bit strings. O(x, y): the puzzle has the move from x to y and not the move back.

*Legal states.*

1. S and L are not both in. The first picture is shown while both are out, and the second one otherwise. The picture that is shown is locked.
2. If both pictures are locked, d is on. While d is on, all gates are right, and they enforce rules 3 to 5 for the pair (x, y) of the first and the second picture.
3. If x and y differ, then T(x, y) holds and L is out, or O(x, y) holds and S is out.
4. If B is in, then x = y.
5. If L is in and B is out, then x and y differ.

*Why the solutions are exact.* Fix the picture that is shown and the places of S and L.

- The states that are left form a room. Nearly all of it is a full cube, in which the other picture, its twins, the gates and B are free. The other states hang on this cube by a square or by a single step. So the room has no loops.
- Rooms that show the same picture are joined only where both pictures are locked and equal. There they form a path: pointer in, both out, latch in. So all states that show one position are joined, and they have no loop.
- A step that changes the picture needs two locked, different pictures. Then B is out, and the gates and d are determined. By rule 3 there is exactly one such step for a pair of a move and its reverse, and it is the pointer. There is exactly one for a one-way move, and it is the latch going in. No other piece can move at both of its ends, so the step is the side of no square.
- So plays up to deformation are walks in the graph of the puzzle.

*Size.* T and O need two copies of the circuit and about 5n gates to compare x with y. Long rules are cut with helper pieces.

*Pictures that show no position.* Read all of them as one fixed position s, and let T join each of them to the picture of s and to nothing else. This adds dead ends and no loops.

**What was checked.** Counts and solutions for all puzzles with up to 3 positions and 24 random ones with 4, with a row of plates in place of each picture. Then all 4 puzzles on pictures of one bit and 12 random ones on two bits. The program is `lab/test_all_clauses.py` (unfiled).

**Steps of a Lean proof.**

1. Write the machine as a condition on states, as `Fits` does in UniversalPuzzle. Prove that it is a list of rules on three pieces. `rules_iff` in UniversalPuzzle does this for the machine without a latch, with the same gates.
2. Build the circuits for T and O. `exact_circuit` in NoIdleLoops already has the comparison of bit strings and the repair for pictures without a position.
3. Show that a room shrinks and that rooms with one picture form a path. NoIdleLoops does the same for a machine with a pointer only (`quiet_walks`).
4. Show that a step which changes the picture is the side of no square. Then count crossings as in `same_trace`.
5. Conclude with the definitions of `UniversalTarget`.

**Untested shortcut.** Start from the machine of `small_exact`, which already has the pointer and exact solutions, and add only L and B. Nobody has checked whether its rules for the pointer can stay as they are.

**What failed.**

- *Two rows or two pictures with the latch as the only pointer.* Counts are right, solutions are not. A move that is taken back at once leaves a loop.
- *Asking the circuit about (second, first) while the latch is in.* After the click the pair is illegal, so a one-way move can never be played. The circuit has to be asked about (first, second) in both places of the latch.
- *Sending equal pictures through the circuit.* A circuit says no to equal pictures, and the latch can never come out again.
- *No click while both pictures agree.* This would remove the idle loop, but then the latch can't change without a shown move. Exact counts fail for k = 0.
- *Accepting both orders of two pictures at the pointer.* Every move then has two passages, and going through one and back through the other is a loop (`both_orders` in NoIdleLoops).

### Gap B. From the list to blocks with a one-way plate

**Missing statement.** `LogicTarget` implies `SlidingTarget`. In other words: take a list of rules on at most three pieces that is a puzzle with exact solutions under the latch rule. Then its box of plates and rods is so too under the same rule.

**What is there.** For exact counts it is done: `slides_iff` in OneLatch works for every box and every rule about the plates. For exact solutions it is done when the rule forbids arrangements (`box_loops_under` in [SolidLoops](../../proofs/SolidLoops.lean)). The latch rule forbids steps and not arrangements, and this case is open. CompactAll.lean (unfiled) has a second proof of the case without a rule.

**Best idea.** The same proof again, with one-way steps. Over each legal state of the plates the places of the rods can be joined and have no loops, since a rod that has several true pairs can slide between them. During a step of one plate, every rod has a true pair that stays true. So the step of the plate can be made with the rods in any place that fits at both ends, and two such places are joined by steps of rods that fit at both ends too. Steps of rods can always be made both ways. A one-way plate step and a rod step form a square in which both orders are allowed.

**Watch out for** rules that name one piece in both places. Their rods are free and do no harm. SolidLoops treats them, and CompactAll drops them first.

### Gap C. The falling part inside the box

**Missing statement.** Replace the latch rule by blocks. [LatchBox](../../proofs/LatchBox.lean) adds a chamber with two parts at the end of any box of plates and rods, where the hollow of the plates ends. The **pawl** falls into the layer behind the latch plate when this plate is in, and then the plate can't come out. The **lifter** is a hook that raises the pawl. It can go up only while the button plate is in.

`Keeps` says what the chamber has to do:

- in every full arrangement the old parts stand as they could without the chamber, and the pawl and the lifter have two places each,
- the pawl is down only if the latch plate is in and the lifter is down,
- the lifter is up only if the button plate is in,
- and every arrangement that meets these conditions fits.

Given `Keeps`, Lean has the rest for the blocks: `upright` says that pushes of any group of parts, each followed by the fall of the pawl, are exactly the plays of the old parts under the latch rule.

**What is left.**

1. `ChamberWorks`: the drawn chamber does what `Keeps` says, for every list of rules. It is a statement about cubes only. Lean has the first part: the pawl and the lifter have two places each (`pawl_place`, `lifter_place`). Left are that plates and rods can't use the room of the chamber, and which places go together. A program confirmed the whole statement for 2 to 4 plates and at most 2 rods. The proof will look like `fits_iff`. The shapes `pawlShape`, `lifterShape` and `chamberRoom` are in the file.
2. Pushes of groups. `upright` allows the hand to push several plates at once, and the theorems on the latch count single slides. One needs that a push under the latch rule can be split into single slides that obey it. `pushes_play` in PlatesOnRods does this without the rule. The push that takes the latch plate and the button plate in together must be split as latch first, button second.
3. The reading can jump if a hand pushes two plates at once. [NoSkips](../../proofs/NoSkips.lean) builds a box for reversible puzzles in which it can't. The same is needed here.
4. The walls with the chamber are connected, and the box can be opened. Here `box_opens` has to change, because the chamber reaches above the old lid and below the old floor.

**Conditions that can't be dropped.** All of them come from searches with whole cubes (unfiled, `lab/test_falling_latch_box.py`).

- *Only the pawl may fall.* The rods have two heights. If they fall too, the box loses legal positions, even for reversible puzzles. So either friction or a hand holds the other parts, or a spring moves the pawl.
- *The pawl rests on the latch plate itself.* If a rod passes the message on, a player can leave this rod in the place for "pawl up", and the latch is useless for ever.
- *The lifter carries the pawl.* If only one part may move at a time, a fallen pawl stays down.
- *The box stands upright.* Turned upside down, the pawl is always up and the same box is the reversible puzzle. That also gives a way to reset it: turn it over, go back, turn it upright.

**What failed.** `falling_latch` can't be used directly for the plates. There the bolt and the button slide along different axes, and in the box both plates slide along the same one. The lifter solves this.

The chamber adds two parts. So the box of `small_latch` gets 14n + 10g + 9 parts, and the one of `one_latch` gets 3N² + 4N − 6.

**The same for the box with one exchanged key.** [UniversalLatchBox](../../proofs/UniversalLatchBox.lean) gives the box of S9 a side pocket with a pawl and a lifter. Lean has the rule for the places of the two small parts (`legal_put`). The plays, the place for the pocket and the assembly are missing.

A spring can do the work of the weight. SpringLatch.lean (unfiled, Lean) proves that the box of `one_latch` with a pawl that jumps down by itself is the puzzle, as rules and without shapes.

### Gap D. Continuous sliding with exact solutions

**Missing statement.** Take the box of S7. Two continuous motions with the same ends can be deformed into each other if and only if they show the same solution after moves taken back at once have been removed. All parts may slide at the same time. The parts have no gap. This is written and not in Lean.

**First route, through the plates.** `path_classes` (M4) says that motions of the box are the same as motions of its plates in a space made of cubes: the legal states are the corners, and a cube belongs to the space if all its corners are legal. What is missing is one lemma about such a space.

> For a list of rules on finitely many pieces: every path between two corners can be deformed, with its ends held still, into a path that follows a list of steps. Two lists of steps give paths that can be deformed into each other if and only if `Deform` joins the lists.

Then `small_exact` finishes the proof. [Plate paths](plate_paths.md) has the lemma in words.

**Second route, through all parts.** [Smooth loops](smooth_loops.md) is a written proof for all boxes of unit-cube solids. `loops_kept` in StepCells.lean (unfiled, Lean) has the harder half. It works for every set of solids made of unit cubes. If two continuous motions can be deformed into each other, then the lists of whole pushes along them differ only by triangles (two groups along one axis, one after the other or together) and squares (two axes in either order). For plates and rods one has to go from pushes of groups to slides of single parts. This should be easy here: plates move along one axis, each in its own chamber, and rods along the other two, each in its own lane. The note to this file, whole_step_loops.md, proves it on paper for every box without a "locked ring". The direction that is in Lean is the one that matters most: different solutions stay different.

**With the latch rule** there is no continuous statement yet. It has to say what the rule means while a plate is between its places. The falling pawl of gap C would answer this by itself: one only has to allow all parts to slide continuously while the pawl goes down whenever it can. Nobody has written this down.

### Gap E. Parts that turn

**Missing statement.** Property 6 for a box of plates and rods, in a proof that has been read twice or that Lean accepts.

**What is there.** Two written proofs by different methods. They can check each other.

| | [Plate turns](plate_turns.md) and [the bound](plate_turn_bounds.md) | free_motion_box.md (unfiled) |
| --- | --- | --- |
| Looseness | Below some positive number for each design. With a number: 1 / (1,000,000 L) | At most 1 / (400 D) |
| Result | Exact solutions, for the small unnamed gap. With the number: nothing merges, nothing forbidden is shown | Exact counts |
| Method | At gap zero the plates can't turn, rods can only roll, and rolling can be undone. Small gaps are a limit | Direct estimates of how far a part can lean, then one rule at a time |
| In Lean | Single inequalities | The last step, from "every rule has a near choice at each moment" to a solution (`settled_route`) |
| Second reading | None recorded. One reader rechecked the estimates and found no wrong step, and listed eight places that need a sentence more | None |

**What is left.**

1. A second reading of both.
2. Exact solutions with a number for the gap. The bound in [plate_turn_bounds](plate_turn_bounds.md) leaves open whether small gaps add new solutions, that is, loops that the ideal box doesn't have. Is there a constant c such that retreats below c / L of a cell add none? Here the parts are cut back cell by cell and across pairs of neighbouring cells. Rough surfaces can add loops at every size of error, so the way the parts are trimmed has to be part of the statement.
3. The correct start. Both proofs assume that the box was put together as planned. A rod that is put in end for end can change the puzzle. With two plates and the rules (a) and (b), exchanged rods make the box show only one position.
4. Switches that stay where they are, and the falling pawl, under turning. Nothing is written about either.

**A gap that can be printed.** The proved gaps are far too small: a micrometre or less for cells of 10 mm. The true limit shrinks like 1 over the length of the longest part (M9), so this box can't have one gap for all sizes. A bar that is guided by the housing along its whole length may do better. `capture` in HeldByHousing.lean (unfiled) shows that a bar in a snug channel turns only by a tiny angle, and its gap doesn't depend on the length. For sliding, `guided_iff_whole` already has one gap for every size. Together they suggest a new box in which the housing guides every rod. Nobody has drawn it.

**What failed.** One gap for boxes of every size, for the plates and rods as they are drawn. Keeping the poses close to the ideal ones is not enough by itself to keep the loops. Comparing all ways to put the parts in, instead of starting from the planned one.

### Gap F. Continuous motion and exact counts

Properties 2 and 6 meet in one point that is easy to miss. When many parts move at once, what is "one change of the shown position"? Two plates can arrive at the same moment, and the reading jumps over a position in between.

- *Use labels.* Give each plate the label of the end where it was last. Labels change one after the other, or can be put in an order. `settled_play` in SettledPlay.lean (unfiled) proves that this order is always a legal play.
- *Change the machine.* [NoSkips](../../proofs/NoSkips.lean) gives each position its own plate. In the middle of a move the plates of both ends are up. These plates are the puzzle with exact counts (`machine`), and in a box with these legal positions one push never changes the reading by more than one move (`push_joined`). Two things are missing: the theorem that puts both into one box, and motions in which the parts have different speeds.

The machine of gap A has to be checked for this. One push could turn the pointer and, in the same moment, change some bits of both pictures together with their twins. Whether the gates rule this out is not known. If they don't, the trick of NoSkips has to be added.

### Gap G. One statement in one file

Once A to C are done, write one Lean file with one set of definitions and one theorem. [UniversalTarget](../../proofs/UniversalTarget.lean) is a proposal for the definitions. It should then also have:

- the falling part in place of the latch rule,
- pushes of groups,
- the limits X1 to X5 in the same words,
- goals, as in GoalDoor,
- and property 8. For this, replace the circuit of the puzzle by the universal circuit of `slim_universal` in SlimBox, as `slim_latch` does, and keep the switch plates still with `box_loops_under`. The comparison of the two pictures must be made of fixed gates that don't depend on the switches.

### Later: what a hand needs

The box is closed. [PlateHandles](../../proofs/PlateHandles.lean) gives plates and rods handles that reach through slots, and proves that the box stays the same puzzle and that the walls with slots and each part with its handle are still one block. Still missing there: that two handles never touch, and the assembly. [WholePlates](../../proofs/WholePlates.lean) opens the windows of the plates so that no plate has to be cut. Its assembly is not proved either. A bolt that comes out exactly when the puzzle is solved is started in [PuzzleLock](../../proofs/PuzzleLock.lean). Friction and force are in no theorem. Nobody has printed such a box.

## 7. Unfinished and unfiled work

The items below are not in `proofs/` or `research/` under these names, or they are not finished. They are sorted by how sure they are. A name that ends in `.lean` was run again for this page unless the text says otherwise.

### Accepted by Lean, not filed

| File | What it proves | What it is good for |
| --- | --- | --- |
| UniversalTarget.lean | The target as two definitions. Exact solutions imply exact counts. A box without a rule plays only reversible puzzles | Gaps A, B and G |
| JoinedBoxes.lean | `box_iff_undoable`, `every_box`, `circuit_box` and continuous sliding without open hypotheses | S4, S5, M1 |
| CompactAll.lean (needs ThreeCopies.lean) | A second proof of Theorem 1, with 64n + 10g + 57 parts if every picture shows a position. Also the case where two independent moves may be swapped: 151n + 72g + 40 parts for a circuit that checks a position. In every class of plays the least number of shown moves is the length of the shortest solution in the class | Prices of solutions. A check of Theorem 1 |
| StepCells.lean | For all solids made of unit cubes: if two continuous motions can be deformed into each other, their lists of whole pushes differ only by triangles and squares | Gap D |
| LatchNeeds.lean | What a latch needs: a release, and a button that is not free | W10 |
| SpringLatch.lean | The box of `one_latch` with a pawl that moves by itself is the puzzle. Rules only, no shapes | Gap C |
| OneWeight.lean | One falling weight with three heights, in a box that may be turned over, plays every finite puzzle. Two heights never do. Rules only | Gap C, another way |
| OneRatchet.lean | One ratchet with three stops and 10n + 5g + 5 more shafts play every puzzle whose moves are checked by g gates, one-way moves included. Exact counts. Rules for shafts only | One-way moves with parts that turn by design |
| CrossedShafts.lean | A box in which every part is a shaft with fans that only turns is every reversible puzzle. Continuous turning of all shafts at once, with exact counts. The outlines of the turned fans are a hypothesis | The same |
| SettledPlay.lean | A motion in which every rule has a near choice at every moment is a solution with an exact number of moves | Gaps E and F |
| PerfectFit.lean, SmallClearance.lean | Two poses are joined in the perfect fit exactly when they are joined at every small gap. For finitely many poses one gap is enough | Gap E |
| HeldByHousing.lean | A bar in a snug channel can only turn by a tiny angle | Gap E, a gap that can be printed |
| OneAssembly.lean | Every set of cube solids can be changed by one small groove in each part so that it fits together in only one way, and moves as before | Gap E, the correct start |
| MotionMap.lean | Every mechanism whose space of positions has a finite map, turning parts included, is the same finite puzzle as a box of sliding blocks, with exact counts. That rigid solids have such a map is quoted from the theory of semialgebraic sets | Motion in space |
| SolidsArePuzzles.lean, StatementCore.lean | What "this object is this puzzle" should mean, for motions in general | Gap G |
| OneBallTilt.lean, MarbleLogic.lean | One ball in a tilted maze plays every finite puzzle with one-way moves, at a size that follows the number of positions. Lists of rules as identical balls on tracks | Other bodies for the same theorem |

### Written, without a second reading

| Note | Claim | Weakest point |
| --- | --- | --- |
| The pointer and latch machine, in `filing/final.md` of the counterexamples folder | Gap A | It treats rules and not blocks. Checked only for small puzzles |
| [Plate turns](plate_turns.md), [the bound](plate_turn_bounds.md) | M6, M7 | Gap E lists what is missing |
| free_motion_box.md | M8 | Steps 1 to 3, which lead from solids to inequalities |
| [Smooth loops](smooth_loops.md) and whole_step_loops.md | Two proofs that continuous sliding has exactly the loops of whole pushes, for all cube solids | Two people can compare them |
| [Flat puzzles](flat_puzzles.md) | Every list of short rules is a flat tray of n + 2nm loose tiles in one layer, for n pieces and m rules | Lean has only the shapes so far ([FlatRules](../../proofs/FlatRules.lean)) |
| [Punched card](punched_card.md) | One fixed box, one exchanged key and no other loose part besides the plates, with long pushes | Continuous tilt |

### Started, with a known gap

| Work | What stands | What is missing |
| --- | --- | --- |
| [LatchBox](../../proofs/LatchBox.lean) | Everything about the falling pawl, if the chamber does what `Keeps` says. Pawl and lifter have two places each | The rest of `ChamberWorks` and the other points of gap C |
| [UniversalLatchBox](../../proofs/UniversalLatchBox.lean) | The places of a pawl and a lifter in a side pocket of the box with one exchanged key | The plays, the place for the pocket, assembly |
| [PrintedBox](../../proofs/PrintedBox.lean) | The box with one exchanged key when groups of parts move | The same with gaps |
| [PlateHandles](../../proofs/PlateHandles.lean), [WholePlates](../../proofs/WholePlates.lean) | Handles for plates and rods, with walls and parts in one piece each. Plates without a cut | That two handles never touch. Assembly |
| [NoSkips](../../proofs/NoSkips.lean) | The plates are the puzzle, and a push never skips a position | Both in one box. Parts at different speeds. The latch |
| [PuzzleLock](../../proofs/PuzzleLock.lean) | A bolt like a comb. It hinders nothing while it is in, and it can start outwards only while all its plates show the goal | That it comes out exactly when the puzzle is solved. In S11 the door stays inside the box, and this bolt leaves it |
| [CamShaft](../../proofs/CamShaft.lean) | One loose shaft with cams in closed rings. No step breaks the rules | That every allowed move can be played. The solids |
| [BigBoxes](../../proofs/BigBoxes.lean) | First lemmas | The aim: some puzzle on n plates needs at least 2^n / (parts + 1) cells of room, whatever the solids look like. This would be X4 for solids |
| RatchetShafts.lean | A box of crossed shafts with one pawl plays its rules without the step back | The last join with OneRatchet.lean. Not run again here |
| Tilted balls at circuit size, tilt_memory.md | Nine small puzzles pass all tests | A proof |
| [BlindLatch](../../proofs/BlindLatch.lean) | Closed-eyes play with a latch, for plates | The rods of the solid box |
| [RodKindsAll](../../proofs/RodKindsAll.lean) | Rods with rules of any kind: one large class makes no ring of five positions, so it doesn't make every puzzle | That every kind of rod outside this class makes all reversible puzzles |

[Unfinished work](in_progress.md) keeps a list for the whole theorem.

### Computed or only an idea

- A latch with pawl and lifter in whole cubes: three small boxes, and as rules for all 64 puzzles on three named positions. Both agree with the latch rule.
- Random turned poses of two small boxes at the gap of free_motion_box.md: no fault found.
- Hidden rods that go to their places by themselves when the box is tilted (`lab/tilt_rods.py`): right in all small cases, no proof yet.
- A box whose housing guides every rod, so that one gap serves all sizes: idea only.

### Doubts that were settled

- "Sliding boxes always keep the solutions apart" is false for other boxes. Two free plates, read as four positions, have two orders that count as one play. The theorem needs the machine of L5 (`two_orders` and `idle_loop` in the unfiled SolidLoops.lean of the counterexamples folder).
- "A rod can carry the message from the latch plate to the pawl" is false. See gap C.
- The sentence that parts that turn "reach nothing new" is false for every gap that doesn't shrink with the size of the box.

## 8. The larger theorem about motion in space

The puzzle theorem is a part of a larger goal: the same for anything that rigid parts can do, with real distances, hidden information and waiting. It is much further away. No construction has all of its properties. This section only says where each part stands. [The map](../../INDEX.md) has the details.

| | Goal | Best result | Status |
| --- | --- | --- | --- |
| M | The whole shape of the space of positions at small size, holes of every dimension included | True if a circuit checks whole faces of cubes, and not only single positions | `compact_circuit`, `compact_topology`: written |
| A | One machine with rules, shape and prices together | Four loose movers for every finite complex of dimension at most two, but with no bound on the size. For solutions of puzzles, Theorem 1 has size, loops and numbers of moves together | `all_at_once`: reviewed, rests on a draft. Theorem 1: Lean |
| B | Hidden information: two secrets that the puzzle doesn't tell apart feel the same | With guided parts. With loose balls, at a size that can grow like n! | `opaque_box`: reviewed, its no-jam rule is a hypothesis. hidden_loose.md: logic Lean, solids written, unfiled |
| C | The number of distances that have to be measured | Between (n − 7)/2 and 2n + 5 for dimension n | `no_fixed_meters`: reviewed. Upper bound: written, unfiled |
| D | Leaving every hidden position at once, without waiting | Possible exactly under a local condition. For puzzles it holds only if the graph is a path or a ring. So the goal should allow waiting | `departure_all_dimensions`: reviewed |
| E | The real distance that parts travel | Two loose movers with a distance that counts only inside windows | `windowed_distance`: reviewed |

**A limit that divides the goal.** A machine can't have both a fixed number of moving parts and a size that follows the circuit. For one explicit family with 7n/2 gates, m parts need at least 2^(n/(24m) − 4) faces, while n/2 cubes with few faces are enough (few_bodies.md: written, unfiled).

**What is not joined at all.** Hidden information with loops or with circuit size. Real distance with circuit size. Full shape from a circuit that checks only positions.

**The strongest next conjecture** is at the end of [the progress page](subtheorems.md#strongest-next-theorem). It asks for a machine of small size in which chosen loops are filled and the others are kept.

## 9. What comes from earlier work

"No source" means that a targeted search found none. It is not a proof that there is none. The sources were mostly read through extracts. Compare the wording with the paper before quoting it. [Earlier work](universal_puzzle_prior.md) has the links and more detail. Read the first paper in the table together with the correction by Schwerdtfeger, [arXiv 1312.4524](https://arxiv.org/abs/1312.4524): when rules are put together, the pieces in one rule have to be different.

| Part | Earlier work | What is left |
| --- | --- | --- |
| Rules on three pieces are enough for reversible puzzles, with exact counts | Follows in a few lines from Gopalan, Kolaitis, Maneva and Papadimitriou, [arXiv cs/0609072](https://arxiv.org/abs/cs/0609072), Definition 3.1 and Lemma 3.5. They cut long rules into rules on three pieces and keep connections | The size from a circuit. No source |
| Keeping a second copy and exchanging it | Hirahara and Ohsaka, [arXiv 2401.00474](https://arxiv.org/abs/2401.00474), section 5.2, for reachability | Exact counts from every hidden state |
| Exact solutions without a bound on the size | Follows by a short deduction from Schnider and Weber, [arXiv 2307.03446](https://arxiv.org/abs/2307.03446), Lemma 2.5. The deduction has not been reviewed | The size from a circuit, and the solid box. No source |
| Every shape occurs as a space of solutions | Known: Schnider and Weber, same lemma. For linkages Kapovich and Millson, [arXiv math/9803150](https://arxiv.org/abs/math/9803150), up to finitely many copies | Size and loose solids |
| Universal circuits | Valiant 1976 | One list of rules with switches for all puzzles |
| Sliding blocks can compute | Hearn and Demaine, [arXiv cs/0205005](https://arxiv.org/abs/cs/0205005), for reachability. Rods that block each other are an old idea, in rod logic and in railway lever frames | A closed box for every list of rules, with exact counts and assembly. No source |
| Continuous sliding is the same as whole steps | Known for equal squares in a rectangle, also for the whole shape: Alpert and others, [arXiv 2010.14480](https://arxiv.org/abs/2010.14480), Theorem 3.5 | Other shapes, hooked groups, gaps |
| Reversible parts give reversible behaviour | Gadgets and Gizmos, arXiv 2612.10147, Corollary 4.15 | |
| One-way moves | Self-closing doors simulate every gadget: Bosboom and others, [arXiv 2006.01256](https://arxiv.org/abs/2006.01256), Theorem 2.4. There a walker passes through many doors, and lengths are not counted | One latch in all, exact counts, solids. No source so far. Theorems 5.8 to 5.11 of arXiv 2612.10147 have not been read. Read them before claiming anything here |
| Rules on two pieces allow majorities | Schaefer 1978, Dechter 1990, and others | That the condition in X2 is enough. No source |
| Counting switches and rules | The usual counting argument of Shannon | The box that reaches the bound. No source |
| Play without seeing the hidden pieces | Merging states with shared commands is known, see Mahadev and others, [arXiv 1701.00441](https://arxiv.org/abs/1701.00441) | One program for each solution. No source, but only one search was made |

## 10. How to check the proofs

**Install.** [Lean 4.12.0](https://github.com/leanprover/lean4/releases/tag/v4.12.0). No library is needed.

**Run one file.** The Lean files of this library are short programs that stand alone or need others in front. Two styles occur.

- The file begins with `import` lines. Compile the named files first, and then the file:

  ```
  cd proofs
  lean -o GridMotion.olean GridMotion.lean
  LEAN_PATH=. lean GuidedGaps.lean
  ```

- The header says "Prepend X.lean". Then join the files and send them to Lean. If one of them has `import` lines, remove these lines first:

  ```
  cat PlatesOnRods.lean OneLatch.lean | sed '/^import /d' | lean --stdin
  ```

**What goes in front.**

| File | Needs, in this order | Time |
| --- | --- | --- |
| UniversalPuzzle, PlatesOnRods, CompactMachine, GridMotion, LoopsKept, StepGraphs, UniversalBox, OneKey, EndlessParts | nothing | seconds |
| FallingLatch | UniversalBox | seconds |
| PrintedBox | GridMotion, UniversalBox | seconds |
| WholePlates | PlatesOnRods, UniversalBox | seconds |
| PlateHandles, FlatRules, PuzzleLock, LongSolutions | PlatesOnRods | seconds |
| UniversalLatchBox, CamShaft, FallCount | UniversalBox | seconds |
| HiddenWork, BigBoxes | PlatesOnRods, UniversalBox | seconds |
| OneLatch | PlatesOnRods | seconds |
| LatchBox | PlatesOnRods, OneLatch | seconds |
| NoIdleLoops, BlindPlay, PuzzleLimits, SwitchCount, CircuitBox | UniversalPuzzle | seconds to a minute |
| SlimBox | UniversalPuzzle, CircuitBox | seconds |
| SmallLatch | UniversalPuzzle, CircuitBox, SlimBox, PlatesOnRods, OneLatch | a minute for all |
| SolidLoops | UniversalPuzzle, NoIdleLoops, LoopsKept, PlatesOnRods | a minute for all |
| BuildingBlocks, SmallestRatchet, OneTimeParts, GoalDoor | PlatesOnRods, OneLatch | seconds |
| RodKinds | UniversalPuzzle, PuzzleLimits, PlatesOnRods | a minute for all |
| FreeLabels | UniversalPuzzle, SwitchCount | seconds |
| GuidedGaps | GridMotion | seconds |
| NoSkips | PlatesOnRods, CompactMachine | seconds |
| SlidingPlates, PlateHomotopy, PlatePaths | each needs the ones before it, see the import lines | seconds |
| PlateTurns, and after it PlateTilt and PlateMargin | OneBody | seconds |
| PlateReverse | PlatesOnRods | seconds |
| JoinedBoxes | CompactMachine, UniversalPuzzle, GridMotion, PlatesOnRods | seconds |
| UniversalTarget | UniversalPuzzle, NoIdleLoops, PlatesOnRods | seconds |

**What to look at.** An accepted file prints no line with `error` and no warning about `sorry`. Most files end with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` may appear there.

**Run many files at once.** `python -B lab/check_station.py --only NAME` finds the files that a file imports. It doesn't read "Prepend" in a header. For such files the order has to stand in its table `DEPS`. If a file there fails with "unknown namespace", the order is missing and the proof is fine.

**Programs.** The finite checks in `lab/` need Python only. Each says at the top how to start it.

## 11. Easy mistakes

- **k has two meanings.** In `rules_box`, `every_box` and the `circuit_box` of PlatesOnRods, k counts slides of visible plates. In `machine_box`, `box_iff_undoable` and everywhere in OneLatch, k counts how often the position changes that is read from the plates. The second one is the meaning of this page.
- **Two kinds of circuit.** In `small_machine`, CircuitBox, SlimBox and SmallLatch the circuit sees two pictures and checks a move. In CompactMachine and the `circuit_box` of PlatesOnRods it sees one picture and checks a position. There a move always changes one visible piece.
- **Pictures without a position.** `small_machine`, SlimBox and SmallLatch assume that every picture shows some position, and several pictures may show the same one. In `small_exact` and the `small_box` of SolidLoops some pictures may show nothing, and every position has one picture only.
- **Two kinds of loops.** With `NoIdleLoops.Exact` the puzzle is a graph, and four moves around a square are a loop. With `LoopsKept.SameLoops` the square is filled. A theorem about one of them doesn't give the other.
- **Loops and one-way steps.** With a latch there are three ways to define "deform". This page uses "both orders": two steps may be exchanged if the player may make them in both orders, and a step cancels with its reverse if both are allowed. A stricter way asks that all four sides of the square work both ways. A looser way ignores directions. The machine of gap A has exact solutions in all three. The box of OneLatch has them in none.
- **"Solids can't make a one-way move"** needs three conditions: the hand can slide every part both ways, no part moves by itself, and plays are compared between all arrangements. A hand that can push a part but not pull it does make one-way moves.
- **The latch and the switches are rules for the player** in all Lean theorems about the big box. Nothing in the blocks keeps them, until gap C is closed.
- **One box for all puzzles** means one box for each size: for each N in `one_latch`, for each n and g in `one_small_latch`.
- **`PlatesOnRods.box_iff_undoable` and `every_box` have hypotheses.** They are filled in by [JoinedBoxes](../../proofs/JoinedBoxes.lean).
- **`every_puzzle_keeps_loops`** doesn't say that its machine is the box of plates and rods. To get the solid box, use `every_set` in SolidLoops.
- **The box opens only with a cut** through all plates. So "the box can be put together" includes a joint in every plate.
- **M2 needs small gaps for many parts.** For 23 moving parts the gap has to be less than 1/24 of a cell.
