# The universal puzzle theorem in full

This page states the theorem exactly, lists every step toward it with its proof and its status, and describes what is still missing. It is meant for someone who wants to finish the proof. [Any puzzle as a box of sliding parts](puzzles.md) tells the same story without the details, and [the progress page](subtheorems.md) keeps the count of what is done.

**In one paragraph.** A finite puzzle has positions, moves and a goal. The theorem says that every such puzzle is a closed box of loose solid parts, and that the box is the puzzle: the same positions, the same solutions, the same lengths, and the same ways to tell two solutions apart. If every move can be reversed, parts that only block each other are enough. If some move is one-way, one part that falls by itself is enough, and without such a part it can't be done. The box is small when the rules of the puzzle are simple, and it still works when the parts are a little too small and can turn. Most of this is proved. Not yet proved: one box with all properties together, the falling part inside the big box, and the step from ideal parts to real ones in Lean.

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

Every finite puzzle has such a circuit. A puzzle with simple rules has a small one, however many positions it has. The stickers of a Rubik's Cube need 144 bits.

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
| 3 Exact solutions | **Lean** in logic. **Lean, unfiled** for the solid box, in whole steps | **Written** in logic with finite checks. The box of `one_latch` doesn't have this property |
| 4 Solid parts only | **Lean** | The falling part alone: **Lean**. Inside the box: **draft** |
| 5 Size c (n + g + 1) | **Lean** | **Written** in logic. In Lean there is a box with 3N² + 4N − 8 parts for N positions |
| 6 Sliding of many parts at once | Which arrangements can be reached: **Lean**. Exact solutions: **Lean** for the plates, **written** for the puzzle | Missing |
| 6 Small gaps, parts slide | Which arrangements can be reached: **Lean** | Missing |
| 6 Small gaps, parts turn | **Written**, twice, by different proofs | Missing |
| 7 Assembly | **Lean** | **Lean** without the falling part |
| 8 One box for all | **Lean, unfiled**, if the player leaves the switches alone. Without property 3 | **Lean** with 3N² + 4N − 8 parts, same condition |
| 9 Limits | **Lean** | **Lean** |

Three theorems carry most of this. In all three, one part slides at a time by one cell, and nothing turns.

**Theorem 1 (reversible puzzles).** *Lean, unfiled.* Let every move of Z be reversible, and let a circuit of g NAND gates check a move between pictures of n bits. Then there is a closed box of at most 94n + 10g + 117 loose solid parts with properties 1, 2, 3 and 7. If every picture shows a position, 64n + 10g + 57 parts are enough. (`puzzle_all` and `pictures_all` in CompactAll.lean, with `box_opens` in [PlatesOnRods](../../proofs/PlatesOnRods.lean).)

Without property 3 there is a smaller box with 14n + 10g + 7 parts. Here several pictures may show one position. (`small_box` in [JoinedBoxes](../../proofs/JoinedBoxes.lean), which joins `small_machine` of [UniversalPuzzle](../../proofs/UniversalPuzzle.lean) with `machine_box` of PlatesOnRods.)

**Theorem 2 (all puzzles, one latch).** *Lean.* For every N ≥ 3 there is one closed box of 3N² + 4N − 8 loose solid parts with two special plates, the latch and the button. For every puzzle with at most N positions, reversible or not, there is a setting of its switches with this property: if the player leaves the switches alone and takes the latch out only while the button is in, then properties 1 and 2 hold. Without the latch rule the same box with the same setting is the puzzle with every move made reversible. So the latch rule is needed exactly when some move can't be reversed. (`one_latch` in [OneLatch](../../proofs/OneLatch.lean).)

**Theorem 3 (only reversible puzzles without a latch).** *Lean.* If a box of loose solid parts has property 2 for Z, and the player may slide every part both ways and no part moves by itself, then every move of Z can be reversed. The parts may have any shape. (`undoable_of_box` in PlatesOnRods, `one_way_needed` in OneLatch.)

## 4. Definitions

The Lean files repeat these definitions under their own names. The table at the end of this section says where each one is.

**Puzzle.** A set P of positions and a relation "move" between them, such that no position moves to itself. The theorems that build something ask for finitely many positions and at least one. A puzzle is **reversible** if p to q is a move whenever q to p is one.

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

**House rule.** A rule that the player keeps and that the blocks don't enforce. In `one_latch` there are two: the latch rule, and that the switches stay where they are.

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
| Exact counts for a box with a latch rule | `Becomes` in OneLatch |
| Exact solutions for a box | `Plays` in CompactAll. With a latch rule: `Same` in UniversalTarget |
| Continuous sliding | `Glide` and `Continuum` in GridMotion, `Path` in PlatePaths |

## 5. The steps

Steps L are about rules, S about solids, W about one-way moves, M about motion and X about limits. Every Lean file below was run again in January 2027 with Lean 4.12.0. Each was accepted, without `sorry` and with the three standard axioms.

### How the proof goes

**From a puzzle to rules (L1, L2).** The machine keeps two pictures of the position. A pointer says which of them is shown. The other one is hidden and can be changed bit by bit. When it is finished, rules on three pieces check with the circuit that the two pictures are equal or joined by a move. Only then can the pointer turn. One step of one piece, the pointer, changes the whole picture that is seen. So a move that changes many things at once, like a turn of the Rubik's Cube, is one step.

**Exact solutions (L5).** Fix what is shown. The hidden states that are left form a room without loops: everything in it can be shrunk to one state. Two rooms are joined by a passage for each move. If there is exactly one passage for each pair of a move and its reverse, then the whole space of states is the graph of the puzzle with every position blown up to a room. The circuit therefore has to accept only one order of the two pictures, and a comparison of bits picks the order.

**From rules to blocks (S1 to S4).** One plate for each piece and one rod for each rule, as in the definitions.

**One-way moves (W1).** Two rows of plates hold two copies of the position. While the latch is out the left row is read, and while it is in the right row is read. Turning the latch in goes from the position on the left to the position on the right, and a switch has to allow this move. Before the latch can come out again, the left row has to become equal to the right one. The button goes in only when both rows agree. So taking the latch out never changes what is read, and nothing ever goes back along a one-way move.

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
| L10 | The machine with pointer and latch has exact counts, exact solutions, one-way moves and size c (n + g + 1) together | Written, with finite checks | [Gap A](#gap-a-one-small-list-of-rules-with-one-latch-and-exact-solutions) |

L9 is proved for the machine of L2 and not for the one of L5. Nobody has shown both for one machine.

### Steps for solids

| | Statement | Status | Where |
| --- | --- | --- | --- |
| S1 | The full arrangements of the box of plates and rods are exactly: every plate in one of its two layers, every rod on a true pair of its rule | Lean | `fits_iff` in [PlatesOnRods](../../proofs/PlatesOnRods.lean) |
| S2 | If a list of short rules is the same puzzle as a set R of positions of its visible pieces, then its box is so too. Pushing groups gains nothing. Walls and parts are connected. With K plates and m rods the outside measures 8m + K + 3 by 3K + 2m + 3 by K + 7 cells | Lean | `rules_box`, same file |
| S3 | If a list of short rules is the puzzle Z with exact counts, then its box is so too, with one plate for each piece and one rod for each rule | Lean | `machine_box`, same file |
| S4 | A finite puzzle with at least one position is a closed box of loose solid blocks if and only if it is reversible | Lean | `box_iff_undoable` in [JoinedBoxes](../../proofs/JoinedBoxes.lean). The theorem of this name in PlatesOnRods has half of it as a hypothesis |
| S5 | 14n + 10g + 7 blocks are enough if a circuit of g gates checks a move. 37n + 40g + 19 are enough if it checks a position | Lean | `small_box`, `circuit_box` in JoinedBoxes |
| S6 | After one level cut every piece is connected and can be lifted straight up when its turn has come. The cut also halves every plate | Lean | `box_opens` in PlatesOnRods |
| S7 | The box keeps exact solutions. With L5 this is Theorem 1 above | Lean, unfiled | `rules_keep`, `puzzle_all` in CompactAll.lean. A second proof is `exact_box` in SolidLoops.lean |
| S8 | One box with at most 165M blocks for all reversible puzzles of L4, if the switch plates are left alone | Lean, unfiled | `one_solid_box` in RestingSwitches.lean |
| S9 | One fixed box for every set of positions of n plates. Only one loose key is exchanged. The key grows with 2^n | Lean | `universal_box` in [UniversalBox](../../proofs/UniversalBox.lean) |

### Steps for one-way moves

| | Statement | Status | Where |
| --- | --- | --- | --- |
| W1 | Theorem 2 above: one box with one latch for all puzzles with at most N positions, N ≥ 3 | Lean | `one_latch` in [OneLatch](../../proofs/OneLatch.lean) |
| W2 | Every finite puzzle is such a box with the latch rule | Lean | `every_puzzle`, same file |
| W3 | For **every** box of S2 and every house rule about what is seen, plays of the box under this rule are plays of its plates under this rule | Lean | `slides_iff`, same file. Use it again for new boxes |
| W4 | Three blocks, one of them falling, are a latch: the bolt goes in at any time and comes out only while the button is in | Lean | `falling_latch` in [FallingLatch](../../proofs/FallingLatch.lean) |
| W5 | Any box gets a latch that enforces itself if a chamber with a falling pawl and a lifter does what `Keeps` says. Turned upside down, the same box is reversible | Lean | `upright`, `turned_over` in [LatchBox](../../proofs/LatchBox.lean) |
| W6 | The drawn chamber does what `Keeps` says | Computed for 2 to 4 plates and at most 2 rods | `ChamberWorks`, same file. [Gap C](#gap-c-the-falling-part-inside-the-box) |
| W7 | A latch without a release is used up. With d of them no walk has more than d one-way moves. A button that may be pressed at any time makes the latch useless | Lean, unfiled | `one_time`, `no_ring`, `free_button` in LatchNeeds.lean |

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
| X6 | Some hidden work can't be avoided. If some hidden piece has to do nothing, it can be left out | Lean, with conditions | `hidden_work_iff`, `no_hidden_piece` in PuzzleLimits |

