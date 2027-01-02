# Can all clauses of the puzzle theorem hold at the same time?

Claim: the theorem for puzzles at the top of `research/universal/subtheorems.md`. Checker: `lab/test_all_clauses.py`, about half a minute.

| Question | Verdict |
|---|---|
| The box of `OneLatch.lean` also keeps solutions different in the sense of item 3 | BROKEN |
| Some box with one latch keeps exact counts, exact loops and small size together | SURVIVED in logic. Proof below, with finite checks |
| "Exactly k changes if and only if exactly k moves" | WRONGLY STATED for self moves, otherwise survived |
| "About as large as the shortest description of a single move" | WRONGLY STATED. Only the upper half is supported |
| The planned design with two pictures and the latch | BROKEN if "roles swapped" is taken literally, otherwise counts survive and loops fail |

So the combination is not impossible. It needs another box than the one in `OneLatch.lean`, and it needs a definition of "different".

## 1. One latch and different ways to solve

### What "can be shrunk" may mean

A play is a list of legal steps, each of one piece. Two plays with the same ends are the same when small changes lead from one to the other. With one-way steps there are three readings.

- **Strict.** Two steps are exchanged only when all four sides of the square can be played both ways. A step is cancelled with its reverse only when both are legal.
- **Both orders.** Two steps are exchanged when both orders are legal. Cancelling as before. This is `Deform` of `NoIdleLoops.lean`, carried over to one-way steps.
- **Space.** The plain space of arrangements. A one-way step is an edge like any other, and every square with four legal corners is filled.

### What the box of `OneLatch.lean` does

Computed for all 64 puzzles on three positions with three plates in each row. The counts are right in all of them.

| Closed play | Strict | Both orders | Space |
|---|---|---|---|
| Latch in, button in, latch out, button out, with equal rows, rule `Latch` | does not shrink | shrinks | shrinks |
| The same with rule `Wheel` | does not shrink | does not shrink | shrinks |
| Two plates u and u' for one position: from u to u' and back | does not shrink | does not shrink | does not shrink |
| A move and its reverse, p to q to p | does not shrink | does not shrink | does not shrink |

Row 1. The square of latch and button is legal, and "button in, latch in" is legal as well as "latch in, button in". So the round is an exchange followed by cancelling. The earlier suspicion that this round is a true loop holds only in the strict meaning. There a one-way step is in no square and is never cancelled, so the number of one-way steps never changes.

Row 3 is a break in every meaning. `every_puzzle` uses |P| + 3 plates in each row for |P| positions, so one position always has at least four plates. Smallest example: one position. `one_latch` has the same loops whenever the puzzle has fewer than N positions.

Row 4 is a break in every meaning against item 3, which removes moves that are taken back at once. Smallest example: two positions with a move each way.

**Proof for rows 3 and 4.** Give a step weight +1 when the latch goes in and the shown plate changes, -1 for the same edge backward, and 0 otherwise. At such a step the left row is {u}, the right row is {v}, u and v differ and the button is out. No other piece can move at both ends of this edge. So the edge is a side of no legal square, and both ways around any legal square have the same weight. Cancelling keeps the weight, and a backward step is never legal. So no deformation changes the weight. The closed play has weight 2 and waiting has weight 0.

**Confirmed twice.** The checker counts classes of steps by listing all states. Separately it verifies the weight on every legal square and replays a closed play of 16 steps.

**What does hold for this box.** If every position has exactly one plate, then in the meanings "both orders" and "space" every idle closed play shrinks. Two plays are the same exactly when they show the same moves one by one, with nothing removed. So the box treats "go and come back" and "wait" as different solutions. Checked for the 64 puzzles.

**Forbidding a click while both pictures agree** is no repair of this box. The latch then goes in only when the view changes, so a state with the latch in cannot be reached by idle play from a state with the latch out. The clause fails for k = 0, in all 64 puzzles.

### A box with one latch and exact loops

Use a free pointer for moves that can be reversed and the latch only for one-way moves.

Pieces. Two pictures of n bits. Every bit has a twin. Each picture has a flag, and while the flag is out the picture is locked and its bits agree with their twins. A pointer S, the latch L, its button B, one piece for every gate, and a piece d. Write T(x,y) when the puzzle has the moves from x to y and from y to x and x comes before y in the dictionary. Write O(x,y) when it has the move from x to y and not the move back.

Legal states.

1. S and L are not both in. The view is the first picture while both are out and the second one otherwise. The viewed picture is locked.
2. If both pictures are locked, d is on. While d is on, all gates are right and the gates enforce the next three rules for the pair (x,y).
3. Different pictures x and y need T(x,y) and L out, or O(x,y) and S out.
4. If B is in, then x = y.
5. If L is in and B is out, then x and y differ.

House rule: the latch comes out only while the button is in.

**Theorem.** For every puzzle on pictures of n bits, every two legal states and every k, this box can be played from the first to the second with exactly k changes of the view if and only if the puzzle has a solution with exactly k moves. In all three meanings, two plays with the same ends are the same exactly when they show the same solution after moves that are taken back at once are removed. The box has O(n + g) pieces and short rules when a circuit of g gates checks a move.

**Proof.** Fix the view v and the places of S and L, and call these states a room. In a room one picture is locked at v and the other one may be loose.

- *A room has no loops.* The states with the other picture loose and d out form a full cube in its bits, its twins, the gates and B. A loose state with d on is joined to this cube by the step of d, and every step between two such states is the side of a square with the cube. A locked state is joined to a loose one by its flag. Its gates, its twins and d are determined, so apart from B it has no neighbour that is also locked. So the whole room shrinks into the cube. All steps in it can be played both ways.
- *Rooms with the same view.* They are joined only where both pictures are locked and equal. S can move there while L is out, with B in or out, and these two steps are opposite sides of a legal square. L can move there only while S is out and B is in, by rule 5, and then it moves both ways. So the three rooms form a path. All states with view v are joined by idle steps that can be played both ways, and there are no idle loops.
- *Steps that change the view.* Both pictures are locked and different, so B is out and the gates and d are determined. By rule 3 it is the pointer for a pair in T, in both directions, or the latch going in for a pair in O. It cannot come out because B is out. So there is exactly one edge for a pair of moves that undo each other, and one one-way edge for a one-way move. Each picture is the viewed one at one end of the edge, so neither flag can move at both ends. No other piece can move there either. So the edge is a side of no square.
- *Result.* Plays up to deformation are walks in the graph with these edges, up to edges that are taken back at once. This gives the loops. For the counts, every state can be brought to both pictures equal to the view, every move starts from there, and idle plays join all states with the same view.
- *Rules and size.* T and O need two copies of the circuit and about 5n gates for the comparison of x and y. Long rules are cut by hidden pieces. Every step and every square still has a common setting of the hidden pieces, as in `split_keeps_loops` of `LoopsKept.lean`. The latch and the button are not hidden, so the directions do not matter for this.
- *Pictures that show no position.* As in `small_exact`, each of them reads as one fixed position s and is joined by T to the picture of s and to nothing else. This adds leaves and no loops. QED

The same box with two rows of plates, where a whole row replaces a picture, serves every puzzle with at most N positions. Spare plates of a position are joined to one main plate of that position by the pointer, and only main plates get moves.

**Checked.** Counts and loops in all three meanings. Rows: all puzzles on 1, 2 and 3 positions, 5 cases with spare plates, and 24 random puzzles on 4 positions. Pictures: all 4 puzzles on 1 bit, the same with four loose NAND gates, and 12 random puzzles on 2 bits. Counts only: one random puzzle on 3 bits.

**Not covered.** The proof is written by hand and not in Lean. It treats the logic. The blocks for this list of rules have not been built, and for solids the loops are still item 3.

## 2. Small size and exact loops

No family of puzzles forces idle loops at small size when a small circuit checks a move. For moves that can be reversed this is already in Lean, with exact loops: `small_exact` and `small_exact_pictures` of `NoIdleLoops.lean` need at most 28 n + 3 g + 37 pieces. `compact_circuit` says the same for puzzles in which one bit moves at a time, as a written proof. With one-way moves it is the theorem above. `exact_iff_undoable` builds big machines only because it is stated for lists of positions.

## 3. Exactly k

- Survived for every hidden state, latch in, button in, half-finished copies, k = 0, positions that cannot be reached and positions with no move out. This is `latch_plays` for the box of `OneLatch.lean`. For the repaired box it is the theorem above.
- **Self moves break the sentence.** One position with a move to itself has a solution with exactly 1 move. A box that shows one thing never changes what it shows. `Puzzle.changes` in Lean excludes this, and the prose does not. Repair: every move changes the position. A puzzle with self moves can be given a dial with two places that turns at every move. The positions are then pairs of a position and a place of the dial.
- **Two different moves between the same two positions** are shown as one. An example is a half turn to the left or to the right. In Lean a puzzle is a relation, so the prose has to say that a solution is its list of positions.
- **No position.** A puzzle without positions is no box, because every arrangement shows something. `every_puzzle` asks for one position.

## 4. Size, and the planned design

**The size clause.** The known statement is an upper bound: a constant times n plus the number of gates of a circuit that checks a move. Two corrections.

- The n is needed. If every two of 2^n positions are joined by a move, the circuit may be a constant, since it is only asked about different pictures. A box with K two-position pieces has at most 2^K states, so K is at least n.
- The lower half is not known for circuits, and it would be surprising. Let the visible pieces write a formula and let hidden pieces hold a solution of it. Keep two copies of the solution, at least one of them complete, so that one can be exchanged while the other holds. The box is small, every formula with a solution can be shown, and hidden moves join all states with the same view. A small circuit that decides which pictures are positions would decide which formulas have a solution. So if the box were never much smaller than the smallest circuit, all problems in NP would have small circuits.

The counting bound of `SwitchCount.lean` is no obstacle. It says that some puzzles have no small circuit and no small box. One latch is enough at circuit size by the theorem above.

**The planned design.** Simulated on all puzzles on 1 bit and on random puzzles on 2 bits, each from every hidden state, and one random puzzle on 3 bits for the counts.

| Version | Result |
|---|---|
| The circuit is asked about (first, second) in both places of the latch, and equal pictures always pass | Counts right. No stranded picture, no one-way move undone, no deadlock. Idle plays shrink in the meanings "both orders" and "space", not in "strict". Moves taken back do not shrink in any meaning |
| Latch in: the circuit is asked about (second, first) | Fails exactly when some move is one-way. Smallest example: 0 to 1. After the click the pair (0,1) is illegal, so the move can never be played |
| Equal pictures must also pass the circuit, which has no self moves | Deadlock in every puzzle. The latch can never come out again |
| The latch may come out without the button | One-way moves are undone |
| No flags | Counts right on 1 and 2 bits. Idle plays shrink in the meanings "both orders" and "space" in the 4 tested puzzles on 2 bits. Not proved in general |

Repaired design: the pointer and latch box of part 1.

## What depends on it

Item 1, item 3 and item 5 of `subtheorems.md`. The theorems in `OneLatch.lean` and `NoIdleLoops.lean` are not affected. Joining them as they stand does not give the whole theorem.

## Replacement texts

**`research/universal/subtheorems.md`, "The theorem we are after".** Old: the paragraph that starts with "**For puzzles.**". New:

> **For puzzles.** A puzzle has finitely many positions, at least one, and moves between different positions. Some moves may be one-way. Every puzzle is a closed box of loose solid parts, with one latch if some move is one-way. Whatever the hidden parts are doing, the box can be played from one full arrangement to another with exactly k changes of what it shows if and only if the puzzle has a solution with exactly k moves. Different ways to solve stay different: two plays with the same ends can be deformed into each other exactly when they show the same positions in the same order, after moves that are taken back at once are removed. If a circuit of g gates checks a single move between pictures of n bits, a constant times n + g parts are enough. The box still works when the parts are printed a little too small and can turn in their gaps. What is impossible is part of the theorem: without a latch no box plays a one-way move, and some puzzles have no small box.

**Same file, item 1, Status.** Old: "There is a construction with two pictures of the position. The latch turns the view from the first picture to the second. Lean has the half that says a latch is necessary (`undoable_of_box`). The other half is not finished." New:

> Proved in Lean with exact counts and solid parts (`OneLatch.lean`). That box does not have exact loops. Every change of its view is a click of the latch, so a move that is taken back at once cannot be shrunk, and a position with two plates gives an idle loop. A box with a free pointer for moves that can be reversed and the latch for one-way moves has exact counts, exact loops and circuit size. This is a written proof in logic with finite checks (`lab/test_all_clauses.py`). It is not in Lean and not yet built from blocks.

**Same file, item 3, Statement.** Add at the end:

> Two steps may be exchanged when both orders are legal, and a step may be cancelled with its reverse when both are legal. This also covers the one-way steps of a latch.

**`proofs/OneLatch.lean`, header.** Old: "Every rule between the two gives the same puzzle." New:

> Every rule between the two gives the same puzzle with the same numbers of moves. The loops can differ. With `Wheel` a round of the latch at rest cannot be shrunk by exchanging steps, and with `Latch` it can. In both cases a move that is taken back at once cannot be shrunk.

No earlier source was searched for the pointer and latch box.
