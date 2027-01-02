# Different ways to solve in the solid box

Checker for everything below: `lab/test_solid_box_loops.py`. It writes the solids down again from `proofs/PlatesOnRods.lean` and uses none of its theorems. The corrected statement and both failures are also proved in `proofs/SolidLoops.lean`. Put `PlatesOnRods.lean`, `LoopsKept.lean`, `UniversalPuzzle.lean` and `NoIdleLoops.lean` in front of it, in this order, and run Lean once. It contains no `sorry` and uses the three standard axioms only.

## Claim 1. Item 3 of `research/universal/subtheorems.md`

Claim as written: "Two plays of the solid box with the same ends can be deformed into each other exactly when they show the same solution after moves that are taken back at once are removed."

**Verdict: WRONGLY STATED.** The sentence does not say which box. It is false in both directions for boxes that `rules_box` and `box_iff_undoable` of `PlatesOnRods.lean` allow. It is true for the box that is built from an exact machine of `NoIdleLoops.lean`. This is now proved in Lean (`exact_box_iff_undoable`), so item 3 is settled in its corrected form for parts that slide.

### Failure A. Different solutions, one play

Two plates, no rod, no rule. Each plate shows one switch. Push plate 1 and then plate 2, or plate 2 and then plate 1. The ends are the same. No push is taken back, and the two lists of moves differ. But both plates can move at the same time, so one play deforms into the other. The space of the box is a filled square. This is the smallest case, because a box with one plate shows at most two positions and one move. The same happens in every box where two shown plates can move independently of each other in one full arrangement. Lean: `two_orders`.

### Failure B. One solution, two plays (an idle loop)

Three plates a, b, c and two rods, with the rules "a or b or c is pushed in" and "a or b or c is pulled out". Plate a is shown, b and c are hidden. All hypotheses of `rules_box` hold, and the box shows one free switch. The plates have six legal positions, in a ring:

    001, 011, 010, 110, 100, 101, and back to 001.

One trip around the ring shows "a in, a out". After the undone move is removed, nothing is left. The trip cannot be deformed to waiting, because the whole space of the box is a ring up to deformation. If all three plates are hidden the trip shows nothing at all. Lean: `idle_loop`, where all three plates are shown and only a is read.

This is the smallest case. Boxes with at most two plates, and boxes with three plates and at most one rod, have no such loop. One rod forbids at most one corner pattern, so it never makes a loop with any number of plates. Without any loop in the space there is no idle loop.

The box that `box_iff_undoable` gives today has the same defect. Its hypothesis is filled with `machine_iff_undoable` of `UniversalPuzzle.lean`. That proof uses a circuit with the property `Right`, and `right_not_exact` of `NoIdleLoops.lean` says that such a machine has too many loops as soon as the puzzle has a move. By the theorem below the solid box inherits them.

### When the sentence is true

Call a set of positions with its steps and filled squares the *space of the rules*. By the theorem below, the sentence is true for a box with the rules F and a reading of its plates exactly when the machine given by F satisfies the condition `loops` of `Exact` in `NoIdleLoops.lean`. So:

* For the rules from `exact_iff_undoable` and their reading it is true. There, positions of the puzzle are read from a pointer and many plates. One plate is not one piece of the puzzle.
* If every plate is shown and read as a switch, it is true exactly when no four legal positions form a square, which means that two plates are never free at the same time.
* For a puzzle with a legal square and plates that are read as switches, hidden plates can still make it true. The box of failure B with a and b shown and c hidden shows all four positions of two switches. Its ring has one loop, and so has the graph of four positions and four moves. Pushing a first and pushing b first are then two plays that cannot be deformed into each other. The fewest plates and rods are again three and two.
* If independent moves of different switches may be exchanged, the sentence changes to: "exactly when the solutions that they show deform into each other, where undone moves may be removed and two neighboring moves of different switches may be exchanged if all four positions are legal". This holds for the box with the rules of `every_puzzle_keeps_loops` and `split_keeps_loops` of `LoopsKept.lean`. It fails for the box of failure B with one plate shown.

### The first step that the note names

"Show that every loop of the box that changes no plate shrinks."

* This is true. While the plates stand still, a rod has all four places, three places in a row, two neighboring places, or one place. With all four places the ring fills in, because the rod can move sideways and up at the same time.
* It depends on what counts as a small change. If only moves of *different* parts may be exchanged, the ring of one rod stays open. The smallest box is one plate and one rod with the rule "a is pushed in". So the list of small changes must contain the exchange of the two directions of one rod.
* It is not enough for the sentence. In failure B all loops over one position of the shown plate shrink, and there is still an idle loop. Two more facts are needed: the places of the rods that fit before and after a push of a plate are joined, and some places fit at all four corners of every legal square of plates. Both hold for rods.

### Theorem (the corrected statement)

Take rules with at most three choices each, and the box `build` of `PlatesOnRods.lean`. Small changes of a play are: removing or inserting a slide that is undone at once, and replacing one side of a square of four full arrangements by the other side. Then two plays with the same ends can be changed into each other exactly when the walks of their plates can, in the space of the rules. Lean: `same_plays`.

Proof. By `fits_iff` a full arrangement is a position s of the plates and a place of every rod, and a rod may be in a place exactly when the choice of this place is met. Send a play to the walk of its plates.

1. The set of places of a rod depends only on which choices are met. It is a full square, a path, or one point. None of these has a loop, and all are connected. The rods do not hinder each other, so the same holds for all rods together.
2. If one plate moves, each rule has a choice that is met before and after (`allowed_shared`). The places that fit before and after belong to the choices that are met at both times. So they are again of the kind in step 1.
3. If four positions of two plates form a legal square, look at the corner where neither of the two plates meets a choice of a given rule. The rule holds there through a third plate, which does not move. So one choice is met at all four corners.
4. These are the conditions `Tight` of `LoopsKept.lean`, and `same_loops` gives the theorem. A rule that names a plate in both positions has a free rod, and steps 1 to 3 are clear for it.

With `exact_iff_undoable` this gives: **every finite puzzle whose moves can be undone has a closed box of loose solid blocks in which two plays with the same ends deform into each other exactly when they show the same solution after undone moves are removed.** Lean: `exact_box_iff_undoable`, which also has the converse.

### What was computed

* All whole shifts of all parts were tried. Each plate has two places and each rod has four. No part has any other freedom. No rod slides along its length, and no plate moves with a rod.
* All boxes with one rod, at most three plates and any ordered rule of at most three literals, repeats allowed, and all unordered pairs of rules without repeated literals on at most three plates. That is 359 and 972 boxes. In each the space of all arrangements has the same number of pieces and loops as the space of the rules, and the same Betti numbers over a prime field. Exactly four boxes have a loop, and they are the box of failure B up to naming the places of the plates. The checker repeats 486 of these boxes. The argument `all` runs all of them, which takes some minutes.
* The fewest plates and rods for each failure were found by trying every set of shown plates in these boxes.

### Replacement text

In `research/universal/subtheorems.md`, item 3.

Old:

> - **Statement.** Two plays of the solid box with the same ends can be deformed into each other exactly when they show the same solution after moves that are taken back at once are removed.

New:

> - **Statement.** Every finite puzzle whose moves can be undone has a solid box with the following property. Two plays with the same ends can be deformed into each other exactly when they show the same solution after moves that are taken back at once are removed. The box has to be built from an exact machine (`exact_iff_undoable`). For other boxes of plates and rods the sentence can fail. Two plates without a rod can be pushed in two orders, and these are one play but two solutions. Three plates and two rods can have a loop that shows nothing.

Old:

> - **Status.** Proved in Lean in logic (`exact_iff_undoable`, and `loops_kept` for plates and rods). Open for solids.
> - **First step.** A rod has four places around a square. Show that every loop of the box that changes no plate shrinks, and then use `same_trace` of `NoIdleLoops.lean`.

New:

> - **Status.** Proved in Lean for solids that slide (`exact_box_iff_undoable` of `SolidLoops.lean`). `same_plays` of that file says that every box of plates and rods has exactly the loops of its rules. `two_orders` and `idle_loop` are the two boxes where the sentence fails. That continuous sliding has the same loops as whole steps is a written proof.

In the same file, table "How far along". Old: `| Different ways to solve stay different | 1/2 |`. New: `| Different ways to solve stay different | 1 |`. The sum below it changes from 6.5 to 7 of 10, and the sentence "Items 1 and 3 come first" of item 5 becomes "Item 1 comes first".

In the same file, table "What is settled", add the row: `| Different ways to solve stay different in a suitable solid box | SolidLoops.lean exact_box_iff_undoable |`.

In `index/theorems.md`, entry `plates_on_rods`, limits. Old: "Hidden slides are not counted and loops are not treated." New: "Hidden slides are not counted. Loops are treated in `SolidLoops.lean`. The box from `machine_iff_undoable` has idle loops, and the box from `exact_iff_undoable` has none."

In the header of `proofs/PlatesOnRods.lean`. Old: "Loops in the space of arrangements are not treated. LoopsKept.lean treats them for plates and rods without solids." New: "Loops in the space of arrangements are treated in SolidLoops.lean."


## Claim 2. Whole steps and continuous motion

Question: is every loop of the continuous space seen by whole steps, and can there be an extra loop through positions where parts are half a cell on their way?

**Verdict: SURVIVED, with a proof for all solids made of cubes that only slide.** No extra loop exists and none is lost. This answers the row "Do whole steps keep loops for cube solids?" of `research/open_questions.md`.

**Theorem.** Take finitely many moving parts and a fixed box, all made of unit cubes, in any number of axes. The parts slide without turning and may touch. Take all whole arrangements as corners. Put in a cell for every product, over the axes, of chains of steps "a group of parts moves by one cell", if all corners of the product are legal. These cells fill exactly the space of all legal arrangements. So this space has the loops, and the holes of every dimension, of the whole arrangements. Plays up to deformation are walks of group steps up to these changes: undone steps, squares of two steps along different axes, and triangles. A triangle says that a push of two groups at once in one direction is the same as the two pushes one after the other.

Proof. On each axis draw the planes where the coordinate of a part is whole, and where the difference of two coordinates is whole. They cut the line coordinates of all parts on this axis into simplices. A corner has whole coordinates only. An edge moves a group of parts by one. The product over the axes cuts the whole space into products of simplices. Take a closed cell of this kind and two cubes of different parts. On axis x let f(x) be the difference of their places. They overlap exactly when |f(x)| < 1 for every x. On the cell f(x) is affine, and no plane f(x) = whole number runs through its inside. So f(x) stays between two neighboring whole numbers and takes its extreme values at corners of the simplex of axis x. If |f(x)| < 1 somewhere in the cell, then f(x) = 0 at some corner of that simplex. Choose such a corner for every axis. Together they are a corner of the product, and there the two cubes coincide. So a cell that contains an illegal arrangement has an illegal corner. The fixed box is a part that stays at zero, and the same argument applies. Hence the legal space is the union of the cells whose corners are all legal. Every loop in such a complex can be pushed to its edges, and two edge loops deform into each other exactly through the cells of dimension two. ∎

Remarks.

* The triangles are needed. Two plates without a rod, with pushes of both plates allowed but no triangles, have a false loop. This is the smallest case.
* For plates and rods, steps of one part with all squares give the same loops as group steps. Plates move only along the second axis and never touch each other, and rods move along the other two axes and never touch each other. If a group of plates moves while the rods stand still, every rod uses a choice that is met before and after. The plate of this choice is not in the group, so the group can also move one plate at a time in any order. This is `seated_between` in `PlatesOnRods.lean`. So each group step is an edge inside filled squares.
* For hooked parts groups are needed. A pair that can only move together around a post has a loop that single steps do not see at all.
* Gaps, tilting and turning are not covered.

What was computed: for six boxes and for 12 random pairs of cube solids in random hollows, every open cell for one part and for two parts at a time was tested at a point with coordinates in thirds. Parts collide only in pairs, and thirds reach every cell of two parts. A point was legal exactly when all corners of its cell were.

The nearest earlier result is `hard_squares` in `index/known.md`, for equal squares in a rectangle.

### Replacement text

In `research/open_questions.md`, row "Do whole steps keep loops for cube solids?". Old: the row. New: remove the row, and add to the entry `grid_motion` in `index/theorems.md`, after "covers ... one more add up to less than a cell.": "For parts without gaps whole steps also keep every loop and every hole of higher dimension: the legal space is the union of the products of simplices whose corners are legal whole arrangements (written proof)." In its limits replace "and loops and travel distance are not covered" by "and travel distance is not covered. Loops are covered by the written proof only, and not for parts with gaps".
