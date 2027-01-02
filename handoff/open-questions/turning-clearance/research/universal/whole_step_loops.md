# Whole steps keep the loops of cube solids

Parts are solids made of unit cubes. They slide and never turn. One of them, the box, is fixed. [Two loose parts are enough](two_keys.md) shows that sliding by whole cells reaches the same arrangements as continuous sliding. This note shows that it also keeps the loops, and in fact the whole shape of the space of arrangements. Nothing has to be deformed for that. The space already is a complex whose corners are the whole arrangements.

**Example.** Three unit squares lie in a 2 by 2 tray. There are 24 whole arrangements and every square next to the empty cell can move into it. This gives two rings of 12 arrangements each. The theorem says that continuous motion has exactly the same picture: two separate pieces, each with one independent loop. With a gap between neighbours the picture stays the same as long as the gap is below 1/4 of a cell. At 1/4 of a cell the three squares fit in one row, and the two pieces join.

| Result | Status |
| --- | --- |
| [1. The legal arrangements are the full complex on the legal whole arrangements](#1-the-space-is-a-complex) | corners and legality: lean. The rest: written |
| [2. Loops are routes of whole steps up to triangles and squares](#2-the-rules-for-loops) | one direction lean, the other written |
| [3. When steps of single parts and squares are enough](#3-when-single-parts-are-enough) | written |
| [4. A small gap changes nothing](#4-play-between-the-parts) | central step lean, conclusion written |
| [5. Printed parts](#5-printed-parts) | written, example computed |

Lean file: [StepCells.lean](../../proofs/StepCells.lean). It imports [GridMotion.lean](../../proofs/GridMotion.lean). Program: [whole_step_loops.py](../../lab/whole_step_loops.py). No second reading has been made.

## Words

There are n moving parts. Each has one place, a real number, along every axis. The box has place 0. A *whole* arrangement has whole places. A *whole step* slides one group of parts by one cell along one axis. A *bond* says that along one axis part q stays at least k cells ahead of part p, where k is a whole number: a(q) − a(p) ≥ k. Two cells of different parts do not overlap exactly when one of them is at least one cell ahead of the other along some axis. So an arrangement is legal exactly when, for every two cells of different parts, one of a few bonds holds. Touching is allowed. Shapes can be infinite, like the outside of a box.

## 1. The space is a complex

Take one axis and an arrangement a. Write every place as a whole number plus a rest, 0 ≤ rest < 1. Choose a height h with 0 < h ≤ 1, round the places with rest at least h up and all others down. The whole arrangements that arise in this way are the *corners* of a on this axis. With rests 0.2, 0.7 and 0.7 there are three: nothing is rounded up, parts two and three are rounded up, all three are rounded up. The groups that are rounded up contain each other. So the corners on one axis are the corners of a simplex: a point, a segment, a triangle and so on. Any two of them differ by one whole step. The *cell* of a is the product of these simplices over all axes.

**Theorem 1.** For solids made of unit cubes:

1. An arrangement is legal exactly when all corners of its cell are legal. Then the whole closed cell is legal.
2. The space of legal arrangements is therefore the union of all cells whose corners are all legal. Corners are legal whole arrangements. Edges are whole steps between them. The cells of dimension two are triangles and squares:
   - *triangle*: g, then a group S moves, then a second group S′ without common parts moves the same way along the same axis. The third edge moves S and S′ together.
   - *square*: a group S moves along one axis and a group T along another axis, in either order. S and T may have parts in common.

*Proof.* Rounding keeps order and commutes with whole shifts. So a bond that holds in a holds in every corner. If a bond a(q) − a(p) ≥ k fails in a, it fails in some corner: round down if q has at least the rest of p, and otherwise round up from the rest of p on. So a bond holds in a exactly when it holds in all corners, and then it holds in the whole cell, because the cell is the convex hull of its corners. On each axis the difference between two parts takes at most two values on the corners, m and m + 1.

Now let a be illegal. Then two cells c, d of different parts overlap. On every axis their distance is strictly between −1 and 1, so in some corner of that axis it is 0. Corners can be chosen on each axis by itself. So one corner of the cell of a puts c and d in the same place, and it is illegal.

The simplices on one axis are the alcoves of the hyperplanes a(q) − a(p) = k, which fill space without overlap ([Lam and Postnikov, Alcoved polytopes I](https://arxiv.org/abs/math/0501246), section 2.3). Hence the closed legal cells form a complex. ∎

Lean: `corner_flock`, `holds_iff_corners`, `legal_iff_corners`, `triangle_shared`, `square_shared`, `cell_filled`.

**What is special about solids.** For other rules made of bonds, a cell with legal corners can be illegal. The rule "place at most 0 or at least 1" allows both ends of a step but not the slide. Between solids the two sides of one pair of cells are two cells apart, and a step cannot jump that far. For general rules all of this stays true if every cell is required to keep one bond for every demand.

**Boundary cases.** Parts that touch, parts without room and parts that can leave to infinity need no extra care. If nothing is fixed, add a fixed part without cells. A solid that is not made of unit cubes must first be cut into smaller cubes, and the steps then become smaller too.

## 2. The rules for loops

**Theorem 2.** Every continuous motion between whole arrangements can be deformed, with its ends held still, into a route of whole steps. Two routes can be deformed into each other exactly when they can be exchanged by these changes and their opposites:

- a step followed by its opposite is left out;
- two steps along one axis are replaced by one step, or one by two, as in a legal triangle;
- two steps along different axes change their order, as in a legal square.

For solids, "legal" only asks that the three or four whole arrangements are legal.

This answers which relations between simultaneous group steps belong to continuous deformation. Nothing else is needed: no relation between three axes and no relation between three groups.

*Proof.* By Theorem 1 the space is a complex of convex cells. For such a complex the statement is the classical description of paths by edges and two-dimensional cells. ∎

Lean proves the direction that could hide a lost loop, without using the theory of complexes. Every continuous motion has a *trace*, a route of whole steps (`trace_exists`), unique up to the changes above (`Trace.unique`). The trace stays the same when the motion is deformed with its ends held still (`trace_film`). So if two routes can be deformed into each other, then triangles and squares exchange them (`loops_kept`). The other direction is short. During each piece of a motion that Lean uses, one whole arrangement v is a corner of every cell. Straight lines to v stay in these cells, so they deform the piece into the way from its start to v and on to its end. Triangles and squares are filled by legal cells, so an exchange is a deformation.

**Fewer steps.** Call a group step *unsplittable* if no smaller nonempty part of the group can go first. Every group step is a row of unsplittable ones, by triangles. So unsplittable steps are enough. The rules are then: two ways to split the same group step are equal, and a square is equal when its sides are split. This removes each splittable step together with one triangle that defines it.

## 3. When single parts are enough

Let C be the complex whose edges are legal steps of single parts and whose cells are the cubes with legal corners: several different pairs of a part and an axis, each pair moving by one cell independently. In a two-dimensional cell of C two different parts move along the same axis or along different axes, or one part moves along two axes.

In general C is too small. A peg in a snug ring moves only together with the ring. In a 5 by 5 tray, whole steps give 2 pieces with one loop, and single steps give 10 pieces.

**Theorem 3.** C and the space of all arrangements have the same homotopy type, and the inclusion is an equivalence, if the moving parts have no *locked ring*. In particular this holds

- if every moving part is a rectangular block, of any size, in any number of dimensions, among fixed cells of any shape;
- if only one part moves.

Under this condition routes of single steps are equal up to deformation exactly when squares and steps back and forth exchange them.

*Locked ring.* Choose one bond for every pair of cells of different parts. All arrangements that satisfy the chosen bonds form a convex *piece*. The pieces cover the space. It is enough to use a selection of pieces such that each piece left out lies in one that is kept. A locked ring is a ring of moving parts p₁, p₂, …, p₁, at least two of them, with bonds on one axis whose gaps add up to 0, in a nonempty piece or in a nonempty intersection of pieces. Such parts hold each other from both sides and can only move together as long as these bonds are kept.

*Proof.* Bonds add up on intersections, so an intersection Q of pieces is again given by bonds. It is a product over the axes. Three facts are needed.

1. *Every cube of C lies in a piece.* On one axis the distance of two cells takes at most three successive values on the corners of the cube. If on every axis one of these values were 0, some corner would be illegal, since the axes are independent. So there is an axis where 0 is missed. Then all values lie on one side and the same bond holds on the whole cube.
2. *The cubes of C inside a nonempty Q form a contractible complex.* It is a product over the axes, so take one axis. Assume first that Q is bounded. The whole arrangements in Q are closed under taking the lower and the higher place of each part, so they form a finite distributive lattice. Let g < g′ be two of them and let S be the set of parts that are higher in g′. A part in S can go up alone unless it runs into a tight bond, and then the part ahead is in S too. Following tight bonds must end, because a ring of tight bonds has sum 0. So some single part of S can go up by one. Hence going up in this lattice always works by steps of single parts. By Birkhoff's theorem the lattice consists of the down-sets of a finite ordered set P, and the cubes of C in Q are the cubes [I, I ∪ S] in which all elements of S can be added to I. Take a maximal element z of P. The cubes in which z is absent form the complex for P without z. All other cubes lie in a prism in the direction z that is attached along its face without z. Push this prism into that face. By induction everything shrinks to a point. If Q is not bounded, exhaust it by bounded windows. This adds only bonds with the box. An increasing union of contractible complexes is contractible.
3. *Gluing.* The pieces P cover the space and the sets C ∩ P cover C. Intersections belonging to the same selection are both empty or both contractible, since a nonempty Q contains whole arrangements. All these sets are subcomplexes of one triangulation. By the functorial nerve theorem ([Bauer, Kerber, Roll and Rolle](https://arxiv.org/abs/2203.03571), Theorem 4.8) the inclusion of C is an equivalence.

*Blocks.* Two separate blocks are separated as wholes along one axis. So use one bond for each pair of blocks, with the width of the block behind as its gap. All gaps between moving parts are at least 1, so no ring has sum 0. Fact 1 stays true because the forbidden whole distances of two blocks on an axis are a row of successive numbers and single steps cannot jump over it. ∎

For equal squares in a rectangle this is Theorem 3.5 of [Alpert, Bauer, Kahle, MacPherson and Spendlove](https://arxiv.org/abs/2010.14480), who give a deformation. No earlier result was found for blocks of different sizes, for more axes or for fixed cells of any shape. The sliding space of [plates and rods](plate_paths.md) is cubical for a more special reason, although its parts are no blocks.

**The condition is not necessary.** A unit square fits snugly into a U of five cells. While it is inside, the pair is locked along one axis. In a 4 by 4 tray single steps still give the same count, because the square can leave through the open side. The function `locked` of the program tests the condition for small puzzles. An exact test is not known, see [What is open](#what-is-open).

## 4. Play between the parts

Let every bond fall short by a gap of r cells: a(q) − a(p) ≥ k − r. For solids this means that every cell is trimmed by r/2 on each side.

**Theorem 4.** If (n + 1) r < 1, then the exact space lies in the space with gap, and the inclusion is a homotopy equivalence. This holds for every shape and for every rule made of bonds with whole k. The bound is the one of `play_iff_whole`.

*Proof.* Choose the same bonds with and without gap. This gives convex pieces for both spaces. A list of bonds on one axis can be satisfied exactly when no ring of bonds has a positive sum. With the gap, the condition for a ring of m bonds is: sum of the k at most m r. A ring without repetition visits each of the n moving parts and the box at most once, so m ≤ n + 1 and m r < 1. The sum is a whole number, so it is at most m r exactly when it is at most 0. So the same pieces meet with and without gap. Nonempty intersections are convex. The nerve theorem, used for both covers inside one locally finite triangulation, gives the claim. ∎

Lean: `play_piece` says that any set of bonds can be satisfied with the gap exactly when it can be satisfied by a whole arrangement without it. It uses the rounding of `GridMotion.lean` in place of rings.

- **Different trims.** Trim part i by tᵢ on each face and the box by t₀. The same proof needs 2 (t₀ + t₁ + … + tₙ) < 1. If no ring of bonds ever passes through more than m moving parts, the m largest trims are enough in the sum. The bound 3δ + ω < 1/2 in [the box of plates and rods](plate_paths.md#a-sharp-bound-for-trimming-boxes) has this form with m = 3.
- **The bound cannot be raised.** Put n unit cubes in a corridor of length n − 1. Without gap there is no arrangement. With r = 1/(n + 1) they fit. The tray with three squares above loses its second piece at r = 1/4.
- **Touching.** For 0 < r the same count works if parts may not touch, because then the condition for a ring is "less than m r". So for small positive gaps it does not matter whether touching is allowed.

## 5. Printed parts

A printed part is usually not trimmed cell by cell. Only its outer faces move inwards.

**Even trims are exact.** Let every outer face of part i move inwards by tᵢ: a point stays if the cube of half width tᵢ around it lies in the full part. Let tᵢ + tⱼ < 1/2 for all pairs, and let the printed part contain each of its cells trimmed by tᵢ and lie inside this evenly trimmed part. Then its legal arrangements are exactly those for cells trimmed one by one. The seams between cells of one part make no difference, and Theorem 4 applies.

*Proof.* The small cube around a point of the trimmed part meets at most two successive cells on each axis, and all of their products lie in the part. So the trimmed part is a union of trimmed boxes with sides 1 or 2. Two such boxes overlap when on every axis the difference of their places lies in an open interval. This interval is the union of the intervals for their single cells, which overlap each other because tᵢ + tⱼ < 1/2. Single cells can be chosen on each axis by itself. So two boxes overlap only if two trimmed cells do. ∎

**Free detail inside the gap is not exact.** `printed_iff_whole` allows any shape between the full cells and the trimmed cells. The reachable whole arrangements are still right, but loops can be added. [Small tabs](plate_paths.md#small-tabs-can-add-loops) already show this for a plate in a closed box. An open example with two solids: cut a ring shaped groove with a lip into a floor, and leave a small pin with a wide head under a block, both within the trimmed layers. One opening in the lip lets the head in. The head can travel once around the groove, and the lip keeps it down. The count for 9 fine cubes along a cell and a trim of 2 is:

| Floor and block | Pieces | Loops |
| --- | --- | --- |
| full cells | 1 | 0 |
| printed with groove and pin | 1 | 1 |
| trimmed cells | 1 | 0 |
| printed, groove without opening | 2 | 1 |

What survives for every shape in between: the exact space lies in the printed one, and that lies in the trimmed one. The outer inclusion is an equivalence. So no loop of the exact puzzle is lost or merged with another. New loops and new pieces can appear.

## The statement for a puzzle

For a puzzle made of sliding blocks with fixed walls:

> Draw a point for every legal arrangement and a line for every slide of one block by one cell. Fill every square in which two independent slides can be done in either order. Two solutions can be deformed into each other, in the exact puzzle or with a small gap, exactly when one becomes the other by swaps of two independent slides and by leaving out moves that are taken back at once.

For hooked parts, draw lines also for groups and fill the triangles too.

## Checks

Run `python -B lab/whole_step_loops.py` and `python -B lab/test_whole_step_loops.py`. The program counts pieces and independent loops (first homology with coefficients modulo a prime) in three ways: from whole steps with triangles and squares, from single steps with squares, and from convex pieces of the real space. The third way knows nothing about whole arrangements. It tests rings of bonds and counts how the pieces meet.

| Puzzle | Whole arrangements | Pieces, loops |
| --- | --- | --- |
| two squares, 2 by 2 tray | 12 | 1, 1 |
| three squares, 2 by 2 tray | 24 | 2, 2 |
| three squares, 2 by 3 tray | 120 | 1, 7 |
| three squares, 3 by 3 tray | 504 | 1, 3 |
| domino and two squares, 2 by 3 tray | 48 | 2, 2 |
| peg in a ring, 5 by 5 tray | 153 | 2, 1 |
| three bars of two cubes, 2 by 2 by 3 box | 192 | 2, 2 |

All ways agree here, except that single steps give 10 pieces for the peg in the ring. The value for the 3 by 3 tray agrees with Theorem 1.5 of [González, Kahle and Wawrykow](https://arxiv.org/abs/2602.21300). Further checks:

- 120 random puzzles with one to three solids in two or three dimensions: whole steps against convex pieces, exact and with a random gap below the bound. More than 100 of them were small enough for the second count, and all agreed.
- 120 random puzzles with blocks: whole steps against single steps, modulo 2 and 3.
- 18 000 random real arrangements: legal exactly when all corners are.
- 124 small trays with two hooked or plain shapes: 90 have no locked ring and single steps always agree. Of the 34 with a locked ring, single steps disagree in 11.
- 60 random pairs of solids for the statement about even trims.

There is no physical trial. Parts do not turn.

## What is open

- An exact condition for single steps. No locked ring is enough but not necessary.
- Small rotations. For plates and rods see [Which turns preserve the plate and rod puzzle?](plate_turns.md).
- The size of this description. The number of whole arrangements can grow exponentially with the number of parts.

## Nearest earlier results

- [Alpert, Bauer, Kahle, MacPherson and Spendlove](https://arxiv.org/abs/2010.14480), Theorem 3.5: equal squares in a rectangle deform onto the cubes of single slides. [Wawrykow](https://arxiv.org/abs/2504.10406), Theorem 1.4, treats squares on some surfaces.
- [Lam and Postnikov](https://arxiv.org/abs/math/0501246): polytopes bounded by the planes a(q) − a(p) = k and their division into simplices. They do not treat solids or motion.
- [Loops and solution classes in the sliding box](plate_paths.md): a special mechanism in which even the reading of the plates alone keeps the shape.

A web search found no earlier statement of Theorem 1 for solids of any shape, or of Theorem 4 with a number for the gap.
