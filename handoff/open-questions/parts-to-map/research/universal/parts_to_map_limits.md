# Parts to map: size, turning and fewest moves

This note continues [the puzzle that a set of parts makes](parts_to_map.md) and uses its words. F is the set of legal positions of n loose parts next to a fixed part 0, T(x) the set of small motions at x, and F_e the legal set when every face is pulled in by e. Every proof is written and has had no second reading.

## 1. Size

**Upper bound.** With at most k pieces per part and at most f faces per obstacle there are at most (e f k²(n+1)/3)^(3n) classes, where e = 2.718…. For boxes f = 6. *Proof.* There are H = f k² n(n+1)/2 planes. Replace each by two close parallel ones. Different faces of the old arrangement then contain points of different cells of the new one. H' planes cut R^N into at most (eH'/N)^N cells if H' ≥ N. Put H' = 2H and N = 3n. ∎

**Lower bounds.** n unit blocks in a closed lane of length n have n! stops. In k: let the tray contain k/3 parallel plates across each axis, and let the part consist of three rows of k/3 tiny cubes, finely spaced along each axis. The obstacles are k²/9 separate plates across each axis, so they leave about (k²/9)³ closed chambers. Give n such parts chambers of their own. The exponent 6n of k is reached, for a tray with nk pieces. Pieces of a part need not touch in this count.

**Hardness.** Sliding squares and larger blocks are PSPACE-complete, also in continuous motion ([2412.21017](https://arxiv.org/abs/2412.21017), [Hearn and Demaine](https://arxiv.org/abs/cs/0205005)). So no map program is fast on all puzzles with many parts unless P = PSPACE. A narrow contact pattern does not help: `three_position_hardness` has bounded bandwidth.

**Product rule.** Split the loose parts into groups. Solve each group alone with part 0, and let K_p be the component of its start. Suppose no position of a part in K_p overlaps a position of a part in K_q, for p ≠ q. *Then the component of the whole start is the product of the K_p, its classes are the products of classes, and freedoms add.* *Proof.* The product is connected, legal and contains the start. A motion of all parts is a motion of each group, so it stays in the product. Near a position of the product, F is the product of the legal sets of the groups. So T is the product of the groups' T. ∎ A program should keep the factors apart: ten groups with ten classes need 100 entries, not 10^10. Fewest slides do not simply add, because one slide may carry parts of two groups.

**Leaving rule.** Suppose a group can move to infinity by one shift while the rest stays. Then the rest can reach exactly what it could reach if the group did not exist. *Proof.* Removing parts only helps. Conversely, a motion of the rest is bounded. Shift the group far enough first. ∎ So a part that is out can be dropped.

These rules and tight fits, which keep freedoms small, are why real puzzles have small maps.

## 2. Parts that turn

Let F_e now be the legal set with turns, e between two limits, inside a closed bounded region. Pulling in is done in the frame of each part. F_e is closed, also jointly with e, it grows with e, and it is semialgebraic. For the clearance of a position take the least e at which it is legal.

At resolution h the program has an inner map I_h and an outer map U_h, finite unions of compact connected cells with exact contact graphs. The error bounds of the program must supply a number δ(h), tending to 0 with h, with

F_{e-δ(h)} ⊂ I_h ⊂ F_e ⊂ U_h ⊂ F_{e+δ(h)}.

**Theorem 4.** Let start and goal be fixed positions.

1. If the inner map joins them, they are joined. If the outer map does not, they are not.
2. There is one value e* such that they are joined exactly for e ≥ e*. For every other e the program stops with the right answer. So e* can be computed to any precision.
3. At e = e* the true answer is yes, but the program may never stop.
4. At every stage each legal position that parts larger by δ(h) could also take lies in the inner map.
5. For all but finitely many e, the components of U_h that contain an inner cell match the components of F_e one to one, for all small h.

*Proof.* (1) is clear from the inclusions, and (4) is the first inclusion. (2) Joined at e implies joined above e. Let e* be the lower limit. If e > e*, take h with e - δ(h) > e*. Then start and goal are joined in F_{e-δ(h)}, so in I_h. If e < e*, take h with e + δ(h) < e*, and U_h does not join them. (3) For e > e* let K_e be the component of F_e that contains both. These sets are compact and connected and shrink as e falls to e*. So their intersection is connected, contains both positions, and lies in F_{e*} because the family is closed. Components of semialgebraic sets are path-connected.

(5) By Hardt's theorem (`finitely_many_maps`) the family is a product over each of finitely many open intervals of e. If a < b lie in one interval and x is in F_a, then the pairs (t, x) with a ≤ t ≤ b stay in one component of the family. So the inclusion of F_a in F_b matches components. Take e inside an interval and h so small that e ± δ(h) lie in it. Each component of F_e then contains a position of I_h. Two components of F_e lie in different components of F_{e+δ(h)}, so in different ones of U_h. Each component of U_h with an inner cell meets F_e. ∎

**What can be missed.** Only things without clearance: a passage that closes for every slightly larger set of parts, which happens at e* alone, and a *pocket*, a component of F_e that no slightly larger parts could enter. Pockets occur for finitely many e only. *Proof.* On a pocket the clearance function equals e, and it is larger around it. So e is the value of a local minimum. If a semialgebraic function had infinitely many such values, it would have a continuous curve of local minima with values filling an interval. Near one point of the curve there would be points with smaller values. ∎ Missed things are not silent. They show up as outer cells without an inner cell. In a finite run a passage or pocket narrower than δ(h) is left open in the same way.

**The limit on tilt.** Let a chart allow tilts up to a limit. If the component of the start in the outer map never touches this limit, no real motion leaves the chart. Otherwise follow the motion to its first touch. Up to there it lies in the outer map and is joined to the start.

**Escape.** To ask whether parts can get out, use as goal that they reach a large enough ball. Outside it they can go on straight (see [motion](../background/motion.md)).

A solvable design whose start leaves no play at all sits at e* itself. With turns, always ask at a positive gap. The capsule with w = 10 and h = 8 in [motion](../background/motion.md) is an example of (3): it turns with zero margin, and an inner map with an error allowance never finds it.

## 3. Fewest moves

A **move** shifts one group of parts by one vector along a straight line while the others rest.

**Theorem 5 (boxes).** Count moves along axes only.

1. Two positions in one room are joined by at most n moves per axis, so at most 3n.
2. A chain of m rooms gives a solution with at most 3nm moves. So every solvable box puzzle has a finite fewest number.
3. The fewest number can be computed exactly.

*Proof.* (1) The inequalities of a room concern one axis each, so treat one axis and write x_0 = y_0 = 0. For a ≥ 0 let z(a) have the entries max(x_i, y_i - a). If x and y satisfy z_j - z_i ≤ c, so does z(a): if z_j = x_j, use z_i ≥ x_i, and if z_j = y_j - a, use z_i ≥ y_i - a. Let a fall from the largest y_i - x_i to 0. The entries above x_i rise at one common speed, so this is one group move for each different positive value of y_i - x_i. It ends at max(x, y). In the same way, backwards, one comes down to y. Together there are at most n different nonzero values. (2) is clear.

(3) Let R_0 be the start, and R_{k+1} the positions reached from R_k by one more move. For a fixed group and direction d, "x + sd is legal for all s from 0 to t" is a condition made of linear inequalities in x, t with one quantifier over s. Removing it, and then x and t, leaves a finite union of polyhedra. The first k at which R_k meets the goal is the answer. By (2) it comes, if the rooms say that the puzzle is solvable. ∎

[Kanj and Parsa](https://arxiv.org/abs/2402.17846) have a bound like (1) for single moves of rectangles. Part (3) works for all polyhedral parts and any finite list of directions, but there it may not stop, as the next examples show. The sets R_k leave the class of difference inequalities, so general linear programs are needed.

**No finite number.**

- *Wedge drive.* Part A slides along x, part B along y, and a slanted slot forces y = 1.5x. The parts move only together, at different speeds. No group move exists, yet the position space is a whole segment.
- *Wedge with growing play.* Let 1.2x ≤ y ≤ 1.5x. From the point 0 neither part can move alone. Towards it each pair of moves shrinks x by a factor of at least 0.8. So infinitely many moves are needed, although the space is an area.

With a gap the first example is solved by finitely many moves, and their number grows like length divided by gap. For a design this is a warning: a long count can be an effect of the print.

**A sufficient condition.** Call a class good when its flat is spanned by group moves that stay in it, and a link from S up to S' good when a group move leads from S into S'. *If good classes and links join start and goal, finitely many moves suffice.* Inside a good class small moves reach all nearby positions, and a path in it is compact. A move that leads from one position of S into S' exists at all positions of S, because T is constant.

**Arbitrary directions are not polyhedral.** Let a point start at (-1, 0, 1) and pass thin slits in three walls: y from -1 to 2, z = 0 in the wall x = 0, z = y in x = 1, and z = 2y in x = 2, both with y from 0 to 1. Two straight moves reach, near (3, 1/2, 3/2), exactly the positions with z ≤ xy. *Proof.* A position beyond the walls lies on one line through the last two slits. Let it meet them at y = b and y = c. Then z - xy = (x - 1)(2 - x)(c - b), which is negative beyond the walls exactly for c > b. Before the last two slits, two kinds of positions are reached by one move: the start room, and the fan z = -x behind the first slit. The line meets the first slit when b = c, and the fan for 0 ≤ x ≤ 1 exactly when c ≥ b. ∎ So such counts need curved sets and real algebra. A double pyramid between knife edges behaves like this point.

## Not covered

No useful bound is given for the number of classes in the component of the start, which is what a program pays for. Section 2 gives no rate for h. A short search found no earlier result of the kind of the curved surface at the end.
