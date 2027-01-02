# What can be separated at all

Status: Theorems A, B and C up to their last sentence are accepted by Lean ([LockedClumps.lean](../../proofs/LockedClumps.lean)). Everything else is a written draft without a second reading. Lean work on Theorems D and E is unfinished.

## The setting

An assembly is a finite set P of parts in a home arrangement. Motion is reversible. What a group of parts can do with more parts present, it can do with fewer. A clump is a group that can be carried off as a whole.

For a set S of parts, a *cut* of S is a subset A such that, with only S present, one can go from home to an arrangement in which A and the rest of S are apart. Both A = nothing and A = S count as cuts. S is *locked* if it has no other cut.

"Apart" needs three properties.
1. It is symmetric and is kept when parts are taken away from either side.
2. Push. If A is apart from the rest and A alone could go from its present arrangement to another one, then it can do so next to the rest, after being carried further off as a whole, and it ends apart.
3. Regroup. If A is apart from C, and inside A the group A1 is apart from A2, then A1 can be carried off as a whole so that it is apart from A2 and C together.

For bodies in space read "apart" as "some plane lies between them". Property 2: carry A away from the plane first. Property 3: let u be normal to the plane between A and C and v normal to the plane between A1 and A2. Carry A1 along a direction that is parallel to both planes. Neither gap closes, and after long enough A1 is beyond a plane across that direction. This is where three dimensions are used. It works for sliding, turning, strings and rings alike.

## Law

Theorem A. The cuts of S contain nothing and S and are closed under complement, union and intersection.

Proof. Complement: symmetry. Intersection: let A and B be cuts. Play the first solution, so A is apart from the rest. By reversing its own share of that play, A alone could go home, and from home A alone can follow its share of the second solution. By Push it does so next to the rest. Now A∩B and A\B are apart, because B and S\B are. By Regroup A∩B gets apart from everything else.

Theorem B. Call p and q inseparable in S if no cut of S has one of them and not the other. The classes, the clumps of S, are cuts. They are exactly the largest locked subsets of S. Any way of working, cut by cut, each time on any clump and in any order, ends with exactly these classes.

Key lemma: if K is a cut of S and B is a subset of K, then B is a cut of K exactly when it is a cut of S. One direction is restriction, the other is Push and Regroup as above.

Theorem C. Single parts are locked. If two locked sets share a part, their union is locked. A is a cut of S exactly when no locked subset of S meets both A and S\A. So the family of locked sets says everything about separability. Conversely every family with the two properties has the clump law on paper, so the laws force nothing else at the level of sets.

## Solids from a digraph

Theorem D. Draw arrows between parts such that every two parts are joined by at least one arrow. There are connected solids of unit cubes, one for each part, such that a set S is locked exactly when from every part of S every other part of S can be reached along arrows inside S. If S is not locked, some group of it slides off in one straight move. If S is locked no part of it can move at all against another.

More generally each part is an L or cross of one row and one column in the plane, and arrows are needed only where a row crosses a column.

Construction (one axis x for taking apart, y and z in the plane, unit 8). Part p has a column at y = 8u(p), x = 2, for z from 8c(p)-3 to 8d(p)+3, and a row at z = 8w(p), for y from 8a(p)-3 to 8b(p)+3, with a<=u<=b, c<=w<=d, u and w one-to-one. The row fills x = 0..4, except within distance 1 of a column q that it crosses. There it keeps x = 0 if it may run below (low), x = 4 if it may run above (high). At least one of the two holds. If low, the column has a pin at x = 1 in the crossing and the row has a ring of eight cubes round it. If high, the same at x = 3.

An arrow p -> q means: p lies below q somewhere, so p cannot move up (+x) past q. So row p low under column q gives p -> q, and high gives q -> p.

Locked: suppose a group A of S moves by one against the rest. In direction +x there is an arrow from A out of A. In direction -x there is an arrow from the rest into A. In directions y and z the pin meets the ring of any crossing between A and the rest.
Not locked: some A has no arrow out of it. Then no cube of A lies below a cube of the rest in the same line along x, so A slides up and away.

Theorem E (Brunnian assemblies). For every n>=3 there are n connected solids of cubes such that all n are locked, without any play, and every smaller set falls apart into single parts. Take the cycle 1->2->...->n->1. Rows: row i<n reaches column i+1, row n reaches column 1. It is the way the flaps of a carton are tucked, each under the next.

Theorem F. Every building set on three parts occurs.

## A limit for tight assemblies

Theorem G. There is a building set on 21 parts that no assembly realizes in which the two parts of every locked pair touch and can not move against each other. Take six corner parts and one link part for each of the 15 pairs. A set is locked exactly when it is connected in this graph. 
Proof. Choose in each part a tree that joins its contact points. This draws the complete graph on six points in space. By Conway and Gordon, and Sachs, it has two disjoint triangles that are linked. Each is a ring of six parts, rigid because every pair in it is rigid. No corner of one is joined to a link of the other, so the two rings are a set that should come apart. But two rigid linked loops inside disjoint solids do not come apart.

So the converse of Theorem C needs play between parts: one locked clump has to pass through a joint of another.
