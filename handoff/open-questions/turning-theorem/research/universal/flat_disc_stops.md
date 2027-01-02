# Where a turning disc can usefully stop

Flat twisty puzzles are made of overlapping discs in a tray. A disc can turn by any angle, so it can also stop partway. Most stops only block the neighbors. At a few angles another disc becomes free. This note reads those angles from the centers, says when they can be ignored, and gives the smallest puzzles in which they matter.

**In short.**

1. A turn of one disc frees an overlapping disc exactly when it carries a circle that is cut all along onto the circle of that disc. So both centers are equally far from the turning center, both radii are equal, and the stop is the angle between them. Every play is a walk between such stops.
2. Stops never leave anything blocked exactly when around every disc the neighbors of equal distance and equal radius form regular polygons with the same number of corners. Such layouts need not be parts of lattices. Every number of corners occurs.
3. Two discs never have a stop at an irregular angle, whatever their radii and the orders of their turns. The same holds for many discs on the points of a regular pattern when only discs at the unit distance overlap.
4. Three discs: stopping partway changes what can be reached only for three equal discs in an equilateral triangle whose radius is at most the distance divided by the square root of 3.
5. When no point lies inside three discs, stopping partway matters exactly when the layout contains that triangle or four discs in a row of equal steps, straight or bent.
6. The smallest layout with an irregular angle has four discs and seven pieces. Four equal discs at the corners of a rhombus made of four 3-4-5 triangles have eight pieces and 540 positions.

The note is the flat counterpart of [turning_stops.md](turning_stops.md), which treats caps on a ball whose axes meet in one point.

## Unfinished, and what is certain

| Part | Status |
| --- | --- |
| The exact list of stops from the start, the test in every later position, finitely many stops in every position (Theorem 1) | lean, [FlatDiscStops.lean](../../proofs/FlatDiscStops.lean) |
| Every play is a walk between stops (Theorem 2) | lean for all such puzzles, [StopLists.lean](../../proofs/StopLists.lean) |
| Clean layouts never change their cuts, and a layout inside a clean one has no other stops (the step from 1 to 3 in Theorem 3, and Theorem 4) | lean for finite layouts, written for infinite ones |
| Clean layouts by regular polygons, and what they look like (Theorems 3, 5, 6, Corollary 7) | written. All sets of equal discs in two small patches agree, 19,371 sets |
| No irregular angles for two discs and for unit steps (Theorem 8) | written, with a theorem of Kronecker |
| Three discs (Theorem 9) | written. 2,251 layouts on a grid agree |
| The test for layouts without triple overlaps (Theorem 10, Corollary 11) | written. 400 random layouts agree |
| The bent row: all stops from the start, the cycle of four turns, the irregular angle | lean |
| The numbers of positions in the table of section 6 | computed, complete searches in exact arithmetic |

Programs: [flat_disc_stops.py](../../lab/flat_disc_stops.py) with [tests](../../lab/test_flat_disc_stops.py). `--check` runs all searches named here in about two and a half minutes.

Open, one line each:

- **Triple overlaps.** Find a short test for whether stops matter when some point lies inside three discs. Next step: search all layouts of four equal discs on a small grid with the direct test `later_stops`.
- **Extra cuts.** Decide for the rhombus of four whether finitely many extra cuts free every disc at every stop.
- **Lean for the bent row.** Show in Lean that the 24 positions are all. Next step: describe the cuts inside discs 1 and 2 after each of the four turns and use `later_stop`.
- **A second reading** of the written proofs, above all of Theorems 5, 6 and 10.

## The puzzle

A **layout** is a list of discs in the plane. Disc i has center c_i, radius r_i and circle C_i. The list can be infinite if every bounded region meets only finitely many discs. No disc lies inside another. Two discs **overlap** if they share interior points. Then their circles cross at two points. The **neighbors** of a disc are the discs that overlap it.

At the start the cuts are all circles. Some puzzles have more cuts at the start. Then we say so, and they are finitely many arcs of circles.

- A disc is **free** when every point of its circle is on a cut, so that no piece crosses it. A free disc can turn by any angle about its center. Everything strictly inside it is carried along, cuts included.
- Disc i **clears** disc j when every point of C_j strictly inside disc i is on a cut. A point of C_j that is not strictly inside another disc never moves and stays cut. So **a disc is free exactly when every neighbor clears it.**
- A **useful stop** of a free disc i is an angle at which i clears at least one neighbor.
- A **regular turn** is a turn that, from the start, clears every neighbor. We will see that it leaves the picture of cuts unchanged. The regular turns of disc i are the multiples of 1/n_i of a full turn, and n_i is the **regular order** of i.

## 1. The criterion

**Theorem 1.** Let disc i be free and let j be a neighbor.

(a) *From the start with no extra cuts.* After a turn by the angle θ disc i clears j exactly when there is a disc k with r_k = r_j and |c_k − c_i| = |c_j − c_i| such that θ is the angle from c_k to c_j seen from c_i. The choice k = j gives full turns.

(b) *In any reachable position, with or without extra starting cuts.* After a turn by θ disc i clears j exactly when there is a point p with |p − c_i| = |c_j − c_i|, with θ the angle from p to c_j seen from c_i, such that at present the whole part of the circle with center p and radius r_j inside disc i is cut. One circle p serves the whole arc. Its cuts may come from several arcs.

*Proof.* At every time the cuts are finitely many closed arcs of circles in any bounded region. This holds at the start. A turn splits the arcs at C_i and moves those inside, and C_i itself is cut, so the arcs can be taken closed.

Let A be the part of C_j strictly inside disc i, turned back by θ about c_i. Since the circles cross, A is an arc with infinitely many points. It lies on the circle with radius r_j around the point p that the turn carries to c_j. Disc i clears j after the turn exactly when A is covered by the present cuts.

Two different circles meet in at most two points. So the cuts that lie on other circles cover only finitely many points of A. All other points of A are covered by cuts on the circle around p itself. These are finitely many closed arcs, so they cover all of A. The converse is clear. This proves (b).

At the start every cut circle is cut all along. So the condition in (a) is that the circle around p is one of the circles C_k. ∎

Each neighbor j gives at most one stop for every cut circle inside disc i. So there are finitely many useful stops in every position, and a compass finds all of them: set it at c_i, open it to c_j, and read the angles between the centers on that circle that have the radius of j.

**Theorem 2 (every play is a walk between stops).** Every legal sequence of turns leads to the same position as a legal sequence in which every turn ends at a useful stop, followed by at most one further turn of each of some discs that do not overlap each other.

This is a case of `stop_list_complete` and `every_position` in [StopLists.lean](../../proofs/StopLists.lean). The reason is short. If a turn of disc i ends at an angle that is not useful, no neighbor of i is free. Until i turns again only discs turn that do not overlap i. Such turns commute with turns of i. So the next turn of i can be moved forward and joined to the first one.

So a flat puzzle that can stop anywhere is a graph. Its points are the positions with every disc at a useful stop. Each position has finitely many moves.

## 2. Layouts in which a stop never blocks anything

Here there are no extra starting cuts. Call a layout **clean** if every useful stop from the start clears every neighbor.

**Theorem 3.** The following are equivalent for a layout.

1. It is clean.
2. Every disc i that has neighbors has a number n_i such that every group of its neighbors with equal distance from c_i and equal radius forms a regular polygon with n_i corners around c_i. One corner means a single disc and two corners mean two opposite discs.
3. After every legal sequence of turns that end at useful stops, the picture of cuts is the same as at the start.

*Proof.* Assume 1. Take a group of neighbors of i and let A be the set of their directions. A difference of two directions in A is a useful stop by Theorem 1. By assumption it clears every member of the group, so it maps A to itself. So A is one direction plus all multiples of a fixed fraction of a turn. This is a regular polygon. The difference also maps every other group to itself. So all groups have the same number of corners.

Assume 2, and let the picture be the one of the start. By Theorem 1 a useful stop of i is a multiple of 1/n_i of a turn. It maps every group of neighbors of i to itself. So it permutes the arcs inside disc i and the picture stays the same. This gives 3 by induction. If 1 fails, some useful stop from the start leaves a neighbor blocked. Then the picture differs from the start, where every disc is free. So 3 fails. ∎

So in a clean layout nothing between the multiples of 1/n_i of a turn is ever of use, in any position, and no extra cut is needed.

**Theorem 4 (layouts inside clean ones).** Suppose every disc of a layout L is also a disc of a clean layout M. Then in every reachable position of L every useful stop of disc i is a multiple of 1/n_i of a turn, with n_i taken from M. If L is finite, finitely many extra cuts make every such stop clear every neighbor, always.

*Proof.* Cut the discs of L also along all circles of M. More cuts only make more sequences legal: if one set of cuts contains another, this stays so after the same turns. So every legal sequence of L is legal in M and every stop that is useful in L is useful in M. Only finitely many circles of M meet a bounded set. ∎

For example, equal discs with centers on a square lattice of side d have only quarter turns as useful stops as long as r ≤ (√5/2) d. On a triangular lattice they have only sixths of a turn as long as r ≤ (√7/2) d. Both bounds are sharp. The next circle around a lattice point holds 8 or 12 lattice points instead of 4 or 6. With a larger radius the three discs at (0, 0), (2d, d) and (d, 2d) have a stop at about 36.87 degrees.

### What clean layouts look like

One might expect that clean layouts are parts of lattices, by the argument that limits the symmetries of crystals. This is true only for crowded ones.

**Theorem 5 (equal radii).** Let a clean layout have at least two discs, all of radius r, connected by overlaps.

1. Every n_i is at most 6.
2. If some n_i is 6, the centers are exactly a triangular lattice of some side d with d/2 < r ≤ (√7/2) d.
3. If two neighbors in one group of three or more around a disc overlap, and no n_i is 6, the centers are exactly a square lattice of some side d with (√2/2) d < r ≤ (√5/2) d.
4. In every other case all n_i are at most 5, and around a disc with n_i ≥ 3 the neighbors of one group do not overlap each other. Their distance d from the center satisfies r ≤ d sin(180°/n_i).

*Proof.* Let disc a have n = n_a ≥ 3, and let b_0, ..., b_{n−1} be a group of neighbors at distance d < 2r. Neighboring corners are s = 2d sin(180°/n) apart.

*Observation.* Suppose s < 2r. Then b_0 overlaps b_1 and b_{−1}, at the same distance s. Seen from b_0 the angle between them is 180° − 360°/n. It is not zero, so it is a multiple of 360°/m, where m is the number for b_0. So m (n − 2)/(2n) is a whole number. In particular m ≥ 3. The same holds for every b_k.

*Part 1.* Suppose n ≥ 7. Then s < 0.868 d < 2r, and the observation applies. For m = 3, 4, 5, 6 the number m (n − 2)/(2n) lies in the ranges from 1.07 to 1.5, from 1.42 to 2, from 1.78 to 2.5 and from 2.14 to 3, upper ends excluded. So the only solution with m ≤ 6 is m = 5 and n = 10. If m ≥ 7, then b_0 is a disc with a number of at least 7 and a neighbor at distance s < 0.868 d. If m = 5 and n = 10, then s < 0.619 d. Let p_0, ..., p_4 be the group of b_0 at distance s. Neighboring corners are 2s sin 36° < 0.728 d < 2r apart. By the observation with n = 5 the number for p_0 is a multiple of 10. So p_0 is a disc with a number of at least 7 and a neighbor at distance less than 0.728 d. In both cases we can repeat the step with a shorter distance. The distances shrink at least by the factor 0.868 each time, so all discs found stay in a bounded region, and infinitely many different small distances occur there. But a bounded region holds only finitely many centers. This is a contradiction.

*Part 2.* If n = 6 then s = d < 2r, so m/3 is a whole number. Also b_0 sees a and b_1 at the same distance d with the angle 60°. So 6 divides m and m = 6. So all neighbors at distance d of a disc with number 6 have number 6 as well, and a full triangular lattice of side d belongs to the layout. If there is another center e, it has distance at most d/√3 from some lattice point x. So e and x overlap, and by the same argument a triangular lattice of side |e − x| ≤ d/√3 belongs to the layout. This can be repeated only finitely often, because a bounded region holds only finitely many centers. So the layout is a triangular lattice. Its points at the distances 1, √3, 2 and √7 times d number 6, 6, 6 and 12. So it is clean exactly when 2r ≤ √7 d, and it is connected exactly when 2r > d.

*Part 3.* Let n be 3, 4 or 5 with s < 2r. The number m (n − 2)/(2n) is m/6, m/4 or 3m/10. So n = 3 gives m = 6, which is excluded, and n = 5 gives m ≥ 10, which part 1 excludes. So n = 4 and m = 4, and s = √2 d < 2r. Each b_k also sees a at distance d. So all neighbors at distance d of a have number 4, and the same applies to each of them. A full square lattice of side d belongs to the layout. Another center e has distance at most d/√2 from some lattice point x, and the group of x through e again has neighbors that overlap each other. As before this can be repeated only finitely often. The lattice points at the distances 1, √2, 2 and √5 times d number 4, 4, 4 and 8. So the layout is clean exactly when 2r ≤ √5 d.

*Part 4* is what remains. ∎

**Theorem 6 (any radii).** In a clean layout let two discs in one group of n ≥ 3 neighbors around a disc a overlap. Then n is 3, 4 or 6 and the layout is infinite. It contains a full triangular lattice, a full square lattice or all corners of a full honeycomb, made of discs with the radius of the group. So in a finite clean layout the neighbors in a group of three or more never overlap each other.

*Proof.* Let ρ be the radius of the group and d its distance. Every group of neighbors has one radius. So the discs of radius ρ form a clean layout by themselves, with the same numbers wherever a disc has a neighbor of radius ρ. By Theorem 5 these numbers are at most 6. Two corners next to each other overlap, because they are the closest ones. As above m (n − 2)/(2n) is a whole number for the number m ≤ 6 of every b_k. The solutions are n = 3 with m = 6, n = 4 with m = 4, n = 6 with m = 3 or 6, and n = 10 with m = 5.

If m = 6, the discs of radius ρ that are connected to b_0 form a triangular lattice by Theorem 5.

If n = 4 and m = 4, the four discs b_k form a square of side s whose corners all have number 4. A disc of radius ρ next to this square, straight on from one of its sides, overlaps one corner of the square and also the disc beside it, both at distance s and at a right angle. So its number is 4 too. The same holds for larger rectangles and then for their corners. So a full square lattice belongs to the layout.

If n = 6 and m = 3, each b_k sees a at distance s, so it sees three discs with the radius of a at distance s. They are a and the centers of two hexagons next to the first one. Each of those centers sees two of the b_k at distance s with the angle 60°, so its number is a multiple of 6. So its group through b_k is a full hexagon or contains one, with overlapping neighbors, and by the cases above it is exactly a hexagon. So the pattern continues over the whole honeycomb.

If n = 10 and m = 5, then d = s/(2 sin 18°) and s < 0.619 d. Seen from b_0 the discs b_1 and b_{−1} lie 72 degrees to both sides of the direction to a. So the group of b_0 at distance s contains a disc p_0 in the direction of a, at distance d − s < 0.619 s from a. The same holds for each b_k. The ten discs p_k form a regular polygon with side less than 0.383 s < 2ρ. So p_0 overlaps both of its neighbors in this polygon. They are equally far and the angle is 144 degrees, so the number of p_0 is a multiple of 5, and it is 5. By Theorem 5 the neighbors in its groups do not overlap. But they are at most 2 · 0.383 s · sin 36° < 2ρ apart. This is a contradiction. ∎

**Every number of corners occurs in a finite clean layout.** Take n ≥ 3 and ρ = sin²(180°/n). Put a disc of radius 1 − ρ/2 at the origin, n discs of radius ρ on the unit circle at equal angles, and one more disc of radius 1 − ρ/2 at twice the center of the first small disc. This layout has n + 2 discs. The first disc has number n, the first small disc has number 2, all others have number 1, and the two turning discs overlap. The small discs miss each other because ρ ≤ sin(180°/n). The last disc misses the other small ones because the squared distance 1 + 8ρ is at least (1 + ρ/2)². For n = 5 all seven discs can have the same radius, for example 0.56. So the argument about crystals gives no bound for clean layouts that are not crowded. Such layouts are glued together from separate stars.

**Clean layouts in which every disc turns need not be parts of lattices either.** Take all centers (k, 0), (0, 1.1 k) and (5, s k) for whole k, where s is irrational and lies between 1 and 1.2 and is not 1.1. Give every disc the radius 0.6. Neighbors are only the discs next to each other in a row. Every disc has number 2. But the spacings 1.1 and s fit no common lattice.

**Corollary 7.** In a finite clean layout the discs at the corners of the outline of all centers have number 1. So they never make a useful turn. A finite disc puzzle that starts with no extra cuts and in which every disc has a useful turn always has a stop that leaves some disc blocked.

*Proof.* A regular polygon with at least two corners has its center between its corners. The center of an outermost disc does not lie between other centers. ∎

## 3. Puzzles whose stops are always regular angles

**Theorem 8.** Let N be even, and let Z be the set of all whole combinations of the N-th roots of unity in the plane. Suppose all centers of a layout lie in Z, all starting cuts lie on circles with centers in Z, and the centers of any two overlapping discs have distance exactly 1. Then in every reachable position every useful stop is a multiple of 1/N of a turn.

*Proof.* Let disc i turn and clear j. By Theorem 2 we can assume that all earlier turns ended at useful stops, apart from last turns of discs that do not overlap i. These do not touch the cuts inside disc i, so we can leave them out. We show by induction that all cuts then lie on circles with centers in Z. This holds at the start. By Theorem 1 there is a cut circle with center p such that |p − c_i| = |c_j − c_i| = 1. Both z = p − c_i and w = c_j − c_i lie in Z and have length 1. So z is an algebraic integer with z times its conjugate equal to 1. Every symmetry of the field of N-th roots of unity commutes with conjugation. So all conjugates of z have length 1 as well. By a theorem of Kronecker z is a root of unity. The roots of unity in this field are the N-th ones, because N is even. The same holds for w. So the stop is a multiple of 1/N of a turn. Such a turn about a point of Z maps Z to itself, so the induction goes on. ∎

**Two discs.** Let the two centers have distance 1, and let the starting cuts be the circles and any of their images under turns by 1/n about the first center and 1/m about the second. Take for N the least common multiple of 2, n and m. Then every useful stop is a multiple of 1/N of a turn. The radii do not matter. So a puzzle with two discs never has a stop at an irregular angle, even when it needs endless cuts. The [theorem on two discs](https://arxiv.org/abs/2302.12950) says when that happens.

**More discs.** The theorem also covers rings of equal discs on the corners of a regular polygon when only neighbors overlap, the honeycomb, and any discs on a square or triangular lattice when only the closest ones overlap.

The distance 1 is needed. For centers (2, 1) and (1, 2) seen from (0, 0) the quotient (2 + i)/(1 + 2i) = (4 − 3i)/5 has length 1 but is no root of unity.

## 4. Three discs

Say that stops between the regular turns **matter** if some legal sequence of turns leads back to the picture of cuts at the start with the pieces arranged in a way that regular turns alone cannot give.

**Theorem 9.** Take three discs without extra starting cuts, each of which overlaps another one.

1. Suppose no disc sees the two others at equal distance and with equal radius as neighbors. Then only full turns are useful stops. Nothing can be rearranged.
2. Suppose exactly one disc i sees its neighbors j and k at equal distance, with equal radius and at the angle α. If α is a half turn, the layout is clean and i has half turns. Otherwise the useful stops of i are 0, α and −α. At α it clears only k and at −α only j. These stops do not matter.
3. Otherwise the three discs have equal radius r and equal distances d. All useful stops in all positions are multiples of 60 degrees. They matter exactly when r ≤ d/√3.

*Proof.* Theorem 1 gives the stops. If two different discs have two neighbors at equal distance and with equal radius, all distances and all radii agree. So the three cases are complete.

*Case 2, α not a half turn.* Let i stand at α, so that disc j's circle has been carried to C_k. Write R for the radius of i, ρ for the radius of j and k, d = |c_i − c_j| and e = |c_j − c_k|. Strictly inside disc i the cuts now lie on C_k and on the circle C' of radius ρ around the point to which c_k was carried. This point is not c_j, because α is not a half turn. So i does not clear j, and j is blocked. Disc k is free. The circles that carry cuts inside disc k are C_i, C_j and C'. The last two have radius ρ and distance e from c_k. We do not have both ρ = R and e = d, because this would be case 3. So by Theorem 1 disc k clears i only after full turns. Until then i is blocked, and j stays blocked because i does not turn. So k has to come back before anything else can happen. The position −α is the mirror image. At 0 the discs j and k have only full turns as useful stops. So every sequence that ends with the starting picture ends with i at 0 and with all pieces in place.

*Case 3.* The multiples of 60 degrees follow from Theorem 8 with N = 6.

Let r > d/√3, and let i stand at 60 degrees as before. The circle C' now has its center at distance d from c_k, on the other side of c_i than c_j. Disc k clears i after a turn other than a full one only if all of C_j inside disc k or all of C' inside disc k is cut. Strictly inside disc i the circle C_j is not cut. The point with equal distance to all three centers lies inside all three discs, and the crossing point of C_i and C_k far from c_j lies outside disc j. So C_j passes through the common part of i and k, and part of C_j inside disc k is not cut. Outside disc i the circle C' is not cut. The crossing point of C' and C_k far from c_i lies outside disc i. So part of C' inside disc k is not cut. So k clears i only after full turns, and as in case 2 nothing is rearranged.

For r ≤ d/√3 no point lies strictly inside all three discs, and Theorem 10 applies. ∎

## 5. Layouts without triple overlaps

Call a layout **loose** if no point lies strictly inside three discs. Then every overlap of two discs is one piece, a **lens**. The rest of every disc is one piece, a **plate** with one notch for each neighbor. (If two neighbors touch each other inside a disc, its plate has two parts that meet in a point. They always move together and count as one piece.) There are as many pieces as discs and overlaps together.

**Theorem 10.** Take a loose layout without extra starting cuts.

1. Disc i clears its neighbor j exactly when the total turn of i since the start is the angle from c_k to c_j for a neighbor k of i with the same distance and radius as j.
2. Let i and k overlap. Suppose i has a stop α other than 0 that clears k, and k has a stop β other than 0 that clears i. Then the four turns "i by α, k by β, i by −α, k by −β" are legal from the start. They put every plate back and move exactly three lenses around a cycle.
3. Suppose no two overlapping discs are as in 2, and every regular order is 1. Then no legal sequence rearranges anything.

*Proof.* *Part 1.* Let K_i be the arcs of the neighbors inside disc i at the start, turned by the total turn of i. The common part of i and a neighbor at the start, turned in the same way, is a notch of i. By looseness no other arc of K_i runs strictly inside a notch. We show: at every time, strictly inside disc i and outside all neighbors that do not clear i, the cuts are exactly K_i. This holds at the start. Let a free disc x turn.

- All neighbors clear x. So before the turn the cuts inside x are K_x, and then they are K_x after it as well.
- Let i be a neighbor of x. Only the common part of i and x changes. If x clears i after the turn, then the part of C_i inside x is one of the arcs of K_x. So the common part is a notch of x, and no cut runs strictly inside it. Since x was free, i clears x. The part of C_x inside i lies in no other neighbor of i by looseness, so it is one of the arcs of K_i. So the common part is a notch of i too, and no arc of K_i runs inside it. So the cuts and K_i agree there. Whether another neighbor clears i does not change, because by looseness the part of C_i inside that neighbor does not enter x.

Now let j be a neighbor of i. The part of C_j inside i lies in no other neighbor of i. So i clears j exactly when this arc belongs to K_i. Since an arc fixes its circle, this means that the total turn of i carries some C_k onto C_j.

*Part 2.* Let j be the disc whose notch in plate i comes to lie over k, and l the disc whose notch in plate k comes to lie over i. All other discs stay at 0 and clear their neighbors. Before each of the four turns the turning disc is cleared by the other one. Let A, B and C be the lenses between i and j, between i and k and between k and l. The first turn carries A to the place between i and k, and B away from k. The second turn carries A away and brings C to this place. The third carries C to the place between i and j and brings B back to k. The fourth carries B to the place between k and l and brings A back to the place between i and k. If l = j the argument is the same.

*Part 3.* Say that i steers its neighbor k if i has a stop other than 0 that clears k. By assumption no two discs steer each other. Give each lens between i and k an owner: i if i steers k, k if k steers i, and either of them if neither steers the other. We show the following for every lens with owner i and home notch k. Turn its home place by the total turn of i. If the notch k of plate i then lies over a disc m, turn it further about c_m by the total turn of m. This gives the present place of the lens.

It holds at the start. Let a free disc x turn.

- If x = i, every neighbor clears i. If m is a disc under the notch k, before or after the turn, then i steers m or m = k. So m does not steer i, and m clears i only at the total turn 0. So the statement stays true.
- If x is the disc m under the notch k, it stays true as well.
- Let x be another disc. If the lens lies in its notch of plate i, then a different notch of i lies over x if x is a neighbor of i. So the lens does not move. Otherwise the lens has been carried along by m, in the notch i of plate m, and the total turn of m is not 0. Suppose this notch lies over x. Then m clears x by the notch of i, so x has the same distance and radius as i seen from m, and m steers i. Since i owns the lens, this is impossible. So x does not touch the lens.

At the end of a sequence that restores the picture every total turn is a regular turn, hence 0. So every plate and every lens is at home. ∎

**Corollary 11.** In a loose layout in which every regular order is 1, stops matter exactly when the layout contains one of these two patterns.

- Three equal discs in an equilateral triangle.
- Four discs j, i, k, l with |c_j − c_i| = |c_i − c_k| = |c_k − c_l|, where j and k have equal radius, i and l have equal radius, and each overlaps the next. The angles at i and k are arbitrary.

*Proof.* Disc i has a stop that clears k exactly when it has another neighbor j at the same distance and with the same radius as k. Disc k needs another neighbor l like i. If l = j, all three distances and radii agree. ∎

## 6. The smallest puzzles in which stopping partway matters

| Layout | Discs | Pieces | Stops | Positions | Ways to fill the start picture |
| --- | --- | --- | --- | --- | --- |
| Equilateral triangle | 3 | 6 | 60° | 192 | 12 |
| Bent row | 4 | 7 | 126.87° | 24 | 3 |
| Rhombus of 3-4-5 triangles | 4 | 8 | 73.74° and 106.26° | 540 | 12 |
| Rhombus with the Helicopter Cube angle | 4 | 8 | 70.53° and 109.47° | 540 | 12 |
| Half turns with one irregular stop | 6 | 11 | 180°, 73.74°, 106.26° | 720 | 120, and 12 without irregular stops |

Positions count all positions with every disc at a useful stop. They were counted by a complete search in exact arithmetic.

**Two discs are never enough.** Each sees one neighbor, so only full turns are useful without extra starting cuts.

**The smallest clean layout in which two overlapping discs both turn** is a straight row of four discs in equal steps, for example four equal discs. Its two inner discs have half turns. It has 7 pieces and 12 positions in one ring. Three discs are not enough, because each of two overlapping discs would have to lie midway between its two neighbors.

**Three discs.** By Theorem 9 only the equilateral triangle works, and its stops are regular angles in the triangular lattice. The lenses only go around in a cycle. They can also come back turned end for end.

**Four discs and seven pieces is the least for an irregular angle.** By Theorem 9 at least four discs are needed. Four discs connected by overlaps have at least seven pieces. To see this, add the discs one by one so that each new one overlaps an old one. Its circle is cut into at least two arcs by the old circles. At least one arc runs through old pieces and cuts one of them in two. If another arc lies outside all old discs, a new piece appears there. If not, a second arc cuts an old piece. So each new disc adds at least two pieces.

*The bent row.* The centers are (−6, 8), (0, 0), (10, 0) and (16, 8) and every radius is 6. Each step has length 10. Call the discs 0 to 3. The only other distances are √320 and 22, so only neighbors in the row overlap. Disc 1 has the stops 0 and plus and minus the angle with cosine −3/5. So has disc 2. Discs 0 and 3 never make a useful turn. The position is given by the turns of discs 1 and 2 and by the three lenses. Discs 1 and 2 are both free in 12 positions. They form one ring: turn disc 1, then disc 2, then disc 1 back, then disc 2 back, and after three rounds everything is as before. Each round moves the three lenses one place on. In 12 further positions disc 1 or disc 2 stands at its other stop, where only an end disc is free. These are dead ends. Together they are the whole graph with 24 positions and 36 moves. With regular turns alone nothing moves at all.

The angles are free. Any row of equal steps that is bent at both inner discs and has no other overlaps gives the same graph. In this example the angle is no fraction of a whole turn, and Lean checks that.

*The rhombus.* The centers are (3, 0), (0, 4), (−3, 0) and (0, −4) and every radius is 2.8. Any radius above 2.5 and up to 3 works. Each disc overlaps the next two around the ring. All four discs are equal and all take part. The four lenses reach the 12 even arrangements. With half diagonals 1 and √2 and radius 0.97 the stops are the angles of the Helicopter Cube, with cosine 1/3 and −1/3. The graph is the same.

*Half turns with one irregular stop.* The centers are (0, 0), (3, 4), (−3, 4), (−3, −4), (3, −4) and (6, 8) and every radius is 2.8. The discs at (0, 0) and (3, 4) have half turns that leave the picture unchanged. Half turns alone give 12 arrangements of the five lenses. The disc at the origin also stops at about 73.74 and 106.26 degrees. There two of its four neighbors are free and two are blocked. With these stops all 120 arrangements occur. This is the closest flat relative of the Helicopter Cube: a puzzle of half turns that gets more positions from an irregular stop.

**Six discs are the least for this.** Take a loose layout in which disc i has a regular turn other than a full one and also a stop α that is not regular, is no multiple of 60 degrees and belongs to a pair as in Theorem 10. The discs at the same distance and with the same radius as k then form at least two regular polygons around c_i with at least two corners each. These are at least four discs. Disc k needs another neighbor l with the radius of i at the same distance d. If l is one of the four, then i, k and l form an equilateral triangle and all directions of the four discs are multiples of 60 degrees apart when there are only four of them. So α would be a multiple of 60 degrees. So either l is a sixth disc, or the group has at least six discs already.

## Earlier results

- Hearn, Kretschmer, Rokicki, Streeter and Vergo, [Two-disk compound symmetry groups](https://arxiv.org/abs/2302.12950), settle for two discs with listed turns when finitely many pieces are enough. Their turns are fixed fractions of a circle. Stopping in between is not treated. Theorem 8 shows that for two discs nothing is lost.
- Wu, [Compound symmetry groups](https://repository.tudelft.nl/record/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) (TU Delft, 2025), treats three discs with fixed turns around the corners of an equilateral triangle and estimates radii by search. Conjecture 1 there says that the group is finite for every radius exactly when the least common multiple of the three orders is 2, 3 or 6. One direction follows from the argument about crystals, as in `discrete_turns`: these turns keep a triangular lattice, so they generate a discrete group. The other direction is not treated here.
- Oskar van Deventer and Bram Cohen, [Twisty puzzles that jumble](https://mail.twistypuzzles.com/articles/other-twistypuzzlesthatjumble) (2010), define jumbling, show a flat puzzle with two circles that needs endless cuts and mention the stop of about 70.5 degrees of the Helicopter Cube. They give no rule for finding stops.
- [Bubbles in a plane](https://twistypuzzles.com/cgi-bin/puzzle.cgi?pkey=2802) is a flat puzzle with four circles that meet at unusual angles. Its page says that it jumbles. No coordinates or count of positions are given there. The rhombus above may be a relative of it.
- Doug Engel's [Circle Puzzler's Manual](https://www.puzzleatomic.com/circlemanpart2.pdf) and [Jaap's page about it](https://www.jaapsch.net/puzzles/circleman.htm) collect circle puzzles and ask for turns that let another circle turn next. The pages read give no list of such angles.

We searched for circle puzzles with stops at irregular angles, for jumbling of flat puzzles and for a classification of discs whose neighbors form regular polygons. No earlier result was found that contains the criterion or the classification. The criterion is elementary and may be known to puzzle designers.

## What is not covered

- Discs inside other discs, and discs with a common center. A disc inside another never blocks it, so the count of useful stops changes.
- Bitten discs, sliding, and play between the parts.
- Whether finitely many extra cuts are enough in a layout that is not inside a clean one.
- Layouts with triple overlaps and more than three discs, except clean ones and those of Theorem 8. There Theorem 1 (b) still gives all stops.
- No part has been printed.
