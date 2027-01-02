# When gaps get small, a puzzle moves like its tight version

Status: the abstract limit theorem is known, see the last section. The full proof below, the shadow statement, the statement for rough prints and the results on turning are written proofs without a second reading. A finite version is in Lean (`small_clearance` in [SmallClearance.lean](../../proofs/SmallClearance.lean)). Small examples are computed in [small_clearance_limit.py](../../lab/small_clearance_limit.py).

## The result in plain words

Every real puzzle has gaps. With gaps a part can slide, turn, tilt and wobble a little, and all parts can do so at once. This seems to make every proof about the real object hard. The theorem below removes most of this difficulty. Draw the parts without any gap and allow them to touch. Call this the tight puzzle. Its space of positions, with turning included, already has the shape of the space of the real puzzle, as long as the gaps are small enough. Every motion of the real puzzle stays close to a motion of the tight one.

So it is enough to understand the tight puzzle. Often a tight part cannot turn at all. Then turning never has to be treated. This note says when that happens. It also shows a limit: a part that is free to slide in two directions at once can always turn a little, even in the tight puzzle.

## 1. Setting

There are m moving parts and fixed walls. Each part B is a compact solid, the walls W are a closed solid, and each is the closure of its interior. All of them are semialgebraic, which means that finitely many polynomial equations and inequalities describe them. Polyhedra and bodies bounded by pieces of spheres, cylinders and cams are examples.

A pose of a part is a rotation and a shift. A pose g of all parts is a point of SE(3)^m, which is a closed semialgebraic set in a Euclidean space of dimension 12m.

**Trimming.** Let B(e) be the open set of points of B whose distance from the outside of B is more than e. So B(0) is the interior of B.

**Legal poses.** Let S_e be the set of poses g for which the sets B(e) of all parts, moved by g, and W(e) are pairwise disjoint. So S_0 is the set of poses of the tight puzzle with touching allowed. The set S_e belongs to parts and walls that lost a layer of thickness e, again with touching allowed.

**Lemma 1.** The set P of all (g, e) with e ≥ 0 and g in S_e is closed and semialgebraic, and S_e is contained in S_f for e ≤ f.

*Proof.* The sets B(e) get smaller when e grows. This gives the inclusion. The distance from the outside is a semialgebraic function, so P is semialgebraic. Suppose (g, e) is not in P. Then some point q lies in two of the moved trimmed solids. The distance of g⁻¹(q) from the outside of the solid is more than e. This stays true for all nearby g and e. So the complement of P is open. ∎

Only Lemma 1 is used in the next section. Any other way to shrink the parts that satisfies Lemma 1 works as well.

## 2. The limit theorem

Let C be a compact subset of S_0 that is a union of connected components of S_0. An example is the set of all tight positions that can be reached from a given one in a closed box.

**Theorem 2.** There are a compact neighbourhood U of C, a number e₁ > 0 and a function w(e) that tends to 0 with e, such that the following holds for 0 < e < e₁. Let C_e = S_e ∩ U.

1. C_e is a union of connected components of S_e, and it is the union of exactly those that meet C.
2. The inclusion of C into C_e is a homotopy equivalence. In particular every component of C_e contains exactly one component of C, and all loops and higher holes agree.
3. (Shadow) There is a continuous map r_e from C_e to C that moves no pose by more than w(e). So every motion g(t) in C_e has a tight motion r_e(g(t)) within distance w(e) at all times. If the motion starts or ends at a tight pose, the shadow can be extended so that it starts or ends at the same pose, still within w(e).
4. Given finitely many closed semialgebraic families A_e ⊆ S_e that also grow with e, the same e₁ and maps can be chosen so that they respect all of them. An example is a start region or a goal region.

*Proof.* The set C is compact, and the rest of S_0 is closed, because S_0 has finitely many components. So C has a positive distance from the rest. Let U be a closed neighbourhood of C of some smaller radius. It is compact and semialgebraic, U ∩ S_0 = C, and the boundary of U does not meet S_0. The sets S_e ∩ ∂U are compact, they shrink with e, and their intersection is empty by Lemma 1. So S_e ∩ ∂U is empty for small e. Then C_e is open and closed in S_e.

Let Q be the set of (g, e) in P with g in U and 0 ≤ e ≤ e₀. It is compact and semialgebraic. Let h(g, e) = e. By the triangulation theorem for semialgebraic functions ([Coste, Theorem 4.5](https://perso.univ-rennes1.fr/michel.coste/polyens/OMIN.pdf)) there is a finite simplicial complex that is homeomorphic to Q such that h is affine on each simplex. It can be chosen so that the given closed families are subcomplexes. We identify Q with this complex. Let e₁ be the smallest positive value of h at a vertex.

Take z in Q with h(z) < e₁ and the simplex that has z in its interior. Some of its vertices have h = 0, otherwise h(z) ≥ e₁. So z = (1 − s)a + sb, where a lies in the face on which h = 0, b lies in the opposite face, and s < 1. Put

H(z, u) = a + us(b − a) for 0 ≤ u ≤ 1.

This is continuous in z and u, it stays in the same closed simplex, H(z, 1) = z, H(z, u) = z if h(z) = 0, and

h(H(z, u)) = u · h(z).

Read this in the puzzle. A pose that is legal at gap e moves to a tight pose, and the gap closes evenly on the way. Let r(g, e) be the pose of H((g, e), 0), and r_e(g) = r(g, e). Let j be the inclusion of C into C_e.

*First composition.* For g in C_e the pose of H((g, e), u) is legal at gap ue, so it lies in S_ue ⊆ S_e. It joins r_e(g) at u = 0 to g at u = 1. So j ∘ r_e is homotopic to the identity of C_e.

*Second composition.* Let g be in C. Then g is legal at every gap. So r(g, f) is defined for 0 ≤ f ≤ e. It lies in C, and it joins g at f = 0 to r_e(g) at f = e. So r_e ∘ j is homotopic to the identity of C.

This proves 2, and 1 follows because every component of C_e then meets C. All deformations stay inside the simplices, so they respect the given families. This proves 4.

Let w(e) be the largest distance between g and the pose of H((g, f), u) over all (g, f) in Q with f ≤ e and all u. The pose of H(z, u) is uniformly continuous on the compact set, and it is g where f = 0. So w(e) tends to 0. For a motion in C_e that starts at a tight pose g, put the path r(g, f), 0 ≤ f ≤ e, in front of the shadow. It stays within w(e) of g. ∎

**How close is the shadow?** The function w is semialgebraic, so w(e) ≤ c e^a for some c and a > 0 (Łojasiewicz). The exponent can be below 1. If a slab is held between two faces that meet it on opposite sides in only one common point, it can tilt by about √e. If the two contact regions share an area, the tilt is at most about 2e divided by its width. The program shows both cases.

### Rough prints

Real parts are not trimmed evenly. A print with looseness e is any set of closed solids that lie between the trimmed and the full solids. Let A be its set of legal poses, with or without touching. Then C ⊆ A ∩ U ⊆ C_e. For parts that may not touch this uses e > 0, because the closure of a trimmed solid lies inside the interior of the full solid.

**Corollary 3.** For every print with looseness e < e₁:

1. Every motion of the print that starts in U has a tight shadow within w(e).
2. Two tight poses in C can be joined by a motion of the print exactly when they can be joined in the tight puzzle.
3. Every loop or higher hole of C that can be filled in the print can be filled in C.

*Proof.* The map r_e is defined on A ∩ U. This gives 1 and 2. The composition C → A ∩ U → C is homotopic to the identity. This gives 3. ∎

A rough surface can create additional small islands and small loops. So the full homotopy type of a print can be larger, and statement 3 goes in one direction only.

**Exact counts.** Suppose a play is read from finitely many closed zones, and every tight play gives a solution also after the zones are widened a little. Then by the shadow every loose play gives a solution with the same readings. [Plates and rods with free turning](free_motion_box.md) carries this out for a whole family of boxes, with an explicit gap.

### Each hypothesis is needed

- **Touching in the tight puzzle.** With strict separation S_0 is usually empty.
- **Compactness of C.** Let S_e = {0} ∪ [1/e, ∞) for e > 0 and S_0 = {0}. This family is closed and grows with e. A new component comes in from infinity. Theorem 2 says nothing about it, because it does not meet C.
- **Growth.** Let S_0 = {0, 1} and S_e = {0} for e > 0. This family is closed but does not grow. The theorem fails.
- **Tame shapes.** Let S_e be the set of x in [0, 1] with d(x) ≤ e, where d(0) = 0 and d(x) = x² + x sin²(π/x) for x > 0. Then S_0 = {0}. At x = 1/k the value is 1/k², and between two such points it rises to about 1/k. So for every small e the set S_e has a separate piece around each 1/k with k between about 1/√e and 1/e, and it is never connected. So some condition like semialgebraic is needed.

## 3. How small is small enough?

No gap works for all designs. Take two rooms that are joined by a neck which is too narrow by v. They become one room at e = v/2. So the gap must depend on the numbers in the drawing. For a single drawing with rational data there is a computable bound.

**Proposition 4 (written, uses quantifier elimination).** Let the sets S_e be given by a formula without quantifiers in n pose coordinates and e, whose polynomials have degree at most d ≥ 2 and integer coefficients of at most b bits. Suppose that S_0 is bounded. There is a number e* ≥ 2^(−b·d^(c n²)), where c is a universal constant, such that for every e < e* two poses of S_0 are joined in S_e exactly when they are joined in S_0.

*Proof.* If S_0 is connected there is nothing to show. Write S_0 as a finite union of basic closed sets. Look at the squared distance of two points on products of their components. By Theorem 1 of [Jeronimo, Perrucci and Tsigaridas](https://arxiv.org/abs/1112.0544) a positive minimum of this kind is at least 2^(−b·d^(O(n))). So there is a power δ of 1/2 of this order such that any two different components of S_0 are more than 2δ apart. A motion in S_e that leaves a component for another one passes a pose whose distance from S_0 is exactly δ. Let e* be the least e for which S_e has such a pose. It exists or is infinite, and it is positive, because the poses at distance δ from S_0 form a compact set that misses S_0. The statement "some pose of S_e has distance δ from some pose of S_0 and distance at least δ from every pose of S_0" has one free variable e, a block of 2n variables with "there is" and a block of n variables with "for all". Quantifier elimination by blocks ([Basu's survey, Theorem 2.27](https://arxiv.org/abs/1409.1534)) turns it into conditions on polynomials in e of degree d^(O(n²)) whose coefficients have b·d^(O(n²)) bits. So e* is a root of one of them. Cauchy's bound for the smallest positive root gives the claim. ∎

So the gap can be written down with a number of digits that is exponential in a polynomial of the number of parts. This is useless for a print, and in general it cannot be much better.

**Example 5.** Take relations x₁ = 1/2, x₂ = x₁², …, x_k = x_(k−1)² and a slider z in [0, 1] with z(1 − z)x_k = 0. Let all relations be loosened by e. In the tight system x_k = 2^(−2^(k−1)) is positive, so z cannot move from 0 to 1. At e = x_k/4 it can. So k relations with small numbers need a gap below 2^(−2^(k−1)). Curved cams or linkages can compute squares, see [linkages](linkage_puzzles.md). Mechanisms made of cubes do not show this effect in the known cases.

Therefore a good design needs its own explicit bound. For the box of plates and rods the bound is a constant divided by the size of the box ([free motion](free_motion_box.md)).

## 4. Which tight puzzles have no turning?

Let T be the set of legal tight poses in which all parts have their drawn directions. So T describes pure sliding. We ask when a component of T is also a component of S_0. By Theorem 2 turning can then be forgotten for all small gaps.

**Brace.** Let A and B be two bodies, where B may be the walls. Let n be a unit vector. Suppose A has two parallel flat faces with outer normals n and −n at distance h. In a tight pose let each of these faces lie against a face of B. Look at the two contact areas along the direction n. If the interiors of their convex hulls have a common point, then B braces A in direction n. A tenon in a tight slot and a board between two rails are examples. The two contact areas do not have to overlap. Two contacts on one side that surround one contact on the other side are enough.

**Lemma 6.** If B braces A in direction n at a tight pose, then in every legal tight pose near this one the direction n of A is the direction n of B.

*Proof.* Use coordinates fixed to B in which n points up and the two faces of B lie in the planes z = 0 and z = h. Let c be a common interior point of the convex hulls. It is a convex combination of finitely many interior points of the upper contact area and also of finitely many interior points of the lower one. Near the given pose the upper face of A is the graph of z = h + f with an affine function f, and the lower face is the graph of z = h + f − h√(1 + |∇f|²). Over the chosen interior points, and for nearby poses, both A and B still have their faces. So the interiors stay disjoint only if f ≤ 0 at the upper points and h + f − h√(1 + |∇f|²) ≥ 0 at the lower points. Since f is affine, both hold at c. So 0 ≥ f(c) ≥ h(√(1 + |∇f|²) − 1) ≥ 0. Hence ∇f = 0. ∎

The proof allows any shift, large or small in comparison to the tilt. This matters, because a test with velocities alone would not exclude a tilt of the order of the square of a slide.

**Held parts.** At a given pose the walls are held. A part is held if it is braced in two different directions by bodies that are already held. The order may depend on the pose.

**Theorem 7 (braced designs).** Let C be a compact union of components of T. If every part is held at every pose of C, then C is a union of components of S_0. So for every small enough gap the full space of free motions around C, with sliding, turning and tilting of all parts, is homotopy equivalent to C by the inclusion.

*Proof.* At a pose in C apply Lemma 6 in the order in which the parts are held. In all nearby tight poses each part keeps two different directions, and the only rotation that does this is the identity. So near C the sets S_0 and T agree. T has finitely many components, so C is open in T and hence in S_0. It is also compact. Theorem 2 applies. ∎

**Corollary 8.** Take a braced design made of unit cubes. For all small enough gaps, free motion joins two whole arrangements exactly when whole steps join them, by `glide_iff_whole` in [GridMotion.lean](../../proofs/GridMotion.lean). With rough prints the same holds by Corollary 3.

**Which designs are braced?** A bar that slides along one axis in a snug slot with four faces is held at all times. A plate that fills its chamber in two directions is held while it moves in the third. So every mechanism of bars and plates with one sliding direction each, all in snug guides, is covered, whatever the contacts between the parts are.

### Two sliding directions always allow a turn

**Proposition 9.** Suppose that at a legal pose some part can be shifted by every small vector parallel to a plane, while the other parts rest. Then it can also be turned by every small angle about every nearby axis perpendicular to this plane. This holds for all shapes and also in the tight puzzle.

*Proof.* A turn by a small angle about such an axis moves each point p of the part to p + v(p), where v(p) is a small vector parallel to the plane. Suppose the turned part met another body in an interior point. So some interior point p of the part is moved to an interior point p + v(p) of the other body. But the shift of the whole part by the vector v(p) is legal, and it also takes the interior point p to p + v(p). This is a contradiction. ∎

So a part that can slide freely in two directions against bodies at rest is never held, no matter how snug its guides are. This is the exact reason why the rods in [PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) can roll, while its plates cannot turn. In that box a rod has two sliding directions and rolls by up to about 20 degrees in the tight version. So Theorem 7 does not apply to it. The separate proof in [free motion](free_motion_box.md) shows that the roll does no harm.

There are three ways to enforce the hypothesis of Theorem 7.

1. Give every part one sliding direction and a snug slot.
2. If a part needs two directions, carry it on a stage. The stage slides in the walls along one axis, and the part slides on the stage along the other. Both guides are snug. This costs one more part for each such part. The number of parts at most doubles.
3. Let a square pin of the part run in a square ring groove of its own width, and brace the part along the axis of the pin. Then the part moves along one axis at a time, and it is held by the next lemma. No extra part is needed.

**Lemma 10.** Let a pin with a square cross-section of side 1 stand in a groove of width 1 that runs around a square post. If the direction of the pin is braced, the pin cannot turn about it in any nearby tight pose.

*Proof.* On a straight stretch the post and the outer wall brace the pin across the groove, and Lemma 6 applies. At a corner use coordinates in which the pin stands at [0, 1] × [0, 1], the outer walls are x ≤ 0 and y ≤ 0, and the post fills x ≥ 1, y ≥ 1 near its corner. Turn the pin by a small angle a > 0, and let c = cos a and s = sin a. The turned square reaches (c + s)/2 to each side of its centre along x and along y. So its centre has coordinates x, y ≥ (c + s)/2. If the interiors of the turned square and the post are disjoint, then some line that is parallel to a side of one of them separates them. Its normal points from the square to the post and has no negative coordinate, so it is (1, 0), (0, 1) or (c, s). In the first two cases the square would end at 1, but it reaches at least c + s > 1. In the third case the square would end at c + s in the direction (c, s), but it reaches at least (c + s)²/2 + 1/2 = 1 + cs, and 1 + cs − c − s = (1 − c)(1 − s) > 0. For a turn in the other direction exchange x and y. ∎

A turned tight puzzle is not excluded from Theorem 2. If tight parts can turn, one has to study S_0 with turning, but still without any gap.

## What is not shown

- Theorem 2 gives no number for e₁. Proposition 4 gives a computable but tiny number, and only for the question which poses are joined.
- Loops that are added by rough surfaces are not bounded.
- Ways 2 and 3 to enforce bracing are not worked out for a whole machine. For the box of plates and rods one would let a square tip of each rod run around a post, so that the rod goes from place to place along the four sides of a square. Then Theorem 7 would also compare loops and higher holes.
- The theorem speaks about positions and motions. Friction, jamming, force and elastic parts are not covered.
- Legal motions can be reversed. Falling parts and springs need another argument.

## Earlier work

- The abstract limit theorem is known. [Basu and Raz, Lemma 2.22](https://arxiv.org/abs/1102.0080) say that a bounded closed semialgebraic family that grows with the parameter is homotopy equivalent to its limit for small parameters, and they refer to Lemma 16.16 in the book of Basu, Pollack and Roy. [Durfee 1983](https://www.ams.org/tran/1983-276-02/S0002-9947-1983-0688959-3/) treats neighbourhoods of algebraic sets. The proof above is short and also gives the shadow, which we need.
- [Davis 2007, Kinematic tolerance and the topology of configuration space](https://cs.nyu.edu/~ed1/papers/path.pdf) proves that small contractions of shapes keep the free space and its paths close, also for tight fits (Theorems 2.3 and 3.2), and that for semialgebraic shapes such a tolerance can be computed. This is close to the shadow statement. In the part that was read there is no statement on homotopy type and none on parts that cannot turn.
- `small_gap_type` in this library says that all small positive gaps give homeomorphic spaces. It says nothing at gap zero. Theorem 2 adds gap zero.
- [Baryshnikov, Bubenik and Kahle](https://arxiv.org/abs/1108.3061) study how spaces of discs change with the radius.
- No earlier result was found for Theorem 7 and Proposition 9. The searches were for tolerance and configuration spaces, clearance and homotopy type of linkages, and limits of semialgebraic sets. Both are simple and may be known.
