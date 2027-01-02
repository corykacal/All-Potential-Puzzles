# The puzzle that a set of parts makes

Which puzzle does a set of rigid parts make? This note defines the answer from the shapes alone, for parts that slide, and proves that it is finite and computable. It then treats printed parts with gaps. [A second note](parts_to_map_limits.md) treats size, parts that turn and fewest moves. The proofs are written and have had no second reading.

## Setting

Part 0 is held still and parts 1 to n are loose. A part is a finite union of closed convex polyhedra with inner points, called pieces. A position x lists the shifts of the loose parts, so x lies in R^N with N = 3n. It is legal when the insides of different parts do not overlap. F is the set of legal positions.

Two pieces overlap exactly when their relative shift lies in an open convex polyhedron, an **obstacle**. So F is a finite union of closed convex polyhedra. A **room** is one of them: choose for every obstacle one face to stay behind.

## 1. The map

At a legal position x let T(x) be the set of directions v for which x + sv is legal for all small s > 0.

**Definition.** Two legal positions are *alike* when T is the same at both and a motion joins them along which T never changes. A **class** is a set of all positions alike to one of them. Class S is **below** class S' when S lies in the closure of S'. The **map** is the list of classes with this relation.

**Theorem 1.**

1. Each class is a connected, relatively open part of a flat of some dimension d, its *freedom*.
2. There are finitely many classes.
3. If the closure of S' meets S, it contains all of S.
4. A motion joins two positions exactly when a chain of classes joins them, each below or above the next.
5. For rational shapes the map can be computed exactly from the rooms.

*Proof.* Near x only the inequalities that are tight at x matter. So for some r > 0, F agrees with x + T(x) inside the ball of radius r around x. T(x) is a finite union of closed cones. Let L(x) be the set of w with T(x) + w = T(x). It is closed under sums, negatives and positive multiples, so it is a linear space.

(a) For small w with x + w legal, T(x + w) = T(x) exactly when w is in L(x). If w is in L(x), the shift by w carries the surroundings of x to those of x + w. Conversely put C = T(x) and let T(x + w) = C. Take v in C. Then w + sv is in C for small s > 0. For any real m, w + s(mw + v) = (1 + sm)(w + sv/(1 + sm)) is in C for small s > 0, so mw + v is in C. With m = 1 and m = -1 this gives C + w = C.

(1) By (a), a motion inside a class moves only along L(x), and all positions of x + L(x) near x are alike to x. (2) Take all planes that bound rooms. They cut the space into finitely many convex faces, and T is constant on each. (3) Let z lie in S and in the closure of S'. By (a) the picture near z does not change under small shifts along L(z), and these shifts carry S' to itself. So all of S near z is in the closure of S'. This part of S is open and closed in S, and S is connected. (4) If S is below S', a short segment leads from S into S', because S' is a finite union of convex faces. For the converse, the union of all classes in one chain is closed by (3). There are finitely many such unions and they are disjoint, so a motion stays in one.

(5) T(x) is the union, over the rooms that contain x, of the cone of tight inequalities. T(x) is contained in T(y) exactly when no such cone at x meets the open cone of an obstacle that y touches. Each test is a linear program. Merge neighboring faces with equal T. ∎

A class of freedom 0 is a **stop**, one of freedom 1 a **slide**, and the rest are **areas**. The classes are the connected faces of F in the sense of Nef, whose definition by equal local pyramids is standard ([CGAL manual](https://doc.cgal.org/Manual/latest/doc_html/cgal_manual/Nef_3/Chapter_main.html), section on the local pyramid).

### The short map

A **place** is a class with nothing above it. A **junction** is a class J below at least two places, such that nothing above J is below exactly the same places. The short map is the graph of places and junctions.

**Claim.** A class is a place exactly when T is a linear space there. The short map has the same components as F.

*Proof.* If T(x) is a linear space, then F near x is part of one class, and by (3) nothing lies above. If v is in T(x) but not in L(x), all x + sv with small s > 0 are alike, and their class is above that of x. For the second part, two places above one class J are joined through the highest class with the same places. If J is below J', every place above J' is above J. So neighbors in a chain of classes have joined places. ∎

### Examples

| Puzzle, whole-number boxes in the plane | One component of the map | Short map |
|---|---|---|
| Three unit squares in a 2 by 2 tray | 12 stops, 12 slides in a ring. Two components | the same |
| Two unit squares in an L with arms of three cells | 8 stops, 10 slides, 3 areas. Two components | both in one arm, one in each, both in the other |
| A key 2 by 1 across the shaft of a pin | 5 stops, 5 slides, 1 area | locked, unlocked |

A program listed these from the definition. A block that slides past another one without being hindered stays in one class.

### What the map keeps

- **Kept:** which positions can be reached, solvability for goals that are unions of classes, dead ends, and the choices at each junction. If a goal cuts through a class, T also records the directions that stay in the goal.
- **Loops, if every class is convex.** Send each position to its class. The positions in or above S then form a set that is star-shaped around any point of S. So [McCord's theorem](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/mccord1.pdf) (Theorem 6) says that F has the loops and higher holes of the map.
- **Not in general.** A block that circles an island has one ring-shaped area above all other classes. The map forgets the loop. The rooms keep it. They are convex, so the pattern of their common points has all loops of F ([nerve theorem](https://arxiv.org/abs/2203.03571), Theorem 3.9).
- **Forgotten:** lengths, sizes and how many slides an area needs ([limits](parts_to_map_limits.md)). If all classes of a component have freedom at most 1, and in each slide the moving parts move as one, then the fewest slides are the graph distance, with straight runs counted once.

## 2. Parts with gaps

Pull every face in by e (boxes: cut each part into all its maximal boxes first, see section 3). Each obstacle inequality changes linearly in e, and rooms grow. Write F_e for the legal set. More generally, let the pairs (e, x) with x in F_e form a finite union of closed convex polyhedra Q_1, …, Q_m, and let F_e grow with e.

For a set A of these indices let g(A) be the least e at which the Q_k with k in A have a common position. It is the value of one linear program, so it is attained.

**Theorem 2.** If no g(A) lies in the interval from a (excluded) to b (included), then the inclusion of F_a in F_b is a homotopy equivalence. All components, loops and holes agree. For components it is enough that this holds for sets A of at most two indices, for loops of at most three.

*Proof.* Let W be all pairs (e, x) with a ≤ e ≤ b and x in F_e. The sets Q_k cut down to these e are convex and cover W. The index sets with a common point are the same for W and for F_a, since none begins after a. By the nerve theorem, which respects inclusions, F_a in W is an equivalence. Since F_e grows, (e, x) can move to (b, x) inside W. So F_b in W is an equivalence too, and following F_a into W and on to F_b is the inclusion. Components depend only on pairs of a nerve and loops only on triples. ∎

With a = 0 this says that all small gaps keep the map type of the tight design, up to the least positive g(A). F may be unbounded. By Helly's theorem sets of at most N + 2 indices suffice.

**Corollary for boxes.** Let all sizes be multiples of u. Every gap e below u/(2(n+1)) per face keeps all components, loops and holes of the tight design.

*Proof.* All inequalities have the form x_j - x_i ≤ c + 2e on one axis, with c a multiple of u. Such a system has no solution exactly when the bounds along a simple cycle sum to less than zero. A cycle has at most n + 1 edges, so g(A) is 0 or at least u/(2(n+1)). ∎

The bound is sharp: n blocks of length u fit into a closed lane of length (n-1)u from exactly this e on. It is the bound of [GridMotion.lean](../../proofs/GridMotion.lean), which proves it for reachability.

### Which positions should a program report?

In printed parts each stop becomes a small box with corners and edges of its own, which is no use to a player.

**Rule.** Report the map of a *tight version*: grow every face outward by some amount, and accept the result only with a certificate. The certificate says that no room has vanished and that every two rooms that met still meet.

**Claim.** Then both designs have the same components and the same answer. If also every three rooms with a common position keep one, they have the same loops. *Proof.* Rooms only shrink when parts grow, so no new meeting appears, and the nerves agree up to pairs or triples. The proof of Theorem 2 applies to the inclusion. ∎

A tight version comes from the designer, or from **water filling** with a cap c: grow all faces evenly, freeze a face when growing it would lose a meeting, and go on with the others until they reach c. The allowed amounts form a compact convex set, a projection of one linear program. Smaller amounts remain allowed. So the result exists, is unique and is found by this procedure ([Radunović and Le Boudec](https://infoscience.epfl.ch/record/90817/files/mmf-ton.pdf?version=1), Theorems 1 to 3, Proposition 1). If a tight design was pulled in evenly by c, and c lies below its first positive g(A), water filling with cap c returns it exactly.

A cap is needed, because a play of 0.2 mm and a real step of 0.2 mm are the same shape. The program should state the range of caps that gives the same map.

**Why simpler rules fail.**

- *Grow everything evenly until the solution dies.* Let one slider have 0.1 mm of play on each side and another, independent one 0.5 mm. Growth stops at the first, and the second still has its four corners in place of a stop.
- *Group stops that are close together.* A block slides 20 mm along a wall. Half way, the wall is the face of a second block that sits flush in a recess. In the tight design this is one slide with no stop on it. With gaps the second block can sit deeper, and the first can enter a notch of depth 2e and width 4e. New stops appear about 10 mm from any true one. A program confirmed this picture.
- *Round to a grid without a certificate.* Nine blocks in one lane collect ten gaps. When these add up to a cell, the blocks can stand where the grid says they cannot.

## 3. The gap ladder

**Theorem 3.** Let parts slide and pull every face in by e, with room inequalities that grow with e.

1. The type of F_e changes at most at the finitely many values g(A), which are rational for rational shapes.
2. If the start reaches the goal at some e, it does so exactly for all e from a least value e* on.
3. e* is the least, over all chains of rooms from start to goal, of the largest g in the chain, taken over its rooms and its neighboring pairs. Chains that change one obstacle choice at a time suffice.
4. For boxes of whole-number sizes e* is a fraction with denominator at most 2(n+1).

*Proof.* (1) is Theorem 2. (2), (3): a fixed chain works at e exactly when all its rooms and meetings exist, which means e ≥ the largest g. There are finitely many chains. If two rooms share a position, this position lies in every room that mixes their choices. (4) g is determined by a cycle with whole sum -W and at most n + 1 growing edges m, so e* = W/(2m). ∎

**Algorithm.** Start with the room of the start. Always open the neighbor with the smallest threshold, as in a shortest-path search with "largest" for "sum". Each neighbor costs one linear program, for boxes one least mean cycle per axis in O(n³) steps. The cost is decided by the number of opened rooms.

**Which shapes are exact.** Measure the error with a fixed convex polytope C: the part A becomes the set of points p with p + eC inside A. For all polyhedral parts the pairs (e, x) then form a finite union of closed polyhedra, since p + eC leaves A exactly when p lies in a sum of eC turned round and an open convex piece of the outside. Its face directions are fixed and its bounds are linear in e. The union is closed: two insides that overlap at e still overlap a little above e. Rooms found in this way need not grow one by one, but (1) and (2) hold and e* is one of the values g(A). For boxes take C a cube. Cut each part into *all* its maximal boxes and shrink each box. Shrinking touching pieces one by one would open a slit at their seam. A round C makes curved faces at inner edges. Then only bounds from an inner and an outer polytope remain.

**For a designer.** Let the intended solution exist from e₁ on. Let the lock, the same puzzle with the trick forbidden, open only from e₂ on. *If every printed part lies between its versions pulled in by a and by b, with e₁ ≤ a ≤ b < e₂, then the solution works and the lock holds.* The errors may be uneven, and the printed shapes arbitrary, because the legal set of the print lies between F_a and F_b. Start and goal are fixed positions. Example: a block 10 mm wide and a door 9 mm wide give e₂ = 1/4 mm. If positions result from assembly, the largest parts need not be the worst case (`toleranced_assembly`).

## Earlier work

[Schweikard and Schwarzer](https://research.uni-luebeck.de/en/publications/detecting-geometric-infeasibility/) already had the search itself in 1998: one convex region for every pair of sliding parts, a linear program for every choice, and one pair changed at a time, with a proof in both directions. The body of the paper was read in extracted text. So the search through rooms is theirs. [Earlier work](../background/parts_to_map_prior.md) compares the rest piece by piece. [Schwartz and Sharir](https://www.math.tau.ac.il/~michas/ss2.pdf) give finite maps for all rigid motions, and [Davis](https://cs.nyu.edu/~ed1/papers/path.pdf) computable tolerances that keep configuration spaces close. A short search found no earlier result for the corollary with all holes, the certified tight version, or the interval for uneven errors.

## Not covered

Forces, friction and bending. Water filling can leave a tiny step where the intended design had two walls in line.
