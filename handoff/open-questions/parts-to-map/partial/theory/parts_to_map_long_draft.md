# The puzzle that a set of parts makes

Give me the shapes of some rigid parts. Which puzzle do they make? This note defines the answer from the shapes alone, for parts that slide, and proves that it is finite and computable. It then treats printed parts with gaps, the gaps at which a puzzle changes, size, fewest moves, and parts that turn. Every proof below is written and has had no second reading.

## Setting

Part 0 is held still and parts 1 to n are loose. A part is a finite union of closed convex polyhedra with inner points, called pieces. A position x lists the shifts of the loose parts, so x lies in R^N with N = 3n. It is legal when the insides of different parts do not overlap. F is the set of legal positions.

Two pieces overlap exactly when their relative shift lies in an open convex polyhedron, an **obstacle**. So F is a finite union of closed convex polyhedra. A **room** is one of them: choose for every obstacle one face to stay behind.

## 1. The map

At a legal position x let T(x) be the set of directions v for which x + sv is legal for all small s > 0. These are the small motions that the parts allow.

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

A class of freedom 0 is a **stop**, one of freedom 1 a **slide**, and the rest are **areas**. The classes are the connected faces of F in the sense of Nef, whose definition by equal local pyramids is standard ([CGAL manual](https://doc.cgal.org/latest/Nef_3)).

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

A small program enumerated these from the definition. Other contacts do not clutter the map. A block that slides past another one without being hindered stays in one class.

### What the map keeps

- **Kept:** which positions can be reached, solvability for goals that are unions of classes, dead ends, and the choices at each junction. A goal that cuts through a class is added as one more marked set, and T then also records the directions that stay in it.
- **Loops, if every class is convex.** Send each position to its class. The positions in or above S then form a set that is star-shaped around any point of S. So [McCord's theorem](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/mccord1.pdf) (Theorem 6) says that F has the loops and higher holes of the map.
- **Not in general.** A block that circles an island has one ring-shaped area above all other classes. The map forgets the loop. The rooms do not. They are convex, so the pattern of their common points has all loops of F ([nerve theorem](https://arxiv.org/abs/2203.03571), Theorem 3.9).
- **Forgotten:** lengths, sizes and how many slides an area needs (section 6). If all classes of a component have freedom at most 1, and in each slide the moving parts move as one, then the number of slides is the graph distance, with straight runs counted once.

## 2. Parts with gaps

Pull every face in by e. Each obstacle inequality changes linearly in e, and rooms grow. Write F_e for the legal set. More generally, let the pairs (e, x) with x in F_e form a finite union of closed convex polyhedra Q_1, …, Q_m, and let F_e grow with e.

For a set A of these indices let g(A) be the least e at which the Q_k with k in A have a common position. It is the value of one linear program, so it is attained.

**Theorem 2.** If no g(A) lies in the interval from a (excluded) to b (included), then the inclusion of F_a in F_b is a homotopy equivalence. All components, loops and holes agree. For components it is enough that this holds for sets A of at most two indices, for loops of at most three.

*Proof.* Let W be all pairs (e, x) with a ≤ e ≤ b and x in F_e. The sets Q_k cut down to these e are convex and cover W. The index sets with a common point are the same for W and for F_a, since none begins after a. By the nerve theorem, which respects inclusions, F_a in W is an equivalence. Since F_e grows, (e, x) can move to (b, x) inside W. So F_b in W is an equivalence too, and following F_a into W and on to F_b is the inclusion. Components depend only on pairs of a nerve and loops only on triples. ∎

With a = 0 this says that all small gaps keep the map type of the tight design, up to the least positive g(A). No bound on the size of F is needed. By Helly's theorem sets of N + 2 indices suffice.

**Corollary for boxes.** Let all sizes be multiples of u. Every gap e below u/(2(n+1)) per face keeps all components, loops and holes of the tight design.

*Proof.* All inequalities have the form x_j - x_i ≤ c + 2e on one axis, with c a multiple of u. Such a system has no solution exactly when the bounds along a simple cycle sum to less than zero. A cycle has at most n + 1 edges, so g(A) is 0 or at least u/(2(n+1)). ∎

The bound is sharp: n blocks of length u fit into a closed lane of length (n-1)u from exactly this e on. It is the bound of [GridMotion.lean](../../proofs/GridMotion.lean), which proves it for reachability.

### Which positions should a program report?

The exact map of printed parts is useless to a player. Each stop becomes a small box with corners and edges of its own.

**Rule.** Report the map of a *tight version*: grow every face outward by some amount, and accept the result only with a certificate. The certificate says that no room has vanished and that every two rooms that met still meet.

**Claim.** Then both designs have the same components and the same answer. If also every three rooms with a common position keep one, they have the same loops. *Proof.* Rooms only shrink when parts grow, so no new meeting appears, and the nerves agree up to pairs or triples. The proof of Theorem 2 applies to the inclusion. ∎

A tight version comes from the designer, or from **water filling** with a cap c: grow all faces evenly, freeze a face when growing it would lose a meeting, and go on with the others until they reach c. The allowed amounts form a compact convex set, a projection of one linear program. Smaller amounts remain allowed. So the result exists, is unique and is found by this procedure ([Radunović and Le Boudec](https://infoscience.epfl.ch/record/90817/files/mmf-ton.pdf?version=1), Theorems 1 to 3, Proposition 1). If a tight design was pulled in evenly by c, water filling with cap c returns it exactly.

The cap cannot be avoided. A play of 0.2 mm and a real step of 0.2 mm are the same shape. So the program should state the range of caps that gives the same map.

**Why simpler rules fail.**

- *Grow everything evenly until the solution dies.* Let one slider have 0.1 mm of play on each side and another, independent one 0.5 mm. Growth stops at the first, and the second still has its four corners in place of a stop.
- *Group stops that are close together.* A block slides 20 mm along a wall. Half way, the wall is the face of a second block that sits flush in a recess. In the tight design this is one slide with no stop on it. With gaps the second block can sit deeper, and the first can enter a notch of depth 2e and width 4e. New stops appear about 10 mm from any true one. A program confirmed both pictures.
- *Round to a grid without a certificate.* Ten blocks with 0.5 mm gaps can have room for an eleventh way to stand. The rounded design has not.

## 3. The gap ladder

**Theorem 3.** Let parts slide and pull every face in by e, with room inequalities that grow with e.

1. The type of F_e changes at most at the finitely many values g(A). For rational data these are rational.
2. If the start reaches the goal at some e, it does so exactly for all e from a least value e* on.
3. e* is the least, over all chains of rooms from start to goal, of the largest g in the chain, taken over its rooms and its neighboring pairs. Chains that change one obstacle choice at a time suffice.
4. For boxes of whole-number sizes e* is a fraction with denominator at most 2(n+1).

*Proof.* (1) is Theorem 2. (2), (3): a fixed chain works at e exactly when all its rooms and meetings exist, which means e ≥ the largest g. There are finitely many chains. If two rooms share a position, this position lies in every room that mixes their choices. (4) g is determined by a cycle with whole sum -W and at most n + 1 growing edges m, so e* = W/(2m). ∎

**Algorithm.** Start with the room of the start. Always open the unopened neighbor with the smallest threshold, as in a shortest-path search with "largest" in place of "sum". Each neighbor costs one linear program, for boxes one least mean cycle per axis in O(n³) steps. The number of opened rooms is the real cost.

**Which shapes are exact.** Measure the error with a fixed convex polytope C: the part A becomes the set of points p with p + eC inside A. For all polyhedral parts the pairs (e, x) then form a finite union of closed polyhedra, since p + eC leaves A exactly when p lies in a sum of eC turned round and an open convex piece of the outside. Its face directions are fixed and its bounds linear in e. For boxes take C a cube. Cut each part into *all* its maximal boxes and shrink each box. Shrinking touching pieces one by one is wrong because it opens a slit at their seam. A round C bends the faces at inner edges, and the result is then exact only between an inner and an outer polytope.

**For a designer.** Let the intended solution exist from e₁ on. Let the lock, the same puzzle with the trick forbidden, open only from e₂ on. *If every printed part lies between its versions pulled in by a and by b, with e₁ ≤ a ≤ b < e₂, then the solution works and the lock holds.* The errors may be uneven, and the printed shapes arbitrary, because the legal set of the print lies between F_a and F_b. Start and goal are fixed positions here. Example: a block 10 mm wide and a door 9 mm wide give e₂ = 1/4 mm. With positions that result from assembly the largest parts need not be the worst case (`toleranced_assembly` in the [index](../../index/known.md)).

## 4. Size

**Upper bound.** With at most k pieces per part and at most f faces per obstacle there are at most (e f k²(n+1)/3)^(3n) classes, where e = 2.718…. For boxes f = 6. *Proof.* There are H = f k² n(n+1)/2 planes. Replace each by two close parallel ones. Different faces of the old arrangement then contain points of different cells of the new one. H' planes cut R^N into at most (eH'/N)^N cells if H' ≥ N. Put H' = 2H and N = 3n. ∎

**Lower bounds.** n unit blocks in a closed lane of length n have n! stops. In k: let the tray contain k/3 parallel plates across each axis, and let the part consist of three rows of k/3 tiny cubes, finely spaced along each axis. The obstacles are k²/9 separate plates across each axis, so they leave about (k²/9)³ closed chambers. Give n such parts chambers of their own. The exponent 6n of k is reached, for a tray with nk pieces. Pieces of a part need not touch in this count.

**Hardness.** Sliding squares and larger blocks are PSPACE-complete, also in continuous motion ([2412.21017](https://arxiv.org/abs/2412.21017), [Hearn and Demaine](https://arxiv.org/abs/cs/0205005)). So no map program is fast on all puzzles with many parts unless P = PSPACE. A narrow contact pattern does not help: `three_position_hardness` has bounded bandwidth.

**Product rule.** Split the loose parts into groups. Solve each group alone with part 0, and let K_p be the component of its start. Suppose no position of a part in K_p overlaps a position of a part in K_q, for p ≠ q. *Then the component of the whole start is the product of the K_p, its classes are the products of classes, and freedoms add.* *Proof.* The product is connected, legal and contains the start. A motion of all parts is a motion of each group, so it stays in the product. Near a position of the product, F is the product of the legal sets of the groups. So T is the product of the groups' T. ∎ A program should keep the factors apart: ten groups with ten classes need 100 entries, not 10^10. Fewest slides do not simply add, because one slide may carry parts of two groups.

**Leaving rule.** Suppose a group can move to infinity by one shift while the rest stays. Then the rest can reach exactly what it could reach if the group did not exist. *Proof.* Removing parts only helps. Conversely, a motion of the rest is bounded. Shift the group far enough first. ∎ So a part that is out can be dropped.

These rules and tight fits, which keep freedoms small, are why real puzzles have small maps.

## 5. Parts that turn

Let F_e now be the legal set with turns, e between two limits, inside a closed bounded region. Pulling in is done in the frame of each part. F_e is closed, also jointly with e, it grows with e, and it is semialgebraic. For the clearance of a position take the least e at which it is legal.

At resolution h the program has an inner map I_h and an outer map U_h, finite unions of compact connected cells with exact contact graphs. **What the error bounds must supply:** there is δ(h), tending to 0 with h, with

F_{e-δ(h)} ⊂ I_h ⊂ F_e ⊂ U_h ⊂ F_{e+δ(h)}.

**Theorem 5.** Let start and goal be fixed positions.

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

A design that is exactly tight sits at e* for its own start. With turns, always ask at a positive gap. The capsule with w = 10 and h = 8 in [motion](../background/motion.md) is an example of (3): it turns with zero margin, and no inner map finds it.

## 6. Fewest moves

A **move** shifts one group of parts by one vector along a straight line while the others rest.

**Theorem 6 (boxes).** Count moves along axes only.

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

**Arbitrary directions are not polyhedral.** Let a point start at (-1, 0, 1) and pass thin slits in three walls: y from -1 to 2, z = 0 in the wall x = 0, z = y in x = 1, and z = 2y in x = 2, both with y from 0 to 1. Two straight moves reach, near (3, 1/2, 3/2), exactly the positions with z ≤ xy. *Proof.* A position beyond the walls lies on one line through the last two slits. Let it meet them at y = b and y = c. Then z - xy = (b - c)x(x-1)... is negative exactly for c > b. Before the last two slits, two kinds of positions are reached by one move: the start room, and the fan z = -x behind the first slit. The line meets the first slit when b = c, and the fan for 0 ≤ x ≤ 1 exactly when c ≥ b. ∎ So such counts need curved sets and real algebra. A double pyramid between knife edges behaves like this point.

## Earlier work

[Schweikard and Schwarzer](https://research.uni-luebeck.de/en/publications/detecting-geometric-infeasibility/) search one component of a plane arrangement exactly for sliding assemblies with many parts, and prove that parts cannot be removed. Only the abstract was read. [Schwartz and Sharir](https://www.math.tau.ac.il/~michas/ss2.pdf) give finite maps for all rigid motions, and [Davis](https://cs.nyu.edu/~ed1/papers/path.pdf) computable tolerances that keep configuration spaces close. [Kinematic caging](https://arxiv.org/abs/2309.01224) treats escape as a bottleneck problem by sampling. No earlier result was found for the corollary on all holes, the certified tight version, the designer's interval for uneven errors, or the surface in section 6. The search was short.

## Not covered

Forces, friction and bending. No bound on the number of classes in the component of the start, which is what a program pays for. No rate for h in section 5. Water filling can leave a tiny step where the intended design had two walls in line.
