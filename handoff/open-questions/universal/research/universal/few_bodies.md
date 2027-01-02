# What few bodies cost

**A fixed number of loose bodies needs exponentially many faces, already for very simple rules.** Take n switches in pairs and call a setting legal when the two switches of every pair agree. Seven gates for each pair decide this rule, and n/2 loose cubes in a box with O(n) faces serve it. A machine with m loose bodies that serves it has at least

$$2^{\,n/(24m)-4}$$

triangular faces, walls included. Long decimals do not help, since the bound holds for arbitrary real coordinates. For a number of faces polynomial in n one therefore needs at least about n/log n bodies. No assumption such as P ≠ PSPACE is used.

Three companions say what else is charged.

* **Loops.** The same kind of bound holds for connected puzzles, as soon as the machine has to keep their loops (Theorem 3).
* **Readings.** With few bodies and few faces one cannot even show many settings by simple markers (Theorem 4).
* **Shape.** If the whole solution space is kept up to deformation, one explicit rule needs exactly ⌈n/12⌉ bodies, however many faces they have (Theorem 5).

Status: written proofs, no second reading. They use one published bound, by Basu, Pollack and Roy. The discrete part is checked in [FewBodies.lean](../../proofs/FewBodies.lean). This is the unconditional partner of [few bodies are easy](../background/motion.md#few-bodies-are-easy).

## Definitions

A **rule** R is a set of legal settings of n switches. A move changes one switch and stays legal. Two legal settings are joined when moves lead from one to the other, and this splits R into **components**. X(R) is the complex made of all faces of the n-cube with only legal corners.

A **machine** has m loose bodies and fixed walls in space. The bodies slide and turn. A solid is a finite union of polyhedral pieces, and pieces of one solid may overlap. The **number of faces** F counts the triangles on the surfaces of all pieces of all solids, the walls included. A **pose** places all bodies. In the *clearance model* different solids may not touch. In the *touching model* only their interiors must be disjoint. The **free space** is the set of allowed poses.

A reading assigns settings to some poses. The machine **serves** R when

1. every legal setting is shown by some pose, and only legal settings are shown,
2. two poses joined by a motion show joined settings.

This asks less than levels F and C of [the definitions](levels.md). Nothing is asked about how the reading works.

## Theorem 1: few bodies leave few separate regions

**Theorem 1.** (a) In the clearance model the free space has at most $(2^{8}F^2)^{6m}$ components. (b) In the touching model, with solids given by N tetrahedra in all, it has at most $(2^{17}N^2)^{6m}$ components. (c) If the bodies only slide, 6m may be replaced by 3m.

**The published bound.** Let $s$ polynomials and the equations of a real variety of dimension $k'$ in $k$ variables have degree at most $d$. A sign condition prescribes for each polynomial whether it is positive, zero or negative. The components of all sign conditions on the variety number together at most

$$\sum_{j=0}^{k'}\binom sj4^j\;d(2d-1)^{k-1}$$

([Basu, Pollack and Roy 2005](https://www.math.purdue.edu/~sbasu/proc-ams.pdf), Theorem 1.1 with i = 0). We write a pose as m matrices and m shifts. That makes $k=12m$ variables, and the equations $A^{\top}A=1$, $\det A=1$ of degree at most 3 cut out a variety V of dimension $k'=6m$. Since $\binom sj\le s^j$, the sum is at most $((4s+1)\,25)^{6m}$ for $d=3$ and $((4s+1)\,49)^{6m}$ for $d=4$.

*Proof of (a).* For two pieces of different solids take the following **contact polynomials**: for each corner of one and each triangle of the other, the height of the corner above the plane of the triangle (degree 2), and for each edge of one and each edge of the other, the determinant of the two edge vectors and a vector joining them (degree 3). Let Z be the set of poses where one of them vanishes.

*Leaving the free space means crossing Z.* Let allowed poses tend to a pose q that is not allowed. At q two pieces of different solids meet. Shortly before they were disjoint, and the distance of two disjoint polyhedra is attained between a corner and a triangle or between two edges. Pass to a subsequence with the same pair of features. At q their distance is zero, so the corner lies on the triangle or the edges meet, and a contact polynomial vanishes.

Hence every component of V∖Z lies inside the free space or outside it. The free space is open. V is a connected analytic manifold, and no contact polynomial vanishes on all of it, because two different solids can be shifted and turned against each other. So V∖Z is dense, and every component of the free space contains a component of V∖Z. The latter are components of sign conditions.

*Counting.* A piece with f triangles has at most 3f/2 edges and at most f corners. So two pieces with f and f' triangles give at most $ff'+ff'+\tfrac94ff'$ polynomials, and in all $s\le\tfrac{17}8F^2$. Then $(4s+1)\,25\le 2^8F^2$. ∎

*Proof of (b).* Two tetrahedra have disjoint interiors exactly when some facet of their difference body has the origin on its outer side or in its plane. The normals of these facets are among the eight face normals and the nonzero cross products of an edge of each. So "disjoint interiors" is a combination of signs of 8·16 + 36·17 = 740 polynomials of degree at most 4: for each direction the sixteen comparisons of corners, and for each cross product one test that it is not zero. Interiors of solids meet exactly when two of their open tetrahedra do. So the free space is a union of sign conditions of $s\le370N^2$ polynomials, and $(4s+1)\,49\le2^{17}N^2$. ∎

*Proof of (c).* Shifts alone are 3m variables without equations. All directions are then constant and the polynomials have degree at most one, so the last factor of the sum is 1. Two parallel edges give a polynomial that always vanishes and is left out. Nothing is lost: the distance between parallel edges is also attained at a corner of one of them, and this corner then meets a triangle at the other edge. ∎

## Theorem 2: an explicit rule that is dear for few bodies

**Theorem 2.** A machine with m loose bodies and F faces that serves a rule with K components satisfies $K\le(2^8F^2)^{6m}$, that is

$$\log_2F\;\ge\;\frac{\log_2K}{12m}-4 .$$

*Proof.* Choose a legal setting in each component of the rule, and a pose that shows it. By condition 2 these poses lie in different components of the free space. Apply Theorem 1. ∎

| Rule on n switches | Components | Gates | Faces for m bodies at least |
|---|---|---|---|
| **pairs**: the two switches of each pair agree | $2^{n/2}$ | 7n/2 | $2^{n/(24m)-4}$ |
| **even**: an even number of switches are on | $2^{n-1}$ | O(n) | $2^{(n-1)/(12m)-4}$ |

In both rules no move is possible, so every legal setting is a component. Free switches can be added to get moves. They leave the number of components as it is.

**How many bodies polynomial size needs.** If $F\le n^c$ then the pairs rule forces

$$m\;\ge\;\frac{n}{24\,(c\log_2n+4)} .$$

**The same rule with many bodies.** Give every pair its own room with two closed cells and a small cube in it. That makes n/2 bodies, O(n) faces and coordinates of O(log n) digits. The cubes may turn. The switches of a pair are read from the cell. So the unconditional separation does not rest on a compiler. For parts that only slide, `circuit_box` of [PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) also gives a box of 37n + 40g + 19 = 177n + 19 parts for g = 7n/2 gates.

**The exponent n/m is right.** Let m bodies have a room each, and let a room have $2^j$ cells with $j=\lceil n/(2m)\rceil$ or one less, so that the cells name the values of j pairs. This serves the pairs rule with $O(m\,2^{n/(2m)})$ faces. If overlapping wall slabs are counted as pieces, three families of slabs cut the cells and $O(m\,2^{n/(6m)})$ triangles suffice. With $m$ about $n/\log n$ the size is polynomial. So for this rule the least number of bodies at polynomial size has order exactly n/log n. The constant in the exponent is open between 1/24 and 1/6.

## Theorem 3: loops, for connected puzzles

A player who starts in one component never sees the others, so one may object that Theorem 2 charges for rooms nobody visits. Here the puzzle is connected.

**Rule one-off.** There are p = n/2 pairs, and at most one pair may disagree. Eleven gates for each pair suffice.

**Theorem 3.** X(one-off) is connected and has $(p-2)2^{p-1}+1$ independent loops. Suppose a machine in the clearance model has a continuous map r from its free space, or from some components of it, to X(one-off), and a continuous j back such that rj can be deformed to the identity. If its solids consist of N tetrahedra, then $2^{p-1}\le(2^{17}N^2)^{6m}$ for p ≥ 3.

*Proof.* The legal settings with all pairs equal are the corners of a p-cube. Two of them that differ in one pair are opposite corners of one filled square, and every other legal setting is one of the two remaining corners of exactly one such square. Squares meet only in settings with all pairs equal. Shrinking every square to a diagonal turns X into the edge graph of the p-cube, which has $p2^{p-1}-2^p+1$ independent loops.

Since rj is deformable to the identity, j embeds the rational loops of X in those of the free space U. It remains to bound the Betti numbers of U. Two disjoint closed tetrahedra are strictly separated along one of the 44 directions above. A zero direction separates nothing strictly, so no extra test is needed. Thus U is given by "and" and "or" from strict inequalities ±f > 0 with at most 704 polynomials f of degree at most 3 for each pair of tetrahedra. Let $U_\varepsilon$ be given by the same formula with ±f ≥ ε. Every compact part of U lies in some $U_\varepsilon$, so the homology of U is the limit of the homology of the sets $U_\varepsilon$ inside large balls. For these closed sets, given by $s\le704N^2$ polynomials f ± ε, Theorem 4.1 of the same paper bounds the sum of all Betti numbers by

$$\sum_{i=0}^{6m}\sum_{j=0}^{6m-i}\binom sj6^j\cdot3\cdot5^{12m-1}\;\le\;((6s+2)\,25)^{6m}\;\le\;(2^{17}N^2)^{6m}.$$

A limit of spaces of bounded dimension has no larger dimension. ∎

So four bodies need at least $2^{(n-2)/96-9}$ tetrahedra for this rule. [One loose body](one_body.md) can keep the shape of every finite complex of dimension two, and X(one-off) has dimension two. Theorem 3 shows that the size left open there must be exponential for some rules with small circuits. In terms of faces the bound is exponential too, since the F planes of the triangles cut the solids into O(F³) tetrahedra. In the touching model the [bound of Gabrielov and Vorobjov](https://arxiv.org/abs/0710.3028) (Theorem 6.3) gives the same with a constant that is not stated and 12m in place of 6m. An earlier bound of this kind, for one body and surfaces, is in [one loose body, many handles](../departure/surface_prior.md).

## Theorem 4: readings cost as well

**Theorem 4.** Suppose every switch is read by at most t polynomial tests of degree at most 3 in the pose, for instance one marker point of a body against t planes. Then a machine with m bodies shows at most $(25(4nt+1))^{6m}$ settings, whatever its faces.

*Proof.* The setting shown depends only on the signs of nt polynomials on V. Apply the published bound with d = 3. ∎

So for fixed m and simple markers only polynomially many settings can be shown, while n loose plates with one marker each show all $2^n$. This holds for connected rules too. It explains why [the four-body machine](one_machine.md) reads the full pose: part of the puzzle sits in its reading.

## Theorem 5: the whole shape needs n/12 bodies

**Rule one-or-two.** The switches come in blocks of four, and in every block one or two are on. Here n is divisible by 4.

**Theorem 5.** In the clearance model, the least number of loose bodies for which some machine has a captive region homotopy equivalent to X(one-or-two) is exactly ⌈n/12⌉. That many bodies need only O(n) faces.

*Proof.* In one block the legal settings form a connected graph with 10 corners and 12 edges, and no square is filled. So it has three independent loops. X is the product of d = n/4 such graphs. Its group is a product of d nonabelian free groups and its universal cover is contractible. The argument of [mover_dimension](one_body_three.md#all-six-dimensions-and-dimension-four) applies word for word: the cover of the captive region is a contractible manifold of dimension 6m on which this group acts, so 6m ≥ 2d by Bestvina, Kapovich and Kleiner. Conversely [one body](../departure/surface_limit.md#three-planar-graph-tests-on-a-single-part) keeps a product of three planar graphs, and a bouquet of three circles is planar. Put copies of this one fixed mechanism in separate rooms. ∎

For shape there is no exchange of faces for bodies here. Below n/12 bodies no machine exists, and from n/12 on a linear size is enough. The upper half depends on the written finite-lever construction.

## Why counting alone does not settle it

There are $2^{2^n}$ rules, and fewer than $2^L$ descriptions of fewer than L bits. A machine with its reading determines its rule, so for most rules the description needs about $2^n$ bits. This is true for any number of bodies, and most rules have no small circuits. So it says nothing about few bodies.

## What was known

Such bounds go back to Oleinik, Petrovskii, Thom, Milnor and Warren, and their use for free spaces is standard. No earlier result was found on the trade between the number of bodies and the number of faces for a rule given by a circuit.

## What stays open

* The constant in the exponent for the pairs rule, between n/(24m) and n/(6m) with overlapping pieces, and up to n/(2m) with plain surfaces.
* A lower bound for a connected puzzle when only connections count and the reading is free. Theorem 3 uses loops and Theorem 4 uses simple readings. Without either, one large room can show everything.
* A cost in digits for an explicit rule. Theorem 2 makes digits irrelevant here. They could matter for other rules.
* A construction for every circuit that trades bodies for faces smoothly, for instance m bodies and about $2^{O((n+g)/m)}$ faces.

## Checks

[few_bodies.py](../../lab/few_bodies.py) computes the components and loops of all rules above for small n, runs the circuits on every input, compares the exact sums with the closed forms, and counts the cells of small rooms by search. It also follows two tetrahedra through random motions with turning and finds a vanishing contact polynomial at each of 69 first or last contacts. [FewBodies.lean](../../proofs/FewBodies.lean) contains the pairs rule with its $2^{n/2}$ components, its circuit, the small machine it gives by `circuit_machine`, the count of contact polynomials, all closed forms, and Theorems 2 and 4 with the published bound as the hypothesis `cited`. Solids and motions do not occur there.
