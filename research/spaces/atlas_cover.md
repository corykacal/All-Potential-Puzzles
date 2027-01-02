# Seven switches and a hidden winding number

Three boards have **95 legal positions each**. All pairwise station rules agree. The 714 shortest orders across their three missions agree word for word. Even the equal-weight slice through all three stations is a circle on every board. Yet the full configurations have three different homotopy types, one with an integral second homology class of order two. **Seven switches are the minimum for such torsion** on any face board.

The playable distinction takes at most **four attempts from station 4**. Below, a general construction turns a finite cover by contractible pieces into a puzzle preserving every intersection, every subfamily union and the maps between them.

## The four-attempt puzzle

Use seven binary switches, partitioned into stations $A=123$, $B=4$, $C=567$. A string lists the switches that are on. Choose a secret board from the table. Begin at 4. Try one flip at a time. A blocked attempt leaves the position unchanged. Only success or failure is reported.

**Allowed positions.** Keep at least one switch on. Every board forbids positions containing any of these six sets.

~~~text
1234   1345   2456   1247   2457   3457
~~~

Use the four additional prohibitions in the chosen row.

| Board | Additional prohibitions | Full space up to homotopy |
|---|---|---|
| Zero | 1346, 2346, 1456, 1347 | $S^2\vee S^3$ |
| One | 1246, 1346, 1457, 3467 | A point |
| Two | 2346, 1456, 1467, 3467 | $S^2$ with a three-cell attached by degree two |

**How to identify the board.** Engage 3 and 6, reaching 346. Try 1. Success means Two. Otherwise try 2. Success means One and a second refusal means Zero. As a check, 7 engages from 346 only on Zero. Exactly one of those three probes works.

This is optimal in worst-case binary attempts from 4. Every nonempty subset of at most three controls is legal on every board. Thus the first two attempts cannot distinguish the boards, and a single remaining binary observation cannot distinguish three possibilities. This argument assumes no information from sounds, partial motion or visible stops.

## What two stations can see

As in the [atlas](face_atlas.md), a station turns on exactly its own switches. A shortest transfer switches each differing control once. A monotone continuous transfer changes each visible coordinate only toward its destination, allowing pauses and simultaneous strokes. In either model no unused group can appear. The space of continuous transfers has the type of the [equal-weight pair slice](face_path_space.md).

| Mission | Visible flips | Shortest orders | Pair slice |
|---|---:|---:|---|
| A to B | 4 | 12 | A circle |
| A to C | 6 | 684 | A product of two filled triangles |
| B to C | 4 | 18 | A filled triangle |

On AB the only forbidden subset is 1234, so 4 must enter after one or two removals. This gives $2\cdot3!$ orders. AC and BC are full simplices. Subtracting orders that pass through the empty selection gives $6!-(3!)^2$ and $4!-3!$ respectively. The counts use one direction per unordered pair. Reversal bijects the opposite orders.

## What the third station changes

Represent the visible space by the simplicial complex $K$ of allowed selections. Its points assign nonnegative weights summing to one to a legal support. Passing to the visible cubical model divides by the largest coordinate, with inverse given by division by the sum. A **slice** $N_F$ for a nonempty collection $F$ of stations has equal positive weight on each station in $F$ and zero elsewhere. Rescale each active block to sum one. It is then a union of products of simplices. Forgetting a block defines a map to the corresponding smaller slice.

For these boards the triple slice lies in $\partial\Delta A\times\Delta C$ since B has a single switch. Write $ij$ for the point selecting $i$ in A and $j$ in C with 4 understood. Read each following row cyclically, joining consecutive entries by edges.

| Board | Triple slice in order |
|---|---|
| Zero | 15, 25, 35, 36, 37, 27, 26, 16, 17 |
| One | 15, 25, 35, 36, 26, 27, 37, 17, 16 |
| Two | 15, 25, 35, 36, 16, 26, 27, 37, 17 |

To verify the description, all nine triples containing one member of each station are legal. Of the 18 possible four-switch extensions meeting all stations, the nine unblocked ones join the listed consecutive pairs. A higher product cell would contain a triangle or a four-cycle, absent in a nine-cycle. Thus every row is exactly a circle. The complete board has 7, 21, 35, 25, 6 and 1 faces of sizes one through six.

Project onto AB by erasing the second digit. Regard $1\to2\to3\to1$ as positive. Count +1 for a forward step, −1 for a reverse step and zero for no change. The cyclic sums are 0, 3 and 6. Divide by three to obtain degrees $d=0,1,2$. **The spaces match, but the projection maps differ.**

## From a winding to integral torsion

For each station take the closed region where its total weight is at least as large as every other station's. Denote the three regions by $U_A,U_B,U_C$. Each intersection retracts onto its slice, as proved below, and after subdivision these regions are subcomplexes. Hence the pieces are contractible and $U_B\cup U_C$ is contractible because their intersection is.

Compute $U_A\cap(U_B\cup U_C)$ by gluing the AB and AC intersections along the triple intersection. This is a homotopy pushout of a circle and a contractible space along a circle, with the first map of degree $d$. Thus the intersection has the type of the mapping cone of that degree map. Gluing $U_A$ and $U_B\cup U_C$ suspends the result. These gluing rules follow by using mapping cylinders for subcomplex inclusions, or by collapsing a contractible subcomplex as in [Hatcher, Proposition 0.17](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=24).

Consequently

$$
|K|\simeq \Sigma\operatorname{Cone}(S^1\xrightarrow{d}S^1)
\simeq S^2\cup_d e^3.
$$

The reduced cellular chains in dimensions 3 and 2 are $\mathbb Z\xrightarrow{d}\mathbb Z$. The three rows give the types stated above. In particular Zero and Two have identical mod-two Betti numbers, while the integral second homology is respectively $\mathbb Z$ and $\mathbb Z/2$. Calculating ranks over the field of two elements alone misses the distinction.

**General degree.** For any $d\ge2$ use $d+1$ A labels arranged in a cycle, one B label, and $d+1$ C labels. Take all pure simplices, full AC and BC simplices, and permit B with a nonempty A selection precisely when the selection is a vertex or edge of the A cycle. For each C label in turn walk forward $d$ edges on the A cycle, then move to the next C label without changing A. Start each run where the preceding one ended in A. The last move closes the tour. Each run visits all A labels exactly once, so the tour is simple and winds $d$ times. For each tour edge add the union of its two endpoint selections including B, with all subsets. These are all additions. The same proof gives $\widetilde H_2=\mathbb Z/d$ using $2d+3$ switches. This is an upper bound.

## A sharp switch minimum

For any finite face board on $n$ switches define its Alexander dual $K^*$ on the same ground set by the rule that a selection belongs to $K^*$ exactly when its complement is forbidden in $K$. Here the empty face belongs to $K$ in the simplicial convention, even though it is excluded as a playing position. By [Björner and Tancer, Theorem 1.1](https://people.kth.se/~bjorner/files/aduality.final.pdf#page=1),

$$
\widetilde H_i(K;\mathbb Z)\cong
\widetilde H^{n-i-3}(K^*;\mathbb Z).
$$

Integral cohomology in degrees at most one is torsion-free. In degree one this follows from the universal coefficient theorem since zeroth homology is free. Thus any torsion in degree $i$ needs **at least $i+5$ visible switches**. Board Two attains the bound at $i=2$.

There is an independent check of Two. The complements of its ten minimal prohibitions give exactly the maximal faces of its dual.

~~~text
567   267   157   237   137   356   136   126   235   125
~~~

On the six participating labels every pair occurs twice. Each vertex link is a simple 2-regular graph on five vertices, hence a single pentagon. Thus this is a connected closed surface of Euler characteristic $6-15+10=1$, the real projective plane. Its integral second cohomology is $\mathbb Z/2$. The unused dual label 4 still counts in the seven-element ground set of the formula.

**Every degree $i\ge2$.** Append a new switch to station B and add that switch to every minimal prohibition, retaining the nonempty rule. When the new switch is off, the original labels form a full simplex. When it is on, the allowed old labels form precisely $K$, including the empty face. The new board therefore glues a cone on $K$ to the full simplex along $K$, suspending the old homotopy type. Repeat $i-2$ times on all three boards. Their two-station rules still agree across boards and their face counts still match by the same recurrence. The descendant of Two has torsion in degree $i$ on $i+5$ switches, proving sharpness even with these comparisons.

## Covers and station puzzles in both directions

**Transfer theorem.** Let $X$ be a finite simplicial complex covered by nonempty contractible subcomplexes $U_i$, with every pair meeting. For each nonempty set of indices $F$ put $U_F=\bigcap_{i\in F}U_i$. There is a finite face puzzle with every pair of switches compatible, one full station per cover member, and the following simultaneous properties.

1. Its slice $N_F$ is homotopy equivalent to $|U_F|$ for every $F$, including agreement on emptiness. These comparisons commute with forgetting stations and including intersections.
2. The subboard induced by the switches of any set of stations $S$ has the type of $\bigcup_{i\in S}|U_i|$. The comparisons form a common diagram of homotopy equivalences compatible with enlarging $S$.
3. The construction uses exactly $\sum_i |V(U_i)|$ switches. All are assigned to stations.

Conversely, every such puzzle gives a cover with these properties. The term “compatible” for diagrams means a map or zigzag of maps commuting with the specified arrows, each an equivalence at every object. This avoids assuming a separate choice of inverse varies naturally. The higher slices encode simultaneous support. Only the two-station slices have been identified here with spaces of monotone station transfers.

### From puzzle to cover

Use closed maximal-weight regions $U_i$ as above. Their simultaneous linear inequalities give a finite polyhedral subdivision, triangulable in common. A point of $U_F$ has all named groups tied for maximum. Discard every other block and normalize the remaining weights to sum one. Straight interpolation to this point shrinks the support or leaves it fixed and preserves the maximum ties. This is a deformation retraction to $N_F$. Restricting first to $F$ and then to a smaller group set gives exactly the same result as restricting directly. This proves compatibility and also that each single region is contractible.

On the union of the regions with indices in $S$, some maximum occurs in $S$. Drop the blocks outside $S$ and normalize. The same interpolation gives a retraction onto the induced subboard. The inclusions of the subboards into those unions commute for nested sets. Pair intersections are nonempty because every cross pair is legal.

### From cover to puzzle

Give station $i$ one copy $(i,v)$ of every vertex of $U_i$. First build $K_0$ by allowing a selection meeting exactly the stations $F$ when the underlying set of original vertices, ignoring repetitions, is a face of $U_F$. Subsets satisfy the rule. For each slice the diagonal sends a point of $|U_F|$ to the same barycentric vector in each named station. Every point of the slice is a tuple whose combined support is a common simplex. Interpolate each vector to their mean. This retracts the slice onto the diagonal and the diagonal inclusions commute exactly with the forgetful maps.

For a set $S$ of stations, projection of copies to originals gives a simplicial map

$$
K_0[S]\longrightarrow \bigcup_{i\in S}U_i.
$$

For any closed simplex $\sigma$ in the union choose $j\in S$ containing $\sigma$ in its cover member. In the preimage move every vertex weight to its copy in $j$ by straight interpolation. Adding those copies is legal throughout, since every original vertex in the support lies in $\sigma$ and the previous common face still lies in $U_j$. The result retracts onto the copy of $\sigma$ in $j$. Thus the projection is even a simple homotopy equivalence by [Barmak, Theorem 4.2](https://mate.dm.uba.ar/~jbarmak/thmafinal.pdf#page=5). The projections commute with subboard inclusions.

Two finishing steps enforce the puzzle rules.

* Fill each pure station to the whole simplex. This glues a contractible simplex along its original contractible subcomplex. The inclusion is a homotopy equivalence for every affected subboard, since a contractible subcomplex of a simplex is a deformation retract by [Hatcher, Corollary 0.20](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=24). Only singleton slices change, by homotopy equivalences.
* For stations $i,j$ choose an already legal cross pair $(a,b)$, available from a shared vertex. Complete row $a$ by adding each missing edge $(a,y)$ together with the triangle $\{a,b,y\}$. Then complete each column $y$ by adding each missing edge $(z,y)$ and triangle $\{a,z,y\}$. Each step is an elementary expansion in every subboard containing both stations. In the pair slice it adds a vertex and its single attaching edge. No higher slice changes. Process all pairs.

The inclusions of old slices into new ones commute with restriction, and the same holds for subboards. All distances now equal Hamming distances by the [face distance formula](face_census.md). The induced-union and slice comparisons are simultaneous. They do not assert that arbitrary independently chosen inverses or paths preserve a metric.

## Prescribing the maps as well as the spaces

There is a finite recipe for specifying an entire compatible diagram. Let $P$ be a simplicial complex of station sets containing every pair. For each nonempty $F\in P$ choose a finite nonempty poset $D_F$, with contractible order complex at singletons. For $G\subseteq F$ choose order-preserving maps $r_{FG}:D_F\to D_G$ composing exactly, with identity self-maps. The order complex of a poset has one simplex per nonempty chain.

Use the [Grothendieck construction](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/homotopy-colimits-in-the-category-of-small-categories/32ACB453B263410CE1643E682D7DE335). Its poset has elements $(F,x)$ with $x\in D_F$, ordered by

$$
(F,x)\le(G,y)\quad\text{when}\quad F\supseteq G\text{ and }r_{FG}(x)\le y.
$$

Take $X$ to be its order complex. For $U_i$ use the induced subcomplex on elements with $i\in F$. Every chain lies in some $U_i$ because the smallest station set in the chain is nonempty. The intersection $U_H$ is empty exactly outside $P$. Otherwise $(F,x)\mapsto r_{FH}(x)$ on its vertices gives a map to $D_H$, natural for all inclusions of intersections. Its section sends $y$ to $(H,y)$. The composite on the intersection poset is pointwise greater than or equal to the identity, hence homotopic to it on order complexes. Explicitly, triangulate each chain times an interval by cutting at successive vertices. Each prism simplex maps to a chain made of an initial segment followed by its upper images.

Apply the cover transfer. This realizes the entire diagram up to the stated commuting equivalences with $\sum_F |F|\,|D_F|$ switches. Finite simplicial complexes and simplicial maps give poset inputs by taking nonempty faces and direct images. The resulting order complexes are barycentric subdivisions. This also realizes independently chosen nonempty finite slice types by using constant maps to chosen points for strict inclusions. The global type then follows from the diagram. Independent prescription of a global type requires more information, as the [three-station classification](face_three.md) illustrates.

## Checks and limits

The [winding generator](../../lab/winding.py) produces the exact restrictions and a sample registered transfer. Run `python -B lab/winding.py 2` for the order-two example or add `--mode moves` to generate a guided motion program. The [independent test](../../lab/test_winding.py) reads back the forbidden sets and solves the three missions by breadth-first search. It also reduces the integral boundary from four-element sets to triples using unit pivots. The three boards have 19 unit pivots in common. The remaining factor is absent, 1 or 2 respectively. Run `python -B lab/test_winding.py` to repeat the calculation and check the projected tours through degree twelve.

For the seven-switch boards an independent enumeration filtered masks 1 through 127 by the forbidden sets, then counted paths by recursively flipping one differing bit toward each goal when legal. Boundary columns used alternating deletions of sorted labels. The ordinary Betti numbers in dimensions zero through three were $(1,0,1,1)$ for Zero and $(1,0,0,0)$ for One over fields of orders 2, 3 and 5. Two agreed with Zero over order 2 and One over orders 3 and 5. Higher ranks vanished. The winding proof gives the integral answer.

The play experiment requires only a keeper who can reject a requested flip. A physical implementation needs a separate check that no unintended cue or incomplete movement reveals a prohibition. The topology uses ideal visible motion. No prototype, force, tolerance or player data are claimed.
