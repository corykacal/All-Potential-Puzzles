# Four loose movers for the space reachable from setup

**Theorem.** Given any finite simplicial complex $K$ with at least one vertex and dimension at most two, there are four connected polyhedral movers in a connected enclosure with an embedded copy of $K$ at positive clearance. Take all configurations reachable from any point of this copy. Their union strongly deformation retracts onto the copy. For connected $K$ one starting point suffices.

This uses the [calibrated hardware theorem](ray_hardware.md#the-hardware-theorem), including its small open box of independent trim offsets and either contact convention. The parts can be chosen rational by choosing rational offsets. Move the loose bodies continuously in space, with simultaneous motions and rotations allowed. Use the corrected pose to recognize a goal, or compare two return motions up to continuous deformation with the start fixed. Reversal resets the puzzle. We count moving bodies without a travel budget. The [six-body theorem](ray_hardware.md#three-movers-per-dimension-with-no-extra-components) also controls the inaccessible part of the captive region.

## The three selectors

Use the four-body interface of the hardware theorem. Color $i$ consists of the $n_i$ faces of size $i$ in $K$, for $i=1,2,3$. Number them in any order starting from one. For face $v$ with number $j$ use
$$
z=(i-1+j/(n_i+1))/3,\qquad
p=((1-z)^2,2z(1-z),z^2),\qquad u_v=p/p_i.
$$
Coordinate $i$ is largest. Any two directions are independent, and any three are independent by the Vandermonde determinant, since the three displayed quadratics form a basis. Body $i$ has translation $q_i=t_i u_v$ or zero. The fourth body has translation $(t_1,t_2,t_3)$ in the unit simplex. Positive weights determine unique face labels from the pose. An empty color stays at zero.

For $i<j$ use the displacement test on $q_i-q_j$ accepting the triangles $\operatorname{conv}(0,u_a,-u_b)$ for $a\subset b$ of those colors, plus all single-color segments from zero. All chains of faces pass. Their masses give a copy of the barycentric subdivision of $K$ since the map is affine on simplices and injective after forgetting zero labels. The finite complex is compact. The only question is what else passes.

## Every extra piece is a spur or an isolated point

Call two positive labels $v,w$ a bad pair if $v\not\subset w$ in increasing color order. They can pass only through an allowed triangle sharing neither endpoint. A single segment or a shared endpoint is excluded by independence of at most three directions. Writing $[a,b,c]=\det(u_a,u_b,u_c)$, the triangle plane forces
$$
t_i/t_j=[a,b,w]/[a,b,v].
$$
Only finitely many positive ratios can occur. At each ratio put $s=t_i+t_j$. First set $s=1$ and solve $t_i u_v-t_j u_w=xu_a-yu_b$. Discard nonpositive coefficients, as zero would again contradict independence. This witness accepts exactly $0<s\le\min(1,1/(x+y))$. Taking the largest such cap at a given ratio gives a single interval.

There is **at most one** face of the remaining color comparable to both endpoints of a bad pair.

* A vertex outside an edge determines the only possible triangle with that edge.
* A vertex outside a triangle cannot lie on any edge of that triangle.
* An edge absent from a triangle shares at most one vertex with it.

Suppose there is exactly one bad pair. If the common neighbor exists, every $s$ up to the cap works by giving that neighbor weight $1-s$. The interval closes at $s=0$ on the neighbor's vertex in the registered copy. At $s=1$ the third label disappears, but the bad pair still fixes the unique possible neighbor, so two such intervals cannot meet there. If no neighbor exists, only $s=1$ is possible, and only if the cap is one.

With at least two bad pairs all weights are positive. Two of their ratios fix all three weights by normalization. There are only finitely many such points. None belongs to the closed intervals above, since the only points of those intervals with a vanishing weight are endpoints and the interiors have exactly one bad pair. The no-neighbor points also lie outside those intervals. Thus the displacement solution set is a finite union of the registered copy, closed spurs with disjoint interiors attached at one end, and separate isolated points. This proves isolation even at a pose with a missing label.

Apply the hardware deformation first. It restricts to the union of the components meeting the registered copy because each point follows a path throughout the deformation. Conversely the continuous retraction sends paths to paths, so no point retracting to an isolated extra pose can have been reached from setup. Now shrink every spur linearly to its attached end, fixing the copy. This second deformation is continuous by finite closed gluing. Together these prove the theorem. This last collapse need not preserve an arbitrary motion cost or a separate raw pose observation.

## One fixed four-mover loop problem

Apply the [finite presentation construction](loose_dimension.md#a-fixed-mechanism-with-an-undecidable-loop-question) to a group with unsolvable word problem. Each generator has a fixed rational polygonal based motion in the registered copy. A word in these motions contracts in the mechanism exactly when it contracts in the original complex, by inclusion and retraction. The image of any contraction stays in the component of the start. Hence there is **one fixed mechanism with four movers** in which deciding contractibility of the supplied return motion is undecidable. This says nothing about the difficulty of deciding whether one seat can reach another.

## An exact test for adding one more selector

Here is an intermediate construction with five movers. Keep the primary directions fixed. Duplicate only the **edge** selector, synchronize it and retest its two incident color pairs using the [independent second directions](ray_hardware.md#rejecting-the-wrong-pair). The same generic choice works with fixed primary directions. For a false edge pairing, the first test permits only the finite list of ratios above. In the second test the true edge direction can still vary independently of both witnesses. The determinant normal of the second witness is not parallel to the edge coordinate axis because the witness edge has coordinate two equal to one. Thus matching any one fixed ratio is a proper linear exclusion on that true edge direction once the other directions are fixed. Exclude all such equalities, triple dependencies and synchronization coincidences as in the six-mover proof.

Every remaining bad pair consists of a vertex outside a triangle. No edge can be comparable to both, so the edge mass must vanish. Conversely, with no edge mass the second selector is at zero and its tests impose no further restriction. Thus **the entire list of remaining extra components** is the list of full-scale hits for forbidden vertex-triangle pairs, one per distinct ratio per pair with cap one. This also gives a sufficient and necessary test for this five-mover construction to retain exactly the registered copy after the hardware retraction.

We tried every permutation within the first and third color lists for the displayed quadratic directions. The edge order has no effect on the surviving exceptions. The [exact checker](../../lab/test_four_bodies.py) gives the following distributions.

| Facets | Orders tried | Extra components and frequency |
| --- | ---: | --- |
| 012 and 023 | 48 | 0, 1 and 2 each occur 16 times |
| 012 and 345 | 1,440 | 3 in every order |
| Boundary of 0123 | 576 | 4 in 216 orders, 5 in 144, 6 in 72, 7 in 96, 8 in 48 |

So reordering these particular rays sometimes removes every extra component and sometimes provably cannot. The [changed mass surface](fewer_selectors.md) resolves the unrestricted full-space question while retaining the primary selectors. Varying directions while keeping the old mass plane is a separate question. A possible alternative is a fifth part that checks different labels at different mass settings. A transition between checks must retain a continuous registered copy. A local exclusion that cuts a spur in two can leave its outer end as another inaccessible component. Neither alternative supplies a general five-mover theorem yet.

## What Lean checks about the extra pieces

[FourSpurs.lean](../../proofs/FourSpurs.lean) assumes finite local ratio and cap tables. Within that model `sole_neighbor` verifies the vertex, edge and triangle incidence argument, `two_planes` gives uniqueness of normalized weights and `cap_iff` selects the largest cap. The theorems `spur_locus`, `arm_overlap` and `outside_arms` handle intervals and vanishing masses. The classification `decomposition_iff` gives the registered cases, finite list of arms and separate finite list of extra cases. The corollary `five_iff` assumes the edge selector rules out both edge mismatches.

Run **python -B lab/check_station.py**. The determinant construction of the tables, topology of the physical pose space and continuity of the deformations remain external.

## Check the exceptions

Run [the exact enumeration](../../lab/test_four_bodies.py) with **python -B lab/test_four_bodies.py**. Use lexicographic order within each color. The counts are for the exact displacement tests before opening the clearances.

| Facets | Spurs | Isolated extras |
| --- | ---: | ---: |
| 012 | 4 | 0 |
| 012 and 023 | 22 | 57 |
| 012 and 345 | 8 | 182 |
| 01, 12 and 02 | 0 | 2 |
| Boundary of 0123 | 84 | 444 |

Even the circle example shows why counting all captive components would overstate this proof. These are exact arithmetic checks of the classification. Hardware geometry, the topology argument and the reduction to the word problem remain mathematical arguments outside Lean. There is no optimality or priority claim and no fabrication or player test.
