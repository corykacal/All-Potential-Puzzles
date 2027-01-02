# What one-dimensional guides cannot build

Four scalar sliders can produce a torus of legal configurations. No number of them can produce a sphere of dimension two, or even a Klein bottle, up to homotopy. The distinction is whether each **body** follows a one-dimensional track. A plate with two independent translation coordinates already lies outside this theorem.

## Model and consequences

Take a finite product $P=\prod_{i=1}^n G_i$ of finite graphs. Each coordinate describes a whole body's pose, including any orientation prescribed by its track. Intervals, circles, branched tracks and isolated settings are allowed. The legal subspace $X\subseteq P$ is defined by arbitrary unary and pairwise constraints. Explicitly, membership requires $p_I(x)\in R_I$ for each projection onto one or two coordinates. This covers collisions of any pair of rigid bodies, static obstacles, simultaneous motion and arbitrary choices of whether contact is legal.

Start and end are full configurations. Moves are continuous paths in $X$. The question is which families of paths and loops can deform into one another. No price, speed restriction or quotient identifying hidden poses is imposed.

**Obstructions.** If $X$ has the homotopy type of a connected finite complex, then

* all its homotopy groups above dimension one vanish,
* its fundamental group is a virtual retract of a finitely generated right-angled Artin group, and
* a subgroup $\mathbb Z^m$ in its fundamental group requires $2m\le n+c$, where $c$ counts the tracks containing a cycle.

A virtual retract means the subgroup is a retract of a finite-index subgroup. The same conclusions hold for a finite connected complex $Y$ whenever there are maps $Y\to X\to Y$ whose composite is homotopic to the identity. Even a hidden mechanism with a continuous encoding and decoding of that strength must pass these tests.

In particular $m$ independent commuting loops generating $\mathbb Z^m$ require **at least $2m$ interval sliders**. The bound is attained. The sphere obstruction comes from higher homotopy. The Klein bottle and the closed nonorientable surface of genus three are aspherical, but their groups cannot even embed in a right-angled Artin group by [Crisp and Wiest, Theorem 3](https://arxiv.org/pdf/math/0303217#page=10).

## A sharp change with one planar mover

Take two solid axis-aligned unit cubes. Let their centers be $(u,v,0)$ and $(0,0,-w)$ with $u,v,w$ in $[-1,1]$. Permit touching. Their interiors overlap exactly when all three absolute values are strictly below one. The legal configurations are exactly the boundary of the parameter cube, a two-sphere. Shrinking both cubes to side $1-\eta$, with $0<\eta<1$, gives the thick shell $\max(|u|,|v|,|w|)\ge1-\eta$. Radially expanding each ray to the outer boundary gives a strong deformation retraction, also with strict clearance. In the strict case the inner equality is omitted.

One two-coordinate mover thus suffices to escape the higher homotopy obstruction. Two moving bodies are minimal here among systems with interval or planar rectangular guides and arbitrary static obstacles. If a sphere were a homotopy retract of a subset of a rectangle, extend its decoding map from the compact encoded image to a planar neighborhood. The composite through that open set would act trivially on second homology since open planar sets have zero second homology. Compare the [dimension obstruction](track_dimension.md), where the required allowed shell is *inside* a larger working box. Here the guide stops supply the exterior boundary.

## Relation to earlier coordination theorems

[Ghrist and LaValle, Definitions 2.1 and 2.4, Assumption 2.2](https://lavalle.pl/papers/GhrLav06.pdf#page=3) study this product-of-graphs model with open collision obstacles and collared piecewise real-analytic boundary. Their [Theorem 4.4](https://lavalle.pl/papers/GhrLav06.pdf#page=9) states nonpositive curvature for cylindrical coordination spaces and gives the key flag-link argument for inner cubical approximations. [Ghrist and Peterson, Proposition 5.9](https://www2.math.upenn.edu/~ghrist/preprints/statecpx.pdf#page=18) prove specialness for discrete state complexes. [Crisp and Wiest, Theorem 2](https://arxiv.org/pdf/math/0303217#page=9) label graph configuration moves by edges to obtain an embedding theorem for graph braid groups.

Here we use **outer** approximations of a compact test image and extend only a chosen observation. This avoids any assertion about convergence of intrinsic distances. It also handles singular exact-contact poses, open clearance rules and mixed boundary conventions. The [crossbar retraction](crossbar_retract.md) gives a stronger explicit deformation for its particular grid hypotheses. No such deformation is assumed here. Priority of the refinements below is unverified.

## Factoring a compact experiment

For a compact space $K$, a metric absolute neighborhood retract $Y$ and maps

$$K\xrightarrow{f} X\xrightarrow{h}Y,$$

the composite factors **exactly** through a finite cube complex $C$ of the kind described below. Finite polyhedra are examples of such targets. We use the extension property that a map from a closed subset of a metric space into $Y$ extends to some open neighborhood of that subset.

Let $A=f(K)$. Form the compact set

$$B=\bigcap_{1\le |I|\le2}p_I^{-1}(p_I(A)).$$

Then $A\subseteq B\subseteq X$. The second inclusion uses exactly the arity restriction. A different point of $A$ may certify each projection. Extend $h|_B$ to a map on a neighborhood $U$ of $B$ in $P$.

Subdivide the graphs into simplicial edges with mesh tending to zero. For each $I$ replace $p_I(A)$ by the union of all closed product cells meeting it, including their faces. Intersect the inverse images of these replacements to obtain a finite cubical subcomplex $C$ of the product. It contains $A$ and eventually lies inside $U$. Otherwise a convergent subsequence of counterexamples outside $U$ would limit to a point with each projection in its compact set $p_I(A)$, hence in $B$. Restrict the extension to $C$ and use $f$ with codomain $C$. This proves the claimed factorization. In general $C$ itself may contain illegal poses.

## Labels, commuting moves and a finite cover

Give each subdivided graph edge an orientation and a distinct label including its coordinate. Let $\Gamma$ have these labels as vertices. Join two labels when their coordinates differ and their product rectangle belongs to the allowed two-coordinate subcomplex used to form $C$.

The right-angled Artin group $A_\Gamma$ has one generator per label and commuting relations on edges of $\Gamma$. Its Salvetti complex $S_\Gamma$ is the union of the coordinate subtori indexed by cliques, all through the common origin. It is aspherical, as follows from its flag links and the cubical curvature criterion in [Crisp and Wiest, Theorem 1](https://arxiv.org/pdf/math/0303217#page=5).

Map each edge of $C$ to its oriented generator loop and each cube to the corresponding torus cube. At a vertex each label occurs at most once. A collection of incident directions with pairwise commuting labels spans a cube. In fact their moving pairs are allowed by the definition of $\Gamma$, each moving coordinate with each stationary one is allowed by the incident edge, and all stationary pairs are allowed at the vertex. This is precisely the full-link condition for a cubical local isometry.

For clarity, there is a direct instance of [canonical completion and retraction, Wise, Theorem 3.3](https://escholarship.mcgill.ca/downloads/5q47rt62r?locale=en#page=7). Work in one connected component of $C$. Each generator permutes its vertices by swapping the ends of every edge with that label and fixing the remaining vertices. For commuting labels these permutations commute. Where both moves exist there is a square. Where one is missing it stays missing after the other move, since otherwise the square at the far end would supply the missing edge.

These permutations define a connected cover of $S_\Gamma$ with one sheet per vertex. The labelled map lifts to an embedding of the component, using those vertices and the prescribed orientations. Each cube is determined by its corner and signed labels. Retract the cover onto this copy by mapping every enabled lifted edge to the corresponding edge between its endpoints and every disabled loop to its vertex. On a lifted clique cube the enabled labels stay enabled and the disabled ones stay disabled. Drop the disabled coordinates and map the others onto the corresponding cube, reversing orientations as necessary. The maps agree on faces and fix the embedded copy.

Taking $K=Y$ in the factorization, a homotopy identity on connected $Y$ therefore factors through a retract of an aspherical finite cover. This kills every higher homotopy group of $Y$ and splits the injection on fundamental groups, with basepoint changes along the homotopy. It proves the first two obstructions.

There is a local version for any metric absolute neighborhood retract $X$ even without a finite model. Take $h$ to be the identity of $X$. Every sphere of dimension at least two contracts by factoring its map through $C$. Every finitely presented subgroup of $\pi_1(X)$ embeds in a right-angled Artin group. Indeed map a finite presentation complex to $X$ using the chosen loops and fillings of its relators. The map induces an injection, so its first factor into $C$ must also induce an injection. Now use the embedding of $\pi_1(C)$ into $A_\Gamma$. This gives the rank test below for each $\mathbb Z^m$ subgroup as well.

## Why each independent loop needs two interval axes

For each coordinate erase all other labels in $A_\Gamma$. The result is a homomorphism to the free group on that coordinate's edges, since labels within one coordinate never commute with one another by definition of $\Gamma$. Every loop in $C$ maps trivially under each forest-coordinate projection. Its projected walk in the forest reduces by immediate reversals. Thus the embedded fundamental group lies in the common kernel of these projections.

Give a forest coordinate weight one and a coordinate containing cycles weight two. We show by induction that a finite-rank free abelian subgroup in this common kernel has rank at most half the total weight. The same statement holds for the group on any induced subset of labels, counting only represented coordinates.

For a nontrivial subgroup conjugate it so that some nonidentity element $g$ is cyclically reduced. The common kernel is normal. Partition the support of $g$ into the connected components of its **noncommutation** graph. By the [Servatius centralizer theorem](https://www.sciencedirect.com/science/article/pii/0021869389903190), in the form of [Chen and Heuer, Theorem 3.7](https://lvzhouchen.github.io/papers/gap_for_chains.pdf#page=13), the centralizer is a product of one infinite cyclic factor per component and the Artin group on the common link of the support.

Distinct components cannot use the same coordinate, and the link cannot use any support coordinate. Each component consumes weight at least two. Otherwise it would use just one forest coordinate, and projection onto it would preserve that entire nontrivial factor of $g$, contradicting the kernel condition. If there are $t$ components, projection to the link loses at most $t$ ranks and removes weight at least $2t$. The projected subgroup still satisfies all forest kernels there, since the removed factors use disjoint coordinates. Induction gives the bound, with the empty label set immediate.

## Every commutation graph on a crossbar

Conversely let $\Lambda$ be any graph on $d\ge1$ generators, with $q$ missing edges. Use the [crossbar](crossbar.md) with $d$ horizontal sliders $x_i$ and $d$ vertical sliders $y_i$, all with stations $0,1,2$. Use $d+q$ probes and $d+4q$ studs.

1. At $(x_i,y_i)$ forbid the station pair $(1,1)$.
2. For each missing edge $i<j$ forbid $\{1,2\}\times\{1,2\}$ at $(x_i,y_j)$. The other crossing is unnecessary.

With contact half-width strictly between half and one pitch, the continuous legal space strongly retracts onto its legal grid complex by the [crossbar theorem](crossbar_retract.md#theorem-with-general-collision-shapes). The same holds with the unequal tolerances allowed there. Rule 1 leaves a square boundary $Q_i=\partial[0,2]^2$ per generator. Rule 2 retains exactly $x_i=0$ or $y_j=0$ on each indicated pair. Indeed a product cell with both coordinates sometimes positive has a corner where both are positive.

Inside this complex is the Salvetti space $S_\Lambda$ with each circle represented by $Q_i$ based at the origin. Require the nonbase coordinates to be a clique. To see the inclusion is a homotopy equivalence, parametrize each square by perimeter distance $t\in[0,8]$ from the origin along the bottom edge first. Interpolate linearly from the identity parameter to

$$t\longmapsto\max(0,\min(8,2t-4)).$$

This preserves each of the two zero-coordinate sides throughout and sends both to the origin at the end. Apply it simultaneously on all squares. Rule 2 is preserved, and at the end at least one square of each missing pair is at the origin. The homotopy also preserves $S_\Lambda$ throughout since origins stay fixed. Its endpoint map and inclusion are the required homotopy inverses.

For two generators, omitting rule 2 gives 64 legal stations and a torus. Adding its single crossing excludes $5\cdot5$ stations and leaves 39, with the homotopy type of two circles joined at one point. A player can trace either generator by going around its square from the all-zero start. The two possible orders deform into one another exactly in the torus case. Complete graphs give the sharp $2m$-slider construction for the $m$-torus. Adding $c$ unconstrained circle tracks and possibly one spare interval attains the mixed bound $\lfloor(n+c)/2\rfloor$ too.

**Finite check.** For all 75 labelled graphs on one to four generators the [solver](../../lab/crossbar.py) reaches exactly as many stations as the rule count. Run the following with Python from the repository root. This checks connectivity and addresses only.

~~~python
from itertools import combinations, product
from lab.crossbar import solve

square = [p for p in product(range(3), repeat=2) if p != (1, 1)]
for d in range(1, 5):
    pairs = list(combinations(range(d), 2))
    for flags in product((0, 1), repeat=len(pairs)):
        missing = [p for p, flag in zip(pairs, flags) if flag]
        crossings = [[i, i, [[1, 1]]] for i in range(d)]
        crossings += [[i, j, list(product((1, 2), repeat=2))] for i, j in missing]
        origin = [0] * (2*d)
        board = dict(rows=d, sizes=[3]*(2*d), crossings=crossings,
                     start=origin, goal=origin)
        count = sum(all(p[i][0]*p[j][1] == 0 for i, j in missing)
                    for p in product(square, repeat=d))
        assert solve(board)["reachable"] == count
~~~

The rank bound concerns commuting independent loops. It places no such bound on homology rank alone. The [face construction](../spaces/face_lift.md) uses selectors with two-dimensional freedom, so its full-space universality is compatible with these obstructions. The results here are mathematical arguments for ideal guides. No Lean proof or physical trial is claimed.

[Half as many dimensions as bars](manifold_bars.md) bounds homology instead. By duality N straight bars have no cohomology above degree N/2, and with 2m bars every class in degree m comes from products of m flat rings. [Straight bars](branched_tracks.md) with at most four places can replace every branched or circular track while plays and loops stay the same.
