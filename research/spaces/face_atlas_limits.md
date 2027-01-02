# How many stations does an atlas need?

A puzzle with **five stations** can have the homotopy type of a circle while all ten pairwise missions have independently specified spaces of monotone solutions. Four stations cannot guarantee even one such loop. Five can retain two independent loops, six can retain four and seven can retain eight.

This note gives the exact station count for any connected graph as the requested global type. The limits concern [the face atlas](face_atlas.md), where every visible switch belongs to exactly one station. A switch outside all stations could carry information invisible to every pair. The proof uses that there is no such switch.

## What is being minimized

Let $K$ be a finite simplicial complex with all edges. Partition its vertices into $m\ge2$ nonempty groups $V_i$, each a face. A station has exactly its own switches on. All distances between legal visible states are Hamming distances. The space of all configurations has type $|K|$. Write $K_{ij}=K[V_i\cup V_j]$ and let $L_{ij}$ denote the [equal-weight slice](face_path_space.md) of this pair, which gives its monotone path space up to homotopy. Reversing a path exchanges its endpoints, so targets are given on unordered pairs. Every slice is nonempty.

Call a global type $T$ **universal at $m$ stations** if every assignment of nonempty finite simplicial homotopy types to the pairs can be realized with $|K|\simeq T$. Group sizes may grow with the assignment. We minimize the number of stations. With two stations one can prescribe a single mission, but the whole space is then forced to be its suspension. With three, the atlas already permits arbitrary missions on a contractible whole. The [three-station classification](face_three.md) gives the other possibilities at three.

## What the pair slices force

Let $P$ be the simplicial image of $K$ under the map sending each switch to its station label. A triple $ijk$ is a face of $P$ precisely when a legal selection meets all three groups. Every edge of $P$ exists. The map $p:|K|\to|P|$ sums weights within each group. The complex $P$ is determined by the actual board and need not be a particular drawing or triangulation chosen to represent $T$.

**Suspension.** For each pair, $|K_{ij}|\simeq\Sigma L_{ij}$, using the unreduced suspension. Split at equal weight. The closed half with at least half the weight on $i$ retracts to $\Delta V_i$ by normalizing the $i$ weights and interpolating toward them. No support grows. The other half retracts to $\Delta V_j$. The halves intersect in $L_{ij}$. After subdivision these are subcomplexes. Gluing two contractible complexes along a common subcomplex gives its suspension up to homotopy. For example, collapse one half to a point, then identify the resulting quotient of the other half with its mapping cone up to homotopy. The standard facts used here are in [Hatcher, *Algebraic Topology*, §§0, 2.1](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=24).

**Fundamental group.** If all $L_{ij}$ are connected, $p$ induces an isomorphism

$$
\pi_1(|K|)\ \cong\ \pi_1(|P|).
$$

Indeed, each $K_{ij}$ is simply connected by the suspension description. Choose one representative $c_i$ per station. In an edge loop based at a representative, insert detours from each vertex to its representative and back. Each resulting segment from $c_i$ to $c_j$ can be replaced relative to its endpoints by the direct edge, or by a constant if the labels agree. This uses only a single pair or one simplex. A triangle in $P$ lifts to an actual triangle, possibly on different representatives. Inserting the same detours around it proves that the corresponding three representative edges bound a null-homotopic loop. Therefore the representative edge map respects all edge-path relations and is inverse to $p_*$.

In particular over any field $\mathbb F$,

$$
\beta_1(K;\mathbb F)=\binom{m-1}{2}
 -\operatorname{rank}_{\mathbb F}\{\partial[ijk]:ijk\in P\}.
$$

The complete graph has the indicated cycle rank. Only the triangle boundaries impose relations in degree one. Connectedness matters. With two stations and a two-point slice the actual space is a circle although its image is an interval.

**Uncovered edges.** If $ij$ belongs to no triangle of $P$, then in every degree $d\ge1$ there is an injection

$$
\widetilde H_{d-1}(L_{ij};\mathbb Z)
\ \cong\ H_d(K_{ij};\mathbb Z)
\ \hookrightarrow\ \ker p_* .
$$

To see this, take the union of $K_{ij}$ with the subcomplex of faces missing $i$ or missing $j$. The intersection is exactly the disjoint union of their two pure simplices, whose positive homology vanishes. Mayer–Vietoris gives injectivity. The whole pair projects to an interval. The proof works over a field too and allows disconnected slices.

## A fixed anchor presentation

Suppose a complete-graph anchor complex $W$ is specified, $P=W$, and selecting the representatives defines a simplicial section $W\hookrightarrow K$. Require $|K|\simeq |W|$. Then a particular list of missions is realizable **if and only if every pair with nonzero reduced integral homology lies in a triangle of $W$**.

The section makes $p_*$ split surjective. Since source and target have isomorphic finitely generated homology, its kernel is zero. The uncovered-edge injection proves necessity. For sufficiency use the ordinary atlas cones wherever a covering triangle exists. On an uncovered pair, use just the prescribed pair construction without a cone. Its slice is acyclic and nonempty. Its suspension is simply connected and acyclic, hence contractible by the [Hurewicz and Whitehead theorems](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=376). Its intersection with everything else is the base pair, also contractible by the same suspension argument applied to the two axes. The base inclusion is a homotopy equivalence of subcomplexes, so this pair retracts onto its base relative to the intersection. Doing this for all uncovered pairs leaves the usual collapse to $W$.

Thus in this fixed presentation triangle coverage is required for universal choice. A different presentation of the same global type can change the answer. For example on five labels the complete graph with only the four filled triangles $123,124,134,235$ does not cover edge $45$. It has the type of a graph of rank two, as one sees by peeling off triangles along edges $25,23,24,34$ in that order. The four triangles $123,124,125,345$ cover every edge and also give rank two. Only the latter of these two presentations supports arbitrary choices under the section requirement.

## A sharp loop bound without prescribing a presentation

For $m\ge3$ put

$$
C(m)=\left\lceil\frac{m\lfloor m/2\rfloor}{3}\right\rceil,\qquad
R(m)=\binom{m-1}{2}-C(m).
$$

**Theorem.** If a connected finite type $T$ is universal at $m$ stations, then $\beta_1(T;\mathbb F)\le R(m)$ over every field. For a connected graph $T$ of cycle rank $r$, the condition $r\le R(m)$ is also sufficient. Its minimum station count is therefore

$$
\min\{m\ge3:R(m)\ge r\}.
$$

| Stations $m$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum covering triples $C(m)$ | 1 | 3 | 4 | 6 | 7 | 11 | 12 | 17 |
| Maximum universal graph rank $R(m)$ | 0 | 0 | 2 | 4 | 8 | 10 | 16 | 19 |

**Necessity.** Demand a wedge of $\beta_2(T;\mathbb F)+1$ circles on every pair. The uncovered-edge injection forces triangle coverage throughout the actual image $P$. All slices are connected, so the fundamental-group formula applies. Choose a basis from the triangle boundaries. The chosen triangles still cover every edge, since a coordinate absent from the basis is absent from its span. Each vertex needs at least $\lceil(m-1)/2\rceil$ incident triangles to cover its edges. Summing over vertices and dividing by three gives at least $C(m)$ basis elements. This proves the bound without any section assumption.

This argument forces a covered presentation of the **fundamental group** for this choice of missions. It does not identify the full homotopy type of $P$ with $T$. The [three-station result](face_three.md) gives a sphere as a global type even though the projected triangle is contractible.

**Attaining the maximum.** [Fort and Hedlund, *Minimal coverings of pairs by triples*, Theorem 1](https://msp.org/pjm/1958/8-4/pjm-v8-n4-p08-p.pdf#page=4) prove that $C(m)$ triples suffice. Fill exactly these triangles on the complete graph. Every triangle has a private edge belonging to no other triangle, or it could be omitted. Collapse each triangle along one such edge. The remaining connected graph $H$ has rank $R(m)$. Apply the atlas to the covered complex **before** collapsing it.

**Attaining every smaller rank.** A useful operation adds a triangle whose three edges are still in $H$, then deletes any one of those edges from $H$. Repeat as desired. In the final anchor complex keep all original edges and add the selected triangles. First collapse the original cover along its chosen private edges, which the new triangles never use. Then collapse the added triangles in selection order, since later triangles avoid each earlier deleted edge. The resulting graph loses exactly one unit of rank per added triangle.

* For odd $m$, $3C(m)-\binom m2$ is zero or two. The number of incidences of triangles with edges covered more than once is at most twice that excess, hence at most four. Choose a vertex $a$ which is never opposite a multiply covered edge. Such a vertex exists for $m\ge5$, and at $m=3$ any vertex works. In each original triangle through $a$ choose the opposite private edge for deletion. Then $H$ retains the full star at $a$. Every remaining nonstar edge can be eliminated using a triangle through $a$. This realizes every rank down to zero.
* For even $m$, all ranks up to $R(m-1)$ are already available. Duplicate one anchor in the smaller covered complex, allowing a face whenever its projection was a face. The duplicate is dominated by the original and collapses away. Every edge remains covered, including the two copies of the one anchor together with any neighbor.
* At $m=4$ this suffices. At $m=6$ take $123,124,345,346,561,562$ and delete private edges $13,14,35,36,51,52$ respectively. The remaining triangle of edges $246$ allows one additional step, giving the missing rank three.
* For $m=2t\ge8$, put $e=R(m)-R(m-1)-1$. The graph $H$ starts with $R(m)+m-1$ edges. After $e$ deletions its edge count would be $R(m-1)+m$, which exceeds or equals $t^2$ because the difference is $\lfloor(t-2)(t-4)/3\rfloor$. Before each required deletion there are strictly more than $t^2$ edges, so a triangle exists. Indeed in a triangle-free graph on $2t$ vertices the endpoint degrees of each edge sum to at most $2t$. Summation gives $\sum_v d_v^2\le2t|E|$, while Cauchy–Schwarz gives $(2|E|)^2\le2t\sum_v d_v^2$. Hence $|E|\le t^2$. All required steps are possible.

This completes the graph result. For a concrete five-station circle use $123,124,125,345$ and add $134$. The first four collapse along $23,24,25,35$ and the last along $34$. Exactly one cycle survives. On two stations the suspension changes when the mission varies, so no fixed global type is universal there.

## A finite upper bound for arbitrary connected types

No fixed $m$ works for all global types, by the loop bound. For a connected complex on $n\ge2$ vertices there is always a covered presentation with at most $n+\lceil n/2\rceil$ stations. While the graph is incomplete, insert a missing edge at distance two and its triangle through a common neighbor. Each step is an elementary expansion.

Cover the complete graph by $\lceil n/2\rceil$ spanning trees. For $n=2r$ use the [Walecki construction](https://www.researchgate.net/publication/267666953_The_wonderful_Walecki_construction). Modulo $2r$, translate the path

$$
0,-1,1,-2,2,\ldots,-(r-1),r-1,r
$$

by $i=0,\ldots,r-1$. For $r=1$ take just $0,1$. Consecutive labels in translate $i$ sum to $2i-1$ or $2i$ modulo $2r$. The paths have disjoint edge sets and together contain $r(2r-1)$ edges, covering all pairs. For odd $n$ use $n+1$ labels, delete the extra label and extend each remaining forest to a spanning tree.

Cone each tree from a fresh vertex. Each cone collapses relative to its tree by removing a leaf's edge to the apex with its triangle, then continuing down to one last apex edge and the apex. All old edges and all edges from a new vertex to an old vertex are now covered. Insert each missing apex pair with a triangle through an old vertex, another elementary expansion. This proves the bound. If only a few edges needed coverage initially, one may instead duplicate the vertices of a vertex cover of those edges, allowing exactly the faces with legal projections. Each duplicate collapses onto its original and completes triangles on all incident edges. Further duplications allow any larger station count. A one-vertex type already works at three.

## Exact collapse count for the standard generator

Let $f(D)$ count the nonempty simplices of $D$. Let station $i$ have size $s_i$ and let $v_{ij}$ count the actual target vertices used in the target row of [the generator](../../lab/face_atlas.py). For the standard construction with a cone on every pair and a bridge from one target vertex to the axes, the number of elementary simplicial collapses back to the distinguished copy of $W$ is

$$
M=\sum_{F\in W}\sum_{i\in F}(2^{s_i-1}-1)
 +\sum_{i<j}\bigl[f(L_{ij})+1+
 2((s_i-1)(s_j-1)-v_{ij})\bigr].
$$

Here $L_{ij}$ means the input simplicial complex, before adding any axes or leaves. The board has $f(W)+2M$ nonempty visible states.

Each pair adds one mixed face for every nonempty target face, one for its bridge and two for each leftover interior grid point, namely its cross edge and its leaf triangle. Each of these new faces $\sigma$ has a partner $\sigma\cup\{c_k\}$ at the chosen third anchor. It contains noncontrols of exactly its two colors, so another cone cannot supply a competing coface. Remove these pairs in descending order of $|\sigma|$. The unexpanded base remains. For each support $F$ and expanded station $i$, pair a nonempty subset of $V_i\setminus\{c_i\}$ with that subset plus $c_i$, keeping the other representatives. Again process the lower faces in decreasing size. This gives the first sum and leaves exactly $W$. These are actual elementary collapses and certify simple homotopy equivalence.

For the three-station example with size seven and six vertices and five edges per target, $M=12\cdot63+3\cdot72=972$. The board has $7+2M=1,951$ visible states. The count concerns the simplicial board before any hidden sliders are introduced.

## Independent small check

Enumerate all triangle subsets of a complete graph. Retain those covering every edge. Encode each boundary by three set bits in the edge basis, eliminate over $\mathbb F_2$, and subtract the resulting rank from $\binom{m-1}{2}$. An in-memory enumeration gave the following counts. Higher faces cannot change this calculation.

| Stations | Triangle subsets | Covering subsets | Covering subsets by first Betti number, starting at zero |
|---:|---:|---:|---|
| 3 | 2 | 1 | 1 |
| 4 | 16 | 5 | 5 |
| 5 | 1,024 | 388 | 291, 87, 10 |
| 6 | 1,048,576 | 477,965 | 358,873, 97,947, 19,150, 1,965, 30 |

These counts check the projected rank bound. The collapse constructions supply the stronger graph homotopy conclusion. The general minimum for higher-dimensional global types remains open here.
