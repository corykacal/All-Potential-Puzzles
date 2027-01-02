# What the station atlas inherits, and how many stations a surface needs

The [atlas](face_atlas.md) asks for one reversible puzzle with a prescribed global type and an independently chosen space of optimal plays for **every unordered pair** of stations. All switches belong to stations, every pair of switches works, and a shortest play changes only the differing switches. This review separates four questions.

1. [Which earlier universality results prescribe a motion space?](#one-motion-space-and-many-endpoints)
2. [How much follows from covers and homotopy colimits?](#an-abstract-construction-without-switches)
3. [Which restrictions come from cubical state complexes?](#a-local-obstruction-to-independent-moves)
4. [How many stations are necessary?](#a-group-bound-and-an-exact-surface-answer)

The final section derives an exact answer for every closed connected surface. The [cover transfer](atlas_cover.md) gives the complementary construction and a seven-switch example where a map between slices carries information invisible in their individual homotopy types.

## One motion space and many endpoints

* [Gaucher, introduction](https://arxiv.org/pdf/0710.3553#page=2) describes a globe with an execution through each point of a space $Z$, up to increasing reparametrization. Its underlying space is the unreduced suspension of $Z$. This is a direct abstract precedent for the two-station relationship.
* [Ziemiański, Propositions 5.3 and 5.6](https://arxiv.org/pdf/1502.04498#page=9) computes a directed path space from the past link under hypotheses on predecessor spaces, and realizes arbitrary finite simplicial homotopy types by directed paths between chosen corners of a cubical complex. The later PV-program statement, Theorem 5.9, concerns a connected component. The corner construction already suffices for a one-pair universality comparison.
* [Dochtermann, Theorem 1.1](https://arxiv.org/pdf/math/0702471#page=1) obtains every finite simplicial homotopy type as a graph Hom complex for a fixed connected source with an edge and a suitably chosen reflexive target. Like a station slice, a Hom cell is a product of simplices. But in the two-vertex source case, if every cross choice between two lists is valid then their entire product is a cell. The station model can forbid three or more switches together even when every pair works. The same list of allowed pairs can produce different slice topologies.
* [Raussen](https://arxiv.org/abs/1812.09507), [Ziemiański](https://arxiv.org/abs/1805.05061) and [Dubut, Goubault and Goubault-Larrecq](https://jeremydubut.com/papers/icalp15.pdf) organize families of directed path or trace spaces, including comparisons under extensions in a common directed structure. Atlas orientations depend on the mission. An optimal route via a third station turns its coordinates on and off and ceases to be monotone for the direct mission. Reversing an entire mission identifies its two directions. Compare the [timing review](face_trade_prior.md#varying-the-start-and-finish).

These results already supply strong universality and comparison principles. An additional requirement here is a single set of physical selection rules that realizes all the specified pairs and preserves a chosen global type.

## An abstract construction without switches

The ambient space of a cover can be studied through its intersections and their inclusion maps. [Bauer, Kerber, Roll and Rolle, Theorem 5.9](https://arxiv.org/pdf/2203.03571#page=32) distinguishes the equivalence from the cover blowup to the underlying space from the additional good-cover hypotheses for equivalence to the nerve. The finite closed subcomplex case is sufficient here. [Thomason's homotopy colimit theorem](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/homotopy-colimits-in-the-category-of-small-categories/32ACB453B263410CE1643E682D7DE335) supplies the category construction behind the finite-poset version of the [cover transfer](atlas_cover.md#prescribing-the-maps-as-well-as-the-spaces).

Here is an explicit consequence of the standard construction. It explains why arbitrary pair types on a fixed covered anchor are plausible even before choosing any switch mechanism. Let $W$ contain every edge with each in a triangle. Give each edge $e$ a nonempty finite simplicial target $L_e$ with a marked vertex. Assign the edge to one incident triangle. Use a diagram with maps from larger faces to smaller ones.

* Over each vertex and each face of dimension at least three put a point.
* Over each edge put $L_e$.
* Over a triangle take the wedge of the targets assigned to it, identifying their marked points. An empty wedge is a point. Project to each assigned edge by retaining its summand and sending the others to its marked point. For any other incident edge use the constant marked map.
* All remaining strict face maps are constant to the marked point. They compose exactly.

Write $D_F$ for the space over a face $F$. Take the disjoint union of $D_F\times\Delta^F$ and identify boundary points by the prescribed face maps. This is the usual homotopy colimit model on the reverse face poset. Subdividing the simplex factors barycentrically displays the chain model, with the space for the largest face of each chain. Marked points supply an embedded copy of $W$.

For each edge $e$ assigned to triangle $\tau$ there is one block $L_e\times\Delta^\tau$. Its free side over $e$ includes the whole edge space. Over the other two sides $J$, the entire fiber of this summand is sent to the marked point. The subcomplex

$$
(L_e\times J)\ \cup\ (\{*\}\times\Delta^\tau)
$$

is a strong deformation retract of the block. Indeed the triangle collapses onto $J$, giving a homotopy equivalence of the inclusion, and a subcomplex inclusion has the homotopy extension property. The deformation relative to this subcomplex descends through the identifications. The blocks intersect away from their own interiors only at fixed points of these deformations, apart from the free sides already included in each block. Thus the total space retracts to $W$.

The open sets where station weights are positive cover this realization. An intersection indexed by $F$ retracts onto $D_F$ by interpolating the weights to the barycenter of $F$ and applying the face maps when weights vanish. This is well-defined on the quotient because the maps compose. Hence the required pair types are already attainable at the level of abstract covers. The [direct atlas](face_atlas.md#simultaneous-realization-theorem) adds explicit equal station sizes, full compatibility, an elementary collapse sequence and a shortest-play interpretation. The [three-station result](face_three.md) also answers the converse question about which global types work when the station count is fixed.

**A useful check.** For any station board let $N_F$ be its equal-weight slice on precisely the groups in $F$. The closed maximal-weight regions in the [transfer theorem](atlas_cover.md#covers-and-station-puzzles-in-both-directions) give

$$
\chi(K)=\sum_{\emptyset\ne F}(-1)^{|F|-1}\chi(N_F).
$$

This is ordinary inclusion-exclusion on the common subdivision. Empty slices contribute zero. A proposed list of all slice types that violates this equation is impossible. Equality is insufficient. The [seven-switch example](atlas_cover.md#what-the-third-station-changes) fixes all the terms, yet changing a projection degree changes integral homology.

## A local obstruction to independent moves

Restoring the empty position gives a downward-closed family of binary strings, a [daisy cube in the terminology of Klavžar and Mollard](https://www.sciencedirect.com/science/article/pii/S0195669818300325). Removing that position retains an isometric hypercube embedding here because all pairs of switches are compatible. This property alone says nothing about nonpositive curvature.

In the state-complex framework of [Ghrist and Peterson](https://doi.org/10.1016/j.aam.2005.08.009), simultaneous local moves are governed by independence. See also [Ardila, Baker and Yatchak, Theorems 2.12 and 2.18](https://arxiv.org/pdf/1211.1442#page=6) for the flag-link condition and local nonpositive curvature of those state complexes. The full visible cubes on a face board supply a quick diagnostic. At an allowed position with exactly three switches on, consider the three possible removals. Every pair of removals spans a square. All three together would span a cube containing the forbidden empty position. Consequently the link contains three mutually adjacent directions with no filling triangle. It fails the flag condition even on boards whose total space is contractible.

For a mechanism designer this is a local test. A compiler that makes every pair of simultaneous removals independent and closes pairwise independence under arbitrary finite sets introduces a forbidden simultaneous move. A shared interlock, a higher-order constraint or a finer state model can change this conclusion. The obstruction concerns the actual visible cube structure. A homotopy-equivalent space can have a different cubulation.

## A group bound and an exact surface answer

Let $a(T)$ be the least station count at which **every** list of nonempty pair mission types is realizable with fixed global homotopy type $T$. Sizes may depend on the list. Write $\mathrm{ct}(T)$ for the least number of vertices in a finite simplicial model of $T$, the covering type. Let $\mathrm{KW}(G)$ denote the least number of vertices of a finite complex of dimension at most two with fundamental group $G$. See [Karoubi and Weibel, Proposition 2.1 and Theorem 2.5](https://webusers.imj-prg.fr/~max.karoubi/Publications/97.pdf#page=4) and [Babenko and Moulla, Theorem 1.2](https://ems.press/content/serial-article-files/47666#page=3).

**Group bound.** Every connected finite type satisfies

$$
a(T)\ge \max\{3,\mathrm{KW}(\pi_1T)\}.
$$

Two stations force the global suspension to vary with the sole mission. For larger counts demand connected missions on every pair. By the [station projection argument](face_atlas_limits.md#what-the-pair-slices-force) the actual image on station labels has the same fundamental group as $T$. Its two-skeleton retains that group. The logic uses just one prescribed assignment and places no restriction on station sizes.

**When the group has no free cyclic factor.** Suppose $G=\pi_1T$ is nontrivial and cannot be written $H*\mathbb Z$. Then

$$
\mathrm{KW}(G)\le a(T)\le\mathrm{ct}(T).
$$

Take a vertex-minimal simplicial model of $T$. An edge in no triangle cannot be a bridge. Contracting a bridge identifies the endpoints of two otherwise disjoint components and preserves homotopy type with one fewer vertex. If such an edge is not a bridge, choose a spanning tree avoiding it. Its generator in the edge presentation occurs in no triangular relator, splitting off a free cyclic factor. Thus every edge is covered. Complete the graph by adding missing distance-two edges with their triangles, each an elementary expansion. Apply the atlas on those same vertices. The argument also works for a vertex-minimal model of the group. In particular, **if one prescribes only this group and may choose the global type**, the exact minimum over such types is $\mathrm{KW}(G)$.

Free groups illustrate the need for the hypothesis. [Karoubi and Weibel, Proposition 4.1](https://webusers.imj-prg.fr/~max.karoubi/Publications/97.pdf#page=7) allows a graph of rank up to $\binom{m-1}{2}$ on $m$ vertices. Universality also forces triangle coverage for suitable missions, which reduces that maximum by the minimum number of triples covering all pairs, as shown in the [station limits](face_atlas_limits.md#a-sharp-loop-bound-without-prescribing-a-presentation).

### Closed connected surfaces

For a closed connected surface $S$ other than the sphere put

$$
r(S)=\left\lceil\frac{7+\sqrt{49-24\chi(S)}}{2}\right\rceil.
$$

The exact station number $a(S)$ is $r(S)$ except on the nonorientable surfaces of genera two and three, where it is $r(S)+1$. For the sphere $a(S^2)=3$ by the [double suspension theorem](face_three.md#exactly-which-global-types-work-at-three-stations).

| Global type | Stations | Reason for the count |
|---|---:|---|
| Sphere | 3 | Double suspension of two points |
| Real projective plane | 6 | $r=6$ |
| Torus | 7 | $r=7$ |
| Klein bottle | 8 | $r=7$ with one additional vertex |
| Nonorientable genus three | 9 | $r=8$ with one additional vertex |
| Orientable genus two | 9 | A nine-vertex homotopy model exists despite the ten-vertex triangulation minimum |

**Sources and proof.** [Babenko and Moulla, pp. 200–201](https://ems.press/content/serial-article-files/47666#page=5) report the surface-group values. [Borghini and Minian, Theorems 1.1–1.2 and Propositions 3.2, 3.4](https://mate.dm.uba.ar/~gminian/covtype_surf_finalversion.pdf#page=2) give the surface covering types, including the exceptional nine-vertex model. For the upper bound take the indicated triangulations or the model of Proposition 3.4. Every edge is in a triangle, including the edges remaining after the vertex identification in that proposition. Complete missing edges as above.

For clarity, the lower bound really needs the **group** statement since the projected board may have other higher homotopy. Here is how to pass from the group to the argument in the surface paper. Let $Y$ be a connected finite two-complex with the surface group, taking a simplicial model. Send a spanning tree to a base point, map the other edges to loops giving the chosen isomorphism and extend over every triangle by its relator. The resulting map $f:Y\to S$ induces an isomorphism on first homology over $\mathbb F_2$. By mod-two Poincaré duality some pair of degree-one classes on the nonspherical surface has nonzero product. To see that its pullback also survives, map the surface back to $Y$ by the inverse group presentation in the same way. The composite on $S$ induces the identity on first cohomology and hence fixes their product. Therefore $f_*$ is onto on second homology.

If second homology has dimension greater than one, choose a nonzero two-cycle in the kernel of $f_*$. Delete one triangle in its support, keeping the boundary. The other triangles in the cycle already bound that boundary, so first homology is unchanged. Adding the kernel cycle to a chosen lift of the surface class when necessary keeps a lift avoiding the deleted triangle. Iteration gives a subcomplex mapping to $S$ by a mod-two homology isomorphism. This is the deletion argument of [Borghini and Minian, Proposition 2.7](https://mate.dm.uba.ar/~gminian/covtype_surf_finalversion.pdf#page=5) applied to the map $f$.

Now the retained complex has the same Euler characteristic and the nondegenerate degree-one cup pairing used in their Corollary 2.5. That gives $r(S)$. For the two exceptional nonorientable surfaces, their Proposition 3.2 starts its counting argument with exactly such a homology isomorphism and excludes equality. This proves the needed group lower bounds. Their Proposition 3.1 also records the component count for mod-two top cycles in a pure triangle complex with two triangles per edge, used in the [pairwise timing example](face_trade_prior.md#a-pairwise-example-with-constant-degrees).

These are deductions in the ideal station model. The literature establishes the ingredients cited here. No historical priority, minimum physical part count or printed performance follows.
