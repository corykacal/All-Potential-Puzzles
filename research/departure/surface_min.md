# How many loose bodies does a surface reading need?

The old [five-body bound](collar_lift.md) pays for a separate cube to steer the reading while the other parts reset. The small clearances of the original parts already supply coordinates for steering. For some surfaces we can also change the underlying mechanism drastically.

**Theorem.** For every compact connected PL surface $M$, the following numbers of moving polyhedra suffice.

| Surface | Movers |
| --- | ---: |
| Nonempty boundary, including the Möbius band | **1**, optimal |
| Closed orientable, genus at least one | **2** |
| Closed nonorientable, even crosscap number at least six | **2** |
| Any closed surface | **4** |

Use a connected stationary enclosure and connected rigid parts in ordinary three-space, with continuous simultaneous translations and rotations and no contact. Work on the entire path component of an assembled setup. There is a continuous semialgebraic decoder $D$ to $M$, a continuous semialgebraic section $j$, and a strong deformation onto that section with $DH_s=D$. For **every** continuous reading $\gamma:[0,1]\to M$ and **any** prescribed hidden poses over its two endpoints, a continuous physical motion reads $\gamma(t)$ at each original time $t$ between those poses.

Thus start, goal, reset by reversal and any budget on the timed reading transfer. For endpoints *on the section*, applying the deformation pointwise also identifies whole spaces of solutions up to deformation, for arbitrary restrictions on the reading. For other endpoints that deformation can move the endpoints. In the closed cases we get a stronger result about fixed endpoints below. The decoder can use all pose coordinates, and hidden movement has no speed, cost or accuracy bound.

## Extracting controls from the clearance

Here is a useful general fact about the [positive-clearance construction](../universal/loose_path.md#how-to-open-the-mechanism). Let $p$ movers have a compact pose chart with $n=6p$ local Euclidean coordinates. In the small rotation range we can use three Cayley coordinates per rotation, with the identity at zero. Suppose the zero-trim legal set with contact is a compact polyhedron $A$ inside the chart's interior. The mechanisms below meet this assumption because the zero-trim orientations are fixed and the translation constraints are polyhedral.

Fix the positive trim rates. In the chart a continuous nonnegative semialgebraic function $F$ vanishes exactly on $A$, and for small trim $e>0$ the strict legal poses are $F<e$. The chart boundary has a positive minimum, so no legal path can exit. For triangulation, take a large closed coordinate box containing the compact chart in its interior. Extend the same maximum of facet margins to that box, enlarging the world box to contain all the posed parts. Add distance to the compact chart. This leaves the function unchanged inside and strictly positive outside, so all sufficiently small sublevels are unchanged.

Triangulate the box respecting $A$ and any given finite list of subpolyhedra of $A$. By [Shiota, Theorem 2.2(2)](https://arxiv.org/pdf/1002.1508#page=6), in the semialgebraic case, a semialgebraic homeomorphism of the box preserving these simplices setwise makes the function PL by precomposition. Refine so the new function is affine on each simplex. The zero complex is full, since a simplex with all vertices at zero has value zero throughout.

For $e$ below every positive vertex value, the closed sublevel is a PL regular neighborhood of $A$. This is precisely the sublevel construction of [Hudson, Lemma 2.10 and Theorem 2.11](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hudson.pdf#page=62). In a derived subdivision choose the new point of each mixed simplex on level $e$ in its relative interior. Chains starting with a zero vertex lie below or on the level, and chains starting with a positive vertex lie above or on it. Every chain entirely on the level extends down to a zero vertex. The closed sublevel is the resulting derived neighborhood. Its interior is the strict sublevel, since every level point has both higher and lower values arbitrarily near it in its original carrier.

Consequently the strict component has the semialgebraic homeomorphism type of $\operatorname{int}N$, where $N$ is a compact PL $n$-manifold neighborhood collapsing onto the corresponding component of $A$. Components match by collapse, or by normalizing the zero barycentric weights directly. If that component in turn PL collapses to $K$, then $N$ is a regular neighborhood of $K$ as well. This step needs an actual PL collapse, stronger than a homotopy equivalence.

**Splitting lemma.** If $\dim K=d$ and $n\ge m=2d+1$, then
$$
\operatorname{int}N\ \cong\ \operatorname{int}N_0\times(-1,1)^{n-m}
$$
semialgebraically, for a regular neighborhood $N_0$ of a PL copy of $K$ in $\mathbb R^m$.

Project $K$ linearly to $m$ coordinates, injectively on the affine span of every pair of simplices. Each span has dimension at most $2d+1$, so avoiding finitely many rank failures suffices. Complete the projection to a linear change of coordinates. The remaining coordinates of $K$ are now a PL function of the projected ones. Extend that function over the whole base by triangulating a larger box compatibly, setting extra vertex values to zero including on the box boundary, and using zero outside. Subtract the extension in the last coordinates. This ambient PL shear puts $K$ in the first factor.

Take $N_0$ by the same sublevel construction in the first factor, assigning value zero to vertices of a full triangulation of the projected core and one to all other vertices, with threshold $1/2$. Then $N_0\times[-1,1]^{n-m}$ is another regular neighborhood of the same core. It collapses first along the interval factors and then onto the core. Hudson's uniqueness theorem gives the required PL homeomorphism of neighborhoods, hence of interiors. All PL maps here on compact polyhedra are finite and semialgebraic.

On $\operatorname{int}N_0$ normalize the weights of the zero vertices and discard the others. Straight interpolation to that point in each simplex stays strictly below the threshold and preserves the normalized reading. Thus this factor supplies the fiber-preserving deformation assumed by the [local controls construction](collar_lift.md#local-controls-on-an-existing-retraction). Each remaining open interval supplies one independent scalar, reparametrized as needed. Unused coordinates can be contracted to zero at fixed reading or interpolated between prescribed values during a lift.

For any closed surface the [four-mover construction](../universal/four_bodies.md) has a component of $A$ consisting of the surface and finitely many attached intervals. Prune those intervals by elementary collapses. There are $24-5=19$ free scalars, and six suffice. This proves the general closed bound. With two movers the same argument gives $12-5=7$ free scalars, still enough.

## Putting a graph on one part

We use a small extension of the [orientation certificate](../universal/ray_hardware.md#repeated-contacts-fix-the-rotations). The translation of a part at zero trim may range over **any** finite rational polygonal graph in $(-1,1)^3$. For its unary test use the [finite segment construction](../universal/track_dimension.md#a-finite-plan-independent-of-thickness) at thickness zero in place of the common-point test. Use the same working box, rings, masts and enclosure as in the orientation proof.

Indeed the exterior patches still cover the complement by their interiors, so the same piecewise affine error estimate puts each bank displacement within $C\|U-I\|$ of the graph. For $a$ segments use $3a+1$ banks, counting isolated vertices as degenerate segments. Four samples approach the same supporting **affine** line. Differences of the samples cancel its offset, giving exactly the rank-two projection bound of the cited proof. Hence the rotation is forced to be the identity. At upright poses every displacement on the graph is admitted, and all others in the tray are excluded. Extra binary contact fields below use separate banks and leave this unary argument intact.

## One mover for every surface with boundary

Write $M$ as [vertex disks and edge strips](collar_lift.md#two-colors-for-a-surface-with-boundary). Take a PL interval bundle $W$ over $M$ with orientable total space. Concretely, thicken each disk and strip by $[-1,1]$. At each attaching rectangle choose the sign of the interval coordinate so that the two oriented three-dimensional pieces glue with opposite induced boundary orientations. The middle sheet is $M$. This permits one-sided strips.

This $W$ embeds PL in three-space. Put the thickened disks in separate balls with the attaching rectangles exposed. Join paired rectangles by disjoint solid tubes along polygonal arcs in the exterior. The arcs can be taken disjoint by general position, with short perpendicular end segments, then thickened sufficiently thinly after tapering from the rectangles. The required end identifications extend across each tube. Indeed on its boundary the two end maps have consistent orientation by the sign choice, so extend over the intervening annulus by matching boundary subdivisions in cyclic order and triangulating, then cone the boundary map over a ball. The tubes and balls give the prescribed thickening.

Collapse $W$ to the middle sheet, then to the interior spine graph $G$ of $M$. The first collapse works by taking prisms over a triangulation trivializing the bundle on each simplex. In descending base dimension remove each half prism with its outer face, keeping the sides and the middle. The two halves may interchange on overlaps. The second collapse is the disk-and-strip collapse. Thus $G\subset\operatorname{int}W$.

Choose a rational spatial drawing $G'$ of the abstract graph in the unit tray, using generic vertices after subdivision. Build the one-part test for $G'$. In the six pose coordinates its zero set is $G'\times0$. The regular neighborhood of this graph can be compared with $[-1,1]^3\times W$ even if the two spatial drawings are knotted differently. Extend a PL identification $f:G'\to G$ and its inverse separately to PL maps $F_1,F_2$ of three-space by the box construction above. The successive ambient shears
$$
(a,b)\mapsto(a,b+F_1(a)),\qquad (a,b)\mapsto(a-F_2(b),b)
$$
carry $G'\times0$ to $0\times G$. Both neighborhoods collapse to the latter graph after this change. Uniqueness gives strict poses homeomorphic semialgebraically to $(-1,1)^3\times\operatorname{int}W$.

Project the open interval bundle $\operatorname{int}W$ to $\operatorname{int}M$. The latter is semialgebraically homeomorphic to the exterior-collar extension $E$ used in the [open collar formula](collar_lift.md#first-an-open-manifold-and-a-collar), by sending inward collar coordinate $0<t\le1$ to $2-1/t$. Use one of the three free scalars as the real control of that formula. Its decoder on $E\times\mathbb R$ has a section, a fiberwise contraction and lifts between arbitrary prescribed endpoints.

For the total space first contract the unused scalars and the bundle coordinate to zero, then perform the collar contraction on this zero section. To lift, take the collar lift and interpolate unused scalars. In local bundle charts near the two ends of the lifted base path, interpolate the given fiber coordinates to zero and back, using zero throughout the middle. This works with arbitrary twisting. It proves all guarantees. Zero moving parts have just one pose in the fixed frame, so the one-mover bound is sharp.

## A binary contact that removes a square's interior up to collapse

Let $G,H$ be finite loopless graphs, parallel edges allowed. Keep the entire one-skeleton of $G\times H$ and any chosen collection of its edge-product squares. **Two movers suffice to obtain a zero-trim polyhedron collapsing onto this complex.** This is a selective collision construction. In particular the full product need not retract to the selected complex.

Give each edge $i$ of $G$ a disjoint closed interval $[r_i,s_i]$ with rational endpoints in $(0,1/4)$ and positive length. Reserve a straight segment joining $(x,0,-x^2)$ at those endpoints. For $H$ do the same with intervals $[u_j,v_j]$ and points $(0,y,-y^2)$, drawing the **negative** of its translation. Place all graph vertices near $(0,0,-1/2)$ and join each reserved segment end to the appropriate vertex by polygonal connectors. These drawings can be embedded while preserving the following supporting planes for every pair:
$$
n_{ij}=(r_i+s_i,u_j+v_j,1),\qquad
n_{ij}\cdot q_G\le r_i s_i,\quad n_{ij}\cdot(-q_H)\le u_jv_j.
$$
Equality in each graph occurs precisely along its named segment. At the reserved endpoints this follows by expanding $(x-r_i)(x-s_i)\ge0$ or its $y$ counterpart. All vertices and any extra bends can be chosen rational in the indicated small open ball with all inequalities strict. Use one private bend for each connector. Generic choices there avoid unintended segment intersections in each drawing in three-space, and the interiors of connectors satisfy all inequalities strictly.

Use both graph tests. The relative displacement $q_G-q_H$ now has a supporting plane with normal $n_{ij}$ on which the only contributing poses are the designated segment pair. Their displacement map is affine and one-to-one onto a parallelogram, since the two segments have independent directions.

For each omitted square take a small closed parallelogram $P$ centered inside that patch, parallel to its sides and strictly within it. Thicken it to a prism $Q=P+[-\delta,\delta]n_{ij}$. In a dedicated binary field use the [opposed rods](../universal/exact_rods.md#joining-the-contacts) with this $Q$ and direction $e$ a positive multiple of $n_{ij}$ normalized to unit horizontal sup norm. Their closed displacement obstacle is $Q+[0,20B]e$, and interior intersection corresponds to the interior of that obstacle by convexity. No other pair of straight pieces contributes there for sufficiently small rational $\delta>0$. Indeed their compact displacement images miss $P$ and lie in the supporting half-space. The part of the obstacle in that half-space lies within $\delta\|n_{ij}\|$ of $P$. The usual end attachments, separated fields and backings introduce no further collisions.

Hence at zero trim, allowing contact, the only deletion is the relative interior of a small rectangle inside each omitted abstract square. The remaining annulus in each such square collapses onto its outer boundary, by a product collar triangulation. These collapses are independent and fix the full one-skeleton. This proves the assertion.

## Which surfaces does that give?

Surface embeddings in products of two graphs have substantial prior work. See [Koyama, Krasinkiewicz and Spież, §§6C–6E](https://arxiv.org/pdf/0712.3470#page=56), especially Lemma 6D.6 for the nonorientable family and the distinction between embeddings and retractions. We need square models containing **all** the product edges. The following descriptions make this extra condition explicit.

* For orientable genus $g\ge1$ take two graphs each with two vertices joined by $k=g+1$ edges. Keep $(i,j)$ for $j=i$ or $j=i+1$ modulo $k$. Each vertex link is a single cycle of length $2k$. Every edge borders two squares. With all graph edges oriented from the first vertex to the second, give the two types of squares opposite signs in the product orientation. Boundary signs cancel. The connected surface has Euler characteristic $4-4k+2k=2-2g$.
* For even crosscap number $c\ge6$ let $G$ be a connected nonbipartite cubic graph with $c-2$ vertices and a proper three-edge-coloring. Start with a three-edge-colored $K_4$ and replace vertices by triangles as needed, retaining the colors of incident edges and giving each triangle edge the third color missing at its two ends. Each step adds two vertices and retains an odd cycle. Let $H$ consist of three differently colored parallel edges joining two vertices. Keep precisely the squares whose edge colors differ. Every link is a six-cycle and every edge borders two squares. For $v=c-2$ the Euler characteristic is $2v-6v+3v=-v=2-c$.

To check nonorientability, give each edge of $H$ the same direction between its endpoints. At a vertex of $G$ use the outward direction on each incident edge. In these conventions coherent square signs must alternate around the six-cycle of allowed color pairs, by cancellation on product edges. The same color pattern is used at each vertex, up to one common sign. Along an edge of $G$ the outward convention reverses, so adjacent vertices must have opposite common signs. This would bipartition $G$. The surface classification now gives the claimed families. Splitting off seven controls proves the two-mover bounds.

## Higher dimensions and limits

For a compact PL manifold of dimension $d\ge2$ use the [exact $3d-1$ base](../universal/fewer_selectors.md#higher-dimensions). The splitting lemma supplies $16d-7$ scalars. With $b=0$ for closed manifolds and $b=2$ otherwise the [collar construction](collar_lift.md) needs $d(d+1)+b$. Therefore the total bound becomes
$$
3d-1+\left\lceil\frac{\max(0,d(d+1)+b-(16d-7))}{6}\right\rceil.
$$
No extra cube is needed through dimension fourteen. Applying this to an intermediate closed PL manifold of dimension four in the [link constructions](section_links.md#physical-composition) costs eleven movers. Exact endpoint lifting composes. A section composes when both stages have one. A decoder-preserving contraction all the way to the final target requires its own argument.

**Continuous families.** For closed PL targets the [continuous correction and lift](section_extension.md#lifting-with-a-prescribed-clock-continuously-in-all-data) use precisely the colored chart controls, a section and a fiber-preserving deformation. These survive our change of coordinates. Consequently all the closed bounds here permit a continuous lift as a function of the entire path and the prescribed hidden endpoints, and a deformation of every lift to that choice fixing both endpoints and the reading. This also gives one polyhedral mover for the circle by the graph construction, since $6-3=3$ scalars cover its two chart controls. For the relative family theorem with boundary ridges use the improved closed bound at dimension $d+q+1$ of its intermediate source, with the same PL hypotheses. The one-mover surface argument with boundary only handles individual paths.

These are existence proofs for calibrated polyhedral assemblies. The homeomorphisms can change the reading and the section, even at registered poses. The new section has positive clearance by compactness. We have no minimum for the closed cases, efficient decoder, Lean verification of the PL arguments, physical tests or historical priority claim.
