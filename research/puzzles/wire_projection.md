# Relay and Switchback | Crossing certificates for rigid wire puzzles

## Result and scope

Relay needs **five** gate crossings and Switchback needs **nine** in the ideal rigid model. The lower bound allows arbitrary continuous translations and rotations of the ring relative to the frame. The matching upper bound uses a particular upright path. The proof measures passages through openings. Several passages can happen in one hand motion.

| Design | Cells on one witness, ending outside | Gate identifiers in witness order | Ring radius L |
| --- | --- | --- | --- |
| Relay | 1, 0, 2, 3, 4, 5 | 0, 1, 10, 11, 7 | 22 mm |
| Switchback | 5, 1, 0, 2, 6, 7, 3, 4, 8, 9 | 4, 0, 1, 5, 18, 6, 15, 7, 11 | 33 mm |

The minimum number of **distinct gates touched** is already five or nine. Each witness touches each necessary gate once, transversely. This gives the same minimum under the usual crossing convention for generic motions. For nongeneric motions the distinct-contact statement avoids counting infinitely many oscillations, a prolonged tangency or a contact interval as isolated events.

This is a mathematical argument for the nominal centerlines and solid envelopes in [search.py](../../search.py) and [build.py](../../build.py). It does not bound the difficulty for a human, establish novelty, or certify a physical print.

## Material and virtual boundaries

All lengths below are in millimeters. The frame lies in the plane z = 0. Its rails have radii 22, 44 and, for Switchback, 66. Spokes divide each annular band into four sectors. Complete each cut by the straight chord joining its two tip centers. The resulting planar network divides the plane into cells including the unbounded outside. For these dimensions the chords do not intersect one another or unrelated edges. For example a cut rail is indented by less than 1, and a spoke cut stays strictly within its 22-wide band.

The moving centerline is a circle with an arc removed. Its own virtual chord closes it into a curve C bounding a convex planar disk clipped by a line. Write

$$
h=6.4,\qquad r=3.5,\qquad R_{\rm tube}=4.
$$

Each virtual chord has length 2h. Every real centerline point carries a solid ball of radius r. This remains true after clipping the bottom at depth 3.5. The rods have radius 3.75 and the arcs have radius 4. Conversely, every solid point is within 4 of the corresponding real centerline. The inner balls prove exclusion and the outer tubes prove clearance.

Two real centerlines must remain at least 7 apart when solid interiors do not overlap. A real centerline meeting a virtual chord would be within 6.4 of a real tip on the other body. Hence any meeting between the two completed networks must involve two virtual chords.

## Why tumbling cannot evade a cut

Take any collection S of bounded cells and let B be the closed union of those cells. Use the boundary relative to the frame plane. A non-simple boundary, a hole or a corner shared by several cells causes no problem.

At a pose where C avoids the boundary of B, define a bit. If C cuts z = 0 at two transverse points, the bit is the XOR of their membership in B. At empty contact, a supporting point, a supporting segment or a coplanar pose, set the bit to zero.

This bit is locally constant while C misses the boundary.

1. A line through the interior of a convex disk meets its boundary at two points. These endpoints vary continuously under small transverse perturbations, including when an endpoint moves between arc and chord. Membership stays fixed away from the boundary.
2. At a supporting contact the limiting contact set is a point or a segment. At coplanarity it is all of C. Each of these sets is connected. If disjoint from the boundary it lies wholly in the interior of B or wholly in the exterior. Compactness implies that all sufficiently nearby plane intersections have that same membership. Otherwise a sequence converging to the pose would produce a contrary limiting contact point. Any nearby pair therefore has XOR zero.
3. Empty contact is stable by compactness.

In the initial upright pose the virtual chord pierces the start cell at radius $a+\delta$, where $a$ is 33 or 55 and $\delta=L-\sqrt{L^2-h^2}$. The real far side pierces the outside at radius $a+2L$. A far separated pose has no intersection with any bounded cell. Thus for every S containing the start and excluding the outside, the bit changes from one to zero. Some pose must meet the boundary. By the material argument that meeting is at an open gate across the cut.

The argument uses complete separation, or a pose that can be taken arbitrarily far without further gate contact. Merely seeing a gap between the two solids does not define the goal.

## A graph certificate that also works with alternative routes

Form the dual graph whose vertices are cells and whose edges are open gates. Let H contain precisely the gates touched during a purported solution. If the outside were unreachable from the start in H, take S to be the start component of H. Its boundary has no touched gate. This contradicts the previous section. Consequently H contains a start–outside path. The shortest dual path is a lower bound on the number of distinct touched gates. No chronological ordering of contacts was used.

For the two released designs the open dual graph is a single path. Deleting any listed gate separates the start from the outside. [exact.json](../../exact.json) records each corresponding start-side cell set. For a tree with branches only the gates on the start–outside path are necessary by this argument. For cyclic alternatives the same lower bound applies, although a frame with cut cycles can require an independent material support.

For a broader system that already has a valid cut-parity law, let T be the set of cells whose endpoint intersection parities differ, including the outside if necessary. Each component of H must contain an even number of T vertices. In a spanning forest of H select the edge above each subtree with an odd number of T vertices. The selected edges have odd degree precisely at T. They form a T-join, so a minimum T-join gives a lower bound. This extension requires a separate proof of the cut-parity law when the moving closure is no longer convex.

### A finite projection suitable for Lean

Give each cell a natural-number label d, with start label 0, outside label k and neighboring labels differing by at most one across each gate. Distances from the start work in a connected graph. Each of the k cuts $\{v:d(v)\le i\}$ for $0\le i<k$ must be contacted. A single gate spans at most one such cut.

Enumerate the distinct contacted gates in any order. Begin with k true flags meaning that a cut remains unmet. A newly covered cut clears one flag. Every other event leaves the flags unchanged. The number of true flags decreases by at most one per event. The final count is zero, so the number of events is at least k. This is the finite bridge to the potential argument in [Puzzle.lean](../../Puzzle.lean). Allow equality as well as a flip in the projected relation. The continuous argument above still needs its own justification. A generic theorem about bit flips alone cannot prove the physical projection.

## How many gates can meet the moving chord at once?

Suppose p lies on both chords and u is either tip of the moving ring. Weight the endpoints of the frame chord so that their mean is p. Their weighted mean squared distance to u is

$$
|u-p|^2+t(1-t)(2h)^2\le |u-p|^2+h^2,\qquad 0\le t\le1.
$$

Both distances must be at least 7. Thus p lies at least $\sqrt{49-h^2}=\sqrt{8.04}$ from each ring tip. Every possible simultaneous contact fits in the central interval of length $12.8-2\sqrt{8.04}<7.14$.

The nominal frame chords are farther apart than this interval.

| Chord pair | Lower bound on separation |
| --- | --- |
| Collinear spoke cuts in adjoining bands | $22-12.8=9.2$ |
| Spokes on different rays | Each radius exceeds 26, with rays at least 90° apart |
| Different rails | Greater than 21 by radial separation |
| Same rail, different sectors | At least $\sqrt{2}(\sqrt{22^2-h^2}-h)>20$ |
| Rail and spoke | Distance to the spoke line is at least $(\sqrt{22^2-h^2}-h)/\sqrt2>10$ |

One moving chord therefore cannot touch two distinct frame gates at once. At a gate-free pose, the nested start-side cuts containing either plane contact form a suffix of the ordered cuts. The XOR of two suffixes is an interval. In an optimal generic crossing sequence that flips one flag at a time, the interval of active cuts can only shrink from its two ends. This restricts crossing orders without claiming every such order is realizable.

The same squared-distance argument supplies a negative control. For half-chord lengths $h_1,h_2$, take the nearer endpoint on the first chord and apply the weighted mean on the second. Intersection implies some tip pair has squared separation at most $h_1^2+h_2^2$. Two 9 mm chords give $40.5<49$. Passage is impossible even with the same dual graph.

## Sharp clearance of the constructive paths

The shipped poses alternate centered radial slides with single-sector sweeps, followed by an outward extension. The ring remains upright and opens inward. The center radius is $a+L$, the tip projection radius is $b=a+\delta$, and the far side radius is $a+2L$. Here $0<\delta<1$ because $h^2=40.96<2L-1$.

For a frame point with coordinates $(x,y,0)$ in radial and transverse axes, a hoop point has coordinates $(a+L+L\cos t,0,L\sin t)$. Their squared distance is

$$
(a+L-x)^2+y^2+L^2+2L(a+L-x)\cos t.
$$

It is affine in the cosine. The two extremes of the retained arc occur at the tips and far side. The far side stays at least $a\ge11$ beyond the outer rail since $2L$ equals the frame radius. The near tips have height $\pm h$. It suffices to bound the distance from their planar projection to the frame centerlines.

- On a radial slide, the crossed rail lacks the arc within angular half-width $\arcsin(h/R)$ about the slide ray. Remaining points of that rail are at least h from the ray. Other rails differ in radius by at least $11-\delta>10$. Spokes start at radius 22 and are at least 45° from the ray.
- On a sweep, all rails and off-band rods differ in radius by at least $11-\delta$. Other spokes are at least 45° away. The crossed spoke omits the interval $(b-h,b+h)$, so its remaining points differ from the tip projection in radius by at least h. The central sweep has no same-band rods.
- On the final outward extension the near projection is already more than 11 beyond the frame radius.

Consequently the minimum axis distance is at least $\sqrt{2}h$. At a centered rail crossing $b=\sqrt{R^2-h^2}$, a tip and the corresponding gate endpoint attain that distance. Thus the full radius-4 tube envelope has the sharp clearance

$$
\sqrt{2}\,6.4-8=1.050966799\ldots\ {\rm mm}.
$$

Each radial gate midpoint is crossed once during its slide and each spoke midpoint once at its sweep angle. The central sweep and final extension cross no gates. This establishes the matching upper bound for the two specified routes. Clipping and thinner rods can increase local solid clearance. The estimate gives no measured allowance for flex, scale error or debris.

## Regression case from the handoff verifier

In the original [exact.py](../../exact.py), replacing Relay gate 11 with −1 in both the cuts and the gate order could leave the finite check successful. Python indexing resolves −1 to the last edge. The geometry generator instead enumerates nonnegative identifiers and leaves that spoke solid. A proof can then describe a different opening from the part being built.

Check that every identifier has integer type excluding booleans, is in range and is unique where required. Recompute opening geometry, route, poses and clearance from the same validated input. Reject inconsistent stored data. Include the −1 mutation, an out-of-range positive value, a duplicate and a stale pose in regression tests. Use explicit rejection for external data because Python optimization can omit assertions.

## Another physical form with the same crossing metric

A rectangular construction gives a family of transfers independent of the polar layout. Tile a $W\times H$ rectangle with 22 mm square cells. Put a centered cut of length 12.8 in each wall chosen by a dual spanning tree including the outside. The uncut primal edges remain connected by planar tree duality. The remaining ends of cut edges attach to their vertices.

Use an upright rectangular C-shaped key in a fixed vertical plane parallel to the x axis. Its open side projects to P. Near stubs run from heights $\pm6.4$ to $\pm11$, arms run at heights $\pm11$ to the rear side at $P+(W+22,0)$, and a vertical segment joins them there. The virtual closure is a rectangle. Move P between neighboring cell centers through the designated cuts. To connect boundary exits travel along the exterior rectangle offset by 11. The rear connector always stays at least 11 beyond the frame's right edge. The arms have height 11 above or below the frame, and the stubs have the same $\sqrt2 h$ clearance bound as above.

For every pair of these upright canonical poses, translating along a shortest dual path realizes its number of crossings. Conversely the cut argument applies under arbitrary tumbling. The minimum crossing count on the canonical poses is exactly the dual distance. The construction specifies geometry and a proof, with no manufactured prototype.

One possible flat fabrication profile sweeps the planar centerlines with in-plane layer radius

$$
\rho(z)=\min(3.5,3.5\sqrt2-|z|),\qquad |z|\le3.5.
$$

It contains radius-3.5 balls and fits inside radius-$3.5/\cos(\pi/8)$ balls. The bed contact width is about 2.90 mm, lower bevels rise at 45° and the ideal clearance bound is about 1.47 mm. Actual print adhesion and stiffness require testing.

## Sources and distinctions

- [Przytycki and Sikora, Topological Insights from the Chinese Rings](https://arxiv.org/pdf/math/0007134), theorem 1.1, counts passages across an auxiliary arc for an elastic-ring puzzle. Their complexity theorem concerns a different mechanism.
- [Zhang and collaborators, C-Space Tunnel Discovery for Puzzle Path Planning](https://xinyazhang.gitlab.io/puzzletunneldiscovery/assets/MainPaper.pdf) develops motion planning through narrow passages in rigid configuration spaces.
- [Zhang, Kry and Vouga, On Understanding Disentanglement Puzzles](https://archive.bridgesmathart.org/2023/bridges2023-353.pdf) compares geometric and configuration-space features of wire puzzles and easy counterexamples.
- [Thoresen, Design of Wire Puzzles](https://mht.wtf/proposal-wire-puzzles.pdf) proposes designing the intrinsic structure separately from its geometric realization.

The cut argument, dimension-specific estimates, verifier counterexample and rectangular transfer above are project analyses. The cited papers provide background on their respective methods.
