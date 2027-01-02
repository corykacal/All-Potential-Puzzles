# Sharp piece counts for one body reading a surface with boundary

For a compact connected PL surface $S$ with nonempty boundary, write $b=\dim H_1(S;\mathbb Q)$. Count tetrahedra in the union describing the mover and the union describing its fixed enclosure, allowing overlaps within each solid. **The least total count is $\Theta((1+b)^{1/10})$.** The constants are independent of orientability, the number of boundary circles and the input triangulation.

More precisely, for any integers $m,n\ge1$ and any $0\le b<(mn)^5$, we can use $O(m)$ moving and $O(n)$ stationary tetrahedra. Taking $m=n=\lceil(1+b)^{1/10}\rceil$ gives the total. This matches the [five-intersection bound](surface_prior.md#a-lower-bound-from-five-simultaneous-collision-tests) even as a product tradeoff. With $p,r$ bounded-vertex convex polytopes on the two sides, a continuous section forces $b=O((pr)^5)$. In brief, the section injects first homology into that of free poses. After compactifying translation, [relative duality](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=263) bounds it by fourth cohomology of the forbidden union. Mayer–Vietoris uses intersections of at most five pairwise collision sets, each intersection of [bounded semialgebraic complexity](https://www.math.purdue.edu/~gabriea/GV03.pdf#page=1).

**Consequence for collision spaces.** Even without a decoder, the largest possible first Betti number of a single free component with budgets $p,r$ on the two sides is $\Theta((pr)^5)$ for all sufficiently large $p,r$. The same order holds for the entire free space. The five-intersection proof already bounds the entire space. Choose $m,n$ by rounding the two budgets down after division by the respective construction constants, and take $b=(mn)^5-1$. The deformation to the section gives that rank on one component.

## What moves and what counts

One connected solid translates and rotates freely inside one connected enclosure in ordinary space. Contact is forbidden. Use the entire collision-free component of the assembled pose with orientation tracked. The reading is continuous and semialgebraic, admits a continuous semialgebraic section and has a reading-preserving strong deformation onto that section. Each continuous path in $S$ lifts with its exact timing between any prescribed poses reading its two endpoints. Goals and costs depend on the reading. Reversal resets the device.

The decoder can use the full pose. Its description size, hidden travel, precision, lever length and minimum clearance are unpriced. We make no claim about closed surfaces here. The [earlier square array](surface_prior.md#a-square-array-of-obstacles-from-two-rows-of-rods) makes many planar holes. Instead, we use all five transverse pose coordinates to multiply the number of passages between successive rooms.

## Three stations and five coordinates

First use the [limiting displacement](surface_body.md#the-limiting-pose-diagram) $L_p=q+\omega\times p$ of a point on a long lever. Write $q=(x,y,z)$. In addition to $x$, use the five independent coordinates

$$
(u_1,u_2,u_3,u_4,u_5)=(y,z,y+\omega_z,z-\omega_y,z+\omega_x).
$$

This change is invertible. Put $\delta=u_3-u_1=\omega_z$. The three observations are

| Station | Displacement |
|---|---|
| $0$ | $(x,u_1,u_2)$ |
| $e_x$ | $(x,u_3,u_4)$ |
| $e_y$ | $(x-\delta,u_1,u_5)$ |

Bound each $u_i$ in $[0,A]$ with $A=1/10$. In particular $|\delta|\le A$. For $J$ layers bound $0\le x\le6J$. Each layer with center $h=6j+3$ for $0\le j<J$ gets five positive grid sizes $s_i\le mn$, specific to the layer. Use

$$G_s=\{d,2d,\ldots,sd\},\qquad d=A/(s+1).$$

Impose two rules.

* Whenever $|x-h|<3$, require $u_i\in G_{s_i}$ for $1\le i\le4$.
* Whenever $|x-\delta-h|<1$, require $u_5\in G_{s_5}$.

Each rule for one coordinate uses only two entries of a single observation. The shift in the last window is essential to its implementation. Since $|\delta|\le1/10$, this window lies strictly inside the first one. At every interface $x=6j$, including both ends, all five coordinates range freely over a five-cube. Call this limiting polyhedron $K$.

## Counting passages by actual collapses

In a layer interior the first four coordinates are fixed to one of $\prod_{i=1}^4 s_i$ distinct tuples. For each tuple set $c=h+\delta$. In the remaining $(x,u_5)$ plane we have two closed rectangles
$$[h-3,c-1]\times[0,A],\qquad[c+1,h+3]\times[0,A]$$
joined by the $s_5$ segments $[c-1,c+1]\times\{t\}$ for $t\in G_{s_5}$. The rectangles meet the interface cubes along their entire outer edges. Two rectangles on opposite sides of an interface can share that edge.

Collapse each rectangle keeping its outer edge and a star to the segment endpoints. For the left rectangle use the outer corner with $u_5=0$ as star center. For the right use the outer corner with $u_5=A$. Triangulate from that corner, marking all segment ends on the inner edge. Remove each triangle across the edge opposite the chosen corner, then remove the two dangling rays to the unmarked inner corners. All these free faces miss the relative interiors of the preserved outer edges. The initial triangulation can keep each such edge intact by gridding the first four coordinates of the interface cube at the incident tuples and triangulating boxes in common coordinate order without cutting the fifth coordinate.

Only distinct boundary points of an interface cube now attach to the rest of the complex. Even when two tuples coincided from opposite sides, the centers were chosen on opposite faces. Retriangulate each cube by coning its boundary from an interior point, including all marked points as boundary vertices. Pair every positive-dimensional boundary simplex with its cone in decreasing dimension, then prune unmarked rays. This leaves a star to the marked points.

The resulting graph is connected. In a layer there are $K_j=\prod_{i=1}^5 s_i$ connecting segments between two trees attached to consecutive cube centers. The first segment connects the trees and every additional one gives one independent cycle. Thus
$$
\dim H_1(K;\mathbb Q)=\sum_j(K_j-1).
$$
The collapses also control the regular neighborhood, which the rank equation alone would not establish.

## Every rank in at most ten layers

For $b=0$ take one all-singleton layer. Otherwise $a=mn\ge2$. Expand $b$ in its at most five base-$a$ digits. For each nonzero term $d_r a^r$ make a layer with $r$ sizes $a$, one size $d_r$ and the rest one. This gives $d_r a^r-1$ cycles. Add a layer with sizes $(2,1,1,1,1)$ to restore the missing cycle. For example $m=n=2$ permits $b=1023$ with just one layer of five size-four grids, or the general digit recipe. The single layer has $4^5=1024$ passages.

## How the strips become connected solids

For one conditional grid write $(w,u,v)$ for the station's coordinates in the order window, grid, unused. Within the open window forbid $u<d$ and $u>sd$ by two separate patches. Also forbid the open strips
$$
kd<u<(k+1)d,\qquad 0\le k<mn.
$$
The strips with $k\ge s$ are redundant. Every desired grid line is retained. The end cuts matter even for $s=1$. Each patch escapes along the unused $v$ direction. Unconditional box bounds each use one patch per violating half-space, with escape parallel to its boundary.

Work on a compact limiting pose box containing $K$ in its interior. Clip the closure of the window patch $0<u<d$ by a station box strictly containing all inverse translates of the working range used below. Call the clipped box $Q$. The other patches get their own sufficiently large clips. In each case the sweep along the escape ray preserves the defining weak inequalities, and its interior satisfies the strict ones. No clipping face hides an intended violation in the working range.

For the repeated strips use one field. Let $\alpha_i=id\,e_u$ for $0\le i<m$ and $\beta_j=mjd\,e_u$ for $0\le j<n$, where $e_u$ points along the grid coordinate. With a normalized escape direction $e$ parallel to the unused coordinate and a large spacing unit $B$ use the rods

$$C=Q/2+[0,10B]e,\qquad A_i=-C-\alpha_i,\qquad B_j=C+\beta_j.$$

The moving rod $A_i$ and fixed rod $B_j$ collide at limiting displacements in
$$B_j-A_i=Q+[0,20B]e+(i+mj)d\,e_u.$$
Thus **every** cross pair supplies precisely a requested strip in the interior test. The index $i+mj$ runs through the complete interval once. There are no other opposite rods in this field. Each end cut or unconditional bound uses one opposed pair in a separate field. There are twelve unconditional bounds, so before terminal pieces there are at most $12+50(m+2)$ moving rods and $12+50(n+2)$ fixed rods.

Use the [terminal joins](../universal/exact_rods.md#joining-the-contacts) and [station backings](surface_body.md#a-projective-plane-by-matching-two-polygons). Here are details controlling unwanted contacts.

* Choose a generic physical vertical separating the three station projections and parallel to none of the finitely many escape axes. Normalize each escape vector to horizontal sup norm one. Choose $B$ after choosing the patches and the shifts $\alpha_i,\beta_j$, before spacing the fields. Make the combined bounds on patch radii from the field origin, shifts and working displacements smaller than $B$. For the displacement bound use a fixed enlarged box around the scaled stations and their projections on the common slabs as in the backing construction.
* Use the last $[9B,10B]$ of each rod for the convex join to its own local backing. In a signed horizontal coordinate with escape component one, all moving joins are below $-8B$ and every opposing rod above $-B$ before motion. The analogous positive separation holds for all fixed joins. These estimates cover **all** pairs regardless of overlap on the same side. Spacing field centers by $100B$ horizontally and using local backing heights beyond $10B\max|e_{\rm vertical}|+10B$ leaves clearance across fields and to opposing backings. Extend local backings outward via columns to common slabs. For sufficiently large lever length $R$, the station footprints are separated by distances growing linearly in $R$ and actual point displacements stay below $B$ on the entire pose box. Complete the enclosure beyond this range. Each side is connected by positive-volume overlaps.
* Trim every rod by one small positive homothety fraction about the corresponding translate of $\pm c_0$, for $c_0$ interior to $C$. Leave terminal joins untouched. In coordinates centered at $(\beta_j-\alpha_i)/2$ the two rods of a pair are opposite, with opposite trim centers. This is a single opposing pair in the [finite-lever stability proof](surface_body.md#why-a-large-finite-lever-works) with the field origin shifted by that amount. In particular the moving trim center is the same physical point for all $j$, and likewise on the fixed side for all $i$. Each attachment persists at small trim.

In that proof the limiting maximum of the nonnegative penetration depths vanishes exactly on $K$. Fix trim below the first positive vertex level of a common linear subdivision, the minimum on the box boundary and the join allowance. Then take $R$ sufficiently large. The uniform crossing estimate applies to the finite list of all pairs, including those reusing rods. It gives a semialgebraic homeomorphism of the strict component onto the interior of a PL regular neighborhood of $K$. Only this topology is transferred to the rotating mechanism. Exact grid equations were imposed in the limiting diagram.

Each clipped patch, rod and terminal join has bounded vertex count, hence needs only a bounded number of tetrahedra. Backings, columns and enclosure use a bounded total number here. This proves the two separate piece bounds.

## Why the graph suffices for every bordered surface

Two connected finite graphs of the same cycle rank in six-space have PL homeomorphic regular neighborhoods. We spell out why since they need not be homeomorphic graphs.

First, PL copies of the **same** graph are ambiently equivalent in six-space. Project each generically to three coordinates, injectively on the affine spans of pairs of simplices. Subtract a PL extension of its remaining coordinates as in the [splitting lemma](surface_min.md#extracting-controls-from-the-clearance). Between two such drawings, extend a PL identification and its inverse over three-space by linear interpolation after subdivision of a larger box. The [two ambient shears](surface_min.md#one-mover-for-every-surface-with-boundary) carry one to the other, up to swapping the factors.

Next choose a rooted spanning tree. Subdivide each nontree edge with two private vertices $v,w$, giving a path $i,v,w,j$. Take a fresh drawing with vertices in affine general position in six-space. Slide the end $i$ one step toward the root along a tree edge $ip$ by replacing $iv$ with $pv$. The union of the old graph and the filled triangle $ipv$ collapses to the old graph across $pv$, and to the new graph across $iv$. No other edge meets that triangle except in shared faces, by general position. The private vertices prevent duplicate edges. A regular neighborhood of the union is therefore one of either graph by the [regular neighborhood theorem](https://www.maths.gla.ac.uk/~mpowell/rushing_topological%20embeddings.pdf#page=35). Repeat on both ends of every nontree path until they meet the root. Prune the remaining tree to leave a bouquet of exactly the given rank. All neighborhood comparisons are PL on compact polyhedra.

The [orientable interval thickening](surface_min.md#one-mover-for-every-surface-with-boundary) $W$ over $S$ collapses onto an interior spine graph of rank $b$, including for nonorientable $S$. Thus $W\times[-1,1]^3$ embedded in six-space is a regular neighborhood of such a graph. The preceding collapses and comparisons identify the actual component semialgebraically with $\operatorname{int}W\times(-1,1)^3$. Use the [collar decoder](collar_lift.md#first-an-open-manifold-and-a-collar) on the base interior and one free scalar. The remaining two scalars and bundle direction contract to zero at fixed reading. For lifts, interpolate the unused scalars and carry the interval-bundle endpoint data to zero in local charts near each endpoint, staying zero between. This works with twisting and proves the stated reading and path guarantees.

**Simultaneous paths.** With the same solids, one can also use either family decoder on this exact bundle. The three free intervals give three trivial lines, and $W$ provides the orientation line. This gives [relative lifting through parameter dimension two with contraction](surface_twist.md#the-extra-dimension-for-a-contraction) or [through dimension three without it](surface_limit.md#exact-physical-counts). Both keep a section, so the same lower bound and hence the same sharp piece counts apply.

## Checks and scope

Run `python -B lab/test_surface_mesh.py`. The [exact checks](../../lab/test_surface_mesh.py) cover mixed grid sizes and asymmetric arrays, free faces of the rectangle fans, legal vertices and midpoints of the resulting graph in station coordinates, its connectivity and cycle rank, and illegal departures from the grids. The layer arithmetic also runs on ranks too large to enumerate physically. These are finite checks of the limiting diagram. The passage to positive clearance and the piece counts use the proofs above. No tolerance, fabrication or human trial is asserted.
