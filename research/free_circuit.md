# Keeping a circuit's topology when all the parts can turn

**Every nonempty finite simplicial complex is a retract of a configuration space of loose, connected polyhedral bodies in one connected enclosure.** All bodies can translate and rotate independently in three dimensions, subject only to collision. The retraction persists under a nonzero tolerance for every shape, including the enclosure.

More generally take a [profile circuit](profile_gate.md) with $n$ primary inputs, $g$ continuous gates and a nonempty compact feasible input set $T$. Assume a neighborhood of $T$ in the input box retracts onto $T$. The construction uses at most $n+2g$ movers and $6g$ comparison fields. Every feasible input has a registered realization with positive clearance. All accessible readings can be made arbitrarily close to the exact circuit, including intermediate results. The retraction identifies each registered input exactly. Extra plays and additional topology are possible.

Moves are continuous rigid motions in the frame of the enclosure. The player may move any number of bodies together. At registered configurations the observation is the tuple of primary bar displacements. Away from registration we give a continuous correction below. Either contact convention works. No cost or time limit is imposed.

## A general transfer from translation boxes

Let $I=\prod I_j$ be a finite product of compact rectangular translation boxes, allowing zero widths. Let $A\subset I$ be the ideal compact set of feasible translations. Suppose we have connected cores depending on a positive gap parameter $\tau$ with these properties.

1. Every tuple of $A$ clears all contacts at the nominal orientations, with a positive uniform gap for fixed small $\tau$.
2. At every tuple in $I\setminus A$, some two translated cores contain a common ball of positive radius for all sufficiently small $\tau$. The ball and threshold can depend on the tuple.
3. There are straight attachment corridors to the outside, compatible with the [ring confinement construction](free_plate.md). We verify these explicitly below.

Then for **any** relative open neighborhood $U$ of $A$ in $I$, clipped post readings of all captive configurations lie in $U$, while all of $A$ still lifts. To see this, shrink each ball from condition 2 by half. It now works throughout a neighborhood of its translation tuple by continuity of translation. A finite cover of the compact set $I\setminus U$ supplies one positive Euclidean radius $\rho$ and one threshold for $\tau$. If this set is empty there is no exclusion to check. Choose $\tau$ first, then let $\gamma>0$ be the gap in condition 1.

Use a ring and tray for each body with the entire box $I_j$ as allowance. Choose the tray margin $\eta<\min(1/100,\gamma/100,\rho/100)$ and the ring radius as in [the confinement proof](free_plate.md#why-twisting-cannot-unlock-a-shortcut). Here the core size and post lengths are fixed before choosing the ring radius. As there, allow each replacement to contain the erosion and lie in the enlargement of its nominal solid by a sup ball of radius $\sigma=\eta/16$, using the same calibrated coordinates. The registered poses still have positive clearance.

The corner proof there uses only bounds on the translation ranges, not the number of moving axes. The ring center displacement $t_j$ stays within $2\eta$ of $I_j$ and the end marker displacement differs from $t_j$ by less than $\eta$ in sup norm. Clip that marker displacement coordinatewise to $I_j$. The clipped value differs from $t_j$ by at most $3\eta$. The rotation changes each core point relative to the center by less than another $\eta$. Thus a common ball at the clipped tuple would give two balls of radius $\rho-\sqrt3\,\sigma$ whose centers differ by at most $8\sqrt3\,\eta$ in Euclidean distance. They would overlap in their interiors. This proves the claim under both contact conventions.

Here **captive** means the region containing the registered configurations in the following precise sense. Require all strict pose bounds of the first-exit test, namely rotation matrix distance below $1/8$ from identity and center displacement below $R/8$, with all eight inset corners inside their designated trays enlarged by $2\sigma$. These open conditions define a set also closed relative to legal poses. At a limit, corner contact with the enlarged boundary would be interior overlap with guaranteed shell material. The weak pose bounds then improve to strict ones by the extent estimates in the same proof. This argument requires no path regularity. The region may include several components. It excludes loose poses on the far side of the enclosure.

## Opening the contacts and bringing the posts out

Keep the two sign fields of the [profile construction](profile_gate.md#two-contact-fields-for-an-equation). For sign $s=\pm1$ trim the plate face to

$$-8\le s w\le-\omega(\|(u,v)\|_\infty)-\tau,\qquad 0<\tau<1.$$

Keep the bar unchanged. Contact would require $s z\ge s f(x,y)+\tau$. Thus exact equality gives strict clearance, uniformly by compactness. A violated equation at zero gap has a strict interior witness in one sign field, by taking $(u,v)=(0,0)$ and $s w$ negative sufficiently near zero. A small closed ball about this point stays interior for all sufficiently small trims by continuity of the defining inequalities. All translation interval restrictions go into the design boxes. This proves the first two conditions for $A$ the graph of circuit evaluation.

Use the [beam and post layout](profile_gate.md#connecting-every-feature), numbering plate rows and bar columns from one with pitch 400.

* Extend the beam of plate $i$ along its row at height $-24$ to $(0,400i,-24)$. From this point take a post vertically down through the lower stack and out of the enclosure. Place its own ring below the core and run the bridge in the **positive first coordinate** from that post to $3R/4$.
* Extend the beam of bar $j$ along its column at height 24 to $(400j,0,24)$. From there take a post vertically up through the upper stack and out. Its bridge runs in the **positive second coordinate** to $3R/4$. A wire fixed by an interval of zero length gets the same treatment.

The extensions begin on the existing beams, with positive-volume joins. Use the post and bridge widths of [the free plate](free_plate.md#one-ring-on-each-body), extending each post eight spacing units $B$ past the outermost ring center on its side. For example take $B=40$, levels at $\pm(30+10i)B$ indexed from one on each side, and the outer shell extending $4B$ past the extreme levels. Include a blank level on an empty side if needed. Every ring is horizontal. The beams run outside the contact fields by height, and the new post columns are clear of the fields since their row or column index is zero. Same-side bridges avoid other posts by the pitch 400 even with the unit strokes. Opposite stacks are separated by height. A large enough central shaft contains the translated core and all the posts. This gives the third condition and exposes a separate end for every body.

## What the correction preserves

Write $s:T\to A$ for circuit evaluation, also viewed as a continuous lift to registered poses. Given a neighborhood retraction $r:V\to T$, take $U$ small enough that its primary coordinates are in $V$. Read and clip the primary markers, then apply $r$. The resulting map $\pi$ satisfies $\pi s=\mathrm{id}_T$. On the complement of the captive region extend $\pi$ by any constant in $T$. This is continuous since that region is both open and closed. By shrinking $U$ one can make the clipped tuple arbitrarily close to $s\pi$ in joint coordinates, by compactness of $A$ and continuity at its points.

Consequently paths, homotopies and higher-dimensional families in $T$ lift, and no homotopy obstruction between those lifted families can disappear. For fixed registered endpoints, apply both maps pointwise to continuous paths with the uniform topology. The same retraction holds there. This does not control a cost measured directly on the uncorrected marker motions.

For a finite simplicial complex use its standard coordinate realization as a union of faces of a simplex. The [piecewise affine compilation](profile_gate.md#finite-descriptions) realizes the membership tests. Triangulate the ambient box with the target as a subcomplex, for instance by cutting along the finitely many defining planes and subdividing. After barycentric subdivision the target is full. Wherever the sum of barycentric weights on target vertices is positive, discard other weights and normalize. This is the required neighborhood retraction. All nominal solids can be rational polyhedra with rational slack.

## A sphere with explicit slack

Two gates computing $f_1(x,y)=\max(|2x-1|,|2y-1|)$ and $f_2(u,z)=\max(u,|2z-1|)$, with final reading one, retain the boundary of the unit cube. Use $\omega(r)=\min(1,2r)$ on all fields. If every comparison error is at most $\delta=1/16$, then $|u-f_1(x,y)|\le3\delta$ and $|1-f_2(u,z)|\le3\delta$. Since $f_2$ is 1-Lipschitz in its first input, the primary readings satisfy $f_2(f_1(x,y),z)\ge 5/8$. Radial projection from the cube center is therefore defined.

Take $\tau=\delta/16$. An error exceeding $\delta$ gives a common ball of radius $\rho=\delta/32$ centered at the witness with $(u,v)=(0,0)$ in plate-local coordinates and $s w=-\delta/4$. Moving by $\rho$ changes either profile inequality by at most $3\rho$, smaller than both margins. Conversely, at exact evaluation the sup distance of paired cores is at least $\tau/3$. A smaller separation would change the contact inequality by less than $\tau$, counting twice the horizontal error and once the vertical error. The other gaps of the beam layout exceed this bound. Thus $\gamma=1/1024$, $\eta=1/131072$ and $\sigma=1/2097152$ suffice with the prescribed ring size.

Seven freely moving solids suffice to retain a nonzero second homotopy group. The [one-dimensional guide obstruction](guide_limit.md) rules this out for any number of bodies individually constrained to graph tracks with only unary and pairwise restrictions.

[King's functional linkage theorem](https://arxiv.org/pdf/math/9811138#page=6) gives an earlier exact realization for polynomial functions on compact inputs using cabled linkages. Here the guarantee is a retraction with positive clearance. It does not assert unique evaluation under free play, small dimensions, assembly access, frictional reliability or a physical trial.
