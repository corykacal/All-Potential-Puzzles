# Forcing a relative track with two connected solids

Two bodies translate in three dimensions with fixed orientation. Let $d$ be the translation of the first minus the translation of the second. Each translation has a known bounded box. Given **any nonempty finite union $T$ of rational line segments** in displacement space and any rational $\delta>0$, one can build a connected polyhedral body on each side with these guarantees inside the boxes.

* All of $T$ is collision-free with positive clearance.
* Every collision-free displacement lies at sup distance less than $\delta$ from $T$.
* Both conclusions persist under sufficiently small changes to the contact features.

One first body can enforce finitely many such specifications against different second bodies. Different second bodies need never touch. These inclusions allow extra pockets. They do not assert that the free set retracts to $T$. The [exact variant](exact_rods.md) uses custom tip shapes to eliminate the extra pockets at nominal dimensions.

## A single contact field

With first-body points $a$ and second-body points $b$, contact requires $d=b-a$. This is the usual translation obstacle calculation, as in [Lozano-Pérez, Spatial Planning](https://lis.csail.mit.edu/pubs/tlp/spatial-planning.pdf). The design problem is to exclude a neighborhood of a chosen $c$ while keeping the **attachments** clear of every intended displacement.

Write $m$ for the number of segments, counting a point as one segment. Cover the displacement box by closed cubes of radius $h/2$ centered on a grid of pitch
$$h=\frac{\delta}{384m}.$$
Keep the centers $c$ at distance at least $\delta/2$ from $T$. A displacement at distance at least $\delta$ belongs to a retained cube.

For each retained $c$ choose a direction $e=(u,v,1)$ such that the ray $c+te$, $t\ge0$, misses $T$ by at least $4h$. In its own field start one rod at $a=0$ along $-e$ on the first body and the other at $b=c$ along $+e$ on the second. Thicken each closed centerline by adding the cube $[-h,h]^3$. Every possible contact displacement lies within $2h$ of the ray, since the centerline parameters add. Thus the intended tracks have clearance at least $2h$. Every displacement in the retained cube forces the two tip cubes to overlap in their interiors. Both guarantees survive shape changes retaining each inner rod of radius $3h/4$ and staying inside the corresponding outer rod of radius $5h/4$.

## Finding a safe direction

For each segment choose a plane through it and $c$. Take a rational normal $w$ with $\|w\|_\infty=1$. For collinear input use any such plane. Seek
$$|w\cdot e|\ge1/(8m)$$
for all the chosen normals. Test the $2m$ equally spaced values from $-1$ to $1$ inclusive in each horizontal coordinate. If both horizontal coefficients have magnitude at most $1/4$, the vertical term gives at least $1/2$ after cancellation. Otherwise fix the coordinate other than one with coefficient above $1/4$ in magnitude. The excluded open interval has length less than $1/m$, hence excludes at most one grid point. Each plane removes at most $2m$ candidate directions. At least half of the $4m^2$ remain.

Up to $t=\delta/4$ the ray stays at least $\delta/4$ from $T$ by the triangle inequality. Thereafter distance to each plane in sup norm is at least
$$t/(8m\|w\|_1)\ge\delta/(96m)=4h.$$
All choices and point-to-segment tests use rational arithmetic.

## Keeping the two bodies connected

Take $B\ge1$ larger than $2h$, the sup norms of all centers and the bounds on both bodies' translations. End each first rod at $z=-20B$ and each second rod at $z=20B$. Center horizontal backings of thickness $B$ on those planes. All translated first rods stay below $2B$, and all translated second rods stay above $-3B$. The backings clear every opposing feature. Rod material stays within $25B$ horizontally of the field origin in either coordinate. Place fields $100B$ apart on the first axis. The lower backing spans the row. Give each upper backing its own consecutive group of fields with $30B$ margins. Leave a blank field between groups. Thus upper backings also clear one another throughout their travel. If no centers are retained, use plain backings.

For a displacement box of maximum side $D$ the field count is at most $(D/h+3)^3$. This coarse bound can give enormous devices. The [controller application](lane_plate.md) can be tested without enumerating that mesh.
