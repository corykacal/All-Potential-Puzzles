# One vertical meter can detect arbitrarily high homotopy

A moving piece passes through a line of square rooms. Each room has a post in the middle. At floor level the piece can go around the post any number of times. Rising to the top of the post lets the player change the winding of that part of the solution. Only **total vertical travel** counts, including every descent.

Three rooms suffice for a striking comparison. Allow enough extra travel to clear any two posts but never all three. Every pair of solutions can be deformed into each other. Every loop of solutions contracts. Yet there are infinitely many independent two-dimensional spheres of solutions that cannot contract. One more post's worth of travel eliminates all of them.

## The grid theorem

Choose positive integer post heights $h_1,\ldots,h_n$, $n\ge1$, and a budget $B\ge0$. In the unit cubical tiling of $\mathbb R^n$ keep a cube when
$$
\sum_{i\text{ spanning an interval}}h_i\le B.
$$
Call this union $Y_B$. For example, retain every integer point, retain all translates of edge $i$ if $h_i\le B$, and fill a square in axes $i,j$ if $h_i+h_j\le B$.

**Theorem.** One compact rational three-dimensional housing and a positive-volume translating box realize the entire family $Y_B$ for $0\le B\le 1+\sum_i h_i$. Use fixed orientation, closed containment, fixed initial and final positions, and all continuous timed paths with the uniform topology. The admissible motion space with
$$
V_z\le 2nD+2B,\qquad D=12(2+\textstyle\sum_i h_i),
$$
is homotopy equivalent to $Y_B$. There is a zigzag of natural equivalences for increasing budgets. No other travel restriction is needed. All noncritical values have an open interval of meter tolerance. The comparison concerns the topology of solutions. One need not physically wind around infinitely often to solve any of the examples.

This complements the [near-minimum theorem](../universal/universal_axes.md#one-meter-near-minimum-travel). That result suppresses higher homotopy when downward travel is less than a single triangulation height gap. Here mandatory vertical reversals consume a large baseline even though the endpoints are at equal height. The one-meter setting also differs from [weighted stage costs](two_rows.md), which use a separate horizontal test.

## Building the rooms

Use centers $x_i=10(i-1)$ and local coordinates $(x-x_i,y)$. Write $r$ for the maximum of their absolute values. The following closed boxes and square rings describe the space of **legal centers**.

* In each room allow $1\le r\le4$ at heights from 0 through $h_i$, and the entire square $r\le4$ from $h_i$ through $h_i+1$.
* Put two square shafts of side one at local centers $a=(-3,0)$ and $b=(3,0)$. Each runs from $-D$ to zero.
* Join the right shaft of room $i$ to the left shaft of room $i+1$ with a rectangular bridge. It extends from $x_i+5/2$ through $x_{i+1}-5/2$, with $|y|\le1/2$ and $-D-1\le z\le-D$. Take the full union at seams.

Start at the center of the first left shaft at $-D$. Finish at the center of the last right shaft at $-D$. The solid has connected interior. Splitting each ring into four rectangles gives $8n-1$ boxes. The solid is even contractible. Each room including its cap retracts vertically upward to its filled top. The attachments between the successive contractible pieces are rectangular disks, with no extra incidences, so gluing along this path preserves contractibility.

To realize these legal centers for an actual solid, take a centered axis-aligned box of half-width $1/8$ and expand every box of the center region by it. The [grid argument](../universal/universal_axes.md#a-sharp-cutoff-and-physical-examples) applies because all coordinate gaps are at least $1/2$. More explicitly, if a proposed center is strictly between two neighboring grid planes, choose a point in its allowed coordinate interval toward the midpoint of that grid gap, stopping at the midpoint. Its distance from either plane is strictly above $1/8$. On a grid plane keep the center coordinate, and outside the global range use the outward extreme. Combining these choices gives a point of the translating box which can only be covered by an expanded cell whose original contained the center. The reverse implication is immediate.

## Cutting arbitrary plays without discontinuous first hits

Clamp height to $[-D,0]$ in the bottom bridges and shafts, and to $[0,h_i]$ in room $i$. This interpolation can only lower the variation. Indeed the endpoints at every seam are fixed in height, and on each region the clamp is nonexpanding. One can first clamp below $-D$ globally and then truncate the positive excursions separately in each room.

Shrink the planar footprints of the shafts to their centers. In each room map the absolute horizontal distance from its center by the piecewise linear function through
$$
(0,0),(1,1),(5/2,3),(7/2,3),(4,4).
$$
Restore the sign and keep other horizontal positions fixed. For the absolute $y$ coordinate use $(0,0),(1/2,0),(1,1)$ and then the identity. Interpolate linearly from the identity. This respects all overlaps, preserves the annulus and does not affect vertical travel. It maps bridges to intervals between shaft centers. The narrowed subspace is invariant during this homotopy, so inclusion is an equivalence. All subsequent arguments may use paths in this narrowed region.

There is a progress function $s$ from 0 at the start to $2nD$ at the finish. It is constant $(2i-1)D$ in room $i$, constant $2iD$ on the following bridge, and linear in height with slope $+1$ or $-1$ on each shaft. Its variation on every subpath is at most vertical variation. Within one shaft this is equality. Between distinct shafts insert the heights of the intervening seams into the sample, since passage through them is compulsory. The same argument handles samples within rooms or bridges. Hence total backwards progress is at most $B<D/12$.

Mark each of the $2n$ shaft passages as follows. In its progress interval $[l,l+D]$, take the average of the times $t$ weighted by the triangular bump of $s(t)$ supported on $[l+D/3,l+2D/3]$ and peaking at the midpoint. Each integral denominator is positive. The marks are continuous functions of the whole path. The supports in time occur in the prescribed order since any reversal across consecutive bands would exceed $B$. Between the earliest and latest times of a given band, progress stays strictly between $l+D/4$ and $l+3D/4$. This holds at the mark too, even when the time average lands outside the band.

Cut at these marks, keeping the two outer endpoint pieces as well. Between the marks flanking a room, only that room and its two shafts can occur. An excursion to either exterior bridge would spend too much backwards progress. The corresponding connector piece stays in its two shafts and the bridge. End pieces stay in their shafts. These cuts and affine rescalings to unit time are continuous. They do not require finitely many turns or transverse crossings.

## The plane path model

Let $X$ be the space of paths from $a$ to $b$ in the full square, and $A$ the subspace staying in the square annulus $r\ge1$. Form the subspace
$$
P_B=\left\{(p_1,\ldots,p_n)\in X^n:\ \sum_{i:p_i\notin A}h_i\le B\right\}.
$$
Each coordinate is an entire planar path. Project the marked room pieces to the plane, retaining their constant planar portions in shafts. This gives a continuous map $R$ to $P_B$. Indeed each such piece must reach height zero, and must reach $h_i$ if its planar projection enters $r<1$. Every intermediate bridge piece must reach $-D$. Summing the vertical differences between marks and these visits gives at least $2nD+2\sum_{i:p_i\notin A}h_i$, independently of the mark heights.

A continuous lift $W$ cannot simply raise each path to its roof as soon as it enters the hole. Use a collar. Push points radially outward by changing their square radius to
$$
r'=\max(r,\min(2r,1)).
$$
Keep the center at zero. For an input path in room $i$ define $e(t)=h_i\operatorname{clip}_{[0,1]}(2-2r(t))$, and use height
$$
z'(t)=\min\{\max_{v\le t}e(v),\ \max_{v\ge t}e(v)\}.
$$
This profile begins and ends at zero, rises then falls, dominates $e$ and spends exactly $2\max e$. Any pushed point with $r'<1$ has $e=h_i$. A path in $A$ costs nothing within the room. Join these lifted paths by the full straight shaft and bridge traversals, giving all pieces fixed positive durations. This proves legality and continuity. Both maps use the same formulas at every budget.

### Why the maps are inverses up to homotopy

On $P_B$, projection after lifting just adds endpoint waits, pushes the radii and may apply the planar shaft squeeze. These changes are homotopic to the identity through maps preserving $A$.

In the other direction, work from the cut-up path after the initial squeezes. Keep the cut heights fixed for now.

1. In a room piece raise heights below $-(1-\tau)D$ to that threshold as $\tau$ goes from zero to one. Whenever this changes an endpoint, add a straight shaft segment joining the old endpoint to the new one. This costs no extra variation. Clamping removes at least the cost of those two segments, since the old path reaches zero between them. Formally variation splits additively into variation above and below any threshold by summing both monotone clippings on a common refinement.
2. In a connector piece lower heights above $-\tau D$ to that threshold and add the analogous end segments. The old path reaches $-D$ between the ends. The outer pieces have one end already there. At completion straighten all horizontal bridge motions at $-D$ by interpolation in their interval. Exterior waits cause no difficulty.
3. In each resulting room core the height lies in $[0,h_i]$ with both ends at zero. Push the planar path radially to the one used in $W$, first keeping height unchanged. Now interpolate height to $z'$ calculated from the **original** planar projection of this core. The old height was already $h_i$ wherever $r<1$. Both heights are legal above the pushed path, and the allowed heights there form an interval. The new variation is no larger, since the old height dominates $e$ and has zero ends. Convexity of variation bounds the interpolation.

To implement insertions continuously one may first reschedule the cut segments with positive constant durations and insert constant endpoint waits by linear interpolation of nondecreasing time changes. Use these waits for the new straight pieces. A shaft is now traversed in two straight parts meeting at its original mark height. Interpolate to a uniform traversal, which preserves monotonicity and cost. Remove redundant waits the same way. This is $WR$ on the narrowed region. All changes are continuous in the uniform topology and respect every budget admitting the original input. Composing with the initial homotopy proves the assertion for the full housing.

## Reading off the integer grid

The pair $(X,A)$ is homotopy equivalent as a pair to $(\mathbb R,\mathbb Z)$. Here is a construction that avoids any assumption that $A$ is connected.

For a path avoiding the origin, lift its direction around the unit square to a real angle in turns, starting at zero on the left and ending at $j+1/2$ on the right. Its winding label $j$ is locally constant. The lift varies continuously, as seen by cutting any fixed reference path into finitely many intervals with direction in open arcs, a condition that persists for nearby paths. Choose the representative at constant square radius three with angle linear from zero to $j+1/2$.

Let $d$ be the minimum radius of a path. Map $X$ to the real line by multiplying $j$ by $\operatorname{clip}_{[0,1]}(4d-1)$ and using zero for $d\le1/4$. Send integers back to their representatives and interpolate linearly in $X$ between adjacent integers. The composite on the real line fixes integers and straightens to the identity. On $X$ the straight homotopy to the composite is allowed outside $A$. To keep $A$ invariant, blend that homotopy with a different one for $d>1/2$, using blend weight $\min(1,2d-1)$. The second homotopy interpolates radius and lifted angle to the representative. Both targets agree there, and on $A$ the second homotopy has weight one. This proves the pair assertion.

Apply these maps and homotopies coordinatewise to $P_B$. No coordinate starting cheap becomes expensive. The real tuples for which the noninteger coordinates have total weight at most $B$ form precisely $Y_B$. This finishes the grid theorem.

### Equal costs

For heights all one and $k\le B<k+1$, $Y_B$ is the $k$-skeleton of the unit grid when $k\le n$. At $k=0$ it is a countable discrete set. For $1\le k<n$ it is a countable wedge of $k$-spheres up to homotopy. Indeed cellular approximation of filling disks in $\mathbb R^n$ gives $(k-1)$-connectivity. Its top integral homology is free as a subgroup of the cellular chains, with infinitely many independent classes given by disjoint boundaries of unit $(k+1)$-cubes. There are countably many cells. For $k=1$ use a spanning tree. For $k\ge2$ realize a basis by the Hurewicz theorem and apply the homology version of Whitehead's theorem. At $k=n$ the space is contractible.

With three unit posts $D=60$, the unavoidable travel is 360. A cap of 365 gives the two-dimensional skeleton and a cap of 366 fills it. The boundary of the unit three-cube gives an explicit family. Translate each cube coordinate to a planar path by interpolating the two neighboring integer representatives and apply $W$. Contraction at 365 would contract the boundary in the grid skeleton. The same construction on the whole cube gives a filling at 366.

## An explicit cube of motions

The [constructor](../../lab/roof_gates.py) gives an alternative piecewise linear cube with simple numeric samples. For each room use one parameter $t\in[0,1]$. Move up the left shaft to height $z$ and set the crossing coordinate $y_*$ by
$$
z=h_i\min(1,4t,4(1-t)),\qquad y_*=\operatorname{clip}_{[-1,1]}(4t-2).
$$
From $(-3,0,z)$ go to $(-3,y_*,z)$, across to $(3,y_*,z)$ and back to $(3,0,z)$ in local coordinates. Descend and follow the bridge. Use fixed durations. The crossing stays outside the open hole unless $z=h_i$. The travel is the baseline plus twice the sum of these $z$ values.

For the three-post example, the whole boundary costs at most 364 and the center costs 366. To check that this particular boundary is essential, project as above. Each parameter moves just one real coordinate and its endpoints go to consecutive winding integers. Interpolate each real coordinate map to the straight segment between its endpoints. On the boundary at least one coordinate stays at a fixed integer, so this is a homotopy within the two-dimensional skeleton to a unit cube boundary.

~~~text
python -B lab/roof_gates.py 1 1 1 --cap 365 --sample 1/2 1/2 0
python -B lab/roof_gates.py 1 1 1 --cap 365 --sample 1/2 1/2 1/2
python -B lab/test_roof_gates.py
~~~

The [tests](../../lab/test_roof_gates.py) clip every segment of 1,458 sampled motions against the 23 center boxes on two examples using rational arithmetic. They reject shortcuts through the post or shaft gap, check the box expansion and compare travel with the predicted grid cells. Finite sampling cannot prove the homotopy assertion.

## Finite trace certificates

[RoofGates.lean](../../proofs/RoofGates.lean) checks the ordered height bound and an attaining trace after clearing denominators. With explicit progress and peak data it charges **both** the peaks in distinct chambers and the full doubled backwards progress, even if peak witnesses are listed out of order. The stronger arithmetic uses the decomposition into shaft travel and paid excursions above the room floor. It also checks finite weighted-average brackets, confinement of marks, variation splitting for clipping and the optimal profile cost. These are certificates on finite samples. The passage from arbitrary continuous paths to visits, continuity of integral marks and the topological comparison are written proofs.

See [integral persistence and inverse design](roof_persistence.md) to recover post heights from first appearances of holes, or to find the first cap where an entire earlier solution space contracts.

## Context and limits

The integer grid here is the lattice polyhedral product of [Panov and Veryovkin, Example 2.3(2), formula (2.5)](https://arxiv.org/pdf/1603.06902#page=4). The connectivity and wedge argument uses standard [cellular approximation, Hurewicz and Whitehead theorems](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=376). The contribution proposed here is the single-meter geometric realization with arbitrary reversals and an explicit continuous comparison across budgets. Historical priority remains open.

Contact is permitted. No force model, wearable meter, fabrication or physical trial has been checked. Winding is unrestricted and the model permits arbitrarily large uncharged horizontal travel. This gives arbitrarily high homotopy with one meter. Realizing an arbitrary **specified finite complex** with one meter remains a different problem.
