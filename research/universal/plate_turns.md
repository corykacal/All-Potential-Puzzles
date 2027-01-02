# Which turns preserve the plate and rod puzzle?

**Free rigid motion preserves the solution classes of a correctly assembled
box.** Each part can move in all six degrees of freedom, simultaneously with
the others. The first step is to let a rod roll and find out where its arms go.
The second is to check what happens when the parts acquire real clearance.

There are two qualifications. A rod installed end for end can admit a false
reading. And a gap small enough for one box can let a longer plate lean far
enough to erase a solution loop.

## The statement

Use the [actual solids](../../proofs/PlatesOnRods.lean) of a list $F$ of
clauses of length at most three. The housing is fixed. Its entire exterior
is occupied. Each labelled part has an independent pose in $SE(3)$, with
the usual topology of translation vectors and proper rotation matrices.
The interiors of distinct solids must be disjoint. Surfaces may touch.

A **seat** is any legal whole placement in the specified orientations.
An **assembled space** is the union of all path components of the legal
pose space containing at least one seat. Equivalently, start at any seat
and keep everything reachable, including intermediate poses. There is no
angle bound, guide, order of movement or limit on simultaneous motions in
this definition. With a single specified start, take its component throughout.

Use the notation

- $P$ for all [nominal sliding poses](plate_paths.md#the-continuous-configuration-space),
- $X$ for the union of faces of the plate cube whose vertices all satisfy
  $F$, including the coordinates of all helper plates,
- $A$ for the assembled space at zero gap, and $A_\eta$ after trimming the
  solids by the amounts $\eta$ specified below. Seats always refer to the
  same nominal placements.

**Theorem.** For every fixed box and fixed finite choice of box pieces
to trim, there is an $\epsilon>0$ such that for every vector of independent
inward face retreats $0\le\eta_j<\epsilon$ there are strong deformation
retractions and a homotopy equivalence

$$
 A_\eta\ \searrow\ A\ \searrow\ P\ \xrightarrow[\simeq]{\ \pi\ }\ X.
$$

A strong deformation retraction moves the entire larger space continuously
into the smaller one while fixing every point of the smaller one throughout.
At zero gap the retraction to $P$ fixes all plate readings throughout.
At positive gap a [calibration of the measured plate centers](#reading-a-tilted-plate)
also gives an equivalence. The bound is computable for a rational finite
description. The proof gives no convenient manufacturing tolerance.

Thus reading the puzzle gives a bijection on solution paths up to homotopy
fixing both ends, for **any pair of full assembled poses**. This includes
the fundamental group at every pose and keeps higher homotopy groups too.
The [graph construction](plate_paths.md#reading-a-reversible-puzzle-graph)
therefore keeps reduced solution words with this same freedom of motion.
With a [choice of progress intervals](#solution-families-at-a-travel-budget)
it also keeps contractible solution families at every displayed travel
budget. No extra pieces are needed. A clause list with no legal setting
has no seats, so its assembled statement is empty.

There is an [explicit recipe for any finite simplicial complex](#building-a-prescribed-space).
With a few independent rod coordinates, a copy of the prescribed space is a
strong deformation retract of the assembled mechanism.

For the direction that prevents shortcuts, an [explicit inverse length
bound](plate_turn_bounds.md) works even for rougher shapes. It prevents
the loss of any nominal solution class. The two-sided equivalence above
also excludes new classes and requires the fixed cover.

Three limits are proved below.

- [Other assemblies](#a-rod-installed-end-for-end) can change even the
  component count at zero gap.
- [Long plates](#why-the-gap-must-depend-on-the-design) can erase a nominal
  loop at uniform trim $5/(8m+2)$ with $m$ rods. This tends to zero.
- [Fine surface features](#arbitrary-fine-detail) can add loops even in a
  fixed one-plate box.

## What the housing forces at zero gap

A cell is the closed unit cube starting at the indicated integer coordinates.
The dimensions come from `Plan.hollow`, `Plan.rod` and `Plan.plate`.
There are $N$ plate slots and $m$ rod lanes. Subtract $8r$ from the horizontal
coordinate when describing lane $r$. The stroke of a plate is along $y$.
Indices begin at zero.

| Part or opening | Extent |
|---|---|
| Chamber $i$ | $[-1-i,8m+1]\times[3i+1,3i+3]\times[-1,4+N-i]$ in global coordinates |
| Plate $i$ | Full outer frame of that width and height, one unit thick in $y$ |
| Window in each separating wall and in each well | $[2,4]\times[0,2]$ in local $(x,z)$ |
| End rooms | $[2,6]\times[0,2]$ at $-1\le y\le0$ and $3N+1\le y\le3N+2$ |
| Core, end bar, arm | Rectangles $[2,3]$, $[2,5]$, $[0,5]$ respectively in $x$, all with $0\le z\le1$ before motion |

Each end bar fills its room in the $y$ direction. Each arm fills one layer
of a chamber, the layer where its literal would be false. In these rectangles
the core is counted as part of the bar or arm. A clause with opposite signs
of the same variable has no arms. An empty clause has an oversized rod and
there are no seats. In the proof assume seats exist.

Consider the following subset $B$ of **legal** poses.

1. Each plate has its original orientation and translates only by its usual
   stroke $0\le r_i\le1$ in $y$.
2. Each rod fixes the direction $e_y$ and has zero longitudinal displacement.
   Its core projects into its own window and its bars into their end rooms.
   Write its transverse rotation as
   $\left(\begin{smallmatrix}c&-s\\s&c\end{smallmatrix}\right)$.
   Require $c\ge4/5$ and write $q=|s|$.

These are closed conditions. We will show that $B$ is also relatively open
in the entire legal space. It contains all seats. Later the unrolling motion
will show that $B=A$. This is why using a local calculation near $B$ is enough
even for paths whose rotations are unrestricted.

### A tight pair of walls

The following elementary test will be used on three rows of rotation
matrices. Suppose $c,u,v\ge0$, $c^2+u^2+v^2=1$ and
$u+v\le k(1-c)$ with $k\ge0$. Near the aligned row we have $k(u+v)<1$.
Then

$$
 u+v\le k(1-c)\le k(1-c^2)=k(u^2+v^2)\le k(u+v)^2.
$$

This forces $u=v=0$ and $c=1$.
[Lean checks this implication](../../proofs/PlateTurns.lean) as `slot_lock`.

**Plates.** At any pose in $B$ all eight outer corners of the plate's bounding
box belong to its frame. Near each corner the closed hollow is contained in
the chamber. The adjacent walls have no windows near those corners. This
remains true even at an end of the stroke. A boundary point of a legal solid
must be in the closed hollow, since interior points of the solid approach it.
Thus throughout a neighborhood in pose space every legal plate keeps all
eight corners within the chamber. For width $W=8m+2+i$ and height $H=5+N-i$,
the horizontal and vertical widths give

$$
 W|R_{xx}|+|R_{xy}|+H|R_{xz}|\le W,\qquad
 W|R_{zx}|+|R_{zy}|+H|R_{zz}|\le H.
$$

Apply the row test with $k=W,H$ respectively. The diagonal entries are
positive near the identity. Both rows are fixed, and a proper rotation
then fixes the third. The two tight widths force zero transverse displacement.
The remaining chamber bounds give exactly the allowed stroke.

**Rods.** Work in the transverse plane, writing $(x,z)$ for the world
position of the core center in its lane. A material point $(a,b)$ measured
from that center goes to

$$
 (X,Z)=(x+ca-sb,\ z+sa+cb).
$$

The core is a centered unit square. The end bar extends from $a=-1/2$
to $5/2$ and has $|b|\le1/2$. Its height and the core window imply

$$
 c+3q\le2,\qquad 2+(c+q)/2\le x\le4-(c+q)/2.
$$

Hence $q\le2/5$ and $c^2=1-q^2\ge21/25$, so the boundary $c=4/5$
is never reached. In particular $c>q$.

In the first end bar use the small patch

$$
 2\le a\le9/4,\qquad -1/8\le b\le1/8,\qquad -1\le y\le0.
$$

Its transverse projection is strictly inside the bar's projection and

$$
 4 < 2+5c/2+3q/8 \ \le X\le\ 4+7c/4-3q/8 <6.
$$

At such $X$ there is solid wall on **both** sides in $y$ because the well
and separating window end at $X=4$. By compactness of the patch this local
constraint persists near the pose. The entire patch must still fit in
$[-1,0]$ along $y$. The row inequality now reads

$$
 |R_{yx}|/4+R_{yy}+|R_{yz}|/4\le1.
$$

The row test with $k=4$ forces $R_{yy}=1$. The patch still spans one unit,
so the longitudinal displacement is zero. The transverse core and bar
remain in their own windows and rooms locally, since the other lanes are
separated. For the core one can take a slice halfway through the first wall.
This proves the relative openness of $B$. In particular, no continuous play
from a seat can ever tip a rod out of this orientation branch. Nothing yet
prevents rolling about its long axis.

## Why a rolled arm cannot pass a stop

The arm has $|a|\le5/2$, $|b|\le1/2$. Its horizontal projection extends
the core's by $2c$ on both sides, its vertical projection by $2q$. Thus
it lies in $[0,6]\times(-1,3)$ in its lane. Different rods stay apart.

Call an arm engaged if its layer and its plate overlap in $y$ by positive
length. The corresponding plate has a $[0,6]\times[0,2]$ aperture before
adding the corner stops. Material spans the bands just above and below it.
An engaged arm must therefore fit inside this rectangle. From the core width
and arm height we obtain

$$
 |x-3|\le1-(c+q)/2,\qquad |z-1|\le1-(c+5q)/2.
$$

Suppose $q>0$. Then $c<1$ and $3q<1$ since $c+5q\le2$ and $c\ge4/5$.
Take either of the two points $(1,1)$ and $(5,1)$. With $d$ and $e$ their
horizontal and vertical offsets from $(x,z)$, the inverse rotation gives

$$
\begin{aligned}
 |cd+se|
 &\le c(3-(c+q)/2)+q(1-(c+5q)/2)\\
 &=5/2-(3-q)(1-c)-2q^2 < 5/2,\\
 |-sd+ce|
 &\le q(3-(c+q)/2)+c(1-(c+5q)/2)\\
 &=1/2-(1-3q)(1-c)<1/2.
\end{aligned}
$$

**Both points lie strictly inside the rolled arm.** Each possible stop
square has one of these points on its boundary. At least one stop is present
because the arm names this plate. An open disk in the arm around that point
meets the interior of the stop. Together with the positive overlap in $y$
this is an interior collision. Allowing contact cannot avert it.

Consequently any rod that rolls has every arm clear of its plate. For a
clause with arms, every one of its literals must then be pinned true.
The converse allows genuine extra poses. For instance a rod with all arms
clear can take a small nonzero roll with its core centered in the window.

## Unrolling all rods at once

Use two coordinates $u,v$ for each rod. Let $2+u$ be the left edge of
the projected core and $v$ the bottom of the projected end bar. The core
lies within the bar, which extends the core only to the right in $x$,
by $2c\le2$. The precise window and end room constraints are

$$
 0\le u\le2-c-q,\qquad 0\le v\le2-c-3q.
$$

The center is recovered by

$$
 x=2+u+(c+q)/2,\qquad z=v+(c+q)/2+q-s.
$$

Keep the plates and all $u,v$ fixed. For $0\le t\le1$ replace
$s$ by $s_t=(1-t)s$, $q$ by $q_t=|s_t|$ and $c$ by
$c_t=\sqrt{1-s_t^2}$. Reconstruct the center by the same formulas.
Both intervals expand because

$$
 0\le c_t-c=(q-q_t)\frac{q+q_t}{c+c_t}\le q-q_t.
$$

A rod with any engaged arm already has $s=0$ and stays still. Every other
arm stays in its empty layer, within the chamber and away from neighboring
lanes. The core fits through every plate opening throughout. This is a
single continuous formula, including where an arm first ceases to be engaged.
It fixes $P$ pointwise and ends there.

Every point of $P$ joins a seat in its legal cube by
[the exact sliding test](plate_paths.md#the-continuous-configuration-space).
Thus $B$ consists entirely of poses reachable from seats. The previous
open and closed argument gives the reverse inclusion. This proves
$A=B\searrow P$. Combining with [the sliding equivalence](plate_paths.md)
proves the zero-gap theorem. At an exact fixed plate reading this retraction
also contracts the extra roll freedom, after which the sliding rod space
contracts by `fiber_contracts`.

## Small clearances with independent face retreats

Choose a fixed finite cover of each moving solid by full-dimensional closed
rectangular boxes whose union is exactly the solid. Use integer corners in the
nominal design. The wall may stay fixed or have a fixed locally finite cover
of the same kind. Move each box face inward by its own nonnegative amount
$\eta_j$ and take unions again. Only finitely many wall boxes meet the bounded
region of interest. To preserve connectivity, include each cell and every
two-cell box of a face-adjacent pair. Each connecting box still overlaps the
two trimmed cells in volume for small retreats. The argument treats each
union as one rigid part.

### Isolating the assembled space

Write $Q_\eta$ for the space of **all** legal rigid poses. At zero gap $A$
is compact and both open and closed in $Q_0$. Choose a small closed distance
neighborhood $D$ of $A$ in the ambient pose space, so that

$$
 D\cap Q_0=A,\qquad A\subset\operatorname{int}D.
$$

Use ordinary Euclidean distance on the matrix entries and translation
coordinates, relative to the proper rotation constraints. These conditions
are possible since $Q_0$ is closed and $A$ is compact. Take a rational
radius. $D$ is compact and semialgebraic since $A$ is specified by the
finite tests for $B$ above. For an infinite wall it suffices to use the
boxes meeting a bounded envelope for the moving parts over $D$.

Put $K_\eta=D\cap Q_\eta$. The following facts hold.

1. $A\subset K_\eta$, and $K_\eta\subset K_{\eta'}$ whenever $\eta\le\eta'$
   coordinatewise. Removing material preserves legal poses.
2. This family is semialgebraic. For two boxes an interior collision is the
   existence of a point satisfying all the strict box inequalities in their
   respective body frames. For finite unions, an open collision contains
   a point off all the individual box boundaries.
3. Every limit in $D$ of legal poses with $\eta\to0$ belongs to $A$.
   A strict box collision at a putative limit would persist. Compactness
   therefore puts all of $K_\eta$ in any prescribed neighborhood of $A$ for
   sufficiently small retreats. In particular no legal pose meets
   $\partial D$ for such retreats.

So every play from a seat stays in $K_\eta$. It remains to exclude new loops
or components **inside** that neighborhood. Closeness alone cannot do this.

### A retraction lemma for several parameters

Let $D$ be compact semialgebraic, $A$ a closed semialgebraic subset, and
$K_\eta\subset D$ a semialgebraic family over a subset of a nonnegative
parameter cube. Assume the inclusions in item 1 for comparable parameters
and the limit condition in item 3. Then for **all** sufficiently small
parameters in the family, $K_\eta$ strongly deformation retracts to $A$.
One may require the homotopy to preserve membership in any chosen finite
list of closed semialgebraic subsets of $D$. Here the homotopy is continuous
in pose and time for each fixed parameter.

**Proof.** Use [compatible Hardt triviality, Basu Theorem 3.2](https://arxiv.org/pdf/math/0612050#page=12)
on the parameter projection, marking $A$ and the intersections with the
chosen closed sets. This gives finitely many parameter pieces, each with a
semialgebraic product description respecting those markings. Discard pieces
whose closures miss the origin by decreasing the upper bound on the trims.
Treat the origin itself separately if present, where the hypotheses give
$K_0=A$.

In each remaining piece take a continuous semialgebraic arc $\eta(t)$ in
the piece tending to zero as $t\downarrow0$. For example, use
[compatible triangulation, Kettner Theorem 2.14](https://arxiv.org/pdf/0709.3283#page=34)
on the compact parameter cube, marking the piece and the origin. Approach
the origin through an incident open simplex. Shorten the arc until every
coordinate is nondecreasing. To see this directly, the values of a
continuous semialgebraic function at its local maxima form a semialgebraic
set. They are countable since each is the maximum on some interval with
rational ends. Hence they form a finite set. A decrease arbitrarily close
to zero in a nonnegative coordinate tending to zero would give arbitrarily
small positive local maximum values, by maximizing from zero to the end
of the decrease.

Along the shortened arc write $K_t=K_{\eta(t)}$. Now $K_s\subset K_t$
for $0<s\le t$. Fix $t$. Triangulate $D$ compatibly with $K_t$, $A$
and all the closed tests. Subdivide once so that $A$ is a full subcomplex.
On the open neighborhood $U$ where the total barycentric weight on vertices
of $A$ is positive, normalize those weights to sum to one and discard the
others. Straight interpolation in the triangulation gives a strong
deformation retraction of $U\cap K_t$ to $A$. Until the last instant a
point stays in its original open simplex, and the endpoint lies in $A$.
Every closed test that held at the start still holds throughout.

Choose $0<s<t$ with $K_s\subset U$ by item 3 and compactness. The product
description transports $p\in K_t$ to $T(p,r)\in K_r\subset K_t$ for
$s\le r\le t$, with $T(p,t)=p$. It preserves the markings but might move
points of $A$ within $A$. Use the following cutoff to fix them pointwise.

- Let $V$ be the relatively open set of $p\in K_t$ for which the entire
  transport over $[s,t]$ lies in $U$. It contains $A$, by compactness of the
  time interval and preservation of $A$.
- Choose a continuous semialgebraic $\tau:K_t\to[s,t]$ equal to $t$ on
  $A$ and $s$ outside $V$. For instance use distances to $A$ and to the
  closure of $K_t\setminus V$, taking $\tau=t$ if that set is empty.
- Move $p$ by $T$ from $t$ to $\tau(p)$ at constant parameter speed. All
  endpoints lie in $U\cap K_t$, and every point of $A$ stayed fixed.
  Follow with the barycentric retraction.

This constructs a semialgebraic strong deformation retraction in one fiber.
Conjugate by the marked product homeomorphisms to obtain one at every
parameter in that piece. Finiteness of the partition gives a common positive
threshold. This argument also works when the $K_t$ are relatively open
rather than closed. $\square$

For the puzzle, every point of $K_\eta$ now joins $A$ and hence a seat.
Together with confinement this gives $K_\eta=A_\eta$ and proves the first
retraction. If contact is forbidden once all moving faces have been trimmed
strictly inward, every nominal pose has positive clearance. The same proof
applies to that family of strict poses, still using contact at zero gap.
Strictness with untrimmed moving faces would first require checking that
the nominal poses survive.

The lemma uses nesting along an arc **inside each parameter piece**.
Finiteness of the number of fiber types by itself would allow a change at
zero. Compare the [single-scale sublevel argument](loose_path.md#a-single-collapse-at-all-small-clearances)
and [Ji and Meng, Theorem 4.1 and Lemma 4.3](https://arxiv.org/pdf/2309.03142#page=13).
Here the face retreats can vary independently all the way down to zero,
with no positive lower bound on their ratios.

### How to obtain a bound

For rational data one can search for a rational isolating radius, testing
$D\cap Q_0=A$ by [real quantifier elimination, Basu section 2.1](https://arxiv.org/pdf/1409.1534#page=5).
The proof above also yields a terminating, potentially very expensive,
search for a sufficient trim bound. Enumerate pairs consisting of a positive
integer $k$ and a finite formula for a graph of a semialgebraic homotopy,
with real constants treated as unknown coefficients. Test whether some
coefficients work for every $0\le\eta_j\le1/k$. Require no legal pose on
$\partial D$ and a single-valued total map $K_\eta\times[0,1]\to K_\eta$
starting at the identity, ending in $A$ and fixing $A$ throughout.
Continuity in point and time for fixed $\eta$ is a first-order
epsilon-delta condition. The finitely many constructions above combine
into one semialgebraic graph by cases on the parameter pieces. Thus the
search succeeds, with no need for continuity across pieces. Use a finite
wall description or an effective list of wall boxes for a bounded region.

### Reading a tilted plate

The retractions already give an equivalence. There is also a direct reading
requiring no recovery of the rods. Track the $y$ displacement $a_i$ of
the original center of each plate's outer box, using it as a fixed reference
point in the part. Choose $0<\rho<1/2$, for instance $1/4$. Report

$$
 L_i=\max\left(0,\min\left(1,\frac{a_i-\rho}{1-2\rho}\right)\right).
$$

Decrease the trim threshold if necessary. By item 3 the vector $a$ is
within sup distance $\rho$ of some $x\in X$. The formula fixes every stop
of $x$, so $L$ lies in its smallest legal face. On $P$, the straight
segment between $L$ and $\pi$ stays in that same face and fixes all whole
readings. Since $P\hookrightarrow A_\eta$ is a homotopy equivalence,
$L:A_\eta\to X$ is one too. The uncalibrated center may go past a stop.

For any two poses the induced map on path classes is bijective. For example,
if a path exists, fix one reference path between the ends. Concatenating
with its reverse identifies the classes with based loops, compatibly with
the reading. The loop isomorphism gives the bijection. If there is no path,
the component bijection gives the claim. No assertion of lifting a prescribed
movie without changing its timing is needed.

### Forgetting orientation marks

The result also holds if poses record each part by its occupied set, with
any intrinsic rotational symmetry identified. A full-dimensional bounded
union of axis-aligned boxes has extreme faces normal to each coordinate
axis. Every rotational symmetry must permute the signed axis directions.
A nonidentity proper signed permutation rotates by at least a quarter-turn.
There is no nonzero translation symmetry of a bounded solid.

At zero gap all assembled orientations of any one part differ by less than
a quarter-turn. For a rod, $q\le2/5$ on the branch with positive cosine,
so even the two extreme rolls together subtend less than a quarter-turn.
The strict bound persists for sufficiently small trims by compactness.
Thus two assembled poses with identical occupied sets agree. The quotient
by the finite symmetry group is open and closed as a map, so it restricts
to a homeomorphism from the assembled space onto an open and closed image.
Each component of the image still contains a seat. This concerns poses
relative to the housing and retains the identity of each part.

## Solution families at a travel budget

In the [reversible graph box](plate_paths.md#reading-a-reversible-puzzle-graph)
there is a stronger conclusion. Give each edge unit length and use contact
allowed. Before choosing the trims, fix any $\alpha>0$. There is a finite
list of ways of calibrating edge progress. For every sufficiently small
independent trim one of them works for the whole mechanism. It measures
progress on closed subintervals occupying more than $1-\alpha$ of each
edge, holding the display still elsewhere and rescaling to unit length.

For any two assembled poses displaying vertices and **every** budget on
the length of the resulting graph reading, there is one contractible
component of solutions per affordable reduced walk. This charges reversals
inside a measured interval and ignores motion inside a displayed vertex.
The same calibration works for all budgets and endpoints of this kind.

**Proof.** Write $g:X\to |G|$ for the graph map and $f=gL$ for the reading
after the plate calibration. On $P$ this is the ordinary graph reading
followed by applying the scalar stop calibration to progress on each edge.
Indeed a room stays in its room, and on a surviving passage the main
pointer gives progress. The other coordinates stay within the same face.
An edge collapsed by $g$ stays collapsed. Orient each surviving edge in
the direction of its pointer.

For any prescribed finite subdivision with cuts strictly inside the edges,
the following inverse images in $A$ are contractible.

1. The fiber of an interior cut or the inverse image of a closed interval
   strictly inside an edge.
2. A vertex fiber with any closed proper initial segments of its incident
   edges, stopping before their other ends.

In fact unrolling fixes $f$. On $P$ the assertions follow from the
[product over each open edge](plate_paths.md#solution-families-at-each-graph-budget)
and its contractible end spaces. Retract each initial segment into its
vertex by sliding the pointer toward the end with the remaining coordinates
fixed. Calibration merely changes the cut locations and adds small collars
to the vertex. These assertions persist on $A_\eta$ at all sufficiently
small trims for **any fixed finite collection** of such sets. Mark their
closed inverse images in the retraction lemma. They can be defined on $D$
by requiring $L\in X$ and $gL$ in the indicated closed set.

Here is how to cover the intervals between tests. Over each open edge
apply compatible Hardt triviality to the map from pairs $(\eta,p)$ with
$p\in K_\eta$ and $f(p)$ in that edge, to $(\eta,f(p))$ in parameter
and progress coordinates. For each fixed $\eta$ the number of exceptional
progress values is bounded by one integer $M$ across all edges together.
Indeed use quantifier-free polynomial descriptions of the finitely many
partition pieces. At fixed $\eta$ discard polynomials identically zero
in progress, and count all real roots of the others by the sum of their
degrees. Between roots the partition piece is constant. Every closed
interval avoiding the roots therefore has a product description over
progress, including both ends.

Choose many disjoint closed rational intervals in $(0,1)$ of equal length,
leaving less than $\alpha/2$ uncovered and making the deletion of any $M$
of them cost less than $\alpha/2$ in length. Use enough intervals that
at least one survives. For a given trim delete every interval hitting a
root on any edge. Use the remaining union $J$ on all edges and display
progress

$$
 r\longmapsto \frac{\operatorname{length}(J\cap[0,r])}
                         {\operatorname{length}(J)} .
$$

There are finitely many choices. Mark the endpoint fibers and all the
possible closed intervening intervals and vertex neighborhoods for all
choices before applying the retraction lemma. Each surviving interval gives
a closed product cylinder with contractible cross section. Each constant
part of the display gives a contractible vertex space in the subdivided
graph. End faces are embedded closed semialgebraic subsets. Compatible
triangulation makes them subcomplexes, so a vertex space retracts by a
strong deformation onto any one incoming end face.

Now the [shortest prefix contraction](plate_paths.md#solution-families-at-each-graph-budget)
applies on the covering tree, with each cylinder assigned its displayed
length. The chosen prefix to a lifted point follows the unique tree arc
with waits. Replacing longer and longer prefixes of a solution by these
paths never increases its displayed length and ends at the same path
for every solution with the same lifted endpoint. Distinct endpoint lifts
are discrete labels. This proves the assertion with fixed physical ends,
including on the boundary of a budget.

This uses the window idea of [loose distance](loose_distance.md) with a
finite choice after measuring the trims. One fixed selection works along
any given semialgebraic ray of trims for all sufficiently small scales,
since membership in the finite root tests is eventually constant there.
No budget on raw motion of the rigid bodies is asserted.

## Building a prescribed space

**Corollary.** Let $K$ be a nonempty finite simplicial complex with $n$
vertices, $f$ nonempty faces and $p$ unordered incomparable pairs of those
faces. There is a box with

$$
 f+1+2\max(f-3,0)+p+\lceil n/2\rceil
$$

moving solids whose assembled rigid pose space strongly deformation retracts
onto a copy of $|K|$. The **same copy** works at zero gap and at all
sufficiently small independent trims of a fixed cover. If $K$ is connected,
one prescribed seat suffices. For disconnected $K$, take the union over
seats as before.

**From faces to switches.** Put one switch on every nonempty face $\sigma$.
Require at least one switch on, and prohibit turning on any incomparable
pair. In the filled cubical solution space $Y$, the positive coordinates
form a chain and the largest coordinate is 1. The first assertion follows
by testing the upper corner of a cube, the second by testing its lower
corner. Conversely these conditions suffice at every corner.

Normalize the vector by its sum. The result is a point of the order complex
of the nonempty faces, the barycentric subdivision of $K$. Division by the
largest coordinate is the inverse. Explicitly, map each chain vertex to
the barycenter of its face and extend linearly on each chain. Given a point
of $|K|$ with vertex weights $b_i$, recover its coordinates in $Y$ by
normalizing the following numbers by their maximum

$$
 |\sigma|\max\left(0,\min_{i\in\sigma} b_i-\max_{j\notin\sigma} b_j\right).
$$

Take the outside maximum to be zero when there is no outside vertex.
The positive terms correspond to the nested upper level sets of the
weights. Adding successive level differences at each vertex recovers its
weight. This gives a semialgebraic homeomorphism.

**From switches to solids.** Use $p$ two-literal clauses and one disjunction
of length $f$. Split this disjunction repeatedly after its first two
literals until the length is at most three. Each split costs one new plate
and one extra rod. By the [clause splitting proof](plate_paths.md#returning-to-the-visible-switches)
and [sliding inverse](plate_paths.md#a-continuous-inverse-up-to-homotopy)
there is a continuous semialgebraic homotopy equivalence
$j:|K|\to P_0$, where $P_0$ is the resulting sliding space. This implements
the [cubical universality of Schnider and Weber, Lemma 2.5](https://arxiv.org/pdf/2307.03446#page=8)
in the present box. The first four terms of the count suffice for homotopy
equivalence.

**Keeping an actual copy.** The map $j$ need not be injective. Add
$k=\lceil n/2\rceil$ copies of a tautological clause on an existing bit.
These rods have no arms. By the exact sliding test the new sliding space,
in stroke coordinates, is $P_0\times[0,1]^{2k}$ even though the housing
and outer frames have grown. Embed $b\in |K|$ by

$$
 b\longmapsto (j(b),b_1,\ldots,b_n,0,\ldots,0),
$$

padding to $2k$ coordinates. Projection off the last factor is a homotopy
equivalence, as is its composite with this embedding. Hence the embedding
is a homotopy equivalence. Its image is closed and semialgebraic.
Compatible triangulation makes the inclusion a subcomplex inclusion, so
it is a strong deformation retract by
[Hatcher, Corollary 0.20](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=25).
Prepend the two free-motion retractions to obtain the claim.

This realizes a prescribed space within the plate-and-rod geometry.
Other [loose polyhedral constructions](loose_path.md) also realize arbitrary
finite complexes. The count here uses an explicit face list. It gives no
polynomial bound in the length of a circuit that recognizes vertices alone.
The added coordinates record the original point on the embedded copy.
Away from it the retraction can depend on the entire physical pose.

## A rod installed end for end

Take one plate, one rod and the single clause $(a)$. The target $X$ is one
point, $a=1$. In the correct orientation the rod's core spans $-1\le y\le5$,
the end bars occupy $[-1,0]$ and $[4,5]$, and the arm occupies $[1,2]$.
The plate at true occupies $[2,3]$.

Apply the proper half-turn

$$
 (x,y,z)\longmapsto(x,4-y,1-z)
$$

to the rod only. Its core is unchanged, the bars exchange places and the arm
moves to $[2,3]$. The plate can now occupy $[1,2]$, showing **false**.
The arm and plate meet only at their boundaries. The core goes through the
central opening. In fact these solids in these orientations are precisely
the solids for the negative clause $(\neg a)$. The repeated slots leave
the same four stops. [Lean checks the cell equality and fit](../../proofs/PlateReverse.lean)
using the original definitions.

This pose lies outside the open and closed set $A$. It is a physically
different placement of the arm. The full rigid space is therefore disconnected
although $X$ is a point. Choose $D$ above to miss the reversed pose. It
continues to fit after inward trims, and no small trim admits a legal pose
on the boundary of $D$. Thus the full-space claim also fails at small
positive clearance. In both cases it fails already on components.

## Why the gap must depend on the design

The [uniform sliding bound](plate_paths.md#a-sharp-bound-for-trimming-boxes)
does not extend to free rotations. In fact **no positive uniform trim
works** for the family of all box sizes. The following example destroys an
entire nominal loop by a continuous family of legal motions. The maximum
angle used in the family tends to zero.

Choose $m\ge5$ rods. Use the first $k=2$ or $3$ plates for variables
$a_1,\ldots,a_k$. Use the first lane for the clause
$\bigvee_{j=1}^k a_j$ and the last for $\bigvee_{j=1}^k\neg a_j$.
In each of the $m-2$ intervening lanes put a distinct positive unit clause
on a fresh plate, numbered after the first $k$. These force all the
additional plates to true. All clauses are necessary.

The first $k$ bits range over the cube with its all-zero and all-one
vertices excluded, keeping only faces with every corner allowed.

- For $k=2$ these are the two isolated settings $01$ and $10$.
- For $k=3$ this is the unfilled hexagon
  $001,011,010,110,100,101,001$. Its circuit generates $\pi_1(X)=\mathbb Z$.

Keep the wall exact. Use the cell and adjacent-pair cover on all movers,
retreating **every face** a distance

$$
 d=\frac{5}{8m+2}.
$$

In particular $d<1/8$. The sliding space still keeps the classes. We
will show that the inclusion of the entire nominal sliding space $P$ into
the assembled space allowing turns at this gap is **nullhomotopic**.
All the motions used have strict clearance.

### One motion for every starting pose

Begin at any $p\in P$. Hold all rods and all extra plates fixed for now.
For one of the first $k$ plates, write $L=-1-i$, $B=8m+1$, $W=B-L$,
$M=(B+L)/2$ and $Y=3i+1$. Its initial stroke is $r\in[0,1]$. Use
material coordinates $(x,Y+v,z)$ before the stroke. At time $0\le t\le1$
set $s=t/W$, $c=\sqrt{1-s^2}$ and move each point to

$$
\begin{aligned}
 x' &= M+c(x-M)+s(v-1/2),\\
 y'-Y &= 1/2+c(v-1/2)+(1-t)r+s(B-x),\\
 z' &= z .
\end{aligned}
$$

This is a rigid rotation through $-\arcsin s$ about the $z$ direction and
a translation. At $t=0$ the pose is exactly the initial one. At $t=1$ it
is independent of $r$. Apply the formula simultaneously to all $k$ plates,
using their respective widths.

### Checking the entire sweep

The point belongs to a trimmed plate box. Its $v$ lies in $[d,1-d]$.
The motion has

$$
 |x'-x|\le (1-c)W/2+s/2\le s^2W/2+s/2\le s<d .
$$

Thus $(x',z')$ stays strictly inside the transverse footprint of that very
same **untrimmed** box. In particular the plate misses every shaft, whose
projection lies in a window through the plate. The thickness term
$1/2+c(v-1/2)$ is still in $[d,1-d]$ and
$0\le(1-t)r+s(B-x)\le1$, so the plate stays strictly inside its own chamber.
This disposes of the housing, other plates, bars and arms in other chambers.

Only the first and last arms in this chamber remain to check. The extra
rods have only a core in this chamber. Consider a point whose new transverse
position could meet a trimmed arm. Because both projections lie inside the
corresponding nominal material, the original sliding pose must have had
separation in $y$. In particular $r=1$ for the first arm and $r=0$ for the
last. For the next stage, at $t=1$ the following estimates hold regardless
of $r$.

- **First lane.** We have $x'\le6-d$, hence $x\le6$ and $x-L\le9$
  since $i\le2$. The plate satisfies
  $y'-Y\ge1+d-s(x-L)\ge1+d-9s>1-d$.
  The lower arm ends at or below $1-d$ relative to $Y$.
- **Last lane.** We have $x'\ge8(m-1)+d$, hence $B-x\le9$.
  The plate satisfies $y'-Y\le1-d+9s<1+d$.
  The upper arm starts at or above $1+d$ relative to $Y$.

Both use $9s\le9/(8m+2)<2d$. The adjacent-pair cover respects these arm
bounds. Each two-cell box in a rod lies in its core, one end bar or one
arm, since successive protruding layers are separated. The inequalities
are [checked in Lean for the entire interval](../../proofs/PlateTilt.lean).

At full tilt every first and last arm clears its plate for **every** rod
translation in $[0,1]^2$. The intermediate unit-clause arms face empty
layers at the forced settings. Move every rod linearly to its lower left
corner. The cores always fit the windows, including those of the extra
plates, and all lanes stay separate. This ends at one common pose.

The two stages vary continuously in the initial pose. They give the claimed
nullhomotopy. For $k=2$ the two starting components now join, so the assembled
space is connected. For $k=3$ the nominal generator becomes null. If a
basepoint moves during this contraction, attach the basepoint track and its
reverse to each intermediate loop and then cancel the resulting retracing.
Thus the loop also dies **with its basepoint fixed**. No reading agreeing
with the nominal one up to homotopy can recover this class. The argument
does not classify any new loops elsewhere in the enlarged space.

For example $m=64$ gives $d=5/514<0.01$ cell and maximum sine $1/514$.
The static error is tiny, yet the height change across the plate is one
whole stroke. A bound for a fixed box and a bound uniform in box size are
different assertions.

## Arbitrary fine detail

For a **fixed** design take any actual solids lying inside their nominal
solids and containing all the cell cores trimmed by at most $\epsilon$.
With contact allowed, the space reached from the seats lies between the
nominal assembled space and the assembled space for just the trimmed cores.
For small enough $\epsilon$ the composite inclusion is a homotopy equivalence
by the theorem. Its retraction fixes the nominal poses. In particular
different nominal path classes between nominal poses cannot merge. This
uses no regularity of the intervening shapes. The [inverse length
estimate](plate_turn_bounds.md) gives a sufficient numerical threshold
for this direction.

Extra classes can still appear. Here is a version of the
[sliding tab example](plate_paths.md#small-tabs-can-add-loops) that survives
all rotational attempts to undo it.

In fine units with even $n$ units per cell, take the one-plate, no-clause
box. Translate the origin so that the chamber has sides $(2n,2n,6n)$ and
the plate has sides $(2n,n,6n)$ starting at the origin. Retreat both sets
of faces by 8, shrinking the plate and enlarging the room. Attach two tabs
to the plate **near the same corner** and two to the wall. Write $t=n/2$.

| Tab | $x$ | $y$ | $z$ |
|---|---|---|---|
| Moving right | $[2n-8,2n-1]$ | $[n/2,n/2+1]$ | $[6n-16,6n-15]$ |
| Fixed right | $[2n+1,2n+8]$ | $[n/2+t,n/2+t+1]$ | $[6n-12,6n-11]$ |
| Moving top | $[2n-16,2n-15]$ | $[n/2,n/2+1]$ | $[6n-8,6n-1]$ |
| Fixed top | $[2n-12,2n-11]$ | $[n/2+t,n/2+t+1]$ | $[6n+1,6n+8]$ |

Both solids are connected. All material is nominal or recessed, and every
nominal cell retains its core trimmed by 8. Track the displacement $(X,Y,Z)$
of the reference point $p=(2n,n/2,6n)$ in the plate frame. It need not
remain a material point after trimming.

Here is an explicit size sufficient to control rotation. Take $n\ge65536$.
In the $x,z$ rows write $c$ for the diagonal entry and $u$ for the
off-diagonal absolute sum. On the branch $c\ge0$, $14u\le1$ containing
the start, project the whole recessed rectangular plate core into the
enlarged room. If $J$ is the core width or height then

$$
 (n-16)u\le32+J(1-c)\le32+7(n-16)u^2 .
$$

Indeed the other dimensions are at least $n-16$, the room span is $J+32$
and $1-c\le u^2$. Thus $u\le64/(n-16)<1/512$. Both branch inequalities
are strict, so no play from a seat can leave this branch. The two rows
are within $1/256$ of their identity rows in one-norm. The remaining row
is their cross product in the proper order and is within $3/256$. In
fine units each of the two material points

$$
 p+(-3/2,1/2,-31/2),\qquad p+(-31/2,1/2,-3/2)
$$

therefore has displacement differing from $(X,Y,Z)$ by less than $1/4$
in each coordinate, since $16\cdot3/256<1/4$.

The map $(Y-t,\min(X,Z)-4)$ cannot hit zero. If $Y=t$, $Z=4$ and
$X\ge4$, the first material point is strictly in the right wall tab or
its solid continuation past $2n+8$. Its $y,z$ are within $1/4$ of the
centers of the two narrow bands, and its $x$ exceeds $2n+1$. If $Y=t$,
$X=4$ and $Z\ge4$, the second point does the same at the top wall. The
argument covers arbitrary simultaneous rotation and displacement.

Now use pure translations around the rectangle $0\le X=Z\le8$,
$t-2\le Y\le t+2$. On the two legs at fixed $Y$ the bands miss in $y$.
At $X=Z=0$ the tabs miss in the outward directions. At $X=Z=8$ they miss
tangentially. The opposite pairs stay clear, the recessed plate core
never reaches a wall tab and the moving tips stay inside the room. This
loop reaches the ordinary stroke at $X=Z=0$ and winds once under the
displayed map. It cannot contract in the assembled space. The nominal
space was an interval. Repeating the wall pairs at stations separated by
8 along the stroke gives independently detected winding numbers, with
error $8/n$ in cell units.

This example uses features whose locations and widths change with $n$.
It lies outside the fixed box cover used for the positive result.

## Verification and scope

The free-motion theorem is a written proof. The following files check
specific parts of it in Lean 4.12.0 with the standard library.

- [PlateTurns](../../proofs/PlateTurns.lean) checks the row lock, exposed
  patch, strict stop obstruction, lane containment and nested intervals
  during unrolling over an ordered ring. See `slot_lock`, `end_patch`,
  `stop_blocks_roll`, `arm_lane` and `unroll`.
- [PlateReverse](../../proofs/PlateReverse.lean) checks `reversal`,
  `same_shapes` and `other_assembly` against the original unit solids.
- [PlateTilt](../../proofs/PlateTilt.lean) checks the continuous sweep's
  pointwise bounds and its common final plate pose, including `footprint`,
  `chamber`, `left_arm`, `right_arm` and `finish`.
- [PlateMargin](../../proofs/PlateMargin.lean) checks `tab_row` for the
  corner example and the transverse margins of the
  [inverse length estimate](plate_turn_bounds.md).
- The [sliding results](plate_paths.md#what-was-checked) establish the
  homotopy equivalence and path statements used at the end of the retraction.

From the repository root one can rebuild the additional proofs with

```sh
set -e
cache="$(mktemp -d)"
export LEAN_PATH="$cache"
for unit in OneBody PlatesOnRods PlateTurns PlateReverse PlateTilt PlateMargin; do
  lean -R proofs -o "$cache/$unit.olean" "proofs/$unit.lean"
done
```

A second, separate build of PlateTurns, PlateReverse, PlateTilt and PlateMargin
with Lean 4.12.0 gave no errors. Each file uses at most the axioms `propext`,
`Classical.choice` and `Quot.sound`. None uses `sorry` or `native_decide`.

[Exact fixture checks](../../lab/test_plate_turns.py) run with
`python3 -B lab/test_plate_turns.py -v`. They use rational rotations of
both signs, check all starting cubes for the two active clauses of the
long-plate examples and verify the tab paths at two scales. They supplement
the general proofs.

The derivation of the inequalities from continuous rigid motions, the
topological arguments, the family of long boxes and the winding obstruction
are written arguments. The model does not address friction, applying forces,
flexing parts, joining the housing or measuring actual print error. There
has been no physical trial.
