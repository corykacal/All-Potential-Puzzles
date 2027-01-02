# How small a gap prevents lost solution classes?

The [free rotation theorem](plate_turns.md) gives a homotopy equivalence for
sufficiently small inward trims of a fixed box cover. Its threshold comes
from a finite semialgebraic argument. Here is an explicit bound for the
direction that rules out shortcuts. It works with much rougher parts.

## An inverse length bound

Use the [plates and rods](plate_turns.md#what-the-housing-forces-at-zero-gap)
with $N$ plate slots and $m$ rod lanes. In cell units put

$$
 L=\max(8,\ 8m+N+2,\ 3N+m+2,\ N+5),\qquad
 d=\frac{1}{10^6 L}.
$$

Each actual solid, including the fixed wall, is contained in its nominal
solid and contains every one of its nominal unit cells trimmed by $d$ on
all faces. The material in between may vary arbitrarily. All parts are
rigid, all poses in $SE(3)$ are allowed, motions may be simultaneous and
contact is legal. The exterior wall has the same cell-core guarantee.
Use the original seats and the components reached from them.

**Theorem.** Track the displacement $r_i$ of the center of each plate's
outer box in the stroke direction. Report

$$
 f_i=\max(0,\min(1,2r_i-1/2)).
$$

For every assembled pose, $f$ lies in the legal cubical plate space $X$.
On nominal sliding poses this reading is homotopic to the usual plate
reading, fixing all seat readings. Consequently

- seats are joined by a rigid motion exactly when they are joined by whole
  slides,
- no two different nominal solution classes between fixed seats become the
  same, including loops at any seat,
- every class in $X$ between the displayed endpoints still occurs.

Extra classes in the same displayed class are possible. The bound prevents
loss of the original classes. It does not exclude [additional loops from
small tabs](plate_turns.md#arbitrary-fine-detail). The constant is conservative.
The order $1/L$ is best possible over all sizes. For the
[long-plate examples](plate_turns.md#why-the-gap-must-depend-on-the-design)
$N=m-2+k$ with $k=2$ or $3$, so $L$ grows linearly in $m$. A trim
$5/(8m+2)$ there already joins components or kills a loop.

## Turning a missing collision into a distance bound

For a legal pose, consider the **nominal** solids at its rigid transformations.
Put $a=10d$ and $h=3a$. Two such solids cannot both contain a ball of
radius $a$. For each of the six coordinate directions of the two local cell
grids, remove from the ball the slab within $d$ of a grid plane. At most
one plane per direction matters since $2a+2d<1$. Each slab removes volume
at most $2d\pi a^2$, even when the two grids have different orientations.
Their total is at most $12d\pi a^2<4\pi a^3/3$. A remaining interior point
is strictly inside both trimmed cells, an actual collision.

It follows that a point of one nominal solid cannot lie at depth greater
than $h$ in another. Indeed, in one of its unit cells move the point inward
as needed to distance at least $a$ from every face. This costs at most
$\sqrt3\,a$. A ball of radius $a$ about the result would lie in both
solids. In particular every nominal point of a moving part is within $h$
of the closed nominal hollow. The proof below uses

$$
 hL=3/100000,\qquad 16hL<0.001,\qquad h+128hL<0.01 .
$$

## Keeping all orientations under control

The following tests describe a closed region about the seats. We show that
at a legal pose satisfying them, every inequality has strict slack. By
continuity no play from a seat can cross the boundary. All decimal constants
in the tests are exact rationals.

### Plate tests

Write $R$ for the plate rotation and take the original outer box center as
reference. For each of rows $x,z$ let $u_j$ be the sum of the absolute
values of the two off-diagonal entries. Impose

- $R_{xx},R_{zz}\ge0$ and $u=\max(u_x,u_z)\le 0.001/L$,
- both transverse center shifts of magnitude at most $0.01$,
- stroke displacement of the center $-0.01\le r\le1.01$.

For any unit row with nonnegative diagonal $c$ and off-diagonal sum $v$,
$1-c\le v^2$. The first and third rows differ in one-norm from the unit
rows by at most $2u$. The middle row is their cross product in the proper
order, so its error is at most $4u+4u^2\le5u$. Every point therefore
differs from its position in the ideal translation by $r$ by at most
$0.015$ in any coordinate, since its offsets from the center are at most $L$.

In particular each outer corner is still near its own chamber, far from
the windows of adjacent walls. The distance bound puts all eight inside
the chamber enlarged by $h$ in each direction. For an outer dimension
$J=W$ or $H$, the projection of the corners has width at least
$Jc+v$, since the other dimensions are at least one. Thus

$$
 v\le 2h+J(1-c)\le 2h+Jv^2,\qquad Jv\le0.001.
$$

So $v\le4h<0.001/L$. The transverse center error is at most
$h+Jv^2/2<0.01$. In the stroke direction the projected thickness is
at least $1-5u$, so $-h-5u/2\le r\le1+h+5u/2$. All plate tests are strict.

### Rod tests

For a rod use the center of the core in the first end bar as reference.
Its position in lane coordinates is $(x,-1/2+b,z)$. Put
$u=|R_{yx}|+|R_{yz}|$. Impose

- $R_{yy}\ge0$, $u\le0.001/L$ and $|b|\le0.01$,
- for the roll $S$ defined below, $c\ge4/5$,
- the ideal rolled core and end bar centered at the transverse reference
  $(x,z)$ fit their respective window and end room enlarged by $0.01$
  on every transverse side.

To define $S$, project $Re_x$ onto the $xz$ plane and normalize it.
This never vanishes in the stated range of $u$. Use the unique proper
rotation fixing $e_y$ that takes $e_x$ to this unit vector. Write $c,s$
for its cosine and signed sine as in the [roll calculation](plate_turns.md#why-a-rolled-arm-cannot-pass-a-stop),
and $q=|s|$. The error in the $x$ and $y$ columns of $R$ relative to $S$
is at most $2u$ each in Euclidean norm, since their respective cosines
are $\sqrt{1-R_{yx}^2}$ and $R_{yy}$. The cross product bounds the last
column's error by $4u$. Each coordinate of every rod point relative to
the reference is bounded by $L$. Its error from the ideal roll with
$b=0$ is at most $8Lu$ transversely and $8Lu+|b|$ longitudinally.
These are at most $0.008$ and $0.018$.

The bar height gives $c+3q\le2.02$, hence $q<0.41$ and $c>0.9$.
Use the [end patch](plate_turns.md#a-tight-pair-of-walls) again.
Throughout it the ideal horizontal coordinate is at least
$2-0.01+5c/2+3q/8>4.24$ and at most $4+0.01+7c/4-3q/8\le5.76$.
The error of $0.008$ leaves the patch far from any adjacent window.
In $y$ it lies within $0.018$ of the first end room's interval.
The hollow distance bound therefore confines it to $[-1-h,h]$ in $y$.
Consequently

$$
 R_{yy}+u/4\le1+2h,\qquad u\le8h+4u^2,\qquad u\le16h.
$$

The center of the patch is at transverse offset $(17/8,0)$ from the core.
Its $y$ displacement is $b+(17/8)R_{yx}$ and has magnitude at most
$h+(1-R_{yy})/2$. Thus $|b|\le h+3u<0.01$.

Finally take slices of the nominal rod initially at $y=1/2$ for the core
and $y=-1/2$ for the bar. Their possible $0.018$ longitudinal error keeps
them in the middle of the first wall and end room. The enlarged transverse
tests and the separation of lanes ensure that only their own openings
are nearby. By the hollow bound the actual projections of these nominal
slices fit the respective openings enlarged by $h$. Thus the ideal rolled
projections fit with errors at most $h+8Lu\le h+128hL<0.01$.
Every rod test is strict. This finishes the confinement argument.

## At least one literal is read at its true stop

Suppose some nonempty clause without opposite signs has no literal pinned
true by $f$. Then for each of its arms the translated plate of stroke $r$
overlaps the arm in $y$ by at least $1/4$. Indeed a positive literal would
be pinned at $r\ge3/4$, a negative one at $r\le1/4$, and
$-0.01\le r\le1.01$.

Use the ideal rolled arm with reference $(x,z)$ above. We will choose one
point in its transverse rectangle that lies well inside **some** stop or
the solid band above or below the aperture. When $x\le3$ use the short
segment in material coordinates

$$
 (a',b')=(-2.4,b'),\quad -0.1\le b'\le0.1.
$$

When $x>3$ take $a'=2.4$ instead. In the first case the ideal horizontal
coordinate $X=x+ca'-sb'$ satisfies

$$
 0.09 \le 2-0.01-1.9c+0.4q \le X
 \le 3-2.4c+0.1q<0.89.
$$

Here the lower bound uses the enlarged core window
$x\ge2-0.01+(c+q)/2$. In the second case the same estimate holds for
$6-X$. In either case the vertical coordinate $Z=z+sa'+cb'$ stays
between $-0.5$ and $2.5$, by the vertical core bounds and
$0.4c-1.9q-0.01>-0.5$. Its endpoints are separated in height by
$0.2c\in(0.18,0.2]$. They cannot both be within $0.08$ of integers,
whether those integers agree or differ. Choose the better endpoint.

If $Z$ is below 0 or above 2, every named plate has material there. In the
bottom row take the plate of slot 0 on the left or slot 1 on the right.
In the top row take slot 2, which places both stops. This works also
when slots are repeated. There is an arm in the corresponding layer.
In that arm choose the midpoint of the overlap in $y$. Its ideal position
is at least $0.08$ from every face of the corresponding translated plate
cell, since the longitudinal margin is at least $1/8$.

In the two actual poses of the **nominal** solids, the arm point moves
by at most $0.018$ per coordinate from that ideal position. The corresponding
point of the plate cell moves by at most $0.015$ per coordinate. Their
separation is at most $\sqrt3(0.018+0.015)<0.06$ in Euclidean norm.
Rotating the cell preserves the $0.08$ interior ball at its chosen point.
The nominal arm point therefore lies more than $0.02>h$ inside nominal
plate material, contradicting the distance bound.

Thus each such clause has a literal pinned true by $f$. Tautologies impose
no condition and an empty clause has no seat. Every corner of the smallest
face containing $f$ satisfies the list, so $f$ lands in $X$.

## What this certifies

On $P$ the segment from the true stroke vector to $f$ stays in the same
legal face because $f$ fixes the stops. It fixes every seat reading.
Therefore the composite of inclusion and $f$ induces the original
[sliding bijection](plate_paths.md) on the classes between any two seats.
Inclusion is injective on these classes, and $f$ is surjective. If a play
joins seats, its reading joins their plate vertices, which gives a legal
edge walk and a whole-slide realization. Conversely all the original
slides remain available.

There is a price consequence. With nonnegative weights, charge the sum of
weighted variations of the reported coordinates. For each displayed class
between seat readings the least price remains the least weighted flip cost
of a walk in that class. The [walk bound](plate_paths.md#reading-a-continuous-play-and-its-price)
applies to every displayed path in $X$. An ordinary realization of an
optimal walk attains it since the calibration traverses each reported
stroke monotonically from stop to stop. Different physical classes with
the same displayed path need not have the same minimum.

This is a written geometric proof. [PlateMargin](../../proofs/PlateMargin.lean)
checks the small row estimate and the side column, vertical band and
two-probe inequalities in hundredths of a cell. See
[the build instructions](plate_turns.md#verification-and-scope).
The estimate gives no numerical threshold for
excluding new physical classes. That stronger conclusion uses the
[fixed-cover theorem](plate_turns.md#small-clearances-with-independent-face-retreats)
and its design-specific threshold.
