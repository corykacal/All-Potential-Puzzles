# Continuous turns with a uniform capture guarantee

The [rhombic chamber construction](tilt_solid.md) also works when the
drive rotates continuously between commands. The turn can take any
route on the sphere of directions, including a reversal. What needs
to be small is the distance a freely moving bead could travel during
the turn. **The allowed turn and direction errors are independent of
maze size, run length and word length.** The required hold time grows
linearly with the length of a run.

There is a complementary obstruction. On a two-chamber board, slowly
turning at constant angular speed along a shortest arc can give the
wrong chamber even when both endpoint directions are exact.

The [full-tilt automaton model of Fekete et al.](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=5)
assigns transitions to cardinal moves. Here the experimental question
is when a rotating drive produces those discrete settled observations
for one sphere, including from an unknown starting cell.

## Command schedule

Use one sphere, exact [geometry and motion](tilt_solid.md#geometry-and-motion)
and the same settled-cell observations. Write $F$ for the set of feasible
centers. The drive $f(t)$ is the free velocity in board coordinates, in
length per time. At a contact the actual velocity is its Euclidean
projection onto the tangent cone of $F$. Drives are bounded and
piecewise continuous. They can be continuous over the entire word.
Assume no inertia, dry friction or extra forces from moving the board.
The controller observes only after each hold. A turn and hold together
cost one command.

For radius $r$, tube half-width $a$, chamber parameter $B$ and pitch $P$,
require $0<r<a$, $B>2a+2r$, $P>2B+2r$. Define

$$
d=B-\sqrt2 r,\qquad M=\min(P/2-d,\ B-2a).
$$

Start at the center of a chamber or any of its blocked tips. For the
next signed unit axis $e$ use the following protocol.

1. Turn with $\int |f(t)|\,dt\le L$. No direction restriction applies.
2. Hold $f(t)=\lambda(t)e+w(t)$ with $\lambda(t)\ge s>0$ and
   $|w(t)|\le\eta$. Define $c=s/3-\eta$. Require

$$
\boxed{\quad c>0,\qquad L+\eta P/c<M.\quad}
$$

**Theorem.** If the commanded run crosses $n$ grid edges, the bead is
at the exact forward tip of the intended final cell after a hold of
at most

$$
T_n=(nP+2d+L)/c .
$$

It stays there under any further admissible hold. One can use the
longest run on the board for a single clock setting, including when
the starting pad is unknown. The theorem applies inductively to every
finite command word, including blocked moves and reversals.

For free speed in $[s,S]$ and angular error at most $\alpha$ in a
hold, one may take $\eta=2S\sin(\alpha/2)$. A turn lasting $\tau$ with
speed at most $S$ permits $L=S\tau$. For example, follow a shortest
great-circle arc through angle $\theta\le\pi$ using fraction
$3u^2-2u^3$ of the angle at elapsed fraction $u$ of $\tau$.
This has zero endpoint angular rates and peak rate $3\theta/(2\tau)$.
For opposite directions choose either of the other axes as the
midpoint. The constant-speed-magnitude version keeps gravity strength
fixed. The error bound concerns the actual drive, including any error
in realizing that path.

### Numerical prediction for the example geometry

Take the [generator's example](../../lab/tilt_solid.py) dimensions
$(P,B,a,r)=(10,4,1.25,0.5)$ millimetres. Suppose the free speed in
a hold is between $0.95$ and $1.05$ mm/s and the direction is within
one degree. Then $\eta=0.02$ mm/s suffices. Allow a $0.4$ second
turn with free speed up to $1.05$ mm/s, so $L=0.42$ mm. We obtain
$M=1.5$ mm, $c\approx0.29667$ mm/s and a spare transverse margin
of about $0.40584$ mm. The certified hold for a five-edge row rounds
up to $193$ seconds. This is a conservative bound under assumed
mobility. It is not a measured completion time or a manufacturing
tolerance. The slow reversal counterexample below uses the same
dimensions and a unit free speed over $752$ seconds.

## Local contact geometry

Work in the pitch cube of the current cell, with coordinates relative
to its center. A port is an open passage on a signed axis. Even in a
neighborhood of the whole bead, the local void is just the chamber
and its incident half-infinite square tubes. Indeed $P/2-r>B>a$
excludes all other chambers and nonincident grid links. Extending an
incident tube beyond its far endpoint makes no local change. This
description works from either cube on a shared boundary.

For two distinct coordinates choose signs and write the resulting
signed coordinates as $u,v$. Locally the closed exterior of the void
is the union of the following twelve closed wedges, one per signed
pair of axes.

$$
u+v\ge B,\qquad
u\ge a\ \text{if the positive }v\text{ port exists},\qquad
v\ge a\ \text{if the positive }u\text{ port exists}.
$$

The remaining coordinate is unrestricted. The strict versions lie
outside the chamber and all ports, since at least one of $u,v$ exceeds
$a$. Conversely, outside the void choose the largest and second
largest absolute coordinates with signs making them positive. Their
sum exceeds $B$, and a port along the larger would require the smaller
to exceed $a$ to be outside. Taking closures gives the description.

At a feasible center $p$, an active unit normal $n=(b-p)/r$ points
toward a nearest exterior point $b$ at distance $r$. On a wedge
containing $b$ this is the direction from $p$ to its nearest point on
that convex wedge. There are only two types, up to exchange of axes.

* On the sloping face the components in the signed axes are
  $(1,1)/\sqrt2$. Both signed coordinates of $p$ are nonnegative.
  Indeed if $u(p)<0$, then $u(b)<r/\sqrt2<a$, so the $v$ port is
  absent. Moving from $p$ by $r(-1,1)/\sqrt2$ would be strictly inside
  the wedge with $u$ reversed. Its signed sum is strictly larger than
  $B$, and its $v$ coordinate is $v(b)>B-a>a$. An exterior point
  strictly closer than $r$ would follow.
* At the threshold $u(b)=a$ imposed by a $v$ port, the components
  are $(h,k)$ with $h\ge k\ge0$, $h^2+k^2=1$. This includes the flat
  tube wall and the rounded center trajectory at the lip. The
  inward wedge normals are $(1,0)$ and possibly $(1,1)$, and both
  thresholds cannot be active since $B>2a$. Here $u(p)\ge a-r>0$
  and $v(p)\ge B-a-r>0$.

Every active normal has the sign of the corresponding center
coordinate wherever that coordinate is nonzero. A zero coordinate
can contribute to the normal only in the face case. For any axis
without a forward port, the largest possible signed center coordinate
is $d$, with equality only at the tip. To see this, add $r/\sqrt2$
along that axis and along the sign of either transverse coordinate.
If the axial coordinate exceeds $d$, or equals $d$ with a nonzero
transverse coordinate chosen, the resulting point is strictly inside
the corresponding wedge. The tip itself fits in the eroded chamber.

## Well-posed motion under changing drive

At a contact take the vector of signs of $p$ with zeros retained
and normalize it. Its dot product with every active normal is at
least $1/2$. If the normal is supported on nonzero coordinates the
bound is at least $1/\sqrt3$. Otherwise one component of a face
normal contributes $1/\sqrt2$ and the sign vector has length at most
$\sqrt2$. The origin has no contact.

Thus the [tangent and projection argument](tilt_solid.md#why-this-is-the-unique-motion)
applies globally here. The tangent cone is the intersection of
$n\cdot v\le0$ over active normals. Its polar consists of their
nonnegative combinations, with coefficient sum at most twice the
norm of the combination. The residual $f-\dot p$ is such a combination
and has norm at most $|f|$. In particular $|\dot p|\le |f|$.
For any feasible $q$,

$$
(f-\dot p)\cdot(q-p)\le |f|\,|q-p|^2/r .
$$

This follows by expanding $|b-q|^2\ge r^2$ for each contact.
Applying it in both directions gives uniqueness by Grönwall. For
existence, use the same nearest-point steps as in the linked proof
with the average drive on each time step. Those averages converge
in $L^2$ on finite intervals. The residual inequality passes to the
limit with the common bound $\sup |f|$ in place of $|f|$, giving a
polar residual. Orthogonality follows by differentiating along the
feasible path in both time directions. This uses the Euclidean
projected dynamics setting also studied in
[Hauswirth, Bolognani and Dörfler, Theorem 6.13](https://arxiv.org/pdf/1809.04831#page=19).
The time-dependent estimate here follows from the contact calculation.

## A lower bound on forward speed

Take the commanded axis as positive $x$. Measure $y,z$ transversely
from its row. During the hold the positive part of each signed
transverse coordinate grows at rate at most $\eta$, almost everywhere.
Indeed the residual is a nonnegative combination of normals with the
same sign as that coordinate whenever it is positive. At zero use
the almost-everywhere derivative rule for positive parts.

Assume for now that in the current pitch cube every transverse
coordinate in the direction of a present port is less than $B-a-r$.
At any point other than the forward blocked tip,

$$
v=(1,-\operatorname{sgn}y,-\operatorname{sgn}z)
$$

is tangent, taking $\operatorname{sgn}0=0$. Every normal with
nonpositive $x$ component has nonpositive dot product with $v$.
For a face normal with positive $x$ component the transverse
contribution cancels that component. If the transverse coordinate
were zero, the forward port would be absent and $x=d$, the excluded
tip. For a lip or tube normal with positive $x$ component, $x$
cannot be its threshold coordinate. That would require a transverse
port with signed position at least $B-a-r$. Hence its transverse
component dominates the axial component, again giving a nonpositive
dot product.

Writing $\Pi$ for projection onto this tangent cone,
$|\Pi e|\ge e\cdot v/|v|\ge1/\sqrt3$. Orthogonality gives
$e\cdot\Pi e=|\Pi e|^2$. Nonexpansiveness of projection onto a
closed convex cone now gives

$$
\dot x=e\cdot\Pi(\lambda e+w)\ \ge\ \lambda/3-|w|\ \ge\ c .
$$

At the forward blocked tip the four active face normals give
$u_x\le-\max(|u_y|,|u_z|)$ for every tangent direction $u$.
Its dot product with the drive is nonpositive since
$\eta<s/3<s/\sqrt3$. Therefore projection is zero and the exact
tip is absorbing for the rest of the hold.

## Why errors do not accumulate along a row

The turn displaces the bead by at most $L$. It stays inside its
starting pitch cube since $d+L<P/2$. Just after the turn both
transverse magnitudes are at most $d+L$. In a direction with an open
transverse port the positive part is at most $L$, since the old
blocked tip cannot have pointed into that port.

For the first $P/c$ time units in this cube the magnitudes stay
strictly below $P/2$ and the positive parts toward ports stay below
$B-a-r$. The latter follows from $L+\eta P/c<B-2a<B-a-r$.
The forward speed estimate therefore holds until the next forward
cube boundary or capture. Neither a backward nor a lateral escape
is possible. The axial distance is less than $P$, so this event
occurs within the stated time.

On every forward boundary the entire central cross section of the
bead lies in the connecting square passage. Both transverse
magnitudes are thus at most $a-r$. This **resets the estimate**.
In the next cube, over another $P/c$ time units, they remain below
$a-r+(B-2a)=B-a-r<P/2$, regardless of which side ports are present.
Progress continues. Formally, the bounds hold up to any first
violation or exit, and their strict margins exclude a first
violation. Induct over the row. The last chamber ends at its tip.
The total forward distance from the end of the turn is at most
$nP+2d+L$, proving the time bound.

## A slow reversal can change the answer

Connect just two rooms along positive $z$. Start at the lower room's
positive $x$ tip. A command toward negative $x$ should stay in that
room. Instead turn a unit drive continuously as

$$
f(t)=(\cos(\pi t/T),0,\sin(\pi t/T)),\qquad 0\le t\le T.
$$

If $T\ge18\pi(P+d)$ the bead ends up in the **upper** room.
The lower-room $z$ coordinate cannot become negative while the
vertical drive is nonnegative. Whenever $z<0$ the normal sign rule
would give $\dot z\ge0$. In the angular interval within $1/6$
radian of vertical the drive differs from positive $z$ by at most
$1/6$ in norm. There are no transverse ports for this axial run.
Thus upward speed is at least $1/6$ until capture, and the interval
lasts $T/(3\pi)\ge6(P+d)$. This suffices to reach the very top
and hold there through that interval.

The same sign argument now prevents descending below the upper
room's center plane during the remaining turn or the negative $x$
hold. Its only transverse port points downward. The forward speed
bound for negative $x$ therefore takes the bead to the upper room's
negative $x$ tip. This failure uses no dwell at an intermediate angle.

## Reproducibility and limits

Run `python -B lab/test_tilt_turn.py`. The
[checks](../../lab/test_tilt_turn.py) exercise the 36 signed-axis changes,
the numerical bounds and the local cone inequalities on 12,288 sample
cases over all 64 port patterns. They also check a contact at which
the axial projection factor $1/3$ is attained, and a tube wall that
would block axial progress without the transverse condition.
These are finite checks of a mathematical model. No physical test, Lean verification
or historical priority is claimed. A rotating real enclosure can
introduce other accelerations, and contact friction, rounded tips or
unmodeled flow can defeat the projection law. The turn bound is
sufficient, with no assertion of an optimal turning speed.
