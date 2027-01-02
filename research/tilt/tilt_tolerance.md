# How much wall error can a tilt command tolerate?

**The chamber reached by a command is stable under arbitrarily small
Hausdorff errors of the solid, with an explicit bound independent of
maze size. Exact finite-time rest can fail under arbitrarily small
errors.** The distinction changes how to read the puzzle. Sample the
chamber after a specified hold. The bead can keep moving in a small
region at the intended tip without changing either that answer or the
launch guarantee for the next command.

This extends the [continuous turn theorem](tilt_turn.md). The proof
uses a sphere of positive radius. A small wall displacement limits how
much a contact normal of the sphere can change, even without a bound
on the slope of the wall. A weighted sum of two transverse offsets
then limits drift while the bead passes a side opening.

## Reference solid and error model

Use the [rhombic rooms and square passages](tilt_solid.md#geometry-and-motion).
Allow independent variations of the following reference dimensions.

* Centers form a Cartesian product grid. Each spacing on each axis
  lies in $[P_-,P_+]$. A pitch box extends to the midplanes between
  adjacent grid positions, including positions with no open cell.
* Room $i$ has parameter $B_i\in[B_-,B_+]$. Every edge has a centered
  square passage of constant half-width $a_e\in[a_-,a_+]$ along that
  edge. Different edges can use different widths.
* The bead is a sphere of fixed radius $r\in[r_-,r_+]$.

Let $D$ be the closed exterior of this void, including the walls and
everything outside the board. The actual obstacle is any closed set
$D'$ at two-sided Hausdorff distance at most $\delta$ from $D$. Every
point of either obstacle must be within $\delta$ of the other. This
is a bound on the entire solid, including internal surfaces. It is
not inferred from the dimensions of its outside box. For instance,
if each of a finite collection of solid parts moves by at most
$\delta$ pointwise, their union satisfies the bound, with unmoved
exterior material included on both sides.

The actual feasible set is $F'=\{p:\operatorname{dist}(p,D')\ge r\}$.
Use the same overdamped Euclidean projection law, one bead, no dry
friction or inertia. The turn has free travel budget
$\int|f(t)|\,dt\le L$. The hold drive in board coordinates is
$f(t)=\mu(t)e+w(t)$ for the commanded unit axis $e$, with
$\mu(t)\ge s>0$ and $|w(t)|\le\eta$. The drive is bounded and piecewise
continuous. A turn and hold cost one command.

## A sufficient certificate

All dimension intervals are positive. Set

$$
R=r_- -\delta,\quad U=r_+ +\delta,\quad
\sigma=\sqrt2\,\delta,\quad \kappa=2\sqrt{\delta/r_-}.
$$

Require $\delta\ge0$, $R>0$ and

$$
a_->U+\sigma,\qquad B_->2a_+ +2U,\qquad P_->2B_+ +2U .
$$

Write $D_* = B_+-\sqrt2 R$ for the largest possible blocked-axis
extent, and $K=B_- -a_+ -U$ for the coordinate at which a side
opening might obstruct forward travel. Choose two dimensionless
numbers $1\le k\le2$ and $0\le \lambda\le1$. With
$g=\sqrt{1+\lambda^2}$ require

$$
\kappa\sqrt{1+2k^2}\le (k-1)/\sqrt2,\qquad
\kappa g\le\lambda/\sqrt2 .
$$

Finally check

$$
\begin{aligned}
c &= s/(1+2k^2)-\eta>0,\qquad D_*+L<P_-/2,\\
A &=2\sigma+\lambda D_*+gL,\\
J &=(1+\lambda)(a_+-R-\sigma),\\
\sigma+\max(A,J)+g\eta P_+/c &<K .
\end{aligned}
$$

**Theorem.** Start at a chamber center or in a blocked tip region
defined below. If the discrete command crosses $n$ edges, then after
a hold of duration

$$
T_n=(nP_+ +2D_*+L)/c
$$

the bead is in the forward tip region of the intended chamber. It
remains there throughout any longer admissible hold. For a blocked
direction, write $x$ for the corresponding signed local coordinate.
The tip region is the portion of $F'$ in this pitch box with

$$
x\ge b_i=B_i-\sqrt2(r+\delta)-\sigma.
$$

It lies in a box of axial length $3\sigma$ and transverse half-width
$3\sigma$. In particular its size depends on the residual wall
error, even when the actual room size and bead radius are unknown.
These bounds apply to the next command from **every** point of the
region, so they compose for an arbitrary finite word. A clock can
use the largest $n$ available on the board. At $\delta=0$ take
$k=1,\lambda=0$ and the tip is a single point.

**Consequence for the puzzle rules.** The bound depends on the
dimensions and drive, with no requirement on which of the six ports
are present at any cell. Use the longest-run clock and read one cell
at the end of each command. The resulting sequence is the discrete
cell sequence for every signed-axis word. In particular the
[three-tilt construction](tilt_three.md#statement-and-cost) retains
its first returns, shortest words and multiplicities. Here words count
axis labels, identifying continuously many realizations of a turn.
The [unmarked junction reduction](tilt_three.md#compiling-arbitrary-finite-degrees)
therefore gives the same first-return transfer for arbitrary finite
simple directed graphs. Mid-turn observations, identifying a mark on
an opaque object and physically reloading a bead are separate issues.

### Example in millimetres and seconds

| Quantity | Allowed range or value |
|---|---|
| Grid spacings | 9.9 to 10.1 |
| Room parameters | 3.95 to 4.05 |
| Passage half-widths | 1.20 to 1.30 |
| Sphere radius | 0.49 to 0.51 |
| Additional two-sided wall error | 0.001 |
| Turn travel budget $L$ | 0.42 |
| Hold lower speed $s$ and error $\eta$ | 0.95 and 0.02 |

With $k=1.30$ and $\lambda=0.15$, the guaranteed forward speed is
above 0.1968 mm/s, the last inequality has over 0.1688 mm of slack
and the five-edge hold rounds up to 293 s. The transverse half-width
is below 0.00425 mm. The extra wall error here is **one micrometre**
after fitting the allowable reference dimensions. The slack in the
last inequality cannot be spent as additional wall error without
rechecking the other conditions. This is a conservative mathematical
example, with no claim that ordinary printing attains it.

### Choosing the weights and finding the largest certified error

The two weights are proof parameters. There is no need to search a
two-dimensional space. At fixed $\delta$ the smallest admissible $k$
maximizes $c$. The smallest admissible $\lambda$ minimizes $g,A,J$.
With $q=\kappa^2$ the joint angular tests have a solution exactly when
$q\le1/18$, and the best choices are

$$
k_{\min}=\frac{1+\sqrt{6q-8q^2}}{1-4q},\qquad
\lambda_{\min}=\sqrt{\frac{2q}{1-2q}}.
$$

Indeed $(k-1)/\sqrt{2+4k^2}$ increases up to $1/\sqrt{18}$ at
$k=2$. Squaring each angular test and solving gives the formulas.
Both minima increase with $\delta$. Under these choices all the
remaining tests become weakly harder as $\delta$ grows. For the
midplane term, group the two occurrences of $\sigma$ as

$$
\sigma+J=(1+\lambda)(a_+-r_-)
       +[1+(1-\sqrt2)\lambda]\delta .
$$

This increases separately in $\delta$ and in $\lambda$ while the
geometry inequalities hold. Thus bisection finds the supremum
covered by this certificate for fixed dimensions and drive bounds.

In the table above, $0.0017$ mm passes with $k=1.363$ and
$\lambda=0.17$. At $0.0018$ mm one must have $k>1.374$ and
$\lambda>0.174$. Even using those overly favorable lower bounds, the
contribution from $A$ alone violates the last inequality by over $0.026$ mm.
The checker encloses these comparisons using rational arithmetic.
This brackets the **certificate's** limit between 1.7 and 1.8
micrometres. A physical failure threshold may be different.

## From rough walls to controlled contact directions

The distances to $D,D'$ differ by at most $\delta$. Consequently
an actual feasible center fits a reference sphere of radius
$r-\delta\ge R$. Each chamber center is feasible even for the
largest bead, by clearance in the reference chamber. In the pitch
box of an open cell the reference exterior within distance $U$ of
the bead center is exactly the union of the local
[wedges](tilt_turn.md#local-contact-geometry) in that neighborhood.
Other chambers and nonincident passages are farther away since
$P_-/2-U>B_+$. For signed coordinates $u,v$ of distinct axes the
wedge is

$$
u+v\ge B_i,\qquad
u\ge a_v\text{ if the }v\text{ port exists},\qquad
v\ge a_u\text{ if the }u\text{ port exists},
$$

where a port means an outgoing passage on that signed axis and
$a_v$ is its half-width. The two thresholds cannot bind together.
The description still works for unequal widths. Outside the void
choose the two largest absolute coordinates. The larger exceeds
$a_+$, and if it has a port, the second must exceed that port's width.
Conversely the strict wedge inequalities put the point outside all
ports. Take closures.

If a signed coordinate $x$ has no port, then throughout this box

$$
x\le d_i=B_i-\sqrt2(r-\delta).
$$

In fact when $x>a_+$ one also has $x+|y|\le d_i$ and
$x+|z|\le d_i$ for the two transverse coordinates. Otherwise add
$(r-\delta)/\sqrt2$ on $x$ and on the offending transverse sign.
The result lies strictly inside a wedge, contradicting reference
clearance. Since $b_i>a_+$ and $d_i-b_i=3\sigma$, this proves the
claimed tip box.

Take any actual contact $b'\in D'$ at distance $r$ from $p$, with
unit normal $n'=(b'-p)/r$. Choose $b\in D$ within $\delta$ of $b'$.
Project $p$ onto a reference wedge containing $b$ to obtain $q$,
$\rho=|q-p|$ and $n=(q-p)/\rho$. The projection stays within $U$,
so $r-\delta\le\rho\le r+\delta$. Convexity of this one wedge gives

$$
n\cdot(b-p)\ge \rho,\qquad
n\cdot n'\ge(\rho-\delta)/r\ge1-2\delta/r,\qquad
|n-n'|\le\kappa .
$$

The reference vector need only point to a **nearby** wedge. It need
not be one of the nearest contacts in the reference maze. This avoids
assuming that a particular face stays active.

### A local limit on improving the angular estimate

The square root cannot in general be replaced by a linear dependence
on $\delta$ for individual contacts. Work well inside one broad flat
face with normal $n$ pointing into the obstacle. Take $r=r_-$,
$0<\delta<r/4$, and a center $p$ at nominal distance $r-\delta$
from that face. Move the face away from $p$ by $\delta$. Choose a
unit $n'$ with $n\cdot n'=1-2\delta/r$. Attach a narrow solid cone
to the shifted face with tip $b'=p+rn'$ and base a disk of radius
$\delta$ centered at $b'+2\delta n$ in the shifted plane.

The tip is only $\delta$ inside the old free side. The entire cone
and the shifted half-space obey the two-sided Hausdorff bound. Every
vector from the tip to the base has positive dot product with $n'$,
since $2\delta(1-2\delta/r)>\delta$. Thus the ball fits and touches
the cone at the tip. The actual normal differs from the reference
normal by exactly $2\sqrt{\delta/r}$. One can realize this on a
single room face by taking $B$ large compared to $r$ and starting
near the face midpoint, with all other walls unchanged. This example
concerns individual normals. It does not prove optimality of the
command margins.

### Signs and well-posedness

Here are the possibilities for $n$, up to coordinate exchange.

* At a threshold $u(q)=a_v$, its components in the signed axes
  satisfy $n_u\ge n_v\ge0$, since it is a nonnegative combination
  of $(1,0)$ and $(1,1)$. Also $u(p)\ge a_- -U>\sigma$ and
  $v(p)\ge K>\sigma$.
* On a sloping face $n=(1,1)/\sqrt2$ in those axes and
  $u(p)+v(p)=B_i-\sqrt2\rho$. Both coordinates are at least
  $-\sigma$. For example, if $u(p)<-\sigma$, then
  $u(q)<a_-$, so the $v$ port is absent. Add
  $(r-\delta)(-1,1)/\sqrt2$ to $p$. The sum in the wedge with
  $u$ reversed now exceeds $B_i$, since
  $-2u(p)>2\sqrt2\delta\ge\sqrt2(\rho-r+\delta)$.
  The $v$ coordinate exceeds $a_+$ since
  $v(p)>B_i-\sqrt2 U>a_+$. This violates reference clearance.

Let $S(t)=\operatorname{sgn}(t)$ when $|t|>\sigma$ and zero otherwise.
Every retained component agrees in sign with its component of $n$
when nonzero. In the face case at least one is retained. Thus the
normalized vector of retained signs has dot product at least $1/2$
with each $n$ and at least $1/2-\kappa>0$ with each $n'$.
The first inequality on $k$ implies $\kappa<1/2$.

This uniform hemisphere condition gives the actual tangent cone
$n'\cdot v\le0$ for all contacts and the
[well-posed projected law](tilt_turn.md#well-posed-motion-under-changing-drive).
In that argument the coefficient sum for a polar vector is now at
most its norm divided by $1/2-\kappa$. The quadratic inequality for
each contact still follows from the radius $r$ ball about the center.
This verifies the hypotheses even for a nonsmooth perturbed obstacle.

## Progress before reaching the final tip

Command positive $x$. For now suppose each signed transverse
coordinate with a port is below $K$. At a contact, a threshold
$u(q)=a_v$ then requires $v$ to be axial, since $v(p)\ge K$.

There is a useful exception to account for in the face case. Suppose
the face uses a signed axial coordinate $X$ and a transverse
coordinate $u$ with $|u(p)|\le\sigma$. Then
$u(q)\le\sigma+U/\sqrt2<a_-$, so the $X$ port is absent. Moreover
$X(p)\ge b_i$, putting the center in that blocked tip region. This
applies to either axial sign.

Outside the **forward** tip region take

$$
v=(1,-k S(y),-k S(z)).
$$

Every reference normal above has $n\cdot v\le-(k-1)/\sqrt2$.
For a forward face the transverse component is retained, and for
a threshold its retained transverse component dominates the axial
one. A face entirely transverse has at least one retained component.
A rear face gives at most $-1/\sqrt2$ even with neither transverse
sign retained, which suffices since $k\le2$. Therefore

$$
n'\cdot v\le -(k-1)/\sqrt2+\kappa\sqrt{1+2k^2}\le0 .
$$

This is an actual feasible tangent direction. As in the
[forward speed lemma](tilt_turn.md#a-lower-bound-on-forward-speed),
projection of the unit drive has norm at least $1/\sqrt{1+2k^2}$.
Its forward component is the squared norm. Nonexpansiveness under
the drive error proves $\dot x\ge c$.

## A weighted transverse bound

Wall errors can rotate contact forces toward a side opening. Tracking
one coordinate alone loses control of this drift. To control the
positive $y$ port define

$$
\begin{aligned}
W&=(|y|-\sigma)_+ + (|z|-\sigma)_+,\\
\Phi&=(y-\sigma)_++\lambda(-y-\sigma)_+
                      +\lambda(|z|-\sigma)_+ .
\end{aligned}
$$

Use the corresponding signs and permutation for any other port.
The function $\Phi$ is $g$-Lipschitz. When $W>2\sigma$ each
reference normal has a retained transverse component of magnitude
at least $1/\sqrt2$. Indeed a face missing its transverse component
would put the bead in an axial tip region as above, with one
transverse magnitude at most $\sigma$ and the other at most
$3\sigma$, contradicting $W>2\sigma$. The threshold and purely
transverse cases follow directly from their signs and the port bound.

Let $h$ be the gradient of $\Phi$, taking zero for a component at
a kink. This convention gives the derivative along an absolutely
continuous path almost everywhere. Its nonzero weights have the
retained signs, so

$$
h\cdot n'\ge\lambda/\sqrt2-g\kappa\ge0 .
$$

The residual $f-\dot p$ is a nonnegative combination of these actual
normals. Hence $\dot\Phi\le g\eta$ whenever $W>2\sigma$.
At other times $\Phi\le W\le2\sigma$. Integrating on each excursion
above that level bounds $\Phi(t)$ by
$\max(\Phi(0),2\sigma)+g\eta t$.

At the old tip, its large coordinate must be on a **blocked** side.
For any open transverse port, $\Phi\le2\sigma+\lambda D_*$.
If the large coordinate is transverse it has weight at most
$\lambda$ and the other contributes at most $2\sigma$. If it is
axial, both transverse contributions are at most $2\sigma$ before
weighting, and $D_*>2\sigma$. A centered start also satisfies this.
The turn stays within the initial pitch box and adds at most $gL$.
Thus each relevant $\Phi$ starts the hold at most $A$.

At a forward midplane, reference clearance $R$ forces both
transverse magnitudes to be at most $a_+-R$. Each new $\Phi$ is
therefore at most $J$. In either case, for the following $P_+/c$
time units, every signed transverse coordinate with a port stays
below $K$ by the certificate. Formally the estimate holds until
the first violation, and the strict inequality rules it out. Without
a port the coordinate is bounded by $D_*<P_-/2$ geometrically.

The axial span in a pitch box is at most $P_+$. Thus the next forward
midplane or the final tip region is reached before the estimate can
expire. In that last region both transverse magnitudes are at most
$3\sigma<K$ and there is no forward port. The bead cannot cross
back below $b_i$, since immediately below that level the forward
speed is positive. This follows by applying the positive-part
derivative rule to $(b_i-x)_+$ near any proposed exit. The region
is therefore invariant under the hold. Total axial travel required
before entry is at most $nP_+ +2D_*+L$. This proves the theorem.

### Linear error in the final position is unavoidable

For a fixed reference room without ports, replace just the two
inequalities $x+y\le B$ and $x-y\le B$ by
$x+y\le B-\sigma$ and $x-y\le B+\sigma$. Each supporting plane moves
by exactly $\delta$. The union of exterior half-spaces therefore
obeys the two-sided solid bound. Write $d=B-\sqrt2 r$.

Under positive $x$ drive from the center, the bead first reaches
$(d-\sigma,0,0)$. It follows the first shifted face at velocity
$(1/2,-1/2,0)$ to $(d,-\sigma,0)$. At this point both shifted
faces are active and their normals block the drive. Without the
perturbation the endpoint was $(d,0,0)$. Thus even planar errors
can move the endpoint transversely by $\sqrt2\delta$. The
$3\sqrt2\delta$ transverse bound has the right order.

## Arbitrarily small shape error can prevent finite rest

Here is a single convex room where a perfect constant final drive
never gives zero velocity in finite time. Use numerical length units
with $B=4$, $r=1/2$, $P=10$, $a=1.25$ and no ports. For any
$0<\delta\le0.001$ put

$$
d=B-\sqrt2r,\quad h=\delta/2,\quad
\alpha=\delta/(8B),\quad x_0=d-h-1.
$$

Intersect the chamber with the following additional half-spaces for
both signs and all $|\theta|\le\alpha$.

$$
(x-x_0)\cos\theta\ \pm y+z\sin\theta\le 1+\sqrt2r .
$$

The new solid contains the old solid. A newly obstructed point
inside the old chamber has

$$
x\pm y\ \ge B-h-2B(1-\cos\theta)-B|\sin\theta|
\ \ge B-h-B(\alpha^2+\alpha)> B-\delta .
$$

It is within $\delta$ of the corresponding old exterior half-space.
Thus the two-sided wall bound holds. For feasible sphere centers,
each of the new right sides reduces to one since the normal length
is $\sqrt2$. The center boundary includes the arc

$$
p(\theta)=(x_0+\cos\theta,0,\sin\theta),\qquad
0\le\theta\le\alpha/2 .
$$

Indeed each new inequality on this arc follows from the cosine of
the angular difference being at most one. The old constraints are
strict since $x+|z|\le d-h+\alpha<d$.

To reach the arc from the center, put $\theta_0=\alpha/2$ and
$z_*=\sin\theta_0$. Turn for $T=\pi z_*/2$ with unit drive
$(\sin(\pi t/(2T)),0,\cos(\pi t/(2T)))$. This free motion ends
at $(z_*,0,z_*)$, still strictly inside. Hold positive $x$.
The horizontal segment to $p(\theta_0)$ is interior until contact
by convexity. On the arc the actual velocity is

$$
(\sin^2\theta,0,-\sin\theta\cos\theta).
$$

It is tangent along the arc and the residual is a nonnegative
combination of the two active normals. Thus $\dot\theta=-\sin\theta$.
Measuring time from contact,

$$
\tan(\theta(t)/2)=e^{-t}\tan(\theta_0/2)>0
$$

at every finite time. This is an obstruction to exact finite rest
even for smooth motion on the final portion. The chamber reading and
next launch remain certified.

**If the drive can be switched off**, a finite stopping protocol is
available. Once in the tip region under a constant hold, multiply
the drive by a continuous nonnegative factor falling from one to zero
over a finite interval. Projection onto a cone is positively
homogeneous. This follows the same hold trajectory with clock equal
to the integral of the factor, still inside the region, and then
stops. This extra control is unavailable from reorienting a fixed
gravity vector alone.

## When a passive tip still stops in finite time

Suppose the hold drive $f$ is constant and the actual feasible set
has just finitely many possible tangent cones throughout the final
tip region. This holds, for example, when the void near all balls
in the region is given by a fixed finite intersection of half-spaces.
Sphere clearance just shifts each plane inward by $r$, and each
active subset gives one cone. A faceted **nonconvex** void alone
would not justify that step, since a sphere rounding a reentrant
edge can have a continuum of contact normals.

For this board and drive let $m$ be the least positive length of the
projections of $f$ onto those cones. If all projections are zero the
bead is already stationary. Otherwise the additional time after
entry until exact rest is at most

$$
9\sigma |f|/m^2 .
$$

Indeed $\frac{d}{dt}(f\cdot p)=|\dot p|^2$ by projection. Until
a zero projection is reached this is at least $m^2$ almost
everywhere. The tip box has diameter at most
$\sqrt{3^2+6^2+6^2}\,\sigma=9\sigma$. A zero projection gives a
constant continuation, which is unique.

**No uniform rest time follows even for convex faceted rooms.**
Keep the preceding single-room construction but add just the two
planes at one positive angle $\beta\le\alpha$. The same wall bound
applies. Drive from the center along positive $x$. The first contact
is at $(x_0+\sec\beta,0,0)$, since $\sec\beta-1<h$ for the small
angles chosen here. The projection is the constant vector
$(\sin^2\beta,0,-\sin\beta\cos\beta)$ until $x-z=d$. This takes

$$
\frac{1+h-\sec\beta}{\sin^2\beta+\sin\beta\cos\beta}
$$

after contact. The small displacement keeps all other old constraints
strict until then. At the intersection the average of the two new
plane normals is $(\cos\beta,0,\sin\beta)$ using unnormalized normals.
Together with the old $(1,0,-1)$ it positively spans the commanded
direction, so the bead stops there. As $\beta$ decreases to zero
this delay diverges at fixed wall allowance. The time to read the
correct chamber stays bounded.

## Prior work and checks

[Chazal, Cohen-Steiner and Lieutier](https://geometrica.saclay.inria.fr/team/Fred.Chazal/papers/ccsl-ncaoi-09/ccsl-ncaoi-09.pdf#page=8)
study stability of offset normals and give a level-set isotopy
theorem for compact sets. Here the comparison uses a projection to
one member of a finite local family of convex wedges. It is the
sign and drift estimates that control which exit is taken.
[Hauswirth, Bolognani and Dörfler, Theorem 6.13](https://arxiv.org/pdf/1809.04831#page=19)
give a general uniqueness result for projected dynamics on prox-regular
sets. The contact argument used here also allows a time-varying drive.

Run `python -B lab/test_tilt_tolerance.py` for the
[certificate and tests](../../lab/test_tilt_tolerance.py). These check
parameter margins, contact estimates and the analytic obstructions.
To evaluate another input from the repository root, use
`from lab.test_tilt_tolerance import EXAMPLE, certify` and call
`certify(**EXAMPLE)` with the desired bounds in a copy of the
dictionary. The reusable calculator uses floating point. The
numerical claims above also have separate rational enclosure checks.
The statements are mathematical, with no Lean proof, historical
priority claim or fabrication trial. Neither the certificate nor its
failure decides the behavior of a real board with unknown friction,
bead deformation, inertial forces or unmeasured walls.
