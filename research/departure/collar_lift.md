# Every prescribed path on a compact PL manifold, from either hidden endpoint

The [departure problem](departure.md) asks whether a player can follow a prescribed visible motion at its original times. A retraction and an accessible section generally permit an initial pause. To remove the pause we use a few independent moving cubes. While the older mechanism settles to its section, the cubes keep the reading on the prescribed path.

**Theorem.** Let $M$ be a compact connected piecewise linear (PL) manifold of dimension $d\ge2$ with a finite PL triangulation, with or without boundary. Put $b=0$ for empty boundary and $b=2$ otherwise. A connected stationary polyhedral enclosure and at most
$$
3d-1+\left\lceil\frac{d(d+1)+b}{6}\right\rceil
$$
connected loose polyhedral movers in ordinary three-space admit the following, on the strictly collision-free component of setup.

* A continuous semialgebraic decoder $D$ onto $M$, with a continuous semialgebraic section $i$.
* A strong deformation retraction onto $i(M)$ through maps $H_s$ satisfying $DH_s=D$.
* For any continuous $\gamma:[0,1]\to M$ and **any** two poses $z_j$ satisfying $D(z_j)=\gamma(j)$ for $j=0,1$, a continuous motion $\eta$ between those poses with $D\eta(t)=\gamma(t)$ at every time.

For surfaces **five movers suffice with or without boundary** by using the [four-mover base](../universal/four_bodies.md) and the two-color refinement below. There is no orientability condition. In particular these are upper bounds for a purely polyhedral version of the physical problem. The argument also gives an independent construction on an open semialgebraic subset of Euclidean space.

Take the starting poses assembled. Rigid bodies may turn and move simultaneously, contacts are forbidden, and there are no imposed guides. The goal is to track a given reading, with reversal available for reset. All costs or tests on that timed reading are reproduced exactly. We assume knowledge of the hidden poses, arbitrary continuous control and no bound on speed, travel, force or precision. The decoder is a mathematical observation of poses. The theorem does not provide a mechanical display or a continuous selection of lifts in the two prescribed endpoints.

## First an open manifold and a collar

This warm-up needs only an open manifold of abstract poses. For a closed $M$ use the identity. Otherwise take an inward collar $\partial M\times[0,1]$ and adjoin an exterior collar, extending its coordinate to $-\infty<x\le1$. This gives a boundaryless manifold $E$ containing $M$. Use the [PL collar theorem, Rushing, Corollary 4.4.4](https://www.maths.gla.ac.uk/~mpowell/rushing_topological%20embeddings.pdf#page=171). Finite PL maps are semialgebraic. The unbounded exterior coordinate can equivalently use $x/(1-x)$ on the negative side in a second copy of the collar.

Take $E\times\mathbb R$ as poses. Keep the boundary label unchanged. For $0\le u\le1$, $v\in\mathbb R$, define
$$
(x,y)=F(u,v)=\big(u-(1-u)|v|,\ uv\big).
$$
The decoder reads $u$. Given any $x\le1,y\in\mathbb R$, the unique reading is
$$
u=\frac{x-|y|+\sqrt{(x-|y|)^2+4|y|}}2.
$$
For $y\ne0$, $x=u+|y|-|y|/u$ increases strictly from $-\infty$ to 1. For $y=0$ the reading is $\max(0,x)$. If $u>0$, $v=y/u$. At $u=0$ both signs of $v$ representing $|v|=-x$ give the same pose. At $u=1$ the formula is the identity on the seam. Off the extended collar just take $(x,y)=(u,v)$, using $u$ now for the base point.

Thus $F$ also denotes a continuous global map from $M\times\mathbb R$ to $E\times\mathbb R$. The section takes $v=0$. Scaling $v$ to zero gives a continuous fiberwise contraction since in collar coordinates it sends $(x,y)$ to $((1-s)x+su,(1-s)y)$. To lift an arbitrary visible path, choose either representative at each ambiguous endpoint, interpolate the two $v$ values in time and apply $F$ to the path and that scalar. Even infinitely many boundary visits require no additional choices.

## Local controls on an existing retraction

We next give an operation on actual pose spaces. Suppose $r:X\to M$ has a section $j$ and a strong deformation retraction $G_s$ onto that section satisfying $rG_s=r$. Use continuous semialgebraic data. For a closed target we will obtain all three guarantees directly. In the case with boundary this step first gives exact departures **within the current stratum**, either the interior or the boundary.

Subdivide barycentrically and color each vertex by the dimension of the face it names. There are $d+1$ colors. The open stars of vertices of one color are disjoint because a simplex contains at most one such vertex. A closed star is the cone on its link. Map it by a PL chart onto the cube $[-1,1]^d$ for an interior vertex, or the half cube cut by $z_d\ge0$ for a boundary vertex. Put the vertex at zero and the link on the part $\|z\|_\infty=1$. The link is respectively a PL sphere or PL ball, so a PL identification of the link with that part extends by coning. In the half cube the flat base corresponds to the boundary.

Give each color one parameter $a\in(-1/4,1/4)^d$ shared by all its stars. Write $\rho(z)=\max(0,1-\|z\|_\infty)$. In a full cube move
$$z\longmapsto z+\rho(z)a.$$
In a half cube change the last displacement to $\rho(z)z_d a_d$. On the rest of $M$ use the identity. These are homeomorphisms. In the full coordinate space the displacement is Lipschitz with constant at most $2\|a\|_\infty<1$ in the sup norm. For this estimate the factor $z_d$ can be clipped to $[-1,1]$ without changing anything. The inverse at a given point solves a contraction equation. The maps fix everything outside the open cube, and the modified last coordinate preserves each side of its zero plane. The charts glue at the links. Inverses depend continuously on the parameters and are semialgebraic by their graphs.

Apply the colors in fixed order, obtaining $P_A$ where $A$ collects $d(d+1)$ scalars in an open box. Then $P_0$ is the identity and the new decoder is
$$B(x,A)=P_A(r(x)).$$

**Why there is always a working control.** Fix any $p\in M$ and any $A$. Choose the first color whose open stars contain $p$. All earlier colors fix $p$. Undo the later colors on a desired nearby output in the same stratum. In this first active chart solve for its parameter by subtracting the initial chart point and dividing by $\rho(z)>0$, and also by $z_d>0$ in the last coordinate of an interior point in a half cube. For a boundary point in a half cube the last equation is identically zero, so keep that parameter unchanged. This produces a continuous nearby parameter vector $A(w)$ with $P_{A(w)}(p)=w$ and $A(P_A(p))=A$. The parameter box is open. The local inverse is needed only along a short initial part of the requested path.

**Moving while resetting.** Start at $(x,A)$ and write $p=r(x)$. For a path $w(t)$ starting at $P_A(p)$ and staying in that stratum near the start, use an arbitrarily short initial time interval in two stages.

1. Run $G_s x$ from $x$ to $j(p)$ while using controls $A(w(t))$. This reads $w(t)$ throughout.
2. Scale the controls at the join linearly to zero. At each time, for current controls $C$, use base pose $j(P_C^{-1}(w(t)))$. At the join this is $j(p)$. The stage ends on the section $(j(w(t)),0)$.

Now follow the section. The reversed construction handles a prescribed final pose. No time is set aside for a **visible** pause. Only the first stage needs the stratum condition. This proves exact lifting for closed $M$.

There is also a global decoder-preserving contraction. First use $G_s$ with controls fixed. Then for fixed reading $w=B(x,A)$ take controls $(1-s)A$ and base pose $j(P_{(1-s)A}^{-1}(w))$. This deformation fixes the section pointwise.

## Two more controls remove the stratum restriction

The open manifold model used a genuine exterior collar. With hardware we keep the original base and simulate the extra room with two independent controls $h<1$ and $e\in\mathbb R$. On $M\times(-\infty,1)\times\mathbb R$ take the base collar coordinate $0\le t\le1$ and form
$$
x=t+(1-t)h,\qquad y=e.
$$
Read $u$ from the preceding formula for $F$, keeping the boundary label. Elsewhere ignore both controls. Write $J$ for this map to $M$. At $t=1$ the formulas agree. The section has $h=e=0$.

Here is a global deformation preserving $J$. Inside the collar set
$$
t_s=(1-s)t+su,\qquad e_s=(1-s)e,\qquad
h_s=\frac{(1-s)h}{(1-s)+sL},
\qquad L=\frac{1-u}{1-t}\quad(t<1).
$$
At $t=1$ and outside use $L=(1-h)/(1+|e|)$, leave the base fixed and use the same two control formulas. Indeed whenever $u>0$ and $t<1$,
$$
(1-t)(1-h)=1-x=(1-u)(1+|e|/u).
$$
This proves continuity at the seam, and $L$ is positive everywhere. The factor multiplying $h$ is between zero and one, keeping it below one. Inside the collar the new $x$ is $(1-s)x+su$, exactly the straight contraction for $F$. All formulas fix the section.

For an arbitrary visible path starting from the reading of $(p,h,e)$ we can lift a short initial portion through $J$ with base path staying in the starting stratum of $p$.

* If $p$ has collar coordinate $t<1$, its reading $u$ is also below 1. Keep $t$ fixed and follow the visible boundary label. Choose a representative $v$ at the start and keep it fixed. Compute $(x,y)=F(u,v)$ at the requested $u$, then $h=(x-t)/(1-t)$ and $e=y$.
* At the inner seam $t=1$ keep $h,e$ fixed. For nearby collar readings use $t=1-(1-u)(1+|e|/u)/(1-h)$, which is positive for sufficiently near readings. For readings off the collar take the base equal to the requested point. These prescriptions meet continuously.
* Away from the collar take the requested base point and leave the controls fixed.

This short lift can reach the section of $J$ while continuing to track the path. In the first case choose its interval so $u<1$ throughout. Use its fixed $v$, interpolate from the original $t$ to the current $u$ by $t_s=(1-s)t+su$, replace $v$ by $(1-s)v$, and recover $h,e$ as above. In the other cases scale $h,e$ to zero in the seam or exterior prescription. The seam formula stays in the collar for all the scaled controls after shortening the interval, since $1-h$ stays bounded away from zero.

Compose $J$ with $B$ on the base, obtaining
$$D(x,A,h,e)=J(B(x,A),h,e).$$
Use the short lift through $J$ **first keeping the base in its stratum**, for long enough to perform both reset stages for $B$. The time needed can be arbitrarily short. Then use the section of $B$ while resetting the two controls of $J$ along the visible path. This reaches the composite section. Follow it in the middle and reverse the corresponding endpoint construction at the end. The global deformation works in the same order, first contracting $B$ with the other two controls fixed, then contracting $J$ on the section of $B$. Consequently the entire motion during the deformation stays in the original decoder fiber.

## Two colors for a surface with boundary

A closed surface uses six chart coordinates directly. A compact connected PL surface with nonempty boundary needs only **four** chart coordinates, leaving two for the collar.

First put the surface in the form of disjoint polygonal vertex disks joined by disjoint edge strips. Here is a justification that keeps the identifications PL. Remove an outer collar by collapsing it onto its inner edge, leaving a smaller copy of the surface. In a triangulation of that copy grow a spanning tree of the dual graph starting at the outside, adjoining triangles across shared edges. The dual graph is connected since paths between triangle interiors can avoid vertices. In tree order collapse each triangle across its parent edge, which is now free. The surface has collapsed to a graph in its interior. In the double, both the original surface and a small disk-and-strip neighborhood are regular neighborhoods of that graph, so they are PL homeomorphic by [Rushing, Regular Neighborhood Theorem 1.6.4](https://www.maths.gla.ac.uk/~mpowell/rushing_topological%20embeddings.pdf#page=35). For the small neighborhood use radial spokes in disks and rectangular strips along edges. Collapse each half strip to the center line and its two end edges, then each disk onto its spokes. Twisted attachments are allowed.

Use two families of closed chart disks. Extend the vertex disks through the first and last thirds of incident strips. Use the middle half of each strip as a disk of the other family. The disks within each family are disjoint. An artificial rim is a cross cut at the end of an extended disk or middle strip, including its endpoints. The disks minus their artificial rims cover the surface. Their remaining boundary arcs lie on the surface boundary.

Identify each disk semialgebraically with the closed unit disk in the complex plane, for instance by a PL map to a square followed by radial rescaling. Write $\ell(z)$ for distance to the artificial rims in the disk, capped at one, taking one when there are none. Give each family a shared complex parameter $a$ with real and imaginary parts in $(-1/8,1/8)$. Use
$$
z\longmapsto M_{\ell(z)a}(z),\qquad M_c(z)=\frac{z+c}{1+\bar c z}.
$$
Each constant-parameter map takes the disk to itself and has inverse $M_{-c}$. The varying-parameter map fixes artificial rims. It too is a homeomorphism. To recover $z$ from $w$, solve $z=M_{-\ell(z)a}(w)$. The displayed fraction is Lipschitz in $c$ with constant at most $1/(3/4)+(5/4)/(3/4)^2<4$ for $|c|\le1/4$. Since $\ell$ is 1-Lipschitz and $|a|<1/4$, this is a contraction on the closed disk. The maps therefore glue and have continuous semialgebraic inverses.

The first active chart still has a local parameter choice. At fixed $z$ with $\ell(z)>0$, after undoing later colors solve
$$
c-wz\bar c=w-z,\qquad c=\ell(z)a.
$$
For $|z|<1$ the real-linear coefficient is invertible. For $|z|=|w|=1$, let $c_0$ be the initial coefficient and put $e=w-z-(c_0-wz\bar c_0)$. Then $wz\bar e=-e$, so $c=c_0+e/2$ works and equals $c_0$ at the initial reading. In both cases $a$ stays in its open box for nearby readings in the same stratum. The moving reset proof therefore applies without change.

## A Euclidean starting space without hardware

There is a direct source $X$ for the construction, with no smooth embedding or normal bundle assumption. Realize $M$ in the standard simplex of $\mathbb R^n$, where $n$ counts its vertices. For a vector $x$ let
$$
a=\max\big(\{0\}\cup\{\min_{i\in S} x_i:S\text{ is a nonface}\}\big),\qquad
w_i=\max(0,x_i-a),\qquad W=\sum_i w_i.
$$
On the open semialgebraic set $X=\{W>0\}$ put $r(x)=w/W$. Its support is a face by construction. It fixes $M$ and the straight segment to $r(x)$ preserves this reading. Indeed on $(1-s)x+sr(x)$ each nonface still has a coordinate at most $(1-s)a$. When $a>0$ a maximizing nonface attains that minimum, and when $a=0$ the zero option suffices. Thus the new threshold is exactly $(1-s)a$. The positive excesses become $((1-s)+s/W)w_i$.

With all controls this gives the claimed decoder on an open semialgebraic subset of $\mathbb R^{n+d(d+1)+b}$. This Euclidean statement holds in every dimension, including zero. We use a PL triangulation throughout. The proof does not address an arbitrary triangulation of a topological manifold whose links need not be PL balls or spheres.

## Six real controls from a loose cube

For the physical theorem use the [exact $3d-1$ construction](../universal/fewer_selectors.md#higher-dimensions) as $X$. The calibrated collision-free component of the registered copy has the required fiber-preserving deformation by [the small-clearance argument](../universal/loose_path.md#a-single-collapse-at-all-small-clearances). Its retraction is semialgebraic in the poses. For a surface one may instead use the four-mover result. Its first deformation preserves the hardware retraction, and shrinking the spurs afterward preserves the final reading. All these statements are for the component reachable from the copy. Unrelated placements need no decoder.

Every six additional scalars can be obtained from **one loose cube** inside a slightly larger cubical cavity. Three readings use position, three use orientation. Give the mover half-width one and the cavity half-width $1+\delta$, with $\delta=1/16$. Use rotation coordinates $v\in\mathbb R^3$ near identity, with skew matrix $[v]_\times z=v\times z$, and set
$$
U(v)=\frac{(1-\|v\|_2^2)I+2vv^\mathsf{T}+2[v]_\times}{1+\|v\|_2^2}.
$$
These are the rational half-angle coordinates on rotations of angle below $\pi$. The half-extent $E_i$ on axis $i$ is the sum of absolute values of row $i$. Strict fit at translation $q$ is exactly
$$
|q_i|<1+\delta-E_i(v)\qquad(i=1,2,3).
$$

For $\|v\|_\infty\le\delta$ each $E_i(tv)$ is nondecreasing for $0\le t\le1$. Indeed take $(i,j,k)$ cyclic and put $A=|v_j|+|v_k|$. The diagonal entry is positive and
$$
E_i(tv)=1+\frac{2t}{1+t^2\|v\|_2^2}g(t),
\qquad
g(t)=|tv_i v_j-v_k|+|tv_i v_k+v_j|-t(v_j^2+v_k^2).
$$
Here $g(0)=A$ and $g$ has Lipschitz constant at most $2\delta A$. The factor $t/(1+t^2\|v\|_2^2)$ is at most one with derivative at least $(1-3\delta^2)/(1+3\delta^2)^2>1/2$. The product is nondecreasing since $(1-2\delta)/2>2\delta$. This works across the finitely many absolute-value breakpoints.

On the chart boundary $\|v\|_\infty=\delta$ choose an axis $i$ with $A\ge\delta$. Then
$$E_i(v)-1\ge 2\delta(1-2\delta)/(1+3\delta^2)>\delta,$$
so an upright cube can never leave this chart. Its permitted orientation set inside the chart is star-shaped. Three independent translation controls are
$$c_i=q_i/(1+\delta-E_i(v))\in(-1,1).$$
For a direction $w$ of unit sup norm, $r\mapsto\max_i E_i(rw)$ increases strictly on $[0,\delta]$. The preceding derivative bound is strict on rows with $A>0$, and the other rows are identically one. Thus there is a unique $\lambda(w)\in(0,\delta)$ at which the maximum reaches $1+\delta$. The graph is semialgebraic, and continuity follows by compactness and uniqueness. In particular $\lambda$ has a positive lower bound. Set
$$
(c_4,c_5,c_6)=v/\lambda(v/\|v\|_\infty)
$$
for nonzero $v$, and zero at the origin. This identifies the whole admissible orientation component with the open unit cube by a semialgebraic homeomorphism. The inverse rescales along the same direction. Together with the inverse translation formulas, these give an open six-dimensional box of independent controls. No orientation marks are necessary, since the small chart contains at most one representative of any cubical orientation. Its rotation angles are less than $\pi/4$, and every nonidentity rotational symmetry of the cube has angle at least $\pi/2$.

Use $c_i/4$ for a star chart coordinate, $c_i/8$ for a disk chart coordinate, $c_i/(1-|c_i|)$ for an unbounded real, and $1-(1+c_i)/(1-c_i)$ for a scalar below one. Contract unused coordinates to zero. To lift arbitrary paths with prescribed cube poses at both ends, interpolate the unused coordinates. Reconstruct the orientations and translations from the controls at each instant. The global retraction first removes these unused freedoms at fixed controls, then uses the deformations already proved.

Attach the cubical cells as sealed boxes with positive wall thickness and positive-volume overlaps on the outside of a solid side wall of the base enclosure. Place them away from the post exits and from one another, extending the fixed wall laterally as needed. The registered base poses stay away from this extension and the small-clearance argument gives uniform proximity to the registered set. The extra boxes therefore leave a product of the individual pose components. The walls and the original enclosure form a single connected fixed solid. Independent cube motions and the base motions may take place simultaneously. These counts need the stated geometry of the cubes and cavities, with no arbitrary perturbation claim.

Run **python -B lab/test_collar_lift.py** for [formula checks](../../lab/test_collar_lift.py). They cover rational collar resets, seam inversion and selected rotation radii, plus floating-point checks of the disk formula. They do not simulate the complete assembly.

This is a construction and proof in the ideal rigid-body model. There are no fabrication tests, player trials, formal verification, minimum body count or historical priority claims here.
