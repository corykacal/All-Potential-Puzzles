# Arbitrarily many cavities with one extra pose dimension

Let $P_k$ be a three-sphere with the interiors of $k$ disjoint closed PL balls removed. The first few examples are a sphere, a ball, and a spherical shell. Use the [exit model](exit_links.md) on the closed cone $CL$ of a finite three-dimensional polyhedron. The player specifies an arbitrary continuous path with its exact clock, from any prescribed pose reading its start. There is no prescribed final pose, continuous registration, or cost on hidden movement. Reversal resets the play. A pose manifold is second countable, has no boundary, and admits Euclidean charts on which the continuous decoder is semialgebraic.

**Theorem.** A decoder exists in some dimension precisely under these two conditions.

1. $L$ is a compact connected PL three-manifold, possibly with boundary, with the option of capping some projective-plane boundary components by cones.
2. The manifold obtained by deleting those cone tips has finite fundamental group.

Complete the connected orientation cover of the regular part by filling the lifted tips with balls, using one sheet if already orientable. Call the result $M$. Its universal cover is $P_k$ for some finite $k$. The **minimum pose dimension is four for $k\le1$ and five for every $k\ge2$**. In particular, the cone on a sphere with a thousand cavities costs the same dimension as the [single shell](shell_lift.md).

The main construction for $k\ge2$ is a map $S^4\to P_k$ lifting every path from every prescribed initial point. We change one Hopf coordinate in the shell proof. Then an arc going from the outer wall back to that wall has inverse image a single unknotted two-sphere. Branching along the arc creates as many cavities as requested, while branching along its inverse image leaves the source a standard four-sphere.

## A shell reading with one phase turn

Write $S^4=\{(r,X_1,X_2)\in\mathbb R\times\mathbb C^2:r^2+|X|^2=1\}$, $R=|X|$. Permute the inner Hopf coordinates from the [shell construction](shell_lift.md#a-map-from-the-four-sphere-to-the-shell) as follows.
$$
 Y_2=(|X_1|^2-|X_2|^2)/R,\qquad
 Y_1+iY_3=2X_1\overline{X_2}/R,\qquad
 z=r+iY_1,\quad w=Y_2+iY_3 .
$$
Set $Q=X_1/\sqrt R$ and take $Y=0$, $Q=0$ at $R=0$. Then $|Y|=R$, $|Q|\le\sqrt R$ and $(z,w)\in S^3$. With $H(z,w)=(|z|^2-|w|^2,2z\bar w)$ and $c=1/4$, read
$$
 F:S^4\longrightarrow P_2=S^2\times[-1,1],\qquad
 F(r,X)=\left(H(z,w),\frac{\operatorname{Re}Q}{\max(c,|Q|)}\right).
$$
All formulas extend continuously and semialgebraically over the poles. Multiplying $X$ by a unit complex number multiplies $Q$ by that same number.

Above a base vector $p$ take $(z,w)=(a,b)e^{it}$ with $H(a,b)=p$. Such representatives exist smoothly on base charts and continuously along any interval. Set $B=\operatorname{Re}w$. The available squared amplitude is
$$ A=|Q|^2=(R+B)/2,\qquad R=\sqrt{1-r^2}. $$
Choosing $r=0$ and the sign with $B\ge0$ gives $A\ge1/2$, so every height is attained. Whenever $A>0$ and $A\ge c^2 h^2$ one can read any requested height $h$ by setting
$$
 X_1=\sqrt{RA}\,e^{i\phi},\qquad
 \phi=\pm\arccos\!\left(\frac{h\max(c,\sqrt A)}{\sqrt A}\right),
 \qquad X_2=\frac{R(Y_1-iY_3)}{2\overline{X_1}} .
$$
Use the sign giving the prescribed initial $X_1$. The formula for $X_2$ has squared modulus $R^2-RA$ since $R^2-B^2=Y_1^2+Y_3^2$ and $2A=R+B$.

## Lifting the clock

First assume $A_0>0$. Primes below denote derivatives in the freely chosen phase $t$ with $(a,b)$ fixed. At $R>0$,
$$
 R''=|b|^2/R^3-R,\qquad
 2A''=|b|^2/R^3-2A .
$$
Indeed $R^2=|b|^2+(\operatorname{Im} z)^2$. At any critical point of $A$,
$$
 (1-R^2)(1-|b|^2/R^2)=(R')^2=(B')^2=|b|^2-B^2 .
$$
Hence $|b|^2/R^2=1-4A(R-A)$ and
$$ 2A''=(1+4A^2)/R-6A\ge1-6A . $$
All critical levels $A\le1/8$ away from the poles are strict minima.

Here are details permitting arbitrary continuous commands. Write $s$ for clock time and choose a continuous representative $(a(s),b(s))$ of the base path. Put $a_*=\min(A_0,c^2)>0$. On the compact range $a_*\le A\le1/8$ there are uniform $\lambda,\eta>0$ such that from each phase $t$ one can choose a sign $\sigma$ with
$$ A(t+\sigma u)\ge A(t)+\lambda u^2,\qquad 0\le u\le\eta . $$
Near critical points use uniformly positive second derivative and the sign of the first derivative at the starting point. Off such neighborhoods the first derivative is bounded away from zero and stays so along uniformly short segments. Here $R\ge A$ keeps all derivatives away from the poles.

On an interval beginning at $s_0$ let $e(s)$ be the sum of two errors. Use the supremum of $|A(v,t)-A(s_0,t)|$ over all phases and $s_0\le v\le s$, and the supremum of $c^2|h(v)^2-h(s_0)^2|$ over the same times. These are continuous and start at zero. Uniform continuity allows a finite partition on which each error sum is less than $\min(\lambda\eta^2,1/16)$. In the compact range above use
$$ t(s)=t(s_0)+\sigma\sqrt{e(s)/\lambda}. $$
This keeps $A(s,t(s))$ at least its starting value plus the height error. Starting above $1/8$ simply hold the phase, keeping $A\ge1/16=c^2$. Thus every step preserves both $A\ge a_*$ and $A\ge c^2 h^2$, as required.

At $A_0=0$ use a smooth local representative of the base near $p_0$. First consider a nonpole. Choose a smooth reference $X_*$ over $(p,t)$ equal to the initial $X$ at the start, by taking a local Hopf section, and set $Q_*=(X_*)_1/\sqrt R$. As $A=|Q_*|^2$ has a strict quadratic minimum in $t$, $D=\partial_t Q_*$ is nonzero there. If $\operatorname{Re}D=0$, choose
$$
 \Delta(s)=\sqrt{s+|p(s)-p_0|+|h(s)|},\qquad t(s)=t_0+\Delta(s).
$$
Then $Q_*=D\Delta+O(\Delta^2)$, so $h/\sqrt A\to0$ and $Q_*/|Q_*|$ tends to one of $\pm i$. Use the sign of $\phi$ with this limit and multiply $X_*$ by $e^{i\phi}|Q_*|/Q_*$. This approaches the initial pose with positive amplitude at all small positive times.

If $\operatorname{Re}D\ne0$, solve $\operatorname{Re} Q_*=ch$ locally by the implicit function theorem while $A<c^2$. Continue from any positive amplitude reached. If the lift instead stays at zero on the whole short interval, $h$ vanishes there. Rotate $X_*$ continuously on that interval by a common phase starting at one and ending at a multiplier making the final derivative purely imaginary. The reading stays fixed in height and follows the same base. Restart with the preceding construction. At a pole take the same $\Delta$ as above. Now $b=O(\Delta^2)$ and $|\operatorname{Im} z|/\Delta\to1$, so $A/\Delta\to1/2$. Either sign of $\phi$ works for small positive times and $|X|=R\to0$. In all cases take short initial intervals and then apply the positive amplitude proof. This proves departure for $F$.

## A single unknotted inverse image

Use the complex coordinate $\xi=z/w=u+iv$ of the outer Hopf base near $z=0$. Fix $\epsilon=\delta=1/8$ and the following arc $J$ in the shell.
$$
 |u|\le\epsilon,\qquad v=0,\qquad
 h=g(u)=1-\delta+\delta u^2/\epsilon^2 .
$$
The endpoints are on the upper wall. We show that $(S^4,F^{-1}J)$ is semialgebraically homeomorphic to $(S^4,S^2)$ with the equatorial inclusion.

Write $w=e^{it}/\sqrt{1+|\xi|^2}$ and use $\phi=\arg X_1$. On $v=0$ one has
$$
 A(u,t)=\frac{\sqrt{1+u^2\sin^2t}+\cos t}{2\sqrt{1+u^2}},\qquad
 m(u)=A(u,0)=1/\sqrt{1+u^2}.
$$
This is strictly increasing in $\cos t$ for $|u|<1$, from zero to $m(u)$. Above $J$ we have $A\ge c^2g^2>0$ and $\cos\phi\ge g>0$. Hence all of its preimage lives in a single chart with $-\pi<t,\phi<\pi$. Use real coordinates
$$
 (u,v,x,y),\qquad
 x=\operatorname{sign}(t)\sqrt{1-A(u,t)/m(u)},\qquad y=\sin(\phi/2).
$$
In this coordinate change use the displayed **zero-$v$** formula for $A(u,t)$ even when $v\ne0$. The physical amplitude still uses the full base. These changes are semialgebraic in the unit phases, strictly increasing in their angles on the indicated arcs, and smooth with smooth inverse near the origin. For $x$ this follows also by factoring $1-\cos t$ from $1-A/m$ with a smooth positive remaining factor. Recover the pose by the earlier formula for $X$. The chart includes a box about zero containing the entire preimage in its interior. Indeed at $v=0$ restrict to $|u|\le\epsilon'$ with $\epsilon<\epsilon'<1$ and compact subintervals of $(-1,1)$ for $x,y$ wide enough to contain the preimage. Here the true $A$ is uniformly positive so a small interval in $v$ is allowed.

In the hyperplane $v=0$ consider the solid $B_0$ given by
$$
 2y^2+\delta u^2/\epsilon^2\le\delta,\qquad
 x^2\le 1-\frac{c^2 g(u)^2}{m(u)(1-2y^2)^2}.
$$
These conditions say exactly that $h\ge g(u)$. The right side of the second inequality is strictly positive throughout the first disk, including its boundary. The boundary of $B_0$ in the hyperplane is **exactly** $F^{-1}J$. Equality in the first inequality describes the flat part of the amplitude cutoff, including the whole intervals over the two endpoints. Equality in the second describes the rest. In particular there are no spare components. The solid contains zero in its interior. Scaling any point by a factor in $[0,1)$ makes both inequalities strict, since $g$ decreases weakly, $m$ increases weakly and the denominator factor $1-2y^2$ increases weakly. Thus it has a positive continuous semialgebraic radial function. Continuity follows by compactness and strict inclusion along every shortened ray.

The unknot assertion uses only **local** coordinate changes. In the three-plane box send the radial function to a small constant by increasing piecewise linear maps on each ray fixing zero and the box boundary. Interpolate these maps with the identity as $|v|$ increases to the ends of the fourth interval. This is a semialgebraic homeomorphism fixed on the box boundary. The result is a small round two-sphere in a three-plane of the chart.

To replace the chart by a global stereographic chart, normalize the transition $\psi$ from stereographic to local coordinates by an affine change of the former so $\psi(0)=0$, $D\psi(0)=I$. Extend the transition near zero by
$$ y'\longmapsto y'+\chi(|y'|)(\psi(y')-y') $$
where $\chi=1$ to radius $s$, decreases linearly to zero at $2s$ and is zero beyond, with the map taken as the identity there. For small $s$ the correction has Lipschitz constant less than one. Indeed $D\psi-I=o(1)$ and $\sup|\psi(y')-y'|=o(s)$ on this ball. The contraction principle gives a global homeomorphism, semialgebraic by its graph. Take the small round sphere above small enough to fall in the unchanged inner transition. Rescale to the standard unit two-sphere in a three-plane and undo stereographic projection. These operations extend over infinity. This proves the claim without any four-dimensional sphere recognition assumption.

## Branching the target and pulling back

Fill the inner boundary of the shell by a ball. In this filled ball $J$ is equivalent by a semialgebraic homeomorphism to a diameter. Here are explicit details. Identify base directions with the boundary of the unit sup-norm cube by normalizing the unit sphere in sup norm, using the coordinate order and signs in which $\xi$ gives the direction $(2u,2v,1-|\xi|^2)$. Along $J$ the cube direction is $(j(u),0,1)$, $j(u)=2u/(1-u^2)$. Set the inner and outer cube radii to $1/2$ and $1$. At $h=g(u)$ assign radius
$$
 \rho(u)=\frac{3/4}{1-\frac14 |j(u)|/j(\epsilon)}.
$$
Interpolate increasingly and linearly in height on either side between the two wall radii. At $|u|=\epsilon$ the upper interval shrinks to a point and the assignment tends uniformly to the ordinary affine one. Use this same reparametrization for small $v$, interpolating to the ordinary one by a continuous semialgebraic cutoff in $|v|$, and the ordinary one elsewhere. This sends $J$ to two straight segments from the common interior point $(0,0,3/4)$ to the outer endpoints. Cone a homeomorphism of the outer boundary to a round sphere sending these endpoints to opposite poles, using that interior point as cone vertex. Such a boundary map is obtained by radial normalization and stereographic coordinates with one endpoint at infinity and the other translated to zero. The filled ball is now standard, and the original inner ball misses the diameter.

For $n\ge1$ take the cyclic degree-$n$ cover of this filled ball branched along the diameter. In coordinates $(a,Z)\in\mathbb R\times\mathbb C$ it keeps $a$ and sends $Z$ to $Z^n/|Z|^{n-1}$, extended by zero. Over the removed closed inner ball it splits into $n$ disjoint balls since that ball is simply connected and misses the axis. Removing their interiors gives
$$ \beta:P_{n+1}\longrightarrow P_2 . $$
The identification with a punctured sphere is semialgebraic. Indeed the inner ball has a larger concentric cube neighborhood still missing the branch arc before the change of coordinates. Each lifted ball therefore has a semialgebraic collar. Triangulate the finite collection of marked balls and the outer ball together. The marked pairs have their standard PL types by [Shiota, Theorem 2.1](https://arxiv.org/pdf/1002.1508#page=5). Disjoint collared PL balls in a PL sphere can be shrunk inside their separate enlarged balls to small interior simplices, then moved one at a time along polygonal routes avoiding the others. For shrinking, parametrize the enlarged ball as a box with a collar and shrink it internally by ray maps about a point inside a linearity simplex of the parametrization, fixing the enlarged boundary. For each short move in a chart use a PL displacement equal to a small translation near the ball and zero near the chart boundary, with Lipschitz constant of the displacement less than one. Local radial changes adjust simplex shapes. This also explains why positions of the finitely many holes play no role.

Form the compact semialgebraic pullback
$$ W=\{(x,y)\in S^4\times P_{n+1}: F(x)=\beta(y)\}. $$
Its projection to $P_{n+1}$ has departure. Given $y(s)$, lift $\beta(y(s))$ through $F$ from the specified $x(0)$ and pair that lift with $y(s)$. This works even for paths meeting the branch set infinitely often.

The projection to $S^4$ is one-to-one above $F^{-1}J$ and an $n$-sheet covering elsewhere. The complement of this unknotted sphere retracts to a circle by normalizing the last two coordinates in the equatorial model. A small meridian interchanges the sheets by a full $n$-cycle. Indeed take $u=v=t=0$ and $\cos\phi=g(0)$ with $\sin\phi>0$. There $A=1$ and the two normal coordinates $(v,h-g(u))$ have nonsingular derivative in $(v,\phi)$. A normal loop therefore maps to a meridian of the arc with winding $\pm1$.

By [classification of connected coverings, Hatcher, Theorem 1.38](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf), the covering on the complement is isomorphic to the standard one on $S^4\subset\mathbb R^3\times\mathbb C$ raising just the final unit phase to its $n$th power. Both correspond to $n\mathbb Z$ in $\mathbb Z$. The isomorphism is semialgebraic. Its graph is a connected component of the fiber product of the two covers, as seen by lifting paths from a matched pair, and semialgebraic sets have semialgebraic connected components. Extend it by the unique matches over the branch sphere. Compactness and singleton fibers give continuity at every added point in both directions. The extended graph is semialgebraic. Thus $W$ is a standard $S^4$ in the required category. Taking $n=k-1$ proves the promised construction for every $k\ge2$.

## Classification and sharpness

Necessity of condition 1 follows from the [exit tests](exit_links.md#necessary-link-tests-in-every-dimension) at the cone vertex and at the faces containing it. They force connectedness and purity of $L$, edge links that are circles or intervals and vertex links that are compact connected surfaces of finite fundamental group. These are precisely the sphere, disk and projective plane. For condition 2 apply the [deleted-link obstruction](cone_fold.md#the-example-fails-in-every-source-dimension) with the singular tips as the deleted set. These obstructions impose no upper bound on source dimension.

For sufficiency form $M$ as in the statement. The orientation cover over each projective-plane end has spherical cross section, so filling it gives a PL manifold and an open finite map $M\to L$ coning the sphere cover there. This has departure by the [finite-fiber lifting argument](cone_fold.md#building-the-cone-device). Filling punctured three-balls leaves fundamental groups unchanged, so $\pi_1(M)$ is finite by condition 2. The universal cover $\widetilde M$ is a compact orientable simply connected PL three-manifold. Its boundary components are spheres. Indeed duality gives $H_2(\widetilde M,\partial\widetilde M)=H^1(\widetilde M)=0$ over the integers, so $H_1(\partial\widetilde M)=0$ by the pair sequence. Cap them by balls and use the [PL three-dimensional Poincaré theorem](https://www.math.stonybrook.edu/~jack/hedrick-notices.pdf#page=3) to obtain the standard three-sphere. Thus $\widetilde M=P_k$. All covering maps here can be taken PL by lifting triangulations.

For $k\ge2$ compose the map constructed above with $\widetilde M\to M\to L$. For $k=0$ start with the identity of $S^3$ and for $k=1$ fold $S^3$ to a ball along its equator. Each stage has departure from every initial pose, so the composite does too. Suspend the source once, reading radius $1-|s|$ at suspension coordinate $s$ and using this composite for directions. As in the [shell proof](shell_lift.md#returning-to-the-cone), keep one hemisphere and lift directions independently on intervals of positive radius. Begin at the specified point when required and otherwise at an interior time, working both ways by successive compact intervals. The radius enforces convergence at all visits to the cone vertex. This proves the stated upper bounds.

Dimension below four is excluded by the dimension of a semialgebraic image applied on a countable chart cover. For $k\ge2$ the ordinary double of $P_k$ is a connected finite cover of the double of $M$. It has infinite fundamental group. Collapsing the two connected pieces away from boundary collars to two vertices and keeping the $k$ collars as edges surjects on the fundamental group of a graph of rank $k-1$. Each graph loop can be traced by joining the appropriate collar endpoints in the connected pieces. The [equal-dimensional cone test](cone_fold.md#complete-four-dimensional-cone-test-without-a-section) now excludes dimension four. This proves sharpness.

## Physical scope

The [closed-source construction](surface_min.md#higher-dimensions-and-limits) implements the intermediate $S^4$ or $S^5$ with at most eleven or fourteen calibrated loose polyhedral movers respectively. Read the given initial physical pose on this sphere, lift the target motion by the proof above, and track that intermediate path using the closed-source device. Only the intermediate sphere needs its endpoint control. The composition promises neither arbitrary prescribed final physical poses nor a continuous selection of all lifts. This is an existence proof, with no minimum body count, efficient control algorithm, tolerance certificate or hands-on trial. The new construction and classification are mathematical claims without a historical priority claim.
