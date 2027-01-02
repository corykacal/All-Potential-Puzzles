# The exact price of steering a globe

Someone announces a route for the north pole of a globe. You turn the globe along it, and whenever the route returns to an earlier point the whole globe has to be back in its earlier pose, including the hidden roll about the pole. How much longer than the route must your motion be in the worst case? The exact answer is the factor
$$
 V=\frac2\pi\int_0^{\pi/2}E(\cos\theta)\,d\theta=1.3226930981\ldots,
$$
where $E(k)$ is the complete elliptic integral of the second kind. A frame aligned with the meridians and parallels of a well chosen axis always achieves it, and no cleverer rule does better in the worst case. Every factor below $V$ is refuted by a closed tour of finitely many circular arcs, but this note does not bound how many.

Status: lower bound $C\ge V$ **reviewed**, see the [second reading](frame_exact_review.md). It uses a theorem of Ignat, for which the second reading also gives a short proof from standard facts. Upper bound $C\le V$ **reviewed**, proved in [the frame price note](frame_price.md#globe-upper-bound) and covered by the same reading. The four numerical inequalities are checked by program with outward rounding. The disc counting of Step 3 is **Lean-accepted** on a grid of radii in [DiscPieces](../../proofs/DiscPieces.lean). The geometry and analysis are not in Lean. The Gamma-function form of $V$ and the random searches mentioned below are **unchecked** and are used nowhere.

This replaces the interval from $1.1815$ to $1.3228$ in [Frame travel from intersecting return tests](frame_price.md). The setting, the metric and the meaning of the worst total factor $C$ are the ones defined there.

## Notation

Let $\psi$ be a uniform angle and
$$
 \Phi(r)=\mathbb E\sqrt{1+r^2\cos^2\psi},\qquad \kappa=\frac2\pi .
$$
The function $\Phi$ is increasing, convex and $\kappa$-Lipschitz, with $\Phi(0)=1$ and $\Phi(r)/r\to\kappa$. For $0\le s\le\kappa$ put $\Phi^*(s)=\sup_{r\ge0}(sr-\Phi(r))$. Then $-1\le\Phi^*(s)\le0$.

For $0<r\le\pi/2$ let
$$
 g(r)=2\pi\sin r\,(\Phi(\cot r)-1)=2\pi\left(\mathbb E\sqrt{\sin^2r+\cos^2r\cos^2\psi}-\sin r\right),\qquad G(r)=\int_0^r g .
$$
We have $g(0)=4$ and $g(\pi/2)=0$. The function $g$ decreases, because
$$
 g'(r)=2\pi\cos r\left(\mathbb E\frac{\sin r\,\sin^2\psi}{\sqrt{\cos^2\psi+\sin^2r\sin^2\psi}}-1\right)
 \quad\text{and the mean is at most }\mathbb E|\sin\psi|=\kappa<1 .
$$
So $G$ is increasing and concave with $G(0)=0$, and therefore subadditive. The mean speed of the polar frame over the sphere gives
$$
 4\pi V=\int_{S^2}\Phi(|\cot\theta|)\,dA=4\pi+2G(\pi/2).
$$
This is the same number as the expected factor $\frac\pi2\mathbb E\sqrt{1-\cos^2U\sin^2V}$ of the earlier note.

## Step 1. One frame field and its roll

**Claim 1.** If every finite circular-arc tour has repeatable travel at most $C$ times its length, then for every $\varepsilon>0$ there are finitely many points $p_i$ with nonzero integers $d_i$, $\sum_i d_i=2$, and a finite vector measure $\sigma$ on the sphere such that
$$
 \operatorname{div}\sigma=dA-2\pi\sum_i d_i\delta_{p_i},\qquad
 \mathcal G(\sigma)\le 4\pi C+\varepsilon,
$$
$$
 \mathcal G(\sigma)=\int\Phi(|\sigma^a|)\,dA+\kappa|\sigma^s|(S^2).
$$
Here $\sigma^a$ is the density of the absolutely continuous part and $\sigma^s$ the rest. Read $\sigma$ as a flow: each unit of area is a source, and a point with $d_i=1$ swallows $2\pi$, half of the sphere.

**Proof.** Take the random assignment of frames from the [lemma on all crossings](frame_price.md#a-test-for-all-crossings-at-once). Put $h=2\pi/m$. Average its inequality over a uniform starting point and direction of a great-circle arc of length $h$ and apply Fatou along $m\to\infty$. Some fixed measurable assignment $A$ satisfies
$$
 \liminf_{h\to0}\ \operatorname{avg}_{x,v}\sqrt{1+(D_h(x,v)/h)^2}\le C,
$$
where $D_h$ is the roll discrepancy along the arc.

*The assignment has bounded variation.* The mean of $d(A(x),A(\exp_x hv))/h$ is bounded along a sequence. Test against $2\xi(x)\cdot v$ for a smooth field $\xi$ and move the difference to the other factor, which is allowed since geodesic flow preserves the measure on unit tangents. This bounds $\int A\,\operatorname{div}\xi$ by a constant times $\sup|\xi|$, so $A\in BV$.

*The roll measure.* Let $P$ be the polar frame of an axis. It is smooth off two poles and its derivative grows like the inverse distance to them, so $P\in W^{1,1}$. Both $A$ and $P$ are bounded, hence $P^{-1}A\in BV$. This is a rotation about the pointer by an angle $\varphi$, so $u=e^{i\varphi}\in BV(S^2;S^1)$. Let $\alpha$ be the vector measure made of the roll $\cos\theta\,d\phi$ of $P$, the absolutely continuous and Cantor parts of $u\wedge Du$, and on the jump set the signed shortest angle from $u^-$ to $u^+$ times the normal and the length measure. At a jump of exactly half a turn take either sign, by any Borel rule. Its absolutely continuous part is the spin of $A$ per unit pointer travel.

*Cost.* Fix a great circle on which $A$ restricts to a function of bounded variation with the restricted measure $\alpha_\gamma$. Horizontal transport identifies the frames along the circle with a curve $t\mapsto(t,\varphi(t))$ in $\mathbb R\times S^1$. For almost every offset the grid points of mesh $h$ avoid jumps and exceptional points for all $m$. The inscribed sums $\sum_j\sqrt{h^2+D_j^2}$ then have lower limit at least the length of the curve: choose finitely many continuity points whose inscribed length is nearly the whole length, replace each by the nearest grid point and use the triangle inequality. That length is $\int\sqrt{1+|\alpha_\gamma^a|^2}+|\alpha^s_\gamma|$, since each jump costs its shortest angle. Average over offsets and circles with Fatou. The great circles through a random point $c$ in a random direction are meridians of polar coordinates around $c$, where one-dimensional restriction of BV functions applies (Ambrosio, Fusco and Pallara, *Functions of Bounded Variation and Free Discontinuity Problems*, Section 3.11). At a fixed $x$ the direction of the meridian is uniform over the choice of $c$. The mean length per unit travel is therefore
$$
 \frac1{4\pi}\left(\int\Phi(|\alpha^a|)\,dA+\kappa|\alpha^s|\right)\le C .
$$
The factor $\kappa=\mathbb E|\cos\psi|$ in the singular term comes from crossing a fixed direction at a uniform angle.

*Integrality.* [Ignat, Theorem 1](https://www.numdam.org/item/10.1016/j.anihpc.2004.07.003.pdf) treats exactly this measure for $u\in BV(S^2;S^1)$, with shortest signed angles on the jump set. At half turns he subtracts principal arguments, and [any other Borel rule](frame_exact_review.md#the-cited-theorem) works too. Its curl is $2\pi\sum_k(\delta_{p_k}-\delta_{n_k})$ with $\sum_k|p_k-n_k|<\infty$. The curl of $\cos\theta\,d\phi$ is $dA$ up to sign with an extra $2\pi$ at each pole. Rotate $\alpha$ by a right angle and choose the sign. This gives a flow with divergence $dA-2\pi\sum d_i\delta_{p_i}$, where the sum may be infinite. Testing with the constant function gives total charge two. Finally cancel all dipoles from some index on by adding $2\pi$ times the unit tangent of a shortest arc from each remaining $n_k$ to its $p_k$, or the reverse. Because $\Phi$ is $\kappa$-Lipschitz this adds at most $4\sum|p_k-n_k|$ with geodesic distances over the tail, which is as small as desired. $\square$

It remains to prove the following.

**Claim 2.** Every such $\sigma$ with finitely many charges satisfies $\mathcal G(\sigma)\ge4\pi+2G(\pi/2)$.

Then $4\pi C+\varepsilon\ge4\pi V$ for every $\varepsilon$, so $C\ge V$.

## Step 2. What a growing region pays

Call $\int(\Phi(|\sigma^a|)-1)dA+\kappa|\sigma^s|$ over a region its **excess**. It is never negative and adds up over disjoint regions. Claim 2 says that the total excess is at least $2G(\pi/2)$.

Let $m$ be a distance function $d(a,\cdot)$, or the smaller of two such functions. Let $U_t=\{m\le t\}$, let $L_t$ be the length of its boundary and $Q_t$ the sum of the $d_i$ inside it. The net flow through the boundary is $F_t=2\pi Q_t-|U_t|$ inward. Let $I$ be a finite union of open intervals of $t$ on which $m$ meets no charge. For every continuous $s:I\to[0,\kappa]$,
$$
 \text{excess of }\{m\in I\}\ \ge\ \int_I\left(s(t)|F_t|-(1+\Phi^*(s(t)))L_t\right)dt. \tag{1}
$$
Indeed first let $s$ vanish near the ends of $I$. Put $S(t)=\int_0^t\pm s$, with the sign of $F_t$ on each piece. The function $S\circ m$ has local Lipschitz constant at most $s(m)$, so smoothing it and pairing with $\sigma$ gives $\int s(m)\,d|\sigma|\ge|\int S(m)\,d\operatorname{div}\sigma|=\int_Is|F_t|\,dt$. Then use $\Phi(r)\ge s r-\Phi^*(s)$, $\kappa\ge s$ and the coarea formula. The general case is a limit. If $F_t$ changes sign inside an interval, cut there.

For one disc choose $s=\Phi'(|F_t|/L_t)$. The excess of an annulus $r<d(a,\cdot)<r'$ without charges is at least
$$
 \int_r^{r'}2\pi\sin t\left(\Phi\left(\frac{|2\pi Q-2\pi(1-\cos t)|}{2\pi\sin t}\right)-1\right)dt. \tag{2}
$$

* If $Q\ne0$ and $t\le\pi/2$ the flow is at least $2\pi\cos t$ in size, so the integrand is at least $g(t)$.
* If $Q=2$ and $0<t<\pi$ the flow is $2\pi(1+\cos t)$. The ratio is $\cot(t/2)$ and the integrand equals $k(t)=2\cos(t/2)\,g(t/2)$, which decreases on $[0,\pi]$.

## Step 3. Growing and merging discs

Start with a disc of radius zero at each charge. At every moment there are finitely many closed discs with disjoint interiors, and every charge lies in one of them. The charge of a disc is the sum inside it. Call a disc **dead** if its charge is zero and **live** otherwise. Since the total is two there is always a live disc.

While there are at least two live discs, let $\tau$ be the smallest live radius and grow all live discs of radius $\tau$ around their centers at unit speed. When two discs touch, replace them by one disc whose radius is the sum of theirs and which contains both. Such a disc exists: put its center on a shortest arc between the old centers, at distance at most the second radius from the first center and at most the first radius from the second. Repeat if the new disc meets another. The number of discs falls with every merge, so there are finitely many merges. The smallest live radius $\tau$ never decreases.

Book the excess on the open rings swept by growth. A ring lies outside every disc present when it is swept, so all rings are disjoint. This stays true when several merges happen at one moment and a new disc briefly overlaps a third one. Below, the excess of a disc means the excess booked on the rings inside it that its parts have swept.

**Pieces.** At any moment with level $\tau\le\pi/2$, every disc of radius $r$ has excess at least $\sum_kG(y_k)$ for some $y_k\in(0,\tau]$ with $\sum_ky_k=r$. This is true at the start. Merging concatenates the two lists. Growth happens only at $r=\tau$. Subadditivity gives such a disc excess at least $G(\tau)$, a single piece, and by (2) its growth adds at least the increase of $G$.

Let $\ell$ be the sum of the radii of all discs, dead ones included. Their total excess is at least
$$
 \Gamma_\tau(\ell)=\min\left\{\sum_kG(y_k):\ 0<y_k\le\tau,\ \sum_k y_k=\ell\right\}.
$$
By concavity the minimum uses as many pieces equal to $\tau$ as possible and one remainder. It decreases when $\tau$ grows.

**If $\ell$ reaches $\pi$ we are done**, since $G(y)\ge\frac{y}{\pi/2}G(\pi/2)$ for every piece. This covers the case in which $\tau$ reaches $\pi/2$ with two live discs left. So assume that $\ell<\pi$ until only one live disc remains. It has charge two. Stop at that moment and keep $\tau$ and $\ell$. Either the process started with a single charge, and $\tau=\ell=0$, or there were two live discs just before, and $\ell\ge2\tau$.

From then on grow the single live disc up to radius $\pi$, absorbing dead discs by the same merging rule. Its radius increases from its present value to $\pi$ by growth and by jumps. All radii ever contributed by jumps and by the present value sum to at most $\ell$, so growth covers a set of radii of measure at least $\pi-\ell$. If a merge asks for a radius of $\pi$ or more, the disc is the whole sphere and the process ends, with the same bound. Since $k$ decreases,
$$
 \text{total excess}\ \ge\ \Gamma_\tau(\ell)+\int_\ell^\pi k(t)\,dt
 =\Gamma_\tau(\ell)+\int_{\ell/2}^{\pi/2}4\cos q\,g(q)\,dq. \tag{3}
$$

## Step 4. Three cases

Put
$$
 N(q)=\int_q^{\pi/2}(4\cos z-2)\,g(z)\,dz .
$$
It decreases on $[0,\pi/3]$, increases afterwards and vanishes at $\pi/2$. The program certifies
$$
 N(0.86)>0,\qquad N(\pi/3)>-0.036,\qquad
 g(0.02)>3.87,\qquad g(0.85)<0.81. \tag{4}
$$

**Case 1: $\ell/2\le0.86$.** Since $\tau\le\ell/2$ we have $\Gamma_\tau(\ell)\ge\Gamma_{\ell/2}(\ell)=2G(\ell/2)$. By (3) the total excess is at least $2G(\pi/2)+N(\ell/2)\ge2G(\pi/2)$.

**Case 2: $\ell/2>0.86$ and $y=\ell-2\tau\ge0.02$.** Put $\tau_1=\ell/2-0.01>0.85$. Then $\tau\le\tau_1$ and
$$
 \Gamma_\tau(\ell)\ge 2G(\tau_1)+G(0.02)\ge2G(\ell/2)+G(0.02)-0.02\,g(0.85)\ge 2G(\ell/2)+0.061 .
$$
The total excess is at least $2G(\pi/2)+0.061-0.036$.

**Case 3: $\ell/2>0.86$ and $y<0.02$.** Then $\tau>0.85$. Look at the state just before the live discs dropped to one. A third live disc would give $y\ge\tau$, so there were exactly two, with centers $a,b$, radii $\tau$ and $\tau+e$, and total charge two. The dead discs have radii summing to $y'$ with $e+y'=y$. By the pieces property these discs have excess at least $2G(\tau)+G(y)$.

Use (1) with $m=\min(d(a,\cdot),d(b,\cdot))$ outside the discs. Keep only the $t\in(\tau+e,\pi/2)$ for which the boundary of $U_t$ misses every dead disc. A dead disc of radius $\rho$ blocks an interval of length at most $2\rho$, so at most $e+2y'\le2y$ of $(\tau,\pi/2)$ is lost. For the remaining $t$ the region $U_t$ contains charge two. Two discs of radius $t$ have total area $4\pi(1-\cos t)$ and total boundary $4\pi\sin t$. Overlap only reduces the area and boundary of their union, so
$$
 F_t\ge4\pi\cos t,\qquad L_t\le4\pi\sin t .
$$
With $s(t)=\Phi'(\cot t)$ and $1+\Phi^*\ge0$ the integrand in (1) is at least $2g(t)$. Hence
$$
 \begin{aligned}
 \text{total excess}&\ge2G(\tau)+G(y)+2\int_\tau^{\pi/2}g-2y\cdot2g(\tau)\\
 &\ge2G(\pi/2)+y\,(g(0.02)-4g(0.85))\ \ge\ 2G(\pi/2).
 \end{aligned}
$$
The last step uses $3.87>3.24$. This proves Claim 2. $\square$

**Theorem.** With advance notice the worst total travel factor of the globe is exactly $V$. The same value holds in expected travel for a player who randomizes before seeing a fixed independent route, with success almost surely for each route.

The upper bound and both remarks on randomization are in the [earlier note](frame_price.md#globe-upper-bound). In the language of fields, the polar frame minimizes the mean speed $\int\Phi(|\text{spin}|)$ among all frame fields on the sphere with finitely many defects, and jumps do not help.

## Checks

Run **python -B -m unittest lab.test_frame_exact** (under one second). The program computes the average in $g$ by the arithmetic-geometric mean with 40 digits. It bounds $N$ by monotone cells. It finds $N(0.86)\ge0.0023$, $N(\pi/3)\ge-0.0359$, $g(0.02)=3.8781\ldots$ and $g(0.85)=0.8091\ldots$. The evaluations are padded by $10^{-20}$, which is meant to exceed all rounding error. A separate program, run by **python -B -m unittest lab.test_frame_exact_interval** in about five seconds, rounds every operation outward and confirms all four inequalities. The narrowest margin in (4) is $0.0001$ and the one for $N(0.86)$ is $0.0023$.

As an independent test, $\mathcal G$ was computed on a grid of 40,000 points for 1,500 random configurations of up to eight charges, using explicit flows built from flows into single points. None came below the polar frame. The program for this test is not supplied.

Numerically $V=\Gamma(1/4)^4/(16\pi^2)+4\pi^2/\Gamma(1/4)^4$ to 40 digits.

## What remains open

The proof that a bad finite tour exists passes through a limit, so it gives no number of arcs for a given factor below $V$. This note does not show whether a single finite tour can cost exactly $V$. A written proof that none does, without a second reading so far, is in [the note on the number of arcs](arc_number.md). The proof uses that the hidden angle is a circle and that defects carry integer charge, so it does not transfer to the [four-sphere](frame_price.md#quaternionic-lower-bound).

## A route that fails

One can try to delete surplus pairs of opposite defects by rerouting the flow along its own lines without raising $|\sigma|$ anywhere. In a numerical search over 400 random flow plans with up to five sources, three plans, with two or three sources each, admitted no rerouting to two sinks and none to three sinks around one source. This is why the proof grows discs and compares only total costs.

## Sources

* [Ignat, The space BV(S²,S¹): minimal connection and optimal lifting](https://www.numdam.org/item/10.1016/j.anihpc.2004.07.003.pdf), Theorem 1. It supplies integrality of defects for maps with jumps. The [second reading](frame_exact_review.md#the-cited-theorem) states it exactly and derives it from standard facts. It is stated for maps to the circle. Dividing by the polar frame brings frame fields to that form.
* Growing and merging discs around defects is the standard ball construction for Ginzburg-Landau energies, due to Jerrard and to Sandier. This attribution is from general knowledge and their papers were not consulted. The energy here grows linearly in the spin, so the accounting and the last three cases are different.
* [Area minimizing unit vector fields on antipodally punctured unit 2-sphere](https://arxiv.org/abs/2102.11128) fixes the two defects in advance and minimizes a different energy.

No earlier result with this constant was found, but the search was short. Priority has not been established.
