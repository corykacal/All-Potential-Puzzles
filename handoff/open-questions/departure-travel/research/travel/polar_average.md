# The average over polar frames is the exact price

How much extra travel must a player spend who steers a quaternionic frame over the four-sphere, knows the whole route in advance, and has to restore the frame whenever a reading comes back? [Frame travel from intersecting return tests](frame_price.md) placed the worst total travel factor between $1.4632$ and $15\pi/32$. The exact value is $15\pi/32=1.47262\ldots$, so choosing a random pole and carrying the frame along meridians from it cannot be beaten in the worst case. The reason is that every circle on the sphere, of any size, forces half a turn of each hidden quaternion, measured against a reference that the circle itself supplies, and a suitable average over circles turns this into the full price. The price is approached by tours of more and more circular arcs, but no single route ever reaches it.

Status: exact price $15\pi/32$ reviewed. Companion price $\pi/2$ for the $\mathrm{SU}(2)$ frame over the two-sphere reviewed. The statement that no single request attains the price reviewed. The step that turns a label over after a lap and the counting step of the loop argument Lean-accepted. Details are in [the second reading](polar_average_review.md).

## Setting

Definitions are those of [the earlier note](frame_price.md#what-is-being-steered). Vectors in $\mathbb H^2$ carry scalars on the right and $v^*w=\bar v_1w_1+\bar v_2w_2$. A point $x$ of the unit sphere $S^4$ is a quaternionic line $\ell_x$, and a unit vector $(a,b)$ lies over $(|a|^2-|b|^2,\,2b\bar a)$. The line of the antipode of $x$ is the orthogonal complement of $\ell_x$. A frame over $x$ is a matrix in $\mathrm{Sp}(2)$ whose first column lies in $\ell_x$. Its second column then lies in $\ell_{-x}$. Distance $d_G$ on $\mathrm{Sp}(2)$ comes from the norm
$$2(|p|^2+|q|^2)+4|w|^2$$
of a velocity with diagonal entries $p,q$ and off-diagonal entries $w,-\bar w$. A request is a rectifiable path of positive length, known in advance. The travel factor is group length over visible length.

Write $\angle$ for the angle between nonzero vectors of $\mathbb R^8$ or $\mathbb H=\mathbb R^4$, and $d$ for distance on $S^4$.

**Theorem.** The supremum over requests of the least repeatable travel factor is $15\pi/32$. The supremum over requests made of finitely many circular arcs is the same. So is the best worst-case expected factor for a player who randomizes before seeing an independently fixed route.

**Proposition.** No single request attains it. Every request has a repeatable play with factor strictly below $15\pi/32$.

The upper bound is the [polar average](frame_price.md#quaternionic-upper-bound). The next sections prove the lower bound. The proposition is proved [further down](#no-single-route-attains-the-price).

## From frames to single columns

Suppose every tour of finitely many circular arcs can be played with factor at most $C$. The [crossing lemma](frame_price.md#a-test-for-all-crossings-at-once), used only for shortest arcs, gives a jointly measurable random assignment $A(x)$ of frames with
$$\mathbb E\,d_G(A(x),A(y))\le C\,d(x,y)\qquad\text{for every fixed pair } x,y. \tag{1}$$
It may be discontinuous everywhere.

Let $s(x)$ and $s'(x)$ be the columns of $A(x)$. In a velocity as above the columns move at speeds $\alpha,\beta$ with $\alpha^2=|p|^2+|w|^2$ and $\beta^2=|q|^2+|w|^2$. The squared norm is $2(\alpha^2+\beta^2)\ge(\alpha+\beta)^2$. Integrating along paths,
$$d_G(A(x),A(y))\ \ge\ \angle(s(x),s(y))+\angle(s'(x),s'(y)). \tag{2}$$
Here $s(x)$ is a unit vector of $\ell_x$, and so is $s'(-x)$. It therefore suffices to prove the next statement and apply it to both columns.

**Column bound.** Let $s$ be a jointly measurable random choice of unit vectors $s(x)\in\ell_x$ with $\mathbb E\angle(s(x),s(y))\le C\,d(x,y)$ for every fixed pair. Let $x$ be uniform on $S^4$ and $x'$ uniform at distance $h$ from $x$, both independent of $s$. Then
$$\liminf_{h\to0}\ \frac1h\,\mathbb E\,\angle(s(x),s(x'))\ \ge\ \frac{15\pi}{64}.$$

With (1) and (2) this gives $C\ge2\cdot15\pi/64$.

## Splitting an angle among random centres

For $z\in S^4$ choose a unit vector $v$ orthogonal to $\ell_z$. For $p,q\in\mathbb H^2$ outside $\ell_z$ put $\vartheta_z(p,q)=\angle(v^*p,v^*q)$. Another choice of $v$ multiplies both quaternions on the left by the same unit, so $\vartheta_z$ is well defined.

**Lemma 1.** For $z$ uniform on $S^4$ and fixed unit $p,q$ we have $\angle(p,q)=\mathbb E_z\,\vartheta_z(p,q)$.

*Proof.* Take $w$ uniform on the unit sphere of $\mathbb R^8$. The hyperplane orthogonal to $w$ separates $p$ from $q$ with probability $\angle(p,q)/\pi$. Write $w=vc$ with $c$ a uniform unit quaternion independent of the line of $w$. That line is uniform and so is its antipode $z$. Given $z$, the real part of $w^*p$ is the real inner product of $c$ with $v^*p$. The signs for $p$ and $q$ differ with conditional probability $\vartheta_z(p,q)/\pi$. $\square$

## One real plane for a whole circle

**Lemma 2.** Let $\Gamma\subset S^4$ be a circle, great or small. There is a real two-dimensional subspace $U\subset\mathbb H^2$ that meets $\ell_x$ in a real line exactly when $x\in\Gamma$, and otherwise only in zero. It is unique up to right multiplication by a nonzero quaternion. Its unit vectors form a great circle of $S^7$, and turning a unit vector of $U$ by an angle $\varphi$ moves its point on $\Gamma$ by the angle $2\varphi$ about the centre of $\Gamma$.

*Proof.* Take distinct points $x,y,z$ of $\Gamma$. Since $\mathbb H^2=\ell_x\oplus\ell_y$, a nonzero vector of $\ell_z$ is $u+u'$ with $u\in\ell_x$ and $u'\in\ell_y$ nonzero. Let $U$ be the real span of $u,u'$. For a unit vector $u_1\cos\varphi+u_2\sin\varphi$ of $U$, in an orthonormal real basis, the corresponding point of $S^4$ is quadratic in the vector. It has the form $a+b\cos2\varphi+c\sin2\varphi$ with $a,b,c\in\mathbb R^5$. These points lie in a plane and on the sphere and include three distinct points. They form an ellipse that lies on a circle, hence they run once around the circle through $x,y,z$ at constant speed. That circle is $\Gamma$. Distinct real lines of $U$ give distinct points, which proves the intersection claim.

For uniqueness let $V$ be another such plane. It contains nonzero vectors of $\ell_x,\ell_y,\ell_z$, and after real scaling the third is the sum of the first two. The third is also $(u+u')c$ for some nonzero quaternion $c$. Comparing components in $\ell_x\oplus\ell_y$ shows that the first two are $uc$ and $u'c$, so $V=Uc$. $\square$

On an arc of $\Gamma$ choose a continuous unit vector $e(x)\in U\cap\ell_x$. Define the **label** $k(x)\in S^3$ by $s(x)=e(x)k(x)$. For two points joined by a given arc of $\Gamma$, the **label step** along the arc is $\angle(k(x),k(y))$ with $e$ continued along that arc. Replacing $e$ by $-e$, or $U$ by $Uc$ with $|c|=1$, does not change it. Lemma 2 says that $e$ becomes $-e$ after one lap. Hence, for any finite cyclic list of points that goes once around $\Gamma$, the successive labels lead from $k$ to $-k$, and
$$\text{the label steps of one lap add up to at least }\pi. \tag{3}$$
No continuity of $s$ is used.

**Lemma 3.** If $x,y,z$ are distinct points of $\Gamma$, then $\vartheta_z(s(x),s(y))$ is the label step along the arc from $x$ to $y$ that avoids $z$.

*Proof.* Let $v$ be a unit vector orthogonal to $\ell_z$ and let $u_0\in U\cap\ell_z$ be nonzero. The real linear map $u\mapsto v^*u$ on $U$ kills $u_0$, so its image is $\mathbb R q$ for one quaternion $q$. It vanishes only on $\mathbb R u_0$. Along an arc avoiding $z$ we get $v^*e=\rho q$ with a real continuous $\rho$ without zeros, hence of one sign. Therefore $v^*s(x)$ and $v^*s(y)$ are multiples of $qk(x)$ and $qk(y)$ by real numbers of the same sign. $\square$

So the same labels serve all centres $z$ on the circle. This is what allows the charge to be spread evenly along it.

## Averaging over circles

Let $x,x'$ be as in the column bound and $z$ uniform on $S^4$, independent. Almost surely the three points are distinct and span a circle $\Gamma$, of Euclidean radius $\sin r$ with $0<r\le\pi/2$. Call the shorter arc from $x$ to $x'$ the short arc and let $f\le1/2$ be its fraction of the circle. It depends only on $h$ and $r$. Its length is at least $h$, so
$$f\ \ge\ \frac{h}{2\pi\sin r}. \tag{4}$$

**One circle.** Fix a circle $\Gamma$ of this radius with the two points on it, and apply to all of it one uniform random rotation $R$ of the sphere. Let $D$ be the expected label step along the short arc of $R\Gamma$. Put $m=\lfloor1/f\rfloor$. Starting at the first point take $m$ steps of fraction $f$ around $\Gamma$ and one remaining step of fraction $f'=1-mf<f$. Each of the first $m$ steps has expectation $D$, because the pair of its endpoints is a rotated copy of the first pair. For the remaining step, between points $y,y'$ say,
$$|k(y)-k(y')|=|e(y')k(y)-e(y')k(y')|\le|e(y)-e(y')|+|s(y)-s(y')|.$$
The first term is at most $\pi f'$ by Lemma 2. The expectation of the second is at most $C\cdot2\pi f'$ by hypothesis, since the circle has length at most $2\pi$. An angle is at most $\pi/2$ times the chord. So the remaining step has expectation at most $Kf$ with $K=\frac\pi2(\pi+2\pi C)$. By (3), $mD+Kf\ge\pi$. As $m\le1/f$,
$$D\ \ge\ f\,(\pi-Kf). \tag{5}$$

**All circles.** The joint law of $(x,x',z)$ is invariant under rotations. We may therefore condition on the shape of the triple and average over its rotations. Keep only triples for which $z$ is off the short arc. Lemmas 1 and 3 and inequality (5) give
$$\frac1h\,\mathbb E\,\angle(s(x),s(x'))\ \ge\ \mathbb E\left[\mathbf 1_{\{z\ \text{off the short arc}\}}\,\frac fh\,\max(0,\pi-Kf)\right]. \tag{6}$$

**The limit.** Write $x'=x\cos h+e\sin h$ with $e$ a uniform unit tangent, and keep $x,e,z$ fixed while $h\to0$. Almost surely $z$ is different from $\pm x$ and off the great circle through $x$ tangent to $e$. Then $\Gamma$ converges to the circle through $x$ tangent to $e$ and through $z$. Its radius converges to the radius $\sin r_0>0$ of that circle, $z$ is eventually off the short arc, $f\to0$, and by (4) the lower limit of $f/h$ is at least $1/(2\pi\sin r_0)$. Fatou's lemma applied to (6) gives
$$\liminf_{h\to0}\frac1h\,\mathbb E\,\angle(s(x),s(x'))\ \ge\ \frac12\,\mathbb E\,\frac1{\sin r_0}. \tag{7}$$

**The law of the radius.** Project stereographically from $x$ to $\mathbb R^4$, the equatorial space orthogonal to $x$. Circles through $x$ tangent to $e$ become lines in direction $e$. Let $\eta\in\mathbb R^3$ be the component orthogonal to $e$ of the image $Y$ of $z$. The circle is symmetric under reversing $e$, so $x$ and the point with image $\eta$ are opposite on it. Their Euclidean distance is $2/\sqrt{1+|\eta|^2}$, hence $\sin r_0=1/\sqrt{1+|\eta|^2}$. The uniform law on $S^4$ gives $Y$ the density $6\pi^{-2}(1+|Y|^2)^{-4}$. Integrating over the coordinate along $e$ gives $\eta$ the density
$$\frac{15}{8\pi}\,(1+|\eta|^2)^{-7/2}\quad\text{on }\mathbb R^3.$$
Consequently
$$\mathbb E\,\frac1{\sin r_0}=\frac{15}{2}\int_0^\infty\frac{\rho^2\,d\rho}{(1+\rho^2)^3}=\frac{15}2\cdot\frac\pi{16}=\frac{15\pi}{32}.$$
With (7) this is the column bound, and the theorem follows. $\square$

## Why earlier tests stopped short

Great circles alone see only part of the structure. Write $N=\sqrt{1+|a|^2}$ for the speed factor in a direction where the hidden velocity of one column is $a/2$ with $a\in\mathbb R^3$. The horizontal velocity of the column is $1/2$. With the density above,
$$\sqrt{1+|a|^2}=\int_{\mathbb R^3}|a+\eta|\,\frac{15}{8\pi}(1+|\eta|^2)^{-7/2}\,d\eta .$$
This is Lemma 1 for infinitely close points. Here $|a+\eta|$ is twice the speed of the label along the circle with offset $\eta$, and its integral over each circle is at least $2\pi$. Great circles are the single value $\eta=0$. A polar frame keeps equality on every circle at once. Along any circle that avoids its singular point its labels follow one great circle of $S^3$ in a constant direction through exactly half a turn. Indeed the column at $x$ is the normalized projection of one fixed vector $f$ to $\ell_x$, so its label is $e(x)^*f$ divided by its length, and $e\mapsto e^*f$ is real linear on the plane $U$. On a circle through the singular point the label is constant and jumps to its opposite there.

Using great circles together with the known law of the discrepancy between antipodes cannot give the exact price. On a great circle whose distance from the singular point has cosine $c$ with $0<c<1$, a polar frame has label angle $\psi(t)$ with $x=2\psi'=\sqrt{1-c^2}/(1-c\cos t)$ and speed $\sqrt{1+x^2}$. Add to $\psi$ a small function of period $\pi$. This changes no difference $\psi(t+\pi)-\psi(t)$, so the law between antipodes is kept. The cost stays the same to first order for all such functions only if $P(t)+P(t+\pi)$ is constant, where $P=x/\sqrt{1+x^2}$. With $s=\sqrt{1-c^2}$ the square of this sum is $1+s$ at $t=0$ and $4s^2/(1+s^2)$ at $t=\pi/2$. They agree only when $(s-1)(s^2-2s-1)=0$, which has no root in $(0,1)$. So some labelling of great circles with the same antipodal law is cheaper than the polar one, and smaller circles are needed.

## No single route attains the price

Let $\gamma:[0,L]\to S^4$ be a request parameterized by arc length, with trace $\Gamma$, and put $c=15\pi L/32$. Suppose that every repeatable play costs at least $c$. We derive a contradiction. Distances $|x-y|$ in this section are straight distances in $\mathbb R^5$, and $B_R$ is the open ball of radius $R$ about a point $x_0\in\Gamma$ to be chosen.

For $q\in S^4$ let $F_q$ be the polar frame that is singular only at $q$, and $J(q)$ the group length of its lift of $\gamma$. For $q\notin\Gamma$ it is a legal play, so $J(q)\ge c$. The mean of $J$ over the sphere is $c$. Hence $J(q)=c$ for almost every $q$. The idea is to move $q$ to a point of the route. The frame then makes a sudden half-turn there, and a sudden turn is never the cheapest way.

**A good point.** For almost every $x_0\in\Gamma$ in length measure the following hold.

* It is visited at finitely many times $t_1,\dots,t_m$, all inside $(0,L)$, and $\gamma'(t_i)$ exists and has length one. This is the area formula together with the fact that Lipschitz images of null sets are null.
* The vectors $\gamma'(t_i)$ are parallel. Indeed, if $\gamma(t)=\gamma(t')$ with independent derivatives, then $\gamma(a)-\gamma(b)=\gamma'(t)(a-t)-\gamma'(t')(b-t')+o(|a-t|+|b-t'|)$ is nonzero for all other $(a,b)$ near $(t,t')$. So $(t,t')$ is an isolated point of $\{(a,b):\gamma(a)=\gamma(b)\}$, and a subset of the plane has countably many isolated points.
* The length of $\gamma$ inside $B_R$ is $2mR+o(R)$. This is the density theorem for rectifiable sets of finite length and differentiation of the multiplicity.

Fix such a point and let $\tau=\gamma'(t_1)$. Since $\gamma$ leaves $x_0$ at unit speed at each $t_i$, the component $I_i$ of $\gamma^{-1}(B_R)$ around $t_i$ shrinks to $t_i$ as $R\to0$. For small $R$ these $m$ intervals have disjoint closures, and $\gamma$ meets the sphere $|x-x_0|=R$ at least $2m$ times. The integral over $R'\in(0,R)$ of the number of such meetings is at most the length of $\gamma$ in $B_R$. So the set $G$ of radii with exactly $2m$ meetings fills $(0,R)$ up to measure $o(R)$. If $R\in G$ is small then $\gamma^{-1}(B_R)$ is exactly $I_1\cup\dots\cup I_m$, because another component would produce further meetings or would join two of the $I_i$ into a stretch of route from $t_i$ to $t_{i'}$ that stays in the closed ball, which is impossible for small $R$. In that case $\Gamma\cap B_R\setminus\{x_0\}$ lies in two narrow opposite cones around $\tau$ and $-\tau$. Put $\sigma=1$ on the first part and $\sigma=-1$ on the second. Every sphere with radius in $G$ is met once on each side by each $I_i$. By the coarea formula, every Lipschitz $h$ with $h'=0$ outside $G$ satisfies
$$\int_{I_i}\left|\tfrac{d}{dt}h(|\gamma(t)-x_0|)\right|dt=2\int_0^R|h'|. \tag{8}$$

**Labels near the singular point.** Let $Z\in\mathbb H$ be the stereographic coordinate centred at $q$ and $\nu=Z/|Z|$. The line over $Z$ contains $(Z,1)$, its complement contains $(-1,\bar Z)$, and the polar formula with $X=Z^{-1}$ reads
$$F_q=\frac1{\sqrt{1+|Z|^2}}\begin{pmatrix}Z&-1\\1&\bar Z\end{pmatrix}\begin{pmatrix}\bar\nu&0\\0&\nu\end{pmatrix}.$$
The first factor is a smooth frame near $q$, with derivatives bounded uniformly for $q$ near $x_0$. So both labels of $F_q$ at $x$ are given by the direction from $q$ to $x$. If $\nu$ moves with speed $v$ along the route, the vertical speed is $2v$ up to a bounded error. For $q=x_0$ the direction $\nu$ tends to $\kappa$ or $-\kappa$ as $x\to x_0$ on the side $\sigma=1$ or $\sigma=-1$, where $\kappa$ is the quaternion of the direction $\tau$.

**The limit frame.** Let $J_0$ be the group length of $F_{x_0}$ along $\gamma$ with the visits to $x_0$ left out. Then
$$J_0+2\pi m\le c. \tag{9}$$
To see this let $q_j\to x_0$ with $J(q_j)=c$. Fix a small $\rho\in G$. Outside $B_\rho$ the cost converges to that of $F_{x_0}$. On each $I_i$, taken for the radius $\rho$, the direction from $q_j$ has to pass between the directions of the two endpoints, whose angle is in the limit $\pi-o(1)$ as $\rho\to0$. This costs at least $2\pi-o(1)$. Let $j\to\infty$ and then $\rho\to0$. In particular $J_0$ is finite.

**A cheaper play.** Fix a small $R\in G$ and a Lipschitz function $h$ on $[0,R]$ that equals one near zero, vanishes at $R$, decreases, and has $h'=0$ outside $G$. Fix a unit imaginary quaternion $u$. For small $\varepsilon>0$ put $\psi=\varepsilon\sigma h(|x-x_0|)$ on $\Gamma\cap B_R\setminus\{x_0\}$ and $\psi=0$ on the rest of $\Gamma$. This is continuous off $x_0$. Multiply $F_{x_0}$ on the right by the diagonal matrix with both entries $e^{\psi u}$. A vertical velocity entry $a$ becomes $e^{-\psi u}(a+\psi'u)e^{\psi u}$ and the horizontal speed stays one. Collect the two vertical entries of $F_{x_0}$, multiplied by $\sqrt2$, in a vector $b\in\mathbb R^6$. The speed changes from $N=\sqrt{1+|b|^2}$ to at most
$$N+\frac{|b|}{N}\,2|\psi'|+2|\psi'|^2 .$$
By (8) the integral of $|\psi'|$ over the route is $2m\varepsilon$. As $|b|/N<1$ wherever $b$ is finite, the number $\eta=\int(1-|b|/N)\,|h(|\gamma-x_0|)'|\,dt$ is positive, and it does not depend on $\varepsilon$. So the cost away from $x_0$ is at most $J_0+4m\varepsilon-2\eta\varepsilon+O(\varepsilon^2)$.

The sudden turn has become shorter. At $x_0$ the second label now goes from $-\kappa e^{-\varepsilon u}$ to $\kappa e^{\varepsilon u}$, an angle $\pi-2\varepsilon$, and the first one likewise with $\bar\kappa$.

It remains to replace the sudden turn by a continuous one that depends only on the position in $\Gamma$. Take a small $\rho\in G$. For $\rho/2\le|x-x_0|\le\rho$ slide both labels along geodesics to their limit values on the same side, with a parameter that is a function of $|x-x_0|$, has slope at most $4/\rho$ and is constant outside $G$. By (8) and the finiteness of $J_0$ this costs $o(1)$ as $\rho\to0$. For $|x-x_0|\le\rho/2$ let both labels run along the geodesics of length $\pi-2\varepsilon$ between the limit values, as a monotone function of the signed distance $\sigma|x-x_0|$ that is constant outside $G$. By (8) each of the $m$ visits costs $2(\pi-2\varepsilon)+o(1)$.

The result is a continuous frame on all of $\Gamma$, hence a repeatable play. Its cost is at most
$$J_0+4m\varepsilon-2\eta\varepsilon+O(\varepsilon^2)+2m(\pi-2\varepsilon)+o(1)\ \le\ c-2\eta\varepsilon+O(\varepsilon^2)+o(1)$$
by (9). Choose $\varepsilon$ small and then $\rho$ small. The cost is below $c$, a contradiction. $\square$

## The same argument one dimension lower

Replace $\mathbb H$ by $\mathbb C$. The frame is a matrix in $\mathrm{SU}(2)$ over the line of its first column, a point of the unit two-sphere. Scale the metric so that horizontal motion costs its visible length. The group distance is then twice the angle between first columns. Lemmas 1 to 3 hold word for word with $c$ and $k$ on the unit circle, $z$ uniform on $S^2$ and $\eta\in\mathbb R$ with density $\frac12(1+\eta^2)^{-3/2}$. The lower bound is $\mathbb E\sqrt{1+\eta^2}=\pi/2$. For the upper bound transport from a random pole. At angle $\psi$ between the path and the meridian the squared speed is $1+\tan^2(\theta/2)\sin^2\psi$. Here $\tan^2(\theta/2)$ is the ratio $X/Y$ of independent exponential variables. Then $X\sin^2\psi$ is a gamma variable of shape $1/2$, and the mean speed is $B(1/2,1/2)/B(1,1/2)=\pi/2$. The crossing lemma uses only compactness of the group and applies unchanged.

**Corollary.** For an $\mathrm{SU}(2)$ frame over the two-sphere the exact factor is $\pi/2$. No single request attains it, by the proof above with one label on the unit circle.

This does not decide the [globe with an ordinary frame](frame_price.md#globe-lower-bound). There a vector and its negative describe the same frame, so a lap need not change any label and (3) is lost. Its known upper bound $1.3228$ is indeed below $\pi/2$.

## Checks

Run **python3 -B -m unittest lab.test_polar_average** (about two seconds, standard library). [The program](../../lab/polar_average.py) compares the two sides of Lemma 1 by sampling, builds the real plane of random circles and tests its turning speed, its change of sign and Lemma 3 for all centres between sample points with unrelated random vectors over the samples, tests the radius formula and the label formula near a singular point, evaluates a great circle with the singular point moving onto it, integrates the density and the formula for $\sqrt{1+|a|^2}$ over circles, and estimates the polar price directly. These are numerical checks and not part of the proof.

[HalfTurnLoop.lean](../../proofs/HalfTurnLoop.lean) checks the counting behind inequality (3) and the averaged form $mD+\text{rest}\ge\pi$ for finitely many copies of a loop, with distances in whole units of an abstract label space. That the label comes back reversed is a hypothesis there. [PlaneLabels.lean](../../proofs/PlaneLabels.lean) proves it from the real plane of Lemma 2 over any ring without zero divisors, for an arbitrary function $s$ of the point, and also proves the algebra of Lemma 3. Both files take the plane of a circle and the reversal of $e$ after a lap as given. The crossing lemma, the geometry of circles and the limit are on paper only.

## What remains open

* The proof gives no bound on the number of arcs needed to force a factor close to $15\pi/32$. That this number tends to infinity is shown in [No fixed number of arcs forces the full price of a frame](arc_number.md).
* It is not shown that polar frames are the only optimal random assignments.

## Sources

The crossing lemma and the upper bound are in [the earlier note](frame_price.md). Lemma 1 is the usual hyperplane count for angles on a sphere, applied in two stages. The area formula, the density of rectifiable sets and the coarea formula used for single routes are standard, see Federer, *Geometric Measure Theory*, Sections 3.2.3, 3.2.19 and 3.2.22.

Related results concern other quantities. [DeTurck, Gluck and Storm](https://arxiv.org/abs/1009.5439) show that the Hopf projections have the least Lipschitz constant in their homotopy classes. [Brito, Conrado, Gonçalves and Nicoli](https://arxiv.org/abs/2102.11128) bound the area of unit tangent fields on a twice punctured sphere from below, and [a recent preprint](https://arxiv.org/abs/2602.22961) gives a gap for the volume of smooth unit fields on odd spheres, where radial fields with two singular points are the ideal case. [Bourgoin](https://arxiv.org/abs/math/0604038) shows that $x/|x|$ minimizes the weighted energy $\int f(|x|)|\nabla u|$ on a ball for nondecreasing $f$, with the boundary values fixed. The singular point and the boundary are not prescribed here. A search found no earlier result on the mean stretch of sections of the fibration of the seven-sphere over the four-sphere.
