# The average over polar frames is the exact price

How much extra travel must a player spend who steers a quaternionic frame over the four-sphere, knows the whole route in advance, and has to restore the frame whenever a reading comes back? [Frame travel from intersecting return tests](frame_price.md) placed the worst total travel factor between $1.4632$ and $15\pi/32$. The exact value is $15\pi/32=1.47262\ldots$, so choosing a random pole and carrying the frame along meridians from it cannot be beaten in the worst case. The reason is that every circle on the sphere, of any size, forces half a turn of each hidden quaternion, and a suitable average over circles turns this into the full price.

Status: exact price $15\pi/32$ written. Companion price $\pi/2$ for the $\mathrm{SU}(2)$ frame over the two-sphere written. Counting step of the loop argument Lean-accepted. Whether one single request attains the price is open.

## Setting

Definitions are those of [the earlier note](frame_price.md#what-is-being-steered). Vectors in $\mathbb H^2$ carry scalars on the right and $v^*w=\bar v_1w_1+\bar v_2w_2$. A point $x$ of the unit sphere $S^4$ is a quaternionic line $\ell_x$, and a unit vector $(a,b)$ lies over $(|a|^2-|b|^2,\,2b\bar a)$. The line of the antipode of $x$ is the orthogonal complement of $\ell_x$. A frame over $x$ is a matrix in $\mathrm{Sp}(2)$ whose first column lies in $\ell_x$. Its second column then lies in $\ell_{-x}$. Distance $d_G$ on $\mathrm{Sp}(2)$ comes from the norm
$$2(|p|^2+|q|^2)+4|w|^2$$
of a velocity with diagonal entries $p,q$ and off-diagonal entries $w,-\bar w$. A request is a rectifiable path of positive length, known in advance. The travel factor is group length over visible length.

Write $\angle$ for the angle between nonzero vectors of $\mathbb R^8$ or $\mathbb H=\mathbb R^4$, and $d$ for distance on $S^4$.

**Theorem.** The supremum over requests of the least repeatable travel factor is $15\pi/32$. The same value is obtained with requests made of finitely many circular arcs, and in expectation for a player who randomizes before seeing an independently fixed route.

The upper bound is the [polar average](frame_price.md#quaternionic-upper-bound). The rest proves the lower bound.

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

Great circles alone see only part of the structure. Write $N=\sqrt{1+|a|^2}$ for the speed factor in a direction where the hidden velocity of one column is $a\in\mathbb R^3$. With the density above,
$$\sqrt{1+|a|^2}=\int_{\mathbb R^3}|a+\eta|\,\frac{15}{8\pi}(1+|\eta|^2)^{-7/2}\,d\eta .$$
This is Lemma 1 for infinitely close points. Here $|a+\eta|$ is the speed of the label along the circle with offset $\eta$, and its integral over each circle is at least $2\pi$. Great circles are the single value $\eta=0$. A polar frame keeps equality on every circle at once. Along any circle its labels follow one great circle of $S^3$ in a constant direction through exactly half a turn.

## The same argument one dimension lower

Replace $\mathbb H$ by $\mathbb C$. The frame is a matrix in $\mathrm{SU}(2)$ over the line of its first column, a point of the unit two-sphere. Scale the metric so that horizontal motion costs its visible length. The group distance is then twice the angle between first columns. Lemmas 1 to 3 hold word for word with $c$ and $k$ on the unit circle, $z$ uniform on $S^2$ and $\eta\in\mathbb R$ with density $\frac12(1+\eta^2)^{-3/2}$. The lower bound is $\mathbb E\sqrt{1+\eta^2}=\pi/2$. For the upper bound transport from a random pole. At angle $\psi$ between the path and the meridian the squared speed is $1+\tan^2(\theta/2)\sin^2\psi$. Here $\tan^2(\theta/2)$ is the ratio $X/Y$ of independent exponential variables. Then $X\sin^2\psi$ is a gamma variable of shape $1/2$, and the mean speed is $B(1/2,1/2)/B(1,1/2)=\pi/2$. The crossing lemma uses only compactness of the group and applies unchanged.

**Corollary.** For an $\mathrm{SU}(2)$ frame over the two-sphere the exact factor is $\pi/2$.

This does not decide the [globe with an ordinary frame](frame_price.md#globe-lower-bound). There a vector and its negative describe the same frame, so a lap need not change any label and (3) is lost. Its known upper bound $1.3228$ is indeed below $\pi/2$.

## Checks

Run **python3 -B -m unittest lab.test_polar_average** (about one second, standard library). [The program](../../lab/polar_average.py) compares the two sides of Lemma 1 by sampling, builds the real plane of random circles and tests its turning speed, its change of sign and Lemma 3 for all centres between sample points with unrelated random vectors over the samples, tests the radius formula, integrates the density and the formula of the previous section, and estimates the polar price directly. These are numerical checks and not part of the proof.

[HalfTurnLoop.lean](../../proofs/HalfTurnLoop.lean) checks inequality (3) and the averaged form $mD+\text{rest}\ge\pi$ for finitely many copies of a loop, with distances in whole units of an abstract label space. The crossing lemma, the geometry of circles and the limit are on paper only.

## What remains open

* It is not decided whether some single request has least factor exactly $15\pi/32$, or whether the supremum is only approached.
* The proof gives no bound on the number of arcs needed to force a factor close to $15\pi/32$.
* It is not shown that polar frames are the only optimal random assignments.

## Sources

The crossing lemma and the upper bound are in [the earlier note](frame_price.md). Lemma 1 is the usual hyperplane count for angles on a sphere, applied in two stages. SOURCES_LINE
