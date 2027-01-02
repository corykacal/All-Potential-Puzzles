# Frame travel from intersecting return tests

A circle can be cheap to steer by itself and expensive when the player has to agree with all the other circles at their crossings. This note bounds two [advance notice problems](../open_questions.md). For the quaternionic frame the two estimates are within one percent of each other.

| Visible pointer and hidden frame | Lower bound | Upper bound |
|---|---:|---:|
| Unit two-sphere, ordinary frame in $SO(3)$ | $1.1815$ | $1.3228$ |
| Unit four-sphere, quaternionic frame in $\mathrm{Sp}(2)$ | $1.4632$ | $15\pi/32<1.4727$ |

Each entry bounds the infimum of the **worst total travel factor**. A request is any rectifiable path on the visible sphere of positive length $L$. It is announced in full. The player chooses a continuous frame above it and must restore that frame on every revisit of the same reading. Travel is group length divided by $L$. No interval costs are checked. The factor without repeatability is one. The upper bounds also hold in expectation for a player who randomizes before seeing a fixed independent route. Success in this last experiment is almost sure for each such route. The same lower bounds still apply, since the expected cost of successful programs on a fixed request is at least its infimum over individual programs.

These results improve the [latitude and polar estimates for the globe](../departure/advance_control.md#a-finite-comparison-for-the-globe) and quantify the [quaternionic example](../departure/spine_control.md#strict-examples). They leave the sharp constants open. The lower bounds already hold with piecewise smooth requests made of finitely many circular arcs. The proof forces a bad finite request by contradiction. It gives no bound on the number of arcs.

## What is being steered

In each case the player can apply any common group motion by left multiplication. Write the initial frame as $A_0h$ with an unknown element $h$ of the group $H$ fixing the reference pointer. Following chosen frames $A(t)$ with $A(0)=A_0$ means commanding $A(t)A_0^{-1}$. This sends every hidden start to $A(t)h$. The metric is bi-invariant, so command and frame lengths agree. No hidden angle, torque or extra control observation is available.

On the globe use ordinary angular speed. In four dimensions use quaternionic unitary two-by-two matrices. For first column $(a,b)$ the visible point is
$$
 (|a|^2-|b|^2,\ 2b\bar a)\in\mathbb R\oplus\mathbb H.
$$
The stabilizer $H$ of north consists of diagonal pairs of unit quaternions. The sphere identifies with the matrices $2vv^*-I$ for unit first columns $v$. These form a round sphere in the space of traceless Hermitian matrices and conjugation by a quaternionic unitary is an isometry. Use the norm
$$
 \left\|\begin{pmatrix}p&-\bar w\\w&q\end{pmatrix}\right\|^2
 =2(|p|^2+|q|^2)+4|w|^2
$$
at the identity, where $p,q$ are imaginary. This is twice squared Frobenius norm. The off-diagonal component moves the pointer at speed $2|w|$. The two independent vertical distances are round distances on unit three-spheres scaled by $\sqrt2$. Keeping track of both signs of a quaternion is essential. This is a test on $\mathrm{Sp}(2)$ itself.

For both devices call the orthogonal complement of the vertical motion horizontal. Horizontal transport along any rectifiable arc exists by solving the smooth connection equation in arc length. It costs exactly visible length. For prescribed frames $A,B$ at the endpoints of an arc of length $h$, let $D$ be the intrinsic vertical distance of the transported $A$ from $B$. The least cost on that arc ignoring intermediate revisits is
$$
 c(A,B)=\sqrt{h^2+D^2}.
$$
Indeed write an arbitrary lift as the horizontal lift times a path in $H$. The two velocity components are orthogonal. The triangle inequality for the vector of speeds proves the lower bound and a shortest vertical path at constant rate per visible length attains it. This argument also works on rectifiable lifts by joint arc-length parameterization.

## A test for all crossings at once

**Lemma.** Suppose every finite circular-arc tour admits repeatable travel at most $C$ times its length. There is a random measurable assignment of frames $A(x)$ to the entire sphere such that for every fixed directed circular arc $x\to y$ of length $h$,
$$
 \mathbb E\, c(A(x),A(y))\le C h.
$$
The assignment need not be continuous. In particular the lemma gives only a necessary condition for repeatable play.

**Proof.** Fix finitely many arcs and nonnegative weights. Traverse each arc forward and backward as many times as a large integer times its weight, rounded down. Use a bounded amount of connecting travel. The program gives one frame per endpoint by repeatability. Costs in both directions obey the same endpoint lower bound. Let the multiplier grow. By compactness, for these weights some assignment has weighted cost no larger than $C$ times weighted arc length.

Consequently the convex hull of the attainable cost vectors meets the box of simultaneous upper bounds. Otherwise strict separation from the downward closed box gives nonnegative weights contradicting the previous paragraph. Thus one distribution on assignments meets the bounds in expectation. This passage is why we need no strategy consistent across different requests.

Take the compact Hausdorff product of all frame fibers. Each finite distribution just found can be completed on unused points and viewed as a law on the product. The inequalities are closed conditions on regular Borel probability laws in the weak star topology, since an arc cost depends continuously on two coordinates. Compactness by Riesz representation and Banach–Alaoglu, together with the finite intersection property, gives one law for all fixed arcs.

To obtain joint measurability, use shortest spherical arcs. Their bounds imply
$$
 \mathbb E\,d_G(A(x),A(y))\le C d(x,y)
$$
because group distance is bounded by arc cost. Sample the assignments on a sequence of finite nets of mesh $2^{-j}$, using the first nearest point at ties. For each fixed $x$ the expected distances to its original assignment are summable. The pointwise limit therefore exists and equals the original frame almost surely for that $x$. Take the measurable limit wherever it exists and a Borel local-chart choice on the exceptional set. This preserves each fixed pair law and makes integration over random arcs legitimate.

All uses of the lemma are by testing a proposed $C$ above the assumed infimum, so attainment by optimal programs is unnecessary.

## Quaternionic upper bound

Choose a pole and use shortest meridian transport from it. In north coordinates write a point as $(\cos\theta,\sin\theta\,u)$ with $u$ a unit quaternion. The section is
$$
 P(\theta,u)=
 \begin{pmatrix}
  \cos(\theta/2)&-\sin(\theta/2)\bar u\\
  \sin(\theta/2)u&\cos(\theta/2)
 \end{pmatrix}.
$$
It is smooth away from the antipode, including at the chosen pole. A uniform random pole has its antipode off the whole fixed rectifiable trace almost surely. Different initial choices of frame at the pole give the same speed by right invariance.

For a unit-speed request the two vertical entries of $P^{-1}P'$ have equal norm $\sin^2(\theta/2)|u'|$. The resulting squared speed is
$$
 1+\tan^2(\theta/2)(1-\theta'^2).
$$
At a fixed point and unit tangent under a random pole, $\tan^2(\theta/2)$ has the distribution of $X/Y$ for independent gamma variables of shape two and unit rate. Indeed $(1-\cos\theta)/2$ has density $6s(1-s)$ by spherical area. Independently $1-\theta'^2$ is beta with parameters $(3/2,1/2)$ by the uniform tangent direction on a three-sphere. Multiplying $X$ by this beta variable gives a gamma variable of shape $3/2$, by the change of variables from a pair of independent gammas to their sum and proportion. The expected speed is therefore
$$
 \frac{B(3/2,3/2)}{B(3/2,2)}=\frac{15\pi}{32}.
$$
Integrate over visible arc length. A pole exists with total cost at most this expectation.

## Quaternionic lower bound

A great circle alone forces factor $\sqrt2$. Its horizontal transport after one lap changes both hidden quaternion signs, so the vertical distance to be corrected is $2\pi$. To get a stronger test we use every possible starting point of every half-circle.

Fix the random assignment of the lemma. Choose an independent uniform oriented great circle with a uniform marked start. Subdivide into $2m$ equal steps of length $h=\pi/m$. For one of the two quaternion factors let $d_j\in[0,\pi]$ be the unscaled round distance between the assigned endpoint quaternion and the one transported horizontally over edge $j$. Put $x_j=2d_j/h$ and $f(x)=\sqrt{1+x^2}$. If the other factor gives $x'_j$, the edge cost divided by $h$ is
$$
 \sqrt{1+(x_j^2+(x'_j)^2)/2}
 \ \ge\ (f(x_j)+f(x'_j))/2.
$$
It suffices to bound each mean separately.

Let $D_j$ be the corresponding unscaled discrepancy for the half-circle starting at vertex $j$. Define $\delta_j=2D_j/\pi-1$. In coordinates parallel along the circle the labels after a full round change sign because $P(2\pi,u)=-I$. The triangle inequality and antipodal distance identity yield
$$
 \frac1m\sum_{i=0}^{m-1} x_{j+i}\ge1+\delta_j,\qquad
 \delta_{j+m}=-\delta_j.
$$
Each $|\delta_j|$ has density $1+\cos(\pi t)$ on $[0,1]$. Indeed condition on the assignment and the starting point. In the starting frame a uniform tangent has direction $u$ uniform on the three-sphere. Transport to the antipode ends at $P(\pi,u)$, whose off-diagonal entries are $-\bar u,u$. The assigned opposite frame is fixed independently of this direction. Each relative quaternion is therefore uniform, with distance density $(2/\pi)\sin^2 D$. We assume **no independence** between the factors or between different starts.

### Charging overlapping half-circles

Take $a=0.64$. Use any odd function $b$ with $|b|\le0.36$. Multiply the half-circle inequalities by $a+b(\delta_j)\ge0$ and average over $j$. Write $\langle\cdot\rangle$ for cyclic mean. Since $\delta$ and $b$ are antiperiodic, reversing the order of summation gives
$$
 \langle (a+u_j)x_j\rangle \ge a+\langle b(\delta_j)\delta_j\rangle,\qquad
 u_j=\frac1m\sum_{i=0}^{m-1} b(\delta_{j-i}).
$$
The supporting-line inequality $f(x)\ge s x+g(s)$, with $g(s)=\sqrt{1-s^2}$ and $s=a+u_j$, now yields
$$
 \langle f(x_j)\rangle\ge a+\langle b(\delta_j)\delta_j\rangle+\langle g(a+u_j)\rangle .
$$

For clarity, the averaging estimate below works for **every** antiperiodic list, even one chosen differently at each subdivision size. Put $B(t)=b(\delta_j)$ on $[jh,(j+1)h)$ with period $2\pi$, and let
$$
 U(t)=\pi^{-1}\int_{t-\pi}^t B(s)\,ds.
$$
Then $u_j=U((j+1)h)$, $U(t+\pi)=-U(t)$ and $U'=2B/\pi$ almost everywhere. Averages of $g(a+u_j)$ differ from the continuous mean of $g(a+U)$ by $o(1)$ uniformly as $m$ grows, since $U$ has a uniform Lipschitz bound and $g$ is uniformly continuous.

Write $\operatorname{av}$ for the continuous mean. For all even $p\ge4$,
$$
 \operatorname{av}|U|^p\le \frac1p\operatorname{av}|B|^p .
$$
Translate a zero of $U$ to zero. There is another at $\pi$. On $[0,\pi/2]$ integrate
$$
 |U(t)|^p\le (2/\pi)^p t^{p-1}\int_0^t |B(s)|^p ds.
$$
Interchanging integration gives the claimed factor $1/p$ on that half. Integrate from the other zero on the second half and use antiperiodicity.

For $p=2,4,6$ sharpen this estimate. Rescale each half to $[0,1]$ starting at its zero. The rescaled function $v$ has derivative equal up to sign to the rescaled $B$. Choose the increasing function $s$ from zero to one with
$$
 s'=I(1-s^p)^{1/p},\qquad I=\int_0^1(1-z^p)^{-1/p}dz=\frac{\pi}{p\sin(\pi/p)}
$$
by the beta integral. Weighted Hölder gives
$$
 |v(r)|^p\le s(r)^{p-1}\int_0^r \frac{|v'(t)|^p}{s'(t)^{p-1}}\,dt.
$$
Integrate and interchange. Since $(s'^{p-1})'=-(p-1)I^p s^{p-1}$ and $s'(1)=0$, the factor is $1/((p-1)I^p)$. Thus we can use $4/\pi^2$, $64/(3\pi^4)$ and $729/(5\pi^6)$ respectively.

Set
$$
 H(z)=g(a)-\frac{g(a+z)+g(a-z)}2,\quad
 H_2(z)=\frac{z^2}{2g(a)^3},\quad
 H_4(z)=\frac{(1+4a^2)z^4}{8g(a)^7},\quad
 H_6(z)=\frac{(1+12a^2+8a^4)z^6}{16g(a)^{11}}.
$$
The power series of $H$ has nonnegative even coefficients. This follows by expanding $1-\sqrt{1-s^2}$ and taking the even part around $a$. The first three terms are $H_2,H_4,H_6$, and continuity with monotone convergence includes $z=0.36$. By antiperiodicity and the moment estimates the loss $g(a)-\operatorname{av}g(a+U)$ is at most $\operatorname{av} R(B)$ where
$$
 R(z)=\frac4{\pi^2}H_2(z)+\frac{64}{3\pi^4}H_4(z)+\frac{729}{5\pi^6}H_6(z)
 +\frac18(H(z)-H_2(z)-H_4(z)-H_6(z)).
$$
Consequently, taking expectations and then $m\to\infty$, each factor gives the following bound on mean cost, and hence so does their average.
$$
 C\ \ge\ a+g(a)+\int_0^1 (t b(t)-R(b(t)))(1+\cos\pi t)\,dt.
$$
Choose $b$ constant on twenty successive equal intervals of the positive half, with values in thousandths
$$
 28,83,134,181,223,257,285,306,321,331,
 339,344,347,350,352,353,354,355,356,356 .
$$
Set $b(0)=0$ and extend by oddness. The bound exceeds $1.4632$. The rational check below integrates a Taylor polynomial on each bin and subtracts a uniform error bound.

## Globe upper bound

Use the polar frame from [the globe experiment](../departure/advance_control.md#a-finite-comparison-for-the-globe). At a fixed point of a unit-speed path, a random axis has colatitude $\theta$ with density $\sin\theta/2$. The unit tangent makes an independent uniform angle $\psi$ with the direction along the parallel. Differentiating the polar frame gives roll $\cot\theta\cos\psi$. Integrate the speed directly, keeping both random variables. The area density cancels the pole in the velocity. With $U,V$ independent uniform angles on $[0,\pi/2]$ the expected factor is
$$
 \frac\pi2\,\mathbb E\sqrt{1-\cos^2 U\sin^2 V}<1.3228.
$$
As before, a suitable axis exists for each announced trace, since the probability of hitting a pole is zero.

## Globe lower bound

A single returning latitude forces ratio $2/\sqrt3$. We strengthen this by requiring agreement across randomly oriented copies, using the assignment lemma. The following use of bounded variation permits very irregular assignments and keeps any jump costs nonnegative.

Take circles of colatitude $\pi/3$, each with length $L=\pi\sqrt3$. Horizontal transport once around has discrepancy exactly $\pi$, because a returning polar frame has integrated roll $2\pi\cos(\pi/3)$. On any partition of one circle the sum of the absolute endpoint roll discrepancies is therefore at least $\pi$ by the triangle inequality in the transported coordinates.

Choose a uniformly rotated circle with marked start, independently of the random assignment. For its first arc of length $h$ put $Z_h=D/h$, where $D$ is the unsigned endpoint discrepancy. The lemma gives $\mathbb E f(Z_h)\le C$. Split the circle into arcs of length $h$ and one remainder of length less than $h$. Each full segment has the same distribution. The remainder has expected discrepancy at most $Ch$. Thus
$$
 \liminf_{h\downarrow0}\mathbb E Z_h\ \ge\ \pi/L=1/\sqrt3.
$$

### Why crossings restrict the small-scale roll

Almost surely the assignment, read as a matrix-valued function of position, is locally of bounded variation in sphere coordinates. Here are details since the lemma did not give pathwise continuity. On a relatively compact coordinate box the expected integral of the norm of each first coordinate difference quotient is uniformly bounded, by the expected distance estimate in the lemma. Fatou along a sequence tending to zero gives a finite lower limit almost surely for the sum over coordinate directions. Take a realizing subsequence. Testing against smooth compactly supported functions and passing differences to the test functions bounds each distributional derivative by a constant times the sup norm of the test. Thus the derivatives are finite measures. Use a countable cover by such boxes.

By [approximate differentiability of BV functions, Theorem 69](https://d-nb.info/1324086238/34#page=130), at area-almost every $x$ the frame has an approximate linear derivative. Differentiating its orthonormality and its pointer identity in this sense shows that its velocity in direction $v$ is a skew motion sending the pointer along $v$. The remaining spin about the pointer is a linear form $\alpha_x(v)$.

The approximate derivative can be taken jointly measurable. In the chosen charts use limits of derivatives of mollifications at radii tending to zero, set to zero where the limit fails. Almost everywhere these equal the density of the absolutely continuous part of the derivative measure by differentiation of measures, hence the approximate derivative.

Draw one independent $s$ uniformly on $[1,2]$ and set $h=\epsilon s$ on this common probability space. Then
$$
 Z_h-|\alpha_x(v)|\longrightarrow 0\quad\text{in probability},
$$
where $x,v$ are the starting point and unit tangent of the random circle. To see this, condition on an approximately differentiable point and its assignment. The initial tangent is uniform on the tangent circle. In normal coordinates the other endpoint is $hv+O(h^2)$. As $v$ varies the endpoints at a fixed $h$ are uniform on a concentric geodesic circle by rotation symmetry. Its radius is $h+O(h^2)$ with derivative tending to one. The mixed endpoint law has density bounded by a constant times $\epsilon^{-2}$ on a ball of radius $3\epsilon$. It therefore avoids the vanishing-density exceptional set of the approximate derivative with probability tending to one. Horizontal transport has the same first-order pointer motion and zero spin. Taking the relative rotation cancels the common motion and leaves unsigned speed $|\alpha_x(v)|$ in the limit. This proves the claim by bounded convergence of the exceptional probabilities. Randomizing $h$ avoids assuming differentiability along any prescribed curve.

### A lower bound that survives jumps

Let
$$
 \Phi(r)=\mathbb E_\psi\sqrt{1+r^2\cos^2\psi},\qquad
 r_0=\frac{\pi}{2\sqrt3},\qquad
 \lambda=\frac\pi2\Phi'(r_0).
$$
Here $\psi$ is a uniform direction. We have $0<\lambda<1$ since $\mathbb E|\cos\psi|=2/\pi$. The function $f(z)-\lambda z$ is nonnegative for $z\ge0$. Use the mixed lengths above, pass to an almost surely convergent subsequence and apply Fatou to this nonnegative remainder only. The linear term retains the circle bound even if some roll was concentrated on small exceptional sets. Thus
$$
 \begin{aligned}
 C &\ge \lambda/\sqrt3+
 \mathbb E\left[f(|\alpha_x(v)|)-\lambda|\alpha_x(v)|\right]\\
 &\ge \lambda/\sqrt3+\min_{r\ge0}\left(\Phi(r)-2\lambda r/\pi\right)
 =\Phi(r_0)>1.1815 .
 \end{aligned}
$$
For the second line condition on the assignment and $x$. The projection of a linear form of norm $r$ onto the random direction has magnitude $r|\cos\psi|$. The minimizing radius is $r_0$ by convexity and the choice of $\lambda$.

## Checks and related work

Run **python -B -m unittest lab.test_frame_price**. The checker bounds the numerical constants with rational arithmetic, outward bounds for square roots and Taylor remainders. For the two globe expressions use the binomial series and $\mathbb E\cos^{2j}\psi=\binom{2j}{j}/4^j$. In the lower bound $\Phi(r_0)$ truncate after an even positive index to get the alternating lower estimate. In the upper bound discard the remaining negative terms. The quaternionic lower estimate integrates the specified step function, with no search for the best coefficients required.

The [classical quaternionic homogeneous spaces](https://arxiv.org/pdf/2008.08544#page=9) supply the frame model. [Ignat and Lamy, Theorem 1.5](https://arxiv.org/pdf/1706.01281#page=5) study intrinsic manifold-valued BV energy and directional variation. We use only approximate differentiability and keep an independent finite-circle lower bound for the linear term. [Area minimization on the twice punctured sphere](https://arxiv.org/abs/2102.11128) concerns a different functional of tangent fields. Here endpoint assignments arise from a minimax argument over separate tours. We have no proof that optimizing a single smooth field with a fixed number of punctures yields the exact price.

The estimates are mathematical proofs with numerical inequality checks. No Lean verification, physical realization or priority claim is supplied. In particular four-sphere steering is an idealized group experiment. The arguments do not bound force, acceleration, controller memory or fabrication error.
