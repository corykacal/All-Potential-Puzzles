# No fixed number of arcs forces the full price of a frame

A player steers a visible pointer and must restore the hidden frame whenever the pointer comes back to an earlier reading. The whole route is known in advance. A polar frame with a well chosen pole costs at most a fixed factor $V$ more than the route, and [tours made of many circular arcs](polar_average.md) come as close to $V$ as one likes. Can one cleverly chosen route, or a family of routes with a bounded number of arcs, force the full factor $V$? No. Every single route can be played with a factor strictly below $V$. For each number $n$ there is even one factor below $V$ that is enough for all tours of at most $n$ arcs. So the number of arcs must grow without bound as the forced factor approaches $V$.

Status: Theorems 1 and 2 written, without a second reading. For the two quaternionic and complex frames Theorem 1 is also proved, in another way, in [the note on the price](polar_average.md#no-single-route-attains-the-price). No size of the gap is given.

## Three devices

| Device | Visible sphere | Hidden part | Average polar factor $V$ |
|---|---|---|---:|
| [quaternionic frame](frame_price.md#what-is-being-steered) in $\mathrm{Sp}(2)$ | $S^4$ | two unit quaternions | $15\pi/32$ |
| [frame in $\mathrm{SU}(2)$](polar_average.md#the-same-argument-one-dimension-lower) | $S^2$ | a point of a circle | $\pi/2$ |
| [globe](frame_price.md#globe-upper-bound) in $\mathrm{SO}(3)$ | $S^2$ | roll angle | $1.32269\ldots$ |

The metrics are those of the linked notes. Horizontal motion costs its visible length. A request is a rectifiable path of positive length $L$. A play is a continuous frame above it that depends only on the visible position. The **least factor** of a request is the infimum of group length over $L$ among its plays. A tour of $n$ arcs is a path made of $n$ circular arcs, great or small, each of which may run around its circle several times.

**Theorem 1.** Every request on each of the three devices has least factor strictly below $V$.

**Theorem 2.** Fix a device and a number $n$. The supremum of the least factors of all tours of at most $n$ arcs is strictly below $V$.

The proof rests on one picture. A best frame sends a constant flux of hidden motion along the route. Near the singular point of a polar frame this flux is as large as it can be and its direction is the side on which the singular point lies. Let the singular point cross the route. The flux turns over, but far from the crossing the frame hardly changes. Both cannot be true.

## Hidden velocity of a polar frame

Let $\mathbb K=\mathbb H$ for the first device and $\mathbb K=\mathbb C$ for the other two. Write $\bar z$ for the conjugate. For a point $m$ let $P_m$ be the frame carried along meridians from the antipode of $m$. It is smooth away from $m$. For the globe it is the frame aligned with the meridians and parallels of the axis through $m$, smooth away from $m$ and $-m$. For a unit tangent vector $(x,e)$ write its speed as
$$N_m(x,e)=\sqrt{1+|a_m(x,e)|^2}.$$
For $\mathrm{Sp}(2)$ the vector $a_m$ is twice the first vertical entry $p$ of the velocity. The second has the same length. For $\mathrm{SU}(2)$ it is twice the vertical entry, and for the globe it is the spin times $i$. In all cases $a_m(x,e)$ is a linear function of $e$ with values in the imaginary part $\operatorname{Im}\mathbb K$, and
$$f_m=\frac{a_m}{N_m}$$
is shorter than one. For fixed $(x,e)$ the mean of $N_m(x,e)$ over a uniform random $m$ is $V$.

Choose $p$ on the sphere and unit vectors $v\in\ell_p$, $w\in\ell_{-p}$ of $\mathbb K^2$. The coordinate $\zeta\in\mathbb K$ stands for the line of $v+w\zeta$. This is stereographic projection with $p$ at zero. A point of visible speed one has $|\dot\zeta|=(1+|\zeta|^2)/2$. If $m$ has coordinate $\omega$, then
$$v_m=\frac{v+w\omega}{\sqrt{1+|\omega|^2}},\qquad w_m=\frac{w-v\bar\omega}{\sqrt{1+|\omega|^2}},\qquad z=(\zeta-\omega)(1+\bar\omega\zeta)^{-1}$$
are two such vectors for $m$ and the coordinate centred at $m$. The first column of $P_m$ that starts as the vector $w_m$ at the antipode of $m$ is $(v_m\bar z+w_m|z|^2)/(|z|\sqrt{1+|z|^2})$. Taking the imaginary part of $s^*\dot s$ gives
$$a_m=\frac{2\operatorname{Im}(z\bar{\dot z})}{|z|^2(1+|z|^2)},\qquad\text{and for the globe}\qquad a_m=-\frac{(1-|z|^2)\operatorname{Im}(z\bar{\dot z})}{|z|^2(1+|z|^2)}. \tag{1}$$
The globe formula is $\cos\theta\,\dot\varphi$ for $z=\tan(\theta/2)e^{i\varphi}$. Two facts follow.

* For fixed $(x,e)$ with $x\ne p$, and also $x\ne-p$ for the globe, $a_m(x,e)$ tends to $a_p(x,e)$ as $m\to p$.
* With $\lambda=2$ for the first two devices and $\lambda=-1$ for the globe, $a_m=\lambda\operatorname{Im}(z\bar{\dot z})/|z|^2+O(|z|)$ near $z=0$.

## Balance

Let $\mu$ be a finite positive measure on unit tangent vectors, and $K$ a closed set that contains all their base points. For a request, $\mu$ is the image of arc length under $t\mapsto(\gamma(t),\gamma'(t))$ and $K$ is the trace. Say that $m$ is **admissible** if $m\notin K$, and for the globe also $-m\notin K$. Say that $m$ is **best** if it is admissible and no smooth change of $P_m$ near $K$ makes the integral of the speed over $\mu$ smaller.

**Lemma 1.** If $m$ is best, then $\int\langle f_m(x,e),d\xi_x(e)\rangle\,d\mu=0$ for every smooth $\xi:S\to\operatorname{Im}\mathbb K$.

*Proof.* Multiply $P_m$ on the right by the diagonal matrix with entries $e^{\varepsilon\xi},1$ for $\mathrm{Sp}(2)$ and $e^{\varepsilon\xi},e^{-\varepsilon\xi}$ for $\mathrm{SU}(2)$. Roll the globe frame by the angle $\varepsilon\xi/i$. The horizontal speed stays one. Up to conjugation by a unit, the vertical entry $p$ becomes $p+\varepsilon d\xi(e)+O(\varepsilon^2)$. For $\mathrm{Sp}(2)$ the squared speed is $1+2|p|^2+2|q|^2$ with $|p|=|q|$, and only $p$ changes. So the derivative of the speed at $\varepsilon=0$ is $2\langle p,d\xi(e)\rangle/N_m=\langle f_m,d\xi(e)\rangle$. For $\mathrm{SU}(2)$ it is twice this expression and for the globe exactly this expression. All terms are bounded on $K$. The derivative of the integral at a minimum is zero. $\square$

Call $p$ a **good point** of $\mu$ if a neighbourhood of $p$ carries only finitely many pieces of route through $p$, all in one line. Precisely, there are Lipschitz paths $\gamma_1,\dots,\gamma_k$ with $k\ge1$ on a common interval around zero, parameterized by length, and weights $c_i>0$, such that near $p$ the measure $\mu$ is $\sum c_i$ times the image of $dt$ under $(\gamma_i,\gamma_i')$. Further $\gamma_i(0)=p$, the derivative $\gamma_i'(0)$ exists with length one, $0$ is a Lebesgue point of $\gamma_i'$, and in the coordinate $\zeta$ these derivatives are $\sigma_i\tau/2$ with one unit $\tau\in\mathbb K$ and signs $\sigma_i=\pm1$.

**Lemma 2.** If $\mu$ has a good point, then it is not true that almost every $m$ is best.

*Proof.* Suppose almost every $m$ is best. Let $q=\operatorname{Re}(\bar\tau\zeta)$ be the coordinate along the line. On $\gamma_i$ we have $\zeta=\frac12\sigma_i\tau t+o(t)$. Shorten the paths so that $|\zeta|\le2|q|$ on each of them. Let $r_0>0$ be so small that $|q|>r_0$ at their ends and that all of $\mu$ with $|\zeta|\le4r_0$ comes from these paths. For a smooth $\chi$ with support in $(-r_0,r_0)$ and fixed $j\in\operatorname{Im}\mathbb K$ use $\xi=\chi(q)\,\beta(|\zeta|)\,j$ in Lemma 1, where $\beta$ is a smooth cutoff that is one up to $2r_0$ and zero from $4r_0$ on. On the paths $\beta=1$ wherever $\chi(q)\ne0$. So for best $m$
$$\sum_ic_i\int f_m(\gamma_i,\gamma_i')\,\chi'(q_i)\,q_i'\,dt=0\qquad\text{for all }\chi .$$
Hence the vector measure $\sum_ic_i\,(q_i)_*(f_m\,q_i'\,dt)$ on $(-r_0,r_0)$ has derivative zero. It equals $\Phi_m\,dq$ with a constant $\Phi_m\in\operatorname{Im}\mathbb K$, the flux.

*The flux has one limit.* Let $m\to p$ through best points. Each $f_m$ is shorter than one and converges at every time with $\gamma_i(t)\ne\pm p$, which is almost every time because $|\gamma_i'|=1$ almost everywhere. Dominated convergence against a fixed test function of $q$ with integral one shows that $\Phi_m$ converges, to a vector $\Phi$ that does not depend on how $m$ approaches $p$.

*The flux also has two limits.* Let $u\in\mathbb K$ be a unit with $\operatorname{Re}(\bar\tau u)=0$. Since best points are dense, there are best $m$ with $\omega=\delta u+o(\delta)$ as $\delta\to0$. Average the flux over $|q|<\delta$. There $|t|\le5\delta$. Put $t=2\sigma_i\delta r$. Uniformly in $r$,
$$\zeta=\delta r\tau+o(\delta),\qquad z=\delta(r\tau-u)+o(\delta),\qquad |z|^2=\delta^2(1+r^2)+o(\delta^2).$$
By the Lebesgue point property $\dot\zeta$ and $\dot z$ are $\sigma_i\tau/2+o(1)$ outside a set of $r$ of measure $o(1)$. As $r\tau\bar\tau$ is real and $u\bar\tau$ is a unit in $\operatorname{Im}\mathbb K$,
$$a_m=\lambda\,\frac{-\sigma_iu\bar\tau+o(1)}{2\delta(1+r^2)}+O(\delta).$$
So $|a_m|\to\infty$ and $f_m\to-\operatorname{sign}(\lambda)\,\sigma_iu\bar\tau$, while $q_i'$ is $\sigma_i/2+o(1)$. The time spent in $|q|<\delta$ is $4\delta+o(\delta)$ for each $i$. The average flux over $|q|<\delta$ is therefore
$$\Phi_m=\frac1{2\delta}\sum_ic_i\int_{|q_i|<\delta}f_mq_i'\,dt\ \longrightarrow\ -\operatorname{sign}(\lambda)\Big(\sum_ic_i\Big)u\bar\tau .$$
This limit is $\Phi$. The same holds for $-u$ in place of $u$. So $\Phi=-\Phi$, while $|\Phi|=\sum c_i>0$. $\square$

## Proof of Theorem 1

Let $\gamma:[0,L]\to S$ be a request parameterized by length. Suppose its least factor is at least $V$. The trace $K$ has finite length, so almost every $m$ is admissible and $P_m$ is a play. Its cost is at least $VL$ and the mean of these costs over $m$ is $VL$. So almost every $P_m$ costs exactly $VL$ and is a cheapest play. Its smooth changes are plays as well. So almost every $m$ is best. By Lemma 2 it remains to find a good point.

Almost every time $t$ is a Lebesgue point of $\gamma'$ at which $\gamma'(t)$ exists and has length one. Discard from $K$ the images of the other times, which have length zero, and the two ends of the route. Each remaining $p$ has only finitely many visiting times. Otherwise visiting times would accumulate at some visiting time and the derivative there would be zero or missing.

Two visits with independent derivatives $\gamma'(t)$ and $\gamma'(t')$ happen at countably many pairs only. Indeed $\gamma(t+a)-\gamma(t'+b)=a\gamma'(t)-b\gamma'(t')+o(|a|+|b|)$ is not zero for small $(a,b)\ne0$, so $(t,t')$ is an isolated point of the set of pairs with equal position, and a subset of the plane has at most countably many isolated points. Discard these points too. The trace is connected and is not one point, so it has positive length and some $p$ is left. By compactness, outside small intervals around the visiting times the route keeps a positive distance from $p$. So $p$ is a good point with all weights one. $\square$

## Proof of Theorem 2

Suppose there are tours $R_1,R_2,\dots$ of at most $n$ arcs whose least factors tend to a limit that is at least $V$. Let $\mu_j$ be the measure of $R_j$ divided by its length.

**A limit of tours.** An arc is given by its circle, its starting point, its angular length in $(0,\infty)$ and its share of the total length. Pass to a subsequence in which the number of arcs is constant and all these data converge, with radius zero and angular length zero or infinity allowed in the limit. Pass to a further subsequence in which $\mu_j$ converges weakly to a probability measure $\mu$. This is possible since unit tangent vectors form a compact space. Let $K$ be the finite union of all limits of arcs, including those of share zero. Here the limit of an arc is a point, an arc or a circle. Then $K$ has finite length, and the routes $R_j$ lie in any given neighbourhood of $K$ for large $j$. The measure $\mu$ is a sum of two parts. The first is a positive multiple of the length measure on each limit arc with positive share, positive radius and positive or infinite angular length. The second is carried by finitely many points.

**Every admissible point is best for the limit.** Let $A$ be a smooth frame on a neighbourhood of $K$. For large $j$ it gives a play of $R_j$, and its speed is a continuous function $N_A$ of the unit tangent vector. Hence
$$\int N_A\,d\mu=\lim_j\int N_A\,d\mu_j\ \ge\ V. \tag{2}$$
For almost every $m$ this applies to $A=P_m$. The mean of $\int N_m\,d\mu$ over $m$ is $V$. So for almost every $m$ the integral is exactly $V$, and by (2) no smooth change of $P_m$ makes it smaller. So almost every $m$ is best.

**The first part of $\mu$ is not zero.** Otherwise $\mu$ sits over finitely many points $x_1,\dots,x_k$. Take an admissible $m$ and multiply $P_m$ on the right by $e^{\xi}$ with $\xi$ smooth, zero at each $x_i$, and with derivatives at $x_i$ that cancel the vertical velocity of $P_m$ there. This is done for both vertical entries in $\mathrm{Sp}(2)$. The new frame has speed one over each $x_i$. By (2) this gives $1\ge V$, which is false.

**A good point.** Different circles meet in at most two points. So almost every point $p$ of a limit arc with positive weight avoids the other limit circles, the ends of all limit arcs and the points $x_i$. Near such a point $\mu$ is a positive constant times length on one circle, perhaps run in both directions. So $p$ is good and Lemma 2 gives a contradiction. $\square$

## What this says about the search for bad routes

Let $n(\varepsilon)$ be the least number of arcs in a tour with least factor above $V-\varepsilon$. For the two quaternionic and complex frames it is finite by [the exact price](polar_average.md). For the globe it is finite if [the exact price of the globe](frame_exact.md) is accepted. By Theorem 2 it tends to infinity as $\varepsilon\to0$. A search among tours with few arcs will therefore always stop at a visible distance from $V$.

The travel of a polar frame has a simple description for the first two devices. Let $\alpha$ be the angle in $\mathbb R^5$ or $\mathbb R^3$ between $e$ and the chord from $x$ to $m$. The circle through $x$ and $m$ tangent to $e$ has radius $1/N_m(x,e)$ by [the law of the radius](polar_average.md#averaging-over-circles), and the chord has length $2\sin\alpha$ times this radius. So
$$N_m(x,e)=\frac{2\sin\alpha}{|x-m|}.$$
The travel is twice the length of the route in the field of view of an observer at $m$. An observer next to a route sees half a great circle more than one standing on it. This is the sudden half-turn.

## Checks

Run **python3 -B -m unittest lab.test_arc_number** (about three seconds, standard library). [The program](../../lab/arc_number.py) compares (1) with the moving frame and with the speed in the field of view at random points, averages the last formula over $m$, follows the flux of a closed smooth route while the singular point crosses it in random directions, confirms that the flux far from the crossing does not change, and finds the extra travel $2\pi$ of a close singular point. It also compares the globe formula with $\cos\theta\,\dot\varphi$. These are numerical checks and not part of the proof.

## Open steps

* A second reading of Lemma 2 and of the limit of tours in Theorem 2 is the next thing to do.
* No rate is known. A natural start is to measure, for one arc that carries at least the share $1/n$ of the length, how much cheaper the limit frame becomes when its sudden half-turn is spread over a stretch of that arc. The proof of Theorem 2 passes to a limit and gives no explicit gap for $n$ arcs. An explicit upper bound for $n(\varepsilon)$ is missing as well.
* The proof does not say whether routes of bounded length, with no bound on the number of arcs, can approach $V$.
* Theorem 2 covers circular arcs only. Its limit argument needs that limits of the routes are again carried by finitely many smooth pieces and points.

## Sources

The price of the quaternionic and the complex frame is in [The average over polar frames is the exact price](polar_average.md), the price of the globe in [The exact price of steering a globe](frame_exact.md), and the polar averages in [Frame travel from intersecting return tests](frame_price.md). The differentiation facts used for Theorem 1 are Rademacher's and Lebesgue's theorems in one variable. No earlier result on these two statements was found in this repository. The literature was searched only for the price itself.
