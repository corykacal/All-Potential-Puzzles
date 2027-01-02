# Second reading of the graph test, and one disk in place of the shrinking circles

Two questions are treated here. Is the argument in [Finite graphs miss the second wall of a shell](graph_sweeps.md) correct? It is: no step fails, and the step its text leaves most open to doubt, the drifting base direction, holds as written. How small can a parameter space be that still detects every obstruction to the section criterion in dimension four? A single disk of parameters is enough, so neither a torus nor infinitely many shrinking circles are needed once two parameters are allowed.

Status: parts 1, 2 and 3 of the theorem, the proposition on vertex links and the torus test are **reviewed** (complete proof that passed a complete second reading, subject to the quoted theorems listed under "Not checked"). The disk theorem below is **written** (complete proof, no second reading). The explicit one-turn motion is **written** and was also sampled by program. Nothing here is Lean-accepted. No earlier result found in this repository for the disk theorem. The literature was not searched for it.

Terms are those of the reviewed note: a *device* over $K$ is a continuous surjection from a second-countable manifold without boundary that is semialgebraic in Euclidean charts, and a *request* on a parameter space $J$ is a continuous family of timed readings $\gamma:J\times[0,1]\to K$ with compatible starting poses $\sigma$ on $J$.

## Verdict per step

| Step | Verdict |
| --- | --- |
| $q$ maps the open ball homeomorphically onto $S^3\setminus\{1\}$ and $\lvert q(v)-1\rvert=2\sqrt{1-\lvert v\rvert^2}$ | holds |
| $\Sigma_m$ is a sphere of dimension $4+m$, the device is continuous, semialgebraic and onto | holds |
| Circle fact, including maps of degree zero on the whole boundary | holds |
| Sphere fact | holds, quoted theorem |
| Lemma, Step 1: lift of the direction to $S^3$ with the right values on $C$ | holds |
| Lemma, Step 2: the ball coordinate and the drifting base direction | holds |
| Lemma, Step 3: the last coordinate | holds |
| From squares to finite and locally finite graphs | holds |
| Part 3, failure for shrinking circles | holds, the proof in the compact probe was read again in full |
| Proposition on links, including the three-sphere with open balls removed | holds |
| Torus test, both directions | holds |
| Table of tests | holds for what each row claims to detect, and can be sharpened by the theorem below |
| 23 and 26 loose movers | arithmetic holds from the quoted formula |
| Lower bounds five and six for the source dimension | hold |
| Opening answer "It is needed" | too strong, repaired (R1) |

**R1.** The opening said that the family with infinitely many shrinking circles is needed. The note itself shows that one torus also works, so this is true only among one-dimensional parameter spaces. The sentence now says so.

## Why each step holds

**The device.** With $v=\rho\omega$ the first coordinate of $q(v)$ is $2\rho^2-1$ and the rest has length $2\rho\sqrt{1-\rho^2}$. So $\rho=\cos(\psi/2)$, where $\psi$ is the angle from $1$, and $\rho$ falls strictly from $1$ to $0$ as $\psi$ runs from $0$ to $\pi$. This gives the homeomorphism and the distance formula. The function $\pi$ is a minimum of concave functions, so $|e|\le\pi(x)$ is a convex body with interior, and its boundary is exactly $|e|=\pi(x)$ because $\pi$ vanishes on the boundary of $T$. Every reading has the pose $P=p$, $v=0$. At $r=0$ the reading tends to the tip although $v=V/r$ has no limit, because points of small radius are close to the tip whatever their direction.

**Step 1.** The side set $C$ is one arc, two disjoint arcs or a circle, and a principal circle bundle on any of these is trivial. Left multiplication by $e^{\mathbf i\theta}$ does not change $H$, and it commutes with the right factor $q(v_0)$, so correcting $a_0$ by a map of degree $-\deg\theta$ corrects $b_0$ and $\theta$ in the same way. The correction is needed only when $U_0$ is the whole boundary circle. Otherwise $U_0$ is a disjoint union of intervals that are open in $U_0$. A continuous angle can then be chosen on each interval separately. It may be unbounded near $Z$, which Tietze's theorem permits for a closed subset of a metric space. This unboundedness is exactly what happens for infinitely many requests accumulating at a point of an arc.

**Step 2, the step that carried the doubt.** There are five things to check.

1. *The extension $a$ exists on all of $Q$, including $Z$.* It extends a map from a union of sides into a 2-connected space over a two-dimensional complex. It uses only $P_0$ on $C$ and does not see $r$.
2. *The data for $\omega$ are consistent.* They are given where $\mu=r$ and on $B\cap U_0$. Both sets are closed in $B$. Where $\mu=r>0$ we have $c\ne1$, so $v=q^{-1}(c)$. On $B\cap U_0$ the value $v_0$ satisfies $q(v_0)=c$. Where both hold, injectivity of $q$ over $S^3\setminus\{1\}$ makes them equal. On both sets $|v|^2=1-\mu^2/4$ follows from $|q(v)-1|=\mu$. On $U_0$ with $c=1$ the value $v_0$ is an arbitrary unit vector, and it is kept as given.
3. *The gluing is continuous on $U$.* The sets $\mu\ge r$ and $\mu\le r$ are closed in $U$ and the two definitions agree where they meet.
4. *The estimate.* On $\mu\ge r$ we have $q(v)=c$. On $\mu\le r$ both $q(v)$ and $c$ lie at distance $\mu$ from $1$, so they differ by at most $2\mu\le2r$.
5. *Continuity at $Z$.* Multiplication by unit quaternions preserves distance, so $|bq(v)^{-1}-a|=|c-q(v)|\le2r$. The map $H$ is uniformly continuous and $a$ is continuous on $Q$, so $P$ tends to $H(a)$ at every point of $Z$, also where infinitely many components of $U$ accumulate. Nothing is required of $v$ there, since only $V=rv$ enters the pose and $|V|\le r$.

On $U_0$ the new base is $q(v_0)pq(v_0)^{-1}=P_0$, and on $Z\cap C$ it is $H(a_0)=P_0$. The drift of the base is therefore at most $4r$ and the reading is exact at every moment.

**Step 3.** The map $x$ is continuous by the last remark, and $\pi(x)$ is a continuous function of it. Its positive set $W$ is open in $Q$, and $W\cap C$ is closed in $W$. For $m=2$ the set $W\cap C$ is not the whole boundary because $C$ is not.

**Graphs.** With free final poses the sides used over an edge are the start and the two ends of the edge, so $C$ is never the whole boundary. With both ends prescribed it is, and this is why $m$ rises from two to three. An edge whose two ends are the same vertex causes no difficulty, since the two side lifts are then the same lift and agree with the start and finish at the corners.

**Part 3.** The dimension bound for the tip fiber $F$ in a source ball $B$ uses departure only. It makes $B\setminus F$ 2-connected by coning from a general point. The shrinking circles give a lifted cylinder in $B\setminus F$ whose start is one pose and whose end lies in a small ball, so it closes to a sphere that projects to the given class. That sphere contracts. For the shell cone the class is the generator of $\pi_2(S^2)$, a contradiction. This agrees with the device: the ball $B$ sees only a small piece of the base sphere, while the device realizes the class by using the whole base sphere.

**Proposition.** The links of codimension two are connected graphs of degree at most two. The links of codimension three are then connected compact surfaces, and simple connectivity leaves the sphere and the disk. So a vertex link is a compact PL three-manifold that is simply connected. Its boundary components are spheres, since half the first homology of the boundary dies in the manifold. Capping gives a simply connected closed three-manifold.

**Torus.** The projection to one factor and the restriction to one copy of that factor give the circle requests. For $\pi_2$ the lifted torus lies in a 2-connected space, so its class vanishes in second homology, and the degree-one map carries this to $\alpha_*[S^2]=0$. Simple connectivity is already known from the circle, so Hurewicz applies.

**Counts.** In the formula $3d-1+\lceil\max(0,d(d+1)-(16d-7))/6\rceil$ of [the closed-target note](surface_min.md#higher-dimensions-and-limits) the second term is zero at $d=8$ and $d=9$, which gives 23 and 26. The disk test with an arc gives codimension at least two for the fiber of a boundary ridge, hence source dimension at least $3+2=5$. The sphere test with a circle raises this to six.

## One disk is enough

**Theorem.** Let $K$ be a finite connected simplicial complex, and let $J$ be a compact metric space that contains a closed $k$-disk, $k\ge1$. If some device over $K$ solves every request on $J$ with free final poses, then the link of every nonempty face of codimension $c\ge2$ is $\min(k,c-2)$-connected, $K$ is pure, and each ridge lies in at most two facets.

**Corollary.** Let $K$ have dimension four.

1. For every finite polyhedron $J$ of dimension at least two, for example one square, some device over $K$ solves every request on $J$ exactly when $K$ passes the section link test.
2. For every finite polyhedron $J$ of dimension one, in particular one arc, solving every request on $J$ forces the conclusions of the proposition in the reviewed note: every vertex link is a three-sphere with $k\ge0$ open balls removed. It does not force $k\le1$.

So for finite polyhedra of parameters only the dimension matters for what is detected with certainty. A finite set tests departure, one parameter detects simple connectivity of the links, and two parameters detect everything. In dimension $d\ge3$ one disk of dimension $d-2$ detects all the necessary conditions of the section theorem.

**Lemma (a local request extends).** Let $x$ be a pose over a point of an open face $\tau$ with link $L$. Let $N$ be the chart around that point, a product of an open cell in $\tau$ with an open cone on $L$, and let $B$ be a source coordinate ball around $x$ with $D(B)\subset N$. Let $J_0\subset J$ be closed, and let $(\gamma,\sigma)$ be a request on $J_0$ with $\gamma(J_0\times[0,1])\subset N$ and $\sigma(J_0)\subset B$. If $D$ solves every request on $J$, it solves this one.

*Proof.* The ball $B$ is homeomorphic to Euclidean space, so Tietze's theorem extends $\sigma$ to $\bar\sigma:J\to B$. The maps $\gamma$ on $J_0\times[0,1]$ and $D\bar\sigma$ on $J\times\{0\}$ agree on $J_0\times\{0\}$ and have values in $N$. Together they are defined on a closed subset of the metric space $J\times[0,1]$. The chart $N$ is a contractible polyhedron and hence an absolute retract for metric spaces, so they extend to a map $\bar\gamma:J\times[0,1]\to N$. Solve $(\bar\gamma,\bar\sigma)$ and restrict the solution to $J_0$. $\square$

*Proof of the theorem.* Requests that are constant in the parameter give departure. So the [exit bounds](exit_links.md#the-dimension-of-an-exit-fiber) hold, which give purity, the ridge condition and connected links. With $F$ the inverse image of $\tau$ in $B$, they also make $B\setminus F$ a $(c-2)$-connected space with a continuous direction map to $L$. Take $i\ge0$ with $i+1\le\min(k,c-2)$ and a map $\alpha:S^{i+1}\to L$. Write $S^{i+1}$ as the suspension of $S^i$, with points $[u,z]$, $u\in S^i$, $0\le z\le1$, and put $p=\alpha[u,0]$ and $p'=\alpha[u,1]$.

Lift the radial segment in direction $p$ from $x$ to a path $\lambda$ with $\lambda(0)=x$. Rescale the radius so that $\lambda([0,1])\subset B$ and all readings of radius at most one in the transverse cone lie in $N$. Tangential coordinates are fixed throughout. Let $s_n=2^{-n}$. In $\mathbb R^{i+1}\subset\mathbb R^k$ let $S_n$ be the round $i$-sphere of radius $s_n$ around the origin, and let $J_0$ be the union of the origin and all $S_n$, $n\ge1$. It is a compact subset of a closed $k$-disk. Start the origin at $x$ and every point of $S_n$ at $\lambda(s_n)$. Request $(t,p')$ at the origin, and at $u\in S_n$
$$
 \begin{cases}(s_n,\alpha[u,t/s_n]),&0\le t\le s_n,\\ (t,p'),&s_n\le t\le1.\end{cases}
$$
This is continuous. At a limit point with $t>0$ the late spheres make exactly the limiting request, and at $t=0$ all radii are at most $\max(s_n,t)$.

By the lemma there is a solution $\Gamma$ on $J_0$. By continuity at the origin and time zero there is $\tau_0>0$ such that the origin and all late spheres stay in $B$ during $[0,\tau_0]$. The pose $\Gamma(0,\tau_0)$ is off $F$. Take a small convex coordinate ball $B'$ around it in $B\setminus F$ whose directions lie in a contractible neighborhood of $p'$ in $L$. For late $n$ with $s_n<\tau_0$ the set $\Gamma(S_n\times\{\tau_0\})$ lies in $B'$. The map $\Gamma$ on $S_n\times[0,\tau_0]$ has positive radius throughout, so it avoids $F$. It is constant at time zero. Cone its final sphere inside $B'$. This gives a map of $S^{i+1}$ to $B\setminus F$, which is null-homotopic because $i+1\le c-2$. Its directions are $\alpha$, followed by the constant $p'$, followed by a cap inside a contractible neighborhood of $p'$ with constant boundary value $p'$. Such a cap is homotopic to the constant one while its boundary stays fixed. So $\alpha$ is null-homotopic. Together with connectedness this gives all homotopy groups of $L$ up to degree $\min(k,c-2)$. $\square$

*Proof of the corollary.* If $K$ passes the section link test, the [compact family theorem](section_extension.md) with parameter dimension $\dim J$ gives a device, unconditionally in dimension four. Conversely a finite polyhedron of dimension at least two contains a closed disk, and $k=2$ gives 2-connected vertex links and simply connected links of codimension three. This is the section link test. A polyhedron of dimension one contains an arc, and $k=1$ gives simply connected links of codimension three and four, after which the proof of the proposition applies. That it does not force $k\le1$ is the theorem of the reviewed note, applied to the finite graph $J$. $\square$

The construction is the one from the [compact probe](compact_probe.md), which used spheres tending to a point. The only addition is that local requests on a closed subset extend to the whole parameter space. It explains the order of the tests: shrinking copies of $S^i$ detect one homotopy group more than the dimension of the space they form, and the smallest finite polyhedron that contains them has one dimension more.

## One turn made explicit

This shows Step 2 at work in the simplest case. Let the parameter be an angle $\varphi\in[0,2\pi]$ on a circle and request the fixed direction $k$ and height zero at radius $t$, for $0\le t\le1$, starting from one pose $P=k$ over the tip. The obvious solution keeps $v=0$. The following one sends the phase once around. Let
$$
 \beta=\tfrac\pi2\Bigl(1-\max\bigl(-1,\min(1,\tfrac{2}{t}\cos\tfrac\varphi2)\bigr)\Bigr),\qquad
 v=\sin\tfrac\varphi2\,(\mathbf i\sin\beta-\mathbf k\cos\beta),\qquad P=q(v)\,\mathbf k\,q(v)^{-1}.
$$
Where $2|\cos(\varphi/2)|\ge t$ this gives $q(v)=-e^{\mathbf k\varphi}$ and $P=\mathbf k$. The phase crosses $1$ at $\varphi=\pi$, where $q$ has the whole boundary sphere as its fiber. There $v$ must go from $-\mathbf k$ to $\mathbf k$, and it does so along a half circle inside a window of width about $2t$. In the window the base drifts by at most $2t$. Both $tv$ and $P$ are Lipschitz in $(\varphi,t)$, with a bound that does not depend on $t$, so the family is continuous at the tip. The reading is exactly $\mathbf k$. This is the move by which a surplus turn is absorbed near the tip over one circle.

## Checks by program

* **python3 -B lab/test_graph_sweeps_turn.py** (about two seconds) samples the estimates of Step 2 at 20,000 random choices of $a$, $b$, $r$ and $\omega$. It also evaluates the explicit turn on grids of 50, 100, 200 and 400 steps. The reading is exact to rounding and all difference quotients of $(P,tv)$ stay below 6 as the grid is refined.
* The test supplied with the reviewed note passes.
* No program checks the extension steps or the disk theorem.

## Not checked

* The cited theorem of Ungar, the survey of Dranishnikov and the cited page for the sphere characterization of dimension were not opened. The last one is the standard fact that a map from a closed subset of a separable metric space of dimension at most $n$ to $S^n$ extends. The proof needs it only for subsets of the plane. The first two are used for comparison only.
* The compact family theorem was read for its statement and for the relative extension over the sphere fibers. That its source is a closed manifold was taken from the linked notes.
* The formula for the number of loose movers and the physical decoder behind it were taken from the linked note.
* The first row of the table of tests rests on the classification of cones with departure, which was not read again.
* The remarks under "Still open" in the reviewed note are suggestions. They were not tested.

## Lean

No Lean file accompanies this. The quaternion identities are routine algebra, and everything that carries weight is an extension of continuous maps or a homotopy group. A file with only the identities would not support the theorem.

## Open steps

1. A second reading of the disk theorem. The places to look at are the use of the chart $N$ as an absolute retract, and the choice of scale that keeps the lifted segment in $B$.
2. Sufficiency of the one-parameter conditions: a device for all finite graphs over the cone on a three-sphere with three or more open balls removed. The route suggested in the reviewed note needs a semialgebraic map from a ball onto the 2-connected torus bundle over that link whose fibers are connected and simply connected. Nothing was proved here in that direction.
3. Whether solving all requests on one arc already gives a device for all finite graphs. Both force the same link conditions, so this would follow from step 2 together with a way to join the local devices.
4. The least source dimension for the shell cone, which lies between five and eight for free final poses and between six and nine for both ends.

## Sources

* [The reviewed note](graph_sweeps.md), [the compact probe](compact_probe.md), [the exit model](exit_links.md), [the compact family theorem](section_extension.md) and [the finite parameter test](finite_lifts.md).
