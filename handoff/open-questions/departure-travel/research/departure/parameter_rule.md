# Which finite families of requests test a complex for a section

A mechanism can be asked to follow not one path of readings but a whole family, one path for each point of a parameter complex $P$. How large must $P$ be before success forces the [section link test](section_links.md#the-section-theorem)? Only its dimension counts. For targets of dimension $d\ge2$ every finite complex of dimension at least $d-2$ detects every violation, so the cube $[0,1]^{d-2}$ serves all targets of dimension $d$. Nothing smaller does: for $d\ge3$ there is a target that fails the test although one mechanism follows every family over every finite complex of dimension at most $d-3$.

Status:

* Theorem 1 (dimension $d-2$ detects everything, and the exact connectivity forced by each smaller dimension): written.
* Theorem 2 (dimension $d-3$ is too small, for every $d\ge5$, by an explicit device over the cone on $S^{d-2}\times[-1,1]$): written.
* Theorem 3 (the same for cones over three or more walls, in every dimension $d\ge4$, including graphs over four-dimensional cones): draft. The argument is complete as an outline with all estimates named, but it quotes the Ricci curvature theorem of Sha and Yang without having checked it at the source, and the perturbation in its step 2 deserves a second reading.
* Proposition 4 (the Hopf map method of [graph_sweeps.md](graph_sweeps.md) cannot work for odd $d\ge5$): written.
* Both ends prescribed in Theorems 2 and 3: open, with an idea at the end.

Nothing here is Lean-accepted. No search for earlier results was made for this note beyond the sources already quoted in the linked notes.

## Terms

Use the [exit model](exit_links.md#rules-and-classification). A device over a finite connected complex $K$ of dimension $d$ is a continuous surjection $D:X\to|K|$ from a second-countable manifold without boundary, semialgebraic in Euclidean charts. A **request** on a parameter space $P$ is a continuous $\gamma:P\times[0,1]\to|K|$ with a continuous choice $\sigma:P\to X$ of starting poses, $D\sigma=\gamma(\cdot,0)$. A solution is a continuous $\Gamma:P\times[0,1]\to X$ with $D\Gamma=\gamma$ and $\Gamma(\cdot,0)=\sigma$. Final poses are free.

The **section link test** says: $K$ is pure, each ridge lies in at most two facets, and the link of each nonempty face of codimension $c\ge2$ is $(c-2)$-connected.

## Results

**Theorem 1.** Let $P$ be a finite complex of dimension $m\ge0$. Suppose some device over $K$ solves all requests on $P$. Then $K$ is pure, each ridge lies in at most two facets, and the link of every nonempty face of codimension $c\ge2$ is $\min(m,c-2)$-connected. In particular, if $m\ge d-2$ then $K$ passes the section link test.

Conversely, if $K$ passes the test and its four-dimensional links without boundary ridges are standard PL spheres, then [one device](section_extension.md#sphere-directions-give-the-matching-extension) solves all requests on all compact metric spaces of dimension at most $m$, also with both ends prescribed. The extra hypothesis is empty for $d\le4$. So for $2\le d\le4$, and in higher dimensions under that hypothesis, the following are equivalent for every finite complex $P$ of dimension at least $d-2$: some device solves all requests on $P$; $K$ passes the section link test.

**Theorem 2.** Let $n\ge3$, $d=n+2$ and $K=C(S^n\times[-1,1])$, the cone on a shell. There is a device over $K$ with source $S^n\times S^{2n^2+3n+2}$, of dimension $2(d-1)^2$, that solves every request on every finite polyhedron of dimension at most $n-1=d-3$. The link of the tip has $\pi_n=\mathbb Z$, so $K$ fails the section link test.

**Theorem 3 (draft).** Let $n\ge2$, $k\ge1$, and let $L$ be $S^{n+1}$ with $k$ disjoint open balls removed. There is a device over $CL$ that solves every request on every finite polyhedron of dimension at most $n-1$.

**The least dimension.** For $d=3$ the cone on the projective plane has a device for individual paths, hence for finite sets of parameters, and fails the test. For $d=4$ use the device for graphs in [graph_sweeps.md](graph_sweeps.md), or Theorem 3. For $d\ge5$ use Theorem 2. So for each $d\ge3$ the least dimension of a finite complex that detects all violations is exactly $d-2$. For $d=2$ one point suffices. No finite complex serves all $d$ at once.

| Parameters, target dimension $d$ | Links of codimension $c$ are forced to be |
| --- | --- |
| A finite complex of dimension $m$ | $\min(m,c-2)$-connected |
| [All compact metric spaces of dimension at most $q$](compact_probe.md#sharp-dimension-and-the-general-obstruction) | $\min(q+1,c-2)$-connected |

Infinitely many shrinking pieces therefore save exactly one dimension. This is the same gap of one as in [the source dimensions](finite_lifts.md#the-finite-parameter-test).

For $d=4$ this sharpens the table in graph_sweeps.md. A single interval already forces links of codimension three and four to be simply connected, so the circle there can be replaced by an interval. A square, a sphere, or any other finite complex of dimension two does the work of the torus. With Theorem 3 the picture for cones is complete: some device over the cone on a three-dimensional polyhedron $L$ solves all requests on all finite graphs exactly when $L$ is a three-sphere with $k\ge0$ disjoint open balls removed.

## Proof of Theorem 1

Requests that do not depend on the parameter give departure for single paths. So the [exit bounds](exit_links.md#the-dimension-of-an-exit-fiber) hold, with purity and the ridge condition. Let $\sigma$ be a face of codimension $c\ge2$ with link $L$, let $x$ be a pose over an interior point of $\sigma$, and let $B$ be a source ball around $x$ that reads into a product chart of $\sigma$ with the cone on $L$. Let $F\subset B$ be the poses reading in the open face. The complement $B\setminus F$ is $(c-2)$-connected and has a continuous direction map to $L$.

Let $0\le i\le\min(m,c-2)$ and $\alpha:S^i\to L$. We show that $\alpha$ contracts. The idea is to place spheres of dimension $i$ not in $P$ but in $P\times[0,1]$, using the clock as one more dimension.

Choose $p_0$ in the interior of an $m$-simplex of $P$. Near $(p_0,0)$ the product $P\times[0,1]$ is a half-space $\mathbb R^m\times[0,\infty)$ with $p_0=0$. Put $\varepsilon_j=2^{-j}$ for large $j$. In a coordinate subspace $\mathbb R^{i}\times\mathbb R$ containing the time axis let $\Sigma_j$ be the round $i$-sphere with center $(0,\varepsilon_j)$ and radius $\varepsilon_j/4$. Let $N_j$ be its neighborhood of radius $\varepsilon_j/32$ in $\mathbb R^m\times\mathbb R$. The sets $N_j$ lie at positive times, are disjoint, and shrink to $(p_0,0)$. Indeed the times in $N_j$ lie between $0.71\,\varepsilon_j$ and $1.29\,\varepsilon_j$, and $1.29/2<0.71$. Each $N_j$ retracts continuously to $\Sigma_j$ by the nearest point map $\rho_j$.

Request, with the position in $\sigma$ fixed, the direction $\alpha(\rho_j(z))$ at the cone radius
$$\varepsilon_j\max\big(0,\,1-32\operatorname{dist}(z,\Sigma_j)/\varepsilon_j\big)\qquad(z\in N_j),$$
and cone radius zero at all other points of $P\times[0,1]$. This is continuous, because the radius vanishes at the edge of every $N_j$ and tends to zero at $(p_0,0)$. At time zero every reading is the chosen point of $\sigma$. Prescribe the constant starting pose $x$.

A solution is continuous at $(p_0,0)$ and has the value $x$ there. So it maps $\Sigma_j$ into $B$ for all large $j$, and into $B\setminus F$ because the radius on $\Sigma_j$ is positive. Its direction on $\Sigma_j\cong S^i$ is $\alpha$. As $i\le c-2$, the map $\Sigma_j\to B\setminus F$ contracts, and so does $\alpha$. For $i=0$ this says that two arbitrary points of $L$ are joined by a path. $\square$

**How few requests are needed.** The homotopy groups of a finite complex are countable. List all classes in all relevant degrees so that each occurs infinitely often, and use the $j$th class on $\Sigma_j$. For a complex that already permits departure, one request for each face, from one pose over that face, then decides everything stated in Theorem 1.

**Why dimension $d-3$ escapes this proof.** If $\dim P\le n-1$, an open subset of $P\times[0,1]$ has dimension at most $n$ and carries no $n$-cycle, because $P\times[0,1]$ has none. Theorem 2 shows that this is the true reason and not a weakness of the proof.

## Two extension lemmas

In this section $n\ge2$, $A$ is a finite polyhedron of dimension at most $n-1$, $U$ is an open subset of $A\times[0,1]$ and $U_0=U\cap(A\times\{0\})$. Triangulate $U$ locally finitely so that $U_0$ and the parts over the closed simplices of $A$ are subcomplexes.

**Lemma A (push the obstruction away).** Let $E\to B$ be a Hurewicz fibration over a simply connected space whose fiber is $(n-2)$-connected, and simple if $n=2$. Every lift to $E$ of a map $U\to B$ that is given on $U_0$ extends to $U$.

*Proof.* Extend over $U\cap(\tau\times[0,1])$ for the simplices $\tau$ of $A$ in order of increasing dimension. If $\dim\tau\le n-2$ this part has dimension at most $n-1$, and the connectivity of the fiber suffices. Let $\dim\tau=n-1$ and $W=U\cap(\tau\times[0,1])$. The lift is known on $W'=U\cap(\tau\times\{0\}\cup\partial\tau\times[0,1])$. If $W=\tau\times[0,1]$, then the pair $(W,W')$ is a prism with its bottom and sides, and the lift extends by the homotopy lifting property. Otherwise no component of $W$ is compact, since a compact component would be open and closed in the prism. Extend over the $(n-1)$-skeleton. Each $n$-simplex now carries an obstruction in the abelian group $\pi_{n-1}$ of the fiber. Changing the lift on an $(n-1)$-simplex in the interior of $W$ by an element of this group changes the two neighboring obstructions by opposite amounts. The dual graph of each component is connected, locally finite and infinite. So all obstructions can be pushed along a spanning tree to infinity, exactly as in the [direction lemma](finite_lifts.md#a-direction-lemma-for-finite-polyhedra). No simplex of $W'$ is changed. $\square$

This is the only place where finiteness of the parameter complex is used. It fails for an interval with infinitely many shrinking circles.

**Lemma B (lifting through a submersion).** Let $\pi:E\to B$ be a submersion of manifolds without boundary, $\mathcal P\to B$ a Hurewicz fibration, and $\Lambda:E\to\mathcal P$ a map over $B$ such that each $\Lambda_b:E_b\to\mathcal P_b$ is $n$-connected. Let $\ell:U\to\mathcal P$ be continuous and let $e_0:U_0\to E$ satisfy $\Lambda e_0=\ell$ on $U_0$. Then $e_0$ extends to $e:U\to E$ over the map $U\to B$ underlying $\ell$.

*Proof.* Let $\mathcal W$ be the space of pairs $(e,h)$ where $h$ is a path in $\mathcal P_{\pi(e)}$ that starts at $\Lambda(e)$. Send it to the end of $h$, a point of $\mathcal P$. The fibers of $\mathcal W\to\mathcal P$ are the homotopy fibers of the maps $\Lambda_b$, so they are $(n-1)$-connected. We extend the lift $(e_0,\text{constant})$ of $\ell$ from $U_0$ to $U$, one simplex at a time.

*Short extension.* Let $(Q,Q')$ be a compact polyhedral pair, $f:Q\times[-1,1]\to\mathcal P$, and let lifts to $\mathcal W$ be given on $Q\times0$ and $Q'\times[-1,1]$ that agree. Then for some $\epsilon>0$ they extend to a lift on $Q\times[-\epsilon,\epsilon]$. For the coordinate $e$, first extend it to a neighborhood as a map into the manifold $E$ without regard to $\pi$, then correct it by a continuous map $T(e,b)\in E_b$ defined for $b$ near $\pi(e)$ with $T(e,\pi(e))=e$. Such $T$ exists because $\pi$ is a submersion. The correction does nothing where $e$ was already right. The coordinate $h$ extends by the lifting property of $\mathcal P\to B$ for the pair formed by $Q\times[-\epsilon,\epsilon]\times[0,1]$ and the part where $h$ is known, which is a deformation retract of it. The one-sided version is the same.

*Claim.* Let $i,j\ge0$ with $i+j\le n$, and let $f:D^i\times[0,1]^j\to\mathcal P$ not depend on $D^i$. A lift to $\mathcal W$ on the boundary of $D^i\times[0,1]^j$ extends to the whole.

For $j=0$ this is the $(n-1)$-connectivity of one fiber. Let $j\ge1$ and let $t$ be the last coordinate. Put $Q=D^i\times[0,1]^{j-1}$. For each $t$ the lift extends from $\partial Q\times t$ to $Q\times t$ by the claim for $j-1$. For $t=0,1$ use the given one. By short extension each of these extends to a slab about $t$. Finitely many slabs cover, so there are times $0<t_1<\dots<t_N<1$ and lifts $G_l$ on consecutive overlapping slabs, all equal to the given lift on $\partial Q$. At $t_l$ the two lifts $G_l,G_{l+1}$ agree on $\partial Q$. Joining them is the claim for $(i+1,j-1)$, with the additional coordinate $\tau\in[0,1]$. This gives $H(x,\tau)$ over $t_l$, which extends by short extension to $H(x,\tau,t)$ for $t$ near $t_l$, equal to $G_l$ at $\tau=0$, to $G_{l+1}$ at $\tau=1$ and to the given lift over $\partial Q$. Near $t_l$ use $H(x,\tau(t),t)$ with $\tau(t)$ growing from $0$ to $1$. This proves the claim.

The case $i=0$, $j\le n$ extends a lift from the boundary of a simplex to the simplex. Apply it to the simplices of $U$ outside $U_0$ in order of dimension. $\square$

The argument is the usual proof that a microfibration with highly connected fibers behaves like a fibration in low dimensions, arranged so that it works relative to given lifts.

## Proof of Theorem 2

### Words of four rotations

Let $\mathfrak s$ be the space of skew $(n+1)\times(n+1)$ matrices, of dimension $n(n+1)/2$, and let $\mathcal K\subset\mathfrak s$ be the matrices of operator norm at most one. Put
$$\Psi(\xi)=1+2\xi^2+2\xi\sqrt{1+\xi^2}\in SO(n+1),\qquad\xi\in\mathcal K .$$
On an eigenvalue $i\theta$ of $\xi$ this is $(\sqrt{1-\theta^2}+i\theta)^2$. So $\Psi$ is continuous and semialgebraic on $\mathcal K$, and it maps the interior of $\mathcal K$ homeomorphically onto the set $\mathcal O$ of rotations without eigenvalue $-1$. Let $C=\mathcal K^4$ with the norm $\|c\|$ equal to the largest of the four operator norms, and for $c=(\xi_1,\dots,\xi_4)$ let $P_c=\Psi(\xi_4)\Psi(\xi_3)\Psi(\xi_2)\Psi(\xi_1)$.

**One letter.** For $z,y\in S^n$ the set of $R\in\mathcal O$ with $Rz=y$ is empty if $y=-z$. Otherwise it is an affine space in Cayley coordinates. Indeed write $R=(1+A)(1-A)^{-1}$ with $A\in\mathfrak s$ and $w=(1-A)^{-1}z$. Then $Rz=y$ means $w=(y+z)/2$ and $Aw=(y-z)/2$. The two right sides are orthogonal, so for $w\ne0$ the solutions $A$ form an affine space of constant dimension that varies continuously with $(z,y)$.

**Chains.** For $Q\ge1$ let $Z_Q(m,y)$ be the space of chains $m=x_0,x_1,\dots,x_Q=y$ in $S^n$ with $x_j\ne-x_{j-1}$ for all $j$. By the previous paragraph the space of words in the interior of $C$ with $P_cm=y$ is an iterated bundle of affine spaces over $Z_4(m,y)$, hence homotopy equivalent to it. Joining consecutive points by the unique shortest arcs gives a map $Z_Q(m,y)\to\Omega(m,y)$ to the space of paths from $m$ to $y$.

**Lemma C.** For $n\ge3$ and all $m,y\in S^n$, equal and opposite points included, the map $Z_4(m,y)\to\Omega(m,y)$ is $n$-connected.

*Proof.* Let $Y_Q(m)$ be the space of chains of length $Q$ with free last point. It is an iterated bundle with fiber a sphere minus a point, so it is contractible. We have $Z_{Q+1}(m,y)=Y_Q(m)\setminus Z_Q(m,-y)$, where $Z_Q(m,-y)$ is the closed submanifold $x_Q=-y$ of codimension $n$ with trivial normal bundle. Hence for $Q\ge1$
$$\tilde H_k(Z_{Q+1}(m,y))\cong H_{k+1-n}(Z_Q(m,-y)),$$
and $Z_{Q+1}(m,y)$ is connected and simply connected as $n\ge3$. So $Z_4(m,y)$ has reduced homology zero below degree $n-1$ and $\mathbb Z$ in degree $n-1$. The space $\Omega(m,y)$ is simply connected, has the same homology in degrees below $n$, and $H_n(\Omega(m,y))=0$ since $n$ is not a multiple of $n-1$. It remains to see that $H_{n-1}$ maps onto. Choose $z\in S^n$ different from $-m$ and $y$. For $u$ in the sphere $S^{n-1}$ orthogonal to $z$ take the chain $m,z,u,-z,y$. Consecutive points are never opposite. The paths run from $m$ to $z$, along the meridian through $u$ to $-z$, and to $y$. This family generates $\pi_{n-1}(\Omega(m,y))\cong\pi_n(S^n)$. A surjection $\mathbb Z\to\mathbb Z$ is an isomorphism. By Hurewicz and Whitehead the map is $n$-connected. $\square$

**Exact lifting of words.** Let $A$, $U$, $U_0$ be as in the previous section. Let $m_0:A\to S^n$ and $\theta:U\to S^n$ be continuous, and let $c_0:U_0\to\operatorname{int}C$ satisfy $P_{c_0(a)}m_0(a)=\theta(a,0)$. Then $c_0$ extends to $c:U\to\operatorname{int}C$ with $P_{c(a,t)}m_0(a)=\theta(a,t)$.

*Proof.* Let $B=S^n\times S^n$, $E=S^n\times\operatorname{int}C$ with $\pi(m,c)=(m,P_cm)$, and let $\mathcal P$ be the space of all paths in $S^n$ with its two ends. $\pi$ is a submersion because the last letter alone moves the end in all directions. The fiber of $\mathcal P$ is $(n-2)$-connected. By Lemma A the path families given by the words $c_0$ over $U_0$ extend to $\ell:U\to\mathcal P$ over $(m_0,\theta)$. By Lemmas B and C the words extend. $\square$

### The device

Let
$$T=\{(r,V,\eta)\in\mathbb R\times\mathfrak s^4\times\mathbb R:\|V\|\le r,\ |\eta|\le r,\ r\le1\},\qquad \pi_T=\min(1-r,\ r-\|V\|,\ r-|\eta|).$$
$T$ is a convex body and $\pi_T$ is concave on it and positive exactly inside. So
$$\Sigma=\{(x,e):x\in T,\ e\in\mathbb R^{n+1},\ |e|=\pi_T(x)\}$$
is the boundary of a convex body, a sphere of dimension $2n(n+1)+n+2$. The device is
$$D:S^n\times\Sigma\to C(S^n\times[-1,1]),\qquad D\big(m,(r,rc,rh,e)\big)=[r;\ P_cm,\ h],$$
and the tip for $r=0$. It is continuous, semialgebraic and onto.

### Solving a request

Let $\gamma=[r;p,h]$ on $A\times[0,1]$ with $\dim A\le n-1$, and $U=\{r>0\}$. The starting poses give $m_0:A\to S^n$, words $c_0:U_0\to C$ with $P_{c_0}m_0=p$, and $e_0$. These words may oscillate without limit as $r\to0$, and they may lie on the boundary of $C$.

1. *Shrink.* By uniform continuity choose a continuous $\epsilon:U\to(0,1/2]$, a function of $r$, such that $|P_cm-P_{c'}m|\le r/4$ for all $m$ whenever $\|c-c'\|\le\epsilon$. On $U_0$ let $c_0'=(1-\epsilon)c_0$, which is in the interior, and $\theta_0=P_{c_0'}m_0$. So $|\theta_0-p|\le r/4$.
2. *Extend the error.* Extend $\theta_0-p$ by Tietze to $\delta:U\to\mathbb R^{n+1}$ with $|\delta|\le r/4$, and let $\theta=(p+\delta)/|p+\delta|$. Then $\theta=\theta_0$ on $U_0$ and $|\theta-p|\le r/2$.
3. *Lift.* Let $c':U\to\operatorname{int}C$ extend $c_0'$ with $P_{c'}m_0=\theta$.
4. *Undo the shrinking.* Put $c=c'/\max(1-\epsilon,\|c'\|)$. Then $\|c\|\le1$, $\|c-c'\|\le\epsilon$, and $c=c_0$ on $U_0$ because $\|c_0'\|\le1-\epsilon$. So $|P_cm_0-p|\le3r/4$.
5. *Correct exactly with the base point.* Put $m=P_c^{-1}p$ on $U$ and $m=m_0$ elsewhere. Then $P_cm=p$, and $|m-m_0|=|p-P_cm_0|\le r$. So $m$ is continuous on $A\times[0,1]$. On $U_0$ it equals $m_0$.
6. *Last coordinate.* With $x=(r,rc,rh)$, extended by zero, the unit vector $e_0/\pi_T(x)$ is given on a relatively closed part of the open set $\{\pi_T(x)>0\}$, which has dimension at most $n$. Extend it to a map into $S^n$ and multiply by $\pi_T(x)$.

The result is a continuous family with the required readings and starting poses. $\square$

The source is a closed manifold, so the [loose physical lift for closed targets](section_extension.md#one-continuous-choice-for-a-closed-pl-target) composes with it. For $d=5$ the source has dimension 32, which gives at most 271 loose movers. This is an existence statement with unpriced hidden travel, and no minimum is claimed.

## Theorem 3: three or more walls (draft)

Here $L$ is $S^{n+1}$ with $k$ open balls removed, $n\ge2$.

**Step 1, remove the walls.** Choose a semialgebraic $b\ge0$ on $L$ vanishing exactly on $\partial L$ and like the distance near it, and $s\ge n$. Put $M=\{(x,z)\in L\times\mathbb R^{s+1}:|z|=b(x)\}$, a closed manifold that reads $L$ by $x$. A request on $CL$ with starts in $CM$ lifts to $CM$: on the part of $U$ where $b>0$ the unit vector $z/b$ extends from a relatively closed set, because the dimension is at most $n\le s$. So it is enough to find a device over $CM$. Here $L$ is a boundary connected sum of $k-1$ copies of $S^n\times[0,1]$, and $M=\partial(L\times D^{s+1})$ is the connected sum of $k-1$ copies of $S^n\times S^{s+1}$, a sphere if $k=1$. It is $(n-1)$-connected. By [Sha and Yang, Positive Ricci curvature on the connected sums of $S^n\times S^m$](https://doi.org/10.4310/jdg/1214446033) it has a metric of positive Ricci curvature. (Statement quoted from memory. It must be checked at the source, including the range $n,s+1\ge2$.) Identify $M$ with a Nash manifold carrying such a metric, as in [four_sphere_bypass.md](four_sphere_bypass.md#step-3-small-corrections).

**Step 2, words of small moves.** Embed the tangent bundle of $M$ isometrically into a trivial bundle $M\times\mathbb R^N$, and let $\iota_x^*:\mathbb R^N\to T_xM$ be the orthogonal projection. For small $\rho>0$ let $\Psi^0_\xi(x)=\exp_x(\rho\,\iota_x^*\xi)$ for $|\xi|<2$. For each $\xi$ it is a diffeomorphism of $M$. Replace it by a Nash family $\Psi_\xi$ close to it with enough derivatives, with $\Psi_0$ the identity. Let $C$ be the closed unit ball of $(\mathbb R^N)^Q$ and $P_c=\Psi_{\xi_Q}\cdots\Psi_{\xi_1}$. The single ball in all letters together is important. It turns word spaces into sublevel sets of an energy.

*Claim.* For large $Q$ and a close enough approximation, for all $(m,y)\in M\times M$ the map from $\{c\in\operatorname{int}C:P_cm=y\}$ to the path space $\Omega(m,y)$ is $n$-connected.

*Argument.* For $x,y$ close let $s(x,y)$ be the least $|\xi|$ with $\Psi_\xi(x)=y$. For $\Psi^0$ it is $d(x,y)/\rho$, and the set of solutions $\xi$ is a flat disk. For $\Psi$ it is nearly flat, $|\xi|^2$ is strictly convex on it in suitable coordinates, and the least solution depends smoothly on $(x,y)$. So the word space retracts to the space of chains from $m$ to $y$ with $E'=\sum_js(x_{j-1},x_j)^2<1$. For $\Psi^0$ this is the discrete energy $E=\sum_jd(x_{j-1},x_j)^2/\rho^2$ of broken geodesics. A geodesic of length $\lambda$ has $E=\lambda^2/(Q\rho^2)$. By positive Ricci curvature each geodesic longer than some $\lambda_0$ has index at least $n+1$. Choose $Q$ with $\lambda_0^2/(Q\rho^2)<1/4$. By Morse theory of broken geodesics (Milnor, Morse Theory, sections 16 and 17) the sublevels of $E$ at levels from $1/4$ to slightly above $1$ include into $\Omega(m,y)$ by $n$-connected maps. By compactness of $M\times M$ and of the chain spaces, near-critical chains with $E\ge1/4$ have at least $n+1$ uniformly negative directions. This survives passing to $E'$ if $E'$ is close to $E$ with two derivatives. Hence the inclusions between sublevels of $E'$ at levels from $1/4$ up to $1$ are $n$-connected as well. Take levels $e_0<e_1<e_2<1$ above $1/4$ with $\{E\le e_0\}\subset\{E'\le e_1\}\subset\{E\le e_2\}\subset\{E'<1\}$. The first and third set, and the second and fourth, are related by $n$-connected inclusions, so all the inclusions are $n$-connected. Since $\{E\le e_2\}\to\Omega(m,y)$ is $n$-connected, so is $\{E'<1\}\to\Omega(m,y)$.

**Step 3, the same lifting.** The path fibration of $M$ has base $M\times M$, simply connected, and fiber $\Omega M$, which is $(n-2)$-connected and simple. So Lemmas A and B apply, and words in $\operatorname{int}C$ lift exactly relative to given ones. The device is $M\times\Sigma$ with reading $[r;P_cm]$, where $\Sigma$ is built as in Theorem 2 from $T=\{(r,V):|V|\le r\le1\}$, $c=V/r$. Steps 1 to 6 of the solution apply, with the nearest point map of $M$ in place of normalization in step 2, errors multiplied by a small constant so that they stay in the tube, and $|m-m_0|$ at most a constant times $r$ in step 5, since the maps $P_c^{-1}$ have a common Lipschitz constant. $\square$ (draft)

What should be read again: the quoted theorem, the closeness needed for $E'$ uniformly in $(m,y)$ including ends joined by degenerate geodesics, and the smooth dependence of $s^2$.

## A route that fails: compact bundles in odd dimension

The device of graph_sweeps.md follows directions through the Hopf map, a bundle over $S^2$ with compact fiber and highly connected total space. The same method works verbatim with the Hopf maps over $S^4$ and $S^8$, that is for $d=6$ and $d=10$. Use the group $Sp(2)$ or $Spin(9)$ for the base pose, a ball with its boundary collapsed onto $S^7$ or $S^{15}$, and Lemma A to lift the direction. It cannot be extended to odd $d$.

**Proposition 4.** Let $n\ge3$ be odd. There is no fibration $\Phi\to E\to S^n$ with connected fiber of finite total rational cohomology and $H^n(E;\mathbb Q)=0$. In particular $E$ is never $n$-connected.

*Proof.* The Wang sequence has a map $\vartheta:H^i(\Phi;\mathbb Q)\to H^{i-n+1}(\Phi;\mathbb Q)$ that is a derivation, without signs as $n-1$ is even. From $H^n(E;\mathbb Q)=0$ there is $y\in H^{n-1}(\Phi;\mathbb Q)$ with $\vartheta(y)=1$. Then $\vartheta(y^k)=ky^{k-1}$, so by induction no power of $y$ vanishes. This contradicts finiteness. $\square$

For even $n$ a sphere bundle with this property needs Hopf invariant one, so $n$ is 2, 4 or 8. Words of rotations avoid the problem because their fibers over different ends have different homotopy types. They approximate the loop space only up to the dimension that the requests can see.

Another attempt used the controls of [the departure criterion](../universal/departure_criterion.md), Lemma C there. Its map from controls to directions has connected fibers only on a chosen subset of controls for each base point. That is harmless for single paths. For families it is not enough, because a family may start at poses outside that subset that converge to the tip, and no compact time interval is free to move them. In Theorem 2 every word is usable.

## What was checked by program

`python3 -B lab/test_parameter_rule.py` runs in about a second with numpy. It samples the formula for $\Psi$, the affine description of rotations with $Rz=y$, the clipping estimate of step 4, and the disjointness of the sets $N_j$. It computes the homology ranks of $Z_Q$ from the recursion. It proves none of the topological steps.

## Open steps

1. Second reading of Theorems 1 and 2, in particular Lemma B and the use of relative obstruction theory on the noncompact pieces in Lemma A.
2. Theorem 3: check the theorem of Sha and Yang at the source and write step 2 with constants.
3. Both ends prescribed, for $d\ge5$ and for three or more walls. Idea: Lemma A then fails only on prisms $\tau\times[0,1]$ that lie wholly in $U$. The leftover obstruction is a cochain on those prisms that extends by zero to $A\times[0,1]$ relative to its two ends. It should be absorbed by choosing the motion of the base point $m$ between $m_0$ and $m_1$ differently, since two such motions differ by the same kind of cochain. This is how the base phase is used in graph_sweeps.md. It was not written out.
4. Join these cones over an arbitrary complex: does every $K$ whose links of codimension $c$ are $\min(m,c-2)$-connected have a device for all finite complexes of dimension $m$? For $m=0$ the answer is no, because [the criterion for single paths](../universal/departure_criterion.md) also involves the finiteness of a fundamental group. For $d=4$, $m=1$ the cones are settled by Theorem 3.
5. The least source dimension in Theorem 2. The value $2(d-1)^2$ is only an upper bound.

## Sources

* [compact_probe.md](compact_probe.md), [graph_sweeps.md](graph_sweeps.md), [finite_lifts.md](finite_lifts.md), [section_extension.md](section_extension.md), [exit_links.md](exit_links.md) for the model, the exit bounds and the constructions named above.
* J.-P. Sha and D.-G. Yang, Positive Ricci curvature on the connected sums of $S^n\times S^m$, J. Differential Geometry 33 (1991) 127 to 137. Quoted, not read. Only Theorem 3 uses it.
* J. Milnor, Morse Theory, sections 16 and 17. Quoted as standard. Only Theorem 3 uses it.
* M. Weiss, What does the classifying space of a category classify?, Homology Homotopy Appl. 7 (2005), contains the lemma that a microfibration with contractible fibers is a fibration. Quoted from memory as background for Lemma B, which is proved here.
