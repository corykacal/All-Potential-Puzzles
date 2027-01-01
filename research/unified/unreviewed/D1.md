> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

# Exact departure for finite complexes of every dimension

**Status: PROVED** (written proof; not in Lean, not independently refereed). It settles the cone on $S^2\times S^2$ (a device exists) and then target D in all dimensions. Corollaries 4 and 5 also rest on cited theorems named there.

Model (exit_links.md): a device for a polyhedron $K$ is a second-countable manifold $X$ without boundary, with a continuous reading $r:X\to K$ that is semialgebraic in a finite atlas of Euclidean charts with semialgebraic transitions. *Departure*: every continuous path in $K$ lifts, on its own clock, from every prescribed pose over its start. *Both ends*: the final pose may be prescribed too. No section, no cost on hidden travel. (Necessity below only needs local semialgebraic charts, as in exit_links.md.)

## Statements

**Theorem 1.** For $L=S^2\times S^2$ the 11-manifold $SO(3)^2\times\mathbb R^5$ is a device for the open cone on $L$ with both ends.

**Theorem 2.** Let $K$ be a finite connected simplicial complex of dimension $d$. Equivalent:

1. $K$ has a device with departure.
2. $K$ has a device with both ends, whose source is a **closed** (compact, boundaryless) connected manifold.
3. (*) $K$ is pure; every codimension-one face lies in at most two facets; the link of every nonempty face of codimension two is connected; and for every nonempty face of codimension $c\ge3$, with link $L$ of dimension $l=c-1$, $L$ is connected and $\pi_1\big(|L|\setminus|L^{(l-3)}|\big)$ is finite. Here $L^{(j)}$ is the $j$-skeleton, empty for $j<0$.

**Corollary 3 (dimension five, manifold links).** If $L$ is a compact connected PL manifold of dimension at least two, with or without boundary, then the cone $CL$ has a device iff $\pi_1(L)$ is finite. So $S^4$, $\mathbb{CP}^2$, $S^2\times S^2$, $\mathbb{RP}^2\times\mathbb{RP}^2$, $(S^2\times S^2)/G$ with $G$ finite acting freely, (lens space)$\times[0,1]$, $S^2\times D^2$ and all connected sums of simply connected 4-manifolds pass. $S^1\times S^3$, $S^1\times D^3$, $T^4$ fail.

**Corollary 4.** In every fixed dimension $d\ge5$, whether a given finite $d$-complex has a device with departure is undecidable. In dimension four it is in NP (bridge_atlas.md).

**Corollary 5 (physical).** Under (*), for $d\ge1$, there are finitely many loose polyhedral movers in a stationary enclosure with a continuous semialgebraic reading onto $K$ having both ends on the whole strict component of setup. The number of movers depends on $K$; no uniform bound is proved.

## 1. The idea, and the cone on $S^2\times S^2$

Near a tip pose, one coordinate must converge while the direction requested may oscillate without limit. So let a *second* coordinate do the oscillating, and only **approximately**; let the convergent coordinate make the small exact correction. Approximate lifting needs only connected fibers.

**Lemma A.** Let $q:A\to M$ be a continuous surjection of compact metric spaces, $A$ locally path connected, $M$ a connected manifold, all fibers connected. Let $J$ be an interval, $\theta:J\to M$ and $\varepsilon:J\to(0,\infty)$ continuous. Then there is a continuous $u:J\to A$ with $\operatorname{dist}(q(u(t)),\theta(t))<\varepsilon(t)$. The value of $u$ may be prescribed at any one point $t_0\in J$, or at both ends of a compact $J$, as any points of the fibers over the corresponding $\theta$.

*Proof.* If $V\subset M$ is open and connected then $q^{-1}(V)$ is connected: were it $A_1\sqcup A_2$ with both open and nonempty, each fiber would lie in one of them, so $q(A_1),q(A_2)$ would be disjoint; they are open in $V$ because $q$ is closed, contradiction. Being open in $A$, $q^{-1}(V)$ is path connected. Choose a locally finite partition $(t_i)$ of $J$ containing the prescribed points, and connected open $V_i\supset\theta([t_i,t_{i+1}])$ of diameter less than $\min_{[t_i,t_{i+1}]}\varepsilon$. Choose $u(t_i)$ in the fiber over $\theta(t_i)$, as prescribed where required, and join $u(t_i)$ to $u(t_{i+1})$ inside $q^{-1}(V_i)$. ∎

**Proof of Theorem 1.** Let $D^2\to S^2$ collapse the boundary circle to one point, and $q:D^2\times D^2\to L$ be the product. Its fibers are points, circles and one torus, all connected. Since $D^2\times D^2\cong D^4$, composing with $S^4\to D^4$ (forget the last coordinate) gives a semialgebraic $q:S^4\to L$ whose restriction to each closed half is a copy of the first map. Let $G=SO(3)^2$ act on $L$ and read
$$ R:G\times\mathbb R^5\to C^\circ L,\qquad R(a,w)=\big[a\,q(w/|w|),\,|w|\big],\quad R(a,0)=\text{tip}. $$
*(i) Positive radius.* Given $\theta$ in $L$ on a compact interval and **any** path $u(t)\in S^4$, the equation $a(t)q(u(t))=\theta(t)$ has a solution with any compatible prescribed ends, since $G\to L$, $a\mapsto ax$, is a bundle with connected fiber $T^2$ (apply this to the pullback over $t$ of $\{(t,a):a\,q(u(t))=\theta(t)\}$, a trivial $T^2$ bundle over the interval).

*(ii) Near the tip.* Let the path be $(\rho(t),\theta(t))$ with zero set $Z=\rho^{-1}(0)\ne\varnothing$, and fix $a_*\in G$. For $x,y\in L$ close, let $\kappa(x,y)\in G$ be the pair of minimal rotations taking $x$ to $y$; it is continuous and $\kappa(x,x)=1$. On each component $J$ of $[0,1]\setminus Z$ apply Lemma A to one half of $S^4$ and the map $a_*q$, to get $u$ with $a_*q(u(t))$ so close to $\theta(t)$ that $a(t)=\kappa(a_*q(u(t)),\theta(t))\,a_*$ is within $\rho(t)$ of $a_*$. Then $a(t)q(u(t))=\theta(t)$ exactly. Put $a=a_*$ on $Z$. Since $|a-a_*|\le\rho$ everywhere, $a$ is continuous on $[0,1]$, including at accumulation points of components, and $w=\rho u$ is continuous as well.

*(iii) Ends.* If $Z=\varnothing$ use (i) with $u$ any path in $S^4$ between the prescribed values. If $Z=[0,1]$ take $w=0$ and a path in $G$. Otherwise choose one component $J_0$ of the complement of $Z$. Use (ii) with $a_*$ equal to one fixed reference before $J_0$ and another after it. On $J_0$ use (ii) near each end that lies in $Z$, with the reference of that side, and join the two parts by (i) on a compact middle interval. If an end of the clock lies in $Z$, the reference on that side is the prescribed $a$. If an end of the clock is not in $Z$, let its component be handled by (i) from the prescribed pose until (ii) takes over with the reference in use; the join is again (i). ∎

Why coning $S^3\times S^3$ misled: the tip fiber need not be a point. Here it is the whole group $SO(3)^2$, and the normal sphere $S^4$ reaches all directions by a null-homotopic map with connected fibers on a half. For topological (not semialgebraic) maps, the supply of monotone maps is classical: [Walsh 1975](https://www.ams.org/tran/1975-209-00/S0002-9947-1975-0375326-0/) states that a map from a PL manifold of dimension at least 3 to a polyhedron is homotopic to a monotone one onto it exactly when it is onto on $\pi_1$. It is not used below.

## 2. A cone device that is a trivial bundle away from the tip

Let $N$ be a closed connected semialgebraic manifold of dimension at least two with finite $G=\pi_1(N)$, and $M\to N$ its universal cover, with $G$ acting on $M$.

**Proposition B.** For all large $k$ there are an orthogonal $G$-space $V$ of dimension $k+1$ and a semialgebraic homeomorphism over $N$
$$\Theta: M\times_G S(V)\to N\times S^k,\qquad \Theta[m,u]=\big([P_{c(u)}m],\ \cdot\ \big)$$
(here $P_c$, $c$ are defined below and $[\,\cdot\,]$ is the class in $N$), such that the reading $E=M\times_GV\to C^\circ N$, $[m,w]\mapsto\big[[P_{c(w/|w|)}m],|w|\big]$, has both ends. The tip fiber is $M/G=N$.

**Controls.** Take finitely many open sets $U_j\subset M$ with charts $\varphi_j:U_j\cong(-2,2)^n$, such that the translates $gU_j$, $g\in G$, are disjoint and all the $gU_j$ cover $M$. Put $f(x)=1-|x|_\infty/2$ on the cube. For $v=(v_g)\in B^G$, $B=(-1,1)^n$, let $T^j_v$ act on $gU_j$, in the chart $\varphi_jg^{-1}$, by $x\mapsto x+f(x)v_g$, and be the identity elsewhere. The displacement is $1/2|v_g|$-Lipschitz and vanishes at the edge, so this is a homeomorphism, jointly continuous and semialgebraic together with its inverse. With $(hv)_g=v_{h^{-1}g}$ we have $T^j_{hv}=hT^j_vh^{-1}$. A *round* applies all $T^j$ once in order. Let $C$ be the product of the parameter boxes of $Q$ rounds and $P_c$ the composite. So $P_0=\mathrm{id}$, $C$ is convex, $G$ permutes its coordinates, and $P_{gc}=gP_cg^{-1}$. Unused rounds are set to zero.

**Lemma C.** For suitable $Q$ there are a compact semialgebraic $A$ and a semialgebraic $\alpha:A\to C$ with compact image, a compact $A_0\subset A$, and for each $m\in M$ a compact semialgebraic $A_0\subset A_m\subset A$ such that $q_m:A_m\to M$, $q_m(x)=P_{\alpha(x)}m$, is onto with connected fibers.

*Proof.* (a) One round with small parameters, only one of them nonzero, moves $x$ to any $y$ in a ball of radius $\delta$ about $x$, with $\delta$ uniform by compactness. So a bounded number of rounds with parameters in a compact box $A_0$ moves any point of $M$ to any other. Put $\alpha=\mathrm{id}$ on $A_0$. Then $q_m(A_0)=M$ for every $m$.

(b) Let $Z=\{(c,c',m)\in A_0^2\times M:P_cm=P_{c'}m\}$, compact semialgebraic. *Claim: near each $z_0=(c_0,c_0',m_0)\in Z$ there is a continuous semialgebraic $\gamma(z,s)\in C$, $s\in[0,1]$, using finitely many more rounds, with $\gamma(z,0)=c$, $\gamma(z,1)=c'$ and $P_{\gamma(z,s)}m=P_cm$ for all $s$.* Let $\beta(z,s)=(1-s)c+sc'$ and $\lambda_z(s)=P_{\beta(z,s)}m$, a loop based at $y_z=P_cm$. As $M$ is simply connected, $\lambda_{z_0}$ contracts by a homotopy $H:[0,1]^2\to M$, constant on the left, top and right edges; take it semialgebraic (approximate rel boundary). Subdivide the square so that each small square maps to a compact convex cube inside one chart $gU_j$. Push the bottom edge to the left-top-right path across one small square at a time. This gives loops $\lambda_{z_0}=\lambda_0,\lambda_1,\dots,\lambda_p=y_{z_0}$, where $\lambda_{a+1}$ differs from $\lambda_a$ only on one $s$-interval, on which both lie in such a convex cube. Interpolate linearly in that chart so that consecutive loops are as close as needed. One more round with the single nonzero parameter $(\lambda_{a+1}(s)-\lambda_a(s))/f(\lambda_a(s))$ takes $\lambda_a(s)$ to $\lambda_{a+1}(s)$; it is continuous, and zero at $s=0,1$. Call the resulting extra parameters $e(s)$. For $z$ near $z_0$ use the same $e(s)$: then $\mu_z(s)=P_{e(s)}\lambda_z(s)$ stays near $y_{z_0}$ and $\mu_z(0)=\mu_z(1)=y_z$ because $e(0)=e(1)=0$. One last round in a single chart about $y_{z_0}$, with parameter $(y_z-\mu_z(s))/f(\mu_z(s))$, takes $\mu_z(s)$ to $y_z$ and is zero at $s=0,1$. This proves the claim.

(c) Cover $Z$ by finitely many compact semialgebraic $Z_i$ with such $\gamma_i$, and let $Q$ be the largest number of rounds needed. Let $A$ be $A_0$ with each $Z_i\times[0,1]$ attached by $(z,0)\sim c$, $(z,1)\sim c'$, and $\alpha=\gamma_i$ there. (It embeds semialgebraically by $c\mapsto(c,0)$ and $(z,s)\mapsto(\beta,\,hz\otimes e_i,\,h e_i,\,sh e_i)$ with $h=s(1-s)$.) Let $A_m=A_0\cup\bigcup_i\{z\in Z_i:z=(c,c',m)\}\times[0,1]$. On each of these arcs $q_m$ is constant with value $P_cm$. So the fiber of $q_m$ over $y$ consists of the nonempty set $F=\{c\in A_0:P_cm=y\}$ together with arcs having both ends in $F$, and every pair of points of $F$ is joined by one. It is connected. ∎

Points of $A\setminus A_m$ are uncontrolled for this $m$. That is harmless, as seen below.

**The sphere.** Embed $\hat A=G\times A$ equivariantly in $S(V_0)$, $V_0=\mathbb R[G]\otimes\mathbb R^{e+1}$, by $(g,x)\mapsto g\otimes(1,x)$ normalized. Put $c(g,x)=g\,\alpha(x)$. The flat bundle $\xi_V=M\times_GV\to N$ becomes trivial on $M$, and $H^*(N;\mathbb Q)\to H^*(M;\mathbb Q)$ is injective, so $\xi_{V_0}$ has vanishing rational Pontryagin classes. Hence its class in $\widetilde{KO}(N)$ is torsion. So for some $s\ge1$ and all large $j$, $V=V_0^s\oplus\mathbb R^j$ has $\xi_V$ trivial. Take a semialgebraic trivialization (approximate a continuous one) that is fiberwise orthogonal (Gram-Schmidt). Extend $c$ from $\hat A\subset S(V)$ to an equivariant semialgebraic map $c:S(V)\to C$ with compact image: use semialgebraic Tietze extension, average over $G$, then clip coordinates to a closed box.

The map $[m,u]\mapsto[P_{c(u)}m,u]$ of $M\times_GS(V)$ to itself is well defined by equivariance and a homeomorphism, with inverse $[y,u]\mapsto[P_{c(u)}^{-1}y,u]$. Compose it with the trivialization to get $\Theta$.

**Both ends.** Away from the tip, $E$ is by $\Theta$ the trivial bundle $(N\times(0,\infty))\times S^k$. So the $S^k$ coordinate is completely free there: *any* path in $S^k$ gives a lift, with any prescribed ends. Consider a path $(\rho,\theta)$ with zero set $Z$.

*Near the tip.* Fix $m_*\in M$. On a component $J$ of the complement of $Z$ lift $\theta$ to $\tilde\theta:J\to M$. By Lemma A for $q_{m_*}$ on $A_{m_*}\subset S(V)$ there is $u(t)\in A_{m_*}$ with $P_{c(u(t))}m_*$ so close to $\tilde\theta(t)$ that $m(t)=P_{c(u(t))}^{-1}\tilde\theta(t)$ is within $\rho(t)$ of $m_*$ (uniform continuity of $(c,y)\mapsto P_c^{-1}y$ on compacts). The pose $[m(t),\rho(t)u(t)]$ has the required reading exactly and tends to $[m_*,0]$ at $Z$, uniformly over all components.

*Ends.* References are changed, and prescribed off-tip poses are met, on compact parts of components, where the $S^k$ coordinate is free and connected. If $Z$ is the whole interval, move $[m_*]$ in the connected $N$. This is the argument of Section 1(iii). ∎

## 3. Necessity in Theorem 2 ($1\Rightarrow3$)

Everything except the last clause is in exit_links.md ("Necessary link tests in every dimension"). The last clause generalizes the deleted-link argument of cone_fold.md from cones to faces. Let $\sigma$ have codimension $c\ge3$, let $x_0$ be interior to it, $T=L^{(l-3)}$, and let $B$ be a small chart ball about a pose over $x_0$, reading into the open star of $\sigma$. Let $F\subset B$ be the poses reading in $\sigma^\circ$ or in $(\sigma*\tau)^\circ$ for a nonempty face $\tau$ of $T$. All these faces have codimension at least three in $K$, so $\dim F\le\dim B-3$ by the exit fiber estimate, and $F$ is relatively closed. By general position in exit_links.md, $B\setminus F$ is simply connected. The direction map $B\setminus F\to|L|\setminus|T|$ therefore lifts to the universal cover $W$ of the component that it meets. Connectedness of the links makes $|L|\setminus|T|$ connected (remove open faces in increasing dimension; each has a connected link of positive dimension in $L$).

If its $\pi_1$ were infinite, take distinct points $w_1,w_2,\dots$ of $W$ over one direction $x$, and paths from $w_{j+1}$ to $w_j$. Read the projected loop on $[2^{-j-1},2^{-j}]$ with the position in $\sigma$ fixed and radius proportional to time. This is a continuous path from $x_0$. A lift from the chosen pose stays in $B$ for a short time and lies in $B\setminus F$ for $t>0$. Its direction in $W$ runs, up to a deck transformation, through infinitely many distinct $w_j$. But the poses of $B\setminus F$ over direction $x$ form a semialgebraic set with finitely many components, and each goes to one point of the discrete fiber. Contradiction. ∎

## 4. Sufficiency ($3\Rightarrow2$)

Work downwards in $i$ over the open sets $K_i=|K|\setminus|K^{(i)}|$, from $i=d-3$ to $i=-1$, building $X_i\to K_i$. (If $d\le2$ only the first step occurs.)

**Scalings.** For a vertex set $\sigma$ let $\Lambda_\sigma=(\mathbb R_{>0})^{\sigma}$ act on $|K|$ by multiplying the barycentric coordinates at vertices of $\sigma$ and renormalizing. It preserves every open face. On the open star of a face $\sigma$, write $x=(s,r,y)$ with $s\in\sigma^\circ$, $r\in[0,1)$ the mass off $\sigma$, and $y\in|L_\sigma|$ forgotten at $r=0$. Then $\Lambda_\sigma$ fixes $y$ and acts simply transitively on $W_\sigma=\sigma^\circ\times(0,1)\ni(s,r)$. (For a facet, $L_\sigma=\varnothing$; only faces of dimension at most $d-3$ are used.)

**Inductive hypothesis $H_i$.** $X_i$ is a connected manifold with finite semialgebraic atlas, $X_i\to K_i$ is proper, onto, and has both ends. For every face $\tau$ with $\dim\tau\le i$:

* $\Lambda_\tau$ acts continuously and semialgebraically on the part $X_i|_\tau$ of $X_i$ over $\mathrm{star}^\circ(\tau)\cap K_i$, covering its action on $K$. For $\tau<\tau'$ the actions of $\Lambda_\tau$ and $\Lambda_{\tau'}$ agree over $\mathrm{star}^\circ\tau'$.
* Fix $w_0\in W_\tau$. The slice $N_{\tau,i}$ of $X_i$ over $\{w_0\}\times(|L_\tau|\setminus|L_\tau^{(i-\dim\tau-1)}|)$ is a connected manifold without boundary, with finite $\pi_1$.

By simple transitivity, $(w,n)\mapsto t_w n$, where $t_ww_0=w$, gives $W_\tau\times N_{\tau,i}\cong X_i|_\tau$, whose reading is $(w,y(n))$ with $y(n)$ the direction in $L_\tau$ read by $n$.

**Start, $i=d-3$** (or $K$ itself if $d\le2$). Points of $K_{d-3}$ lie in open faces of codimension at most two. So by (*) $K_{d-3}$ is a $d$-manifold with boundary, its boundary lying in the subcomplex $B$ generated by ridges in one facet. Let $b$ be the distance to $B$ ($b=1$ if $B=\varnothing$) and
$$X_{d-3}=\{(x,v)\in K_{d-3}\times\mathbb R^3:|v|^2=b(x)\},\quad\text{reading }x.$$
Near the boundary, with collar coordinate $h\ge0$, rescale $v$ by $\sqrt{h/b}$ (and $0\mapsto0$) to get $\{|v|^2=h\}\cong\mathbb R^{d-1}\times\mathbb R^3$. So this is a manifold without boundary, in which the preimage of the boundary is locally flat of codimension three. Both ends: use $v=\sqrt{b}\,e(t)$ with $e$ a path in $S^2$. The action is $t(x,v)=\big(tx,\ v\sqrt{b(tx)/b(x)}\big)$, and $v=0$ stays $0$; it is continuous since $|v|^2=b(tx)$ afterwards, and $\Lambda$ preserves $B$. The slice $N_\tau$ is the same construction over the connected manifold with boundary $|L_\tau|\setminus|L_\tau^{(l-3)}|$. (Check of indices: $\dim(\tau*\lambda)\le d-3$ iff $\dim\lambda\le l-3$.) Removing codimension three does not change $\pi_1$. What is left is an $S^2$-bundle over the interior, here trivial. So $\pi_1(N_\tau)=\pi_1(|L_\tau|\setminus|L_\tau^{(l-3)}|)$, finite by (*).

**Step from $i$ to $i-1$.** For each $i$-face $\sigma$ all of $L_\sigma$ is present, so $N_\sigma=N_{\sigma,i}$ is compact (properness), closed, connected, with finite $\pi_1$. Its dimension is at least two: it maps onto $L_\sigma$, and $\dim L_\sigma\ge2$. Apply Proposition B to all $N_\sigma$ with one common $k\ge2$ (add trivial summands to $V$), getting $E_\sigma\to C^\circ N_\sigma$. Let $E_\sigma^1$ be the part with $|w|<1$. Put
$$X_{i-1}=(X_i\times S^k)\ \cup\bigcup_{\dim\sigma=i}\sigma^\circ\times E^1_\sigma,$$
gluing $(s,[m,w])$, $w\ne0$, to the point of $X_i\times S^k$ over $\mathrm{star}^\circ\sigma\setminus\sigma^\circ$ with coordinates $\big((s,|w|),\Theta[m,w/|w|]\big)\in W_\sigma\times N_\sigma\times S^k$. This glues open sets by homeomorphisms. The new points are $\sigma^\circ\times N_\sigma$, reading $\sigma^\circ$. The result is Hausdorff: points with different readings are separated in $K$, and points with equal readings lie in one piece. It is a manifold with a finite semialgebraic atlas. The reading extends continuously, is onto $K_{i-1}$, and is proper since each $N_\sigma$ and $\{|w|\le r\}$ are compact.

*Both ends.* Let $Y$ be $X_i$ with $\sigma^\circ\times C^\circ N_\sigma$ glued on, so that $X_{i-1}\to Y\to K_{i-1}$.

*$Y\to K_{i-1}$.* Let $Z$ be the times at which the path is in the $i$-faces. If $Z=\varnothing$ use $X_i$. Otherwise each component of the complement contains at most one end of the clock in its interior side, so lift it by $X_i$ from that end, or from any interior time both ways through compact exhaustions. On $Z$ the lift is the cone point $(s(t),\text{tip})$. It is continuous there because the neighborhoods of a cone point are measured by $(s,r)$, which are read.

*$X_{i-1}\to Y$.* Let $\eta$ be a path in $Y$ and $Z$ the times at cone points. The sets $Z_\sigma$ are compact and disjoint. Cover $Z$ by finitely many disjoint closed intervals $I$, each mapped by $\eta$ into one $\sigma^\circ\times C^\circ N_\sigma$, with $Z$ in their relative interiors. On each $I$ lift the $C^\circ N_\sigma$ coordinate by Proposition B, with prescribed value where an end of the clock lies in $I$; the $\sigma^\circ$ coordinate is copied. Outside these intervals $\eta$ is in $X_i$, and the remaining coordinate in $S^k$ is free, so join it by paths. This also meets prescribed off-tip poses.

*Actions.* Let $\dim\tau\le i-1$. Over $K_i$ let $\Lambda_\tau$ act on $X_i\times S^k$ trivially on $S^k$. The open star of $\tau$ meets $\sigma^\circ$, $\dim\sigma=i$, only if $\tau<\sigma$. Then $\Lambda_\tau\subset\Lambda_\sigma$ acts on $W_\sigma\times N_\sigma\times S^k$ by changing $(s,r)$ only, by $H_i$. In $\sigma^\circ\times E^1_\sigma$ this is $(s,[m,w])\mapsto\big(s',[m,(r'/r)w]\big)$, where $s'=ts/|ts|$ and $r'/r=\big(r+(1-r)|ts|\big)^{-1}$, with $|\cdot|$ the sum of coordinates. That is continuous, semialgebraic and positive at $r=0$, so the action extends. Agreement for $\tau<\tau'$ persists by density. No action of scalings at vertices outside $\sigma$ near $\sigma^\circ$ is needed or claimed.

*Slices.* For $\dim\tau\le i-1$, $N_{\tau,i-1}$ is $N_{\tau,i}\times S^k$ with, for each $\sigma=\tau*\lambda$ of dimension $i$, a piece of $\sigma^\circ\times E_\sigma$ added. On that piece, fixing $w_0=(s_0,r_0)\in W_\tau$ means that the $\tau$-part of $x$ is fixed, of mass $1-r_0$. So $|w|<r_0$, and the $\tau$-part of $s$ is determined by $|w|$, while the direction $\lambda'\in\lambda^\circ$ of its $\lambda$-part is free. The piece is thus $\lambda^\circ\times\{|w|<r_0\}$, an open manifold, in which the added set $\lambda^\circ\times N_\sigma$ is locally flat of codimension $k+1\ge3$. So $N_{\tau,i-1}$ is a connected manifold and $\pi_1(N_{\tau,i-1})=\pi_1(N_{\tau,i}\times S^k)=\pi_1(N_{\tau,i})$, finite. In the same way $X_{i-1}$ is connected. This proves $H_{i-1}$.

At $i=-1$: $X_{-1}\to K$ is proper, so $X_{-1}$ is a closed manifold, and it has both ends. Since $2\Rightarrow1$ is trivial, Theorem 2 is proved. ∎

## 5. Corollaries

**3.** In $CL$ with $L$ a compact PL manifold, links of all faces other than the cone point are PL spheres or balls of the right dimension. Removing a codimension-three subcomplex from these, or from $L$, does not change $\pi_1$. So (*) reduces to $L$ connected and $\pi_1(L)$ finite.

**4.** From a finite presentation of a group $\Gamma$ one constructs a closed connected triangulated PL manifold $L$ of dimension $d-1\ge4$ with $\pi_1(L)=\Gamma$ (classical, Markov). In the suspension of $L$ only the two suspension points have links that are not spheres, so (*) holds iff $\Gamma$ is finite. Finiteness of a finitely presented group is a Markov property, so it is undecidable (Adian-Rabin). In the positive direction (*) is recursively enumerable, because finiteness is. These classical theorems are quoted, not reproved.

**5.** The source in 2 is a closed semialgebraic $C^0$ manifold, so it is semialgebraically homeomorphic to a closed PL manifold (Shiota, as cited in bridge_atlas.md). Its dimension is at least two. Apply collar_lift.md to it and compose readings, lifting first to $X$ and then to the mechanism. With $D=\dim X$ this uses at most $3D-1+\lceil D(D+1)/6\rceil$ movers. $D$ is not bounded in terms of $d$ here.

## 6. What was checked, and limits

* `python3 /home/user/unified/D1/check_s2xs2.py` (about 5 s): Theorem 1 numerically for 2 random starts at the tip and a direction path making full tours through the collapse point of both factors in each of 5 dyadic time scales. Reading error below $10^{-12}$ and $|a(t)-a_*|/t\le0.42$ at the sampled times. It is an illustration only. Nothing in Sections 2 to 5 is machine checked.
* Consistency with known cases. For $d=3$, (*) says links are spheres, disks or projective planes, as in exit_links.md. For $d=4$, (*) is condition 4 of bridge_atlas.md, since puncturing a 3-manifold at manifold points does not change $\pi_1$. The torus suspension is excluded: simple connectivity is used in Lemma C(b), and finiteness of $\pi_1$ to have a compact universal cover.
* Places a referee should press hardest: Lemma C(b), the local continuous choice of fiber paths; and the extension of the $\Lambda_\tau$ actions in Section 4, which is what makes $X_i$ a product near $\sigma^\circ$.
* Open: least source dimension (11 for $S^2\times S^2$ is only an upper bound), a mover bound depending on $d$ alone, continuous choice of lifts.
* Dependencies: exit_links.md (exit fiber estimate, general position, purity and ridge tests) for necessity; collar_lift.md and bridge_atlas.md for Corollary 5 only. Sufficiency uses no earlier note and not the four-dimensional results.
* Prior work: a brief web search found no statement of Theorem 2. No priority is claimed.
