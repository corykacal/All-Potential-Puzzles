# How large a device for departure must be

**Question.** A device is a space of poses with a reading, and departure means that every requested path of readings can be followed on time from every hidden pose. How many dimensions of poses does this need, first for the cone on $S^2\times S^2$, and then for an arbitrary complex?

**Answer.** For the cone on $S^2\times S^2$ the least number is exactly six, one more than the cone itself. For an arbitrary finite complex that has a device at all, a bound depends only on the dimension $d$ of the complex: $(9\cdot5^{d-2}-1)/2$ pose dimensions suffice for $d\ge2$, so the number of loose movers is also bounded by $d$ alone.

Status: Theorem 1 (exactly six) written. Theorem 2 (seven, with the final pose prescribed too) written. Theorem 3 (a bound from $d$ alone) written, and it uses the reviewed Theorem 2 of [departure_criterion.md](departure_criterion.md). The saddle identity of Lemma 2 for integers and the arithmetic of the recursion in Theorem 3 are Lean-accepted in [DepartureSize.lean](../../proofs/DepartureSize.lean). No topological step is in Lean.

## Definitions and statements

The model is that of [departure_criterion.md](departure_criterion.md). A device for a polyhedron $K$ is a nonempty manifold $X$ without boundary with a continuous reading $r:X\to K$, semialgebraic in an atlas of Euclidean charts. *Departure*: every path in $K$ lifts on its own clock from every pose over its start. *Both ends*: the final pose may be prescribed as well. $C^\circ L$ is the open cone on $L$ and $CL$ the closed one. Points of a cone are written $[y,\rho]$ with direction $y$ and radius $\rho$. All paths are only assumed continuous.

Let $L=S^2\times S^2$ and let $\eta:S^3\times S^3\to L$ be the product of two Hopf maps, where $S^3\subset\mathbb C^2$ and the Hopf map forgets a common phase.

**Theorem 1.** Every device with departure for $C^\circ L$ or $CL$ has dimension at least six near the tip. Dimension six is enough: $\mathbb R^6$ is a device for $C^\circ L$ and $S^6$ is one for $CL$. Explicitly, the set
$$M=\{(z,w)\in S^3\times S^3:\ \operatorname{Re}(z_1+w_1-z_1w_1+z_2w_2)=0\}$$
is a five-sphere, $f=\eta|_M:M\to L$ lifts every path from every start, and the device is $\mathbb R^6\to C^\circ L$, $\rho u\mapsto[f(u),\rho]$ for $u\in M\cong S^5$.

**Theorem 2.** $\mathbb R^7$ is a device for $C^\circ L$ with both ends.

**Theorem 3.** Let $K$ be a finite connected simplicial complex of dimension $d\ge2$ that has a device with departure. Then it has one with both ends whose source is a closed connected manifold of dimension at most
$$D(d)=\frac{9\cdot5^{\,d-2}-1}{2},\qquad D(2)=4,\ D(3)=22,\ D(4)=112,\ D(5)=562.$$
Consequently at most $3D(d)-1+\lceil D(d)(D(d)+1)/6\rceil$ connected loose polyhedral movers in one fixed enclosure suffice. For $d\le1$ dimension $d+2$ is enough.

**Theorem 4 (lower bound for other links).** Let $L$ be a closed connected oriented PL manifold of dimension $\ell\ge2$ with $H^j(L;\mathbb Q)\ne0$ for some $0<j<\ell$. Every device with departure for the cone on $L$ has dimension at least $\ell+2$.

## 1. The lower bound

Proof of Theorem 4, which contains the lower bound of Theorem 1. Let $n=\ell+1$ be the dimension of the cone and let the device have dimension $N$ near a pose $p$ over the tip. By the exit estimate of [exit_links.md](../departure/exit_links.md), the poses near $p$ that read a given point have dimension at most $N-n$, since any point can be made a vertex. So $N\ge n$. Suppose $N=n$. Then all fibers near $p$ are discrete. Departure also makes $r$ open, by the same note.

Let $B$ be a closed chart ball about $p$, small enough that $r(B)$ lies in the open cone and that $p$ is its only point over the tip. Let $\varepsilon$ be less than the least radius read on $\partial B$, and let $U$ be the component containing $p$ of the poses in $B$ with radius less than $\varepsilon$. Then $r:U\setminus p\to L\times(0,\varepsilon)$ is a proper open semialgebraic map with finite fibers between connected oriented $n$-manifolds.

*Its degree is not zero.* Let $S$ be the closed semialgebraic set of points where the map is not a local homeomorphism. At a generic point of a part of $S$ of dimension $n-1$, the set $S$ and its image are smooth hypersurfaces, $S$ maps to its image by a local homeomorphism, and each side of $S$ maps homeomorphically to one side of the image. Openness forces the two sides to go to different sides, so the map is a local homeomorphism there, which is a contradiction. Parts of dimension $n$ cannot occur, because the fibers are finite. So $\dim S\le n-2$, the complement of $S$ is connected, and the local degree is the same sign at all its points. The degree is, up to sign, the number of preimages of a generic point, and it is positive because $r$ is open and proper.

A proper map of nonzero degree between oriented manifolds is injective on rational cohomology: for a class $\alpha\ne0$ choose $\beta$ with compact support and $\int\alpha\beta=1$, and then $\int r^*\alpha\,r^*\beta\ne0$. But the direction map is defined on all of $\operatorname{int}B\setminus p$, which has the homotopy type of $S^{\ell}$. So a class of degree $j$ with $0<j<\ell$ is zero already on $\operatorname{int} B\setminus p$, hence on $U\setminus p$. This contradicts injectivity. $\square$

For $L=S^2\times S^2$ take $j=2$: the dimension is at least six.

## 2. The five-sphere

**Lemma 1.** $M$ is semialgebraically homeomorphic to $S^5$, and $X=\{\operatorname{Re}(z_1+w_1-z_1w_1+z_2w_2)\le0\}\subset S^3\times S^3$ to the closed six-ball with boundary $M$.

*Proof.* In real coordinates $z=(x_0,x_1,x_2,x_3)$ with $z_1=x_0+ix_1$, $z_2=x_2+ix_3$, and likewise for $w$, the function is $x_0+\langle w,v(z)\rangle$ with $v(z)=(1-x_0,\,x_1,\,x_2,\,-x_3)$. Its length is $|v|=\sqrt{2-2x_0}$. For fixed $z$ the points $w\in S^3$ with $\langle w,v\rangle\le-x_0$ form a closed round cap about $-v/|v|$, as follows. The cap is empty when $x_0>|v|$, that is when $x_0>x^*:=\sqrt3-1$. It is the single point $-v/|v|$ when $x_0=x^*$. For $x_0<x^*$ it is a ball of positive radius and not the whole sphere, because $-x_0\ge|v|$ never holds. So $X$ lies over the ball $\{z\in S^3:x_0\le x^*\}\cong B^3$, and each fiber is a three-ball that shrinks to a point exactly on the boundary sphere. The first coordinate of $v/|v|$ is $\sqrt{(1-x_0)/2}>0$, so the rotation that takes $(1,0,0,0)$ to $v/|v|$ in their common plane depends continuously on $z$ and identifies all the caps. Hence $X\cong\{(b,c)\in B^3\times\mathbb R^3:|c|^2\le1-|b|^2\}=B^6$, and $M$ corresponds to $|c|^2=1-|b|^2$. All maps are semialgebraic. $\square$

**The fibers.** Over $y=\eta(z,w)$ the fiber of $\eta$ is the torus of points $(e^{is}z,e^{it}w)$, and on it the defining function is
$$F(s,t)=\operatorname{Re}\big(Ae^{is}+Be^{it}+De^{i(s+t)}\big),\qquad A=z_1,\ B=w_1,\ D=z_2w_2-z_1w_1 .$$
$A$, $B$, $D$ are never all zero: $z_1=w_1=0$ gives $|D|=|z_2w_2|=1$. With $P=\partial_s^2+\partial_t^2-\partial_s\partial_t$, an elliptic operator with constant coefficients, $PF=-F$. Each of the three waves satisfies this equation separately. This common equation is the whole idea: a function with $PF=-F$ has no local maximum or minimum of value zero, so its zero set never begins or ends.

**Lemma 2.** At a point where $F=0$ and $F_s=F_t=0$, either the second derivatives form a nondegenerate form of mixed sign, or in suitable signs $F=\mp4a\sin\frac{s'}2\sin\frac{t'}2\sin\frac{s'+t'}2$ with $a>0$, in coordinates $s',t'$ centered there. In both cases finitely many curves of zeros leave the point, along which the gradient is not zero and which cross small circles about the point transversally.

*Proof.* Let $x,y,z$ be the real parts of the three terms at the point, so $x+y+z=F=0$. The second derivatives are $F_{ss}=-(x+z)$, $F_{tt}=-(y+z)$ and $F_{st}=-z$. The determinant is
$$(x+z)(y+z)-z^2=xy+yz+zx=-\tfrac12(x^2+y^2+z^2).$$
It is negative unless $x=y=z=0$. In that case the three terms are $ia_1,ib_1,id_1$ with real numbers, and the gradient conditions read $a_1+d_1=b_1+d_1=0$. So $a_1=b_1=-d_1=\pm a$, not zero, and $F=\mp a(\sin s'+\sin t'-\sin(s'+t'))$, which is the stated product. Its zeros near the point are the lines $s'=0$, $t'=0$, $s'+t'=0$. $\square$

The second case does occur, for example at $z_1=w_1=i/\sqrt3$, $z_2w_2=-\frac13-\frac i{\sqrt3}$.

**Lemma 3.** Let $D_0$ be a small closed disc in the $(s,t)$-plane and $F\not\equiv0$ a function of the above kind. Every component of $\{F=0\}\cap D_0$ meets $\partial D_0$.

*Proof.* Let $\psi=\cos(s-s_0)+\cos(t-t_0)+\cos(s+t-s_0-t_0)$ with $(s_0,t_0)$ the center. It is positive on $D_0$ when $D_0$ is small, and $P\psi=-\psi$. So $u=F/\psi$ satisfies an elliptic equation without a term of order zero and obeys the maximum principle. If $F=0$ on the boundary of a region inside $D_0$, then $F=0$ on that region and hence everywhere, which is excluded. Now let $Q$ be a component of the zero set that misses $\partial D_0$. By the above it encloses no region. So arbitrarily small connected neighborhoods of $Q$ remain connected after $Q$ is removed, and they contain no further zeros when small. On such a set $F$ has one sign. Then the points of $Q$ are local extrema of value zero. By Lemma 2, and trivially at regular points, there are none. $\square$

**Lemma 4 (leaving a singular pose).** Let $\pi:E\to L$ be a continuous map, $p\in E$, and $\sigma:[0,1]\to\pi^{-1}(\pi(p))$ a path from $p$ such that for each $r>0$ nearby readings have a continuous choice of poses near $\sigma(r)$, continuous in $r$ as well. Then every path that starts at $\pi(p)$ lifts from $p$ for a short time.

*Proof.* The choice is a map $\Sigma(y,r)$ defined for $|y-\pi(p)|<\delta(r)$, with $\Sigma(\pi(p),r)=\sigma(r)$ and $\delta$ positive, continuous and increasing. Shrinking $\delta$ makes $\Sigma(y,r)$ within $r$ of $\sigma(r)$. Given a path $\gamma$, choose a continuous increasing $r(\tau)$ with $r(0)=0$, positive for $\tau>0$, and $\delta(r(\tau))>\sup_{\tau'\le\tau}|\gamma(\tau')-\gamma(0)|$. This is possible because the right side tends to zero. The lift is $\Sigma(\gamma(\tau),r(\tau))$. $\square$

**Proposition 5.** $f:M\to L$ is onto and lifts every path from every start.

*Proof.* *Onto.* $F$ has mean zero on the torus and is not identically zero, so it has a zero.

*Uniform local lifting.* We show that every $p_0\in M$ has neighborhoods $V\ni p_0$ in $M$ and $W\ni f(p_0)$ such that every path in $W$ lifts, for its whole duration, from every start in $V$. Use a local semialgebraic section of $\eta$, so that near $p_0$ the set $M$ is $\{(y,s,t):F_y(s,t)=0\}$ with $F_y$ depending continuously on $y$. If the gradient of $F$ at $p_0$ is not zero this is the implicit function theorem. Otherwise let $D_0$ be a small disc about the coordinates $(s_0,t_0)$ of $p_0$. By Lemma 2 the zeros of $F$ over $f(p_0)$ in $D_0$ are four or six arcs from the center, which cross $\partial D_0$ transversally. Choose $W$ small. Then for $y\in W$ the zeros of $F_y$ on $\partial D_0$ are exactly four or six points $e_j(y)$, continuous in $y$. Let $V$ be the set of poses over $W$ with $(s,t)\in D_0$.

Let $\gamma$ be a path in $W$ and $p\in V$ a pose over its start. If $p$ lies over $\partial D_0$ it is some $e_j(\gamma(0))$, and $e_j(\gamma(\tau))$ is a lift. Otherwise Lemma 2 and Lemma 4 give a lift for a short time $[0,\tau_0)$ within $D_0$. By Hardt's theorem there is a finite partition of $W$ into connected semialgebraic pieces over each of which the family $\{F_y=0\}\cap D_0$, together with its part on $\partial D_0$, is a product. It can be chosen so that the closure of a piece adds only pieces of smaller dimension. Let $m$ be the largest dimension of a piece that $\gamma$ visits during $(0,\tau_0)$. The times spent in pieces of dimension $m$ form an open set, and each such piece is open in their union. So there is an open interval $I\subset(0,\tau_0)$ during which $\gamma$ stays in one piece. Follow the short lift until a time in $I$. By Lemma 3 the component of the zero set that contains the pose reaches $\partial D_0$. Over the piece the family is a product, so during $I$ the pose can move along that component to some $e_j(\gamma(\tau))$. Follow $e_j(\gamma(\tau))$ from then on.

*Global lifting.* $M$ is compact. So finitely many of the sets $V$ cover it, and there is one $\epsilon>0$ such that from every pose each path that stays within $\epsilon$ of its start lifts. Cut a given path into finitely many such parts. $\square$

**Proof of Theorem 1.** Read $[f(u),\rho]$ at $\rho u\in\mathbb R^6$. Let $(y(\tau),\rho(\tau))$ be a path with a prescribed start. On each component $J$ of $\{\rho>0\}$ lift $y$ by Proposition 5, from the prescribed start if $J$ contains it, and otherwise from any pose at an interior time, forward and backward along compact intervals that exhaust $J$. Put $0$ where $\rho=0$. The lift $\rho u$ is continuous because $|\rho u|=\rho$, however often the path visits the tip. For $CL$ use $S^6=\{(\omega,h)\in\mathbb R^6\times\mathbb R:|\omega|^2+h^2=1\}$ with the same reading of $\omega$, and $h=\pm\sqrt{1-\rho^2}$ with the sign of the start. $\square$

With [collar_lift.md](../departure/collar_lift.md) applied to $S^6$, the closed cone on $S^2\times S^2$ has a mechanism with departure and at most $17+7=24$ loose movers.

## 3. Prescribing the final pose as well

**Lemma 6.** Let $r:X\to K$ be a continuous semialgebraic map of semialgebraic sets with departure. It has both ends exactly when all its fibers are connected.

*Proof.* A constant path with arbitrary ends shows that connected fibers are necessary. Conversely let a path $\gamma$ and two end poses be given. As in Proposition 5, Hardt's theorem gives an open time interval $I$ during which $\gamma$ stays in one piece over which $r$ is a product with a fiber $\Phi$. Lift $\gamma$ from the first pose up to a time in $I$, and backward from the last pose down to a later time in $I$. Between these times join the two points of $\Phi$ by a path in $\Phi$, which is connected and semialgebraic, hence path connected. $\square$

**Lemma 7.** On every torus fiber, $\{F\le0\}$ is connected.

*Proof.* This is the argument of Courant. The form $k^2+l^2-kl$ has least nonzero value 1 on integer pairs, attained at $\pm(1,0),\pm(0,1),\pm(1,1)$ only. So on functions of mean zero the energy $q(u)=\int(u_s^2+u_t^2-u_su_t)$ is at least $\int u^2$, with equality only for functions with $Pu=-u$, which are trigonometric polynomials. Suppose $\{F<0\}$ had two components. Let $u_1,u_2$ be $F$ restricted to them and extended by zero. Then $q(u_i)=\int u_i^2$, and a combination $u=c_1u_1+c_2u_2\ne0$ has mean zero and $q(u)=\int u^2$. So $u$ is a trigonometric polynomial. It vanishes on the open set $\{F>0\}$, which is not empty, hence everywhere, a contradiction. So $\{F<0\}$ is connected. By Lemma 2 every zero of $F$ is a limit of points with $F<0$, so $\{F\le0\}$ is connected. $\square$

**Proof of Theorem 2.** Let $G$ be the function that defines $M$, and $Y=\{(z,w,k)\in S^3\times S^3\times\mathbb R:k^2=-G(z,w)\}$. This is the double of the six-ball $X$ of Lemma 1, so $Y\cong S^6$. Read $\eta(z,w)$. *Departure:* given a path in $L$ and a start $(x,k)$, lift the path to $S^3\times S^3$ from $x$ by the bundle $\eta$, and use this lift until $G$ first vanishes, if ever. From then on use the lift in $M$ given by Proposition 5. This is a path in $X$. Put $k=\pm\sqrt{-G}$ with the sign of the start. *Fibers:* the fiber is the double of $\{F\le0\}$ along $\{F=0\}$, which is not empty. By Lemma 7 it is connected. The cone of this map, as in the proof of Theorem 1, has source $\mathbb R^7$. It has departure and connected fibers, the tip fiber being one point. Lemma 6 gives both ends. $\square$

For $CL$ with both ends add two coordinates as in the last step of Theorem 1, with $h\in\mathbb R^2$. The source is $S^8$.

## 4. A bound from the dimension of the complex

The earlier construction glues in, over each face of codimension at least three, a bundle with fiber $\mathbb R^{k+1}$ over the slice $N$, where $k$ depended on the manifold $N$. Only this has to be improved.

**Proposition 8.** Let $N$ be a closed connected semialgebraic manifold of dimension $n\ge2$ with finite fundamental group, and $k\ge4n+1$. There is a semialgebraic homeomorphism over $S^k$
$$\Theta:N\times S^k\to N\times S^k,\qquad \Theta(x,u)=(P_{c(u)}x,\,u),$$
such that $N\times\mathbb R^{k+1}\to C^\circ N$, $(x,w)\mapsto\big[P_{c(w/|w|)}x,\ |w|\big]$, has both ends.

*Proof.* Let $M\to N$ be the universal cover, which is compact, and $G$ its group.

*Moves.* Cover $N$ by evenly covered charts $U_j\cong(-2,2)^n$ with the larger charts $(-3,3)^n$ still evenly covered, such that the closed cubes $[-1,1]^n$ already cover $N$. For $|v|_\infty\le\frac12$ the map $x\mapsto x+(1-|x|_\infty/2)v$ of $U_j$, extended by the identity, is a homeomorphism of $N$ as in Section 2 of [departure_criterion.md](departure_criterion.md). It is joined to the identity by scaling $v$, so it lifts to a homeomorphism of $M$ that commutes with $G$. The lift moves all copies of $U_j$ in $M$ at the same time. A list $c$ of parameters for several rounds through all $j$ gives $P_c$ on $N$ and $\tilde P_c$ on $M$. Lists form a cube $C$, and $P_0$ is the identity. In the earlier construction different copies of $U_j$ had separate parameters. That is not needed, and dropping it makes the bundle over $N$ a product.

*Following a homotopy.* (i) *Let $T$ be a compact semialgebraic set and $H:T\times[0,1]\to M$ a semialgebraic homotopy from $a_0$ to $a_1$. There is a continuous semialgebraic $e:T\to C$, for some number of rounds, with $\tilde P_{e(\tau)}a_0(\tau)=a_1(\tau)$, and $e(\tau)=0$ wherever $H(\tau,\cdot)$ is constant.* By cutting $[0,1]$ into short pieces we may assume that $a_0$ and $a_1$ are as close as we like, and equal where $H$ is constant. Embed $M$ in a Euclidean space with a semialgebraic neighborhood retraction. Retracting segments gives short paths $\Pi(x,x',\cdot)$ from $x$ to $x'$, constant when $x=x'$. Take a semialgebraic partition of unity $\mu_j$ on $N$ with $\mu_j$ supported in the closed cube $[-1,1]^n$ of $U_j$. Put $b_j=\Pi\big(a_0,a_1,\sum_{i\le j}\mu_i(a_0)\big)$, where $\mu_i$ is read through $M\to N$. The $j$-th move has to take $b_{j-1}$ to $b_j$. Where $\mu_j(a_0)=0$ these agree, and the parameter is zero. Elsewhere $a_0$ lies in one copy of the closed cube of $U_j$ and the short path stays in a slightly larger cube, so the parameter is the difference of $b_j$ and $b_{j-1}$ in the chart divided by $1-|b_{j-1}|_\infty/2\ge\frac14$. It is small, and it is continuous because it tends to zero where $\mu_j(a_0)$ does.

*A set with connected fibers.* (ii) *For each $m\in M$ there are a compact polyhedron $A$ of dimension $n$ and a semialgebraic $\alpha:A\to C$ such that $q(a)=\tilde P_{\alpha(a)}m$ maps $A$ onto $M$ with connected fibers.* Triangulate $M$ semialgebraically. For each top simplex $s$ the inclusion $s\to M$ is homotopic to the constant map $m$, so (i) gives $\sigma_s:s\to C$ with $\tilde P_{\sigma_s(y)}m=y$. For each pair $s\ne s'$ with $t=s\cap s'$ not empty, consider for $y\in t$ the loop
$$\lambda_y(r)=\tilde P_{(1-r)\sigma_s(y)+r\sigma_{s'}(y)}\,m,\qquad0\le r\le1,$$
based at $y$. Because $M$ is simply connected and $t$ is contractible, these loops contract to the constant loops $y$ by a homotopy over $t\times[0,1]$ that is constant at $r=0,1$. It can be taken semialgebraic with the same boundary values. Apply (i) to it and append the resulting parameters. This gives $\gamma:t\times[0,1]\to C$ with $\tilde P_{\gamma(y,r)}m=y$ for all $r$, equal to $\sigma_s(y)$ at $r=0$ and to $\sigma_{s'}(y)$ at $r=1$, up to unused parameters that are zero. Let $A$ be the disjoint union of the top simplices with all $t\times[0,1]$ attached at their ends, and let $\alpha$ be given by the $\sigma_s$ and $\gamma$. Since $\dim t\le n-1$, $\dim A=n$. The fiber over $y$ consists of one point for each $s$ containing $y$, and an arc joining each pair of them. It is connected.

*All base points together.* Write $N$ as a finite union of closed simplices $O_i$ of a semialgebraic triangulation, with lifts $\tilde O_i\subset M$ and points $m_i\in\tilde O_i$. Contracting $\tilde O_i$ in itself to $m_i$ and applying (i) gives $e_i:O_i\to C$ with $\tilde P_{e_i(x)}\tilde x=m_i$, where $\tilde x\in\tilde O_i$ lies over $x$. Let $A_i,\alpha_i,q_i$ be as in (ii) for $m_i$. On $\hat A=\bigsqcup_iO_i\times A_i$ put $c(x,a)=(e_i(x),\alpha_i(a))$, first $e_i$ and then $\alpha_i$. Then
$$\tilde P_{c(x,a)}\tilde x=q_i(a),$$
so for each $x$ the map $a\mapsto\tilde P_{c(x,a)}\tilde x$ takes the slice $\{x\}\times A_i$ onto $M$ with connected fibers. $\hat A$ is a compact polyhedron of dimension $2n$. It embeds in $\mathbb R^{4n+1}$, hence in $S^k$. Extend $c$ to a semialgebraic map $S^k\to C$ coordinate by coordinate.

*Both ends.* $\Theta$ is a homeomorphism, with inverse $(y,u)\mapsto(P_{c(u)}^{-1}y,u)$. So off the tip the source is $N\times(0,\infty)\times S^k$ with the first two factors read and the third free. Near the tip argue as in Section 2 of [departure_criterion.md](departure_criterion.md). Fix a tip pose $x\in N$ and its lift $\tilde x$. On a component $J$ of the times of positive radius $\rho$, lift the direction to $\tilde\theta:J\to M$. By Lemma A there, applied to the slice over $x$, there is a path $u(\tau)$ in $\hat A\subset S^k$ such that $\tilde P_{c(u)}\tilde x$ is so close to $\tilde\theta$ that $\tilde P_{c(u)}^{-1}\tilde\theta$ stays within $\rho$ of $\tilde x$. Project this point to $N$ and take $w=\rho u$. The reading is exact, and the pose tends to $(x,0)$ as $\rho\to0$. Changes of reference and prescribed ends are handled on compact parts of components, where the $S^k$ coordinate is free, as there. $\square$

**Proof of Theorem 3.** By the criterion, $K$ satisfies condition (*) of [departure_criterion.md](departure_criterion.md). Follow its Section 4 with Proposition 8 in place of Proposition B. That section uses from Proposition B only the homeomorphism $\Theta$ onto $N\times S^k$ over $N$ on the positive radii, both ends, a proper reading with tip fiber $N$ locally flat of codimension $k+1\ge3$, and a finite semialgebraic atlas. All hold for $N\times\mathbb R^{k+1}$. The first stage has dimension $d+2$. At the step for faces of dimension $i$, running down from $d-3$ to $0$, every slice has the same dimension $n_i=D_i-i-1$, where $D_i$ is the dimension of the current source, and the step adds $k_i=4n_i+1$. Hence
$$n_{d-3}=4,\qquad n_{i-1}=5n_i+2,$$
so $2n_i+1=9\cdot5^{\,d-3-i}$. After the step for $i=0$ the slice is the whole source, and $2D+1=9\cdot5^{\,d-2}$. For $d=2$ the first stage is already the source, of dimension four. The source is a closed connected manifold with a finite semialgebraic atlas, so Corollary 5 of [departure_criterion.md](departure_criterion.md) gives the stated number of movers. $\square$

For a cone on one closed $n$-manifold with finite fundamental group, Proposition 8 gives an open-cone device of dimension $5n+2$. This is 22 for every such four-manifold.

## What was checked by program

[test_departure_sphere_map.py](../../lab/test_departure_sphere_map.py) takes about two seconds and uses [departure_sphere_map.py](../../lab/departure_sphere_map.py). It checks the explicit chart of Lemma 1 at 3000 points, compares the determinant of Lemma 2 at 2390 critical points found by search on random fibers, and floods $\{F<0\}$ and $\{F>0\}$ on a grid for 150 triples of coefficients, one third of them near the most singular kind. It follows 40 rapidly oscillating requests from the most singular poses by the rule of Lemma 4, with reading error below $10^{-12}$. It recomputes the recursion for $d\le11$. These are illustrations and prove nothing in general. Lean checks the determinant identity with its sign for integers, and the closed form of the recursion. It does not check any statement about paths, manifolds or devices.

## What remains open

* With both ends, is the least dimension for the cone on $S^2\times S^2$ six or seven? A six-dimensional source needs connected fibers by Lemma 6, and the fibers of $f$ are not all connected: where $|D|<|B|$ and $A=0$ there are two circles.
* The bound $D(d)$ grows like $5^d$. No lower bound beyond $d+1$ is known here, so a linear bound is possible.

## Sources

[Departure criterion](departure_criterion.md) and [exit links](../departure/exit_links.md) supply the model, the exit estimate and the gluing. Hardt, *Semi-algebraic local-triviality in semi-algebraic mappings*, American Journal of Mathematics 102 (1980), 291-302, is used in the form that respects finitely many semialgebraic subsets. Lemma 7 is the classical nodal domain argument of Courant, written out above. [Saeki, Elimination of definite fold II](https://arxiv.org/abs/1709.03804) removes definite folds for maps of closed manifolds of dimension at least three to the two-sphere and the projective plane, and quotes the Gay-Kirby condition for other surfaces. It does not treat targets of dimension four. [Walsh, Monotone and open mappings on manifolds](https://www.ams.org/tran/1975-209-00/S0002-9947-1975-0375326-0/) concerns topological maps and gives no semialgebraic one. No earlier result on the least source dimension for departure, and no earlier appearance of this map from the five-sphere, was found in a short search.
