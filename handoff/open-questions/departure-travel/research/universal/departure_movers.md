# How many solid parts a device for departure needs

**Question.** A device with departure is a space of poses with a reading, such that every requested path of readings can be followed on time from every hidden pose. [The size note](departure_dimension.md) bounds the number of pose dimensions. How many actual solid parts does that take, if the parts slide in guides or lie loose in a room?

**Answer.** Divide by six. A source of $D$ pose dimensions can be replaced by the free space of $\lceil(D+2)/6\rceil$ loose bodies, or of $D+2$ parts that slide in straight guides. For the cone on $S^2\times S^2$ the exact numbers are one loose body and six sliders. For every complex of dimension $d\ge2$ that allows departure, $N(d)=\lceil(7\cdot2^{d-2}-1)/6\rceil$ loose bodies suffice. The hardware is very plain, namely cubes in boxes and one body with a few holes to walk around. All the difficulty sits in the reading, which is a mathematical function of the full pose and is not displayed by any part.

Status: Theorem 1 (the cone) written, and it rests on Theorem 1 of [departure_dimension.md](departure_dimension.md). Theorem 2 (dimensions to parts) written. Theorem 3 (the bound $N(d)$) written, and it uses the reviewed gluing in [departure_criterion.md](departure_criterion.md). Theorem 4 (no constant number suffices) written, and it rests on Theorem 4 of [departure_dimension.md](departure_dimension.md). None of these has had a second reading. Nothing here is in Lean and nothing was checked by program. A smaller bound, quadratic in $d$, is a separate draft in [departure_quadratic.md](departure_quadratic.md).

## Model

The model is that of [departure_criterion.md](departure_criterion.md). A *device* for a polyhedron $K$ is a nonempty manifold $X$ without boundary with a continuous reading $r:X\to K$, semialgebraic in a finite atlas. *Departure*: every path in $K$ lifts on its own clock from every pose over its start. *Both ends*: the final pose may be prescribed too. $C^\circ L$ and $CL$ are the open and closed cones, with points $[y,\rho]$.

*Loose movers* are connected polyhedral bodies in one connected polyhedral room. They translate and turn freely and at the same time, and contact is forbidden. The free space is the whole captive region, an open subset of a product of rigid motion groups, of dimension six per body. *Sliders* are bodies with one degree of freedom each, in ideal straight guides with end stops.

If $K$ is connected and $X$ has departure, so does each component of $X$. So sources are taken connected.

## Statements

**Theorem 1.** Let $L=S^2\times S^2$.

1. One loose cube in a slightly larger cubical box, with a suitable reading of its pose, is a device with departure for $C^\circ L$, and with another reading for $CL$. Six sliders also suffice. Fewer than six sliders never suffice, and at least one loose body is needed. So the exact numbers are one and six, and the loose cube has no spare dimension.
2. With both ends prescribed two loose cubes suffice for each of the two cones. Seven sliders suffice for $C^\circ L$ and eight for $CL$.

**Theorem 2.** Let $K$ have a device with departure whose source is connected of dimension $D$. Then it has one whose source is the whole captive region of $\lceil(D+2)/6\rceil$ loose movers, and one whose source is the free space of $D+2$ sliders. In both cases only one pair of moving or fixed parts carries a shape that depends on $K$. If the first device has both ends, so do the others.

**Theorem 3.** Let $K$ be a finite connected simplicial complex of dimension $d\ge2$ that has a device with departure. Then it has one with both ends whose source is a closed connected manifold of dimension at most
$$D(d)=7\cdot2^{\,d-2}-3,\qquad D(2)=4,\ D(3)=11,\ D(4)=25,\ D(5)=53,$$
and therefore one with both ends whose source is the whole captive region of at most
$$N(d)=\Big\lceil\frac{7\cdot2^{\,d-2}-1}{6}\Big\rceil,\qquad N(2)=1,\ N(3)=3,\ N(4)=5,\ N(5)=10,\ N(6)=19$$
loose movers. Moreover there are $\delta>0$ and a nonempty set of poses from which every path lifts, with both ends in that set, while all bodies stay at distance at least $\delta$ from each other and from the room.

For $d=3,4$ the six pose dimensions of [bridge_atlas.md](../departure/bridge_atlas.md) together with Theorem 2 give two loose movers in place of the fourteen stated there.

**Theorem 4.** For every $d\ge5$ the cone on $S^2\times S^{d-3}$ has a device with departure, and every such device made of loose bodies has at least $\lceil(d+1)/6\rceil$ of them. So no number of movers serves all dimensions, and from $d=6$ on one loose body is not always enough.

The earlier count for a source of dimension $D$ was $3D-1+\lceil D(D+1)/6\rceil$. For the cone on $S^2\times S^2$ it gave 24. The earlier values of $D(d)$ were $(9\cdot5^{d-2}-1)/2$ and, after an improvement in the [second reading](departure_dimension_review.md) of the size note, $(3^d-1)/2$. With Theorem 2 alone the latter gives $\lceil(3^{d-1}+1)/4\rceil$ loose movers.

## 1. Taking a cell out of a source

**Lemma 1.** Let $r:X\to K$ have departure. Let $V\subset X$ be open with a homeomorphism $V\cong W\times(-1,1)^f$, $f\ge1$, under which $r$ is the projection to an open set $W\subset K$. Let $A=\bar W_1\times[-\frac14,\frac14]^f$ with $\bar W_1\subset W$ compact, or let $A$ be a single point of $V$. Then $r:X\setminus A\to K$ has departure. If $f\ge2$ and $r$ has both ends on $X$ and is semialgebraic, it has both ends on $X\setminus A$.

*Proof.* Write $A=\bar W_1\times[-\epsilon,\epsilon]^f$, with $\epsilon=0$ and $\bar W_1$ a point in the second case. Let $\gamma$ be a path and $p\in X\setminus A$ a pose over its start. Cut the clock into finitely many intervals on each of which $\gamma$ stays in $W$ or avoids $\bar W_1$. On an interval of the second kind any lift in $X$ avoids $A$. Consider an interval $[a,b]$ of the first kind and a lift $\eta$ in $X$ from the current pose. If it avoids $A$ keep it. Otherwise let $t^*>a$ be the first time it is in $A$, and take $t_1<t^*$ so close to $t^*$ that $\eta(t_1)=(\gamma(t_1),\tau_1)\in V$. If $|\tau_1|_\infty>\epsilon$, keep the coordinate $\tau_1$ until $b$. If $|\tau_1|_\infty\le\epsilon$, then $\gamma(t_1)\notin\bar W_1$. This remains so for a short time, in which the coordinate moves to a value of norm $\frac12$. Keep that value until $b$. Both motions avoid $A$.

For both ends, a path in a fiber of $X$ that meets $A$ can be led around $[-\epsilon,\epsilon]^f$ inside $(-1,1)^f$, since $f\ge2$. So all fibers of $X\setminus A$ are connected, and departure with connected fibers gives both ends by Lemma 6 of [departure_dimension.md](departure_dimension.md). $\square$

**Proof of Theorem 1.** *One loose cube is six free coordinates.* By the exact description in [collar_lift.md](../departure/collar_lift.md) the free poses of a cube of half width one in a cubical box of half width $1+\frac1{16}$, in the component of setup, are semialgebraically homeomorphic to an open six-dimensional box, hence to $\mathbb R^6$. The upright cube cannot leave that component. Six sliders in separate straight guides have an open box as free space as well.

*Open cone.* Theorem 1 of [departure_dimension.md](departure_dimension.md) gives the device $\mathbb R^6\to C^\circ L$.

*Closed cone.* The same theorem gives the device $S^6=\{(\omega,h)\in\mathbb R^6\times\mathbb R:|\omega|^2+h^2=1\}\to CL$, $(\omega,h)\mapsto[f(\omega/|\omega|),|\omega|]$. Here $f:M\to L$ with $M\cong S^5$ is the restriction of the torus bundle $S^3\times S^3\to L$ to the zero set of one function. At a point of $M$ where the derivative of that function along the torus is not zero, $f$ is locally a projection with one free coordinate. Take such a direction, a radius strictly between 0 and 1, and $h>0$. Near this pose $a$ the reading of $S^6$ is a projection with $f=1$ free coordinate in the notation of Lemma 1. So $S^6\setminus\{a\}$ still has departure, and it is $\mathbb R^6$ by stereographic projection.

*Lower bound.* Every device has dimension at least six near a pose over the tip, by the same theorem. So at least six sliders and at least one loose body are needed.

*Both ends.* Theorem 2 of that note gives $\mathbb R^7$ for $C^\circ L$ and $S^8$ for $CL$. In $S^8$ there is a pose near which the reading is a projection with three free coordinates: two along the six-sphere $Y$ over $L$ and the angle of $h\in\mathbb R^2$. Remove it by Lemma 1. Ignore the unused coordinates of two cubes. $\square$

## 2. Replacing any source by a thick graph

**Lemma 2.** Let $X$ be a connected manifold of dimension $D$ with a finite semialgebraic atlas. There are an orientable handlebody $H$ of dimension $D+2$, that is a ball with finitely many one-handles, and a semialgebraic map $\pi:\operatorname{int}H\to X$ such that every path in $X$ lifts with both ends prescribed.

*Proof.* By Shiota's theorem, as used in [bridge_atlas.md](../departure/bridge_atlas.md), $X$ is semialgebraically the interior of a compact PL manifold $\bar X$, possibly without boundary. Triangulate $\bar X$ and let $T'$ be the barycentric subdivision. Its vertices $b_\tau$ are the barycenters of simplices $\tau$. For a simplex $s$ and $y\in\bar X$ let $S_s(y)$ be the sum of the coordinates of $y$ at the vertices $b_\tau$ with $\tau\le s$. The carrier of $y$ in $T'$ is a flag $\tau_0<\dots<\tau_q$, and the $\tau_j\le s$ form an initial part of it. The same holds for another simplex $s'$, and one initial part contains the other. Therefore
$$S_{s\cap s'}=\min(S_s,S_{s'}),\qquad S_\varnothing:=0 .\tag{1}$$
Put $N(s)=\{S_s\ge\frac12\}$. This is a derived neighborhood of the full subcomplex $s$ of $T'$, hence a PL manifold that collapses to a simplex, hence a $D$-ball. By (1), $N(s)\cap N(s')=N(s\cap s')$ exactly, and the same holds for the open sets $O(s)=\{S_s>\frac12\}$. The $O(s)$ with $s$ of top dimension cover $\bar X$, because $S_s(y)=1$ when $s$ contains $y$.

For each top simplex $s$ take a closed disc $\Delta_s$. For each pair $e=\{s,s'\}$ of top simplices with $t_e=s\cap s'\ne\varnothing$ take a closed band $\beta_e=[0,1]\times[-1,1]$ whose two end edges are glued to arcs of $\partial\Delta_s$ and $\partial\Delta_{s'}$. All arcs are disjoint. Let $R$ be the resulting compact ribbon surface and
$$H=\bigcup_sN(s)\times\Delta_s\ \cup\ \bigcup_eN(t_e)\times\beta_e\ \subset\ \bar X\times R .$$
Each $N(s)\times\Delta_s$ is a ball, and each $N(t_e)\times\beta_e$ is a one-handle, attached along the $(D+1)$-balls $N(t_e)\times(\text{arc})$ in the boundaries. So $H$ is a handlebody. It is connected since $X$ is. Orient every ball $N(s)$. Glue the band $\beta_e$ with a half twist exactly when the orientations of $N(s)$ and $N(s')$ disagree on the connected set $N(t_e)$. Then the orientations of all $N(s)\times\Delta_s$ agree across all handles, and $H$ is orientable, whether $X$ is or not.

Let $\pi$ be the projection to $\bar X$. A point of $N(s)$ on the boundary of $\bar X$ is a boundary point of the ball $N(s)$. So $\operatorname{int}H$ lies over the interior $X$ of $\bar X$, and below $O(s)$ stands for its part in $X$.

*The fibers are connected.* Over $y\in X$ the fiber contains the interior of $\Delta_s$ exactly for those $s$ with $y\in O(s)$. At least one exists. If $s$ and $s'$ are two of them, then $y\in O(t_e)$ by (1), and the open band $\beta_e$ with its open end arcs is in the fiber and joins them. Every band in the fiber has both its discs in the fiber.

*Both ends.* Let $\gamma:[0,1]\to X$ and poses $(\gamma(0),z_0)$, $(\gamma(1),z_1)$ be given. Choose $0=t_0<\dots<t_m=1$ and top simplices $s_j$ with $\gamma([t_{j-1},t_j])\subset O(s_j)$. During $[t_{j-1},t_j]$ rest the second coordinate at the center of $\Delta_{s_j}$. Near $t_j$ the path is in $O(s_j)\cap O(s_{j+1})=O(t_e)$ for a short time, and during that time the second coordinate crosses $\beta_e$. At the start join $z_0$ to the center of $\Delta_{s_1}$ inside the fiber over $\gamma(0)$. This path is compact and the source is open in $X\times R$, so it stays legal while $\gamma$ moves a little. Do the same at the end. $\square$

Two facts are worth noticing. The fibers of $\pi$ are not simply connected, and this is what allows $H$ to be a thick graph although $X$ is not. With fiber dimension one the fibers would be intervals and the source would be homotopy equivalent to $X$.

**Lemma 3 (one body with a prescribed number of holes).** For every $g\ge0$ there are one loose polyhedral body in a polyhedral room whose whole captive region is semialgebraically homeomorphic to the interior of an orientable six-dimensional handlebody with $g$ one-handles.

*Proof.* For $g=0$ take the cube. For $g\ge1$ use the construction of [one_body.md](one_body.md) with $g$ rooms and the single page $0$ with the empty list. No windows are needed. The compact set of unblocked limit poses is the two-complex
$$P=G\times0\ \cup\ (\partial T_0\times[0,1])\ \cup\ (T_0\times1),$$
where $G$ is the union of the boundaries of the hall $T_0$ and the $g$ rooms. The bottom wall $e$ of the hall lies in no room. So the edge $e\times0$ is a free face of the two-cell $e\times[0,1]$. Collapse that cell, and then the rest of the disc $(\partial T_0\times[0,1])\cup(T_0\times1)$. What remains is the graph $G$ without the interior of $e$. It is connected and has $g$ independent loops, one outer arc per room. By the hardware theorem of that note the captive region is the image of the interior of a PL regular neighborhood of $P$ in $\mathbb R^6$ under a homeomorphism. That homeomorphism slides a level along the segments of a triangulation to the unique point where a semialgebraic function takes a given value. So it is semialgebraic. A regular neighborhood of $P$ is a regular neighborhood of the graph onto which $P$ collapses, and in $\mathbb R^6$ this is an orientable handlebody with $g$ one-handles. $\square$

**Proof of Theorem 2.** Let $r:X\to K$ be the given device, and $H$, $\pi$ as in Lemma 2, with $g$ one-handles. Then $r\circ\pi$ has departure, and both ends if $r$ has: lift first to $X$, then to $\operatorname{int}H$.

*Loose movers.* Let $N=\lceil(D+2)/6\rceil$. Take one body from Lemma 3 with $g$ holes and $N-1$ cubes in separate boxes attached to the outside of its room. The captive region is the interior of $H_6\times[-1,1]^{6(N-1)}$, where $H_6$ is the six-dimensional orientable handlebody. This is the orientable handlebody of dimension $6N$ with $g$ one-handles. So is $H\times[-1,1]^{6N-D-2}$. Orientable handlebodies of equal dimension at least three and equal number of handles are PL homeomorphic. Read $r\circ\pi$ and ignore the last $6N-D-2$ coordinates.

*Sliders.* Let one slider move a plate along the $x$ axis and carry $g$ equal square pegs in a row in the $x$ direction. Let a second slider move a plate in the layer below along the $y$ axis and carry one such peg upwards. The pegs touch or overlap exactly when the pair of positions lies in one of $g$ closed squares, which are disjoint if the spacing of the pegs is more than twice their width. So the two sliders have as free space an open square without $g$ closed squares in its interior. With $D$ further independent sliders the free space is the interior of (disc with $g$ holes)$\times[-1,1]^D$, the orientable handlebody of dimension $D+2$ with $g$ one-handles. $\square$

## 3. A smaller source for every complex

Section 4 of [departure_criterion.md](departure_criterion.md) glues in, over each face of codimension at least three, a bundle built from the slice $N$, which is a closed connected semialgebraic manifold of dimension $n\ge2$ with finite fundamental group. Its size is governed by the number $k$ in the following statement. Earlier values were $4n+1$ and then $2n$.

**Proposition 4.** For $k\ge n+2$ there are a cube $C$ of parameters, homeomorphisms $P_c$ of $N$ depending continuously and semialgebraically on $c\in C$, and a semialgebraic $c:S^k\to C$, such that the reading
$$N\times\mathbb R^{k+1}\to C^\circ N,\qquad(x,w)\mapsto\big[P_{c(w/|w|)}x,\ |w|\big]$$
has both ends.

*Proof.* Let $p:M\to N$ be the universal cover, a closed orientable manifold, with its semialgebraic structure from [7.3 of the second reading](departure_criterion_section2_review.md). Use the PL structure given by Shiota's theorem.

*Moves.* Take finitely many charts $U_j\cong(-3,3)^n$ of $N$, evenly covered, such that the closed cubes of half width $\frac18$ cover $N$. Put $q(x)=\min(1,\max(0,2-|x|_\infty))$. For $|v|_\infty\le\frac34$ the map $x\mapsto x+q(x)v$ on $U_j$, extended by the identity, is a homeomorphism of $N$, since its displacement has Lipschitz constant at most $\frac34$. On the cube $|x|_\infty\le1$ it is the exact translation by $v$. It lifts to $M$, moving all copies of $U_j$ at once and commuting with the covering group. Lists $c$ of parameters, for several rounds through all $j$, give $P_c$ on $N$ and $\tilde P_c$ on $M$. As in part (i) of Proposition 8 of [departure_dimension.md](departure_dimension.md):

(i) *If $a:T\times[0,1]\to M$ is a semialgebraic homotopy over a compact set $T$, there is a continuous semialgebraic $e:T\to C$ with $\tilde P_{e(\tau)}a(\tau,0)=a(\tau,1)$, and $e(\tau)=0$ where $a(\tau,\cdot)$ is constant.*

*Plates and tubes for one base point.* Triangulate $M$ so finely that for every top simplex $s$ the ball $N_{1/4}(s)=\{S_s\ge\frac14\}$ lies in the cube of half width $\frac14$ of one copy of a chart $U_{j(s)}$, with coordinate $\varphi_s$. Here $S_s$ is as in (1), and $N_\lambda(s)=\{S_s\ge\lambda\}$. Fix $m\in M$ and points $z_s\in s$. By (i) choose $c_s^0\in C$ with $\tilde P_{c_s^0}m=z_s$. For $y\in N_{1/4}(s)$ let $c_s(y)$ be $c_s^0$ followed by the single move in $U_{j(s)}$ with parameter $\varphi_s(y)-\varphi_s(z_s)$. Then $\tilde P_{c_s(y)}m=y$. For $t=s\cap s'\ne\varnothing$ and $y\in N_{1/4}(t)$ the loop $r\mapsto\tilde P_{(1-r)c_s(y)+rc_{s'}(y)}m$ is based at $y$. Since $N_{1/4}(t)$ is a ball and $M$ is simply connected, these loops contract to the constant loops $y$ by a homotopy over $N_{1/4}(t)\times[0,1]$ that is constant at $r=0,1$. Apply (i) and append the resulting parameters. This gives a continuous $c_{ss'}:N_{1/4}(t)\times[0,1]\to C$ with
$$\tilde P_{c_{ss'}(y,r)}m=y\quad\text{for all }r,\qquad c_{ss'}(y,0)=c_s(y),\quad c_{ss'}(y,1)=c_{s'}(y).\tag{2}$$
Let $H_m$ be the handlebody of dimension $k$ with one ball $N_{1/4}(s)\times D^{k-n}$ for each $s$ and one handle $N_{1/4}(t)\times D^{k-n-1}\times[0,1]$ for each pair, attached along $N_{1/4}(t)\times(\text{disjoint discs in }\partial D^{k-n})$. This needs $k-n\ge2$, so that $\partial D^{k-n}$ has room for many discs. $H_m$ is orientable because $M$ is. So it embeds in $S^k$. Let $c$ on $H_m$ be $c_s(y)$ on the balls and $c_{ss'}(y,r)$ on the handles, independent of the remaining coordinates.

*Poses near the base point.* Claim: there is a neighborhood $U(m)$ such that for every $x\in U(m)$, every path $\theta:J\to M$ on an interval and every continuous $\varepsilon:J\to(0,\infty)$ there is a path $u:J\to H_m$ with
$$\operatorname{dist}\big(\tilde P_{c(u(t))}x,\theta(t)\big)<\varepsilon(t).\tag{3}$$
Let $x$ be near $m$ and $x_s=\tilde P_{c_s^0}x$, which is near $z_s$. On the plate of $s$ the move is an exact translation, so
$$\varphi_s(\tilde P_{c_s(y)}x)=\varphi_s(y)+\varphi_s(x_s)-\varphi_s(z_s).\tag{4}$$
Hence for a target $\theta\in N_{1/2}(s)$ there is exactly one $y_s(\theta)\in N_{1/4}(s)$ with $\tilde P_{c_s(y)}x=\theta$, and it depends continuously on $\theta$.

*Changing plates.* Let $\theta_0\in N_{1/2}(s)\cap N_{1/2}(s')=N_{1/2}(t)$. Consider $E:N_{1/4}(t)\times[0,1]\to M$, $E(y,r)=\tilde P_{c_{ss'}(y,r)}x$. By (2) and uniform continuity, $E(y,r)$ is as close to $y$ as we like if $x$ is close enough to $m$, uniformly in $y$, $r$. Take it closer than the distance from $N_{1/2}(t)$ to the complement of the interior of $N_{1/4}(t)$. Then in the chart $\varphi_s$ each $E(\cdot,r)$ has degree one over $\theta_0$, and no solution of $E(y,r)=\theta_0$ has $y$ on the boundary. Let $\Sigma\subset N_{1/4}(t)\times[0,1]$ be the compact solution set. At $r=0$ and at $r=1$ it has exactly one point, by (4) for $s$ and for $s'$. These two points are in one component of $\Sigma$. Otherwise $\Sigma$ is a disjoint union of two closed sets, one containing the point at $r=0$ and the other the point at $r=1$. In a neighborhood of the first set the degree over $\theta_0$ is independent of $r$, is one at $r=0$ and zero at $r=1$, a contradiction. $\Sigma$ is semialgebraic, so the component is path connected. Following a path in it, $u$ moves from the plate of $s$ through the handle to the plate of $s'$ while $\tilde P_{c(u)}x=\theta_0$ exactly. In the balls the normal coordinate in $D^{k-n}$ is free, so the attaching place of the handle can be reached.

*The path.* Choose a locally finite partition of $J$ and simplices with $\theta\in O(s_j)$ on the $j$-th closed interval. On each interval follow $y_{s_j}(\theta(t))$. After each division point use a short time to change plates with $\theta$ frozen and then to catch up. The error is the oscillation of $\theta$ in that short time. This proves (3).

*All base points.* Finitely many $p(U(m_i))$ cover $N$. Embed the disjoint union of the $H_{m_i}$ in $S^k$ and extend $c$ to a semialgebraic map $S^k\to C$ by Tietze's theorem, coordinate by coordinate.

*Both ends.* Off the tip the source is $N\times(0,\infty)\times S^k$ by the homeomorphism $(x,u)\mapsto(P_{c(u)}x,u)$. The first two factors are read and $S^k$ is free. Near the tip let $x\in N$ be the limit pose. Choose $i$ and a lift $\tilde x\in U(m_i)$. On each component $J$ of the times of positive radius $\rho$ lift the direction to $\tilde\theta:J\to M$. By (3) there is $u:J\to H_{m_i}$ with $\tilde P_{c(u)}\tilde x$ so close to $\tilde\theta$ that $\tilde P_{c(u)}^{-1}\tilde\theta$ is within $\rho$ of $\tilde x$. Project this point to $N$ and take $w=\rho u$. The reading is exact, and the pose tends to $(x,0)$ as $\rho\to0$. Changes of the limit pose and prescribed ends are handled on compact parts of components, where the $S^k$ coordinate is free, exactly as in Section 2 of [departure_criterion.md](departure_criterion.md). $\square$

**Proof of Theorem 3.** Follow Section 4 of [departure_criterion.md](departure_criterion.md) with Proposition 4 in place of Proposition B. That section uses only the homeomorphism over $N$ at positive radius, both ends, a proper reading with tip fiber $N$ locally flat of codimension $k+1\ge3$, and a finite semialgebraic atlas. At the step for faces of dimension $i$ all slices have the same dimension $n_i$ and the step adds $k_i=n_i+2$. As in [departure_dimension.md](departure_dimension.md) the next slice has dimension $n_{i-1}=n_i+k_i+1$. So
$$n_{d-3}=4,\qquad n_{i-1}=2n_i+3,\qquad n_{i}+3=7\cdot2^{\,d-3-i},$$
and the whole source is the slice after the step $i=0$, of dimension $7\cdot2^{d-2}-3$. For $d=2$ the first stage is the source. Theorem 2 gives $N(d)=\lceil(D(d)+2)/6\rceil$.

*A uniform clearance.* The source $X$ is closed. In Lemma 2 replace the threshold $\frac12$ by a slightly larger $\lambda<1$, and the discs, bands and the spare cube factors by slightly smaller ones inside the old ones. The smaller open set has the same properties, by the same proof, and its closure is a compact subset of the captive region. The distance between the bodies, and from the bodies to the room, is positive and continuous there, so it has a positive minimum $\delta$. $\square$

For the cone on one closed $n$-manifold with finite fundamental group Proposition 4 gives $2n+3$ pose dimensions, and by Theorem 2 $\lceil(2n+5)/6\rceil$ loose movers. This is three for every such four-manifold.

**Proof of Theorem 4.** $S^2\times S^{d-3}$ is simply connected for $d\ge5$, so the cone has a device by Corollary 3 of [departure_criterion.md](departure_criterion.md). Its second cohomology is not zero and $0<2<d-1$. By Theorem 4 of [departure_dimension.md](departure_dimension.md) every device has dimension at least $d+1$. Bodies have six dimensions each. $\square$

## What is not covered

* **Size.** The number $g$ of holes, the number of facets and contacts, and the scale of the parts depend on the complex. No bound is given.
* **Display.** The reading is a continuous semialgebraic function of the full pose. No part shows it. The count of parts therefore measures pose dimensions only. If the reading must be the position of designated parts, nothing better than the older constructions with registered copies is known here, and the clearance then blurs the reading.
* **Prices.** Hidden travel, speed and the number of hidden moves are unbounded. Near a tip the hidden motion may oscillate without limit.
* **Tolerance.** $\delta$ in Theorem 3 is positive for each complex and has no lower bound in terms of it.
* **Foresight.** Lifts use the whole requested path in advance. Nothing is said about a player who learns the path as it unfolds.

## Routes that failed

* *One extra fiber dimension in Lemma 2.* With intervals as fibers the source is homotopy equivalent to $X$. With several disjoint intervals as fibers the sheets have to be joined through windows around missing points, and each window is a ring that creates second homology. For $X=S^2$ two sheets with two windows give a wedge of two spheres and a circle.
* *A single tip pose for every link.* One would like a map $S^k\to N$ with departure, as for $S^2\times S^2$, with $k$ close to $n$. The handlebody of Proposition 4 maps to $N$ with departure and sits in $S^k$, but the rest of $S^k$ must also allow departure. On the complementary pieces $S^{k-2}\times D^2$ an extension of the form "point of a disc in $N$ plus a fold in the normal directions" has places where the reading cannot move outwards. This is why all of $N$ is kept over the tip, and why dimensions double at each step.

## Open steps

1. A second reading. The steps to press hardest are the change of plates in Proposition 4, the claim that the homeomorphism in the hardware theorem of [one_body.md](one_body.md) is semialgebraic, and that Section 4 of [departure_criterion.md](departure_criterion.md) uses nothing else about Proposition B.
2. With both ends, is one loose body enough for the cone on $S^2\times S^2$? This is the question whether six pose dimensions with connected fibers are possible.
3. Between $\lceil(d+1)/6\rceil$ and $N(d)$ the truth is open. The draft [departure_quadratic.md](departure_quadratic.md) lowers the upper bound to order $d^2/4$.
4. Six pose dimensions suffice in dimensions three and four. Starting the recursion from such sources instead of the first stage would lower all later values.

## Sources

[Departure criterion](departure_criterion.md), [size of the source](departure_dimension.md), [one body](one_body.md), [collar lift](../departure/collar_lift.md) and [four-complexes](../departure/bridge_atlas.md) are the notes used. Shiota's theorem on compactification of semialgebraic manifolds is [arXiv 1310.5489](https://arxiv.org/pdf/1310.5489), Theorem 2, cited as in the four-complex note. Derived neighborhoods, the fact that a collapsible PL manifold is a ball, and the classification of handlebodies with one-handles are in Rourke and Sanderson, *Introduction to Piecewise-Linear Topology*. No literature search was made for the statements of this note. In the repository no earlier result of this kind was found.
