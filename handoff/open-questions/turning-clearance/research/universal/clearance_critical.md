# When does clearance change a puzzle?

**Short answer for bars, blocks and plates with flat faces.** A little more room can change the shape of the space of positions only at a clearance where some position can be *jammed*: pushes at the touching places balance on every moving part, without friction. Whether a position can be jammed is a linear program. When parts only slide, the critical clearances are a finite list with a formula. For blocks in a box the list has a simple meaning: **some blocks exactly fill a row from wall to wall.**

Run on the standard Sliders kit (6 by 6 tray, 11 bars, 18 mm cells, bars that slide and do not turn): there is no critical clearance from the nominal size, gap 0, up to a gap of 18/7 = 2.57 mm. The printed gap is 0.5 mm, and the print settings stop at 1 mm. So printing the kit with a gap neither adds nor removes a route, a trap or a loop.

One warning. The test must open **every face that touches**. Asking only that every gap gets wider, which is the right test for discs, gives wrong answers for flat faces ([example](#widening-every-gap-is-not-enough)).

| Result | Status |
| --- | --- |
| [Theorem 1](#theorem-1-an-opening-direction-keeps-the-shape): an opening direction everywhere keeps the shape | written |
| [Theorem 2](#theorem-2-the-linear-test-for-flat-faces): the linear test for flat faces, sliding and turning | written, checked on random polygons |
| [Theorem 3](#theorem-3-only-finitely-many-clearances-fail): only finitely many clearances fail | written |
| [Theorem 4](#theorem-4-the-list-for-sliding-parts): the list for sliding parts | written |
| [Theorem 5](#theorem-5-the-shape-as-a-finite-complex): the shape of a sliding puzzle as a finite complex | written, tested on small puzzles |
| [Theorem 6](#theorem-6-blocks-in-a-box): blocks in a box | the opening direction is in Lean, the rest written |
| [Theorem 7](#theorem-7-parts-made-of-cubes): parts made of cubes | the opening direction and the equal patterns are in Lean, the rest written |
| [Theorem 8](#theorem-8-an-exact-test-for-sliding-parts): an exact test for sliding parts | written |
| [Sliders](#the-sliders-kit) | exact computation |

"Written" means a complete proof without a second reading. Lean file: [ClearanceInterval.lean](../../proofs/ClearanceInterval.lean). Program: [clearance_critical.py](../../lab/clearance_critical.py) with [tests](../../lab/test_clearance_critical.py).

## The setting

Every part is a finite union of convex pieces with flat faces and nonempty inside. Fixed parts such as a tray are parts too. A **position** $q$ places every moving part. The parts may slide, or slide and turn. A position is legal when no two pieces of different parts overlap in their insides, so touching is allowed. The sizes depend continuously on a number $r$, the **clearance**. A larger $r$ usually means smaller parts. $F_r$ is the set of legal positions at clearance $r$. Parts cannot leave: all $F_r$ lie in one compact set $K$. If a puzzle can be taken apart, put it in a large box.

"Same shape" has two grades here. The strong one is an **ambient isotopy**: the whole space of placements can be bent continuously so that $F_r$ goes to $F_s$. Then the two spaces are homeomorphic, and every route, trap and loop corresponds. The weaker one is that the inclusion $F_r\subset F_s$ is a homotopy equivalence. It still keeps which positions are connected, and all loops and holes.

For two convex pieces $P,Q$ let

$$S_{PQ}(q,r)=\max_{|n|=1}\Bigl(\min_{y\in Q} n\cdot y-\max_{x\in P} n\cdot x\Bigr)$$

be the signed distance. It is the distance when they are apart, zero when they touch, and minus the depth when they overlap. Put $G=\min S_{PQ}$ over all pairs of pieces of different parts that are not both fixed. Then $F_r=\{q:G(q,r)\ge0\}$.

## Widening every gap is not enough

A square block of side 1 passes between two fixed blocks. One lies below and to the left, with its corner at $(0,0)$. The other lies above and to the right, with its corner at $(1,1)$. The block fits exactly between the two corners. Let it move right and down. Both distances grow. So some direction widens every gap that is at its limit.

But the shape of the position space changes exactly here. If the block is a little larger, the places at the upper left and at the lower right are two separate pieces. If it is a little smaller, they are connected. Near this position the legal places of the lower left corner of the block are

$$\max(x,y)\ge -r\quad\text{and}\quad \max(-x,-y)\ge -r .$$

Each condition is a *maximum* of two faces, and a maximum can grow in two directions that do not work together. Here right-down and left-up both widen both gaps, and nothing between them does. The linear test asks for one direction that opens **all four faces**: $v_x>0$, $v_y>0$, $-v_x>0$, $-v_y>0$. There is none, so the test reports a critical clearance, as it should. For discs the distance is smooth, a touching pair has one direction of contact, and the two tests agree.

## Theorem 1. An opening direction keeps the shape

For a function $g$ that is Lipschitz in $q$, define its guaranteed speed in the direction $v$ as

$$g_\circ(q,r;v)=\liminf_{(q',r')\to(q,r),\ t\downarrow0}\frac{g(q'+tv,r')-g(q',r')}{t}.$$

It looks at all positions *near* $q$, not only at $q$. This is the lower form of Clarke's directional derivative.

**Theorem 1.** Let $M$ be a smooth manifold, $I$ a compact interval and $G:M\times I\to\mathbb R$ continuous and locally Lipschitz in $q$, uniformly in $r$. Let $F_r=\{G(\cdot,r)\ge0\}\subset K$ with $K$ compact. Suppose that at every $(q,r)$ with $G(q,r)=0$ some direction $v$ has $G_\circ(q,r;v)>0$. Then there are homeomorphisms $h_r$ of $M$, continuous in $r$, equal to the identity at the left end of $I$ and outside a compact set, that carry $F$ at the left end onto $F_r$.

*Proof.* Two facts. First, $G_\circ(q,r;v+w)\ge G_\circ(q,r;v)+G_\circ(q,r;w)$, because a step along $v+w$ is a step along $v$ followed by a step along $w$ from a nearby point. Second, if $G_\circ(q,r;v)>c$ then $G_\circ\ge c$ for the same $v$ at all nearby points.

*One field.* Fix $r^*\in I$. The set $Z=\{G(\cdot,r^*)=0\}$ is compact. Cover it by finitely many charts with a good direction in each and add the directions with a partition of unity. By the two facts this gives a smooth field $V$ with compact support, a $c>0$, a neighborhood $W$ of $Z$ and a $\delta>0$ with $G_\circ(q,r;V(q))\ge c$ for $q\in W$, $|r-r^*|<\delta$. Let $\varphi_t$ be its flow. Since $G$ is Lipschitz, $t\mapsto G(\varphi_t(q),r)$ has lower derivative at least $c$ while the path stays in $W$. So it grows at least at the rate $c$.

*A collar.* For small $\eta$ the map $(z,t)\mapsto\varphi_t(z)$ from $Z\times[-\eta,\eta]$ is injective, because two points of $Z$ on one path would both have $G=0$. Its image $N$ is a neighborhood of $Z$, and $Z\times(-\eta,\eta)$ has an open image, since a path near $Z$ changes the sign of $G$ and keeps doing so after a small change of its start.

*Moving the boundary.* We have $G(\varphi_\eta(z),r^*)\ge c\eta$ and $G(\varphi_{-\eta}(z),r^*)\le-c\eta$. For $r$ close to $r^*$ the signs remain. So on each path there is exactly one $\tau_r(z)\in(-\eta,\eta)$ with $G(\varphi_{\tau_r(z)}(z),r)=0$, and it is continuous in $z$ and $r$. Let $h_r$ stretch each path $[-\eta,\eta]$ linearly on both sides so that $0$ goes to $\tau_r(z)$ and the ends stay. Outside $N$ let it be the identity. On $K$ outside the collar $|G(\cdot,r^*)|$ is bounded below, so for $r$ close to $r^*$ the sign of $G$ does not change there. Outside $K$ both are negative. Hence $h_r(F_{r^*})=F_r$.

*The interval.* Finitely many such neighborhoods cover $I$. Compose the maps. ∎

The same proof works along any path of sizes, not only when one number changes. So different parts can have different errors.

## Theorem 2. The linear test for flat faces

Let a position be given at which some pieces touch. A direction of motion gives every moving part a speed and a turning speed, so every point $z$ carried by a part $i$ has a velocity $u_i(z)$, and $u_i=0$ for fixed parts. For a touching pair $P$ of part $i$ and $Q$ of part $j$ let $C=P\cap Q$ be the contact. It is a point, a segment or a flat polygon. Call $n$ a **separating normal** if $n\cdot y\ge n\cdot x$ for all $x\in P$, $y\in Q$. These normals form a convex cone with finitely many extreme rays.

**The test.** Find speeds with

$$n\cdot\bigl(u_j(z)-u_i(z)\bigr)>0$$

for every touching pair, every extreme ray $n$ and every corner $z$ of the contact. These are finitely many linear inequalities in the speeds. By convexity they then hold for all separating normals and all contact points.

For parts that only slide, $u_i$ is one vector $v_i$, and the conditions are $n\cdot(v_j-v_i)>0$ for all touching faces of the pair, also those that touch only at an edge or a corner.

**Theorem 2.** If the test has a solution at $(q,r)$, then $G_\circ(q,r;v)>0$ for this $v$. So if the test has a solution at every position with a contact, for every $r$ in a compact interval, all $F_r$ in the interval are ambient isotopic.

*Proof.* It is enough to treat one touching pair, because near $(q,r)$ only pairs that touch there can be the minimum, and a minimum grows at least as fast as the slowest of them. The left side of the test is at least $4c>0$ for all unit separating normals and all $z\in C$.

Take positions $q_k\to q$, clearances $r_k\to r$ and times $t_k\downarrow0$. Let $n_k$ attain the maximum in $S(q_k,r_k)$. For any vector $m$ with $|m|\le M$ use the normal $(n_k+t_km)/|n_k+t_km|$ after the motion. The pieces after the motion consist of the points $x+t_ku_i(x)+O(t_k^2)$ and $y+t_ku_j(y)+O(t_k^2)$. So the signed distance then is at least

$$\frac1{|n_k+t_km|}\min_{x,y}\Bigl[n_k\cdot(y-x)+t_k\bigl(m\cdot(y-x)+n_k\cdot(u_j(y)-u_i(x))\bigr)\Bigr]-O(t_k^2).$$

Only pairs with $n_k\cdot(y-x)\le S(q_k,r_k)+O(t_k)$ matter. They form a compact convex set $A_k$, and the bracket after $t_k$ is affine in $(x,y)$ and affine in $m$. So one $m$ can be chosen with

$$\min_{A_k}\bigl(\ldots\bigr)=\min_{(x,y)\in A_k}\Bigl(M|y-x|+n_k\cdot(u_j(y)-u_i(x))\Bigr)$$

by the minimax theorem. As $k\to\infty$ these triples $(n_k,x,y)$ approach triples with $n$ separating, $x\in P$, $y\in Q$ and $n\cdot(y-x)=0$. If $y=x$ there, the point is in $C$ and the value is at least $4c$. By compactness a large $M$ makes the value at least $3c$ for all limit triples. So for large $k$ the signed distance has grown by at least $3ct_k-O(t_k^2)-t_kM|S(q_k,r_k)|$, and $S(q_k,r_k)\to0$. Hence the guaranteed speed is at least $2c$. ∎

**When the test fails.** By Gordan's theorem there is no solution exactly when there are pushes $\lambda\ge0$, not all zero, along normals at contact points, such that the forces and the torques on every moving part add up to zero. That is the jam of the short answer. It is the flat-face version of the balanced stress graphs that [Baryshnikov, Bubenik and Kahle](https://arxiv.org/abs/1108.3061) found for discs.

*Example.* A bar of thickness $d$ and length $\ell$ goes round a right-angled bend between two aisles of width 1. At 45 degrees its two outer corners touch the outer walls and its inner side touches the inner corner. The three pushes balance exactly when $\ell=2\sqrt2-2d$, the known length of the longest bar that gets round. For a shorter bar the same kind of position opens. `python -B lab/clearance_critical.py --corner 1/10` shows both answers.

## Theorem 3. Only finitely many clearances fail

**Theorem 3.** Let the parts slide and turn, and let their shapes depend on $r$ by polynomial equations and inequalities. Suppose that in every pair of pieces that can touch, at least one of the two shrinks in every direction at a positive rate as $r$ grows, and the other does not grow. Then the test fails at some position for only finitely many $r$. Between two neighboring failing values all $F_r$ are ambient isotopic.

*Proof.* The set of jammed positions with their pushes is semialgebraic. If infinitely many $r$ occurred, they would contain an interval, and over a smaller interval the position $q(r)$, the pairs, the pushes $\lambda_k(r)>0$, the normals $n_k(r)$ and the contact points $z_k(r)$ could be chosen continuously differentiable in $r$. Take one contact and let $u_i,u_j$ be the velocities of $q(r)$. In the frame of part $i$ the contact point is $x(r)$ and the normal is $m(r)$. The point $x(r')$ lies in the smaller piece at $r'>r$, so $m(r)\cdot x(r')\le m(r)\cdot x(r)-\rho_i(r'-r)$, where $\rho_i\ge0$ is the rate of shrinking. Hence $n\cdot z'\le n\cdot u_i(z)-\rho_i$. In the same way $n\cdot z'\ge n\cdot u_j(z)+\rho_j$. So $n\cdot(u_j(z)-u_i(z))\le-(\rho_i+\rho_j)<0$ at every contact of the jam. But the sum of these numbers with the weights $\lambda_k$ is zero, because the jam balances every motion. That is a contradiction. The last sentence is Theorem 2. ∎

Hardt's theorem already gives finitely many changes of shape for such families (`small_gap_type`). Theorem 3 says where to look for them.

## Theorem 4. The list for sliding parts

Let the parts only slide. For a pair of pieces $p$ write the condition "apart" with the faces $a$ of the relative shape $Q-P$:

$$\max_{a}\ \ell_{p,a}(q,r)\ge0,\qquad \ell_{p,a}(q,r)=a\cdot q-b_{p,a}+r\,c_{p,a}.$$

Here $c_{p,a}\ge0$ is the rate at which this face opens with $r$. So the directions of the faces are fixed and only their distances change, evenly with $r$. That is the case for blocks, and for polygons whose edges are all moved inward, as long as no edge disappears. Otherwise cut the range of $r$ into pieces where it holds.

**Theorem 4.** If the test fails at $(q,r)$, there are faces that all touch and weights $\lambda>0$ with $\sum\lambda a=0$, where no smaller set of these faces has such weights. Then

$$r\sum\lambda c=\sum\lambda b .$$

So if every such minimal set contains a face with $c>0$, every critical clearance is one of the finitely many numbers $\sum\lambda b/\sum\lambda c$.

*Proof.* Gordan's theorem gives weights. Remove faces until the set is minimal. Then add the equations $\ell=0$ with these weights. ∎

When all faces are parallel to the axes, a minimal set is a closed chain along one axis: part 1 touches part 2, part 2 touches part 3, and so on back to the start. Usually the chain starts and ends at the fixed part.

A minimal set with all $c=0$ is a fit without any clearance, for example a plate between two rails that are never trimmed. If it is exact, the test fails for every $r$. Then treat the plate as having one direction less.

## Theorem 5. The shape as a finite complex

This gives a second, global way to compute the shape, and it settles the critical values themselves. Parts only slide and all $c\ge0$.

For a choice $T$ of one or more faces for every pair let $P_T(r)$ be the set of positions with $\ell_{p,a}\ge0$ for all chosen faces. It is a compact convex polyhedron or empty, and $F_r$ is the union of all $P_T(r)$. Let $X_r$ be the complex with one cell for every $T$ with $P_T(r)\ne\varnothing$. The cell is the product over the pairs of the simplex spanned by the chosen faces.

**Theorem 5.** $F_r$ is homotopy equivalent to $X_r$. If $r<s$ and $X_r=X_s$, the inclusion $F_r\subset F_s$ is a homotopy equivalence. The complex grows only at values from the list of Theorem 4, and $X_r$ already contains the new cells at the value itself. So the homotopy type is constant on every interval $[r_i,r_{i+1})$ between neighboring values, **with its left end**.

*Proof.* Let $Z_r$ be the set of pairs $(q,\xi)$ where $\xi$ lies in the open cell $T$ and $q\in P_T(r)$. Choosing fewer faces makes $P_T$ larger, so $Z_r$ is closed, and it is a compact polyhedron. Over a point $\xi$ lies the convex set $P_T(r)$. Over a position $q$ lies the product of the full simplices on the faces with $\ell_{p,a}(q,r)\ge0$. Both are contractible. A piecewise linear map of compact polyhedra with contractible fibers is a homotopy equivalence (Smale's form of the Vietoris theorem). So $F_r\simeq Z_r\simeq X_r$, and all maps agree with the inclusions for $r<s$. By Farkas' lemma $P_T(r)$ is nonempty exactly when $r\sum\lambda c\ge\sum\lambda b$ for every minimal set inside $T$, which is a closed condition. ∎

For rectangles in the plane every pair contributes a circle made of four edges (left, above, right, below), so $X_r$ is a subcomplex of a torus. The program computes its Betti numbers exactly for three blocks. Three unit squares in a large tray give 1, 3, 2, as for three points in the plane. Three in a 2 by 2 tray give two loops, as in the small version of the 15 puzzle.

**Comparing the two tests.** The linear test is local. It fails only at positions where all faces of a closed chain really touch. The complex is global, and it can grow at a value where nothing happens. For example, a fixed block with its top at height 0 and another with its bottom at height 0, far apart sideways, create a new cell "above the first and below the second", although no part is ever squeezed between them. So a value has to be in both lists before the homotopy type can change. Neither list proves a change. A slot that opens and leads nowhere is critical in both and changes nothing.

## Theorem 6. Blocks in a box

Let $N$ blocks with sides parallel to the axes slide in a box, in any number of dimensions. Along axis $a$ block $i$ has length $w_{i,a}>0$ and the box has length $W_a$. A set of blocks **fits in a row** along $a$ if its lengths add up to less than $W_a$, and it fits exactly if they add up to $W_a$.

**Theorem 6.** Take two lists of sizes for which no set of blocks fits exactly along any axis. If the same sets fit in a row along every axis, the two position spaces are ambient isotopic, block by block. So the shape depends only on which sets fit in a row.

*Proof.* On the straight path between the two lists the sign of every $\sum_{i\in S}w_{i,a}-W_a$ stays the same, because it is linear. So no set fits exactly on the way. By `row_opens` in [ClearanceInterval.lean](../../proofs/ClearanceInterval.lean) every position then has a direction that opens every contact along every axis. The blocks that a chain of contacts joins to the left wall move right, all others move left, and along every chain the speeds increase. Theorems 1 and 2 finish the proof. ∎

If a set does fit exactly and stands in a row from wall to wall, no direction opens it (`row_jams`). Whether the shape changes there depends on what the other blocks leave free.

*Example.* Along one axis, three blocks of lengths 2, 3 and 4 in a tray of length 8 behave like blocks of lengths 10, 11 and 12 in a tray of length 30. In both cases any two fit in a row and all three do not.

**Print errors.** Every face may be shifted by its own amount. The shape is kept as long as every row that should fit still fits and every row that should not still does not. The faces have to stay flat and parallel to the axes. Rough faces are different: [small tabs can add loops](plate_paths.md#small-tabs-can-add-loops), however small they are.

With fixed obstacles the same holds with more rows: between an obstacle and a wall, between two obstacles, or inside one part that has arms.

## Theorem 7. Parts made of cubes

Let the parts be finite unions of unit cubes, in any number of axes, $k$ of them moving and the others fixed at whole places. They only slide. Trim the outside of every part a little, so that two parts that would touch have a gap $g$ between them. Different pairs may have different gaps. Then $g$ is the largest.

**Theorem 7.** Let $(k+1)\,g$ be less than one cell.

1. For all choices of positive gaps in this range the position spaces are ambient isotopic.
2. The ideal position space, without gaps, is contained in the printed one, and the inclusion is a homotopy equivalence.
3. The ideal position space is a finite simplicial complex. Its corners are the whole legal arrangements. Its edges are legal moves of one group of parts by one cell, along one or several axes at once.

So the trimmed puzzle has the same connected pieces, loops and holes as a finite list of whole arrangements with group steps. This holds for an even trim of each part. A rough print that only lies between the trimmed and the full cubes can have [extra loops](plate_paths.md#small-tabs-can-add-loops). The bound is sharp: $k$ cubes in a row fit into a tray of $k-1$ cells as soon as $(k+1)g\ge1$.

*Proof.* Two cubes of different parts are apart when along some axis one is at least $1-g$ ahead of the other. For gaps below half a cell this describes the trimmed parts exactly. If the insides of two trimmed parts share a point, a small box around it, as wide as the trim, lies in both full parts. Where the point is so close to the end of its cube that the two cubes would be nearly a cell apart, the box reaches into the next cube, and that cube can be used along this axis. So two full cubes overlap by more than the gap along every axis. The other direction is clear.

Theorem `opening` in the Lean file gives for every legal position a whole arrangement $y$ such that the straight trip from $x$ to $y$ is legal and every contact opens along it at a positive rate. That is an opening direction, so 1 follows from Theorems 1 and 2. Theorem `same_demands` says that a family of demands can be met with gaps exactly when it can be met without, by whole places. So the complex of Theorem 5 is the same at gap zero, and 2 follows. For 3, without gaps every $P_T$ is bounded by planes on which a coordinate, or the difference of two coordinates, is a whole number. These planes cut space into the simplices of the Kuhn triangulation. Its corners are the whole points, and an edge raises some coordinates by one. So every $P_T$, and hence $F_0$, is a union of its simplices. A set of corners spans a simplex of $F_0$ when all of them, and one choice of faces $T$, go together. ∎

The Lean theorems use whole numbers of arbitrarily small units. For real places round every place down to whole units in which the cell and the gap are whole numbers. That keeps all demands and all contacts.

[GridMotion.lean](../../proofs/GridMotion.lean) proves under the same bound that gaps do not change what can be *reached*. Theorem 7 adds the shape: loops survive, and no new ones appear. For equal squares in a rectangle part 3 is close to the cubical complex of [Alpert and others](https://arxiv.org/abs/2010.14480). For the special box of plates and rods, [plate_paths.md](plate_paths.md#a-sharp-bound-for-trimming-boxes) has a bound that does not depend on the number of parts.

## Theorem 8. An exact test for sliding parts

The linear test can fail although nothing changes. For sliding parts where every face opens at a positive rate, there is a sharper test. At a position $q$ that first becomes legal at $r$, pick one touching face from every touching pair. The directions that open all picked faces form an open convex cone, maybe empty. Let $L(q)$ be the union of these cones over all choices.

| At every position that becomes legal at $r$ | Then |
| --- | --- |
| $L(q)$ is not empty: some direction widens every gap | nothing follows |
| $L(q)$ is contractible | the shape does not change at $r$ |
| all cones share a direction: the linear test | nothing changes near $r$ |

**Theorem 8.** If $L(q)$ is contractible at every position $q$ that becomes legal exactly at $r$, the inclusion $F_{r-\varepsilon}\subset F_r$ is a homotopy equivalence for small $\varepsilon>0$.

*Proof.* Divide every $\ell_{p,a}$ by $c_{p,a}$, which does not change signs. Then $F_r=\{\tau\le r\}$, where $\tau(q)$ is the clearance that the position $q$ needs. This function is piecewise linear. Triangulate so that $\tau$ is linear on simplices and $\{\tau=r\}$ is a subcomplex. Let $X$ be $\{\tau\le r\}$, $X_0$ the part on the level $r$, and $X_-$ the full subcomplex on the corners below $r$. For small $\varepsilon$ both $F_{r-\varepsilon}$ and the complement of $X_0$ in $X$ retract to $X_-$. Inside a simplex $\sigma$ of $X_0$ the directions in which $\tau$ falls have the homotopy type of the part of the link of $\sigma$ that lies in $X_-$. They are exactly $L(q)$. Now include the poset of simplices of $X$ that are not in $X_0$ into the poset of all simplices of $X$. Above a simplex $\sigma$ of $X_0$ lies the poset of the simplices of its link that meet $X_-$, which is contractible by assumption. Above all others there is a least element. Quillen's fiber lemma gives the claim. ∎

In the two-corner example $L(q)$ consists of two separate cones, so it is not contractible, and indeed two pieces join. A case where only the sharper test helps, in a picture of the places of one sliding part: a forbidden region with a pointed roof lies below a flat ceiling, its tip touches the ceiling, and a wall closes the left side exactly above the tip. The conditions are $y+|x|\ge-r$, $y\le r$ and $x\ge-r$ at $r=0$. The two roof faces and the ceiling are in balance, so the linear test fails. But the directions in $L(q)$ form one cone, down to the right, and nothing changes.

## The Sliders kit

The kit is the standard [Sliders](../../docs/sliders.js) puzzle: a tray of 6 by 6 cells and 11 bars, of which 7 have two cells and 4 have three. Four bars lie across and seven stand upright. At the default size a cell is 18 mm. A bar with $s$ cells is $18s-g$ long and $18-g$ wide, where $g$ is the *piece gap*, 0.5 mm by default and between 0.2 and 1 mm in the print settings. The tray is 108 mm wide inside. So the bars are 35.5 or 53.5 by 17.5 mm. These numbers were read from the generated parts. The same tray and bars serve all four levels.

*Model.* Every bar slides freely in both directions, also sideways within its play, and several bars may move at once. Bars do not turn and do not lift, as the rules of the kit ask. Corners are sharp.

A row of $k$ bars with $c$ cells in all fills the tray exactly when $6\cdot18=18c-kg$, so $g=18(c-6)/k$. The program lists all of them:

| Gap in mm | Rows that exactly fill the tray |
| --- | --- |
| 0 | six cells in a row, the nominal fit |
| 18/7 = 2.571 | the seven upright bars side by side |
| 3 | 6 bars with 7 cells across |
| 3.6 | 5 bars with 7 cells, across or down |
| 4.5 | 4 bars with 7 cells, across or down |
| 5.143 | 7 bars with 8 cells across |
| 6 | 3 bars with 7 cells, or 6 with 8, across or down |

Larger gaps are left out here. The list is complete for possible changes. Only the first value after 0 was shown to be reached: the program places all 11 bars at a gap of 18/7 with the seven upright bars in one row, and the balanced pushes run from wall to wall through these seven.

**Results.**

- For gaps with $0<g<18/7$ all position spaces are ambient isotopic (Theorem 6). Theorem 7 alone, which counts only the number of parts, gives this up to $18/12=1.5$ mm.
- The nominal puzzle with $g=0$ is contained in each of them by a homotopy equivalence (Theorem 5).
- At the default gap of 0.5 mm every printed face, of the bars and of the tray, may be shifted by any amount below $1/6$ mm, each in its own way, and the space still has the same shape. The faces must stay flat and upright. The tightest row is the two bars of three cells end to end. With a gap of 0.75 mm the limit is 0.25 mm. This agrees with the 0.16 mm that the [print guide](../../guides/print_fit.md) gives for two long bars.
- No other Sliders setting is at risk. With a tray of $n$ cells the first value is at least $p/(n+1)$ for cells of $p$ mm, because a row that is too long by $m$ cells has at most $n+m$ bars. With at most 9 cells of at least 12 mm this is 1.2 mm, more than the largest gap of 1 mm.

**Round corners.** The real bars have corners of radius 1.5 mm. A round bar contains the sharp bar that is 0.44 mm smaller on every side. So at the default gap the real space $Y$ lies between the sharp ones for gaps 0.5 and 1.38 mm, both inside the safe interval. Hence the inclusion of $F_{0.5}$ into $Y$ has a left inverse up to homotopy. No two separate pieces of $F_{0.5}$ get joined and no loop gets filled. The argument does not exclude extra pieces of $Y$ that no sharp bar can reach.

## What the checks cover

- The Lean file covers the opening directions of Theorems 6 and 7 and the equal patterns of demands. Theorems 1 to 5 and 8, and the steps from directions to shapes, are written proofs.
- The program solves the linear test with fractions and checks each answer, a direction or a balance, before it returns it.
- For 25 random puzzles with three blocks the Betti numbers of the complex were computed at the start, near both ends and in the middle of every interval between listed values. They changed only at listed values and agreed with the value at the left end.
- For 150 random pairs of three-block puzzles with the same fitting rows the Betti numbers agreed.
- For 40 random three-block puzzles the number of pieces agreed with a separate search by whole steps.
- At 400 random contacts of two convex polygons, more than a thousand random directions with turning that pass the test of Theorem 2 were followed from random nearby positions. The signed distance grew every time.
- No print has been made for this note.

## What came before

- [Baryshnikov, Bubenik and Kahle](https://arxiv.org/abs/1108.3061) prove the disc version, with balanced stress graphs as critical positions (Lemma 3.2, Corollary 3.4, Theorem 4.2).
- [Guddat, Jongen and Rückmann](https://doi.org/10.1017/S033427000000518X) prove for finitely many smooth inequalities that a compact solution set keeps its shape under all small changes exactly when one direction opens all active inequalities everywhere. There every inequality must hold. Here only one face of each pair must be open.
- [Jongen, Rückmann and Stein](https://doi.org/10.1023/A:1022650006477) treat such "one of several" conditions with smooth functions and prove a deformation theorem and a cell attachment theorem (abstract only). Theorem 1 is the same idea. What is added here is the contact form for solids that turn, where the distance is not a finite maximum of smooth functions, the explicit lists for sliding parts, and blocks and cubes.
- [Plachta](https://doi.org/10.2140/agt.2021.21.1445) finds the critical sizes of equal squares in a rectangle, which are row values (abstract and statements seen in an extract). Theorem 6 is the version for blocks of different sizes. No earlier statement of it was found.
- [Dover and Özaydin](https://arxiv.org/abs/1301.5693) show that restricted configuration spaces of points on a graph are isotopic as long as the vertex patterns of all cells stay the same.
- [Donev, Torquato, Stillinger and Connelly](https://arxiv.org/abs/cond-mat/0208502) test packings of hard spheres for jamming by a linear program.
- [plate_turns.md](plate_turns.md#small-clearances-with-independent-face-retreats) proves for the box of plates and rods, with free turns, that all small enough trims keep the shape from nominal size on. The theorem has no number. The results here go between two positive clearances and, for sliding, down to zero.
- [Davis](https://cs.nyu.edu/~ed1/papers/path.pdf) shows that some positive tolerance is always harmless, without a size (`kinematic_tolerance`).

## What is open

1. **A number for turning parts.** Theorem 3 says that the turning list is finite, but not how to compute it or how far the first value is from zero. [plate_turn_bounds.md](plate_turn_bounds.md) gives a number for one design, the box of plates and rods: trims below $1/(10^6L)$, with $L$ about the length of the longest part, never merge two routes. It does not exclude new ones. The order $1/L$ is right, because at a trim of $5/(8m+2)$ [a tilt](plate_turns.md#why-the-gap-must-depend-on-the-design) in a box with $m$ rods already joins two pieces or kills a loop. So no bound can depend on the number of parts alone, as it does for sliding in Theorem 7. Open: for loose bars in a tray such as Sliders, a bound in terms of length and number of parts below which the test of Theorem 2 never fails at small tilts. The straight trip to a whole arrangement, with all turns undone on the way, is a candidate for the opening direction. Whether it opens every contact is not known, because a tilted bar that slides far can press sideways.
2. **Which critical values really change the shape?** For Sliders this needs the attachment at the row of seven bars. The complex of Theorem 5 decides it in principle, but it is too large for 11 bars.
3. A second reading of Theorems 1, 2, 3 and 5.
