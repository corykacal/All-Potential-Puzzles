# One loose part can carry any pattern of loops and patches

**For every nonempty finite simplicial complex $K$ of dimension at most two there is one connected polyhedral body in one connected polyhedral room whose entire captive region strongly deformation retracts onto an embedded copy of $K$.** The earlier record for this guarantee was [four loose bodies](fewer_selectors.md). One is optimal for everything except a point, since a room without a loose body has a single pose. The body is rigid, finite and turns freely, and nothing touches anything.

The captive region is the set of all collision-free poses in a compact box of poses whose boundary poses all collide. No motion can leave the box, and no chamber inside it is ignored, reachable from setup or not.

The argument below is a complete paper proof. Its finite part, the list of contacts and the shape of the space they leave, was also checked in exact arithmetic on seven examples. There is no Lean proof, no size bound and no physical trial.

## Three rooms and a projective plane

Here is the puzzle in its smallest interesting case. A floor plan shows a hall with three rooms A, B and C along its top side. A point $X$ on the plan and a height $d$ from zero to one describe the play.

* At height zero $X$ may only trace the walls.
* To lift off, choose one of four pages: the hall alone, or the hall with the rooms AB, BC or AC. Strictly between the two heights $X$ still traces walls, and it must stay inside the union shown on the page.
* At height one $X$ moves freely in that whole union. To change the page, return to height zero.

Walk once around room A and come back. Can this trip be contracted to standing still, with its start fixed? Now walk around A twice. The page AB contracts the trip around A and then B, so $ab=1$. Likewise $bc=1$ and $ac=1$. Hence $a=c=b^{-1}$ and $a^2=1$. **One lap never contracts and two laps do.** The space of positions is the projective plane up to homotopy. The theorem builds such plans for every $K$, and makes $X$, $d$ and the page readings of one rigid body. This plan needs 172 pairs of opposing rods.

## One body read at distant places

Write a pose near setup as $\xi=(q,\omega)\in\mathbb R^6$ with translation $q=(x,y,d)$ and scaled rotation vector $\omega$. Contacts placed around the far point $Rs$ see, in the limit of large $R$, the displacement
$$L_s(\xi)=q+\omega\times s .$$
This is the finite lever model of the [surface note](../departure/surface_body.md#why-a-large-finite-lever-works). Put $X=(x,y)$ and $Y=(x+\omega_y,\,y-\omega_x)$. Then $(X,Y,d,\omega_z)$ are coordinates on pose space and
$$
L_{(0,0,c)}=\big((1-c)X+cY,\ d\big),\qquad
L_{(a,b,0)}=\big(x-b\,\omega_z,\ y+a\,\omega_z,\ d+\beta\cdot X-\beta\cdot Y\big),\quad \beta=(a,b).
$$

A **field** is a station $s$, an open convex polyhedron $O\subset\mathbb R^3$ and an escape direction $e\ne0$ with $O+[0,\infty)e\subset O$. It blocks $\xi$ when $L_s(\xi)\in O$.

**Hardware theorem.** Suppose finitely many fields leave a compact nonempty set $P$ of unblocked poses. Let $D$ be a box with $P$ in its interior. There are one connected polyhedral body and one connected polyhedral room, and a homeomorphism of $D$ fixing $\partial D$, which carries the interior of a PL regular neighborhood of $P$ onto the set of collision-free poses in $D$. No pose on $\partial D$ is collision-free.

The proof is given after the construction. So we only have to find fields with the right $P$. A [second reading](one_body_review.md) confirmed every step. The sizes of the windows and two smaller points follow its repairs.

**Cover lemma.** Let $V$ be an open union of cells of a finite arrangement of hyperplanes. For a cell $C\subset V$ take all points lying strictly on the same side as $C$ of every hyperplane that does not contain $C$. This set is open, convex and polyhedral. For $z$ in it and $p\in C$, all points of the segment from $p$ to $z$ except possibly $p$ lie in the cell of $z$. As $V$ is open it contains that cell. Hence these sets cover $V$ and stay in $V$.

## The floor plan

Let $S_1,\dots,S_m$ be subsets of $\{1,\dots,n\}$, and $S_0=\varnothing$. They say which rooms belong to which page. We build the space for these lists, and choose the lists at the end.

Room $p$ uses the interval $I_p=[a_p,a_p+m+1]$ with $a_p=1+(p-1)(m+2)$. Let $F$ be the piecewise linear function with
$$F(a_p+i)=-i(i-1)\quad(0\le i\le m+1),\qquad F(0)=F(x_1)=0,\quad x_1=1+n(m+2),$$
linear between these values. On step $i$ of room $p$, where $a_p+i\le x\le a_p+i+1$, its slope is $-2i$. The hall and the rooms are
$$T_0=\{0\le x\le x_1,\ -m(m+1)-2\le y\le F(x)\},\qquad T_p=\{x\in I_p,\ F(x)\le y\le1\}.$$
Each room meets the hall exactly in the arc $w_p$, the graph of $F$ over $I_p$, and the rooms are disjoint. Let $T$ be the union of all tiles and $G$ the union of their boundaries, the walls. The union $\Omega_j$ of $T_0$ and the rooms in $S_j$ is a closed polygonal disc.

Pages are directions in the $Y$ plane. Put
$$b_j=(j,1-j^2),\qquad \nu_j=(2j,1),\qquad \nu_j\cdot b_k=1+j^2-(k-j)^2 .$$
So $b_j$ is the strict maximum of $\nu_j$ among all $b_k$. Also $\nu_j$ is a normal of step $j$ of every arc $w_p$, pointing from the hall into the room.

## Five groups of contacts

Each group forbids an open set, which is a finite union of fields.

1. **Tie**, at $(2,0,0)$. The second reading $y+2\omega_z$ must be zero. Two half spaces with opposite escapes forbid the rest. From now on $\omega_z=-y/2$.
2. **Pages**, at $(0,0,1)$. The reading $(Y,d)$ must lie on one of the segments from $0$ to $(b_j,1)$. Forbid $d<0$ and $d>1$, and forbid $\phi\cdot Y>Md$ for $\phi=(1,0),(-1,1),(-1,-1)$ with $M>\max_j\phi\cdot b_j$, escaping along $(\phi,0)$. These clear everything at $d=0$ except $Y=0$. Cover the plane without the points $b_j$ by open convex sets $U$. For the cover lemma, add lines to the arrangement so that every $b_j$ is one of its corners. Forbid $\{d>0,\ Y/d\in U\}$, escaping along $(u,1)$ with $u\in U$.
3. **Floor**, at $0$. The reading $(X,d)$ must satisfy $X\in T$, and $X\in G$ when $d<1$. Forbid $\{X\in U\}$ for $U$ in a cover of the plane outside $T$, and $\{X\in U,\ d<1\}$ for $U$ in a cover of the open tiles. All escape along decreasing $d$.
4. **Discs**, at $(\beta_j,0)$ with $\beta_j=\nu_j/(j^2+\tfrac12)$, for $j=0,\dots,m$. Put $h=d-\beta_j\cdot Y$. With the tie, $(X,h)$ is an invertible linear function of this reading, because $1-j/(j^2+\tfrac12)>0$. Forbid $\{X\in U,\ h<0\}$ for $U$ in a cover of the plane outside $\Omega_j$, escaping along decreasing $h$ at constant $X$. On page $k$ we have $Y=d\,b_k$, so $h=d(1-\beta_j\cdot b_k)$. This is negative for $k=j$, $d>0$, since $\beta_j\cdot b_j=(1+j^2)/(j^2+\tfrac12)>1$. It is nonnegative for $k\ne j$, since then $\beta_j\cdot b_k\le j^2/(j^2+\tfrac12)$. Hence this test acts only on page $j$, and there it requires $X\in\Omega_j$ whenever $d>0$.

The first four groups leave exactly the tied poses with $Y=d\,b_j$, $0\le d\le1$, in
$$
P_1=G\times0\ \cup\ \bigcup_{j=0}^m\Big((G\cap\Omega_j)\times[0,1]\ \cup\ \Omega_j\times1\Big)\quad\text{(page $j$ in the bracket)}.
$$
This is the three-room puzzle, except that the shared walls between the hall and an open room still rise through the page. They would let the loop around each single room contract under the lid of its own tile, which is the wrong space. The last group opens these walls.

5. **Windows**, one for each $j\ge1$ and $p\in S_j$. Let $X^*=(a_p+j+\tfrac12,-j^2)$ be the midpoint of step $j$ of $w_p$. Put $E=8(m+1)^2$, $\mu=\eta=1/E$, $r=1/(32(m+1)^3)$ and $\tau=\eta\,\nu_j$ and use the station $(0,0,\mu/(\mu-1))$, whose reading is $((X-\mu Y)/(1-\mu),\,d)$. With $Z=X-\mu Y$ forbid
$$d<\tfrac12+r,\qquad \big\|Z-X^*+\tfrac{\mu}{2}b_j-(d-\tfrac12)(\tau-\mu b_j)\big\|_\infty<r .$$
The escape is decreasing $d$ with $Z$ moving by $-(\tau-\mu b_j)$ per unit. On page $k$ at height $d$ this blocks the points
$$X=X^*-(\tfrac12-d)\tau+\mu d\,(b_k-b_j)+\epsilon,\qquad \|\epsilon\|_\infty<r .$$
Here $|X-X^*|$ is at most $\tfrac18$ in each coordinate. Put $q=4(m+1)$, so that $rE=1/q$. Since $\nu_j\cdot(b_k-b_j)=-(k-j)^2$ and $|\nu_j|^2=4j^2+1$,
$$E\,\nu_j\cdot(X-X^*)=2jA_1+A_2-d(k-j)^2+(d-\tfrac12)(4j^2+1),\qquad |A_1|,|A_2|<\tfrac1q ,$$
where $(A_1,A_2)=E\epsilon$. For $k\ne j$ and $0\le d<\tfrac12+r$ the last two terms are at most $-\tfrac12+r(4j^2+1)<-\tfrac12+\tfrac1{8(m+1)}$, and the first two are below $(2j+1)/q\le\tfrac12-\tfrac1{4(m+1)}$. So the sum is below $-\tfrac1{8(m+1)}$. Then $X$ lies in the **open hall**. Poses there at height below one are already forbidden, so nothing is lost on page $k$. On page $j$ itself, $X$ lies on a wall only if it lies on step $j$ of $w_p$. Then the left side is zero and $|d-\tfrac12|<(2j+1)/(q(4j^2+1))<\tfrac12$. So the blocked part of the wall $w_p\times(0,1)$ of page $j$ is a relatively open convex set containing $(X^*,\tfrac12)$, and its closure is inside the open wall. **Each window removes one open disc from its own wall and nothing else.**

The choice of pages matters here. A window has to slip out through the hall on all other pages at once, and the strict maximum of $\nu_j$ at $b_j$ is what allows this.

## The shape of what remains

Let $P$ be $P_1$ without the open discs. It is a compact polyhedron. A wall $w_p\times[0,1]$ of page $j$ with $p\in S_j$ meets the rest of $P$ in its four sides only, and it has a hole. It collapses onto its sides. After all these collapses page $j$ consists of a ring $\partial\Omega_j\times[0,1]$ and the lid $\Omega_j\times1$. This is a disc $D_j$ attached to the floor along the simple closed curve $\partial\Omega_j$. So $P$ collapses onto
$$P^0=G\cup D_0\cup D_1\cup\dots\cup D_m .$$
Contract $D_0$, which is attached along $\partial T_0$. Each outer arc of a room becomes one circle $x_p$, oriented from left to right. The curve $\partial\Omega_j$ follows $\partial T_0$ with $w_p$ replaced by the outer arc for $p\in S_j$. Hence $P^0$ is homotopy equivalent to the presentation complex of
$$\Big\langle x_1,\dots,x_n\ \Big|\ \prod_{p\in S_j}x_p\ \ (j=1,\dots,m)\Big\rangle,$$
products taken in increasing order.

**Every connected $K$ occurs.** Contracting a spanning tree of $K$ leaves a presentation complex with generators $g_1,\dots,g_s$ and some words as relators, possibly empty ones. Use rooms $g_i^+,g_i^-$ for each generator, followed by one room $y$ for each letter of each word. Take these lists:

* $\{g_i^+,g_i^-\}$ for each $i$,
* $\{g_i^-,y\}$ for a letter $g_i$ and $\{g_i^+,y\}$ for a letter $g_i^{-1}$,
* all letter rooms of a word, for each word.

Let $A$ consist of the circles and the discs of the first two kinds. Each $y$ lies on one disc of $A$, so that pair collapses. Then each $g_i^-$ lies on one disc, which collapses too. The resulting retraction of $A$ onto the circles $g_i^+$ sends $y$ to its letter. Attaching the remaining discs along homotopic maps gives the same homotopy type, which is the original presentation complex.

**Disconnected $K$.** Put one floor plan per component side by side. Number all pages in one common list, and let every component own its pages including one with the empty list. Page $0$ belongs to one component and has the empty list, since windows are made for $j\ge1$ only. Use different page points for all pages of all components, and use steps $0,\dots,m$ for the common $m$ in all rooms. The disc test of a page excludes the other plans, and windows still slip out through their own hall. So $P$ is the disjoint union of the separate spaces.

**End of the proof.** The captive region is homeomorphic to the interior of a regular neighborhood $N$ of $P$ in $\mathbb R^6$. The inclusion of $P$ is a homotopy equivalence. Compose it with a homotopy equivalence $K\to P$. Since $2\cdot2<6$, this map into the open manifold is homotopic to a PL embedding by general position. Its image $K'$ is a copy of $K$ whose inclusion is a homotopy equivalence. A subcomplex has the homotopy extension property, so $K'$ is a strong deformation retract.

## Proof of the hardware theorem

**Rods.** Choose a cube $W$ with $L_s(D)$ in its interior for every station. For field $i$ put $Q_i=\overline{O_i\cap W}$, omitting empty cases. Choose a rational vertical direction parallel to no $e_i$ which projects distinct stations to distinct points. Scale $e_i$ to horizontal sup norm one. In each field the room contains the rod $C_i=Q_i/2+[0,10B]e_i$ and the body contains $-C_i$, measured from a common field origin. At relative displacement $v$ their interiors meet exactly when $v$ lies in the interior of $2C_i=Q_i+[0,20B]e_i$. This set lies in $\overline{O_i}$ and contains $Q_i$. So for $v$ inside $W$ the rods overlap exactly when $v\in O_i$.

**Assembly.** This is the [opposed rod layout](exact_rods.md#joining-the-contacts) with one group of fields per station. Field origins are $Rs_i+a_i$ with $a_i$ on a horizontal row at spacing $100B$ in each group. Each rod is attached over its last part, with parameter in $[9B,10B]$, by a vertical piece to a local slab at height $-H$ for the body and $+H$ for the room, with $H>10B\max|e_z|+10B$. In the signed coordinate where $e_i$ has component one, attachments of the room lie beyond $8B$ and the body's rod below $B/2$, and symmetrically. From the local slabs columns go straight down, or up, to one common slab for the body at height $R(h_{\min}-1)$ and one for the room at $R(h_{\max}+1)$, where $h$ runs over the station heights. A closed box with distant sides and floor joins the upper slab. Divided by $R$, all points of the body stay within $O(1/R)$ of a fixed compact set $S$. Choose $B$ larger than all patch radii and larger than $1+\max\|q+\omega\times s\|_\infty$ over $D\times S$. Then choose $R$. Every point of the body moves by less than $B$ throughout $D$, and different groups are farther apart than any multiple of $B$ we need. So only the two rods of the same field can meet.

**Trim.** Write $C_i=c_i+K_i$ with $0$ in the interior of $K_i$, and shrink each rod by the factor $1-t$ about $c_i$ or $-c_i$. Attachments stay. Let the pose $(q,\omega)\in D$ have rotation $U_R=(I+[\omega]_\times/2R)(I-[\omega]_\times/2R)^{-1}$. The displacement of field $i$ is $\delta_i=q+(U_R-I)(Rs_i+a_i)$, which tends to $L_{s_i}$ in $C^1$ on $D$. The trimmed rods meet exactly when $\delta_i-(I+U_R)c_i\in(1-t)(K_i+U_RK_i)$. With support functions $h_i$ of $K_i$ and
$$
f_{i,n,R}=1-\frac{n\cdot(\delta_i-(I+U_R)c_i)}{h_i(n)+h_i(U_R^Tn)},\qquad
F_R=\max\Big(0,\max_i\min_{|n|=1}f_{i,n,R}\Big),
$$
a pose in $D$ is collision-free exactly when $F_R<t$. In the limit $R=\infty$ the function $F_\infty$ is PL, and it vanishes exactly on $P$. All differences $f_{i,n,R}-f_{i,n,\infty}$ have sup norm and Lipschitz constant $O(1/R)$, uniformly in $n$.

**Stability.** Triangulate $D$ so that $F_\infty$ and each $g_i=\min_nf_{i,n,\infty}$ are affine on simplices. Fix $t>0$ below every positive vertex value of $F_\infty$, below its minimum on $\partial D$, and small enough for the joints. Then $\{F_\infty\le t\}$ is a PL regular neighborhood of $P$ with interior $\{F_\infty<t\}$. In each simplex the segments joining the face where $F_\infty=0$ to the opposite face fill the band around level $t$. Parametrize them by the value of $F_\infty$. Their velocities are bounded and depend continuously on the segment.

On a thin enough band and for all large $R$, $F_R$ increases along these segments with slope at least $\tfrac12$. Otherwise there are $R\to\infty$ and points $s_1<s_2$ of segments, both values tending to $t$, where the increase is smaller. Let $i$ attain the maximum at $s_1$ and let $n$ attain the minimum for this $i$ at $s_2$. The increase of $F_R$ is at least that of $f_{i,n,R}$. Pass to a limit segment, field and normal. There $g_i\le F_\infty$ are affine and agree at level $t$, an interior point of the segment, so they agree along it. Also $f_{i,n,\infty}\ge g_i$ is affine and agrees at the same point, so its slope is one. Slopes depend continuously on the normal and the segment, and the error has Lipschitz constant $O(1/R)$. So the difference quotients tend to one, a contradiction.

Hence each segment crosses $F_R=t$ once, at a level depending continuously on the segment and close to $t$. Slide level $t$ to it inside each segment and fix the ends of the band and everything outside. Uniform convergence gives the correct side off the band. This is the required homeomorphism, and $F_R>t$ on $\partial D$. $\square$

If touching is allowed the region is $\{F_R\le t\}$, the closed neighborhood, and the same conclusion holds.

## Consequences

* **Every finitely presented group is the group of closed motions of one loose body**, based at a pose and up to deformation through collision-free motions.
* **One fixed body in one fixed room has an undecidable loop question.** Take a presentation with unsolvable word problem. Each generator is a fixed rational polygonal motion. A supplied product of these motions contracts exactly when the word is trivial. This improves the [four-mover version](four_bodies.md#one-fixed-four-mover-loop-problem).
* No algorithm decides from the shapes and a setup pose whether every closed motion of one captive body contracts. The construction is computable, because for given rational $R$ and $t$ the slope condition is a first-order statement about real numbers, so a search for a valid $R$ stops. Triviality of a presented group is undecidable.
* For graphs one body was [already known](../departure/surface_min.md#putting-a-graph-on-one-part), with the exact graph at zero clearance.

## Reproduce

Run **python -B lab/test_one_body.py** for the [exact checker](../../lab/test_one_body.py) and its [constructor](../../lab/one_body.py). It uses only rational arithmetic and takes about fifteen seconds. It confirms the following.

* The covers of the plane outside $T$, outside every $\Omega_j$, off the walls and off the points $b_j$ are exact. One point of every vertex, edge and face of the line arrangement is tested, so this is a proof for the listed plans.
* On three plans every field misses every cell of $P_1$, except that each window meets exactly its own wall, with closure strictly inside it.
* The remaining space collapses onto $P^0$. Reading a presentation back from it gives the trivial group for the sphere and the dunce hat, order two for the three-room plan and for the word $aa$, order six for the symmetric group, and one commutator for the torus.
* With true rotation matrices at lever arm $10^{12}$ and trim $10^{-4}$, every tested pair of rods is separated by a plane at sampled legal poses. At sampled illegal poses some pair has an explicit common point.

| Input | Pages | Rooms | Pairs of rods |
|---|---:|---:|---:|
| sphere | 2 | 0 | 30 |
| circle and sphere at one point | 3 | 2 | 102 |
| three rooms, projective plane | 4 | 3 | 172 |
| word $aa$, projective plane | 5 | 4 | 302 |
| word $aa\bar a$, dunce hat | 6 | 5 | 480 |
| word $ab\bar a\bar b$, torus | 8 | 8 | 1,246 |

The number of pairs is at most a constant times the cube of the size of the presentation, because each of the $m+1$ disc tests needs a number of convex sets proportional to the $n(m+2)+1$ steps of the plan.

## Limits and sources

The construction controls homotopy type and the whole captive region. It does not make the zero-clearance set equal to $K$, which would be a stronger demand. It gives no continuous reading of $K$ with prescribed timing, which [surfaces](../departure/surface_twist.md) do have. It gives no bound on lever arm, trim or printing tolerance. A [second note](one_body_three.md) shows that one body serves every polyhedron in four-dimensional space and cannot serve every complex of dimension four. Whether one body serves every complex of dimension three is open.

Jürgen Sellen, *On the topological structure of configuration spaces* ([1993](https://doi.org/10.1007/3-540-57322-4_3), [1997](https://doi.org/10.1023/A:1018963923924)), shows that every finitely presented group is the fundamental group of the configuration space of a plane scene of rigid, independently movable objects. This is the closest earlier theorem we found. Only the abstracts were read, and they do not say how many objects move. Configuration spaces of planar linkages are known to be universal in several senses, see [Kapovich and Millson](https://arxiv.org/abs/math/9803150), but a linkage has many joints while the number of parts is the whole point here. Recent work on [translating boxes among obstacles](https://arxiv.org/abs/2510.22386v1) bounds the complexity of a free space and does not allow rotation. Both were found by search, and only their abstracts were used. We did not find this one-body theorem in a targeted search and make no priority claim.
