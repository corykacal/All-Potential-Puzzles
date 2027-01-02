# One loose part carries every shape of dimension three with a free group of loops

**For every finite connected complex $K$ of dimension at most three whose fundamental group is free there is one connected polyhedral body in one connected polyhedral room whose entire captive region is homotopy equivalent to $K$.** This includes every simply connected complex, and among them the suspension of the projective plane. That suspension does not fit into four-dimensional space, so the [earlier construction](one_body_three.md) could not reach it. Here it takes 98 contacts.

A simpler case is easier to picture. **For every finite connected complex $L$ of dimension at most two, one body has an entire captive region homotopy equivalent to the suspension of $L$.** The simply connected complexes of dimension at most three are exactly these, up to homotopy.

All are written proofs. The contact lists of three examples were checked in exact arithmetic, together with the homology of the free set. Whether one body serves every three-dimensional complex stays open. The next test is the projective space $\mathbb{RP}^3$, which does not fit into four-space either (see the end).

## Try it: a wire that hides nothing

Bend a closed wire so that it climbs twice around a vertical shaft in square steps and returns outside. In small cubes, start at the corner $(0,0,0)$ and walk around the corners $(1,0),(1,1),(0,1),(0,0)$, one level up after every side. After eight sides walk to $(0,-1),(-1,-1),(-1,-2)$ on the top level, straight down, and back the same way on the lowest level. Doubled in size, so that neighboring strands keep a gap, this is a ring of 56 cubes in a box of $5\times7\times15$.

Look for an empty place that is hidden. There is none. **Through every empty place of the box passes a straight empty line along one of the three axes.** So rods along three directions can forbid everything except the wire. The wire winds twice around the shaft. Take the box without the shaft and glue a disc to the wire. A loop around the shaft does not contract, but a loop that goes around twice does. This is the projective plane up to homotopy, and the body below carries its suspension.

## What one station reads

As in [the first note](one_body.md#one-body-read-at-distant-places) a pose near setup is $\xi=(q,\omega)\in\mathbb R^6$ and a contact far away at $Rs$ reads $q+\omega\times s$. A **field** is an open convex polyhedron of readings at one station that is open toward one side. It blocks the poses whose reading lies in it. The hardware theorem of that note says: if finitely many fields leave a compact nonempty set $P$ of poses, then one connected body in one connected room has an entire captive region homeomorphic to the interior of a regular neighborhood of $P$ in $\mathbb R^6$. So it is enough to find fields that leave a $P$ of the right homotopy type.

Write $q=(X,d)$ with $X=(x_1,x_2)$, and $Y=(x_1+\omega_y,\,x_2-\omega_x)$. Put $W=(x_1,x_2,\omega_z)\in\mathbb R^3$. Then $(Y,d,W)$ are coordinates on pose space. Station $(0,0,1)$ reads $(Y,d)$.

**Reading lemma.** For $\beta\in\mathbb R^2$ the reading at station $(\beta_1,\beta_2,0)$ is an invertible linear function of
$$\pi_\beta(W)=(x_1-\beta_2\omega_z,\ x_2+\beta_1\omega_z)\qquad\text{and}\qquad d-\beta\cdot Y .$$

*Proof.* The reading is $(\pi_\beta(W),\ d+\beta\cdot X-\beta\cdot Y)$, and $\beta\cdot X=\beta\cdot\pi_\beta(W)$. $\square$

The map $\pi_\beta$ forgets the direction $n_\beta=(\beta_2,-\beta_1,1)$. Call $\pi_\beta^{-1}(U)$ with $U$ open, convex and polygonal a **rod** of slope $\beta$. So for every rod $Z$ of slope $\beta$ and every number $c$ the set
$$\{\,W\in Z,\ \ d<\beta\cdot Y+c\,\}\tag{1}$$
is a field. It escapes by lowering $d$. If $U$ is a half plane, $\{W\in Z\}$ alone is a field too.

Here is the gain over the earlier note. There $\omega_z$ was tied to $x_2$, which left the plane $X$. Now the whole three-dimensional space of $W$ can be carved, and a test can be limited to a small region of $Y$.

## The pyramid and its caps

Let $B=[-1,1]^2$ and $\lambda(Y)=\max(|y_1|,|y_2|)$. Forbid $d<\pm y_1$ and $d<\pm y_2$ by four half spaces that escape downward, forbid $\{d>\lambda(Y)\}$, which is convex and escapes upward, and forbid $d>1$. These six fields leave exactly $d=\lambda(Y)$, $Y\in B$.

On this surface the condition $d<\beta\cdot Y+c$ of (1) becomes $Y\in\{\lambda(Y)<\beta\cdot Y+c\}$. This **cap** is convex, and it contains the centre $0$ when $c>0$.

* **Small caps.** Let $|\beta_1|+|\beta_2|\le\frac12$ and $c=\frac14$. On $\partial B$ we have $\lambda=1>\frac34\ge\beta\cdot Y+c$. So the cap lies in the open square.
* **The large cap.** Let $\beta=(0,-\frac12)$ and $c=\frac34$. On $\partial B$ it contains exactly the points with $y_2<-\frac12$. They form an open arc $I$ around the bottom side. Let $J=\partial B\setminus I$ be the closed arc that remains.

## The free set

Let $\Delta\subset\mathbb R^3$ be a box in the axes $n_{(1/2,0)},\,n_{(-1/2,0)},\,n_{(0,-1/2)}$. Each of its faces contains one of these directions, so six half spaces force $W\in\Delta$. We use three kinds of rods.

* **Pillars** $G_1,\dots,G_g$ of slope $(0,-\frac12)$. They are forbidden for every $Y$. Put $F_2=\Delta\setminus\bigcup G_m$.
* **Tunnels** $A_1,\dots,A_r$ of slope $(0,-\frac12)$, forbidden over the large cap. Put $F_0=F_2\setminus\bigcup A_j$.
* **Rods** $Z_1,\dots,Z_k$ with slopes $|\beta_1|+|\beta_2|\le\frac12$, each forbidden over a small cap. Put $F_1=F_2\setminus\bigcup Z_i$.

A pillar is the field $\{W\in G\}$ alone. It is open toward every direction in which its cross section is not involved, for instance downward. The others are fields of the form (1). Suppose $\varnothing\ne F_1\subset F_0$.

**Theorem 1.** The inclusion of
$$P_0=(B\times F_1)\ \cup\ (\partial B\times F_0)\ \cup\ (J\times F_2)$$
into the free set $P$ is a homotopy equivalence. Without pillars $P$ is homotopy equivalent to the suspension of $F_0\cup\operatorname{cone}(F_1)$.

*Proof.* Cut $\Delta$ into finitely many convex cells by the side planes of all rods. Each rod is then a union of open cells. For an open cell $\kappa$ let $T(\kappa)\subset B$ be the set of $Y$ that are allowed over $\kappa$, that is $B$ without the caps of the rods that contain $\kappa$. Rods are open, so a rod that contains a face of $\kappa$ contains $\kappa$. Hence $T(\kappa)\subset T(\kappa')$ for every face $\kappa'$ of $\kappa$, and $P=\bigcup\kappa\times T(\kappa)$ is a compact polyhedron. Over a cell inside a pillar nothing is allowed. For the others there are three cases.

* $\kappa\subset F_1$. No rod $Z_i$ contains $\kappa$, and no tunnel does because $F_1\subset F_0$. So $T(\kappa)=B$. Put $T_0(\kappa)=B$.
* $\kappa\subset F_0$ but $\kappa\not\subset F_1$. Only small caps are removed, and at least one. They are convex, contain the centre and lie in the open square. Every ray from the centre leaves their union once. So $T(\kappa)$ deforms along the rays onto $T_0(\kappa)=\partial B$.
* $\kappa$ lies in a tunnel and in no pillar. Now the large cap is removed too. Rays that end in $I$ lie in it completely. The other rays leave the removed set once. So $T(\kappa)$ deforms along the rays onto $T_0(\kappa)=J$.

Again $T_0(\kappa)\subset T_0(\kappa')$ for faces, because $F_0$ and $F_1$ are closed. Let $P_0=\bigcup\kappa\times T_0(\kappa)$. Both $P$ and $P_0$ are built by dimension: for each $k$-cell $\kappa$ glue $\bar\kappa\times T(\kappa)$, or $\bar\kappa\times T_0(\kappa)$, along $\partial\kappa\times T(\kappa)$, or $\partial\kappa\times T_0(\kappa)$. Each inclusion $T_0(\kappa)\subset T(\kappa)$ is a homotopy equivalence, so by the gluing lemma and induction on $k$ the inclusion $P_0\subset P$ is one as well. This proves the first claim, since $P_0$ is the set of the theorem.

Now let there be no pillars, so $F_2=\Delta$. The part $J\times\Delta$ is contractible, so $P_0$ is homotopy equivalent to $P_0/(J\times\Delta)$. Choose a homeomorphism $B\cong\bar I\times[0,1]$ which carries $\bar I$ to $\bar I\times0$ and $J$ to the rest of the boundary. Then $P_0/(J\times\Delta)$ is
$$\bar I\times\big(F_0\times0\ \cup\ F_1\times[0,1]\big)\quad\text{with}\quad \partial\bar I\times(\dots)\ \text{and}\ \bar I\times F_1\times1\ \text{collapsed to one point}.$$
This is the reduced suspension of $F_0\cup\operatorname{cone}(F_1)$ with the tip of the cone as base point. For a finite complex it is homotopy equivalent to the suspension. $\square$

## Seeing past a curve

**Lemma 2.** Let $F\subset\mathbb R^3$ be a union of $m$ segments or points, and let no segment lie in a plane $x_1=\text{const}$. Take $m+1$ different numbers $s$ and the slopes $\beta=(s,0)$ with directions $n=(0,-s,1)$. Then through every point $W\notin F$ passes a line in one of these directions that misses $F$.

*Proof.* All these lines lie in the plane $E$ through $W$ with constant $x_1$. This plane meets each segment in at most one point. So $F\cap E$ has at most $m$ points. The $m+1$ lines share only $W$, which is not in $F$. So one of them contains no point of $F$. $\square$

For each of these slopes the plane without the shadow $\pi_\beta(F)$ is an open union of cells of a line arrangement, and by the [cover lemma](one_body.md#one-body-read-at-distant-places) it is a finite union of open convex polygonal sets. So finitely many rods of slopes $(s,0)$, $|s|\le\frac12$, have a union that is exactly the complement of $F$.

**Theorem 3.** Let $L$ be a finite connected complex of dimension at most two. Finitely many fields leave a compact set of poses that is homotopy equivalent to the suspension of $L$. So one connected body in one connected room has an entire captive region of this homotopy type.

*Proof.* Up to homotopy $L$ has one vertex, $r$ circles and $l$ discs glued along words $w_1,\dots,w_l$ in the circles. Use no pillars. Let the tunnels $A_1,\dots,A_r$ have small disjoint square cross sections inside the shadow of $\Delta$. Then $F_0$ is a parallelogram with $r$ square holes times an interval, and it is homotopy equivalent to a wedge of $r$ circles. Map a wedge of $l$ circles to the interior of $F_0$ so that the $i$-th circle runs through the word $w_i$. For $l=0$ take one point. The interior of $F_0$ is a manifold of dimension three, so by general position the map is homotopic to a piecewise linear embedding. After a small change no segment of the image $F_1$ lies in a plane $x_1=\text{const}$. The space $F_0\cup\operatorname{cone}(F_1)$ is the mapping cone. It has one disc for each circle, glued along $w_i$, and one free arc from the base point to the tip. So it is homotopy equivalent to $L$. By Lemma 2 finitely many rods leave exactly $F_1$. Apply Theorem 1 and the hardware theorem. $\square$

**Corollary 4.** Every simply connected finite complex $K$ of dimension at most three occurs.

*Proof.* By the minimal cell structure of a simply connected complex (Hatcher, *Algebraic Topology*, Proposition 4C.1) $K$ is homotopy equivalent to a wedge of two-spheres with three-cells attached, where each three-cell is attached to one sphere with some degree $n\ge2$ or trivially, and each sphere carries at most one three-cell of the first kind. Here we use that $\pi_2$ of the wedge is its second homology. So $K$ is a wedge of spheres $S^2$ and $S^3$, which are the suspensions of $S^1$ and $S^2$, and of suspensions of a circle with a disc glued on $n$ times. A wedge of suspensions of connected complexes is homotopy equivalent to the suspension of their wedge. Use Theorem 3. $\square$

Conversely the suspension of a connected complex is simply connected.

## Free groups

**Theorem 5.** Every finite connected complex $K$ of dimension at most three with a free fundamental group occurs.

*Proof.* Let $F=\pi_1(K)$ be free on $x_1,\dots,x_g$. The two-skeleton of $K$ has the same group. By a theorem of Wall a finite complex of dimension two with free fundamental group is homotopy equivalent to a wedge of circles and two-spheres. So up to homotopy
$$K=\Big(\bigvee_{m\le g}S^1_m\vee\bigvee_{j\le r}S^2_j\Big)\cup e^3_1\cup\dots\cup e^3_l ,$$
and $e^3_i$ is attached by an element $\sum_j\mu_{ij}[S^2_j]$ of $\pi_2=\mathbb Z[F]^r$.

*The contacts.* Take $g$ pillars and $r$ tunnels with disjoint square cross sections. Then $F_2$ and $F_0$ are homotopy equivalent to wedges of circles $x_1,\dots,x_g$ and $x_1,\dots,x_g,a_1,\dots,a_r$, and the inclusion $F_0\subset F_2$ sends $x_m$ to $x_m$ and contracts each $a_j$. Write $\mu_{ij}$ as a sum of signed group elements and choose a word
$$v_i=\prod_k u_k\,a_{j_k}^{\varepsilon_k}\,u_k^{-1},\qquad u_k\in F,\ \varepsilon_k=\pm1,\qquad \mu_{ij}=\sum_{k:\,j_k=j}\varepsilon_k u_k .$$
Let $F_1$ be an embedded wedge of $g+l$ circles in the interior of $F_0$ that run through the words $x_1,\dots,x_g,v_1,\dots,v_l$, in the position required by Lemma 2. As before finitely many rods leave exactly $F_1$.

*The shape.* By Theorem 1 we may look at $P_0$. It arises from $J\times F_2$ by gluing on $\bar I\times F_0$ along $\partial\bar I\times F_0$ and then $B\times F_1$ along $\partial B\times F_1$. By the gluing lemma we may replace $F_2,F_0,F_1$ by wedges of circles $R_2,R_0,R_1$ with base point $v$, and the inclusions by the based maps $R_1\to R_0\to R_2$ given by the words and by $a_j\mapsto v$. Now shrink $J\times R_2$ to $R_2$ along $J$, and the disc $B\times v$ to a point. Both steps keep the homotopy type. What remains has these cells.

* The circles $x_1,\dots,x_g$ of $R_2$.
* One two-cell $E_y=I\times y$ for each circle $y$ of $R_0$. Its two ends are the image of $y$ in $R_2$, and $I\times v$ is a point. So its boundary is $x_mx_m^{-1}$ for $y=x_m$ and trivial for $y=a_j$. In each case it is a two-sphere up to homotopy, and $\pi_2$ of the two-skeleton is the free $\mathbb Z[F]$-module on all $E_y$.
* One three-cell $B\times z$ for each circle $z$ of $R_1$. Over $J$ its boundary is pressed into the circles. Over $I$ it runs through $I\times(\text{word of }z)$. In the universal cover a letter $y^{\varepsilon}$ of the word is passed at the place given by the image in $F$ of the letters before it, with $y^{-1}$ included if $\varepsilon=-1$. So the word contributes $\varepsilon$ times this group element times $E_y$.

For the word $x_m$ this gives $E_{x_m}$. So this three-cell cancels the sphere $E_{x_m}$, and we may put $E_{x_m}=0$ in all other attaching maps. In $v_i$ every $a_j$ and every complete factor becomes trivial in $F$. So the letter $a_{j_k}^{\varepsilon_k}$ contributes $\varepsilon_ku_kE_{a_{j_k}}$, and the three-cell of $v_i$ is attached by $\sum_j\mu_{ij}E_{a_j}$. This is $K$. Apply the hardware theorem. $\square$

For $g=0$ this proves Corollary 4 once more.

**Examples with loops.** Glue a three-cell to $S^1\vee S^2$ by the element $2-x$, where $x$ is the loop. Around the loop the sphere is doubled, so the second homology of the universal cover is the group of all fractions whose denominators are powers of two. One body carries this space. It is also one of the smallest cases in which the second homotopy group is not finitely generated as a group and not free.

## The explicit list for the projective plane

In the program the rods run along the three axes of $\Delta$, and $F_1$ is the ring of cubes from the first section. Every empty cell of the cubical lattice lies on an empty line, so three slopes are enough. A planar cell that is not in the shadow gives the rod over its open star. Only minimal free cells are needed. The list has 6 contacts for the pyramid, 6 for the box, 1 for the tunnel and 85 for the wire, together **98**. With $n$ turns it has $22+38n$ contacts and leaves the suspension of a circle with a disc glued on $n$ times.

## Two limits of the method

**The box over the boundary is essential.** One might hope to use only graphs over each $Y$. Let $\Gamma$ be a finite graph, $B$ a planar polygon and $Q\subset B\times\Gamma$ a closed subcomplex. Then $H_2(Q)$ has no torsion. Indeed $Q$ consists of planar sets $Q_v$ over the vertices and $Q_e\times[0,1]$ over the edges of $\Gamma$. Planar compact polyhedra have no second homology and free first homology. So the Mayer–Vietoris sequence identifies $H_2(Q)$ with the kernel of $\bigoplus_eH_1(Q_e)\to\bigoplus_vH_1(Q_v)$, a subgroup of a free group. The suspension of the projective plane has $H_2=\mathbb Z/2$.

**The method lives in five dimensions.** All free poses lie on the surface $d=\lambda(Y)$, a part of a five-dimensional space. The product of three figure eights needs [all six](one_body_three.md#all-six-dimensions-and-dimension-four). One body carries it by three separate plane tests. We do not know a construction that contains both.

## What remains open

Complexes of dimension three whose fundamental group is not free are covered only if they fit into $\mathbb R^4$ up to homotopy or come from special constructions. The projective space $\mathbb{RP}^3$ is a good next case, because it is not covered by either note.

*$\mathbb{RP}^3$ is not homotopy equivalent to a compact polyhedron in $\mathbb R^4$.* Suppose it were. Let $N\subset S^4$ be a regular neighborhood. Alexander duality gives $\tilde H_0(S^4\setminus N)\cong H^3(N)=\mathbb Z$, so there are two complementary pieces $U$ and $V$. It also gives $H_1(U)\oplus H_1(V)\cong H^2(N)=\mathbb Z/2$ and $H_2(U)\oplus H_2(V)\cong H^1(N)=0$. Let $V$ be the piece with $H_1(V)=0$. Then $V$ has the homology of a point, and its boundary $M$ is a homology sphere. The sequence of the pair $(N,\partial N)$ with $H_3(N,\partial N)\cong H^1(N)=0$ shows that $H_3(\partial N)\to H_3(N)=\mathbb Z$ is onto. The two boundary components have opposite images, so $M\to N$ has degree one. But the generator $x\in H^1(N;\mathbb Z/2)$ has $x^3\ne0$, while $H^1(M;\mathbb Z/2)=0$. This is a contradiction. $\square$

By [Wall](https://www.ams.org/bull/1965-71-03/S0002-9904-1965-11332-5/) every closed three-manifold embeds in $\mathbb R^5$, so $\mathbb{RP}^3$ has room on the surface $d=\lambda(Y)$. A natural aim is every compact polyhedron of dimension at most three in $\mathbb R^5$. A convex surface with many corners offers caps with an open set of slopes at each corner. Over a general $Y$ the fiber of such a polyhedron is a graph, which Lemma 2 can leave. What is missing is the control of the homotopy type where the graph changes, because there a fiber has to contain filled loops and these can hide points.

## Reproduce

Run **python -B lab/test_one_body_solid.py** for the [checker](../../lab/test_one_body_solid.py) of the [constructor](../../lab/one_body_solid.py). It takes about sixteen seconds and uses exact arithmetic. It confirms the following.

* Every contact is open toward its escape direction.
* For every cell of the lattice of $\Delta$ the contacts alone decide which poses are free: over the centre of the square exactly the wire, over the bottom side everything except the tunnel, over the rest of the boundary everything.
* On random rays from the centre a pose that is free stays free further out. Poses off the pyramid or outside the box are blocked.
* The homology of $P_0$, computed from these answers, is that of the suspension of the projective plane for two turns (one class in dimensions two and three over the field of two elements, none over three elements). For three turns the two fields change roles. With the tunnel moved away from the wire it is $S^2\vee S^3$ over both.
* On random polygons at most $m$ of the directions of Lemma 2 are blocked.

The passage from $P$ to $P_0$ and the realization by solid rods are in the written proofs only.

## Limits and sources

The theorem controls the homotopy type of the whole captive region. It gives no bound on the lever arm, the trim or the clearance, no timed reading and no embedded copy of $K$. Nothing was built.

The minimal cell structure is standard. The theorem on two-dimensional complexes with free group is Proposition 3.3 in Wall, *Finiteness conditions for CW-complexes*, [Annals of Mathematics 81 (1965)](https://doi.org/10.2307/1970382). It rests on the theorem of Bass that projective modules over the group ring of a free group are free. We quote both from memory of the literature and did not reread the papers. Up to homotopy every finite complex of dimension $n$ fits into $\mathbb R^{2n}$ by a theorem of Stallings, see [Dranišnikov and Repovš](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/embedding-up-to-homotopy-type-in-euclidean-space/3F82F7BCD77CD94F5C17F90A70BD9766). Of the paper of Wall we used only the statement in its title, *All 3-manifolds imbed in 5-space*. A search for earlier work on shapes of the free space of one rigid body found results on [translating boxes](https://arxiv.org/abs/2510.22386v1), which bound complexity and do not allow rotation, and the theorem of Sellen named in the [review](one_body_review.md#2-earlier-work) of the first construction. We found no earlier version of Theorems 1 and 3 and make no priority claim.
