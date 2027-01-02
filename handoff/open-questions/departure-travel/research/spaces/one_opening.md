# One travel meter and a single opening never give just one higher sphere

Move a point in a solid and charge only its total up-and-down travel. Can the set of all affordable motions have the shape of one sphere of dimension two or more?

**Not with two rooms, one above the other, that are joined by one connected opening.** The rooms and the opening may have any planar outlines, without nesting, and the travel cap may be as large as you like. The dividing line seen for [nested rooms](roof_forests.md), nothing or infinitely many spheres, does fail here. A hollow shell around a floating core leaves exactly one independent two-dimensional class, but it always comes with a loop that no larger cap removes. The same construction with one more coordinate of freedom does give a single sphere. For several openings and more than two rooms see [the case where holes are filled one by one](letter_sections.md).

Status:
* Theorem 1 (no single higher sphere with one connected opening): written.
* Theorem 2 (the shell has one class in every degree up to the number of crossings): written, with an exact computation through six crossings.
* Proposition 3 (one meter and four coordinates give every finite complex that fits in three-space, so the two-sphere): written.
* The priced ring at the end: draft.
* Nothing here is Lean-accepted.

## The device

Let $A_0,A_1,A_2\subset\mathbb R^2$ be compact polyhedra with $A_1$ nonempty and **connected**. They need not be nested. Fix heights $z_0<z_1<z_2<z_3$ and put
$$
Q=A_0\times[z_0,z_1]\ \cup\ A_1\times[z_1,z_2]\ \cup\ A_2\times[z_2,z_3].
$$
At height $z_1$ the whole section $U_-=A_0\cup A_1$ is legal, and at $z_2$ the whole section $U_+=A_1\cup A_2$. Write $C=A_1$ for the opening. Start $a$ and finish $b$ lie in the lowest or the highest slab. Let $P$ be the space of all continuous paths $[0,1]\to Q$ from $a$ to $b$ whose height has total variation at most $B$, with the uniform topology. Waiting, contact and reversal are legal.

**Theorem 1.** For every $B\ge0$ no component of $P$ is homotopy equivalent to a sphere $S^n$ with $n\ge2$. More precisely, each component $K$ satisfies at least one of these statements.

1. $K$ is aspherical.
2. $H_1(K;\mathbb Z)$ contains an element of infinite order.
3. For every field $k$ the reduced homology of $K$ with coefficients in $k$ is zero or of infinite dimension.

Two slabs alone are simpler. If $A_2$ is absent and $B$ lets the point reach $z_1$, step 1 below turns every play into a path in the single planar section $U_-$, and every component contracts. Three slabs are the first case in which two nonnested sections interact.

## Step 1. Only the number of crossings matters

Let $d_a$ and $d_b$ be the distances of the two ends from the nearer of the heights $z_1,z_2$. If $a,b$ lie in the same outer slab and $B<d_a+d_b$, no play reaches the opening. Interpolating heights to the straight profile leaves paths in one planar polyhedron, whose components contract. Otherwise assume $B\ge d_a+d_b$.

Let $c(z)$ be $z$ clamped to $[z_1,z_2]$. First make the play wait at each end. Then interpolate its height, at fixed horizontal position, to the profile that goes straight from $a$ to the opening level, follows $c(z)$ and goes straight to $b$. A height below $z_1$ moves only up to $z_1$ over $A_0$, and a height above $z_2$ only down over $A_2$, so this is legal. Variation is convex. The target costs $d_a+d_b+V(c(z))$, which is at most $V(z)$ if the play reached the opening and equals $d_a+d_b$ if it did not. Thus we may replace $Q$ by
$$
M=U_-\times\{0\}\cup C\times[0,1]\cup U_+\times\{1\},
$$
with both ends on its two levels and the cap $\beta=(B-d_a-d_b)/(z_2-z_1)$. Write $h\in[0,1]$ for the new height.

Let $\alpha(\gamma)$ be the largest $j$ such that $h$ hits $0$ and $1$ alternately at $j+1$ successive times. It is finite by uniform continuity, costs at least $j$, and has the parity fixed by the levels of the ends. Put $P_j=\{\gamma: V(h)\le\beta,\ \alpha(\gamma)\le j\}$ for $j$ of that parity, and let $m$ be the largest such $j\le\beta$. If there is none, $P$ is empty. Otherwise $P\simeq P_m$. The set $\alpha\ge j$ is closed, so $P_{j-2}$ is open in $P_j$.

**Cut plays.** Label the stays alternately by the two levels $\varepsilon_0,\ldots,\varepsilon_j$, starting with the level of $a$. Let $D_j$ be the set of pairs of $\gamma\in P_j$ and times $0<t_1<\cdots<t_j<1$ with $0<h(t_i)<1$ such that on the $i$th closed stay $[t_i,t_{i+1}]$ the height avoids the level opposite to $\varepsilon_i$. These are open conditions. Let $D_j'\subset D_j$ consist of the pairs with $\alpha(\gamma)\le j-2$. It is the union over $1\le i\le j-1$ of the open sets in which the stay $i$ avoids its own level too, and thus stays inside $C\times(0,1)$. Indeed, if every interior stay hits its own level, there are $j+1$ alternating hits, since the first and last stays contain the ends.

**Lemma A.** The square formed by $D_j'\to D_j$ and $P_{j-2}\to P_j$ is a homotopy pushout.

*Proof.* Let $Z=\{\alpha=j\}$, closed in $P_j$. For $\gamma\in Z$ the hits form $j+1$ alternating groups, one in each stay, so the admissible cuts form a product of $j$ open intervals between consecutive groups. This is nonempty and convex. Near a point of $Z$ a fixed choice of cuts stays admissible. Glue such choices by a partition of unity. On a small enough open neighborhood $V$ of $Z$ the result is admissible, because at a point of $Z$ the convex hull of finitely many admissible choices is a compact admissible set and admissibility is open. This gives a continuous choice $t(\gamma)$ on $V$. Let $\Omega\subset D_j$ be the open set of pairs $(\gamma,t')$ with $\gamma\in V$ for which the whole segment from $t'$ to $t(\gamma)$ is admissible. It contains every cut play over $Z$. Sliding $t'$ along the segment retracts $(\Omega,\Omega\setminus Z)$ to $(V,V\setminus Z)$. Now $D_j=D_j'\cup\Omega$ and $P_j=P_{j-2}\cup V$ are open unions with intersections lying over $V\setminus Z$. Both squares are homotopy pushouts and they paste to the claim. $\square$

**Lemma B.** For $S\subset\{1,\ldots,j-1\}$ let $D_j^S$ be the part of $D_j$ in which every stay in $S$ remains over $C\times(0,1)$. It is homotopy equivalent to the space $Y_j^S$ of tuples of points $c_1,\ldots,c_j\in C$ and paths from $a$ to $c_1$, from $c_i$ to $c_{i+1}$ and from $c_j$ to $b$, the $i$th one in $U_{\varepsilon_i}$, or in $C$ if $i\in S$. The equivalences respect inclusions of the sets $S$ up to homotopy and do not depend on $\beta\ge j$.

*Proof.* Choose continuously a small $\rho>0$ such that $0<h<1$ within $\rho$ of every cut. Interpolate the height, at fixed horizontal position, to the profile equal to $\varepsilon_i$ on stay $i$, or to $1/2$ if $i\in S$, with linear changes in the windows of radius $\rho$. The target costs at most $j\le\beta$ and variation is convex. In the windows the position is in $C$. Elsewhere a height strictly between the levels also forces the position into $C$, and the interpolation moves only toward the level of the stay. Next let the horizontal motion wait in the windows by reparametrizing each window toward its cut. What remains is a tuple with a convex choice of cut times and $\rho$. $\square$

With $P_{j-2}$ empty for $j=0,1$ we get $P_0\simeq Y_0$ and $P_1\simeq Y_1$. By induction on $j$ the homotopy type of $P_j$ does not depend on $\beta\ge j$, and also agrees with the version without a cap. So inclusions $P_j\to P_{j+2}$ make sense for all $j$, and $P_\infty=\bigcup P_j$ is the full path space of $M$.

If $a$ or $b$ lies in a component of its level that misses $C$, only $P_0$ counts, and its components contract. From now on all groups refer to the components of $U_\pm$ that contain $C$. Put
$$
H=\pi_1(C),\qquad G_\pm=\pi_1(U_\pm).
$$
These are free groups of finite rank. Since $C$ and the sections have contractible universal covers, $Y_j^S$ is the quotient of $\widetilde C^{\,j}$ times a discrete product of copies of $G_{\varepsilon_i}$, or $H$ for $i\in S$, by a free action of $H^j$. In particular **every component of $Y_j^S$ is aspherical**.

## Step 2. The algebra

Let $k$ be a field and let $N_\pm$ be the mapping cone of $k[H]\to k[G_\pm]$, as a complex of $H$-bimodules. The description above and the union of the sets $D_j^{\{i\}}$ give, for $j\ge1$,
$$
H_*(P_j,P_{j-2};k)=H_*\bigl(k[G_{\varepsilon_0}]\otimes_H N_{\varepsilon_1}\otimes_H\cdots\otimes_H N_{\varepsilon_{j-1}}\otimes_H k[G_{\varepsilon_j}]\bigr), \tag{1}
$$
with derived tensor products over $k[H]$. Everything respects left multiplication by $G_{\varepsilon_0}$, which changes a play by a free loop at its start.

**The groups.** Let $B_1,\ldots,B_r$ be the holes of $C$, the bounded components of its complement. Loops $x_i$ around them form a basis of $H$. Call $B_i$ filled below if $B_i\subset U_-$ and filled above if $B_i\subset U_+$.

**Lemma C.** $G_-$ is the free product of the free group on the $x_i$ not filled below and a free group $F(\Delta_-)$. Filled loops map to $1$ and the others to themselves. The same holds above, with some $\Delta_+$.

*Proof.* Take a regular neighborhood of $U_-$ in the plane and in its interior one of $C$. Inside the $i$th hole the larger surface is connected, since each of its pieces touches the boundary circle. It is a disk if $B_i$ is filled. Otherwise it has $r_i\ge1$ holes and the boundary circle is the product of $r_i$ hole loops, hence part of a basis. Outside $C$ it has one outer boundary circle and $r'\ge0$ holes besides the one containing $C$, and the circle around $C$ is again part of a basis. Van Kampen's theorem adds $r'+\sum(r_i-1)$ free generators to the unfilled $x_i$. $\square$

Write $X_-$ for the set of loops $x_i$ filled only below, $X_+$ for those filled only above and $R_\pm$ for the kernel of $H\to G_\pm$, which is normally generated by the filled loops. Let $I_\pm$ be the kernel of $k[H]\to k[H/R_\pm]$. As a left module it is free on the elements $s-1$ for $s$ in a basis of $R_\pm$, since the augmentation ideal of a free group ring is free on such elements. It is free on the right too. Let $L_\pm$ be the span of the elements of $G_\pm$ outside the image of $H$. As bimodules up to quasi-isomorphism
$$
N_\pm\simeq I_\pm[1]\oplus L_\pm . \tag{2}
$$

## Step 3. A hole filled on both sides

Suppose some hole $B_i$ is filled below and above, and $m\ge1$. Every component $K$ of $P_m$ contains a play with a crossing. Indeed a play with none can first visit $C$ and then make one trip through the opening and back if $m\ge2$. Push that crossing once around $x_i$ and leave everything else in place. The loop contracts in both levels, so this is a closed loop $\lambda$ in $K$, by the description of $Y_j$.

Pick $q\in B_i$ and $o=(q,1/2)$. Then $q\notin C$, so $o\notin M$. Evaluation sends loops of plays to maps from a two-sphere, the suspension of a circle, to $\mathbb R^3\setminus\{o\}$, and their degree is a homomorphism $H_1(K;\mathbb Z)\to\mathbb Z$. Count preimages of a horizontal ray from $o$. Only crossings reach its height. Fixed crossings can avoid it, and the moving one meets it with total sign $\pm1$. So $\lambda$ has infinite order in $H_1(K;\mathbb Z)$, which is statement 2. Since the degree only uses $o\notin Q$, **no larger cap ever removes this loop.**

For $m=0$ the components of $P_0$ contract. From now on no hole is filled on both sides.

## Step 4. The remaining components

Let $K$ be a component of $P_m$. If $K$ misses $P_{m-2}$, then $K$ is a component of $D_m$ by Lemma A, hence aspherical. So let $m\ge2$ and let $K$ meet $P_{m-2}$. There are four cases.

**Case I. No hole is filled.** Then $k[G_\pm]$ is free over $k[H]$ on both sides, and $N_\pm=L_\pm$ is the free module spanned by the other cosets. Thus (1) lives in degree zero for every $j$. By the long exact sequences $H_i(P_m)=0$ for $i\ge1$, and $K$ has zero reduced homology.

**Case II. One inclusion $C\to U_\pm$ is an isomorphism on $\pi_1$.** Say it is the lower one. It is a homotopy equivalence onto the component and $N_-=0$. Terms of (1) with an interior lower stay vanish. If both ends are below, this leaves $P_0$ and $P_2$, and $D_2'\to P_0$ is an equivalence, because its tuples are paths from $a$ to $b$ whose middle part lies in $C\simeq U_-$. So $P_2\simeq D_2$, whose components contract since $H=G_-$. The later $P_j$ agree with $P_2$ in homology. If the ends are on different levels, $P_1\simeq D_1$ has contractible components and nothing changes later. If both are above, nothing changes after $P_0$. In each case the reduced homology of $K$ is zero.

**Case III. Both $X_-$ and $X_+$ are nonempty and $\Delta_\pm$ are both empty.** Then $U_\pm$ are equivalent to $C$ with disks attached along $X_+$ for $U_+$ and along $X_-$ for $U_-$. These belong to a basis of $H$, so $M$ is equivalent to a wedge of circles, and $H_i(P_\infty)=0$ for $i\ge1$. By (2) the complex in (1) is
$$
J\otimes_H k[G_{\varepsilon_j}]\ \text{ shifted by } j-1,\qquad J=k[G_{\varepsilon_0}]\otimes_H I_{\varepsilon_1}\otimes_H\cdots\otimes_H I_{\varepsilon_{j-1}},
$$
and $J$ is a free left $k[G_{\varepsilon_0}]$-module for $j\ge2$. Free group rings have global dimension one, so (1) lives in degrees $j-1$ and $j$. Later stages therefore do not change $H_i(P_m)$ for $i<m$, which gives $H_i(P_m)=0$ for $1\le i<m$. Also $P_{m-2}$ has no homology above degree $m-2$, so
$$
H_m(P_m)=\operatorname{Tor}_1^{k[H]}(J,k[G_{\varepsilon_m}])=\ker\bigl(J\otimes_H I_{\varepsilon_m}\to J\bigr).
$$
This is a submodule of a free left module over $k[G_{\varepsilon_0}]$. Say $a$ is below. Any $s\inX_+$ has infinite order in $G_-$ and becomes trivial in $\pi_1(M)$. Components of $P_m$ correspond to those of $P_\infty$, so multiplication by $s$ preserves $K$ and acts on $H_m(K)\subset H_m(P_m)$. A free module over $k[G_-]$ is free over $k[s,s^{-1}]$ and has no nonzero finite-dimensional subspace preserved by $s$. So $H_m(K)$ is zero or infinite-dimensional. If $a$ is above, use $s\in X_-$.

**Case IV. Some hole is filled only below, $\Delta_+$ is nonempty, and $K\cap P_{m-2}$ contains a play that visits the upper level.** Or the same with the levels exchanged. We show that the homology of $K$ is infinite-dimensional in degree $j=(m-p)/2$, where $p$ is chosen next.

*The cube.* Let $x\in X_-$ and $\delta\in\Delta_+$. Among the plays of $K$ that visit the upper level take one with the fewest crossings $p\le m-2$, in the form of a tuple with stays $g_0,\ldots,g_p$ and an upper stay $g_r$. If another interior stay $g_i$ lay in the image of $H$, it could be moved into $C$ and two crossings could be dropped while the upper level is still visited. So $g_i$ is not in the image of $H$ for interior $i\ne r$. For $n_0\ge1$ and fixed distinct $n_1,\ldots,n_j\ge1$ put
$$
u=\delta^{-(n_0+\cdots+n_j)}g_r ,\qquad
g(e)=\delta^{n_0}x^{e_0}\delta^{n_1}x^{e_1}\cdots\delta^{n_j}x^{e_j}u ,\quad e\in\{0,1\}^{j+1}.
$$
Let $A$ be the image of $H$ in $G_+$. Discard the at most one $n_0$ for which $u\in A$. Since $x$ is filled below, the change of $e_i$ from $0$ to $1$ can be carried out by going down through $C$, contracting the loop in the lower level and coming up. Let the depth of this trip be $1$ for $e_i\in[1/4,3/4]$ and fall to $0$ at $e_i=0,1$, where the loop is trivial or equal to $x$ in $C$. On the boundary of the cube $[0,1]^{j+1}$ at least one depth is zero, so the cost is at most $p+2j=m$. This maps $S^j$ to $P_m$. At $e=0$ we get the original play, so the sphere lies in $K$, as $j\ge1$.

*Its class is nonzero in $H_j(P_m,P_{m-2})$.* Only the facets contribute. The facet $e_i=\epsilon$ lies in the part of $D_m$ where the two neighboring upper stays are merged into $\delta^{n_i}x^{\epsilon}\delta^{n_{i+1}}$, or into $\delta^{n_j}x^\epsilon u$ for $i=j$. The double coset $AgA$ of the $r$th stay is constant on components of $D_m$. For the facet $e_0=1$ it is that of $\delta^{n_0}x\delta^{n_1}$. For $e_0=0$ it is that of $\delta^{n_0+n_1}$, and for all other facets that of $\delta^{n_0}$. By normal forms in $G_+=A*F(\Delta_+)$ these three differ, and different $n_0$ give different double cosets $A\delta^{n_0}x\delta^{n_1}A$. Therefore it suffices to show that the facet $e_0=1$ alone is nonzero. The spheres for different $n_0$ are then linearly independent.

By (2) the facet lies in the summand of (1) with $I_-[1]$ at its $j$ new lower stays and with $L_\pm$ at all other interior stays. Its lowest degree is $j$, where the homology is the plain tensor product. The class is, up to sign,
$$
\cdots\otimes\delta^{n_0}x\delta^{n_1}\otimes(x-1)\otimes v_1\otimes(x-1)\otimes\cdots\otimes(x-1)\otimes v_j\otimes\cdots,
$$
where $v_i=\delta^{n_{i+1}}$ for $i<j$ and $v_j=u$. The dots are the old stays. Map each $I_-$ to $k[A]$ and multiply into its right neighbor. This is a map of tensor products, since $H$ acts on the neighboring upper terms through $A$. The target is spanned by orbits of tuples of group elements. The image is the signed sum over $e\in\{0,1\}^j$ of the tuples with upper stays
$$
\delta^{n_0}x\delta^{n_1},\ x^{e_1}v_1,\ \ldots,\ x^{e_j}v_j .
$$
These $2^j$ orbits are distinct. Suppose elements $a_0,\ldots,a_{j+1}\in A$ carry one tuple to another, sending the $i$th entry $y_i$ to $a_i^{-1}y_ia_{i+1}$. The first entry starts and ends with a power of $\delta$, so normal forms give $a_0=a_1=1$. Each following entry with $v_i=\delta^{n_{i+1}}$ then forces equal exponents of $x$ and $a_{i+1}=1$. The last one gives $u^{-1}x^{\pm1}u\in A$ if the exponents differ. That is impossible since $u\notin A$ and a free factor meets its other conjugates trivially. So the class is nonzero. This proves Case IV.

**These cases are all.** Suppose some hole is filled, and $m\ge3$. Then $K\cap P_{m-2}$ contains a play visiting both levels. It is automatic if $m$ is odd, and for even $m$ a trip through the opening and back fits within $m-2$. Say $X_-\ne\emptyset$. If $\Delta_+\ne\emptyset$, use Case IV. Otherwise, if $X_+=\emptyset$, the inclusion $C\to U_+$ is an isomorphism on $\pi_1$, which is Case II. If $X_+\ne\emptyset$, then $\Delta_-\neq\emptyset$ gives Case IV with levels exchanged and $\Delta_-=\emptyset$ gives Case III. The situation $X_+\ne\emptyset$ is symmetric.

Let $m=2$. By symmetry let both ends be below, and let $K$ meet $P_0$. If $X_+=\emptyset$, then $N_+=L_+$ is free on both sides, (1) lives in degree zero and the reduced homology of $K$ vanishes as in Case I. If $X_+\ne\emptyset$ and $\Delta_-\ne\emptyset$, use Case IV with levels exchanged and $p=0$. If $\Delta_-=\emptyset=X_-$, use Case II. If $\Delta_-=\emptyset\ne X_-$, the plays with a middle stay in $L_+$ lie in components that miss $P_0$. So $K$ is unchanged if $U_+$ is replaced by $C$ with the holes of $X_+$ filled, and Case III applies. This completes the proof of Theorem 1. $\square$

## The shell: exactly one class, and a loop that never leaves

Take $A_0=A_2=[-2,2]^2$ and let $A_1$ be the square ring $1\le\max(|x|,|y|)\le2$. The legal region is a hollow shell around a core that touches nothing. Start and finish in the lowest slab, or one in each outer slab.

**Theorem 2.** If the cap permits at most $m$ crossings, with $m$ of the required parity, the solution space is connected and its integral homology is $\mathbb Z$ in each degree $0,1,\ldots,m$ and zero above. For $m=2$ it is homotopy equivalent to $S^1\vee S^2$.

*Proof.* Here $H=\mathbb Z$ and $G_\pm=1$. Over $\mathbb Z$ the complex $N_\pm$ is the augmentation ideal shifted by one. This ideal is $(t-1)\mathbb Z[t,t^{-1}]$, isomorphic to $\mathbb Z[t,t^{-1}]$ as a bimodule. Hence (1) is $\mathbb Z\otimes_H\mathbb Z$ shifted by $j-1$, with one $\mathbb Z$ in degree $j-1$ and one in degree $j$. For $j=0$ there is a single $\mathbb Z$ in degree zero. The limit $P_\infty$ is the loop space of $M\simeq S^2$, with one $\mathbb Z$ in each degree. Later stages start in degree $m+1$, so $H_i(P_m)=\mathbb Z$ for $i<m$ and $H_m(P_m)$ maps onto $\mathbb Z$. It is a subgroup of the $\mathbb Z$ in degree $m$ of (1), because $P_{m-2}$ has no homology there. For $m=2$ the space $P_0$ contracts, $D_2$ is a torus of the two crossing angles, and $D_2'$ is its diagonal circle. So $P_2$ is a torus with a disk glued along a primitive curve. $\square$

Thus nonnested sections can remove all but one independent two-dimensional class. This answers the first computation one would try. They also leave the circle found in step 3. The core is a second body that nothing holds up. If the housing is one connected solid, every hole of the opening is connected through solid to the outside, no hole is filled on both sides, and statement 1 or 3 of Theorem 1 holds for every component.

## One more coordinate is enough

**Proposition 3.** Let $C\subset D$ be compact polyhedra in $\mathbb R^N$ with $D$ contractible. In $Q=D\times[0,1]\cup C\times[1,2]\cup D\times[2,3]$ take the start at height zero, the finish at height three and the cap $3$ on vertical travel. The solution space is homotopy equivalent to $C$.

*Proof.* Steps and Lemmas A and B in step 1 do not use the dimension of the sections. Here $m=1$ and $P_1\simeq Y_1$ is the space of a point of $C$ with a path to it in $D$ and a path from it in $D$. $\square$

A hollow cube $C\subset\mathbb R^3$ gives $S^2$ with one meter and **four** coordinates. So the obstruction in Theorem 1 comes from the planar sections of a solid, and not from the use of one meter.

## What was checked

`python3 -B lab/test_one_opening.py` takes under a second. It computes the homology in Theorem 2 exactly for $0\le m\le6$ modulo $2$ and modulo $1000003$, from a simplicial model in which equal neighboring crossings cancel. It also checks the orbit and double coset statements of Case IV for $1\le j\le5$, three choices of $g_r$ and eleven values of $n_0$. The topology in step 1 and Cases I to IV are proofs, without a program.

## Open steps

**What is missing.**

* *A second reading.* The steps most worth checking are the continuous choice of cuts in Lemma A, the claim in Case IV that a play with the fewest crossings has no other interior stay in the image of $H$, and the vanishing of $H_i(P_m)$ for $1\le i<m$ in Case III.
* *Several openings or more than two rooms, with tangled holes.* If all holes behave like letters of one common basis, for instance if every connected piece of a critical section has at most one hole, [the answer is the same for any number of levels and openings](letter_sections.md). Without a common basis the question is open.
* *Start or finish inside the opening* instead of in an outer slab. The reduction in step 1 then has a third kind of end, with a partial crossing that has its own price. This was not worked out.
* *A simply connected component around a floating core.* Statement 2 shows that the core leaves a permanent loop as soon as an opening around it is passed. For several openings the same was proved only under the letter condition.

**What to do next.** Extend Case IV to two openings. It needs an element of the section at the turning place that is not a loop of the opening just used. A trip through the other opening supplies one, but it costs at least two more crossings. First treat budgets where that trip is affordable together with all fillings, then the finitely many budgets below.

**Routes that fail or stop, with the reason.**

* *Joining two stages.* If two independent stages each had exactly two cheap contractible families that merge at one higher price, their combination would be a circle, and three stages would give $S^2$. Such a stage does not exist here. A family of plays that merges two cheap classes crosses a filled loop. That loop can be wound any number of times at the level just below the filling at no cost, so infinitely many classes merge at once.
* *A stage that is a circle and contracts later.* Passing a ring gives a circle of plays. Contracting it would sweep a ball across the hole of the ring. The hole contains a point outside the solid, so this is impossible. This is the degree argument of step 3.
* *"Two more crossings kill everything."* With one opening and no double filling this holds in all cases above except for the surviving point. With several openings it is false. Let rings of decreasing radius alternate between the lower and the upper room, joined by thin ring openings, and fill only the innermost. Then a loop in the outermost ring needs a detour through all of them, and its price grows with their number. So an induction that compares the stages $m-2$ and $m$ cannot be used unchanged.
* *Free modules.* The argument of Case III needs an infinite group at the start or the finish that acts on the homology. If both ends lie in simply connected sections, no such group is present at the ends, and one has to find it at an intermediate stay. No general way was found.
* *Two bodies with one meter.* One may hope to replace the fourth coordinate of Proposition 3 by a second moving body. The simplest attempts let a ball cross a room with a free point in it. The positions of the point around the ball form a two-sphere, but the ball enters through the wall, so the earlier section is a part of that sphere and not a filling of it. The result is then the loop space of $S^2$. The same defect is suspected, without a proof, whenever the sphere comes from one body surrounding the other. A device with more parts that fills the sphere on both sides was not constructed.

**A related computation, in draft.** Start and finish at middle height in a ring around a floating core. Let passing over the core cost $p$ and under it $q$, with $p<q$, and let the winding be free. The chain complex over $R=\mathbb Z[t,t^{-1}]$ has one generator for each alternating word in two letters, of degree its length, and its boundary multiplies by $t-1$. For budgets between $2p+q$ and $p+2q$ the ranks are $1,2,2,1$, and the homology is $\mathbb Z$ in degrees $0,1,2$ and zero above. So finite homology can appear between budgets at which it is infinite. The circle in degree one is again permanent. The calculation is complete, but the passage from plays to this complex was not written out. It follows the pattern of step 3 in [the note on letters](letter_sections.md#step-3-a-chain-complex-for-all-budgets).

## Sources

The components for one meter with sections of at most one hole are treated in [One travel limit and the obstruction to finite mergers](single_meter.md). Asphericity near the least possible travel is in [One meter near minimum travel](../universal/universal_axes.md#one-meter-near-minimum-travel). Two meters give all spheres by [Two travel limits](two_meter_sphere.md). The facts about free groups, van Kampen's theorem and the homology of the loop space of $S^2$ are standard and are in [Hatcher, Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). The alternating construction in step 1, without prices, is known for path spaces of pushouts: David Wärn, [Path spaces of pushouts](https://arxiv.org/abs/2402.12339), Construction 3.8 and Theorem 3.6. Lemmas A and B show that a cap on travel selects exactly its finite stages. A search for path spaces with a cap on the variation of one function found no earlier result like Theorem 1.
