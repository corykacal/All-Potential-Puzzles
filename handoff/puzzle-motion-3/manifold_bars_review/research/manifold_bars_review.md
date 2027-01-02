> A second written check of the proofs, not in Lean. The [index](../../index/theorems.md) gives the current status.

# Second reading of [Bars whose positions form a closed surface](manifold_bars.md)

**Verdict: RIGHT AFTER REPAIRS. Theorems 1, 2 and 3 hold as stated. One choice in the proof of Theorem 2(b) has to be made precise, and the words "with or without clearance" needed a proof that the note did not give. Both are repaired below. The bound also becomes sharper: bars with only two positions do not count at all, and a wheel counts as two bars.**

**So a closed orientable surface of genus two or more needs bars and wheels with (bars with at least three positions) + 2 (wheels) ≥ 5. All three ways to reach five work for every genus: five bars, three bars and a wheel, or one bar and two wheels. Three moving parts are therefore enough.**

## Try it: two dials and a slide

Two dials $C$ and $B$ have the settings 0, 1, 2, 3 in a circle. A slide $E$ has the positions 0, 1, 2. Three things are forbidden.

* $C$ and $B$ both at 0.
* $E$ at 1 while $C$ is at 2.
* $E$ at 1 while $B$ is at 2.

There are 38 legal poses and they form a closed surface with two handles. Start with both dials at 2 and the slide at 0. Turn $C$ once around forward, then $B$ once around forward, then $C$ once around back, then $B$ once around back. Everything is where it was. Without the first rule this play could be shrunk to nothing. With it the play can never be shrunk, not even with the help of the slide. *Reason.* Forget the slide. What remains is a torus with one hole, at the place where both dials would be at 0, and the play runs once around the rim of this hole. In a torus with a hole such a loop cannot be shrunk.

## The statements in my own words

* **Bar.** A part with one coordinate $x_i$ in an interval $[0,m_i]$. Its *positions* are the integers $0,\dots,m_i$. A *wheel* has its coordinate on a circle with at least three positions.
* **Pair rule.** For two parts $i,j$ a set $R_{ij}$ of allowed pairs $(x_i,x_j)$. A *stud* forbids one pair of positions. Nothing is ever asked of three parts at once.
* **Legal pose.** A choice of one position for each part that meets every pair rule.
* **Cube complex.** $|P|$ is the union of all unit cells (points, segments, squares, cubes) of the box whose corners are all legal. It is exactly the set of points whose projection to each pair of parts lies in the union $|R_{ij}|$ of allowed cells of that plane.
* **Theorem 2.** The Čech cohomology of a compact space cut out of an $N$-box by closed pair rules vanishes above degree $N/2$, for every coefficient group. For $N=2d$ and studs, $H_d(|P|;\mathbb Z)$ is free on certain embedded tori. If a connected component of $|P|$ is *homeomorphic* to a closed $d$-manifold, oriented or not, then $N\ge2d$, and for $N=2d$ the component is one of these tori. If $|P|$ is only *homotopy equivalent* to a closed $d$-manifold, the same holds up to homotopy.
* **Theorem 3.** For each $g\ge2$ an explicit list of $3g-1$ studs on bars with 3, 3, $2g-1$, 3, 3 positions makes $|P|$ itself, not just a piece of it, homeomorphic to the closed orientable surface of genus $g$.
* **Theorem 1.** If each bar has three positions and the only studs forbid two bars to be both in the middle, then $|P|$ is the real moment-angle complex of the clique complex $K$ of the graph of permitted pairs. It is a closed manifold when $K$ is a sphere.

## What was checked

| Place | Mark | Reason |
|---|---|---|
| $\lvert P\rvert$ is cut out by pairs | right | The corners of the smallest cell of a point are a product of sets with one or two elements. All are legal when every pair of factors is. |
| 2(a), duality | right | $X$ is compact in $\mathbb R^N$. $\check H^k(X;G)\cong\tilde H_{N-1-k}(S^N\setminus X;G)$ holds for every $G$. The part outside a large box together with $\infty$ is contractible, which gives the relative form. |
| 2(a), cover | right | The box is the same for all sets of the cover, so the spectral sequence is that of a cover of a pair. For $v$ bars involved the group is that of an open set in $\mathbb R^v$, moved up by $N-v$. So it vanishes below $N-v$. |
| 2(a), count | right | $\lvert I\rvert-1+N-\min(N,2\lvert I\rvert)$ is least at $2\lvert I\rvert=N$ and equals $N/2-1$ there. |
| 2(b), degree $d-1$ | right | Equality forces $\lvert I\rvert=d$, $v=2d$, $q=0$. Nothing leaves this place, because all terms of total degree $d-2$ vanish. Only $d^1$ from $\lvert I\rvert=d+1$, $q=0$ arrives. Sets $I$ that contain no splitting map to groups that are zero. |
| 2(b), independent choices | right | $\prod A_e$ misses $U_f$ exactly when the open rectangle of ranges lies in $\lvert R_f\rvert$. This set is closed, so the closed rectangle lies in it too, and that means no stud in the ranges. |
| 2(b), curves $c_A$ | **repaired** | The triangular matrix needs the curve to be the outer boundary of $A$. See repair 1. |
| 2(b), no torsion | right | Torsion of $H_d$ is torsion of $H^{d+1}=0$. The matrix of values has determinant $\pm1$, so the tori are a basis and not only independent. |
| 2(c) | right | Works for a component, with coefficients modulo two, so also for surfaces without orientation. A closed $d$-manifold inside a connected $d$-manifold is open and closed in it. |
| 2(d) | right, wording | $M$ must be connected, or the argument is used for each component. It works for one component of $\lvert P\rvert$ as well. |
| "with or without clearance" | **repaired** | The note covers studs with half-width between 1/2 and 1. See repair 2 for every shape. |
| Circular tracks | right, one line added | For $k>c$ the groups of $\mathbb R^{N-c}\times T^c$ relative to infinity do not interfere. The case of equality is proved in repair 3. |
| Rules on $r$ bars at once | right | Same count with $r\lvert I\rvert$. The example is a product of $N/r$ spheres of dimension $r-1$. |
| Theorem 3 | right | Re-derived below and checked by machine from the rules alone. |
| Two long bars | right | Each forbidden pair removes four open disks with disjoint closures, and the layer $e=1$ keeps exactly their closures. |
| Theorem 1 | right, wording | In (a) "0" first means the middle and then an end. See repair 4. |
| The test for plays | right | Forgetting all bars but two maps onto an infinite dihedral group, where $abab\ne1$. Conversely the bar whose two flips are closest can always be cancelled. |
| The dodecahedron | right | See below. |

**Theorem 3 once more.** The rules for $(a,c)$ leave the boundary of a rectangle and no square, since $m\ge2$. The rule for $(b,d)$ leaves a ring of eight steps. A cell of the torus is removed by rule 3 exactly when its first factor touches $\alpha$ and its second touches $\beta$. So the removed set is the product of the open stars, an open disk, and its closure is $\alpha^+\times\beta^+$. Two of these closures are disjoint, because on each side $a=0$ and $a=2$ the values $c\in C$ differ by at least four, $\max C+1<m$, and $C$ starts at 0 or at 2. In the layer $e=1$ rule 4 keeps $\bigcup\alpha^+\times\beta^+$, and after rule 3 only the boundary circles of these disks are left. The link of every pose is therefore one circle, and $|P|$ is the double of a torus with $g-1$ holes.

**Twelve bars.** A halfway set is legal exactly when its bars are pairwise joined, so $|P|$ is the union of the faces of a cube parallel to the simplices of $K$. All links of corners are $K$. For the dodecahedron $K$ has 12 points, 30 edges and 20 triangles, every point has a ring of five around it, and $12-30+20=2$. So $K$ is a sphere and $|P|$ is a closed three-manifold. The points whose coordinates have given signs form a cone on $K$, which is a dodecahedron, and two such pieces share the face where one coordinate is zero. So $|P|$ is tiled by $2^{12}$ dodecahedra, one for each element of $(\mathbb Z/2)^{12}$. Hyperbolic space is tiled in the same way by the group of reflections in the faces of a right-angled dodecahedron. Hence $|P|$ is the quotient of hyperbolic space by the kernel of the map from this group to $(\mathbb Z/2)^{12}$, which is the commutator subgroup. The number of poses is $2^{12}+12\cdot2^{11}+30\cdot2^{10}+20\cdot2^9=69632$. The first Betti number is the sum over all sets of faces of (number of connected pieces − 1). This is 935, computed again from the coordinates of the icosahedron. Duality gives the rest.

**The remark on exotic manifolds** is right. If $K$ is a flag triangulation of a homology sphere that is not simply connected, a corner of $|P|$ has a neighborhood that is a cone on $K$. This is no manifold point. The closed manifold of Davis is only homotopy equivalent to $|P|$.

## Repair 1: the curve around a hole

The note says that a simple closed curve runs around $A$ inside its ranges. It does not say why there is one. And if the curve is chosen freely, a hole inside it can have a curve that encloses more area, so the sorting by area needs a reason. The following choice settles both. It replaces the sentence "A simple closed curve $c_A$ in $|R_{ij}|$ runs around $A$ inside its ranges."

> Let $W$ be the unbounded piece of the plane outside the closure of $A$. Its boundary is a finite plane graph in $\partial A\subseteq|R_{ij}|$, and every edge of it has $W$ on one side and $A$ on the other. This graph separates $A$ from $W$. A smallest part of it that still does so is a simple closed curve $c_A$, with $A$ inside. It lies in the closure of $A$, hence inside the ranges, and every edge of $c_A$ has $A$ on its inner side.

And in the proof of (b) the sentence "If $A_e\neq A'_e$ lies inside that curve, then the curve around $A_e$ encloses a smaller area." becomes:

> If $A_e\neq A'_e$ lies inside that curve, then so does the curve around $A_e$, since it lies in the closure of $A_e$. The two curves are different, because the inner side of a common edge would belong to both holes. So the curve around $A_e$ encloses a smaller area.

*Why the graph has these properties.* $A$ is a union of open cells of the grid, so its closure is the union of the closed squares of $A$. An edge on the boundary of $W$ is not in the open set $A$, since $W$ lies on one side of it. It belongs to the closure of a square of $A$, and that square must lie on its other side. If a plane graph separates two places, remove edges as long as they stay separated. At the end each edge has the two places on its two sides, so only two regions are left and the graph is a simple closed curve.

*The theorem holds for any curves inside the ranges.* Then sort by the area of the rectangle of ranges. If $A$ lies inside the curve around $A'$, its rectangle lies in that of $A'$. The two rectangles are not equal. Otherwise $A'$ would join the left side to the right side and $A$ the lower side to the upper side, and they would cross.

## Repair 2: five bars are needed for every shape of collision

Theorem 2(d) treats studs. "With or without clearance" needs the following.

**Theorem A.** *Let $s$ bars and $w$ wheels obey any rules on pairs, closed or not, and let $X$ be the space of legal positions. Let $M$ be a closed connected $d$-manifold with maps $M\to X\to M$ whose composite is homotopic to the identity. Then $2d\le s+2w$. If $2d=s+2w$, then $M$ has the homotopy type of the $d$-torus.*

The assumption holds when $X$, or an open and closed piece of $X$, is homeomorphic or homotopy equivalent to $M$. For surfaces the conclusion is that $M$ is the torus. A piece that is not separate from the rest is another matter. Three bars without any rule contain every closed orientable surface as a set of squares.

**Proof.** By [the factoring of a compact experiment](guide_limit.md#factoring-a-compact-experiment) the composite $M\to M$ factors through a finite union $C$ of cells of a fine grid on the same tracks, and $C$ is cut out by its projections to pairs. Halve every step. A small cell with all corners in $C$ has the midpoint of a cell $\sigma$ of the old grid among its corners and lies in $\sigma$, so it lies in $C$. Hence $C$ is the space of a machine with studs on the same tracks, and Theorem 2 and repair 3 apply to it.

The identity of $H_d(M;\mathbb F_2)\ne0$ factors through $H_d(C;\mathbb F_2)$, so $2d\le s+2w$. Let equality hold. Then $H_d(C;\mathbb F_2)$ is spanned by $d$-tori. One of them gives a map $T\to M$ of odd degree. The image of its group has finite index in $G=\pi_1(M)$, since otherwise the map would lift to a noncompact cover, which has no top homology. So $G$ has an abelian subgroup $B$ of finite index. By the [guide theorem](guide_limit.md) $M$ is aspherical and $G$ lies in a right-angled Artin group. In such a group $x^n=y^n$ with $n\ge1$ implies $x=y$ ([Minasyan, Lemma 6.3](https://arxiv.org/pdf/0905.1282), from the two-sided order of Duchamp and Krob). For $g\in G$ some power $g^n$ is in $B$. If $b\in B$, then $(bgb^{-1})^n=g^n$ and $bgb^{-1}=g$. So $B$ is central. Now $(hgh^{-1})^n=g^n$ for every $h\in G$, and $hgh^{-1}=g$. Hence $G$ is abelian. It has no torsion, since $M$ is aspherical of finite dimension, and its rank is $d$. $\square$

Replace in the section on Theorem 3 the sentence "So five is the least number, with or without clearance." by:

> So five is the least number. This stays true for every shape of collision between two bars, with or without clearance, and when the surface is only a separate piece of the space or only its homotopy type is asked for ([second reading, Theorem A](manifold_bars_review.md#repair-2-five-bars-are-needed-for-every-shape-of-collision)).

## Repair 3: wheels count twice, two-position bars count nothing

**Wheels.** Let $s$ bars and $w$ wheels be given, and $s+2w=2d$. The note proves the bound and leaves out the case of equality. *With studs, $H_d(|P|)$ is free on the tori $\prod c_{A}\times T^w$. There is one for each splitting of the $s$ bars into pairs with a hole for each pair such that no stud is met while the bars stay in their ranges and all wheels turn freely. A component that is a closed $d$-manifold is such a torus.*

*Proof.* If $s=0$, then $X\subseteq T^d$ has top cohomology only when $X=T^d$. Let $s>0$, so $d>w$. For compact $X$ in $V=\mathbb R^s\times T^w$ duality gives $\check H^k(X)\cong H_{s+w-k}(V,V\setminus X)$. The homology of $V$ relative to infinity starts in degree $s$. So for $k>w$ this group is $H_{s+w-k-1}(V\setminus X,\infty)$. A set $I$ of pairs that involves $s'\le\min(s,2|I|)$ bars contributes nothing below degree $s-s'$, whatever wheels it involves. The least total degree is $s/2-1$, which gives the vanishing for $k>s/2+w=d$. In total degree $s/2-1$ the set $I$ has to split the bars into pairs without any wheel, and $q=0$. The term is free with one generator for each choice of holes. It is killed exactly when one further pair, with or without wheels, meets a stud inside the product of the ranges and full circles. The tori are compared with products of winding numbers and turning numbers of the wheels as in the note. The last statement follows as in (c). $\square$

**Bars with two positions.** *Let a bar $e$ have only the positions 0 and 1. For every other part $i$ let $A_i$ be the union of the cells of its track that are allowed with $e=0$, and $B_i$ the same for $e=1$. Delete $e$ and add the rules*

$$x_i\in A_i\ \text{ or }\ x_k\in B_k\qquad\text{for all other parts } i,k,\ \text{also for } i=k.$$

*The new space is the image of the old one when $e$ is forgotten, and forgetting $e$ is a homotopy equivalence.*

*Proof.* Let $Q$ be given by the rules without $e$, and put $X_0=Q\cap\prod A_i$ and $X_1=Q\cap\prod B_i$. The old space is $X_0\times\{0\}\,\cup\,X_1\times\{1\}\,\cup\,(X_0\cap X_1)\times[0,1]$. Forgetting $e$ shrinks the cylinder onto $X_0\cap X_1$ and gives $X_0\cup X_1$, which is a homotopy equivalence of finite complexes. A point of $Q$ lies in $X_0\cup X_1$ when all $x_i\in A_i$ or all $x_k\in B_k$. This says that for all $i,k$ one of $x_i\in A_i$, $x_k\in B_k$ holds. $\square$

The new rules are again rules on pairs. After halving every step they are studs. Bars with one position can be dropped at once. So in every bound only bars with at least three positions count.

**Corollary.** *A closed $d$-manifold that is not homotopy equivalent to a torus needs (bars with at least three positions) + 2(wheels) ≥ 2d+1, also as a piece of a larger space. A closed surface of genus at least two from bars alone has at least 15 positions in all, however many bars are used. The machine with five studs and 126 poses attains this.*

**All three mixtures occur for every genus $g\ge2$.** Put $h=g-1$.

| Parts | Positions | Rules | Poses |
|---|---|---|---|
| five bars | 3, 3, $2g-1$, 3, 3 | Theorem 3 | $70h+56$ for odd $h$, $70h+64$ for even $h$ |
| wheel $c$, bars $b,d,e$ | $4h$, 3, 3, 3 | not $b=d=1$. Not $b=0$ with $4\mid c$. If $e=1$, then $b\le1$ and $c\not\equiv2$ modulo 4 | $70h$ |
| wheels $c,b$, bar $e$ | $4h$, 4, 3 | not $b=0$ with $4\mid c$. If $e=1$, then $b\ne2$ and $c\not\equiv2$ modulo 4 | $38h$ |

*Proof.* As for Theorem 3. The two rings are now the wheel $c$ and either the ring $(b,d)$ or the wheel $b$. The rule on $b$ and $c$ removes $h$ open disks from the torus. Their closures are disjoint, and they are exactly what the layer $e=1$ keeps before that rule is applied. $\square$

With $g=2$ the last line is the machine with two dials and a slide. It has 11 positions. This is the least total when wheels are allowed. By the corollary, ten positions or fewer leave only one bar with two wheels or three wheels, in the five sizes listed in the table of searches below. A complete search excludes them.

**Branched tracks.** The number five belongs to straight tracks. On two branched tracks a single pair rule can cut out any closed subset. By a theorem of Kuperberg every closed orientable surface except the sphere embeds in a product of two graphs, and by a theorem of Cauty a closed surface without orientation does so exactly when its genus is at least six (both in [Koyama, Krasinkiewicz and Spież, Theorems 1.3 and 1.4](https://arxiv.org/pdf/0712.3470)). So two parts on branched tracks already give every orientable genus from one on.

## Repair 4: wording

* In the proof of Theorem 1(a) replace "From any pose move the halfway bars to 0 and then bring the other bars to 0 one at a time." by "From any pose move the halfway bars to the end −1 and then bring the other bars to −1 one at a time."
* In Theorem 2(d) write "a closed connected d-manifold $M$".
* In "Bars, studs and the space of poses" write "Bar $i$ slides on its own straight track and has positions $0,1,\dots,m_i$ with $m_i\ge1$."
* In the paragraph on circular tracks add after the formula: "For $k\le c$ there is nothing to prove, because $c\le(N+c)/2$."

## Is it known?

* **The ring of $n$ bars.** [Servatius, Droms and Servatius](https://users.wpi.edu/~bservat/surface.pdf) found this very surface in 1989, as the squares of the $n$-cube in the directions of neighboring pairs, with genus $1+(n-4)2^{n-3}$. They use it to find surface groups in the group of an $n$-gon. The note should cite them.
* **Five in the work of Crisp and Wiest.** [Their Theorem 3](https://arxiv.org/pdf/math/0303217) cuts every orientable surface of genus at least two by curves with five labels, where the labels of crossing curves are neighbors in a pentagon. This is a statement on groups. The labels are circles and not straight tracks, and the surface is not embedded. It gives neither direction of the five-bar theorem. [Crisp, Sageev and Sapir](https://arxiv.org/pdf/0707.1144) study which graphs allow such surfaces and do not count coordinates.
* **Products of graphs.** See the paragraph on branched tracks. There one rule may use two whole branched tracks. In [Generalized manifolds in products of curves](https://arxiv.org/pdf/0802.3343) a closed $n$-manifold in a product of $n$ curves has first Betti number at least $n$, and equality gives the torus. This resembles the case of equality here but has other hypotheses.
* **The bound for the halfway rule.** There it says that a flag complex with a hole of dimension $d-1$ has at least $2d$ points. This is a known fact on flag complexes, see [Athanasiadis](https://arxiv.org/pdf/0807.4369) for spheres. The note's Theorem 2 extends it to longer tracks.
* A short search found neither Theorem 2 nor the count of five elsewhere. Priority is not claimed.

## Checked by machine

`lab/manifold_bars_review.py` shares no code with the program of the note. It starts from the rules, lists all legal poses and walks around every link.

* Genus 2 to 8 for each of the three mixtures: connected, every link one circle, orientable, Euler characteristic $2-2g$. For five bars the poses number 126 for genus 2 and 204 for genus 3.
* 300 random machines with up to two wheels: no homology above $s/2+w$, and for $s+2w=4$ or $6$ the top Betti number equals the number of free tori.
* 200 random machines with a two-position bar: the same Betti numbers after the bar is dropped.

Separate complete searches used a SAT solver and looked for a closed surface of genus at least two as the whole space *or as a separate piece* of it.

| Positions | Result |
|---|---|
| bars 2,3,3,3,4 and 2,2,4,4,4 and all totals up to 14 with five or six bars | none, as the corollary says |
| bars 3,3,3,3,3 | 372 pieces: 240 of genus 2, 120 of genus 3, 12 of genus 5, with at least 126, 140 and 152 poses. All are orientable. This confirms the table in the note, and it also covers pieces of larger spaces. |
| bars 4,3,3,3,3 | 2028 pieces, all orientable, again only of genus 2, 3 and 5 with the same least numbers of poses. So a fourth position on one bar adds no genus. |
| wheels 3, 3 and bar 3 or 4. Wheels 3, 4 and bar 3. Wheels 3, 3, 3 or 3, 3, 4 | none, so nothing below 11 positions in all |
| wheels 4, 4 and bar 3 | genus 2 with 38 poses |

## Reproduce

~~~console
python -B lab/manifold_bars_review.py --genus 2 --wheels 2
python -B lab/manifold_bars_review.py --dodecahedron
python -B lab/test_manifold_bars_review.py
~~~

The searches need an external solver and are not repeated by the test.

## What stays open

* Theorem A, the equality case for wheels and the deletion of two-position bars are proved here and have had no second reading.
* The statement that a fourth position on two bars adds only genus four rests on one solver run. The example of genus four was checked.
* Whether straight bars can give a closed surface without orientation. With five bars that have 3, 3, 3, 3 and at most 4 positions they cannot.
* The least number of bars for a closed hyperbolic three-manifold. With wheels allowed the bound reads $s+2w\ge7$.
* Nothing here is checked by Lean or built.
