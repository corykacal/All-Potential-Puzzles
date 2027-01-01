# Four coordinates and nine moving bodies

Two different counts matter for a loop puzzle. **Four real coordinates suffice for a fixed finite union of rational boxes with an undecidable loop problem.** Realizing the topology by freely moving solids in ordinary three-space imposes extra conditions. The [eleven-body construction](eleven_bodies.md) can be reduced to **nine** while keeping the given two-complex itself as a strong deformation retract. This is an upper bound for the plate and bar layout, with no restriction on the number of facets. With spatial selectors the [full captive bound drops to six](ray_hardware.md), or [four from setup](four_bodies.md). The coordinate threshold below holds independently of any assembly.

## The coordinate threshold

The input is a word in finitely many fixed based loops, including their reversals. The question is whether the concatenated loop can deform continuously to the constant loop with basepoint fixed. No travel budget is imposed.

**Four suffice.** [Dranišnikov and Repovš, pp. 145–147](https://doi.org/10.1017/S0004972700012338) give a proof of Stallings' embedding theorem up to homotopy. In particular every finite two-complex is homotopy equivalent to a polyhedron embeddable in $\mathbb R^4$. Their corollary explicitly realizes every finitely presented group. Apply this to the [finite complex $P$ for a presentation with unsolvable word problem](loose_dimension.md#a-fixed-mechanism-with-an-undecidable-loop-question). There are maps

$$P\xrightarrow{f} Z\xrightarrow{\ h\ } P,\qquad Z\subset\mathbb R^4,\qquad h f\simeq\mathrm{id}_P,$$

where $h$ is defined on $Z$. Restrict $h$ to the compact image $f(P)$ and extend that restriction to a neighborhood $U$ of the image. This uses only the neighborhood extension property of a finite polyhedron. Cover $f(P)$ by finitely many closed rational boxes inside $U$, with their interiors covering the image. Write $Q$ for their union. The composite through $Q$ still induces the identity on fundamental groups up to basepoint transport.

Thus $f$ induces an injection $\pi_1(P)\hookrightarrow\pi_1(Q)$. We may take the generator representatives to be fixed rational polygonal loops. Indeed choose a common triangulation of the boxes with rational vertices, change the basepoint to a vertex along a path and use edge paths. A solver for words in these loops would solve the original word problem. Equality of the entire groups is unnecessary.

**Three cannot suffice.** Suppose the same homotopy identity factored through any subset of $\mathbb R^3$. Repeat the extension argument. Take a compact smooth three-manifold with boundary inside $U$ containing the image in its interior, by using a positive regular superlevel of a smooth compactly supported function in $U$ equal to one near the image. The group of $P$ would inject into a compact three-manifold group. Such groups have solvable word problem by [Aschenbrenner, Friedl and Wilton, Theorem 4.1](https://arxiv.org/pdf/1405.6274#page=15). This passes to any finitely generated subgroup with fixed generator images. In particular every finite union of closed rational boxes in three dimensions has solvable word problem, by applying this argument to the identity of its triangulation.

These facts give the sharp threshold for box unions. They apply to **joint coordinates**. A single rotating solid already has six local pose coordinates. The lower bound says nothing about the minimum number of freely rotating bodies.

## A five-bar encoding of the given complex

Use any nonempty finite simplicial complex of dimension at most two. As in [the color representation](loose_dimension.md#two-readings-per-color), subdivide barycentrically and color each nonempty face by its size $i\in\{1,2,3\}$. Each simplex now corresponds to pairwise comparable faces. Give every face $w$ a distinct integer $p_w$ between $1$ and $P-1$, and write $a_w=p_w/P$. No primality is needed here.

Keep the three marks $s_i=a_wt_i$ at positive mass $t_i$ and $s_i=0$ at zero mass. The mass vector $t$ lies in the standard triangle $\Delta=\{t\ge0:\sum_i t_i=1\}$. Replace all mass and auxiliary bars by just two readings

$$
u=A\cdot t,\qquad v=B\cdot t,\qquad
A=(2,1,0)/2,\qquad B=(q,1,0)/q,\qquad q=2P^4+3 .
$$

The projection of $\Delta$ to $(u,v)$ is a nondegenerate triangle since $1/2\ne1/q$. In particular these two numbers determine all three masses. Use five bars for $u,v,s_1,s_2,s_3$ and four plates as follows.

| Plate | Input bars | Other bar columns tested |
|---|---|---|
| Mass | $u,v$ | $s_1,s_2,s_3$ |
| Pair $i,j$ for each $i<j$ | $s_i,s_j$ | $u,v$ |

The mass plate tests membership in the following set at each mark column $i$.

$$
\bigcup_{w\text{ of color }i}
\{(A\cdot t,B\cdot t,a_wt_i):t\in\Delta\}
\quad\cup\quad
\{(A\cdot t,B\cdot t,0):t\in\Delta,\ t_i=0\}.
$$

These are triangles sharing the entire last segment. An absent color leaves just that segment, forcing zero mass. The three tests recover the **same** mass vector by injectivity. They impose the simplex condition and the three individual mark rules without a separate equality plate.

## The pair checks

For $i<j$ write $k$ for the remaining color. On the pair plate use the triangle test of [two projections](eleven_bodies.md#two-projections-reject-every-false-match) twice, with $C=A,B$ respectively. In coordinates $(s_i,s_j,C\cdot t)$ each comparable pair $w,z$ supplies the triangle with corners

$$ (0,0,C_k),\qquad (a_w,0,C_i),\qquad (0,a_z,C_j). $$

Include the common apex and every single-color segment from it even for faces with no partner. Actual comparable pairs pass using the masses as coefficients. With zero mass on either selected color the segment or apex suffices.

Suppose a forbidden pair $w,z$ of positive masses passes. A witness $w',z'$ for the first test would satisfy

$$
(A_i-A_k)t_iR+(A_j-A_k)t_j S=0,\qquad
R=p_w/p_{w'}-1,\qquad S=p_z/p_{z'}-1.
$$

Neither difference is zero, since one zero forces the other and would identify the forbidden pair. The second test gives the same equation with $B,R',S'$ from a possibly different witness. Division yields

$$
\frac{(B_j-B_k)/(B_i-B_k)}{(A_j-A_k)/(A_i-A_k)}
=\frac{R'S}{S'R}.
$$

The right side has reduced denominator at most $P^4$. Each of the four factors has numerator and denominator of magnitude at most $P$. In pair order $12,13,23$ the left sides are

$$\frac{2}{q},\qquad \frac{1}{q-1},\qquad \frac{q}{2(q-1)}.$$

Their reduced denominators all exceed $P^4$ since $q$ is odd. This contradiction rules out every positive forbidden pair. For example $P=8$ gives the three reduced denominators $8195,8194,16388$.

## From readings to loose solids

Each listed three-coordinate test is a union of rational convex polytopes sharing a point. Use the [common-point displacement construction](track_dimension.md#an-exception-in-every-dimension) against its assigned bar. In each row the two input columns are distinct from one another and from every test column. Thus every plate has room for the [ordered first-coordinate contacts](loose_path.md#first-lock-the-orientations-at-zero-gap) that eliminate yaw. No row needs to implement two different tests at the same crossing. The [shared backing and post layout](eleven_bodies.md#geometry-of-a-shared-plate) applies unchanged. Choose the ring radius after determining the sizes of all four rows and five columns.

At zero trim the registered tuples form a copy of the given subdivision. The coordinates are affine on each simplex and recover every positive vertex label and weight. Compactness gives a homeomorphism, including across vanishing weights. The [small-trim collapse](loose_path.md#a-single-collapse-at-all-small-clearances) makes this registered copy a strong deformation retract of the entire captive space under either contact convention. As there, choose rational nominal data and a rational calibration inside the allowed open box for rational parts. The guarantee of independent errors concerns the specified finite offsets. It gives no estimate for the useful size of that box.

The prescribed generator loops in the registered copy are rational polygonal translations. Their null homotopies in the loose mechanism project to null homotopies there, and the reverse implication follows by inclusion. This gives a **fixed nine-mover assembly** with an undecidable loop question, even though the registered loops themselves have positive clearance. Neither finite reachability nor recognizing the triviality of a changing input presentation is the question.

## Scope of the comparison

[King, Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3) already gives full configuration spaces for compact quasialgebraic targets via cabled linkages. It applies to a simplex realization by requiring nonnegative weights summing to one and a zero product on every minimal nonface. The linkage theorem prescribes lengths and maximum lengths. Here solidity, rotations, unwanted collisions and a fixed count of independently moving parts must all be handled. [Ji and Meng, Theorem 4.1](https://arxiv.org/pdf/2309.03142#page=12) give the small-sublevel deformation principle. The mechanical work includes identifying the exact zero set and keeping the captive chart isolated as gaps open.

[Miranda, §2.2](https://arxiv.org/pdf/2502.16855#page=4) studies the projected motion of hinged polyhedral linkages on a chosen embedded component. Projection alone can hide additional motion within each fiber. The deformation here fixes the embedded target throughout, and the body count excludes the stationary enclosure.

For a different physical model, [Bhattacharya and Ghrist, §§3–4](https://arxiv.org/pdf/1710.02871#page=7) translate path homotopy tests into word problems and study tractable examples. Here the constructed space of poses itself carries the difficult group. No historical priority, Lean verification or hands-on test is claimed.
