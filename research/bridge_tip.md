# Every four-dimensional cone with departure permits both prescribed ends

Let $L$ be a finite three-dimensional polyhedron. In the [exit model](exit_links.md), the following conditions on its closed cone $CL$ are equivalent.

1. Every continuous path lifts with its original clock from every prescribed initial pose on some device.
2. Some device permits every such lift with **both endpoint poses prescribed independently**.
3. $L$ is a compact connected PL three-manifold with boundary allowed, possibly with some projective-plane boundary components capped by cones, and deleting those cone tips leaves a manifold with finite fundamental group.

Each device has a second-countable pose manifold without boundary and a continuous decoder semialgebraic in open Euclidean charts. Hidden movement is unpriced. Reversal resets a motion. The theorem concerns existence, allowing a different device and dimension in each direction. It imposes neither a section nor continuous choice of solutions across requests.

The [classification with a free final pose](many_shells.md#classification-and-sharpness) proves the equivalence of 1 and 3. Condition 2 implies 1. We prove the remaining implication with a **noncompact** pose manifold. At positive cone radius $r$, an extra coordinate $t$ can reach passages joining different copies of a sphere reading. Each passage lies beyond $t=1/(2r)$. Consequently no passage accumulates at a pose reading the cone vertex. This allows independent choices of the sheet at the two ends of a path that avoids the vertex. At the vertex we use a single sheet and the original suspension.

In particular take $S^3\subset\mathbb C^2$, multiply both coordinates by a primitive cube root of unity, and remove three small open balls centered at a free orbit. The cone on the quotient admits arbitrary prescribed endpoint poses, even though all three boundary spheres are permuted transitively. The construction never requires that cyclic action to lift to the sphere of the original decoder.

## A transfer through open passages

The argument works more generally. Let $M$ be a compact connected PL manifold of dimension $d\ge3$, with interior and individual boundary components called strata. Assume these are simply connected. Let a finite group $G$ act effectively by PL homeomorphisms. Suppose a continuous semialgebraic surjection $F:S^a\to M$ has the following properties.

* Every continuous path lifts with its own clock from every prescribed start. The full preimage of each stratum is path connected.
* Some open source chart over the interior has the product projection model. On **each** boundary component some open source chart has the definite fold model. In semialgebraic coordinates the two models are
$$
 (y,b)\mapsto y,\qquad
 (u,w)\mapsto (u,|w|^2),\quad
 u\in\mathbb R^{d-1},\quad w\in\mathbb R^{a-d+1}.
$$
  The first uses $b\in\mathbb R^{a-d}$. The charts need only cover small neighborhoods and can omit other preimages. A boundary chart supplies an interior product patch by taking $w\ne0$ there.

**Transfer.** Under these assumptions $C(M/G)$ has lifting with both endpoints specified. Take a semialgebraic model of the finite quotient, for example by subdivision. The orbit map is open since saturating an open set is a union of translates. It lifts from every prescribed start by [finite-fiber path lifting](cone_fold.md#building-the-cone-device). This includes paths through stabilizers.

For the application, take $M=P_k$, the universal cover of the regular part of $L$ with its projective-plane ends filled upstairs. Here $P_k$ is a three-sphere with the interiors of $k$ disjoint balls removed. The finite deck action extends by coning the triangulated sphere ends. At a projective-plane end the orientation character restricts nontrivially, so its fundamental group injects into that of the regular part and the lifted ends are spherical. Filling them does not change the covering space's fundamental group. The [classification](many_shells.md#classification-and-sharpness) gives the stated $P_k$, with $L=P_k/G$.

For $k=0$ use the identity on $S^3$. For $k=1$ project $S^4\subset\mathbb R^3\times\mathbb R^2$ to the first three coordinates. The remaining direction can be held fixed along a lift. It collapses at the wall, with the squared norm of those last coordinates giving the normal fold coordinate. For $k\ge2$ use the [disk joining construction](shell_prior.md#counting-the-holes-and-checking-connectivity) on $S^4$. Its preimages have the stated connectivity. Each of the bottom walls has a fold patch by negating both complex coordinates in the [top chart](shell_prior.md#making-a-disk-where-the-height-has-a-unique-maximum). On the joined top wall retain a smaller unused disk of such points when choosing the finitely many cuts. The interior of $P_k$ is simply connected by avoiding the ball centers in a filling disk and pushing out through collars. Each wall is a sphere. Thus the transfer suffices for every case of 3.

## Preparing disjoint passages

Index copies of the sphere by $i\in G$, with raw direction $iF(x)$ before passing to the quotient. We will connect every ordered pair $i,ib$ with $b\in G\setminus\{1\}$. For each such $b$ and each stratum $S$ choose a point $p=p_{b,S}$ in $S$ with trivial stabilizer. Use different free orbits for all choices.

Such points are dense. Triangulate the finite PL action equivariantly, as in [Lange, Section 2.1](https://arxiv.org/pdf/1507.02395#page=2). An element fixing a relatively open subset in a stratum fixes a top simplex or a boundary facet pointwise. A boundary facet has just one incident top simplex. From a fixed top simplex propagate across facets, using connectivity of the manifold through top simplices, to obtain the identity. Each nonidentity fixed set is therefore closed and nowhere dense in each stratum.

The finitely many points $p,b^{-1}p$ are all distinct. Arrange that each has a small chart of the indicated kind for $F$. Indeed choose the same number of distinct chart values in each stratum, then move this finite list by a semialgebraic homeomorphism of $M$ and postcompose $F$. On a stratum of dimension at least two one can move one point at a time by short chart translations avoiding the other marked points, using intermediate unused positions if necessary. Taper translations to zero near the chart boundary with Lipschitz constant of the displacement less than one. At a wall use a half chart and tangential translations, extended across the boundary plane by reflection for the invertibility argument. These moves preserve all hypotheses.

For each $(b,S)$ choose a small connected open neighborhood $O$ of $p$ relative to $M$, and an open source model $Z$ with two open embeddings $j_0,j_1:Z\to S^a$ satisfying
$$
 F j_0=f,\qquad b F j_1=f,\qquad f:Z\to O .
$$
The two charts concern the points $p,b^{-1}p$ respectively. Shrink neighborhoods so that the images of **all** these embeddings in a single sphere are pairwise disjoint. Use the product or fold map for $f$, with a small open box of unused coordinates in the product case. At a wall different base charts cause no problem. If their transition is $(u,h)\mapsto (U(u,h),H(u,h))$ with $h\ge0$, lift it by keeping the unit direction of $w$ and replacing its norm by $\sqrt{H(u,|w|^2)}$, taking zero where $w=0$. This is continuous in both directions because the transition preserves the boundary. Shrink $O$ so all such small spheres fit in both charts. The map $f$ allows arbitrary-start lifts within $O$, by holding unused coordinates or the unit direction fixed, choosing any direction at a zero start.

## Two families of controls

By the [chart control construction](cone_endpoints.md#constructing-the-controls-for-a-general-link) there is an open box of controls $u$ containing zero and a continuous semialgebraic family of homeomorphisms $P_u$ of $M$, preserving the strata and equal to the identity at zero. The adjusted direction $P_u F(x)$ has lifting with both endpoints prescribed in $(x,u)$. All homeomorphism families used here have continuous semialgebraic inverses depending on the parameters.

We also need a family $Q_{c,v}$ with two properties.
$$
 Q_{\ell c,v}=\ell Q_{c,v}\ell^{-1}\quad(\ell\in G),\qquad
 \text{for each }y,y'\text{ in one stratum, some }(c,v)\text{ has }Q_{c,v}y=y'.
$$
Use the transport block $V$ of the same chart argument. It has an open box of parameters and sends a marked point of each stratum anywhere in that stratum. Thus $T_v=V_{v_2}V_{v_1}^{-1}$ has the required transitivity for $v=(v_1,v_2)$, with $T_0$ the identity. Use $c\in\mathbb R^G$ with the left permutation action on basis vectors $e_j$. Take a continuous semialgebraic cutoff $\rho$ on $[0,\infty)$ equal to one at zero and zero on $[1/3,\infty)$. Within distance $1/3$ of $e_j$ put
$$ Q_{c,v}=j\,T_{\rho(|c-e_j|)v}\,j^{-1}. $$
Use the identity elsewhere. The neighborhoods are disjoint, and at $e_1$ we recover the whole family $T_v$. Neither the controls nor the target action need be free.

## The pose manifold

First work before the finite quotient. Each principal piece, indexed by $i\in G$, has the following coordinates.

* The suspension $S^{a+1}$ has coordinate $s\in[-1,1]$ and direction $x\in S^a$ forgotten at the two poles. Write $r=1-|s|$.
* A real number $t$ satisfies $\tau=rt<1$. This is an open condition even at the poles.
* The independent coordinates are $u,c,v$ as above and a circle parameter $z$.

Read radius $r$. At positive radius read in $M$ the direction
$$
 m=Q_{c,v}\,i\,P_{\chi(\tau)u}F(x)
$$
where $\chi:\mathbb R\to[0,1]$ is continuous semialgebraic, one at zero and zero for $\tau\ge1/2$. At zero radius the reading is the cone vertex.

For each $(i,b,S)$ use one passage chart with coordinates
$$ -1<s<1,\qquad -1<\lambda<2,\qquad q\in Z,\qquad u,c,v,z . $$
Here $Z,j_0,j_1,f$ come from $(b,S)$. Use radius $1-|s|$ and direction $Q_{c,v}\,i\,f(q)$. Make exactly the following identifications, preserving $s,u,c,v,z$.

| Part of passage | Principal piece | $\tau=rt$ | $x$ |
| --- | --- | --- | --- |
| $-1<\lambda<0$ | $i$ | $1+\lambda/2$ | $j_0(q)$ |
| $1<\lambda<2$ | $ib$ | $(3-\lambda)/2$ | $j_1(q)$ |

Both overlaps lie in $1/2<\tau<1$, so the readings agree. For each principal piece and each $(b,S)$ just one outgoing overlap uses $j_0$ and just one incoming overlap uses $j_1$. This remains true when $b^2=1$ because reverse passages are separate.

These charts form a Hausdorff manifold. Each identification is a homeomorphism between open sets. The quotient map from the finite disjoint union is open. Its equivalence relation is closed, since all overlap graphs are closed relative to the corresponding products and no equivalence class has more than two elements. Indeed at an entrance or exit where $\lambda$ tends to $0$ or $1$ from an overlap, $\tau$ tends to the excluded value $1$ in the principal piece. At the other ends the passage itself has no limit. A limit at a pole is impossible within a passage, and an approach to the edge of $Z$ has no limit there either. For a limiting pair in both charts continuity preserves the formulas. Closedness of the relation and openness of the quotient separate any two distinct classes. Second countability follows from the same open quotient and finite atlas pieces. In particular the model acquires no boundary at the cuts. Each principal piece is connected by first moving $t$ to zero, and the passages connect all the pieces.

Let $\ell\in G$ multiply $i$ on the left on every principal or passage chart and permute $c$ by the same action. The reading in $M$ transforms by $\ell$. Independently identify $(s,z)$ with $(-s,-z)$, preserving all other coordinates. Both operations respect the overlaps. These commuting actions give a free finite action, since the principal or passage label separates all nonidentity deck translates and the circle separates the hemisphere switch. Take its quotient and read directions in $M/G$. Local charts disjoint from their other translates give the required semialgebraic decoder charts. Continuity at the poles follows from $r\to0$.

## Exact departure and arrival

Choose upper-hemisphere representatives for the two given poses. Use $s=1-r$ throughout and join circle coordinates freely. We can replace a representative by a deck translate whenever needed, translating a completed adjacent lift as well. This does not change the path in the final quotient.

**Leaving a passage.** A prescribed pose represented only in a passage has positive radius. On a sufficiently short initial interval keep $u,c,v$ fixed and lift the orbit direction to $M$ from that representative's direction. Undo $Q_{c,v}$ and $i$. By continuity the result stays in $O$ on a short interval. Lift it by $f$ from the given $q$. Independently move $\lambda$ to $-1/2$ in that same time. This ends in a principal piece. The reverse argument works at the finish. Choose the two short intervals disjoint and with positive radius throughout, leaving a nondegenerate interval to handle. The argument applies even at $\lambda=0,1$ and to readings that repeatedly touch the wall.

**If the remaining interval meets radius zero**, choose the two principal representatives in a single piece $i$ by translating the last one. Join the box and vector coordinates continuously between their endpoint values. Join the prescribed $t$ values with $rt<1$ by fading each to zero near its own endpoint, possible by continuity and strict inequality there. Each component of positive radius has at most one prescribed clock endpoint. On such a component lift the orbit direction to $M$ from the specified end, undo the continuous homeomorphisms $Q_{c,v}\,i\,P_{\chi(rt)u}$ and lift by $F$. Use reversal for a specified last pose. With no prescribed end, choose one interior time and pose, then proceed both ways along compact exhaustions. The sphere coordinate is forgotten at the poles, so this gives continuity at every zero, including accumulations, with the other parameters already continuous. No passage is needed during this part.

**If the radius stays positive**, lift the direction to $M$ from the given initial representative. Denote this lift by $m(s')$, with $s'$ now clock time. Change the final representative by a deck transformation to agree with its final value. Write $i,j$ for the resulting two principal labels. They may differ even for a constant direction.

One elementary operation inside a principal piece will be used several times. With $u,c,v,\tau$ prescribed continuously, $\tau<1$, lift from either single endpoint by undoing the homeomorphisms in the reading and applying $F$. Here $t=\tau/r$ is finite on every closed interval in use. In particular spend a short prefix and suffix moving $\tau,u$ to zero and moving $c,v$ to any desired common values, working from their respective prescribed poses. On the remaining interval, with $\tau=0$ and $c,v$ fixed, a path in a single piece $i$ can be lifted **between** prescribed endpoints using $P_uF$ after undoing $Q_{c,v}i$. This finishes the case $i=j$.

Suppose $j=ib$ with $b\ne1$. Pick any time in the middle third and let $S$ be the stratum containing $i^{-1}m$ then. Choose the common $c,v$ above so that $Q_{c,v}$ takes $i p_{b,S}$ to that value of $m$. They belong to the same stratum. On a short closed window about this time
$$ i^{-1}Q_{c,v}^{-1}m(s')\in O . $$
Use $f$ to lift this path from any compatible starting point in $Z$. During the window move $\lambda$ from $-1/2$ to $3/2$ with $u=0$. This crosses the entire passage with the requested reading. Both ends now belong to principal charts with $\tau=3/4$.

On two short adjacent intervals just outside the window, work outwards from those passage ends by the elementary one-ended operation, moving $\tau$ to zero with $u=0$. Choose the window, adjacent intervals, prefix and suffix short enough to leave two nondegenerate gaps. Fill the first gap by the adjusted two-end result in piece $i$ and the second in piece $j$. Every change of a control took place during the prescribed path. No constant subinterval of the visible motion was needed.

This proves the transfer and the theorem. In particular, even if a fixed positive radius is extremely small, the finite value $t=3/(4r)$ at a passage approach is permitted. A **single** lift never has to cross infinitely many passages at radii tending to zero. The case split above uses at most two endpoint exits and one internal crossing, and a motion meeting the vertex needs no internal crossing at all.

## What the proof leaves open

The noncompact coordinate is essential to this argument. We do not know from it whether a compact source always suffices, whether the minimum departure dimension also permits prescribed ends, or how to select lifts continuously across parameter families. The [twofold construction](shell_action.md) uses a different method based on symmetric attachments, and the [two-wall constructions](shell_quotient.md) give smaller explicit dimensions in those cases. The present theorem is for the mathematical pose model. It supplies no finite travel bound, fabrication tolerance, or physical trial.
