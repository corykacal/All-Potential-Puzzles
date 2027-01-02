> A second written check of the proof, not in Lean. The [index](../../index/theorems.md) gives the current status.

# Review of [departure_criterion](departure_criterion.md): Sections 3, 4 and 5

**Verdict: SOUND AFTER REPAIR, with Proposition B of Section 2 taken as given.** Proposition B has [its own second reading](departure_criterion_section2_review.md) and everything below on sufficiency depends on it. Two repairs are needed and both are one line: a device must be nonempty, and hypothesis $H_i$ must carry the semialgebraic atlas of the slices. I found no false step in Sections 3 to 5, and no complex on which criterion (*) disagrees with the repo's criteria or with [departure_limits](departure_limits.md).

## 1. The statement I certify

Assume Proposition B. Let $K$ be a finite connected simplicial complex of dimension $d\ge0$, and let devices be nonempty.

1. **Necessity.** If $K$ has a device with departure, then (*) holds. This does not use Proposition B. It needs only local semialgebraic charts, as in exit_links.md: no finite atlas, no compactness, no bound on dimension.
2. **Sufficiency.** If (*) holds, then $K$ has a device with both ends whose source is a closed connected manifold with a finite semialgebraic atlas. So 1, 2 and 3 of Theorem 2 are equivalent.
3. **Corollary 3** as stated.
4. **Corollary 4.** For each fixed $d\ge5$ the finite $d$-complexes that have a device form a recursively enumerable, undecidable set. For $d=4$ the problem is in NP. The NP half rests on geometrization and on the theorem of Lackenby and Schleimer.
5. **Corollary 5** as stated. It rests on Shiota's theorem and on collar_lift.md, which I did not referee.

I do not certify Proposition B, any bound on the source dimension, or any uniform bound on movers.

## 2. Attempts to break the statement

* **Empty source.** The note's model asks for a manifold with a continuous reading. The empty manifold satisfies departure vacuously for every $K$, so $1\Rightarrow3$ is false as written. exit_links.md says "surjection". See Repair 1.
* **Is $L^{(l-3)}$ the right skeleton?** Yes, exactly. Removing one dimension less misses obstructions: for $L=(\mathbb{RP}^2*S^1)\#(\mathbb{RP}^2*S^1)$, $l=4$, the group is trivial after deleting the vertices and infinite after deleting the 1-skeleton. Removing one dimension more rejects spheres: $S^2$ minus its vertices has a free group. The reason is that a face $\lambda$ of $L$ gives $\sigma*\lambda$ of codimension $c-\dim\lambda-1$ in $K$, which is at least three exactly when $\dim\lambda\le l-3$.
* **Boundary.** $T=L^{(l-3)}$ can have codimension only two *inside* $\partial L$ (the vertices of a 3-ball lie on its boundary sphere). So general position inside the boundary fails. The conclusion survives: $L\setminus T$ is a manifold with boundary $\partial L\setminus T$, hence homotopy equivalent to its interior, and in the open manifold $\operatorname{int}L$ the set $T$ has codimension three.
* **A product trap.** $W\times N$ being a manifold does not make $N$ one. The note does not argue that way: it exhibits charts of each slice.
* **Infinitely many visits.** The times spent in the $i$-faces can form a Cantor set. The lift to $Y$ is continuous at a cone point whatever was chosen on the gaps, because $N_\sigma$ is compact and so $\{r<\varepsilon\}$ is a neighborhood basis transverse to $\sigma^\circ$. This is one place where compactness of $N_\sigma$ is really used. The other is Proposition B.
* **Subdivision.** (1) depends only on $|K|$, so (*) must not change under subdivision. Direct proof: a simplex of a subdivision lying inside $\sigma^\circ$, of dimension $j$ less, has link $S^{j-1}*L_\sigma$. For $c\ge3$ removing $S^{j-1}$, which has dimension at most $l+j-3$, leaves $L_\sigma\times\mathbb R^j$, and the other removed faces change $\pi_1$ only as in $L_\sigma$. For $c\le2$ the link is a sphere or ball.
* **Conflict with the repo.** None. bridge_tip.md says it does not know whether a compact source always suffices. Theorem 2 answers yes, without a dimension bound, so the minimum-dimension results in many_shells.md and cone_fold.md are untouched.

## 3. Step table

| Step | Verdict | Own reason |
|---|---|---|
| **Section 3.** Device definition | **GAP** | Empty source. Repair 1 |
| Purity, ridges, connected links | OK | Re-derived in 5.3 |
| $\dim F\le\dim B-3$, $F$ relatively closed | OK | The cited estimate treats one face. Apply it in small balls about points of $F$ over each $(\sigma*\tau)^\circ$. Dimension is local and the union is finite. $F$ is closed because $T$ is a subcomplex |
| $B\setminus F$ simply connected | OK | 5.2 uses only that $F$ is semialgebraic, relatively closed, of dimension at most $n-3$ |
| $\lvert L\rvert\setminus\lvert T\rvert$ connected | OK | Removing open $j$-faces, $j\le l-3$, in increasing $j$: each has a punctured star homotopic to its link in $L$, which is the link of $\sigma*\lambda$ in $K$, connected of dimension at least two |
| Infinite winding contradiction | OK | 5.4 |
| **Section 4.** Scalings, simple transitivity, $r'/r$ and $s'$ | OK | Solved by hand, then checked exactly on 4,000 random configurations |
| $X_i\vert_\tau\cong W_\tau\times N_{\tau,i}$ | OK | $x\mapsto(w(x),t_{w(x)}^{-1}x)$ is the inverse |
| Start: manifold, boundary exactly $B\cap K_{d-3}$ | OK | 5.5 |
| Start: both ends, action, slices, finite $\pi_1$ | OK | 5.5. The multiplier $\sqrt{b(tx)/b(x)}$ is a cocycle |
| Index arithmetic for all stages | OK | Checked for $3\le d<40$, all $i$ and $\dim\tau$ |
| $N_\sigma$ satisfies the hypotheses of Proposition B | **GAP** | Closed, connected, dimension at least two and finite $\pi_1$ are fine. "Semialgebraic" is not in $H_i$. Repair 2 |
| One common $k\ge2$ | OK | Finitely many $\sigma$, and B holds for all large $k$. The argument needs $k\ge2$: for $k=1$ the circle adds to $\pi_1$ and the new pieces have codimension only two, so 5.7 does not apply |
| Gluing, Hausdorff, finite atlas, continuity of the reading | OK | Over $\operatorname{star}^\circ\sigma$ the new space is exactly $\sigma^\circ\times E^1_\sigma$. Two points with equal reading lie in one open Hausdorff piece |
| Proper and onto | OK | Take a sequence of poses whose readings converge. Over $K_i$ use $H_i$. Over $\sigma^\circ$ use compactness of $\{\lvert w\rvert\le\varepsilon\}$ |
| $Y\to K_{i-1}$ | OK | See "infinitely many visits" above |
| $X_{i-1}\to Y$ | OK | The finite choice of intervals needs one line, given in 4.3 |
| Actions extend, agree for nested faces | OK | 5.6 |
| Slices, connectedness, finite $\pi_1$ | OK | 5.7 |
| $X_{-1}$ closed | OK | Proper over compact $\lvert K\rvert$, no boundary |
| **Section 5.** Corollary 3 | OK | Links of $CL$ other than $L$ are PL spheres or balls. For $L$ itself use the boundary remark above |
| Corollary 4, hardness | OK | Section 7, with a direct construction |
| Corollary 4, dimension four | OK | Section 7 |
| Corollary 5 | OK | Shiota's theorem is for definable subsets of $\mathbb R^N$. The embedding of a Hausdorff finite atlas is in bridge_atlas.md and should be pointed to. The count is collar_lift.md with empty boundary |

## 4. Repairs in full

**4.1 (Repair 1).** In the model add "nonempty". Then the reading is onto automatically: lift a path from the reading of one pose to any point of the connected space $|K|$.

**4.2 (Repair 2).** In $H_i$ replace "a connected manifold without boundary, with finite $\pi_1$" by "a connected manifold without boundary with a finite semialgebraic atlas compatible with that of $X_i$, with finite $\pi_1$". *Start.* Near a boundary point the slice is $\{(u,h,v):|v|^2=b\}$, and $(u,v)\in\mathbb R^{l-1}\times\mathbb R^3$, $h=|v|^2$, with $v$ rescaled by $\sqrt{b/h}$, is a semialgebraic chart. Elsewhere it is an open set of $\mathbb R^l$ times $S^2$. *Step.* $N_{\tau,i-1}$ is the union of the open sets $N_{\tau,i}\times S^k$ and $\lambda^\circ\times\{|w|<r_0\}$, and the latter is open in $\lambda^\circ\times E_\sigma$. Both have such atlases, and the transitions are restrictions of the semialgebraic gluing.

**4.3 (one line supplied).** The sets $Z_\sigma$ are compact and disjoint. Take $\delta$ below a third of their least distance and so small that the closed $\delta$-neighborhood $I_\sigma$ of $Z_\sigma$ in $[0,1]$ maps into $\sigma^\circ\times C^\circ N_\sigma$. Each $I_\sigma$ is a finite union of closed intervals, and these are the intervals needed.

## 5. Re-derivations

**5.1 Exit estimate.** Let $p$ read a point of $\sigma^\circ$, $B$ a chart ball about $p$ reading into the open star, $n=\dim B$, $F=B\cap r^{-1}(\sigma^\circ)$, $D:B\setminus F\to|L|$ the direction, $\Gamma$ its graph. For $f\in F$ and $y\in|L|$, lift $t\mapsto(s(f),\varepsilon t,y)$ from $f$. This gives $(f,y)\in\overline\Gamma$, and $(f,y)\notin\Gamma$ because $f\in F$. So $F\times|L|\subset\overline\Gamma\setminus\Gamma$. That frontier has dimension below $n$: make $\Gamma$ bounded and triangulate $\overline\Gamma$ compatibly with $\Gamma$. Since $\Gamma$ is dense, every open simplex outside it is a proper face of one inside it. Hence $\dim F\le n-c$.

**5.2 General position.** Let $F\subset B$ be relatively closed and semialgebraic with $\dim F\le n-3$. A loop in $B\setminus F$ is homotopic there to a PL loop with image $A$. A segment from $b$ to $a\in A$ meets $F$ only if $b=a+\lambda(f-a)$ with $f\in F$, $\lambda\ge1$. These $b$ form a set of dimension at most $1+(n-3)+1<n$. Cone the loop from any other $b\in B$. Points in place of loops give connectedness, already for $\dim F\le n-2$.

**5.3 The three older tests.** *Purity.* Among pairs of maximal faces of different dimension that meet, choose one with inclusion-maximal intersection $\sigma$. In $\operatorname{lk}\sigma$ facets of different dimension share no vertex, so the link is disconnected, and it has dimension at least one. But $B\setminus F$ is connected and its directions cover the link. *Ridges.* $F$ is semialgebraic of dimension at most $n-1$, so at some $f\in F$ it is locally a submanifold of positive codimension. A small ball about $f$ minus $F$ has at most two components, each showing one facet, while departure from $f$ shows all of them. *Links.* For $c\ge2$, $B\setminus F$ is connected and maps onto $L$.

**5.4 The group clause.** With $T=L^{(l-3)}$ let $F$ collect the poses over $\sigma^\circ$ and over $(\sigma*\tau)^\circ$, $\tau\in T$. Then $B\setminus F$ is simply connected and the direction lifts to $g:B\setminus F\to W$, the universal cover of $|L|\setminus|T|$. If the group were infinite, take distinct $w_1,w_2,\dots$ over one $x$, paths from $w_{j+1}$ to $w_j$, and run their projections on $[2^{-j-1},2^{-j}]$ at radius proportional to time. The request is continuous at $0$. Its lift from a pose in $F$ stays in $B$ and off $F$ for small $t>0$. There $g$ of the lift and the chosen path in $W$ lift the same path, so they differ by one deck transformation, and $g$ takes infinitely many values over $x$. But $D^{-1}(x)$ is semialgebraic, hence has finitely many components, and $g$ is constant on each.

**5.5 Start.** Near an open face $\rho$ of codimension at most two, $K_{d-3}$ is $\rho^\circ\times C^\circ(\operatorname{lk}\rho)$ with link empty, one or two points, a circle or an arc. So it is a manifold with boundary. A codimension-two face is in the boundary exactly when its link is an arc, whose ends are ridges in one facet. So the boundary is $B\cap K_{d-3}$. Since $b$ and a collar coordinate $h$ have the same zero set, $(x,v)\mapsto(x,v\sqrt{h/b})$, $0\mapsto0$, is a homeomorphism onto $\{|v|^2=h\}$. Scalings preserve faces, hence $B$, so $|v|^2=b(tx)$ gives continuity where $v=0$. In a slice, $\{v=0\}$ has codimension three, and its complement is the interior times $S^2$. By 5.7 the slice has the group of $|L_\tau|\setminus|L_\tau^{(l-3)}|$.

**5.6 Actions.** Let $\dim\tau\le i-1$. New points over $\operatorname{star}^\circ\tau$ lie over $\sigma^\circ$ with $\tau<\sigma$, $\dim\sigma=i$. By agreement in $H_i$, $t\in\Lambda_\tau$ acts on $X_i|_\sigma\cong W_\sigma\times N_\sigma$ as $(w,n)\mapsto(tw,n)$. In $\sigma^\circ\times E^1_\sigma$ this keeps $[m,w/|w|]$ and changes $|w|=r$ to $r'=r/(r+(1-r)|ts|)$ and $s$ to $ts/|ts|$. The factor $r'/r$ extends continuously and positively to $r=0$, scaling commutes with $G$, and $r'<1$. So the action extends. On $\sigma^\circ$ it covers the action on $K$. Two extensions that agree on a dense set agree, since the space is Hausdorff.

**5.7 Removal lemma and slices.** *Let $Q$ be a manifold without boundary with semialgebraic charts and $P$ a closed subset, in charts semialgebraic of dimension at most $\dim Q-3$. Then $Q\setminus P\to Q$ is bijective on components and $\pi_1$.* Cover the part of a disk or path that meets $P$ by finitely many squares mapping into charts. In one square after another, replace the map by a close PL approximation plus a small vector $v$, blended by a cutoff. The $v$ that fail on the smaller square have dimension at most $2+\dim P<\dim Q$. Small changes keep earlier squares clear. For the slice over $w_0=(s_0,r_0)$, a point of $\sigma^\circ\times E^1_\sigma$, $\sigma=\tau*\lambda$, has $\tau$-mass $1-r_0$, $\lambda$-mass $r_0-|w|>0$ and free direction $\lambda'\in\lambda^\circ$. So the piece is $\lambda^\circ\times\{|w|<r_0\}$, and the added set has codimension $k+1\ge3$. With $k\ge2$ this gives $\pi_1(N_{\tau,i-1})=\pi_1(N_{\tau,i})$.

## 6. Comparison of criteria

| Complexes | Compared with | Result |
|---|---|---|
| All 6,832 connected complexes on at most 5 labelled vertices, dimension at most 3 | lab/exit_links.py | agree |
| All 32,767 pure 3-complexes on 6 labelled vertices | lab/exit_links.py | agree |
| Cones and suspensions of $S^2,\mathbb{RP}^2,T^2$, Klein bottle, disk, Möbius band, annulus | lab/exit_links.py | agree. $\mathbb{RP}^2$ passes, $T^2$ fails |
| 29 named 4-complexes | condition 4 of bridge_atlas.md, programmed separately with a different group computation | agree |
| Cones on all 145 gluings of one tetrahedron and on 409 random gluings of two | the same | agree, none undecided |
| 10 named 5-complexes, 6,225 groups (`D1_review_R4_high.py 5`) | D2 Theorem 1(a),(b) with $T$ empty, full and random | agree |

Named outcomes: cones on $\mathbb{RP}^3$, $L(3,1)$, $L(5,2)$ pass; the suspension of $T^3$ and the cones on $S^2\times S^1$ and $\mathbb{RP}^3\#\mathbb{RP}^3$ fail. **Interacting links:** the cone on $\Sigma\mathbb{RP}^2\#\Sigma\mathbb{RP}^2$ fails although that link is simply connected and every smaller link passes. The same happens with an edge in place of the cone point, and in dimension five for $(\mathbb{RP}^2*S^1)\#(\mathbb{RP}^2*S^1)$. Replacing one summand by a sphere makes them pass.

**[departure_limits](departure_limits.md).** The two notes are consistent, and their conditions are equivalent. D2's purity, ridge condition and (a) with $T$ empty are the first clauses of (*), and D2(b) with $T=L^{(l-3)}$ is the last. Conversely, assume (*). D2(a) follows by removing open faces of codimension at least two in increasing dimension, all with connected links of positive dimension. For D2(b), put back the faces of $L^{(l-3)}\setminus T$ in decreasing dimension. Each time van Kampen's theorem replaces the group by a quotient, since the punctured star is homotopic to a connected link. D2's undecidability uses "trivial or infinite" and D1's uses "finite or not". Both are right. Given Proposition B, D1 answers D2's remaining question 1: yes, finite $\pi_1$ of a closed PL link is enough for its cone.

## 7. Corollary 4 and the cited theorems

**Construction, without citing Markov.** Embed the presentation 2-complex $P$ of $\Gamma$ PL in $\mathbb R^d$, $d\ge5=2\cdot2+1$. Let $N$ be a regular neighborhood and $L=\partial N$, a closed connected PL $(d-1)$-manifold. All of this is computable. Since $\operatorname{int}N\setminus P\cong L\times(0,1)$ and $P$ has codimension at least three, $\pi_1(L)=\pi_1(N)=\Gamma$ by 5.7. The same construction is in [arXiv 2603.23630](https://arxiv.org/pdf/2603.23630), Lemmas 2.5 and 2.6, for manifolds of dimension at least four.

**(*) for $\Sigma L$ is finiteness of $\Gamma$.** The links of $\lambda\in L$ and of a pole joined with $\lambda$ are PL spheres, which pass. At a pole $l=d-1\ge4$ and $\pi_1(L\setminus L^{(l-3)})=\pi_1(L)=\Gamma$ by 5.7. Computed on suspensions of $S^4$, $\mathbb{CP}^2$, $S^2\times S^2$, $\mathbb{RP}^2\times\mathbb{RP}^2$ (pass), $S^3\times S^1$ and $T^2\times\mathbb{RP}^2$ (fail).

**Adian-Rabin.** Finiteness is a Markov property: the trivial group is finite and $\mathbb Z$ embeds in no finite group. It is listed as such in [Poonen's survey](https://arxiv.org/pdf/1204.0299). (*) is recursively enumerable, because it asks for decidable tests and for finiteness of finitely many groups with computable presentations.

**Dimension four.** Edge links are connected surfaces with finite group: sphere, disk or projective plane. In a vertex link, deleting the other vertices deletes interior or boundary manifold points and changes no group. So (*) is condition 4. For NP, take the orientation cover of the truncated link. Positive genus in the boundary forces infinite homology. Otherwise cap the spheres. A closed orientable 3-manifold has finite group exactly when it is elliptic, by geometrization, and recognizing elliptic manifolds is in NP by [Lackenby and Schleimer](https://arxiv.org/pdf/2205.08802). The copy I read numbers this Theorem 12.1, where bridge_atlas.md says 1.1.

**Shiota.** [arXiv 1310.5489](https://arxiv.org/pdf/1310.5489), Theorem 2, gives what Corollary 5 uses, with no dimension restriction.

I read these sources through a page-reading tool, not in full.

## 8. Machine checks

Run from `lab/unified/`, single process: `D1_review_R4_compare.py` (7 s), `D1_review_R4_high.py 4 sub 5 susp` (66 s), `D1_review_R4_random4.py one 1 540` and `two 3 420`, `D1_review_R4_gluing.py`, `D1_review_R4_skeleton.py`, `D1_review_R4_edge.py`. The group engine was first tested on known groups and 3-manifolds. It reports "unknown" when it cannot decide, and that never occurred above. These tests check the criterion and the formulas. They do not check that devices exist.

## 9. Outside my task, for the referee of Section 2

"Controls" takes arbitrary charts $\varphi_j:U_j\cong(-2,2)^n$ and says the displacement vanishes at the edge, so the map is a homeomorphism. That is false for an arbitrary chart. If $\varphi_j^{-1}$ blows up an edge point, for example $(a,b)\mapsto(b/\rho,\rho)$ with $\rho=\sqrt{a^2+b^2}$ and $a$ the distance to the edge, the displacement in $M$ does not tend to zero (`D1_review_R4_chart.py`). Repair: take each $\varphi_j$ to be the restriction of a chart onto $(-3,3)^n$. I read the rest of Section 2 once and saw no other problem, but I did not referee it.

## 10. Remaining doubt

The most doubtful step is Proposition B, which this review assumes. Within my sections the delicate point is that the scaling actions survive each gluing, because that alone makes $X_i$ a product near the next faces. I checked it by hand and in exact arithmetic. Corollary 5 and the NP claim are only as good as the notes and theorems they quote.
