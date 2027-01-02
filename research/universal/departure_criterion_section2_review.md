> A second written check of the proof, not in Lean. The repairs below are in the proof. The [index](../../index/theorems.md) gives the current status.

# Second reading of Sections 1 and 2 of the departure criterion (Proposition B and what it needs)

**Verdict: SOUND AFTER REPAIR.** One sentence of Section 2 is false as written. It says that the chart controls are homeomorphisms of $M$, and for a badly chosen chart they are not even continuous (counterexample in 3.1). The repair is one line: take every chart as the restriction to $(-2,2)^n$ of a chart onto $(-3,3)^n$. Two things that the proof uses without saying them are supplied: the semialgebraic structure of $N$ and of its universal cover (3.2), and the version for the closed cone, which is the finite complex that the exit model asks for (3.3). I found nothing else wrong. I rederived every step and tested the construction numerically on six manifolds. **The repaired statement and its full proof are in Part 7.** They can be used without the rest of this file.

Together with [the review of Sections 3 to 5](departure_criterion_review.md), which assumed Proposition B, this completes the departure criterion, Theorem 2 of [departure_criterion.md](departure_criterion.md). Its assembled form is at the end of 7.14. It rests on two written checks, each of one half. Nothing is in Lean.

## 1. Attempts to break Proposition B

* **Smallest cases.** For a point $N$ the device is $\mathbb R^{k+1}$ with reading $|w|$. A circle has infinite group. For $S^2$ the group is trivial and $V$ may be any $\mathbb R^{k+1}$ with $k\ge k_0$. For $\mathbb{RP}^2$ the group has order two, the flat bundle is not trivial, and the multiple of $V_0$ is really needed. I tested this case with all types of ends (Part 5).
* **Drop a hypothesis.** For the torus with its universal cover the plane, Lemma C(a) fails, because finitely many rounds reach only a bounded part of the plane. With the torus itself in place of $M$, Lemma C(b) fails, because a loop that is not contractible cannot be pushed to a point. So the proof stops exactly where exit_links.md forbids a device.
* **Dimension of the tip fiber.** exit_links.md demands $\dim N\le\dim E-(\dim N+1)=k$. This holds: $k+1\ge2(\nu+1)$, and $\mathbb R^\nu$ contains $A_m$, which a semialgebraic map sends onto $M$, so $\nu\ge n$. In Theorem 1 the tip fiber has dimension $6=11-5$, the largest value allowed.
* **Hidden section.** A continuous section near the tip would send a small copy of $N$ into the complement of the tip fiber in a small ball, which has the homotopy type of $S^k$, and composed with the direction it would be the identity of $N$. Since $k>n$ this is impossible. Neither the note nor Theorem B claims a section, and a continuous rule for choosing the lifts is not claimed either.
* **A prescribed pose whose sphere coordinate lies outside every $A_m$.** Nothing is known about $c$ there. It does not matter, because off the tip the reading is the projection of a product and the sphere coordinate can be moved freely. I tested both directions, from such a pose to the tip and back.
* **Infinitely many visits to the tip.** The zero set may be a Cantor set. The estimate $|m(t)-m_*|\le\rho(t)$ holds on all gaps with the same constant, so continuity at every zero follows at once. I tested a stage of the Cantor set with the direction running through the worst point on every dyadic scale on both sides of every gap.
* **The box of parameters.** The text needs $|v|<1$ in the charts. A first program allowed larger parameters and failed: the chart maps were then not injective. So the bound is needed, and the proof keeps it.
* **Conflict with older results.** None, see Part 4.

## 2. Step table

| Step | Verdict | Own reason |
|---|---|---|
| **Model** | wording | "Onto" or "nonempty" is missing, as in Repair 1 of the first review. departure_criterion.md asks for a finite atlas with semialgebraic transitions, which is more than exit_links.md asks, so it is harmless for existence. Theorem 1 and Proposition B speak of the open cone. See 3.3 |
| **Section 1. Lemma A.** $q^{-1}(V)$ connected and path connected | OK | 7.6. Needs $q$ closed, which compactness gives |
| Partition when $J$ is open at an end | OK | Only local finiteness in $J$ is needed. No limit of $u$ at the missing end is claimed or used |
| Sets $V_i$ of small diameter | OK | Local connectedness of $M$ and Lebesgue numbers on compact pieces |
| Prescribed values at one point or both ends | OK | They are put among the division points, and any point of the fiber lies in $q^{-1}(V_i)$ |
| **Theorem 1.** $q:S^4\to S^2\times S^2$ | OK | Explicit: $z\mapsto(2\sqrt{1-\lvert z\rvert^2}\,z,\ 1-2\lvert z\rvert^2)$ on each disc. Fibers on a half are a point, a circle or a torus. Semialgebraic |
| (i) positive radius | OK | $\{(t,a):a\,q(u(t))=\theta(t)\}$ is a bundle over an interval with fiber $T^2$, hence trivial, and $T^2$ is path connected |
| (ii) near the tip | OK | The minimal rotations are continuous for non-antipodal pairs, and $\varepsilon(t)$ can be chosen continuous |
| Continuity on the whole clock, $Z$ a Cantor set | OK | $\lvert a-a_*\rvert\le\rho$ on all gaps and $\rho\to0$ at every point of $Z$. The reference is constant near each point of $Z$ |
| (iii) ends | OK | The change of reference happens on one compact subinterval, disjoint from $Z$ |
| Reading at $w=0$ | OK | In the cone in Euclidean space the value is $(\lvert w\rvert y,\lvert w\rvert)$ with $y$ bounded. Continuous and semialgebraic |
| Lift lies in the source | OK | $a\in SO(3)^2$ and $w=\rho u\in\mathbb R^5$ by construction, also on $Z$ |
| **Section 2.** Semialgebraic structure of $N$, $M$, $G$ | **GAP**, small | Used and not stated. 3.2 |
| **Controls**: $T^j_v$ is a homeomorphism | **FALSE as written** | Counterexample and repair in 3.1. With the repair it is right, and the inverse has an explicit formula |
| Equivariance $P_{gc}=gP_cg^{-1}$ | OK | 7.4 |
| **Lemma C(a)** | OK | 7.7(a). $Q_0$ depends only on $\delta$ |
| **Lemma C(b)**, the homotopy | OK | It exists because $M$ is simply connected. Semialgebraic approximation relative to the boundary: details in 7.7(b) |
| Lemma C(b), pushing across squares | OK | Both loops agree at the ends of the interval where they differ, so the parameter is continuous. It vanishes at $s=0,1$ |
| Lemma C(b), division by $f$, parameters in the open box | OK | $f$ is bounded below on the compact cube inside the open one, and consecutive loops can be taken as close as needed |
| Lemma C(b), the same $e(s)$ for nearby $z$ | OK | Compactness of $[0,1]$. The last round closes the gap. In Part 7 I use one rule (Lemma 2) in place of a choice of charts |
| **Lemma C(c)**, finite cover, $A$, $\alpha$ | OK | The listed embedding is injective and respects the attachments. $\alpha$ is well defined |
| Lemma C(c), fibers of $q_m$ connected | OK | The fiber is a nonempty $F\subset A_0$ with arcs that end in $F$, and every pair of points of $F$ is joined by an arc |
| $A_m$ locally path connected, as Lemma A needs | OK | Compact semialgebraic. Not said in the note |
| **Embedding** of $G\times A$ in $S(V_0)$ | OK | 7.8(a). Equivariant, injective, semialgebraic |
| Rational classes vanish, so torsion in $\widetilde{KO}(N)$ | OK | Pullback to $M$ is injective by the transfer. Direct argument with the Chern character in 7.8(b) |
| Adding copies of $V_0$ and $\mathbb R^j$ trivializes, all large $k$ | OK | 7.8(b). Every $k\ge k_0$ occurs, which Section 4 needs |
| Semialgebraic orthogonal trivialization | OK | Approximate, average, Gram-Schmidt. Written out in 7.8(c) |
| Tietze, averaging, clipping | OK | The closed box must contain the image of $\alpha$ and lie in the open box $C$ |
| $\Theta$ is a homeomorphism over $N$ compatible with the reading | OK | 7.9. Inverse written out and both compositions checked |
| **Near the tip** | OK | Lemma 7 in 7.10 |
| **Both ends**, all cases | OK | 7.10. Uses $k\ge1$ |
| Hypothesis $\dim N\ge2$ | not used | $n=1$ cannot occur and $n=0$ is trivial |

## 3. Repairs in full

**3.1 Controls.** *The sentence that is false:* "The displacement is $\frac12|v_g|$-Lipschitz and vanishes at the edge, so this is a homeomorphism", for any charts $\varphi_j:U_j\cong(-2,2)^n$. On the open cube it is right. At the edge the displacement tends to zero **in the chart**, and this says nothing about $M$ if $\varphi_j^{-1}$ has no continuous extension to the closed cube.

*Counterexample.* Inside a chart of a surface let $U=(0,1)\times(-1,1)$. Let $H=\{(a,b):a>0,\ a^2+b^2<1\}$. The map $(a,b)\mapsto(r,b/r)$ with $r=\sqrt{a^2+b^2}$ is a semialgebraic homeomorphism $H\to U$. Identify $H$ with $(-2,2)^2$ by a semialgebraic homeomorphism that is $(x_1,x_2)\mapsto(x_1+2,x_2)$ near $(-2,0)$. This gives a chart $U\cong(-2,2)^2$. Near $(-2,0)$ we have $f=a/2$. Take $v=(0,\frac12)$. The point $(r,0)$ of $U$ has $(a,b)=(r,0)$, is moved to $(a,b)=(r,r/4)$, and so goes to
$$\Big(\tfrac{\sqrt{17}}4\,r,\ \tfrac1{\sqrt{17}}\Big)\in U .$$
For $r\to0$ the points $(r,0)$ tend to $(0,0)$, which is not in $U$ and is kept fixed. Their images tend to $(0,1/\sqrt{17})$. So the extension by the identity is not continuous. Script: `departure_review_chart.py`. The first review found the same problem independently.

*Repair, as replacement for the first sentence of "Controls".* "Take finitely many open sets $\hat U_j\subset M$ with semialgebraic charts $\hat\varphi_j:\hat U_j\cong(-3,3)^n$, such that for each $j$ the translates $g\hat U_j$, $g\in G$, are disjoint. Let $U_j=\hat\varphi_j^{-1}((-2,2)^n)$, let $\varphi_j$ be the restriction of $\hat\varphi_j$ to $U_j$, and choose the charts so that the $gU_j$ cover $M$." Such charts exist at every point of $M$. The closure of $U_j$ in $M$ is then the compact set $\hat\varphi_j^{-1}([-2,2]^n)$, the displacement extends continuously by zero to its boundary, and the two closed pieces paste. Details and the formula for the inverse are in 7.4. Nothing else in the proof changes. The older note collar_lift.md has this right, because its charts are defined on closed stars.

**3.2 Semialgebraic structure.** The proof uses that $N$ and $M$ can be treated as compact semialgebraic sets, that $G$ acts semialgebraically and that $(c,y)\mapsto P_c^{\pm1}y$ is uniformly continuous. Supplied in 7.3: a finite semialgebraic atlas gives an embedding, and finitely many evenly covered cubes of $N$ lift to a finite semialgebraic atlas of $M$ on which $G$ acts by identity maps between charts. In Section 4 of departure_criterion.md the manifolds $N_\sigma$ must be known to have such an atlas. This is Repair 2 of [the first review](departure_criterion_review.md).

**3.3 The closed cone.** exit_links.md treats finite complexes, so for the cone itself one needs the closed cone. Add two coordinates: in Proposition B take $X=\{(e,v)\in E\times\mathbb R^2:|e|^2+|v|^2=1\}$, and in Theorem 1 take
$$SO(3)^2\times S^6,\qquad S^6=\{(w,v)\in\mathbb R^5\times\mathbb R^2:|w|^2+|v|^2=1\},\qquad(a,w,v)\mapsto[a\,q(w/|w|),|w|].$$
Both are closed manifolds. Lift the $E$ part, respectively the $(a,w)$ part, as before and let $v=\sqrt{1-\rho^2}$ times a path in the circle. Two coordinates are used because the circle is connected and $S^0$ is not. So the closed cone on $S^2\times S^2$ has a device with both ends on a closed manifold of dimension 12, and the open cone one of dimension 11. Section 4 uses only the part $|w|<1$ of the open form, so it is not affected.

## 4. Consistency with the older notes

* **exit_links.md.** The model is the same up to the wording in the first row of the table. The link tests hold for the cones treated here: $N$ is connected with finite group. Part 7.12 also proves the converse for these cones, so the cone statement is an equivalence.
* **cone_fold.md, unrestricted dimension.** Its deleted-link test needs $\pi_1(L\setminus T)$ finite for subcomplexes $T$ of codimension at least three. If $L$ is a closed PL manifold, removing such a $T$ does not change the group. So this test agrees with "$\pi_1(L)$ finite".
* **cone_fold.md, equal dimension.** By its theorem a source of dimension five for the cone on $S^2\times S^2$ would give a fold $f:S^4\to S^2\times S^2$. At a ridge of $S^4$ the two adjacent facets go to the two different facets at the image ridge, because the map is open there. So $f$ is a local homeomorphism away from the codimension-two skeleton. The complement of that skeleton is connected, so the local degree is constant and $f$ has nonzero degree. But the top class of $S^2\times S^2$ is a product of two classes of degree two, and $H^2(S^4)=0$, so the degree is zero. Hence five dimensions are not enough. The least source dimension for the open cone is between 6 and 11, and there is no conflict.
* **section_links.md.** A section together with departure would need $N$ to be $(n-1)$-connected. No section is claimed.
* **shell_prior.md, cone_endpoints.md.** The wall bound $b_2\ge\min(r,k-1)$ and the remark on sections concern other targets and compact sources. I checked the bound on $\partial(P_k\times D^3)$, which is the first stage of Section 4 over a link $P_k$. It is a connected sum of $k-1$ copies of $S^2\times S^3$, and the bound holds with equality. cone_endpoints.md reaches both ends under a different hypothesis (simply connected strata with path connected preimages), and the two results do not contradict each other.

## 5. Machine checks

The scripts are in `lab/unified/`. They take nothing from the script of the proof itself. All end without a failed assertion. They test the formulas on examples. They do not prove the theorem.

| Command (`python -B lab/unified/...`) | Time | What it tests | Result |
|---|---|---|---|
| `departure_review_chart.py` | 1 s | the counterexample in 3.1 | images tend to $(0,0.2425)$, not to $(0,0)$ |
| `departure_review_cone.py` | 1 s | Theorem 1 for the closed cone, source $SO(3)^2\times S^6$, both ends, zero set a stage of the Cantor set, half of the prescribed poses in the unused half of $S^4$ | 152,812 poses, 1,152 passages through a worst direction. Reading error $6\cdot10^{-8}$ (rounding of a square root at the rim of a disc), $\lvert a-a_*\rvert/\rho\le0.085$ |
| `departure_review_correction.py` | 39 s | Lemma 2 and Lemma 4(b) with the constants of Part 7, for the covers of $\mathbb{RP}^2$, $\mathbb{RP}^3$, $L(3,1)$ | with $\delta=0.0275$ one round arrives on all of 20,000 random pairs for each manifold (error below $10^{-12}$), with all parameters at most $\frac14$. Loops of length up to 6.4 are carried to a point by up to 118 rounds. For $\lvert z-z_0\rvert$ of order $10^{-5}$ and $10^{-7}$ the last round closes up in all six cases. At $10^{-3}$ it does so in only one, so the neighborhoods $Z'$ are small, as a local statement allows |
| `departure_review_lemma_c.py` | 37 s | Lemma C(b) literally as in the note, pushing across 144 or 196 squares | six loops of length 1.7 to 3.4, parameters at most 0.578, $P_\gamma m=y_z$ up to $10^{-15}$ for all $z$ within $10^{-3}$ |
| `departure_review_proposition.py` | 2.6 min | the whole device for all manifolds of the next table except the Poincaré sphere | see the next table |
| `departure_review_proposition.py 2I` | 1.6 min | the same for the Poincaré sphere | see the next table |
| `departure_review_negative.py` | 2 s | two wrong constructions, to see that the checker notices | both are caught. Controls that are not equivariant fail the identity checks (error 1.3). With $c=0$ the reading stays exact, but $\lvert m-m_*\rvert/\rho$ reaches 93 |

In `departure_review_proposition.py` the representation is $V=\mathbb H^2$ with $G$ a group of unit quaternions ($\mathbb H^2\oplus\mathbb H^2$ for the product), the trivialization is $[y,u]\mapsto([y],y^{-1}u)$, and $A_m$ is the unit disc in $T_mM$ with $q_m=\exp_m(\pi\,\cdot)$, whose only nontrivial fiber is the boundary sphere. Checked: $\Theta$ and its inverse, equivariance, independence of the representative, exact reading, and the estimate $|m-m_*|\le\rho$ near the tip. The ends are random, off the tip or at the tip, in all combinations for $\mathbb{RP}^2$ and $\mathbb{RP}^3$.

| $N$ | order of $G$ | dimension of $E$ | poses | largest $\lvert m-m_*\rvert/\rho$ | largest parameter |
|---|---|---|---|---|---|
| $\mathbb{RP}^2$ | 2 | 10 | 75,598 | 0.240 | 0.436 |
| $\mathbb{RP}^3$ | 2 | 11 | 75,661 | 0.215 | 0.338 |
| $L(3,1)$ | 3 | 11 | 7,236 | 0.126 | 0.409 |
| $S^3/Q_8$ | 8 | 11 | 7,196 | 0.199 | 0.534 |
| Poincaré sphere | 120 | 11 | 3,933 | 0.019 | 0.677 |
| $\mathbb{RP}^2\times\mathbb{RP}^2$ | 4 | 20 | 6,918 | 0.128 | 0.433 |

Reading errors are below $2\cdot10^{-12}$. The estimate needs a tolerance $\varepsilon(t)$ that depends on the group: with $\rho/100$ it failed for the Poincaré sphere (ratio 3.9), and with $\rho/1000$ and $\rho/10000$ the ratio is 0.08 and 0.007. This is what "by uniform continuity" predicts. The inverse of $\Theta$ is steep, with local Lipschitz constants up to about 3,300, but continuous: jumps shrink in proportion to the step down to $10^{-9}$.

**Not tested by machine:** a general $N$, the torsion and trivialization step for a general $N$, and the set $A$ of Lemma C(c) as a whole.

## 6. Sources and remaining doubt

Read in extracts, not in full. [Walsh 1975](https://www.ams.org/tran/1975-209-00/S0002-9947-1975-0375326-0/): the abstract says what the note quotes, and the note does not use it. [Delfs and Knebusch 1984](https://msp.org/pjm/1984/114-1/p03.xhtml): the abstract states the semialgebraic Tietze theorem and retractions of semialgebraic neighborhoods. Semialgebraic triangulation is cited as Theorem 9.2.1 of Bochnak, Coste and Roy in [arXiv 1805.03520](https://arxiv.org/pdf/1805.03520), and Tietze as their Proposition 2.6.9 in [arXiv 2110.15613](https://arxiv.org/abs/2110.15613). I did not open the book. The Chern character isomorphism $K^*(X)\otimes\mathbb Q\cong H^*(X;\mathbb Q)$ for finite complexes is in [arXiv math/0504555](https://arxiv.org/abs/math/0504555), 1.6, and $KO(X)\otimes\mathbb Q\cong\bigoplus H^{4i}(X;\mathbb Q)$ in [arXiv 1809.07059](https://arxiv.org/abs/1809.07059). I found no published statement of Proposition B or Theorem 2 in a short search.

**Most doubtful remaining step.** Lemma 4(b) and (c) carry the whole construction: a local choice of a path inside one fiber, and one set $A$ that serves every starting point $m$ at once. I rederived both, and tested (b) on examples, but (c) has been checked only by hand. The semialgebraic facts and the $K$-theory step are standard and quoted. There is no bound on $k_0$, so the source dimension is not controlled. Nothing here is accepted by Lean, and no person has read the proof.

## 7. The repaired statement and its full proof

This part can be used without the rest of the file. The facts quoted from the literature are listed in 7.13.

### 7.1 Conventions

Semialgebraic maps are continuous. A *semialgebraic manifold* of dimension $n$ is a Hausdorff space with a finite cover by open sets $W_i$ and homeomorphisms $\psi_i$ from $W_i$ onto open semialgebraic subsets of $\mathbb R^n$ whose transition maps are semialgebraic. It has no boundary. A map between two such spaces is semialgebraic when it is so in the charts. *Closed* means compact. An example is a closed triangulated PL manifold with its PL charts.

Let $N\subset\mathbb R^p$ be compact. The open cone on $N$ is $C^\circ N=\{(ty,t):y\in N,\ t\ge0\}\subset\mathbb R^{p+1}$, with tip $0$. A point off the tip is written $(y,t)$, with direction $y$ and radius $t$. The cone $CN$ is the part $t\le1$. Since $N$ is compact these are the usual cones. If $N$ is triangulated, $CN$ is the simplicial cone up to a semialgebraic homeomorphism that keeps directions.

A *device* for $K$ is a nonempty second-countable manifold $X$ without boundary with a continuous reading onto $K$ that is semialgebraic in open Euclidean charts of $X$. It has *departure* if every continuous path $[0,1]\to K$ lifts with the same time parameter from every pose over its start. It has *both ends* if in addition the pose over the finish can be prescribed.

### 7.2 Statement

**Theorem B (Proposition B, repaired).** Let $N$ be a closed connected semialgebraic manifold of dimension $n$ with finite fundamental group $G$. Let $M\to N$ be the universal cover, on which $G$ acts. There is $k_0\ge1$ such that for every $k\ge k_0$ there are an orthogonal representation $V$ of $G$ of dimension $k+1$ and a map $R:E\to C^\circ N$ on $E=M\times_GV$ with the following properties.

1. **Structure.** $E$ is a connected semialgebraic manifold of dimension $n+k+1$ and a vector bundle over $N$ with the fiber norm $|[m,w]|=|w|$. The reading $R$ is semialgebraic, proper and onto. The radius read at $e$ is $|e|$, so the poses over the tip are exactly the zero section, a copy of $N$. Multiplying a nonzero $e$ by a positive number does not change the direction that is read.
2. **Product off the tip.** Let $S(E)$ be the set of unit vectors. There is a semialgebraic homeomorphism $\Theta:S(E)\to N\times S^k$ whose first component is the direction read. So $e\mapsto(\Theta(e/|e|),|e|)$ identifies $E$ without the zero section with $N\times S^k\times(0,\infty)$, and $R$ becomes the projection that forgets $S^k$.
3. **Both ends.** Let $\eta:[0,1]\to C^\circ N$ be any continuous path and let $e_0,e_1$ be any poses over $\eta(0)$ and $\eta(1)$. There is a continuous path $\tilde\eta$ in $E$ from $e_0$ to $e_1$ with $R(\tilde\eta(t))=\eta(t)$ for every $t$. In particular $|\tilde\eta(t)|$ is the radius of $\eta(t)$. So the part $|e|<1$ has both ends over the part of radius less than one.
4. **Closed cone.** $X=\{(e,v)\in E\times\mathbb R^2:|e|^2+|v|^2=1\}$ is a closed connected semialgebraic manifold of dimension $n+k+2$. With the reading $(e,v)\mapsto R(e)$ it is a device for $CN$ with both ends.

**Corollary (cones over closed manifolds).** Let $N$ be a closed connected semialgebraic manifold of dimension at least two. Then $CN$ has a device with departure if and only if $\pi_1(N)$ is finite. In that case it has one with both ends whose source is a closed connected manifold.

Finiteness of $G$ makes $M$ compact, and simple connectivity of $M$ is used once, in Lemma 4(b). No bound on $k_0$ is claimed, and no continuous dependence of the lift on the path. If $n=0$ then $N$ is a point and $E=\mathbb R^{k+1}$ with the reading $|w|$ has all the properties. The case $n=1$ does not occur, since the circle has an infinite group. So let $n\ge2$ in the proof.

### 7.3 Step 0. $N$ and $M$ as semialgebraic sets

*Embedding.* Let $\psi_i:W_i\to O_i$ be the charts of $N$. Compose with $q\mapsto q/\sqrt{1+|q|^2}$, so that each $O_i$ is bounded. Let $h_i(x)=\operatorname{dist}(\psi_i(x),\mathbb R^n\setminus O_i)$ on $W_i$ and $h_i=0$ elsewhere. This is continuous. The only case to check is $x_k\to x\notin W_i$ with $h_i(x_k)\ge\eta>0$. Then the $\psi_i(x_k)$ stay in the compact set $\{q\in O_i:\operatorname{dist}(q,\mathbb R^n\setminus O_i)\ge\eta\}$, so a subsequence of $(x_k)$ converges to a point of $W_i$. As $N$ is Hausdorff this point is $x$, a contradiction. The map $x\mapsto(h_i\psi_i,h_i)_i$, with zero blocks where $x\notin W_i$, is continuous and semialgebraic. It is injective, because $h_i(x)>0$ shows that $x\in W_i$ and then the block gives $\psi_i(x)$. Since $N$ is compact it is an embedding onto a compact semialgebraic set. So let $N\subset\mathbb R^p$.

*Universal cover.* Cover $N$ by finitely many chart cubes. A cube is simply connected, so it lifts to $|G|$ disjoint copies in $M$. Take all these copies as charts of $M$. The overlap of two of them projects homeomorphically onto an open and closed part of the overlap of two cubes, because two sections of a covering agree on an open and closed set. A semialgebraic set has finitely many components, and they are semialgebraic. So the transition maps of $M$ are semialgebraic. In these charts the elements of $G$ are identity maps from one copy to another, so $G$ acts by semialgebraic homeomorphisms, freely. $M$ is connected, simply connected, and compact because $G$ is finite. As above let $M$ be a compact semialgebraic subset of a Euclidean space, and measure distances in $M$ by $|y-y'|$.

### 7.4 Step 1. Chart maps (this step contains the repair)

For each $x\in M$ choose a semialgebraic chart $\hat\varphi$ from an open set $\hat U\ni x$ **onto $(-3,3)^n$**, with $\hat\varphi(x)=0$, so small that the sets $g\hat U$, $g\in G$, are pairwise disjoint. By compactness finitely many of them, $\hat\varphi_1,\dots,\hat\varphi_J$, have cores $\hat\varphi_j^{-1}((-1,1)^n)$ that cover $M$. Put $\bar U_j=\hat\varphi_j^{-1}([-2,2]^n)$. This set is compact, hence closed in $M$. That is what the larger cube is for.

For $v\in(-1,1)^n$ and $x\in[-2,2]^n$ let $\tau_v(x)=x+f(x)v$ with $f(x)=1-|x|_\infty/2$. Since $|x|_\infty+f(x)\le2$, $\tau_v$ maps the closed cube into itself, and it fixes the boundary, where $f=0$. It is a bijection of the closed cube with inverse
$$\tau_v^{-1}(y)=y-\lambda v,\qquad \lambda=\min_{i,\pm}\frac{2\mp y_i}{2\mp v_i}.$$
Indeed $\tau_v(x)=y$ means $x=y-\lambda v$ with $\lambda=f(y-\lambda v)$. And $\lambda-f(y-\lambda v)=\max_{i,\pm}\big[(1\mp\tfrac{v_i}2)\lambda-(1\mp\tfrac{y_i}2)\big]$ is strictly increasing in $\lambda$, with the displayed minimum as its only zero. That minimum is nonnegative, so $f(x)=\lambda\ge0$ and $x$ is in the closed cube. So $\tau_v(x)$ and $\tau_v^{-1}(y)$ are continuous and semialgebraic in both variables.

For $v=(v_g)_{g\in G}$ with $v_g\in(-1,1)^n$ let $T^j_v$ be $g\hat\varphi_j^{-1}\tau_{v_g}\hat\varphi_jg^{-1}$ on $g\bar U_j$, for each $g$, and the identity on the complement of the open sets $g\hat\varphi_j^{-1}((-2,2)^n)$. These finitely many sets are closed in $M$ and cover $M$, and the definitions agree where two of them meet, because $\tau$ fixes the boundary of the cube. So $T^j_v$ is a homeomorphism of $M$, and $T^j_v(y)$ and $(T^j_v)^{-1}(y)$ are continuous and semialgebraic in $(v,y)$. Put $(hv)_g=v_{h^{-1}g}$. Then $T^j_{hv}=hT^j_vh^{-1}$, since on $g\bar U_j$ both are $g\hat\varphi_j^{-1}\tau_{v_{h^{-1}g}}\hat\varphi_jg^{-1}$.

A *round* is $T^J_{v^J}\circ\dots\circ T^1_{v^1}$. It has $d_1=J|G|n$ real parameters. For $Q$ rounds let $D=Qd_1$ and $C=(-1,1)^D$, and for $c\in C$ let $P_c$ be the composite of the rounds, the first round acting first. So $P_0=1$, the maps $(c,y)\mapsto P_c^{\pm1}(y)$ are continuous and semialgebraic on $C\times M$, $G$ permutes the coordinates of $C$, and $P_{gc}=gP_cg^{-1}$. Extra rounds with parameter zero change nothing.

### 7.5 Step 2. One round that carries a point to any nearby point

**Lemma 2.** There are $\delta>0$ and a semialgebraic map $\Delta:\{(y,y')\in M^2:|y-y'|\le\delta\}\to[-\frac14,\frac14]^{d_1}$ such that $\Delta(y,y)=0$ and the round with parameter $\Delta(y,y')$ carries $y$ to $y'$.

*Proof.* Let $\chi:[0,\infty)\to[0,1]$ be $1$ up to $\frac54$, $0$ from $\frac32$ on, and linear between. Put $y_0=y$. For $j=1,\dots,J$ define $v^j$ and $y_j=T^j_{v^j}y_{j-1}$ as follows. If $y_{j-1}\in g\hat U_j$ has coordinate $x=\hat\varphi_j(g^{-1}y_{j-1})$ with $|x|_\infty\le\frac32$, let $x'=\hat\varphi_j(g^{-1}y')$, and let the only possibly nonzero entry of $v^j$ be $v_g=\chi(|x|_\infty)(x'-x)/f(x)$. In all other cases let $v^j=0$. In the first case $y_j$ has coordinate $x+\chi(|x|_\infty)(x'-x)$.

By uniform continuity on compact sets there is $\eta>0$ such that the following holds for all $j$, $g$ and all $z,y'\in M$ with $|z-y'|\le\eta$. If $z\in g\hat\varphi_j^{-1}([-\frac32,\frac32]^n)$ or $y'\in g\hat\varphi_j^{-1}([-1,1]^n)$, then both points lie in $g\hat U_j$ and their coordinates differ by at most $\frac1{16}$. Also by compactness there are $\delta=\delta_0\le\delta_1\le\dots\le\delta_J=\eta$ such that $|y_{j-1}-y'|\le\delta_{j-1}$ implies $|y_j-y'|\le\delta_j$, because $|y_j-y'|$ is continuous in $(y_{j-1},y')$ and zero when $y_{j-1}=y'$. So for $|y-y'|\le\delta$ all steps are defined. Since $f\ge\frac14$ where $|x|_\infty\le\frac32$, every entry of $v^j$ is at most $\frac1{16}:\frac14=\frac14$ in absolute value.

The point $y'$ lies in the core of some chart $j$. At that step $|x'|_\infty<1$, so $|x|_\infty<\frac54$ and $y_j=y'$. At all later steps $x=x'$, so nothing moves. Hence $y_J=y'$.

Each $v^j$ is a continuous semialgebraic function of $(y_{j-1},y')$. On the disjoint closed sets $|x|_\infty\le\frac32$ it is given by the formula, on the closed complement of the open sets $|x|_\infty<\frac32$ it is zero, and the two agree where $|x|_\infty=\frac32$ because $\chi(\frac32)=0$. By induction on $j$ the whole parameter is continuous and semialgebraic in $(y,y')$. If $y=y'$ every $v^j$ is zero. ∎

### 7.6 Step 3. Approximate lifting

**Lemma 3 (Lemma A of the note).** Let $q:A\to M$ be a continuous surjection of compact metric spaces with connected fibers. Let $A$ be locally path connected and let $M$ be connected and locally connected. Let $I$ be an interval and let $\theta:I\to M$ and $\varepsilon:I\to(0,\infty)$ be continuous. Then there is a continuous $u:I\to A$ with $|q(u(t))-\theta(t)|<\varepsilon(t)$ for all $t\in I$.

*Proof.* If $W\subset M$ is open and connected then $q^{-1}(W)$ is path connected. Suppose that it were the union of two disjoint nonempty open sets $A_1,A_2$. Each fiber over $W$ is connected, so it lies in one of them, and $q(A_1)$, $q(A_2)$ are disjoint and cover $W$. The map $q$ is closed and $q(A\setminus A_1)\cap W=q(A_2)$, so $q(A_2)$ is closed in $W$, and so is $q(A_1)$. This contradicts that $W$ is connected. So $q^{-1}(W)$ is connected, and it is open in the locally path connected space $A$.

Every $t\in I$ has a neighborhood in $I$ that $\theta$ maps into one connected open set of diameter less than the minimum of $\varepsilon$ on that neighborhood. Exhaust $I$ by compact intervals and use Lebesgue numbers. This gives division points $t_i$, locally finite in $I$, and connected open sets $W_i\supset\theta([t_i,t_{i+1}])$ of diameter less than $\min_{[t_i,t_{i+1}]}\varepsilon$. Choose $u(t_i)\in q^{-1}(\theta(t_i))$ and join $u(t_i)$ to $u(t_{i+1})$ inside $q^{-1}(W_i)$. ∎

If $I$ is not compact the division points may accumulate at a missing end of $I$. Nothing is claimed about $u$ there, and nothing is needed.

### 7.7 Step 4. One family of controls with connected fibers for every starting point

**Lemma 4 (Lemma C of the note).** For a suitable number $Q$ of rounds there are a compact semialgebraic set $A$, a semialgebraic map $\alpha:A\to[-\frac14,\frac14]^D$, and for every $m\in M$ a compact semialgebraic set $A_m\subset A$, such that
$$q_m:A_m\to M,\qquad q_m(x)=P_{\alpha(x)}m$$
is onto and has connected fibers.

*Proof.* (a) *Onto.* $M$ is compact and connected, so there is $Q_0$ such that any two points of $M$ are joined by a chain of $Q_0$ steps of length at most $\delta$, where steps of length zero are allowed. Let $A_0=[-\frac14,\frac14]^{D_0}$ with $D_0=Q_0d_1$. Apply Lemma 2 to each step of a chain from $m$ to $y$. This gives $c\in A_0$ with $P_cm=y$. So $\{P_cm:c\in A_0\}=M$ for every $m$.

(b) *Paths inside one fiber.* Let $Z=\{(c,c',m)\in A_0\times A_0\times M:P_cm=P_{c'}m\}$, a compact semialgebraic set. *Claim: every $z_0\in Z$ has a compact semialgebraic neighborhood $Z'$ in $Z$, a number $Q'$ and a semialgebraic map $\gamma:Z'\times[0,1]\to[-\frac14,\frac14]^{Q'd_1}$ such that for all $z=(c,c',m)\in Z'$ and all $s$*
$$\gamma(z,0)=(c,0),\qquad\gamma(z,1)=(c',0),\qquad P_{\gamma(z,s)}m=P_cm .$$

Let $z_0=(c_0,c_0',m_0)$ and $y_0=P_{c_0}m_0$. The path $\lambda(s)=P_{(1-s)c_0+sc_0'}m_0$ is a loop at $y_0$. Since $M$ is simply connected there is a continuous $H_0:[0,1]^2\to M$ with $H_0(s,0)=\lambda(s)$ and $H_0=y_0$ on the other three sides. It can be replaced by a semialgebraic $H$ with the same boundary values. For this take an open semialgebraic neighborhood $O$ of $M$ in its Euclidean space and a semialgebraic retraction $r:O\to M$. Take a polynomial map $h$ on the square close to $H_0$. The error $b=H_0-h$ is semialgebraic on the boundary of the square and small there. Extend it by $b(z_c+\rho(z-z_c))=\rho\,b(z)$ for $z$ in the boundary, $0\le\rho\le1$, where $z_c$ is the center. If $h$ is close enough to $H_0$ then $h+b$ has values in $O$, and $H=r\circ(h+b)$ is as wanted.

By uniform continuity choose $p$ with $|H(s,\frac{i-1}p)-H(s,\frac ip)|\le\delta$ for all $s$ and $1\le i\le p$. Put $e_i(s)=\Delta\big(H(s,\frac{i-1}p),H(s,\frac ip)\big)$. These are continuous and semialgebraic, and $e_i(0)=e_i(1)=0$ because $H$ is constant on the two vertical sides. The rounds with parameters $e_1(s),\dots,e_p(s)$, applied in this order, carry $\lambda(s)$ to $y_0$.

For $z=(c,c',m)\in Z$ let $\beta(z,s)=(1-s)c+sc'\in A_0$, and let $\mu(z,s)$ be the image of $P_{\beta(z,s)}m$ under **the same** $p$ rounds. Then $\mu$ is continuous, $\mu(z_0,s)=y_0$ for all $s$, and $\mu(z,0)=P_cm=P_{c'}m=\mu(z,1)$. So $|\mu(z,s)-P_cm|$ is continuous and vanishes at $z=z_0$ for all $s$. Hence it is at most $\delta$ for $z$ in the intersection $Z'$ of $Z$ with a small closed ball about $z_0$ and all $s\in[0,1]$. Put $\ell(z,s)=\Delta(\mu(z,s),P_cm)$. It vanishes for $s=0$ and $s=1$. The map $\gamma(z,s)=(\beta(z,s),e_1(s),\dots,e_p(s),\ell(z,s))$ has all properties of the claim, with $Q'=Q_0+p+1$.

(c) *Assembly.* Cover $Z$ by finitely many sets $Z_1,\dots,Z_b$ as in (b), with maps $\gamma_1,\dots,\gamma_b$. Add rounds with parameter zero so that all use the same number $Q$ of rounds. Let $A$ be $A_0$ with the strips $Z_i\times[0,1]$ attached by $(z,0)\sim c$ and $(z,1)\sim c'$ for $z=(c,c',m)$. It is a compact semialgebraic set by the embedding
$$c\mapsto(c,0,0,0),\qquad(z,s)\mapsto\big(\beta(z,s),\ h\,z\otimes\epsilon_i,\ h\,\epsilon_i,\ sh\,\epsilon_i\big),\qquad h=s(1-s),$$
where $\epsilon_1,\dots,\epsilon_b$ is the standard basis of $\mathbb R^b$. This is compatible with the attachments, and for $0<s<1$ the last two blocks give $i$, $h$ and $s$, and then the second block gives $z$. Let $\alpha(c)=(c,0)$ on $A_0$ and $\alpha=\gamma_i$ on $Z_i\times[0,1]$. Let $A_m$ be the union of $A_0$ and of all arcs $\{z\}\times[0,1]$ with $z\in Z_i$, $1\le i\le b$, whose last entry is $m$. It is compact and semialgebraic.

By (a) $q_m$ is onto. On the arc of $z=(c,c',m)$ it is constant with value $P_cm=P_{c'}m$. So its fiber over $y$ consists of the nonempty set $F=\{c\in A_0:P_cm=y\}$ and of arcs with both ends in $F$. Two points $c,c'$ of $F$ are always joined by one of these arcs, because $(c,c',m)$ lies in some $Z_i$. So the fiber is connected. ∎

Compact semialgebraic sets are locally path connected, since they can be triangulated. So Lemma 3 applies to every $q_m$.

### 7.8 Step 5. The representation $V$, a trivialization, and the map $c$

*(a) Embedding.* Let $A\subset\mathbb R^\nu$. Let $V_0=\mathbb R[G]\otimes\mathbb R^{\nu+1}$, where the elements of $G$ are an orthonormal basis of $\mathbb R[G]$ and $G$ acts by left multiplication on $\mathbb R[G]$. The map
$$\iota:G\times A\to S(V_0),\qquad\iota(g,x)=g\otimes(1,x)/\sqrt{1+|x|^2},$$
is continuous, semialgebraic and injective, and $\iota(hg,x)=h\,\iota(g,x)$. So its image is a $G$-invariant compact semialgebraic set, and $c_0(\iota(g,x))=g\,\alpha(x)$ defines an equivariant semialgebraic map from it to $[-\frac14,\frac14]^D$.

*(b) A multiple with trivial bundle.* For a representation $V$ let $\xi_V$ be the flat vector bundle $M\times_GV\to N$. Let $r_0=\dim V_0$. $N$ is a finite simplicial complex up to homeomorphism. The pullback of $\xi_{V_0}$ to $M$ is trivial, and $H^*(N;\mathbb Q)\to H^*(M;\mathbb Q)$ is injective, because followed by the transfer it is multiplication by $|G|$. So the Chern character of $\xi_{V_0}\otimes\mathbb C$ is the constant $r_0$. The Chern character is an isomorphism $K(N)\otimes\mathbb Q\to H^{\mathrm{even}}(N;\mathbb Q)$, so $a[\xi_{V_0}\otimes\mathbb C]=ar_0$ in $K(N)$ for some integer $a\ge1$. The real bundle underlying $\xi\otimes\mathbb C$ is $\xi\oplus\xi$. So $2a[\xi_{V_0}]=2ar_0$ in $KO(N)$, which means that $\xi_{V_0}^{2a}\oplus\mathbb R^{j_0}$ is trivial for some $j_0$. For $j\ge j_0$ put $V=V_0^{2a}\oplus\mathbb R^j$ with trivial action on $\mathbb R^j$. Then $\xi_V$ is trivial, and $\dim V=k+1$ takes every value from $2ar_0+j_0$ on. Let $k_0=2ar_0+j_0-1\ge1$.

*(c) A semialgebraic orthogonal trivialization.* A trivialization of $\xi_V$ is a continuous map $\Phi_1$ from $M$ to the linear isomorphisms $\mathbb R^{k+1}\to V$ with $\Phi_1(gm)=g\Phi_1(m)$. Here the point with coordinates $([m],s)$ is $[m,\Phi_1(m)s]$. Let $\Phi_2$ be a polynomial approximation of $\Phi_1$ on $M$ and $\Phi_3(m)=|G|^{-1}\sum_gg^{-1}\Phi_2(gm)$. Then $\Phi_3(hm)=h\Phi_3(m)$, and $\Phi_3$ is as close to $\Phi_1$ as $\Phi_2$ is, so for a good approximation $\Phi_3(m)$ is invertible for all $m$. Let $\Phi(m)=\Phi_3(m)Y(m)^{-1}$, where $Y(m)$ is upper triangular with positive diagonal and $Y(m)^{\mathsf T}Y(m)=\Phi_3(m)^{\mathsf T}\Phi_3(m)$ (Gram-Schmidt). Since $G$ is orthogonal, $Y(gm)=Y(m)$. So $\Phi$ is semialgebraic, its values are isometries $\mathbb R^{k+1}\to V$, and $\Phi(gm)=g\Phi(m)$.

*(d) Extension of the controls.* Regard $\iota(G\times A)$ as a subset of $S(V)$ through the first summand $V_0$. By the semialgebraic Tietze theorem extend $c_0$ to a semialgebraic $c_1:S(V)\to\mathbb R^D$. Then $c_2(u)=|G|^{-1}\sum_gg^{-1}c_1(gu)$ is equivariant and still extends $c_0$. Replace every coordinate by the nearest point of $[-\frac14,\frac14]$. This commutes with permutations of coordinates and does not change $c_0$. The result is an equivariant semialgebraic map
$$c:S(V)\to[-\tfrac14,\tfrac14]^D,\qquad c(\iota(1,x))=\alpha(x)\quad(x\in A).$$

### 7.9 Step 6. The device. Proof of 1 and 2

Let $E=M\times_GV$, the quotient of $M\times V$ by $g(m,w)=(gm,gw)$. Define
$$R[m,w]=\big([P_{c(w/|w|)}m],\,|w|\big)\ \ (w\ne0),\qquad R[m,0]=\text{tip}.$$
It is well defined, because $P_{c(gu)}gm=P_{gc(u)}gm=gP_{c(u)}m$.

If $U\subset M$ is a chart domain with disjoint translates, then $U\times V\to E$ is injective and open. Two such charts overlap in finitely many pieces, where the transition is $(m,w)\mapsto(gm,gw)$. $E$ is Hausdorff because $G$ is finite, and connected because $M$ and $V$ are. So $E$ is a connected semialgebraic manifold of dimension $n+k+1$, and a vector bundle over $N$ by $[m,w]\mapsto[m]$. In $\mathbb R^{p+1}$ the reading is $(|w|y,|w|)$ with $y\in N$ bounded, so it is continuous at the zero section. It is semialgebraic. It is proper because $\{|w|\le\rho\}$ is compact for every $\rho$. It is onto because every $P_{c(u)}$ maps $M$ onto $M$. The other assertions in 1 are clear from the formula.

For $u\in S(V)$ put $y=P_{c(u)}m$ and
$$\Theta[m,u]=\big([y],\,\Phi(y)^{-1}u\big).$$
This is well defined, because replacing $(m,u)$ by $(gm,gu)$ replaces $y$ by $gy$, and $\Phi(gy)^{-1}gu=\Phi(y)^{-1}u$. The inverse is
$$\Theta^{-1}([y],s)=\big[P_{c(u)}^{-1}y,\,u\big],\qquad u=\Phi(y)s .$$
This is well defined, because replacing $y$ by $gy$ replaces $u$ by $gu$ and $P_{c(u)}^{-1}y$ by $gP_{c(u)}^{-1}y$. The two maps are inverse to each other. They are continuous and semialgebraic, since their formulas are so on $M\times S(V)$ and $M\times S^k$ and both quotients are by finite free actions. The first component of $\Theta$ is the direction read by $R$. This proves 1 and 2.

### 7.10 Steps 7 and 8. Lifting. Proof of 3

**Lemma 7 (near the tip).** Let $m_*\in M$, let $I$ be an interval, and let $\theta:I\to N$ and $\rho:I\to(0,\infty)$ be continuous. There are continuous $m:I\to M$ and $u:I\to S(V)$ such that $[m(t),\rho(t)u(t)]$ reads exactly $(\theta(t),\rho(t))$ and
$$|m(t)-m_*|\le\rho(t)\qquad\text{for all }t\in I .$$

*Proof.* Lift $\theta$ to $\tilde\theta:I\to M$. The map $(c,y)\mapsto P_c^{-1}y$ is uniformly continuous on the compact set $[-\frac14,\frac14]^D\times M$. For $r>0$ let $\omega_0(r)\in(0,1]$ be the largest number such that $|y-y'|<\omega_0(r)$ implies $|P_c^{-1}y-P_c^{-1}y'|\le r$ for all $c$. It is nondecreasing in $r$. So $\omega(r)=\frac1r\int_0^r\omega_0$ is continuous and positive, and $\omega\le\omega_0$. Put $\varepsilon(t)=\omega(\rho(t))$. Lemma 3, applied to $q_{m_*}:A_{m_*}\to M$, gives a continuous $x:I\to A_{m_*}$ with $|P_{\alpha(x(t))}m_*-\tilde\theta(t)|<\varepsilon(t)$. Put $u(t)=\iota(1,x(t))$, so that $c(u(t))=\alpha(x(t))$, and
$$m(t)=P_{c(u(t))}^{-1}\tilde\theta(t).$$
The direction read is $[P_{c(u(t))}m(t)]=[\tilde\theta(t)]=\theta(t)$, exactly. With $c=c(u(t))$ we have $|m(t)-m_*|=|P_c^{-1}\tilde\theta(t)-P_c^{-1}(P_cm_*)|\le\rho(t)$. ∎

The sphere coordinate $u$ may move without limit when $\rho\to0$. It approximates the requested direction, and the small motion of $m$ makes it exact.

*Joining off the tip.* Let $[a,b]\subset[0,1]$ be an interval on which the radius of $\eta$ is positive, and let two poses over $\eta(a)$ and $\eta(b)$ be given. By 2 a lift of $\eta$ over $[a,b]$ is the same as a path in $S^k$. Since $k\ge1$ this sphere is path connected. So there is a lift over $[a,b]$ with these two ends, whatever their sphere coordinates are.

*Proof of 3.* Let $\rho$ be the radius of $\eta$, $Z=\rho^{-1}(0)$, and $\theta:[0,1]\setminus Z\to N$ the direction. If $Z$ is empty, join. If $Z=[0,1]$, then $e_0$ and $e_1$ are in the zero section, which is path connected. Otherwise choose a component $I_0$ of $[0,1]\setminus Z$. Every point of $[0,1]$ outside $I_0$ is to the left or to the right of $I_0$. If $0\in Z$ write $e_0=[m^-,0]$, otherwise let $m^-\in M$ be arbitrary. If $1\in Z$ write $e_1=[m^+,0]$, otherwise let $m^+\in M$ be arbitrary. Define the lift as follows.

* At points of $Z$ to the left of $I_0$ it is $[m^-,0]$, and at points of $Z$ to the right of $I_0$ it is $[m^+,0]$.
* On a component $I\ne I_0$ of $[0,1]\setminus Z$ to the left (right) of $I_0$, use Lemma 7 on $I$ with $m_*=m^-$ (with $m_*=m^+$).
* If $0\notin Z$ and $0\notin I_0$, the component of $0$ is $[0,b)$ with $b\in Z$. On $[0,b/2]$ replace the lift just chosen by a joining lift from $e_0$ to its value at $b/2$. Do the same at $1$.
* On $I_0$, with infimum $a_0$ and supremum $b_0$, choose $a_0<t_1<t_2<b_0$. If $a_0\in Z$ use Lemma 7 on $(a_0,t_1]$ with $m^-$. If $b_0\in Z$ use Lemma 7 on $[t_2,b_0)$ with $m^+$. Fill the remaining compact interval by a joining lift. If $a_0\notin Z$ then $a_0=0$ and it starts at $e_0$. If $b_0\notin Z$ then $b_0=1$ and it ends at $e_1$.

This reads $\eta$ exactly, has the prescribed ends, and is continuous on $[0,1]\setminus Z$. Let $t_*\in Z$, say to the left of $I_0$. There are at most three joining intervals. They are compact and disjoint from $Z$, so they stay away from $t_*$. Near $t_*$ the lift is therefore $[m^-,0]$ at points of $Z$ and $[m(t),\rho(t)u(t)]$ with $|m(t)-m^-|\le\rho(t)$ at all other points. Since $\rho(t)\to0$ as $t\to t_*$, the lift tends to $[m^-,0]$, which is its value at $t_*$. The right side is the same. So the lift is continuous on $[0,1]$. Nothing was assumed about $Z$. It may be a Cantor set and may have infinitely many complementary intervals. ∎

### 7.11 Step 9. The closed cone. Proof of 4

The map $[m,(w,v)]\mapsto([m,w],v)$ is a homeomorphism from $M\times_GS(V\oplus\mathbb R^2)$ onto $X$, where $G$ acts trivially on $\mathbb R^2$. So $X$ is a bundle of spheres $S^{k+2}$ over $N$, hence a closed connected manifold of dimension $n+k+2$, with semialgebraic charts from those of $M$ and of the sphere. Its points have $|e|\le1$ and every $e$ with $|e|\le1$ occurs, so the reading is onto $CN$.

Let $\eta$ be a path in $CN$ with radius $\rho\le1$, and let $(e_0,v_0)$, $(e_1,v_1)$ be poses over its ends. Lift $\eta$ by 3 to $\tilde\eta$ from $e_0$ to $e_1$. Choose a path $\zeta$ in the unit circle with $v_0=\sqrt{1-\rho(0)^2}\,\zeta(0)$ and $v_1=\sqrt{1-\rho(1)^2}\,\zeta(1)$. Then $t\mapsto\big(\tilde\eta(t),\sqrt{1-\rho(t)^2}\,\zeta(t)\big)$ is the required lift. ∎

### 7.12 Step 10. The corollary

If $G=\pi_1(N)$ is finite, 4 gives the device. Now let $CN$ have a device with departure, $l=\dim N\ge2$. Take a pose over the tip and an open chart ball $B$ about it that reads into the open cone. Let $F\subset B$ be the poses over the tip, and let $\operatorname{dir}:B\setminus F\to N$ be the direction, with graph $\Gamma$.

*Dimension of $F$.* Let $f\in F$ and $y\in N$. A lift from $f$ of the path with constant direction $y$ and radius $\varepsilon t$ shows that $(f,y)$ is in the closure of $\Gamma$. It is not in $\Gamma$. The frontier of a semialgebraic set has smaller dimension than the set. So $\dim F+l<\dim B$, and $\dim F\le\dim B-3$.

*$B\setminus F$ is simply connected.* A loop in $B\setminus F$ is homotopic there to a polygonal loop with image $P$. The cone over $P$ from a point $b\in B$ meets $F$ only if $b=p+\lambda(f-p)$ with $p\in P$, $f\in F$, $\lambda\ge1$. These $b$ form a set of dimension at most $1+(\dim B-3)+1<\dim B$. So some cone misses $F$. The same argument with two points in place of the loop shows that $B\setminus F$ is connected.

*Conclusion.* So $\operatorname{dir}$ lifts to $g:B\setminus F\to M$, with $M$ the universal cover of $N$. Suppose that $\pi_1(N)$ is infinite. Choose infinitely many distinct points $x_1,x_2,\dots$ of $M$ over one direction $y$, and paths in $M$ from $x_{j+1}$ to $x_j$. Request their projections on the time intervals $[2^{-j-1},2^{-j}]$, with radius proportional to time. This is a continuous path from the tip. Its lift from the chosen pose stays in $B$ for small $t$ and is outside $F$ for $t>0$. There $g$ of the lift and the chosen path in $M$ lift the same path in $N$, so they differ by one deck transformation. So $g$ takes infinitely many values on $\operatorname{dir}^{-1}(y)$. But this set is semialgebraic, so it has finitely many components, and $g$ is constant on each. This is a contradiction. ∎

### 7.13 Facts quoted

Semialgebraic triangulation (Bochnak, Coste and Roy, *Real Algebraic Geometry*, Theorem 9.2.1). Semialgebraic Tietze extension and semialgebraic neighborhood retractions ([Delfs and Knebusch 1984](https://msp.org/pjm/1984/114-1/p03.xhtml); for Tietze also Bochnak, Coste and Roy, Proposition 2.6.9). The rational Chern character isomorphism for finite complexes. Weierstrass approximation. Number and semialgebraicity of components, and dimension of the frontier of a semialgebraic set. Nothing else is used.

### 7.14 How Section 4 of departure_criterion.md uses this

Section 4 applies Theorem B to finitely many closed connected manifolds $N_\sigma$ with finite fundamental group, and needs the following. All of it is in Theorem B.

* One common $k\ge2$ for all $N_\sigma$. Every $k\ge k_0$ is allowed, so take the largest of the $k_0$ and $2$.
* The gluing map $(s,[m,w])\mapsto((s,|w|),\Theta[m,w/|w|])$ is a semialgebraic homeomorphism that keeps the reading. This is 2.
* Lifts on closed time intervals with prescribed values at the ends, staying in $|w|<1$. This is 3.
* The added set is a copy of $N_\sigma$, locally flat of codimension $k+1\ge3$. This is 1.
* A positive factor on $w$ changes only the radius that is read. This is 1. It makes the scaling actions extend.
* Properness, and a finite semialgebraic atlas for $E$. This is 1. In return Section 4 must know that $N_\sigma$ has such an atlas, which is Repair 2 of the first review.

**The departure criterion, assembled.** Let $K$ be a finite connected simplicial complex of dimension $d$, and let devices be nonempty. The following are equivalent.

1. $K$ has a device with departure.
2. $K$ has a device with both ends whose source is a closed connected manifold with a finite semialgebraic atlas.
3. $K$ is pure; every codimension-one face lies in at most two facets; the link of every nonempty face of codimension two is connected; and for every nonempty face of codimension $c\ge3$, with link $L$ of dimension $l=c-1$, $L$ is connected and $\pi_1(|L|\setminus|L^{(l-3)}|)$ is finite.

Here $1\Rightarrow3$ is certified in the first review without Theorem B, and $3\Rightarrow2$ is certified there on the assumption of Theorem B, which is proved above. So the criterion rests on two written checks, each of one half. This one does not cover Sections 3 to 5. No part is accepted by Lean.
