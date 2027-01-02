> A second written check of the proof. The counting core is in Lean, the rest is not. The [index](../../index/theorems.md) gives the current status where the result is listed there.

# Second reading of the exact globe price

Reviewed: [The exact price of steering a globe](frame_exact.md), its program and its filing text, and the parts of [the frame price note](frame_price.md) it relies on, namely the lemma on all crossings and the upper bound for the globe.

## Verdict: sound after small repairs

The exact worst factor is $V=\frac2\pi\int_0^{\pi/2}E(\cos\theta)\,d\theta=1.3226930981\ldots$ as claimed. No step fails. Two sentences needed a repair (R1, R2) and one needed an addition (R3). They are now in the note. The theorem of Ignat says what the note needs, and its conclusion also follows from standard facts about functions of bounded variation by the short proof below. The result therefore does not hinge on one unusual citation.

Status: $C=V$ **reviewed** (complete proof that passed this complete reading after the repairs below). The short proof of the cited theorem in this note is **written**. The disc counting in Step 3 on a grid is **Lean-accepted** in [DiscPieces](../../proofs/DiscPieces.lean). The four numerical inequalities hold with outward rounding by program. The Gamma-function form of $V$ and the two random searches are **unchecked**.

| Step | Verdict |
|---|---|
| Lemma on all crossings, including joint measurability | holds |
| Upper bound $C\le V$ by a random polar frame | holds |
| Claim 1, one fixed measurable assignment from the random one | holds |
| Claim 1, bounded variation of the assignment | holds |
| Claim 1, cost of jumps and of the smooth part | holds |
| Claim 1, whole-number charges by Ignat's theorem | holds after repair R1 (sign at a half turn) |
| Claim 1, cutting to finitely many charges | holds |
| Step 2, inequalities (1) and (2) | holds |
| Step 3, growing and merging | holds after repair R2 (rings, not discs) and addition R3 (radius at most $\pi$) |
| Step 4, all three cases | holds |
| Inequalities (4) | hold, now with outward rounding |
| The Gamma-function form of $V$ | not proved there, not used |
| The two random searches mentioned in the note | no program is supplied, so they are unchecked. No proof uses them |

## The cited theorem

[Ignat, The space BV(S²,S¹): minimal connection and optimal lifting](https://www.numdam.org/item/10.1016/j.anihpc.2004.07.003.pdf), also [on the author's page](https://www.math.univ-toulouse.fr/~rignat/BV_dim2.pdf).

**Setting there.** A map $u\in BV(S^2;S^1)$ is an integrable map to the plane with $|u|=1$ almost everywhere whose derivative $Du$ is a finite measure. Let $D^au$ and $D^cu$ be its absolutely continuous and Cantor parts and $J$ its jump set with unit normal $\nu$ and one-sided values $u^\pm$. Let $\operatorname{Arg}$ take values in $(-\pi,\pi]$. The signed angle is
$$
 \rho(\omega_1,\omega_2)=\begin{cases}\operatorname{Arg}(\omega_1/\omega_2)&\text{if }\omega_1/\omega_2\ne-1,\\ \operatorname{Arg}(\omega_1)-\operatorname{Arg}(\omega_2)&\text{if }\omega_1/\omega_2=-1.\end{cases}
$$
It changes sign when its arguments are exchanged, so the choice of $\nu$ does not matter. For a smooth function $\zeta$ let
$$
 \langle T(u),\zeta\rangle=\int_{S^2}\nabla^\perp\zeta\cdot\bigl(u\wedge(D^au+D^cu)\bigr)+\int_J\rho(u^+,u^-)\,\nu\cdot\nabla^\perp\zeta\,d\mathcal H^1 .
$$

**Theorem 1 there.** For every $u\in BV(S^2;S^1)$ there are points $p_k,n_k$ of the sphere with $\sum_k|p_k-n_k|<\infty$ and $T(u)=2\pi\sum_k(\delta_{p_k}-\delta_{n_k})$.

There is no further hypothesis. The vector measure paired with $\nabla^\perp\zeta$ is exactly the part of the note's roll measure $\alpha$ that comes from $u$. So the theorem applies to $u=e^{i\varphi}$ for the angle $\varphi$ between the assigned frame and the polar frame, as soon as $u$ has bounded variation.

**A proof from standard facts.** Write $\alpha_u$ for that vector measure, with any Borel choice of sign at jumps of exactly half a turn.

1. *There is an angle function of bounded variation.* For a point $e^{i\beta}$ of the circle let $f_n^\beta(e^{i(\beta+s)})$ equal $s$ for $0\le s\le2\pi-1/n$ and fall linearly back to zero on the remaining arc. At a fixed point of the circle the mean of $|(f_n^\beta)'|$ over a uniform $\beta$ is at most $2$. The chain rule on the diffuse part of $Du$, and integration along the shortest arc from $u^-$ to $u^+$ on the jump part, give
$$
 \operatorname{avg}_\beta|D(f_n^\beta\circ u)|(S^2)\le2|\alpha_u|(S^2).
$$
By Fatou there is a $\beta$ for which the left side stays bounded along a subsequence. The functions converge pointwise to an angle function $\phi$ with $e^{i\phi}=u$ and values in $[0,2\pi)$. Lower semicontinuity gives $\phi\in BV(S^2)$.
2. *The roll differs from a derivative by whole turns.* The chain rule gives $D\phi=u\wedge(D^au+D^cu)$ off the jump set of $\phi$. On that set the jump of $\phi$ equals the signed shortest angle of $u$ up to a multiple of $2\pi$, whichever sign is chosen at a half turn. Hence $\alpha_u-D\phi=f\,\nu\,\mathcal H^1$ on the jump set of $\phi$, where $f$ is integrable with values in $2\pi\mathbb Z$.
3. *Whole turns on curves have paired end points.* A derivative has no curl, so the curl of $\alpha_u$ is that of $f\nu\mathcal H^1$. The jump set is covered, up to a set of length zero, by countably many disjoint Borel pieces of smooth arcs. On one arc parametrized by length, an integrable function with values in $2\pi\mathbb Z$ is the sum of $\pm2\pi$ times indicators of intervals with finite total length. To see this, approximate it in mean by step functions with the same kind of values and telescope. Each interval contributes $2\pi$ times the difference of the point masses at its ends. The interval lengths can be chosen with total at most $\frac1{2\pi}\int|f|$ plus any fixed positive number. Hence the sum of the distances is finite. $\square$

This is the argument in the paper as far as steps 2 and 3 go. Existence of the angle function is due to Giaquinta, Modica and Souček and to [Dávila and Ignat](https://numdam.org/articles/10.1016/S1631-073X(03)00314-5/), whom the paper cites for it.

## Repairs

**R1. Jumps of exactly half a turn.** The note put "the signed shortest angle" on the jump set. At a half turn there are two shortest angles and the measure $\alpha$ is undefined. Any Borel choice works. The cost of the jump is $\pi$ either way, and by the proof above the charges stay whole numbers. Ignat's rule is one such choice. The note now says so.

**R2. Several merges at one moment.** When two discs touch, the new disc contains both and may overlap a third disc, which is then merged at the same moment. The note spoke of the excess of each disc and added the lists of pieces at each merge. During such a chain two discs overlap, so adding their excesses could count a region twice. The repair is to book the excess on the rings swept by growth. A ring swept later lies outside the disc that grows and, since growth stops at the first contact, outside every other disc. So all rings are disjoint, also through a chain of merges, and the lists of pieces record payments on disjoint rings. The note now says so.

**R3. Radius at most $\pi$.** In the last phase of Step 3 a merge could ask for a radius above $\pi$. Then the disc is the whole sphere and growth stops. The radii from $0$ to $\pi$ are still covered by growth and jumps, so the grown radii have measure at least $\pi-\ell$.

## What was checked step by step

**Random choice and measurability.** For finitely many arcs the lemma gives a law on assignments by separating two convex sets. Infinitely many arcs are handled by compactness of regular laws on the product of all fibers, where each arc condition is closed because it involves two coordinates continuously. The product has uncountably many factors, so joint measurability in the point and the random outcome is not automatic. It is obtained by sampling at nearest net points, which gives functions of finitely many coordinates on each of finitely many Borel cells. For a fixed point $x$ the distances from these samples to $A(x)$ have expectations at most $C2^{-j}$. They are summable, so the samples converge to $A(x)$ almost surely. The limit is jointly measurable and equals the old value at each fixed point almost surely, hence every bound for a fixed arc survives. Fubini then allows a random arc. Averaging at each mesh $h$ and Fatou give an outcome whose averages have lower limit at most $C$. That outcome is a fixed measurable assignment, and the rest of the proof uses only this one. No selection theorem is needed.

**From finite tours to one frame field.** The finite tours enter only through the lemma. If every finite circular-arc tour can be played with factor at most $C$ then the lemma holds with $C$, and the two claims give $C\ge V$. Contraposition gives, for each factor below $V$, a tour of finitely many arcs that refutes it. Finiteness of the number of arcs, not a bound on it, is what this yields. This agrees with the note.

**Bounded variation.** Moving the difference quotient to the test field uses only that geodesic flow preserves the uniform measure on unit tangents. The mean of $\langle\nabla_v\xi,v\rangle$ over $v$ is half the divergence, which explains the factor $2$. The polar frame has derivative of size $1/r$ near its poles and is bounded, so the product of its inverse with $A$ has bounded variation.

**Cost along circles.** Only the two open meridians of each circle are needed for the lower bound, so the center and its antipode cause no difficulty. Almost every meridian avoids the two poles of the polar frame. The length of a curve in the cylinder $\mathbb R\times S^1$ with jumps equals the stated integral because there are finitely many jumps above a fixed size. Between them the curve lifts locally isometrically to the plane. The constants agree: the mean over circles of the integral along the circle, divided by $2\pi$, is the integral over the sphere divided by $4\pi$ with the mean over a uniform angle, and a singular part is weighted with $\mathbb E|\cos\psi|=2/\pi$.

**Charges.** The curl of $\cos\theta\,d\phi$ is minus the area form plus $2\pi$ at each pole. The total is $-4\pi+4\pi=0$. After rotation the divergence is $dA-2\pi\sum d_i\delta_{p_i}$ with $\sum d_i=2$. The dipoles removed at the end form a singular measure of total mass $2\pi$ times the sum of the distances, so they cost at most $\kappa\cdot2\pi=4$ times that sum.

**Inequality (1).** Smoothing $S\circ m$ changes the gradient bound by an amount that tends to zero because $s$ is continuous, and the smoothed functions converge uniformly, so point charges cause no difficulty. On an interval without charges $F_t$ decreases in $t$, so it changes sign at most once. The supremum $\Phi^*$ is continuous on $[0,\kappa]$, which justifies the final limit.

**Step 3.** A merge never changes the sum $\ell$ of all radii. A live result of a merge has a live part, so its radius is at least $\tau$. If the last merge joins more than two live discs, or turns two live discs into a dead one, then $\ell\ge3\tau$ and the third case of Step 4 does not arise. The values $\tau$ and $\ell$ are those just before the merges at that moment.

**Step 4.** In the third case the two live discs are inside $U_t$ for $t>\tau+e$. A dead disc whose points all satisfy $m\ne t$ is inside or outside by connectedness, so the charge of $U_t$ is two. The blocked set of $t$ has measure at most $e+2y'\le2y$ because $m$ is $1$-Lipschitz. If $\tau+e\ge\pi/2$ then nothing is kept and the estimate still holds. The case is needed: without it the bound (3) alone falls short by up to $0.0358$, near $\tau=\pi/3$. On a grid of values it falls short only for $\tau>0.866$ and $y<0.0091$, well inside the range $\tau>0.85$, $y<0.02$ that the third case covers.

**Upper bound.** At a fixed point of a path the direction to a random axis is uniform and independent of its distance. So the expected speed is the mean of $\Phi(|\cot\theta|)$ over the sphere, which is $V$. The trace of a rectifiable path has area zero, so a random pole misses it almost surely and the lift is continuous with finite length. The frame depends only on the point, which gives exact repetition. A prescribed starting frame is reached by a fixed turn about the pointer, which changes no length.

## Checks by program

* **python -B -m unittest lab.test_frame_exact_interval** (about five seconds) evaluates the four inequalities with intervals rounded outward. It finds $N(0.86)\ge0.00223$, $N(\pi/3)\ge-0.03589$, $g(0.02)\ge3.87818$ and $g(0.85)\le0.80916$. This removes the reservation about rounding in the note.
* The tests supplied with the note pass.
* The cost $\mathcal G$ was minimized numerically over smooth changes of the flow with the charges fixed, for 17 arrangements of one to eight charges. Nothing fell below $4\pi V$ beyond quadrature error. For two unit charges at angle $\pi,\ 3.1,\ 3.0,\ 2.8,\ 2.3$ the smallest values found were $V$ plus $0.00000,\ 0.00004,\ 0.00046,\ 0.0026,\ 0.016$. So the antipodal pair looks like the minimum, with quadratic growth away from it. No proof uses this. The programs and their output are in [partial/globe_review](../../partial/globe_review/results.txt).

## What Lean covers

[DiscPieces](../../proofs/DiscPieces.lean) treats radii that grow in whole steps. Discs carry a radius, a whole charge and a payment. They may be merged in any order, and at each level $t$ the charged discs of radius $t$ grow by one step and pay the increase of a concave function $G$ with $G(0)=0$. It proves that all payments together are at least those of full pieces of size $t$ and one remainder (`paid_least`). Two charged discs force the radii to add up to at least $2t$ (`two_live`), and then at least $2G(\ell/2)$ has been paid (`paid_two`). If the rate falls with the radius, skipping the smallest radii is cheapest (`jumps`), which is the second term of (3).

The values of $G$ are integers in Lean. Each statement is a linear inequality with whole coefficients in finitely many values of $G$, under linear conditions of the same kind. Such a statement passes from integer values to rational values by scaling and to real values by density. Passing from a grid of radii to all radii uses continuity of $G$. That areas, flows and discs on a sphere satisfy the rules of the model is not in Lean. Neither are Claim 1, inequality (1), the third case or the numerical inequalities.

## Not checked

* The Gamma-function form of $V$, beyond its agreement in 40 digits stated in the note. No proof uses it.
* The random comparison of 1,500 flow plans and the 400 rerouting trials in the section on a route that fails. Their programs are not supplied. No proof uses them.
* The displays of the cited paper in their typeset form. Theorem 1 and the definitions were compared with the paper's text, where fractions had been lost, so the fractions above are restored. The short proof makes the result independent of this.
* The section number given for the book of Ambrosio, Fusco and Pallara. The one-dimensional restriction theorem used there is standard.
* The attribution of the disc construction to Jerrard and to Sandier.
* Whether another author has already computed this constant.
* The parts of [the frame price note](frame_price.md) on the four-sphere, and its earlier lower bound $1.1815$, which is no longer used.
* [The note on the number of arcs](arc_number.md), which uses the value of $V$ for the globe. It needs its own second reading.

## Open steps

1. **Lean for the rest of Step 3 and Step 4.** The model in DiscPieces has the first phase and the jump count as separate statements. They could be joined into one process that ends with a single charged disc. The third case needs one more rule, the joint growth of two discs with a bounded loss $2y$. All of this is finite counting. The analysis in Claim 1 and inequality (1) would need a library for functions of bounded variation.
2. **A number of arcs for a given factor.** The proof loses this number in two places, the compactness behind the random assignment and the limit of fine meshes. A direct route would run the disc growth on a finite arrangement of great circles, with a discrete charge in each cell equal to the roll around its boundary in whole turns. The steps that would need a discrete form are the whole-number charge of a cell and inequality (1) for rings cut out of the arrangement. Nothing in this direction has been proved here.
3. **How fast the cost rises away from an antipodal pair.** The numbers above suggest a quadratic rise in the angle between the pair and the antipodal position. A proof of such a gap would show how close to a polar frame a nearly optimal assignment must be.
