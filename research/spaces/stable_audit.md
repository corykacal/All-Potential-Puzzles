# Recovering the intended puzzle across two clearance tests

The [stable construction](stable_diagrams.md) allows error in travel limits on a fixed solid. Here **both the housing and the moving piece can be wrong**. Use two settings on that same imperfect device. For instance, group the stricter solutions together when they can be continuously deformed into one another at the more permissive setting. This recovers the exact intended component diagram, including mergers. The same principle works for entire families of solutions.

## The comparison

Use any finite stable program with $n$ stages, $p\ge1$ slot rows, $c=1/2$, and caps $b$ in **actual variation units**. Write $X$ for its diagram of realized support complexes. Take a common margin $0<\Gamma\le1/2$ such that every passing support clears every slot limit by at least $\Gamma$ and each rejected support misses some slot limit by at least $\Gamma$. Include the empty support in this test. Use monotone caps for the specified queries. The [finite diagram](stable_diagrams.md#why-the-comparison-persists-on-open-intervals), [colored incidence](incidence_limits.md), [merger network](../universal/merger_slots.md) and [axis graph](axis_graph.md) programs all supply such margins.

**Theorem.** For positive, effectively specified error bounds below, write $T$ and $L$ for the stricter and more permissive solution diagrams. There are natural continuous maps
$$
X\xrightarrow{W}T\xrightarrow{I}L\xrightarrow{D}X,\qquad
DIW\simeq 1_X,\qquad IWDI\simeq I .
$$
Here $I$ is the observed inclusion. The homotopies are natural over the grades. The maps $W,D$ use the nominal design alone. Even taking $T$ on one admissible specimen and $L$ on another works, comparing their center paths in the same coordinates.

Thus $I$ is a split surjection followed by a split injection in the homotopy category, with intermediate diagram $X$ (use $DI$ and $IW$). For every test space $A$ this gives
$$
\operatorname{im}\big([A,T_g]\to[A,L_g]\big)\cong[A,X_g]
$$
naturally in $A$ and the grade $g$, with brackets denoting unbased homotopy classes. Take $A$ a point for path components. The analogous image on singular homology with any coefficients is naturally the homology of $X$, and the reverse image on cohomology recovers its ring with cup products. Indeed apply the corresponding functor to the two identities. For the finite diagram program, the comparison of $X$ with the requested simplicial diagram is by natural maps that are homotopy equivalences at each grade.

There is also a single-setting guarantee. **At each grade the encoded complex is an actual retract of either solution space**, by a decoder using the caps at that grade. Either space could have additional features. The readings include travel and a separate geometric requirement on allowed placement error. The model uses fixed orientation, reference point translations, closed containment, all continuous timed paths, uniform distance, pauses and reversals.

## Choosing the tolerances

Use the [stable center region](stable_diagrams.md#solid-and-motion) $R$, height $Z=nH$, horizontal reach $M$, baseline $B(z)$ and final slope $S$. Take the [translating body](stable_diagrams.md#a-moving-solid)
$$
P=\operatorname{conv}\left(([-1,1]\times\{0\}\times[-d,d])\cup\{(0,\pm K,0)\}\right),
\qquad d=1/4,\qquad K=4n+(S+2)d .
$$
Here $K$ denotes a tip length. Use Minkowski sums. A manufactured free region $J$ and piece $Q$ can be arbitrary closed sets satisfying
$$
R+(1-\alpha)P\subseteq J\subseteq R+(1+\alpha)P,\qquad
(1/2-\beta)P\subseteq Q\subseteq(1/2+\beta)P .
$$
For example, a wall error confined between the erosion and dilation of the nominal $R+P$ by $\alpha P$ suffices, since every translate of $(1-\alpha)P$ by a point in $R$ has room for the additional $\alpha P$. Neither smooth walls nor convexity of the actual piece is required.

Set $\kappa=\Gamma/8$. Choose positive $e,t$ and then positive errors $\alpha,\beta$ with $\rho=2(\alpha+\beta)$ satisfying
$$
\begin{aligned}
e&<\delta=1/(4n), & 2nH(4n+1)e&<\kappa,\\
t&<1, & 2(S+2)t&<\kappa,\\
n\rho&<1/8, & 8n\rho K&<\kappa,\\
\rho d&<t/2, &
\rho\big(K+(S+2)d+4n(1+(M+1)d)\big)&<et/2 .
\end{aligned}
$$
All choices can be rational. These conservative bounds can be very small.

Use the [interior witnesses](stable_diagrams.md#keeping-the-witness-off-the-walls) with perturbation $e$, trimmed to heights $[t,Z-t]$. Their new endpoints are fixed and independent of the simplex point. The omitted end segments are called the collars below. At every grade use the following two tests.

| Test | At each center $q$ require | Travel limits |
|---|---|---|
| $T$ | $q+Q+(1/2+\alpha+\beta)P\subseteq J$ | $b-2\kappa$ |
| $L$ | $q+Q+(1/2-\alpha-\beta)P\subseteq J$ | $b+2\kappa$ |

The last column acts on every coordinate. Allow an additional error of up to $\kappa$ in each cap, preserving monotonicity across grades. The geometric test means that the whole moving piece still fits after **every** translation in the given clearance set. The same construction works in the [three axis coordinates](axis_graph.md#from-two-tests-to-three-axis-readings) when there are two slot rows, transforming all the solids and shifts together.

## An inner and an outer estimate

Write $C_T,C_L$ for the admitted centers. Direct containment and the exact center theorem give
$$
\{q:q+\rho P\subseteq R\}\subseteq C_T\subseteq R
\subseteq C_L\subseteq
\{q:q+(1-\alpha-2\beta)P\subseteq R+(1+\alpha)P\}.
$$
For the second inclusion the strict effective piece contains $(1+\alpha)P$. The exact center proof applies to this rescaled piece since $(1+\alpha)d<1$. For the third, the loose effective piece fits in $(1-\alpha)P$. These arguments are independent of the particular specimen.

**Inner estimate.** Each perturbed witness differs from its original version at every integer height by at most $(4n+1)e$ in every reading, using the $4n$-Lipschitz saturation. Each reading changes in total variation by at most $2nH(4n+1)e$ since there are $nH$ affine segments. The original simplex witness has at least $\Gamma$ slack, including one unit in the horizontal bill. Varying the perturbation from zero to $e$ therefore stays within the nominal caps, and the trimmed witness satisfies even $b-3\kappa$. Both collars together cost less than $\kappa$ in each reading by their slope bounds.

For clarity, at height $z$ the perturbed witness has slack at least
$$
e\min(1,z,Z-z)
$$
in the horizontal and vertical ($y$) section inequalities, including both neighboring sections at a step. At each interior integer height this follows from the witness formula. Between integers the horizontal interval is constant and the $y$ bounds along the witness are affine or a maximum of affine lower bounds, since the slot $x$ stays fixed. Interpolate the endpoint slacks. The witness as a function of height has Lipschitz constants $M+1$ and $S+2$ for $x$ and $y$.

Shift a trimmed witness point by any element of $\rho P$. Its new height $z'$ stays in $[t/2,Z-t/2]$. Compare to the witness **at $z'$**, so that a step in the horizontal walls causes no discontinuity in the comparison. The horizontal discrepancy is at most $\rho(1+(M+1)d)$ and the $y$ discrepancy at most $\rho(K+(S+2)d)$. The slot lower wall moves by at most $4n$ times the horizontal discrepancy. Our last inequality puts the point in $R$. This proves the first map $W$.

**Outer estimate.** A loose center $q=(x,y,z)$ satisfies
$$
-1-\rho\le x\le M+\rho,\qquad -\rho d\le z\le Z+\rho d .
$$
These follow by comparing extrema in the final containment for $C_L$. Within height $1/2$ of any stage join, including the outer endpoints, $x\le\rho$. In fact, the positive horizontal extremity of $(1-\alpha-2\beta)P$ at that height must be covered by a source in $R$ less than $1/2$ away in height. Every such source is inside a reset band, with horizontal coordinate at most zero.

Extend the nominal $y$ bounds by the stable slot formulas to all $x$ in $[-1,M]$, then outside the global rectangle by clipping $x,z$ to their global ranges. Denote them by $\ell(x,z),u(x,z)$. They have coordinate Lipschitz constants $4n,S+2$. Then
$$
\ell(x,z)-\rho K\le y\le u(x,z)+\rho K.
$$
Indeed a source $(x',y',z')\in R$ covering the positive tip has
$$
y'-y\ge -\rho K+K\max\{|x'-x|,|z'-z|/d\}.
$$
This follows from the rectangular sections of $(1+\alpha)P$. The maximum term pays for the entire possible increase of $u$. The negative tip proves the other bound.

## Decoding without trusting the walls

Extend any loose path by the two nominal collars to the original endpoints. Its readings are at most $b+4\kappa$ and it satisfies the outer estimates everywhere. Define $X_i$ as the maximum of $(x-\rho)_+$ in stage $i$. As in the stable proof, extending this signal by zero off its stage gives a continuous function of position, including across all joins thanks to the reset estimate. Taking the maximum is continuous in the path. We have $0\le X_i\le M$ and $2\sum_i X_i\le V_x$, even with repeated retreats. One can insert a zero between any consecutive selected maxima in different stages. Consequently
$$
\sum_i(M-X_i)\ge 1/2-2\kappa > n(\delta+\rho).
$$
Normalize the positive parts of $M-X_i-\delta-\rho$ to sum one. This defines $D$. It needs no lower bound on $X_i$ in a slot.

For a surviving stage all its midpoint visits have $x<M-\delta$. At the midpoint of slot $j$ the outer lower bound thus gives $y\ge B(z)+w_{ji}-\rho K$. For nonsurvivors the same inequality holds with zero weight. At the two slot ends $y\le B(z)+\rho K$, and at stage joins $y\ge B(z)-\rho K$. Use the [signed four increments](stable_diagrams.md#extracting-settings-from-every-affordable-play) of the projection in order through each stage. Their coefficients on the five samples are $1,-2,2,-2,1$. Writing $F$ for the surviving support, its nominal slot bill is therefore bounded by
$$
C_j+2\sum_{i\in F} w_{ji}
\ \le\ V_{y-s_jz}+8n\rho K
\ <\ b_j+5\kappa .
$$
Here $b_j$ is the slot cap in travel units and $C_j$ its stable baseline cost. A failing support would miss a limit by at least $8\kappa$. This proves $D$ lands in $X$, even implying that an empty query has no loose solutions.

On an encoded witness a zero input coordinate gives $X_i=M-e-\rho$, which the threshold discards. Thus $DIW$ stays in the input face, giving the first homotopy by linear interpolation.

### Exact decoding at a single setting

At a fixed grade write
$$
v_i=\frac{M-e-\rho-X_i}{1-2e},\qquad
\theta=\frac{\delta-e}{1-2e},\qquad
a(v)=\max\left(\{0\}\cup\{\min_{i\in F}v_i:F\text{ is a rejected support}\}\right).
$$
The original decoder normalizes $(v_i-\theta)_+$. Its output is supported on an allowed face, so $0\le a(v)\le\theta$. Replace $\theta$ by $a(v)$ to define $D_g^*$. The denominator stays positive. No rejected support can survive, since its smallest value is at most the new threshold. This finite maximum of minima is continuous. To evaluate it, sort the positive values in descending order and accumulate the row charges until the first failed prefix. Take the last value added there, or zero if there is no failure. Ties give the same threshold.

On an encoded simplex point $u$, the actual peaks give $v_i=u_i$ for every coordinate and $a(v)=0$. Thus $D_g^*IW=1$ exactly. Composing with the encoding gives a continuous retraction onto the encoded complex, which is closed by compactness. This works on **any** subspace of the loose path space containing those witnesses. Interpolating the two thresholds gives a homotopy to the original decoder. The exact decoder uses the grade, so use $D$ for strict commutation across all grades.

### Ordinary fit and undecidable loop contraction

**For the single-setting retraction one can dispense with the clearance test entirely.** Keep the housing bounds, take a larger actual body
$$
(1-\beta)P\subseteq Q_0\subseteq(1+\beta)P
$$
and require ordinary fit $q+Q_0\subseteq J$. Use nominal limits $b$ with errors up to $\kappa$. All encoded witnesses fit, even after any extra shift by $(\alpha+\beta)P$, since $q+\rho P\subseteq R$. Every ordinary legal path obeys the outer estimates since $Q_0$ contains $(1-\alpha-2\beta)P$. Thus the exact decoder and its retraction apply directly. The calibration bound below also works with half the cap drift.

**A larger tolerance for ordinary fit.** One can trim all the way to $t=1$, dropping the two conditions $t<1$ and $2(S+2)t<\kappa$, by subtracting the exact cost vector of the two collars from $b$. Their cost depends only on the endpoints and the fixed witness formula. Total variation adds exactly under concatenation, so extending a legal path restores the old bill bound, and trimming a witness preserves its slack. All center estimates go through with $t=1$. This improvement concerns the retraction. The two-test proof below needs the short collars in both directions.

Apply this to the [nineteen-reading loop construction](../universal/loop_space.md#an-effective-loop-alphabet). Fix a presentation with undecidable word problem as in [Boone, Result a](https://lib.ysu.am/articles_art/4892d52a0e151740bdd6ab20ffe9b62f.pdf#page=2). Apply $W$ along the subdivided generator walks in $X$. With rational perturbation and trim these remain explicit piecewise bilinear loops of timed solutions. On each leg the settings are affine in the leg parameter, the saturation breakpoints are rational and the height clock is affine. The same finite alphabet is legal for **every** allowed specimen.

A word loop contracts in that specimen precisely when it contracts in $X$. Encode a contraction in one direction and compose any physical contraction with the exact decoder in the other. Thus a fixed ordinary-fit device has an undecidable loop contraction problem throughout this error range, even restricting to the marked alphabet. Word lengths are unbounded. Other components and loops may exist on a perturbed device. This only uses the retraction. In particular it gives no hardness statement for finding one affordable motion.

For linear readings even the input loop can move. Replace it by any legal loop whose center positions differ pointwise by elements of $(\alpha+\beta)P$, comparing at equal loop parameter and motion time. Straight interpolation stays in the clearance neighborhood of the original and respects every cap by convexity of variation. The verdict therefore survives a fixed positive input tolerance independent of word length. The promise that the replacement loop is legal matters, since small displacements can have large variation.

## Why the observed inclusion has no other persistent information

Let $N$ be the nominal path diagram in $R$ with the original endpoints and caps $b$. Prepending and appending the collars gives $E:T\to N$. Adding them in reverse gives $F:N\to L$. Each operation costs less than $\kappa$ per reading, so both maps exist even at the adverse cap choices. The two out-and-back excursions in $FE$ shrink continuously within $R$ and only reduce the readings. Removing the resulting pauses by a change of clock gives $FE\simeq I$.

Now $EW:X\to N$ is the interior witness with collars restored. After changing its clock and taking the perturbation to zero this is the [nominal equivalence](stable_diagrams.md#a-deformation-that-needs-no-tight-caps). Its inverse up to natural homotopy is the stable extraction and normalization. Since $DFEW\simeq DIW\simeq 1_X$, the map $DF$ is also this inverse. Thus
$$
IWDI\simeq F(EW)(DF)E\simeq FE\simeq I .
$$
All collars, clock changes, threshold maps and homotopies use the same formulas across grades. This argument uses the full nominal path equivalence only in the middle. It makes no topological regularity assumption on either manufactured path space.

### Recognizing a component with noisy peak readings

Given two strict paths, one can decide whether they can deform into one another at the loose setting using only $n$ peak estimates per path. Suppose $|\widehat X_i-X_i|\le \eta$ with
$$
2n\eta<1/2-2\kappa-n(\delta+\rho).
$$
For each path, choose any index with $M-\widehat X_i>\delta+\rho+\eta$. At least one exists by summing over the stages. Every such index belongs to the true decoded face. The two paths deform into one another exactly when the two chosen vertices connect in the graph of allowed pairs. Indeed the inclusion factors through $X$ up to homotopy, and all vertices of one face belong to the same component. Checking singleton and pair charges takes $O(pn^2)$ arithmetic operations per grade. The estimates need certified errors. Finite samples in time alone can miss an arbitrarily fast excursion.

For a whole family $f:A\to X$, let $g:A\to T$ be continuous with every peak differing from that of $Wf$ by less than $\delta-e$. Then $DIg$ only uses vertices of the input face at each parameter, so $DIg\simeq f$ by interpolation and $Ig\simeq IWf$. Here only peak closeness is required. In exchange, we compare after relaxing the two tests.

## Unequal widths and births

The image comparison also works with the [horizontal birth dial](axis_births.md#making-the-horizontal-test-select-vertices). Write $A=w_0$ for the largest integer birth weight there to avoid confusion with the encoding map $W$. That variant uses widths $\lambda_i=w_{b_i}/A$, saturation threshold $\delta=1/(4nA)$ and horizontal parameter $c_j=(w_j-1/2)/A$ at level $j$. Its separation condition bounds the sum of widths on any allowed face of still dormant vertices by $(w_j-1)/A$. Take $X_j$ to be the eligible subcomplex at that level.

Keep the same slot margin condition, reduce $\Gamma$ to at most $1/(2A)$, replace $4n$ by $1/\delta$ in all Lipschitz and tip bounds, and require $n\rho<1/(32A)$. For simplex coordinate $u_i$, use perturbed slot deficit $e+(\lambda_i-2e)u_i$ in place of $e+(1-2e)u_i$. This changes the unperturbed deficit $\lambda_i u_i$ by at most $e$ and gives both slot walls slack $e$ or more. The unperturbed horizontal bill clears the cap by at least $1/A$. All inner estimates still hold.

For an outer path the negative horizontal extremity test at any slot midpoint gives $x\ge M-\lambda_i-\rho$, because each covering source is in that same slot. Thus $M-X_i\le\lambda_i+2\rho$. Before eligibility filtering, survivors again form an allowed face by the signed increments. If all were dormant, we would have
$$
\frac{w_j-1/2}{A}-2\kappa
\le \sum_i(M-X_i)
\le \frac{w_j-1}{A}+n\delta+3n\rho,
$$
impossible since $2\kappa+3n\rho<1/(4A)$. Use the positive parts of $M-e-\rho-X_i$ above threshold $\delta-e$ on eligible indices only. Subtract that threshold, divide coordinatewise by $\lambda_i-2e$, and normalize. For exact decoding replace the threshold by the maximum of zero and the minima of $M-e-\rho-X_i$ over rejected supports, counting ineligible singletons as rejected. This still gives the original input on witnesses.

For one common decoder across levels, adapt the total-deficit cutoff of the [birth compiler](../../lab/axis_births.py). For each level $j$ with a successor choose $h_j$ strictly between the rightmost and leftmost expressions in the impossible inequality above. Write $U=\sum_i(M-X_i)$. Multiply the ordinary survivor scores $(M-X_i-\delta-\rho)_+$ of each index born after the initial level by $(h_j-U)_+$, where $j$ immediately precedes its birth, then normalize. For ineligible indices $U$ is at least the leftmost bound at $j$. Conversely take a survivor of earliest birth. If that birth is later than the initial level, all survivors were dormant at its preceding level and $U$ is at most the rightmost bound there. Thus a positive score remains. Use the maximum row complex for the dormant bound if other dials can move. The same formula with zero errors applies to the nominal comparison because it obeys the same estimates. Interpolating back to the scaled simplex stays affordable since only already saturated coordinates can increase.

The splitting argument now applies across all grades, including graph sequences with late vertex births using three axis readings. As before, exact decoding uses the grade.

## Small direction errors

With $p\ge2$ there is room to share the meter error between cap drift and nonlinear calibration. Write $\lambda_i$ for the original readings as functions of position, ordered $x,y-3z,y-6z,\ldots$. Use the norm $\|v\|_*=\max_{i=0,1,2}|\lambda_i(v)|$. Suppose each measured function differs from its nominal function by a $\sigma$-Lipschitz function in this norm, $0\le\sigma<1$. Let $A$ be the maximum over grades of the sum of the first three caps increased by $3\kappa$ each. Allow cap drift up to $\kappa/2$ and require $\sigma A/(1-\sigma)\le\kappa/2$. Keep calibrations fixed across comparable queries or otherwise ensure the required inclusions.

On paths passing either the measured tests or the corresponding ideal tests at $b\pm3\kappa$, the total length in this norm is at most $A/(1-\sigma)$. For each increment the maximum of the three absolute measured increments dominates $(1-\sigma)$ times its norm. Sum on a partition and take the supremum. The variation error on any channel is at most $\sigma$ times this length. Thus true bills below or equal to $b-3\kappa$ suffice for strict admission and strict admission implies true bills at most $b-\kappa$, with the analogous bounds $b+\kappa$ and $b+3\kappa$ on loose admission. The proof above works unchanged. In particular the homotopy shrinking the two excursions has true bills at most $b+\kappa$. The direction estimate uses the spanning triple. The main theorem also works with a single slot and exact directions.

## Context, checks and limits

Recovering information by the image between two scales is established practice. [Chazal and Oudot](https://arxiv.org/abs/0712.2638) recover topology from nested sample complexes. [Blumberg and Lesnick](https://arxiv.org/abs/1705.01690) study homotopy interleavings of filtrations. The proof here constructs a specific splitting for inclusion of two affordable **motion spaces** under simultaneous body, wall and travel errors. The decoder uses the reset bands and projected travel bounds. We make no priority claim.

Hausdorff distance between free regions alone would be too weak. Remove a tiny open ball centered on the prescribed starting point from the nominal housing. The Hausdorff change is at most the radius, since the entire ball lies inside the nominal housing. Yet the moving piece contains its origin, so even starting is impossible. The inner wall bound rules out such a defect. A clearance check at every shift is also stronger than a physical trial of one placement.

Run **python -B lab/test_stable_audit.py** for [exact arithmetic checks](../../lab/test_stable_audit.py). The tests challenge every nonempty support on four small programs, clip 30 shifted witness paths through the convex cells, exercise a path leaving the nominal region, compare sorted cutoffs with the maximum over all rejected supports for 625 inputs, and check noisy estimates and late births. On the three-stage circle the full trim raises the sufficient $\rho$ by a factor of 704, from $1/3851747328$ to $1/5471232$. A free cyclic presentation checks the exact decoder on all twelve legs of one generator. These are finite model checks. The theorem is an analytic argument, with no Lean verification, manufacturing tolerance recommendation or hands-on trial.
