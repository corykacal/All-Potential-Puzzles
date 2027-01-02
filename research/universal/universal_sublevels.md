# Every affordable play in a reversible chamber

A player moves a carriage from one end to the other. On the way, the sum of the other control heights must rise and fall. Forbidden combinations of controls determine which strategies fit. Moving back, pausing, switching controls and crossing the middle many times are all legal.

**One continuous deformation reduces the entire space of timed plays to constant choices of a label. It respects every travel budget at once.** The construction uses one control compatible with every legal combination. Its price matters. Without that extra control we still get an exact result below a computable threshold.

This gives a stronger conclusion for a different mechanism than the [overlapping slider families](../spaces/slider_stack.md). Here the affordable labels classify *all* affordable plays up to homotopy, including the effects of increasing the budget.

## A six-control puzzle

Move $q$ from zero to one with five nonnegative controls satisfying

$$
z_1+z_2+z_3+z_4+z_5=2\min(q,1-q),\qquad z_1z_3=z_2z_4=0.
$$

Opposite controls around the square cannot both rise. The fifth can always join. Charge the carriage one per unit of travel and the five controls respectively $1,3/2,1,3/2,2$. Pay equally for outward and return travel.

| Total budget | Full space of successful plays |
|---|---|
| Below 3 | Empty |
| $[3,4)$ | Two contractible components |
| $[4,5)$ | Homotopy equivalent to a circle |
| $[5,\infty)$ | Contractible |

At price three the player can use control 1 alone or control 3 alone. The challenge is to change continuously from one solution to the other. At four, passing through control 2 works, as does passing through control 4. Going out by one route and back by the other makes a loop **of solutions**. It takes exactly five to contract that loop. Moving each label toward control 5 does it. The proof rules out cheaper homotopies even if the intermediate plays reverse repeatedly.

## The chamber and the theorem

Let $F$ be any nonempty finite simplicial complex on the control labels. A legal pose satisfies

$$
0\le q\le1,\qquad z_i\ge0,\qquad
\sum_i z_i=w(q)=2\min(q,1-q),\qquad
\operatorname{supp}(z)\in F .
$$

Thus the chamber is the suspension of $|F|$, with every label identified at each end. Write $|F|$ in barycentric coordinates. A play is any continuous path on $[0,1]$ from $(0,0)$ to $(1,0)$. Use the uniform topology. For positive prices $p,c_i$ charge

$$
E(\gamma)=p\,\operatorname{Var}(q)+\sum_i c_i\operatorname{Var}(z_i).
$$

Variation is the supremum of summed absolute increments over finite partitions. There is no deadline or separate charge for waiting. Write $d=\min_i c_i$. The canonical play with label $u\in |F|$ is

$$
S(u)(t)=(t,w(t)u),\qquad E(S(u))=p+2c\cdot u.
$$

For budget $B$ let $P_B$ be the space of plays with $E\le B$ and put

$$
Y_B=\{u\in |F|\mid p+2c\cdot u\le B\}.
$$

**Theorem.** The canonical copy $S(Y_B)$ is a strong deformation retract of $P_B$ in either of the following regimes.

1. **All budgets.** There is a vertex $\star$ such that $\sigma\cup\{\star\}\in F$ for every face $\sigma\in F$, and $c_\star\le 2d$.
2. **Arbitrary complex.** The budget satisfies $B<p+4d$.

In each regime one deformation works throughout the stated range. It fixes all admitted canonical plays throughout. In the first regime it depends only on $F$ and the selected vertex. In the second it only needs $F$. Thus it also works on simultaneous intersections of budget constraints in a common regime, using the same vertex in the first. The deformation keeps each play within its initial score for every applicable price list.

For the square example the label complex is the cone on the four-cycle. At each budget the affine slice $Y_B$ retracts onto the induced subcomplex on vertices of price at most $(B-p)/2$. Indeed each allowed label has positive mass there. Drop the other coordinates, renormalize and interpolate linearly. This lowers or preserves price within the same face. The resulting complexes give the table above.

## A sharp estimate for the weight that survives

For a path abbreviate $w(t)=\sum_i z_i(t)$ in the rest of the proof. It rises from zero to a maximum of one and ends at zero, with any number of intermediate changes of direction. Define

$$
P_-(t)=1-\max_{s\le t} w(s),\qquad
P_+(t)=1-\max_{s\ge t} w(s),
$$

$$
y_i=\min_t\big(z_i(t)+P_-(t)+P_+(t)\big),\qquad m=\sum_i y_i.
$$

Both penalties vanish from the first through the last middle crossing, including all excursions in between. At every crossing $y\le z(t)$ coordinatewise, so $0\le m\le1$. All running extrema used here are continuous in time and nonexpansive in the uniform norm. No choice of crossing time enters the formulas.

**Peak estimate.** Write $V=\sum_i\operatorname{Var}(z_i)$. Then

$$
\boxed{V+2m\ge4.}
$$

Choose one time $t_i$ realizing each minimum for this inequality alone. Put $L=\min_i t_i$, $U=\max_i t_i$. On $[L,U]$ the variation is at least

$$
w(L)+w(U)-2\sum_i z_i(t_i)
$$

by passing through the individual values. On $[0,L]$ it is at least $2(1-P_-(L))-w(L)$, since variation dominates that of the sum and the sum visits its prefix maximum. On $[U,1]$ the bound is $2(1-P_+(U))-w(U)$. Add all three inequalities. The penalties summed over the $t_i$ include at least $P_-(L)+P_+(U)$, proving the estimate, also when $L=U$.

Equality occurs throughout $0\le m\le1$. Rise to the first vertex of an edge, traverse at $q=1/2$ to $(m,1-m)$ on that edge, then descend at this fixed label. These plays have $y=(m,0)$ and $V=4-2m$.

**The price of replacing missing weight.** Put $K=\tfrac12\sum_i c_i\operatorname{Var}(z_i)$. At any crossing with label $u$, every coordinate starts and ends at zero, so $\operatorname{Var}(z_i)/2\ge u_i\ge y_i$. Consequently

$$
K\ \ge\ c\cdot y+d(V/2-m)\ \ge\ c\cdot y+2d(1-m).
$$

In the all-budget regime set $R=y+(1-m)e_\star$. Its support is legal and $c\cdot R\le K$. In the arbitrary-complex regime, $K<2d$ because carriage travel costs at least $p$. The inequality forces $m>0$ and gives

$$
R=y/m,\qquad m(c\cdot R)\le K-2d(1-m)\le mK.
$$

Here $R$ is supported on a face of every crossing label. In either case $R\in Y_B$. The edge example with equally cheap endpoints attains the weighted bound.

## How to remove reversals without exceeding the budget

A projection to $R$ alone would leave open whether other features survive. The next step constructs a continuous legal motion from the given play to $S(R)$ in the space of plays.

Define two running minima, one looking forward and one backward,

$$
a_i(t)=\min\left(y_i,\min_{s\ge t}(z_i(s)+P_+(s))\right),
\qquad
b_i(t)=\min\left(y_i,\min_{s\le t}(z_i(s)+P_-(s))\right).
$$

Then $a_i$ is nondecreasing and $b_i$ nonincreasing. For verification let $T,U$ be the first and last times with $q=1/2$.

| Time | Values | Reason |
|---|---|---|
| $t\le T$ | $b_i=y_i$, $a_i\le z_i(t)$ | $P_+$ vanishes up to $T$ |
| $T\le t\le U$ | $a_i=b_i=y_i\le z_i(t)$ | $P_-$ vanishes on the future and $P_+$ on the past |
| $t\ge U$ | $a_i=y_i$, $b_i\le z_i(t)$ | $P_-$ vanishes from $U$ onward |

Thus $v=a+b-y$ satisfies $0\le v\le z$, rises coordinatewise from zero to $y$, stays there on $[T,U]$ and falls coordinatewise to zero. The function $\tau=1-P_--P_+$ does the same with peak one. Set

$$
z'=
\begin{cases}
v+(1-m)\tau e_\star & \text{in the all-budget regime},\\
v/m & \text{in the arbitrary-complex regime}.
\end{cases}
$$

This vector has the same pattern with peak $R$. Its support at each time is contained in the old support, enlarged by at most the compatible vertex in the first regime. Put $W'=\sum_i z'_i$ and

$$
q'=\begin{cases}
W'/2 & q\le 1/2,\\
1-W'/2 & q\ge 1/2 .
\end{cases}
$$

Both formulas agree whenever $q=1/2$, since $W'=1$ there. They paste continuously in the pair (input path, time), hence define a continuous map of paths by compactness of the time interval. The new $q'$ is nondecreasing from zero to one. The compressed play has score $p+2c\cdot R\le E(\gamma)$.

**First stage.** Interpolate $(q,z)$ linearly to $(q',z')$ at each time. The two poses lie in the same closed half of the chamber and the union of their supports is a face. Within that half and face all constraints are convex. Variation is convex under linear interpolation, so every intermediate score is bounded by $E(\gamma)$.

**Second stage.** At fixed $q'$ interpolate $z'$ to $w(q')R$, now using $w(q')=2\min(q',1-q')$. Every support lies in that of $R$. Both profiles have the same coordinatewise rise and fall to the same peak, giving constant score throughout.

**Third stage.** Interpolate $q'$ to the clock $t$, multiplying $R$ by the required weight at each intermediate progress. The progress remains nondecreasing, so the score stays constant. The end result is $S(R)$.

For a canonical input $S(u)$ one has $P_-+P_+=1-w$, so $y=u$ and $m=1$. On the rising side $a_i(t)=w(t)u_i$ because the later falling side contributes values at least $u_i$ after adding $P_+$. The analogous statement holds for $b_i$ on the falling side. Thus $v=z$, $q'=q$, and every stage fixes this play. This completes the strong deformation proof. In particular none of the crossing times, minimizing times, lengths or variation values needs to depend continuously on the input.

## A sharper price condition for a unique cheapest control

Suppose there are at least two controls. Choose a cheapest control $k$ and set

$$
g=\min_{i\ne k}c_i-d,\qquad
A=2d+\min(g,p/2).
$$

The same proof works with $c_\star\le A$ in the all-budget regime, or with $B<p+2A$ in the arbitrary-complex regime. When the cheapest price is tied these are the original thresholds.

To see why, write $h=\operatorname{Var}(q)-1$. At every time

$$
w(t)+P_-(t)+P_+(t)\ \ge\ 1-h.
$$

Indeed if $q(t)\le1/2$, the difference $\max_{s\le t}w(s)-w(t)$ is at most twice the prior downward travel of $q$. Any earlier pose with a higher weight has larger progress, and the weight profile has slope magnitude two. Likewise if $q(t)\ge1/2$ use the future maximum and the remaining downward travel. Total downward travel is $h/2$.

At a minimizing time for $y_k$ the other coordinates have values at most their half-variations, so

$$
\sum_{i\ne k}\big(\operatorname{Var}(z_i)/2-y_i\big)+h\ \ge\ 1-m .
$$

All terms are nonnegative. Charge the excess half-variations first at price $d$ using the peak estimate, then charge the non-$k$ excess at least $g$ more and the progress excess at $p/2$. This gives

$$
(E-p)/2\ \ge\ c\cdot y+A(1-m).
$$

Use $(E-p)/2$ in place of $K$ in the label calculation. The rest of the deformation is unchanged.

The extra margin is sharp for these formulas. If the two cheapest vertices share an edge, switching fully between them at the middle gives $m=0$ at price $p+2(2d+g)$. Alternatively follow the cheapest vertex alone with progress $0\to1/2\to0\to1$. This has $m=0$ at price $p+2(2d+p/2)$. Taking the cheaper example attains the stated threshold.

## Prescribing a whole filtration

Take any finite simplicial filtration $K_s$ in which each nonempty face $\sigma$ enters at a specified grade $g_\sigma\in[0,H]$ and stays. Assume the final complex is nonempty. Make one ordinary label per nonempty face and permit simultaneous labels exactly when their faces form a chain under inclusion. Add a universally compatible control $\star$. Choose $D>0$ and a final grade $G>H$ with $G\le2D$. Set

$$
c_\sigma=D+g_\sigma/2,\qquad c_\star=D+G/2,\qquad B(s)=p+2D+s .
$$

Then $c_\star\le2d$. At each $s<G$ the affordable vertices span exactly the barycentric subdivision of $K_s$. At $s\ge G$ the extra vertex cones off the final complex. All budgets are covered, including the empty stages. The inclusion of each affordable vertex subcomplex as canonical plays is a homotopy equivalence by the two successive deformations. These inclusions commute strictly with budget increases. Thus the realization preserves the maps between stages, including their effects on homotopy, homology and cohomology products. The elementary vertex-dropping retractions themselves need not commute.

In this construction only *pairwise* exclusions are needed. Two incomparable faces cannot both have positive weight. Pairwise comparability of all active labels already makes a chain. The price assignment, together with a single shared sum constraint, supplies the rest.

## Boundaries and checks

For an arbitrary complex at $B=p+4d$, the cheap-edge example with $m=0$ defeats normalization. It need not change the homotopy type at that precise score. With a compatible vertex priced above $2d$, the same play would be sent by the replacement formula to a more expensive play. The price condition is sharp for that formula.

**The classification really can fail with a high-priced compatible control.** Take the cone on two isolated labels of price $d$ and give its apex price $c_\star>p+3d$. The chamber is a disk. At budget $3(p+2d)$ its affordable canonical labels form two contractible components. Yet a player can go forward on one boundary arc, back on the other and forward again on the first. No affordable play reaches the interior point $q=1/2$, $z_\star=1$ since that would cost at least $p+2c_\star$. In the punctured disk the three-leg route differs in winding from both direct plays. For instance the disk has coordinates $(z_1-z_2,2q-1)$ in the unit diamond, with the omitted point at the origin. The boundary semicircuits give angular changes of $\pm\pi$ for the direct plays and $\pm3\pi$ for the two three-leg choices. Hence at least four components occur. This leaves open the optimal general price condition between the proved guarantee and such counterexamples.

The [reproducible square checks](../../lab/test_universal_sublevels.py) use the 25 legal poses with $q$ in quarters and controls in halves. Among five-sample plays including both endpoints, require consecutive samples to share a closed half and an allowed face. This gives 4,325 sequences. Of these, 1,454 reverse progress, 2,234 have $m=0$ and 2,305 attain $V+2m=4$. The discrete extrema and variations satisfied the two inequalities, the support condition and the stated peak and progress variations in every case. These are finite checks. The proof covers continuous paths including infinitely many reversals.

A separate in-memory check of the sharper price inequality used a single edge, six samples including endpoints, the same grid and the same closed-half rule. All 1,620 sequences passed with carriage prices $1/2,1,4$ and control prices $(1,1+g)$ for $g=1/4,1/2,2$, giving 14,580 comparisons.

## What Lean checks

[PeakRecovery.lean](../../proofs/PeakRecovery.lean) proves the surviving mass bound, price inequalities, replacement and normalization for finite traces. It checks the refined inequality with a unique cheapest control and sharp examples for the cutoff. The data use nonnegative integers and support commonly scaled rational samples. The [dependency check](../../lab/check_station.py) audits every theorem in the file. Passage to arbitrary real continuous trajectories, continuity of the deformation and the physical realization are separate mathematical arguments.

## Relation to earlier work and to hardware

[Ziemiański's Proposition 5.6](https://arxiv.org/pdf/1502.04498#page=9) realizes every finite simplicial homotopy type as a directed path space. Here all paths in a reversible chamber are admitted subject to price, and the same deformation works across budgets. [James's reduced product construction](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/jamesred.pdf) concerns loop spaces of suspensions. The particular variation cutoffs here come from the peak estimate. No priority claim is intended.

For an ideal mechanical interpretation the chamber is given by polynomial constraints. Write $W=\sum_i z_i$, impose $0\le q\le1$, $z_i\ge0$, $W\le1$, $(1-W)^2=(1-2q)^2$ and set the product of the coordinates on every minimal forbidden face to zero. The set is compact. Place each coordinate on its own fixed line in the plane. [King's Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3) gives a cabled linkage whose configurations form a graph over these positions. Charge the displayed travel only. The homeomorphism lifts paths uniquely and preserves these sublevels, as in the [earlier realization argument](universal_realization.md). This leaves open fabrication, tolerances, force limits, additional internal travel costs and deadlines.
