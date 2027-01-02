# One fixed transition polytope in five coordinates

**There is a fixed full-dimensional rational polytope $R\subset[0,1]^5\times[0,1]^5$ for which infinite survival from a supplied rational point is co-r.e.-complete.** The input points are $(0,T,T^2,0,0)$ with $T=D^{-n}$ for one fixed integer $D$ and positive integers $n$. Removing one fixed source halfspace makes all of these starts viable. In the two-dimensional slice containing the inputs, each viable input is an exposed corner. Even the unrestricted relation has infinitely many such corners.

The same input construction gives **eleven sliders with fixed wall directions** for the whole-number comparison of two openings. Only the offsets of three bounds per opening depend on the supplied number, and only one extra cut on one opening distinguishes the two designs. The comparison concerns an idealized puzzle where every movement costs its total coordinate variation. No player or external controller has to simulate the machine.

[The five-coordinate construction](five_survival.md) changes the relation with the input. [The fixed eight-coordinate construction](../gates/fixed_guard.md) spends three more coordinates checking a product. We instead start the simulation a little earlier. During that time one machine coordinate counts down the steps needed to write the input. When this count finishes its value is discarded. This makes one entry of an otherwise unknown backwards distribution **exactly predictable**. The other unknown entry multiplies zero. No multiplication test remains.

## A clock inside the two existing machine coordinates

Use [the two-stack universal machine](../gates/two_prior.md#a-planar-machine-with-separated-cases), with undecidable halting on unary inputs of length $n\ge1$. Choose a standard universal machine interpreting the binary representation of $n$ after a leading one as program and data, and simulating it. Let $b$ be the fixed stack base, with digit one for each input symbol. Move the original running rectangles into $1/2\le u<1$ by an affine change in the first coordinate, for example $u\mapsto 1/2+u/2$. Keep the initial machine state with empty left stack at $u=1/2$. Retain the absorbing halt code $(2,0)$, adding its own small disjoint rectangle. The second coordinate $v$ still stores the right stack.

Take $c=1/4$. For a sufficiently large multiple $D$ of eight, insert two more disjoint closed rectangles, allowing the second one to be degenerate.

| First coordinate | Second coordinate | Update |
|---|---|---|
| $0\le u\le c/D$ | $0\le v\le1/2$ | $(Du,(1+v)/b)$ |
| $u=c$ | $0\le v\le1/2$ | $(1/2,v)$ |

The initial code is $t_0=(cT,0)$. For $T=D^{-n}$ exactly $n$ steps on the first rectangle lead to

$$
(u,v)=\left(c,\frac{1-b^{-n}}{b-1}\right).
$$

The second rectangle then starts the original machine on precisely the desired word. All running codes have $0\le u<1$ and $0\le v\le1/2$.

### Choosing the rows

Write $\phi(t)=(0,u,v,1)$ and use homogeneous inputs $(u,v,w)=(x_1-x_0,x_2-x_0,x_3-x_0)$. We need positive probability rows, with entry one strictly above $1/2$ when numbering from zero. Their four row minima $P_i$ must satisfy, at every true step,

$$
H P(\phi(t))=B(t)\mathbf 1+\phi(t'),\qquad H=D^2.
$$

Here are details ensuring the same $D$ works in the clock and the normalization, and that we can control the first-coordinate slopes at the two new rectangles.

For an interval $[a,b']$ use the homogeneous violation $\max(0,aw-u,u-b'w)$, or the same expression in $v$. Let $\rho_R$ be the **sum** of the two violations on rectangle $R$. For the homogeneous affine updates $L_{Ri}$ put
$$
F_i=\min_R(L_{Ri}+C\rho_R),\quad i=1,2,\qquad F_0=0,\quad F_3=w,\qquad B_0=-C\sum_R\rho_R-C|u-cw| .
$$
Take $C>0$ large enough to select the correct rectangle strictly. The number of rectangles and their mutual positive separation bound are uniform for $D\ge32$, and the affine discrepancies on the rectangles are bounded by a computable constant times $D$. Thus $C$ may be a fixed rational constant times $D$. As in [the four-channel construction](../gates/two_prior.md#four-positive-channels), all $B_0+F_i$ are minima of linear forms. For $i=1,2$ expand $\min_R(L_{Ri}-C\sum_{S\ne R}\rho_S)-C|u-cw|$. Use $\min(0,\pm C(u-cw))$ for the last term, keeping the redundant zero branch.

Every resulting row in $x$ has sum zero and coefficients bounded by a fixed multiple of $D$. Add $H(1,5,1,1)/8$ to each row and divide by $H$. Taking $D$ large enough gives the required strict probabilities. At a code the common offset $B(t)=H P_0(\phi(t))$ is between zero and $2H$. Choose a rational $\gamma$ between $1/2$ and the smallest row entry at index one.

For each true step select a minimizing row for each output and stack them into a stochastic matrix $M$. On the clock rectangle choose zero for its own penalty wherever present. On the switch rectangle do the same and choose the zero branch of the extra absolute-value term. Every other rectangle is strictly to one side in $u$. The separable penalties make their contributions to the $u$ slope independent of $v$, even at ties in the second coordinate. Consequently the column of $M$ at index one is

$$
M e_1=
\begin{cases}
\alpha\mathbf1+D^{-1}e_1 & \text{clock},\\
\beta\mathbf1 & \text{switch}.
\end{cases}
$$

If there are $J$ rectangles in all, the constants are $\alpha=5/8+JC/H$ and $\beta=5/8+(J-3)C/H$. Indeed the clock is leftmost, with $J-1$ other rectangles and one extra absolute-value term giving positive slopes. The switch has one rectangle to its left and $J-2$ to its right. At the switch we can **also** obtain columns $(\beta\pm\eta)\mathbf1$, with $\eta=C/H$, by choosing either nonzero slope in the extra common minimum.

## The backwards probability is affine in the input

Write
$$
a=\frac{\alpha}{1-1/D},\qquad k=a-\beta>0,\qquad r(T)=a-kT,\qquad m(T,U)=c(aT-kU).
$$
For sufficiently large $D$, $a<1$. Start with **any** final distribution after the switch. Choose minimizing rows backwards as above, using the zero extra slope at the switch. With column distributions the recursion is $p_i=M_i^\top p_{i+1}$. At the switch the index-one probability is $\beta$, irrespective of the future. Each preceding clock step sends this entry $z$ to $\alpha+z/D$. After $n$ such steps the initial value is exactly $r(T)$.

In particular with $\theta=(p_1,p_2)$ at launch, $\theta\cdot t_0=cTr(T)=m(T,T^2)$. Both $r$ and $m$ are affine functions of their indicated arguments. The dependence on the index-two probability has disappeared because the starting stack is empty. The other minimizing choices at the switch give initial probabilities $r(T)\pm\eta T$. They will give supporting lines for the viable set.

## The fixed relation and its guard

Use the [projected distribution inequality](five_survival.md#a-projected-distribution-inequality) with normalization $H$. Store $x_0,x_1,x_2$ with $x_3=x_0+1/2$ implicit, and $\theta=(\theta_1,\theta_2)$ nonnegative with $\theta_1\ge\gamma$, $\theta_1+\theta_2\le1$. The unit cube coordinates are
$$
\big((3-x_0)/4,\ (3-x_1)/4,\ (3-x_2)/4,\ \theta_1-\gamma,\ \theta_2\big).
$$

Take the convex hull $R_0$ of the following rational sets.

* Launch from the stored point $(0,T,U,0,0)$ for **independent** $0\le T,U\le1/4$. Choose $\theta'$ with $\theta'_1=r(T)$ in the stated triangle and set $x'=\tfrac12(\phi(cT,0)-m(T,U)\mathbf1)$.
* Continue with the [five-coordinate transitions](five_survival.md#one-relation-and-one-extra-inequality). More explicitly, choose $(p,p')$ in the hull of $(a_i,e_i)$ over all probability rows $a_i$ of each index $i$, with their entries one and two equal to $\theta,\theta'$ respectively. Set $d=Hp_3-p'_3$. Impose $x'\le HP(x)-d\mathbf1/2$ with the three explicit $x$ entries at both ends in $[-1,1]$.
* Include all auxiliary interior transitions with the three explicit source entries in $[2,5/2]$ and target entries in $[0,1/4]$, with arbitrary admissible probability pairs.

Set $R_1=R_0\cap\{x_3\ge0\}$, a single source cut. Both polytopes have interior in ten dimensions by the last set. Only launches have source $x_0=3$, and launches themselves form a convex set with affine equations. Thus any starting mixture at a query is an actual launch at its prescribed $T,U$.

At every true step and for every transition in the hull a local $d$ exists with
$$
d\ge B(t)+\theta'\cdot t'-H\theta\cdot t,\qquad
x'\le HP(x)-d\mathbf1/2.
$$
For a continuation expand $p\cdot\phi(t)\ge p'\cdot P(\phi(t))$. For the other sets choose $d=2H+2$, since every source $x$ entry is at least two and every output entry at most one. This includes the launches for off-parabola values. Convexity of the first inequality and concavity of $P$ handle all mixtures.

At a query with $T=D^{-n},U=T^2$, launch gives $x=\tfrac12(\phi(t_0)-(\theta\cdot t_0)\mathbf1)$. The two inequalities and stochastic monotonicity propagate the upper bound
$$
x\le\tfrac12(\phi(t_i)-(\theta\cdot t_i)\mathbf1)
$$
at each subsequent time $i$. A halt gives $x_3\le(1-2\gamma)/2<0$. Conversely use backwards minimizing rows for any desired horizon extending through the switch and set every upper bound to equality. The computed launch probability is exactly the prescribed one. All states are in range, and the guard holds at running codes since $\theta\cdot t_i\le1$. Shorter horizons can be obtained by truncation. If the first halt occurs at step $j$, precisely $j+1$ transitions including launch are possible in $R_1$ before blocking. In $R_0$ the absorbing halt allows every length.

Closedness and compactness turn feasibility at every finite horizon into an infinite trajectory, by taking a diagonal subsequence. Failure is enumerable by successive finite rational linear programs. The universal machine gives co-r.e.-completeness for $R_1$.

## A visible corner for every viable input

Let $t=D^{-n}$ be a scalar in this section. For either relation, every viable query-slice point $(T,U)$ satisfies
$$
\boxed{U\ \ge\ 2tT-t^2+(\eta/k)t\,|T-t|.}
$$
This applies even when the input machine on $n$ halts. In particular, whenever $(t,t^2)$ is viable it is the unique point of contact with the line $U=2tT-t^2$, with a nonzero angle between two supporting lines.

Use the true computation for $t$ as reference, and the **actual** path's $\theta$ at each step. Let $z_i$ be its $x$ minus $\tfrac12(\phi(t_i)-(\theta\cdot t_i)\mathbf1)$, where $t_i$ denotes the reference code. For every minimizing matrix $M_i$ at that code,
$$
z_{i+1}\le H M_i z_i .
$$
Indeed $P(x)\le M_i x$ even away from the reference, and the same local lower bound on $d$ applies. At launch,
$$
2z_0=c(T-t)e_1+(ct r(T)-m(T,U))\mathbf1 .
$$
Use the clock and switch matrices, choosing either extra slope at the switch. The index-one column of the forward product $M_n\cdots M_0$ is constant $r(t)\pm\eta t$ by the backwards calculation. Consequently every component of $2z_{n+1}$ is at most
$$
c H^{n+1}\left[k(U-2tT+t^2)\pm\eta t(T-t)\right].
$$
If either bound is strictly negative, its common deficit amplifies at least by $H$ at every later step because all subsequent matrices are stochastic, contradicting boundedness. This proves the formula.

The viable starts form a compact convex set by intersection of finite-horizon projections. In the plain relation every $t=D^{-n}$ is an isolated feasible input along the parabola, since there $(T-t)^2\ge(\eta/k)t\,|T-t|$. This rules out a semialgebraic slice, which can have only finitely many isolated contacts along a polynomial curve. For $R_1$ a second proof follows from undecidability. A semialgebraic set restricted to the parabola would have eventually constant membership along $D^{-n}$.

## Eleven sliders, with all wall slopes fixed

There is a direct [thirteen-slider consequence](../gates/two_integer.md#thirteen-sliders) using $E(y_0)$ for the supplied starting point. A sharper result follows by changing the launch of [the eleven-slider construction](../travel/price_boundary.md). That paper charges for a local balance instead of storing it. Its original launch sets the local price to the product of a free distribution with the initial code. To apply it here, use its notation $b=H$, $h=D$, $\lambda=1/D$, $G=4H+4$ and the same stochastic rows as above. Denote its potential by $\mathcal H$ to avoid confusing it with our normalization. Only the following modifications are needed.

1. Use the four-component input state $y_*=(8,8,T,U)$ and cap $\mathcal U=E(y_*)$, with $U=T^2$ for an actual device. The first two coordinates of $E$ and its total sum stay fixed. Just three entries of the cap change.
2. In the single convex hull of triples, allow launches from all $(8,8,S,V)$ for independent $S,V\in[0,1/4]$. The output code is $(cS,0)$, the output distribution pair satisfies $\theta'_1=r(S)$ in the same triangle as in that construction, and the scalar price is $g=m(S,V)$. This polytope is fixed. Keep its continuations, filler, halfspace cut and all other geometry. Since the cap is imposed directly on $x$ after forming the fixed sets, the wall directions stay fixed even after eliminating auxiliary variables.
3. Use $C_{\rm launch}=64(G+8)$ for the constant in [the first B estimate](../travel/price_boundary.md#why-an-early-error-cannot-disappear), and use that larger constant in the subsequent choice of $\epsilon$. Every constant is independent of $n$.

The local distribution comparison still holds throughout the convex hull. For a launch $P_i(\phi(8,8))\ge4$, $|g|\le1$, and $d=2H+2$ still works. To verify the first B estimate explicitly, put $\mathcal H(y;t)=\max(0,s_1-u,s_2-v)+\theta\cdot t$ for $y=(s,\theta)$ and $t=(u,v)$. At the intended launch $g=\mathcal H(y';t_0)$. At a launch from $(8,8,S,V)$, the difference is at least $-2\|(S,V)-(T,U)\|_1$, directly from the two affine formulas. At a continuation it is at least $-(G+4)$.

In any mixture combine launches into one with parameters $(S,V)$ and write $\mu$ for the continuation weight. By convexity of $\mathcal H$ in the target and the triangle inequality,
$$
g-\mathcal H(y';t_0)\ge -(G+8)\mu-2\|\theta-(T,U)\|_1,\qquad
\mu\le (8-s_1)/6 .
$$
Indeed $(1-\mu)\|(S,V)-(T,U)\|_1\le\|\theta-(T,U)\|_1+2\mu$. The case of no launch uses the continuation bound alone.

For a scaled first B state $v=\tau E(y)$ and expected scale $z$, put $\Delta=\|v-z\mathcal U\|_1$. Both $\tau(8-s_1)$ and $\tau\|\theta-(T,U)\|_1$ are at most $64\Delta$. This follows by subtracting $\tau\mathcal U$ and using $|\tau-z|\le\Delta/6$, since $E$ scales the four readings by $1/32$. Multiplying the last estimate by $\tau$ proves the required launch bound with $C_{\rm launch}$.

The [travel error and halt-delay proof](../travel/price_boundary.md#the-half-bill-and-its-error-terms) now applies unchanged. In particular the cap is still an exact unit-scale start if there is no mismatch. The filler still gives full dimension by using small positive scales. For attainment, extend any finite true computation through at least the switch, choose the backwards probabilities and truncate. The launch cost is exactly $m(T,T^2)$ and the later discounted costs telescope as before. At one B visit the old lower bound still holds, and taking this launch gives at most $\epsilon$ extra in the half-bill. Before this correction the full one-visit B target is $56.5+1/(D-1)-12/D$, strictly between 56 and 56.5 for $D\ge32$. As $2\epsilon<1/2$ it still rounds to 57.

Thus agreement of named affordability at every integer budget and agreement of all anonymous component counts are both co-r.e.-complete, while even eventual agreement of counts is undecidable. In ideal operation the rail runs from zero to three and the eleven sliders start and end at zero. Only the two disjoint full-dimensional openings may be used while the rail lies between one and two. The meter charges every coordinate at unit rate and rounds only the final bill. A player can alternate visits arbitrarily many times. The plain device always has first integer budgets 53 and 57 for one A or B visit, then $65+6j$ and $68+6j$ for alternating words of $2j+1$ visits with $j\ge1$. The additional fixed halfspace at B changes this table at all sufficiently long lengths precisely for halting inputs.

## One scalar control in eleven state coordinates

The separate [shift-register construction](viability_prior.md#encoding-a-trajectory-in-a-scalar-sequence) now needs only eleven coordinates. Let $D_0(a,b)\le c_0$ describe $R_1$ including its cube bounds. In an eleven-sample window $z$ take $a=4(z_0,\ldots,z_4)$, $b=4(z_6,\ldots,z_{10})$. Drop the first sample and append any control in $[-2,2]$. Require $z\in[-2,2]^{11}$,
$$
|z_0|\le1,\quad |z_6-4z_0|\le3,\quad |z_8-4(z_0+z_1)|\le5,\quad
D_0(\sigma a,\sigma b)\le c_0+L(1-\sigma z_5)\mathbf1
$$
for both signs $\sigma$, with $L$ larger than twice the maximum absolute row residual on the outer box. Start from $(0,0,0,3/4,3/4,0,y_0/4)$, where the last term is a block of five coordinates.

These starts are strictly interior to the constraint polytope. The third absolute-value constraint at time three forces sample eleven to be at least one. Every sample on an infinite trajectory has magnitude at most one. The second constraint therefore repeats ones every six samples. At those centers the positive sign enforces consecutive pairs of $R_1$. Conversely any surviving trajectory extends the initial samples by $1,y_1/4,1,y_2/4,\ldots$. Every other center has magnitude at most $1/4$ and every neighboring pair sums to at most $5/4$ except the initial pair of $3/4$ entries. Thus all tests pass.

This gives the same undecidable membership in a centrally symmetric invariant kernel for a controllable nilpotent shift with one scalar input. The [norm approximation argument](viability_prior.md#an-explicit-exponential-bound) uses blocks of eleven instead of seventeen and the same $8/9$ factor. Its supporting inequality now reads $z_3+z_4\le3/2$. Exact norm equality to one remains undecidable despite polynomial-time approximation.

## Checks and scope

Run `python -B lab/test_slider_limit.py`. The [checker](../../lab/test_slider_limit.py) uses $D=32$, $c=1/4$ and a small substitute map
$$
u'=\min(32u,2),\qquad v'=(1+v)/5
$$
with common correction $-|u-c|$. This map always reaches $u=2$ at time $n+1$ and stays there, sufficient for the same guard. It has $\alpha=641/1024$, $\beta=640/1024$ and $\eta=1/1024$. For $n=1,\ldots,7$ the checker verifies the affine launch and telescoping price for each of the four terminal point distributions. It also checks both slopes of the exposing corner. For $n=1,2$ exact rational linear programs test a relaxation containing **all** convex mixtures using the local lower bound on $d$. The guarded relaxation accepts $n+1$ continuations after launch, rejects $n+2$, and the plain version accepts $n+2$. Both off-center tangent probes fail even without the guard. Feasibility of the relaxation alone would not prove survival. The separate backward witnesses give the lower horizons.

Additional tests probe mixed launches at three scale values, verify rounding at a single B visit and replay the eleven-sample control windows on a small halving relation. These are local checks, separate from a full machine simulation or the [independent pricing LPs](../../lab/test_price_boundary.py) for the original launch.

[Karimov, Ouaknine and Worrell](https://arxiv.org/abs/2612.11770) decide termination from every initial state and [Wang and Tan](https://arxiv.org/abs/2612.23692) study nontermination with a free start. Here the input is a prescribed rational point. [Rungger and Tabuada](https://arxiv.org/abs/1601.00416) treat inner and outer approximation of controlled invariant sets. Exact boundary membership uses different quantifiers. The proofs here extend the repository's [projected inequalities](five_survival.md#lean-scope) by mathematical arguments. There is no Lean verification of the clock, fixed geometry or dimension bounds, no claim of historical priority and no physical trial.
