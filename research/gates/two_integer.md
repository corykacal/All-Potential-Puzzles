# Undecidable comparison with two openings at whole-number budgets

Two openings can simulate a counter machine at [exact rational budgets](two_passages.md). In that construction whole-number readings can hide the entire difference. A different choice of openings makes even **eventual agreement of anonymous counts at integer budgets undecidable**. Thirteen sliders and a rail suffice.

**Infinite path problem.** Given a rational starting point $y_0\in[0,1]^d$ and a closed rational polytope $R\subseteq[0,1]^d\times[0,1]^d$, is there an infinite sequence of **real** points with
$$
(y_i,y_{i+1})\in R\qquad(i\ge0)?
$$
There is one convex relation. The start is prescribed. The sequence may be nondeterministic. We take $d\ge1$ and allow lower-dimensional polytopes and an empty relation.

**Theorem.** Each of the following comparison problems is Turing-equivalent to the infinite path problem. Input consists of two devices with two disjoint compact convex rational polytope openings each, a single travel meter and positive rational prices. The number of sliders is part of the input.

1. At every nonnegative integer budget do the same named reduced routes fit?
2. At every nonnegative integer budget do the numbers of solution components agree?
3. Do those numbers agree at all sufficiently large integer budgets?

The reduction from infinite paths to each comparison uses a single pair of devices. It suffices to have unit prices, nonnegative sliders, two congruent full-dimensional openings in each device and one additional halfspace per opening in the second device. The reduction in the other direction uses finitely many queries to an infinite path oracle.

The [prescribed-start survival construction](../departure/survival_prior.md) proves that the infinite path problem is complete for complements of recursively enumerable sets. Thus all three comparisons are undecidable. The first two are also complete for this class, since any failure can be found by enumerating integer budgets, enumerating the finitely many routes at each budget by the rail bound, and testing each by rational linear programming. For eventual agreement we assert the stated Turing equivalence and the lower bound. The results concern ideal continuous movement with exact costs. Rounding applies only to the final budget threshold.

## From integer comparison to infinite paths

Use the [two-passage rules](two_passages.md#motion-price-and-folding). Move the rail from zero to three, starting and ending with the sliders zero. In the open strip between one and two stay within one of the openings. In the two rooms including the strip boundaries allow free adjustment in the common outer box. Charge total variation with the specified coordinate prices. Traversals of one opening cancel in adjacent pairs. For each affordable reduced word there is one contractible component, including at its minimum cost.

Write $D$ for the weighted Manhattan distance on sliders, $P$ for the rail price, and $g$ for the minimum distance between the two openings. Fix a start $X$ and denote the other opening by $Y$. Fold the route $X(YX)^r$ at its middle visit. With $x_i$ alternating between $X$ and $Y$ starting in $X$, define
$$
 a_r=\min\left\{D(0,x_0)+\sum_{i=0}^{r-1}\big(D(x_i,x_{i+1})-g\big)\right\}.
$$

Reading each half from reset gives the lower bound and reflecting a minimizing half attains it. Thus the first affordable real and integer budgets are
$$
 T(r)=sr+3P+2a_r,\qquad B(r)=\lceil T(r)\rceil,\qquad s=2(P+g).
$$

Every finite minimum is a rational linear program. Since every excess is nonnegative, truncation gives $a_{r+1}\ge a_r$. Alternating a nearest pair bounds $a_r$ above by the reset distance to its X endpoint. Let $a_\infty=\lim a_r$.

**An exact cut test.** For rational $b\ge0$, the condition $a_\infty\le b$ is an infinite path question. Use a special start state and ordinary states $(x,v)$ with $x\in X$ and $0\le v\le b$. The first step chooses any such state satisfying $D(0,x)\le v$. A further step from $(x,v)$ to $(x',v')$ requires some $y\in Y$ with
$$
v+D(x,y)+D(y,x')-2g\le v'.
$$

These are bounded polyhedral relations after eliminating auxiliary variables for $y$ and absolute values. Add a flag zero at the special start and one at ordinary states. Take the convex hull of the initial and ordinary transition relations in the product of the state spaces. Both output flags are one, and from input flag zero or one only the appropriate relation can occur. No fractional flag is reachable. Encode the special start by fixed rational coordinates and rescale the bounded coordinates into a unit cube.

A path of arbitrarily many steps exists exactly when all even-indexed $a_r$ are at most $b$. Each finite path keeps track of the reset expense and two transitions per subsequent step. Conversely a minimizing list supplies its partial expenses as $v$. Arbitrarily long paths from a fixed start give an infinite path by compactness. Take successively converging subsequences in each coordinate of the path, then a diagonal subsequence. Closedness preserves every transition. This also proves the compactness assertion used later. The even-indexed terms have the same limit as the full sequence.

**Extracting the integer tail.** Take a positive common denominator $l$ for all slopes $s$ under comparison. For $r=kl+j$ with $0\le j<l$,
$$
B(kl+j)=kls+\lceil js+3P+2a_{kl+j}\rceil .
$$
The last term increases weakly to the integer $\lceil js+3P+2a_\infty\rceil$. This remains true at an integer limit because the approach is from below. Compute that integer using the cut test over the known bounded range, treating negative cutoffs as false. Evaluate successive finite linear programs on this residue until the last term attains its terminal integer. It must then stay there.

Thus each starting opening gives a finite list and an arithmetic tail on each residue. Compare the named lists and tails directly. For counts, use a formal variable $z$ and sum $z^{B(r)}$ over both starts and all $r$. Each tail contributes $z^a/(1-z^h)$ for integer starting bill $a$ and positive integer step $h$. Divide the sum by $1-z$ to count all components affordable at each budget. Equality of the rational functions decides agreement everywhere. Their difference is a polynomial exactly when the counts agree eventually. All these operations terminate with the infinite path oracle.

## From infinite paths to two openings

Given $(R,y_0)$, we build a plain and a restricted device. They have equal prices at every length if an infinite path exists. Otherwise, at every sufficiently large length both starts in the restricted device miss a whole-number budget that the plain device meets. The main idea is to make each step earn a small discount on travel. A loss at even one early step leaves a permanent shortfall.

Use
$$
m=2d+1,\qquad M=3d+1,\qquad
\lambda=1/8,\qquad \delta=1/(8M).
$$
For nonnegative vectors write $|x|$ for their coordinate sum. Encode a point by
$$
E(y)=(1+y_1,2-y_1,\ldots,1+y_d,2-y_d,1),\qquad U=E(y_0).
$$
Every coordinate lies in $[1,2]$ and $|E(y)|=M$.

### The shared inequalities and one extra cut

Let $H_j(x,p)\le0$ be a finite list of homogeneous linear inequalities defining the cone
$$
(x,p)=(tE(y),\lambda t E(y')),\qquad t>0,\quad (y,y')\in R,
$$
together with zero. To obtain the list, use $t=|x|/M$, replace $y_i,y'_i$ by $u_i=x_{2i-1}-t$, $u'_i=p_{2i-1}/\lambda-t$ in a description of $R$, and multiply the constant bounds by $t$. Include $0\le u_i,u'_i\le t$, impose pair sums $3t,3\lambda t$ on $x,p$ respectively, and set their last coordinates to $t,\lambda t$. Write equalities as two inequalities. At $t=0$ these requirements give only zero.

Choose $C=8(1+B)/\lambda$, where $B$ bounds the absolute coefficients in every $H_j$. Define
$$
\ell=\lambda|x|-|p|,\qquad S(p)=Mp_m-|p|,\qquad D(x,p)=|x|+|p|.
$$

The plain device allows the following local pairs at each opening.
$$
0\le x\le U,\quad 0\le p\le 2\mathbf1,\quad \ell\ge0,\quad S(p)\ge0,\quad
H_j(x,p)\le C(\ell+S(p))\quad\text{for all }j .
$$
The restricted device adds the single inequality
$$
S(p)\le\ell.
$$

Consequently a restricted pair with $\ell=0$ lies in the original cone exactly. To see how the plain device can ignore $R$, form a vector $V$ from $E(0)$ by decreasing the first coordinate by $1/2$ and increasing the last by $1/2$. Then $|V|=M$. In the plain device the sequence
$$
x_0=U,\qquad x_i=\lambda^i V\quad(i\ge1),\qquad p_i=x_{i+1}
$$
is legal. It has $\ell_i=0$, $S(p_i)=\lambda|x_i|/2$, and
$H_j(x_i,p_i)\le B(1+\lambda)|x_i|$.

Both pair sets have interior. At $x=U/2$, $p=\lambda V/4$ we have $\ell=\lambda M/4$, $S(p)=\lambda M/8$. Every displayed inequality including the extra cut is strict by the same coefficient bound.

### Physical coordinates in the model

Use the following slider positions **before scaling**, writing $3$ in a vector for the constant three in every coordinate.

| Opening | First $m$ | Next $m$ | Final coordinate $z$ |
| --- | --- | --- | --- |
| A | $3-x$ | $3-p$ | $[1,1+\delta D(x,p)]$ |
| B | $3-p$ | $3-x$ | $[3-\delta D(x,p),3]$ |

Here $\delta D\le(1+\lambda)/8$, so the openings are disjoint. The table defines rational convex polytopes since the local variables are determined affinely by the first two blocks. They have full dimension by the strict interior witness and the positive width in $z$ there. Swapping blocks and reflecting $z$ about two interchanges the openings. Use the same table in both devices, adding the cut to each opening in the restricted device.

Multiply **all slider coordinates** by 112, using the scaled outer box $[0,336]^{2m+1}$. Leave the rail unchanged. Charge unit prices. We work below in unscaled coordinates for the slider half-bill $h_X(r)$. The complete price is
$$
T_X(r)=2r+3+224h_X(r).
$$

## The cost of failing a step

Fix a half-list $i=0,\ldots,r$ starting at $X$, with $r\ge1$. Write $D_i=D(x_i,p_i)$ and let $(u)_+$ be the coordinatewise positive part. Put
$$
e_i=|(x_{i+1}-p_i)_+|,\qquad
f_i=|(p_i-x_{i+1})_+|.
$$

The first two blocks cost $6m-D_0$ to set. As in the [orbit formula](two_passages.md#an-orbit-realized-by-two-openings), a switch costs
$$
D_i-D_{i+1}+2e_i+2|(p_{i+1}-x_i)_+|.
$$

For the last slider use the highest A and lowest B values at each visit. The first A, if present at the start, is indifferent since its setup and its first switch cancel its own reading. Each other A helps by rising and every B helps by falling. With $z_A=1,z_B=3$, the first reading then costs $z_X+\delta D_0$ for A or $z_X-\delta D_0$ for B. Each switch costs $2-\delta(D_i+D_{i+1})$.

The total half-bill is therefore at least
$$
6m+z_X+2r-\sum_{i=0}^r w_iD_i+2\sum_{i<r}e_i ,
$$
where $w_r=1+\delta$, $w_i=2\delta$ for $i<r$, with just one exception, $w_0=0$ if $X=A$.

Define the target half-bill
$$
h^*_X(r)=6m+z_X+2r-\sum_{i=0}^r w_i(1+\lambda)M\lambda^i .
$$
The plain sequence above attains it. Indeed $p_i=x_{i+1}$ and $p_{i+1}\le x_i$, and the sums of the two blocks' local parameters are $D_i=(1+\lambda)M\lambda^i$. Every path in $R$ of at least $r+1$ transitions from $y_0$ attains it in the restricted device as well. Use $x_i=\lambda^i E(y_i)$ and $p_i=x_{i+1}$, defining $x_{r+1}$ for this last assignment. Coordinate bounds follow from $1\le E(y)_j\le2$.

**Lower bound with a uniform penalty.** Let
$$
\Delta_i=M\lambda^i-|x_i|,\qquad
K_i=(1+\lambda)\sum_{j=i}^r w_j\lambda^{j-i}.
$$
We have $\Delta_0\ge0$ and
$$
D_i=(1+\lambda)|x_i|-\ell_i,\qquad
\Delta_{i+1}=\lambda\Delta_i+\ell_i+f_i-e_i .
$$

Subtract the target half-bill and expand this recurrence. The excess is bounded below by
$$
K_0\Delta_0+\sum_{i=0}^r w_i\ell_i
+\sum_{i<r}\left[K_{i+1}(\ell_i+f_i)+(2-K_{i+1})e_i\right].
$$
Indeed each $\Delta_i$ enters with weight $(1+\lambda)w_i$, and its contribution from earlier steps has successive powers of $\lambda$. No sign assumption on the intermediate $\Delta_i$ is required.

For every $i\ge1$ we have
$$
2\delta(1+\lambda)\le K_i\le
\frac{(1+\lambda)(1+\delta)}{1-\lambda}<2.
$$
Also $K_0\ge\lambda K_1$. Thus the target is optimal in the plain device, and in both devices the excess is at least
$$
c\left(\Delta_0+\sum_{i<r}(\ell_i+f_i+e_i)\right)
$$
for a constant $c>0$ independent of length and start. Take the minimum of $2\lambda\delta(1+\lambda)$ and $2-(1+\lambda)(1+\delta)/(1-\lambda)$.

For the remaining case $r=0$, both devices satisfy $D_0\le(1+\lambda)M$. The unscaled minimum half-bills in the plain device are
$$
h_A(0)=6m+1-(1+\lambda)M,\qquad
h_B(0)=6m+3-(1+\delta)(1+\lambda)M.
$$
Use the lowest possible $z$ on each opening and maximize $D_0$. The plain sequence attains both bounds. If a first step from $y_0$ exists in $R$, the restricted device also attains them.

## A sharp uniform estimate in Lean

[IntegerPenalty](../../proofs/IntegerPenalty.lean) checks a sharper coefficient than the elementary bound above. For $1\le k\le r$ put
$$
D^{\rm fail}_k=\Delta_0+\sum_{i<k}(\ell_i+f_i+e_i).
$$
The excess half-bill is at least $9D^{\rm fail}_k/(224M)$, giving an excess of at least $9D^{\rm fail}_k/M$ in the full scaled puzzle. The calculation multiplies the half-bill by $448M$ and telescopes the potential $\min(144\Delta,(504M+63)\Delta)$. This handles both signs of every intermediate deficit. The uniform coefficient cannot be increased over all allowed traces. For A first, taking all local pairs zero gives defect $M$ and a full excess tending to nine as the length tends to infinity.

The file checks the scalar recurrence, arbitrary allowed tag settings, attainment with full tag widths, and the integer threshold implication. Given a prefix lower bound $D^{\rm fail}_k\ge1/q$ with positive integer $q$, separation holds whenever $r\ge k$ and $18\cdot8^r>qM(504M-81)$. The proof uses integer accounting after clearing denominators for one trial. Realizing the scalar data from the cone, the dropped nonnegative switch term, compactness giving the positive prefix bound and the interpretation as solution components remain separate mathematical steps.

## Why an integer budget detects failure

If there is an infinite path, we have proved exact agreement on every route. Otherwise compactness gives an integer $k\ge1$ for which no path of $k$ steps from $y_0$ exists. In the restricted device minimize
$$
\Delta_0+\sum_{i<k}(\ell_i+f_i+e_i)
$$
over the compact set of local choices through visit $k$. A zero minimum would give $x_0=U$ by the box bounds, $p_i=x_{i+1}$ in every step and $\ell_i=0$. The cut then forces $S(p_i)=0$ and all cone inequalities. Induction gives $x_i=\lambda^i E(y_i)$ for a legal path of $k$ steps, a contradiction. Therefore the minimum is strictly positive. Every longer half-list pays a fixed positive excess by its first $k$ steps alone.

The geometric sum in the target at $r\ge1$ equals
$$
(1+\lambda)M\left[
\frac{2\delta}{1-\lambda}-2\delta\,\mathbf1_{X=A}
+\left(1+\delta-\frac{2\delta}{1-\lambda}\right)\lambda^r
\right].
$$
Multiplying the constant part by 224 gives exactly 9 for A and 72 for B. Define the integer
$$
I_X(r)=2r+3+224(6m+z_X+2r)-
\begin{cases}9&X=A,\\72&X=B.\end{cases}
$$
The plain full bill equals
$$
I_X(r)-224(1+\lambda)M
\left(1+\delta-\frac{2\delta}{1-\lambda}\right)\lambda^r.
$$
The subtracted quantity is positive and tends to zero. For all sufficiently large $r$, the plain route fits budget $I_X(r)$ while the restricted route exceeds it. These integers grow without bound. Because the openings are nested, no other route can be gained in the restricted device to offset this loss. At each finite budget only finitely many routes fit by the rail bound. Consequently even eventual agreement of anonymous counts detects infinite survival. This finishes both reductions.

## Thirteen sliders

Use the [five-coordinate survival construction](../departure/five_survival.md) with its two relations $R_0,R_1$ and prescribed start zero. There is always an infinite path for $R_0$. One extra inequality gives $R_1$, for which infinite survival is undecidable. This extra structure allows a shorter encoding.

Set $d=5$ and replace the dimensions and encoding by
$$
m=d+1,\qquad M=d+2,\qquad
E(y)=\left(1+y_1/d,\ldots,1+y_d/d,\ 2-\sum_i y_i/d\right).
$$
The sum is $M$ and all entries lie in $[1,2]$. In the homogeneous cone use $t=|x|/M$, $u_i=d(x_i-t)$, $u'_i=d(p_i/\lambda-t)$, and $|p|=\lambda |x|$. Impose the homogenized relation and cube bounds on $u,u'$. These conditions recover both last coordinates by subtraction from the respective sums. They replace the original pair and last-coordinate equations.

Omit $S$ entirely. Keep $0\le x\le E(0)$, $0\le p\le 2\mathbf1$ and $\ell\ge0$ in both devices. For the plain device impose the cone forms of $R_0$ relaxed to
$$
H_j(x,p)\le C\ell.
$$
For the restricted device impose the extra form of $R_1$ with that same relaxation. Choose $C$ as above for the combined list. This is still one extra halfspace in each opening. The choice $x=E(0)/2,\ p=\lambda E(0)/4$ is strictly interior by $\ell=\lambda M/4$ and the coefficient bound.

When $\ell=0$ the selected relation holds exactly in each device. Instead of the vector $V$, use an infinite path of $R_0$ to attain the plain target at every length. The penalty proof, compactness argument and budget arithmetic are unchanged. Keep $\lambda=1/8$, $\delta=1/(8M)$ and scale 112. This gives $2m+1=13$ sliders for each lower bound.

The thirteen-slider family varies the transition relation. If all wall directions must remain fixed, [nineteen sliders](fixed_guard.md#whole-number-comparison) suffice with a single rational input changing three bounds.

## A nineteen-crossing example

Start at $y_0=1$ and require $1/4\le y\le1$, $y'=y/2$. The only path makes three transitions before failing the guard. Use the general construction with $d=1$, $M=4$, $m=3$, $\delta=1/32$. For reproducible prices choose these equivalent cone equations **before** relaxation, writing each equality as two inequalities.

$$
x_1+x_2=3x_3,\quad p_1+p_2=3p_3,\quad
p_3=\lambda x_3,\quad p_1-p_3=\lambda(x_1-x_3)/2,\quad
5x_3/4\le x_1\le2x_3 .
$$

Here $C=256$. Equivalent descriptions of the exact cone can give different slack relaxations. At $r=3$ the restricted price first increases, by $231/2097152$ from either start. The first **whole-unit** change occurs at $r=9$, giving 19 visits.

| Start | Plain integer threshold | Restricted integer threshold |
| --- | ---: | ---: |
| A | 8300 | 8301 |
| B | 8685 | 8686 |

Run `python -B lab/test_two_integer.py --full` for the [exact checks](../../lab/test_two_integer.py). The direct rational programs optimize unrestricted complete visit lists through seven visits and independently replay their movement. The longer result uses a prefix certificate and explicit feasible records.

For $r\ge4$ put $c'=2\delta(1+\lambda)=9/128$. By the coefficient bounds on $K_i$, the half-bill excess is at least

$$
\lambda c'\Delta_0+\sum_{i=0}^3(c'+2\delta\mathbf1_{i>0})\ell_i
+c'\sum_{i=0}^2\|x_{i+1}-p_i\|_1 .
$$

The test minimizes this bound over just the first four visits and checks the dual solution. After multiplication by 224 the lower bound is $119/8388608$. At $r=9$ it exceeds the fractional discount $1935/268435456$, which only gets smaller at later lengths.

For matching upper bounds through that first integer change take $y_i=2^{-i}$, $t_0=1$ and
$$
t_{i+1}=\lambda t_i(1-(1/4-y_i)_+/128),\quad
x_i=t_iE(y_i),\qquad p_i=x_{i+1}.
$$
Use the minimizing last-coordinate endpoints and reflect the half-list. Exact replay checks the inequalities and bills. These records fit the plain rounded prices for $r=0,\ldots,8$ and require just one more unit at $r=9$. This verifies the first change without requiring the longer lists to minimize the unrounded bill.

## Linear recurrence Positivity is a special case

For the integer linear recurrence Positivity problem, ask whether every term of a given sequence is nonnegative. See [Ouaknine and Worrell on low orders](https://arxiv.org/abs/1307.2779) and [Bacik et al., survey of Skolem and Positivity](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26abs.html) for the problem and its variants. The following simpler reduction to integer comparison needs no machine simulation. It does not transfer undecidability back to Positivity.

Use a companion matrix $A$ on the $d$ consecutive terms so that the initial vector is $v$ and the first entry of $A^iv$ is term $i$. Choose rational $b\ge1$ at least the largest absolute row sum of $A$, and $a\ge1$ at least $\|v\|_\infty$. Then
$$
u_i=\frac{A^iv}{ab^i}\in[-1,1]^d,\qquad
y_i=(\mathbf1+u_i)/2.
$$
Use the single rational relation in the unit cube
$$
y_1\ge1/2,\qquad
2y'-\mathbf1=(A/b)(2y-\mathbf1),
$$
where $y_1$ denotes the first coordinate of the input point $y$. The unique possible step stays in the cube, and the guard allows it exactly when the current term is nonnegative. Infinite survival therefore means Positivity. A recurrence of order $d$ uses $4d+3$ sliders in the two-opening reduction, in addition to the rail.

The polyhedral description is effective and finite. No step of the reduction requires finding the first failed transition or predicting the first separating budget. The proof compares mathematical devices and provides no bound on practical observation time or mechanical resolution.
