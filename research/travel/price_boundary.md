# Eleven sliders hide a computation at integer budgets

**Theorem.** For two disjoint full-dimensional rational convex openings, eleven sliders, one rail and a single unit-price travel meter, the following comparisons are undecidable.

* Do exactly the same named routes fit at every nonnegative integer budget?
* Do the numbers of solution components agree at every such budget?
* Do those counts agree at all sufficiently large integer budgets?

Only one additional halfspace on **one** opening separates the two input designs. The openings need not be congruent. The first two comparisons are complete for complements of recursively enumerable sets. The theorem concerns ideal real movements with rounding applied only to the completed bill.

The [thirteen-slider construction](../gates/two_integer.md#thirteen-sliders) sends five real state coordinates through the openings. Here only four cross. The missing quantity is the running balance of a discounted inequality. The last slider charges each term as travel. Its weight at the next computation is exactly the discount needed for cancellation.

## What the observer sees

Use the [two-opening rules](../gates/two_passages.md#motion-price-and-folding). Starting at rail zero and sliders zero, finish at rail three and sliders zero. Adjust freely in the outer box except in the open strip between rail values one and two, where the pose belongs to A or B. Count the total variation of every coordinate. Traversals are named by their opening, cancelling adjacent equal letters in pairs. At each budget each affordable reduced word contributes one contractible solution component.

A reduced word has $2r+1$ visits, alternating from start $X=A$ or B. Write $h_X(r)$ for the minimum slider travel from zero through the **first** $r+1$ visits with free final pose. Reading both halves from reset and reflecting a minimizing half gives the full price
$$
T_X(r)=2r+3+2h_X(r).
$$

The unrestricted design has the following first affordable integer budgets on **every** input.

| Start | One visit | $2r+1$ visits for $r\ge1$ |
|---|---:|---:|
| A | 53 | $65+6r$ |
| B | 57 | $68+6r$ |

The restricted design has this same table if the encoded machine runs forever. If it halts, for each start every sufficiently long word misses its displayed budget. Since the restricted openings are subsets, there is no compensating increase in the number of affordable words. Thus even agreement with this fixed table is undecidable. The table describes rounded prices, with no assertion of equal unrounded bills.

## The computation and its local price

Use the [four stochastic rows construction](../departure/five_survival.md#starting-data), including the absorbing halt rectangle. Here are the exact properties needed. A fixed universal machine has rational starting code $t_0$ depending on the finite input, running codes $t=(u,v)$ with $0\le u<1$, $0\le v\le1/2$, and absorbing halt code $(2,0)$. Put $\phi(t)=(0,u,v,1)$. Given four finite nonempty lists of positive rational probability rows, write $P_i(z)$ for the minimum of $a\cdot z$ over list $i$, indexed from zero. Every row has $a_1>1/2$. Let $\alpha>0$ be the least entry over all rows. At every true step $t\to t'$,
$$
bP(\phi(t))=B\mathbf1+\phi(t'),\qquad 0\le B\le2b.
$$
Choose $b=h^2$ with integer $h\ge32$ divisible by eight and set $\lambda=1/h$. This is allowed because the [common row construction](../departure/survival_prior.md#a-machine-with-a-test-on-the-next-minimum) takes $b=8K$ for any sufficiently large integer $K$. The [separated tape rectangles](../gates/two_prior.md#a-planar-machine-with-separated-cases) give the effective source reduction.

A stored state is $y=(s,\theta)$ where $s\in[0,8]^2$ and $\theta$ belongs to the triangle of nonnegative pairs of sum at most one. Set $y_*=(8,8,0,0)$, and $G=4b+4$. Use a **single** rational convex polytope of triples $(y,y',g)$, the convex hull of the following launch and continuation sets. The signed number $g$ is a local price. Always require $|g|\le G$.

* **Launch.** Set $y=y_*$, choose any $\theta'$, take $s'=t_0$, and put $g=\theta'\cdot t_0$.
* **Continue.** Require $s,s'\in[0,2]^2$. Take $(p,p')$ from the convex hull of all $(a,e_i)$ with $a$ in list $i$ and $e_i$ the unit distribution at $i$. Put $\theta=(p_1,p_2)$, $\theta'=(p'_1,p'_2)$ and $d=bp_3-p'_3$. Require
$$
\phi(s')\le bP(\phi(s))+(g-d)\mathbf1. \tag{1}
$$

Each minimum in (1) stands for a finite list of inequalities. The distributions and $d$ are local witnesses, projected out. They are not carried between transitions.

For a true code $t$ define
$$
e(s,t)=\max(0,s_1-u,s_2-v),\qquad H(y;t)=e(s,t)+\theta\cdot t .
$$

**Local inequality.** At any true step $t\to t'$, every triple, including convex mixtures, satisfies
$$
g\ge H(y';t')-b H(y;t)+b\alpha\|s-t\|_\infty. \tag{2}
$$

Indeed the [projected distribution inequality](../departure/five_survival.md#a-projected-distribution-inequality) gives
$$
d\ge B+\theta'\cdot t'-b\theta\cdot t.
$$
This follows by expanding $p\cdot\phi(t)\ge p'\cdot P(\phi(t))$ on the listed vertices. For launch triples use the witness $d=2b+2$ instead. It satisfies this last bound and (1), since $P_i(\phi(8,8))\ge4$. Both inequalities survive convex mixtures with the mixed witness. For every row $a$,
$$
a\cdot(\phi(s)-\phi(t))\le e(s,t)-\alpha\|s-t\|_\infty .
$$
All four entries of the difference are at most $e$. If the largest absolute change is positive in sign, the fixed zero entry falls short of $e$ by that change. If negative, the changed entry itself does. Applying this estimate to a minimizing row at $\phi(t)$ in each list and then using (1) proves (2).

**Attainment.** For any finite true computation, start with an arbitrary final distribution. Work backwards by choosing one minimizing row at each list on $\phi(t)$ and weighting it by the corresponding entry of $p'$. This gives $p$ with equality in the distribution inequality. Use $s=t,s'=t'$ and $g=\theta'\cdot t'-b\theta\cdot t$. Equation (1) is tight, $|g|\le G$, and a launch supplies the first $\theta$. This includes computations continued after halting.

## The actual eleven sliders

For a nonnegative vector $v$ let $|v|$ denote the sum of its entries. Set
$$
E(y)=\left(1+y_1/32,\ldots,1+y_4/32,\ 2-\sum_{i=1}^4 y_i/32\right),
\quad U=E(y_*),\quad M=6 .
$$
All entries lie in $[1,2]$, with sum $M$. Use two blocks of five sliders and one extra slider $z$. The following are definitions by linear projection. At a visit choose
$$
x=v+w\le U,\qquad v=\tau E(y),\quad w=\sigma E(\hat y),\qquad \tau,\sigma\ge0 .
$$
Here $\hat y$ is any stored state. Define the output block $p$ and a scaled price $q$ by the following rule. The symbol $p$ now denotes a five-vector, independent of the earlier distributions.

* At A take $p=\lambda v,\ q=0$.
* At B use one triple above and put $p=\lambda\tau E(y'),\ q=\tau g$.

Zero scale makes the corresponding blocks zero. These are cones over rational polytopes truncated by $x\le U$. Equivalently scale every defining inequality and substitute scaled variables, so the products with $\tau,\sigma$ need no nonlinear constraints. Set
$$
D=|x|+|p|,\quad M'=(1+\lambda)M,\quad
\delta=1/(4M'),\qquad
z_A=1+\frac{\lambda}{2(1-\lambda)},\quad z_B=z_A+2.
$$
The small rational $\epsilon>0$ is specified below. The openings in the outer box $[0,4]^{11}$ are

| Opening | First five | Next five | Last slider |
|---|---|---|---|
| A | $3-x$ | $3-p$ | $[z_A,z_A+\delta D]$ |
| B | $3-p$ | $3-x$ | $[z_B-\delta D+\epsilon q,z_B]$ |

Use $3$ componentwise. Require $\epsilon G\le1/8$. Then $\delta D\le1/4$ and $\delta D\ge\tau/4$, so the intervals are ordered and the openings separated.

The restricted design adds only
$$
32(p_1-|p|/M)\le |p|/M \tag{3}
$$
at B, with block coordinates numbered from one. This is the single physical halfspace $s'_1\le1$ whenever $\tau>0$.

**Interior.** The vectors $w$ have a five-dimensional range at small positive scale because the input states have interior and the sum recovers the scale. At A, varying $v$ independently varies $p$ through an open set. At B use continuations with $g=G$. Every $s'$ interior to the allowed box with $s'_1<1$ works, since $d\le b$, and every $\theta'$ in the triangle comes from a distribution $p'$. Choose any corresponding mixture of rows for the input distribution. Thus $p$ varies through an open set in five dimensions. For each such $p$ small enough, $w$ gives a five-dimensional range of $x$ with $x<U$. These convex sets of block pairs have full affine span, and $z$ has positive width at positive scale. This proves full dimension, also with the cut.

## The half-bill and its error terms

Use visits $i=0,\ldots,r$ and first take $r\ge1$. Define
$$
\ell_i=\lambda |x_i|-|p_i|=\lambda |w_i|,\qquad
d_i=\|x_{i+1}-p_i\|_1,\qquad
L=M-|x_0|+\sum_{i=0}^r\ell_i+\sum_{i<r}d_i.
$$
Every term is nonnegative. For a fixed choice of local data use the highest A and lowest B reading of $z$ at each visit. This minimizes the half-bill, including for an initial A where setup and the first transfer cancel. Denote this half-bill by $H_{\rm bill}$. Put
$$
a_i=2\delta\ (i<r),\quad a_r=1+\delta,
\qquad a_0=0\ \text{instead if starting at A}.
$$
Define the target
$$
h_X^*(r)=30+z_X+2r-\sum_{i=0}^r a_i M'\lambda^i,\qquad
Q_r=2\sum_{i=0}^r q_i-q_r .
$$

**Travel inequality.** With $c=\lambda/12$,
$$
H_{\rm bill}\ge h_X^*(r)+cL+\epsilon Q_r . \tag{4}
$$
When $L=0$, all blocks match and $D_i=M'\lambda^i$. Also $p_{i+1}\le x_i$ by the entry bounds on $E$. In this case (4) is equality.

To verify (4), the first two blocks cost $30-D_0$ at setup. Their transfer cost is
$$
D_i-D_{i+1}+2e_i+2|(p_{i+1}-x_i)_+|,\qquad e_i=|(x_{i+1}-p_i)_+|.
$$
Adding the optimized last slider gives at least $30+z_X+2r-\sum a_iD_i+2\sum_{i<r}e_i+\epsilon Q_r$. For $f_i=d_i-e_i$, the deficits $\Delta_i=M\lambda^i-|x_i|$ satisfy
$$
\Delta_{i+1}=\lambda\Delta_i+\ell_i+f_i-e_i,\qquad
D_i=(1+\lambda)|x_i|-\ell_i.
$$
As in the [integer penalty expansion](../gates/two_integer.md#the-cost-of-failing-a-step), put $K_i=(1+\lambda)\sum_{j=i}^r a_j\lambda^{j-i}$. Substitution leaves the lower bound on excess over $h_X^*(r)+\epsilon Q_r$ of
$$
K_0\Delta_0+\sum a_i\ell_i+
\sum_{i<r}\bigl(K_{i+1}(\ell_i+f_i)+(2-K_{i+1})e_i\bigr).
$$
For $i\ge1$, $1/12\le K_i\le(1+\lambda)(1+\delta)/(1-\lambda)<3/2$, and $K_0\ge\lambda K_1$. This proves (4).

## Why an early error cannot disappear

For true time $k$ write $F_k(\tau E(y))=\tau H(y;t_k)$ and set $F_k(0)=0$. This function is 200-Lipschitz in the sum norm on the state cone, uniformly in $k$. Indeed $\tau=|v|/M$ and $\tau y_i=32(v_i-\tau)$ have Lipschitz constants $1/6$ and at most 38. The maximum term contributes less than 39, and the two linear terms at most $38(2+1/2)$.

Let $j_0$ be the first B visit, at index zero or one. A B visit $j$ produces the scaled state $u_j=\lambda p_j=\lambda^2\tau_j E(y'_j)$ that would arrive two visits later under perfect matching. For the first B visit, write $z=1$ if $j_0=0$ and $z=\lambda$ otherwise. Then
$$
\|v_{j_0}-zU\|_1\le L/\lambda,\qquad
\sum_{j\ {\rm at\ B},\ j+2\le r}\|v_{j+2}-u_j\|_1\le L/\lambda. \tag{5}
$$
For the first estimate $x_0\le U$ implies $\|x_0-U\|_1=\Delta_0$. When starting at A, the first B discrepancy is bounded by $\ell_1/\lambda+d_0+\ell_0+\lambda\Delta_0$. Each summand in the second estimate is at most $\ell_{j+2}/\lambda+d_{j+1}+\ell_{j+1}+\lambda d_j$ by the intervening A rule. Their sum has the claimed bound.

**Launch estimate.** For $C=12(G+4)$,
$$
q_{j_0}\ge b F_0(u_{j_0})-C\|v_{j_0}-zU\|_1 . \tag{6}
$$
For a unit launch, $g=H(y';t_0)$. For a continuation the difference $g-H(y';t_0)$ is at least $-(G+4)$. In a convex mixture its continuation weight is at most $(8-s_1)/6$, since continuation sources have $s_1\le2$. Convexity of $H$ in the output preserves this lower estimate. Multiply by $\tau$ and use
$$
\tau(8-s_1)=32(\tau U_1-v_1)\le64\|v-zU\|_1
$$
by the formula for $\tau$, and $b\lambda^2=1$. This proves (6).

At any later B visit $j=j_0+2k$ with $k\ge1$, (2) gives
$$
q_j\ge bF_k(u_j)-bF_{k-1}(v_j)
   + b\alpha\tau_j\|s_j-t_{k-1}\|_\infty .
$$
This inequality remains valid for mixtures containing launches. Add it over **any prefix** of B visits after (6). The final potential is nonnegative. By (5), each prefix sum of the $q$ terms is bounded below by
$$
-C' L + b\alpha\sum_{k\ge1\ {\rm in\ prefix}}\tau_{j_0+2k}\|s_{j_0+2k}-t_{k-1}\|_\infty,\qquad
C'=(C+200b)/\lambda .
$$
The empty prefix satisfies the same bound. $Q_r$ adds two prefix sums, one through $r$ and one through $r-1$. Choose
$$
\epsilon=\min\{1/(8G),\ c/(4C'),\ \lambda^2/10\}.
$$
Combining with (4) and keeping mismatch terms from just the first sum gives
$$
H_{\rm bill}\ge h_X^*(r)+\tfrac12 c L+
\epsilon b\alpha\sum_{1\le k,\ j_0+2k\le r}
\tau_{j_0+2k}\|s_{j_0+2k}-t_{k-1}\|_\infty . \tag{7}
$$

## A fixed delay after halting

If the machine halts at true time $N$, set $j=j_0+2(N+1)$. For every $r\ge j$ the restricted design pays
$$
h_X(r)\ge h_X^*(r)+\epsilon b\alpha\lambda^j. \tag{8}
$$

Indeed, write $\xi(v)=32v_1-33|v|/6$ on nonnegative vectors. Its Lipschitz constant is at most 38. The preceding B output satisfies $\xi(u_{j-2})\le0$ by (3), so $\xi(v_j)\le38L/\lambda$ by (5). The deficit recurrence gives $\Delta_j\le L$, hence $\tau_j=(M\lambda^j-\Delta_j-\ell_j/\lambda)/M\ge\lambda^j-L/\lambda$. Since $t_N=(2,0)$,
$$
\tau_j\|s_j-t_N\|_\infty\ge\tau_j(2-s_{j,1})
=\tau_j-\xi(v_j)\ge\lambda^j-39L/\lambda.
$$
Now $39\epsilon b\alpha/\lambda<c/2$ by the definition of $\epsilon$, proving (8) from (7). In particular the number of *extra* visits required to expose the discrepancy after reaching this index is bounded independently of the machine input.

## Exact rounding

In the unrestricted design, and in both designs if the machine never halts, follow a true finite computation with the backwards distribution choices above. Take $x_0=U$, $w_i=0$, $x_{i+1}=p_i$. Every A copies its state and shrinks the scale. The first B launches, then each later B computes one step. All $x_i\le U$ by $\lambda\le1/32$ and the entry bounds on $E$. The cut (3) holds on every running output. Thus $L=0$. A nonempty prefix sum of the $q$ terms ending at B index $j$ telescopes to $\lambda^j\theta'_j\cdot t_k$ for its true output code $t_k$, between zero and $2\lambda^j$. Consequently
$$
h_X^*(r)\le h_X(r)\le h_X^*(r)+4\epsilon\lambda^{r-2},\qquad r\ge1,
$$
using (7) and the two prefixes defining $Q_r$. Empty prefixes cost zero.

Summing the geometric series gives, with $I_X(r)$ the displayed integer for $r\ge1$,
$$
2r+3+2h_X^*(r)= I_X(r)-\left(2M'+\tfrac12-\frac1{1-\lambda}\right)\lambda^r.
$$
The coefficient in parentheses lies between 10 and 13, so this is strictly above $I_X(r)-1$. The full price correction is at most $8\epsilon\lambda^{r-2}\le0.8\lambda^r$. Thus the first integer budget is precisely $I_X(r)$. In the halting case (8) proves persistent failure for all $r\ge j+m$ with any fixed nonnegative integer $m$ satisfying $13\lambda^m<2\epsilon b\alpha$.

**Reading the halting time.** The finite witness still works with the cut until the B step producing the first halt code, at index $j-2$. For a fixed machine and any input halting after $N\ge1$ steps, the first differing length for start $X$ is therefore between
$$
4N+2j_0+1 \quad\text{and}\quad 4N+2j_0+5+2m.
$$
This locates it within a fixed additive number of visits, independently of the size of the input.

For $r=0$ the minimum half-prices are $30+z_A-M'$ and $30+z_B-M'-1/4$ respectively. A uses its lowest $z$. For B the loss in $D$ relative to $M'$ is $(1+\lambda)\Delta_0+\ell_0$. This more than covers any negative $\epsilon q_0$ by (6) with $L=\Delta_0+\ell_0$. Both minima are attained at $v=x=U$ with B launching to $\theta'=0$, giving $q=0$. The rounded prices are 53 and 57 as claimed.

The construction is effective over rational polytopes. Failure of either all-budget comparison is enumerable by the rail bound and finite linear programming. Together with the universal machine reduction this gives the completeness claims. No matching upper bound on the complexity of eventual agreement is asserted here.

## A 21-visit threshold

Take $b=1024$, $t_0=(0,1/4)$ and a machine that goes to $(2,0)$ in one step and stays there. For each $z=0,2,0,1$ in order take a single stochastic row
$$
(1/8-z/b,\ 5/8,\ 1/8,\ 1/8+z/b).
$$
Then $m=6$ works in the delay estimate. Start at B. At 19 visits the restricted price is below 122 by $39037987/277094100173131350016$. At 21 visits it exceeds 128 by $105092668827/567488717154573004832768$. The first differing **integer** threshold is therefore 21 visits for this start.

To exclude an earlier difference, the minimum slider distance between openings is two. In a transfer the first two blocks cost at least $(1-\lambda)(|x|+|\tilde x|)$ by the triangle inequality, where the tilde denotes the opposite visit. The last-slider reduction below two is bounded by $\delta(1+\lambda)(|x|+|\tilde x|)+\epsilon G(|x|+|\tilde x|)/M$, strictly less than this block bound for positive mass. Zero blocks attain two. Hence truncating a minimizing half-list by one visit saves at least six in full price including rail. The 19-visit upper bound propagates back through every $r\ge1$ before it. The singleton case was checked separately.

## Context and checks

[Koiran, Cosnard and Garzon](https://doi.org/10.1016/0304-3975(94)90229-1) establish universal computation by two-dimensional piecewise-linear dynamics. [Karimov, Ouaknine and Worrell](https://arxiv.org/pdf/2612.11770#page=1) study termination from every initial state. Here the initial reading is fixed and the update is enforced by a travel inequality. The [five-coordinate construction](../departure/five_survival.md) records a balance in the state. This proof prices its changes directly and makes any error in the two forward readings cost a strictly positive amount through the uniform row minimum. It does not prove undecidability for four-state-coordinate survival.

Run `python -B lab/test_price_boundary.py --full` for [finite exact checks](../../lab/test_price_boundary.py). These include independent rational minimization of the two long folded programs, allowing arbitrary convex mixtures and unmatched blocks, plus direct discounted traces through 301 visits. Omit the flag to skip the two longer optimizations. The argument is mathematical. The Lean proofs for the [earlier penalty](../gates/two_integer.md#a-sharp-uniform-estimate-in-lean) and [survival theorem](../departure/five_survival.md#lean-scope) do not cover this discount, launch estimate, geometric realization or dimension bound. No physical tolerances or trials have been tested.
