# Nine sliders and a four-state decision problem

**Two rational convex openings and nine sliders suffice for undecidable comparison over all route lengths.** The rail adds one physical coordinate. Within each device the two openings are congruent, disjoint and full-dimensional. Every unit of travel costs one. Every family in this construction agrees with its comparison device at **every integer budget**. Exact rational budgets still detect a halt.

The [two-passage proof](two_passages.md#an-orbit-realized-by-two-openings) gives the geometric step. This note bounds the dimension independently of program size. Fix one universal machine. Its entire transition table determines fixed rational wall slopes. The variable input controls just **one scalar upper bound**, used in both openings. The comparison adds the same single linear restriction to each. If congruence within the second device is dropped, changing only one opening also suffices.

## What the folding proof needs

Use the [crossing rules](two_passages.md#motion-price-and-folding) with $m=4$. All travel starts and ends with sliders at zero. For each visit choose any $0\le x\le U_0$ and $0\le p\le G(x)$ in four coordinates. The two openings put these choices on the sliders as $(3-x,3-p,z)$ and $(3-p,3-x,z)$, with $z$ in $[1,2]$ and $[3,4]$ respectively. Here $3$ within a vector means three in every coordinate. Assume $G$ is order preserving, $G(U_0)\le U_0$ and $G$ has Lipschitz constant $L<1$ in the sum norm. Write $U_{r+1}=G(U_r)$.

Two details of that proof are useful.

* For an alternating word of length $2r+1$ the minimum bill equals an integer minus $2(|U_r|+|U_{r+1}|)$, where $|U|$ is the coordinate sum. The integer depends only on the length, dimension and starting opening.
* Every minimizing sequence has **exactly** $(x,p)=(U_r,U_{r+1})$ at the middle visit. Indeed each half must be optimal. Each excess $e_i=|(x_{i+1}-p_i)_+|$ incurs net penalty at least $(1-L)e_i$ in the half estimate, so all vanish. Induction gives $x_i\le U_i$ and $p_i\le U_{i+1}$. At the middle the sum of those two bounds must be attained, forcing equality in every coordinate.

A player has no instruction to follow an update rule. The optimization itself forces the middle reading. A single admissible crossing sequence is priced by a finite rational linear program as in [the convex gate model](convex_words.md#model-and-test).

## A planar machine with separated cases

Fix a deterministic universal Turing machine, with a two-sided tape, whose halting on finite inputs is undecidable. This uses the classical [universal simulation](https://www.cs.virginia.edu/~robins/Turing_Paper_1936.pdf#page=12) and the halting problem. Number the $N$ nonhalting states from zero, with zero the start. Use one stack for the symbols strictly left of the head, nearest first. Use a second stack for the head symbol and those to its right. An empty stack reads blank and has empty tail.

Give the $s$ tape symbols, including blank, digits $1,\ldots,s$ in base $b=2s+1$. Encode each finite stack as the base-$b$ fraction with its top digit first. Values lie in $[0,1/2]$. For digit $a$ the top lies in $[a/b,(a+1/2)/b]$. The empty case fits in $[0,1/(2b)]$. All these closed intervals are disjoint. Pushing $a$ applies $t\mapsto(a+t)/b$. Removing it applies $t\mapsto bt-a$. On the empty case use the constant zero for removal.

Write the two fractions as $l,v$ and the current state as $i$. Store $(u,v)=((i+l)/N,v)$. Each combination of state and top cases has its own disjoint closed rational rectangle. The next coordinates are affine on each case.

* On a right move, push the written symbol on the left stack and remove the current head from the right stack.
* On a left move, remove the left top. On the right tail push the written symbol, then the old left top, using blank if needed.
* On a stationary move, replace the right top. On halting send both coordinates to the designated point $(2,0)$.

All running codes have $u<1$. The initial code is $(0,v_0)$, with $v_0$ the finite input fraction. We only need correct updates until the first halt.

## Four positive channels

Use homogeneous coordinates $z=(u,v,w)$. At $w=1$ each rectangle $R$ has a nonnegative violation function $\rho_R$ equal to the maximum of zero and its four signed bound violations. Homogenize by multiplying every constant by $w$. Each $\rho_R$ is a maximum of five rational linear forms. Let $L_{Ri}$ be the homogenized affine updates in coordinates $i=1,2$.

Choose one rational $C>0$ so large that the two functions
$$
 F_i(z)=\min_R\{L_{Ri}(z)+C\rho_R(z)\},\qquad i=1,2,
$$
give the required update on each rectangle at $w=1$. In detail, take an upper bound on all absolute pairwise differences of the $L_{Ri}$ on the rectangles by testing corners. Divide by the least sup-norm distance between distinct rectangles, then add one. The intended term has zero penalty and every competing term has larger total. Put $F_3(z)=w$. All these functions commute with positive scaling.

The individual $F_i$ need not be concave. Add one shared function
$$
 B(z)=-C\sum_R \rho_R(z).
$$
Now $B$ and every $B+F_i$ are minima of finitely many rational linear forms. For example
$$
 B+F_i=\min_R\left(L_{Ri}-C\sum_{S\ne R}\rho_S\right),\qquad i=1,2 .
$$
Each negative maximum is a minimum, and sums of finite minima expand by independent choices. The expansion can be large. Its size is fixed once the machine is fixed.

Decode four nonnegative channels by $z=(x_1-x_0,x_2-x_0,x_3-x_0)$. Take rows $R_0=B$ and $R_i=B+F_i$ for $i=1,2,3$ after this substitution. At $(u,v,w)=(2,0,1)$ choose any linear form $b_*$ attaining the minimum in $B$. For the comparison design add the single extra form
$$
 b_*(z)+w-u
$$
to row zero. On every running code it exceeds $B$. At the halt code it is smaller by one. These statements scale with $w>0$.

All constituent forms in the four $x$ variables have coefficient sum zero because they use only differences. Add $K\sum_j x_j$ to every form with a common positive integer $K$ large enough to make all coefficients strictly positive. Let $D$ be the largest resulting coefficient, including the extra form. Use $q=1/(128D)$. Multiply every shifted form by $q$ and take the minimum in each row. Denote the two resulting maps by $G$ and $G'$.

Both maps preserve order, their Lipschitz constants in the sum norm are at most $4qD=1/32$, and $G'\le G$. Set
$$
 U_0=(1,1,1+v_0/2,3/2).
$$
The coordinates lie in $[1,2]$, and both maps take this point strictly below it. Positivity of the coefficients ensures the openings have interior.

Before the added form takes effect, the differences in each iterate are exactly
$$
 (U_{r,1}-U_{r,0},U_{r,2}-U_{r,0},U_{r,3}-U_{r,0})
       =\tfrac12q^r(u_r,v_r,1),
$$
by cancellation of the common shift and of $B$. If the machine first halts after $r$ steps, the two maps agree through $U_r$. In the next iterate the extra form lowers channel zero by $q^{r+1}/2$. Thus both routes with $2r+1$ visits have minimum bills **higher by exactly $q^{r+1}$** in the restricted design. All shorter minima agree. If the machine never halts, the two tables agree at every length. This proves the dimension bound.

## What survives a change of observation

**Only one restriction.** If only opening A is cut, every minimum lies between those for no cut and both cuts. In a nonhalting instance all minima therefore stay equal. After a halt choose the route with A at its middle. The required middle pair in every old optimum violates the new constraint. Compactness makes the new minimum strictly larger. This variant need not keep A and B congruent.

**Anonymous counts.** Each restricted word costs at least as much as before. At the first differing exact threshold at least one word is lost and no word is gained. Each affordable word contributes one contractible component by the [passage theorem](convex_words.md#reduction-to-the-convex-table). There are finitely many at a given budget. Hence equality of component counts at all rational budgets is also undecidable for either comparison.

**Integer budgets.** At $r=0$ the maps agree because the machine starts running. For $r\ge1$ the quantity subtracted from the common integer in the folded formula satisfies
$$
 0<2(|U_r|+|U_{r+1}|)\le 16(1+1/32)(1/32)^r<1.
$$
The same holds for the restricted orbit. Both minima round up to exactly the same integer. This applies to the one-cut variant by squeezing. Thus an integer budget cannot distinguish any of these pairs, even when the exact difference certifies halting. This conclusion concerns this construction. The [whole-number construction](two_integer.md) uses a different way to preserve an earlier loss of precision.

## Four states with one additional action

The same proof has a consequence for fully observed Markov decision processes. In each state, an action chooses a probability distribution on the four next states. There are no running costs. The terminal cost vector is evaluated at the final state. Minimize expected cost, allowing the action to depend on the observed state and remaining number of steps.

**Claim.** There are fixed finite lists of strictly positive rational transition rows on four states and one fixed extra action in state zero for which the following problem is undecidable. Given one rational entry of the terminal cost vector with all other entries fixed, does adding that action ever strictly lower the optimum from state zero at any finite horizon?

Every shifted linear form above has coefficient sum $4K$. Divide those coefficients by $4K$ to obtain the probability rows. Write $P$ for the componentwise minimum of these expectations, using the original actions, and $P'$ for the version with the extra action. The $r$-step optimum is $P^r c$ by conditioning on the first step. Since $G=4qK P$, positive homogeneity and preservation of constant shifts give
$$
 U_r=(4qK)^r\big(\mathbf1+P^r c\big), \qquad c=U_0-\mathbf1=(0,0,v_0/2,1/2).
$$
The same formula holds with primes. Consequently the new action first lowers the value from state zero at horizon $r+1$ if the machine first halts at step $r$. In a nonhalting computation it never helps. The transitions can be chosen arbitrarily close to uniform by increasing $K$ before fixing the process. All agents in this example observe the current state. No hidden stochastic state or infinite-horizon payoff is required.

## The leading coefficient still detects a halt

**Even equality of the two limiting optimal terminal costs is undecidable.** Each of the limits exists and can be computed to any prescribed positive accuracy. This concerns the limit of finite-horizon optima, with the controller informed of the horizon each time. It makes no assertion about a single stationary policy or average reward.

Let $\delta>0$ be the least transition probability in either list. Every action expectation at $v$ has the common term $\delta\sum_i v_i$ and a residual weighted sum of mass $1-4\delta$. Thus the range from the smallest to largest coordinate of $Pv$ is contained in the corresponding range for $v$ and has width at most $(1-4\delta)(\max v-\min v)$. The nested intervals for $P^n c$ shrink to one number $\ell_P(c)$. Likewise for $P'$. This positive-row case also follows by conjugacy from the upper-expectation convergence result of [de Cooman, Hermans and Quaeghebeur, Theorem 5.1](https://arxiv.org/pdf/0801.0980#page=12), applying their maxima to the negated terminal cost.

If the first strict improvement occurs at horizon $n$, write $d=P^n c-P'^n c\ge0$ with $d_0>0$. Every original action weights state zero by at least $\delta$, so
$$
 P^{n+1} c\ \ge\ P(P'^n c)+\delta d_0\mathbf1
             \ \ge\ P'^{n+1}c+\delta d_0\mathbf1.
$$
Monotonicity and preservation of additive constants maintain this gap at every later horizon. Hence the limits coincide exactly for the nonhalting inputs.

In the physical model let $I_X(r)=2r+3+2(24+Z_X(r))$ be the common integer part of the [folded expression](two_passages.md#an-orbit-realized-by-two-openings) before subtracting the mass correction. Set $\alpha=4qK<1$. Since $U_r/\alpha^r$ converges to $(1+\ell_P(c))\mathbf1$,
$$
 \lim_{r\to\infty}\frac{I_X(r)-T_X(r)}{\alpha^r}
       =8(1+\alpha)(1+\ell_P(c)).
$$
The formula with primes applies when both openings are cut. Thus the exact leading coefficients of the exponentially small corrections encode the same undecidable equality, even though the unscaled price gap always tends to zero.

For the [two discrepancy statistics](../travel/rate_machine.md#what-to-measure), this family has $R_\infty=0$ on every input, while $R_*=0$ exactly on nonhalting inputs. Adding a [third opening for reset](../travel/price_entropy.md) changes which long-run observations can reveal a halt. The [finite construction for two sliders](planar_passages.md) leaves open where the decision boundary lies between two and nine sliders.

## Reproducible small example

This example tests the common shift, the middle reading and the size of the price gap. It substitutes the simple update $(u,v,w)\mapsto(2v,\min(2v,w),w)$ for the universal machine. The running input has $v=2^{-n}$. The first time $u>w$ is step $n+1$. The exact price gap is then $q^{n+2}$. Run from the project root in Python with bytecode generation disabled using the [fold solver](../../lab/two_folds.py).

~~~python
from fractions import Fraction as Q
from math import ceil
from lab.two_folds import Folds

q = Q(1, 640)
def build(n, cut):
    b, a, c, t = [(q*x, q*y, q*z, q*h) for x, y, z, h in
                  [(3,3,3,3), (1,3,5,3), (2,3,3,4), (3,2,3,4)]]
    return Folds([1, 1, 1+Q(1, 2**(n+1)), Q(3, 2)],
                 [[b,t] if cut else [b], [a], [a,c], [c]])

for n in range(12):
    base, extra = build(n, False), build(n, True)
    alpha = 12*q
    delta = min(y/alpha for row in extra.rows for a in row for y in a)
    old, new = (g.orbit(n+12) for g in (base, extra))
    for k, (x, y) in enumerate(zip(old, new)):
        gap = min(u-v for u, v in zip(x, y))/alpha**k
        if k >= n+3:
            assert gap >= delta*Q(1, 2*12**(n+2))
        for vec in (x, y):
            assert (max(vec)-min(vec))/alpha**k <= Q(1, 2)*(1-4*delta)**k
    for start in "AB":
        for r in range(n+3):
            x, y = (g.price(r, start) for g in (base, extra))
            assert ceil(x) == ceil(y)
            if r <= n:
                assert y == x
            if r == n+1:
                assert y-x == q**(n+2)
            if n == 0 and r == 1:
                for g in (base, extra):
                    assert g.solve_full(r, start)[0] == g.price(r, start)
~~~

This checks twelve delays, both starts, integer thresholds and the predicted first gap. It also tests the contraction of the normalized range and the persistent lower bound on the normalized cost gap through step $n+12$. The shortest case compares all four bills at the distinguishing length to direct linear optimization over the entire trajectory. It does not numerically simulate a universal machine.

## Relation to earlier work

* [Koiran, Cosnard and Garzon](https://doi.org/10.1016/0304-3975(94)90229-1) showed universal computation with low-dimensional piecewise-linear dynamics. The two-stack description above makes the separated branches and the location of the input explicit. [Dudenhefner, Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf) supplies the two-counter source used in the companion proof.
* [Balaji et al., Theorems 1 and 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol132-icalp2019/LIPIcs.ICALP.2019.102/LIPIcs.ICALP.2019.102.pdf#page=9) relate powering monotone straight-line programs to finite-horizon decision processes. In their action question the horizon is specified in binary. Here one asks about **some** horizon, with a fixed set of actions.
* [Varonka and Watanabe](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2025.92) give decidability results for reaching an exact target vector with a Bellman operator. The event here is a strict comparison with an extra linear form. In the slider version both vectors converge to zero regardless of whether they ever separate.
* A single alternating length parameter does not turn this into powers of a single stochastic matrix. The active linear forms can change at each step. [Bell and Semukhin, Theorems 3.1 and 3.2](https://lmcs.episciences.org/12731/pdf#page=5) establish Skolem hardness for unary exponentially ambiguous probabilistic automata and decidability under polynomial ambiguity. Neither statement alone gives this reduction.

The fixed-dimension and four-state arguments are mathematical proofs with a small exact example. There is no claim of minimal dimension, historical priority, Lean verification of these reductions or physical measurement at arbitrary precision.
