# A single control and an undecidable boundary

**Claim.** One fixed, controllable linear system in seventeen dimensions with one scalar input has a maximal controlled invariant set $K$ for which membership of rational states is complete for complements of recursively enumerable sets. The system matrix is nilpotent. The state constraint $X$ is one centrally symmetric rational polytope and the input interval is independent of the state. The origin is a strictly interior equilibrium. All queried states are strictly inside $X$.

Here $K$ consists of starts admitting some infinite sequence of real controls keeping every state in $X$. It is the unit ball of a norm that can be approximated to $m$ bits in polynomial time. On our rational inputs it is undecidable whether that norm is **exactly one**. Some viable rational states have no semialgebraic controlled invariant certificate, even allowing real coefficients.

## Where prior results apply

* [Collins, Theorem 5.22](https://doi.org/10.1017/S096012952000002X) computes a viability kernel in a compact-set representation by nested finite tests. Exact membership at a boundary point needs a separate argument.
* [Rungger and Tabuada](https://arxiv.org/pdf/1601.00416#page=1) study inner and outer approximations for controllable discrete systems. [Anevlavis, Liu, Ozay and Tabuada, Corollary 6.7](https://arxiv.org/pdf/2107.08566#page=16) give exponential convergence in Hausdorff distance without disturbances under an interior equilibrium assumption. [Liu and Ozay, Theorem 3](https://arxiv.org/pdf/2207.04726#page=4) identify the closure of a backward reachable union with the maximal set under their hypotheses. The construction below supplies its own explicit approximation bound alongside the exact obstruction.
* The [linear constraint loop result of Karimov, Ouaknine and Worrell](https://arxiv.org/pdf/2612.11770#page=1) quantifies over all initial states. Here survival from some state is immediate because zero can stay fixed. The specified rational point carries the input.

## Encoding a trajectory in a scalar sequence

Use the [fixed eight-coordinate relation](../gates/fixed_guard.md), written $R=\{(a,b):D(a,b)\le c\}$ with its unit cube bounds included. The reduction needs **one** fixed set of matrix coefficients. In the [five-coordinate proof](five_survival.md#a-projected-distribution-inequality) the missing probability enters only through the one-step scalar $d$. In the [one-sided product test](../gates/fixed_guard.md#one-sided-test) the critical check at the input index forces $a_{\rm guess}\le T\theta'_2$ even if later transitions mix. This is the correct direction because the guessed product enters the launch values with a positive sign. The equality witness survives every check. Both features matter for taking $R$ to be a single fixed polytope.

A state is a window $z=(z_0,\ldots,z_{16})$. Drop its first entry and append a freely chosen control in $[-2,2]$. The matrix has seventeenth power zero. The last seventeen controls determine the entire state, so the unconstrained pair is controllable.

Require $z\in[-2,2]^{17}$ and
$$
 |z_0|\le1,\qquad |z_9-4z_0|\le3,\qquad
 |z_{11}-4(z_0+z_1)|\le5.
$$
With $a=4(z_0,\ldots,z_7)$ and $b=4(z_9,\ldots,z_{16})$, impose both signs of
$$
 D(\sigma a,\sigma b)\le c+L(1-\sigma z_8)\mathbf1,\qquad \sigma\in\{1,-1\}.
$$
Choose rational $L$ greater than twice the largest absolute row residual on the outer box. This defines $X$. Negation exchanges the last two tests. The cube of radius $1/4$ about zero is inside $X$, since both tests are slack when $|z_8|\le1/4$.

Given the prescribed point $y_0$ of $R$, start the scalar sequence with
$$
 (0,0,0,0,0,0,3/4,3/4,0,\ y_0/4).
$$
The last entry here denotes eight consecutive numbers. Direct substitution gives strict inequalities at the initial window.

Use $z_i$ now for the entire scalar sequence. Infinite safety implies $|z_i|\le1$ at every index. The third absolute-value constraint at window six forces $z_{17}\ge1$. Thus $z_{17}=1$. The second constraint then forces a one every nine places forever. At each such center, the positive-sign test requires its preceding and following eight entries, multiplied by four, to form a pair in $R$. Consecutive tests share a block, so an infinite safe sequence gives a genuine trajectory from $y_0$.

Conversely append $1,y_1/4,1,y_2/4,\ldots$ for any infinite trajectory. Every center except the designated ones has magnitude at most $1/4$, since the first center is index eight. The second absolute-value constraint holds because ones repeat at distance nine and any other current entry is between zero and $3/4$. Consecutive entries sum to at most $5/4$ except at indices six and seven. At that pair the third constraint is tight because $z_{17}=1$. This proves the converse. Finite failure is enumerable by compactness and rational linear programming.

## An explicit exponential bound

Write $O_N$ for the states surviving $N$ steps and $I_N$ for those reaching zero safely in $N$ steps. Take $N=17j$ and $q=8/9$. Then
$$
 (1-q^j)O_N\subseteq I_N\subseteq K\subseteq O_N.
$$
Indeed, take a finite witness through window $N$ and multiply scalar sample $i$ by $1-\lambda_i$, where
$$
 \lambda_i=q^{\max(0,j-\lfloor i/17\rfloor)}.
$$
In any one window the weights $\lambda_i$ lie between their minimum $\lambda$ and $9\lambda/8$. Relative to scaling that whole window by $1-\lambda$, each entry changes by at most $\lambda/4$. The new window is therefore a convex combination of the old one and a point of the radius-$1/4$ cube. All controls stay in range. The first window scales by $1-q^j$ and the last is zero.

The kernel $K$ is compact, convex and centrally symmetric, and contains the radius-$1/4$ cube by appending zeros. For the corresponding norms,
$$
 0\le \|v\|_K-\|v\|_{O_N}\le4q^j\|v\|_\infty.
$$
Compute $\|v\|_{O_N}$ by minimizing the nonnegative common dilation of all state and input bounds with initial window $v$. This is a rational LP of size linear in $j$ for the fixed system. The bound and [polynomial-time linear programming](https://www.stat.uchicago.edu/~lekheng/courses/302/classics/karmarkar.pdf#page=1) give additive error $2^{-m}$ in time polynomial in $m$ and the rational input length. Yet every point of $K$ satisfies $z_6+z_7\le3/2$ by the constraint at window six. Every queried point attains this supporting value. Its norm equals one precisely on viable inputs.

## Limits of finite certificates

A certificate here would be a semialgebraic set $S\subseteq X$ containing the prescribed point, with **some** admissible successor in $S$ from every point of $S$. This differs from requiring closure under both specified matrices as in [Fijalkow et al., Theorem 1](https://elefauch.github.io/papers_pdf/monniaux_jour.pdf#page=2). Enumerate finite polynomial formula templates. Real quantifier elimination decides whether some real coefficients make each template such a certificate. If all viable rational queries had certificates, dovetailing this search with finite failure tests would decide membership. Thus some viable queries have none. They cannot have an eventually periodic safe control sequence either, since a shift driven by such a sequence visits only finitely many states.

## Finite check

Run `python -B lab/test_viability.py --full` for the [six exact LPs](../../lab/test_viability.py) and the finite weight checks. The default run uses the shortest pair of horizons.

As a small substitution, take $R$ on the eight-dimensional unit cube with just $b_1=2a_1$ in addition to the box constraints, numbering these eight entries from one. Use $L=64$ and $y_0=(2^{-n},0,\ldots,0)$. Form one LP over the $N$ appended scalars with the displayed constraints at each window through $N$. Shift each free scalar up by two for the [nonnegative exact solver](../../lab/convex_words.py) and use zero objective. For $n=0,1,2$, all six checks matched the prediction. The last feasible horizons were 8, 17 and 26, followed by failure at 9, 18 and 27. These checks examine alignment and the first blocked transition. The universal construction and approximation argument are mathematical, with no claim of historical priority, complete Lean coverage or physical trials.
