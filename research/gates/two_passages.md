# Two passages suffice for undecidable exact comparison

With two openings the player has essentially one choice of route length. After picking the first opening, every subsequent crossing in the reduced word has to use the other one. Can we check two designs against each other for all lengths?

**Theorem.** No algorithm decides whether two explicit devices of the following class have identical first affordable budgets for all named reduced routes.

* There are two disjoint full-dimensional rational polytopes of slider positions. Within each device they are congruent by swapping two coordinate blocks and translating a final coordinate.
* The rail and every slider have price one. The slider box is nonnegative. Dimension is part of the input.
* In the comparison each opening of the second device is obtained from the corresponding opening of the first by imposing **one more linear inequality**.

The conclusion holds even for routes starting in one specified opening. It also holds for equality of the counts of solution components at all rational budgets, ignoring route names. One opening allows just one reduced route, so two is the sharp minimum number for this problem on rational polytopes.

The construction simulates a deterministic two-counter machine. Each step of the machine changes the optimal setting on the way to the middle of a route. The size of that change shrinks exponentially. Exact rational comparison sees a halt however late it comes.

This is a proposed mathematical reduction. It does not assert integer-budget hardness for these two openings or a physical device capable of measuring unbounded precision. The [five-opening result](orbit_gate.md) uses a different observation and different geometry.

## Motion, price and folding

Use the [continuous crossing model](convex_words.md#model-and-test). Start at rail position zero with all sliders zero and finish at rail position three, again with all sliders zero. While the rail lies strictly between one and two the sliders must belong to one of the closed openings. At both boundaries and outside the strip they move freely within the box. Pauses, turns and simultaneous movements are allowed. Charge the total variation of each coordinate. Cancel adjacent equal letters in pairs in the list of complete strip traversals.

For an odd reduced word of length $n$, take one position in its indicated opening at each visit. The first affordable budget is $n+2$ plus the minimum sum of Manhattan distances along this list including travel from and back to zero. Sampling surviving visits bounds every play below by this formula. Holding positions through crossings and adjusting on the boundary realizes the bound. The continuous theorem identifies one contractible component per affordable word, including at its exact threshold.

Write $X$ for the first opening, $Y$ for the other. For $X(YX)^r$, minimize just the travel from zero through the first $r+1$ visits, stopping at the middle visit **without resetting**. Call this minimum $h_X(r)$. Both halves of a complete list, the second read backwards, cost at least $h_X(r)$. Reflecting a minimizing half about its final visit attains twice that cost. Thus

$$
T_X(r)=2r+3+2h_X(r).
$$

## An orbit realized by two openings

Use the notation $|x|=\sum_i x_i$ for nonnegative vectors, $v_+$ for coordinatewise positive part, and inequalities between vectors coordinatewise. Choose $m\ge1$, a rational vector $U_0\in[1,2]^m$ and a map $G$ on the nonnegative orthant. Each row of $G$ is the minimum of a nonempty finite list of nonnegative rational linear forms. Assume

$$
G(U_0)\le U_0,\qquad
\|G(x)-G(y)\|_1\le L\|x-y\|_1,\qquad 0\le L<1.
$$

Write $U_{j+1}=G(U_j)$. The map is order preserving, so $U_{j+1}\le U_j$ for all $j$. Set

$$
P=\{(x,p):0\le x\le U_0,\quad 0\le p\le G(x)\}.
$$

Each upper bound on $p_i$ is simply the list of linear inequalities for the forms in row $i$. The two openings in $[0,4]^{2m+1}$ are

| Opening | First $m$ sliders | Next $m$ sliders | Last slider $z$ |
| --- | --- | --- | --- |
| A | $3\mathbf1-x$ | $3\mathbf1-p$ | $[1,2]$ |
| B | $3\mathbf1-p$ | $3\mathbf1-x$ | $[3,4]$ |

At each visit $(x,p)$ can be any point of $P$. In the reduction below all coefficients in all forms are strictly positive. Choosing $x$ strictly between its bounds and $p$ strictly between zero and $G(x)$ then witnesses full dimension. The last slider separates the openings. They are disjoint from reset.

**Orbit formula.** For either start,

$$
h_X(r)=6m-|U_r|-|U_{r+1}|+Z_X(r),
$$

where $Z_A(0)=1$, $Z_A(r)=r+2$ for $r\ge1$, and $Z_B(r)=r+3$ for $r\ge0$. A minimizing half uses $(x_i,p_i)=(U_i,U_{i+1})$ at visits $i=0,\ldots,r$.

**Proof.** The last slider is independent. Its switches cost at least one each. A B start costs at least three before switching. For an A start with a switch, reaching the first B costs at least three. The nearest endpoints two and three attain these bounds. A solitary A can use one.

Let $D(x,p)=|x|+|p|$. The first two blocks cost $6m-D(x_0,p_0)$ to set. Between either pair of successive visits they cost exactly

$$
\begin{aligned}
\|x_i-p_{i+1}\|_1+\|p_i-x_{i+1}\|_1
&=D(x_i,p_i)-D(x_{i+1},p_{i+1})\\
&\quad+2|(p_{i+1}-x_i)_+|+2e_i,\\
e_i&=|(x_{i+1}-p_i)_+|.
\end{aligned}
$$

Summing, the blocks cost at least $6m-D(x_r,p_r)+2\sum_{i<r}e_i$. To control the final discount set $\delta_i=|(x_i-U_i)_+|$. The initial box gives $\delta_0=0$. Order preservation and the Lipschitz bound give

$$
|(p_i-U_{i+1})_+|
\le |G(\max(x_i,U_i))-G(U_i)|
\le L\delta_i,
\qquad
\delta_{i+1}\le e_i+L\delta_i.
$$

Thus $D(x_r,p_r)\le |U_r|+|U_{r+1}|+(1+L)\sum_{i<r} e_i$. Since $1+L<2$, no excess improves the bound. The prescribed orbit has $x_{i+1}=p_i$ and $p_{i+1}=U_{i+2}\le x_i$. Both excesses vanish and the terminal discount attains the bound. This proves the formula without requiring that every optimum be unique.

### Even blocks between two resets

For an alternating block of $2r+2$ visits priced from and back to zero, the **slider** bill, excluding rail, is

$$
2(6m-2|U_{r+1}|)+2r+6.
$$

This is a building block for a longer route. An even word by itself cannot traverse the wall from the prescribed start to finish.

For the first two blocks, reverse the list of local pairs $(x_i,p_i)$. This preserves the constraints and cost by the symmetry of the switch expression and the identical reset costs. Averaging with the reverse gives a symmetric minimizing list by convexity. Its two central pairs coincide and their intervening switch costs $2\|x_r-p_r\|_1$. Adding this to twice the preceding half estimate replaces the terminal discount $2D(x_r,p_r)$ by

$$
2D(x_r,p_r)-2\|x_r-p_r\|_1
=4|\min(x_r,p_r)|\le4|U_{r+1}|+4L\sum_{i<r}e_i.
$$

The half estimates charge $4\sum e_i$ in total. Reflection with the last pair repeated attains equality for the orbit. For the independent last slider the endpoints have opposite labels. With A first it costs at least three to reach the first B, at least one on each remaining switch, and at least three to reset at the final B. The reverse order has the same price. This gives $2r+6$.

## A counter machine as minima of linear forms

Use the undecidability of two-counter machine halting in [Dudenhefner, FSCD 2022, Definition 2 and Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf#page=4). An instance specifies a finite program, a starting instruction and two nonnegative integer counters. An increment advances to the next instruction. A conditional decrement advances when the counter is zero, otherwise subtracts one and jumps to its designated instruction. Collect all out-of-program destinations into a single absorbing halt state $H$.

Let $v$ consist of the counters $a,b$ and an indicator $s_j$ for each program position including $H$. Exactly one indicator is one. All others are zero. The following expressions update the configuration in one step.

* At an increment of $c$ at position $j$, send $s_j$ to the next position and add $s_j$ to counter $c$.
* At a conditional decrement of $c$ at $j$, set $t_j=\min(s_j,c)$. Send $t_j$ to the jump destination and $s_j-t_j$ to the next position. Subtract $t_j$ from $c$.
* Retain $s_H$ at $H$. Each new indicator sums the amounts sent to it. Counter changes add to the old counters. Use the old configuration throughout.

An inactive instruction sends and changes zero. An active conditional decrement has $t_j=1$ precisely for a positive integer counter. Thus these expressions give the exact successor $F(v)$. They use only addition, subtraction and minimum, and obey $F(cv)=cF(v)$ for $c\ge0$.

### Encoding without negative coefficients

Represent every input register by $x_j^+-x_j^-$ with nonnegative entries. Write each intermediate expression $a=A^+-A^-$, where both $A^\pm$ are minima of finite lists of linear forms with nonnegative integer coefficients. Input registers already have this form. Negation interchanges the lists. Add two minima by listing all pairwise sums of their forms. For a minimum use

$$
\min(a,b)=\min(A^++B^-,B^++A^-)-(A^-+B^-).
$$

The outer minimum on the right concatenates two lists. This constructs, by finite operations, a pair of rows for each output of $F$. The lists may be large. The conclusion only needs effective construction.

If $v$ has $d$ entries, take $m=2d+1$ coordinates for $x$. The last coordinate has no signed partner. Put $h^\pm=x_H^\pm$, the two inputs for the halt indicator. Give the last output the row $h^+$ in device 0 and $\min(h^+,h^-)$ in device 1. All paired rows are identical across the devices.

Now add $\sum_{i=1}^m x_i$ to **every** form in both devices. Let $C$ be the largest resulting coefficient across both lists of rows. Multiply all forms in both devices by the same number

$$
q=\frac{1}{8mC}.
$$

Denote the resulting maps by $G_0,G_1$. Every coefficient is positive and at most $qC$. The absolute change of a minimum is at most the largest absolute change of any of its forms. Thus each map has $\ell^1$ Lipschitz constant at most $mqC=1/8$. For $0\le x\le2\mathbf1$, every output is at most $2mqC=1/4$. The extra row choice in device 1 requires exactly one new inequality on $p_m$ in each opening, so the new openings are subsets of the old ones.

### Reading the halt

Let $v_0$ be the initial configuration and $M=\max(1,a_0,b_0)$. Use the same initial upper bound $U_0$ in both devices. For each register take

$$
U_{0,j}^-=1,\qquad U_{0,j}^+=1+v_{0,j}/M.
$$

Set the unpaired coordinate to one. This places $U_0$ in $[1,2]^m$ and $G_i(U_0)\le U_0$. At iteration $t$ in either device we have exactly

$$
U_{t,j}^+-U_{t,j}^-=\frac{q^t}{M}(v_t)_j,\qquad v_{t+1}=F(v_t).
$$

Indeed the common added linear term cancels in the signed differences, the paired rows compute $F$, and homogeneity gives the induction step. The extra coordinate participates only in the common term.

If the machine never halts, $h^+=h^-$ on the orbit at every step. Both maps therefore produce exactly the same vectors from $U_0$. All prices agree by the orbit formula.

If the first halt occurs at time $t$, both orbits still agree through $U_t$. At $U_{t+1}$ the only difference is that the unpaired coordinate in device 1 falls below that in device 0 by $q^{t+1}/M$. Hence both starts first differ at length $2t+1$, and the increase in the price of each is exactly

$$
\frac{2q^{t+1}}{M}.
$$

Thus deciding equality of all named prices would decide halting. The same reduction works without names. At the lower of the two prices for the same route, that route is lost in device 1 and no route can be gained by restricting the openings. Only finitely many routes fit each finite budget by the rail bound. The number of components therefore drops strictly at this rational budget. This proves the theorem.

## Lean coverage of the folding argument

[FoldBound](../../proofs/FoldBound.lean) checks the Manhattan switch identity, telescoping sums, propagation of errors, both tag intervals and attainment of the odd and even prices in scaled integer coordinates. The even bound works directly on two potentially different middle visits. It needs no averaging step. For the value formulas the proof allows nonexpansion with constant **one**, and checks it only against the reference orbit in the indicated box. Strict inequality is useful for forcing a unique middle setting. The [five-slider tests](fold_test.md#how-sharp-is-the-contraction-condition) show that increasing the constant even slightly can break the value formula.

For one rational comparison one may clear the denominators of the reference orbit and competing poses together, rounding the map down away from the exact orbit in the resulting units. Monotonicity survives and the charge for positive deviations from integer reference outputs cannot increase. Applying this to a rational LP optimum suffices for the real minimum. This scaling argument, existence of a rational optimum, translation from continuous trajectories, counter program and undecidability reduction remain outside the Lean file.

## Precision and scope

Every fixed route still has a rational linear program. Enumerating the routes and solving both programs will eventually find any difference. The reduction rules out a computable bound from the input on how far that search must go to certify equality. Even the common limiting slope and intercept are easy here. Both devices have $|U_r|\le2m/8^r$.

All inequalities can be written with integer coefficients by clearing denominators. If integer vertices are desired, enumerate the vertices and scale **all sliders** in both devices by a common multiple of their denominators, scaling the slider box as well. The rail stays unchanged. All slider bills scale together, preserving equality and strict differences on each word. The anonymous argument still applies by nesting. This rescaling need not place all prices on an integer grid.

In the unscaled construction, the first threshold for each route is an integer minus $2(|U_r|+|U_{r+1}|)$. Once $4m(1+1/8)8^{-r}<1$ this positive correction is below one. Integer-only trials then round both devices to the same integer. A single conditional decrement looping back on success, starting with a sufficiently large counter, halts later than this cutoff while keeping $m$ fixed. The two designs then agree at **all** integer budgets despite having different rational thresholds.

The simulated program is a mathematical description of optimum travel. Nothing here requires a player to execute the program, or claims a physical prototype with noise-free costs. The construction allows arbitrary rational polytope facets. The restrictions behind [signed constraints](../travel/signed_gates.md) and [finite sample pricing](../travel/signed_prior.md#why-three-openings-are-necessary) are essential.
