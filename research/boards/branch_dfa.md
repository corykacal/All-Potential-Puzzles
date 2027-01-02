# How many observable states force an extra branch?

Suppose a puzzle reports just win or lose after every command word. All $k\ge1$ commands are available, there is one start, and the horizon is unlimited. A physical slot has exactly one enabled forward branch of each command. Each branch is a partial injection, so it can be retraced when its identity is known. We count branches per command, with no bound on hidden slots. The referee observes only the final bit. The model makes no claim about the cost of remembering a return route or fabricating the mechanism.

Let $n$ count the states of the **minimal complete DFA** for the winning words. These are the distinguishable remaining rules, after discarding unreachable states. The [named-state problem](branch_slots.md) keeps every prescribed state distinct even if it cannot affect a future win. That difference changes the exact bound.

## Sharp bound

Put

$$
s(k)=\min\{s\in\mathbb Z_{\ge0}: k+s\le 2^{s+1}\},\qquad N(k)=k+s(k)+1.
$$

Among all such rules with exactly $n$ states, the largest possible minimum branch count is

$$
B(n,k)=
\begin{cases}
\min(n,k)&n<N(k),\\
k+1&n\ge N(k).
\end{cases}
$$

| Commands $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| First size forcing $k+1$ | 2 | 3 | 5 | 7 | 8 | 9 | 11 | 12 |

**Prior result.** Fırat Kıyak and A. C. Cem Say, [Energy complexity of regular languages](https://doi.org/10.1016/j.tcs.2023.114291), TCS 982 (2024), already proved the absolute $k+1$ bound and sharpness. Their [preprint, equation (3) and Theorems 4–5](https://arxiv.org/pdf/2204.06025#page=11) uses state copies and a $2k+1$-class witness for $k>1$. A per-letter bound on incoming edges is equivalent to a bound on branches, by assigning distinct branch numbers at each destination. Here we derive a graph test for attaining the bound and the exact minimum witness size. We count the number of alternatives before rounding to whole bits.

## A test using closed components

Write $\delta(x,a)$ for the transition on letter $a$. A branch budget $b$ works exactly when there are positive integers $\mu_x$ satisfying

$$
\sum_{x:\delta(x,a)=y}\mu_x\le b\mu_y \qquad\text{for every }y,a.
$$

Every reachable slot has a well-defined remaining language, hence maps to one minimal state. Counting these slots gives the inequalities. Conversely, for each $y,a$ inject the incoming copies into pairs of a destination copy and a branch number. Start in any copy of the initial state. Rational feasibility with $\mu_x\ge1$ suffices by scaling, and real feasibility is equivalent since all data are rational.

**Criterion.** A rule needs $k+1$ branches exactly when some sink strongly connected component $D$ has both properties below.

1. For each $y\in D$, all edges from $D$ to $y$ have the same letter $a_y$.
2. Some edge from outside $D$ enters a state $y\in D$ on its own letter $a_y$.

Every state of such a component has an internal predecessor, including in the singleton case. Sum the inequalities for $(y,a_y)$ over $D$. All $k$ outgoing edges per internal copy count, and at least one external copy contributes too. Thus $b=k$ fails. The prior upper bound then gives equality.

For necessity, suppose $b=k$ fails. Apply Farkas' lemma to the displayed inequalities and $-\mu_x\le-1$. There are multipliers $z_{y,a}\ge0$ such that, writing $w_y=\sum_a z_{y,a}$,

$$
k w_x\le \sum_a z_{\delta(x,a),a}
$$

with strict inequality at some $x_0$. Indeed the differences on the right are exactly the nonnegative multipliers of the lower bounds, with positive total.

From $x_0$ follow only edges with positive destination multiplier for their letter. Let $W$ be the largest reachable $w$. It is positive, and $w_{x_0}<W$ because each summand is at most $W$. At a reachable state of weight $W$, every summand must equal $W$. Thus every outgoing edge is allowed, stays at weight $W$, and consumes the destination's entire weight on its letter. Choose a sink component in this closed maximum set. It is a sink of the original graph. All internal edges into each destination use its unique positive letter. A path from $x_0$ supplies the required external entry. This proves the criterion, which can be checked in linear time in the transition table after minimization.

**Unequal widths.** The same test decides failure for *every* vector of positive integer widths with $\sum_a 1/b_a=1$. Divide each matched incoming inequality by $b_{a_y}$ before summing. Each internal copy contributes exactly one, so a matched entry again forces failure. In the [weighted dual](branch_slots.md#exact-test-for-one-system) set $w_y=\sum_a b_a z_{y,a}$. Now $w_x\le\sum_a z_{\delta(x,a),a}$ with strict inequality somewhere. At a reachable maximum the summands are bounded by $W/b_a$, whose sum is $W$. Equality again forces all outgoing edges to stay at the maximum and all destination weights to concentrate on the incoming letter. In particular the threshold $N(k)$ below applies unchanged to this whole boundary, including $(2,3,6)$ for three letters.

## Why the extra states are necessary

Let $m=|D|$. The images $\delta(D,a)$ partition $D$ by the first property. Write $r_a$ for their sizes. Thus $m\ge k$ and the number of distinct transition rows in $D$ is at most

$$
\prod_a r_a\le \prod_a 2^{r_a-1}=2^{m-k}.
$$

Two identical rows with the same win bit are indistinguishable. Minimality therefore requires $m\le2^{m-k+1}$. The external entry needs one more state, so $n\ge N(k)$.

## Witnesses

For $k=1$ a rejecting start leading to an accepting sink suffices. For $k\ge2$ take $s=s(k)$ and a closed set of $k+s$ states. Use $k-s$ letters constant within the set, each with its own destination $y_i$. There are at least two since $2k-2\le2^{k-1}$ gives $s\le k-2$. Each of the other $s$ letters has its own pair of destinations, one rejecting and one accepting.

Assign each state a distinct code consisting of its win bit and $s$ response bits. A response bit sends that letter to the member of its pair having that win bit. Give $y_1$ the accepting code with all responses zero, and $y_2$ the rejecting code with all responses one. Assign the pairs next, using $s$ more codes of each win bit, possible since $2^s-1\ge s$. Finish the remaining constants with unused codes, possible by the definition of $s$. The empty word and individual letters now distinguish all states in the set.

Add a rejecting start sending every letter to $y_1$. The second constant distinguishes it from every internal state. All constants are reachable from inside, and $y_1,y_2$ together reach both members of each pair, so the closed set is strongly connected. The first constant supplies the matching entry. This attains $N(k)$.

For sizes below the threshold the upper bound is $\min(n,k)$ by the criterion and the trivial one-copy bound $n$. One state needs one branch. Otherwise put $d=\min(n,k)-1\ge1$. Use $d$ states with $d$ constant letters as above, and one spare letter cycling the states. Only $y_1$ accepts, so the cycle distinguishes all internal states. Duplicate the first constant for any remaining letters. Add the same rejecting start. Summing the $d$ constant inequalities forces more than $d$ branches because the start enters on the first constant.

Both constructions admit any number of extra states. Prepend a chain of rejecting states, each sending every letter to the next state toward the old start. When there are two constants, the first distinguishes each added state from the closed set, and the second still distinguishes the old start. Two states at different distances from the old start are distinguished by reading the first constant one more time than the shorter distance. For a singleton accepting sink the same distance test works, and the sink is already distinguished by its bit. All states remain reachable and the original obstruction survives.

## Independent checks

Run `python -B -m unittest lab.test_branch_dfa`. The [tests](../../lab/test_branch_dfa.py) enumerate all 5,832 labelled three-state two-letter machines with fixed start, including all choices of winning states. Exactly 2,056 are reachable and minimal. Of these, 24 require three branches. The obstruction and the [capacity compiler](../../lab/branch_slots.py) agree in every case, with a feasible kit of at most 40 seats whenever the obstruction is absent. The tests also verify reachability, minimality, failure at $k$ and successful compilation at $k+1$ for the threshold examples from one to 64 commands.

This is a mathematical derivation. No Lean verification or physical trial is claimed.
