# Soundings | When linear prices hide a playable route

**Question.** If every weighted shortest-path calculation agrees for two puzzle models, can we substitute one for the other when the player has two resource limits?

**Answer.** A five-position span already breaks this inference. Its full version can finish with costs $(7,7)$, while its sparse version cannot. Every nonnegative linear price gives the same optimal value. Adding one unit to both allowances still fails to cover the missing route. Adding two units to either one suffices for every budget. Joining two such stages in series makes the two models exactly equivalent for all total budgets.

The standalone [Budgets.lean](../../proofs/Budgets.lean) checks the general family, including the amount of slack needed in each coordinate. The result concerns feasible resource pairs. Physical construction, observations, strategies, the number of routes and partial progress require additional evidence.

## What a cost comparison preserves

A profile P is a predicate on pairs of nonnegative integers. A pair belongs to P if some completed legal route incurs exactly those costs. Smaller costs are better. A budget $(a,b)$ succeeds when some $(x,y)$ in P satisfies $x\le a$ and $y\le b$.

For any two profiles P and Q, the following are equivalent.

1. P and Q agree on every pair of upper budgets.
2. Every available pair of either profile can be matched or improved in **both** coordinates by a pair of the other.
3. For every coordinatewise nondecreasing integer cost $u(x,y)\ge0$ and every integer cap $c\ge0$, the two profiles agree on whether a route exists with $u(x,y)\le c$.

To see why, test each pair as a budget to obtain mutual coverage. Then a no-more-expensive pair preserves every monotone threshold test. For the converse, one nonlinear price per budget is enough. Charge

$$
u_{a,b}(x,y)=
\begin{cases}
x & y\le b,\\
x+a+1 & y>b .
\end{cases}
$$

The cost is at most a exactly when both budgets hold. This finite surcharge needs no maximum route length. The formulation uses actual witnesses throughout and works even for empty or infinite profiles. The declarations are `budget_criterion`, `exact_surcharge` and `utility_criterion` in the Budgets namespace.

For a discovery engine this provides a test for a proposed simplification. Ask it to reproduce the budget at each feasible pair of the other system. A single failed transfer supplies a separating mission. On finite inputs it suffices to test nondominated pairs because every dominated pair has a no-more-expensive predecessor on the finite frontier.

## Soundings stage rules

Fix positive integers N, k and d. There are k independent stages in series. A stage chooses an integer i from 0 through N. The sparse version permits only $0,1,N-1,N$. The full version permits every index. A choice absent from the sparse version is called a hidden choice.

The two resource costs of a stage are $1+2i$ and $1+2(N-i)$, plus a surcharge of $2d$ on the **second** resource for a hidden choice. With T the sum of the indices and b the number of hidden choices, the total pair is

$$
X=k+2T,\qquad Y=k+2(kN-T+db).
$$

The formal model builds the possible $(k,T,b)$ inductively by adding one valid choice at a time. A sparse series is precisely a history with no hidden choice. The programmed cost formula uses natural subtraction. The proven bound $b\le T\le kN$ ensures that $kN-T$ never truncates below zero.

### Why a weighted solver never chooses a hidden route

Every hidden route has a strictly greater total $X+Y$ than either all-endpoint route. Its first cost is strictly greater than the all-zero route's first cost. Its second cost is strictly greater than the all-N route's second cost.

If $p\ge q\ge0$, write the price $pX+qY=(p-q)X+q(X+Y)$. At least one coefficient is positive for any nonzero price. The all-zero route therefore beats every hidden route. When $q>p$, exchanging the coordinates gives the all-N route. All optimal index sequences use only sparse choices at every nonzero nonnegative price. With both weights zero every route ties, so only the optimal values agree.

Lean proves the strict comparison and equality of all linear threshold answers for natural weights. Clearing denominators handles rational weights. The displayed argument works over real nonnegative weights as a separate mathematical observation.

## Exact law for two independent slack allowances

Let A and B be nonnegative integers. Say that sparse **covers full with allowances** $(A,B)$ when every budget successful in full also succeeds in sparse after adding A to its first allowance and B to its second. These extra allowances are granted once for the entire series.

**Theorem.** Sparse covers full with allowances $(A,B)$ exactly when

$$
\boxed{N\le k+d+2+\lfloor A/2\rfloor+\lfloor B/2\rfloor .}
$$

The formal result is `Budgets.Soundings.tolerance`. It applies to all positive N, k and d, including small N where the sparse choices already exhaust the available indices.

### Why the allowances suffice

Every sparse sum is

$$
U=j(N-1)+a,\qquad 0\le j,a\le k.
$$

Indeed, each sparse choice can be obtained by independently adding either zero or $N-1$, and then either zero or one. The two tallies j and a are independent even when both additions occur at the same stage. The resulting intervals have integer endpoints and leave at most $\max(0,N-2-k)$ missing integers between adjacent intervals.

Set $p=\lfloor A/2\rfloor$, $q=\lfloor B/2\rfloor$. For a full route with at least one hidden choice, round $T+p$ down to a sparse sum U. Under the boxed inequality,

$$
U\le T+p,\qquad T+p\le U+d+p+q.
$$

If $T+p$ exceeds the last possible sum $kN$, use $U=kN$. The overshoot is at most p. The two inequalities imply that X increases by at most $2p$, and Y increases by at most $2q$ because $db\ge d$. A route without a hidden choice transfers unchanged.

### How to generate a counterexample when the law fails

Choose the single index $T=k+d+1+q$ in one stage and zero in all others. Failure of the boxed inequality guarantees $2\le T\le N-2$, so this incurs exactly one hidden charge. Set the player's budget to that route's exact pair.

Any sparse replacement must satisfy

$$
k+1=T-d-q\le U\le T+p<N-1.
$$

But the first sparse interval ends at k and the next starts at $N-1$. This is a constructive separating test for **every** choice of parameters below the threshold.

### Design consequences

- With no slack, agreement on all budgets starts at $N\le k+d+2$. The opposite transfer always holds because full contains every sparse route.
- Put $g=\max(0,N-k-d-2)$. The minimum **total** extra allowance is $2g$. Every division into even amounts totaling $2g$ suffices. If $g>0$, two odd amounts with that same total fail. The smallest equal allowance on both resources is $2\lceil g/2\rceil$ per resource.
- For $N=5,k=1,d=1$ the sparse pairs are $(1,11),(3,9),(9,3),(11,1)$. The hidden choice $i=3$ gives $(7,7)$. Neither $(7,7)$ nor $(8,8)$ fits sparse. Allowing $(9,7)$ or $(7,9)$ settles this example. The theorem guarantees the corresponding allowances at every successful full budget.
- For the same N and d with $k=2$, the sharp extra allowance is zero. In general a sum of separate stage allowances is sufficient under independent composition, as proved by `serial_allows`. The exact law shows how far this conservative sum can overshoot. Savings across stages depend on the player having a **total** budget. A per-stage cap, a changed choice set or a shared latch can destroy the argument.

## Verification and background

Run `lean -j1 proofs/Budgets.lean` from the project root. Lean 4.12.0 checked the file using Init only. The proof uses induction and integer arithmetic, with no extra axioms, admissions or solver calls. The concrete checks are `Soundings.five` and `Soundings.indivisible` under the Budgets namespace. The general declarations `rectangle`, `round_to_sparse`, `gap_witness`, `threshold`, `excluded` and `indistinguishable` separate the reachable sums, the two transfer directions and the price comparison.

The distinction between supported trade-offs and all feasible nondominated pairs is familiar in multicriteria optimization. See [an exact constraint method for biobjective combinatorial problems](https://www.sciencedirect.com/science/article/pii/S0377221707012106) and the [survey of exact algorithms with integer variables](https://onlinelibrary.wiley.com/doi/10.1002/mcda.1780). The family, separating missions and exact allowance formula above refer to this project's cost model.
