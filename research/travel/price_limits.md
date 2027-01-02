# How cheap can a reversible board be?

The [potential construction](../universal/prices.md) gives one symmetric price per directed arc. Its simple edge bound prevents even a single backward step from fitting into the source budget. A given board can often do much better. Reaching the wrong end of a row and getting home afterward may already consume most of the budget.

The results below give an exact test on an arbitrary DAG, a faster test after pruning, sharp worst-case costs, and a family where reducing the largest price forces a larger total allowance. The [pricing lab](price_lab.md#maximum-cap-saving) checks small cases independently and bounds savings over the edge-by-edge rule.

## 1. Contract and stopping rule

Use a finite directed acyclic multigraph with distinct start $s$ and sink $t$, integer budget $B\ge0$ and integer weights $0\le w_e\le B$. Retain edge identity and direction. On the [two-deck board](../universal/realization.md#3-projection-and-lifting-theorem) a completed traversal between opposite ports counts once. Returning through the entry port is quiet. A reader charges both directions of row $e:u\to v$ the same **positive integer**

$$
c_e=w_e+\Delta_e,\qquad \Delta_e=p(v)-p(u).
$$

Normalize the integer potential by $p(s)=0$. Accept at $t$ with physical total at most $C=B+p(t)$. A potential may decrease along an edge if its price stays positive. No stored step number is needed. The accumulated charge still matters.

* **First hit.** Stop scoring at the first arrival at $t$ and allow only the quiet settlement on its upper deck. An edge into $t$ cannot be used backward. Let $F=\{u\to v:v\ne t\}$.
* **Endpoint only.** The player may visit $t$, leave, and return. Set $F=E$. With a single zero-weight row, $B=2$ and $c=1$, the cap is 3. First hit accepts just the forward traversal. Endpoint only also admits forward, backward, forward.

Exactness means the entire set of qualifying **row records** equals the directed records of weight at most $B$. It says nothing about secrecy, abort costs, human counting or timing. Every forward record has price equal to its weight plus $p(t)$. The sole remaining question is whether **any** qualifying record has a backward traversal.

## 2. An exact test without pruning

Let $d_s(x)$ and $d_t(x)$ be the minimum original weights from $s$ to $x$ and from $x$ to $t$, respectively, following directions. Use infinity for missing paths. Let $D_c(x,t)$ be the minimum **undirected** physical price from $x$ to $t$. Define

$$
r_t(x)=D_c(x,t)+p(x)-p(t),\qquad b_e=2c_e-w_e=w_e+2\Delta_e .
$$

Subtracting the potential increase on each traversal leaves $w_e$ forward and $b_e$ backward. This uses the telescoping identity familiar from [Johnson reweighting](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-spring-2020/7d7d5c35490f41b7b037cafbda7019ad_MIT6_006S20_lec14.pdf#page=3). A residual $b_e$ may be negative even though $c_e>0$. Compute shortest physical distances using $c$, where all edges are positive.

**First backward traversal test.** The cheapest bad record, after subtracting $p(t)$, has value

$$
\min_{e:u\to v\in F}\bigl(d_s(v)+b_e+r_t(u)\bigr).
$$

An empty minimum is infinite. Exactness holds iff this minimum is at least $B+1$.

**Proof.** Split at the first backward traversal $v\to u$. The prefix is directed. The suffix may use either direction. For each candidate, join a cheapest directed prefix, that backward traversal, and a cheapest physical suffix. Because $t$ is a sink, the directed prefix cannot visit it early under the first-hit rule. Positive prices allow a suffix ending on its first visit to $t$. This attains the bound. One topological pass, one undirected shortest-path run and one edge scan suffice.

For an unpruned board whose prices are still unknown, the same test gives an exact linear formulation with integer $p$. On the component of $t$, take $y_t=0$ and $|y_u-y_v|\le c_e$. Add

$$
d_s(v)+p(v)+c_e+y_u\ \ge\ B+p(t)+1
$$

for each $e\in F$ there with $d_s(v)$ finite. Every such $y_u$ is at most $D_c(u,t)$ by summing along a path, and choosing all the actual distances attains all bounds at once. Thus feasibility of these inequalities is equivalent to exactness. The distance variables can be real. The simpler integer algorithm below applies under an extra hypothesis.

## 3. When one backward traversal is enough

Suppose every vertex satisfies

$$
d_s(x)+d_t(x)\le B+1. \tag{1}
$$

**Theorem.** Exactness is equivalent to the following test using directed distances alone.

$$
d_s(v)+b_e+d_t(u)\ \ge\ B+1
\qquad(e:u\to v\in F). \tag{2}
$$

**Necessity.** A failure concatenates a directed prefix, one backward traversal and a directed suffix into a qualifying bad record.

**Sufficiency.** Among qualifying bad records choose one with the fewest backward traversals. If it has at least two, split after its first backward traversal at $u$. Let $R$ be the residual price of the remaining suffix. If $R\ge d_t(u)$, substituting a cheapest directed suffix still qualifies and leaves only one backward traversal. Otherwise integrality gives $R\le d_t(u)-1$. Replace the prefix through $u$ by a cheapest directed prefix. The new record retains a backward traversal in the suffix and costs at most $d_s(u)+d_t(u)-1\le B$ after subtracting $p(t)$. Both cases contradict minimality. So one backward traversal witnesses every failure.

**Price margin on an exact board.** Under (1), exactness forces $r_t(u)=d_t(u)$ everywhere. A cheaper physical suffix would have to contain a backward traversal and the same directed-prefix substitution would make it qualify. Thus the minimum left side of (2) minus $B$ is the actual gap to the cheapest bad finish. Use §2 for the gap on an unpruned board or when (2) fails.

**How to obtain (1).** If preserving only qualifying records, keep exactly those edges satisfying $d_s(u)+w_e+d_t(v)\le B$ and their endpoints. In a DAG this is equivalent to lying on some qualifying directed route. Each witness route survives, so every retained vertex satisfies (1) even with $B$ in place of $B+1$. If no route qualifies, report the empty language separately. Pruning may reveal the solution, delete deliberate traps or change the player's available actions. For those missions use §2 on the full board. Directed distance pruning is standard, for example in [Sellmann, *Reduction Techniques in Constraint Programming and Combinatorial Optimization*, 2002](https://digital.ub.uni-paderborn.de/hsmig/download/pdf/2798#page=30).

**Why the extra unit is sharp.** The [lab's two-reversal example](price_lab.md#arbitrarily-many-backward-uses) uses $B=4$ and potentials $(0,1,2,3,4)$ at $(s,a,b,c,t)$. Edges $s\to c,a\to b,b\to c,a\to t$ weigh zero. Edges $s\to a,c\to t$ weigh 3. Only $b$ violates (1), with sum $6=B+2$. The least one-backward residual is 5, yet $s\to c\to b\to a\to t$ has residual 4. Every station is reachable and can reach the goal in the directed graph. That weaker condition does not suffice.

## 4. Minimum cap and maximum row price

Under (1), the exact integer price floor for a row in $F$ is

$$
L_e=\max\left(1,\left\lceil\frac{B+1+w_e-d_s(v)-d_t(u)}2\right\rceil\right).
$$

Use $L_e=1$ outside $F$. These are simultaneous lower constraints. A particular row may need to exceed its own floor to accommodate the others. Put $\ell_e=L_e-w_e$. If increasing potentials are required, replace $\ell_e$ by $\max(1,\ell_e)$ for strict increase or $\max(0,\ell_e)$ for weak increase.

**Minimum cap with the stated budget.** Compute $p^*(v)$ as the maximum sum of $\ell_e$ over directed paths from $s$ to $v$. Every feasible potential satisfies $p(v)\ge p(u)+\ell_e$ and therefore dominates $p^*$ pointwise. Longest paths satisfy all these inequalities. The least cap of the form $B+p(t)$ is $B+p^*(t)$, computable in $O(|V|+|E|)$ arithmetic operations including the two directed distance passes. Negative edge bounds cause no problem in topological order. Requiring a nonnegative terminal offset adds just the bound $p(t)\ge p(s)$.

**Peak limit.** To impose $c_e\le U$, add a reverse constraint $p(u)\ge p(v)+w_e-U$ for each row. An optional cap ceiling $C_0$ adds $p(s)\ge p(t)+B-C_0$. These are constraints on numbers, with no extra physical passages. Feasibility is equivalent to absence of a positive-weight cycle in this constraint graph. Summing around such a cycle gives a contradiction. Otherwise longest walk distances from $s$ are finite, integral and attain all inequalities. They give the smallest cap at that peak limit. Negating signs gives the standard [Bellman–Ford difference-constraint algorithm](https://live.ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/0013aa51920e6d02da1e3630bdc678b3_MIT6_046JS15_writtenlec15.pdf#page=5). Binary search from 1 to the largest price of $p^*$ takes $O(|V||E|\log(2+\max_e c_e^*))$ operations. Fixing $C_0=B+p^*(t)$ minimizes the peak among minimum-cap boards.

## 5. Sharp physical score bounds

Assume every row lies on a qualifying directed record. Write $H$ for the maximum number of edges on any directed start-to-goal path and $K=\lfloor B/2\rfloor+1$. Here $H$ describes the input. No clock is attached to a station.

| Rule | Upper bound on both minimum cap and required peak |
|---|---:|
| First hit | $B+(H-1)K+1$ |
| Endpoint only | $B+HK$ |

Indeed every $\ell_e\le K$ and under first hit the last bound is at most 1. Apply the longest-path formula. Every row belongs to a qualifying record and prices are positive, so the price of each row on the resulting board is at most the cap.

Both bounds are attained simultaneously. Use an $H$-edge zero-weight chain and a direct $s\to t$ edge of weight $B$. Every directed distance to and from the chain is zero. Its reversible internal rows each require $K$, and its last row requires either 1 or $K$ according to the stopping rule. The direct row costs exactly $B+p(t)$, the entire cap. Even an optimal board can require $\Theta(H(B+1))$ for one traversal.

In contrast, on a chain of $H=B\ge1$ unit-weight rows the constant potential gives unit prices and cap $B$. Any backward traversal adds two moves. A uniform requirement that a single backward step exceed the entire budget would give a quadratic cap as $H$ grows.

Binary price marks need only $O(\log(2+H(B+1)))$ bits per row. A physical distance or a string of unit segments can be much longer. Partial turns inside such a string may create new records. These bounds refer to charging exactly once at a completed crossing. See [stroke costs](../universal/stroke_cost.md) for alternatives that charge during motion.

## 6. A sharp tradeoff on five stations

Let $q\ge3$ be an integer, $B=2q-1$, and use first hit. Give weight zero to $s\to a,s\to b,a\to t,b\to t,c\to t$. Add $a\to c$ of weight $B$ and $b\to c$ of weight $q$. Every row participates in an affordable directed path.

The full set of undominated integer pairs of peak $U$ and cap $C$ is

$$
(U,C)=(2q-1-h,\ 3q+h), \qquad 0\le h\le\lfloor(q-1)/2\rfloor .
$$

**Lower bounds.** The edge floors force $p(a),p(b)\ge q$ and $p(c)\ge p(b)$. The terminal rows give $p(t)\ge p(a)+1$. Therefore $C\ge3q$. A peak limit gives $p(a)\le U$ and $p(a)\ge B+p(c)-U\ge B+q-U$ from row $a\to c$. Hence $2U\ge B+q$ and $C\ge 3q+B-U$.

**Attainment.** Use potentials $(0,q+h,q,q,q+h+1)$ in order $(s,a,b,c,t)$. The five zero-weight rows above cost $(q+h,q,1,h+1,h+1)$. The two remaining rows cost $(B-h,q)$. Substitution in (2) verifies every row. The peak is $B-h$, and the cap is $3q+h$. This family permits the potential to fall on $a\to c$.

For $B=5$ the choices are peak 5 with cap 9, or peak 4 with cap 10. A smaller largest charge can therefore require a larger total allowance even on the same seven physical rows.

## 7. What if the cap itself is negotiable?

Keep the same physical rows and require each qualifying directed record to retain its weight up to one shared offset. Suppose there is a qualifying route and every row occurs on one. By [the common-offset theorem](../universal/prices.md#theorem-2--why-a-potential-is-forced) every such pricing has potential form. Let

$$
B_*=\max\{\text{weight of a directed record from }s\text{ to }t\text{ of weight at most }B\}.
$$

**Free cap.** For fixed feasible prices, the smallest valid cap is $B_*+p(t)$. A record attaining $B_*$ needs that much. Lowering the cap to this value keeps every desired record and admits no new one. Equivalently, solve §4 with $B_*$ in place of $B$. The qualifying set is unchanged, and each row still lies on a qualifying path, so (1) holds. This substitution can reduce both the source allowance and the required potential differences.

**Sharp complexity distinction.** With binary input weights, deciding whether the minimum cap in §4 is already optimal among freely chosen caps is weakly NP-complete, even on a chain with parallel rows. If $B_*<B$, take the optimizer of §4 and lower its cap by at least one. If $B_*=B$, the route attaining $B$ forces the full offset-adjusted budget at every feasible pricing. Thus equality is certified by a directed path of weight exactly $B$.

For hardness take the standard [Subset Sum problem](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf#page=15) with positive items $a_i$ and target $B$, discarding items larger than $B$. Use one stage per remaining item with two forward rows of weights zero and $a_i$. Every row is on an affordable path, since all other stages can choose zero. A route has weight exactly $B$ iff the selected items sum to $B$. A zero-weight stage may be added to ensure distinct endpoints. Conversely, propagate reachable weights $0,\ldots,B$ in topological order, starting with zero at $s$. This finds $B_*$ in $O((|V|+|E|)(B+1))$ elementary table operations, polynomial in the numerical budget. The linear pass in §4 therefore depends on keeping the specified budget convention. Both §5's sharp example and §6's tradeoff attain weight $B$, so their conclusions hold for freely chosen caps too.
