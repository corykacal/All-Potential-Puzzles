# One more travel limit for diagrams without a shared solution

The [twelve-setting game](axis_gap.md) needs two independently adjustable travel limits with a shared solution, and three after removing that option. How large can this gap get?

**For a class of two-limit specifications, one extra limit always suffices.** The hypothesis is that the minimal settings remain incomparable in a two-coordinate layout preserving every required interval. It holds automatically when every two minimal settings share a prescribed upper setting and the pointed worst case is two.

Number the starting settings from left to right. At each setting, check which starts can reach it by prescribed increases. Allow more of the new resource as the earliest such start moves to the left. For every extra comparison that remains, one can choose an arrival from the left that is consistent under all further increases.

## A sharp three-limit bound

Use the [unmarked diagram model](bare_diagrams.md#what-the-puzzle-must-reproduce). The required increases form a finite partial order $P$. Each stage carries a finite simplicial complex of solutions, and prescribed increases act by simplicial maps that compose exactly. Minimize the number of independent upper bounds on fixed travel costs. Additional comparisons are permitted. The mechanism must reproduce the diagram up to the natural equivalence specified in that model.

Begin on the nonempty stages. Write $Q$ for an order extending $P$ on these stages. Suppose that

1. $Q$ is given by coordinatewise comparison of two ranks.
2. Every old interval is preserved. If $a\le_P c$ and $a\le_Q b\le_Q c$, then $a\le_P b\le_P c$.
3. The minimal stages of $P$ are pairwise incomparable in $Q$.

Then every such diagram can be realized with **at most three limits**. If every pair of minimal stages shares an upper bound in $P$, condition 3 follows from condition 2. Ordering two such minima would insert one into the other's old interval. Thus in that case the [pointed criterion](bare_diagrams.md#exact-worst-case-for-pointed-inputs) with value two suffices.

In the twelve-setting game, the three corners are incomparable in the [two-coordinate layout](axis_gap.md#why-two-limits-suffice-with-compatible-reference-solutions). The [two-limit impossibility](axis_gap.md#why-every-two-axis-attempt-fails) proves sharpness. The same gap holds for [arbitrarily long subdivisions](partial_forks.md#longer-chains-and-the-sharp-transition) when all six increases are subdivided.

## A construction in any dimension

Take an interval-preserving extension $Q$ described by $d$ ranks. Let $A$ be the minimal elements of $P$. Write

$$
M(z)=\{m\in A:m\le_P z\},\qquad N(z)=\{m\in A:m\le_Q z\}.
$$

Suppose there is one linear order on $A$ in which **every $N(z)$ is consecutive**. Use positions in this order as numbers. None of the $M(z)$ are empty. They can have gaps.

For the planar case above, take the first-coordinate order of $A$. The second coordinates strictly decrease. If two minima lie below $z$ in $Q$, each intervening minimum does too. Its first coordinate is bounded by that of the right endpoint and its second by that of the left endpoint. Hence the consecutive condition holds.

**Claim.** Under the consecutive condition, $d+1$ limits suffice. Define $p(x)=\min M(x)$, and intersect $Q$ with one more coordinate comparison to form $R$,

$$
x\le_R y\quad\Longleftrightarrow\quad x\le_Q y\quad\text{and}\quad p(x)\ge p(y).
$$

Use $|A|+1-p(x)$ as the extra rank. Every old arrow survives because $M(x)\subseteq M(y)$ along it. Every old interval is still preserved. Call the arrows of $R$ outside $P$ new.

Choose one vertex $v_m$ at each minimum. For a new arrow $x\to y$, put

$$
c(x,y)=\max\{m\in M(y):m\le p(x)\}.
$$

The set contains $p(y)$. In fact $c(x,y)<p(x)$, since $p(x)\in M(y)$ would place $x$ in the old interval from $p(x)$ to $y$. Use the constant map to the image of $v_{c(x,y)}$ under the prescribed map from that minimum to $y$.

## Why these choices commute

Consider $x\le_R z\le_R y$. When $x\le_P y$ both steps are old. Otherwise $x\to y$ is new. The two ranks $p(z)\le p(x)$ are in $N(z)$, so **every** minimum between these ranks lies below $z$ in $Q$.

* If $z\to y$ is new, no member of $M(y)$ can lie in $N(z)$. Such a member would put $z$ in an old interval ending at $y$. Hence the last member of $M(y)$ at or before $p(x)$ is the same as the last at or before $p(z)$. This gives $c(x,y)=c(z,y)$, exactly the required constant for the composite.
* If $z\to y$ is old, then $x\to z$ is new. Here $p(z)\in M(y)$, so $p(z)\le c(x,y)\le p(x)$. Consequently $c(x,y)\in N(z)$. Interval preservation between $c(x,y)$ and $y$ gives $c(x,y)\in M(z)$. Since $M(z)\subseteq M(y)$, this proves $c(x,y)=c(x,z)$. The old map from $z$ to $y$ carries the selected vertex to the required image.

This verifies all composites. The [positive-price construction](bare_diagrams.md#proof-and-realization-with-positive-prices) realizes the extended diagram. The ranks determine allowed budgets after rescaling. The motion model uses reversible plays with positive prices on the carriage and label controls. The result counts budget limits. It gives no bound on the number of moving parts.

**Empty stages.** A map from a nonempty stage to an empty one is impossible. Work on the upward closed set of nonempty stages, recomputing its minimal elements before testing the hypotheses. Prefix all realizing orders with the same linear extension of the empty stages as in [the chain argument](partial_forks.md#when-constant-maps-fit-together). All maps from the prefix are unique. The all-empty case needs only one limit below the first attainable price. Deleting empty stages can expose new minimal elements, so a layout certificate for the full order alone need not pass the stated test on that support.

## Checking the hypothesis

For a given $Q$, mark a row for each stage $z$ with ones at the columns in $N(z)$. This is the classical consecutive-ones problem. [Booth and Lueker](https://www.sciencedirect.com/science/article/pii/S0022000076800451) give a PQ-tree algorithm for finding a permissible column order or detecting failure. Searching for a suitable extension $Q$ is a separate problem.

One can test a proposed order more permissively. For every $x\le_R z\le_R y$ with $x\to y$ new, it suffices that **members of $M(y)$** between $p(z)$ and $p(x)$ belong to $N(z)$. Only these members are used in the proof. Thus some holes in the rows can be harmless.

## What the third limit removes

In the twelve-setting game, the new ranks at the three corners $\ell,x,r$ are $3,2,1$. The rank at each intermediate stage is that of its own corner. The ranks at $D,T,E$ are $3,3,2$. The third coordinate deletes exactly the arrows from $\{x,y_{xD},y_{xE}\}$ to $y_{rT}$. The six extra arrows ending at $y_{\ell T}$ or $T$ remain, and all use the start $\ell$. Choosing its blank marker gives explicit commuting maps. The third budget has removed just one side of the conflicting fork.

The [finite checker](../../lab/test_fork_bound.py) verifies this on the actual marker maps. It also fixes the first rank order on six stages and enumerates all pairs of a prescribed order and second rank order satisfying the planar hypotheses. It verifies each composite with the chosen minimum as the tag of the corresponding constant.

| Effect of the new limit | Pairs |
|---|---:|
| No extra arrows in the plane | 720 |
| All extra arrows removed | 1,259 |
| All extra arrows retained | 1,715 |
| Some retained and some removed | 2,150 |
| **Total** | **5,844** |

These counts concern layouts with the first order fixed. Distinct layouts can describe the same order. Run `python -B lab/test_fork_bound.py` from the project root.

## Can a different plane keep the minima apart?

The [order search](../../lab/test_planar_minima.py) tests whether some interval-preserving plane keeps the old minima incomparable. The first three rows count orders on a fixed set with a prescribed linear extension. The last row counts isomorphism classes.

| Stages | Counting rule | Orders | Admit a plane | Also admit one keeping minima incomparable |
|---:|---|---:|---:|---:|
| 5 | Natural labels | 357 | 357 | 357 |
| 6 | Natural labels | 4,824 | 4,802 | 4,802 |
| 7 | Natural labels | 96,428 | 94,004 | 94,004 |
| 8 | Up to isomorphism | 16,999 | 15,573 | 15,573 |

Run `python -B lab/test_planar_minima.py --full --eight`. Every order can be labelled along a linear extension. The census includes smaller orders too. Thus the three-limit bound applies through eight stages whenever the pointed bound is at most two. For empty stages restrict a plane to the nonempty stages, apply the result on that smaller order, then restore the empty prefix. The census alone gives no bound beyond eight.

The [fifteen-setting counterexample](forced_minima.md) shows the pattern in this table eventually breaks. It still admits three limits by a different construction.

## What Lean checks

[ForkBound.lean](../../proofs/ForkBound.lean) proves the extra-coordinate construction given bounded root ranks and the consecutive condition. It derives the condition for a planar layout with incomparable roots, verifies both composition cases, extends the original maps and proves simplicial preservation. The [dependency checker](../../lab/check_station.py) audits every theorem in the file. The empty prefix, the census, and the passage to paid continuous motion remain separate.

## When first-coordinate order fails

Here is a layout preserving every old interval in which the old minima become comparable. Prescribe only the chains $g<a<t$, $h<b<t$, $s<z$ and $x<z$, with their transitive consequences.

| Stage | $g$ | $s$ | $h$ | $x$ | $a$ | $b$ | $z$ | $t$ |
|---|---|---|---|---|---|---|---|---|
| First coordinate | 0 | 10 | 20 | 30 | 15 | 33 | 40 | 50 |
| Second coordinate | 60 | 10 | 50 | 0 | 61 | 53 | 40 | 70 |

The first coordinate orders the minima $g,s,h,x$. The set $N(z)=\{s,x\}$ skips $h$. The rule using this order keeps $s\to a$, $x\to b$ and $z\to t$. Give $t$ two points and all other stages one point each. The prescribed maps from $a$ and $b$ land at different points of $t$. The point of $z$ must map to both, by the paths from $s$ and $x$. No assignment of the extra maps works.

A connected example results by adding a singleton stage $u=(12,75)$ with $s<u$ and $g<u$. This is maximal, with no other stages below it in the plane, so no old interval changes and the same contradiction remains.

These examples refute the recipe with an unchecked first-coordinate order. They do not show that four limits are required. Whether the gap can exceed one for any order whose pointed worst case is two remains open here. No hardware trials or priority claim are implied.
