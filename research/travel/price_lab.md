# How many backward crossings can a bad solution need?

An exact test on a reversible board must detect every accepted walk using a row backward. Checking walks with exactly one such crossing can fail by an arbitrary number of crossings. A five-station instance already exposes the failure. The same search leads to a sharp formula for the largest possible reduction in the score cap.

Use the [first-hit convention and notation](price_limits.md#1-contract-and-stopping-rule). A directed acyclic multigraph has source $s$, sink $t$, integer budget $B\ge0$ and integer weights $0\le w\le B$. Row $u\to v$ costs $c=w+p(v)-p(u)>0$ in either direction. Integer potentials may decrease. Normalize $p(s)=0$. Stop on the first visit to $t$. The cap is $C=B+p(t)$. Subtracting the potential change from each step leaves residual $w$ forward and $w+2(p(v)-p(u))$ backward. A walk qualifies exactly when its total residual is at most $B$. Keep row identities and directions.

## Arbitrarily many backward uses

Take stations $(s,a,b,c,t)$, potentials $(0,1,2,3,4)$ and $B=4$.

| Rows | Directed weight | Physical price |
|---|---:|---:|
| $s\to c,\ a\to t$ | 0 | 3 |
| $a\to b,\ b\to c$ | 0 | 1 |
| $s\to a,\ c\to t$ | 3 | 4 |

The best directed price is 7. Exactly one backward crossing costs at least 9. Yet $s,c,b,a,t$ costs $3+1+1+3=8$, exactly the cap. Let $d_s,d_t$ be directed minimum weights from the start and to the goal. Only $b$ exceeds the [one-crossing test threshold](price_limits.md#3-when-one-backward-traversal-is-enough). Its sum is $3+3=B+2$. Lower the weight of $s\to a$ by one and that sum becomes $B+1$. Now $s,a,b,a,t$ qualifies at equality with one backward use.

**Sharp family.** For $k\ge2$ take $B=2k$ and number $s,x_0,\ldots,x_k,t$ consecutively from zero. Use these numbers as potentials. Give weight zero to the chain $x_0\to\cdots\to x_k$ and to $s\to x_k$ and $x_0\to t$. Give weight $B-1$ to $s\to x_0$ and $x_k\to t$. Every station lies on a directed start-to-goal route.

Any backward use contributes at least 2 in residual. A qualifying bad walk therefore cannot afford either weight-$(B-1)$ row. Reversing $s\to x_k$ alone exceeds the budget. The walk must enter at $x_k$ and traverse the chain backward to $x_0$. Exactly $k$ reversals suffice, with residual $2k$. Only the $k-1$ interior chain stations have $d_s+d_t>B+1$.

**Matching upper bound.** Suppose a qualifying bad walk exists. Minimize its reversal count $k$, then its length. If $k>1$, the walk is simple. A repeated-vertex segment could be deleted if any backward use remained outside it. Otherwise replace that segment by a round trip on the cheaper of its first and last rows. The round trip costs at most the segment, avoids $t$ and has one reversal. Both alternatives contradict minimality.

The first and last steps are forward, so $n\ge k+3$. At each of the first $k-1$ backward arrivals $u$, let $A,R$ be prefix and suffix residuals. Both parts contain a backward use. Replacing either part by a cheapest directed path would reduce the reversal count, so $d_s(u)+R\ge B+1$ and $A+d_t(u)\ge B+1$. Since $A+R\le B$, each such $u$ has $d_s(u)+d_t(u)\ge B+2$. These are distinct vertices. Thus with $q$ vertices above the threshold, **at most $1+q$ reversals ever need checking**. For $k\ge2$ the family simultaneously attains the station and threshold counts.

## Maximum cap saving

Consider all $n\ge2$ station DAGs where every station belongs to some directed start-to-goal route and at least one directed route qualifies. The local reference sets the minimum increment on **every** row, including rows into $t$, to $\lfloor(B-w)/2\rfloor+1$. Take the least cap satisfying these constraints by longest paths. The saving is that cap minus the least exact first-hit cap over all positive integer row prices of the prescribed potential form.

Write $L=n-1$ and $h=\lfloor B/2\rfloor$. The maximum saving over these graphs is

$$
\begin{cases}
0 & B=0,\\
hL+\lfloor(L-1+B)/2\rfloor & B>0\text{ even},\\
(h+1)L+h & B\text{ odd}.
\end{cases}
$$

**Upper bound.** Take a critical path for the local longest-path calculation, of length $m$ and total weight $W$. Positive integer prices imply $p(t)\ge m-W$. An affordable directed route gives $p(t)\ge1-B$. With $D=m+B-1$, subtracting the larger lower bound from the local offset bounds the saving by

$$
hm+\min(W,D)-
\begin{cases}
\lceil W/2\rceil & B\text{ even},\\
\lceil(W-m)/2\rceil & B\text{ odd}.
\end{cases}
$$

Indeed the local increments are $h+1$ minus $\lceil w/2\rceil$ for even $B$ or $\lfloor w/2\rfloor$ for odd $B$. The displayed bound is maximized at $W=D$, then at $m=L$. For $B=0$ positivity already demands the local increments.

**Attainment for positive budgets.** Take an $L$-edge chain with first weight $B$. For odd $B$ give all other edges weight 1. For even $B$ give $\lfloor(L-1)/2\rfloor$ other edges weight 2 and the rest zero. If $L>1$, add a direct edge of weight $B$. Set each chain price to 1 by successive increments $1-w$. The cap and direct price are 1 or 2. Every bad walk needs at least three steps. The chain supplies the local longest path, and substituting its weights gives equality. The direct edge keeps the board solvable. Some chain edges can be deliberate traps outside the directed budget.

## Reproduction and scope

Run **python -B lab/prices.py** for the census, **python -B lab/prices.py --example 2** for the five stations and **python -B -m unittest lab.test_prices** for the [independent checks](../../lab/test_prices.py).

The [checker](../../lab/prices.py) runs Dijkstra on pairs of station and a bit recording whether any backward crossing occurred. It uses positive physical prices throughout and reconstructs signed row numbers. A second dynamic program alternates directed topological passes with one backward step. Tests also enumerate affordable walks and small potential boxes directly.

The optimizer starts with the necessary [single-use increment bounds](price_limits.md#4-minimum-cap-and-maximum-row-price). When the earliest potential fails the full check, increase the target offset one integer at a time through the local bound. At each vertex, incoming inequalities give its lower limit. The target minus the longest remaining bound to the goal gives its upper limit. These finite intervals include every feasible potential at that offset. The search can be exponential. The checker also accepts disconnected inputs.

For four ordered stations and $B=4$, each of six forward pairs is absent or weighted 0 through 4. Of 46,656 tables, 29,651 satisfy the study assumptions. Of those, 18,129 satisfy $d_s+d_t\le B+1$ everywhere. In 6,516 every arc lies on an affordable directed route.

| Maximum cap reduction | All 29,651 | All arcs affordable, 6,516 |
|---|---:|---:|
| Positive physical prices | 9 | 8 |
| Also require strictly increasing potentials | 4 | 4 |

An all-affordable example is the chain with weights $(0,0,4)$. Its local cap is 11 and its exact cap is 3. The savings concern scoring arithmetic. They do not establish fewer physical parts, easier handling or a one-way mechanism.
