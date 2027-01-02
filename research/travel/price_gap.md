# Three openings suffice for an irrational corner

How many choices does a reversible gate need before **no repeating route** can achieve the largest price difference? In the [convex crossing model](../gates/convex_words.md#model-and-test) with integral segment endpoints and unit Manhattan travel, the answer is **three**. Two force alternation. The [four-opening example](rate_prior.md) uses two different labels for the two branches of an irrational rotation. Here both use the same labels. The length of a detour selects the branch.

## Statement

Use the same reduced word on two devices P and Q. Consecutive letters differ. Both players start and end with handles at zero, adjust freely outside the strip, traverse the named opening on each crossing, and independently minimize total variation. The rail contributes $n+2$ to a complete odd-length trial. Observe the word and each minimum bill. Let $(p,q)$ be a point of the [joint rate set](route_rates.md), a limit of bill pairs divided by word length. Put

$$
\theta=\log 2/\log 6,\qquad L=3+2\theta.
$$

**Theorem.** For either $R=0$ or $R=2$, the construction below has a corner
$$
(p_*,q_*)=\left(2877+(R-180)/L,\ 877-180/L\right).
$$
It uniquely maximizes $p-q+tq$ for **every** $|t|\le1/100$. The limiting maximum absolute price difference per crossing is $2000+R/L$. This value is rational for $R=0$ and irrational for $R=2$. Even in the rational case every eventually periodic stream falls strictly short. Every asymptotically maximizing sequence has fraction $1/L$ of its crossings through A, in the limit.

With two labels the periodic mean on each device equals the rail price plus the minimum distance between its two openings. Alternating a nearest pair attains this in the limit, and the distance is rational by linear programming for rational hulls and rational prices. Thus three is sharp for both phenomena. This says nothing about the minimum number of handles.

## Coordinates

Take boxes of side 1600 with lower corner zero. Each row parametrizes a segment, with a fresh parameter for each visit. In P set $M=400$ and take $s,t,u\in[0,M]$.

| P | First seven coordinates | Last three coordinates |
|---|---|---|
| A | $(0,0,0,0,0,0,s)$ | $(548+R/2,0,0)$ |
| B | $(t,M-t,t,t,0,M,0)$ | $(0,1228,0)$ |
| C | $(u,M-u,0,M,M-u,M-u,M)$ | $(0,0,448)$ |

In Q **double every coordinate** in the last column.

| Q | Range | Before doubling |
|---|---|---|
| A | $1\le a\le6$ | $(2a,2a,0,0,12-2a,0,126,0,36)$ |
| B | $1/2\le x\le6$ | $(2x,0,10x,60x,0,414-69x,21x,0,0)$ |
| C | $1\le y\le12$ | $(0,2y,5y,5y,0,0,0,24-2y,3y)$ |

All endpoints are integral. P separates labels by the last three coordinates. Q separates them by which of the first two coordinates are positive.

## Exact accounting on a circle

Work on any cyclically reduced lap of $n$ visits with $k$ letters A. Include the wrap edge and no reset. Use the following reference distances for unordered edges, with the Q excess over each reference shown explicitly by subtracting coordinates.

| Edge | Reference | Q excess |
|---|---:|---|
| AB | 1176 | $-40x+4\lvert a-x\rvert$ |
| AC | 396 | $10y+4\lvert a-y\rvert$ |
| BC | 876 | $H=-92x+6y+10\lvert 2x-y\rvert+10\lvert 12x-y\rvert$ |

Between successive A visits call the alternating B,C string a gap. Let $b_B,b_C$ count gaps starting and ending with B,B or C,C respectively, including one-letter gaps. Put $b=b_B+b_C$. Separately let $h$ count A visits whose two neighbors are alike. Take all counts zero when A is absent. The numbers of AB and AC edges are $k+b_B-b_C$ and $k-b_B+b_C$. Thus the reference sum including rail is

$$
S=877n-180k+780(b_B-b_C).
$$

**P tests both kinds of turn.** Its edge costs minus reference are $2000$ on BC and $2000+(R-3M)/2$ on AB and AC, plus these variable charges.

| Edge | Variable charge |
|---|---|
| AB | $2t+s$ |
| AC | $2(M-u)+M-s$ |
| BC | $2\lvert t-u\rvert$ |

The $s$ charges minimize to $M(k-h)$. The rest is twice the variation of a chain in $[0,M]$ across each gap, anchored at zero for a B end and $M$ for a C end. Its minimum totals $2M(k-b)$. Without A the free chain can be constant. Consequently the optimal circular bill is

$$
np=S+2000n+Rk-800b-400h. \tag{1}
$$

**Q measures transfer errors.** Read each gap with different ends from B to C, reversing its entire A-to-A traversal if necessary. Read same-end gaps in either direction. If A is absent fix one direction around the circle. On AB and AC count errors $|a-x|,|a-y|$. On internal edges the inequalities

$$
H\ge40x-10y+4|2x-y|,\qquad
H\ge10y-40x+4|y-12x|
$$
follow by splitting at $y=2x,12x$. Use the first for B to C, the second for C to B, counting the absolute value in each as its error. Write $E$ for the sum of errors in a minimizing Q tuple.

The signed terms telescope to zero across each different-end gap including its two A edges. For a B,B gap they leave $-80x_{\rm last}\ge-480$. For a C,C gap they leave $20y_{\rm first}\ge0$. Without A they telescope around the circle. Hence defining $W$ by
$$
nq=S-480b_B+W \tag{2}
$$
gives $W\ge4E$. Also $p>q$ on every lap. Each Q excess is at most $892$ by the parameter ranges, whereas P pays at least $1400$ above reference per edge.

## Counting detours despite imperfect transfers

A different-end gap reads $A\,B(CB)^r C\,A$ in its chosen direction. With zero error it sends the starting reading $a$ to $a'=2a/6^r$. More generally, if $E_i$ is this gap's error, comparison in logarithms gives
$$
|\log(a'/a)-\log 2+r\log6|\le2E_i.
$$
Indeed the compared values in each absolute error are at least $1/2$, so log is 2-Lipschitz there. This gap uses $3+2r$ edges. Chain consecutive different-end gaps read in the same direction, so their endpoint log terms cancel. A direction change between such gaps requires a counted $h$ turn. There are at most $b+h$ open chains. If all gaps form a single closed chain its endpoint term is zero. For each open chain the remaining log ratio is at most $\log6$ in absolute value. Thus the difference between the total length of these gaps and $L(k-b)$ is bounded by $2(b+h)+4\sum E_i/\log6$ over those gaps.

A same-end gap of length $2+2r$ edges has $r$ internal transfers of each kind. The log estimate becomes $|\log(a'/a)+r\log6|\le2E_i$. Its length differs from $L$ by at most $4+4E_i/\log6$ since $3<L<4$. Without A the same balancing argument around the circle gives $n\le4E/\log6$. Combining and using $L\log6>5$ yields
$$
|n-Lk|\le6b+2h+4E/\log6,\qquad
|k-n/L|\le2b+h+W/5. \tag{3}
$$

Subtract $n(p_*-q_*+tq_*)$ from $n(p-q+tq)$ in (1) and (2). The result is
$$
(R-180t)(k-n/L)-800b-400h
+480(1-t)b_B+780t(b_B-b_C)-(1-t)W .
$$
For $|t|\le1/100$, (3) and $|R-180t|\le4$ bound this by $-299b-396h-0.19W$. Equality of the limiting objective therefore forces $b,h,W=o(n)$ and $k/n\to1/L$. Both coordinates then converge to the stated corner. On any fixed lap equality is impossible since $k/n$ is rational and $\theta$ is irrational by unique factorization.

## Reaching the bound

Start at A with $a=1$. For $a<3$ append B,C,A with readings $a,2a,2a$. Otherwise append B,C,B,C,A with readings $a,2a,a/6,a/3,a/3$. All readings are feasible, every error vanishes and each internal A has unlike neighbors. For example, the first three gaps spell **ABCABCABCBCA** including both endpoint visits. The logarithmic estimate telescopes to give $k/n\to1/L$.

Close each prefix after its last complete gap by connecting its final A back to its initial A via B. The new gap and two adjacent turns cost bounded amounts. The given Q tuple witnesses bounded $W$ because every complete gap contributes exactly zero excess. Equations (1) and (2) prove convergence to the corner. Dropping the added B, restoring a partial detour and replacing the wrap by resets change bills by bounded amounts. Thus every long prefix, including every odd length, approaches the claimed rates.

Conversely [closing a route](route_rates.md#closing-a-route) changes either bill by a bounded amount and inserts at most one crossing. The circular bounds therefore apply to all limiting rates. Convex averaging across copies of a fixed period gives precisely its one-lap minimum in the limit. A finite leading prefix makes no difference, proving the periodic exclusion.

## How close can a repeating route get?

Fix $k\ge1$, take $r$ nearest to $k\theta$, and set $n=3k+2r$, $\delta=k\theta-r$. Let $D_n$ be the maximum periodic mean difference over all cyclically reduced laps of length $n$ (smaller fundamental periods allowed). There are matching bounds up to constants,

$$
2(\log6-R/L)|\delta|
\le n(2000+R/L-D_n)
\le (24\log6+2R/L)|\delta|.
$$

For any candidate with $b+h>0$, the total deficit is at least $299$, more than the lower bound requires. Otherwise let $j$ be its number of A visits. Equation (3) before division gives $W\ge(\log6)|n-Lj|$. The total deficit is then at least $(\log6-R/L)|n-Lj|$. Since $|n-Lk|=2|\delta|<1$ and $L>3$, $k$ is the closest integer to $n/L$.

For the upper bound follow the construction for $k$ gaps, starting at 1 if $\delta>0$ and 6 otherwise. The successive base-six log readings add $\theta$ and subtract one exactly on a long gap. The final log reading lies in $[0,1)$, so there are exactly $r$ long gaps and the initial and final log readings differ by $\delta$. Identify the last A with the first. Only the final AC transfer incurs excess beyond telescoping, of $4|a_{\rm end}-a_{\rm start}|\le24\log6\,|\delta|$. There are no turns, proving the upper estimate. In particular some unbounded sequence of periods achieves error $O(1/n^2)$. Among $N+1$ fractional parts of $j\theta$ for $0\le j\le N$, two lie in one of $N$ equal subintervals, giving $1\le k\le N$ with $|\delta|\le1/N$. Irrationality forces these choices to grow unboundedly, and $n\le5k$.

## Solid openings

Add three new private coordinates to each device, setting only the active label's coordinate to two. This increases both rates by four, preserving the maximizing directions and differences. Apply the [simplex extension](rate_prior.md#periodic-prices) separately to each segment. At one endpoint $v$ append vertices $v+2e_{\rm private}+e_j$ for every coordinate except one varying along the segment. These directions and the segment span the ambient space. The private increase dominates the perturbation in travel on every incident edge, so projection back to the segment cannot raise the bill. Private values of at least two versus at most one separate the solids.

## Evidence and limits

The rotation comes from the Kari–Culik map as in [Siefken, Proposition 7](https://arxiv.org/pdf/1410.1572#page=8). The [offline work function in Sellke, §3.1](https://arxiv.org/pdf/1905.11968#page=5) minimizes movement for a prescribed sequence of requests. [Ziemian](https://doi.org/10.4064/fm-146-2-189-201) treats rotation sets for observables depending on neighboring symbols. Here the independent optima depend on the whole route. The specific result is encoding detours and penalizing both ways to reverse with only three labels, while keeping one maximizing rate pair for an interval of objectives. The [earlier three-label corners](rate_corners.md) are periodically attained. This comparison does not establish publication priority.

Run `python -B lab/test_price_gap.py` for [finite checks](../../lab/test_price_gap.py). The general result is a mathematical proof. There is no Lean verification, mechanical enforcement, tolerance analysis or physical trial here.
