# Compare arbitrarily long gate trials with a finite graph

Two gates can have the same price for every individual crossing and the same limiting price per crossing, yet disagree by four units on a three-crossing trial. A different pair can agree on every individual crossing and approach its largest discrepancy **only** on longer and longer trials.

For rational convex openings, we can bracket both measures to any positive additive tolerance without enumerating long words. The main construction stores a position in one device and a dual price vector in the other. For fixed slider dimensions the graph size is polynomial in the mesh order and the size of the vertex lists. No bound on the precision of an optimal continuous visit is assumed.

## What to measure

Use the [convex gate rules](../gates/convex_words.md#model-and-test). Travel starts and ends at reset pose zero. All poses are nonnegative. From one crossing to the next any straight adjustment is possible outside the strip. Each of the two devices $X,Y$ has its own nonempty disjoint openings, specified by finite lists of rational vertices. Take their convex hulls. The devices have the same opening labels but may have different dimensions. Each has one meter with rational positive rates on the rail and all sliders.

For a word $w$ of length $n$, let $T_X(w)$ and $T_Y(w)$ be the two minimum bills. We observe the word and its two minima. Odd reduced words describe complete trials. Write

$$
M_n=\max_{|w|=n}|T_X(w)-T_Y(w)|,\qquad
R_\infty=\lim_{n\to\infty,\ n\text{ odd}}M_n/n,\qquad
R_*=\sup_{n\text{ odd}} M_n/n.
$$

Only reduced words occur in the maximum. We prove the limit exists when there are at least two openings. With one opening there is just one completed word and the long-word rate is undefined. The normalization is by the number of crossings, including no extra divisor for getting to and from the strip.

## Two trials to distinguish the rates

Use two sliders, unit prices and the outer box $[0,2]^2$. In the first trial, opening B is the point $(2,0)$ on both devices. Opening A is the horizontal segment from $(0,1)$ to $(2,1)$ on X and the point $(1,0)$ on Y.

Both single-crossing prices agree between devices. Each switch has minimum slider cost one. On X, getting from reset through A to B takes four. On Y it takes two. For words starting and ending at A of length at least three the difference is therefore four, since interior visits to A can minimize both adjacent switches. For B endpoints the difference is zero. Thus $R_*=4/3$ on ABA and $R_\infty=0$.

For the second trial use B at $(2/3,0)$ and A at $(0,2)$ on X. On Y let A slide on the segment from $(0,2)$ to $(2,1)$. Single prices still agree. A switch now costs $8/3$ on X and $5/3$ on Y, with Y choosing $(2/3,5/3)$. A route from reset through A to B costs $14/3$ on X and 4 on Y. To check Y, substitute $(x,2-x/2)$ and minimize the two distances on either side of $x=2/3$. For odd $n\ge3$ the bill difference is $n-1$ with B endpoints or $n-5/3$ with A endpoints. Hence $R_*=R_\infty=1$, unattained on finite words.

~~~console
python -B lab/rate_machine.py --example transient --order 1
python -B lab/rate_machine.py --example drift --tolerance 1/6
python -B lab/test_rate_machine.py
~~~

The [solver](../../lab/rate_machine.py) gives both exact values for the first trial. For the second trial it chooses order six and encloses both rates in $[1,7/6]$. The analytic examples test the certificates against known answers.

## A position paired with a price vector

First bound the signed difference $T_X-T_Y$. Write $c$ for X's slider costs, $C_a$ for opening $a$ of X, $d_Y$ for the weighted Manhattan distance in Y and $P$ for X's rail rate minus Y's. Define

$$
h_a(v)=\min_{x\in C_a}v\cdot x .
$$

This only requires the listed vertices. For a word $a_1\ldots a_n$, use visits $y_i$ in the specified openings of Y, $y_0=y_{n+1}=0$, and price vectors $p_i\in[-c,c]$ for transitions on X. Fix $p_0=c$ and $p_n=-c$. Then

$$
T_X-T_Y=(n+2)P+
\max_{p,y}\left[
\sum_{i=1}^n h_{a_i}(p_{i-1}-p_i)
-\sum_{i=0}^n d_Y(y_i,y_{i+1})\right].
$$

Indeed, each X movement has cost $\max_p p\cdot(x_{i+1}-x_i)$. The endpoint signs are valid since the sliders are nonnegative. The X visit product and the price box are compact and convex, and the sum of the pairings is bilinear. [Minimax](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf) lets us minimize over X visits after maximizing has been moved to the outside. The inner minimum separates into the displayed $h$ terms. Subtracting Y's minimum is maximization over its visits independently. Compare [Sellke's work functions for convex requests](https://arxiv.org/pdf/1905.11968#page=6). Here the objective is a difference of two offline optima.

This gives a graph with one start and states $(a,p,y)$. After reading a letter the state holds its incoming price and its visit in Y.

* Start with an edge to $(a,c,y)$ paying $P-d_Y(0,y)$.
* From $(a,p,y)$ to $(b,q,z)$ require $a\ne b$ and pay $P+h_a(p-q)-d_Y(y,z)$.
* After any odd number of letters stop and add $2P+h_a(p+c)-d_Y(y,0)$.

Each edge reads its destination label. For a given word take the maximum of these sums. The sign of a movement can often be fixed before sampling. If the entire projection of X's opening $a$ on coordinate $j$ lies at or below opening $b$'s, use $q_j=c_j$. In the opposite case use $-c_j$. Either choice works if both projections equal the same singleton. These changes increase or preserve the pairing for every possible visit tuple, so they also preserve the maximum after minimization.

## Two rounding bounds

Fix an integer order $m\ge1$. For each device and transition $a,b$, let $J$ be the coordinates where neither movement direction is forced. The two devices generally give different $J$. The endpoints at reset have no uncertain coordinate.

**Rounding prices on X.** Divide each interval $[-c_j,c_j]$ into $m$ equal parts. Round all prices on that coordinate using one common uniform random offset before taking floors in grid units. Fixed endpoint prices stay fixed. A rounded difference is unbiased and lies at either neighboring grid multiple of the exact difference. Its expected absolute error is at most half a step, $c_j/m$. A coordinate needs no error allowance when both adjacent prices are fixed.

Write $W_{a,j}$ for the width of opening $a$ on coordinate $j$. Center the opening at its coordinatewise midpoints. The removed linear term in $h_a$ is unbiased. On the centered region a price change $e$ can decrease the minimum by at most $\sum_j W_{a,j}|e_j|/2$. Charging both incident visits to each uncertain transition thus bounds the expected loss by the sum over internal transitions of

$$
E_X^{\rm dual}(a,b)=
\sum_{j\in J_X(a,b)}\frac{c_j(W_{a,j}+W_{b,j})}{2m}.
$$

A visit with two uncertain neighbors can be charged twice. This only enlarges the allowance.

**Rounding visits on Y.** For a $d$-dimensional device let $k_a$ be the smaller of $d+1$ and its number of vertices at $a$. A visit can be written as a convex combination of at most $k_a$ vertices. Indeed any larger affinely dependent list admits a weight change preserving its sum and point until some weight vanishes. The mesh lists all such mixtures with weights in multiples of $1/m$.

Round the cumulative sums of the weights by common-offset floors in mesh units and difference them again. Each weight is unbiased and rounds to one of its two neighboring multiples. The resulting weights are nonnegative and sum to one. The expected sum of absolute weight changes is at most $k_a/(2m)$. The pose change in any projected weighted norm is bounded by half that sum times the projected diameter. This follows by moving the excess mass to the deficits. For background on quantizing convex weights see [Reznik's type lattice](https://arxiv.org/abs/1008.3597).

On a coordinate with forced direction the travel is linear in the two visits and has unchanged expectation. On all other coordinates use the triangle inequality. Let $D_a(J)$ be the diameter of opening $a$ using only prices on $J$, computed by the largest distance between listed vertices. The expected extra travel per transition is at most

$$
E_Y^{\rm pose}(a,b)=
\frac{k_aD_a(J_Y(a,b))+k_bD_b(J_Y(a,b))}{4m}.
$$

**Certificate.** Keep only grid prices and visits in the graph. The maximum now gives a lower bound. For an upper bound add $E_X^{\rm dual}+E_Y^{\rm pose}$ to each internal edge. The existence of a rounding with at most the total expected loss proves the upper bound separately for every word. The computation is deterministic. No random sampling is required.

## An independent construction using two arrival tables

The residual option samples poses in **both** devices. In each, keep the minimum cost of arriving at each mesh pose, subtracting the smallest entry and emitting the removed charge. The [finite arrival table argument](signed_gates.md#a-bounded-table-of-arrival-differences) applies because all the samples and rates are rational. No signed wall description of the original openings is needed. The graph stores the pair of normalized tables and uses the emitted cost difference, with the corresponding final reset difference at a stop.

Each sampled minimum is between the true minimum and that minimum plus its sum of pose allowances. Therefore subtract $E_X^{\rm pose}$ per internal edge for a lower bound on the signed difference and add $E_Y^{\rm pose}$ for an upper bound. This graph is deterministic on letters. The number of possible tables can be enormous, but reachable pairs sometimes give a smaller computation than the price-vector construction.

## From graph weights to both rates

Apply the following calculation separately to each bound and each direction of subtraction. The graph has $N$ reachable vertices including the start, $E$ edges and a bounded stopping charge on every noninitial vertex.

**Long words.** For two or more letters there are cycles. Let $\mu$ be the largest directed cycle mean. The largest total charge at each odd length $n$, divided by $n$, tends to $\mu$. For the upper bound remove cycles from a walk, leaving fewer than $N$ edges and one bounded stopping charge. For the lower bound enter a maximizing cycle and repeat it. Stop anywhere along it at the desired odd length. The entry and final partial turn have bounded effects. In particular, no parity class of lengths needs to be discarded.

**All words.** Take the larger of $\mu$ and the best charge per letter among stopping walks of odd length at most $2N-1$. Any longer walk repeats a vertex at equal parity. Removing the intervening closed walk preserves the odd stopping length and the stopping charge. The original ratio is a weighted average of the removed cycle rate and the shorter ratio. This proves the formula even if the best long-word value is never attained. With just one opening omit $\mu$.

**Computing the mean.** Let $B_j(v)$ be the maximum edge sum of a $j$-step walk to $v$ starting anywhere, omitting nonexistent paths. The [cycle mean algorithm of Karp](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1977/29121.html) takes the following form here.

$$
\mu=\max_{v:B_N(v)\ {\rm exists}}\quad
\min_{0\le j<N:B_j(v)\ {\rm exists}}
\frac{B_N(v)-B_j(v)}{N-j}.
$$

Subtract $\mu$ from every edge. Every $N$-step walk now contains a closed portion of nonpositive sum. Removing it proves each inner minimum is at most zero. Conversely, the maximum adjusted sum $H(v)$ over paths of any length is attained in fewer than $N$ steps, allowing length zero. Every edge $u\to v$ satisfies $H(v)\ge H(u)+w(u,v)-\mu$, with equality on every maximizing cycle by summation. Start with a best path into such a cycle and follow it up to exactly $N$ total steps. Its endpoint still attains the best adjusted sum there. This gives a vertex with inner minimum zero.

The solver computes $B_N$, then regenerates the shorter rows one at a time. For the finite stops it uses an additional pass starting only at the designated start. This uses $O(NE)$ arithmetic operations and $O(N+E)$ storage after graph construction. A [witness routine](../../lab/rate_machine.py) finds a maximizing cycle by retaining only equality edges for $H$ and repeatedly removing sinks. An entry path plus the surviving cycle gives an explicit eventually periodic stream meeting the certified lower bound asymptotically.

## Accuracy and size

Take the maximum over the two subtraction directions, clipping the lower bound at zero. The resulting brackets are valid for the absolute gap. A wordwise graph pair differs by at most $(n-1)$ times the largest internal edge correction because the same walks are available on both sides. Thus the normalized bounds have width at most the largest correction in either direction. Each correction is $O(1/m)$, including in the residual method. For the long-word statistic this squeeze proves existence of the actual limit. For instance an a priori width bound for the dual method is

$$
\frac{1}{m}\max\{S_X+(d_Y+1)S_Y/2,\ S_Y+(d_X+1)S_X/2\},
$$

where $d$ here denotes dimension and $S$ is the sum over coordinates of price times the largest width of an opening in that coordinate. To avoid confusion with distance, the subscripts here identify the device. The bound follows by replacing each projected diameter by $S$. Increasing the order converges but individual brackets need not be nested. One may intersect certificates from several orders and both methods.

The solver uses the sharper transition-specific corrections. Compute their maximum for both directions at order one, divide by the requested width and round up, taking at least one. When intersecting the two methods their smaller width bound suffices. This chooses a sufficient order before constructing either graph.

For a Y opening with $v$ listed vertices the number of sampled poses is at most

$$
\sum_{k=1}^{\min(v,d_Y+1,m)}\binom vk\binom{m-1}{k-1}.
$$

For each pose at most $(m+1)^{d_X}$ incoming price vectors are needed. This bounds the vertex count by a polynomial in the input list sizes and $m$ at fixed dimensions. Each possible edge needs at most a scan over one opening's vertices to evaluate $h$. All arithmetic can be rational. The bound is polynomial in the **numerical mesh order**, with no assertion of a polynomial in the bit length of a requested absolute tolerance. High dimension and large prices or spans can be expensive. The optional maximum state count in the Python interface stops an oversized search without returning a certificate.

## A finite witness for an irrational target

Use the [four-opening example with rate $28+2\log 2/(3\log 6)$](rate_prior.md). Even a maximizing periodic stream for the lower graph need not optimize the original devices.

~~~python
from lab.test_rate_prior import gate, LABELS
from lab.rate_machine import Mesh, build, extrema, period

g = build(Mesh(gate("P"), 3), Mesh(gate("Q"), 3), "dual")
lo, hi = extrema(g, 3), extrema(g, 4)
print(len(g.finish), len(g.edges), lo, hi)
print(tuple("".join(LABELS[i] for i in w) for w in period(g, lo[0])))
~~~

This gives 89 vertices and 1,744 arcs for P minus Q. Both signed rates lie in $[28,277/9]$. The reverse difference is bounded above by 24 per letter by the [direct estimate](rate_prior.md#the-cost-of-reversing-direction). The extracted entry is UT and the repeating part YUTXUT.

Repricing just that period sharpens the lower bound to **$169/6$**. Reverse and rotate it to XTUYTU. In the notation of the [cyclic pricing proof](rate_prior.md#periodic-prices), P costs $130/3$ per crossing. In Q the identity passages let the total absolute mismatch reduce to $|2x-y|+|y/3-x|$ for $1\le x\le3$, $3\le y\le6$. At fixed $x$ the minimum occurs at $y=\max(3,2x)$ since the first term grows with slope magnitude one and the other changes by at most a third as much. The minimum is $1/2$ at $x=3/2$. Hence Q costs $15+1/6$ per crossing. This improvement uses only the candidate period. No enumeration of longer and longer trial words is required.

## Checks and limits

The [tests](../../lab/test_rate_machine.py) compare the graph formulas with exhaustive simple cycles and paths without repeated vertex-parity pairs on 64 small directed graphs. They compare both constructions against independent [continuous linear programs](../../lab/convex_words.py) on two alternating examples and 15 three-opening words, check the one-opening boundary, and reproduce the irrational example's graph bounds. Labels used by this graph code are zero-based. The linear programming interface numbers them from one.

The guarantees concern minimum travel for the same named word, with one exact scalar meter on each device. They do not decide exact equality by shrinking a nonzero bracket around zero. See the [comparison obstruction](../gates/orbit_gate.md). The graphs approximate prices and do not replace the continuous mechanism by physical detents. The geometric argument and rate proofs have no Lean or hardware verification here.
