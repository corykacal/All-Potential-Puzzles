# How many ticks are needed at minimum width?

For thirteen labels, **six positions require a span of 111 ticks. A seventh position reduces the minimum span to 97 ticks.** Both use the minimum possible 1,716 readings. This is the first separation between the cheapest span and the fewest positions in the model of [finite detents](../tracks/detents.md). For larger instances a construction using only the rank distribution gives simultaneous bounds within constant factors on positions and **bits** of span for any number of readings.

## What a rank certificate proves

Keep the [named trials](face_meters.md#what-must-be-preserved), nonnegative additive integer scores and one setting admitting every trial. One reading serves a strict chain of nonempty sets with sizes $0<r_1<\cdots<r_t\le n$. The [product test](../tracks/detents.md#the-product-test) requires $t+1$ positions and span

$$
P(r)-1=\prod_{i=1}^t(1+r_i-r_{i-1})-1,\qquad r_0=0.
$$

Write $a_r=\binom nr$, $W=a_{\lfloor n/2\rfloor}$, $T=2^n-1$. Every partition uses at least $W$ chains because each chain meets a given rank at most once. With exactly $W$, each profile contains every nonempty middle rank of size $W$. At least $k_0=1+\lceil T/W\rceil$ positions are needed.

The table gives **all** minimal pairs $(k,Q)$ at width $W$ for these sizes. Larger values in either coordinate are allowed. Each row includes a digit string of scores $s_1,\ldots,s_n$ and a score cap $D$ to prove the lower bound.

| Labels | Width | Positions | Span | Scores by rank | Cap | Excess |
|---:|---:|---:|---:|:---|---:|---:|
| 6 | 20 | 5 | 17 | `010011` | 1 | 2 |
| 7 | 35 | 5 | 31 | `0010001` | 1 | 1 |
| 8 | 70 | 5 | 31 | `00101112` | 2 | 10 |
| 9 | 126 | 6 | 49 | `000100001` | 1 | 1 |
| 10 | 252 | 6 | 47 | `0111011233` | 3 | 72 |
| 11 | 462 | 6 | 71 | `01010011222` | 2 | 90 |
| 12 | 924 | 6 | 79 | `000110111213` | 3 | 169 |
| 13 | 1716 | 6 | 111 | `1111100112333` | 3 | 81 |
| 13 | 1716 | 7 | 97 | `0000010000001` | 1 | 1 |
| 14 | 3432 | 6 | 111 | `00010101111213` | 3 | 277 |
| 15 | 6435 | 7 | 159 | `000111001112333` | 3 | 714 |

**Lower certificates.** For every profile containing the mandatory middle ranks with $P(r)\le Q$ (one tick below the displayed span), check $\sum_i s_{r_i}\le D$. Ignore length entirely except for the six-position row at thirteen labels, where $t\le5$. Then the excess $\sum_r a_rs_r-DW$ is positive. Even fractional profile counts cannot meet demand at that cheaper span. The largest check considers $2^{13}$ profiles. At six labels, for example, a profile through rank 3 cannot include two of ranks 2, 5 and 6 with product at most 17. Those three ranks alone need $15+6+1=22$ slots on 20 readings.

**Upper certificates.** The [constructor](../../lab/detent_width.py) stores profile multiplicities and a tie-breaking seed for each row. Assign the profiles in shuffled order to actual middle sets. Visit smaller ranks in descending order, then larger ranks in ascending order. At each rank match the chains requiring that rank to its actual sets, requiring containment with the current endpoint. The seed fixes the order of candidates and augmenting paths. These matchings can fail for other choices. The [checks](../../lab/test_detent_width.py) rebuild every witness and verify actual masks, coverage without duplication, nesting, lengths, integer weights and the inequality making each excluded trial distinguishable. The search used integer optimization on ranks and linear programming for scores. Replay needs only Python and integer arithmetic.

For one or two labels the full set and any middle singleton can share a chain when needed. For three, pair the three singletons cyclically with the three pairs and extend one chain to the full set. Each case meets the count and mandatory-rank product bounds together. The [four- and five-label witnesses](../tracks/detents.md#two-sharp-examples) finish the smaller cases. Thus thirteen is the first split. At width the rank relaxation gets the entire feasible parameter region right through fifteen labels. This establishes existence of a lift for **some** optimal profile multiset in each case. It leaves arbitrary prescribed multisets open.

## A sufficient condition for lifting

On ranks $1,\ldots,n$ allow selected jumps $i\to j$, always $i<j$. Assign them nonnegative flows $f_{ij}$ with total $T-p$ and with each rank's incoming and outgoing totals separately at most $a_i$ for that rank. If **every path** in the jump graph meets both budgets, a partition into $p$ feasible actual chains exists.

Make left and right copies of every nonempty set. Spread each $f_{ij}$ uniformly over all pairs $A\subset B$ of ranks $i,j$, from left to right. Each set of rank $i$ gets outgoing weight $f_{ij}/a_i$ from this jump by symmetry, and each set of rank $j$ gets incoming weight $f_{ij}/a_j$. This gives a fractional bipartite matching. Integrality of bipartite matching gives a matching of size at least $T-p$. Keep exactly $T-p$ edges. Identifying the two copies produces paths because indegree and outdegree are at most one and ranks strictly increase. Counting isolated vertices too gives exactly $p$ chains.

The matching may change which jumps occur together. One can therefore recover a partition within the same budgets if the union of consecutive jumps in a proposed profile solution remains feasible under arbitrary path recombination. The exact profile counts need not survive. For example, the six-label witness uses profiles $(1,2,3)$ and $(3,6)$. Their jumps allow the path $(1,2,3,6)$ with product 32, above the limit of 18. The sufficient condition fails here even though the explicit witness works.

## Width with bounded jumps

Lay out ranks as consecutive blocks $I_i$ of $a_i$ integer positions. Allow a jump $i\to j$ when $(I_i+W)\cap I_j$ is nonempty. Use the intersection sizes for flows. A shift by $W$ leaves exactly $T-W$ positions matched, each block has length at most $W$, and all jumps are forward. The lifting condition applies for the worst length and product of any path. Both maxima follow from a dynamic program on ranks in `jump_bound`. For example, on 100 labels the sufficient pair is 16 positions and 205,185,023 ticks. This bound needs no enumeration of the $2^{100}-1$ sets.

Every allowed jump $i\to j$ satisfies $\sum_{r=i}^j a_r>W$ since both endpoints of a displacement by $W$ occur in those blocks. Along any path the closed rank intervals of consecutive jumps overlap only at their endpoints. Therefore $(t-1)W\le2T$ and the position count is $O(\sqrt n)$ by the middle binomial estimate.

**Controlling the product.** A bound on length alone could still permit growth of order $\sqrt n\log n$ in the logarithm of the product. Instead let $N(x)$ count jumps of length at least $x\ge1$ on one path, excluding the initial step from zero. Take a central interval of radius $R=\sqrt n\,x^{1/3}$ around $n/2$.

* Jumps entirely inside have total length at most $2R$, hence count at most $2R/x$.
* At most two jumps cross the interval boundaries, counting a jump across both only once.
* The outside rank mass is at most $2^n n/(4R^2)$ by the variance of a fair binomial. Jumps entirely outside use more than $W$ mass each with multiplicity at most two.

Consequently
$$
N(x)\le 2+\left(2\sqrt n+\frac{2^n}{2W}\right)x^{-2/3}.
$$
For a jump of length $d\ge1$, $\ln(1+d)=\ln2+\int_1^d dx/(1+x)$. Thus
$$
\ln P\le\ln(n+1)+(t-1)\ln 2+\int_1^n\frac{N(x)}{1+x}\,dx=O(\sqrt n).
$$
Here the first term pays for the jump from zero. Conversely some chain has length at least $T/W$ and each factor is at least two. Hence $\log_2(Q+1)=\Theta(\sqrt n)$ at minimum width, attainable simultaneously with $k=\Theta(\sqrt n)$.

## Trading more readings for shorter chains

More generally, for **every** $W\le p\le T$, simultaneous optimal orders are
$$
k=\Theta(1+T/p),\qquad \log_2(Q+1)=\Theta(\log_2(n+1)+T/p).
$$
The average chain length gives both lower bounds involving $T/p$. The full set forces $Q\ge n$. For $p<2W$, split the width construction into $p$ chains by deleting matching edges. Splitting cannot increase the product because merging initial increments into one jump only decreases it.

For $p\ge2W$ choose $L=\lceil(T-W)/(p-W)\rceil$. Cut the ranks into consecutive blocks of length $L$, allowing shorter blocks at the ends. Choose the offset uniformly among $L$ possibilities. Fix a middle rank of size $W$. Its block has maximum $W$. In every other block the closest rank to this middle attains the maximum. Each other rank has probability $1/L$ of being such a closest rank, since a cut must occur immediately toward the middle. Thus the expected sum of block maxima is
$$
W+(T-W)/L\le p.
$$
Use a qualifying offset. Within each block match consecutive ranks, saturating the smaller side by regularity on both sides of the inclusion graph and Hall's theorem. The matchings combine into chains. Unimodality makes the chain count exactly the block maximum, by subtracting the sum of successive minima from the sum of rank sizes. Split if necessary to reach $p$. Each chain uses at most $L\le 2T/p+1$ ranks and has product at most $(n+1)2^{L-1}$. This proves the claimed orders.

## Scope and replay

[Tomon](https://www.sciencedirect.com/science/article/pii/S0195669815000487) gives a maximum length bound for unimodal normalized matching posets, restated as [Theorem 13](https://arxiv.org/pdf/1509.07346#page=11). [Sudakov, Tomon and Wagner](https://arxiv.org/pdf/1911.09533) study uniformity of lengths for most chains and discuss prescribed lengths in Section 4. Here we bound the product of one plus each rank increment on **every** chain because one overlong reading sets the tick requirement. We make no priority claim.

~~~text
python -B lab/detent_width.py
python -B lab/test_detent_width.py
~~~

`witness(13, 7)` returns the actual mask chains for use with [the additive meter code](../../lab/detents.py). `jump_partition` and `block_partition` construct the general designs on small instances. Tests check jump partitions through twelve labels and every larger reading count through eight. Generating full mask partitions is exponential. The estimates concern score resolution in the ideal trial model. They give no tolerance guarantee for the fixed geometry or performance on hardware. The general results are mathematical arguments, with finite computer checks and no Lean verification here.
