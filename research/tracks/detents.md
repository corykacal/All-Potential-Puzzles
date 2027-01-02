# How coarse can the controls be?

Consider one solid that selects all 167 downward closed patterns on four labels. [Six adjustable readings](../spaces/face_meters.md) are necessary. **Four positions and a span of eight ticks per reading suffice to attain six.** Reduce either allowance by one, even with unlimited capacity in the other, and six no longer suffice.

The same question on five labels has an exact answer too. Ten readings, five positions and a span of seventeen ticks work together. This note gives a certificate that a proposed set of limits is possible, a lower bound independent of the geometry, and an exact search for small cases.

## The finite precision question

Use the [named trial requirement](../spaces/face_meters.md#what-must-be-preserved) on $n\ge1$ labels. In each adjustable reading subtract its fixed baseline and use its own tick unit. On trial $F$ require a score
$$
s(F)=\sum_{i\in F}a_i,\qquad a_i\text{ nonnegative integers},\qquad \sum_i a_i\le Q.
$$
The reading passes when $s(F)$ is at most the selected nonnegative threshold. At most $k$ different thresholds are available for that reading across **all** challenges. The positions can be unevenly spaced. The scale of any given meter is fixed. Other paths can have intermediate readings.

We count the adjustable readings. We do not bound the geometric precision needed to enforce the fixed rules. In particular the solid still uses two exact axis caps. A tick is a unit of excess travel above a known baseline. This is a mathematical limit on dynamic range.

## The product test

Partition all nonempty subsets into strictly nested chains $F_1\subset\cdots\subset F_t$. Let $F_0=\varnothing$ and $d_i=|F_i\setminus F_{i-1}|$. Require on each chain
$$
\boxed{t+1\le k,\qquad \prod_{i=1}^t(1+d_i)\le Q+1.}
$$
**The minimum number of readings equals the minimum number of chains in such a partition.** For integer $Q$ and $k$ this is feasible exactly when $Q\ge n$ and $k\ge2$.

**Necessity.** For each nonempty $F$ request all sets except the supersets of $F$. Assign $F$ to one reading that fails on trial $F$. The reading has to pass every set missing any label of $F$. For every $h\in F$ this gives
$$
s(F)>s([n]\setminus\{h\}),\qquad a_h>\sum_{\ell\notin F}a_\ell.
$$
The empty comparison uses the nonnegative threshold. Two incomparable assigned sets are impossible because each would have to score higher than the other. Thus the assigned sets form a chain. Its exclusion settings strictly increase, since each later one admits the previous trial. An additional position admits the full simplex.

Each label in block $i$ must outweigh the entire sum in the later blocks. If $T_i$ denotes the sum from block $i$ through the last block, then $T_{t+1}=0$ and
$$
1+T_i\ge (1+d_i)(1+T_{i+1}).
$$
Multiplying gives the claimed product. The chain containing the full set alone forces $Q\ge n$.

**Sufficiency.** Work backwards. Assign each label of block $i$ precisely $1+T_{i+1}$ ticks. Give labels outside $F_t$ zero. The span is exactly the product minus one. Each label of $F_i$ outweighs everything outside $F_i$. Thus a setting of $s(F_i)-1$ excludes exactly the supersets of $F_i$. Use this setting at the first absent member of the chain, or $s(F_t)$ if none is absent. Together the readings admit exactly the requested trials. Singleton chains show feasibility at $Q=n$ with two positions.

For the [weighted slots](../spaces/face_meters.md#weighted-slots) divide the row and its selected threshold by the row's maximum weight $m$. A tick is now $2/m$ in projected travel. The construction preserves the entire diagram of affordable motion spaces up to natural homotopy equivalence. It includes a realization by a solid translating piece. The lower bound needed only the prescribed trials.

## Uniqueness and Lean verification

The minimum-span row for a fixed chain is unique. In the backwards construction each assigned weight is a lower bound on that label in every feasible row, by induction on the later blocks. The weights outside the last member are at least zero. Equality of the total therefore forces equality everywhere. In this least row an omitted label of the newest block can be replaced by every outside label for a net loss of exactly one tick. Thus an integer threshold separating a given prefix from all sets missing it is forced to be one less than the prefix score. The all-pass threshold can be larger if the apparatus allows it.

[MeterProduct.lean](../../proofs/MeterProduct.lean) proves comparability of exclusions, the two bounds and their simultaneous attainment for each chain of nonempty blocks on distinct labels, uniqueness, the forced thresholds and the four- and five-label full-set chains. Its program theorem selects positions for downward closed requests given covering chains. Run `python -B lab/check_station.py` for the dependency audit. [DetentTheorem.lean](../../proofs/DetentTheorem.lean) proves the product test for all readings together, the condition $Q\ge n$ and $k\ge2$, and the two exact limits in the next section. The search, its table for smaller limits, physical slots and continuous topology are outside Lean.

## Two sharp examples

A chain containing the full set can be expensive. If we attain the middle binomial count, **every** chain must meet **each** level having that many faces. The following two constraints then apply.

| Labels | Chains | Forced sizes on the chain ending at the full set | Required span | Minimum positions from total size |
|---:|---:|---|---:|---:|
| 4 | 6 | 2, 4 | $3\cdot3-1=8$ | $1+\lceil15/6\rceil=4$ |
| 5 | 10 | 2, 3, 5 | $3\cdot2\cdot3-1=17$ | $1+\lceil31/10\rceil=5$ |

Inserting another set can only increase the product because $(1+a)(1+b)>1+a+b$ for positive increments. Here are attaining partitions. Each decimal mask names the set of its occupied binary places. Parentheses group the masks assigned to one reading.

~~~text
4 labels    (3 15) (2 6 14) (1 9 13) (8 10 11) (4 5 7) (12)
5 labels    (3 7 31) (2 6 14 30) (1 5 13 29) (16 17 19 27) (4 20 21 23)
            (8 9 11 15) (12 28) (10 26) (24 25) (18 22)
~~~

For example the row for $(3,15)$ is $(3,3,1,1)$. Threshold 5 bans every set containing both first labels. Threshold 7 bans only the full set. Threshold 8 passes every trial. No other positions are needed on that row.

## Exact search

The [solver](../../lab/detents.py) first partitions a multiset of face **sizes** into feasible sequences. Ignoring containment gives a lower bound. Then select a largest remaining face, enumerate every eligible sequence of sizes ending there, and try every nested selection of actual faces of those sizes ending at that face. Discard branches whose remaining size bound exceeds the remaining row count. The highest face must belong to one of the enumerated chains, so the first feasible count is optimal. Ties use ascending binary masks for subfaces and the largest mask to start a chain.

For four labels the two restrictions have different effects.

| Positions per reading | Span 4 | Span 5–6 | Span 7 | Span at least 8 |
|---|---:|---:|---:|---:|
| 2 | 15 | 15 | 15 | 15 |
| 3 | 11 | 8 | 8 | 8 |
| 4 or more | 11 | 8 | 7 | 6 |

~~~text
python -B lab/detents.py 4 4 8 3 6 12 9
python -B lab/detents.py 5 5 17
python -B lab/test_detents.py
~~~

The [independent tests](../../lab/test_detents.py) enumerate nonnegative integer vectors up to total $2^n-1$, including 3,876 vectors on four labels. They test which exclusions the actual scores can separate, solve the resulting set cover without the chain formula and compare optima for every feasible finite range through four labels. No chain needs more than $n+1$ positions or a span above $2^n-1$. The tests also check the five-label cutoffs and replay all 167 four-label challenges through the actual projected travel calculations. The search is exponential. A direct six-label sweep was stopped before completion. [Rank certificates and matching](../spaces/detent_width.md) subsequently resolved the minimum-width cases through fifteen labels. No hardware measurements are claimed.

## Which part comes from earlier work?

With the span restriction removed the abstract partition rule is [Trotter's 1975 extension of Dilworth's theorem, Theorem 7](https://trotter.math.gatech.edu/papers/8.pdf#page=5) applied to the lattice of ideals. The fixed trial sets force an order embedding when settings are monotone. Even if the chosen settings were unordered, taking the least available position admitting all required trials in each coordinate preserves every necessary exclusion and gives monotone settings.

[Oren and coauthors, Lemma 6.1](https://arxiv.org/pdf/1408.0442#page=12) treat the binary order of subset sums with superincreasing weights. [Gupte, Proposition 1](https://optimization-online.org/wp-content/uploads/2012/12/3701.pdf#page=3) relates bounded integer digits to lexicographic order. Here the digits count the labels taken from successive blocks. Their ranges give the exact cost of sharing a physical travel reading across several exclusions. [Sudakov, Tomon and Wagner](https://arxiv.org/pdf/1911.09533#page=2) study near-uniform lengths in Boolean chain partitions. The sizes of the jumps also matter for this problem. We have not established priority for the combined criterion.

A next question is whether the relaxed partition of sizes always lifts to a partition of actual subsets for this product restriction. The search does not assume that it does.
