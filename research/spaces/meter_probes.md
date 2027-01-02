# Learning every budget from one dial

Can one adjustable price dial reveal which pairs of travel limits permit a solution? The dial assigns relative weight $t$ to meter A and $1-t$ to B. An experiment returns only the **minimum** weighted bill. The player never sees the optimizing motions or the separate bills.

For a fixed crossing sequence in a rational polyhedral gate, adaptive experiments can certify every budget after finitely many readings. There is **no uniform bound** even for one fixed triangular opening and two meters with unknown positive prices. This differs from the [five-crossing challenge](../observation/box_readings.md). Here the word stays fixed and we change the prices.

## A missed corner

Use rail price one on both meters. Cross once through the triangle with vertices $(1,0),(0,1),(1,1)$ in two slider coordinates. Both handles start and finish at zero. Outside the gate use the unit square. A charges $(R+1,2)$ per unit on the sliders and B charges $(1,2)$, with $R>1$. The projection onto the feasible budgets has two extreme lower corners

$$
(5+2R,5),\qquad (7,7).
$$

Indeed the crossing at $(x,y)$ has a straight realization with bills $3+2((R+1)x+2y)$ and $3+2(x+2y)$. The upper-right vertex is dominated. Every intermediate point on the lower edge of the triangle gives the corresponding interpolation. Hence
$$
 f_R(t)=\min(5+2Rt,7).
$$

Two versions with $R=16$ and $R=32$ agree on all seventeen dial settings $0,1/16,\ldots,1$. At $1/32$ the readings are **6 and 7**. With the separate limits $(37,5)$ the first design permits a crossing and the second does not.

**No uniform adaptive query bound.** Assume a deterministic procedure always succeeds in at most $N$ queries. Answer five at zero and seven at every positive setting until it stops or reaches $N$. Every finite transcript is consistent with infinitely many integer $R$, by taking $R$ larger than the reciprocal of every positive queried value. Thus the procedure must stop on this transcript. Two distinct consistent values have different corners. No one answer can be correct for both. This argument allows exact adaptive real queries and unknown arbitrarily large price ratios. It gives no computational lower bound if the actual prices are supplied.

## What linear prices recover in a passage network

Consider the [convex passage theorem](../gates/convex_words.md#a-network-of-sliding-passages) for finitely many meters. Use **reduced edge words** as observations, distinguishing every passage. Fix one legal word $w$. The crossing choices form a compact convex product $X_w$ and the bill $c_j(x)$ for straight travel between successive choices is continuous and convex on this product. All successful timed plays with the word have exactly the upward budget profile

$$
 U_w=\{b:\exists x\in X_w,\ c_j(x)\le b_j\text{ for every }j\}.
$$

This set is closed by compactness and convex by interpolating witnesses. Thus the [general linear price test](../background/universal.md#how-much-information-does-the-experiment-need) recovers the entire profile here. Normalize weights to the simplex $\lambda\ge0,\sum_j\lambda_j=1$. The function $f_w(\lambda)=\min_x\lambda\cdot c(x)$ is continuous, since all bills on $X_w$ are bounded. It suffices to know it on rational weights by density. An impossible word has value infinity throughout.

**Consequently equality of all these scalar readings for each named reduced word is equivalent to equality of the labelled component diagrams at all budgets.** Each feasible word gives one contractible component compatible across increases of budgets. At each budget the projection to word labels is a homotopy equivalence and commutes with inclusion. The conclusion uses the same names across devices. Hiding the words and pricing only the cheapest successful play can lose whole components.

## A terminating value-only experiment

Fix a word. With rational polytopes, rational prices and polyhedral norms with rational descriptions, the scalar optimum is the minimum of finitely many rational affine functions on the simplex. Indeed introduce auxiliary bounds on each norm, cap them by valid rational upper bounds on the compact choice product, and minimize the linear objective over the resulting fixed polytope. For each weight at least one vertex is optimal. No knowledge of the vertices is needed below.

1. Enumerate full-dimensional simplices of rational weights within the price simplex. Query the vertices and their barycenter. If the barycenter reading equals the average, retain the affine interpolant.
2. Take the pointwise minimum of all retained interpolants. Partition the price simplex into the polyhedral cells where each interpolant attains this minimum. Once at least one interpolant is known, check the oracle at every cell vertex.
3. Stop when every vertex agrees. Otherwise continue enumeration. With one meter there is a single reading.

**Soundness.** The optimum is concave. Over a queried simplex its difference from the interpolant is nonnegative and concave. If zero at an interior point, it must vanish everywhere there, since a positive value could be mixed with another point to reach that interior point. The interpolant is then an upper bound on the whole domain by concavity along segments into the simplex. So the current envelope is an upper bound. Agreement at cell vertices gives the opposite inequality throughout each cell by concavity.

**Termination.** Each full-dimensional affine region contains a rational simplex with interior. Eventually every such piece has been found. Pieces active only on boundaries are unnecessary by continuity. All queried cell vertices are rational. For exact oracles this gives a finite certificate for a single word, without an a priori bound on the number of facets. It gives no bound on the number of different words needed for [sloping openings](../gates/long_returns.md#no-uniform-trial-length).

## A faster two-meter experiment

The [two-meter routine](../../lab/meter_probes.py) bisects only intervals whose midpoint fails the average test. Sort retained slopes in decreasing order. Since every retained line agrees with the optimum on an open interval, it is active somewhere on the current upper envelope. Checking endpoints and the intersections of adjacent retained lines suffices. The returned pairs are the extrapolated values of each active line at one and zero. Their convex hull plus the nonnegative quadrant is the budget profile.

Let $s$ be the number of distinct active lines with intervals of positive length and $h$ the shortest such length. By level $d=\lceil\log_2(2/h)\rceil$ every active interval contains a whole dyadic cell. Any such cell was visited or was covered by an earlier certified interval. At each earlier level at most $s-1$ cells contain an interior change of slope, and each split requires two new midpoints. Counting each possible pair intersection once, the number of distinct readings is at most

$$
3+2d(s-1)+\binom{s}{2}.
$$

~~~console
python -B lab/meter_probes.py 16
python -B lab/meter_probes.py 32
python -B lab/test_meter_probes.py
~~~

The two examples need 11 and 13 readings with this routine. The [tests](../../lab/test_meter_probes.py) compare the triangle to direct linear optimization, check recovery and the query bound on 160 finite sets of bills, and verify that a depth limit can stop without claiming a certificate. If the polyhedral assumption is uncertain, supply a finite depth limit. The routine assumes honest exact concave data.

## Related methods and scope

[Audet and Hare, Theorem 3.3](https://arxiv.org/pdf/1609.02928#page=10) give planar reconstruction bounds for a polyhedral subdifferential from directional derivatives. Their oracle allows directions around the plane. A physical price dial has only nonnegative weights, so that bound does not contradict the triangle example. [Bökler et al.](https://arxiv.org/pdf/1610.07204#page=12) describe enumerating extreme outcomes via weighted objectives. Here we only observe the scalar optimum and must infer its affine pieces.

The results are mathematical arguments and exact finite computations. They assume no travel speed constraints, no price noise and no hidden changes in the mechanism between trials. Neither formal verification of this inference procedure nor physical trials nor historical priority are claimed.
