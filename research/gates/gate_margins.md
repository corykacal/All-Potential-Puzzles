# How much simultaneous leakage can a gate allow?

For the two eighteen-handle [lap puzzles](../spaces/filtration.md#the-lap-challenge) the winding distinction survives the following changes **at the same time**.

* Permit the total raised amount in the gate to lie between 0.96 and 1.04.
* For each forbidden pair, choose any fixed limit between zero and 0.05. The lower handle of the two must stay at or below that limit whenever the gate is engaged.
* Let each linear handle price differ from its stated value by up to 0.02, independently in either direction. Keep the measured rail price of two.
* Test at total budgets 8.06 and 10.06.

The spaces and the map between them retain the stated homotopy types. These are dimensionless model bounds. A printed slot clearance has no specified relation to the height limits. The theorem needs every state satisfying the listed inequalities to be physically available, with no unintended state beyond them.

## Precise error model

Start from the [compiled gate](../spaces/filtration.md). Keep the nonnegative handles, the reversible rail and the same variation charge. At all rail positions permit sums up to $1+\sigma$, with $0\le\sigma<1$. On $1<q<2$ also require sum at least $L=1-\sigma$, and for each incomparable pair impose $\min(z_i,z_k)\le\delta_{ik}$. Each $\delta_{ik}\in[0,\delta]$ is fixed. The outer region is convex. Each price is $c_{ij}=1+g_{ij}+\eta_{ij}$, where $g_i$ is the integer grade of handle $i$ and $|\eta_{ij}|\le\rho<1$.

At integer threshold $b$ set $A_j=1+b_j+\epsilon$ with $\epsilon\ge\rho$. Test at limits $3P_j+2A_j$. Pick $\tau_i$ at least the maximum incident pair limit, zero for handles with no exclusions. The [calculator](../../lab/gate_margins.py) uses the uniform upper bound for all handles with at least one exclusion.

## Three sufficient checks

1. $L>\sum_i\tau_i$.
2. For every axis $j$ on which some grade exceeds $b_j$,
   $$
   (2+b_j-\rho)L-\sum_i\max(0,1+b_j-g_{ij})\tau_i>A_j.
   $$
3. For at least one axis $j$,
   $$
   P_j+L(1+\min_i g_{ij}-\rho)> A_j.
   $$

The third check gives the rail theorem's strict bound on backward travel. Each allowed gate setting has price at least $L(1+\min_i g_{ij}-\rho)$ on that axis. Thus the whole affordable path space still reduces to the affordable gate labels by the same continuous cut.

For the first two checks call $z_i>\tau_i$ large. Large handles form a nonempty chain. If its first grade fails the threshold in coordinate $j$, every large handle has $g_{ij}\ge b_j+1$. All handles below that price floor are small. Pricing the total mass at $2+b_j-\rho$ and subtracting their possible discounts gives the left side of check two as a lower bound. This contradicts affordability. Some large handle therefore has grade at most $b$.

Keep the values $(z_i-\tau_i)_+$ on nominally affordable handles $g_i\le b$ and zero elsewhere. Divide by their sum. This gives a continuous map into the ideal lower complex. Every ideal point meets the perturbed limits by $\epsilon\ge\rho$. Straight interpolation to the computed point respects all limits. Indeed on every forbidden pair a handle at or below the pair limit moves toward zero. Both the sum bounds and the price inequalities are convex. On the ideal subcomplex this homotopy stays in the original face. Hence its inclusion is an equivalence. The inclusion maps commute with increasing limits even though the inverse need not do so, and the winding maps survive. Compare [Cavazza et al., Theorem 3.3](https://amsacta.unibo.it/id/eprint/3205/1/phom-vec-preprint.pdf#page=9) on interpolation for vector-valued filtrations. Here the order on large handles prevents a mixture of incomparable high grades from simulating a low one.

## Where the guarantee can fail

Two mutually forbidden, equally cheap handles with sum one meet for the first time at $(1/2,1/2)$ when $\delta=1/2$. At exactly this value the entire segment is available. The first check fails at equality and two components become one.

For the second check use a cheap handle of price one and an incompatible one of price two, with sum one and limit $1/4$. The expensive branch first becomes affordable at $A=7/4$, realized by $(1/4,3/4)$. An isolated component appears at equality. This is an abstract graded pair, attainable for example with a new disjoint vertex at a later grade. For the rail check a cheapest setting held throughout $0\to2\to1\to3$ can cost exactly the threshold for an entire backward traverse. Failure of the cut test alone does not prove the topology changed.

Run the two commands as one pipeline.

~~~text
python -B lab/filtration.py --turns ++ --show model | python -B lab/gate_margins.py
~~~

For either lap word the margin on check one is $3/50$. At the lower level the price margin is $677/2500$, and at the higher level there are no grades left to exclude. Both rail margins are positive. [Checks](../../lab/test_gate_margins.py) include the two equality cases and a small simultaneous-price grid. Failure of a sufficient inequality requires further analysis. No physical tolerances have been measured.
