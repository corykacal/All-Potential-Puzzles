# Designing the range of an invisible rail price

A measuring device reports the minimum bill for each named sequence of crossings. One number stays hidden. How much does a unit of travel on the rail itself cost? We may change the number of sliders, the shape of each rectangular opening and every slider price, provided **every reduced route still costs the same**.

**Four openings suffice to prescribe any interval $[L,U]$ or $[L,U)$ with $0<L<U$.** The examples use six sliders and congruent unit cubes. Even a competing design with unlimited sliders and arbitrary positive widths cannot go outside the prescribed interval. With three or fewer openings a range containing two different prices must extend down to zero, which itself is excluded. A single price is already possible with two openings.

## The inverse problem

Use the [box model](../observation/box_readings.md#exact-calibration-theorem) with one meter. All closed boxes are pairwise disjoint and exclude the all-zero reset. The outer room allows free adjustment inside a large box containing the openings and reset. The rail price $P$ and each slider price are strictly positive. A bill sums prices times coordinate variation, including the two resets and all rail motion. Measure the minimum for a named odd reduced word. We concern ourselves with the table of all such minima, equivalently the labelled [components of timed plays](../gates/convex_words.md#reduction-to-the-convex-table) at every budget. We distinguish two design classes.

* **Pins allowed.** An interval may have zero length.
* **Positive widths.** Every interval in every opening must have positive length. No fixed lower tolerance is prescribed.

Assume the readings come from a box model or use the finite probes to ask whether any such model fits them. The [learner](../observation/box_readings.md#unknown-rail-price) takes exactly $k(k+3)2^{k-3}$ measurements for $k\ge2$. Use zero as the accounting rate to recover its coefficients. For a rival outside this model, an agreement on probes need not extend to [later crossings](../gates/long_returns.md#no-uniform-trial-length).

## All compatible rail prices

For a threshold on a slider, write $H$ for the labels forced above, $F$ for the labels allowing either side, and take all other labels to be low. Keep only charged patterns, those with nonempty $H$. The [subset inversion](../travel/return_prior.md#recovering-the-threshold-data) turns the fitted coefficients into symmetric matrices $M^F(0)$ indexed by labels outside $F$. Each entry counts bands with this **exact** free set whose high set contains both indices, weighted by twice their length times the slider price.

To price the rail at $P$ we must have

$$
 M^F(P)=M^F(0)\quad(F\ne\varnothing),\qquad
 M^\varnothing(P)=M^\varnothing(0)-P(2J+I).
$$

Here $J$ is all ones. The [rail shift identity](positive_width.md#why-a-different-rail-price-cannot-remove-this-gap) changes only empty-middle coefficients. It subtracts $3P$ on diagonals and $2P$ elsewhere, so the subset inversion changes only the empty-free block. For each $F$ solve

$$
 M^F(P)=\sum_H \lambda_{H,F}\,1_H1_H^{\mathsf T},\qquad \lambda_{H,F}\ge0.
$$

For every candidate we still require $P>0$ and

$$
 T(a)>3P,\qquad T(ababa)-T(aba)>2P\quad(a\ne b).
$$

The first inequality tests reset exclusion. The second tests disjointness. On inserting a second alternating pair only a high-versus-low band contributes extra slider travel. The total of those weights is exactly the sum of $M^F_{aa}+M^F_{bb}-2M^F_{ab}$ over free sets disjoint from both labels, computed at $P$. A positive term certifies a strict gap on some coordinate. Mere contact of two closed intervals creates no gap.

**With pins** every high set disjoint from its free set is permitted. Give each charged band its own slider. If there is a fit, every smaller positive rail price also fits because $2J+I$ is the sum of two all-high generators and every singleton generator. Thus the range has form $(0,U)$ or $(0,U]$.

**With positive widths** the following finite elimination gives an exact test. The set of possible prices, when nonempty, is a bounded closed interval intersected with the strict inequalities above. A positive lower endpoint is always attained and a singleton is possible.

1. For each **nonempty** free set, find every generator that can have positive weight in some decomposition of its matrix. Test by linear programming. Average one witnessing solution per such generator to make all these weights positive together. A matrix with no decomposition rejects the data.
2. Form the [directed graph of threshold patterns](positive_width.md#which-patterns-can-occur-on-a-slider) on these generators. Start at nodes with no low letters. Move forward in the order high, free, low without jumping directly from high to low in any coordinate. Delete unreachable nodes, repeat the linear tests on the surviving generators, and continue until stable.
3. For the empty free set allow exactly the all-high generator and the high sets occurring among the survivors. Minimize and maximize $P\ge0$ with the displayed empty-block equation and these nonnegative coefficients. Intersect the resulting closed interval with the strict tests.

**Why the elimination is exact.** In a real slider sequence, erase every empty-free node. When such a node is reached from a predecessor, its high set equals the predecessor's high set. Erasing it cannot create a jump from high to low. An initial all-high node can also be erased because its successor has no low letters. Consequently a real nonempty-free node always survives both tests. Conversely at stability the averaged witnesses realize every retained positive weight simultaneously. An empty-free band other than all-high requires a predecessor with the same high set. Any retained node with that high set can serve, by changing its free letters to low. Thus every positive node has a legal path from a start. Split its weight over the paths as in the [construction](positive_width.md#which-patterns-can-occur-on-a-slider) to realize the whole table with positive lengths.

There are finitely many patterns and every nonterminal round deletes at least one. Every weight is bounded by a diagonal and so is the rail price up to a factor of three. Before the strict tests the final feasible set is a compact polytope. Its projection onto $P$ is closed and convex. Only zero and upper bounds are removed by the strict tests.

## Four openings program both endpoints

Choose $0<L\le U$. For the closed interval use $V>U$. To exclude the upper endpoint use $V=U$ and require $L<U$. Label the openings $a,b,c,d$. Take six sliders priced at one half per unit, one per row below. Fix any target rail price $P$ in the desired interval.

| High set $H$ | Gap weight $g_H$ |
|---|---:|
| $abcd$ | $2(U-P)$ |
| $bcd$ | $P-L$ |
| $a$ | $V-P$ |
| $bc$ | $V-P$ |
| $bd$ | $V-P$ |
| $cd$ | $V-P$ |

On the first slider all four labels use $[g_H,g_H+1]$. On each other slider, labels in $H$ use $[1+g_H,2+g_H]$ and the rest use $[0,1]$. These are four translated unit cubes in six dimensions. Every label avoids reset and every pair is separated because $V-P>0$. Each proper set contributes one band of weight one with its complement free and one of weight $g_H$ with nobody free. The first slider gives only the all-high weight.

**All prices in the interval give the same readings.** The nonempty-free matrices are constant. As $P$ increases by one, the empty-free matrix changes by $-(2J+I)$. To check, a diagonal at $a$ changes by $-2-1$ and each other diagonal by $-2+1-2$. An off-diagonal containing $a$ changes by $-2$ and any other by $-2+1-1$. Hence the observed coefficients at accounting rate zero are unchanged.

**No other price works.** Each nonempty-free matrix has rank one with a prescribed high indicator, so its support is forced. No extra empty-free high set can occur with positive widths. The six remaining weights are unique. The $ab$ entry gives the all-high weight. Subtract it from the $aa$ entry to get the singleton. In the remaining three-label block after subtracting the common weight, the sum of entries $bc,bd$ minus the diagonal $bb$ gives the $bcd$ weight. The other three follow from the off-diagonals. Nonnegativity forces $L\le P\le U$. At $P=U=V$ the labels $b,c,d$ have no separating band. If $V>U$ they retain one. This proves both endpoint claims.

For example, take $L=1,U=3$. For $V=3$ the route $a,b,c,d,c$ costs 28 at every compatible price. For $V=4$ it costs 34. The first design excludes three and the second includes it. These are two distinct tables.

## Why three openings cannot do this

Let $E$ denote the allowed empty-free high sets after elimination, including the full label set. If two distinct prices work then subtracting the matrix equations shows that $2J+I$ lies in the **linear span** of the corresponding generators. For up to three labels this implies membership in their nonnegative cone.

For one label the assertion is immediate. For two labels the off-diagonal fixes the common coefficient at two and the singleton coefficients at one. For three labels write $t$ for the weight of the full set in a signed representation. Each pair weight must be $2-t$, and each singleton weight $t-1$. Every forbidden pair forces $t=2$. Every forbidden singleton forces $t=1$. A signed representation precludes both restrictions at once. Choose the required value or any $t$ between one and two when unrestricted. This gives a nonnegative representation supported on $E$.

Thus any price decrease down to an arbitrarily small positive price can be absorbed by adding a nonnegative multiple of $2J+I$ to the empty-free matrix. All strict clearance tests improve. The four-label family is minimal for a **nontrivial** positive lower endpoint. The [two-label singleton](rail_pairs.md#examples-and-endpoint-traps) is consistent with this result.

## Reproduction and scope

Run the [solver](../../lab/rail_range.py) from the repository root. The command line takes the five bills $A,B,ABA,BAB,ABABA$. Use the Python function for any number of labels.

~~~console
python -B lab/rail_range.py 11 15 23 25 31 --at 3
python -B lab/rail_range.py 5 7 9 10 12
python -B lab/rail_range.py 5 7 9 10 12 --allow-points --at 1/2
python -B lab/test_rail_range.py
~~~

~~~python
from lab.rail_range import infer
from lab.box_readings import travel

fit = infer(5, lambda w: 15 if len(w) == 1 else 3*len(w)+13)
assert str(fit) == "[1, 3)"
boxes = fit.realize(2)
assert travel((0, 1, 2, 3, 4), boxes, rail=2) == 28
~~~

Supply exact integers or fractions. The [tests](../../lab/test_rail_range.py) cover both upper endpoint types, a pinned relaxation, a singleton, inconsistent tables, the four-opening family, a five-opening alternative, and reconstruction from 24 independently priced layouts. One three-label case allows a strict gap in both directions for each pair yet still forces one rail price. Testing pairs separately misses the joint support constraint.

The algorithm gives a witness, with no minimization of handle count. The search has exponentially many potential patterns. It uses the same rational [linear programming routine](../../lab/convex_words.py) as the convex word solver. The [two-label Lean result](rail_pairs.md#what-lean-checks) covers band arithmetic for that case. The general inverse theorem here is a mathematical proof with finite tests. Measurement noise, printed hardware and historical priority remain open.
