# Removing the shared solution can require a third budget

There is a twelve-stage puzzle specification with the following sharp distinction.

| Input requirement | Worst-case number of independently adjustable travel limits |
|---|---:|
| One chosen solution at each stage, preserved under every prescribed increase | 2 |
| Arbitrary diagrams, even with just one to four isolated solutions per nonempty stage | 3 |

Every stage in the example forcing three limits has a solution. The obstruction is that two ways of increasing the budget would have to carry one solution to **disjoint sets of outcomes** at the same final setting.

Use the conventions of [unmarked diagrams](bare_diagrams.md#what-the-puzzle-must-reproduce). One fixed mechanism has fixed cost functions. The adjustable quantities are upper bounds on those costs. Extra comparisons between settings are allowed. The lower bound works for arbitrary costs, and the [realization theorem](bare_diagrams.md#proof-and-realization-with-positive-prices) gives the upper bounds with positive prices for reversible motion. The counts concern budget axes, independently of the number of moving controls.

## Twelve settings

Draw three bottom settings at the corners of a triangle. For each unordered pair of corners make a top setting over that pair. On each of the six corner-to-top arrows insert its own middle setting. Write $y_{iH}$ on the arrow from corner $i$ to incident top $H$. The strict comparisons are exactly

$$
i<y_{iH}<H,\qquad i<H.
$$

This is the [standard example](https://trotter.math.gatech.edu/papers/100.pdf#page=2) $S_3$ with all six arrows subdivided once. The total of twelve settings is three bottoms, six middles and three tops.

**Three limits always suffice.** Use the three unit vectors $e_i$ for the bottom settings. For the top $H$ over $i,j$ use $e_i+e_j$. For $y_{iH}$ use $e_i+\tfrac12 e_j$. Coordinatewise comparison gives exactly the displayed order. In particular the two middle settings under a given top are incomparable. The realization theorem converts these ranks into an actual diagram of affordable plays.

## Why two limits suffice with compatible reference solutions

Name the corners $\ell,x,r$. Let $D$ be over $\ell,x$, $E$ over $x,r$ and $T$ over $\ell,r$. These names are arbitrary for the upper bound. Use these two-coordinate ranks.

| Bottom | Rank | Top | Rank | Middle | Rank | Middle | Rank |
|---|---|---|---|---|---|---|---|
| $\ell$ | $(1,7)$ | $D$ | $(4,14)$ | $y_{\ell D}$ | $(2,12)$ | $y_{xD}$ | $(7/2,5)$ |
| $x$ | $(3,3)$ | $T$ | $(10,10)$ | $y_{\ell T}$ | $(6,8)$ | $y_{rT}$ | $(8,6)$ |
| $r$ | $(7,1)$ | $E$ | $(14,4)$ | $y_{xE}$ | $(5,7/2)$ | $y_{rE}$ | $(12,2)$ |

The only new comparisons are the nine arrows

$$
\{x,y_{xD},y_{xE}\}\ \longrightarrow\ \{T,y_{\ell T},y_{rT}\},
$$

one for each choice of endpoints. No old interval gains an intermediate point. For instance the only old bottom below any new arrow's source is $x$, and the only old top above its destination is $T$. There was no old comparison $x<T$. All 30 old intervals, including the singleton intervals, are unchanged.

Extend a pointed diagram by mapping every new arrow constantly to the chosen destination vertex. No composite using a new arrow can be an old arrow. Since every old map preserves the chosen vertices, the extended diagram commutes. This is exactly the [interval criterion](bare_diagrams.md#exact-worst-case-for-pointed-inputs). One limit cannot suffice in the worst case because two incomparable corners have a common upper bound. A pointed discrete example puts a distinct permanent token at each corner in addition to a common basepoint. Each incident top retains both corner tokens, so the images from the corners cannot contain each other.

## A game with at most four outcomes per setting

For a setting $p$, a solution is a pair $(i,h)$.

* Its corner of origin $i$ must satisfy $i\le p$.
* Its marker $h$ is blank or is a top setting with $p\le h$.

When the budget increases along a prescribed arrow, keep the origin. Keep a nonblank marker exactly while its top is still reachable, erasing it permanently otherwise. These are maps of finite discrete sets. They compose because a lost top cannot become reachable again farther up the order.

| Setting | Origins | Marker choices per origin | Solutions |
|---|---:|---:|---:|
| Bottom | 1 | 3 | 3 |
| Middle | 1 | 2 | 2 |
| Top | 2 | 2 | 4 |

For example the solutions at $\ell$ have markers blank, $D$ and $T$. On the way to $D$ the first and third merge. On the way to $T$ the first and second merge. At $T$, solutions coming through $y_{\ell T}$ retain origin $\ell$, while those coming through $y_{rT}$ retain origin $r$. The two images have empty intersection.

The witness has no compatible choice of a solution at every stage. Its two corner maps into any one top already have disjoint images. In a physical realization it is the **components** of the play spaces that carry these outcome names. The comparison through natural homotopy equivalences transports the diagram of components by bijections.

Run `python -B lab/fork_gap.py --show model` from the project root to generate the [three-axis mechanism description](../../lab/fork_gap.py). The [independent checks](../../lab/test_fork_gap.py) test the finite diagram and the order obstruction. The rank table above is for the pointed upper bound, so it cannot serve as the settings for this game.

## Why every two-axis attempt fails

At any unintended threshold comparison the corresponding spaces of plays include into one another. Therefore an intended map must factor on components through every intermediate threshold. Two consequences force strict coordinate inequalities.

1. At a common top, two stages associated to different single origins have disjoint nonempty images. Neither stage can have thresholds below the other. This applies to distinct corners, and to a middle setting and the other corner of its top.
2. From a common corner, a stage retaining only the first of its nonblank markers and a stage retaining only the second must likewise be incomparable. In either direction a pair already merged would have to separate. This applies to two distinct tops, and to a middle setting and the other top incident to its corner.

Assume two coordinates suffice. The corners are pairwise incomparable by the first test. Sort and **name them afresh** so

$$
\ell_1<x_1<r_1,\qquad r_2<x_2<\ell_2.
$$

Here subscripts denote threshold coordinates and $D,E,T$ refer to these newly named pairs. No tie-breaking is needed because incomparable vectors in the plane are strictly reversed. We first force the order of the tops.

* Put $a=y_{\ell D}$. Since $a_2\ge\ell_2>x_2$ and $a$ is incomparable with $x$, we have $a_1<x_1$. Therefore $a_1<x_1<r_1\le T_1$. The second test makes $a$ incomparable with $T$, so $D_2\ge a_2>T_2$. Since $D,T$ are incomparable, $D_1<T_1$.
* Put $b=y_{rE}$. Now $b_1\ge r_1>x_1$, forcing $b_2<x_2<\ell_2\le T_2$. Incomparability with $T$ implies $E_1\ge b_1>T_1$, hence $E_2<T_2$.

Consider $c=y_{\ell T}$. Its second coordinate satisfies $c_2\le T_2<D_2$. Since $c$ and $D$ are incomparable, $c_1>D_1\ge x_1$. Also $c_2\ge\ell_2>x_2$. Hence $x$ lies strictly below $c$ in both coordinates.

Likewise $d=y_{rT}$ has $d_1\le T_1<E_1$ and is incomparable with $E$, so $d_2>E_2\ge x_2$. Also $d_1\ge r_1>x_1$. The thresholds force both routes

$$
x\longrightarrow y_{\ell T}\longrightarrow T,\qquad
x\longrightarrow y_{rT}\longrightarrow T .
$$

Choose any successful play at $x$. At $T$ its component must lie in both prescribed images, whose origins differ. This is impossible. The contradiction applies to *every* two-coordinate choice, independent of the costs and mechanism. Together with the three-coordinate realization it proves the strict gap.

## An independent order search

The [test](../../lab/test_fork_gap.py) derives both single-arrow exclusions from the maps, then tries every possible first-coordinate order with corners named in increasing order. Ties within each coordinate can be refined by an old linear extension. Refinement retains every required comparison and only removes optional ones.

For each of the 42,256 first orders, take the prescribed relations on the second coordinate. Whenever the first order puts a forbidden source before its target, force the opposite order on the second coordinate. Close transitively. Just **two** first orders avoid a cycle. In both, every choice of second order forces a common source into both sides of a fork with disjoint images. Thus checking one optional comparison at a time would miss the last obstruction.

For a constructive check, run `python -B lab/fork_gap.py` and repeat with `--pointed`. The generated boards have 33 and 45 controls respectively. The test recovers the components from the allowed pairs and travel prices at every setting, then checks every inclusion against the prescribed maps. With the extra reference choice, two limits are also necessary for this particular board specification. The two corner images at a common top each contain a private origin absent from the other.

## What Lean checks

[ForkGap.lean](../../proofs/ForkGap.lean) derives the two-axis contradiction from the marker rules for a commuting system on any two totally preordered scales. It checks the three-coordinate order, the two-coordinate table, preservation of the old intervals, the constant extension for pointed set maps and composition of the marker maps. Run [the dependency check](../../lab/check_station.py) to audit these conclusions. Transport from continuous solution components to the finite codes and realization by the priced mechanism use the mathematical arguments above.

The [chain classification](partial_forks.md) extends this example to any number of intermediate settings on each of the six increases.

## What the example establishes

For this order the pointed minimum $r(P)$ is two and the unpointed worst case is three. The distinction already occurs with a fixed number of disconnected outcomes per stage. Subdivision matters here. With no middle settings the [height-two theorem](bare_diagrams.md#all-orders-of-height-at-most-two) gives two even without chosen solutions. The argument does not claim twelve settings or four outcomes are globally minimal.
