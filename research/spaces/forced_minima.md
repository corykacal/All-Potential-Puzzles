# Two budgets can force the starting settings into order

Does every order with a two-limit [pointed realization](bare_diagrams.md#exact-worst-case-for-pointed-inputs) admit a two-coordinate layout keeping its minimal settings incomparable? **No.** The following fifteen settings force a comparison between two starts in every interval-preserving plane. In fact all six extra arrows of the plane are forced.

This tests a hypothesis of the [three-limit bound](fork_bound.md#a-sharp-three-limit-bound). The example still needs at most three independent travel limits for arbitrary solution diagrams, and a game with at most five outcomes per setting requires all three. The gap here is one.

## The fifteen settings

The six starts are $w,l,m,n,r,q$. The capital letters label settings distinct from the lower-case ones. The required order $P$ consists of the following increases and their transitive consequences.

| Arrival | Immediate predecessors |
|---|---|
| $W$ | $w,l$ |
| $a$ | $l$ |
| $L$ | $a,n$ |
| $b$ | $r$ |
| $R$ | $b,n$ |
| $Q$ | $r,q$ |
| $H$ | $W,L,R,Q$ |
| $U$ | $W,m$ |
| $V$ | $Q,m$ |

At $H$, the four settings $W,L,R,Q$ collect adjacent pairs of starts in the list $w,l,n,r,q$. The sixth start $m$ has two exits to $U,V$ and no prescribed route to $H$.

Use the [unmarked diagram model](bare_diagrams.md#what-the-puzzle-must-reproduce). Each setting carries a space of successful plays, and budget increases act by prescribed maps up to natural equivalence. Additional comparisons are permitted. The cost to minimize is the number of independently adjustable upper limits on fixed travel charges. A layout is interval-preserving when any setting between the endpoints of a prescribed increase already belongs to that interval in $P$.

Read the following two lists from least to greatest. Use the two positions of each setting as its ranks.

~~~text
w l W m U a n L r b R q Q H V
q r Q m V b n R l a L w W H U
~~~

Intersect the lists. The only extra comparisons are

$$
m\longrightarrow a,b,n,L,R,H.
$$

Indeed the intersection has 37 strict pairs, of which 31 are prescribed. No old interval changes. The source $m$ is minimal, the six destinations form an upward closed set and none of them belongs to the old future of $m$. Thus every pointed diagram fits in two limits. Some require two because $w$ and $l$ have a common upper bound and are incomparable.

## Why every plane forces the same six increases

To force the six arrows it suffices to keep incomparable pairs with an old common upper or lower bound incomparable. This is necessary for interval preservation. For example ordering two incomparable starts below $H$ inserts one into the other's old interval to $H$.

In any such plane the five starts below $H$ are pairwise incomparable. Their first coordinates are all distinct and the second coordinates are in reverse order. Each pair collected by $W,L,R,Q$ must be adjacent in the first coordinate. Otherwise the intermediate start would lie below the collector in both coordinates. That start and collector share the upper bound $H$ and are required to remain incomparable.

The four adjacencies force the path order $w,l,n,r,q$ or its reverse. Swap the axes if necessary to put this list in increasing first-coordinate order. Write subscripts 1 and 2 for the coordinates.

The stage $a$ is above $l$ and incomparable with $w,n$ because all lie below $H$. Hence

$$
a_1\ge l_1>w_1,\quad a_2<w_2,\qquad
a_2\ge l_2>n_2,\quad a_1<n_1.
$$

Now $U_2\ge w_2>a_2$. The settings $a,U$ are incomparable and have common lower bound $l$. It follows that $U_1<a_1$. Therefore

$$
m_1\le U_1<a_1<n_1.
$$

The reflected argument gives $m_2\le V_2<b_2<n_2$. Indeed $b_2\ge r_2>q_2$ forces $b_1<q_1$, while $b_1\ge r_1>n_1$ forces $b_2<n_2$. Then $V_1\ge q_1>b_1$ forces $V_2<b_2$ by the common lower bound $r$.

Thus $m$ is strictly below $n$ on both axes. It is also strictly below $a,b$ since $a_2>n_2$ and $b_1>n_1$. Transitivity adds $L,R,H$. All six comparisons are unavoidable, even in layouts allowing coordinate ties.

This argument deals with any replacement of the two lists. The failure of the minimal antichain condition is intrinsic to the order.

## Three limits and a choice of what to keep

Add a third rank equal to two on $m,U,V$ and one elsewhere. Every old arrow survives. All six extra arrows disappear. Thus $P$ itself has dimension three, and the [positive-price construction](bare_diagrams.md#proof-and-realization-with-positive-prices) covers all finite simplicial diagrams, including empty stages. The ranks specify resource limits after scaling. The proof assumes reversible timed motions with fixed charges on the visible controls.

There is also a useful variant. In every interval-preserving plane the sets of minimal ancestors of $a,n,b$ are $\{l,m\},\{m,n\},\{m,r\}$. Every other candidate minimum below one of these stages already shares the upper bound $H$ with that stage, excluding any further ancestors. No single order makes all three pairs consecutive, since $m$ can have at most two neighbors. So even the [consecutive condition](fork_bound.md#a-construction-in-any-dimension) fails for every interval-preserving plane on this order.

Nevertheless the local rule works when all stages have a solution. Number the starts in first-coordinate order $w,l,m,n,r,q$ and give stage $x$ the rank seven minus the index of its earliest prescribed starting ancestor. This keeps exactly the three extra arrows from $m$ to $a,L,H$. The destinations form a chain. Select a vertex at $l$ and map $m$ constantly to its images at these three stages. These assignments commute because the old maps carry each chosen image to the next. In particular a working third budget may allow some of the unsolicited comparisons.

## A game with at most five outcomes per stage

Here is a diagram of finite sets that forces all three limits without demanding interval preservation in the input. Treat each outcome as a separate component. The player starts with an origin and, at $l$ and $r$, a marker. An increase can erase a marker or an origin. Once erased it cannot be recovered.

* At $w,n,q,m$ there is one outcome each. At $l,r$ choose a blank or one of two marks called inner and outer.
* At $a$ an arrival from $l$ remembers whether its mark was inner. At $W$ an arrival from $l$ remembers whether its mark was outer. The arrival from $w$ at $W$ has its own third outcome. Use the reflected rules for $b,Q$ with starts $r,q$.
* At $L$ keep only the origin $l$ or $n$. At $R$ keep only $r$ or $n$. At $H$ keep only the origin, one of $w,l,n,r,q$. The two routes from $l$ give the same origin at $H$, as do the two routes from $r$ and those from $n$.
* At $U$ keep a single bit, true only on the $l$ arrival with its outer mark at $W$. Arrivals from $w$ or $m$ give false. At $V$ do the same with $r$ and $Q$.

These rules define commuting maps on the prescribed order. They force the comparisons used in the proof above.

1. The five starts have distinct singleton images at $H$. Each collector has exactly the two indicated origins there. A nonincident start and collector have disjoint images, as do $a$ and either $w$ or $n$, and $b$ and either $q$ or $n$. Any comparison between such a pair would force one image into the other. Thus every common-upper exclusion used above holds.
2. At $l$ the blank and outer mark merge at $a$ but separate at $U$. The blank and inner mark merge at $U$ but separate at $a$. Neither threshold can lie below the other, since a merged pair cannot separate under a further increase. The same argument excludes comparability of $b,V$.

Consequently the outcome at $m$ would have to reach $L$ through both $a$ and $n$. Their images at $L$ are disjoint. This contradicts the commuting maps induced on components by any pair of budget limits. With the three-rank layout the conflicting comparisons are absent, establishing the exact minimum.

## Independent replay

Run `python -B lab/test_forced_minima.py`. The [order search](../../lab/test_forced_minima.py) leaves just two ordered pairs of axes, related by swapping them, after the 112 directed exclusions from common bounds. Using only the 100 exclusions derived from the game maps leaves 32 pairs. All force the six comparisons. The checker verifies every allowed transfer on the 33-control boards for both choices of the third rank.

This example rules out a general proof based on rearranging two ranks until the original minimal settings are incomparable. It leaves open whether any order with pointed worst case two can force four limits. No minimality in the number of settings, historical priority or hardware validation is claimed.
