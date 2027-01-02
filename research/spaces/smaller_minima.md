# Thirteen settings and three outcomes

The [fifteen-setting example](forced_minima.md) can lose both outside starts $w,q$ and still force $m$ below $n$ in every interval-preserving plane. In this smaller order **deleting any nonempty set of settings restores the possibility of keeping all remaining minimal settings incomparable**. This includes settings newly exposed as minimal by a deletion.

The need for a third budget survives two particular deletions. Over all nonempty induced suborders the exact worst cases are as follows.

| Independent budgets needed for arbitrary diagrams | Number of subsets | Which subsets |
|---:|---:|---|
| 1 | 1,319 | Disjoint unions of chains |
| 2 | 6,869 | All other subsets except the three below |
| 3 | 3 | The full order, the order without $a$, the order without $b$ |

Each of the three lower bounds uses at most three isolated outcomes per setting. In particular a challenge can admit a plane keeping its starts incomparable and still require three budgets for its solution maps. The two tests measure different requirements.

## A smaller marker game

Use the [budget convention](bare_diagrams.md#what-the-puzzle-must-reproduce). One mechanism has fixed travel charges. Increasing the limits includes the earlier plays amongst the later plays. We require specific maps on components for prescribed increases and allow other comparisons. A marker is observable through the component of the solution. The cost to minimize is the number of independent limits. Use these immediate increases and their composites.

| Setting | Receives from | Outcome rule |
|---|---|---|
| $l,r$ | Start | Choose blank, inner mark or outer mark |
| $m,n$ | Start | Each has one outcome |
| $W,Q$ | $l,r$ respectively | Retain just the outer bit |
| $a,b$ | $l,r$ respectively | Retain just the inner bit |
| $L$ | $a,n$ | Preserve the inner bit from $a$. Give $n$ a third outcome |
| $R$ | $b,n$ | Preserve the inner bit from $b$. Give $n$ a third outcome |
| $U,V$ | $W,m$ and $Q,m$ respectively | Keep the outer bit. The $m$ arrival sets it to false |
| $H$ | $W,L,R,Q$ | Forget the bits and keep just the start $l,n,r$ |

The extra bit at $L,R$ matters. Even after removing $w,q$, maps to $L$ and $W$ now distinguish different pairs of marks from $l$. Every route from a fixed start to $H$ gives that same start. This checks all paths with alternative factorizations.

Read both lists in increasing rank order.

~~~text
l W m U a n L r b R Q H V
r Q m V b n R l a L W H U
~~~

Of their 31 common strict comparisons, 25 are prescribed and the other six go from $m$ to $a,n,b,L,R,H$. These new arrows preserve every old interval because none enters the old future of $m$. By the [pointed theorem](bare_diagrams.md#exact-worst-case-for-pointed-inputs) two budgets suffice with compatible reference outcomes. At least two are needed in the worst case since $l,n$ are incomparable below $H$.

Adding a third rank equal to 1 at $m,U,V$ and 0 elsewhere removes all six extra comparisons. This works on every induced suborder too. The [positive travel construction](bare_diagrams.md#proof-and-realization-with-positive-prices) realizes the resulting diagrams. For the full discrete game the [gate compiler](../../lab/filtration.py) gives 29 controls besides the rail. This is a mathematical mechanism with ideal reversible constraints. It has no hardware validation.

## Why even one missing intermediate can still cost three

An induced suborder retains all old comparisons between surviving settings. In particular, deleting $a$ retains $l<L$ and its original map. The argument below covers the full order and either single deletion of $a$ or $b$.

If two settings have a common higher setting, ordering them would require their images there to be nested. With a common lower setting, ordering them would require every pair merged at the earlier setting to remain merged at the later one. These are necessary conditions on components. In the proof every pair excluded by these tests is also an old incomparable pair sharing a bound, so **the same exclusions hold in every interval-preserving layout**.

The starts $l,n,r$ have distinct singleton images at $H$. They must be pairwise incomparable. In a plane, $l,n$ must be consecutive in first-coordinate order. If $r$ lay between them it would be below $L$ in both coordinates, but its image at $H$ is missing from $L$. The argument at $R$ gives adjacency of $n,r$. Swapping axes if necessary, the first coordinates therefore increase along $l,n,r$ and the second decrease. Write subscripts for coordinates.

Since $W$ is above $l$, its second coordinate exceeds $n_2$. Its image at $H$ excludes $n$, so $W_1<n_1\le L_1$. From $l$, $W$ keeps the outer bit and $L$ keeps the inner bit. Neither can precede the other. Hence $W_2>L_2$. This gives $U_2>L_2$ and the two different bits again force $U_1<L_1$. If $a$ is present, $U_2>L_2\ge a_2$ gives $U_1<a_1$ by the same bit test. Also $a_1<n_1$ since $a_2\ge l_2>n_2$ and the images of $a,n$ at $H$ are disjoint.

Reflecting the argument gives the following inequalities.

$$
m_1\le U_1<L_1,\qquad m_2\le V_2<R_2,
$$
$$
U_1<a_1<n_1\ \text{when }a\text{ remains},\qquad
V_2<b_2<n_2\ \text{when }b\text{ remains}.
$$

* **Both present.** These inequalities force $m$ below $n,a,b$, hence also below $L,R,H$. But the maps to $H$ through $a$ and $n$ would send the single outcome at $m$ to different origins.
* **Only $b$ present.** We have $L_2\ge n_2>b_2$. The images of $L,b$ at $H$ are disjoint, forcing $L_1<b_1$. Thus $m$ lies below both $L$ and $b$, again impossible.
* **Only $a$ present.** Reflect the preceding case. The conflicting destinations are $a$ and $R$.

In the full order this proves forced comparability of the two starts $m,n$ even for interval-preserving planes considered without the game. The particular marker game proves the stronger obstruction to *any* two-budget realization of its component maps.

## Checking every deletion

Run `python -B lab/test_smaller_minima.py` from the repository root. The [checker](../../lab/test_smaller_minima.py) closes each list under transitivity. Whenever a forbidden arrow points forward in one list, it must point backward in the other. The search branches both ways on every unresolved pair and discards cycles. Ties can be refined by any old linear extension, removing only optional comparisons.

For the full order, excluding the 74 directed comparisons between incomparable pairs sharing a bound leaves just the displayed lists and their swap. For the game, the image and merging tests prohibit 66 directed comparisons. The 72 surviving ordered pairs of lists all force the contradictory destinations. After either deletion, 52 such exclusions leave 168 ordered pairs, each with a conflict.

The search also finds an interval-preserving plane keeping the minima incomparable for each of the 8,190 nonempty proper subsets. It recomputes the minima and checks the open intervals after each deletion. The result proves minimality under restriction of this order. The global minimum number of stages remains open.

For the budget count, the [one-limit characterization](bare_diagrams.md#all-orders-of-height-at-most-two) identifies the disjoint unions of chains. For every one of the 8,188 subsets outside the three hard cases the checker finds a plane satisfying the [constant-map test](partial_forks.md#when-constant-maps-fit-together). Each added arrow receives a tag indicating the original minimum or other lower stage supplying its constant vertex. The checker verifies the tag at every composition, independently of the sizes of the solution spaces.

This last check suffices even for inputs with empty stages. Restrict to the nonempty stages, which form an upward closed subset. None of the three hard sets can appear inside an easy subset. Indeed any strict superset of either hard twelve-stage set is the full set. Use the certificate for the surviving subset, then prepend a common linear extension of the empty stages. All maps out of them are unique. If every stage is empty, one limit below the first attainable price suffices.

These finite checks and the separate mathematical argument establish the counts for this order. They make no claim of historical priority or of a proof in Lean.
