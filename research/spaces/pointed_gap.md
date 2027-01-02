# Twelve stages can force comparable starts

**The smallest order with an interval-preserving plane but no such plane separating its minima has between ten and twelve stages.** An enumeration gives the lower bound. The upper bound comes from deleting one intermediate stage in the [thirteen-stage order](smaller_minima.md) and changing just one comparison among the survivors. Deletion alone would fail.

On the new order the worst case for diagrams with compatible reference solutions is two budget axes. A game with at most five outcomes per stage requires three axes. The result leaves open whether a different order with pointed cost two could force four. The enumeration rules out that possibility through nine stages by the [one-extra-axis theorem](fork_bound.md).

## The twelve stages

In the [diagram model](bare_diagrams.md#what-the-puzzle-must-reproduce) increasing a vector of travel limits admits the earlier successful plays. We prescribe the resulting maps for some increases and minimize how many independent limits are needed. Other comparisons are allowed. An interval-preserving plane is an intersection of two linear orders that extends the required partial order $P$ without changing the interval of any old comparison. In particular two incomparable stages sharing an old upper or lower bound must stay incomparable. We use strict coordinate ranks throughout. Refining ties by one linear extension of $P$ removes only optional comparisons.

The four starts are $l,m,n,r$. Here are all immediate increases, listed at their destinations.

| Destination | Arrivals |
|---|---|
| $W,a$ | $l$ |
| $b,Q$ | $r$ |
| $R$ | $l,n,b$ |
| $H$ | $W,a,R,Q$ |
| $U$ | $W,m$ |
| $V$ | $Q,m$ |

Relative to the thirteen-stage order remove $L$ and add $l<R$. The latter keeps the start $l$ below $R$ while keeping its two later stages $W,a$ incomparable to $R$. That distinction replaces a whole stage.

~~~text
l W m U a n r b R Q H V
r Q m V b n l R a W H U
~~~

The two lists contain all 22 strict prescribed comparisons in common. They add precisely $m$ below $a,n,b,R,H$. No old interval can change since $m$ is minimal and the five destinations form an upward closed subset missing the old successors $U,V$ of $m$. This proves the two-axis upper bound for pointed inputs. One axis is impossible in the worst case since $l,n$ are incomparable below $H$. A third rank equal to one on $m,U,V$ and zero elsewhere removes all five extra comparisons. The [positive travel construction](bare_diagrams.md#proof-and-realization-with-positive-prices) therefore covers every diagram, including empty stages, on three axes.

## Why both coordinates force $m$ below $n$

Write subscripts 1 and 2 for the two ranks. The three stages $W,R,Q$ form an antichain below $H$. Interchange axes to make $W_1<Q_1$. Then

$$W_1<R_1<Q_1,\qquad W_2>R_2>Q_2.$$

Indeed $W$ cannot lie between $R,Q$ in first-coordinate order, since $r$ is below both and would be below $W$ as well. Equally $Q$ cannot lie between $W,R$ because of $l$. Both forbidden pairs share $H$.

We next locate the inner stages.

* Since $a$ and $R$ are incomparable, $a_1>R_1$ would put $a$ to the right of $r$. Also $a_2>Q_2$ since otherwise $l$ would be below $Q$ by $l_1<W_1<Q_1$ and $l_2<a_2$. Thus $a_1>R_1$ would put $r$ below $a$, impossible. Hence $a_1<R_1$ and $a_2>R_2>n_2$. Incomparability gives $a_1<n_1$.
* Since $n_1<R_1<Q_1$, incomparability with $Q$ gives $n_2>Q_2>r_2$. Thus $n_1<r_1<b_1$ and $b_2<n_2$ by incomparability of $n$ with $r,b$.

Now $U_2>W_2>R_2$, so incomparability of $U,R$ above $l$ gives $U_1<R_1<H_1$. Similarly $V_1>Q_1>R_1$ gives $V_2<R_2<H_2$ since $V,R$ share $r$. In an interval-preserving plane $U,V$ are each incomparable with $H$ by the same respective lower bounds. Hence $U_2>H_2$ and $V_1>H_1$. Comparing with $a$ above $l$ and $b$ above $r$ yields

$$m_1<U_1<a_1<n_1,\qquad m_2<V_2<b_2<n_2.$$

Thus $m$ lies below $n$ and also below $a,b$, forcing all five extra comparisons.

## A game without a reference solution

Give $l,r$ each a choice of three marks numbered $0,1,2$. Give $m,n$ one outcome each. A stage that keeps a bit has two possible outcomes. Each outcome is a separate component of the solution space. The following rules and their composites define all maps.

* At $W,Q$ keep whether the mark was 2. At $a,b$ keep whether it was 1.
* At $U,V$ retain the bit from $W,Q$ respectively and assign false to an arrival from $m$.
* At $R$ keep the origin. From $l$ also keep whether the mark was 0, and from $r$ retain the bit through $b$. The origin $n$ needs no bit. This gives five outcomes.
* At $H$ keep just the origin $l,r,n$. Every route from one of those starts gives the same result.

The first part of the geometry still holds for **any** two-axis realization of these maps. Distinct singleton origins at $H$ exclude comparisons between stages representing different single origins. To exclude comparisons with $R$, note that $R$ reaches all three origins at $H$, while $W,a,Q$ each reach just one. None of these three stages can precede $R$ either. The bit it retains merges a pair of marks distinguished at $R$. The two different bit tests at $U,R$ on $l$ and at $V,R$ on $r$ likewise force incomparability in both directions. The same applies to $U,a$ and $V,b$. These tests use only components, hence survive the allowed equivalences of diagrams.

The difference is that $U$ or $V$ might now precede $H$. If $U$ precedes $H$, **both** its bits must go to origin $l$, since both are reached from $l$. So $n$ cannot precede $U$. As $U_2>R_2>n_2$, we still obtain $U_1<n_1$. Otherwise $U_1<H_1$ forces $U_2>H_2$, giving $U_1<a_1<n_1$ as before. Likewise, if $V$ precedes $H$ its bits must both go to $r$, so $n$ cannot precede $V$ and $V_2<n_2$. Otherwise $V_2<b_2<n_2$ as before.

In all cases $m$ precedes $n$. Thus its outcome must reach origin $n$ at $H$. But if $U$ precedes $H$ it reaches origin $l$ through $U$. Otherwise $m_1<a_1$ and $m_2<n_2<a_2$ give the same contradiction through $a$. This proves the three-axis lower bound without assuming the game itself forces interval preservation.

## Reproducing the bounds

Run the [checker](../../lab/test_pointed_gap.py) from the repository root.

~~~text
python -B lab/test_pointed_gap.py
python -B lab/test_pointed_gap.py --nine
~~~

On the full order, the 62 directed exclusions from shared bounds leave exactly the displayed pair of lists and its swap. For the game, 54 exclusions on images and merged marks leave 312 ordered pairs, all with a conflict at $H$. Every one of the 4,094 nonempty proper induced suborders has a plane separating its own minima. Those tests do not rely on the global census.

| Stages | Isomorphism classes | Have an interval-preserving plane | Have one separating minima |
|---:|---:|---:|---:|
| 8 | 16,999 | 15,573 | 15,573 |
| 9 | 183,231 | 147,626 | 147,626 |

The optional census reuses the [generator](../../lab/test_planar_minima.py) adding a maximal element over each downset and deduplicating by isomorphism. The totals agree with [Brinkmann and McKay, Table 1](https://users.cecs.anu.edu.au/~bdm/papers/posets.pdf#page=10). The eight-stage row also agrees with the earlier permutation-mask method. Any smaller failure could be padded with isolated stages, so the nine-stage row implies the lower bound.

For the extension search maintain two strict partial orders. Branch both ways on an undecided pair and close transitively. If a forbidden comparison occurs in one order, force its reverse in the other. Initial exclusions protect incomparable pairs with a common bound and, when requested, separate the minima. Each time a new $x<y$ enters both orders, forbid $y<z$ for every old $x<z$ and forbid $w<x$ for every old $w<y$. Each prohibition is necessary by interval preservation. They suffice because any spoiled interval contains an outsider whose incoming or outgoing comparison is new. The checker validates each returned pair by comparing intervals directly. The census is finite computational evidence, with no Lean proof or physical trial.
