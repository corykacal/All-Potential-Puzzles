# One housing for an entire network of challenges

Start with stations that represent different ways to win. At a new setting some solutions can deform continuously into each other. The player may also gain a loop of solutions. How many limits must the machine test, including the ones nobody adjusts?

For a square and a menu of diagonals, these are counts from two constructions.

| Menu | Requests | Adjustable | Earlier permanent | New permanent | New stages | New convex cells |
|---|---:|---:|---:|---:|---:|---:|
| Square and one diagonal | 13 | 3 | 381 | 2 | 19 | 380 |
| Square and both diagonals | 15 | 4 | 526 | 2 | 22 | 528 |

Both designs preserve the requested mergers. The [earlier construction](../spaces/flat_orders.md#reproduce) realizes discrete component sets up to homotopy equivalence. Here we keep the **graph of open links** up to homotopy equivalence, so a cycle of open links gives a cycle in the solution space. Agreement of connected components, including their maps, is the common experiment. The adjustable counts are minimal for that experiment. We give an upper bound on the permanent count.

## The network theorem

Use $n\ge1$ persistent stations and $m$ links between distinct stations. Parallel links are permitted. Assign each link an activation tuple in $r\ge1$ ordered coordinates. At query $g$ include exactly those links whose tuple is coordinatewise at most $g$. Use a finite list of queries.

One [stable three-dimensional housing](../spaces/stable_diagrams.md) suffices, with

* $n+3m$ stages,
* $r$ grade comparisons and $1+\max(0,3-r)$ fixed projection comparisons,
* one further fixed horizontal travel comparison.

There are **$\max(5,r+2)$ total readings**. All limits have strictly positive margins on this housing. Use timed translations with pauses and reversals, fixed endpoints, boundary contact and the uniform topology. Either a point or the prescribed rigid piece in fixed orientation works. The affordable path diagram is naturally homotopy equivalent to the graph diagram at the listed queries.

**Replace each link by four segments.** Number the stations. For link $e$ with $u<v$ take the path
$$
u\;-\;a_{eu}\;-\;b_e\;-\;a_{ev}\;-\;v .
$$
Treat stations and the middle points $b_e$ as one class, and the arms $a_{et}$ as a second class. All pairs of a station or middle point with its adjacent arm must be affordable except the switch $b_e,a_{ev}$. That pair must pass exactly when the link is open. When it fails, each of the two remaining branches is attached to one station. No isolated intermediate solution remains.

**Order the first class.** Use the following orders from low charge to high. Only the first is always fixed.

1. All middle points followed by all stations in increasing order.
2. Stations in descending order, inserting each $b_e$ immediately after its higher endpoint $v$, breaking ties by link number.
3. All stations followed by all middle points in increasing link order.
4. All stations followed by all middle points in decreasing link order.

If more are needed repeat order 3. Use orders 2 through $r+1$ for the grade comparisons.

For the arm $a_{et}$, any unrelated station $w>t$ is above both neighbors in order 1. Any unrelated station $w<t$ is above both in order 2 since $v\ge t$. Any other middle point is above both in order 3 or 4. Importantly, **every grade order places $b_e$ above both its own endpoints**. We can place an adjustable threshold on the pair involving that middle point while the arm always stays attached to its station.

## The integer charges

In each coordinate rank all activation and query values starting at one. Let $R$ be the largest rank, $L=R+1$, $D=4(n+m+1)L$. Score first-class items by $L$ times their one-based position in the order. Add $D/2$ on the first row only. Write $w(t)$ for that score.

On every row charge arm $a_{et}$ the amount
$$
D-\max(w(t),w(b_e))-R+z .
$$
Use $z=0$ except in a grade row when $t=v$, in which case $z$ is the rank of the link's activation in that coordinate. Set the row allowance to $D$ on fixed rows and $D-R+s$ on grade rows, where $s$ is the query rank.

Every score is positive and every singleton fits. Every pair within the first class fails the first row. Every pair of arms fails the second because both arms there cost more than $D/2$. Every unrelated cross pair fails on a witnessing order above since the score gap $L$ exceeds $R$. Every unswitched incidence fits. At $a_{ev}$ the station is cheaper than $b_e$ by at least $L$ on each grade row. Its own attachment therefore fits even at minimum query rank. The switch itself fits exactly when $z\le s$ on every grade row. No triple can fit because two of its members belong to the same class.

Divide all scores by $D$ and add half a tick to the normalized allowances. The [stable row conversion](../spaces/incidence_limits.md#the-physical-comparison) now tolerates actual travel errors strictly below $1/D$. The graph obtained by retaining just the open subdivided paths and all stations is included naturally at every query. At each query the remaining branches retract to their roots, so this inclusion is an objectwise homotopy equivalence. We need no consistent choices of branch retractions. The natural inclusions and the stable comparison prove the theorem.

## Which diagrams does this cover?

**A monotone table of partitions of the same stations.** For each station pair add a link at each minimal query where the pair belongs to a common part. Parallel copies allow incomparable first appearances. At a query the endpoints of all active links belong to common parts, and every pair in the same part has an active link. Thus the component partition is exact. For a [menu of graph flats](../spaces/flat_orders.md#from-a-menu-of-mergers-to-a-lattice), use instead one link per original edge with the tuple of its singleton flat. It is active exactly on the flats containing it. A minimal flat embedding gives the sharp adjustable count.

**Finite sets with births.** Suppose some components must appear with no predecessor. More generally, take an arbitrary commuting diagram of finite sets on the same kind of grades. Then $r+5$ total readings suffice to realize its component maps. This version uses the following graph filtration.

* Create a station $(g,a)$ for every element $a$ of the set at grade $g$, born there.
* For each cover $g<h$ and each $a$ join $(g,a)$ to $(h,f_{gh}(a))$ by an edge born at $h$.

At query $b$ every visible station $(g,a)$ connects to $(b,f_{gb}(a))$ by a saturated chain of grades. Every visible edge preserves this image by commutativity. Consequently the components are in bijection with the target set at $b$, naturally under increases. This comparison is on components. Cycles in the graph can occur even if the target set is a singleton.

Apply [two subdivisions](../spaces/incidence_limits.md#why-two-subdivisions-help) to the graph of all stations and edges. Give each vertex of the second subdivision the birth of the largest original face in its chain. At each query the eligible complex is exactly the second subdivision of the visible graph. Four permanent rows suffice for incidence, one additional stable reading sets the horizontal cost and $r$ rows impose the [birth grades](../spaces/incidence_limits.md#the-graded-construction) using height two. Fewer rows suffice for graphs without edges. The completely empty case uses the stable dummy stage.

## Checks

~~~text
python -B lab/merger_slots.py 4 3 6 12 9 5
python -B lab/merger_slots.py 4 3 6 12 9 5 10
python -B lab/test_merger_slots.py
~~~

The [constructor](../../lab/merger_slots.py) accepts graph edges as two-bit masks in the examples. The direct API accepts arbitrary links and queries without computing a flat embedding. The optional exact order search is factorial when the rank test fails. The two examples tolerate errors strictly below $1/280$ and $1/352$ respectively.

The [tests](../../lab/test_merger_slots.py) recover every affordable pair in both menus, all 64 simple graphs on four stations at selected grades, and parallel links in up to five coordinates. They check that no extra components occur. They compare actual projected motion bills with the intended decisions at both extremes of a 99.9 percent error challenge on a one-link network. They recover component maps for a square, a birth followed by a merger and an all-empty diagram.

These results combine the binary order argument and subdivision constructions. The graph-to-motion comparison is a mathematical proof outside Lean. The earlier formal work checks the binary order criterion. The margin applies to travel limits with fixed geometry. Neither human tests nor physical tolerances have been measured.
