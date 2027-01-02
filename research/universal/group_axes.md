# Nine travel readings for any finitely presented group

**Every finite group presentation has a three-dimensional motion experiment with nine fixed travel limits.** The successful motions form a path-connected space whose fundamental group is the presented group. Each generator has a marked loop of four legs. A word shrinks through successful motions exactly when it represents the identity.

In the [stable model](../spaces/stable_diagrams.md) a point or a specified fixed-orientation translating solid moves between fixed endpoints. Motions are continuous paths on $[0,1]$ with the uniform topology. Contact, waiting and reversal are legal. Read total variations of $x$ and $y-3jz$ for $j=1,\ldots,8$. Each limit has a positive independent tolerance. An eleven-reading alternative gives tolerances bounded below by the reciprocal of a linear function of input size.

The [earlier eleven-reading theorem](universal_layers.md) realizes every finite two-dimensional simplicial complex. Here we design a new cell structure for the group. For the commutator on two generators this cuts 648 stages to 48 and 48 marked legs to 16.

## Two stations and a ring inside each disk

Let $g$ be the number of generators, $l$ the number of nonempty relators and $s$ their total letter count. Ignore empty relators. Join two vertices $U,V$ by distinct parallel edges $c,e_0,e_1,\ldots,e_g$ oriented toward $V$. Attach a digon $H$ along $c e_0^{-1}$. Use $e_0$ as a spanning tree of the initial graph, with generator $x_i$ marked by $e_i e_0^{-1}$.

For every relator attach a disk along its marked walk prefixed by the out-and-back $cc^{-1}$. This redundant step gives two consecutive occurrences of an edge used nowhere else in this walk. Number the boundary steps from zero around the disk.

* Just inside the boundary put a private polygon with one vertex per step, named $A_1,B_1,\ldots,A_k,B_k$ in order. Its face is $D$. Join each private vertex to the start of its boundary step by a spoke. Thus the $A$ vertices join $U$ and the $B$ vertices join $V$.
* The quadrilateral $Q_i$ uses boundary step $i$, the next spoke, its polygon edge and its own spoke. The polygon has at least four sides.

Every individual closed cell embeds. In particular the two base vertices in each quadrilateral are distinct, even where consecutive boundary edges are identified. Parallel edges and repeated occurrences of a base edge across different quadrilaterals are allowed. This gives a regular CW complex. By [van Kampen and the presentation construction](https://math.uchicago.edu/~farb/algtop2023/Hatcher.pdf#page=31), $H$ kills the extra generator and the remaining disks impose precisely the requested relations.

Make one stage per vertex, edge and face. Allow exactly chains under incidence. Their complex is the subdivision of this regular cell complex. One can see it by splitting each edge at its center and coning every resulting boundary polygon to the center of its face, including the digon. See also [Hersh on regular CW face posets](https://pages.uoregon.edu/plhersh/after-poin.pdf#page=1).

The total number of private vertices is $L=2s+2l$. Each contributes one vertex, one spoke, one polygon edge and one quadrilateral. Counting also the centers and base cells gives
$$
N=g+5+4L+l=g+5+8s+9l .
$$

## Four tests from vertices

The first two tests use allowance four. Call the last private vertex $B_k$ of each ring special.

| Stage | First charge | Second charge |
| --- | ---: | ---: |
| $U$ | 4 | 0 |
| $V$ | 3 | 2 |
| Special vertex | 0 | 4 |
| Other vertex | 0 | 0 |
| Base edge or digon $H$ | 0 | 1 |
| Spoke at $U$ | 0 | 3 |
| Spoke at $V$ | 1 | 1 |
| Polygon edge or polygon face | 2 | 1 |
| Quadrilateral | 0 | 1 |

In the second column of charges override the table by charging **zero** to every edge or face containing a special vertex. In the first test a chain through $U$ has no further cost, a chain through $V$ adds at most one, and otherwise an edge and face together cost at most four. In the second a special vertex has no further cost. A chain through $V$ cannot use a spoke at $U$. Otherwise an edge and face together cost at most four. All chains pass.

These tests reject $U$ with every cell missing it and $V$ with every cell missing it. For $V$ against a spoke at $U$ use the second test. Each special vertex is also separated from every base edge, the digon and any edge or face *in its own disk* missing it.

For tests 3 and 4 put $U,V$ at score zero. Form a list of blocks, one per disk, each listing the path
$$
A_1,B_1,\ldots,B_{k-1},A_k.
$$
Score the concatenated list consecutively from zero. The omitted $B_k$ ties the first position of its own block. For test 4 reverse the blocks and their paths, again tying each special vertex with the first position of its own block.

A vertex from another disk beats all the corners of a private edge or face in one of the two orders. Each nonspecial private vertex scores above zero in at least one order, so beats the corners of every base cell. In its own disk an edge or quadrilateral meets the path in a singleton, a consecutive pair or the empty set. In the first two cases an outsider on the path beats that set in one direction, also beating the special vertex if present. In the empty case the outsider beats the special vertex in at least one direction since the path has distinct endpoints. The central polygon contains every local vertex. Together with the first two tests this covers every missing incidence.

Turn each of the two orders of maximum score $m$ into one test. Set
$$
R_j=2^{m-j+1}-2,\qquad d=2R_0+1.
$$
At allowance $d$, charge a vertex of score $j$ the amount $d-R_j$. Charge each edge and face half the residual $R_t$ of its highest corner score $t$. Two vertices fail. A chain passes since an incident vertex allows both upper charges. A higher-scoring outsider fails against a single upper cell since $R_t/2=R_{t+1}+1$ for $t<m$. Even two upper cells without a vertex fit.

For the eleven-reading version split orders 3 and 4 into one row for edges and one for faces. In a split row use $R_j=m-j$, charge the tested upper rank the full $R_t$ and the other rank zero. The same comparisons hold.

## Four tests from faces

Now every face missing an edge must outrank every face containing that edge in some order. Read each list from low to high.

1. List all quadrilaterals grouped by their base edge in the order $c,e_0,e_1,\ldots,e_g$. Insert $H$ between the $c$ and $e_0$ blocks. Append all polygon faces $D$.
2. Reverse the part before the polygon faces, leaving all polygon faces high.
3. Use disk blocks, each starting with its polygon face, followed by $Q_1,Q_2,\ldots,Q_{2k-1},Q_0$. Put $H$ above every block.
4. Reverse the blocks and each quadrilateral list, still putting each polygon face first in its own block and $H$ above all blocks.

For a base edge the incident faces are consecutive in the first list, including $H$ for either of its two edges. Every outsider wins in the first or second list. If no face contains the edge there is nothing to outrank.

For a private edge, $H$ and outsiders from other disks win by the last two orders. A polygon edge meets $D$ and one quadrilateral, so every other quadrilateral in that disk wins in one direction of the quadrilateral list. A spoke meets cyclically consecutive quadrilaterals. Its polygon face wins by order 1. Other quadrilaterals in the disk win by the last two orders unless the pair straddles the cut between $Q_0$ and $Q_1$. In that case the two incident quadrilaterals are precisely the two using $c$ in that disk. Every other local quadrilateral outranks both in order 1. This is the role of the added out-and-back.

Let $M=1+l+L$ be the number of faces. In each order give a face its position $t$ from $1$ to $M$. Let $m_e$ be the largest position of a face containing edge $e$, or zero if none. With $d=2M+1$ charge
$$
\text{face } A+t,\qquad \text{edge } d-A-m_e,\qquad \text{vertex }0.
$$
Use $A=M+1$ in the first order and zero in the others. With allowance $d$ the pair passes exactly when $t\le m_e$. The first order excludes two faces, the others exclude two edges. Together with the vertex rows this admits exactly all chains.

## From charges to marked loops

Divide each row by its allowance $d$ and move the normalized allowance to $1+1/(2d)$. The [stable comparison](../spaces/incidence_limits.md#the-physical-comparison) preserves the support complex under changes strictly smaller than $1/d$ in that travel reading and $1/2$ in the horizontal reading. In the eleven-reading version a common strict margin is
$$
1/\max(4,2M+1).
$$
Indeed the local tests have denominator four. The split rows have denominator $2m+1$ where $m=\max(0,L-l-1)$. For nine readings the two long orders can instead require denominator $2^{m+2}-3$.

The marked walk for a generator is $U,e_i,V,e_0,U$ in stage labels. Each leg varies the two incident settings linearly from $(1,0)$ to $(0,1)$, using the [canonical timed motion](loop_space.md#an-effective-loop-alphabet). This realizes the subdivided edge walk through a homotopy equivalence. Reverse the walk for an inverse. Thus the [fixed-device undecidability result](loop_space.md#the-undecidable-question) applies with nine readings.

One can also filter the presentation. Keep $U,V,c,e_0,H$ from the start. Give each generator edge its specified birth and every private cell of a disk the relator's birth, no earlier than all its letters. The same incidence tests restrict to each level. Appending [one row per grade coordinate](../spaces/incidence_limits.md#the-graded-construction) gives at most $9+r$ readings for $r$ coordinates, preserving the marked maps. For $r\ge1$ the [horizontal selector](../spaces/axis_births.md#making-the-horizontal-test-select-vertices) can absorb one for $8+r$. The code here builds the ungraded case. For relations appearing at different levels with all generators present throughout, use the [graded compiler](../../lab/universal_panel.py) and the [worked product example](universal_panel.md#verification-and-a-smaller-working-model).

## An exact count when the two jobs are separate

Keep these labels for $xyx^{-1}y^{-1}$ and require the exact chain complex of supports. Suppose one set of rows must reject every nonincident vertex and edge, and a disjoint set every nonincident edge and face. Then **eight support rows are necessary**, even with arbitrary real charges. This concerns assigned comparisons on these labels only.

Here is the test used twice below. Suppose some stages represent graph vertices and other stages represent graph edges. Each edge must pass in pairs with its two endpoints and be rejected in pairs with all other vertices by the assigned rows. In a rejecting row, subtracting the common charge of the edge shows the outsider strictly outweighs both endpoints. Order the vertices by each row, breaking ties arbitrarily. For a simple graph of minimum degree at least two these orders realize the incidence poset. Explicitly, give an edge the coordinatewise maximum of its endpoint positions. The separation property excludes every false vertex-to-edge comparison. To separate one vertex from another use an edge containing the latter but missing the former. This also distinguishes different edges and excludes edge-to-vertex comparisons. Thus the order dimension is at most the number of rows. By [Schnyder's planarity theorem](https://www.jgaa.info/index.php/jgaa/article/download/paper48/2922/2729#page=4), a nonplanar such graph needs at least four rows.

* For the first job take the ring and its spokes plus one edge $UV$. Retain four consecutive ring vertices $A_1,B_1,A_2,B_2$, deleting the other spokes and contracting the intervening ring path to one edge. This gives $K_{3,3}$ with parts $\{U,B_1,B_2\}$ and $\{V,A_1,A_2\}$.
* For the second job regard the quadrilaterals and polygon face as graph vertices. The spokes represent cycle edges between consecutive quadrilaterals, and the polygon edges join those vertices to the central face. The two generator edges each meet exactly two quadrilaterals, giving two chords. Their endpoints alternate because the defining word is a commutator. Contract the four intervening arcs of the cycle to single edges and discard duplicate spokes. This gives $K_5$.

These two nonplanar graphs prove the bound. Using a row for both jobs, changing the support labels or asking only for the same group takes the problem outside this argument.

## Reproduction and limits

~~~text
python -B lab/group_axes.py 2 --relation 1 2 -1 -2 --word 1 2 -1 -2
python -B lab/group_axes.py 2 --linear --relation 1 2 -1 -2 --word 1 2 -1 -2
python -B lab/test_group_axes.py
~~~

The [compiler](../../lab/group_axes.py) gives the following costs for the commutator. Both versions use 48 stages and the same 16 marked legs.

| Readings | Convex cells of the center region | Smallest strict travel margin |
| ---: | ---: | ---: |
| 9 | 1,496 | $1/1021$ |
| 11 | 1,736 | $1/25$ |

The [checks](../../lab/test_group_axes.py) compare every pair and incident triple with the cell structure, recover relator words from the private rings, check all single words of lengths one through three on two generators and include multiple disks and unused generators. They replay the marked legs and clip a sample motion against the actual center cells. These are mathematical and digital checks. No physical trial, Lean proof or priority claim is made.
