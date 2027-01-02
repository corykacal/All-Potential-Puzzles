# Three triangle trades select seven different scores

**Ten numbered switches plus G suffice for all seven possible nonorientable ranks at identical pair timing and integral homology.** Three independent binary choices give the exact score

$$r=1+x+2y+3z.$$

The [nine-label boards](plane_min.md#two-independent-trades-hide-four-different-products) give four scores. The ten-label construction answers the question of reaching five and shows that three binary choices suffice for the whole range. Separately, a single four-triangle exchange can change this score by **five** but never six among connected nonorientable boards of this size.

## The board and the two challenges

Use ten labels 0 through 9. Keep all eighteen triangles on the first line. Add one line from each of X, Y and Z. These are setup choices. Each change exchanges four triangles for four. The six optional lists are disjoint from one another and from the fixed triangles.

~~~
   019 056 067 123 134 147 159 167 168 248 257 268 279 369 378 379 469 489
X0 012 089 158 259
X1 018 029 125 589
Y0 038 047 345 578
Y1 034 078 358 457
Z0 023 045 246 356
Z1 024 035 236 456
~~~

**Gate challenge.** Begin with G alone. Finish with all numbers on and G off. Flip one switch at a time, minimizing moves. When G is on, the numbered set may be empty, a single, any pair or a listed triangle. When G is off any nonempty set works. Reverse a solution to reset.

There are 1,109 visible positions. Every shortest play flips all eleven switches exactly once. With one, two or three numbers before G there are respectively $10!$, $10!$ and $30\cdot3!\cdot7!$ plays, totaling **8,164,800**. Every pair appears in exactly two triangles, so each number appears in nine. Thus the counts of faces of each size containing any specified zero, one or two labels agree. By [inclusion-exclusion](face_trade.md#exactly-what-the-observations-recover), every histogram of the joint exact slots of G and up to two numbered labels agrees. Histograms are observed separately. Tracking three named numbers can expose a trade.

**Counter challenge.** A marking selects pairs so each listed triangle contains an even number of selected pairs. Put a red and a blue marking side by side. A triangle $a<b<c$ scores a hit if $ab$ is red and $bc$ is blue. Count hits modulo two. Find the most red and blue markings, $r$ of each, with odd hits for matching indices and even hits for every mismatched pair of indices. Erase to reset. This is the [pinched gate](../gates/pinched_gate.md) test.

| XYZ | 000 | 100 | 010 | 001 | 110 | 101 | 011 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum $r$ | 1 | 2 | 3 | 4 | 4 | 5 | 6 | 7 |

Run **python -B lab/test_ten_trades.py 110** for four actual pairs of optimal markings. Substitute any three bits. The [checker](../../lab/test_ten_trades.py) uses binary elimination on the triangle equations, setting the nine edges at 0 to zero by vertex coboundaries. It reduces the resulting hit matrix while tracking the red row operations and selecting blue pivot columns.

## Why the score is sharp

Let $L$ be the triangle complex. With simultaneous motion and pauses in the [cubical model](face_path_space.md), $|L|$ is the homotopy type of the space of monotone gate plays. The hit parity is the mod-two cup product evaluated on the sum of all triangles, a cycle because each edge occurs twice. The markings are cocycles. Independent changes of red and blue bases reduce the pairing to an identity block with zeros elsewhere, so its rank equals the maximum score.

Join triangles sharing an edge. Suppose this graph is connected. Each vertex link is a disjoint union of cycles on nine neighbors. Split each vertex into one copy per cycle, counting the **extra copies** $s$. The result is a connected closed surface. Identifying copies to recover the board adds $s$ circles up to homotopy, by the [interval argument](../gates/pinched_gate.md#which-spaces-the-counters-detect). Its surface Euler characteristic is $10+s-45+30=-5+s$. If nonorientable, the surface has $7-s$ crosscaps. In particular

$$
H_1(L;\mathbb Z)=\mathbb Z^6\oplus\mathbb Z/2,\qquad H_2(L;\mathbb Z)=0.
$$

By [mod-two Poincaré duality](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=259) the surface contributes a nonsingular pairing of rank $7-s$. The extra circles contribute zero. Hence $1\le r=7-s\le7$. Orientable resolved surfaces have different integral homology and at most four possible ranks, the even values from zero through six.

For the displayed board all thirty triangles communicate. Among fixed triangles the two components are the pair 019, 159 and the other sixteen. Each optional triangle touches the larger component. Either choice for X bridges the two components. To check nonorientability, orient each triangle in increasing order. Across a shared edge multiply the orientation sign by the negative product of its two induced boundary signs. On either of these cycles, including the return to the start, the multipliers have product $-1$.

~~~
X0 019 089 489 248 268 168 158 159
X1 018 019 159 589 489 248 268 168
~~~

For each label delete it from the triangles containing it and count cycles in the resulting edge list. The extra copies at the ten labels, in order, are

$$
((1-y)(1-z),\,0,\,2-x-z,\,y(1-z),\,1-z,\,1-y,\,0,\,1-y,\,0,\,0).
$$

For example at 2 the cycles have lengths $3+3+3$ when $x=z=0$, $3+6$ when exactly one is set, and 9 when both are set. Summing gives $s=6-x-2y-3z$. The checker verifies all link counts and independently solves and replays all eight counter challenges.

Three binary choices are necessary even for five different scores. Among affine rules on three bits covering precisely 1 through 7, the weights are forced up to reversal and permutation. Make all weights positive by reversing choices and sort them. They are integers summing to six. The first must be one, the second at most two. Two initial ones would leave a gap at three in the subset sums. This forces the weights 1, 2, 3.

**The two rank-four boards are distinct.** Both have one link of type $3+6$, two of type $4+5$ and seven full cycles. They even have the same homotopy type. But in 001 the three split vertices form the triangle 257, whereas in 110 they form the absent triangle 234. No relabeling identifies them.

## How far can one trade move the score?

For a jump of five, take the following thirty triangles and replace 123, 148, 247, 378 with 124, 138, 237, 478. The checker finds connected nonorientable boards with ranks two and seven.

~~~
012 019 023 034 045 056 067 078 089 123 134 148 157 159 167
168 246 247 258 259 268 279 356 357 369 378 389 458 469 479
~~~

Here is a finite proof excluding a jump of six. First, a nonempty pair-preserving trade uses at least six labels by [the foundation bound](face_trade_prior.md#the-design-problem-inside-the-timing-problem). Cancel common triangles. Each active label occurs at least twice per side, since occurrence once forces the same two partners. With four triangles per side there must be exactly six labels, each used twice. No pair repeats on one side, since its two triangles would then be forced on the other by the partners of either endpoint. Thus the covered graph is the complete graph on six labels minus a perfect matching. Every triangle takes one label from each matched pair. Pair balance forces the two parity classes of transversals, the Pasch trade.

A six-point jump would take rank seven to rank one after reversing the trade if needed. Initially all links are full cycles. Only six links change, each by reconnecting two disjoint edges. Each must split into two cycles. Choose one affected vertex as 0 and label its link cyclically $1,\ldots,9$. Up to rotation and reflection the two removed edges are $12$ and $ab$, with $a=4$ or $5$ and $b=a+1$. Indeed their shorter cyclic separation is at least three for two resulting cycles of length at least three, and at most four. The only reconnection splitting the link pairs 1 with $b$ and 2 with $a$.

Let $t$ be the opposite label matched to 0. The removed triangles must be $012,0ab,t1b,t2a$, the replacements $01b,02a,t12,tab$. Reflection $i\mapsto a+2-i$ modulo nine, with residues written 1 through 9, swaps the removed edges and preserves the trade pattern. This leaves six cases.

| $a$ | $t$ | Labeled completions | All ten links full before trade |
|---:|---:|---:|---:|
| 4 | 3 | 1,094 | 0 |
| 4 | 6 | 3,686 | 95 |
| 4 | 7 | 8,070 | 220 |
| 5 | 3 | 3,299 | 129 |
| 5 | 7 | 3,910 | 94 |
| 5 | 8 | 8,034 | 158 |

Fix the link of 0 and the removed triangles. Forbid the replacements. At each step choose an unfinished pair and branch over all subsets of remaining triangles supplying exactly its missing occurrences. Exclude triangles through any saturated pair. Each completion follows exactly one branch. Of the 696 candidates in the last column, **zero** have a connected nonorientable result with six extra copies. Run **python -B lab/test_ten_trades.py** to check both bounds.

## Prior work and scope

[Erzurumluoğlu and Pike, p. 18](https://arxiv.org/pdf/1701.07606#page=18) report 394 simple twofold triple systems of order ten up to isomorphism and study the graph joining triangles across edges. [Cameron and Pike, pp. 14–15](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p57/pdf/#page=14) use a four-triangle trade to connect such a graph. The results here concern programming the cup rank at fixed integral homology and the sharp single-trade jump. They make no priority claim for the underlying systems. The evidence covers mathematical models and finite computations. No fabricated switches or player trials are claimed.
