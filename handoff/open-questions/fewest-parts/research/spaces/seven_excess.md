# Seven laps, 25 triangles, 33 edges

**If a finite abstract simplicial complex has an element of order seven in first homology and only 25 triangles, then those triangles span exactly nine vertices and 33 edges.** So the third set of counts left open in [the price of seven](seven_bounds.md#cutting-into-disks), nine vertices with 34 edges, does not occur for a complex in which every edge lies in a triangle.

The reason is a bound of its own. Count an edge in $d$ triangles as $d-2$ extra incidences. Seven extra incidences are the least that order seven allows when size is free. **A support with only seven of them has at least 10 vertices, 37 edges and 27 triangles, and 37 edges or 27 triangles occur only with 11 vertices.** Both numbers are attained. The 25-triangle complex in [three disks](order_seven.md) has nine extra incidences. Spending two more on branching saves two triangles and four edges.

Edges outside all triangles are a different matter. The 33-edge example leaves three pairs of its nine vertices unjoined. Add one of them as a bare edge and the counts are $(9,34,25)$ with the same torsion. Such an edge says nothing about the surface, so the question is about edges that triangles use.

## Try it by hand

Draw points $A,B$ and $X,Y,Z$. Join $A$ to $B$ and join both to each of $X,Y,Z$. That is the only graph on which seven extra incidences can sit. A disk of triangles has to run along the closed walk
$$A\,X\,B\,Z\,A\,X\,B\,A .$$
Its seven rim steps use four labels. You may put new points inside, but each pair of labels may be joined by only one new edge, and pairs already joined in the drawing may not be joined again. With one point inside the disk needs seven inner edges. The inner point offers four and $X,Z$ one more. So one point is not enough. With two points inside it needs ten, and there are exactly $8+1+1$. Three such disks must share nine vertices. That is the whole difficulty.

## Setting

A *support* is a complex $K$ made of triangles and their faces, whose integral triangle boundaries are independent over the rationals, and for which some combination of all triangles with coefficients nonzero modulo seven has boundary zero modulo seven. [The reduction](seven_bounds.md#three-colors-are-necessary-below-excess-nine) finds a support inside every complex with an element of order seven in first homology. Write $v,e,f$ for its counts and
$$s=\sum_{\text{edges}}(d-2)=3f-2e,\qquad g=e-v+1-f\ge0,$$
$$e=3(v-1)+s+3g,\qquad f=2(v-1)+s+2g .$$
Orient the triangles so that the coefficients are $1,2,4$, the three colors. Edges in two triangles are *ordinary*. Let $H$ be the graph of all other edges.

For $s=7$ the same note shows the following, for every $g$. The graph $H$ consists of four paths from $A$ to $B$, one direct and three with middle vertices $X,Y,Z$. Every edge of $H$ lies in three triangles. The signed numbers of triangles of the three colors along the four paths are
$$P=(2,-1,0),\quad Q=(0,2,-1),\quad R=(-1,0,2),\quad S=(-1,-1,-1),$$
once each, up to one common sign.

## Theorem (written)

**Every support with $s=7$ has $v+g\ge11$.** Hence $f=2(v+g)+5\ge27$ and $e=3(v+g)+4\ge37$. Since $e\le\binom v2$, also $v\ge10$.

**Proof.** Glue the triangles along ordinary edges only, as in [cutting into disks](seven_bounds.md#cutting-into-disks). The pieces are compact oriented surfaces, here called patches. A patch has one color. Its boundary lies on $H$ and is not zero, and the boundaries of different patches are independent. The graph $H$ has cycle rank three and all three colors occur, so there are exactly three patches, one for each color, and each has a rim.

*Inner vertices in total.* Let $n$ be the number of inner vertices of all patches. Rims have as many vertices as edges, and there are $e-7$ ordinary edges. The Euler characteristics add up to
$$n-(e-7)+f=n-(v+g)+8 .$$
Each patch has characteristic at most one. So $n\le v+g-5$, with equality only for three disks.

*Inner vertices of one patch.* Let a patch have $b$ rim edges, $w$ different labels on its rim and $i$ inner vertices. By Euler's formula it has at least $b-3+3i$ inner edges, and exactly that many if it is a disk. They are ordinary, so after projection they are different pairs of labels and none is in $H$. At most $i$ labels are off the rim. So at most $iw+\binom i2$ of the pairs touch such a label. The others are *chords*, pairs of rim labels not joined in $H$. If the rim labels have $c$ chords,
$$b-3+3i\le iw+\tbinom i2+c. \qquad (1)$$
This also holds if an inner vertex has the label of a vertex of $H$ or repeats another label, because then there are fewer pairs off the rim. The only chords at all are $XY,XZ,YZ$. Each is at most one ordinary edge of one patch.

*The direct path carries $S$.* Each color runs twice along one path of length two, once along another and once along $AB$. So each patch has $(b,w,c)=(7,4,1)$. By (1) it needs $i\ge2$. Hence $n\ge6$.

*The direct path carries another row.* Multiplying all coefficients by two rotates the colors, so let it be $P$. Let $q,r,s$ be the middle vertices of the paths with $Q,R,S$.

| Color | Runs along | b | w | Chords | Least i by (1) |
|---:|:---|---:|---:|:---|---:|
| 1 | $P$ twice, $R$, $S$ | 6 | 4 | $rs$ | 2 |
| 2 | $P$, $Q$ twice, $S$ | 7 | 4 | $qs$ | 2 |
| 4 | $Q$, $R$ twice, $S$ | 8 | 5 | $qr,qs,rs$ | 1 |

So $n\ge5$. If $n=5$ then $i=2,2,1$. The second patch needs $7-3+6=10$ pairs and has $8+1$ without its chord, so it uses $qs$. The third needs $8$ and has $5$ without chords, so it uses all three, among them $qs$. One edge would belong to two patches. Hence $n\ge6$ here too.

Together $6\le n\le v+g-5$. $\square$

**Corollary (written).** *Let $X$ have an element of order seven in first homology and exactly 25 triangles. Then its triangles span nine vertices and 33 edges.*

**Proof.** A support in $X$ has at least 25 triangles by [the price of seven](seven_bounds.md), so it uses all of them. Then $f=25$, and $s$ is odd because $s=3f-2e$. The same note gives $s\ge7$, and $s=7$ needs 27 triangles. So $s\ge9$. With $v\ge9$ the formula $25=2(v-1)+s+2g$ leaves only $v=9$, $s=9$, $g=0$, and $e=33$. $\square$

## The least supports with seven extra incidences

**Theorem (written).** *If $s=7$ and $e=37$ or $f=27$, then $v=11$ and $g=0$.*

**Proof.** Either count gives $v+g=11$, so $n=6$ and all patches are disks. By $e\le\binom v2$ the other case is $v=10$, $g=1$. Then there are only five labels off $H$ for six inner vertices. Either one of these labels serves two inner vertices, or one inner vertex has a label of $H$. We count how many pairs (1) then loses.

A label used by inner vertices of two patches can be joined to each common rim label in only one of them. All rims contain $A$ and $B$. An inner vertex with a label $x$ of $H$ off the rim cannot be joined to $A$ or $B$. An inner vertex with a rim label brings no pairs of the first kind at all, and neither does the second of two equal labels in one patch.

*Direct path $S$.* All $i$ are two and every patch needs all $8+1+1$ pairs. Any loss is too much.

*Direct path $P$.* If the third patch has $i=1$, it needs $8$ pairs and has $5+3$. So it uses all chords and allows no loss. The second patch then has no chord, which rules out $i=2$. So $i=2,3,1$. The first patch needs $9$ and has $8+1$, so it allows no loss either, and these two share no label. The second needs $13$ and has $12+3$. A label shared with the first patch costs it the pairs to $A,B,s$, and one shared with the third costs $A,B,q,s$. An inner vertex labeled $r$ leaves at most $8+1+2$ pairs, a repeated label or a rim label at most $8+1$. All are below $13$.

Otherwise $i=2,2,2$. The patches need $9,10,11$ pairs. The second has $8+1+1$, so it uses $qs$ and allows no loss. The first has at most $8+1$ and $rs$, and the third at most $10+1$ and $qr,rs$. A label shared with the second costs the first the pairs to $A,B,s$ and leaves $7$, or costs the third those to $A,B,q,s$ and leaves $9$. A label shared by the first and the third costs four pairs, to $A,B,r,s$. They need $20$ and have at most $9+11+2-4$. An inner vertex of the first patch labeled $q$ leaves at most $4+1+3$ pairs, a repeated or rim label at most $4+1$. In the third patch every label of $H$ is on the rim, and a repeated or rim label leaves at most $5+2$. $\square$

**Attained (computed).** These 27 triangles, one patch per line, have counts $(11,37,27)$.

~~~
1-0-5  1-5-2  5-0-6   6-0-2  2-5-4  4-5-6   2-4-0  4-6-1  1-6-2
1-0-8  1-8-7  1-7-3   8-0-3  8-3-2  8-2-7   2-3-1  3-7-0  0-7-2
1-0-10 1-10-9 1-9-4  10-0-4 10-4-3 10-3-9   3-4-1  4-9-0  0-9-3
~~~

Here $A=0$, $B=1$ and the middle vertices are $2,3,4$. Each patch is a disk with two private inner vertices and one chord. The Smith form of the triangle boundary has 26 units and a seven, and the fundamental group is cyclic of order seven.

## A second route by search

**Computed.** The program does not use the counting bound (1). It works from the two cases of $H$ and the fact that there is one connected patch per color.

1. It lists all weighted graphs on five labels with seven extra incidences, and all ways to write signed color counts on them that balance at every vertex. Zero rows and cancellation are allowed. There are 480 labeled flows with independent color sums. All are the four paths above. More than five labels are impossible. The edges with nonzero rows form a graph of cycle rank at least three without bridges. It has at least two edges more than vertices if it is connected and at least eight edges otherwise. An edge with a zero row costs at least two, and there are already six others.
2. For each color it grows a patch triangle by triangle across open ordinary edges, always at the edge with the fewest continuations. This gives the least number of triangles.

| Direct path | Least triangles per color | Patches of that size, up to names of inner vertices |
|:---|:---|:---|
| $S$ | 9, 9, 9 | 2, 2, 2 |
| $P$ | 8, 9, 8 | 2, 2, 2 |

3. In the second case the sum is 25, but no choice of three patches has disjoint ordinary edges. With 27 triangles on ten labels there is again no choice.

As a control the same search, given the boundary sums of the [known 25-triangle support](order_seven.md), finds that support.

## How to reproduce

**python -B lab/seven_patches.py** prints the numbers above. **python -B lab/test_seven_patches.py** checks the flows, the bound (1) in all six cases, both empty searches, the witness with its group, and the control. It needs no packages and a few seconds.

## Scope

The results are about abstract simplicial complexes. They use the three-color reduction and the classification for seven extra incidences from [the price of seven](seven_bounds.md), and for the corollary its bounds of nine vertices and 25 triangles. The search repeats the classification of $H$ but not the reduction to patches. Nothing is claimed about supports with 26 triangles or about how many different supports have 25.

## Earlier work

[Govc, Marzantowicz, Michalak and Pavešić](https://arxiv.org/abs/2511.02586) list the fundamental groups of complexes with at most eight vertices, which settles the vertex count. [Benedetti, Lai, Lofano and Lutz](https://arxiv.org/abs/2107.09862) give an example of order seven with counts $(9,34,26)$. No earlier result on the edges forced by 25 triangles was found in a short search.
