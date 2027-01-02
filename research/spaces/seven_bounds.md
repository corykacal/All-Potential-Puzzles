# The price of seven on nine vertices

**Theorem.** If the first integral homology of a finite abstract simplicial complex contains an element of order seven, it has at least **nine vertices, 33 edges and 25 triangles**. On the independent support extracted below, equality in the edge bound forces all three counts. Its incidence excess is nine even though the [least excess without a size restriction](../boards/branch_flows.md) is seven.

The proof uses neither a computer census nor a classification of small fundamental groups. [Govc et al., Theorems 4.8 and 5.1](https://arxiv.org/pdf/2511.02586#page=20) already settle the vertex minimum by abelianization. [Benedetti, Lai, Lofano and Lutz, Figure 6](https://arxiv.org/pdf/2107.09862#page=18) give an example with counts $(9,34,26)$. The companion construction in [three disks](order_seven.md) gives a loop of exact order seven at the bounds. The counts measure the support complex of a motion program. They give no minimum on travel readings or printed parts.

## Three colors are necessary below excess nine

As in the [order-five reduction](order_five.md#a-lower-bound-from-two-integer-circulations), retain a rational column basis of the triangle boundary matrix, then an inclusion-minimal dependent subset modulo seven. This exists because the cokernel has the same torsion as first homology, so rank drops modulo seven and discarding columns cannot increase modular rank. Work with those triangles and their subfaces. Their dependence uses every triangle, so the support is connected and each edge has degree $d\ge2$ counting incident triangles. With $v,e,f$ the resulting counts put
$$
s=\sum(d-2)=3f-2e,\qquad g=e-v+1-f\ge0.
$$
Rational independence in the graph cycle space gives the inequality. Consequently
$$
e=3(v-1)+s+3g,\qquad f=2(v-1)+s+2g.
$$

Orient triangles so the coefficients of the dependence are $1,2,4$ modulo seven. Call these the colors. An edge of degree two pairs triangles of the same color with opposite signs. The integral boundaries of the sums of each nonempty color are independent circulations by the rational independence.

If at most two colors occur, multiply the dependence by a power of two to use only $1,2$. Write their boundaries as $x,y$, allowing one to be zero. Then
$$
U=(3x-y)/7,\qquad V=(x+2y)/7
$$
are nonzero integral circulations. At an edge of degree $d\ge4$ the integer $|U_e|+2|V_e|$ is at most $5d/7$, hence at most $d-2$ by rounding. At degree three the only signed pair is $\pm(2,-1)$, and at degree two both entries vanish. Thus
$$
s\ge\|U\|_1+2\|V\|_1\ge9
$$
since a nonzero integral circulation on a simple graph contains a directed circuit of length at least three after orienting by sign.

## All signatures through excess eight

Suppose $s\le8$. Let $H$ be the graph of edges on which the three color boundaries have a nonzero row. Retain only vertices incident to those edges. Write $h,m$ for its vertex and edge counts. Its cycle rank is at least three. Each row has norm at least three since no nonzero integer triple of smaller absolute sum annihilates $(1,2,4)$ modulo seven. Each edge thus costs at least one unit of excess. A branch edge missing from $H$ would have even degree at least four, costing at least two units. At each vertex of $H$ the sum of the costs $d-2$ is even by conservation modulo two.

There are no bridges, so each component has cycle rank at least one. A rank-one component needs at least three edges, and rank two needs at least five by simplicity. In the only possible disconnected case through eight edges, ranks one and two use exactly three and five edges of unit cost. But a connected graph of rank two on five edges is $K_4$ minus one edge, with odd degrees. Thus $H$ is connected. Now $m\ge6$ and $h\le m-2$. A graph with six edges must be $K_4$, requiring two extra units for parity. Hence $s\ge7$ and no branch edge is missing from $H$.

| $s$ | $h$ | $m$ | Graph and costs |
|---:|---:|---:|:---|
| 7 | 5 | 7 | Four paths between two hubs, lengths $1,2,2,2$ |
| 8 | 4 | 6 | $K_4$ with opposite edges of cost two |
| 8 | 5 | 7 | From $A$ to each of $B,C$ a direct and a two-edge path, with $BC$ of cost two |
| 8 | 6 | 8 | Four paths between two hubs, lengths $2,2,2,2$ or $1,2,2,3$ |

The paths are internally disjoint. Unmarked edges cost one. For $m=7$ the degrees are $4,4,2,2,2$ if all are even, or $4,3,3,2,2$ with a cost-two edge joining the odd vertices. In both cases a degree-four vertex meets every other vertex and the remaining edges are forced up to names. For $m=8$ all degrees are even. Five vertices would require three universal vertices and two of degree two. Six vertices give degrees $4,4,2,2,2,2$. If each hub had a returning path, these two circuits and the two paths joining the hubs would require at least nine edges.

All four graphs have cycle rank three. On a unit-cost edge the signed row is, up to overall sign, one of
$$
P=(2,-1,0),\quad Q=(0,2,-1),\quad R=(-1,0,2),\quad S=(-1,-1,-1).
$$
These are the norm-three triples by direct substitution, and their only dependence up to scale is $P+Q+R+S=0$. Orient the four paths from one hub to the other, or the four paths out of $A$ in the third row of the table. In $K_4$ orient the four unit-cost edges from one cost-two pair to the other. In each case the four rows sum to zero, determine every other row by conservation and must have rank three. They are therefore $P,Q,R,S$ once each, up to simultaneous sign. Every cost-two row is a signed sum of a pair, with absolute entries $2,1,1$ in some order. In particular no incidences cancel on $H$.

## Cutting into disks

Suppose one of $v\le8$, $e\le33$, $f\le25$ holds. For the vertex case $e\le\binom v2$ leaves only $v=8$, $s=7$, $g=0$. For either other case the formulas for $e,f$ leave $v\le10$. If $s\ge9$, we already have $v\ge9$, and only $(9,33,25)$ is possible. For $s=7,8$ we have $g=0$ in all remaining cases but one, with $v\le10$ for seven and $v\le9$ for eight.

The exception is $s=7$, $v=9$, $g=1$, with counts $(9,34,25)$. It respects all three minima, so the bounds do not depend on it. It would be a second support with 25 triangles, and the argument below does not exclude it.

Glue individual triangles along only the edges outside $H$, called ordinary edges. As in the [two-disk argument](order_five.md#every-minimum-support-has-the-same-two-disks-after-cutting), pairing sides and identifying only the required corners gives compact oriented surfaces. Each vertex link is a path or circle because its incident link intervals are paired end to end. Each connected piece belongs to one color. Their oriented boundary sums on $H$ are independent by rational independence. Hence there are exactly three pieces, one per color, each with boundary.

Let $n$ count all interior vertices of the cut surfaces. Boundary vertices and boundary edges occur in equal numbers. Thus the sum of Euler characteristics is
$$
n-(e-m)+f=n-v+1+m=n-(v-h)+3.
$$
Every vertex outside $H$ yields at least one interior vertex, so this sum is at least three. Each piece contributes at most one. All are disks and $n=v-h$. Each interior label is private to one disk, and none is on $H$.

For a disk write $b$ for the length of its boundary walk, $w$ for its number of distinct boundary labels and $i$ for its interior vertex count. The boundary length counts its row entries in absolute value since no incidences cancel. The disk needs exactly $b-3+3i$ ordinary edges by Euler's formula and triangle incidences. Call an ordinary edge between vertices of $H$ a chord. Let $M$ count the edges of $H$ induced on the $w$ labels. The number $a$ of chords in this disk satisfies
$$
\max\left(0,b-3+3i-wi-\binom i2\right)\le a\le \binom w2-M.
$$
Indeed, all ordinary edges must be distinct after projection, and only $wi+\binom i2$ pairs can touch interior vertices. The disks cannot share a chord. Their total number of chords is at most $\binom h2-m$.

## The exclusions

In the four-path graphs each color uses three paths, one twice and two once. The three omitted paths are distinct, as are the three repeated paths, and both lists consist of $P,Q,R$. The path $S$ occurs once in every color. Thus $w$ is the sum of the three used lengths minus one, and $b=w+1$ plus the repeated length.

**Seven units.** If the direct path is $S$ each disk has $(w,b)=(4,7)$. It has at most one available chord, so it needs $i\ge2$, impossible with $n\le5$. Otherwise the pairs are $(4,6),(4,7),(5,8)$, requiring at least $2,2,1$ interior vertices. These exhaust even the largest budget. The second disk then needs at least one chord and the third needs three, exceeding the three available.

**Eight units on four vertices.** Each disk touches all four labels since it uses both cost-two edges, and $b\ge6$ by the row entries. There are no chords. Each needs at least two interior vertices but $n\le5$.

**Eight units on five vertices.** Each disk uses $BC$ and three of the four paths from $A$. It therefore has $w=4$ or $5$ and $b\ge w+2$ since one path is repeated. In the first case $M=5$ gives at most one chord and $i\ge2$. In the second $M=7$ gives at most three chords and $i\ge1$. At least one disk omits a two-edge path, hence has $w=4$. With $n\le4$ the only allocation is $(w,i)=(4,2),(5,1),(5,1)$. The last two disks each need at least two chords but only three exist.

**Four paths of length two.** Each disk has $(w,b)=(5,8)$ and needs $i\ge1$. Since $n\le3$, all need exactly one and at least three chords each. There are only seven chords.

**Lengths $1,2,2,3$.** Again there are at most seven chords and $n\le3$. The possibilities for each individual disk are

| Omitted length | $w$ | $b$ | Maximum chords |
|---:|---:|:---:|---:|
| 3 | 4 | 6 or 7 | 1 |
| 2 | 5 | 7, 8 or 9 | 4 |
| 1 | 6 | 9 or 10 | 7 |

A disk with $w=4$ needs $i\ge2$. If all $i$ are positive they are all one. Then $w$ totals at most 16 since only one disk can omit the direct path. The disks need at least $\sum(b-w)\ge24-16=8$ chords.

A disk with $i=0,w=6$ needs at least six chords. Of the other two disks one has $i\le1$, requiring at least two more chords. Hence a disk with $i=0$ must have $w=5,b=7$ and use all four available chords on those labels. Its repeated path is direct. One of the other disks therefore omits that direct path and has $w=6$. Neither remaining disk can have $i=0$. If both have $i=1$, the six-label one alone needs at least three more chords and the other needs at least two.

Thus the other two disks have one and two interior vertices. If the six-label disk gets two, the one-interior disk must have $w=5$. Both five-label disks omit different length-two paths. Only one can repeat the direct path, so the second has $b\ge8$ and needs three chords. All must touch the label omitted by the first disk. That label is adjacent in $H$ to both hubs, leaving only two possible chords on five labels.

Finally let the six-label disk get one interior vertex. It needs at least three chords, so exactly three, with $b=9$. The last disk has $b=24-7-9=8$, $w=5$ and no chords. Its walk uses the direct edge $AB$, a repeated two-edge path $AWB$ and a three-edge path. Its two interior vertices are the only possible third vertices on $AW$ and $WB$. Indeed a triangle on three boundary labels would use only edges of $H$, making it a separate piece after cutting. Thus both interior vertices occur on both repeated edges. Whichever one occurs on $AB$ completes a cone on $AWB$ and $AB$. Its three radial edges are already paired inside the cone, disconnecting it from the rest of this disk. This contradiction finishes the proof.

The size argument concerns abstract simplicial complexes, where each pair of vertex labels has at most one edge. It does not apply unchanged to arbitrary cell presentations admitting parallel edges. No historical priority or formal verification is claimed.
