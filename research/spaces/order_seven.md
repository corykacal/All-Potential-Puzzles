# A seven-lap challenge with 25 triangles

**Nine vertices, 33 edges and 25 triangles are simultaneously minimal** for an abstract simplicial complex whose first integral homology contains an element of order seven. Our example has fundamental group $\mathbb Z/7$, so its 25 triangles also attain the [simplicial complexity](https://arxiv.org/pdf/1501.01173#page=6) of that group. Six additive limits suffice to program this exact complex, and all six are necessary on these labels.

[Benedetti, Lai, Lofano and Lutz, Figure 6](https://arxiv.org/pdf/2107.09862#page=18) report $(9,34,26)$ for order seven. The construction below saves one edge and one triangle. [Govc, Marzantowicz, Michalak and Pavešić, Theorems 4.8 and 5.1](https://arxiv.org/pdf/2511.02586#page=20) already give the vertex minimum by abelianization. Neither the finite lower bound below nor the [hand proof](seven_bounds.md) needs the fundamental-group classification. We make no historical priority claim.

## From three words to three disks

Begin with three empty triangles sharing vertex 0. Call their oriented circuits $P=0120$, $Q=0340$ and $R=0560$. Attach one disk along each of
$$
PR,\qquad PQ^{-2},\qquad PR^{-1}QR^{-1}.
$$
The first relation gives $R=P^{-1}$. The third then becomes $P^2 Q P=1$, hence $Q=P^{-3}$. Substitution into the second gives precisely $P^7=1$. Van Kampen therefore gives a cyclic group of order seven, with all three circuits generators. In particular, no commutativity assumption is required.

Here are the projected oriented triangles, one line per disk. Include all their subfaces.

~~~
016 052 156 125
073 042 047 143 174 013 237 243 127
128 018 035 268 062 365 386 064 085 348 465 458
~~~

A word alone does not guarantee an abstract simplicial implementation on so few labels. The [constructor](../../lab/order_seven.py) specifies local triangles on each polygon before identifying labels. Rim labels in order are 012056, 012043043 and 012065034065. The first polygon has no interior vertices. The others have one each, labeled 7 and 8 respectively.

| Polygon | Vertices | Edges | Triangles | Signed boundary after projection |
|---|---:|---:|---:|---|
| First | 6 | 9 | 4 | $P+R$ |
| Second | 10 | 18 | 9 | $P-2Q$ |
| Third | 13 | 24 | 12 | $P+Q-2R$ |

Each local triangulation is connected with one rim, interval links on that rim, circular links inside and Euler characteristic one. Thus each is a disk. Projection preserves all 25 triangles as distinct nondegenerate faces. All 24 non-rim edges have distinct images disjoint from the original graph. They occur twice each in opposite directions, and the nine original graph edges each have exactly three rim occurrences. This verifies precisely the identifications used in the group calculation. The integral triangle boundary has 24 unit Smith factors and a final seven.

## Six additive limits

For the [weighted housing](stable_diagrams.md#a-weighted-construction) use nine stages. A support is legal if the selected weights in each row total at most its cap. Digits are individual weights in stage order from 0 to 8.

| Weights | Cap |
|---|---:|
| 530264001 | 11 |
| 312005694 | 12 |
| 426501103 | 11 |
| 041305256 | 11 |
| 034051312 | 9 |
| 110320320 | 6 |

For the continuous model divide each row by its largest weight $M$, use threshold $(\mathrm{cap}+1/2)/M$ and set the separate horizontal control to $c=1/2$. The support score margin is at least $1/18$. A player translates a fixed-orientation piece or point between fixed endpoints with bounded total projected travel. Contact, pauses and reversals are allowed. A lap around $P$ varies a whole successful motion continuously in the uniform topology. The goal is to contract repeated laps through successful motions with the base motion fixed. The first positive count that works is seven.

The [row solver](row_trades.md#a-mixed-trade-criterion) found the table. Checking all 512 supports gives precisely the prescribed faces. The six forbidden triples
$$
012,\quad245,\quad346,\quad056,\quad138,\quad048
$$
conflict pairwise. For each pair, its six labels with multiplicities can be regrouped into two listed legal triangles. For instance $012$ and $245$ regroup as $125$ and $042$. A row rejecting both forbidden triples would give their combined score strictly above twice its cap, impossible for the two legal triangles. Hence six rows are necessary even with real weights. This lower bound concerns these exact supports. Replacing the complex by another one with the same group may change the answer.

## A finite lower bound on size

Here is a second route to the size bound using the [branch-flow enumeration](../boards/branch_flows.md#how-to-reproduce-the-finite-search). Keep a rational column basis of the oriented triangle boundary. Its original integer cokernel has the same torsion as first homology because the image of the edge boundary is free abelian. Thus the rank drops modulo seven, and the retained columns, which have the original rational rank, are dependent modulo seven too. Keep an inclusion-minimal dependent subset modulo seven with all its subfaces.

The dependence uses every triangle. This forces connectivity and at least two incident triangles per edge. For counts $v,e,f$, edge degrees $d_a$ and graph cycle dimension $e-v+1$, put
$$
s=\sum_a(d_a-2)=3f-2e,\qquad g=e-v+1-f\ge0.
$$
The inequality follows from rational independence. Consequently
$$
e=3(v-1)+s+3g,\qquad f=2(v-1)+s+2g.
$$
This support still has seven-torsion, so the branch-flow census gives $s\ge7$. With $e\le\binom v2$, the only possibility at $v\le8$ is $(s,v,g)=(7,8,0)$. For $v\ge9$, even allowing equality in either $e\le33$ or $f\le25$ leaves $(9,9,0)$, the other three cases in the table below and $(7,9,1)$. We exclude all four tabulated cases. The last one has counts $(9,34,25)$. It respects the three minima but is not excluded here, so uniqueness of the counts at 25 triangles stays open.

### Recovering the boundary incidences

Call edges of degree two ordinary, and let $H$ consist of the remaining edges with their endpoints. Join triangles across ordinary edges. Within each resulting patch one can orient the triangles coherently since an ordinary edge forces their nonzero coefficients to agree up to sign modulo seven. Sign inconsistency would imply a coefficient equals its own negative. Each patch sum has a boundary supported on $H$. These boundary columns are independent over the rationals by independence of the original triangles. They are dependent modulo seven by the common nonzero coefficient on each patch.

No incidences cancel in any row on $H$ in the cases being excluded. Indeed, cancellation at degree three would leave a single signed entry of magnitude one, impossible in the modular dependence. At degree at least four it would lower the sum of positive parts of row norms minus two by at least two, giving cost at most six. The [small-row eliminations](../boards/branch_flows.md#from-triangles-to-flows) preserve odd torsion and cannot raise this cost. That contradicts the branch-flow bound.

Thus the full row norms are exactly the degrees. The checker enumerates all weighted graphs at cost $s$ using closed walks, reconstructs tree rows by cuts for each admissible chord matrix, and keeps independent columns with last Smith factor divisible by seven. Equal cut conditions permit reusing the matrix search, but we restore each graph for testing its actual vertices and chords. The checker verifies that every retained graph is connected with $h$ vertices, $m=h+2$ edges and three columns.

### Counting available edges after cutting

Cut along $H$ by starting with individual triangles and gluing only ordinary edge pairs with their endpoints. The three patches are compact oriented surfaces, since each link is a path or a circle of triangle corners. Each has boundary by column independence. The total interior vertex count $n$ is at least $v-h$. The rim vertices and rim edges have equal counts. Thus the sum of Euler characteristics is
$$
n-(e-m)+f=n-v+1+m=3+n-(v-h).
$$
Each contributes at most one, so all three are disks and $n=v-h$. Each vertex outside $H$ is private to a single disk and no vertex of $H$ occurs inside.

Try every ordered allocation of $v-h$ interior vertices to the disks. For one disk, let $i$ be its allocation, $W$ the distinct vertices of its nonzero boundary edges and $L$ the sum of their absolute multiplicities. There are $L$ rim edges since no incidences cancel. By Euler's formula and triangle incidences the disk needs $L-3+3i$ ordinary edges. At most $i|W|+\binom i2$ touch an interior vertex. Hence it owes at least
$$
a=\max\left(0,L-3+3i-i|W|-\binom i2\right)
$$
chords from $C=\binom W2\setminus E(H)$.

1. **Local capacity.** Reject if $a>|C|$ or any boundary edge multiplicity exceeds $|W|+i-2$, the number of possible third vertices.
2. **Shared capacity.** For every subset of disks, their total owed cannot exceed the size of the union of their chord sets. An ordinary edge belongs to a single disk.
3. **Forced cone.** If the total owed equals $\binom h2-m$, a disk owing zero gets no chords. In the remaining cases such a disk has $i=2$ and has a triangle of edges in $H$ with multiplicities $1,2,2$. Each occurrence must take an interior third vertex. Otherwise its face would have all three edges in $H$ and be an isolated patch, impossible for this disk with $L>3$. The two doubled edges must use both interior vertices. Whichever apex occurs at the single edge therefore forms a cone over all three edges. The radial edges are already paired within the cone, separating those three faces from the rest of the disk, a contradiction.

| $s$ | $v$ | Flow records | Allocations | Local | Shared | Cone |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 8 | 32 | 320 | 320 | 0 | 0 |
| 7 | 9 | 32 | 480 | 480 | 0 | 0 |
| 7 | 10 | 32 | 672 | 648 | 24 | 0 |
| 8 | 9 | 368 | 4,904 | 4,500 | 370 | 34 |

These are search records, possibly including isomorphic graphs. The three exclusion columns exhaust every allocation. Thus on the extracted support equality in either the triangle or edge lower bound forces $(v,e,f)=(9,33,25)$. This example needs nine units of excess, although seven suffice when size is unrestricted.

Run **python -B lab/order_seven.py** to reproduce the facets and census and **python -B lab/test_order_seven.py** for the geometry, algebra, additive supports, pair conflicts and counts. The size proof is for abstract simplicial complexes. Parallel edges in general cell presentations invalidate the chord bound. These are mathematical and computational checks, with no claim of Lean certification, fabricated hardware or player testing.
