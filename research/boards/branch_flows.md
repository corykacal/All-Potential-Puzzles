# What do the branch edges alone cost?

A triangulated surface can have arbitrarily many triangles without a single edge meeting three of them. How many **extra incidences** does it take to give a loop odd order in first homology? For a finite abstract simplicial complex $X$ put
$$
s(X)=\sum_{e}\max(0,\deg(e)-2),
$$
where the degree counts triangles, irrespective of any higher-dimensional faces. For odd $d\ge3$ let $b(d)$ be the minimum of $s(X)$ when integral $H_1(X)$ contains an element of exact order $d$.

| Order $d$ | 3 | 5 | 7 | 9 | 15 |
|---|---:|---:|---:|---:|---:|
| $b(d)$ | 3 | 6 | 7 | 9 | 9 |

These are all the nontrivial odd orders possible through cost nine. The table follows from a finite enumeration after the reduction below. The cost does not bound the total number of triangles. The reduction makes a search over complexes of **unbounded** size into a finite search at any given cost. A reverse construction turns each surviving matrix into an explicit complex.

## A characterization by integer flows

Orient the edges of a finite simple graph arbitrarily. Put a nonzero row vector of integers $a_e$ on each edge, of common length $k\ge1$. Require

1. Each column is a circulation. Total entering equals total leaving at each vertex.
2. The columns are independent over $\mathbb Q$.
3. Every $L_e=\lVert a_e\rVert_1$ is at least three.

Let $A$ have these rows and let $D(A)$ be the odd part of its last Smith factor. This is the exponent of the odd part of $\mathbb Z^k/\langle a_e\rangle$. Put $c(A)=\sum_e(L_e-2)$.

**Theorem.** $b(d)$ is exactly the minimum $c(A)$ over these graphs and matrices satisfying $d\mid D(A)$. No prescribed upper limit on the dimensions of $A$ is needed.

### From triangles to flows

Begin with an eligible $X$. First keep rationally independent columns spanning the rational image of its oriented triangle boundary matrix. The original torsion is a quotient of the retained torsion, by the [saturation argument](../spaces/third_row.md#reduce-to-independent-columns). A lift of the required element has order divisible by $d$. Passing to a multiple gives exact order $d$. Drop isolated edges and repeatedly remove any edge of degree one together with its unique triangle. Such an integral unit pivot preserves torsion and all these operations weakly decrease the cost.

Transpose the remaining matrix. Its cokernel is finite and has the same nonunit Smith factors. It has generators indexed by triangles, with the signed edge sums as relations. Work over $\mathbb Z[1/2]$, so the odd torsion is preserved. Each degree-two edge identifies two generators up to sign. In a connected class of triangles joined by these edges, consistent signs leave one generator, and inconsistent signs force the entire class to zero.

For every surviving class its column on the remaining edges is the boundary of the signed sum of its triangles. Hence the column is a circulation. Equivalently we applied the same projection of generators to all rows, preserving the signed sums at vertices. The new row norm is at most its old degree, and the matrix still has full column rank by finiteness.

Delete zero rows. A row of norm one or two kills a generator, kills twice a generator, or identifies two up to sign. Perform the indicated projection, which does not increase any row norm, and repeat. At each step the budget is measured by positive parts $\max(0,L_e-2)$. All columns remain circulations with deleted rows zero, and the odd torsion stays the same. Since $d>1$ some columns remain. This gives one inequality.

### From flows to triangles

For each column, replace each signed entry by that many directed unit edges in its chosen direction. Follow outgoing edges until a vertex repeats, extract the intervening simple cycle and repeat on the remaining balanced arcs. Each cycle has length at least three because the graph is simple and the column never uses an edge in both directions.

Create a separate oriented fan disk for each cycle with a private center. Within one column join these disks in a chain by tubes in their interiors. For a concrete implementation, subdivide a fan triangle twice by inserting private interior points, the second time inside a triangle containing the center and the first point. This produces an all-private triangle. Remove one such face from each of the first two disks and connect the triangular rims with six faces of a triangulated prism, oriented to preserve both boundary walks. For the next disk use a fresh hole in the last prism and continue. Distinct disks may share graph edges but all new vertices are private. All interior edges have degree two, the oriented triangles in each column are connected by interior adjacency, and there is no identification between two triangle interiors or two distinct private edges.

Each old edge has degree exactly $L_e$ since all its uses in any one column have the same sign. Transposing the new triangle boundary and identifying across the interior edges now gives exactly the presentation with rows $a_e$, even over the integers. This proves the reverse inequality. [The constructor](../../lab/branch_flows.py) returns the oriented triangles grouped by column.

The same reasoning with odd order dropped still constructs the whole finite group specified by the Smith factors. The forward implication for even order would have to retain the sign-inconsistent components. A projective plane already has a nonzero order-two class at zero cost.

## The cost grows logarithmically

Take a spanning forest of the supporting graph and write $t$ for its number of edges. Every tree row is an integral signed sum of chord rows by adding the vertex equations on one side of the cut. The chord rows alone therefore give the same presentation. A simple graph has at most $\binom t2$ chords since components with $t_i$ tree edges contribute at most $\binom{t_i}2$ each.

Choose $k$ independent chord rows. Their absolute determinant is a multiple of the index of the full row lattice, hence at least $d$. Each omitted edge costs at least one. By Hadamard and the arithmetic-geometric mean,
$$
k\le \binom t2,\qquad s\ge t+k,\qquad
d\le\left(2+\frac{s-t}{k}\right)^k\le 3^{s-t}
$$
where $s=c(A)$. The last inequality uses $2+x\le3^x$ for $x\ge1$. Thus the cost is at least logarithmic.

Conversely let $m=\lfloor\log_2 d\rfloor$ and write $d=\sum_{i=0}^m \epsilon_i 2^i$ in binary, with $h$ ones. Start with the $m+1$ generators $z_i$. Use the $m$ relations $2z_i-z_{i+1}=0$ and one final relation $\sum\epsilon_i z_i=0$. This presents the cyclic group of order $d$. For each relation use a different directed triangle and put the relation vector on its three edges. If $h=2$ apply the norm-two elimination before constructing the complex. Hence
$$
b(d)\le 3\big(m+\max(0,h-2)\big).
$$
This is just one addition-chain upper bound. The shared graph in the next example can be cheaper.

## How to reproduce the finite search

For each cost $s$ enumerate all systems as follows.

* The graph has at most $s$ edges. Weight each by $w_e=L_e-2\ge1$. At any vertex their sum is even since absolute value is congruent to signed value modulo two and each column balances. A nonzero circulation cannot use a bridge, so each nonempty component costs at least three. Traverse an Euler tour of the multigraph with $w_e$ copies of edge $e$, numbering vertices in order of first appearance. All tours can be generated as closed walks of length equal to the component cost. Try all partitions of $s$ into these costs.
* For the chords of a chosen forest, try $1\le k\le$ the chord count. Each chord row has finitely many possibilities at the specified norm. Normalize column signs by the first nonzero entry and permute the columns into decreasing lexicographic order. Reconstruct each remaining row by its cut. Keep only the specified norms. Identical systems of norm constraints have identical chord searches, so one representative suffices.
* For each chord matrix with $k$ independent columns take the gcd of the maximal minors divided by the gcd of the minors of size $k-1$. This is the largest Smith factor. Record its odd part. To test order $d$ at budget $s$, look for a multiple of $d$ **through** $s$. The reduction can lower the exact cost.

| Exact cost of the reduced system | Distinct cut systems | Nontrivial odd exponents |
|---:|---:|:---|
| 3 | 1 | 3 |
| 4 | 1 | 3 |
| 5 | 1 | 3 |
| 6 | 5 | 3, 5 |
| 7 | 7 | 3, 5, 7 |
| 8 | 24 | 3, 5, 7 |
| 9 | 87 | 3, 5, 7, 9, 15 |

For instance order seven uses four paths from one vertex to a second, one direct and three via distinct intermediate vertices. Put the following rows along them in that orientation.
$$
(2,-1,0),\quad(0,2,-1),\quad(-1,0,2),\quad(-1,-1,-1).
$$
They sum to zero, the first three have determinant seven, and every edge costs one. A single branch circle carrying one coefficient seven would cost fifteen on a triangle.

Run **python -B lab/branch_flows.py 9** for the entire table of exponents. **python -B lab/test_branch_flows.py** checks costs through eight, distinguishes exponent from order, tests disconnected rims and computes modular ranks directly on constructed simplicial complexes. For a concrete order-seven example run

~~~python
from lab.branch_flows import flow_example, triangulate
patches = triangulate(flow_example(7, 7))
print([len(p) for p in patches])
~~~

To turn the resulting complex into a [motion experiment](../universal/universal_layers.md), use the sorted triangles with all their nonempty subfaces. The cost optimized here measures branching of the input complex. The number of travel readings, printable size and human difficulty are separate. Odd order in homology imposes a necessary multiple for a loop representing that class to contract. A group calculation is needed to establish an actual contraction, as in the [order-five design](../spaces/order_five.md).

## Related work and scope

[Matsuzaki and Ozawa, Theorem 4.1](https://arxiv.org/pdf/1603.09041#page=12) give a first-homology presentation for regular multibranched surfaces with disjoint branch circles. Here the exceptional edges may meet in an arbitrary simple graph, and conservation at those vertices drives the search. Compare the [triangle-count determinant bound of Babenko, Balacheff and Bulteau](https://arxiv.org/pdf/1501.01173#page=11). The present parameter counts only incidences above two. The [order-five circulation proof](../spaces/order_five.md#a-lower-bound-from-two-integer-circulations) gives a short independent lower bound at five and also optimizes the full face counts. The general proof and finite census here have no Lean certification, fabrication evidence or claim to historical priority.
