# Three rows realize a projective plane

**Eight stages and three additive tests realize the real projective plane.** A loop of successful motions can fail to contract on the first traversal and contract on the second. Its first integral homology has order two. A degree-one class has nonzero cup square over the field of two elements.

The exact tradeoff for **any integral homology torsion** in this support model has just two minimal pairs.

| Stages | Additive rows | Total travel limits |
|---:|---:|---:|
| 6 | 5 | 6 |
| 8 | 3 | 4 |

Every program with torsion has at least the stages and rows of one of these pairs. Both examples give actual triangulations. The lower bound allows arbitrary homotopy-equivalent replacements. It combines the [two-row theorem](two_rows.md), an analytic small-complex argument and a finite computation.

The analytic argument also gives componentwise minimal face counts for order-three and order-four torsion in arbitrary finite simplicial 2-complexes. This is a candidate proof of [Benedetti, Lai, Lofano and Lutz, Conjecture 1](https://link.springer.com/article/10.1007/s41468-023-00139-4). Their [table of examples](https://arxiv.org/pdf/2107.09862#page=18) supplies upper bounds. Here order four means an element of exact order four. Merely asking for a nonzero element killed by four would admit the projective plane.

The vertex minima at these two orders also follow by abelianizing the fundamental groups in [Govc et al., Theorems 3.10 and 4.8](https://arxiv.org/pdf/2511.02586#page=13). [Babenko, Balacheff and Bulteau, Example 1](https://arxiv.org/pdf/1501.01173#page=7) report 17 triangles for fundamental group $\mathbb Z/3$. The bounds below on edges and triangles require only the indicated element in first homology, with no restriction on the number of vertices. Historical priority is unverified. The continuation treats [two independent involutions](double_plane.md), [order five](order_five.md) and [general odd orders](../boards/branch_flows.md).

## The physical programs

A digit in column $i$ is the cost of stage $i$, numbering from zero. A support is legal if the sum in every row is at most its cap.

| Stages | Cost digits | Cap |
|---:|:---|---:|
| 8 | 06310524 | 8 |
| 8 | 50234120 | 8 |
| 8 | 00001112 | 2 |
| 6 | 212010 | 4 |
| 6 | 200112 | 4 |
| 6 | 120210 | 4 |
| 6 | 021012 | 4 |
| 6 | 002211 | 4 |

Use the rows for the selected size. In the [stable three-dimensional program](stable_diagrams.md#a-weighted-construction), divide each row by its cap $b$ and give the normalized row allowance $1+1/(2b)$. Use the fixed horizontal control with $c=1/2$. This leaves at least $1/16$ of margin in each normalized support decision. The player translates the prescribed fixed-orientation solid, or a point, between fixed endpoints. Waiting, wall contact and reversals are allowed. A successful motion meets the horizontal and projected total-variation limits. The result concerns the homotopy type of the whole space of such timed motions in the uniform metric. It gives no resource lower bound on different geometric constructions.

The eight-stage triangles are

~~~
013 016 025 027 037 056 134 146 236 237 245 246 345 356
~~~

The six-stage triangles are

~~~
014 015 023 025 034 123 124 135 245 345
~~~

Enumerating subsets gives exactly these triangles and their subfaces. The graph is connected, each vertex link is a single cycle and the face counts are $(n,3n-3,2n-2)$. Thus each is a closed connected surface of Euler characteristic one, the projective plane.

For a separate certificate put ones on edges $24,26,35,36,45$ at size eight or $01,04,15,34,35$ at size six. All other edges receive zero. Every triangle meets this marking evenly. On increasing triangles $ijk$ the sum of the products of the marks on $ij$ and $jk$ is odd. This evaluates the square on the mod-two fundamental cycle.

## Small complexes without any weight hypothesis

**Theorem.** For finite abstract simplicial complexes, the following lower bounds hold whenever $H_1$ over the integers has an element of the indicated order. The counts are vertices, edges and triangles. All three bounds in each row are attained simultaneously.

| Order | Vertices | Edges | Triangles |
|---:|---:|---:|---:|
| 2 | 6 | 15 | 10 |
| 3 | 8 | 24 | 17 |
| 4 | 8 | 26 | 19 |

In particular, on at most seven vertices all first-homology torsion is killed by two. The proof is independent of the finite search later in this note.

### Reduce to independent columns

Take the integer matrix of oriented triangle boundaries. Its cokernel has the same torsion as $H_1$ because the remaining quotient is the free group of vertex boundaries of edges. Keep a maximal rationally independent subfamily of columns. In the common rational span the larger column lattice contains the smaller with finite index. The old torsion group is therefore a quotient of the new one, as both are obtained by dividing the common saturated lattice by the respective column lattice. An element of order $d$ in the quotient requires an element of order $d$ in the finite group above it.

Repeatedly eliminate any row incident to just one triangle together with that triangle. This is an integral unit pivot. Ignore zero rows and unused vertices. In a remaining connected component write $v,e,f$ for its counts. A component carrying the order under consideration exists because each requested order is a prime power. Every edge has degree at least two, counting incident triangles, and the triangle boundaries are rationally independent inside the cycle space of the graph. Put
$$
s=3f-2e=\sum_{\text{edges }a}(\deg(a)-2)\ge0.
$$
Since $f\le e-v+1$ we have
$$
e\ge 3(v-1)+s,\qquad f\ge 2(v-1)+s,\qquad
s\le \binom v2-3(v-1).
$$
In particular $v\ge6$. This proves the first row of the table.

### The few exceptional edges

Transpose the matrix, preserving its nonzero Smith factors. We now present a finite abelian group with a generator per triangle and one signed relation per edge. Degree-two relations identify two generators up to sign. Each connected group of triangles joined through such edges gives a single free generator or a generator of order two, according to whether the signs are consistent around every circuit.

The vertices have even total incidence with odd-degree edges, since each triangle uses two edges at each of its vertices. Also the signed sum of the edge relations at any vertex vanishes identically by boundary squared zero. Thus a relation at the only exceptional edge incident to a vertex is redundant, and on a simple circuit of exceptional edges the relations agree up to sign after imposing the degree-two relations.

[Lean](../../proofs/TorsionVertex.lean) verifies the signed boundary identity for closed triangle contributions in an abelian group, leaf elimination for a specified peeling order, and agreement along a specified exceptional circuit after ordinary relations vanish. The file also checks the two signed class sums used at order five, their transform and its total charge bound under the supplied independence and incidence assumptions. Identifying the underlying support in a given complex is a separate step.

For $s\le4$ these observations leave just two possibilities.

* If every degree is even, at most two edges have degree above two. Their graph is a forest. Eliminate the remaining relations from its leaves. The group is killed by two.
* Otherwise the exceptional edges form one circuit of length $\ell=s$, either three or four, with each of degree three. Indeed odd edges form a nonempty even graph with at most four edges, and any further increment preserving parity would cost at least two. There is just one effective relation beyond the degree-two identifications.

With at most seven vertices $s\le3$. The only circuit case requires $v=7$, $s=3$, $e=21$, $f=15$. Let the exceptional triangle of edges be $abc$. If the face $abc$ is present its generator occurs alone in its degree-two adjacency component, with coefficient one up to sign in the effective relation. Otherwise each of $ab,bc,ca$ has three third vertices chosen from the four remaining vertices. Some $w$ is chosen for all three. The faces $abw,bcw,caw$ form an entire degree-two adjacency component since each radial edge already has degree two. Their signs are consistent by orienting this disk coherently. Its free generator occurs exactly once in the effective relation. In either case eliminate that generator and the relation. The group left is killed by two.

Consequently any order above two requires at least eight vertices and $s\ge3$. This proves the lower bounds for order three.

In fact the torsion subgroup on at most seven vertices is either trivial or cyclic of order two. After reduction, every nonempty binary 2-cycle uses at least ten triangles. The same inequalities apply to its support because each used edge occurs at least twice and its columns remain rationally independent. Two independent binary cycles would give three nonempty supports counting every triangle in their union twice, so the union has at least fifteen triangles. At most fifteen independent columns fit on seven vertices, by the cycle rank of the complete graph. Thus each support has ten faces and uses the complete graph on six vertices. Two such graphs on seven vertices cover at most twenty edges, and a union of fifteen independent triangles needs at least twenty-one there. This contradiction bounds the binary kernel dimension by one. By the Smith form this counts the even factors of the reduced matrix. Passing back to a quotient preserves the claim.

### Excluding order four below the claimed counts

Suppose order four occurs and $e\le25$ or $f\le18$. The inequalities force $v=8$, $f\le18$ and $3\le s\le4$. In the single-circuit case the group before the final relation has at most one free generator, by finiteness after that relation. With none it cannot give order four. With one, its coefficient in the relation must have absolute value two. Indeed the coefficient is nonzero and at most three, and for an odd coefficient the 2-primary part is killed by two. For coefficient two there must also be a nonzero order-two term.

Write $F$ for the free generator's triangle component. At **every** exceptional edge, exactly two of the three incident triangles come from $F$, because the signed coefficient has absolute value two. The remaining triangle belongs to the same order-two component $N$ at each exceptional edge, since the relations agree up to sign in the direct sum. The two components share exactly the circuit edges.

[Lean](../../proofs/TorsionCircuit.lean) verifies this last algebraic step in both directions. In a free integer coordinate with binary coordinates modulo multiples of one relation, `four_iff` characterizes exact order four for absolute coefficient at most three. Under the assumed agreement up to sign, `circuit_iff` forces two equal signed free contributions and the same binary label on every third face. It also proves the converse. The matrix reduction and topological interpretation are mathematical arguments here.

Each edge in $F$ has degree two within it. The independent-column bound above gives $f_F\ge10$. In $N$ all ordinary edges occur twice and the $\ell$ circuit edges once, so $2e_N=3f_N+\ell$. Moreover the circuit cycle is outside the rational span of the boundaries from $N$. To see this, give the faces of $F$ the consistent signs of their free generator. Their signed sum has boundary zero on ordinary edges and coefficient of absolute value two on the circuit, hence equals twice the circuit up to orientation. Independence excludes any representation of this cycle by $N$.

Thus $f_N\le e_N-v_N$ and
$$
e_N\ge3v_N-\ell,\qquad f_N\ge 2v_N-\ell .
$$
The simple graph bound on $e_N$ implies $v_N\ge6$. So $f_F+f_N\le18$ is possible only at $\ell=4$, $f_F=10$, $f_N=8$. Then $F$ has six vertices and its graph is complete. Color a vertex red if it belongs to $F$, blue otherwise. Every triangle of $N$ has a same-color edge. Red-red edges in $N$ are shared and occur just once there, giving four incidences. At most two blue vertices remain and their one possible edge occurs at most twice. Six incidences cannot cover eight triangles. This proves the order-four lower bound.

[The Lean count proof](../../proofs/TorsionCounts.lean) verifies the numerical bounds from the reduced graph, incidence, rank, pivot and splitting hypotheses. In particular `order_three` and `order_four` derive all three coordinates. For a reduced order-four component with exactly 19 triangles, `tight_four` leaves only $(v,e,s)=(8,26,5),(8,27,3),(9,27,3)$. These numerical possibilities need not all occur. The proof assumes the structural inputs, including the color incidence inequalities.

### Attainment

The six-stage surface gives the first row. The [integer checker](../../lab/test_third_row.py) lists two eight-vertex witnesses. For order three we constructed a signed chain with boundary three times a triangle by completing the other edges in oppositely oriented pairs. For order four we changed the diagonal of two adjacent triangles in the eight-stage surface and added a five-triangle band. Direct integer pivots give one nonunit Smith factor, respectively 3 and 4. The [two-switch program](#one-loop-with-four-different-orders) below realizes both witnesses in one housing.

**Corollary.** The minimum number of triangles in a simplicial 2-complex with fundamental group $\mathbb Z/4$ is 19. Abelianization supplies the lower bound. For the upper bound replace $025,027$ by $057,257$ in the eight-stage projective plane, a diagonal flip in a disk. The five new triangles $012,024,047,127,147$ form a Möbius band. Each vertex link in this band is a path, its Euler characteristic is zero and its single boundary is the loop $0,1,4,2,7,0$. This boundary is precisely the intersection with the flipped plane. The marking above remains a cocycle after the flip and meets the loop only at $24$. The loop therefore generates the plane's fundamental group. It travels twice around the core in the band. Van Kampen gives $\langle a,b\mid a^2=1,\ a=b^2\rangle\cong\mathbb Z/4$.

## One loop with four different orders

Use one fixed housing. Slide between successful motions along the marked triangle $0\to2\to3\to0$. The challenge is to find the least positive number of repetitions that can be deformed continuously to the constant loop while holding its base motion fixed. Each point on a lap is itself an entire successful trajectory. These are loops in the solution space.

| Switch A | Switch B | Least repetitions |
|---|---|---:|
| off | off | No positive number |
| on | off | 3 |
| off | on | 4 |
| on | on | 1 |

Read the next two cap columns as the two middle settings. Use the smaller cap in each row with both off, the larger with both on. Thus A relaxes the final four rows and B the first four. Neither switch changes the shape or tightens anything.

| Weight digits | A alone | B alone |
|:---|---:|---:|
| 31322000 | 6 | 8 |
| 23012054 | 8 | 12 |
| 20031513 | 7 | 11 |
| 05122304 | 8 | 9 |
| 10204235 | 10 | 8 |
| 56204310 | 15 | 11 |
| 50462301 | 12 | 11 |
| 01432250 | 10 | 8 |

In the [weighted construction](stable_diagrams.md#a-weighted-construction) use $c=1/2$ and divide each row once by its larger cap $M$. At cap $b$ use allowance $(b+1/2)/M$. This gives a normalized support margin of at least $1/30$. There are **nine readings**, counting the horizontal one. The two switches change groups of four limits. Each edge of the marked triangle gives the same continuous family of physical solutions in every setting because the comparison uses a common normalized simplex and cap-independent witness paths. For inclusions under measurement error use the same actual cap whenever a row setting stays unchanged. The support margins alone protect the individual answers. The [mixed trade theorem](row_trades.md#seven-rows-or-eight-on-one-marked-loop) proves eight rows optimal at two positions per cap. Seven suffice with more positions. A [tabletop version](../puzzles/loop_game.md) prices individual triangle moves.

**Proof.** Check all 255 nonempty supports. At the bottom, mark directed edges $02,07$ with one and other increasing edges with zero. This is an integral cocycle since the only triangle using either is $027$, using both with opposite signs. Its value on the marked loop is one. At the middle settings the two complexes are the order-three and order-four witnesses above, the latter relabeled by sending the physical stages to $0,4,5,2,6,3,1,7$ respectively.

The [presentation checker](../../lab/turn_orders.py) contracts a spanning tree, gives each remaining oriented edge a generator and takes one boundary relator per triangle. Whenever a generator occurs once in a relator, solve for it and substitute into all other relators and the marked word. These are reversible presentation changes. Free reduction and cyclic permutation preserve the relator's normal closure. The resulting one-generator relators have lengths three and four, with marked exponents two and three modulo those lengths. Thus both orders are exact.

At the top both the third and fourth powers contract by inclusion. Concatenate a fourth-power contraction with the third-power contraction traversing each loop backwards. The four forward laps followed by three reverse laps reduce to one by cancelling backtracking at the fixed basepoint. **The face $023$ is still absent.** This is a consequence of how other triangles fit together. No single sequence of only relaxations can pass through both middle answers for this same loop, since its next finite order must divide its previous one. The [general criterion](loop_panel.md#the-general-criterion) treats many marked words together.

### Five additive tests for each individual design

When a switching mechanism is unnecessary, the next rows reproduce each extremal complex on its original labels. Use the indicated cap for each row and include the separate horizontal control.

| Order | Weight digits with caps |
|---:|:---|
| 3 | 31322000 (6), 23012054 (8), 00312154 (8), 20031513 (7), 05122304 (8) |
| 4 | 13020245 (8), 51036240 (11), 50630421 (11), 05321420 (8), 00235124 (9) |

Five is optimal **for the exact supports of each of these two witnesses**. Take the minimal nonfaces, 23 and 27 respectively. Connect two when their multiset sum equals that of two legal faces. They cannot be rejected by the same row by the [pair argument](#pair-conflicts). Exhausting the colorings finds no four-coloring for either graph. The five rows certify the other direction. This says nothing about smaller representations after changing the triangulation or replacing it by a homotopy equivalent space.

To discover rows we enumerated maximal independent sets in the conflict graph. For each set we tried minimizing the cap with nonnegative weights, requiring each listed nonface to exceed the cap by at least one and every legal triangle to fit. We cleared denominators and sought a five-set cover. To share the rows, try permuting the second witness's vertices, price each of the ten candidate rows at its maximum legal triangle sum on each side, and retain a subfamily rejecting every minimal nonface on both sides. The [exact tests](../../lab/test_third_row.py) check the resulting integers, the two group presentations and the obstruction independently of the optimization. No optimality is claimed for the combined housing.

## Why seven stages and four rows still fail

On at most seven vertices any nonzero first-homology torsion gives a degree-one class with nonzero mod-two square. Indeed the torsion is killed by two, so choose a homomorphism to $\mathbb F_2$ nonzero on a torsion summand. The corresponding class cannot lift to coefficients $\mathbb Z/4$, since every element killed by two there reduces to zero. The obstruction to lifting is precisely its square. Explicitly, lift each edge label of a representing cocycle to 0 or 1 in increasing vertex order. On each triangle the coboundary divided by two reduces modulo two to the product of the first and second edge labels. If that product cochain were exact we could correct the lift by twice an edge cochain.

This reduces the remaining lower bound to a small finite test. We handle **both intersections and unions** of at most four additive row complexes on seven vertices. A smaller instance can always be padded with vertices rejected by every row.

### Enumerating the potential squares

Extend the edge cocycle arbitrarily to the complete graph. Call a triple bad if its three edge labels sum to one modulo two. Every face triangle is good. Adding a vertex coboundary does not change any bad triple, so gauge all edges out of vertex 0 to zero. Then label $ij$ is exactly the badness of $0ij$ for $0<i<j$.

The [enumerator](../../lab/third_row.py) grows these bad families one vertex at a time. Try all labels from the new vertex except the fixed zero edge. Relabel each family by increasing vertex incidence count, trying every permutation within ties to take the lexicographically least family. This loses no extensions. Every restriction to earlier vertices can be relabeled to its representative and gauged again before adding the new labels.

On all good triples compute the kernel of the binary triangle boundary. If the square is nonzero on a complex with these labels, it evaluates to one on some binary cycle supported on its triangles, by linear duality over a field. Enumerate kernel combinations with odd evaluation, retaining inclusion-minimal supports $T$. Some such $T$ must be present. This works even in higher-dimensional complexes since we only need a detecting 2-cycle.

### Pair conflicts

Let $B$ be the bad triples. For an intersection each member of $B$ needs a rejecting row. Two of them cannot share this row if their multiset sum equals the multiset sum of two members of $T$. Both totals would be equal, while only the former would exceed twice the cap. For a union reverse the roles. Each member of $T$ needs an accepting row and all bad triples fail every row. It suffices to check distinct pairs on each side, since a repeated triple cannot have the same multiset sum as two distinct triples.

These conflicts give graphs requiring a proper coloring by rows. The checker tries all colorings up to first occurrence of each color. Neither direction admits four colors on any candidate.

| Vertices | Bad families up to relabeling | Families with a detecting cycle | Minimal supports of sizes 10, 12, 14 |
|---:|---:|---:|---:|
| 6 | 16 | 1 | 1, 0, 0 |
| 7 | 54 | 5 | 6, 40, 13 |

This rules out $H_1$ torsion. To see why unions also matter, use [combinatorial Alexander duality](https://arxiv.org/abs/0710.1172). On seven vertices $H_2$ torsion corresponds to torsion in $H^2$ of the dual, hence to $H_1$ torsion there. The dual of the intersection is a union of row complexes because $w(V\setminus S)>b$ means $w(S)<w(V)-b$. Vacuous rows can be discarded. Strict comparisons obey the same pair conflicts. In higher degrees the dual cohomology has degree at most one and is torsion-free. The same duality excludes all torsion below six vertices, using the first row of the analytic theorem for degree one.

Together with the [two-row classification](two_rows.md) this proves the claimed tradeoff. We permit nonnegative row weights, so unused rows and always-rejected stages can pad the positive examples.

## Discovery and checks

We first sampled points on a triangular integer lattice of fixed coordinate sum and tested triple boundaries and binary products. A nine-stage example survived. To compress it we reversed the obstruction search on eight vertices. We assigned bad triples to three colors and searched separately for one separating inequality per color, requiring the detecting cycle to pass. The published integer rows can be checked without that optimization. The [scalar and vector quota conventions](https://arxiv.org/pdf/1104.4324#page=2) differ here because a vector quota accepts a face if any row accepts it. [Adamaszek's small flag enumeration](https://arxiv.org/abs/1208.3892) instead determines complexes by all cliques of an edge graph. Our tests use the actual triple costs.

Run **python -B lab/test_third_row.py** for both surfaces, direct cup evaluations, Smith factors, the obstruction census and the two further extremal complexes. **python -B lab/third_row.py** prints the census alone. The seven-vertex row obstruction uses exhaustive computation. The small-complex bounds use the analytic argument above. Run **python -B lab/check_station.py** to audit the stated Lean conclusions. The full proof is not formalized. There are no fabrication or player trials. The existence of a torus with three rows remains separate.
