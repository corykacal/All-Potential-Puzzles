# Which timing data were already studied?

The [sharp timing theorem](face_trade.md) combines a familiar obstruction from block designs with a topological requirement. This note separates those ingredients and gives a second example where **every pair belongs to exactly two triples** on both boards. That extra symmetry makes the change in homology visible by counting connected components.

## The design problem inside the timing problem

In the [gate puzzle](face_gate.md) a shortest play switches each number on once and releases the gate G once. Before release the selected numbers must form a face of a complex $L$. Observing the exact slots of G and up to $k$ labels over all shortest plays recovers the integer counts $c_s(D)$ of size-$s$ faces containing each tracked set $D$. The gate position identifies $s$. The timing theorem proves the converse using inclusion-exclusion.

For a fixed $s\ge k$ the counts at exactly order $k$ imply all smaller orders. For $|D|=d<k$ count the intermediate sets between $D$ and each size-$s$ face containing it.

$$
\binom{s-d}{k-d} c_s(D)
= \sum_{T\supseteq D,\ |T|=k} c_s(T).
$$

Cancel shared faces in a differing layer. The two remaining families form a trade of strength $k$ and block size $s$. Its **foundation** consists of the labels appearing on either side. The classical bounds give at least $s+k+1$ labels in the foundation and at least $2^k$ blocks per side. See [Hwang, *On the structure of (v,k,t) trades*](https://doi.org/10.1016/0378-3758(86)90131-X) and [Ghorbani, Kamali, Khosrovshahi and Krotov, Lemma 4](https://arxiv.org/pdf/1810.02296#page=6). Here the literature's block size and strength are written $s$ and $k$ respectively.

There is a direct check on the foundation bound. If at most $k$ labels of the foundation lie outside a chosen block, use inclusion-exclusion to count blocks avoiding those labels. Exactly one side contains that block, a contradiction. Also $s>k$ since smaller blocks can be tested individually. This already forces $2k+2$ numbered labels for any difference. A minimum trade alone can leave both complexes isomorphic. In the parity construction, swapping the labels in one pair exchanges the two families. The shared asymmetric faces in the timing theorem force the Betti numbers apart. Its separate $k=1$ argument rules out the smallest trade as a topological witness.

## A pairwise example with constant degrees

[Cameron and Pike, proof of Theorem 3, pp. 14–15](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p57/pdf/#page=14) use a four-for-four exchange of triples to join components of a block intersection graph in a twofold triple system. This gives a close precedent for changing connectivity at fixed pair counts. The following independent instance needs only the elementary exchange and can be checked without any existence theorem.

Use nine labels $0,\ldots,8$. Include every vertex and every edge, the following triangles, and no higher simplices.

* Take the four triangles on $0,1,2,3$.
* Put $4,5,6,7,8$ around a pentagon. For every side take its two endpoints together with either 0 or 1. For every diagonal take its two endpoints together with either 2 or 3. Include both choices each time.

This gives 24 triangles. A pair of low labels occurs twice on the tetrahedron, a pair of pentagon labels twice on its side or diagonal, and a mixed pair twice via the two incident sides or diagonals. Make the second design by the exchange below. Each string denotes the set of its digits.

| Remove | Add |
|---|---|
| 045, 156, 246, 012 | 015, 024, 126, 456 |

Each affected pair appears once in each column and every added triangle is new. Both complexes thus have identical integer counts through order two. Each label belongs to eight triangles.

Build a graph on the triangles by joining those with a shared edge. As every edge occurs exactly twice, a mod-two 2-cycle has equal coefficients on adjacent triangles. Every assignment constant on the components works. There are no tetrahedra to supply boundaries. Hence $\beta_2$ over the field of two elements equals the number of components.

Initially the components are a complete graph on four nodes and two pentagonal prism graphs on ten nodes each. In each prism the layers correspond to the two choices of low label. The diagonals themselves form a five-cycle. Deleting 012 leaves a connected triple of nodes. Deleting 045 and 156 leaves two four-node paths with three matching edges between them. Deleting 246 leaves the other prism connected. The new triangle 024 touches all three surviving groups via 02, 04 and 24. The other new triangles meet them via 01, 12 and 45 respectively. Thus $\beta_2$ falls from three to one.

With G added there are $511+(1+9+36+24)=581$ visible positions and $2\cdot9!+24\cdot3!\cdot6!=829{,}440$ shortest plays on each board. By the [solution-space calculation](face_path_space.md) the change in $\beta_2$ transfers to monotone solutions.

## Why nine numbers are necessary here

**Claim.** For simple triangle families with every pair in exactly two triangles and no higher simplices, ten switches including G is the least size at which the mod-two second Betti number can vary. For comparison the [seven-switch census](face_twin_census.md) allows the counts to depend on the pair.

Suppose a triangle graph is disconnected. Color the triangles of one component red and all others blue. Give each numbered pair the color of its two incident triangles, which agree because they are adjacent. At any label, each color present needs at least three neighbors. Indeed a pair of that color lies in two distinct triangles with different third labels. At least one label sees both colors since the graph of numbered pairs is complete. Thus $n\ge7$. Also $n(n-1)/3$ is the total triangle count, ruling out $n=8$.

At $n=7$ each mixed label has three neighbors of each color. If all labels were mixed, the red degrees would sum to 21, impossible. Let one label see only red. Every label now sees red, so each label incident to blue has exactly three blue neighbors. Those neighbors form a blue triangle in the pair graph. Indeed the two blue triangles on each blue pair must use both other neighbors. Consequently the blue pairs form disjoint complete graphs on four labels, hence exactly one such graph.

Each of those four labels has just three red neighbors, the outer three labels. For each of the four, the same argument forces a red triangle with each pair of outer labels. Each outer pair then belongs to at least four triangles, contradicting the required two. This excludes a disconnected triangle graph below nine numbers. The example realizes both connected and disconnected graphs at nine. The argument concerns $\beta_2$ over the field of two elements and leaves other observables open.

## Related statistical questions

* [Young, Petri, Vaccarino and Patania, Figure 4](https://arxiv.org/pdf/1705.10298#page=4) study Betti numbers under a simplicial configuration model fixing vertex degrees in maximal facets and facet sizes. The gate records labeled incidences in every face size, including subfaces.
* [Bresler et al., Theorem 1.4](https://arxiv.org/pdf/2502.14988#page=4) study recovery of a random uniform hypergraph from its weighted pair projection. For one size layer those weights are precisely $c_s(\{i,j\})$. Their probabilistic recovery question allows exceptional deterministic pairs such as the one above.
* [Finucane, Peled and Yaari](https://arxiv.org/abs/1201.4960) construct permutation families with uniform low-order positional marginals. Here two histograms have to agree with each other. They can be highly nonuniform. For example, G can never be first.

## Varying the start and finish

The gate design ties the ordinary configuration space to a suspension of the solution type. [Gaucher's topological globe](https://arxiv.org/pdf/0710.3553#page=2) already gives a direct abstract model of that relationship. Its underlying space collapses the two ends of $Z\times[0,1]$ separately. The distinguished executions traverse a fixed $z\in Z$ with increasing reparametrization. [Ziemiański, Propositions 5.3 and 5.6](https://arxiv.org/pdf/1502.04498#page=9) gives a past-link calculation and realizes arbitrary finite simplicial homotopy types for a chosen pair in a cubical model.

Multiple endpoint pairs require care. [Dubut, Goubault and Goubault-Larrecq](https://jeremydubut.com/papers/icalp15.pdf) study how homology changes when traces are extended. [Raussen](https://arxiv.org/abs/1812.09507) and [Ziemiański](https://arxiv.org/abs/1805.05061) organize path types across a directed space. These settings have a common directed structure. A puzzle that requires each switch to move monotonically **towards the selected finish** makes a different comparison. Going from group A through group B to group C raises and lowers the B switches. A direct monotone trip from A to C leaves those switches off. Thus concatenation need not give a legal direct trip, and reversing the endpoints reverses the paths. The independent data in this model belong to unordered pairs.

In directed motion planning, [Tanaka](https://doi.org/10.12775/TMNA.2025.003) constructs a continuous choice of directed paths on regular CW complexes with their face-poset stratification. In the [station construction](face_atlas.md) the request is to prescribe the homotopy type of the whole set of optimal paths for each station pair while preserving an independently chosen global type. Choosing one path for each of finitely many isolated pairs would impose no continuity constraint across them.

These references give precedents for individual ingredients. The review establishes no priority claim for the combined timing, topology or mechanism statements.
