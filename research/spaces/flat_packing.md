# Counting dial positions when the trials have no names

Suppose one apparatus must select every simplicial complex on $n$ labels. We can drop the requirement that a named trial survive for each face. Ask only that the **maps on reduced homology** agree as the limits grow. How much does this save on controls?

For $n\ge3$, with two positions per reading the exact minimum is **$2^n-1$ readings**. With three positions it is **$2^{n-1}$**. Both answers match what is needed to keep all the named trials and their full topology. More generally, for every fixed $k\ge2$ the exact answer for all sufficiently large $n$ is
$$
\boxed{\left\lceil\frac{2^n-1}{k-1}\right\rceil.}
$$

For example, **21 four-position controls** suffice for all complexes on six labels. Twenty cannot work even for the weaker observation. This counts separate upper-limit comparisons. Each comparison may have its own fixed scale. We bound the number of settings, leaving the available span unrestricted.

With unrestricted positions we give a different result. A [menu of paths between two stations](#several-paths-between-two-stations) has an exact control count. The same calculation [improves some lower bounds](#more-independent-obstructions) for the complex problem.

## Counting changes between consecutive settings

Use the [face selection experiment](face_meters.md#what-must-be-preserved). Each request is a downward closed family of nonempty subsets of $[n]$, possibly empty. Increasing the family must weakly increase every chosen threshold. The underlying legal paths, their readings, and any permanent restrictions are fixed. On reduced homology in degrees zero and higher over $\mathbb F_2$, require a natural isomorphism from the requested diagram to the diagram of affordable timed solutions. In particular a common base class has consistent images at all higher requests. Matching the dimensions of the groups separately would be weaker.

A reading taking $k_j$ distinct threshold settings on these requests can be represented by $k_j-1$ monotone bits, one per jump in the ordered list. Each bit tests whether the setting is past that jump. This preserves and reflects every coordinatewise comparison. We use the bits for counting only.

**Lemma.** For any set $E$ of $m$ distinct nonzero binary columns, embedding the inclusion order of its flats in a Boolean cube requires exactly $m$ bits.

A flat is the intersection of $E$ with a linear span. Its membership indicators give the upper bound. For the lower bound consider any monotone order embedding. For each bit put $S=\{v:\text{the bit is on at the singleton flat of }v\}$. Take a uniformly random linear functional $\lambda$ on the span. Write $H$ for its zero set in $E$. For every $v$ with $\lambda(v)=1$, some bit is on at $v$ and off at $H$, since the singleton is not contained in $H$. By monotonicity this requires $v\in S$ and $\lambda=1$ throughout $S$.

A nonempty $S$ of rank $a$ can witness at most $|S|$ such demands. If consistent, the prescribed evaluations have probability $2^{-a}$, by taking a basis of $S$. In this case $S$ lies in the positive half of its span, so $|S|\le2^{a-1}$. Thus each bit covers **at most half a demand in expectation**. Empty $S$ covers none. The expected demand is $m/2$, proving the lemma.

**Equality detail.** With exactly $m$ bits all their sets $S$ must be nonempty, and positive atoms in the covered sets must never overlap for any functional. Any overlap wastes expected capacity. In particular no two sets can be nested, since a functional positive throughout the larger one exists by equality. Thus if these bits arise by splitting dials, they must come from different dials. Two jumps of a single dial have nested on-sets.

In particular a graph merger menu needs one two-position control per edge. Giving each edge a membership bit and applying the [diagram construction](face_meters.md#one-adjustable-reading-per-grade-coordinate) attains this.

## Why all face sizes count

Write $D_r$ for the family of sets of size at most $r$, with $D_0$ empty. A monotone bit can vary in at most one interval $[D_{r-1},D_r]$. A change anywhere in that interval forces a change between its endpoints.

For $2\le r\le n$ take the boundary columns of the $r$-sets in reduced simplicial chains. These are distinct nonzero binary vectors. At the base $D_{r-1}$ they represent homology classes in degree $r-2$. Adding a collection of $r$-sets kills precisely the span of its columns. There were no chains one dimension higher at the base. Restrict the requests to additions given by flats of these columns. A comparison of two limit vectors forces inclusion of the corresponding kernels, because both maps out of the base factor along actual inclusions. This forces inclusion of the flats by closure. Conversely inclusion of flats gives monotone settings. The lemma requires at least $\binom nr$ changing bits in this interval.

For $r=1$ look at the images in $\widetilde H_0(D_1)$, identified with even binary vectors on $n$ points. A subset of at least two vertices contributes exactly the even vectors supported there. Their supports recover the subset. The smaller subsets contribute zero. Equal settings give identical images, so there must be at least $2^n-n$ distinct settings. For $n\ge3$ this exceeds $2^{n-1}$, requiring $n$ changing bits.

Adding the disjoint requirements gives
$$
\sum_j(k_j-1)\ge 2^n-1 .
$$

For upper bounds, any partition of the nonempty subsets into chains of at most $c=k-1$ elements gives an actual realization using one $k$-position control per chain. Use the [integer row construction](../tracks/detents.md#the-product-test), whose required span is finite, and the [weighted slots](face_meters.md#weighted-slots) in a three-dimensional solid. All trial paths and the full natural homotopy comparison are preserved. The model uses exact travel limits and permits boundary contact. For two positions use singleton chains. For three positions pair each nonempty subset avoiding label 1 with that subset enlarged by label 1, leaving the singleton of 1. This proves the first two exact answers.

## Removing the empty set from a chain partition

The classical [chain partition theorem of Lonc, as stated by Tomon](https://arxiv.org/pdf/1509.07346#page=16) gives, for each fixed $c$, a partition of the entire Boolean lattice into chains of size $c$ except possibly one for sufficiently large dimension. Split off complete chains from the exception if necessary. If $2^n$ has remainder other than one modulo $c$, deleting the empty set leaves exactly $\lceil(2^n-1)/c\rceil$ chains for $c\ge2$. Remainder one needs care. The exceptional singleton need not be the empty set.

Here is an explicit repair. Assume $c\ge3$ and $2^n\equiv1\bmod c$, so $c$ is odd. Put $q=2c-2$. For sufficiently large such $n$, divide the labels into $q$ groups each large enough for Lonc's theorem and with each size a multiple of the multiplicative order of 2 modulo $c$. One can choose the first $q-1$ sizes equal to a fixed large multiple and use the remaining labels for the last group. Each group now has complete $c$-chains and one singleton $S$. Complement that group's partition if needed so $S$ is nonempty. Denote the chain containing the empty set in each factor by $0<1<\cdots<c-1$. The only comparison needed with its exceptional point is $0<S$.

Partition the whole lattice by the products of these local parts. Whenever a product uses a complete chain other than the designated one, partition along such a coordinate. It remains to treat the product of $q$ copies of the designated chain plus $S$, omitting the all-zero point. Call the positions occupied by chain entries the active coordinates of a block. Other entries are $S$. Any block with an active coordinate can be partitioned into lines of length $c$ along that coordinate.

1. Make one chain of $c$ points using, in reverse order, the points with first $j$ coordinates zero and all others $S$, for $0\le j<c$. The block with no active coordinate is finished. For each $1\le j<c$, the block with active coordinates $1,\ldots,j$ now has one point already used.
2. For each such $j$, successively activate coordinates $q,q-1,\ldots,j+1$. Before reaching the fully active block, these routes of blocks are disjoint, since the first inactive coordinate is $j+1$. On a route, consider the current block with one point already used. Choose an active axis on which that point reads zero. Partition along this axis, leaving a line missing its bottom point. Complete that line using a point from the next block. Take the used point's coordinates, change the newly activated $S$ to zero, and optionally change the selected axis from zero to one. The replacement is below all remaining line points since the smallest remaining axis reading is one.
3. In the first $j$ steps use axes $1,\ldots,j$ in order, making the optional change each time. There are enough steps since $q-j\ge j$. On subsequent steps use axis $q$, which has already been activated at zero, without the optional change. The fully active block thus has one used point for each $j$, with first $j$ coordinates one and all others zero.
4. Together with the excluded all-zero point, those points form a chain of size $c$ in the slice with last coordinate zero. Use the same chain in each other last-coordinate slice. Partition everything off those chains by lines along the last coordinate. This works because the removed pattern in the other $q-1$ coordinates is identical across slices.

This proves the optimum for every fixed number of positions and sufficiently many labels. The proof gives no sharp starting dimension.

**Four positions.** Take $c=3$. Two labels already provide the chain $\varnothing,\{1\},\{1,2\}$ and a nonempty singleton. For even $n\ge8$ take $q=n/2$ such factors. The repair works unchanged with any $q\ge2c-2$. For odd $n\ge3$ add a final one-label factor to the two-label groups. Partition each product containing a full three-chain along that chain. The exceptional product is a two-chain, so deleting the empty set gives the optimum. For $n=6$ the [explicit certificate](../../lab/test_flat_packing.py) partitions all 63 nonempty sets into 21 triples. The sole exception for $n\ge3$ is four. Five dials would need all fifteen jumps, making every layer tight. The six bits in the second layer would then have to come from six different dials by the equality detail. This is impossible and [six controls suffice](../tracks/detents.md#two-sharp-examples).

## Several paths between two stations

Now drop any restriction on the number of positions per reading. In the [graph merger experiment](flat_orders.md#from-a-menu-of-mergers-to-a-lattice) take $b\ge1$ paths of lengths $\ell_1,\ldots,\ell_b\ge2$ between the same two stations, with pairwise disjoint interiors. Optionally include a direct edge $z$ between the stations. The exact minimum number of adjustable readings is
$$
\boxed{\sum_i(\ell_i-1)+\left\lceil b/2\right\rceil}
$$
with or without that edge. In particular the excess over rank is $\lceil b/2\rceil-1$.

Use the [binary order test](flat_orders.md#the-binary-order-theorem). A row is a total order of edges. For each functional every positive edge must occur in the all-positive prefix of some row. The possible positive sets are exactly the choices of edges having a common parity on every path, with $z$ positive precisely for odd parity if present. Indeed color one end zero, propagate vertex colors by switching across positive edges, and use the colors as the coefficients of a linear functional on edge columns. Common parity gives the same color at the other end along every path. Conversely every such functional has this property by telescoping.

**Construction.** Pair off the paths, leaving one extra donor when $b$ is odd. In each pair call one path the donor and the other the recipient. On a recipient pick one edge $e$ to omit as a row leader. For each other edge there make a row beginning with that edge followed by $e$. On every donor make a row per edge beginning with that edge, followed by $z$ if present and then by its recipient's omitted edge if paired. Complete the orders arbitrarily.

Every leading edge witnesses itself. An omitted positive edge at even parity has a positive companion on its path. At odd parity each donor has a positive edge, so its row witnesses $z$ when present and its recipient's omitted edge whenever positive. This gives the displayed count.

**Necessity.** A functional positive only on a pair in one path forces at least one edge of that pair to begin a row. Thus at least $\ell_i-1$ rows begin on path $i$. Call a path tight if it has exactly that many. It has one omitted edge, and every leading edge occurs first exactly once. Testing each such leader with the omitted edge forces the latter **second** in its row.

Write the total row count as $\sum_i(\ell_i-1)+x$. If there are $h$ tight paths, then $x\ge b-h$. We also have $x\ge h$. To see this choose exactly one positive edge per path and declare $z$ positive if present. No tight path row can witness an omitted edge under this choice, because at most one of its first two edges is positive. On each other path having $t_i$ rows choose an edge that starts the fewest rows. This leaves at most $\lfloor t_i/\ell_i\rfloor\le t_i-(\ell_i-1)$ potentially useful rows there. Including rows starting with $z$, at most $x$ potentially useful rows remain.

If $x<h$, process these rows one at a time. In each find the first edge on a tight path whose choice has not yet been made. Choose a different edge of that path to be positive. The row now stops before it can witness anything on any still undecided path. At least one tight path is left undecided after all rows. Choose its omitted edge positive and finish the other choices arbitrarily. That edge has no witness, a contradiction. Thus $x\ge\max(h,b-h)\ge\lceil b/2\rceil$ as required.

### The price of a shortcut with three positions

With three positions per reading the same optimum holds, **except that a shortcut and even $b$ together require one extra reading**. With four positions the original optimum always holds.

To see sufficiency, score the explicitly required prefixes in decreasing positive integers and give all remaining elements zero. Give each flat the maximum of its members' scores, using zero for the empty flat. A prefix of length two requires only three positions. If $b$ is odd, let the unpaired donor alone handle $z$, omitting $z$ from every other required prefix. For even $b$ a separate reading for $z$ likewise suffices. With four positions use the original prefixes of length at most three.

For necessity suppose $b$ is even, $z$ present, and the unrestricted optimum attainable with three positions. Label the positions $0,1,2$. Sort each coordinate's singleton scores in decreasing order, breaking ties arbitrarily. These orders must pass all tests. Here $x=b/2$, so $h=x$. No row can begin with $z$, as that would force $x\ge b-h+1$. This holds for every tie-breaking, hence $z$ cannot even tie for highest score.

Fix the choices on nontight paths as in the lower bound. On each tight path choose a leading edge positive. Some coordinate must put $z$ strictly above the whole zero flat. It cannot come from a tight path row because its omitted second edge is negative. This coordinate must score $z$ at one, since a score of zero cannot strictly separate it and two would be highest. All omitted edges therefore score zero in this coordinate. It can never witness any of them. Discard it from the potentially useful rows and redo the adversary argument with the nontight choices unchanged. Fewer than $h$ rows remain, giving the contradiction.

## More independent obstructions

The same graph calculation gives another packing for the [unrestricted homology bound](flat_prior.md#packing-excess-into-the-homology-lower-bound). Use $n\ge6$, $r=\lceil n/2\rceil$ and $d=\binom{n-1}{r-1}$. Index a basis of boundary columns by the $(r-1)$-subsets of labels other than a fixed apex. The basis column is the boundary of that set joined to the apex. A nonbasis $r$-set has as its binary support all its $(r-1)$-subsets.

Choose a core $J$ of size $r-1$ avoiding a reserved triple of labels. For each member $a$ of the triple take the nonbasis column $J\cup\{a\}$. Their supports share coordinate $J$ and otherwise are disjoint. Together with all their basis units they form exactly three paths of length $r$ between common endpoints with the direct edge present. To see this, take $J$ as the direct edge and the $r-1$ other units on each path as its first edges. Their sum with $J$ gives the closing edge. The rank is $3r-2$ and the excess is one.

Each block with disjoint coordinates contributes independently. Keep all the basis columns and just the selected extra columns. Restriction cannot increase order dimension, since its flats embed by closure in the full configuration. A functional supported on one block can use only rows starting there. The same holds for each leftover basis unit. Summing gives $d$ plus the number of blocks as a lower bound. This is the binary case of [Baker's additivity for bounded products](https://math.berkeley.edu/~gbergman/papers/poset_dim.pdf#page=7).

**Batches.** Reserve disjoint triples in order starting at index $j=0$. In batch $j$, cores must contain the previous $3j$ labels and avoid the current triple. Each coordinate used by this batch contains at least two labels of each previous triple. The batch for that earlier triple used at most one. Thus different batches do not conflict.

Within a batch there are $N_j=n-4-3j$ free labels and each core takes $r-1-3j$ of them. Apply the [Graham–Sloane residue construction](https://fanchunggraham.ucsd.edu/ron/papers/80_05_constant_weight.pdf#page=1). Give free labels distinct residues modulo $\max(1,N_j)$ and keep a largest class by residue sum. Two distinct cores then cannot differ by one exchange. Sharing a coordinate would require such an exchange. We obtain the lower bound
$$
d+\sum_{j=0}^{\lfloor(r-1)/3\rfloor}
\left\lceil\frac{\binom{N_j}{r-1-3j}}{\max(1,N_j)}\right\rceil.
$$

At large $n$ the first batch alone adds asymptotically $d/(8n)$. Each fixed successive batch adds asymptotically one eighth as much as the preceding one. Taking arbitrarily many fixed initial batches gives a lower limit of at least $1/7$ for the guaranteed excess divided by $d/n$.

A finite certificate can improve this. After the batches, visit all cores in lexicographic order and take the first lexicographic triple giving a disjoint block when possible. Here are the resulting lower bounds, compared with the separate subdivision packing. Take the larger answer. The two packings can overlap.

| Labels | Rank | [Subdivision bound](flat_prior.md#packing-excess-into-the-homology-lower-bound) | Batches with greedy additions |
|---:|---:|---:|---:|
| 7 | 20 | 21 | 22 |
| 8 | 35 | 37 | 37 |
| 10 | 126 | 130 | 130 |
| 11 | 252 | 257 | 258 |
| 12 | 462 | 471 | 475 |
| 13 | 924 | 938 | 947 |
| 14 | 1716 | 1742 | 1760 |

## Checks and scope

Run **python -B lab/test_flat_packing.py**. The [five tests](../../lab/test_flat_packing.py) exhaust the bit capacity inequality through four-dimensional binary columns, check the repair lines for chain sizes 3 through 14 and partition the entire punctured eight-label cube for triples. They include the six-label certificate, compare the path count formula with independent order search on small graphs, check the supplied orders on larger ones against all cuts, and reconstruct the packed boundary supports through fourteen labels. The greedy computation takes the first maximum residue class encountered when listing the free subsets lexicographically.

[Tomon's work on equal-size chains](https://www.sciencedirect.com/science/article/pii/S0012365X15003106) concerns partitions of the whole Boolean lattice. The deletion step above handles the missing empty trial. For a complementary experiment see [span at minimum width](detent_width.md). For order dimension and the scope of the literature search see [the historical comparison](flat_prior.md#historical-boundary). The statements here are mathematical arguments with small computational checks. They do not claim historical priority, Lean certification, a general optimum for unrestricted readings, or measured performance of a physical housing.
