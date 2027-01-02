# When can the number of controls equal the rank?

Take four stations around a square. The player can ask which pairs of winning motions deform into one another. A designer wants to select every merger pattern obtainable by opening any subset of the four sides and one diagonal. **Three adjustable travel limits suffice. Add the other diagonal to the menu and four become necessary.** The distinction is a property of the entire menu. No single challenge requires the player to use both diagonals.

Here is a general criterion. For any finite connected simple graph on $n\ge2$ stations the lower bound of $n-1$ adjustable limits is attained **if and only if the graph is outerplanar**, meaning it has a drawing without crossings with every station on the outer face. The actual puzzle housing can use three dimensions. The drawing condition concerns the graph of requested mergers.

The proof gives a result independent of puzzles. For a finite simple binary matroid of positive rank, the order dimension of its lattice of flats equals its rank exactly when it admits an outerplanar graph representation. We give an explicit test via binary coordinates, a polynomial recognition algorithm, two independent finite searches and the [Lean proof of the rank criterion](../../proofs/FlatLattice.lean). Historical priority is open.

## From a menu of mergers to a lattice

Use a fixed machine with common initial trials and scalar upper limits on fixed readings. At the bottom each trial succeeds and lies in its own path component of the successful motion space. A request lists edges to open. The trials must be in the same component exactly when the corresponding vertices are connected by open edges. Enlarging the requested edge set can only raise limits. Other costs and individual paths between trials are outside the comparison.

Complete each open edge set by including every available edge whose ends already communicate. The resulting closed sets are the **flats** of the graph. For any two distinct flats $X,Y$ with $X\not\subseteq Y$, choose an edge of $X$ missing from $Y$. Its ends merge at $X$ and remain separate at $Y$. The limits of $X$ cannot be coordinatewise at most those of $Y$, since all affordable deformations would persist. Thus the selected limits embed the flats in a product of chains, preserving and reflecting inclusion. The minimum number of factors is the **order dimension**.

Conversely take any such embedding using integer ranks. At each flat use a discrete complex with one vertex per component. When the flat grows, map each component to the one containing it. These maps commute. The [graded solid construction](face_meters.md#one-adjustable-reading-per-grade-coordinate) uses one adjustable projection per factor. All remaining comparisons are fixed. The [natural comparison with this diagram](filtration.md#the-finite-diagram-theorem) identifies the images of the initial trial components at every setting. For any request use its closure. This proves equality between order dimension and the minimum adjustable count. Compare the more general [solver for arbitrary merger tables](resource_dimension.md#the-exact-solver-for-arbitrary-merger-tables).

## The binary order theorem

Let $E$ be a nonempty finite set of distinct nonzero vectors spanning a $d$-dimensional space over the two-element field. A flat is $E$ intersected with the span of a subset. In the graph case take a column with ones at the two endpoints of each edge. Summing along a path gives the column of the endpoint pair. Conversely sums of edge columns have even parity on every connected component. This proves the closure rule above and gives rank equal to vertices minus components, using a spanning forest.

**Order test.** The order dimension of the flats is the least number of total orders of $E$ such that for every linear functional $\lambda$ and every $v$ with $\lambda(v)=1$, some order puts $v$ before **all** vectors on which $\lambda$ vanishes.

Indeed, from a chain embedding order the singleton flats by decreasing coordinate in each factor. The zero set in $E$ is a flat missing $v$, so some factor puts $v$ strictly above that entire flat. Conversely give earlier vectors higher positive scores in each order. Give each flat its maximum score in each order, with zero for the empty flat. If $v\in X\setminus Y$, a functional vanishing on $Y$ and taking value one on $v$ exists by extending a basis. Its witness order puts $X$ strictly higher than $Y$. This proves the test.

The first entries of the orders must span. Otherwise a nonzero functional vanishes on all of them. It is one somewhere in $E$, contradicting the test. Thus at least $d$ orders are needed. At equality the first entries form a basis.

**Criterion.** Exactly $d$ orders suffice if and only if some basis chosen from $E$ makes the coordinate supports **laminar**. This means that two supports are either disjoint or one contains the other.

### Why a crossing forces an extra order

Use the leading basis for coordinates. Write row $i$ for the order starting with basis vector $i$. Applying the test to a single coordinate $i$ forces every support containing $i$ ahead of all supports missing it in row $i$. No other row starts with a positive entry for that test.

Let supports $F,G$ share $i$ and let $j\in G\setminus F$. The functional $x_i+x_j$ is one on $F$ and zero on $G$. Only rows $i,j$ start with positive entries. Row $j$ already puts $G$ first among the two. Thus row $i$ puts $F$ before $G$. If there is also $k\in F\setminus G$, the same argument using $i,k$ gives the reverse order in row $i$. This is impossible.

### Why nesting suffices

In row $i$ put all supports containing $i$ first, ordered by increasing size. Put the rest in arbitrary order. The first entries are the singleton supports. In the containment forest of the laminar family, the immediate children of a nonsingleton partition it because all singletons occur.

For $\lambda(F)=1$, descend from $F$ to a child of odd evaluation and repeat until reaching a singleton $i$. Such a child always exists by additivity. All supports containing $i$ up through $F$ are on that descent. Hence the prefix of row $i$ ending at $F$ contains only positive entries. This proves the order test.

In fact **the same rows** that pass the single-coordinate and two-coordinate tests already work for every functional when their first entries give the coordinate basis. The argument for a shared $i$ and an extra $j$ forces smaller nested supports before larger ones in each row containing them. The descent then works without reordering. See [the precise Lean scope](#what-lean-checks).

## Outerplanarity

Given a laminar basis, order the $d$ basis labels so each support is an interval. Traverse the containment trees and list their leaves from left to right. Put $d+1$ points numbered $0$ through $d$ around a polygon. For support $[a,b]$ join points $a-1,b$. No two edges cross. The singleton edges give a path basis. Summing those path columns on the interval gives the edge column, so all binary dependencies are preserved.

Conversely, take any simple outerplanar graph representing the same dependencies. Work one block at a time, keeping bridges as singleton basis edges. Each 2-connected block has a [Hamiltonian outer boundary](https://statmath.wu.ac.at/papers/98-01-09.ley-pfs.pdf#page=5). Delete one boundary edge to get the path basis of that block. The remaining edges span intervals on this path. Crossing intervals would give alternating endpoints of two crossing chords. Different blocks use disjoint basis sets since every simple cycle stays in one block. This gives a laminar basis. In a binary representation the support is determined by the unique circuit of each extra element with the basis, so the conclusion transfers across representations.

**Why the original graph itself must be outerplanar.** The [excluded minors for outerplanarity are $K_4$ and $K_{2,3}$](https://www.math.lsu.edu/~ding/paper40.pdf#page=1). A sequence of edge deletions and contractions giving either one induces the same operations on the cycle matroid. Deletion drops a column and contraction quotients by the contracted column, which identifies the endpoint coordinates. Apply the same operations to an outerplanar representation. The resulting graph would still be outerplanar. Its cycle matroid would be simple and connected, so after discarding isolated vertices it has one 2-connected block. Indeed distinct blocks cannot be joined by a chain of cycles sharing edges, whereas in each forbidden graph every pair of edges belongs to a cycle.

For $K_4$ the rank is three, forcing four vertices and six edges, too many for an outerplanar graph. For $K_{2,3}$ the rank is four, forcing a five-vertex outer boundary cycle, while every circuit of $K_{2,3}$ has length four. Both are impossible. This completes the graph criterion, including disconnected graphs with at least one edge when the lower bound is taken to be vertices minus components.

## Polynomial recognition from binary columns

The [implementation](../../lab/flat_orders.py) can decide the equality case without enumerating orders, flats or bases. Let $m=|E|$. A circuit is a minimally dependent set. Start with the $m-d$ fundamental circuits for any basis, one for each nonbasis vector and the basis vectors in its expression.

1. Split a circuit $C$ whenever an element $e\notin C$ lies in its span. Express it using $C$ minus one element, giving a subset $A$. Replace $C$ by $A\cup\{e\}$ and $(C\setminus A)\cup\{e\}$. Each is a circuit because proper subsets of $C$ are independent. Each side has at least two elements before adjoining $e$, by simplicity. The sum of the child sizes minus two **per child** equals $|C|-2$. Thus there are only $O(md)$ terminal circuits before deduplication.
2. Deduplicate. Require exactly $m-d$ terminal circuits and at most two occurrences of each element. Make a graph on circuits with an edge for each shared element. Require a forest, counting parallel edges as a cycle.
3. In each tree pick a root circuit with a private element. Such an element exists at a leaf. Omit one private element at the root and every shared element. Keep everything else, including elements in no circuit.

**Why these tests are necessary.** With laminar supports each nonsingleton and its immediate children form a circuit. It cannot split. Its span consists of unions of children. A proper union of several children cannot itself be a support by maximality of the children. These circuits form a basis of the binary dependencies by eliminating parents from largest to smallest. Their intersections form a forest. Each circuit in the configuration is a sum of a connected set of these basis circuits. Disconnected parts would give nonempty disjoint dependencies, violating minimality. A connected sum of two or more splits along an internal tree edge. Its shared element canceled and is the sum of the remaining terms on either side. Thus only the one-node circuits are terminal. Splitting preserves generation of the dependency space since each parent is the sum of its children. Starting from a dependency basis therefore recovers every one-node circuit.

**Why they suffice.** In each rooted tree sum the circuits below a child, including that child. This expresses the shared element on its parent edge by retained private elements of that subtree. The sum of a whole component expresses the omitted root element. The number omitted is exactly the number of circuits, so the $d$ remaining elements span and form a basis. The subtree expressions have laminar supports. This also constructs an outerplanar representation and the orders.

The polynomial claim is for recognizing equality from the columns. Enumerating all challenge settings or solving for the exact optimum above rank may cost much more.

## Stronger lower bound without named trials

Return to [the natural homology question](face_meters.md#what-survives-without-named-trials). For $n\ge4$ and $r=\lceil n/2\rceil$, even with no labels required on individual successful motions, natural agreement on reduced homology forces at least
$$
1+\binom{n-1}{r-1}
$$
adjustable readings.

Start with all faces of size less than $r$. Take the binary boundary columns of all $r$-sets. Adding some $r$-sets kills precisely the span of their boundaries in the original reduced homology of degree $r-2$. The columns have rank $d=\binom{n-1}{r-1}$. Those through one fixed label are independent by their private facets. Any other column is the sum of the other boundaries in the simplex obtained by adjoining that label.

Use the requests adding exactly the members of each flat of columns. If the setting of one flat lies below the setting of a second, the natural maps from the common base factor through the first. Its kernel must be included in the second kernel, forcing inclusion of the flats. Thus the readings embed the flat lattice.

Every nonempty dependence needs at least $r+1$ columns because each facet of one chosen face requires a different neighbor to cancel it. In a laminar basis each parent and its children form a dependence, so every parent needs at least $r$ children. A forest with $d$ leaves then has at most $(d-1)/(r-1)$ parents, by counting edges. Here the number of nonbasis vectors is $(n-r)d/r$, at least $2d/r$ and strictly greater than $(d-1)/(r-1)$. Thus equality at rank is impossible.

For four labels this raises the lower bound from three to four. For the full family of complexes the six-reading construction still supplies the upper bound. The exact minimum under natural homology alone remains open.

## What Lean checks

[FlatOrders.lean](../../proofs/FlatOrders.lean) starts with binary support coordinates and supplied unit leading entries. It proves the crossing contradiction, descent, existence of strict covering rows exactly for laminar supports under the stated finite enumeration and distinctness assumptions, and the stronger same-row upgrade from all tests of length at most two. The formal proof uses finite lists with parity evaluation.

[FlatLattice.lean](../../proofs/FlatLattice.lean) now proves the passage between a product embedding and the order tests, binary separation, the first entries spanning, the rank lower bound and the change of basis. Its `rank_embedding_iff` proves both directions of the laminar basis criterion from the original columns without assuming such a basis. Use the full list of independent ambient coordinates and a nonempty enumerated family spanning that binary space. The row list has the same length as the coordinate list at equality. Both lists are duplicate-free. The proof represents scores by natural numbers.

[The audit](../../lab/check_station.py) prepends the coordinate file in memory and checks 55 named conclusions across both files with Lean 4.12. The graph characterization, recognition algorithm, topology and physical realizations are outside these proofs.

## Reproduce

~~~text
python -B lab/flat_orders.py 3 6 12 9 5 --stations 4
python -B lab/flat_orders.py 3 6 12 9 5 10 --stations 4 --direct
python -B lab/test_flat_orders.py
python -B lab/check_station.py
~~~

The two-bit masks name the endpoints. The first command gives 13 settings, 32 stages, 381 permanent comparisons and three adjustable ones. The second gives 15 settings, 37 stages, 526 permanent comparisons and four adjustable ones. The extra cost of the general diagram construction is substantial. These are ideal projected travel comparisons, with exact contact, fixed orientation and no hardware trials. A [network construction](../universal/merger_slots.md) now cuts the permanent count to two on both examples while retaining all the requested mergers and the open graph cycles.

The [tests](../../lab/test_flat_orders.py) solve an independent permutation cover for all 127 nonempty subsets of the seven nonzero three-bit vectors. Order dimension exceeds rank on eight of them. They compare the forest test with basis enumeration on all 2,067 configurations through rank four containing the standard basis, then compare with a direct circular drawing search for every simple graph on two through five named vertices. They check that the merger maps and actual limits agree in both four-station examples. The direct search is factorial and intended for small checks only.

The [binary flat definition](https://pages.uoregon.edu/njp/wg.pdf#page=11), graphic cycle representation and [product order dimension](https://trotter.math.gatech.edu/papers/8.pdf) are established tools. The specific question investigated here is when the rank lower bound is attained and how to turn that answer into a physical merger experiment. The literature check did not establish whether this characterization has appeared before. See the [historical comparison and improved homology bound](flat_prior.md).
