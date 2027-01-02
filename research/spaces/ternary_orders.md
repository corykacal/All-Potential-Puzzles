# When rank many orders suffice beyond binary geometry

A four-point line needs only two orders. Its two extra points have identical supports relative to the two leaders, so increasing support size alone cannot tell us which goes first. Opposite tie orders work. In higher rank a second possibility appears, with the orders rotating around a cycle.

The result extends to **every finite simple matroid of positive rank**, including inputs given only by a rank oracle. If order dimension equals rank, the matroid is representable over every sufficiently large field. In particular **every nonrepresentable finite simple matroid has order dimension strictly above rank**. We give the field sizes, an explicit matrix and a sharp size bound. These are mathematical arguments with finite checks. The [binary Lean proof](flat_orders.md#what-lean-checks) covers the earlier binary result.

## Local order theorem

Let $B$ be a basis of rank $d$ in a simple matroid $M$ on $E$. A row is a permutation of $E$. Use one row for each $i\in B$, starting with $i$. A test $(x,H)$ for a flat $H$ missing $x$ requires some row putting $x$ ahead of all of $H$.

**Theorem.** These same rows pass every test if they pass just the tests with $|B\setminus H|\le 2$. Existence for the given leaders is decidable with polynomially many rank queries. The order dimension of the flats is $d$ exactly when some basis passes the criterion below.

The [order test](flat_orders.md#the-binary-order-theorem) applies unchanged with arbitrary flats. Sort atoms by decreasing coordinate of a product embedding. Conversely score a flat by the maximum of its atom scores in each row, using zero for the empty flat and higher scores for earlier atoms. These constructions give the two inequalities. First entries must span because otherwise their closure misses a point that no row can separate. Thus $d$ rows have basis leaders.

Write $S_x=\{i\in B:x\notin\operatorname{cl}(B\setminus\{i\})\}$, the smallest subset of $B$ spanning $x$. In a matrix these are its nonzero coordinates. For distinct $i,j\in S_x\cap S_y$, call $x,y$ **separated at $i,j$** if
$$
r((B\setminus\{i,j\})\cup\{x,y\})=d.
$$
Equivalently their images are distinct points after contracting all other basis elements. For matrices this tests a nonzero two-by-two determinant.

## Criterion for given leaders

1. The distinct supports are laminar. Any two are disjoint or nested.
2. If $S_x\subsetneq S_y$, then $y\in\operatorname{cl}((B\setminus S_x)\cup\{x\})$. In coordinates, $y$ restricted to $S_x$ is proportional to $x$. Only maximal supports can repeat.
3. For each repeated support $F$ and every distinct pair $x,y$ on it, separation holds exactly across a bipartition of $F$ into two nonempty sides. The resulting unordered splits must have one of these two forms.
   * **Line.** All pairs have the same split.
   * **Cycle.** Choose a reference point $f$. List the others as $g_1,\ldots,g_{m-1}$ for $m$ points in total. The split of $f,g_j$ has a side $D_j$ where $\varnothing\subsetneq D_1\subsetneq\cdots\subsetneq D_{m-1}\subsetneq F$. For $j<k$ the split of $g_j,g_k$ has side $D_k\setminus D_j$.

To construct the rows put supports containing the leader first, in increasing size. Break a line tie by any permutation on one side, reversed on the other. For a cycle put $D_0=\varnothing,D_m=F$. On $D_j\setminus D_{j-1}$ start the cyclic order $(g_1,\ldots,g_{m-1},f)$ at position $j$, numbering from one. Trailing entries are unrestricted.

To find a cycle, choose any $f$ and either orientation of its first split. Every other split involving $f$ must have a unique side strictly comparable to that first side. Indeed two distinct splits have at most one such side, and complementing all sides preserves nesting. Sort by size, check strict inclusion and check every pair difference. The line test comes first. This procedure costs polynomial time for given leaders. Searching all bases can still be exponential.

## What the local tests force

The flat spanned by $B\setminus\{i\}$ forces all supports containing $i$ ahead of the others in row $i$. If $i\in S_x\cap S_y$ and $j\in S_y\setminus S_x$, the flat spanned by $(B\setminus\{i,j\})\cup\{y\}$ misses $x$. In the rank-two contraction, $x$ is parallel to $i$ and $y$ lies on neither basis point. Only rows $i,j$ qualify and row $j$ puts $y$ first. Thus row $i$ puts $x$ before $y$. Crossing supports would force both orders.

For $T\subseteq S_x\cap S_y$ nonempty, contraction of $B\setminus T$ makes $x,y$ parallel exactly when no pair in $T$ separates them. To see this, choose $i\in T$ and exchange $i$ for $x$ in $B$. The new support of $y$ contains $x$. For $j\in T\setminus\{i\}$ it contains $j$ precisely when $i,j$ separate the points. This proves the assertion, including its converse by further contraction.

If $S_x\subsetneq S_y$, a separating pair in $S_x$ would require $y$ before $x$ in one of those two rows, using the flat through $x$ and the other basis elements. This contradicts the forced order. Hence condition 2 holds. Two distinct points with the same smaller support cannot both project to the same point on that support. In fact, for $x$ supported on $T$, the intersection of $\operatorname{cl}(T)$ and $\operatorname{cl}((B\setminus T)\cup\{x\})$ has rank at most one by submodularity. This proves the restriction on repeats.

For tied $x,y$, nonseparation is an equivalence relation on coordinates of $F$. In particular, if $i,j$ and $j,k$ fail to separate, exchange $j$ for $x$ as above to get nonseparation throughout the triple. Distinct points require at least two classes. Across any two classes the orders of $x,y$ must reverse by the two flat tests through $x$ and through $y$. Consequently there are exactly two classes, with constant order on each. Every smaller support inside $F$ lies wholly on one side, by condition 2 applied twice.

Fix a reference $f$ in a tie and let $D_g$ consist of leaders in $F$ putting $g$ before $f$. For two rivals $g,h$, any coordinate pair separated by exactly one of $(f,g),(f,h)$ separates $g,h$, by transitivity of parallelism in the contraction.

* If $D_g,D_h$ are incomparable, take coordinates in the two differences. There $g,h$ occur in opposite orders, with $f$ between them. Any coordinate in both sets or in neither would reverse the comparison with **both** of those coordinates, an impossibility. So incomparable sets are complementary.
* If $D_g\subsetneq D_h$, then $D_h\setminus D_g$ is one side of the split of $g,h$. Indeed coordinates there reverse the comparison with every coordinate in $D_g$ or outside $D_h$.
* For $D_g=D_h$ or complementary sets, $g,h$ have the same unordered split as $f,g$. On each side $g$ and $h$ project to $f$ on every coordinate pair, so neither side can be split further.

If complementary sets occur, every other set must equal one of them, since a nonempty proper subset cannot be comparable to both. If equal sets $D_g=D_h$ occur, no strictly comparable third set $D_k$ can occur. Choose one coordinate in the smaller set and one outside the larger. They fail to separate both $g,k$ and $h,k$ by the second bullet, yet separate $g,h$ by the third. This proves the dichotomy. In the strict chain case the comparisons force precisely the rotations given above.

## Reconstructing the entire matroid

We now prove that conditions 1–3 determine **all subset ranks**. Use basis units. For any support occurring once take its indicator vector. For each repeated support all entries outside it are zero.

* On a line split $C,F\setminus C$, give the $m$ points distinct nonzero scalars on $C$ and value one on the other side.
* On a cycle take $f$ all ones on $F$. For $g_j$ put a common scalar $a\ne 0,1$ on $D_j$ and one elsewhere in $F$.

The matrix has the required support and split data. In particular the ratio between two cyclic columns changes precisely on their difference interval. Smaller supports are wholly inside one side of every split. To see why this information determines the original matroid, the following reductions work without assuming a representation.

**Separate the maximal supports.** Their spans have ranks summing to $d$ and together span $E$, so they form a direct sum. Equivalently independent sets in different parts extend within their parts to bases whose union spans with exactly $d$ elements.

**Collapse an inner support.** Choose a minimal nonsingleton support $C$ strictly inside a larger one, with unique point $x$. All elements except the basis elements of $C$ lie in the closure of $(B\setminus C)\cup\{x\}$ by laminarity and condition 2. Any proper subset $S$ of the basis elements of $C$ is independent over this whole flat, since $C\cup\{x\}$ is a circuit and the remaining basis elements are independent of it. For any set $T$ of the remaining points,
$$
r(T\cup S)=r(T)+|S|,\qquad
r(T\cup C)=r(T\cup\{x\})+|C|-1.
$$
Thus deleting the basis elements of $C$ loses no rank information once these rules are recorded. The new basis replaces $C$ by $x$. Equivalently contract $C$ except for one label and delete that label, now parallel to $x$. Contraction gives the same ranks on the rest by the first formula. It preserves the support and pair tests on surviving labels by the definition of contraction. Hence the smaller data are just the old ones with $C$ replaced by one label. The same reduction applies to the proposed matrix.

**Resolve a remaining maximal support.** We have basis $F$ and full-support points. To rank a subset, contract the selected basis labels and let $U$ denote the labels left. An empty $U$ leaves rank zero. Otherwise each full-support point survives and two become parallel exactly when no pair of $U$ separates them. One extra point is immediate.

For a line, all tied points lie in the intersection of the closures of $C\cup\{f\}$ and $(F\setminus C)\cup\{f\}$ for a fixed tied point $f$. The intersection has rank at most two by submodularity. Thus parallelism decides every remaining rank.

For a cycle, take **any selected full-support point** as $f$. The differences between cyclic positions again give nested sides $D_g$ starting just after $f$ and ending at $g$. Write $A_g=D_g\cap U$. Empty or full $A_g$ give points parallel to $f$. Equal $A_g$ give parallel points because the difference interval disappears. One representative for each distinct nonempty proper $A_g$, together with $f$, is independent. In increasing order each representative lies in the closure of $A_g\cup\{f\}$, since on $U\setminus A_g$ it projects to $f$. It lies outside the previous such closure, since a newly added coordinate and a coordinate still outside $A_g$ separate it from $f$. For the first step take the previous set empty. This proves the rank formula and completes reconstruction.

A line of multiplicity $m$ requires a field with at least $m+1$ elements. Retaining one coordinate from each side by contraction gives $m+2$ distinct points of a rank-two geometry. Any cycle requires at least three field elements by the analogous four-point restriction after contraction. The displayed construction attains all these requirements simultaneously. In particular sufficiently large prime fields and the rationals always work.

## Why every flat test follows

In the reconstructed matrix take a functional nonzero on a target point and zero on a given flat missing it. Within the target support the maximal proper supports, called children, partition its coordinates, since all singletons occur. A target with no children is its own leading entry. Otherwise its column is a sum of nonzero multiples of the child columns.

For a tied target, consider the rivals where the functional vanishes. On a line there is at most one, since any two span the target. On a cycle the sets of rows where those rivals precede the target are nested, as seen from any reference point. Thus if any vanishing rival occurs, the union of the blocked rows within the support is one side of a split for a single such rival. It is a union of children. The rival is proportional to the target on that side. If every child outside it evaluated to zero, the rival would have nonzero evaluation too. Hence some unblocked child has nonzero evaluation. When no rows are blocked this follows directly by summation.

Descend through a nonzero child repeatedly to a singleton. There are no further ties below the root. The resulting row has nonzero evaluation on every entry through the target, by the forced order on nested supports. It witnesses the required test. This proves sufficiency for the constructed rows and for any rows passing the local tests.

## The three-connected case

For a simple three-connected matroid with at least four elements, dimension equals rank **exactly for rank-two lines and whirls**.

Indeed distinct maximal supports would give a direct sum. Any proper nonsingleton support $C$ gives a two-separation using the basis elements of $C$ on one side. Their rank is $|C|$, the complement has rank $d-|C|+1$ by condition 2, and the complement contains at least the point supported on $C$ and one outside basis element. With no inner supports a single full-support point gives a circuit, also two-separable at this size. For a repeated root, any part $C$ of the line split or any cyclic difference $C=D_j\setminus D_{j-1}$ with $|C|\ge2$ gives the same two-separation. All tied columns agree up to scale on $C$, so the complementary rank is again $d-|C|+1$. Hence every part is a singleton.

This leaves the rank-two line or a cycle with one coordinate per part. For the latter, with $m\ge3$, the tied columns form a basis. Successive differences, including a scaled difference at the wrap, give the old basis units up to scaling. Thus in this basis the columns are spokes and a cyclic list of weighted rim edges. For any proper subset of the rim, rescale along each path to ordinary edge differences, rescaling the spoke columns to keep unit coordinates. This preserves the ranks of every subset omitting a rim edge. The full rim is independent, so the only changed rank from the wheel is that of the rim alone. This is the whirl, obtained by relaxing the wheel's rim circuit-hyperplane. Conversely the line and cycle matrices realize all these examples and the criterion supplies the orders.

## Size and examples

Over a finite field of size $q\ge3$, rank $d\ge2$ and order dimension $d$ imply the sharp bound
$$
|E|\le 2d+\lfloor d/2\rfloor(q-3).
$$
A maximal part with $s$ leaves and a single root point has at most $2s-1$ points by counting tree edges. With $m$ root points and $k$ children, it has at most $2s-k+m$. A cycle has $k\ge m$ by its distinct nonempty coordinate groups. A line has $k\ge2$ and $m\le q-1$. There are at most $\lfloor d/2\rfloor$ repeated parts. Take disjoint full rank-two lines to attain the bound in even rank. In odd rank expand one basis unit of one line into the sum of two new units, retaining that sum as a point. This raises rank by one and size by two, as required.

In particular seven simple ternary points of rank three need a fourth order at least. Six can suffice. For the three units followed by $111,211,221$ over the ternary field, the last three rotate. For the units followed by $110,121$, the unit leaders fail despite nesting, because $121$ restricted to the first two positions is not proportional to $110$. Choosing columns $0,2,4$ as leaders instead succeeds.

## Three disks and a rotating order

There is an immediate finite-state use for the reconstruction. In the [latch menu model](../puzzles/flat_puzzle.md#why-a-latch-menu-is-a-lattice-of-flats), replace each binary catch by an inaccessible disk with $p$ indexed positions for a sufficiently large prime $p$. A complete button stroke adds its column modulo $p$. Repeating strokes realizes every scalar multiple, so connected sets at fixed settings are exactly cosets of the span of the free columns. No fractional stroke, simultaneous button or intermediate readout is allowed. A bar controls a threshold on each button. To prescribe a flat raise each bar to the maximum of that flat's thresholds, taking zero for an empty flat. Decreasing positive scores down the rows pass the order test, so these settings free precisely the requested flat. Monotonicity and distinct connectivity force the settings to embed the flat lattice, giving the matching lower bound $d$.

Here is a ternary example. The three rows below give threshold clicks, with zero meaning no contact. Only the four entries containing each leader's coordinate need positive scores. Every witnessing prefix for a flat can be taken among these entries by the descent proof.

| Button | A | B | C | D | E | F |
| --- | --- | --- | --- | --- | --- | --- |
| Disk increment | 100 | 010 | 001 | 111 | 211 | 221 |
| First bar | 4 | 0 | 0 | 3 | 1 | 2 |
| Second bar | 0 | 4 | 0 | 2 | 3 | 1 |
| Third bar | 0 | 0 | 4 | 1 | 2 | 3 |

Start at 000 with bars at zero. Reach 011 using the fewest upward clicks, then the fewest strokes. Raise the bars to $(4,2,1)$ and press A twice and D once. This costs seven clicks and three strokes. Eight clicks buy a two-stroke route via B and C. The test below exhausts all $3^6$ reduced press counts, costing each by its componentwise maximum thresholds. Reducing counts modulo three cannot increase either cost.

The distinction between **prescribed** and arbitrary settings matters. At $(3,3,3)$ only D, E and F are free, yet they span all three coordinates. A player's intermediate setting need not expose every button whose effect can be reproduced. These are ideal stable-state predictions. Indexing geometry, pawl clearance, printing and hands-on play remain untested.

## Prior work and checks

The [historical question about dimension and breadth](flat_prior.md#historical-boundary) motivates the equality criterion. Cyclic matrices have a classical precedent. [Oxley and Whittle, Theorem 5.3](https://homepages.ecs.vuw.ac.nz/~whittle/pubs/weak_maps_of_ternary_matroids.pdf#page=10) characterize ternary circuit-hyperplane relaxations using enlarged wheels. The link investigated here is how **flat order dimension** forces the structure, even without assuming representability. Priority for this connection remains open.

~~~text
python -B lab/ternary_orders.py
python -B lab/ternary_orders.py 1,0,0 0,1,0 0,0,1 1,1,0 1,2,1 --basis 0,1,2
python -B lab/test_ternary_orders.py
~~~

The [solver](../../lab/ternary_orders.py) accepts a matroid rank function on bit masks. It assumes the rank axioms and checks simplicity. Its matrix input and reconstruction routines use prime fields. The [tests](../../lab/test_ternary_orders.py) enumerate all 389 labelled simple rank-three geometries on three through six points via their lines, independently solve three-order coverage by permutations, and check all subset ranks of each successful reconstruction. Of 352 six-point geometries, 201 attain rank. Among all 1,024 subsets of the ten additional points of the ternary projective plane with the three units fixed as leaders, 42 pass. Further checks include rank-five cycles, nested substitutions, incompatible splits and small-field failures.

The [graph merger construction](flat_orders.md#from-a-menu-of-mergers-to-a-lattice) concerns path components of successful motions. The disk construction above concerns stable-state connectivity under complete strokes.
