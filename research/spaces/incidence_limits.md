# Five readings realize any finite graph as a solution space

A single moving point in a three-dimensional housing can have a space of successful motions homotopy equivalent to any prescribed finite graph using **five fixed travel readings**. All five limits have open tolerance. The same holds for a particular positive-volume translating piece. The number of stages can grow. There is no requirement that the graph embed as a network of channels inside the housing.

More generally let $K$ be a finite complex with largest face size $h$. The number of readings needed in this construction is at most
$$
1+P(h),\qquad P(h)=\max(1,2h\binom h2).
$$
It is independent of the number of simplices. This is an upper bound. For an empty complex take $h=1$ and forbid one dummy stage.

For a finite simplicial diagram over $r$ grade coordinates, take $N$ to be the size of the [grade and face poset](filtration.md#the-finite-diagram-theorem) and $h$ its maximum chain size. For $N>0$ at most
$$
r+1+\min\{N-h,P(h)\}
$$
readings suffice, with at most $r$ adjustable. Here $h$ can exceed the largest face size of every individual level.

## The physical comparison

Use the [stable projected solid](stable_diagrams.md). The player translates between two specified endpoints. Pauses, contact and reversals are permitted. Read total variation of $x$ and the projections $y-3jz$. A slot row with rational weights $0\le w_i\le1$ and allowance $b$ tests
$$
\sum_{i\in F} w_i\le b
$$
on the surviving support $F$. For all rows at once, the full space of affordable timed paths in uniform distance is naturally homotopy equivalent to this complex. The one extra reading is the $x$ test.

Any finite set of rational row programs on the same slots can be moved off ties. For each row choose a common denominator $D$ for all its weights and allowances. Raise all its allowances by $1/(2D)$. Every face sum is a multiple of $1/D$, so this preserves the answers. The actual projection limits are a fixed offset plus twice the allowance. An independent error strictly below $1/D$ on that limit changes no answer. Set the stable construction's $c=1/2$ and allow error strictly below $1/2$ on its $x$ cap. Preserve monotonicity for the maps between requested settings. This concerns meter error on the same housing.

## Why two subdivisions help

Subdivide $K$ barycentrically. In the first subdivision $L$, a vertex is a face of $K$. Color it by the size of that face. No simplex of $L$ repeats a color, since it is a chain of distinct faces. In the second subdivision each vertex is a nonempty simplex $S$ of $L$. Its rank is $|S|$. A collection of such vertices is legal precisely when it is a chain under inclusion.

Give each vertex of $L$ a distinct label in $1,\ldots,m$. For every rank pair $p<q$ and each color $c$ use two rows. In the first, $x(S)$ is the label of the vertex of color $c$ in $S$, or zero if absent. In the second, replace every present label $j$ by $m+1-j$, still using zero for absence.

Write $D=4m+4$. Put $a(S)=2m+3+x(S)$ in the first row and $a(S)=1+x(S)$ in the second. Charge
$$
w(S)=
\begin{cases}
a(S)/D& |S|=p,\\
1-a(S)/D& |S|=q,\\
0&\text{otherwise}.
\end{cases}
$$
Use allowance one before the tolerance shift.

* Two vertices of rank $p$ fail the first row because each pays more than half. Two of rank $q$ fail the second. Thus each rank occurs at most once.
* For a lower and higher pair $S,T$ both rows require $x(S)\le x(T)$ using the corresponding codes. If $S$ contains the color, $T$ must contain the same label by the opposite orderings. If $S$ omits it there is no restriction.
* Testing all colors gives exactly $S\subset T$. A chain pays for at most those two ranks in a row. Thus every chain passes.

This proves the count. When $h=1$ use a single row of unit weights. The two subdivisions preserve the space by the usual affine realization at barycenters. In the graph case with $v$ vertices and $e$ edges, there are $v+3e$ stages and four slot rows. The fifth reading constrains the shared horizontal motion. If preserving the diagram up to natural homotopy equivalence allows tree rerouting, the [one-dial construction](axis_graph.md) uses three ordinary readings for a whole sequence of graphs.

## A sharp contrast after just one subdivision

For a graph with at least two edges, the exact minimum number of nonnegative additive rows needed to select its first subdivision **with the designated labels** is the graph dimension of [Felsner and Trotter, Definition 1.1](https://page.math.tu-berlin.de/~felsner/Paper/ppg-rev.pdf#page=1). This counts orders of the original vertices such that for every edge and every vertex outside it, some order puts that vertex after both endpoints.

Indeed, use one label per vertex and one per edge. A row forbidding the pair $(w,e)$ for a nonincident vertex must charge $w$ more than either endpoint, since both incident pairs pass. Sorting the original vertices by each charge gives the required orders.

Conversely in each order give vertices increasing scores in $(0,1)$, and each edge score one minus the larger endpoint score. At allowance one every incident pair passes. Each nonincident pair fails somewhere. At least two orders are needed, since two distinct edges each have a vertex outside the other. Put all vertex scores above half in one order and below half in another. This also forbids all vertex pairs and all edge pairs. No larger support can pass. All scores can be rational.

By [Schnyder's theorem as stated by Felsner and Trotter](https://page.math.tu-berlin.de/~felsner/Paper/ppg-rev.pdf#page=2), three such rows suffice exactly for planar graphs. For complete graphs this row count is unbounded. One elementary reason is that successively taking a monotone subsequence relative to the first order leaves at least $n^{1/2^{k-1}}$ vertices after $k$ orders. For each step the pairs of lengths of the longest increasing and decreasing subsequences ending at each entry are distinct, proving the square-root bound. Any three survivors have a middle vertex never last. Subdividing once more gives four rows for every graph.

This is different from [order dimension of flats](flat_orders.md). There we select a family of merger requests and count adjustable controls. Here we pay for every row needed to prescribe one incidence pattern. Neither lower bound is a minimum over all possible physical mechanisms.

## The graded construction

For the grade and face poset, let $L$ be its order complex and color each element by the length of a longest chain ending there. Comparable elements have different colors, with $h$ colors total. Apply the two-row comparison above to faces of $L$. A vertex of the subdivision is a chain of graded faces. Its birth grade is the grade of its last element. Thus the subcomplex at any grade is exactly the subdivision of the eligible order complex.

Use one more row per grade coordinate. Number the distinct levels from zero through $M_j$ and give each stage of level $t$ weight $(h+1)^{t-M_j}$. At query level $b$ use allowance $h(h+1)^{b-M_j}$. An eligible chain has at most $h$ members. An ineligible stage fails by itself. The subdivision identifications commute with grade inclusions, and [the original comparison](filtration.md#the-finite-diagram-theorem) gives the desired diagrams including noninjective maps.

Alternatively, skip the extra subdivision and keep the $N$ original nodes. Choose a longest chain and give every node outside it a row. In that row charge the node one, all incomparable nodes $1/h$ and everything else zero. Every illegal pair hits a row with cost above one. Each chain passes. This is the [direct construction](stable_diagrams.md#why-the-comparison-persists-on-open-intervals). Use whichever bound is smaller. Subdivision can increase stage count dramatically even while reducing the number of comparisons.

## Reproduce

~~~text
python -B lab/incidence_limits.py --complete 6
python -B lab/incidence_limits.py --turns ++
python -B lab/test_incidence_limits.py
~~~

For the complete graph on six vertices the [constructor](../../lab/incidence_limits.py) gives 51 stages and 1,020 convex cells in the stable version. The five limits permit independent errors strictly below $1/88$. The original [two-axis housing](../universal/solid_surface.md) with the same four slot rows uses six limits. The code first produces the latter program, then converts its entire list of budgets to the stable model.

[The tests](../../lab/test_incidence_limits.py) examine all vertex pairs for complete graphs up to nine vertices in selected sizes, all 19 complexes on three labels, all 36 little triangles of the subdivided filled triangle, three input diagrams, an empty diagram and rational motion samples. They challenge both sides of the allowed error ranges at 99 percent of the margin. These are mathematical results and finite checks. No Lean proof of this construction, prior claim of originality or hardware trial is assumed.
