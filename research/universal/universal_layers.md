# Eleven travel readings for any finite two-dimensional complex

In a three-dimensional solid, one point moving from a fixed start to a fixed finish can have **any prescribed finite two-dimensional simplicial complex as its space of solutions up to homotopy, using eleven fixed travel limits**. The same conclusion holds for the particular fixed-orientation translating solid of the [stable model](../spaces/stable_diagrams.md). The limits have independent open tolerances. Two other constructions use thirteen or fifteen readings to reduce the required precision.

The eleven and fifteen counts are sharp for specific ways of assigning the comparison work among the rows. The lower bound comes from a nonembedding theorem, even though the physical design does not try to embed the input complex in space.

## Setting and resources

Use continuous timed paths on $[0,1]$ in the uniform topology, with waiting, backtracking and contact allowed. The observations are total variations of $x$ and $y-3jz$ for consecutive positive integers $j$. Each projection after $x$ realizes a nonnegative additive test on the set of activated stages. Normalize each test to allowance one. If its charges have common denominator $D$, the [stable comparison](../spaces/incidence_limits.md#the-physical-comparison) uses allowance $1+1/(2D)$ and tolerates a change strictly below $1/D$ in actual travel units. The horizontal limit has margin $1/2$. The full path space has the homotopy type of the simplicial complex of passing supports.

Let $K$ be the input complex, with largest face size $h$. A stage is a **flag**, a nonempty strictly increasing chain of nonempty faces of $K$. Its rank is the number of faces in the chain. Require exactly the sets of flags nested by inclusion. This gives the second barycentric subdivision of $K$, hence its original topology. The [grouped construction](universal_axes.md#grouping-higher-ranks-in-the-incidence-construction) used two tests per color for every lower rank, with $h$ colors and $h-1$ lower ranks. We replace the last comparison between ranks $h-1$ and $h$ by just four tests in every dimension.

For $h\ge2$ this gives
$$
2h(h-2)+4 \quad\text{support tests},\qquad
2h(h-2)+5 \quad\text{travel limits}.
$$
For a nonempty discrete set a single unit-charge support test suffices. For the empty complex forbid one dummy stage.

For $h=3$, this changes [thirteen readings](universal_axes.md) to eleven. It preserves the flags and marked edges of the [presentation construction](loop_space.md), so eleven readings suffice for every finitely presented fundamental group with the specified generator loops. If the complex is filtered by assigning each simplex a birth in a finite set of $r$-coordinate grades, append one [grade test](../spaces/incidence_limits.md#the-graded-construction) per coordinate, using the birth of the largest face in each flag. This preserves the entire filtration and the marked loop comparisons, with at most $11+r$ readings in dimension two. This count applies to filtrations of a common two-dimensional complex. Replacing a general diagram of simplicial maps by inclusions may increase the dimension.

For $r\ge1$ the [horizontal selector](../spaces/axis_births.md#making-the-horizontal-test-select-vertices) can absorb one of the grade coordinates, giving $10+r$ readings in dimension two at possible further loss of precision. The code below uses separate grade rows.

## Four orders on the full flags

Fix a total order of the original vertices. A full flag $T$ of rank $h$ adds exactly one vertex at each step. Read these vertices as a word of length $h$. Split the words by the parity of their inversion count. The two lists have equal length $M=h! f_{h-1}/2$ where $f_{h-1}$ counts the faces of size $h$. Swapping the first two letters pairs the lists. In each list use lexicographic order and its reverse.

For a flag $F$ of rank $h-1$, consider all full flags extending it. **Within either parity list they form an interval**, possibly empty.

* If size $h$ is missing, the full words start with a specified prefix of length $h-1$. Restricting a lexicographic interval to one list preserves contiguity.
* If some size $j<h$ is missing, the top face is fixed. Two new letters arrive together at size $j+1$. There are just two full words, interchanging those adjacent letters. Exactly one belongs to each parity list.

For each of the four orders write $s(T)$ for the position from $1$ through $M$ in its list, or zero outside the list. Write $m(F)$ for the largest score of any full extension of $F$, using zero for an empty family. Then
$$
F\subset T\quad\Longleftrightarrow\quad s(T)\le m(F)\quad\text{in all four orders}.
$$
Indeed, an outsider in the chosen list is beyond its interval in one direction, including when that interval is empty. There is no purity hypothesis.

For each order take denominator $D=2M+1$. In forward orders put $A=M+1$, in reverse orders put $A=0$. Charge
$$
w(T)=\frac{A+s(T)}D,\qquad w(F)=\frac{D-A-m(F)}D
$$
and zero at other ranks. These charges lie in $[0,1]$. Forward orders exclude two distinct full flags by charging each more than half, and reverse orders exclude two flags of rank $h-1$. For one of each the test is precisely the displayed inequality. Every chain passes. Keep the earlier grouped rows comparing each rank $p\le h-2$ with all larger ranks. Their ordinary orders already exclude duplicates of rank $p$. This proves the bound.

## Fifteen readings with linear denominators

For $h=3$ write $N$ for the number of nonempty original faces and $t$ for the number of triangles. Use four [singleton against edge tests](universal_axes.md#seventeen-readings-with-linear-denominators) for ranks 1 and 2, and six width-one color tests for ranks 1 and 3. Each charges every singleton more than half, costs nothing outside its two ranks and has denominator at most $2N+3$.

For each of these two rank pairs choose one row. Subtract its smallest singleton charge from every singleton, and add the same amount to every stage in the higher rank of that pair. The sum for each pair is unchanged. Every higher stage contains a singleton so its new charge is at most one. All charges remain nonnegative. These two rows now exclude repeated higher ranks and the other eight still exclude repeated singletons.

The four remaining tests, for ranks 2 and 3, can therefore use $A=0$ and $D=M=3t$ in the formula above. Every chain still passes and every nonchain contains a failing pair. Including the horizontal reading, fifteen suffice with strict travel margin at least
$$
\frac{1}{\max(2N+3,3t)}.
$$
This improves the earlier seventeen-reading count while keeping denominators linear in input face count. The eleven-reading construction shares tests across higher ranks and can require exponentially finer precision.

## Thirteen readings with quadratic denominators

There is another way to share a row. **Give the edge a large charge only when it omits the color tested by the triangle.** A singleton of that color and such an edge can never occur together in a chain. This leaves ample room to test a different singleton color in the same row.

For $h=3$ call the ranks singleton, edge and triangle. Color each original face by its size, so every edge has two different colors and every triangle has all three. These are edges and triangles of the first subdivision. Number the labels in each color from one, in increasing order of their identifiers.

Use the four parity rows with denominator $2M+1$ for edges against triangles. For singletons against edges take just the two ascending-label orders $123$ and $321$ from the [four-order construction](universal_axes.md#seventeen-readings-with-linear-denominators). If a singleton shares a color with one endpoint but has a *larger* label than that endpoint, one of the two orders ranks this color above the other endpoint and rejects the pair.

For the remaining six rows choose ordered distinct colors $a,b$ with palette sizes $A,B$. For each fixed $a$, use one ordering of its labels in the first row and its reverse in the second row. Write $t(v)$ for an $a$-label's position in this order. For the $j$-th label of color $b$ put $Q(j)=j(A+1)$. Set
$$
R=B(A+1)+A,\qquad D=2R+1=2(A+1)(B+1)-1 .
$$
Use integer charges with allowance $D$ and divide by $D$ for the actual gains.

* Each triangle pays the position $t(v)$ of its $a$-label.
* Edges containing $a$ pay zero. Other edges pay $Q(j)$ for their $b$-label.
* A singleton pays $D$ minus its residual allowance. The residual is $t(v)$ in color $a$, $Q(j)+A$ in color $b$ and $R$ in the third color.

Any edge and triangle together pay at most $R$. A matching singleton of color $a$ sees zero edge charge and an equal triangle position. A matching singleton of color $b$ sees edge charge at most $Q(j)$ and triangle charge at most $A$. Every singleton pays more than half. This proves chain acceptance and excludes repeated singletons.

For a singleton missing from a triangle, choose its color as $a$ and the order in which the triangle position is larger. If its color is absent from an edge, again choose that color as $a$. The edge pays at least $A+1$. If instead the edge has the same color with a *larger* label, take the missing color of the edge as $a$ and the singleton color as $b$. The edge then pays at least $Q(j)+A+1$ and fails. The earlier ascending orders cover the opposite discrepancy.

In total there are $4+2+6=12$ tests plus the horizontal reading. All denominators are bounded by $(N+2)^2$. This avoids the [one-row exponential lower bound](universal_axes.md#a-sharp-precision-cost-for-one-shared-comparison) by changing which discrepancies each row detects. On the commutator the smallest travel margin with thirteen readings improves from $1/(2^{57}-3)$ to $1/4069$.

## A matching lower bound with assigned comparisons

Keep the exact flag labels and require all nested supports to pass. Call a set of rows responsible for $p<q$ if it rejects every nonnested pair of those two ranks. Other rows may also reject them. We make no assumption on how the assigned rows are programmed, beyond additive charges and a separate upper bound in each row.

**Claim.** Take the complete $(h-1)$-skeleton on $2h+1$ vertices, meaning all subsets of size at most $h$. For any $1\le p<q\le h$, every set of rows responsible for $p,q$ has size at least $2(q-p+1)$. This holds even for real-valued charges.

Put $d=q-p$. Fix an initial chain $C$ adding one vertex at a time up to a set $B$ of size $p-1$, both empty for $p=1$. On $2d+3$ further vertices take the complete $d$-skeleton $J$. The vertices exist since $p-1+2d+3\le2h+1$. Let $L$ be its first barycentric subdivision.

Each vertex $y$ of $L$ is a nonempty face of $J$. Assign it the rank-$p$ flag $F_y$ obtained by appending $B\cup y$ to $C$. A maximal simplex $S$ of $L$ gives a rank-$q$ flag $T_S$ by appending $B\cup y$ for all its vertices in order. These flags satisfy $F_y\subset T_S$ exactly when $y\in S$.

Let $w_1,\ldots,w_r$ be the assigned rows. If $x\notin S$, some row rejects $F_x,T_S$ while accepting $F_y,T_S$ for every $y\in S$. Subtracting the shared charge gives
$$
w_i(F_x)>\max_{y\in S} w_i(F_y).
$$
This strict separation holds also with $S$ replaced by any nonempty simplex $R$ missing $x$. To see it, extend the chain $R$ to a maximal chain still missing $x$. If the size of $x$ already occurs, it cannot enter. Otherwise between the nearest prescribed sets below and above that size there are at least two choices at the missing size. Use the empty set and the full ambient vertex set as outer bounds when needed. Choose a set different from $x$ and fill in the other sizes up to $d+1$.

Consequently the coordinatewise maxima of the $r$ charges over vertices of each simplex embed the face order of $L$ into a product of $r$ chains. Give the empty simplex a bottom value in every coordinate. Sorting on each coordinate, breaking ties by a common linear extension, gives order dimension at most $r$.

By [Ossona de Mendez, *Realization of Posets*, Theorem 3.2](https://www.jgaa.info/index.php/jgaa/article/download/paper48/2922/2729#page=4), $L$ would embed geometrically in $\mathbb R^{r-1}$. But $|L|$ is homeomorphic to $|J|$, which cannot embed in $\mathbb R^{2d}$ by van Kampen–Flores. For the latter use [Blagojević, Frick and Ziegler, Theorem 6.4](https://arxiv.org/pdf/1401.0690#page=9) with two disjoint faces, domain simplex dimension $2d+2$, target dimension $2d$ and face dimension bound $d$. Any proposed embedding of the skeleton extends continuously to a map on the simplex by successively coning the maps of boundaries into Euclidean space. The theorem forces two disjoint faces of the skeleton to meet in the image. Thus $r\ge 2d+2$.

Two consequences follow by addition.

* With disjoint groups of rows assigned by **lower rank** $p$, each responsible for every $p,q$ with $q>p$, apply the claim at $q=h$. At least $h(h+1)-2$ rows are needed.
* With disjoint groups assigned by **rank pair** $p,q$, sum over all pairs. At least $h(h-1)(h+4)/3$ rows are needed.

In dimension two these bounds are ten and fourteen support tests. Both constructions attain their respective bounds, even on the same seven-vertex example. Adding the horizontal reading gives eleven and fifteen. If arbitrary comparisons can share rows with no such partition, the claim still gives $2h$ rows for these exact flags by taking $p=1,q=h$. The summed bounds do not apply in that setting. None of these lower bounds concerns a different labeling that only preserves homotopy type.

## Exact examples and limits

Run **python -B lab/test_universal_layers.py**. The [checker](../../lab/test_universal_layers.py) constructs the rows with rational arithmetic, checks every pair and checks every saturated chain ending at every flag. This covers all supports by nonnegativity. The tests include shorter maximal flags with no full extension and the example establishing both comparison bounds.

| Input | Stages | Readings | Center cells | Strict travel margin |
| --- | ---: | ---: | ---: | ---: |
| All triangles on seven vertices | 525 | 11 | 22,164 | $1/274877906941$ |
| Same | 525 | 13 | 23,454 | $1/1583$ |
| Same | 525 | 15 | 25,202 | $1/111$ |
| Two generators with $aba^{-1}b^{-1}$ filled | 648 | 11 | 27,204 | $1/144115188075855869$ |
| Same | 648 | 13 | 28,900 | $1/4069$ |
| Same | 648 | 15 | 31,218 | $1/179$ |

For either input, call [**layers(facets)**](../../lab/universal_layers.py) for eleven readings, **layers(facets, quadratic=True)** for thirteen or **layers(facets, separate=True)** for fifteen. Pass the resulting support program and its limits through **stabilize** as in the tests. For the commutator, all three choices keep the same 48 marked legs. The checker also measures a canonical motion for a three-stage support. The results are mathematical constructions and finite checks. They do not establish a printable tolerance, a physical trial, a Lean proof, or priority over prior work.

The [marked loop compiler](../../lab/loop_space.py) also accepts these options directly. To replay the 13-reading case, run **python -B lab/loop_space.py 2 --strategy quadratic --relation 1 2 -1 -2 --word 1 2 -1 -2**. Choose **compact** for 11 or **separate** for 15. The default remains compatible with the original experiments.
