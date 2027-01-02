# One travel limit can give a twelve-dimensional torus

Take twelve horizontal walls. Give each wall a square-frame opening. A point starts below them and finishes above them. Its only meter counts total travel in height. **The space of successful motions is homotopy equivalent to the twelve-dimensional torus**, even with a positive allowance for backtracking. To obtain that same homotopy type with the [stable weighted slots](../spaces/stable_diagrams.md) requires at least seven additive rows plus their separate control reading.

This contrast gives three results about the effort needed to realize a prescribed topology.

1. With one linear projection near minimum travel in any finite polyhedral housing in three dimensions, every solution component has vanishing higher homotopy groups and torsion-free fundamental group. We give a description by planar sections, a sharp universal interval of validity and a construction of arbitrary finite products of graphs.
2. With $p$ simultaneous nonnegative additive support tests, every product of $2p$ degree-one cohomology classes vanishes. This obstructs universality of any constant number of such tests, even allowing arbitrary relabeling, subdivision and homotopy equivalence.
3. For a complex of dimension $h-1$ the [colored construction](../spaces/incidence_limits.md) can use just $2h(h-1)$ rows when $h\ge2$. In particular **13 travel limits** suffice for any finite two-dimensional complex and for prescribing any finitely presented fundamental group.

The first two obstructions have different hypotheses. They do not rule out a fixed number of projections realizing every finite homotopy type by other means. Large backtracking budgets for a single projection are outside the first theorem too.

[Orders of full flags](universal_layers.md) improve the upper bound again to eleven in dimension two. They also attain thirteen with quadratic denominators or fifteen with linear denominators, preserving the labels and motions used for comparison below.

## One meter near minimum travel

Let $Q$ be a compact finite polyhedron in ordinary three-space. Use a geometric triangulation with the two marked positions among its vertices, so the height $z$ is affine on every simplex. Take $z$ to be a nonzero linear functional on the ambient space. Orient it so the start and finish have heights $a\le b$. Allow continuous paths in $Q$ between them on $[0,1]$ with the uniform topology. Waiting, contact and reversal are legal. Use the single cap
$$
V_z\le b-a+2\delta,\qquad 0\le\delta<\lambda ,
$$
where $\lambda$ is the smallest positive gap between consecutive distinct vertex heights. Take $\lambda=\infty$ for a single height.

**Theorem.** The inclusion of nondecreasing-height plays in these affordable plays is a homotopy equivalence. All inclusions between limits in this interval are homotopy equivalences. The nondecreasing plays have the planar description below.

### Moving a point to a nearby level

In an open gap $(s_i,s_{i+1})$ between vertex heights, decompose a point in its simplex using barycentric coordinates. Normalize the weights at vertices at or below $s_i$ to make one point, and normalize the remaining weights to make a second. Both groups have positive total weight. The line between these two points has a unique point at every height of the closed gap. Move along this line to the requested height.

The rule agrees on common faces because omitted weights are zero. It is continuous in the open band, including when the requested level is an endpoint. Moving between heights $u,v$ costs at most
$$
\operatorname{diam}(Q)\,|u-v|/(s_{i+1}-s_i)
$$
in ordinary distance. Thus when an input reaches a vertex level and the prescribed displacement in height tends to zero, assigning the identity there is continuous. From one interior level to another the rule is invertible, since moving along the line preserves both normalized weight lists.

There need be no inverse at an endpoint. For example, let a lower triangular sheet narrow to a point $A$ at height one, an upper triangular sheet widen from a different point $B$ there, and join them only by the horizontal edge $AB$. The lower end map into that level is constant at $A$, the upper one constant at $B$. Neither sees the interior of $AB$. Our construction retains the full level section, including the horizontal edge, and never requires a lift out of that section.

### Straightening a path with reversals

Write $z(t)$ for the actual height. Its total downward travel is $(V_z-(b-a))/2\le\delta$. Its running maximum $R(t)$ is between $z(t)$ and $z(t)+\delta$. Using $R$ alone could move a point through a wall at a critical height.

Choose $\eta$ with $\delta\le\eta<\lambda$. On each interval $[s_i,s_{i+1}]$ from $a$ through $b$ define a nondecreasing continuous function $f$ that is constant $s_i$ through $s_i+\eta$, then linear up to $s_{i+1}$. Continue it as $b$ above $b$. For $a=b$ use the constant function $a$.

Use the new height $f(R(t))$. At a vertex height it agrees with the old height. In an open gap it lies in the closure of that very gap. Indeed if the old point is below the next vertex height, the running maximum can overshoot it by at most $\delta$, inside the constant part of $f$. Any excursions below $a$ or above $b$ stay within one adjacent gap and are sent to the corresponding endpoint height.

Interpolate heights linearly and move the physical point by the simplex rule. The pointwise operation is continuous on the compact set of triples $(q,R,v)$ with $q\in Q$, $\max(a,z(q))\le R\le\min(b,z(q))+\delta$ and interpolation parameter $0\le v\le1$. Indeed at a seam the new height lies between $f(\max(a,z(q)))$ and $f(z(q)+\delta)$, where both bounds tend to the seam height. Apply the displacement estimate. Uniform continuity there and continuity of running maximum give a continuous homotopy on paths. Both endpoints stay fixed. The new height is nondecreasing, and convexity of variation keeps the interpolation within budget. Applied to an originally nondecreasing path the entire homotopy is nondecreasing in height. This gives the two homotopies for the claimed equivalence. A common $\eta$ works for any closed range of the stated budgets.

### Exactly what the planar sections retain

List the vertex levels from start to finish. At level $s_i$ let $V_i$ be the planar section of $Q$. For each intervening open gap let $E_i$ be its midpoint section. From $E_i$ there are two continuous maps to $V_i,V_{i+1}$ by moving along the simplex lines to their ends.

The following data, with the ordinary product and uniform path topologies, give the solution space up to homotopy.

* Pick a point $e_i$ in each $E_i$.
* At each $V_i$ give a timed path in that section from the upper image of the preceding point to the lower image of the next. Use the specified start or finish instead at the outer ends.

These choices form a homotopy pullback along a sequence of sections. It matters how the two images sit in the common section. If $a=b$, only the path in that one slice remains.

**Proof.** To realize the data, concatenate the chosen level paths with the straight crossings on their simplex lines, giving every piece a fixed positive time and using constant speed in height on crossings. For extraction from a nondecreasing path, place a symmetric triangular bump in each gap centered at its midpoint and supported on its middle half. Use the mean of the times weighted by this bump of the path height. Every crossing gives a positive denominator. These marks depend continuously on the path, are strictly ordered and lie inside their respective bands by monotonicity. Send the position at each mark along its line to the midpoint to obtain $e_i$.

Between marks, send every point along its own line to the common vertex level, fixing points already on it. Include the initial and final pieces. Each such segment stays within the nearest three quarters of the adjacent gaps measured from the common level. Its collapse is uniformly continuous on that compact part of $Q$ by the displacement estimate at the common level and the open-band formula elsewhere. Evaluation at the varying marks and affine rescheduling to $[0,1]$ are continuous in the uniform topology. The resulting paths have the required endpoints.

For the homotopy, first reschedule between marks and insert waits at the two ends of each piece. Interpolate its heights toward the common vertex level by a factor $v$ from zero to one. Turn the waits into the two portions of simplex lines joining the original marks to the displaced ends. These moves preserve nondecreasing height, including for partial collapse. At full collapse each pair of consecutive joins traverses the selected line through its original mark. Slide that mark to the midpoint, then use the prescribed timing. All time changes are interpolations of continuous nondecreasing clocks. Conversely, on a path made from the data with linear crossings, the symmetric bumps select the middle of each crossing. Extracting returns the same points and the same level paths with endpoint pauses. Removing the pauses continuously gives the identity.

The comparison is related to the use of diagrams and homotopy limits for [time-dependent evasion paths in Adams, Chapter 4](https://people.clas.ufl.edu/henry-adams/files/Thesis_HenryAdams.pdf#page=40). Here elapsed time can differ arbitrarily from height, and the cost bound allows reversals before straightening.

**Obstruction.** Every planar finite polyhedron has the homotopy type of a finite graph. Triangulate it and repeatedly remove a triangle along a free edge. If any triangles remain, the union of those triangles has an outside boundary edge. Each component of a graph has contractible universal cover.

Project the displayed data to $\prod_i E_i$. This is the pullback of the product of endpoint evaluation fibrations on paths in the $V_i$. Endpoint motions lift by adding the two endpoint tracks to the old path, reversing the initial track. Give these additions durations tending to zero with the lifting parameter. Each nonempty fiber is a product of fixed-endpoint path spaces in planar sections and has all positive homotopy groups zero, since each factor is equivalent to a based loop space of a graph. The [homotopy exact sequence of a fibration](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=385) now shows
$$
\pi_j(\text{solutions})=0\quad(j\ge2),\qquad
\pi_1(\text{solutions})\hookrightarrow\prod_i\pi_1(E_i)
$$
at every solution. The latter group is a product of free groups. Neither a two-sphere nor a real projective plane can occur under these hypotheses.

### A sharp cutoff and physical examples

The strict upper cutoff cannot be included in general. Use the product with $0\le y\le1$ of the following closed rectangles, listed by $x$ intervals at successive heights.

| Height band | Allowed $x$ intervals |
| --- | --- |
| $[0,1]$ | $[0,1]$, $[2,5]$ |
| $[1,2]$ | $[0,1]$, $[2,3]$, $[4,5]$ |
| $[2,3]$ | $[0,3]$, $[4,5]$ |

Take the union at shared heights. From $(0,0,0)$ to $(4,0,3)$ a point must first reach height two to pass $x=1$ and then descend to height one to pass $x=3$. Vertical travel five suffices. The solution set changes from empty to nonempty at exactly $\delta=\lambda=1$.

For a positive construction alternate full rectangular rooms and gate slabs, each of height one. A slab over a closed planar region $A$ permits exactly $A$ in horizontal position throughout its open height interval. At either end it meets a full room. Use $m$ slabs, $m+1$ rooms and outer endpoints at heights zero and $2m+1$.

For this grid the simplex-line rule may be replaced by vertical motion since sections are constant in each open band. All vertex sections are full rectangles. The planar description contracts their path factors by straight interpolation to chords, continuously in their endpoints. Mid-room choices are contractible. Hence every limit
$$
2m+1\le V_{\rm limit}<2m+3
$$
gives precisely the homotopy type $\prod_i A_i$.

To get a connected graph component of cycle rank $k$, take a rectangle of width $2k+1$ and height three, removing the interiors of $k$ disjoint unit squares across its middle row with unit gaps. This has the homotopy type of a bouquet of $k$ circles by the planar collapse and Euler characteristic. Separate components by unit gaps and take a common room rectangle. This realizes any product of nonempty finite graph types in a solid of connected interior. The rooms allow any choice of components at the consecutive gates. For twelve square frames, limits from 25 inclusive to 27 exclusive all give $(S^1)^{12}$. This is a fixed topology throughout that interval. To prescribe a changing graph filtration see the [three-axis construction](../spaces/axis_births.md).

These grid solids admit a positive-volume translating box. For a closed union $Q$ of grid boxes with minimum step $\lambda_j$ on axis $j$, take a centered box $P$ with half-widths $r_j<\lambda_j/2$ and use the housing $Q+P$. Legal centers are exactly $Q$. To rule out a center $q\notin Q$, in each coordinate strictly between grid planes choose the point of $[q_j-r_j,q_j+r_j]$ closest to the midpoint between the two adjacent grid planes. Its distance to both planes exceeds $r_j$. For $q_j$ on a plane choose $q_j$ itself. A contributing grid box in the sum must then contain $q_j$ in each coordinate. A coordinate outside the global bounds is excluded by taking the outward extreme. Hence the chosen point of $q+P$ cannot be covered. The reverse inclusion follows directly from the sum. This uses fixed orientation and closed contact, as in the [two-meter housing](../spaces/two_meter_sphere.md#a-box-of-positive-volume-and-a-sharp-height-limit).

## A cup product obstruction for additive tests

Consider any finite support complex cut out by $p\ge1$ nonnegative additive inequalities. Discard forbidden singletons, including vertices with positive charge in a zero-allowance row. Ignore any now-vacuous rows and normalize positive allowances to one. Harmless zero rows may be retained to keep the count $p$. Write $w_j(v)$ for each resulting charge. This includes the [stable projection model](../spaces/stable_diagrams.md) with one additional control reading. For background on scalar threshold complexes see [Pakianathan and Winfree](https://journals.tubitak.gov.tr/math/vol37/iss3/14/). The condition used here is the **intersection** of all row tests.

**Theorem.** Every product of $2p$ degree-one cohomology classes on this complex is zero, over any commutative coefficient ring.

Call a vertex light if every charge is at most $1/3$ and heavy otherwise. All triples of light vertices fit, so every 1-cocycle is a coboundary on the light subcomplex. Explicitly, choose one light base vertex and use its outgoing edge values as a primitive on the others. Subtract a coboundary extending this primitive by zero to the heavy vertices. Thus each class has a representative zero on light edges, including vacuously when there are no light vertices.

In every face at most two vertices are heavy in each row, so there are at most $2p$ heavy vertices. Consider a face $S$ of exactly $2p$ heavy vertices. Each row must have two of them with charge strictly above $1/3$. Let $a,b$ be distinct light vertices that can each extend $S$. Then **every $v$ in $S$ makes a triangle with $a,b$**. In row $j$ write $r=1-\sum_{u\in S} w_j(u)$. We have $0\le r<1/3$. Both new charges are at most $r$, and $w_j(v)<1-r-1/3$ since another heavy charge is present in that row. The sum of the three charges is therefore less than one.

Order all light vertices first. Evaluate the [simplicial cup product](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=215) of the chosen $2p$ cocycles by multiplying along consecutive edges. A $2p$-simplex with two light vertices contributes zero. Every other $2p$-simplex is a single light vertex followed by a heavy face $S$ as above. Its value depends only on $S$. The first edge value is independent of the extending light vertex by the triangle just proved and the zero value on the light edge. Every other edge is unchanged.

Define a cochain on $(2p-1)$-simplices by this common value on each extendible all-heavy $S$, zero elsewhere. Its coboundary equals the entire product since only omitting the initial light vertex can contribute, with positive sign. This proves the theorem.

It follows that a $d$-torus or real projective $d$-space requires $p\ge\lfloor d/2\rfloor+1$ rows, since a degree-one product of length $d$ survives, using mod-two coefficients for projective space. See [Hatcher, Section 3.2](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=222). This is an obstruction for the homotopy type alone. Even unlimited extra labels cannot remove it. The [two-row theorem](../spaces/two_rows.md) gives stronger restrictions at small row counts. The one-meter example shows why this lower bound cannot be used for unrestricted geometry.

### A stronger obstruction using the fundamental group

Let $K$ be the support complex. There is a finite cell complex of dimension at most $2p-1$ and a map from $K$ inducing a bijection of components and an isomorphism of fundamental groups at every basepoint. The point of the map is that **every map to an aspherical CW complex factors through it up to homotopy**, by [the classification of maps into a $K(G,1)$, Hatcher, Proposition 1B.9](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=99). This also bounds the degrees of detectable classes pulled back from aspherical targets, even if they are not products of degree-one classes.

Here is the construction. Retain the full heavy subcomplex. If light vertices exist, replace the light subcomplex by one vertex $o$. For each heavy vertex $v$, label its light neighbors by the connected components of the light part of its link. Thus two light neighbors are joined in this link when they form a triangle with $v$.

For each nonempty heavy face $S$ and each light vertex $a$ extending it, form the tuple of labels of $a$ in those links, one coordinate for every $v\in S$. Add a simplex with base $S$ and apex $o$ **per distinct tuple**. Its face dropping a heavy vertex uses the restricted tuple. This defines a complex of glued simplices, possibly several with the same vertices. Map each original mixed simplex linearly to the simplex for its heavy face and light tuple. Every light vertex of the original simplex gives the same tuple by the triangles inside it. This makes the map continuous across faces.

To check the fundamental group, first collapse the light subcomplex, which is connected and simply connected when present. This preserves fundamental groups by van Kampen. The edge-path presentation now has one edge from $o$ to $v$ per original light neighbor of $v$. Triangles with two light vertices identify exactly the edges within each link component before imposing the other relations. Triangles with one light vertex then give one relation per realized pair of labels, and all-heavy triangles are unchanged. This is precisely the presentation for the constructed map, with repeated relations removed. Components likewise agree.

The only possible $2p$-cells have all-heavy bases of size $2p$. Each such base has at most one tuple by the triangle argument above, and no larger heavy coface. Collapse each existing top simplex along that free base. This gives the stated dimension. In particular, for any connected finite aspherical complex of homotopy type $K$, the identity factors up to homotopy through dimension $2p-1$, so its homology above that degree must vanish.

## Grouping higher ranks in the incidence construction

We can improve the upper bound for arbitrary complexes at the price of potentially finer readings. Use the [two barycentric subdivisions](../spaces/incidence_limits.md#why-two-subdivisions-help). In the first subdivision give vertices colors by original face size, $1,\ldots,h$. A vertex of the second subdivision is a nonempty simplex $F$ of the first and has rank $|F|$. We need exactly the collections ordered by inclusion.

Choose a positive group width $q$. For each lower rank $a<h$, partition the higher ranks into consecutive groups of at most $q$. For each group of actual size $b$, each color and each of two opposite orders of the $m$ labels **of that color**, make one row. Code $x(F)$ by the position of the present label in the chosen order, or zero for absence. There is at most one present label. The following integer scores let one lower label check the whole group.

$$
L_m=1,\qquad L_i=bL_{i+1}+1\quad(i=m-1,\ldots,0),\qquad D=2bL_0+1.
$$

At allowance $D$, charge rank $a$ the amount $D-bL_{x(F)}$. Charge each rank in the group $L_{x(F)}$. All other ranks cost zero. In the reversed order for $a=h-1$ only, add the original $L_0$ to all the $L_i$ before computing charges, keeping $D$ unchanged. Here $b=1$, so consecutive scores still differ by one.

* The ordinary order charges every lower-rank vertex more than half. The special reversed row charges every top-rank vertex more than half. Thus any admitted collection contains each rank at most once.
* Without the lower rank, even the full group of distinct ranks fits. With it, if each higher code is at least the lower one, their sum of charges is at most $b$ times the lower score. A single smaller code already exceeds that residual allowance by the recurrence.
* Both orders together therefore enforce the presence of every lower label at every higher rank in the group. Testing all colors enforces inclusion. Every chain passes all tests.

Divide scores by $D$ for a slot and use allowance $1+1/(2D)$. The [stable realization](../spaces/stable_diagrams.md) tolerates errors strictly below $1/D$ in that projection's travel units, with the usual half-unit margin on its separate control. The number of rows is
$$
2h\sum_{a=1}^{h-1}\left\lceil\frac{h-a}{q}\right\rceil .
$$
At $q=1$ the denominator is $2m+3$. At $q=h-1$ there are only $2h(h-1)$ rows, with $L_0=1+b+\cdots+b^m$. For $h=1$ use one row of unit charges and allow one member. An empty complex can use a single forbidden dummy vertex.

For a prescribed finite diagram apply the same comparison to the colored order complex of the grade and face poset, using its longest chain size for $h$. Append the grade rows as in the [graded construction](../spaces/incidence_limits.md#the-graded-construction). The subdivision and grade maps stay the same. With $h=3$ this also reduces the [group presentation construction](loop_space.md) to twelve comparison rows and one control, keeping its marked loops.

### What six fewer readings cost

For two generators with defining word $aba^{-1}b^{-1}$, the presentation complex has 18 vertices, 54 edges and 36 triangles. Both constructions give the same 648 stage labels, the same path of 48 legs around the defining word and the same horizontal cap of 2,523,311. The comparison below counts convex cells emitted for the center region. The margin applies independently to every travel limit and is strict.

| Comparison | Stable readings | Total height | Cells | Smallest travel margin |
| --- | ---: | ---: | ---: | ---: |
| Separate rank pairs, default | 19 | 25,920 | 41,472 | $1/436$ |
| Four orders, linear | 17 | 23,328 | 37,064 | $1/179$ |
| Group all higher ranks | 13 | 18,144 | 32,400 | $1/144115188075855869$ |

The largest palette consists of the 54 edges. For its group of width two, $L_0=2^{55}-1$ gives $D=2^{57}-3$. The ungrouped default uses a different code with denominator $4(18+54+36)+4=436$. Thus grouping preserves the loop question but can cost substantial measurement precision. The number of cells is a count of the construction, with no minimality claim.

Run **python -B lab/loop_space.py 2 --grouped --relation 1 2 -1 -2 --word 1 2 -1 -2** and omit **--grouped** to compare. In Python, pass **grouped=True** to [static](../../lab/incidence_limits.py) for a single complex or to [presentation or realize](../../lab/loop_space.py) for a marked group or graded family. The lower-level **grouped_rows** function also accepts an intermediate **group_size**.

### A nonzero cup square in thirteen readings

Take the ten triangles
$$
123,\ 124,\ 135,\ 146,\ 156,\ 236,\ 245,\ 256,\ 345,\ 346.
$$
Their sum over the two-element field is a cycle since every edge occurs twice. The cochain that is one on $25,26,34,36,45$ and zero elsewhere is a cocycle. Its square evaluates to one on triangle $345$ and zero on the other nine. Thus the square survives in cohomology. This is the six-vertex real projective plane. The triangles form a connected closed surface with each vertex link a five-cycle and Euler characteristic $6-15+10=1$.

The two subdivisions give 181 stage labels. With group width two there are twelve rows plus the control reading. The largest palette is the fifteen original edges. Its width-two row uses $L_0=65535$ and $D=262141$. The direct integer prescription therefore tolerates any error strictly below $1/262141$ on each actual travel limit. This is a mathematical margin that could demand very fine measurement.

## Seventeen readings with linear denominators

For $h=3$ there is a useful middle option. Write $N$ for the number of nonempty faces in the original complex. Use the width-one tests above for ranks 1 against 3 and 2 against 3. This takes twelve rows and also rejects repetitions of any rank. For ranks 1 against 2, four more rows suffice, giving **seventeen travel readings** with denominators at most $2N+3$. The travel margin is therefore at least $1/(2N+3)$.

A singleton must be separated from every edge not containing it. This is a restricted version of [suitable permutations](https://arxiv.org/abs/1603.02807) since the edge always has two different colors. Write $a,b,c$ for the three colors and list these orders from low to high.

| Color order | Labels inside each color |
|---|---|
| $abc$ | increasing |
| $cba$ | increasing |
| $bca$ | decreasing |
| $acb$ | decreasing |

In each order give the lowest color score zero throughout. Enumerate the other two colors consecutively starting at **zero**, ending at $L$. Let $x$ be the singleton score and $y$ the maximum of the two edge scores. Charge $L+1+x$ and $L-y$ respectively with denominator $2L+1$. Rank-three charges vanish here. The pair passes exactly if $x\le y$.

Inclusion always passes. If the singleton's color is absent, some order puts that color highest, above both endpoints. Otherwise take the direction in which the singleton beats the edge's different label of its own color. The two orders using that direction reverse the color order, so one puts the singleton's color above the other endpoint as well. Even if the winning color is middle, the singleton beats another label in that color, hence scores strictly above zero. All valid chains pass since at most two of their members pay on these rows.

Run **python -B lab/loop_space.py 2 --linear --relation 1 2 -1 -2 --word 1 2 -1 -2**. The option uses separate width-one tests in other dimensions. On the same commutator the new construction improves both count and margin over the default. It preserves every stage label and all marked walks.

## A sharp precision cost for one shared comparison

Does the exponential precision loss in a grouped row just come from choosing integer scores? For one particular job the loss is unavoidable, even with arbitrary real charges and different codes on different ranks.

Fix $m\ge2$ ordered labels and $b\ge1$ higher ranks. One row has lower charges $w_i\in[0,1]$ and nonnegative charges $u_{j,i}\in[0,1]$ in higher rank $j$ for label $i$. The row must accept the lower member $i$ with all $b$ matching upper members. For $i>1$ it must reject the lower member $i$ paired with **any one** upper member labeled $i-1$. Charge twice the sum in actual travel units, ignoring the fixed offset. Then the largest symmetric open travel tolerance is exactly
$$
e_{\max}=\frac{1}{b(1+b+\cdots+b^{m-2})}.
$$

Write $T_i$ for half the nominal cap less $w_i$. Tolerance $e$ forces
$$
T_i\ge\sum_j u_{j,i}+e/2,\qquad
u_{j,i-1}\ge T_i+e/2.
$$
Consequently $T_{i-1}\ge bT_i+(b+1)e/2$ and $T_m\ge e/2$. Subtract $T_m$ and iterate. The difference $T_1-T_m=w_m-w_1$ is at most one and at least $eb(1+b+\cdots+b^{m-2})$.

For equality put $L_m=0$, $L_{i-1}=bL_i+1$ and $D=bL_1$. Use $w_i=1-bL_i/D$ and $u_{j,i}=L_i/D$, with nominal travel cap $2+1/D$. Even every subset of upper members with labels at least $i$ passes, and one smaller label fails. The bound concerns this comparison alone. Repeated-rank exclusions, missing colors and absent labels may call for other tests or larger denominators. It gives no lower bound for all encodings with the same number of rows.

**Equality forces the cap.** In the same unit scale, tightness requires $w_1=0$, $w_m=1$ and $T_m=e/2$, hence nominal travel cap $2+e$. [SharedPrecision.lean](../../proofs/SharedPrecision.lean) proves the bound, these equality constraints and the construction with arbitrary occupied subsets of upper ranks. It numbers the labels in reverse, starting at zero. Its ordered additive formulation separates the dense-scale interpretation of open errors from the closed margin inequalities checked in integer ticks. It does not assume that all physical encodings must use this row.

## Reproduction and limits

Run **python -B lab/test_universal_axes.py**. The [checks](../../lab/test_universal_axes.py) recover planar components and cycle ranks from the generated boxes. They include twelve square frames, disjoint components, the sharp threshold example and a path on which the raw running maximum would go through a wall. They test the simplex rule on the two narrowing sheets and a tetrahedron crossing several levels.

Other checks cover the heavy-face estimate and compare the grouped rows against all pairs and maximal chains in small subdivisions, including the tetrahedron at three group widths. The projective-plane check computes the cup square, tests all pairs of the 181 labels and measures a canonical path in the stable realization. The commutator check compares both constructions, including every marked leg and the cell counts above. A graded example checks how the loops become affordable.

The theorems concern mathematical path spaces. The finite calculations do not verify every homotopy, manufacturing tolerance or human use. There is no accompanying Lean proof. The constant-meter question for arbitrary three-dimensional constructions remains open here.
