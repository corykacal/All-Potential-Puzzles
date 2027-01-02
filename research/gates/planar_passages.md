# Two openings on a plane admit a finite exact comparison

**Two sliders.** For two disjoint convex polygons, one finite set of crossing positions attains every route minimum at every choice of positive travel prices. With rational polygons and rational meter prices we can decide equality of all named route budget profiles, even with multiple simultaneous meters.

**Three sliders.** Two congruent rational tetrahedra already force unbounded denominators in optimal settings and prices. Thus the dimension threshold for a finite list of optimal settings is sharp. This example does not show undecidability in dimension three. The [counter machine](two_passages.md) uses more coordinates.

Use the [convex crossing model](convex_words.md#model-and-test). Start at rail zero with both sliders zero. End at rail three with both sliders zero. In the open rail strip between one and two stay within an opening. Outside that strip including at its ends, move freely in the outer box. Count total variation of every coordinate including resets. Allow boundary contact, simultaneous moves, pauses and reversals. Reduce the crossing list by cancelling adjacent equal pairs. The affordable reduced words index the solution components at each budget.

## A finite construction for arbitrary polygons

Allow points and segments as degenerate polygons. Write $A,B$ for the two disjoint nonempty compact convex polygons. For now fix one scalar meter with positive weights. An optimum for a prescribed word minimizes the weighted Manhattan travel through the crossing positions and both resets. The rail adds a fixed price. By [folding](two_passages.md#motion-price-and-folding), for a route $X(YX)^r$ we may instead minimize a half-list from reset through $r+1$ visits with a free final position, and reflect that list.

Strictly separate the polygons by a linear functional $h$. Perturb it slightly if necessary to give both coefficients nonzero, then reflect coordinate axes for the proof so both coefficients are positive. Arrange that $h(A)<h(B)$, meaning every value on A is below every value on B. Reflections preserve distances and reset.

Among half-lists of least travel, maximize
$$
\sum_{i:p_i\in A} h(p_i)-\sum_{i:p_i\in B}h(p_i).
$$
Choose such a list that is a vertex of a cell formed by fixing the weak coordinate orders on all successive legs, including the initial reset leg. Indeed, pick a cell containing a simultaneous optimum. Both objectives are linear there. Optimizing each successively gives a nonempty face, which has a vertex.

**A tie forces both ends of a segment.** Say two adjacent visits tie in $x$ if their first coordinates agree, and similarly for $y$. They cannot tie in both. On a common vertical line the A section lies strictly below the B section by separation. An $x$ tie forces the top of that A section and the bottom of that B section. Otherwise moving the A point vertically up or the B point down within its section decreases the tied leg's cost by that movement's price. There is at most one other incident leg and its increase is at most the same amount. Either the price improves or the secondary objective improves. The same argument for a $y$ tie forces the rightmost A point and the leftmost B point.

Each tie therefore determines the other pose uniquely from either endpoint. Call the partial maps $T_x,T_y$, each defined on the two facing endpoints of every corresponding section with both polygons present. Each is its own inverse on its domain.

**A starting point for every chain.** Join visits by ties, leaving reset out of this graph. A component of $k$ visits has $k-1$ tie equations. If none of the visits is a polygon vertex, the active polygon constraints at each visit have rank at most one. Thus at most $2k-1$ independent active equations are available, unless the component meets a tie with reset. A vertex requires rank $2k$ on the component. No other active constraints connect it to outside visits.

If both reset coordinates tie, the first point is zero. If only one ties and no polygon vertex is present, the first point must lie on a polygon edge whose line is independent of the reset equation. Otherwise the rank bound still falls short. This makes the first point an isolated intersection of that edge with a coordinate axis. Consequently each component contains at least one of the following finite seeds.

* A polygon vertex.
* A vertex of a polygon's section by a coordinate axis.
* The origin if present.

**Termination.** From a seed apply the partial maps wherever possible. Adjacent repetitions of one map cancel. After cancellation the map letters alternate. Starting in A with $T_x$ gives an upward step, then a leftward step, then up again, and so on. Each of the other three cases also moves monotonically in both coordinates, with the signs fixed by the first polygon and first step.

Write $W,H$ for the coordinate spans of $A\cup B$ and $g>0$ for the unweighted Manhattan distance between the polygons. Every step moves at least $g$. The reduced chain has length at most $\lfloor(W+H)/g\rfloor$. Thus the closure of the seeds under the two maps is finite. Every visit in the chosen optimum belongs to it. None of the seeds, maps or bounds depend on the word or prices. Rational input gives rational points, computable by taking line sections. One can simply stop when no new points appear.

## Comparing every length, including simultaneous prices

Make the complete bipartite graph on these samples, with edges between the two openings. Let $N$ be the total sample count. For a half-list of $r$ transitions, record the initial price from reset and the distances along its edges. For a single scalar meter the minimum has an especially short description.

1. Pick a cheapest edge **used** in a minimizing walk with $r\ge1$.
2. Keep the prefix up to the tail of that occurrence, erasing loops from the prefix so it is simple and retains its endpoints.
3. Spend all remaining steps crossing that same chosen edge back and forth. Every erased or replaced edge cost at least that much. The half-list has a free endpoint, so this cannot worsen the optimum.

Thus for $r\ge N$ enumerate all simple prefixes of $k\le N-1$ edges from the specified starting side, then choose any incident edge $e$ to repeat. With rail price vector $P$, initial cost vector $d_0$, prefix edge sum $d_1$ and edge vector $d_e$, the resulting full-word bill is

$$
b(r)=(2r+3)P+2[d_0+d_1+(r-k)d_e].
$$

For smaller $r$ enumerate the finite sample walks directly. For a single meter the price for $r\ge N$ is the minimum of finitely many affine functions, hence eventually affine. Breakpoints are computable. Anonymous component counts over all budgets are also decidable in the rational scalar case. Clear the common denominators, then encode the multiset of costs by a generating series with one monomial per route. Each tail contributes a geometric series with positive integer exponent step. Equality reduces to polynomial equality after clearing the two devices' series denominators.

For finitely many simultaneous meters, the feasible budget set for each word is **the convex hull of these bills plus the nonnegative orthant**. It contains this set by interpolating the full crossing lists and using convexity of each travel bill. Conversely the sample construction and prefix argument apply to every nonzero nonnegative blend of the meters. A feasible budget outside the proposed closed convex set would have a strictly smaller scalar price under some separating linear functional. That functional must be nonnegative because the set is upward closed. This contradicts exact scalar minimization. Interpolation may use positions between samples. The sample lists alone need not contain a simultaneous witness.

To compare rational devices, check the finite initial range up to the larger sample count, then compare these two upward hulls at every remaining integer $r$. For inclusion, test each candidate $b(r)$ of the first for membership in the second. This is the existence of nonnegative coefficients expressing $(b(r),1)$ as a linear combination of the second device's columns $(b_j(r),1)$ and the orthant columns $(e_i,0)$ for the standard basis $e_i$.

If there is a solution there is one using linearly independent columns. A dependence among columns with positive coefficients allows a change along it until one coefficient reaches zero. Enumerate those subsets and square row minors of their size. For each nonzero determinant, Cramer's rule, the remaining equations and the sign requirements give finitely many univariate rational polynomial sign tests in $r$. Discard identically zero polynomials after recording their sign. Every other polynomial has constant sign beyond a computable root bound, for instance one plus the sum of the absolute lower coefficients divided by the absolute leading coefficient. It therefore suffices to check the remaining integers up to that bound and one beyond it. Reverse inclusion completes the decision. This is a termination argument with potentially very large finite lists.

## Three sliders force unbounded precision

Fix rational $0<\rho<1$. In the three slider coordinates take the following tetrahedra with all prices one. Use the convex hull of each listed row.

| Opening | Three vertices of one face | Apex |
| --- | --- | --- |
| A | $(3,3,2),(2,3,2),(2,3-\rho,2)$ | $(3,3,1)$ |
| B | $(3,3,3),(3,2,3),(3-\rho,2,3)$ | $(3,3,4)$ |

These are congruent by swapping the first two coordinates and reflecting the last about $5/2$. Both have positive volume. The exact bills for $2r+1$ visits are

$$
T_A(r)=4r+19-2(1+\rho)\rho^r,\qquad
T_B(r)=4r+21-2(1+\rho)\rho^r.
$$

Indeed enlarge each tetrahedron to the triangular prism over its specified face with the same last-coordinate range. These are exactly the [orbit openings](two_passages.md#an-orbit-realized-by-two-openings) with $m=1$, $U_0=1$ and $G(x)=\rho x$. For $r\ge1$ their orbit optima stay on the specified faces and so are optimal in the tetrahedra too. At $r=0$ minimize the coordinate sum over each tetrahedron's four vertices to get the same formulas.

On the first half at visit $i=0,\ldots,r$, take $x_i=\rho^i$, $p_i=\rho^{i+1}$. The first two slider readings are $(3-x_i,3-p_i)$ at A and $(3-p_i,3-x_i)$ at B. Keep the last slider at two on A and three on B, then reflect the half-list. At the center for $r\ge1$ the first two readings are forced. In the orbit proof equality requires all $e_i=0$, so $x_r\le U_r$ and $p_r\le U_{r+1}$. Equality of their sum forces both equalities.

For $\rho=1/2$, the five-crossing challenge **A B A B A** costs $105/4$. The middle A requires $(11/4,23/8,2)$. More generally the last correction to either price is $3/2^r$, and the forced middle value of $p_r$ is $1/2^{r+1}$. No fixed finite list of settings suffices, even with real positions. The [rational denominator argument](../travel/poly_words.md#exact-denominators-and-limits-of-finite-pricing) also excludes a finite automaton minimizing additive real tolls.

## What survives in arbitrary dimension

Fix a scalar meter and let $d$ be the weighted Manhattan distance. For any two disjoint nonempty compact convex openings put $g=\min_{a\in A,b\in B}d(a,b)$ and
$$
a_r=h_X(r)-rg.
$$

This excess is nondecreasing, concave as a sequence, and bounded above by the reset price of an X endpoint of any nearest pair. Indeed every transition costs at least $g$ and repeating a nearest pair gives the upper bound. For an optimal half-list of $r\ge1$ transitions let $e_r$ be its last edge price minus $g$. Truncating that edge or repeating it in reverse gives

$$
0\le a_{r+1}-a_r\le e_r\le a_r-a_{r-1}.
$$

Thus one zero increment certifies a constant tail. For both starts together, eventual affine pricing is equivalent to finite optimal sample lists. Eventual affine prices require eventual constant excess by boundedness. A zero increment forces the last optimal edge to be a nearest pair that can be repeated forever. Take the finitely many earlier optimal lists too. The reverse implication follows from the finite graph argument above.

**For polytopes the convergence is at least geometric**, even if it never stops. Split the product of the two openings into cells by coordinate signs of the difference. Distance is affine on each cell. Let $\eta$ be the smallest positive excess above $g$ among their finitely many vertices. If none exists every pair is nearest. Otherwise let $K$ be the diameter of the union in $d$, divided by $\eta$.

Write the final edge as a convex combination of vertices of its cell. The total weight of vertices of positive excess is at most $e_r/\eta$. Replace all those vertices by a fixed nearest pair. The resulting pair is nearest by convexity. Its terminal endpoint has moved at most $K e_r$. Move only the last pose of the half-list to this new endpoint, paying at most $K e_r$ extra, then continue indefinitely along its nearest pair. Hence for $a_\infty=\lim a_r$,

$$
0\le a_\infty-a_r\le K e_r\le K(a_r-a_{r-1}),\qquad
a_\infty-a_r\le\frac{K}{1+K}(a_\infty-a_{r-1}).
$$

This gives a computable approximation rate from rational input. It provides no exact cutoff in higher dimensions.

Even the plane needs the polygon assumption. Use the [two-window profile](long_returns.md#computing-every-alternating-price) with height range $[0,1]$ and gap $1+(1-y)^2$. On a B-first route with $s\ge1$ visits to B the optimal height is $1-1/(2s)$ and the price is $4s+5-1/(2s)$. Its deviation from the limiting line decays only as the reciprocal of the visit count.

## Reproduce

Run `python -B lab/test_two_passages.py`. The [exact tests](../../lab/test_two_passages.py) generate both chains of settings for two triangles separated by a diagonal gap. They compare the finite sample calculation with direct linear programs for three polygon pairs and two price settings. They also check the three-slider costs and middle positions for both starting openings through five visits. These tests cover instances of the construction. They do not implement the general polynomial comparison algorithm.

These are statements about the ideal continuous model, including exact contact. Slider clearance and meter resolution have not been tested physically.
