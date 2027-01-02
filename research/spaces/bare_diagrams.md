# How many budget axes does an unmarked diagram need?

Suppose a puzzle is to reproduce a finite list of solution spaces and specified maps between them as budgets increase. Must every *unspecified* comparison of budgets stay forbidden? The answer affects the hardware. There are connected examples whose order dimension is $n$, yet **two independently adjustable limits suffice for every diagram on them**, even when some stages have no solutions.

This note gives three results.

* For diagrams carrying a compatible choice of one solution at every stage, a condition on intervals of the original order gives the exact worst-case number of limits.
* For arbitrary diagrams on orders with no three-element chain, the answer is one or two.
* For an individual diagram there is an exact extension criterion. For finite discrete sets it becomes a finite search over functions.

## What the puzzle must reproduce

Fix a finite poset $P$ with at least two indices. A diagram assigns a finite simplicial complex $X_x$ to each index $x$ and a simplicial map to each comparison $x\le_P y$. Identities and composition hold exactly. Empty spaces are allowed unless a point is required. We compare diagrams through zigzags of natural maps that are homotopy equivalences at every stage. This preserves the full diagram on path components, up to isomorphism.

One mechanism has a fixed space of successful timed plays and $k$ fixed cost functions. Choose a threshold vector $\lambda(x)\in\mathbb R^k$ for each index. A play at $x$ must satisfy all $k$ upper bounds. Require $x\le_P y$ to imply $\lambda(x)\le\lambda(y)$ coordinatewise. The maps on these spaces are inclusions. **Additional comparisons of thresholds are allowed.** Only the restriction to $P$ has to reproduce the input. We count a positive number of axes and allow the mechanism, costs and settings to depend on the diagram.

A pointed input has a chosen vertex at each index, preserved by every map. The construction below can even provide one common physical play representing those vertices. The lower bounds work if the distinguished play need not be tracked in the output.

Use the [Dushnik–Miller dimension](https://fa.ewi.tudelft.nl/~hart/set_theory/material/dushnik_miller-partially_ordered_sets.pdf) $\dim Q$, the least number of linear orders whose intersection is $Q$. Equivalently embed $Q$ by coordinatewise comparisons of rank vectors. From thresholds, take one linear extension of $P$ for breaking ties and sort by each coordinate, using that same extension for ties. Their intersection $Q$ extends $P$ and uses only comparisons already present between thresholds. Thus equal thresholds cause no problem.

## Exact worst case for pointed inputs

Write $[a,b]_P=\{x\mid a\le_P x\le_P b\}$. Define

$$
r(P)=\min\left\{\dim Q\ \middle|\ Q\supseteq P,\quad
[a,b]_Q=[a,b]_P\text{ for all }a\le_P b\right\},
$$

where $Q$ runs over partial orders on the same indices. This is a finite test. Equivalently search for the fewest linear extensions of $P$ such that, for each $x\notin[a,b]_P$, some extension puts $x$ before $a$ or after $b$.

**Theorem.** The worst-case minimum number of axes over all pointed inputs is $r(P)$. A single diagram of connected finite complexes forces the bound. For arbitrary inputs it remains a lower bound.

**Forcing the intervals.** Give each index $u$ two distinct positive dimensions $i_u,j_u$, using all numbers from $1$ through $2|P|$ once. At $p$ take a wedge of the following spheres at a single vertex.

* The sphere of dimension $i_u$ is present exactly when $u\le_P p$.
* The sphere of dimension $j_u$ is present exactly when $p\le_P u$.

An arrow acts identically on each surviving sphere and collapses any disappearing sphere to the chosen vertex. Take boundaries of simplices for the spheres. These are strict simplicial maps, and composition holds because a sphere cannot disappear then return along an increasing chain.

Whenever $a\le_P b$, the map on reduced homology is nonzero in both dimensions $i_a,j_b$. If $\lambda(a)\le\lambda(x)\le\lambda(b)$ as threshold vectors, the map factors through the stage $x$ in **both** dimensions. Hence $x$ has both spheres, forcing $a\le_P x\le_P b$. This argument needs only the induced homology diagram and applies through all allowed zigzags. Sorting the thresholds now proves the lower bound.

**Sufficiency.** Fix an order $Q$ attaining the minimum. Extend any pointed input by giving every new arrow the constant map to the destination's distinguished vertex. If $a\le_Q x\le_Q b$ and $a\le_P b$, interval preservation puts both steps in $P$. If $a\not\le_P b$, at least one step is new and the composite is the required constant map because the old arrows preserve the distinguished vertices. This proves strict composition. The realization below uses $\dim Q$ axes.

The whole interval condition matters. A point $x$ originally unrelated to the endpoints of a chain $a<b$ can be placed between them by **two** new arrows. Merely checking that no new comparison orders an incomparable pair with a common bound misses this particular obstruction.

### Two-dimensional connected witnesses

The lower bound does not require growing the dimension. Assign $2|P|$ distinct primes instead of distinct sphere dimensions. For prime $r$ use a triangle boundary with vertices $v_j$ indexed modulo three, a $3r$-gon with vertices $u_i$ indexed modulo $3r$, and a fresh vertex $w$. Fill exactly the triangles

$$
\{u_i,u_{i+1},v_{i+1}\},\qquad
\{u_i,v_i,v_{i+1}\},\qquad
\{w,u_i,u_{i+1}\}
$$

and all their faces, reducing $v$ indices modulo three. The first two families triangulate the mapping cylinder of the $r$-fold wrap of the polygon around the triangle boundary. They are the strips of an annulus whose lower edges are identified in order with the three target edges. The distinct upper vertices and the two distinct lower neighbors of each upper vertex ensure exactly these identifications. The last family fills the polygon. Retracting the cylinder to the target circle identifies the attached disk boundary with $r$ turns, so first integral homology is $\mathbb Z/r$. Use $v_0$ as the wedge point.

At each stage the first homology is now a direct sum of the active cyclic groups. Its subgroup killed by multiplication by $r$ is nonzero exactly when that particular summand is present. All homomorphisms preserve these subgroups, so the two factorization tests above work in degree one alone. This witness is connected, two-dimensional and uses the same identity and collapse maps.

### When a few discrete observations suffice

Every incomparable pair with a common lower or upper bound must remain incomparable. For instance if $a\le_P x,y$ and $x\le_Q y$, interval preservation for $[a,y]$ forces $x\le_P y$. The dual argument uses a common upper bound. Thus if every incomparable pair shares some bound, even if the bound varies by pair, $r(P)=\dim P$.

A single discrete diagram with at most $|P|+2$ points per stage already forces all of these pairwise requirements. Use a basepoint and two kinds of tokens. At $p$ put $I_u$ for $u\le_P p$ and $D_u$ for $p\le_P u$. Preserve each surviving token and send any disappearing one to the basepoint. The size bound follows because the principal lower and upper sets intersect only at $p$.

Suppose $x,y$ are incomparable but the thresholds give $x\to y$. At a common upper bound $s$, the image from $x$ contains $I_x$, which the image from $y$ misses. At a common lower bound $a$, the token $D_y$ from $a$ merges with the basepoint at $x$, yet survives at $y$. Either situation precludes the required factorization. These tests also apply to an arbitrary diagram problem allowing unpointed inputs.

## All orders of height at most two

**Theorem.** If $P$ has no three-element chain, the worst case for arbitrary strict finite simplicial diagrams is one axis for disjoint unions of chains and two otherwise. This allows empty stages. More generally, on any finite $P$, one axis suffices for all diagrams exactly when $P$ is a disjoint union of chains.

If a connected component of the comparability graph is not a chain, take a shortest path between two incomparable points in that component. Its first three vertices give incomparable endpoints with a common bound. The discrete test requires at least two axes. Conversely for a disjoint union of chains put all empty stages first, respecting each chain. Concatenate the nonempty tails in any order, choosing one constant map from the last stage of each tail to the first of the next. Take composites. Maps out of the empty space are unique. This gives a diagram on a total order.

For the remaining upper bound divide a height-two order into lower indices $L$ and upper indices $H$, assigning isolated indices to $L$. Split each into empty and nonempty groups, denoted by subscripts $0,1$. Add all comparisons from $L$ to $H$ except those from $L_1$ to $H_0$. No old arrow was excluded, and every added arrow can be filled by a simplicial map because its source is empty or its destination has a vertex. There are no composites of two strict arrows. The resulting order is the intersection of the two lists

$$
L_0,\ H_0,\ L_1,\ H_1
\qquad\text{and}\qquad
L_1^{\rm rev},\ L_0^{\rm rev},\ H_1^{\rm rev},\ H_0^{\rm rev},
$$

where each group is listed arbitrarily in the first order and reversed internally in the second. All required cross comparisons occur twice and every other pair is reversed.

**An unbounded gap.** In the [standard example](https://trotter.math.gatech.edu/papers/100.pdf#page=2) $S_n$ with $n\ge3$, the strict comparisons are $a_i<b_j$ exactly for $i\ne j$. This connected order has dimension $n$. A linear extension can put $b_i$ before $a_i$ for at most one $i$, and the $n$ orders listing the other lower points, then $b_i,a_i$, then the other upper points suffice. Yet the bare problem always takes at most two axes and some diagrams require both. Add an initial comparison from a new common bottom to every stage and the worst case becomes $n$. Every pair now has a common bound and adjoining a bottom leaves the order dimension unchanged.

## A finite check of interval preservation

The [order search](../../lab/test_bare_diagrams.py) adds a new greatest label over each possible lower set, so each naturally labeled order occurs once. It enumerates linear extensions and covers the triples where an outsider must precede the lower endpoint or follow the upper one. It then constructs the intersection of the selected orders and checks its intervals directly. Among the 357 naturally labeled five-element orders, 52 need one axis and 305 need two for the pointed worst case. The 4,824 six-element orders split into 203 needing one, 4,599 needing two and 22 needing three. These counts are for labeled orders with comparisons respecting label order, without quotienting by isomorphism.

Use `python -B lab/test_bare_diagrams.py --full` to include six elements. The checker also verifies the jump from two to three axes on adding a common bottom to the standard six-element example. The [four-counter puzzle](resource_dimension.md) realizes that jump as a merger specification. The interval census does not decide every unpointed problem.

## A criterion for an individual diagram

Given $X$ on $P$, minimize $\dim Q$ over order extensions on the same indices with the following property.

> There is a finite diagram of simplicial complexes and subcomplex inclusions on $Q$ whose restriction to $P$ is connected to $X$ by natural maps that are homotopy equivalences at each stage, allowing zigzags.

**This minimum is the exact number of axes.** For higher-dimensional spaces it is a structural criterion. It gives no finite bound on the search for a suitable diagram of inclusions.

**Finite discrete inputs.** In this case simply enumerate extensions $Q$ and functions for the missing arrows on the *original* sets, retaining exactly those choices that satisfy every composition. Necessity follows by taking path components and transporting the resulting functions along the natural isomorphism with the given sets. Sufficiency follows from the realization below, since every function between discrete complexes is simplicial. Thus this version really is a finite search.

A fixed extension preserving old intervals can fail for unpointed inputs. Let $a,b$ each carry a singleton and map them to distinct points of the two-point set at $s$, with $a,b<s$. Give an unrelated $x$ a singleton. Adding $x<a$ and $x<b$ preserves every old interval. The composites $x\to s$ disagree, even on components. This is why the proof by constant maps required compatible points. This example concerns a specific extension. It makes no assertion that the optimal number differs for these two input classes.

## Proof and realization with positive prices

A threshold realization induces a strict diagram on the order $Q$ obtained by sorting the thresholds. Each stage has finite simplicial homotopy type by the comparison with the input. We first show that such a diagram can be replaced by finite subcomplex inclusions. This proves necessity and provides the input for the converse.

**Finite replacement.** Let $A$ be any strict diagram of spaces of finite simplicial homotopy type over a finite order $Q$. Process its indices in a linear extension. Build finite subcomplexes $Z_p$ of one growing complex with natural homotopy equivalences $|Z_p|\to A_p$. Each nonempty simplex has a single birth index and belongs to $Z_q$ exactly when its birth is at most $q$.

At $p$ put $C=\bigcup_{x<_Q p} Z_x$. Its pieces map compatibly to $A_p$. Indeed any simplex in two pieces was born in a common earlier piece, so the maps agree by naturality. Denote the resulting map by $h:|C|\to A_p$. Take a finite complex $Y$ on fresh vertices and a homotopy equivalence $e:|Y|\to A_p$. Compose $h$ with a homotopy inverse of $e$ and approximate it by a simplicial map $g:C\to Y$ after sufficiently many common barycentric subdivisions of the existing complex. The [simplicial approximation theorem](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=186) gives $e|g|\simeq h$. Subdivision preserves the birth property, with a subdivided simplex inheriting the birth of its largest supporting face.

Form $Z_p$ from $C$ and $Y$ by including the simplex $\sigma\cup g(\sigma)$ and all its faces for every simplex $\sigma$ of $C$. Every new simplex uses a fresh vertex, so the intersection with the previous complex is exactly $C$. Sending the old vertices through $g$ and fixing $Y$ gives a simplicial retraction to $Y$. Straight interpolation realizes a deformation retraction inside the displayed simplices. Compose the retraction with $e$, then use [homotopy extension for a subcomplex](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=24) to adjust this map on $C$ from $e|g|$ to $h$ exactly. It remains a homotopy equivalence. This completes the induction, including the empty case, where an empty target forces $C$ empty.

**One mechanism.** Apply finite replacement to a diagram on $Q$ witnessing the criterion. Choose a realizer of $Q$ of size $k=\dim Q$. For coordinate $j$ assign ranks $\rho_j(x)$ strictly increasing along the corresponding order, scaled into $[0,1)$. Use the [reversible chamber theorem](../universal/universal_sublevels.md#the-chamber-and-the-theorem) with one ordinary control per nonempty simplex of the final union. Allow simultaneous controls exactly on chains of faces. Add a universally compatible control of price 2 on every axis. In resource $j$ the carriage has price 1, an ordinary control born at $x$ has price $1+\rho_j(x)$, and at stage $p$ the allowed total is

$$
B_j(p)=1+2(1+\rho_j(p)).
$$

The chamber deformation applies at every budget because the compatible price is at most twice the minimum in every resource. It uses the same formulas on all axes. The allowed canonical labels satisfy the simultaneous affine price bounds. Along any chain of faces, birth indices and all prices are nondecreasing. The least expensive member of an affordable support therefore meets every bound individually. Keep the affordable prefix of the support, drop the rest and renormalize. Straight interpolation never raises a price. The retained complex is exactly the barycentric subdivision of $Z_p$. The extra control costs too much to survive this trimming at any registered index.

The inclusion of each such subdivision as canonical plays is a homotopy equivalence. The inclusions commute strictly with increasing the thresholds. This gives the required comparison to the original diagram, using positive travel prices, one shared sum constraint and pairwise exclusions. For pointed inputs a single reference play can be ensured by adjoining an auxiliary least index bearing one point and mapping it to each chosen vertex before finite replacement. Use that point itself for the first subcomplex. The corresponding control gives the same canonical play at every registered index. Adjoining the auxiliary index does not increase the number of axes.

These counts concern independent scalar budget limits. They do not count mechanical controls, faces, bits of precision or parts. For the general unpointed worst case the interval test gives a lower bound and $\dim P$ gives an upper bound. The exact combinatorial result above is for pointed diagrams and the stated classes of orders.
