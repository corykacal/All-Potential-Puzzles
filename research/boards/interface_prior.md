# A shared setting can split a route into three families

Take two copies of [the seven-switch Zero board](../spaces/atlas_cover.md#what-the-third-station-changes). Match their outputs around a triangular dial. If the permitted mismatch grows from zero to half a turn, the number of connected families of matches goes **one, three, one**. At the middle setting two previously impossible assemblies become feasible before either can connect to the original family.

This is a model of an adjustable interface. The tolerance below is a declared distance along the dial, with no claim that a gap between printed surfaces implements that distance. The [motion construction](#making-the-matching-set-the-space-of-optimal-motions) realizes the same distinction for continuous shortest plays.

## What has to match

Suppose one road offers optimal motions $E$ with exit settings $f:E\to B$, and the next offers $F$ with entry settings $g:F\to B$. Assume the two road scores are fixed and attainable together, joining is unrestricted at equal settings, and the halves can be cut continuously at their prescribed lengths. With no intervening adjustment the marked choices are

$$
E\times_B F=\{(x,y):f(x)=g(y)\}.
$$

This is the ordinary pullback. A single landing makes it a product, as in the [common-station theorem](../universal/universal_realization.md#why-actual-common-landings-force-products). Without a compatible pair the sum of separate minima need not be attainable. One must optimize over shared settings. If every station motion is legal, unpriced and retained as a path, the marked choices instead include every continuous path $\gamma$ in $B$ from $f(x)$ to $g(y)$. This is the path model of the homotopy pullback. Forgetting time marks requires a [separate argument for latched roads](../universal/universal_interfaces.md#unmarked-motions-with-latched-road-choices). Allowing the [choice to change inside a road](../universal/universal_interfaces.md#free-motion-inside-a-road) also changes what has to be proved.

| Primary precedent | Scope for a puzzle |
|---|---|
| [Lurie, Definition 2.1.13 and following discussion](https://www.math.ias.edu/~lurie/papers/cobordism.pdf#page=29) | A strict pullback computes the homotopy pullback up to weak equivalence when one map is a Serre fibration. This is a sufficient condition. |
| [Ziemiański, equation (6.4)](https://arxiv.org/pdf/1605.08305#page=12) and [Proposition 5.6 of the execution-space paper](https://arxiv.org/pdf/1502.04498#page=9) | Concatenation already gives a product homeomorphism for natural paths on fixed cube chains. An individual directed path space between corners can have any finite simplicial homotopy type. A variable intermediate setting adds a matching map. |
| [Boehnke, Scheirer and Xue, Definition 1.3](https://arxiv.org/pdf/2108.02895#page=2) | Relative motion planning restricts endpoint pairs and counts local continuous planners. The present question asks for the topology of the entire space of matched optima. |
| [Goubault, Sagnier and Farber, Definition 2](https://arxiv.org/pdf/1812.09382#page=4) and [Recio-Mitter, Remark 1.10](https://arxiv.org/pdf/2002.07693#page=3) | Neither directed execution nor length minimization automatically preserves the fibration property of unrestricted endpoint evaluation. The antipodal circle example changes the number of geodesics. |
| [Hauser, Ng-Thow-Hing and Gonzalez-Baños, pp. 4–5](https://motion.cs.illinois.edu/papers/Hauser-2007-MultiModal.pdf#page=4) | In robot manipulation, changing modes requires a configuration satisfying the constraints of both modes. |
| [Marcucci et al., problem (2.1) and Theorem 5.7](https://arxiv.org/pdf/2101.11565#page=3) | Graphs of convex sets optimize continuous vertex choices and edge costs together. A fixed route with convex constraints and convex objective has a convex set of optimal vertex choices when attained. Extra motion fibers or nonconvex constraints can introduce different topology. |

## Two copies of the folded dial

Use the triple slice of Zero as the selectable register $E$. Its nine states in cyclic order are

~~~text
15  25  35  36  37  27  26  16  17
~~~

Each entry denotes one A label and one C label, with switch 4 understood. Interpolate linearly along each edge. Forget the second digit. The first digit gives a position $p(x)$ on a triangular dial $B=\mathbb R/\mathbb Z$ with labels 1, 2, 3 at $0,1/3,2/3$. The output goes out along two sides and back, pausing when only the second digit changes. Let

$$
M_\delta=\{(x,y)\in E^2:\operatorname{dist}_B(p(x),p(y))\le\delta\}.
$$

Use the shorter perimeter distance. In particular $\delta=0$ is exact agreement. Write $R$ for a bouquet of three circles.

| Tolerance in turns | Homotopy type of $M_\delta$ |
|---|---|
| $0\le\delta<1/3$ | $R$ |
| $1/3\le\delta<1/2$ | $R$ and two separate contractible components |
| $\delta\ge1/2$ | A torus |

**Proof.** Collapse each maximal constant run of $p$ to a point, making the input circle two copies of $[0,L]$ joined at corresponding endpoints, where $L=2/3$. On each copy the output is its interval coordinate. Collapsing in both factors preserves the homotopy type of the matching set. The map onto the resulting set is piecewise linear, surjective, and the preimage of any point is a product of points or closed intervals. Triangulate the map on these finite polyhedra and apply [Cohen's contractible mapping theorem as stated in Barmak, Theorem 5.1](https://mate.dm.uba.ar/~jbarmak/thmafinal.pdf#page=7).

For $\delta<1/2$ the four resulting squares have a main band $|t-u|\le\delta$. In each band deform by straight interpolation to $(r,r)$, where

$$
r=\frac{L\min(t,u)}{L-|t-u|}.
$$

The denominator is positive. At a side with one coordinate zero this sends both to zero, and at a side with one coordinate $L$ it sends both to $L$. The interpolation therefore agrees across the glued sides and fixes the diagonals. Four diagonals with the same two endpoints have three independent loops.

The rest satisfies $|t-u|\ge1-\delta$. This is impossible until $\delta=1/3$. Then two opposite corners appear. In each square the corresponding clipped corner contracts linearly to its corner, respecting the gluings. Equal corners join across all four squares. Opposite corners remain separate from each other and from the main band until $\delta=1/2$, when the entire product is allowed.

**Allowing an actual adjustment gives a different result.** Both outputs lift continuously to $[0,L]$. Any intervening dial path has a unique real lift beginning at the chosen first value and ending at the second plus an integer. Interpolating the lift to the straight segment contracts each such path fiber continuously. The homotopy pullback therefore has one torus per integer. The strict pullback has just the one connected component with three loops. Treating all possible station paths as free changes the answer even though the two apparatuses and their output maps have not changed.

### A comparison with forward winding

For dials that progress only forward with winding counts $d,e>0$, and finitely many flat intervals, every tolerance below half a turn gives $\gcd(d,e)$ circles up to homotopy. Collapse the flat runs as before and use input coordinates in which the maps are $x\mapsto dx$ and $y\mapsto ey$. The residual $dx-ey$ has a continuous representative $h\in[-\delta,\delta]$. Moving $x$ to $x-h/d$ by linear interpolation retracts the band to the exact kernel. Dividing $d,e$ by their gcd gives a primitive integer row, which extends by Bézout's identity to an invertible integer change of torus coordinates. The kernel is accordingly a union of that many circles. This applies to the [degree-two board](../spaces/atlas_cover.md#what-the-third-station-changes). A reversal in the output can invalidate the forward calculation.

## Making the matching set the space of optimal motions

Here is a direct ideal linkage specification. More generally let $P$ be a finite polyhedron inside a coordinate simplex of nonnegative vectors of sum one. Let $M\subseteq P$ be a nonempty closed subpolyhedron. For the dials, realize $E$ as a nine-edge cycle on nine coordinate vertices. Use $P=E\times E$ with the two vectors of barycentric coordinates each scaled by one half, and take $M=M_\delta$.

Give the mechanism a progress coordinate $q\in[0,1]$ and visible nonnegative strokes $z$. Define $w(q)=2\min(q,1-q)$. Impose

$$
z\in w(q)P,\qquad
z\in w(q)M\quad\text{whenever }1/3<q<2/3 .
$$

At the two boundary values of the middle interval allow all of $wP$. This is a closed union of finite polytopes, obtained by scaling each simplex on each affine segment of $w$. Start at $(0,0)$ and finish at $(1,0)$. Charge total variation of $q$ plus the sum of total variations of the coordinates of $z$, allowing simultaneous strokes and pauses.

**Claim.** The optimum is three, and the whole space of minimizing continuous plays has homotopy type $M$.

Every play pays at least one for progress and at least two for reaching a vector of sum one at $q=1/2$ and returning to zero. Any fixed $m\in M$ attains this by $z=w(q)m$ with monotone $q$. Equality forces monotone progress and every stroke nondecreasing on the first half and nonincreasing on the second. The sum condition forces $z$ to be fixed whenever $q$ pauses. Accumulated travel is exactly $3q$, so [fixed-length parametrization](../spaces/face_length.md#splitting-continuously-without-picking-a-pause-endpoint) separates the contractible schedules and leaves paths indexed by $q$ itself.

For $0<q<1$ and $0\le s\le1$ set

$$
\alpha=(1-s)q+s/2,\qquad
z_s(q)=\frac{w(q)}{w(\alpha)}z(\alpha).
$$

Keep the ends zero. Any point of the middle interval samples inside it. The ratio is nondecreasing on the first half and nonincreasing on the second, preserving optimality. The bound $\|z_s(q)\|_1=w(q)$ gives continuity at the ends, uniformly in $s$. This deformation fixes the constant-label plays and ends at $w(q)z(1/2)$. Evaluation at the center supplies the inverse on those plays. This proves the claim without having to choose a time inside a pause.

To encode the polytope union by simultaneous weak polynomial conditions, give each linear inequality $a\ge0$ its unique auxiliary variable $v\ge0$, $v^2=a^2$, using $(v-a)/2$ as the violation. For each polytope sum its violations and impose that the product of those sums vanishes. The auxiliaries are continuous functions on a compact region. [King, Theorem 1.2 and its compact construction](https://arxiv.org/pdf/math/9811138#page=3) gives the corresponding ideal cabled realization with unscored auxiliary coordinates, as explained in the [physical transfer](../universal/universal_realization.md#exact-visible-schedules-through-ideal-cables). This mechanism carries both candidate labels through a common interval. It makes no claim of a free decision after one road has already been completed.

## Independent check and limits

An in-memory polygon count used all $9\times9$ input edge pairs **before** collapsing the stalls. In twelfths of a turn the output vertices are $0,4,8,8,8,4,4,0,0$. On each square clip the affine difference to each closed interval $12k+[-12\delta,12\delta]$ for $k=-1,0,1$. Retain isolated points and segments. Identify periodic sides, merge equal vertices and edges, and count a face for each positive-area clipped polygon.

| $\delta$ | Vertices | Edges | Faces | Euler characteristic by component |
|---|---:|---:|---:|---|
| 0 | 27 | 38 | 9 | −2 |
| 1/6 | 75 | 126 | 49 | −2 |
| 1/3 | 81 | 146 | 65 | −2, 1, 1 |
| 5/12 | 129 | 234 | 105 | −2, 1, 1 |
| 1/2 | 105 | 210 | 105 | 0 |

The proof covers all intermediate values. The check verifies the component changes on the original cells. The pullback concepts, motion-planning distinctions and linkage realization have the precedents above. The dial calculation and travel construction are deductions for these rules. Historical priority, physical clearances and player performance remain unverified.
