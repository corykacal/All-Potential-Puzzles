# Which smooth surfaces can realize every compact puzzle?

A single fixed mechanism can realize every compact subset of a unit box as its exact space of allowed readings. All moving contact faces can be planes and paraboloids. **One stationary smooth surface can contain all the information**, even with an arbitrarily small bound on the curvature of every active face. There is a sharp threshold on the allowed growth of high derivatives. On the restrictive side, even arbitrarily large finite sets on a line are impossible for a fixed design.

This is a result about exact rigid geometry. In the construction, an error in a reading can require a clearance smaller than every power of that error. A small curvature bound alone gives no useful manufacturing tolerance.

## The threshold

Use the [contact model](profile_gate.md) with finitely many compact solids on closed rectangular translation guides of dimension one or two. Moves are simultaneous continuous translations. Touching is legal and interiors cannot overlap. A setting is a coordinate pinned throughout a play. The observation is the full history of designated positions. A player can aim for a designated reading and reset along the reversed path. A travel budget may depend on the visible history. There is no bound on internal travel.

Let $M_0=1$ and let $M_k$ be positive, nondecreasing and logarithmically convex, with $\sup_{k\ge1}(M_{k+1}/M_k)^{1/k}<\infty$. Require solid membership to be definable using finitely many restricted functions of class $C^M$. On a neighborhood of their compact boxes they obey
$$
|\partial^\alpha f|\le A B^k k!\,M_k,\qquad k=|\alpha|,
$$
for constants $A,B$ depending on the function. Allow polynomial conditions, Boolean operations and real quantification as well. This includes seams and cutoffs at the boundaries of the patches. Require the guides, settings and readouts to be described in this language too. All data use **one common weight sequence**. Mixing distinct quasianalytic classes lies outside the statement.

**Theorem.** For each $n\ge1$ one fixed design with a single real setting can have every compact subset of $[0,1]^n$ as a fiber of readings, with the full configuration in that fiber determined continuously and uniquely by its readings, **if and only if**
$$
\sum_{k\ge1}\frac{M_{k-1}}{kM_k}<\infty.
$$
In the positive case put $m=n+1$. At most $8m^2+9m$ moving solids suffice. The number is an upper bound. Even the [continuous sweep](dial_sweep.md) with prescribed start and finish is available at this size. Its infinite output travel remains unavoidable.

### Why the divergent case is impossible

By the [Denjoy–Carleman criterion](https://www.mat.univie.ac.at/~armin/publ/Gevrey-classes-ext.pdf#page=3) this is the quasianalytic case. The [Rolin–Speissegger–Wilkie theorem](https://doi.org/10.1090/S0894-0347-03-00427-2), as stated in [Wilkie §5.1](https://eprints.maths.manchester.ac.uk/1745/1/Bourbaki_Wilkie.pdf#page=10), gives an o-minimal expansion of the real field for these restricted functions. The full weight in that notation is $k!M_k$, after absorbing the prefactor by scaling the function. The result includes restricted real analytic functions.

The relation on settings and observations is definable in that structure. Indeed membership of a point in a translated solid is definable, interior membership can quantify over a small ball, and collision can quantify over a common interior point. Project away all hidden coordinates. Cell decomposition with parameters first gives a uniform finite bound on the number of components of each fiber, since the slice of each cell is connected or empty. In fact [Wilkie §§4.2–4.4](https://eprints.maths.manchester.ac.uk/1745/1/Bourbaki_Wilkie.pdf#page=9) give finitely many fiber homeomorphism types for each fixed design. Even with any fixed finite number of real settings this excludes all finite subsets of unbounded cardinality on a line. It also excludes a Cantor set at a single setting.

This argument concerns whole feasible sets. It does not treat arbitrary nondefinable observations or acceptance by a separate infinite-time computation.

## A smooth test for a closed planar set

Suppose the series converges. For any closed $K\subseteq\mathbb R^2$ and $0<\kappa\le1$ there is a function $0\le H\le1$ of class $C^M$ with zero set exactly $K$, flat there (all derivatives vanish), and with global Hessian operator norm at most $\kappa$.

Here are the uniform estimates needed for arbitrarily small features. By [Kriegl, Michor and Rainer §§2.2–2.3](https://www.mat.univie.ac.at/~armin/publ/Gevrey-classes-ext.pdf#page=3) take a nonzero compactly supported one-variable bump in the class. Translate the left end of its support to zero. Integrate its square from $-\infty$ to $t$ and normalize by the total integral. The resulting $h$ vanishes for $t\le0$ and is positive for every $t>0$. It has global derivative bounds of the displayed form by the product rule, monotonicity of the weights and compact support of its derivative.

Enumerate the open rational rectangles with closure disjoint from $K$. For $(a,b)\times(c,d)$ use
$$h(x-a)h(b-x)h(y-c)h(d-y).$$
These products have the same derivative bounds up to fixed constants, independently of the sizes of the rectangles. Indeed all four factors are translates or reflections without rescaling, and $M_iM_j\le M_{i+j}$ by log convexity. The sum of the multinomial coefficients in the product rule is at most $4^k$. Weight the products by $2^{-j}$ starting at $j=1$. Every derivative series converges uniformly. Each summand vanishes near each point of $K$, and the rectangles cover its complement. Scale down by a single positive constant for the Hessian bound. The empty sum is allowed. This refines the standard [smooth closed-set lemma, Lee Theorem 2.29](https://math.berkeley.edu/~jchaidez/materials/reu/lee_smooth_manifolds.pdf#page=65) for the bounds required here.

A plate translates by $p=(x,y)\in[0,1]^2$. At a local horizontal point $w\in[-1,1]^2$ its solid occupies heights from $-8$ to $-\kappa\|w\|_2^2$. Above it, at horizontal point $s\in[-3,3]^2$, a stationary solid runs from $-H(s)$ to $8$. The shared horizontal coordinate is $s=p+w$. If $p\notin K$, the interiors overlap at $w=0$ and a height strictly between $-H(p)$ and zero. If $p\in K$, Taylor's bound gives
$$H(p+w)\le\frac{\kappa}{2}\|w\|_2^2.$$
There is only a single touch at $w=0$. Thus the legal plate positions are **exactly** the prescribed closed set in the square. In particular the graph of any continuous unary function with values in the unit interval can be enforced. The graph itself may be nowhere differentiable.

## One stationary face for the entire computation

For an affine comparison $z=f(p)=c+\ell\cdot p$ with $|c|\le1$, $\|\ell\|_1\le1$, use the two [opposed fields](profile_gate.md#two-contact-fields-for-an-equation) with signs $\sigma=\pm1$. At plate height $a$ and bar height $r$ in their local frames take
$$
-8\le\sigma a\le\sigma\ell\cdot w-\kappa\|w\|_2^2,\qquad
\sigma f(s)\le\sigma r\le8.
$$
Extend the affine formula across the entire field. Since $s=p+w$ and $r=a+z$, interior overlap requires $\sigma(z-f(p))>\kappa\|w\|_2^2$. Each strict violation works at $w=0$. Equality gives a single touch in each field. The contacts are away from rims. Every active face has absolute principal curvatures at most $2\kappa$, by the Hessian bound for its graph. The backs, rods and seams need no smoothness guarantee.

Use a plate for each unary graph test. Two affine comparisons tie its coordinates to the input and output bars. For a binary weighted average, tie both inputs and the output to its plate by three affine comparisons. Use the [beam layout](profile_gate.md#connecting-every-feature) with one extra column beyond all bars. Extend the unary row beams through this column. In that column place the unary tips at the row centers, facing up, with ordinary negative-height back rods and posts. Use **one** $K$ in world coordinates, the finite union of all the graphs shifted to these row centers. Other rows are at least 400 units away in pitch, so each tip tests its own graph. The stationary slab runs continuously along that column with half-width three, extending three past the end rows. It clears the row beams at height $-24$ and all other columns. Each tip's rod at $-7$ and post at offset $-12$ clear the slab. No hidden selector is needed.

To compile any compact $A\subseteq[0,1]^m$, take the continuous scalar test $F$ of the [closed-set compiler](compact_dial.md#the-closed-set-compiler), using the Kolmogorov superposition theorem. Its $q=2m+1$ summands have $m$ unary inner functions and one unary outer function each. Normalize the inner functions by a common positive scale and shift into the unit interval. Average their values within each summand, absorbing the inverse affine change and factor $m$ into that outer function. Extend the outer functions continuously to the entire unit interval. Normalize each outer output $v$ to $1/2+v/(2D)$ with a common $D\ge1$ bounding all absolute values. The average of the $q$ results is $1/2+F/(2Dq)$. Pin it at $1/2$.

Running averages use two inputs at a time. The gate count is
$$
q(m+1)\text{ unary} + q(m-1)+(q-1)\text{ binary}
= q^2-1.
$$
With one bar per wire and one plate per gate, $m+2(q^2-1)=8m^2+9m$ suffices. For fixed $m$ the moving hardware and weights can be identical for all $A$. Only the stationary graph surface changes. Evaluation is continuous and the tests force every intermediate result, so projection and evaluation are continuous inverses. This preserves every visible motion, family of motions and cost defined on these observations. Use the compact relation in the [sweep theorem](dial_sweep.md#the-sweep-theorem) for $A$. The slab is now fixed for every dial setting, proving the positive direction.

## When a planar guide is necessary

There are two different ways to limit an implementation. One restricts the dimension of each guide. The other restricts where complex surface data can live. The two restrictions interact.

**Moving profiles allowed.** Two perpendicular interval sliders suffice for every compact relation $K\subseteq[0,1]^2$ in the convergent case. Use the single planar test above, but move the tip body by $(t,0,0)$ and the profiled body by $(0,-x,0)$. Relative displacement is exactly $(t,x,0)$. This includes the entire one-output universal sweep with two movers. A single interval slider cannot provide both independent position readings. For arbitrary compact relations in $m\ge3$ coordinates a planar guide is necessary in the worst case, provided the readings must lift continuously to motions. Without that demand a slider can encode a sphere in a Cantor set. The target can be a two-sphere, which [pairwise restrictions on graph tracks](guide_limit.md) exclude. This also applies to a dial with $n\ge3$ outputs by pinning the setting, which adds only a unary restriction.

**Complex data confined to static obstacles.** Suppose all movers are on intervals. Let the moving-to-moving tests and the observation map be definable in one o-minimal structure. Permit *arbitrary* unary constraints on each interval, including those imposed by stationary obstacles. Then every connected component of legal configurations has a definable image, allowing real constants.

To prove this take one component $C$. Its projection $J_i$ on each interval is connected and therefore an interval, possibly a point and with any choice of endpoints. In $\prod_i J_i$ every unary constraint already holds. Intersect this box with the moving-to-moving conditions. The result is definable, contains $C$ and lies inside the original legal space. The connected component of this intersection containing $C$ is precisely $C$ by maximality. Components of a definable set are definable by finite cell decomposition. This reasoning also works with a pinned setting.

Thus a universal dial with unique continuous lifting, direct position readings and all nonalgebraic information on stationary surfaces **needs a planar guide for $n\ge2$**. Pin the setting for the connected graph of $y=x\sin(1/x)/2+1/2$ on $0<x\le1$, completed at $(0,1/2)$ and padded with zero coordinates. Its intersection with $y=1/2$ has infinitely many isolated points and cannot be definable. For $n=1$ the same necessity holds if the unpinned space is required to be connected as in the sweep theorem. The entire joint relation would then be definable and its fiber sizes on finite fibers uniformly bounded.

The construction with a stationary slab attains these dimension bounds. The scalar two-mover construction escapes the last obstruction because its nonalgebraic constraint is *between* moving bodies. For two or more outputs the [countability theorem](../departure/slider_menu.md) now excludes all-interval designs with direct readings even if the profiles move.

## A single design just above the threshold

For $\beta\ge0$ take $M_k=\prod_{j=1}^k \log(e+j)^\beta$. The test series converges exactly for $\beta>1$. In fact a **single** positive construction works simultaneously for every $\beta>1$. Use instead the successive ratios
$$
\frac{M_j}{M_{j-1}}=\log(e+j)\left[\log\log(e^e+j)\right]^2 .
$$
They increase, have bounded $j$th roots, and the integral test gives convergence. For every $\beta>1$ each ratio is at most a constant depending on $\beta$ times $\log(e+j)^\beta$. Multiplying absorbs the extra constant into $B^k$. In particular this one face lies in every Gevrey class of order $s>1$ since the ratios are also bounded by $C_s j^{s-1}$. The obstruction already applies at $\beta=1$, a class larger than the analytic class.

## The price in clearance

In the single planar test let $\Delta(p)$ be the least amount to lift the stationary face vertically to allow the plate at $p$. Then
$$
H(p)\le\Delta(p)=\max_{w\in[-1,1]^2}\left(H(p+w)-\kappa\|w\|_2^2\right)
\le H(p)+\frac{\|\nabla H(p)\|_2^2}{2\kappa}\le2H(p).
$$
The first bound uses the tip, the middle bound uses the quadratic Taylor estimate, and the last uses nonnegativity at $p-\nabla H(p)/\kappa$. Flatness gives $\Delta(p)=o(\operatorname{dist}(p,K)^N)$ for every positive integer $N$ as exterior points in the test square approach $K$. Thus wherever such points exist there is no local estimate $\operatorname{dist}(p,K)\le C\Delta(p)^\alpha$ with $\alpha>0$. This is a limitation of this encoding. It is compatible with [protecting a retract with positive clearance](free_circuit.md), where extra poses are allowed.

## Relation to earlier work

[Bedford, claims 9–10](https://patentimages.storage.googleapis.com/b0/92/fa/9613da36809967/US2415157.pdf#page=4) uses a cam for a function of two inputs. [King, Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3) realizes compact quasialgebraic sets by cabled linkages. [Power](https://doi.org/10.1112/blms/bdp087) studies continuous curves with infinite linkages. The proposed result here is the surface regularity threshold for the whole feasible relation of finitely many solids, with a matching single-face construction. All arguments are mathematical. There is no claim of priority, Lean verification, a finite data file for an arbitrary surface, physical validation or a reliable setting procedure.
