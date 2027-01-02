# How a whole family of shortest motions can contain a sphere

In [Exchange](../puzzles/exchange.md), start with bars 1, 2 and 3 high and finish with 4, 5 and 6 high. Let each numbered bar move in its required direction, allowing stops and simultaneous motion. Two plays lie in the same component if one can be varied continuously into the other through plays obeying the same restrictions.

| Clamp | Shortest orders of individual flips | Space of monotone plays, up to homotopy | Whole configuration space, up to homotopy |
|---|---:|---|---|
| Bridge | 36 | Nine points | Eight circles joined at a point |
| Shell | 648 | A three-dimensional sphere | A four-dimensional sphere |
| Open | 684 | A point | A point |

Thus all Shell orders communicate under continuous variation. Nevertheless there is a three-dimensional hole in the space of plays. The result applies to the visible cubical puzzle and, under the hypotheses below, to the ideal translating hardware with its handle clamped. It counts no turns or travel by helpers.

## The slice theorem

Use a finite simplicial complex $K$ to record legal groups. Its [cubical face model](face_lift.md) is

$$
X=\{x\in[0,1]^n:\ \max_i x_i=1,\quad \operatorname{supp} x\in K\},
\qquad \operatorname{supp} x=\{i:x_i>0\}.
$$

A legal position must have at least one coordinate fully on. Every subfamily of a permitted support is permitted. Let $A,B$ be disjoint nonempty faces. Consider the space $P$ of continuous paths from the indicator of $A$ to the indicator of $B$, nonincreasing on $A$ and nondecreasing on $B$. Every other coordinate stays zero. Use the uniform metric on paths parametrized by $[0,1]$. Pauses are allowed.

**Theorem.** $P$ strongly deformation retracts onto a family of four-stage paths homeomorphic to the equal-weight slice

$$
M=\left\{u\in |K[A\cup B]|:\sum_{i\in A}u_i=\sum_{j\in B}u_j=\tfrac12\right\}.
$$

Here $K[A\cup B]$ keeps the faces within the two endpoint groups and $|\,\cdot\,|$ denotes the ordinary simplex realization with weights summing to one. Concretely, for each nonempty $I\subseteq A$ and $J\subseteq B$ with $I\cup J\in K$, take the product of simplices $\Delta_I\times\Delta_J$ and glue their shared faces. Scaling both sets of weights by $1/2$ gives $M$. Its cells have dimension $|I|+|J|-2$.

The slice is empty precisely when no allowed pair crosses the two groups. In that case no monotone path exists, even if a longer route using an outside control is possible. Otherwise a crossing pair gives a route with one change per differing bit. Every shortest visible flip order gives a monotone path by linear strokes.

### Proof by a continuous handoff

Use an equivalent description of $M$ by pairs $(a,b)$ on the two groups, each group having maximum 1 and the union of supports legal. Divide each group by twice its own sum to get the equal-weight point. The inverse divides each group by its own maximum.

**Choose a time.** For a path $\gamma=(x,y)$ in the two groups let $f(t)=\max_i x_i(t)$ and $g(t)=\max_j y_j(t)$. The maximum of $f,g$ is always 1. They run in opposite directions and coincide somewhere, where both must be 1. Consequently $f g$ is positive on a nonempty open interval and its positive set is a single interval by monotonicity. Set

$$
T=\frac{\int_0^1 t f(t)g(t)\,dt}{\int_0^1 f(t)g(t)\,dt}.
$$

This time lies strictly inside that interval and varies continuously in the uniform metric. It requires no first-hit convention at a plateau. Evaluate

$$
a=x(T)/f(T),\qquad b=y(T)/g(T).
$$

Both denominators are positive and the support is unchanged. This gives a continuous map to the stated pair model. The time need not be a literal equal-sum crossing. Separate normalization supplies the slice weights.

**Give the pair a path.** Join the following five positions by straight segments of duration $1/4$ each, writing $\mathbf1$ and $\mathbf0$ for whole blocks.

$$
(\mathbf1,\mathbf0)\ \longrightarrow\
(a,\mathbf0)\ \longrightarrow\
(a,b)\ \longrightarrow\
(\mathbf0,b)\ \longrightarrow\
(\mathbf0,\mathbf1).
$$

The outer strokes stay in pure endpoint groups. The middle strokes use only the given mixed support. A coordinate stays at 1 on each stroke. For this canonical path $c$, the product $fg$ is a symmetric tent on the middle half, so $T=1/2$ and evaluation returns exactly $(a,b)$.

**Deform the given path to that one.** Keep the original $T,f(T),g(T)$ as parameters. First replace the coordinates of the two groups by

$$
x_i(t)\mapsto\min(1,x_i(t)/f(T)),\qquad
y_j(t)\mapsto\min(1,y_j(t)/g(T)).
$$

Interpolate from the original values to the replacements. Support is unchanged, every original 1 stays pinned and all coordinates retain their direction. Next precompose the adjusted path with the increasing piecewise linear map fixing 0 and 1 and sending $1/2$ to $T$. Interpolate the time map from the identity. The resulting path $h$ takes the value $(a,b)$ at $1/2$.

Finally let $m(t)$ be the coordinatewise minimum of $h(t)$ and the canonical $c(t)$. Interpolate linearly from $h$ to $m$ and then from $m$ to $c$. On the first segment the support at each time is contained in that of $h$, and on the second in that of $c$. Through the first half of play a coordinate with $a_i=1$ stays at 1 in both paths. Through the second half a coordinate with $b_j=1$ does. Taking minima and convex combinations preserves the required monotonicities. Thus the interpolation stays legal, including at the midpoint.

These operations depend continuously on the input path. In particular joint evaluation at a varying time and composition with a varying time map are continuous here by uniform continuity of each limiting path. A canonical path has $T=1/2$ and both divisors equal to 1, so every stage fixes it. This proves the strong deformation retraction. The formulas also respect restrictions to smaller allowed families containing the endpoints.

### Overlap and the interpretation of components

If $A$ and $B$ share a member, its value stays 1. The path space is contractible. Use a fixed path deleting the old-only coordinates first, then adding the new-only coordinates. The same minimum interpolation works from every path to that one, with the shared member always pinned.

For disjoint endpoints the slice vertices are legal crossing pairs. An edge changes one member while their union of three labels is legal. This graph computes the components of $M$ because each product cell has a connected edge graph. For an individual shortest order take the last member of $A$ removed and the first member of $B$ added. The latter must be on before the former goes off. This pair gives the order's component. Indeed, during the whole interval of mixed support the two separately normalized blocks trace a continuous path in the slice. At the end of the first addition the resulting product cell contains that pair as a vertex.

A legal adjacent swap sweeps a square of the cubical model. The [swap classification](face_swaps.md) gives the corresponding discrete component test. The slice also retains the higher-dimensional cells. The distinction matters even in a connected example.

## Exchange computed directly

Write $\Delta^2$ for a filled triangle of weights in one group.

* In Bridge only mixed pairs are permitted, giving nine isolated vertices.
* In Open every mixed support is legal. The slice is $\Delta^2\times\Delta^2$, a convex four-dimensional polytope.
* Shell removes exactly the relative interior of that product, where all six weights are positive. The remaining boundary is homeomorphic to $S^3$ by radial projection from an interior point in its four-dimensional affine hull.

As a finite check, enumerate the six-bit masks containing at least one member of each group and passing the clamp. A mask of size $d+2$ supplies one $d$-cell. Its boundary over the field of two elements consists of its one-element deletions still meeting both groups. Direct elimination gives the following ranks, in order of increasing dimension.

| Clamp | Cells in dimensions 0 through 4 | Boundary ranks from dimensions 1 through 4 |
|---|---|---|
| Bridge | 9, 0, 0, 0, 0 | 0, 0, 0, 0 |
| Shell | 9, 18, 15, 6, 0 | 8, 10, 5, 0 |
| Open | 9, 18, 15, 6, 1 | 8, 10, 5, 1 |

The calculation checks the homology. The polytope argument identifies the spaces themselves. More generally, forbidding only the full set of $p+q\ge3$ members between two groups of sizes $p,q\ge1$ gives the boundary of $\Delta^{p-1}\times\Delta^{q-1}$, a sphere of dimension $p+q-3$.

## What transfers through the moving parts

Ordinary homotopy equivalence between two configuration spaces does not automatically compare monotone path spaces. Here the maps and homotopies can be chosen to preserve the directions of the designated visible coordinates. Hidden coordinates may move in either direction. At first allow arbitrary legal helper positions at both endpoints, fixing only the registered visible settings.

### Each hidden split

Use the [cubical split](../departure/face_fibers.md) with $Z=L\cup R$, where $L,R$ are cubical subcomplexes of the unit cube complex $Z$. Its expanded space is

$$
Z'=(L\times\{0\})\cup((L\cap R)\times[0,1])\cup(R\times\{1\}).
$$

Let $p:Z'\to Z$ forget the new hidden bit. Define $F_i(x)=\operatorname{clamp}(3x_i-1,0,1)$ and for $D=L,R$ put

$$
w_D(x)=\max(0,1/3-\operatorname{dist}_\infty(x,D)),
\qquad
s(x)=\left(F(x),\frac{w_R(x)}{w_L(x)+w_R(x)}\right).
$$

Take the weight of an empty side to be zero. At least one weight is positive. Whenever $w_D>0$, a cube of $D$ comes within $1/3$ of $x$. Its fixed coordinates become exactly those endpoints under $F$, so $F(x)\in D$. This proves $s$ is well-defined.

Interpolate $x$ to $F(x)$ inside its original minimal cube. This gives the homotopy to $ps$. On $Z'$ first do the same at fixed hidden value, preserving every side to which $x$ belongs. Then interpolate the hidden value to the target in the fiber over $F(x)$, which is a point or an interval. This gives the homotopy to $sp$.

Every visible coordinate throughout either homotopy is a nondecreasing function of its own old value fixing 0 and 1. Applied pointwise to paths, all these maps preserve both possible travel directions and registered endpoints. They therefore give a homotopy equivalence on the specified path spaces. Free padding cubes can be contracted independently. The proof iterates over the ordinary clause splits and the two flag splits of Exchange, where the required covers hold on whole cubes.

There is no conflict with the [failure of continuous sections](../departure/face_fibers.md). The new lift changes the visible path by $F$, which can create time for a handoff. It need not reproduce a prescribed instantaneous schedule.

### Translating selectors and fixed endpoints

The [triangular plate proof](../universal/triangle_selector.md#full-space-theorem) maps a physical slider to $\operatorname{clamp}(q_i-11.5,0,1)$ in millimeters and a cubical coordinate back to $24x_i$. The two homotopies interpolate between those coordinatewise nondecreasing maps and the respective identities, then adjust selector positions at fixed sliders as needed. Thus they too preserve monotone visible paths and registered endpoints. Use the [constant sensor substitutions](../puzzles/exchange.md#why-the-physical-machine-has-the-stated-topology) at each fixed handle setting. Composing gives the same path-space homotopy type for the ideal mechanism.

Even **prescribing legal helper positions at both ends** preserves this homotopy type. At a fixed registered visible vertex, all the preceding equivalences and homotopies restrict to the endpoint fibers. The original fiber is a single point, so the final fiber is contractible. To see why this suffices, fix a contraction of each endpoint fiber to one position in it. Prepend a path from the prescribed start to the contraction point and back along the contraction of the current start. Append the corresponding path from the current finish to the prescribed finish. Use fixed time intervals for these motions and rescale the original path into the middle. This construction is continuous and the end motions keep visible bars fixed. With endpoints free one may trim away the added segments continuously. With endpoints already prescribed each added segment is a backtrack along a single contraction path and shrinks relative to its ends. Rescaling time removes the remaining pauses. This gives a homotopy inverse to inclusion of the fixed-endpoint path space.

## Scope and precedents

The proof concerns visible coordinates monotone throughout their real travel. A minimal threshold report count alone permits small reversals and need not describe this path space. There are no restrictions here on simultaneous strokes, helper reversals, duration, speed or hand access. The hardware conclusion assumes the stated ideal guides and plate inequalities. It says nothing about friction, manufacturing errors or a machine with additional freely winding shafts.

General models of directed path spaces via cube chains already exist, including [Ziemiański, *Spaces of directed paths on pre-cubical sets II*](https://doi.org/10.1007/s41468-019-00040-z). There is a direct precedent for a singleton endpoint. Reverse time if necessary to finish at the singleton and reflect decreasing coordinates into increasing ones. The possible nonempty sets of final simultaneous directions form the **past link**. They are exactly the nonempty subsets of the other group allowed together with the singleton. The final singleton itself cannot be a varying direction of an incoming cube, since that cube would include the empty state. Each proper predecessor of such an incoming cube shares a member with the start, so the overlap contraction applies. [Ziemiański, *On execution spaces of PV-programs*, Proposition 5.3](https://arxiv.org/pdf/1502.04498#page=9) therefore gives the singleton homotopy type. Proposition 5.6 there already realizes arbitrary finite simplicial homotopy types by directed paths in a cubical construction.

The arguments here give a direct four-stage retraction for the two-group face model and an explicit transfer through these particular slider and plate mechanisms. For the singleton design consequences see [the gate construction](face_gate.md). Historical priority is open.
