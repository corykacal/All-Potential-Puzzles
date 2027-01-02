# Every finite solution space with one point in three dimensions

One point moves on a fixed union of rational flat panels and connecting segments in ordinary three-space. All continuous motions are legal, including pauses and reversals. A meter counts total travel of the point's projection onto a **fixed direction**, in specified units. The only tests are upper limits on these readings and fixed start and finish.

**Theorem.** Every finite simplicial complex occurs up to homotopy as the entire space of affordable timed solutions. A single surface can exhibit **every complex on a given vertex set** by changing limits alone. More generally, every finite diagram of simplicial maps over a finite set of coordinatewise grades has such a realization, preserving the maps up to natural equivalence as in the [diagram theorem](../spaces/filtration.md#the-finite-diagram-theorem). Only three position coordinates are used. The number of meters and panels can grow.

Even **four** fixed readings suffice for spheres of arbitrarily high dimension. The five-stage example has the homotopy type of $S^3$ at limits $(46,2,25,69)$ and becomes contractible when the last limit reaches 71. The panels themselves form a contractible set. The hole belongs to the space of legal ways of moving.

## The experiment

Give the stages numbers $1,\ldots,n$ and choose $p\ge1$ groups $A_j$ of stages. Fix
$$
\delta=1/(n+1),\quad s_j=3j,\quad D=2\sum_j s_j,\quad H=3+2p.
$$
The meters read total variation of $x,y,z$ and of each $x-s_jz$ along a path on $[0,1]$. Use uniform distance on paths. Total variation includes all reversals. Nothing is reset between stages. No reading depends on location, time or another reading. Each extra linear functional is an ordinary orthogonal projection in scaled units.

A stage starts at $(0,0,0)$ in local coordinates and ends at $(D,0,H)$. Translate it by the preceding endpoint. Use the following **closed** sets, defined for $0\le y\le1$.

1. An entrance triangle at $z=0$ has $0\le x\le1-y$. Join its diagonal $x=1-y$ to the same diagonal at $z=1$ by the full vertical rectangle. At $z=1$ include a copy of the entrance triangle.
2. A strip starts on the side $x=0,z=1$. Its successive slots have height two. In slot $j$ let $0\le t\le2$, $z=1+2(j-1)+t$ and put
   $$
   x=2\sum_{l<j}s_l+s_jt+
   \begin{cases}
   \min(t,2-t,y/\delta)&\text{if this stage belongs to }A_j,\\
   0&\text{otherwise}.
   \end{cases}
   $$
   Each active slot is just three flat panels. The final side is at $x=D,z=H-2$.
3. Translate the entrance triangles and their joining rectangle to start at $(D,0,H-2)$. Their far triangle lies at $z=H-1$. Add the vertical segment at $(D,0)$ to $z=H$.

The strip is a graph over $(y,z)$. Only the designated end segments meet the triangles. All stages meet consecutively at a single point. Each piece is contractible and attached along a contractible subpolyhedron, giving the claim about the whole surface.

## How the meters store a choice

Give the first three meters caps
$$
V_x\le n(D+4)-4,\quad V_y\le2,\quad V_z\le nH.
$$
The $z$ bound forces monotonicity. Consider one stage and read any two $y$ values $a,b$ in the interiors in height of the first and second vertical rectangles, respectively. Its path must go from $x=0$ to $1-a$, back to zero to enter the strip, through to $D$, up to $D+1-b$ and back to $D$. Thus
$$
V_x^{(i)}\ge D+4-2(a+b),\qquad V_y^{(i)}\ge a+|a-b|+b.
$$
The sum of the first and twice the second is at least $D+4+2|a-b|$. Summing over stages exhausts the available $V_x+2V_y$. Every inequality is tight. In each stage both readings agree for **every** choice of the sampling times. Call the common value $u_i$. There is no spare $y$ travel to vary it anywhere between those readings. The two ends of the strip are included by continuity. Thus $y$ stays fixed while the point traverses the strip. Each entrance increases $y$ monotonically to its value and each exit decreases it to zero. The corresponding $x$ motions also have the forced monotonicities.

Both caps are attained, so $\sum_i u_i=1$. Conversely every such vector of nonnegative weights works at the first three caps. Follow straight entrance and exit chords, the two vertical rectangles at that setting, the two horizontal joins and the prescribed strip. Its $x$ coordinate increases strictly throughout each slot since $s_j>1$.

At the extra meter of slope $s_j$, every slot $l\ne j$ is monotone in projection, since the bump slopes are at most one in absolute value. It contributes $2|s_l-s_j|$. The chosen slot contributes twice the peak height when active. Vertical rectangles and the connector contribute $3s_j$ per stage. All four horizontal contributions sum to $4(1-u_i)$, including any monotone entrance and exit motions inside their triangles. Consequently
$$
V_{x-s_jz}=C_j+2\sum_{i\in A_j}\phi(u_i),\qquad
\phi(v)=\min(1,v/\delta),\qquad
C_j=4(n-1)+n\left(3s_j+2\sum_l|s_l-s_j|\right).
$$
A cap $C_j+2b_j$ tests exactly the indicated sum against $b_j$. The point carries only the current setting. All previous choices contribute through ordinary accumulated travel.

## Continuous paths and the weight simplex

Let $U_b$ denote the subset of the weight simplex satisfying these sums. Extraction of the weight vector is continuous. For each stage choose a time strictly inside its first rectangle in height. All sufficiently close legal paths at that same time still have the corresponding constant $y$ reading. There is no need for a continuous first-contact time.

Here are details for the converse at the level of **spaces**. Every play has exactly the same finite Manhattan length $L=n(D+4)-2+nH$. Parameterize by cumulative Manhattan length divided by $L$. This change is continuous on the admitted paths. Indeed variation on each prefix is lower semicontinuous under uniform convergence, and so is variation on its complementary suffix. Their sum is fixed. Thus cumulative lengths converge pointwise and hence uniformly by monotonicity and continuity of the limiting cumulative length. This last continuity follows from continuity and finite variation of the path.

Each path factors uniquely as a constant-speed path evaluated at that cumulative clock. A plateau of the clock has constant position. The normalized path is $L$-Lipschitz in Manhattan distance. To compare two normalized paths at a given length parameter, take a time when the first clock takes that value. The discrepancy is at most the original uniform distance plus $L$ times the clock discrepancy. Interpolating the clock to the identity therefore gives a continuous homotopy, preserving all meter readings.

At normalized speed each entrance and exit chord interval has length one. Every stage's other intervals are determined by $u_i$ and the panel endpoints. In particular each triangle interval at the strip has length $1-u_i$ and can collapse to a point. At a fixed setting every portion except the entrance and exit is already forced by monotonicity and speed. Interpolate the entrance and exit inside their convex triangles to straight chords on the same intervals. Both coordinates remain monotone and all charges are unchanged. This operation is continuous since the interval endpoints depend continuously on the settings and the paths agree at the joins. The resulting canonical path depends continuously on the weights, including at zero-length segments. It is made of a fixed number of linear segments with continuous vertices and durations, allowing repetitions. Thus extraction and canonical realization are inverse up to homotopy and commute with all increases of the extra limits.

## One surface for many complexes

For arbitrary real caps $b_j\ge0$ the following finite complex describes the entire solution space up to homotopy:
$$
K_b=\{F\subseteq [n]: |F\cap A_j|\le b_j\ \text{for every }j\}.
$$
Indeed its geometric realization inside the simplex lies in $U_b$. For a weight vector in $U_b$ subtract $\delta$ from each coordinate, replace negative entries by zero and renormalize to obtain $R(u)$. Some coordinate is at least $1/n>\delta$. Each surviving coordinate already contributed one to every group containing it. Thus $R(u)$ lies in $|K_b|$.

The straight homotopy from $u$ to $R(u)$ stays affordable. A coordinate initially at most $\delta$ can only decrease. Every other coordinate already paid its maximum. On $|K_b|$ the homotopy stays inside the original supporting face. This gives mutually inverse equivalences up to homotopy, all using the very same formulas independent of $b$.

* For one complex take one group for each minimal nonface $A$ with cap $|A|-1$. A dummy empty group covers the full simplex. To enable every complex without changing a single panel, give every nonempty subset a slot. Deactivate a test by raising its cap to the size of its group.
* For a sphere use just **one** group containing all stages. At $b=n-1$ the complex is the boundary of the $(n-1)$-simplex. For any $0\le b<n$ it consists of the faces of size at most $\lfloor b\rfloor$. At $b=n$ the simplex fills. Thus the complete succession of skeletons uses the same four meter directions for every $n$.
* For a diagram use the [poset of grade and face pairs](../spaces/filtration.md#the-finite-diagram-theorem) as the stages. Incomparable pairs have permanent cap one. For each grade coordinate and each distinct input vertex value $v$, group together stages having value at least $v$ in that coordinate. Below $v$ give this group cap zero, and at and above $v$ remove the restriction. At any listed grade the surviving complex is exactly the order complex on stages at or below it. The commuting projections to the input subdivisions and the levelwise order homotopies of the diagram theorem apply without change. If every input is empty, use one stage with its singleton group capped at zero.

The last construction uses at most quadratically many pair tests, plus at most $n$ threshold tests per grade coordinate. Its number of panels and segments is at most $n(7+3p)$. Further simplifications are possible. For example, a clique of incompatible vertices needs only one group of cap one.

## Relation to prior work

[Ziemiański, Sections 5–6](https://arxiv.org/pdf/1502.04498#page=8) realizes finite homotopy types by directed paths in Euclidean complexes and as components of execution spaces for programs with resource locks. His [cube-chain theorem](https://arxiv.org/abs/1901.05206) provides a combinatorial description for directed path spaces on precubical sets. The [weighted gate construction](../spaces/filtration.md) in this project realizes diagrams with a growing collection of moving handles.

The distinction here is between position and accumulated travel. The configuration lives on a polyhedron of dimension at most two in three-space. All directions of motion are allowed. The chosen global travel tests force one-way progress on the admitted paths and implement a large set of conditions by reading a single point's successive positions. The meters carry memory. Counting their registers as physical degrees of freedom would change the dimension claim. We make no priority claim.

## The arithmetic in Lean

[ProjectionTrim](../../proofs/ProjectionTrim.lean) verifies the saturation argument from the two sampled travel bounds, the slot accounting and the correspondence between feasible rational settings and nonempty faces. Scaled integer statements cover rational points throughout the trimming segment and uniform weights for an arbitrary allowed face. The sampling inequalities from the geometry, continuity on real paths, constant-speed normalization and the resulting equivalences of diagrams remain mathematical proofs.

## Reproduce and challenge

~~~console
python -B lab/projection_surface.py --stages 5
python -B lab/projection_surface.py --example degree
python -B lab/projection_surface.py --example square
python -B lab/test_projection_surface.py
~~~

The [constructor](../../lab/projection_surface.py) yields panels by their convex hull vertices, paths by breakpoints, global linear functionals and exact budgets. The [tests](../../lab/test_projection_surface.py) clip complete sample segments against those hulls, reject a straight shortcut, test the projection formulas and trimming on 286 rational settings, check all 31 nonempty supports of the five-stage case and compare the stage and pair structure with the order complexes for three diagrams.

This is an ideal constrained point with exact caps, including equality. The argument is mathematical. The checks have finite scope and the full theorem has no Lean verification. It does not establish stability to slack in the first three meters or to a positive shell thickness. The [solid construction](solid_surface.md) answers the channel question with a new housing. [Two fixed meter directions](../spaces/two_meter_sphere.md) also suffice for spheres with slack in both limits.
