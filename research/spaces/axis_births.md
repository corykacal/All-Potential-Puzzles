# One axis can bring entirely new components into play

A circle of successful plays appears. Later a **second, disconnected circle** appears. These two openings separate two ways of using the same three readings. They are impossible with one fixed and one adjustable additive test on supports. They are possible if both support tests stay fixed and the player adjusts the allowed horizontal travel.

## The graph theorem

Let $G_0\subseteq\cdots\subseteq G_T$ be any finite filtration of multigraphs. Vertices and edges may appear at any level, including together. Loops, repeated edges and empty initial graphs are allowed. Write $n\ge1$ for the final vertex count, $m$ for the final edge count.

**Three ordinary axis travels, only one varying, suffice for the entire diagram.** There is a fixed three-dimensional housing with at most $3n+m$ stages, and only $n+m$ for forests. The named stations have consistent representatives from their birth onward. Every limit allows a strictly positive margin of error. The comparison preserves the full spaces of successful timed plays up to a zigzag of natural maps that are homotopy equivalences at every level.

The player translates a point or the specified positive-volume piece in a fixed orientation between fixed endpoints. The cost in a coordinate is total variation on the entire play. Continuous motions include waiting, wall contact and reversals. Path spaces have the uniform topology. Limits must be nondecreasing for the inclusion maps. Margins refer to readings on fixed geometry. A completely empty sequence can use one dummy stage that always fails a fixed test.

A second result below determines the **exact** number of stages for disjoint bouquets in the model with two additive tests. For example, six separate circles take 23 stages. Their arrival times are arbitrary.

## Why changing the dial matters

In the [previous three-axis program](axis_graph.md), the graph comes from two nonnegative additive rows $y,z$ with caps $D$ and $q$, and the horizontal test stays fixed. Suppose there is any affordable edge at $q_0$. One of its vertices $a$ satisfies $y_a\le D/2$ and $z_a\le q_0$.

At a later setting $q$, consider an edge $bc$ whose vertices were both absent at $q_0$. They passed the fixed test, so $z_b,z_c>q_0$. Name the cheaper endpoint in $y$ as $b$, so $y_b\le D/2$. Then
$$
y_a+y_b\le D,\qquad z_a+z_b<z_c+z_b\le q.
$$
The edge $ab$ therefore exists. Every later component with no predecessor at $q_0$ is an isolated vertex. This also holds for higher-dimensional support complexes because components are detected on edges. A circle at the earlier setting forces an edge, and a new component homotopy equivalent to a circle contradicts the conclusion. This obstruction applies at the level of component maps and homotopy types without requiring a prescribed labeling.

## Making the horizontal test select vertices

Use the [stable housing](stable_diagrams.md#a-weighted-construction) for $N$ stages with at least one projection row. Let $K$ be the fixed support complex cut out by those rows. Assign each vertex $i$ a birth level $b_i$. We want the full subcomplex on vertices with $b_i\le t$. This is the usual [lower star filtration](https://pub.ista.ac.at/~edels/Papers/2016-01-PersDM.pdf#page=7). The issue here is that many partly activated stages could together satisfy the horizontal limit before any of them is supposed to appear.

**Separate sums as well as single values.** Working backwards with $w_{T+1}=0$, set
$$
w_t=1+\max\left\{w_{t+1},\
   \max_{\substack{F\in K\\b_i>t\ \forall i\in F}}
          \sum_{i\in F} w_{b_i}\right\}.
$$
The empty sum is zero. These are the smallest strictly decreasing positive integer levels for this separation rule, by backward induction. For a graph the maximum needs only singletons and edges. An edge whose two vertices are still absent at the next level already contributes less than $w_{t+1}$. Thus check an edge only just before its earlier endpoint appears. Levels with no changes can use the preceding cap.

Put $W=w_0$ and set
$$
\lambda_i=w_{b_i}/W,\qquad \delta=1/(4NW),\qquad
c_t=(w_t-1/2)/W.
$$
Replace the old slot interval $[M-1,M]$ in stage $i$ by $[M-\lambda_i,M]$ and use $\phi(u)=\min(1,u/\delta)$. Vary **only** the horizontal travel cap $2(NM-c_t)$. The desired vertex settings are now $u_i=\lambda_i$.

**Check the change to the solid.** The [path extraction and sliding proof](stable_diagrams.md#extracting-settings-from-every-affordable-play) still identifies the affordable play space with
$$
U_t=\left\{0\le u_i\le\lambda_i:\quad
\sum_i u_i\ge c_t,\quad
\sum_i a_{ji}\phi(u_i)\le d_j\ \text{for each row }j\right\}.
$$
Here are the dependencies on slot width. Each crossing now forces the stage maximum $X_i$ into $[M-\lambda_i,M]$, still above or equal to $M-1$. The same horizontal profiles therefore equal one on all slot visits, and $u_i=M-X_i$ has the new bound. Raising the horizontal coordinate to $X_i$ stays legal there. The total excess used to exclude a return through zero remains at most $2N$. With $X_i$ frozen the slot inequalities still depend on a number in $[0,1]$ and all height slopes have the original bounds. Hence the sliding deformation and canonical witnesses work unchanged. The slot split lies strictly inside since $\delta<\lambda_i$. Adjacent rooms still overlap across positive area. In the [moving-piece argument](stable_diagrams.md#a-moving-solid) use the new horizontal Lipschitz bound $1/\delta$ in place of $4N$, so a tip parameter at least $a/\delta+(S+2)d$ suffices. The narrow horizontal bounds remain constant throughout each slot strip.

**Check the comparison.** A simplex point $v$ on the eligible subcomplex maps to $u_i=\lambda_i v_i$. Its sum is at least $w_t/W$. All row charges fit. This map and the canonical play map commute with inclusions.

Conversely, for $u\in U_t$ the indices with $u_i>\delta$ form a face because each paid its full row charges. If all those indices were ineligible, the sum would be at most
$$
(w_t-1)/W+N\delta=(w_t-3/4)/W.
$$
Even after independent error of strictly less than $1/(2W)$ on the horizontal travel cap, this is too small. At least one eligible index survives.

**One decoder, without reading the dial.** Put $s=\sum_i u_i$, set $A_0(s)=1$ and let
$$
A_b(s)=\max\left(0,(w_{b-1}-3/4)/W-s\right)\quad (b>0).
$$
Normalize the vector with coordinates $(u_i-\delta)_+ A_{b_i}(s)$ to sum one. Ineligible indices vanish since $s>(w_t-3/4)/W$. To see that the denominator is positive, take the earliest birth $b$ among the surviving indices $u_i>\delta$. If $b>0$, their whole face was dormant at $b-1$. At most $N-1$ additional coordinates contribute up to $\delta$ each, so
$$
s\le (w_{b-1}-1)/W+(N-1)\delta < (w_{b-1}-3/4)/W.
$$
Thus at least one surviving factor is positive. This formula is continuous and independent of the query. Composing with the scaled simplex map and interpolating back to $u$ stays in the box and above the required sum. Only coordinates already charged in full can increase. In the other direction interpolate inside the original face. Both homotopies commute with the inclusions.

**General consequence.** The same argument works if some rows vary monotonically with other grade coordinates. Use the complex at the coordinatewise maximum to bound all dormant sums. In the [grade and face construction](stable_diagrams.md#why-the-comparison-persists-on-open-intervals), give each stage its first grade coordinate as birth time. Drop that grade row. For $N>0$ grade-face pairs of maximum chain size $h$ and $r$ grade coordinates, this uses $r$ adjustable readings and $N-h$ permanent readings if $N-h+r-1\ge1$. In the zero-row exception retain one harmless zero row. This removes one reading without changing the diagram comparison, even for noninjective input maps. The three ordinary axes claim here is for graph inclusions.

## Building the fixed graph

Use the [ordered forest](axis_graph.md#a-forest-and-its-cycle-generators). A future station is an isolated placeholder in the ordering algorithm. No edge reaches it before birth, so every forest path used at a join already has all its stations. Keep the birth time on each station. Each forest join gives one bridge stage between adjacent stations, born at the join. Each surplus edge gives a loop at one endpoint $i$ from its opening time onward.

The following two representations of those loops are useful. Count the loops at $i$ born at time $t$ by $s_{it}$.

* **Reuse a bridge.** If every loop has an already open adjacent bridge, including a simultaneous join, duplicate that bridge once per loop with the appropriate birth. Each duplicate and the old path back give a new cycle. The cost is $\sum_t s_{it}$ stages.
* **Use a fan.** Choose $p\ge1$ auxiliary vertices and a connector adjacent to the station and all $p$ auxiliaries. This tree appears at the first loop. To add $r$ loops at once, $1\le r\le p$, add a connector adjacent to the station and the first $r$ auxiliaries. At time $t$ distribute $s_{it}$ loops into batches of size at most $p$. The total additional cost is
$$
1+p+\sum_t\lceil s_{it}/p\rceil.
$$

Choose the cheaper applicable option at each station with loops. Write $p_i=0$ for a station without a fan. Taking $p=1$ always works and costs two stages beyond the number of loops, proving the $3n+m$ bound.

To verify the natural maps, send a forest adjacency to its subdivided bridge, and send each loop to its indicated cycle. For a batch use the path from the station through the extra connector and a distinct auxiliary, returning by the tree connector. These maps stay fixed from birth. At each level take a spanning forest consisting of the original subdivided joins, the fan trees and the station incidence of each extra connector or duplicate. The remaining edges correspond one-to-one to the prescribed loop generators. Collapsing trees verifies that the maps are homotopy equivalences. Compose by zigzag with the original ordered-forest comparison.

**Two permanent integer tests.** For stations $0\le i<n$ in forest order use
$$
g=\max(2,1+\max_i p_i),\quad D=4(n+2)g,\quad
f_i=\lfloor 5D/8\rfloor+(i+1)g,\quad h_i=(n-i+1)g.
$$
Charge each station $(f_i,h_i)$ and its $j$th auxiliary $(f_i+j,h_i+1)$ for $1\le j\le p_i$. The caps are $(D,D)$. A connector with target pair $(u,v)$ pays $(D-u,D-v)$, so its neighbors are exactly the stations and auxiliaries below that pair in both coordinates.

* For a fan connector set $(u,v)=(f_i+r,h_i+1)$, including $r=p_i$ for the tree connector. Earlier stations cost too much in the second coordinate and later stations too much in the first.
* For a bridge or its duplicate set $(u,v)=(f_{i+1},h_i)$. Only the two neighboring stations pass. Left auxiliaries fail the second test and right auxiliaries the first.

Station and auxiliary charges exceed $5D/8$ on the first test. Connector charges exceed $3D/4$ on the second. Thus every singleton fits, no within-class pair fits and no triple fits. Across the two classes the separate tests have nested neighborhoods, as in [intersections of Ferrers relations](https://www.dwest.web.illinois.edu/pubs/intdig.pdf). The choice of graph and its activation times is essential.

Divide charges by $D$ and set both normalized allowances to $1+1/(2D)$. Use the linear coordinates $(X,Y,Z)=(x,y-3z,y-6z)$ on the housing, endpoints and piece. These are independent, so all comparisons become ordinary axis travels. Only the $X$ limit varies. Actual travel errors strictly below
$$
\min\{1/D,1/(2W)\}
$$
preserve the construction. The housing needs at most $12N$ rational convex cells.

## How many stages are necessary?

These lower bounds apply to the representation by **induced subcomplexes of a fixed two-row support complex**. A stage is a vertex of this complex. They are not lower bounds on arbitrary solids.

**Forests and finite sets.** With $n$ initially separate stations and $n-1$ mergers at different later levels, at least $2n-1$ stages are necessary. The initial components need $n$ vertices. Each changed inclusion requires another vertex, since the subcomplex is induced. The forest construction attains this. More generally any ordered sequence of maps of finite sets is realizable up to homotopy by a forest. Create a station for each element without a predecessor, counting all initial elements. For a target with several predecessor components, join their chosen representatives by a tree at that time. Keep one representative per target. The maps collapsing each current component to its target commute and are equivalences since the components are trees. For $B$ such births and $c$ final elements, this uses $2B-c$ stages when $B>0$.

**Disjoint bouquets.** Suppose each component arrives at an arbitrary time as a bouquet of $b_i\ge1$ circles, with no subsequent changes. Two support rows are necessary for two or more such components, since with one row each edge connects to a cheapest available vertex through at least one endpoint. Put
$$
v(b)=\min\{q:\ q\ge3,\ \tbinom{q-1}{2}\ge b\},\qquad
u(b)=2+\lceil 2\sqrt b\rceil.
$$
Then the exact minimum stage count is
$$
\boxed{\sum_i u(b_i)-\max_i\left(u(b_i)-v(b_i)\right).}
$$

For a connected component on $q$ vertices with $e$ edges, its first Betti number is at most $e-q+1$. Higher faces can only lower that number. Thus it needs at least $v(b)$ vertices even with no restrictions on rows. If bipartite, $e\le\lfloor q^2/4\rfloor$, giving the stronger $u(b)$.

Call a vertex cheap if both charges are at most half their respective caps. All cheap vertices pair with one another, so at most one component contains any. In every other component partition the vertices by whether the first charge exceeds half. Within the first class no pair fits. In the other class every vertex exceeds half in the second charge. Hence **all but at most one component are bipartite**. This proves the bound. It also gives a topological obstruction beyond graphs. Every simplex of dimension at least two contains a triangle, so two disjoint 2-spheres are impossible even up to homotopy. Only the exceptional component can support higher-dimensional homology.

Choose the exceptional component to maximize the saving. For each other component one fan at its birth costs $2+\min_{p\ge1}(p+\lceil b/p\rceil)=u(b)$ stages including its station. The minimum follows by taking the two integers as balanced as possible for a fixed sum. For the exceptional component let $q=v(b)$, and $d=1+b-\binom{q-2}{2}$. Make a complete graph on $q-1$ vertices and join the last vertex to precisely $d$ of them. Use first charges $16/40$ on its intended neighbors, $18/40$ on the remaining old vertices and $23/40$ on the last vertex. Use $16/40$ in the second row throughout. Before the tolerance shift both caps are one. All triples fail. The connected graph has rank $b$. There are no pairs between this component and any fan because its two charges are at least $2/5$ and the fans exceed $5/8$ or $3/4$ in one coordinate. Use a common denominator before the half-tick allowance shift. Assign birth levels to all these vertices and apply the horizontal construction. This proves attainability even at different arrival times.

## The price of the horizontal dial

For a graph, $w_t\le 2w_{t+1}+1$ and $W\le 2^{T+1}-1$. If every future edge has a persistent endpoint, no pair is dormant together and $W=T+1$. At the opposite extreme, a fresh disjoint circle at every positive level forces the upper value in this separation rule. The new circle has an edge whose endpoints are both new. If both vertices have full savings at least $c_t$, then their fully activated pair saves at least $2c_t$. It cannot meet the preceding horizontal requirement, since its path would give a predecessor in the new component. Thus even with real capacities the separated construction needs $c_{t-1}>2c_t$. This is a precision cost of that representation. It leaves other physical encodings open.

## Replay and limits

~~~text
python -B lab/axis_births.py
python -B lab/test_axis_births.py
~~~

The [constructor](../../lab/axis_births.py) example starts empty. A circle appears at level one, a point at two and a separate circle at three. Two later mergers leave one component with two independent cycles. It uses 11 stages and 132 convex cells, with travel error strictly below $1/42$.

For the sharp example, call `disjoint([1]*6, range(1, 7))` in the same module. Six separate circles arriving one per step use 23 stages, 276 convex cells and $W=127$, with travel error strictly below $1/280$.

The [tests](../../lab/test_axis_births.py) check all 17,573 filtrations of three labeled stations born at levels 0 through 2 with each possible edge, including each self-loop, absent or born once at an eligible level. They compare components and cycle counts, exercise the shared decoder, test repeated edges and both stage bounds, and clip canonical paths through the actual narrower cells. The proofs of the natural maps and moving-piece comparison are mathematical. No Lean verification, wall-tolerance result, hardware trial or claim of historical priority is made.
