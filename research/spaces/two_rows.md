# What two additive rows can and cannot realize

**The possible nonempty homotopy types are exactly one finite wedge of spheres together with any finite number of separate connected graphs.** Spheres may have different positive dimensions. An empty wedge represents a point. The same classification holds for intersections of two finite shifted simplicial complexes, even with different vertex orders. It rules out integral torsion, a torus, every nonfree fundamental group and even two separate 2-spheres. There is also a way to compute Betti numbers by counting subsets twice.

## The physical scope

Use the [weighted construction](stable_diagrams.md#a-weighted-construction) with two rows. A point or the prescribed translating solid must reach the fixed exit from the fixed start, allowing pauses, backtracking and contact. We compare whole successful timed motions in the uniform metric. The common horizontal travel limit and two projected travel limits give the space the homotopy type of

$$
K=\{S\subseteq [n] : x(S)\le a,\quad y(S)\le b\},
\qquad x(S)=\sum_{i\in S}x_i,\quad y(S)=\sum_{i\in S}y_i .
$$

Here weights and caps are nonnegative. Rational weights can be scaled row by row into the required unit range. Each row is **shifted** in its own increasing weight order. This means replacing a vertex of a face by an earlier absent vertex preserves membership. Break ties by any consistent total order. Equivalently, for equal-size sets written as increasing lists, membership is preserved by decreasing coordinates. This follows by making replacements from left to right.

The theorem concerns this support test at one setting, with any number of stages. The count is two additive rows and **three travel readings** including the horizontal one. It is compatible with the [three-reading graph construction](axis_graph.md) because graphs have exactly this kind of homotopy type. A [space with order-two homology](atlas_cover.md#from-a-winding-to-integral-torsion) or a [presentation with nonfree group](../universal/loop_space.md) needs at least three additive rows in this scheme, even after arbitrary subdivisions. We make no lower-bound claim for unrelated geometries or for travel readings in general.

## Intersection theorem

Let $K=A\cap B$ for two simplicial complexes shifted in separately specified orders. Then each component of $|K|$ has the homotopy type of a finite wedge of positive-dimensional spheres. The wedge can be a point and the entire space can be empty.

### Separating a pair ordered the same way

Remove vertices whose singletons are absent. If $i$ precedes $j$ in both orders, delete $j$ to obtain $D$ and set $L=\operatorname{link}_K(j)$. For every $S\in L$ the set $S\cup\{i\}$ lies in $D$, by replacing $j$ when necessary. Thus $|L|\to |D|$ lands in the cone given by the closed star of $i$ and is nullhomotopic.

Recover $K$ by coning off $L$ in $D$. For nonempty $|L|$ this wedges its unreduced suspension onto the component containing $i$, by homotopy invariance of cone attachment. For empty $|L|$ it adds an isolated point. Deletions and links distribute over intersections and preserve shiftedness in the restricted orders. Induction applies since suspension of a disjoint union of wedges of spheres is a wedge of spheres. To see the last statement, take a basepoint in each component and collapse one suspension arc joining the two poles. Each additional component contributes one circle as well as its suspended spheres.

If no such pair exists, the two orders are opposite. Relabel the visible vertices $1,\ldots,m$ so $A$ allows moves left and $B$ allows moves right.

### Pairing faces in opposite orders

Call a nonempty face $S$ **shiftable** if $S+1=\{s+1:s\in S\}$ is a face. Going beyond $m$ fails. For an unshiftable face $N$, try the individual one-step shifts from right to left, stopping at the first failure $j$. This failure can only be in $A$ or beyond the vertex set, since $B$ accepts moves right. Pair $N$ with $I=N\setminus\{j\}$. Omit the pair for $N=\{m\}$, leaving that vertex single. We may assume $m>0$.

Here are three facts needed to assemble these pairs.

1. **The lower face $I$ is shiftable.** Just before the failure we have the entries of $I$ below $j$, then $j$, then all entries of $I$ above $j$ incremented by one. Drop the smallest entry. The resulting list dominates $I+1$ coordinatewise, so $A$ accepts $I+1$. The second complex accepts it by shifting right from $I$.
2. **The lower face determines its partner uniquely if one exists.** For each gap $t\in [m]\setminus I$, let
   $$
   L_t=I_{<t}\cup\{t\}\cup(I_{>t}+1),
   \qquad R_t=I_{<t}\cup\{t+1\}\cup(I_{>t}+1).
   $$
   As $t$ ranges over gaps from left to right, $R_t$ equals $L_u$ at the next gap $u$. Between consecutive gaps every index belongs to $I$. These lists therefore form one increasing sequence, ending outside $[m]$. There is at most one transition from acceptance to rejection by $A$. Any partner uses precisely this transition. Conversely, at such a transition $t$, if $I\cup\{t\}\in B$ then it is the partner. Indeed it lies below $L_t$ in $A$ and every partial shift through $L_t$ succeeds.
3. **A larger alternative deletion forces a still larger next insertion.** Suppose $N$ is paired by dropping $j$, and instead we delete $k>j$, giving $T=N\setminus\{k\}$. In the gap sequence for $T$, $R_k$ already passed the test in $A$ because the original procedure succeeded at $k$. In particular $m\notin T$. A transition must occur at some gap $\ell>k$. Replacing $k$ by $\ell$ in $N$ is allowed by $B$, so $T$ is the lower face of a pair inserting $\ell$.

### Ordering the attachments

Each pair $(I,N)$ forms one block. Each remaining face forms a single block. All single faces with at least two vertices are shiftable. We prescribe which faces must be present before a block enters.

* For a pair, require all other facets of $N$ and all proper faces of $I$. Adding the pair is then an elementary expansion, undone by collapsing $N$ across $I$.
* A single vertex starts a component. For any other single $S$, split it into maximal consecutive runs $[p,q]$. Extend each run to $[p,q+1]$ and take the join of the boundaries of the simplices on these extended runs. The runs stay disjoint. This is a sphere of dimension $|S|-1$ with facet $S$. Its facets are formed by omitting one entry in each extended run. Every such facet $T$ satisfies $S\le T\le S+1$ coordinatewise and hence belongs to $K$. Require all its facets other than $S$, and the proper faces of $S$, before adding $S$.

To prove an order exists, assign each block the cardinality of its smallest face. Point from a block to each block it requires. These arrows never increase cardinality. A cycle would lie at a single cardinality, so record each block by its smallest face. A step from a single face replaces it by a different, coordinatewise larger facet. A step from a pair inserts its pivot $j$ and deletes some $k\ne j$.

Take the largest vertex whose membership changes around a purported cycle. It must leave at some step. It cannot leave in a coordinatewise increase, which would introduce a larger vertex. Thus it leaves as $k$ in a pair step with $j<k$. Fact 3 forces the next block to insert $\ell>k$, a contradiction. This proves acyclicity.

In the resulting assembly, each single positive-dimensional simplex attaches by a nullhomotopic boundary map. The rest of its sphere is already present and is contractible, as seen by puncturing the sphere inside that simplex and retracting radially off its interior. Thus the attachment contributes one sphere to a single component. This includes a single edge, whose endpoints are already connected. Pairs preserve homotopy type. This completes the intersection theorem.

## Which homotopy types occur

**All triangles are in the same component.** For additive rows, each feasible triple has a vertex costing at most half of each cap. In each row at most one vertex of the triple exceeds half of the cap. All such cheap vertices form a clique.

For arbitrary shifted orders choose, in each triangle, a vertex among the first two of that triangle in both orders. Take two different chosen vertices. In each order separately, the later chosen vertex belongs to an edge of its triangle with a still later vertex. Replace that last vertex by the earlier chosen one. Thus the edge between the chosen vertices belongs to both complexes. Every other component is a connected graph.

**A converse construction.** Prescribe sphere dimensions $d_1,\ldots,d_h\ge1$ in a single component, and cycle ranks $r_1,\ldots,r_t\ge0$ for the other components. A connected graph with rank $r$ has the homotopy type of a wedge of $r$ circles, by contracting a spanning tree. We may choose any component as the first if all are graphs.

Let $D=\max_j d_j$, or zero if the list is empty. Use identical costs in both rows for the first component. Define
$$
L=1+D(D+1)/2,\qquad u_i=L+i\quad(1\le i\le D),
\qquad p_d=\sum_{i=1}^d u_i,\qquad B=2p_D+2 .
$$
Use common cap $B$. Start with an apex of cost one and $D$ vertices of costs $u_i$. For each requested sphere of dimension $d_j$ append one vertex of cost $B-p_{d_j}$, using distinct vertices for repeated requests.

The faces excluding the apex that cannot afford to add it have total cost exactly $B$. They must contain precisely one appended vertex since the $u_i$ together cost less than $B/2$, and each appended vertex costs more than $B/2$. The remaining sum must equal $p_{d_j}$. Dividing a subset sum of the $u_i$ by $L$ and rounding down gives its cardinality because the sum of all indices is less than $L$. Among subsets of size $d_j$, the first $d_j$ vertices uniquely minimize the sum. They are therefore the only completion. All other faces lie in the contractible closed star of the apex. Each exact group attaches one simplex of dimension $d_j$ along its entire boundary in that star. Contracting the star yields the prescribed wedge.

### Optimal sizes for the other components

In any component outside the clique of cheap vertices, each vertex exceeds half of at least one cap. Vertices exceeding half of both are isolated. Edges must join a vertex high in the first row to one high in the second. A connected component of positive rank $r$ is therefore bipartite. With part sizes $u,v$ its rank is at most $uv-u-v+1=(u-1)(v-1)$. So it needs at least $2+\lceil 2\sqrt r\rceil$ vertices. A contractible component needs at least one.

To attain these bounds, multiply both costs and the cap of the first component by $2t+2$, writing $C=(2t+2)B$. For component $i$ set $z=2i$. If $r_i=0$ add one vertex $(z,C-z)$. Otherwise write
$$
p=\lfloor\sqrt{r_i}\rfloor,\qquad r_i=pq+s,\qquad 0\le s<p.
$$
Start with $p+1$ copies of $(z,C-z)$ and $q+1$ copies of $(C-z,z)$. If $s>0$, reduce the second charge by one on $s+1$ of the first copies, and append one vertex $(C-z,z+1)$.

There are no edges to the first component since every old charge is at least $2t+2$ and each new vertex has a charge at least $C-2t-1$. Two vertices high in the same row cannot be adjacent. Between different indices even the one-unit reduction cannot bridge a gap of two. Within an index the original complete bipartite graph has rank $pq$, and the optional vertex has degree $s+1$, adding $s$ cycles. Its component uses $2+p+\lceil r_i/p\rceil=2+\lceil 2\sqrt{r_i}\rceil$ stages. The equality follows by splitting $p^2\le r_i<(p+1)^2$ at $p^2$ and $p(p+1)$.

Thus we use $1+D+h$ stages for the first component and the sharp counts above for each additional component. The optimality claim concerns components outside the cheap clique. Scale all weights by $1/C$ and give both rows allowance $(C+1/2)/C$ to get an open interval of settings in the physical comparison. The empty space separately uses one unaffordable stage. The [constructor](../../lab/two_rows.py) returns integer costs and caps before scaling. Since $C=O((t+1)(D+1)^3)$, the row allowances have an inverse-polynomial margin $1/(2C)$ independent of the graph ranks and how many spheres share the same dimension.

## Betti numbers by two subset counts

In the two orders, retain the vertices with no common predecessor, calling them $M$. They appear in opposite orders. Use the original ground set here, including any unaffordable singleton. For each subset, advance its members in $M$ one place within $M$ in the first order, leaving all other vertices fixed. Advancing the last member of $M$ fails. Let $F_s$ count all size-$s$ faces and $P_s$ those faces whose advance succeeds and stays in $K$. Put $F_0=P_0=1$, with counts beyond the ground set zero. Then

$$
\boxed{\displaystyle\widetilde\beta_{s-1}(K)=P_s+P_{s+1}-F_{s+1}\quad(s\ge 0).}
$$

We use augmented homology so a complex with only the empty face has $\widetilde\beta_{-1}=1$. For ordinary $\beta_0$ one can use $F_1+P_2-F_2$, including when no vertex is present.

### One integral cycle basis across all settings

Here is an independent chain proof. Give the vertices a third order, listing those outside $M$ first in any order, then $M$ in the first order. For $v\notin M$ pick $p(v)\in M$ preceding it in both original orders. Such a vertex exists by following common predecessors to a minimal one. For $v\in M$ use its successor in $M$, undefined at the end. Every defined $p(v)$ lies later in the third order.

Identify an oriented simplex with the exterior product of its vertices in this third order. For each $S$ counted by $P_s$ take
$$
z_S=\bigwedge_{v\in S}(e_v-e_{p(v)}).
$$
These are cycles since the augmented simplicial boundary is a graded derivation taking every $e_v$ to one. Each nonzero term is supported in $K$. First make the chosen advances within $M$. In the first order the resulting set lies below the full advance, and the second order accepts it by moving earlier from $S$. Then replace any selected vertices outside $M$ by their common predecessors. Repetitions vanish. The lexicographically first term in the third order is $S$ with coefficient one.

Conversely, let $S$ be the lexicographically first face of a nonzero cycle. Starting with $S$, process its members of $M$ from last to first. To process $v$, remove it from the current supported face. Since the boundary is zero, some other supported face contains that deletion. Move to it. Its replacement vertex must lie later than $v$ in the third order. Otherwise the new face would precede the original $S$, because all its entries before $v$ have stayed fixed. Thus every replacement is in $M$ and is at least the successor there.

After these steps the supported face dominates the full advance of $S$ in the first order, as each replacement was at least that far right. Hence $A$ accepts the advance. So does $B$ by shifting from $S$. We can subtract a multiple of $z_S$ to eliminate the first term. Finite triangular elimination proves these cycles form an integral basis and the same proof works over any field. For $s=0$ use the empty product.

Consequently the augmented cycle rank in degree $s-1$ is $P_s$ and the boundary rank there is $F_{s+1}-P_{s+1}$, proving the formula. Holding the orders and choices fixed makes the cycle bases nested under inclusion of complexes. Boundaries can also grow, so this alone does not compute homology persistence.

Each nonempty $S$ in this basis even gives an **embedded sphere**. Draw the edges $v\to p(v)$ for $v\in S$. They point strictly forward, with at most one outgoing edge per vertex. Any undirected cycle would need two outgoing edges at its earliest vertex. Thus the edges form a forest. On each nontrivial tree the product of its edge differences is, up to sign, the boundary of the simplex on its vertices. To see this, remove a leaf and expand the determinant of the incidence matrix with one column omitted. Rooting at the omitted vertex and repeatedly stripping a different leaf gives determinant of magnitude one. The coefficients alternate since the product is a cycle. The product over the trees is the fundamental chain of the join of those simplex boundaries. Its facets all occur without cancellation, so that sphere is a subcomplex. An embedded sphere can still bound in the larger complex.

### Counting algorithm

Sort the cost pairs by increasing $x$, breaking ties by increasing $y$. Use the reverse priority of the coordinates for the second order, giving identical pairs a common tie order in both lists. The strict record lows of $y$ in the first list form $M$. Compute $F$ by an ordinary two-resource subset count retaining cardinality. To compute $P$, charge each record the $x$-cost of the next record, disable the last record and keep all other charges unchanged. Advancing can only increase the first total and decrease the second. Thus testing the advanced first total and the original second total enforces both faces at once.

For integer caps $a,b$ and integer weights, the [counter](../../lab/two_rows.py) uses at most $O(n^2(a+1)(b+1))$ additions and $O(n(a+1)(b+1))$ counts. This is pseudopolynomial. Rational inputs may need large common denominators. To assign the spheres to components, find components of the affordable edge graph on visible vertices and run the same counter on each induced subcomplex.

## An eight-stage change of topology

Take $(x_i,y_i)=(i,9-i)$ for $1\le i\le8$ and use the same integer cap $a$ on both rows. For the physical construction divide weights by eight and set both slot allowances to $(a+1/2)/8$, leaving slack on both sides of each integer decision.

| $a$ | Homotopy type |
|---:|---|
| 9 | Four contractible components |
| 14 | Wedge of seven circles |
| 15 | Wedge of two circles and five 2-spheres |
| 20 | Wedge of two 2-spheres and five 3-spheres |
| 36 | A point |

At 15 the cardinality counts through triples are $(1,8,28,24)$ and the shiftable counts are $(1,7,21,5)$. At this setting the graph is complete, and the formula gives $21+5-24=2$ remaining independent loops. These are levelwise types. The table does not specify the induced maps.

## Prior work and checks

[Kalai, §3.2](https://math.huji.ac.il/~kalai/japan.pdf#page=18) gives the sphere description for a shifted complex and more generally a near cone. [Pakianathan and Winfree, Definition 1.2 and Theorem 1.3](https://arxiv.org/pdf/1104.4324#page=2) give the one-row result and define their vector quota condition by accepting **some** row. Here each row must pass. The two-row result also implies torsion-free integral homology for their two-row union. Indeed the Alexander dual of a union is the intersection of the duals. A strict weight test $w(S)<q$ dualizes to $w(S)\le w([n])-q$. If either original test accepts the whole simplex the union is already contractible. Otherwise apply the intersection theorem and [combinatorial Alexander duality](https://arxiv.org/abs/0710.1172). This corollary only claims the homology conclusion for unions. No priority claim is needed.

Run **python -B lab/test_two_rows.py**. The [checker](../../lab/test_two_rows.py) generates all 1,054 left-shifted complexes on six visible vertices and intersects each with every reversed one. It replays the ordered attachments on all 13,183 distinct results, checking sphere facets independently by coordinate intervals. It compares cell counts with oriented boundary ranks over the fields of two and three elements. The same rank tests check the eight-stage examples, five generated disjoint unions and the subset formula on 600 seeded instances with arbitrary row orders, including ties, zero costs and missing vertices. Independently it checks the optimal graph sizes and connectivity for ranks 1 through 256. As a control, the fields disagree on degree two for [Board Two](atlas_cover.md). The integral assertion is analytic. These tests cover finite complexes only. No formal verification, fabrication or player trial is claimed.
