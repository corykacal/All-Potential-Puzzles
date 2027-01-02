# Four tilts for three exits at optimal volume

**Every directed graph with indegree and outdegree at most three has a connected three-dimensional tilt maze in a box of side $O(\sqrt n)$ with exactly four tilts per arc on the unique shortest route.** For four exits and any fixed bound on indegree, five tilts suffice in the same asymptotic space.

Use [the known-start experiment](tilt_three.md#statement-and-cost). Each vertex has a distinct marked pad in a finite set of open grid cells. A tilt costs one, moving one bead to the signed end of its open axis interval or leaving it still if blocked. Observe only full stops. Ignore self-loops and merge parallel arcs. From a pad the player can choose a word knowing the next arc. Reset may require replacing the bead.

For either construction the other pads reachable with no intervening pad stop are exactly the out-neighbors, even under arbitrary wrong commands. The same holds for a deadline of four or five respectively. Splitting any walk at its pad stops gives shortest distances equal to the graph distances times that deadline, and a bijection on shortest paths and words. The [permutation lower bound](tilt_bound.md#two-choices-force-a-large-cut) makes both open cell count and box volume optimal in worst-case order, $\Theta(n^{3/2})$, whenever both degree bounds allow two. For the degree-three class the optimal universal depth is **three or four** by the [five-pad obstruction](tilt_three.md#why-two-tilts-cannot-always-suffice). We do not exclude three.

## Sharing the first bend

All departures use $+X$ or $-X$. Two arcs can share a departure and separate at the first stop. Red finishes on $Y$, blue on $Z$. A signed departure may carry one of each. For an arc $i\to j$, in coordinate order $(X,V,W)$ with $W$ the final axis, the four runs are

$$
(x_i,v_i,w_i)\to(h,v_i,w_i)\to(h,v_j,w_i)
\to(x_j,v_j,w_i)\to(x_j,v_j,w_j).
$$

Here $h$ is beyond all pad $X$ coordinates in the departure direction. The second command on a common departure distinguishes red and blue because each changes the transverse coordinate the other leaves for last.

This adapts the [four-run layout for two exits](tilt_gap.md#four-straight-runs). There are three requirements.

1. Each source has at most two arcs of each color. Assign opposite launch signs to two of one color.
2. At each destination the predecessors of one color are all on one side in that color's final coordinate. Thus several arrivals can share a single stop.
3. When reciprocal arcs have opposite colors, each must launch with sign $\operatorname{sgn}(x_j-x_i)$ for its own source $i$ and destination $j$. These two routes use the same line on the third run. With this rule their intervals are disjoint.

The difficulty is simultaneous satisfaction of these conditions with short coordinate ranges.

## One matching and some local changes

First make a copy of each vertex as a source and another as a destination. Join the copies by the directed arcs, giving a bipartite graph of maximum degree three. Choose a matching covering every degree-three point. Indeed add dummy edges, allowing parallels, to make the graph cubic. Equal deficits on the two sides make this possible. Every set of sources has at least as many neighbors by counting the incident edges, so [Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26) gives a perfect matching. Retain the real matched edges. This is also one step of [bipartite edge coloring](https://www.sciencedirect.com/science/article/pii/S0095895685710118).

Mark matched arcs blue, all others red. Initially each vertex has at most one incoming and one outgoing blue arc, and at most two incoming and two outgoing red arcs.

In the underlying undirected graph of the **initial red arcs**, take a maximal set of centers at pairwise distance at least five. Their radius-two balls are disjoint and every vertex lies within distance four of a center. Keep this distance data unchanged. At each center $j$ with two incoming red arcs, change one such $i\to j$ to blue. Choose $i$ so there is **no original blue two-step path** $i\to k\to j$. At most one of the two candidates is excluded by the initial incoming blue bound.

Now each red center has at most one incoming red arc. The only possible new double blue departures occur at distinct noncenters $i$, and double blue arrivals only at centers $j$. The first requirement on counts holds.

### Fitting opposite launches

Call a reciprocal pair mixed when its colors differ. Initially each vertex has at most one outgoing blue arc in a mixed pair by the blue outgoing bound. It also has at most one outgoing red arc in such a pair by the blue incoming bound. Thus no two signs of one color were forced together.

Changing $i\to j$ creates a new mixed pair only when $j\to i$ is red. For this case prescribe increasing $X$ groups

$$k\ <\ i\ <\ j\ <\ t.$$

Include $k$ only if $i\to k$ was blue with red reverse. Include $t$ only if $j\to t$ was red with blue reverse. These are exactly the potential conflicting forced launches at $i$ and $j$, respectively. They now point in opposite directions to the new launch of their respective color. When both outside vertices occur they are distinct, since $k=t$ would be the excluded blue two-step path. All participants lie within initial red distance two of $j$ by the red directions on these pairs.

Use group numbers $-2,-1,1,2$ respectively, zero elsewhere. Different prescriptions never overlap. If a change instead destroys a mixed pair it creates no forced launch. After the final comparisons are known, assign all remaining signs freely subject to opposite signs for a pair of one color. In particular an existing forced launch with no forced mate presents no problem.

### Arriving from one side

Use the [round argument](tilt_three.md#a-short-directed-coloring-after-removing-separated-vertices), related to the reverse breadth-first rule in [Four proofs of the directed Brooks' Theorem, Lemma 1.3 and Section 2](https://arxiv.org/pdf/2109.01600#page=3). Suppose vertices of a directed graph are processed in $q$ independent rounds. At each vertex require at most one earlier predecessor **or** at most one earlier successor. Pick such a direction and take the opposite sign of its sole earlier neighbor if present. Otherwise take either sign.

A one-sign directed path cannot have a strict local maximum round in its interior, since it would give an earlier neighbor of that sign in both directions. Thus it first decreases then increases in round number, using at most $2q-1$ vertices. A one-sign directed cycle is impossible. Give each vertex a group number equal to its sign times the maximum number of vertices on a one-sign path ending there. Every positive vertex is higher than all its predecessors and every negative vertex lower.

* **Red, for $Y$.** Process the original red distance layers $4,3,2,1$, then the centers. Each positive layer uses four independent rounds by greedy coloring. Every vertex has an initial red neighbor closer to the centers, leaving at most three neighbors in its layer. This later neighbor also ensures either at most one earlier red predecessor or at most one earlier red successor in the initial graph. Deleting red arcs can only help this bound. At the last round the centers are independent with at most one remaining red predecessor. The 17 rounds give heights at most 33.
* **Blue, for $Z$.** On the centers alone blue arcs are original, with indegree and outdegree at most one. Use three independent rounds, giving heights at most five. Give every noncenter group zero. Thus arrivals from noncenters also come from the correct side at a center. A noncenter has at most one blue arrival and requires no sign restriction.

## Coordinates, caps and checks at all stops

Begin with the [coordinate pair labels](tilt_gap.md#coordinates-that-distinguish-neighboring-pairs). On any two different axes the coordinate pair taken from an ordered pair of adjacent vertices, or twice from one vertex, uniquely identifies that ordered pair. Adjacent vertices differ on every axis. The same greedy labeling works for every fixed undirected degree bound $D$. With $k=\lceil\sqrt n\rceil$, avoid saturated labels used $k$ times, at most $D^2$ earlier labels within distance two, and at most $2(D+1)^2 k$ further labels from paired coordinates. Prefix each axis label by its assigned group and rank the pairs. Old labels can be recovered, so pair uniqueness and the load bound survive. The range remains $O(k)$.

For each nonempty signed launch choose one outside $X$ value $h$. Forbid a shared value between launches whenever a source or destination of one has a $Y$ or a $Z$ coordinate equal on the same axis to that of any source or destination of the other. Also limit each $h$ to $k$ launches. There are only $O(k)$ forbidden values by the load and degree bounds. Use values at least two units outside the pad range $1,\ldots,M$ for $X$. Unused signs get a dead end at $0$ or $M+1$.

Multiply all coordinates by four. Open all cells on each run, plus one cell behind the start of each run except the first. These extra cells are caps. Open the connecting rectangle $X=4M+2$ spanning the pad $Y,Z$ ranges. All positive launch arms, including dead ends, meet this rectangle in flight. Every other run connects to a pad, so all open cells form a connected set.

Call the three bends $A,B,C$ in order. Inspect the complete axis lines at the stops.

* The $X$ lines at pads and first bends have diagonal keys $(v_i,w_i)$. Those at $B,C$ have mixed keys $(v_j,w_i)$. A repeated mixed key can only come from the reverse arc with opposite color. Its prescribed signs separate the two intervals with a gap, since $x_i,x_j$ differ and the pitch is four.
* At $A$ the two possible second legs use different axes. At $B$ the unused transverse axis cannot carry the other second leg since $v_j\ne v_i$. Different launches at the same $h$ cannot interfere by the endpoint exclusion.
* At $C$ the $W$ line is the destination's own arrival line. The unused $V$ line has mixed key $(x_j,w_i)$ and cannot be a final run. Second legs occur only outside the pad range. At pads the transverse lines carry only arrivals for that pad.
* A perpendicular grid segment cannot extend a stop by one cell. A terminal cap lies off-grid on its own axis, so it has no sideways exit. The sheet is at least two cells from all stops and caps.

From the pad an arrival line leads only to its outermost cap and back. At $A$ pick a transverse branch, visit its cap first if desired, or reverse across the pad to the other launch. At $B$ reversing the second leg passes $A$ in flight and stops at a cap whose only exit returns to $B$. The same holds for reversing the third leg at $C$. At the shared final interval all sources are on one side of the pad, so only the outermost cap and pad can be reached. No choice can enter a different source's route. Exactly four advances give the unique shortest word. There are at most 16 possible signed words across all boards, from the two axis orders and three independent signs.

## Five tilts for four exits

For outdegree at most four give each arc a distinct pair at its source consisting of a launch sign and a final axis $W\in\{Y,Z\}$. In coordinates $(X,V,W)$ take the route

$$
P_i\to(h,v_i,w_i)\to(h,v_i,e)\to(x_j,v_i,e)
\to(x_j,v_j,e)\to P_j.
$$

Use the same labels without the group refinements, the same outside $h$ rule and the same cap and sheet convention. Here $e$ is strictly above the pad range for $W$. Among arcs with this same final axis, forbid a repeated $e$ if they share $h$, share destination $X$, or share any endpoint coordinate on $V$. This again forbids only $O(k)$ values for bounded indegree, since each $h$ has at most $k$ launches and two arcs per launch.

The first bend works as before, with the second legs now heading outwards on their respective final axes. Each third leg has a private line with one outside coordinate $e$ and one inside coordinate $v_i$. The unused $X$ line at the fourth bend has key $(v_j,e)$ and carries no run. Each fourth leg has private key $(x_j,e)$. The unused transverse line at bend two has both $h,e$ outside and is excluded by the shared-$h$ rule. At bend three the unused $W$ line has mixed inside key $(x_j,v_i)$, so no second, fourth or final leg can use it. The last lines all arrive from above. These checks give the same stop argument with one additional advance. There are only eight possible signed words, since the second and final signs are fixed.

The degree bound on arrivals is used for the space estimate only. Even for unbounded indegree, assigning sufficiently many distinct outside values gives the same five-tilt routing.

## Denser graphs with a common deadline

The [tree reduction](tilt_three.md#compiling-arbitrary-finite-degrees) can save both terminal levels by using one connector for the last digit at **both** ends. For any of the following triples $(a,b,c)$, use $a$ as the outgoing branching bound, $b$ as the incoming one, and $c$ tilts per expanded arc.

| $a$ | $b$ | $c$ |
|---:|---:|---:|
| 2 | 2 | 3 |
| 3 | 3 | 4 |
| 4 | any fixed $b\ge2$ | 5 |

Let $r,s$ be the least nonnegative integers with $\Delta^+\le a^{r+1}$ and $\Delta^-\le b^{s+1}$. For $n$ pads and $m$ nonidentity arcs a common deadline of $c(r+1+s)$ suffices with at most

$$N=n(1+r+s)+m/(a-1)+m/(b-1)$$

expanded vertices, hence $O(N^{3/2})$ box volume. At a vertex of positive outdegree $d$ take the first $d$ strings in lexicographic order of length $r+1$ in base $a$. Make tree vertices only for their nonempty prefixes of length at most $r$, sharing the pad as root. The number of added vertices is

$$\sum_{j=1}^{r}\lceil d/a^j\rceil\le r+d/(a-1).$$

Apply the same rule in reverse for incoming arcs. Each arc gets its outgoing and incoming codes independently. Join their truncated endpoints by a directed edge. At most $a$ outgoing and $b$ incoming connectors use any such endpoints. There are no duplicate connectors because distinct original arcs differ in source or target. With depth zero the corresponding endpoint is the pad itself.

Unmark every added vertex after compiling. Between successive distinct original pads a walk, parsed at the expanded pads with idle returns removed, must go down one outgoing tree, take one connector and climb one incoming tree. Hence every original arc has exactly the common shortest cost, with its own unique shortest word. Two such advances cannot fit the deadline. For dense simple graphs with $m=\Theta(n^2)$ this gives $N=O(m)$ even with a common deadline.

## Reproduction and limits

On the complete directed graph on four vertices with no loops, the four-tilt construction opens 709 cells. Its direct words from pad zero to pads one, two and three are respectively

~~~text
+X +Y -X -Z
-X -Z +X -Y
+X -Z -X -Y
~~~

The first and third share a launch. To reproduce run `python -B lab/test_tilt_degree.py`. The [constructor and tests](../../lab/test_tilt_degree.py) check all 4,165 loopless simple directed graphs on one through four labeled vertices for the four-tilt rule. They also check larger cycles, permutation unions, partial graphs, the forbidden two-step pattern, both paired sign constraints, connectivity on selected boards, the five-tilt layout and the truncated trees. The search slides cell by cell in all six directions until another marked pad is reached and compares both the relation and shortest words with multiplicity. The proof and checks concern an ideal settling rule. No Lean verification, tolerance analysis or physical trials are claimed.
