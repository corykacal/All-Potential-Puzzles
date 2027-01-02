# A single dial for a whole sequence of graph changes

Take a list of links that become available between stations as one dial turns. An opening may join two groups or make a loop of solutions inside one group. **Three ordinary axis readings suffice for the entire sequence, and only one changes.** The model also allows simultaneous changes, parallel links, self-loops and isolated stations.

## The one-dial theorem

Let $G_0\subseteq\cdots\subseteq G_T$ be finite graphs on the same $n\ge1$ vertices with $m$ edges in the final graph. There is a three-dimensional solid with fixed endpoints and $3n+m$ stages. The player translates a point or a prescribed positive-volume piece of fixed orientation. Waiting, reversals and wall contact are allowed. Give the three ordinary coordinates upper bounds on total travel over the entire play.

The successful timed paths with uniform distance, at these ordered settings, form a diagram naturally homotopy equivalent to the graph diagram. Named stations have fixed representatives. All readings tolerate small errors, preserving the order of settings. The geometry is fixed.

The [five-reading construction](incidence_limits.md) retains a specific subdivision. Here we can rearrange the tree paths and replace closing edges by loops. The hypothesis of a single ordered dial matters. For incomparable requests use [independent switches](../universal/merger_slots.md).

## A forest and its cycle generators

Process the edges by first appearance, breaking ties in input order. If an edge joins components, keep it in a forest. Each component starts with a list consisting of one vertex. At a join concatenate the two lists and give the new adjacency the time of the join. Otherwise record a cycle at one endpoint of the edge at this time. At the end concatenate the lists of different components with permanent gaps.

This gives a second graph diagram on the ordered vertices. Include the adjacent links at their assigned times and one loop at each recorded cycle birth. The two forests give identical partitions throughout, by induction on joins.

Map each new adjacency to the original forest path between its endpoints at the join. Map each new loop to the corresponding surplus edge followed by the forest path back. Both maps stay unchanged forever after birth, so commute with every inclusion. At each setting collapse the trees in each component of both graphs. Collapsing a contractible subtree of a graph is a homotopy equivalence. The resulting map between bouquets identifies loops individually, hence the original map is a homotopy equivalence at every level.

## Two integer tests

Index stations by their new order $0\le i<n$. Rank the query times from $0$ through $T$. Use
$$
s=T+1,\qquad g=2s,\qquad D=4(n+2)g,\qquad
f_i=D/2+(i+1)g,\qquad h_i=(n-i+1)g .
$$

A vertex receives two charges. A collection passes when its total charges are at most $(D,D+t)$ at level $t$. Make the following vertices.

| Role | First charge | Second charge |
|---|---:|---:|
| Station $A_i$ | $f_i$ | $h_i-s$ |
| Auxiliary $B_i$ | $f_i+1$ | $h_i$ |
| One permanent connector per station, using $b=0$ | $D-f_i-1$ | $D-h_i+b$ |
| One further connector for each loop at $i$ born at $b$ | $D-f_i-1$ | $D-h_i+b$ |
| One bridge at each non-gap boundary $i,i+1$ with join time $b$ | $D-f_{i+1}$ | $D-h_i+s+b$ |

Every singleton passes. Two stations or auxiliaries fail the first comparison, and two connectors or bridges fail the second since $h_i<D/4$. Thus there are no triangles. The two comparisons enforce the following pairs exactly.

* A connector at $i$ accepts $A_i$ always and $B_i$ from $b$ onward. A later station pair fails the first comparison. An earlier station pair costs at least $D+g-s>D+T$ in the second.
* A bridge at $i$ accepts $A_{i+1}$ always and $A_i$ from $b$ onward. The first comparison excludes $B_{i+1}$ and all later pairs. The second excludes $B_i$ and all earlier pairs.

There is a permanent two-edge tree at each station. Extra connectors begin as leaves and then close loops. Bridges begin as leaves at the right-hand station and then join neighbors. To see naturality, map the forest-and-loop diagram into this graph by sending each station to $A_i$, each bridge to its two-edge path and each loop along its extra connector and back through the permanent connector. These maps are constant after birth. Contract the permanent trees and all unused leaves at each individual level to verify each map is an equivalence. There is one new connector or bridge per input edge.

## From two tests to three axis readings

Divide the two charge rows by $D$. Give them allowances $(D+1/2)/D$ and $(D+t+1/2)/D$. Use the [stable housing](stable_diagrams.md) with $c=1/2$. Apply the invertible coordinate change
$$
(X,Y,Z)=(x,y-3z,y-6z)
$$
to the whole housing, endpoints and translating piece. The three projection costs are now ordinary total axis travels. All caps can change independently by strictly less than $1/D$ in travel units without altering any support test. Only the last cap has to change. Uniform path topology and legal translation are preserved by the invertible linear transformation. The margins concern meter readings.

In the stable weighted-slot model a single additive row can have only one component containing an edge. Every vertex belonging to an affordable pair can pair with a cheapest vertex unless it is itself that vertex. Consequently two disjoint circles already force at least two such rows. This is a sharp count in this representation with its separate horizontal test. The argument gives no lower bound for general three-dimensional solids using other geometry.

## Smaller integer charges

Keep the charge table and replace three parameters by
$$
D=(4n-1)(T+1),\quad f_i=(n+i)g,\quad h_i=D-f_i.
$$
Zero charges are allowed. This more than doubles the open travel tolerance. For the example below the compact allowance is $1/90$. The Python example still uses the original scale.

[AxisGraph.lean](../../proofs/AxisGraph.lean) proves the integer tests for both versions, including lists with repeated roles, and the rational margins after clearing denominators. The compact construction does not need the old quarter bound. It is optimal in the following oriented integer template. Require valid nonnegative charges with $f_i+1\le D$, $s\le h_i\le D$, every possible bridge pairing to its left station, exclusion of that station from the next permanent connector, exclusion of $A_0+B_0$ by the first test, and rejection of two copies of the initial permanent connector.

The bridge comparisons force nondecreasing $f_i$. The off-station connector failures then force $h_i-h_{i+1}\ge 2s$. Thus $h_0\ge(2n-1)s$. The duplicate connector passes the first test so $2(D-h_0)>D+T$, giving the claimed minimum. Equality forces the entire $h_i$ sequence. See `Compact.minimum`, `Compact.attains` and `Compact.rigid_heights`.

## Reproduce

~~~text
python -B lab/axis_graph.py 4 0 1 1 2 3 1 1 2 2 3 0 3 0 2 4 1 3 5
python -B lab/test_axis_graph.py
~~~

Each triple specifies endpoints and activation time. The [constructor](../../lab/axis_graph.py) gives 18 stages and 216 convex cells. Four initial components become two at time one and one at time two. The final three openings each add an independent cycle. The three readings have strict error allowance $1/288$.

The [tests](../../lab/test_axis_graph.py) compare component membership and cycle ranks at every step of all 720 edge orders on four vertices. They include simultaneous, repeated and self edges, and recover the actual axis readings of all pair witnesses on a smaller board. The comparison maps above are mathematical arguments. The Lean checks exclude graph compression and continuous geometry. Physical validation and historical priority remain open.
