# From a finite family of allowed groups to a 3D motion puzzle

Give the designer a set of labeled controls and a list of groups that may never all be active. At least one control must stay active. A player can change one control at a time, or try to bypass that convention by moving several continuously. Can a mechanism enforce the rule and reproduce the topology of the underlying object?

**Result in the ideal guide model.** Every finite simplicial complex with at least one vertex can be realized up to homotopy by a finite array of fixed-orientation rigid bodies translating in three dimensions. The same construction preserves nonempty face moves and minimum visible toggle counts between registered positions. This is a specific realization and scoring theorem. General linkage universality, cubical subdivision, the Boolean reduction and several distance facts have [direct precedents](face_prior.md).

## The model and the output

A finite simplicial complex $K$ consists of finite allowed sets called faces, closed under taking subsets. All its vertices are individually legal. A **minimal nonface** is a forbidden set with no smaller forbidden subset. A move adds or removes one vertex without emptying the active set or leaving $K$. Vertices are numbered from one. One high bar means that vertex is active.

The [compiler](../../lab/face_lift.py) accepts the forbidden groups directly. Its graph mode instead takes a list of undirected edges, rejects nonedges and excludes every filled triangle. Thus only single vertices and edges can be active. With `--fill` it rejects nonedges alone and allows arbitrary cliques. A redundant forbidden group changes the hardware size without changing the visible rules. Extremely large forbidden lists may be impractical. The script caps its input at 128 visible bars and 8,192 listed restrictions. The theorem concerns finite sets without those implementation limits.

The mechanism has three types of controls.

| Element | Movement | Function |
|---|---|---|
| Visible bar | Up and down 24 mm | Choose a vertex |
| Auxiliary bar | Same stroke | Relay a test involving more than three vertices |
| Selector plate | Translate within a right triangle, one edge or a point | Keep at least one of up to three conditions true |

Only changes in the visible reports are scored. Hidden strokes and plate translations consume real travel and can require a pause. The abstract count makes no claim of uniqueness of full actuator paths. A completed physical layout still requires guide engineering and validation of tolerances.

## Construction and proof

For each forbidden group $T$ require at least one of its bars to be low. Also require at least one visible bar to be high. These are lists of signed choices on distinct bars. The allowed registered settings are exactly the nonempty faces.

**1. Visible topology.** Fill a unit cube face if all its corners are allowed. Every such cube has a nonempty set of permanently active positions and its largest active set is a face of $K$. Conversely those two conditions suffice. Consequently the visible space is

$$ X=\{x\in[0,1]^n:\operatorname{supp}(x)\in K,\quad\max_i x_i=1\}.$$

Divide each point by its coordinate sum to get the standard geometric realization $|K|$. Dividing a point of $|K|$ by its maximum is the continuous inverse. This is the usual [cubical subdivision by nonempty faces](https://www.ms.uky.edu/~jrge/Papers/Knots.pdf#page=9).

**2. Short local tests.** Leave lists of length at most three alone. For length $m>3$, group the first two entries together, then take single entries, then the final two together. Call the resulting $m-2$ group tests $B_0,\ldots,B_{m-3}$. A group is true if any of its entries is true. Use $m-3$ private auxiliary bars $s_0,\ldots,s_{m-4}$. At group $i$ require

$$\neg s_{i-1}\ \lor\ B_i\ \lor\ s_i,$$

with sentinels $s_{-1}=1$ and $s_{m-3}=0$, dropping their false terms. Each individual plate now tests at most three bars. Some transition from one to zero must occur, so a group is true. Conversely a single cut at any true group, with the earlier auxiliary bars high and the rest low, suffices.

The space after the splits is homotopy equivalent to the original cube family. The [separate collapse proof](../departure/face_fibers.md) treats this point and distinguishes homotopy equivalence from a continuous choice of auxiliary settings at every visible position. The use of such Boolean splits in topology has a close precedent in [Schnider and Weber, 2024](https://doi.org/10.4230/LIPIcs.SoCG.2024.77).

**3. Lift a route.** At any fixed visible setting the constraints on the hidden bars for one list are forward implications along the chain at the false groups. The endpoints may force additional values. Any two feasible assignments can first move to their coordinatewise minimum and then to the target. Clear excess ones from left to right, then add missing ones from right to left. A predecessor still demanding a one or a successor refusing it would contradict feasibility of the target or the current assignment. Different lists have independent hidden bars.

Every legal visible single flip has at least one unchanged true entry in each original list, since a bar occurs only once there. Choose a cut at such an entry, reposition the hidden bars at the initial face, then perform the visible stroke. This proves liftability and explains why the program can hold the visible bars still during a change of witnesses. Its deterministic lift reuses a cut while it remains valid. It does not minimize hidden work.

**4. Lift to actual contacts.** Install one [triangular translating selector](../universal/triangle_selector.md) for each short list. That proof uses the full allowed motions of the bars and plates, including simultaneous actions. It gives explicit homotopy inverses between that space and the expanded cube family, and shows that visible reports can be serialized into legal single changes. Thus the full configuration space is homotopy equivalent to $|K|$. Every legal visible route has a physical lift. Conversely any physical play between registered endpoints projects to a visible walk with one step per report, omitting hidden actions. These two inequalities establish equality of the minimum visible costs. The idealization consists of exact guides, rigid contacts, unrestricted access to every required control and no collisions except those modeled.

A list of length $m$ uses $\max(1,m-2)$ plates and $\max(0,m-3)$ extra bars. With fixed row and column pitches the rectangular layout scales as the product of bar count and plate count. It is not an efficient universal packing theorem.

## Distances, multiplicity and what survives

Let $G$ be the graph of all allowed pairs. Between singletons $\{u\},\{v\}$, each graph step lifts to two toggles. Conversely follow the graph from the starting vertex. With each new active vertex the maximum required graph distance can grow by at most one, because the new vertex shares a legal face with all previously active vertices. The same argument in reverse bounds the number of deletions. Singleton distance is exactly twice graph distance, including disconnection in the reachability statement.

On a shortest route each addition must set a new distance record. An older vertex two or more distance levels behind cannot remain active. Consequently every shortest singleton route alternates singletons with pairs. Grouping adjacent toggles recovers an ordinary graph geodesic, and every graph geodesic has exactly one visible lift. Hidden translations are not counted as different visible routes.

[FaceLift.lean](../../proofs/FaceLift.lean) checks the discrete lift, projection, distance, budget and step-alternation theorems. The route-count interpretation, homotopies and physical geometry are not formalized by that file. The [multiplicity study](face_census.md) shows why arbitrary start and goal faces are different. All distances at shared states can agree while the number of shortest solutions differs by a factor of 19 already at six controls.

## Try the two versions of a five-control puzzle

Run `python -B -m unittest lab.test_face_lift` to [check the physical route compiler](../../lab/test_face_lift.py) on every labeled four-vertex family. The tests cover 114 complexes, both graph modes on all 64 four-vertex graphs, and examples with longer lists relaying the conditions in opposite directions. For a six-control case where the player changes the topology by moving one clamped handle, see [Exchange](../puzzles/exchange.md).

~~~console
python -B lab/face_lift.py --mode input
python -B lab/face_lift.py --mode layout
python -B lab/face_lift.py --mode moves
python -B lab/face_lift.py --fill --mode moves
~~~

The graph is a triangular circuit on 1, 2 and 3, with a tail from 3 through 4 to 5. The ordinary version has the topology of a circle. Filling the triangle makes it contractible. Both versions have the same six-toggle optimum from 1 to 5 through 3 and 4. Changing whether the single triple $\{1,2,3\}$ is forbidden changes whether a lap can shrink to a point. In the bank this is one plate. The layout has seven bars and nine plates before filling, eight plates after.

For a different complex try a JSON file like the one below. Its four vertices form the boundary of a tetrahedron. All proper nonempty subsets work, but activating all four is forbidden. The ideal configuration space therefore has the homotopy type of a two-dimensional sphere. The mechanism itself sits in ordinary three-dimensional space.

~~~json
{"vertices":4, "forbidden":[[1,2,3,4]], "route":[[1],[1,2],[2],[2,3],[3]]}
~~~

A separate [crossed-arm selector](face_selector.md) can implement a test of any length without auxiliary bits, at the cost of possible extra loops. The choice of mechanism depends on which experiments one wants to preserve.
