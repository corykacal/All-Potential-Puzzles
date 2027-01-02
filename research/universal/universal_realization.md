# One puzzle for every price, with a different space of solutions on each route

Choose a finite map of stations and routes. Give each road several costs, such as horizontal and vertical travel. Specify a separate space of ways to play **each simple route**, including detours that become attractive only at particular prices. Finally choose the shape of the entire configuration space. One reversible switch puzzle can realize all these choices together.

The first construction works for every nonnegative price vector other than zero, on the same board. It also preserves individual upper limits on the resources, including routes no linear price favors. The distinction comes from [Soundings](../background/universal.md#soundings). The price paid for this flexibility is a private set of switches for every simple route. The number of switches can grow very quickly.

The [second construction](#real-stations-where-a-player-chooses-the-next-road) allows the player to decide the next road at each actual station. It has **no station surcharge**. Its solution spaces multiply along roads. In a [four-station example](#a-torus-a-point-or-a-sphere) a horizontal price selects a torus of optimal motions, a vertical price selects a point, and separate limits on both resources reveal a sphere that no linear price ever selects.

There are three separate physical questions. Can the mechanism reproduce the registered moves? Does it charge the right amount of travel? Can one optimal execution be deformed into another through optimal executions? A [four-handle example](#the-half-height-bound-is-sharp) passes the first two tests at **every** positive price and still gives a wrong answer to the third.

## The simultaneous realization theorem

Let $G$ be a connected finite undirected graph with at least two vertices. Parallel edges may have distinct names. Ignore loops. Assign each edge a vector $a_e\in\mathbb R_{>0}^d$. For every nontrivial simple path $\rho$, identified with its reversal, prescribe a nonempty finite simplicial complex $L_\rho$. Choose any nonempty connected finite simplicial complex $W$.

There is a finite face puzzle with a registered station $V_i$ for each vertex of $G$, additional controls outside the stations, and a positive vector charge per unit of travel on each visible control. The full configuration space has homotopy type $|W|$. For distinct stations $i,j$, write $b_i,b_j$ for the costs of moving all their respective controls through one full stroke. They can be any prescribed strictly positive vectors. Set $a(\rho)=\sum_{e\in\rho}a_e$.

1. The exact set of sufficient resource budgets is
   $$
   b_i+b_j+\bigcup_{\rho:i\leadsto j}
   \left(a(\rho)+\mathbb R_{\ge0}^d\right).
   $$
   The union ranges over simple graph routes. The two station charges are fixed overhead for the transfer.
2. For every nonzero $p\ge0$, price resources by the dot product with $p$. The minimum is $p\cdot(b_i+b_j)+\min_\rho p\cdot a(\rho)$. The space of **all** minimum-cost motions has homotopy type
   $$
   \coprod_{\rho\in\operatorname{argmin}_{i\leadsto j} p\cdot a(\rho)}
   |L_\rho|.
   $$
   The pieces are distinguished by the ordered list of road controls that reach their working heights. Ties keep every minimizing route. A piece can itself be disconnected.
3. Each edge vector may be changed independently after the board has been built, provided the accounting weights of its copies and the auxiliary bypass are updated together. Every simple route can be made uniquely cheapest between its own endpoints. Give its edges price one and the others price more than the number of edges of the route.

This is a theorem about visible travel, reversible motion, arbitrary pauses and simultaneous controls. It holds in the unit face model, in an ideal cabled linkage and under the compatible physical transfers proved below. Physical travel is priced by declared weights on actual visible strokes. Different mechanisms may require different weights. The map preserved here records the chosen route at the optimum. It does not require that an internal road control look like the registered station bearing its road's endpoint name.

### Build a separate path of controls for each route

Use the [face model](../spaces/face_path_space.md#the-slice-theorem). A nonempty face is a legal registered state. A continuous position $x$ has coordinates in $[0,1]$, maximum 1 and legal positive support. The visible space is homeomorphic to the realization of the face complex by dividing by the sum of the coordinates. Charge total variation of each coordinate times its assigned vector.

Make each $V_i$ a simplex of its own disjoint switches. Choose an orientation for each route only to specify which end carries its target. Give that station enough labels to embed the vertices of the target. Different targets may reuse the labels. For a route from $i$ to $j$ with $r$ edges introduce private controls $x_1,\ldots,x_r$. Add the following faces and all their subsets.

* At $i$, add $\{x_1\}\cup F$ for every face $F$ of the copy of $L_\rho$ in the labels of $V_i$.
* Between consecutive road controls add just the edge $\{x_k,x_{k+1}\}$.
* At $j$, add the edge from $x_r$ to one specified member of $V_j$.

These instructions also work when $r=1$. For a product target one may put the two factors at opposite ends. A reverse traversal sees the same type. Call the resulting complex $D$.

Cone all of $D$ from a new control $z$. Attach a disjoint copy of $W$ by identifying one vertex with $z$. No other faces are added. The cone collapses to $z$ by pairing each nonempty old face with its extension by $z$ in decreasing size order. This collapse leaves $W$ intact. The extra controls are a material change from the [atlas with all switches assigned to stations](../spaces/face_atlas_limits.md). Its fixed-station obstructions still apply in that model.

For a real handle let $d_s$ be the full stroke and $h_s$ the height at which handle $s$ can hold the mechanism alone. In the unit board both are one. Express prices as vectors per unit of visible travel.

| Handle | Vector per unit |
|---|---|
| A member $s$ of station $i$ | $b_i/(|V_i|d_s)$ |
| A copy $s$ of road $e$ | $a_e/(2h_s)$ |
| Bypass $z$ | $(\sum_{e\in G}a_e)/h_z$ |
| Other controls in $W$ | Any strictly positive vector |

### Why even separate resource limits are exact

The following argument works directly in the physical models below. Let $q_s$ be a handle height and choose a detection threshold $t_s$ with $h_s/2\le t_s<h_s$. Assume the detected set $S(q)=\{s:q_s>t_s\}$ is always nonempty and legal, and when $S(q)=\{s\}$ we have $q_s\ge h_s$. Assume the elementary transfers along the lane can be made with the prescribed endpoint strokes and each required interior handle rising once to $h_s$ and falling once. These conditions hold in the unit board with $t_s=1/2$.

A motion detecting $z$ pays strictly more than $\sum_e a_e$ in that handle alone because it starts and ends at zero. Every simple route is cheaper in every resource. Otherwise normalize the nonnegative numbers $(q_s-t_s)_+$ to sum one. They describe a continuous path in the complex with $z$ deleted. It stays in $D$, since the remaining part of $W$ is disjoint.

Collapse the labels of each station to one vertex, retaining the road controls as distinct vertices. Each face of $D$ maps into a vertex or one edge of a graph of subdivided lanes. The projected path therefore contains a simple path in that graph between its endpoints. Indeed the edges contained in its image connect the endpoints, as can be seen by cutting every other edge at an omitted interior point. At each internal lane vertex on that path, only its road control is detected, so its height must reach $h_s$. The projected lanes spell a walk in $G$. Erasing cycles gives a simple route whose vector is no larger than the motion's road charges, coordinate by coordinate. Endpoint changes necessarily cost at least $b_i+b_j$ in addition.

Conversely each lane is traversable at its exact price. Keep one compatible starting switch, raise the first road control, then lower the starting switch. At subsequent handoffs raise the next control before lowering the old. Complete the station at the end. This proves the entire budget statement with a **single affordable route** per witness, including unsupported Pareto choices.

At a positive scalar price a shortest walk cannot use more than one lane. Between lanes it would have to detect an intermediate station switch and pay extra travel outside the road bill. The [weighted connector theorem](../spaces/face_length.md) gives the remaining topology. Its minimizing lists are exactly the cheapest private lanes. The two end links of a lane are $L_\rho$ and a point. A list contributes the product of its end links, and distinct lists are separated in the uniform path metric. The physical transfer below preserves these lists and their optimal spaces.

**A stronger guarantee for these lanes.** The proof only used $t_s\ge h_s/2$ to price the bypass. With arbitrary $0<t_s<h_s$ assign $z$ the vector $(\sum_e a_e)/(2t_z)$ per unit instead. Exactly the same budget argument works. At an optimum the road handles of the chosen lane must each rise once to exactly $h_s$ and fall once, the endpoints must move monotonically and nothing else can move visibly. Any deviation would waste a strictly positive charge beyond the projected bill. Thus a motion certificate preserving those profiles still transfers the optimal spaces, even at detection thresholds below half the solo height. The more general result below needs a separate argument because highly connected boards can let partially raised handles share the work.

### Independent missions and fixed prices

There is a useful variant allowing a cost table on every pair with no underlying graph. Give each desired alternative a single private pulse carrying its own vector. If the alternatives need not satisfy triangle inequalities, make the cost of detecting **any** intermediate station control exceed every alternative, in every resource. Choose a still higher price for the bypass. The same proof realizes any finite menu with its path types, now with correspondingly large station overhead. If no alternative can be dropped even when dominated, distinguish alternatives by recording their pulse names and restricting to the direct single-pulse experiment. Unfiltered budget tests alone discard dominated entries.

## An exact distance test for arbitrary mechanisms

The following criterion uses no assumption about gears, contacts, dimension or topology of hidden variables. Fix disjoint registered endpoints $A,B$ on a finite reference graph of switches. Take every switch in $A$ or $B$ through its full stroke $d_s>0$. Other visible coordinates start and finish at zero. Specify candidate working heights $0<h_s\le d_s$ for these other controls. Fix the admissible physical histories and endpoint requirements, then allow every strictly positive vector of scalar weights $w_s$. Consider histories of finite visible variation. Assume the graph joins the endpoints.

A connector list $I$ consists of the interior switches of a simple path from $A$ to $B$ with no other member of either endpoint. The empty list is possible when there is a crossing edge. Call a list minimal by inclusion if no list uses a strict subset of its controls. Write $v_s=\operatorname{Var}(q_s)$.

**Criterion.** The minimum is attained and equals

$$
\sum_{s\in A\cup B} w_s d_s + 2\min_I\sum_{s\in I} w_s h_s
$$

for **every** strictly positive $w$ if and only if both conditions hold.

* Every admissible history satisfies $\sum_{s\in C} v_s/(2h_s)\ge1$ for every vertex separator $C$ outside $A\cup B$ separating the endpoint groups.
* Every inclusion-minimal list has an admissible history with variations exactly $d_s$ on the endpoint groups, $2h_s$ on the list and zero elsewhere.

**Proof.** Give an external vertex capacity $v_s/(2h_s)$ by splitting it into an input and output vertex joined by one arc. Give all graph arcs and the source and sink connections capacity one. A cut of capacity below one could use only split arcs, violating the first condition. By [Ford and Fulkerson's maximum-flow minimum-cut theorem](https://cs.yale.edu/homes/lans/readings/routing/ford-max_flow-1956.pdf#page=1) a unit flow exists. Delete cycles and decompose it into a weighted average of simple paths, trimming to the endpoint groups. The external variations dominate the average of their prescribed list vectors. This proves the lower bound. Each minimizing list is inclusion-minimal, so the second condition attains it.

If some cut condition fails, set $w_s=1/(2h_s)$ on that cut and all other weights to a sufficiently small positive number. The offending history costs less than one while every reference list costs at least one. This proves necessity of the first condition. For a chosen minimal list give its controls small prices and every other external control a price large enough to exclude it. The chosen set is the unique cheapest set. Apply the flow argument to an attaining history. Every path in the decomposition must use that set, and positivity permits no excess variation in any coordinate. This proves necessity of the second condition. The direct edge case reduces to the endpoint lower bound. For disconnected endpoints one must instead exclude every finite-cost history.

The flow proof produces an average. The stronger single-route conclusion for vector budgets came from the actual geometry of the private lanes. Neither the cut test nor matching all price minima determines the topology of the minimizing histories.

## When physical realizations can be combined

### A detector and a motion certificate

Here is a sufficient test on a general face board $K$, with $G$ now its graph of permitted pairs. Give the space of continuous paths on a fixed compact time interval the uniform topology. Hidden motion is free in the objective. Assume the detected-set and solo-height conditions used above for every pose. Assume elementary lifts at the stated heights for all connector lists.

For any external separator $C$, at some time $S(q)\subseteq C$. Otherwise the time sets detecting a vertex in each component outside $C$ form an open cover by disjoint sets. They are disjoint because a legal support spans a clique. This contradicts connectedness of the time interval. Assign a capacity of one to every external handle peaking at least at $h_s$, a half to every other detected handle and zero to the rest. At the separating time a sole detected handle contributes one and any two contribute at least one. The preceding flow proof applies again.

Every half-capacity handle pays **strictly more** than $h_s$ in total variation since its peak exceeds $t_s\ge h_s/2$. Thus none occurs on an optimum. Equality also excludes undetected motion on external handles and unused positive capacity. Every path in the resulting flow must use every full-capacity vertex. The set forms a minimizing list whose order is forced, since a chord skipping a positive-cost vertex would shorten it. All endpoint changes are monotone and each listed connector rises once to exactly $h_s$ and falls once, allowing plateaus. For overlapping endpoints the endpoint lower bound is attained by maintaining a shared switch. An optimum fixes all shared and unused coordinates.

To transfer the space of these optima, also check continuous maps to and from the cubical model, with homotopies of the two round trips to the identities. On the physical and cubical sides the homotopies must preserve the above profiles, including their designated peaks. The maps must carry each profile to the corresponding profile on the other side. A sufficient pattern uses common nondecreasing scalar functions on the visible coordinates and arbitrarily moving helpers, fixing the relevant extremes. Apply the maps and homotopies pointwise to paths. They restrict to homotopy equivalences on the optimal spaces. To fix specific hidden endpoint poses, contractible endpoint fibers suffice by the [endpoint path argument](../spaces/face_path_space.md#translating-selectors-and-fixed-endpoints). This condition concerns the fibers at registered endpoints. It alone would not prove that the needed maps exist between them.

### A mixed board with two different kinds of contact

Make one positive test requiring at least one visible switch on, and one negative test for each minimal forbidden group. Split the tests arbitrarily between [triangular selectors](triangle_selector.md) and [cam-driven averaging levers](../spaces/face_mechanism.md). A test may also be duplicated. Use separate helpers for each split selector test. Share visible handles with displacement $q_s\in[0,24]$ mm. Assume the two assemblies impose only their stated inequalities, with no additional interference or coupled hidden motion.

The mixed mechanism has the registered graph and full homotopy type of the face board. All optimal visible-travel spaces satisfy the connector description at the effective prices $w_s h_s$. In the nominal designs all handles have the same solo height

| Implementation of the nonempty test | $h_s$ | Round trip of an interior handle |
|---|---:|---:|
| Selectors only | 14 mm | 28 mm |
| Averaging levers, alone or with selectors | 18.5 mm | 37 mm |

Here is the joint proof. Detect at $t_s=13$ mm. A selector test requires a literal high at 14 or low at 10, as appropriate. A chain of selectors cannot pass a long clause if all original literals fail. Every lever test fails when all its failure inputs saturate. Thus the detected set is legal and nonempty. With just one detected switch the selector nonempty test forces 14, while the lever test forces that switch's failure height to be at most 4, requiring 18.5. A shared handle must satisfy both. A pinned zero clears any negative test that uses it. One pinned solo height suffices for the positive test.

Represent the selector clauses with their [fresh hidden splits](../departure/face_fibers.md), keeping the lever clauses intact. Denote the expanded cube complex by $Y$. Both devices use the same rounding $r(q)=\operatorname{clamp}(q-11.5,0,1)$ in millimeters on every actual bar. It maps legal physical points into $Y$. For levers a request not pinned true in its rounded cube already has saturated failure, so every clause has a pinned true literal. The same holds for selectors by the 14 and 10 thresholds.

For the reverse map take $F(x)=\operatorname{clamp}(3x-1,0,1)$. Set each bar to $c_sF(x_s)$, with $c_s=24$ on endpoint members and hidden bars, $c_s=h_s$ on external visible bars. For the full configuration-space equivalence use 24 everywhere. A legal cube pins a true request in every clause. Set selector weights proportional to $(v-2/3)_+$ for signed cube truth values $v$. Every positive weight then exposes a fully true request. Evaluate every lever by its prescribed function of the bars.

Interpolate the bars from $q$ to $cF(r(q))$ at fixed selector positions. Every exposed tip stays valid. On an optimal path $q_s\le c_s$. A decreasing bar starts at or below 12.5 where its positive request's failure is saturated, and an increasing one starts at or above 11.5 where its negative request's failure is saturated. Thus no lever failure increases. The same proof works globally with all $c_s=24$. Now move the selectors in their convex fixed-bar fibers. On $Y$ interpolate from $x$ to $r(cF(x))$ inside its original cube. These scalar homotopies are nondecreasing functions fixing the needed extremes. The split maps relating $Y$ to the unsplit model preserve the profiles as in [the selector travel proof](../spaces/face_length.md#attainment-and-preservation-of-optimal-paths). The reverse map gives the required elementary lifts, including the partial peak on every connector. Every legal registered flip lifts with full strokes. Simultaneous reports inside the common rounding band can be serialized since every corner of the reported cube is legal.

This proves a composition rule for independent mechanisms on shared controls. Hidden motions can run simultaneously when all component constructions prescribe the **same visible path during each homotopy** and their hidden choices are independent. Quiet stages can be padded with pauses. Separate equivalences with incompatible visible schedules do not justify this step. With completely disjoint controls the simpler parallel rule is exact. The space of paths in a Cartesian product is the product of path spaces, and the minimizers of an additive sum of attained independent costs form the product of the minimizer spaces.

For example [the compulsory-stop torus](../spaces/face_length.md#the-torus-and-a-price-that-changes-the-topology) costs 172 mm with the selector nonempty test. Replacing only that test by the nominal lever guard predicts **181 mm** at unit price. Replacing any number of its negative tests as well preserves 181 mm. Recalibrating the connector's price by $28/37$ restores the original weighted optimum. A detent requiring a full 24 mm connector stroke invalidates these predictions.

**Running fits.** Under the specific slot, cam and error bounds in [the guided-joint analysis](guided_robustness.md), the loose lever assembly contracts at fixed handles to a continuous section minimizing its outputs. Perform that contraction before the common bar interpolation. It does not move the selectors. The section retains the saturation bounds at 11 and 13 and the pinned-cube guarantee. For the nonempty test take $h_s$ to be the largest of its installed solo thresholds, using 14 for the nominal selector and the individual $k_s$ of the section for a loose lever tree. Then $13<h_s\le24$. Each exposed positive selector tip still reaches 14 because a positive visible occurrence requires the selector nonempty test. Other positive tips use full-height helpers. The same proof applies after this recalibration. In particular [a fixed padding peg can break a tie](guided_robustness.md#6-a-fixed-peg-breaks-a-tie) at equal raw handle prices. The per-handle compensation above needs geometry or measurement of the individual thresholds. The [shared-mean linkage](../travel/lever_prior.md) has a separate exact-fit comparison. The independent slack contraction would need to be checked again for shared internal joints.

### Exact visible schedules through ideal cables

There is also an exact transfer for any compact region specified by simultaneous polynomial equations and weak polynomial inequalities. Represent each visible coordinate as a planar joint $(q_i,\ell_i)$ with a prescribed constant lane coordinate $\ell_i$. [King, Theorem 1.2 and its compact-case proof](https://arxiv.org/pdf/math/9811138#page=3) realizes the configuration space of a cabled linkage as a graph over these input positions when the extra free Euclidean factor is zero. Projection and its inverse preserve every visible path pointwise. They are homeomorphisms on continuous path spaces, including after imposing any common visible timetable, price or motion rule. One can likewise include explicit hidden coordinates in the input set and then observe only the desired ones.

The unit face board meets the hypothesis. Use box constraints, $\prod_s(1-q_s)=0$ and $\prod_{s\in F}q_s=0$ for every minimal forbidden group $F$. For finitely many devices sharing coordinates one can impose all their polynomial requirements together before applying the theorem. This requires the specified compatibility of coordinates. The linkage theorem treats ideal joints, bars and upper distance bounds. Cable shapes, thick-body collisions, forces and accessible grips are outside this conclusion.

## Real stations where a player chooses the next road

**Second theorem.** Use the same graph and edge vectors. Prescribe a nonempty finite simplicial type $L_e$ for each **edge** and an independent connected finite type $W$ for the whole machine. There is an ideal cabled realization with a single common resting position at each station in its operating mode. Every finite graph walk can be followed at exactly its sum of edge vectors, choosing the next road on arrival. The sufficient budgets between stations are exactly those sufficient in the graph, with no additive overhead. At every nonzero $p\ge0$ the optimum costs the ordinary graph distance at edge prices $p\cdot a_e$. The space of optimal motions has type

$$
\coprod_{\rho\in\operatorname{argmin}_{i\leadsto j}p\cdot a(\rho)}
\ \prod_{e\in\rho}|L_e|.
$$

The whole space has type $|W|$. An extra priced handle makes an unrestricted part of the configuration space accessible at high cost. If it is mechanically locked away, the operating graph and all the stated optimal motions remain, but the whole-space claim refers to the unlocked machine.

### Why actual common landings force products

Suppose compact length spaces are joined only at specified terminal points according to a finite graph. Each edge space meets the rest exactly at its two distinct terminals. Use the induced length metric, assume each terminal distance is positive and attained, and permit unrestricted concatenation at a terminal. Local mechanisms can use different coordinates or motion laws provided these metric and joining assumptions hold.

An optimum in unit-speed form cannot revisit a point. Removing the intervening positive-length loop would improve it. Therefore it visits a simple sequence of stations. Between consecutive visits it lies in a single edge space and must be optimal there. Conversely any choice of edge optima on a cheapest route concatenates to an optimum. The elapsed distances at the joins are fixed partial sums of edge lengths. Restriction and concatenation at these cuts give inverse continuous maps between each unit-speed route space and the product of the unit-speed edge spaces. The finitely many winning routes are separated. At their first divergent edge, a sufficiently short positive distance after the shared prefix puts the given path in the interior of its chosen chamber, off all rival chambers.

The [fixed-length parametrization](../spaces/face_length.md#splitting-continuously-without-picking-a-pause-endpoint) puts back an independent contractible space of schedules, including pauses. This proves the product formula. It also proves an obstruction. On a line of two compulsory roads, if both road optima form circles up to homotopy, the composite optimum must have type $S^1\times S^1$. A prescription of a point on the composite is impossible under these landing assumptions. The first construction avoided that assumption by encoding the whole route in advance.

### A polynomial construction with actual joint coordinates

Give each station a disjoint block of labels large enough for its incident links. Its resting position $p_i$ is the indicator of that block. Choose small positive vectors $b_i$, for example one quarter of the coordinatewise minimum of its incident edge vectors. For each edge $e=ij$ build its own unit face chamber $X_e$ with just the two station simplices and one private road control joined to $L_e$ at one end and a singleton at the other. Hold all outside coordinates at zero. Charge each station label $b_i/|V_i|$ per unit and the private road control $(a_e-b_i-b_j)/2$ per unit. The latter is strictly positive. The endpoint changes and compulsory road peak give the coordinatewise lower bound $a_e$, attained by the same motions for all prices. The [connector formula](../spaces/face_length.md#a-distance-formula-with-a-route-space-attached) gives type $|L_e|$.

The chambers must meet **only at their resting positions**. Otherwise a player might change roads while partly retracted. Write $q\in[0,1]^n$ for all the station and road coordinates. Give each chamber an additional uncharged marker $t_e\in[0,1]$. Impose

$$
P(q)=\prod_i \frac{\|q-p_i\|_2^2}{n},\qquad
\sum_e t_e=P(q),\qquad t_e t_f=0\quad(e\ne f).
$$

For each chamber multiply every defining polynomial equation and weak inequality of $X_e$ by $t_e$. Away from the stations exactly one marker is positive and its chamber rules hold. At a station all markers vanish. Each chamber is included as the graph of its own marker over its coordinates and intersects another chamber only at a shared station. No inaccessible isolated station is added since every station is incident to a road. These equations give the desired gluing even for parallel roads.

The charged variation of $q$ really defines a length metric here despite the free markers. Locally within one chamber the marker is determined by $q$. Two distinct copies of the same nonstation $q$ can only communicate through a station at positive distance. Equivalently use the length metric on each finite cube chamber and the metric obtained by joining these spaces at their terminals. Inside a chamber a shortcut leaving it and returning through a different terminal costs at least the least interstation distance. Thus lengths at sufficiently fine scale agree. Across chambers, cutting at station visits adds the actual variations on the pieces. A rectifiable path has only finitely many changes between distinct stations, since the terminal costs are bounded below. Any intervening returns to the same station can be dropped when testing a budget. On an optimum such a return can only be a pause.

Consequently any affordable operating trip contains an affordable graph walk. For the reverse direction the edge witnesses join literally at $p_i$, including their zero markers. This is the difference between a route label and a station the player can actually enter and leave.

### Prescribe the whole space without changing optimal travel

Add a service handle $z\in[0,1]$. Multiply all the chamber and marker constraints except their box bounds by $1-z$. Below 1 the operating space is unchanged. At 1 the entire box of handles and markers is allowed. This union retracts to the box at 1 by moving $z$ upward, so it is contractible.

Attach a copy of $W$ at the point $z=1,\ q=t=0$. Use nonnegative coordinates $y$ for all but one vertex of $W$, put the remaining weight at $1-\sum y\ge0$, and impose the usual vanishing products of forbidden weights. Require

$$
(1-z)\sum y=0,\qquad q_s\sum y=0,\qquad t_e\sum y=0
$$

for each coordinate. The copy joins the box at exactly the omitted vertex. Retraction of the collar and contraction of the box to that vertex leave $W$. The complete set is compact and described by polynomial equations and weak inequalities, so the [exact linkage transfer](#exact-visible-schedules-through-ideal-cables) applies.

Charge $z$ the vector $\sum_e a_e$ per unit and give the extra coordinates of $W$ any positive prices. A station-to-station trip reaching 1 and returning is dominated by any simple graph route. A trip staying below 1 can drop all service motion by setting $z=0$ without affecting the other coordinates. Thus every optimum stays at $z=0$. The chamber product proof gives the claimed price and topology. On repricing the graph choose the station, pulse and service weights by the same formulas. The polynomial constraints do not change.

### A torus, a point or a sphere

Use stations $A,B,C,D$ of four controls each. For each listed road use the target link at the first named station and the first label alone at the second. Any unused labels still belong to their station simplex. Put $b_i=(1/2,1/2)$ for every station.

| Roads | Vector per road | Target link per road |
|---|---:|---|
| $AC,CB$ | $(2,5)$ | Boundary of the triangle on labels 1, 2, 3 |
| $AD,DB$ | $(5,2)$ | A single vertex, label 1 |
| $AB$ | $(8,8)$ | Boundary of the tetrahedron on labels 1, 2, 3, 4 |

For $A$ to $B$ the three routes cost $(4,10),(10,4),(8,8)$. At prices $(1,0)$ the route through $C$ wins and contributes a torus. At $(0,1)$ the route through $D$ wins and contributes a point. Equal positive prices give both. The direct road is strictly worse than the average $(7,7)$ at every nonzero nonnegative linear price. Yet under a budget of **eight in each resource** only that direct road fits. It saturates both limits. Any additional charged movement would exceed the budget, so the space of all budget-feasible plays has type $S^2$. One can choose the whole space to be a circle in all three experiments.

In the operating mode count a registered position by its active chamber and its nonempty binary face, identifying only the shared full station positions. A legal single flip stays in one chamber, with its marker following continuously. For the three kinds of chamber the vertex counts are 38, 33 and 46. In each case there are 30 pure states, a lone pulse, a pulse with its chosen singleton, and one pulse state for each nonempty face of the starting link. The six repeated station occurrences give $2(38)+2(33)+46-6=182$ positions.

An independent in-memory shortest-path check on these 182 positions and 366 undirected flips gave 32,400 orders at $(1,0)$, 1,296 at $(0,1)$ and 33,696 at $(1,1)$. To reproduce it, generate the five downward-closed chambers, join equal full stations, and charge each flip eight times its scalar price to work in integers. Sum equal-distance arrivals in increasing distance order. The direct route alone has 432 optimal flip orders. The [gate count](../spaces/face_gate.md#one-gate-for-any-finite-complex) at the starting side gives 30, 6 and 72 choices respectively. Multiplying each by $3!$ at the other end and then multiplying along the chosen route gives the same counts. These are discrete checks. The continuous types use the preceding theorem.

## The half-height bound is sharp

Use four unit controls $a,b,x,y$, permitting every nonempty group except those containing both $a,b$. Consider the family of physical pose rules

$$
q_a q_b=0,\qquad
\max_s q_s=1\quad\text{or}\quad \min(q_x,q_y)\ge u,
\qquad 0<u\le1.
$$

Together with the unit box this is a compact polynomial model. With $P=\prod_s(1-q_s)$ the disjunction is equivalent to $P(q_x-u)\ge0$ and $P(q_y-u)\ge0$. It therefore has an exact ideal cabled realization.

Every detector threshold $0<t<u$ gives a nonempty legal support. A singleton must reach one. All registered states and legal full strokes agree with the unit board. Even the global and monotone-path homotopy comparisons work. Clip to zero and one across a positive interval ending at $t$, and use inclusion back from the unit model. The linear interpolation to the clipped pose keeps every old 1 and sends both members of an active partial pair toward 1, preserving the rule. It preserves monotone paths and fixes registered endpoints.

From $a$ alone to $b$ alone some instant has both endpoint handles at zero. At that instant one connector must reach one or both must reach $u$. For unit prices the minimum is therefore $2+2\min(1,2u)$, attained by raising the chosen support, exchanging the endpoints and lowering that support.

* If $u<1/2$, partial cooperation undercuts the reference minimum four.
* If $u=1/2$, all strictly positive weighted distances agree with the reference. The cost of using the pair equals the average of the costs of the two solo choices. Every other endpoint comparison has an overlap or a direct crossing and attains the endpoint bound.
* At this tie with equal connector prices the optimal space has **three** components instead of the reference two. Their peak pairs are $(1,0),(0,1),(1/2,1/2)$. The peak map is continuous and separates the choices. Each choice is connected. Before its peaks are attained $a$ must stay at one. Both peaks are held throughout the exchange until $b$ reaches one. The rise and fall can each be varied through monotone profiles with the endpoints fixed. Equivalently use the [fixed-length parametrization](../spaces/face_length.md#splitting-continuously-without-picking-a-pause-endpoint) and interpolate each stage at its fixed length.

Thus any proposed uniform detector bound below half the solo height admits both a cheaper-path counterexample and a distance-preserving topology counterexample. This proves sharpness for the stated sufficient hypotheses. Particular mechanisms may admit other certificates.

## A family of timing experiments

Let the graph have $R$ unoriented simple routes, including paths between every pair. Choose either of the matched [order-$k$ trades](../spaces/face_trade.md) independently for the first link on each route. Keep the other link a single vertex. Use a common station size $s$ equal to the trade's number of numbered labels. This gives $2^R$ labeled designs with the same global type, budget profiles and price-dependent sets of optimal routes.

In the **discrete** experiment price full registered flips so a road's two flips total its stated price. Observe all road-control slots, all labels at the singleton-link end and the exact slots of any $k$ specified labels at the trade end. Condition even on the identity of the chosen optimal route. These histograms agree across the designs. To see this, run from the trade end. The first road control must be added while a nonempty face $F$ of the target remains. Before advancing to the next road control or the opposite station, all those old labels must leave. Thus the first stage is the reversed one-gate experiment. Its count is

$$
\sum_{\varnothing\ne F\in L_\rho}|F|!(s-|F|)! .
$$

All interior handoffs are forced, and the other end has $(s-1)!$ completions independent of $F$. The trade preserves the required joint counts at each gate slot. Reversing all slots gives the other direction. The target's $k$th Betti number nevertheless changes. Pricing one route uniquely lets one read its chosen topology in isolation. These are tests on ordinal positions of visible flips. They give no equality of elapsed times or helper motions.

### Independent finite check

Run `python -B lab/test_universal_realization.py` for the [independent construction and price checks](../../lab/test_universal_realization.py). It computes the link and whole-board boundary ranks directly, uses doubled integer prices for exact ties and checks all 576 distances and counts.

Use a triangle graph. There are three single roads and three two-road simple routes. Give each station five labels. For each route orient from the lower number to the higher and use one of two graphs on local starting labels. The first has edges $14,23,15,35$ and the second $13,24,15,35$, with no triangles filled. Use the first finishing label as the other link. Attach a hollow triangle as $W$, identifying one of its vertices with the bypass.

An in-memory enumeration of the 64 choices found **27 switches and 336 states** each. Counts by occupancy one through six were $27,96,123,69,18,3$. Mod-two boundary elimination gave global Betti numbers $(1,1)$ and the selected link types $(1)$ or $(2,1)$ on all 384 individual links. Direct enumeration of the gate prefixes gave 168 orders and identical single-label joint slot histograms. Each route has $168\cdot24=4,032$ complete orders. The [independent replay](../../lab/test_universal_realization.py) checks the links, histograms and prices.

For each station pair price its direct road at 1, 2 or 3 and the other roads at one. Give every station switch unit cost per flip, each road copy half its road price and the bypass the sum of road prices per flip. Price the two remaining switches at one. Shortest-distance search on the full nonempty one-bit graph with equal-distance arrivals added gave the predicted answers for all 576 comparisons.

| Direct road price | Total price | Orders | Winning routes |
|---:|---:|---:|---|
| 1 | 11 | 4,032 | Direct |
| 2 | 12 | 8,064 | Both |
| 3 | 12 | 4,032 | Via the third vertex |

To distinguish the links by play, lower the other three starting labels and try raising the first road control while 1 and 3 remain. Only the second target allows that group. No special timing instrument is needed. This experiment asks whether the move is feasible. Pricing a blocked attempt and its withdrawal is a separate [active diagnosis problem](../observation/active_probe.md#interpretation-and-limits).

## Scope and related results

[Ziemiański, Proposition 5.6](https://arxiv.org/pdf/1502.04498#page=9) already realizes an arbitrary finite simplicial homotopy type as a directed path space. [King's linkage theorem](https://arxiv.org/pdf/math/9811138#page=3) supplies the exact algebraic realization used here. The [two-deck ball construction](realization.md) treats actual successive graph incidences, and [the all-pairs atlas](../spaces/face_atlas.md) can realize independently chosen missions using only station switches under its anchor hypotheses. This construction trades extra controls for arbitrary route-specific types under simultaneous repricing, resource budgets and an independent whole-space type. Historical priority is unestablished.

The private lanes encode complete routes. They cannot promise a player freedom to change the next edge at each intermediate graph vertex without extra cost. The second theorem permits that freedom and constrains the composite types. For compatibility maps between simultaneous groups see [the station cover construction](../spaces/atlas_cover.md#prescribing-the-maps-as-well-as-the-spaces). The [six-peg winding game](../words/rope_station.md#six-peg-atlas) realizes the three headline atlas types using moving strands, with 960 orders per pair. Agreement on these types alone gives no identification of its stroke counts with the switch board.

A directed adversary, persistent hidden orientation or a shared actuator with incompatible schedules requires its own [interface and strategy proof](../background/universal.md#what-a-map-has-to-prove). In [Crown Relay](../puzzles/solid_mission.md#one-circuit-or-two) a circuit through the same displayed stations may return with the retained heights exchanged. In [the rolling die](../puzzles/rolling_mission.md#why-swapping-two-tiles-costs-32-rolls) rearranging the same four tiles changes the minimum from 48 to 80 rolls when the final orientation must be restored. A printed junction alone cannot then supply a common landing for the next action. Keep the orientation in the state and handle any irreversible collection requirements separately.

Counting all physical effort would require charging the helpers. The results assume the specified kinematic constraints, including the explicit clearance conditions where used. No prototype or print validation follows from the homotopy and price calculations.
