# A torus of shortest routes through a single compulsory stop

Take two groups of three controls, $A$ and $B$, and a connector $z$. Allow every proper subset of $A\cup\{z\}$ and every proper subset of $B\cup\{z\}$. Always keep at least one control on. Start at $A$ and finish at $B$.

Every shortest continuous route in the cubical puzzle passes through the setting with only $z$ on. There are **144 shortest flip orders**, all connected by legal adjacent swaps. Yet the whole space of shortest continuous routes has the homotopy type of a **torus**. The approach and departure each contribute a circle. In the nominal translating mechanism the shortest total visible travel is **172 mm**. The connector can turn back after 14 mm of its 24 mm stroke.

The results below allow simultaneous motion, arbitrary pauses and positive weights on individual visible controls. Hidden motions are free. The proof derives the order of travel from optimality.

## A distance formula with a route space attached

Let $K$ be a finite simplicial complex. Its faces are the legal supports, closed under taking subsets. Let $G$ have the vertices and edges of $K$. Use the [unit cubical model](face_lift.md)

$$
X=\{x\in[0,1]^n:\max_i x_i=1,\quad \{i:x_i>0\}\in K\}.
$$

Fix nonempty endpoint faces $A,B$ and use their indicator vectors as endpoints. Give coordinate $i$ a weight $w_i>0$ and write $w(S)=\sum_{i\in S}w_i$. Charge a continuous path $\gamma:[0,1]\to X$ the weighted sum of its coordinate variations,

$$
\ell(\gamma)=\sum_i w_i\operatorname{Var}(\gamma_i).
$$

This is its length for the weighted $\ell^1$ metric. Taking a common refinement of the partitions used for the individual variations gives equality with the usual metric definition. Give the path space the uniform topology, including paths with pauses.

For disjoint endpoints a **connector list** $I=(v_1,\ldots,v_r)$ is the ordered interior of a simple graph path from some $a\in A$ to some $b\in B$, all interior vertices outside $A\cup B$. Count identical lists only once, even if several endpoint choices work. An allowed crossing edge gives the empty list. Put $\mu=\min_I w(I)$ and let $\mathcal I$ contain all lists attaining that value.

**Distance.** If $A\cap B\ne\varnothing$ the minimum is $w(A\triangle B)$. For disjoint endpoints it is

$$
L=w(A)+w(B)+2\mu.
$$

If there is no list, there is no path. For unit weights and graph distance $\delta$ between disjoint sets, $\mu=\delta-1$. The visible minimum agrees with the minimum cost of individual weighted flips.

**Topology.** When the endpoints overlap, the shortest path space is contractible. For disjoint endpoints with a crossing edge it has the [mixed slice](face_path_space.md#the-slice-theorem) homotopy type. In the remaining reachable case every minimizing list has $r\ge1$. Define the two restricted links

$$
L_A(v)=\{S\subseteq A:S\cup\{v\}\in K\},\qquad
L_B(v)=\{S\subseteq B:S\cup\{v\}\in K\}.
$$

The space of all shortest paths has homotopy type

$$
\boxed{\displaystyle
\coprod_{(v_1,\ldots,v_r)\in\mathcal I}
|L_A(v_1)|\times |L_B(v_r)|.}
$$

Here $|\,\cdot\,|$ denotes ordinary simplicial realization. Each list contributes a separate open and closed piece. Its product can itself be disconnected. The formula allows $v_1=v_r$ when there is a single connector, and allows different minimizing lists to have different numbers of entries.

## Why the connectors are forced

The endpoint changes alone cost $w(A\triangle B)$. For disjoint endpoints, the nonempty closed time sets $\{t:\gamma_i(t)=1\}$ form a finite cover of the interval. Their intersection graph is connected. Otherwise a partition of this cover into two disjoint nonempty closed unions would disconnect the interval. Two distinct labels meeting at a time give an edge of $G$. Follow this graph from the start group to the finish group, trimming to a simple path with interiors outside both groups. Each such interior coordinate has gone from 0 to 1 and must return to 0. This proves the bound.

To attain it, retain one starting member adjacent to the first connector, switch to the connector by adding it before deleting that member, and repeat along the graph path. Finish by filling out $B$. With overlap just delete the unneeded starting members before adding the missing final members. All these flips interpolate by legal straight strokes.

For equality on disjoint groups, every starting coordinate decreases monotonically and every finishing coordinate increases monotonically, with weak monotonicity throughout. The interior coordinates of the chosen minimizing list each rise monotonically to 1 and then descend monotonically to 0, possibly with a plateau. Indeed the variation before and after any time of value 1 is at least one on each side, so both bounds must be tight. Every other coordinate vanishes identically. This also proves that in the overlap and direct crossing cases every optimum is monotone in the endpoint directions, where [the earlier contraction and slice proofs](face_path_space.md) apply.

Place $A$ at level 0, $v_i$ at level $i$, and $B$ at level $r+1$. No edge between these active labels can skip a level. Such an edge would give a connector omitting at least one positively weighted interior vertex with no added cost. This includes shortcuts using a different starting or finishing member. Thus the same interior set cannot occur in two minimizing orders, since a traversal using all its vertices has only $r+1$ edges in which to advance $r+1$ levels. Distinct lists use different sets. At the peak of a coordinate present in only one set, paths from the two lists are separated by at least 1 in the uniform maximum-coordinate metric.

**Compulsory singletons.** The positive coordinates at any time occupy one level or two consecutive levels. Take the average of their levels with weights $\gamma_i(t)/\sum_j\gamma_j(t)$. This continuous function runs from 0 to $r+1$. Whenever it equals an internal integer $i$, all mass lies at level $i$. The sole active coordinate is then $v_i$, at height 1. Choose such times in increasing order by the intermediate value theorem.

These stops split the path into an initial transfer $A\to\{v_1\}$, transfers $\{v_i\}\to\{v_{i+1}\}$, and a final transfer $\{v_r\}\to B$. On each segment only the indicated coordinates can move. Each other interior coordinate has its peak at a different stop and is zero at the separating stop, so its one rise and fall exclude any movement on this segment. The endpoint coordinates obey the analogous monotonicity. Between consecutive singletons the new coordinate must reach 1 before the old one leaves 1. This fixes the entire geometric route there.

## Splitting continuously without picking a pause endpoint

Choosing a first arrival time at a singleton need not vary continuously. Instead fix the total length $L>0$ and use the length already traveled, $s_\gamma(t)$. It is continuous, nondecreasing and onto $[0,L]$. A path is constant on any interval where $s_\gamma$ is constant. Thus

$$
\gamma(t)=\bar\gamma(s_\gamma(t))
$$

for a unique unit-speed representative on $[0,L]$, which is 1-Lipschitz in the weighted metric. Each subinterval of the representative has length equal to its duration, by comparing partitions under the nondecreasing surjection.

Here the factorization is a homeomorphism onto the product of the unit-speed path space and the space $\mathcal S_L$ of all these schedules. To verify continuity, uniform convergence of paths implies lower semicontinuity of length on each of $[0,t]$ and $[t,1]$ by taking suprema over fixed partitions. Their sum is fixed, giving pointwise convergence of the schedules. Monotonicity and continuity of the limit upgrade this to uniform convergence by partitioning its range into small increments. For two paths choose a time at each requested length on the first and use the Lipschitz bound on the second to get

$$
\|\bar\gamma-\bar\eta\|_\infty
\le \|\gamma-\eta\|_\infty+\|s_\gamma-s_\eta\|_\infty.
$$

Composition is continuous in the other direction. The schedule space is convex. This is the fixed-length version of the natural parametrization idea in [Raussen, *Trace spaces in a pre-cubical complex*, Propositions 2.15–2.16](https://vbn.aau.dk/ws/portalfiles/portal/15013329/R-2008-11.pdf#page=10).

For a fixed list the first segment has length $w(A)+w_{v_1}$, the intervening lengths are $w_{v_i}+w_{v_{i+1}}$, and the last is $w_{v_r}+w(B)$. Therefore the cuts are at fixed length coordinates. Restriction and concatenation give an actual homeomorphism of that list's path space with

$$
\mathcal S_L\times
\{\text{unit-speed optima from } A\text{ to }\{v_1\}\}
\times
\{\text{unit-speed optima from }\{v_r\}\text{ to } B\}.
$$

All intervening unit-speed transfers are unique. The outer factors can put their schedules back without changing homotopy type. Each outer transfer is monotone with a singleton endpoint. Its mixed slice is exactly the corresponding restricted link, since half the weight is at the singleton and the other half ranges over compatible members of the group. This proves the product formula. With unit weights, taking path components recovers the [adjacent-swap classification](face_swaps.md).

## Physical travel in the translating bank

Consider the nominal [face compiler](face_lift.md) with its nonempty test, negative tests for forbidden groups, fresh chain helpers for long lists, and [triangular translating plates](../universal/triangle_selector.md). The registered visible endpoint heights are 0 and 24 mm. Score $\sum_i w_i\operatorname{Var}(q_i)$ on **visible bars only**. Allow unrestricted continuous helper and plate motion, and legal contact without penetration. No condition requires an intermediate visible peak to reach a detent.

**Physical minimum.** Overlapping endpoints cost $24w(A\triangle B)$. For disjoint groups the answer in weighted millimeters is

$$
\boxed{24\bigl(w(A)+w(B)\bigr)+28\mu.}
$$

The optimal physical path space has the same homotopy type as the optimal unit path space above, including with any prescribed legal helper positions at the endpoints. The statement about the ideal hardware is homotopy equivalence. The exact schedule product and compulsory visible singleton poses were proved in the unit model.

### The lower bound and the possible peak heights

At every plate at least one barycentric weight is at least $1/3$. Its literal must have truth height at least 14 mm. Thus some input is genuinely high ($q\ge14$ for a positive literal) or genuinely low ($q\le10$ for a negative one). In a split long list, if no original literal passes, the first plate forces the first helper high. Then its negative occurrence cannot pass, forcing the next helper high, and so on until the last plate fails. Consequently some visible bar is at least 14, and each forbidden group has some member at most 10. In particular $\{i:q_i>10\}$ is legal.

The finite closed time cover by $\{t:q_i(t)\ge14\}$ now gives the same graph argument as before. Each required interior bar costs at least $2\cdot14w_i$. At equality it peaks at exactly 14 with a single monotone rise and fall. All unused bars stay at zero, and endpoint bars travel monotonically between their prescribed heights or stay fixed. These are necessary conditions even with simultaneous motion.

### Attainment and preservation of optimal paths

It is important to check both directions. An arbitrary homotopy of configuration spaces could increase travel.

1. **Hidden splits.** Use the [explicit split maps](face_path_space.md#each-hidden-split) to pass between $X$ and the expanded cubical space $Y$ of visible and helper bits. In either direction and throughout both homotopies, each visible coordinate is transformed by a nondecreasing scalar function fixing 0 and 1. This preserves monotone endpoint changes, full single peaks and unused zeros. Hence it preserves the minimizing list and unit length on optimal paths. Projection of any path in $Y$ gives a path in $X$.
2. **From $Y$ to actual plates.** Write $F(t)=\operatorname{clamp}(3t-1,0,1)$. Give a visible bar outside $A\cup B$ scale $c_i=14$ and every other bar, including every helper, scale $c_i=24$. Map $x\in Y$ to $q_i=c_i F(x_i)$. On each plate use weights proportional to $\max(0,v_j-2/3)$ where $v_j$ is its signed truth value at $x$. At least one literal is pinned true, so the denominator is positive. Every positive weight for a positive literal puts its bar at $c_i\ge14$. For a negative literal it puts its bar at 0. Thus the pose is feasible even at the reduced stroke. This map takes an optimal unit path lifted through the splits to a path attaining the physical bound.
3. **From the plates to $Y$.** Set $r_i(q)=\operatorname{clamp}(q_i-11.5,0,1)$ in millimeters. A plate weight at least $1/3$ forces a literal that becomes pinned true, so $r$ lands in $Y$. On any physical optimum the necessary profiles proved above map to the same endpoint changes and interior list with full unit peaks. Projection to $X$ therefore has exactly optimal length.
4. **Homotopies on the optimal spaces.** On $Y$ interpolate each coordinate from $x_i$ to $r_i(c_iF(x_i))$. Fixed endpoints remain fixed, so the interpolation stays inside the original minimal cube. On the physical side interpolate from $q_i$ to $c_iF(r_i(q))$ at fixed plates. Every exposed literal, meaning one with plate weight above $1/4$, starts and ends with truth height at least 14, hence stays safe. Then move each plate to its target at fixed bars inside the convex feasible region. The scalar interpolations are nondecreasing functions of the old coordinate. On visible endpoint bars they fix 0 and 24. On the other visible bars they fix 0 and 14, the only extreme values needed on an optimum. In unit coordinates they fix 0 and 1. Thus no visible peak or endpoint travel is altered during either homotopy. All maps act continuously on paths by pointwise application.
5. **Endpoint helpers.** These arguments first allow free helper settings. The same maps and homotopies restrict over either fixed registered visible endpoint, since all nonzero bars there have scale 24. Thus each endpoint fiber is contractible. To prescribe its helper positions, use the [endpoint contraction argument](face_path_space.md#translating-selectors-and-fixed-endpoints) to prepend and append motions confined to the endpoint fibers. These have zero visible travel. Trimming them with endpoints free, or shrinking the backtracks with endpoints fixed, also has zero additional visible cost.

In particular, merely counting threshold reports does not determine travel. An intermediate bar reaching 14 and a bar reaching 24 can make identical reports. Charging helpers, imposing mandatory full detents, forbidding contact or adding speed restrictions would require another analysis.

### A sharp boundary for the abstract contact rule

Here vary only the **truth thresholds** in the ideal inequalities. Assume all other guide and clearance conditions still hold and the allowed plate inequalities remain the same. This is a conditional mathematical model. Extending a physical tip can cause a collision with a carrier or a different part. The nominal solid dimensions have not been validated for these changes.

Suppose each bar, including each helper, has positive condition $q_i\ge h_i$ and negative condition $q_i\le l_i$ at all its occurrences, with $0\le l_i<h_i\le24$. The same proof gives the disjoint-endpoint minimum

$$
24\bigl(w(A)+w(B)\bigr)+2\min_I\sum_{i\in I}w_i h_i.
$$

Indeed the high sets at $h_i$ cover time, and a forced high always excludes a low on the same bar. Use $c_i=h_i$ on visible bars outside the endpoints and replace $r_i$ by $\operatorname{clamp}((q_i-l_i)/(h_i-l_i),0,1)$. The rest of the homotopies are unchanged. The product formula uses the lists minimizing **interior prices $w_i h_i$**. Unequal thresholds can therefore change which topology wins.

For a common truth-height threshold $T$ the two bounds are $h_i=T$ and $l_i=24-T$. The separated case covers $12<T\le24$. At $0\le T\le12$ the conclusion changes sharply. Every pair of registered legal endpoints, even in different graph components, can be joined for $24w(A\triangle B)$, and its optimal path space is contractible.

To see this, fix any two legal full endpoint poses. Move all helpers and all visible bars differing at the endpoints linearly toward height 12, keeping the remaining visible bars and all plates still. Do this from each end. Both signs of each moved bar are true at 12, so every initially exposed condition remains satisfied along each segment. The two segments reach identical bar heights. Slide the plates between their two positions in the resulting convex fiber and reverse the second segment. Visible motion attains the endpoint lower bound.

Every optimum must therefore keep the shared coordinates fixed and the differing bars monotone. For a contraction, apply the same motion toward 12 by fraction $s$ pointwise to an optimal path. Prepend and append the corresponding fractions of the two endpoint segments to restore the prescribed endpoints. Adding constant end pauses initially is a time reparametrization. Throughout, differing bars remain monotone across all three segments. At $s=1$ the outer motions are fixed and the middle has constant bars. Its plate path contracts by linear interpolation to the prescribed straight join. Endpoint fibers are also contractible by moving helpers to 12 and then contracting the convex plate fiber, so allowing free helper endpoints gives the same answer.

## The torus and a price that changes the topology

In the opening example the visible complex consists of two tetrahedron boundaries sharing only $z$. Its whole space has the type of two spheres joined at one point. The only minimizing list is $(z)$. At both ends the restricted link is a triangle boundary. Hence the space of optima has type $S^1\times S^1$. On approach either one or two old controls must go off before $z$ is added. Each case gives $3!$ orders. Reverse this on departure, for $(2\cdot3!)^2=144$. The unit distance is 8 and the nominal physical travel is $6\cdot24+2\cdot14=172$ mm.

Now add two controls $u,v$ and only the edges of a second route $a_1,u,v,b_1$, where $a_1\in A$ and $b_1\in B$. Give $z$ weight $s>0$ and all others weight 1. The second route has no freedom at its two attachments, so its product of links is a point. It has four shortest orders within that list, from the two possible orders for removing the other members of $A$ and adding the other members of $B$.

| Price of $z$ | Minimizing lists | Weighted shortest flip orders | Homotopy type of optima |
|---|---|---:|---|
| $0<s<2$ | $(z)$ | 144 | Torus |
| $s=2$ | $(z)$ and $(u,v)$ | 148 | Torus and a separate point |
| $s>2$ | $(u,v)$ | 4 | Point |

The two lengths are $6+2\min(s,2)$ in the unit model and $144+28\min(s,2)$ in weighted millimeters. An independent finite check enumerated the 27 legal nonempty masks of the original puzzle and 32 after adding the second route. On the one-bit neighbor graph, shortest-distance relaxation with counts at prices $1,2,3$ returned respectively $(8,144),(10,148),(10,4)$ for the enlarged puzzle. This checks the discrete costs and counts. The continuous and mechanical conclusions use the arguments above.

## Independent checks on the nominal mechanism

The [physical travel tests](../../lab/test_face_length.py) use the generated contacts on the height grid $\{0,10,14,24\}$ including helper bars for all 114 labeled four-vertex complexes. They also check a weighted branch switch and a swept lift of the seven-control example. On that lift a peak of $14-1/64$ mm is blocked. The peaks $14$, $14+1/64$ and $24$ give respectively $172$, $172+1/32$ and $192$ mm of visible travel. Run `python -B -m unittest lab.test_face_length` from the project root. These are numerical and geometric checks on the nominal design. They do not certify the entire continuous path space, changed hardware or a fabricated assembly.
