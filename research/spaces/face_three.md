# Three stations and one revealing switch

Two puzzles have **377 visible states** each. Every rule restricted to any two stations agrees. Even watching every shortest transfer between stations cannot distinguish them. A six-flip experiment involving all three stations can.

## Play the experiment

Use three stations of four switches each. Station 1 turns on 1–4, station 2 turns on 5–8 and station 3 turns on 9–12. At a station all other switches are off. A move flips exactly one switch while staying in a legal nonempty state.

1. Start at station 1. Turn **1, 2, 3** off in order, leaving 4 on.
2. Turn **8** on and then **11** on. Both boards permit the resulting state $\{4,8,11\}$.
3. Try turning **12** on. Success identifies **Path**. A blocked move identifies **Triangle**. From the same three-switch state, turning **9** on works only on Triangle.

Those two four-switch selections are the **only** differences in the visible states. No state with three or fewer active switches distinguishes the boards. On an ideal slider mechanism the test asks whether some legal adjustment of the helpers allows the next visible stroke. Getting stuck with one particular helper setting would be inconclusive.

| Transfer | Minimum visible flips | Shortest flip orders on either board | Monotone path space up to homotopy |
|---|---:|---:|---|
| 1 to 2 | 8 | 2,304 | A point |
| 1 to 3 | 8 | 3,972 | Two points |
| 2 to 3 | 8 | 3,984 | A circle |

The entire configuration space of Path is contractible. Triangle has the homotopy type of a two-sphere and a three-sphere joined at one point. Both boards have 12, 66, 127, 107, 48, 15 and 2 states with respectively one through seven active switches.

## Exactly which global types work at three stations?

Use the [motion atlas](face_atlas.md) convention. Every switch belongs to one of three disjoint nonempty station groups $V_1,V_2,V_3$, each group is legal, and every two switches are compatible. Legal states are the nonempty faces of a finite complex $K$. The full configuration space is homeomorphic to $|K|$ in the visible cubical model. A mission prescribes the homotopy type of the space of all continuous monotone plays between two stations. The [pair slice](face_path_space.md) gives this type. A prescribed type must be nonempty and time reversal identifies both directions.

**Theorem.** A fixed global homotopy type $T$ permits **every** assignment of three nonempty finite simplicial mission types if and only if

$$
T\simeq\Sigma^2 |Q|
$$

for some nonempty finite simplicial complex $Q$. Here $\Sigma$ is unreduced suspension, obtained by coning the space from two different points. Station sizes may be chosen large enough for the prescribed data. In particular a point works, as does a sphere in any dimension at least two.

There is a stronger comparison. For any fixed mission list and any finite collection of such $Q$, one can use exactly the same switches and the same induced two-group complexes for all the resulting boards. Only faces involving **all three groups** need to vary. This preserves the actual visible path spaces on each pair. A monotone play cannot use a third-group coordinate whose two endpoints are zero. A shortest flip order cannot afford to turn such a coordinate on and off.

## Necessity from a single choice of missions

Prescribe contractible missions on all three pairs. Send a point of $|K|$ to its three group weight sums in a triangle $\Delta^2$. The preimage $X$ of its boundary is the union of the three two-group complexes $K_{ij}$. Each is contractible by the [pair suspension result](face_atlas_limits.md#what-the-pair-slices-force). Two such complexes meet in a pure station simplex.

The weight map $X\to\partial\Delta^2$ is a homotopy equivalence. To check this directly, collapse each of the three disjoint pure simplices to its own point. Each quotient pair remains contractible. Its edge between two chosen representative switches is now an interval between those points. This interval is a deformation retract of the quotient pair since both are contractible subcomplexes of finite CW type and the inclusion is a homotopy equivalence. The three retractions agree at the shared endpoints. The resulting perimeter maps homeomorphically to $\partial\Delta^2$. See [Hatcher, Proposition 0.17 and Corollary 0.20](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=24) for the quotient and retraction facts.

If there are no faces meeting all three groups, the whole space has type $S^1$. This type cannot work for **all** missions. The [loop bound](face_atlas_limits.md#a-sharp-loop-bound-without-prescribing-a-presentation) gives zero at three stations. Equivalently, demand three circle missions. An uncovered pair would inject a two-dimensional homology class, and an actual three-group triangle would instead kill the only possible fundamental-group generator. Neither outcome gives a circle.

There must therefore be some three-group face in the contractible-mission example. Let $N$ be its board's entire slice at weights $(1/3,1/3,1/3)$. After rescaling each group to sum one, $N$ is the union of products of three simplices indexed by legal supports meeting every group. It is nonempty and admits a finite triangulation.

The whole space is obtained by attaching $N\times\Delta^2$ to $X$ along $N\times\partial\Delta^2$. To see the attaching map, multiply the three normalized blocks of a slice point by the coordinates of the triangle point. In the interior the inverse is unique by groupwise normalization. On the boundary the zero-weight groups disappear and the result lies in $X$. The induced map from the glued space is a continuous bijection from a compact space to a Hausdorff space, hence a homeomorphism.

Now replace $X$ by its boundary triangle using the weight map. This preserves homotopy type because $X\subseteq |K|$ is a subcomplex inclusion, and pushing out a homotopy equivalence along it preserves the equivalence. One can use [Hatcher, Chapter 0, Exercise 27](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=29). The boundary attachment becomes projection to $\partial\Delta^2$. Write the triangle as a cone on its perimeter. At the center we retain only $N$, at the perimeter only the perimeter point, and between them both factors. This is precisely the join

$$
N*S^1\ \cong\ N*(S^0*S^0)\ \cong\ \Sigma^2N.
$$

Taking a triangulation of $N$ proves necessity. This part used one assignment to extract the space $N$ and universality to exclude the circle case.

## Sufficiency while keeping every two-group rule fixed

Start with the [standard atlas construction](face_atlas.md#inserting-an-individual-mission) on a filled triangle. Write $c_i$ for the distinguished switch in group $i$. Every pair $i<j$ puts its requested target in the row of a nonroot $x_i\in V_i$, using the same row for both targets starting at 1. Its cone uses the remaining root. Reserve $u\in V_1$ and $v\in V_2$ distinct from the roots and chosen rows. In pairs 13 and 23 the rows of $u,v$ therefore contain only the standard leaves outside the axes. It suffices to use equal size

$$
s\ \ge\ \max\left(3,\ |V(Q)|,\ 1+\max_{i<j}|V(L_{ij})|\right).
$$

For several $Q$ take the largest size needed. All additions below mean adding the given faces **and their subsets**.

### Prepare the two spare rows

Add the following two simplices, using $\Delta A$ to denote the simplex on the set $A$.

$$
\Delta(\{c_1,c_2,u\}\cup V_3),\qquad
\Delta(\{c_1,c_2,v\}\cup V_3).
$$

For $i=1,2$ let $r$ be $u,v$ respectively. On pair $i3$ this fills the prism $[c_i,r]\times\Delta V_3$ in the slice. After removing the old spare-row leaves, its intersection with the rest of the slice is precisely

$$
(\{c_i\}\times\Delta V_3)\ \cup\ ([c_i,r]\times\{c_3\}).
$$

The old leaves each contracted onto their attachment on the first axis. The new prism retracts onto the displayed union. Explicitly, write $a$ for the segment coordinate measured from $c_i$ and $b$ for the total weight outside $c_3$. Subtract $\min(a,b)$ from both, preserving the proportions outside $c_3$ and returning the removed weight to $c_3$. Use zero outside weights when $b=0$. Interpolating to this map gives a continuous deformation fixing the union. The target row, its bridge and all other leaves are unaffected. On pair 12 the restrictions of these new simplices are already in the base.

Call the prepared board $K_0$. Its entire space remains contractible. Each added simplex is a cone on the thickened pair from the remaining root. Faces outside the original axes and base still have nonroot switches from exactly two groups, so the [same free-face collapses](face_atlas.md#preserving-the-global-space) apply to the enlarged pair complexes. The board collapses to the filled root triangle.

### Add the global type

Place $Q$ on labels of $V_3$ with **$c_3$ one of its vertices**. Add

$$
D=\Delta\{u,v\}*Q,
$$

meaning all unions of subsets of $\{u,v\}$ with faces of $Q$. Both $u*Q$ and $v*Q$ already exist by the two prepared rows, and $\{u,v\}$ is a legal pair. Hence no induced two-group complex changes.

The intersection has a useful exact description

$$
K_0\cap D=(\partial\Delta\{u,v\}*Q)\ \cup\ \Delta\{u,v,c_3\}.
$$

Indeed the pair-12 cone supplies the triangle on $u,v,c_3$. No earlier face with both $u$ and $v$ can contain any other switch of $V_3$, since the other cones and the two added simplices each omit at least one of $u,v$. Within this intersection the edge $uv$ is free in that triangle. Collapsing them leaves the suspension of $Q$. Both $K_0$ and $D$ are contractible, and their union along this intersection therefore has type $\Sigma^2|Q|$ by the same gluing argument as for two groups. This proves sufficiency.

Using a vertex of $Q$ as $c_3$ matters. If the old triangle were absent from the intersection, the edge $uv$ could create an extra loop there. Reserving separate rows also matters. Filling a prism through a prescribed target row could connect components the mission was meant to keep apart.

## Build and check the 377-state pair

Use the [atlas generator](../../lab/face_atlas.py) with a single filled anchor triangle and group size four. Within a target the input numbers refer to successive nonroot labels of its second group. Give pair 12 the singleton 1, pair 13 the two isolated vertices 1 and 2, and pair 23 the three edges of the hollow triangle 123. The roots are $1,5,9$, the occupied target rows are $2,6$ and the spare labels are $u=4,v=8$.

The preparation above gives 371 nonempty faces. Put $Q$ on the labels 9–12. The Path edges are $9$–$10$, $10$–$11$, $11$–$12$. For Triangle replace the last edge by $9$–$11$ and keep 12 as an isolated vertex. Each choice adds three new triples containing $4,8$ and three four-switch faces containing $4,8$. The triple with 9 already exists. Only the four-switch face belonging to the exchanged edge changes.

The path is contractible. For Triangle the first suspension of a circle disjoint from a point consists of a sphere with one extra arc joining its poles. It has type $S^2\vee S^1$, so the second suspension has type $S^3\vee S^2$. This identifies the global spaces independently of the homology check.

Run the [repeatable check](../../lab/test_face_three.py) from the project root.

~~~console
python -B -m unittest lab.test_face_three
~~~

The test constructs both boards, compares every induced pair rule, enumerates the two differing states and counts shortest paths by breadth-first search on the full board. It computes cell boundaries over the field of two elements. The global Betti numbers are $(1)$ and $(1,0,1,1)$. It also reconstructs both legal families from minimal forbidden sets and replays each permitted six-flip experiment through the ideal translating compiler. Path uses 93 forbidden triples and seven four-sets. Triangle additionally needs a five-set because its three graph edges surround an unfilled triangle. The boards agree on the pair missions and occupancy counts, while their hidden implementations may look different.

The method also accepts the higher-order matched face lists in [the timing experiments](face_trade.md). Every added face has the form $\{u,v\}\cup F$ for $F$ in $Q$, apart from the common edge and the old triangle. Thus matching the size-by-size counts of faces containing any specified set of up to $k$ labels in $Q$ preserves the corresponding **state occupancy** counts on the full board. This last observation concerns states. It does not establish matching timing distributions for arbitrary three-group walks.
