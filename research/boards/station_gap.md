# When five stations are necessary even without a single essential loop

Take the [seven-switch board Two](../spaces/atlas_cover.md#the-four-attempt-puzzle). Its whole configuration space is a two-sphere with a three-cell attached by degree two. Three stations work with its particular missions. If the designer wants **every** choice of mission types while retaining that global type, exactly **four** stations are needed. Change the whole space to $S^2\times S^2$ and the answer rises to **five**. Both have trivial fundamental group.

More generally, any product of $r\ge1$ spheres each of dimension at least two costs exactly $2r+1$ stations, regardless of the dimensions. Complex projective $r$-space has the same cost. The two results come from a lower bound using products of cohomology classes and a construction that allows several cells to use the same set of station labels.

## Model and results

Use the [face atlas](../spaces/face_atlas_limits.md#what-is-being-minimized). A legal nonempty set of on-switches can lose any switch while remaining nonempty. Adding a switch requires the resulting set to be legal. Every pair works. The switches partition into stations, each legal in full. A mission goes from exactly one station to another by minimizing total visible travel, so each coordinate moves monotonically. We observe the homotopy type of its space of continuous solutions and the type $T$ of the whole configuration space. The latter allows arbitrary legal detours. Only the number of stations is charged.

Write $a(T)$ for the least number of stations permitting **every** assignment of nonempty finite simplicial homotopy types to the unordered pairs. The rule set and station sizes can depend on the assignment. Let $\operatorname{cat}(T)$ be the least number of open sets covering $T$ with each inclusion nullhomotopic, so a point has category one.

**Station bounds.** For every connected finite simplicial type,

$$
a(T)\ \ge\ \max\{3,2\operatorname{cat}(T)-1\}.
$$

If $T$ has a simply connected finite simplicial model of dimension $d$, then

$$
a(T)\ \le\ \max\{3,d+1\}.
$$

Thus for $d=2r\ge2$, a nonzero cup product of $r$ positive-degree classes over a field gives equality at $2r+1$ under the same simple connectivity hypothesis. Examples include $\mathbb{CP}^r$ by its cohomology ring and finite triangulation, and every simply connected closed triangulated four-manifold with nonzero second Betti number by Poincaré duality.

**Exact low-dimensional rule.** For simply connected finite types of simplicial dimension at most three, the answer is four if $H_2(T;\mathbb Z)$ has torsion and three otherwise.

**Exact product rule.** For any finite list of nonempty finite complexes $Q_i$, put $T=\prod_i\Sigma^2 Q_i$ and define

$$
r=\max_{k}\#\{i:\widetilde H_*(Q_i;k)\ne 0\},
\qquad k\in\{\mathbb Q,\mathbb F_2,\mathbb F_3,\mathbb F_5,\ldots\}
$$

using the rationals and all prime fields. Then

$$
a(T)=\max\{3,2r+1\}.
$$

For example let $Q_n$ be the mapping cone of a degree-$n$ circle map, with a finite triangulation. The product of the three double suspensions for $n=6,10,15$ costs five stations. Every pair shares a prime, yet no prime works for all three. Replacing 15 by 14 raises the cost to seven. This counts how many factors one field detects at once.

## Lower bound by pairing stations

Request point missions everywhere. Each induced two-station board is contractible by the [pair suspension formula](../spaces/face_atlas_limits.md#what-the-pair-slices-force). A single station is a simplex. Partition the $m$ labels into pairs and possibly one singleton. For each part take the open subset of $|K|$ with positive total weight in that part. It retracts onto its induced board by normalizing the weights there and interpolating linearly. These $\lceil m/2\rceil$ contractible open sets cover. Category is homotopy invariant, giving $m\ge2\operatorname{cat}(T)-1$. Two stations alone force the whole type to vary with the sole mission.

A nonzero product of $r$ positive-degree classes requires category at least $r+1$. Otherwise lift each factor relative to one member of a categorical open cover, repeating members if needed. Their relative cup product lies in cohomology relative to the whole space and vanishes. Compare [Govc, Marzantowicz and Pavešić, §3](https://arxiv.org/pdf/1710.03333#page=8). Their Corollary 3.6 gives covering type at least $(r+1)^2$ for $\mathbb{CP}^r$. The linear station count is possible because higher intersections of station regions may have many components.

For the product rule, choose a maximizing field and a nonzero positive-degree cohomology class from each detected double suspension. Their pulled-back product is nonzero by the field Künneth formula. This proves all the claimed lower bounds except for dimension-three torsion.

## Turning a diagram into arbitrary missions

On the $m\ge3$ labels use a space $D_F$ for each nonempty label set $F$, with restriction maps to nonempty subsets composing exactly. We use finite complexes with simplicial maps preserving the barycenter of every cell in its image, or products and unions of cells whose maps are coordinate projections, identifications of copies and collapses to marked vertices. Assume the spaces are points at singleton and pair sets, and nonempty everywhere. Form the space

$$
B(D)=\left(\coprod_{F}D_F\times\Delta^F\right)\big/\sim
$$

using restrictions on simplex boundaries. Then $a(B(D))\le m$.

Indeed, replace each edge point by its requested mission complex with marked vertex, keeping all old maps via the old points. Assign each edge to a triangle containing it. At a chosen vertex of that triangle's space wedge on the mission complex. Restrict its copy identically to its assigned edge and constantly to the other edges. Higher spaces map into the old triangle spaces. Composition still holds. Each added block retracts away by the [free-side argument](../spaces/atlas_prior.md#an-abstract-construction-without-switches), which fixes the entire old space. In particular that argument only requires a point of attachment in the triangle space.

For precision, use posets of nonempty cells with face inclusions, sending cells to their images. On products the barycenter of a cell maps to the barycenter of its image, so barycentric subdivisions realize the same restrictions. Subdividing the simplex factors of $B(D)$ gives the chain model of the homotopy colimit. [Thomason's theorem](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/homotopy-colimits-in-the-category-of-small-categories/32ACB453B263410CE1643E682D7DE335) identifies its type with the order complex of the Grothendieck construction. The [cover transfer](../spaces/atlas_cover.md#prescribing-the-maps-as-well-as-the-spaces) gives a face board of that type with the prescribed slices. This step enforces every-switch-pair compatibility.

## Giving colors to a simplicial set

A finite simplicial set allows repeated cells and collapsed faces. Finite here means finitely many nondegenerate simplices. Give the station labels a total order. Set $D_F=X_{|F|-1}$, a discrete set of **all** simplices of that dimension in $X$, including degeneracies. Restriction deletes positions outside the smaller label set. Write $B_m(X)$ for the resulting $B(D)$. There is a natural map $B_m(X)\to |X|$ which forgets the colors.

**Lemma.** This map is a homotopy equivalence whenever $\dim X<m$.

First let $X=\Delta[k]$ with $k<m$. A cell is a nonempty subset of colors and a weakly increasing assignment of values $0,\ldots,k$ to those colors. For $k=0$ this is a simplex. For $k>0$ begin with the cone whose apex gives the last color value $k$, over all cells omitting the last color. This already includes all those omitted-color cells. Add one cone for each possible last value $j<k$. Its intersection with the previous union is exactly its base $B_{m-1}(\Delta[j])$, contractible by induction since $j<m-1$. Each such gluing preserves contractibility.

Now attach the nondegenerate simplices in dimension order, as in the [skeletal filtration](https://kerodon.net/tag/0010). Both constructions preserve these pushouts. For $B_m$ this follows directly from the disjoint-union and boundary formula, with the sets of simplices formed levelwise. Boundary inclusions on the standard simplex side give subcomplex inclusions after either construction. The homotopy gluing lemma, applied inductively to the old space, the boundary and the new simplex, proves the claim. In particular, every finite **1-reduced** simplicial set with just one vertex and no nondegenerate edges supplies point singleton and edge spaces, and its constant simplices ensure all higher spaces are nonempty.

## Why simple connectivity suffices

Here is an explicit reduction to the preceding lemma. Start with an ordered simply connected finite simplicial complex $T$ of dimension $d\ge2$. Collapse the whole one-skeleton $G$ to the basepoint in simplicial sets. The quotient $Y$ is 1-reduced. The exact sequence of the pair gives

$$
0\longrightarrow H_2(T)\longrightarrow H_2(Y)
 \xrightarrow{\delta} H_1(G)\longrightarrow0
$$

over the integers, with an isomorphism from $T$ to $Y$ in higher homology. For a spanning-tree cycle basis of $G$, fill each basis cycle by an integral triangle chain in $T$, possible since $H_1(T)=0$. Each chain projects to a sum of spherical triangles in $Y$. Its class maps under $\delta$ to the specified basis cycle.

Kill exactly these lifts by three-cells. To do it within finite 1-reduced simplicial sets, use tetrahedra as follows. The symbol $0$ is the degenerate triangle. Each list gives faces in order, with alternating boundary signs.

* To create $c=a+b$ adjoin a fresh spherical triangle $c$ and a tetrahedron $(a,c,b,0)$.
* To create $c=-a$ use $(a,0,c,0)$.
* To kill a completed sum $c$ use a tetrahedron $(c,0,0,0)$.

All edge restrictions agree. Each creation is an elementary homotopy expansion since the new triangle occurs once and the tetrahedron retracts onto its other three faces relative to them. This remains true with the old faces identified. The final killing cells attach along classes independent in $H_2(Y)$ and complementary to the image from $T$. Equivalently, after first making all sums, the boundary from the relative group of the killing cells injects onto that complement. The composite from $T$ to the resulting space induces an integral homology isomorphism in every degree. Both spaces are simply connected, so it is a homotopy equivalence by [Hatcher, Corollary 4.33](https://pi.math.cornell.edu/~hatcher/AT/AT-doublepage.pdf#page=188). This gives dimension at most $\max\{d,3\}$, proving the upper bound for $d\ge3$.

To finish the small dimensions, the two-skeleton of this model is a wedge of two-spheres. Its attaching maps of three-cells are determined by the integer boundary matrix by Hurewicz. Unimodular changes of the source and target bases are realized by homotopy equivalences of wedges of spheres, so taking Smith normal form preserves the homotopy type of the mapping cone. With torsion-free $H_2$ all nonzero diagonal entries are units. What remains is a wedge of two- and three-spheres, allowing a point. This is a double suspension, hence costs three by the [three-station theorem](../spaces/face_three.md#exactly-which-global-types-work-at-three-stations). A double suspension has free $H_2$ by the suspension isomorphism, excluding torsion at three stations. Two-dimensional complexes have free $H_2$, and lower-dimensional simply connected types are contractible. This completes the exact low-dimensional rule.

## Products of double suspensions with arbitrary dimensions

Choose a vertex in each $Q_i$. Write $X_i=S^2\wedge Q_i$, of the required type since collapsing a based meridian in an unreduced suspension preserves homotopy type. Let $W_j$ be the subspace of the product in which at most $j$ entries are away from the basepoint. Passing from $W_{j-1}$ to $W_j$ has quotient the wedge over $j$-element sets $A$ of $\bigwedge_{i\in A} X_i$. When $j>r$ every such smash has zero reduced homology over every prime field and the rationals by Künneth. For finite complexes this implies integral acyclicity. The inclusions therefore preserve integral homology. All the $W_j$ are simply connected, by gluing the coordinate products along connected intersections. Thus $W_r\simeq T$. If $r=0$ a point suffices.

Assume $r\ge1$, put $m=2r+1$ and take $S=\Delta[2]/\partial\Delta[2]$. A nonbase simplex of $S$ on $F$ is a weakly increasing word onto $0,1,2$. At $F$ allow at most $r$ active factors. Each active factor $i$ carries such a word and a point of $Q_i$, becoming inactive at its basepoint. Thus $D_F$ is the union of coordinate products of at most $r$ factors, each factor a wedge of copies of $Q_i$ indexed by words. Restriction deletes letters, deactivating a factor if its word ceases to be onto. At singletons and pairs there are no possible words. This is a finite diagram of the required kind.

To verify its total space, build it by increasing numbers of allowed active factors. For each new set $A$ attach

$$
B_m(S^A)\times\prod_{i\in A}Q_i,
$$

where $S^A$ is the simplicial-set product. Attach along the union of the subspaces where some sphere coordinate is base or some $Q_i$ coordinate is base, forgetting the inactive factors there. This is exactly the word construction by the quotient formula. The ordinary $W_r$ uses the identical gluing with $|S^A|$ in place of $B_m(S^A)$ by [realization of finite products](https://kerodon.net/tag/013C).

A nondegenerate simplex of $S^A$ has at most $2|A|$ steps, since each adjacent pair must change in some word and each word changes twice. Thus the color lemma applies. It applies also to the simplicial subset where at least one coordinate is base. Products with the $Q_i$ and unions along subcomplexes preserve these comparisons. The attaching subspace therefore maps by a homotopy equivalence too. Induction by gluing gives $B(D)\simeq W_r$, proving the product rule.

## Ordered and unordered spheres

There is a direct recipe for $\mathbb{CP}^r$. With $2r+1$ colors take the sphere words above with no labels from $Q_i$, or equivalently $Q_i=S^0$. Replace the ordered tuple of $r$ words by its **multiset**, including inactive entries. Restriction deletes letters and takes the resulting multiset. This is precisely the diagram of $S^{\times r}/\mathfrak S_r$, where $S^{\times r}$ here denotes the simplicial-set product of $r$ copies of $S=\Delta[2]/\partial\Delta[2]$. The dimension is still at most $2r$ since degeneracies remain degeneracies under the quotient. Realization preserves quotients and finite products. An unordered list of $r$ points on $S^2=\mathbb{CP}^1$ gives a degree-$r$ homogeneous binary form up to scale by multiplying its linear factors. This continuous map is bijective by unique factorization over $\mathbb C$ and is a homeomorphism by compactness. The power of the degree-two generator in dimension $2r$ gives the lower bound, as used by [Govc, Marzantowicz and Pavešić, Corollary 3.6](https://arxiv.org/pdf/1710.03333#page=11).

For comparison, $S^2\times S^2$ and $S^2\vee S^2\vee S^4$ have the same integral homology groups. The wedge costs three by double suspension, while the product costs five. Compare the [gate construction](../spaces/gate_transport.md), where a cup product distinguishes spaces of optimal motions. Here the product lives in the **whole** configuration space and raises the cost of allowing arbitrary optimal motion types on every pair.

## Finite checks and scope

Run `python -B lab/test_station_gap.py` for the [independent chain calculations](../../lab/test_station_gap.py). The five-color model of $S^2\times S^2$ has cell counts $(5,10,40,80,49)$, giving 710 switches via the unmodified point-mission cover transfer. With four, five and six colors the mod-two Betti lists are respectively $(1,0,2,5)$, $(1,0,2,0,1)$ and $(1,0,2,0,1,0)$. Four fails even at the level of homology for this recipe.

At five colors the two triangle cocycles recording which word is active have mod-two cup matrix with zeros on the diagonal and ones off it. The test uses the Alexander–Whitney formula and an explicit cycle. For three sphere factors at seven colors it checks all 27 ordered triple products against a cycle. The six and ninety ordinary shuffle terms need correction in these colored models. For each shuffle include every choice of replacing whole words by the basepoint, counting multiplicities modulo two. Colored degenerate faces still count as cells, so discarding them early can give a nonzero boundary.

Unordering the two sphere coordinates at five colors gives counts $(5,10,30,50,28)$, hence 455 switches by the same transfer. The test independently computes Betti numbers $(1,0,1,0,1)$ and verifies that the triangle cochain counting active words modulo two is closed with nonzero cup square. The change of diagram thus registers in the ring calculations as well as the cell counts.

For earlier low-dimensional constructions with a unique edge per pair see [Basak and Spreer on simple crystallizations](https://arxiv.org/abs/1407.0752). Those results include explicit models of $\mathbb{CP}^2$, $S^2\times S^2$ and K3. Here the cost concerns independent arbitrary pair missions, and the colored models need only preserve homotopy type. No priority claim, minimum switch count, Lean verification or physical validation is implied. The general gap between category and dimension remains open here when cup products are short.
