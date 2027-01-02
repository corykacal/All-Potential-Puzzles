# Why nested roofs cannot give just one sphere

[Roof gates](roof_gates.md) give infinitely many independent spheres of solutions with a single travel meter. Can extra shelves, passages and holes cut that number down to one?

**No, as long as each room only widens with height and the rooms charge their peaks independently.** In the precise class below the whole solution space is contractible or has a reduced integral homology group of infinite rank. Even the image on reduced homology between two budgets has rank zero or countably infinite in each degree. Each individual solution component is contractible or has infinite rank in some positive degree.

## A theorem about filtered forests

Take finitely many rooted forests, each with countably many cells and bounded depth. A vertex $v$ has birth price $b_v\ge0$. Each nonroot has an edge $e_v$ to its parent $p(v)$ at price $d_v$, with
$$
b_{p(v)}\le b_v<d_v .
$$
Keep the product cells whose prices sum to at most $B\ge0$. Call this cubical complex $Z_B$. Use CW topologies. Finite products agree with ordinary products here by [Hatcher, Theorem A.6](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=533).

**Theorem.** The integral homology of all $Z_B$ splits simultaneously into the intervals below. Whenever $Z_B$ is nonempty and has zero reduced integral homology, it contracts.

Choose one vertex per factor. Set $u=\sum b_v$ and let $J$ index the chosen nonroots, with lengths $\ell_j=d_v-b_v$.

* If $J$ is empty, include a permanent generator in degree zero from $u$.
* Otherwise choose $i\in J$ of least length, breaking ties by factor index. For each $S\subseteq J\setminus\{i\}$ include one generator in degree $|S|$ with interval
$$
[w_S,w_S+\ell_i),\qquad w_S=u+\sum_{j\in S}\ell_j .
$$

For the proof, take each root vertex as a basis element. For every nonroot take $e_v$ and its boundary $[v]-[p(v)]$, orienting toward $v$. Both changes of basis preserve all price bounds since the parent costs no more and the ancestry is finite. In the product basis for the chosen tuple, let $c_S$ use edges in $S$ and degree-zero elements elsewhere. For $i\notin S$ replace $c_S$ by the signed boundary of $c_{S\cup\{i\}}$ with leading coefficient one. Each correction replaces a direction $j$ by $i$, never increasing price. The corrections use unchanged basis elements. This splits the chains into individual pairs with the stated prices, extending the [grid calculation](roof_persistence.md#a-basis-compatible-with-every-budget).

**Why acyclicity suffices here.** Tag an actual cell by its tuple of vertices, tagging an edge $e_v$ by $v$. For a fixed tag, actual cells are indexed by the same subsets and prices as the basis above. Match each cell indexed by $S$ without $i$ to the cell with $i$ added if both are present. Unmatched cells correspond exactly to the live intervals. All-root tuples give unmatched vertices.

In any component without positive-dimensional unmatched cells, collapse each pair in decreasing order of total tag depth and then decreasing $|S|$. Its lower cell is free. A different immediate coface either uses an edge to a child, giving greater tag depth, or adds another direction at the same tag, already removed with its partner. Pairs tied at a step can collapse simultaneously. Their closures meet only in faces fixed by these elementary collapses, and continuity follows cellwise on the CW product with the time interval. Bounded depth gives finitely many steps. Only vertices remain, hence just one point by connectedness. This proves the theorem since a nonempty acyclic $Z_B$ is connected with no positive-dimensional unmatched cells.

The filtered product occurs in [Gakhar and Perea, Definition 3.12](https://arxiv.org/pdf/1910.05656#page=17), with field coefficients and finiteness conditions for barcode formulas. [Milićević](https://arxiv.org/pdf/2604.20004#page=30) treats filtered cellular chains over a field for a wider class of product filtrations. The basis above is integral and works even with infinitely many generators at the same price.

## The homotopy type at each budget

**Each path component of the filtered forest product is homotopy equivalent to a wedge of spheres.** The wedge can be empty. The splitting at one budget need not respect inclusion maps, which is why the preceding basis calculation is useful.

Attach tags in increasing order of total depth. At an affordable tuple the descending directions form the complex
$$
K=\{S\subseteq J:\sum_{j\in S}\ell_j\le B-u\}.
$$
Write each parent edge as $[0,1]$ from child to parent. The block for this tuple consists of points whose positive coordinates form a face of $K$. Its intersection with earlier blocks is the frontier $\max t_j=1$. For $K$ with vertices the block is a cone on this frontier, which is homeomorphic to $|K|$ by dividing coordinates by their sum. If no direction fits, the block is a new point.

The attaching map of the whole nonempty frontier is nullhomotopic in the earlier blocks. First increase coordinate $i$ of least length to one. Unless it was already one, a coordinate $j\ne i$ is at its parent, saving at least $\ell_j\ge\ell_i$ compared with the full price of the starting face. This pays even for adding direction $i$. Then decrease every other coordinate to zero. With $i$ fixed at its parent this costs at most the starting face price. A coordinate stays at its parent throughout each step, hence the homotopy stays at lower depth and ends at a single point.

By homotopy invariance of cone attachment the contribution is the unreduced suspension of $|K|$ wedged at that point. The star of $i$ in $K$ is contractible. Every face outside this star is maximal and has its entire boundary in the star, since dropping any member pays for adding $i$. Collapsing the star gives one sphere per such face $S$, of dimension $|S|-1$. After suspension these are exactly the positive-dimensional contributions counted above. Distinct tags at equal depth intersect only at earlier depths. Their maps can be homotoped simultaneously by the CW gluing property, moving attaching points within each component to a chosen basepoint. There are finitely many depths.

## Why a merger repeats

Forests alone allow finite spheres. Take two ordinary intervals with vertex prices zero and edge price one. At budget one their product contributes just the boundary square, a single circle. The obstruction comes from how winding classes merge.

For one factor take a finite sequence of countable torsion-free groups with homomorphisms
$$
G_0\longrightarrow G_1\longrightarrow\cdots\longrightarrow G_m
$$
and strictly increasing prices $0=h_0<\cdots<h_m$. Make one vertex per element at level zero. At each step make a new vertex for each element without a predecessor. Where several representatives merge, keep a representative of earliest birth and join every other one directly to it by an edge priced at the merger. Break ties arbitrarily. Parent edges lead to representatives that die strictly later or survive forever. This gives the forests above. At every level each group element labels one contractible component.

Fix a merger into $g\in G_j$ under $f:G_{j-1}\to G_j$. The predecessors represented by vertices born by level $k<j$ form
$$
f^{-1}(g)\cap H_k,\qquad H_k=\operatorname{im}(G_k\to G_{j-1}).
$$
This is empty or a coset of $\ker f\cap H_k$. The sets are nested. A nonempty coset is a singleton or infinite by torsion-freeness. Subtracting an earlier nonempty coset from a strictly larger one leaves infinitely many elements. Indeed, the earlier coset is either a singleton or has an entire disjoint translate inside the larger one. Only the first nonempty birth class can therefore be a singleton, and its sole member would survive. Every losing vertex has infinitely many siblings with the same birth and death prices.

For terminal roots the same argument uses the nested images in $G_m$. After setting aside the identity root born at zero, every remaining root price occurs infinitely often. Hence every interval in the product theorem except the distinguished permanent degree-zero summand repeats countably infinitely often. The result applies equally to images of inclusion maps since an interval contributes to the image exactly when alive at both budgets.

**Even within one component.** Unless the component contracts, it contains a positive-dimensional unmatched cell $S$ at some tag. The missing cube on $S\cup\{i\}$ has its entire boundary present since removing any direction saves at least $\ell_i$. Replacing the vertex in coordinate $i$ by any same-price sibling gives more such boundaries. They share the parent face, so all belong to the same component.

These spheres give independent integral homology classes. For any finite selection restrict each coordinate tree to the selected vertices and their ancestors. This is a retraction on the product of the relevant rooted trees, by sending each omitted branch to its first retained ancestor. It respects the budget since it never increases price. In the restricted product, each selected boundary has its own facet fixing coordinate $i$ at the chosen child. That facet has no affordable coface. There are no further children at the fixed vertices of the tag, and an edge to a parent would add at least $\ell_i$. Evaluation on the facet thus detects just that sphere, up to sign, even after returning to the unrestricted space. The same argument applies in each degree with a positive-dimensional unmatched cell, so every sphere dimension occurring in a component occurs there countably infinitely often.

## From nested planar regions to forests

In each factor let $A_0\subseteq\cdots\subseteq A_m$ be compact finite planar polyhedra with a fixed path between marked points $a,b$ already in $A_0$. Let $P_j$ be all continuous paths from $a$ to $b$ in $A_j$ on $[0,1]$ with the uniform topology. A path costs the first level price at which it exists. Impose a single upper bound on the sum across factors.

The fixed reference path identifies components with $G_j=\pi_1(A_j,a)$ compatibly with all inclusions. The relevant planar component retracts to a finite graph by removing triangles along exposed edges. Its group is free and every component of $P_j$ is contractible, by lifting to the universal cover. Components are open. For instance sufficiently close paths are homotopic relative to their ends by interpolating in a retracting neighborhood of the polyhedron.

Map each forest vertex to a representative path at its birth and each edge to a homotopy within the merger level. This gives a single map respecting all levels. It is a homotopy equivalence at each level by the component description.

The product map also gives an equivalence at every sum bound. To justify the gluing, triangulate all levels together and subdivide once so each earlier level is a full subcomplex. The inclusions $P_{j-1}\subseteq P_j$ are closed cofibrations. In fact, take the minimum along a path of the total barycentric mass on earlier vertices. When this minimum exceeds $1/3$, normalize onto those vertices pointwise. Interpolate to the normalization with a cutoff increasing from zero at minimum $1/3$ to one at $2/3$. This fixes earlier paths and both endpoints and gives neighborhood deformation retract data.

Induct on the number of factors. Write $D(C)$ for the preceding factors at total budget $C$, empty for $C<0$. Add the last factor's blocks $D(B-h_j)\times P_j$ in increasing order of $j$. After the first, the intersection with the previous union is exactly $D(B-h_j)\times P_{j-1}$. Its inclusion into the new block is a cofibration. The forest side has the same description using subcomplexes. These are finite closed pushouts, so the [gluing lemma for homotopy equivalences, Lemma 6.9](https://web.math.ku.dk/~imadsen/Notes_for_Categories_and_Topology.pdf#page=66) proves the induction. The maps commute with increasing budgets.

## Physical scope

Use the [shaft and bridge layout](roof_gates.md#building-the-rooms) for $n$ rooms with the same fixed endpoints and closed contact. In each local square $[-4,4]^2$, take the nested regions above, with the two closed squares of side two centered at $a=(-3,0)$ and $b=(3,0)$ contained in $A_0$. At height $z\ge0$ permit the largest level with $h_j\le z$, up through $h_m+1$. Use shaft depth $D>12B_{\max}$ and cap total vertical variation at $2nD+2B$ for $0\le B\le B_{\max}$. Reversal and waiting are unrestricted.

The [continuous cuts](roof_gates.md#cutting-arbitrary-plays-without-discontinuous-first-hits) apply unchanged after squeezing the shafts. In a room squeeze each shaft footprint to its center within the side-two square, changing local square radius $r\le1$ to $\max(0,2r-1)$. Fix the rest. On the bottom bridge collapse the two shaft footprints to their centers and interpolate linearly between them along the bridge axis. These horizontal homotopies preserve the seams. The marked room projection must reach the first height admitting its entire planar path by nesting. The variation lower bound thus pays twice each such price above the baseline.

For the continuous lift use a common subdivision as above, marking $a,b$ as vertices. Write $\alpha_v$ for barycentric coordinates and $h(v)$ for vertex birth heights. For $0<\epsilon<1/3$ compress a point by normalizing the weights $(\alpha_v-\epsilon)_+$. At most three weights occur. Define
$$
e=\max_v h(v)\min(1,\alpha_v/\epsilon).
$$
The compressed point is legal at height $e$ since each retained vertex has appeared by then. The original point needs at least $e$ since every level is full. Compression fixes both endpoints, where $e=0$, and interpolates inside every level containing the original point.

Use the [roof lift and inverse homotopies](roof_gates.md#why-the-maps-are-inverses-up-to-homotopy) with this compression. The minimum of the running maxima of $e$ from both ends dominates $e$, costs $2\max e$ and joins zero heights. In the inverse homotopy first compress horizontally at unchanged height, then interpolate to that profile. Allowed heights above a compressed point form an interval. The old core already rose from zero to at least $\max e$ and returned, so convexity of variation keeps the cost within the cap. This transfers the forest theorem to the whole affordable path space.

The point model works for the stated polyhedra. For levels made of finite unions of full-dimensional closed axis-aligned rectangles, the [grid expansion argument](../universal/universal_axes.md#a-sharp-cutoff-and-physical-examples) also gives a positive-volume box translating at fixed orientation. The obstruction leaves open nonnested rooms, other ways of coupling passages and arbitrary one-meter housings. This is a mathematical proof without a Lean verification or hardware trial.
