# Exact tracks without extra pockets

Two connected solids can enforce an **exact thickening** of any finite rational segment drawing in relative displacement space. Applied to the [shared plate](lane_plate.md), this removes the ambiguity about unintended components and loops. The whole configuration space has the homotopy type of its transition graph. At every budget for the clipped horizontal meter, each component of the space of plays between seats is contractible.

For example, take two readings and one command exchanging them. The graph is a four-edge circle. A forward and a backward loop of the plate both exchange the readings, but the two plays cannot deform into each other. From reading one to reading two, the first two components appear together at cost 52. Two more appear at 156, for three turns in either direction.

The inverse question has a long history. [Caine](https://cdn.aaai.org/Symposia/Fall/1992/FS-92-03/FS92-03-021.pdf) investigates designing shapes from motion constraints. [Joskowicz](https://cdn.aaai.org/AAAI/1987/AAAI87-109.pdf) analyzes relative motions through contact pairs. The specific claim below concerns a pair of connected polyhedral solids and every displacement in a bounded working box. Historical priority is unverified.

## Realizing a closed or open thickening

Use fixed orientations, independent bounded translation boxes, and the sup norm. Write $d$ for first translation minus second translation and $C=[-1,1]^3$. For a nonempty finite union $T=\bigcup_i S_i$ of closed rational segments, including points, set

$$P_\epsilon=\bigcup_i (S_i+\epsilon C).$$

For all sufficiently small rational $\epsilon>0$ we can make the feasible displacements in the guide boxes **exactly** $P_\epsilon$ if touching is allowed and interiors must be disjoint. The same bodies give exactly $\operatorname{int} P_\epsilon$ if any contact is forbidden. The interior is taken in displacement space before applying the guide restrictions. We can impose a separate such condition against each of finitely many other bodies simultaneously.

The [rod construction](relative_rods.md) blocks the exterior using tip contacts, permitting a gap between its inner and outer guarantees. Here the tip shape and the direction of each attachment are chosen together. The translation obstacle calculation is the usual one in [Lozano-Pérez, Spatial Planning](https://lis.csail.mit.edu/pubs/tlp/spatial-planning.pdf). The new task in this argument is to connect all the tips without spoiling any boundary point. The [dimension theorem](track_dimension.md) gives a uniform bound on the number of fields for small thicknesses, covers zero clearance and explains why two dimensions fail for some tracks.

### Exterior patches

Choose a closed rational box $D$ containing all possible relative displacements in its interior. For each segment, including a degenerate one, use a fixed finite list of rational normals $w$ of one-norm one so that

$$S_i+\epsilon C=\{q:w\cdot q\le h_i(w)+\epsilon\ \text{for all listed }w\},
\qquad h_i(w)=\max_{s\in S_i} w\cdot s.$$

Use both signs of the coordinate normals and both signs of each nonzero cross product of the segment direction with coordinate directions, normalized as above. These suffice because a facet of the sum of the generating segments is parallel to at least two independent generators. The list is independent of $\epsilon$.

Cover $D$ by finitely many overlapping open rational cubes of diameter $\epsilon$, for instance from a grid of pitch $\epsilon/2$. Use only cubes meeting $D$. In each cube pick one listed normal $w_i$ per segment and intersect the open cube with **all** the strict inequalities

$$w_i\cdot q>h_i(w_i)+\epsilon.$$

Run over every such choice. Keep the closures $Q$ of the nonempty intersections. Each is a full-dimensional bounded rational polytope. Replacing all strict inequalities by weak ones gives exactly the closure, by interpolation toward any strict solution. Every exterior point in $D$ lies in the **interior** of some $Q$, including points on a grid plane. Each $Q$ misses $\operatorname{int}P_\epsilon$ since its defining open set misses $P_\epsilon$.

### A direction for a whole patch

For all sufficiently small $\epsilon$, each patch admits a rational vector $e$ with nonzero horizontal projection such that

$$Q+[0,\infty)e\quad\text{misses }\operatorname{int}P_\epsilon.$$

Otherwise take bad patches $Q_j$ with $\epsilon_j\to0$. Passing to a subsequence, the selected normals are fixed and the patches shrink to a point $c$, by boundedness and their vanishing diameters. For every segment containing $c$, the chosen strict solution $q_j$ satisfies $w_i\cdot(q_j-c)>\epsilon_j$. Thus the open cone given by $w_i\cdot e>0$ for all these incident segments is nonempty. With no incident segments the cone is all of space.

For each nonincident segment choose a plane containing it and $c$. Inside the cone choose a rational direction parallel to none of these planes and with nonzero horizontal projection. The ray from $c$ misses each nonincident segment, with positive distance by compactness of the segment and closedness of the ray. The entire sets $Q_j+[0,\infty)e$ therefore miss the thickened nonincident segments for all sufficiently large $j$. For the incident segments, translating any point of $Q_j$ by a **positive** multiple of $e$ makes the selected inequality strict. At zero translation we already have the closure guarantee. This contradicts badness.

The construction is effective without estimating how small is sufficient. Try decreasing dyadic radii and dovetail rational direction searches at them. For a candidate direction use linear feasibility with strict inequalities to exclude any intersection of the swept patch with the interior of each thickened segment. This test suffices because the swept patch is the closure of its interior, and the union of the individual interiors is dense in $P_\epsilon$. If the swept patch met $\operatorname{int}P_\epsilon$, its own interior would meet that open set and hence one of the individual interiors. For finitely many track drawings use a common radius passing all the tests.

### Joining the contacts

Normalize the horizontal sup norm of each $e$ to one. There is no restriction on its vertical sign. Take $B\ge1$ rational larger than the sup norms of all patch points and both bodies' possible translations. In a separate field per patch put the following two solids at a common field origin:

$$A=-Q/2-[0,10B]e,\qquad A'=Q/2+[0,10B]e.$$

The set of contact or overlap displacements is $A'-A=Q+[0,20B]e$, by convexity. In fact $A=-A'$, so interior overlap is precisely the interior of this displacement obstacle, as seen by taking the two opposite points $\pm d/2$. That interior misses **all** of $P_\epsilon$, since $P_\epsilon$ is the closure of its interior. The obstacle interiors cover the exterior in $D$ by construction. Their finitely many closed obstacles also contain every boundary point of $P_\epsilon$ in the interior of $D$, by approaching through exterior points. This establishes both contact conventions before attachment.

For each pair use the last part of each rod, with parameter in $[9B,10B]$, as the attachment. Choose a common

$$H>10B\max_e |e_z|+10B.$$

Join the terminal part of $A$ by its convex hull with its own vertical projection on $z=-H$. Join the terminal part of $A'$ similarly to $z=H$. In one signed horizontal coordinate the direction has component one. In that coordinate the first attachment lies below $-8B$ and the opposing rod lies above $-B/2$. The second attachment lies above $8B$ and the first rod below $B/2$. Even after translation these clearances are positive. This is why a ray pointing downward is harmless.

Use backings of thickness $2B$ centered on the two chosen planes. Their vertical separation from all opposing features follows from the choice of $H$. Space field origins $100B$ apart along the first horizontal axis. Every rod and joining piece stays within $11B$ horizontally of its own origin before translation. Let the lower backing span all fields and each upper backing span its own consecutive group of fields, with $20B$ horizontal margins. Keep groups disjoint, giving any empty group a blank field. This connects each side through positive-volume overlaps and prevents contacts between different fields or different upper bodies.

## Exact topology of the shared plate

Use the [dimensions and tracks](lane_plate.md#drawing-the-tracks) with the above exact contacts for a common $\epsilon<1/8$. For clarity take at least one follower. Denote the configuration space by $M$. Each follower sees the relative point $(x,y-p,z)$, using its own $p,z$. The graph $G$ has a left vertex for each tuple of readings and a right vertex per command and output tuple in its image. Its active and return edges are both parameterized from left to right. The meter is variation of

$$h(x)=\min(L-1,\max(1,x)).$$

The [lane separation argument](lane_plate.md#why-unplanned-motion-cannot-cheat) applies. On $\epsilon<x<L-\epsilon$ the spine and connectors cannot be witnesses. There is a unique common lane $b$ and a unique strand per follower. They specify an edge. On each active lane the componentwise choices give a legal input and output, and on each return lane the componentwise outputs have legal preimages. Distinct lanes require disjoint bands

$$I_b=[bS-4n-1-\epsilon,\ bS+4n+1+\epsilon].$$

In a single band the profiles at equal $x$ separate by at least four, while the relative error at the actual $x$ is at most $2\epsilon$ by the unit Lipschitz bound. Hence the edge is locally constant there.

For $x\le\epsilon$ all relative points belong to the thickened left spines for a unique input tuple. Indeed if the witness is a strand, its first two units are straight and its endpoint lies in that spine. Similarly for $x\ge L-\epsilon$ all points belong to the thickened right connectors for a unique command and output tuple. On either side the region with fixed vertex labels is convex, since these thickened segments are convex and the relative maps are linear.

### Maps in both directions

Map $s:G\to M$ by canonical play. The left vertex uses the home seat and the right vertex uses the return end of its connector. On each edge spend the first quarter going along the left spine to the chosen lane and then to $x=\epsilon$. Use the middle half for the canonical strand at linear speed to $x=L-\epsilon$. Spend the last quarter finishing the strand and going along the right connector to its seat. Followers have $p=0$ during both transverse motions, with the appropriate constant reading. Give $G$ the height $h\circ s$, using the horizontal coordinate of the plate.

Define $r:M\to G$ as follows. In the middle region choose the point of the identified edge with the same $x$ in its middle half. For each band choose a continuous weight $w_b(y)$ equal to one on $I_b$ and fading linearly to zero over one extra unit at either end. Their positive supports are disjoint. Write $\rho(u)=\min(1,\max(0,u/\epsilon))$.

* At the left end, start at the input vertex. If an incident edge has $w_b(y)>0$, go a fraction $\rho(x)w_b(y)$ of the way along its first quarter.
* At the right end, start at the output vertex. If an incident edge has $w_b(y)>0$, go a fraction $\rho(L-x)w_b(y)$ backward along its last quarter.

There is at most one incident edge in any given lane, by the partial injection hypothesis. As a weight vanishes the image returns to the vertex. At either seam every limit from the middle has the correct vertex label and weight one in the limiting lane. Hence the map is continuous, even when some end positions have no continuation.

### Why straight interpolation is safe

Linearly interpolate every configuration to $sr$ of that configuration, using the original joint coordinates. The guides are convex. In the middle, each thickened segment witnessing a relative point also contains the chosen canonical point. Indeed a witness at $x'$ has $|x'-x|\le\epsilon$, and the canonical profile at $x$ differs from that witness by at most $\epsilon$ even if a bend intervenes. The two points therefore belong to one convex thickened segment for that follower. At either end the two joint configurations belong to the same convex vertex region. In particular the connector interpolation uses only its own command, regardless of the actual offsets of the different followers.

The proof also works if touching is forbidden. In the middle, a small open ball around each starting relative point is covered by the finitely many thickened segments containing it, since the other closed segments have positive distance. Each of the covering segments also contains the chosen target. Interpolating the whole ball toward that target keeps a smaller open ball at every intermediate point. The target itself is on the exact drawing. In the open caps $x<\epsilon$ and $x>L-\epsilon$ a sufficiently small such ball lies in the single thickened spine or connector by the straight endpoint argument. At a seam a strictly feasible configuration is approachable from the middle by varying $x$ alone, so its target is the canonical strand point there. That target belongs to every witnessing thickened segment, including the end segment, and the ball argument applies again.

This homotopy fixes the seats and preserves clipped height pointwise. Indeed $x$ is unchanged in the middle and the caps stay in their constant-height regions. The composite $rs$ on each graph edge merely changes its timing with fixed endpoints. Interpolate linearly between that edge parameter and the original one. This preserves height as well, since the middle half is unchanged and both outer quarters have constant height. Thus the maps are homotopy inverses with these extra constraints.

## The topology of every budget

Apply these maps and homotopies pointwise to paths on $[0,1]$ between fixed seats, with the uniform topology. Since the time interval is compact they induce continuous maps on path spaces. They preserve the entire clipped height history, hence restrict to homotopy equivalences at **every** upper bound on its variation.

Lift the graph paths to its covering tree from a fixed starting lift. The endpoint lift labels the reduced walk, retaining parallel edges and deleting immediate reversals. [Path and homotopy lifting](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=70) give continuity of the lift as a function of the path, for example by lifting the evaluation map on path space times the time interval. Endpoint lifts are discrete. Treat each tree edge as length one for interpolation, retaining the lifted clipped height for the cost.

For fixed endpoint lifts, replace the prefix $[0,t]$ of a lifted play by the constant-speed geodesic to its previous position at $t$, leaving the suffix unchanged. Vary $t$ from zero to one. This is continuous by continuous dependence of tree geodesics on endpoints, including at zero since a short initial prefix stays uniformly close to the start. Every path visits any ordered finite list of points of its joining geodesic in order, by separation in the tree. Thus the new prefix never costs more variation, even with flat parts of the height. At one all plays have become the same geodesic.

Consequently a reduced walk with $j$ edges gives exactly one contractible component as soon as the budget reaches $j(L-2)$, and none before. Inclusion at a larger budget retains the same labels. This also works with no budget cap. In particular there are no extra configuration components, extra loops or hidden play components in this model.

The topology assertions use exact nominal geometry, ideal translation guides and no forces. The safe tracks have positive clearance. Arbitrary shape perturbations need not preserve the exact boundary or the topology. This proof does not supply tolerances for that stronger requirement, a bound making the many contact fields economical, assembly instructions or a physical trial.
