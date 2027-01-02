# A single loose body reading a closed orientable surface or a projective plane

**Theorem.** A single connected polyhedral mover in a connected fixed polyhedral enclosure suffices for every closed connected orientable PL surface, including the sphere, and for the real projective plane. On the entire strict collision-free component of setup there is a continuous semialgebraic reading with a semialgebraic section and a strong deformation onto the section preserving the reading. Every continuous path has an exact-time lift between **any** prescribed hidden endpoint poses. The lifts can be chosen continuously in the path and the two endpoints. Every lift deforms to that choice at unchanged endpoints and reading. One mover is minimal since zero movers have only one pose.

There is a second application. Every compact connected orientable PL surface with nonempty boundary admits the [relative simultaneous lifting theorem](section_extension.md#sphere-directions-give-the-matching-extension) for compact metric parameter spaces of covering dimension zero using just one polyhedral mover. This includes infinite families with prescribed solutions on a closed subset of the parameters. Here the physical reading has a section but can retain hidden winding.

The assembled body can translate and rotate freely, without guides or permitted contact. Reversing a movement resets it. Goals and costs on the timed reading transfer. Hidden motion has no speed or accuracy bound. The reading uses the whole pose. The proof uses a very large, finite lever arm and sufficiently small positive trim. It gives no practical size or error budget.

This addresses [the earlier body-count question](surface_min.md). The [translation-only shell obstruction](../universal/track_dimension.md#a-sharp-threshold) concerns the set of relative translations of connected solids at a fixed orientation. Here two distant points of one body report different displacements as it rotates. Also the visible path is an input. Choosing that path continuously from its endpoints alone is the distinct [motion planning problem of Farber](https://arxiv.org/abs/math/0111197).

## The limiting pose diagram

Take a closed rational square with $g$ disjoint smaller open squares removed, their closures disjoint and strictly inside. Call this planar region $P$. Use a rational PL collar of its boundary with coordinate $t\in[0,1]$ inward. Set $h=t$ there and $h=1$ elsewhere in $P$. One may use narrow concentric square rings triangulated between corresponding sides.

The position coordinates are a translation $q=(x,y,d)$ and a scaled rotation vector $\omega\in\mathbb R^3$. A cluster of contacts at station $s$ will see the limiting displacement
$$L_s=q+\omega\times s.$$
This is the familiar [rigid-body velocity field](https://hades.mech.northwestern.edu/images/d/d7/MR-temporary.pdf#page=85). The proof below transfers the topology of a strict clearance region from this linear model to actual rigid motions.

Use stations $0,e_z,e_x$. Write $u=x+\omega_y$, $v=y-\omega_x$, $w=y+\omega_z$. Together with $q$ these are six independent coordinates. Impose

* at $0$, $(x,y)\in P$ and $d=h(x,y)$,
* at $e_z$, either $d=|u|,\ v=0$ or $d=\max(|u|,|v|)$,
* at $e_x$, $w=0$, its second displacement coordinate.

Choose the same version of the middle test throughout one device. For the first version write $a=u$ and retain $v=0$. For the second write $a=(u,v)$. Dropping $d$ and the fixed zero coordinates gives the core
$$
M_k=\{(p,a):p\in P,\ \|a\|_\infty=h(p)\},\qquad a\in\mathbb R^k,\quad k=1,2.
$$
Choose a compact pose box $D$ in $(q,\omega)$ coordinates with this entire compact solution set in its interior.

For $k=1$ the core doubles the planar region along its boundary. Opposite orientations on the two copies make the double orientable. Its Euler characteristic $2(1-g)$ gives genus $g$. For $k=2$ it is the circle construction of the [section theorem](section_links.md#physical-composition). In either case it is a closed PL manifold. Away from the zero set this follows from the local product with a cubical sphere, or directly by using its facet charts. At the zero set the equation in collar coordinates is $t=\|a\|_\infty$.

**The interior of a regular neighborhood of this core in the six pose coordinates is a product with an open box.** Extend $h$ to a PL function on the plane. Subtracting the extension from $d$ straightens that coordinate to zero on the core. In the remaining $(p,a)$ space the core bounds the region $\|a\|_\infty\le h(p)$ over $P$. It is a PL manifold boundary on both sides. Near $\partial P$ extend the square collar a little beyond $t=0$ and use the graph just given. At positive height the local charts of the boundary of a cube work, or translate each active signed coordinate by $h(p)$ after fixing its sign, leaving the boundary of an orthant. Thus a PL collar on each side gives a compact bicollar. Use the [PL collar theorem](https://www.maths.gla.ac.uk/~mpowell/rushing_topological%20embeddings.pdf#page=171) in a large ambient box. Multiply the bicollar by closed intervals in the dropped coordinates. It collapses onto the core, so by [regular neighborhood uniqueness](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hudson.pdf#page=62) its interior gives the required product.

## From a graph of heights to connected solids

We need only three kinds of displacement tests in bounded working boxes. Use sufficiently large rational boxes with every $L_s(D)$ strictly inside. For each station describe the exterior of its test by finitely many full-dimensional closed convex patches $Q$ whose **interiors** cover the exterior. Each patch has a rational outward escape direction $b$ so that sweeping $Q$ along $b$ never puts a permitted displacement in the interior of the sweep.

For a graph $d=h(p)$ on $P$, take a rational Lipschitz constant $C$ in sup norm for a PL extension. For every triangle $T$ of linearity in $P$ use the upper patch
$$
\{(p,d):\exists p'\in T,\ d\ge h(p')+C\|p-p'\|_\infty\}
$$
and the lower patch with $d\le h(p')-C\|p-p'\|_\infty$. These are convex polyhedra by linear elimination. Strict height violations lie in their interiors even on triangle seams, by taking $p'=p$ and using the strict slack. Use the directions $\pm e_z$ respectively. Over the complement of $P$ use the four outer half-spaces and the hole squares, all extruded vertically, taking closures and escaping vertically. Clip patches in a larger box. The same height recipe works for either middle test, using $|u|$ on a large rectangle in $(u,v)$ plus the separate equality $v=0$ for the first version. Each scalar equality needs just the two opposing closed half-boxes, swept in directions strictly into the corresponding half-spaces.

Use $e_y$ as physical vertical. All escape directions can have a nonzero horizontal component, by adding a horizontal component for the scalar equalities when needed. In separate fields use the [opposed rod construction](../universal/exact_rods.md#joining-the-contacts), with fixed rod $C_i=Q_i/2+[0,10B]b_i$ and moving rod $-C_i$, using unit horizontal sup norm of $b_i$. The closed displacement obstacle is $2C_i$. At zero trim its interiors exclude exactly the required union over fields. Consequently, in the linear model the contact-allowed set in $D$ is exactly the core above.

Place each group of fields in a finite horizontal row around its station center $Rs$, where $R$ will be large. Use a single lower moving backing for **all** groups and a common upper stationary backing, joining each rod at its terminal end as in the cited construction. Choose the spacing unit $B$ larger than the patch radii and several times the largest $\|L_s\|_\infty$ on $D$, including $s$ in the whole horizontal rectangle spanning the stations. The backing levels $\pm H$ can then be fixed as in that construction. In each group all field offsets and local rod sizes are independent of $R$. For sufficiently large $R$ distinct groups are far apart. Both backings are rectangular slabs extending across all groups with the stated margins. Close a large box around the moving assembly with its top joined to the fixed backing. The side and bottom walls can be arbitrarily far away. All joins have positive-volume overlaps. A small asymmetric feature under the lower slab can distinguish body orientations.

For the real rotations specified below, the displacement of every point of the moving assembly throughout $D$ is bounded by $B$ for all large $R$. Indeed the point divided by $R$ is uniformly within $O(1/R)$ of the station rectangle. Thus all backing, terminal and cross-field separations used in the rod construction still hold. Only opposing rods of the same field can collide. Shrink each rod homothetically by factor $1-e$ about an interior point, using opposite centers on opposite rods. Keep the attachments and backings unchanged. For small $e>0$ the joins survive and no new contacts with these other pieces appear.

## Why a large finite lever works

Uniform approximation of displacements alone would be insufficient. Thin unwanted passages can change the entire answer. We prove stability at a fixed positive trim by controlling a collar of the limiting collision boundary.

For field $i$ write $C_i=c_i+K_i$ with $0$ interior to the convex polytope $K_i$. Let $a_i$ be its field offset from the station center. Its actual moving orientation is
$$
U_R=(I+[\omega]_\times/(2R))(I-[\omega]_\times/(2R))^{-1},
\qquad [\omega]_\times z=\omega\times z.
$$
This gives an injective semialgebraic pose chart with the usual translation $q$. The displacement of its field origin is
$$d_{i,R}=q+(U_R-I)(Rs_i+a_i).$$
Uniformly on $D$, $U_R$ tends to $I$ and $d_{i,R}$ tends to $L_{s_i}$ in $C^1$, by the rational formula. Use subscript $\infty$ for these limits.

The closed collision condition for this pair is exactly
$$
d_{i,R}-(I+U_R)c_i\in(1-e)(K_i+U_R K_i).
$$
For a unit vector $n$ let $h_i(n)=\max_{z\in K_i} n\cdot z$. In pose coordinates $\xi=(q,\omega)$ put
$$
f_{i,n,R}(\xi)=1-\frac{n\cdot(d_{i,R}-(I+U_R)c_i)}
 {h_i(n)+h_i(U_R^T n)},\qquad
F_R=\max(0,\max_i\min_{\|n\|=1} f_{i,n,R}).
$$
Denominators are uniformly positive. By supporting half-spaces the strictly legal region is $F_R<e$. All these functions are continuous semialgebraic. The limiting $F_\infty$ is PL since the inner minima there need only the finitely many facet normals of $2K_i$. It vanishes exactly on the core. Moreover the differences $f_{i,n,R}-f_{i,n,\infty}$ have sup norm **and Lipschitz constant** $O(1/R)$ on $D$, uniformly in $i,n$. For the denominator use the radius bound on $K_i$ as a Lipschitz constant of its support function and $\operatorname{Lip}(U_R)=O(1/R)$. No differentiability of the maximizing feature is needed.

Triangulate $D$ compatibly with $F_\infty$ and all the individual limiting field minima. Choose a fixed $e>0$ smaller than every positive vertex value, the minimum on $\partial D$, and the join allowance. As in the [clearance argument](surface_min.md#extracting-controls-from-the-clearance), $\{F_\infty\le e\}$ is a PL regular neighborhood of the core and the strict sublevel is its interior.

Here are explicit straight crossing segments for a thin collar of level $e$. For a point on this level, normalize its weights separately on the zero vertices and on the positive vertices of its carrier, giving $z$ and $p$. Throughout a small common interval about $e$ use
$$
\xi(s)=z+\frac{s}{F_\infty(p)}(p-z).
$$
The normalization and its inverse agree on faces, with $F_\infty(\xi(s))=s$. This parametrizes the whole band by the level and $s$. The segment velocities are continuous and uniformly bounded.

On some smaller common band and for all sufficiently large $R$, every such segment satisfies
$$
F_R(\xi(s_2))-F_R(\xi(s_1))\ge (s_2-s_1)/2\qquad(s_2>s_1).
$$
Otherwise take violating pairs in bands shrinking to $e$ with $R\to\infty$. Choose a maximizing field $i$ at $s_1$ (the value is positive) and a minimizing normal $n$ **for that same field** at $s_2$. The left side is bounded below by the corresponding difference of $f_{i,n,R}$. Pass to a subsequence with fixed field, converging normal, and converging level point. In the limit the field attains $F_\infty$ at that point and the normal attains the field minimum. Along the limiting segment near $e$ the field minimum and $F_\infty$ are affine. The former is bounded above by the latter with equality at an interior point, so they coincide there and along the segment. The affine limiting normal function bounds the field minimum from above with equality there, so it too has slope one. Affine slopes vary continuously with the normal and segment velocity. The uniform Lipschitz error therefore forces the selected difference quotient to approach one, a contradiction.

By uniform convergence the two band ends remain on opposite sides of $e$. The unique crossing height of $F_R=e$ depends continuously and semialgebraically on the level point by strict monotonicity and compactness. On each segment reparametrize linearly on either side to send $e$ to this height while fixing the ends. Extend by identity outside the band. This is a semialgebraic homeomorphism carrying the entire limiting strict sublevel to the real one. The chart boundary stays illegal, so no motion from setup can leave the chart. In particular this conclusion is for a finite polyhedral assembly at positive clearance.

## Reading the motion

Use the product description of the strict component. In the closed case project to $M_1$ and set unused coordinates to zero for the section. Between arbitrary endpoints interpolate those coordinates while following the given surface path exactly. Interpolating any lift to this one keeps both endpoints and the timed history fixed.

In the second case first project to $M_2$ and then to $P$. Above positive height, divide the last two visible coordinates of $M_2$ by the height to get a cubical circle direction. Over the product of the compact zero-dimensional parameter space and time, extend prescribed directions on the relatively closed data in the positive-height set as in the [sphere extension argument](section_extension.md#sphere-directions-give-the-matching-extension). Reassemble by multiplying by the height, using zero at vanishing height. Unused product coordinates extend by Tietze in real coordinates after reparametrizing the open intervals. This proves simultaneous lifting in the stated range.

## Why the family result extends beyond planar regions

For any compact PL surface $S$ with boundary use height equal to one except in its collar, as before. Its circle construction is semialgebraically homeomorphic to the boundary of $S\times[-1,1]^2$. Indeed in the collar with coordinate $t=\|a\|_\infty$ replace the pair $(t,\|a\|_\infty)$ by
$$
(\max(0,2t-1),\min(2t,1)),
$$
keeping the direction of $a$ wherever defined. This unfolds the conical part into the two sides of the product boundary and fixes the inner seam.

For orientable $S$ the product depends only on the number $r$ of bands in a presentation by a disk with bands. Such a presentation follows from the [disk and strip description](collar_lift.md#two-colors-for-a-surface-with-boundary) by absorbing a spanning tree into the disk. Its product with a square is a four-ball with $r$ four-dimensional one-handles. Here is why the order of the bands drops out. Parametrize the disk boundary so the attaching arcs have equal lengths and disjoint closures. Take a cut in an unused gap. In the boundary of the four-ball all attaching boxes then have common coordinates in an open three-dimensional chart, as equal intervals times the square. Extend this chart slightly past the square rim by continuing radially into the disk collar on the end caps. In detail, for square radius $1+\epsilon$ use radius one and move the base point inward by $\epsilon$.

These disjoint boxes can be permuted by a semialgebraic homeomorphism of the chart with compact support acting by translations on the individual boxes. Shrink each about its center in a separate larger box, move the centers along polygonal arcs using temporary unused positions, then expand. For the middle operation choose paths avoiding other current centers and shrink enough for the finitely many positive clearances. Small translations extend locally by multiplying the displacement by a PL cutoff equal to one on the moving box and zero outside a larger box, with displacement times cutoff Lipschitz constant below one. Subdivide the paths as needed. Cone the resulting boundary map across the four-ball. Because the surface is orientable, each band's two attachment directions along the oriented disk boundary are opposite. Parametrize corresponding bands alike, matching these directions. The box translations now extend across the handles by the matching product parametrizations.

Thus use as $P$ a disk with $r$ holes, presented by $r$ bands on disjoint pairs of consecutive arcs. The product boundaries are homeomorphic semialgebraically. Read the intermediate $M_2$ as the circle construction on $S$, then project to $S$. The same direction extension and section arguments apply. This proves the claimed family result for orientable surfaces with any nonempty boundary.

## A projective plane by matching two polygons

We next use the same finite-lever argument with additional stations. Put $X=(x,y)$, $Y=(u,v)$, retaining the shared height $d$. Use the four successive vertices $a_i$ of the square $[-10,10]^2$ and eight successive vertices $b_j$ of a strictly convex rational octagon centered at zero inside $[-1,1]^2$. For instance truncate equal small corners of a square. Indices wrap in the corresponding polygon. Denote their polygon gauges by $r$ and $s$.

In $(X,Y,d)$ take the convex hull $H$ of the following points:
$$
O=(0,0,0),\quad A_i=(a_i,0,0),\quad
C_j=(3a_{j\bmod4}/4,b_j/2,1/2),\quad B_j=(0,b_j,1).
$$
In addition to membership in $H$ require
$$
s(Y)=d,\qquad
\big[r(X)=\min(1-d/2,3(1-d)/2)\big]\ \text{or}\ X=0 .
$$
The first test is a graph of heights at $e_z$. The second at station zero is the graph $d=\min(2-2r(X),1-2r(X)/3)$ over the square, together with the central vertical segment. In the lower violating patches for this graph add one of the four weak signed coordinate inequalities on $X$, running over all four choices, and sweep downward. This keeps the spine out of patch interiors while covering every strict lower violation off the spine. The hull already restricts $d$ to $[0,1]$. The upper patches and exterior of the square work unchanged.

**Implementing the hull.** A scalar condition on the six pose coordinates with linear part $a\cdot q+b\cdot\omega$ is a plane test at some station if $a\ne0$ and $a\cdot b=0$. Choose the station $p$ with $p\times a=b$. Cut the sixth dimension by one such equality $a\cdot q+b\cdot\omega=0$ with $b_z\ne0$, in place of the previous $w=0$. This leaves $(X,Y,d)$ free.

The hull has dimension five since its $A_i$ and $B_j$ span two independent planes at different heights. Every facet has linear part $\alpha\cdot q+\beta\cdot\omega$ with $\beta_z=0$ and $\alpha\ne0$. Indeed a pure angular functional would be supported on $Y-X$ alone. All the $C_j,B_j,O$ project strictly inside the square of the $-a_i$, so its maximizing face would lie among the $A_i$ alone.

Choose the equality generically so $a$ is parallel to none of the finitely many $\alpha$ and $\alpha\cdot b+a\cdot\beta\ne0$ for each. With $a$ fixed off these directions and off the vertical axis, choose $b$ in $a^\perp$ avoiding finitely many lines. All choices can be rational. For each facet add
$$
\lambda=-\frac{\alpha\cdot\beta}{\alpha\cdot b+a\cdot\beta}
$$
times the equality to its linear part. The resulting two coefficient vectors are perpendicular and the translation coefficient is nonzero. Every facet therefore needs only one station and a half-space test, swept strictly outward.

For the finite assembly choose a generic rational vertical direction separating the horizontal projections of distinct stations and avoiding the finitely many rod directions. Group tests at identical stations. For stations at different heights use short local backings and extend them to common upper and lower slabs as follows. At each station continue the outer faces of the two local backings directly up and down respectively by solid columns reaching the appropriate slab. Columns stay inside the station's horizontal footprint, separated from every other group for large $R$. The common slabs are above and below the extreme local backings by large fixed margins. Bound the point displacements using a compact box containing the scaled station positions and their vertical projections onto both slabs, with a fixed extra margin. Choose $B$ before $R$ using this box. The vertical columns extend away from all opposing features in their own field group. This supplies the same no-extra-contact condition used in the finite-lever proof.

**Identifying the core.** Every allowed point on the axis $X=0$ lies in the fan of triangles $OB_jB_{j+1}$, and the entire fan is allowed. Off the axis the lower half of the core consists of the tetrahedra
$$
A_i A_{i+1} C_j C_{j+1}\qquad(i=j\bmod4),
$$
and the upper half consists of
$$
C_j C_{j+1} B_j B_{j+1}.
$$
To see this, each side functional of the square at $X$ is bounded by both affine height bounds on the whole hull, and each octagon side functional at $Y$ by $d$. Equality forces every vertex used in a convex combination to saturate the corresponding bound. Below half height the square side selects the two consecutive bottom labels and the middle vertices with those labels. The octagon side selects at most two consecutive middle indices. If just one middle index remains, choose its incident edge projecting to the selected square edge. Above half height the square side selects middle labels and all top vertices, while the octagon side selects the same two successive indices at both levels. These restrictions give the displayed tetrahedra, each of which satisfies the equalities throughout. At half height only the polygon on the $C_j$ remains off the axis.

Each tetrahedron is the join of two independent segments. Distinct tetrahedra meet only along vertices or edges, as follows also from the unique segment parameters at each intermediate height on the two polygon sides. Collapse each onto a quadrilateral strip joining corresponding endpoints. Explicitly, on vertices $a,b,c,d$ with bottom $ab$ and top $cd$ retain triangles $abc,bcd$. Delete the tetrahedron across face $abd$, then remove $acd$ across $ad$. These moves preserve both end edges and the matching edges $ac,bd$. Thus the upper strip is an ordinary cylinder capped by the fan. The lower strip is the mapping cylinder of the twofold circle covering $C_j\mapsto A_{j\bmod4}$. This is a Möbius band, as two local half strips interchange after one bottom circuit. Capping it gives the projective plane.

## A tube for the projective plane

The [regular neighborhood argument](surface_min.md#extracting-controls-from-the-clearance) now gives the interior of a regular neighborhood of this PL projective plane in six-space. To describe its fibers we transfer it to a convenient embedding.

Use the rank-one orthogonal projectors $uu^T$, $\|u\|=1$, in the six-dimensional space of real symmetric three-by-three matrices with Frobenius norm. These form a compact smooth semialgebraic projective plane. In a small closed distance tube the nearest projector is the top eigenspace projector, since minimizing distance maximizes the Rayleigh quotient. The eigenvalue is simple within distance $1/4$ of a projector by the quadratic form bound. Over a projector $P$ the fiber is exactly $P+Z$ with $Z$ symmetric commuting with $P$ and norm at most the radius. Indeed the top line must be invariant, and conversely the same bound guarantees it is top. This is a disk in a linear subspace varying continuously with $P$.

Triangulate squared distance on a large box by [Shiota, Theorem 2.2(2)](https://arxiv.org/pdf/1002.1508#page=6). Thus for sufficiently small radius this tube becomes a PL regular neighborhood in the box of a PL copy of the same surface. To see the two cores are PL homeomorphic one may use the usual surface classification. Equivalently apply Shiota's Theorem 2.1 to the semialgebraic identification via a polygonal disk with antipodal boundary identification, mapping that disk radially to a hemisphere before taking the projector.

Here is the ambient comparison in detail. Two PL embeddings of the same finite two-complex in six-space are carried to one another by an ambient PL homeomorphism. Subdivide to make both embeddings affine on common simplices. Interpolate vertex positions from each embedding to a single generic intermediate drawing. Almost every intermediate drawing works for both. A collision at time $\tau>0$ between distinct abstract points in two simplices prescribes the entire six-vector of one intermediate vertex, because some barycentric coefficient differs. For fixed simplex pair and choice of that vertex the bad drawings are semialgebraic images with at most $4+1$ parameters besides the other vertices, strictly below the drawing dimension. This proves the assertion about the interpolation.

For completeness, break each interpolation into sufficiently short steps. On the currently embedded complex the displacement field to the next step has arbitrarily small Lipschitz constant uniformly in starting time. In the standard barycentric realization, the ratio of embedded distance to abstract distance is bounded below uniformly. For each pair of simplices the normalized differences of distinct points form a compact set, the unit directions of the finitely generated cone of vertex differences between them. Every such nonzero direction is realized by two distinct points by normalizing the positive coefficients to sum one. No direction is killed at any time, by injectivity. Compactness proves the bound. The displacement in these barycentric coordinates is linear with norm proportional to step size. Extend each coordinate of the field from the embedded complex by the minimum of its value at $x$ plus $L\|y-x\|_\infty$ over $x$ in the complex, for a common sup norm Lipschitz bound $L<1$. This extension is PL by linear optimization on each simplex. Adding it to the identity gives an ambient PL homeomorphism by the contraction principle. Composing the steps proves the comparison.

Regular neighborhood uniqueness therefore identifies the physical component semialgebraically with the open projector tube. Read the projector and contract the error $Z$ linearly. For a prescribed projector path interpolate the two endpoint errors in the ambient vector space, then project orthogonally onto the commuting subspace at the current $P$ by
$$Z\longmapsto PZP+(I-P)Z(I-P).$$
Norm cannot increase. This gives a continuous choice of lifts, and fiberwise interpolation deforms every lift to the chosen one. This proves the projective case.

Run **python -B lab/test_surface_body.py** for [rational checks](../../lab/test_surface_body.py) with a specific octagon. Saturating the two polygon inequalities gives sixteen tetrahedra. After the indicated free-face collapses the complex has 21 vertices, 60 edges and 40 triangles, with a single cycle at every vertex link. The checks also verify the strict projection inequalities used in the plane-test argument. They cover the finite model only.

These are mathematical existence arguments. The apparatus can be extremely large and the observation map requires calibration. No claim of fabrication, measured clearance, historical priority or formal verification is made.
