# A single loose body for closed nonorientable surfaces and a sharp family bound at a boundary

**Theorem.** For any integer $c\ge1$ one connected polyhedral mover in a connected polyhedral enclosure can read the connected sum of $c$ real projective planes. The case $c=2$ gives the Klein bottle. Together with the [orientable construction](surface_body.md) and [bordered construction](surface_min.md#one-mover-for-every-surface-with-boundary), this gives the minimum **one mover for every compact connected PL surface** under the following individual path requirements.

Work on the entire strict collision-free component of an assembled starting pose. The part translates and rotates in ordinary space with no imposed guides. Require a continuous semialgebraic decoder onto the surface, a semialgebraic continuous section, and a strong deformation onto that section preserving the reading. For every continuous visible path, prescribe **both** physical endpoints arbitrarily over its endpoints. A continuous lift exists with the exact original clock. Zero movable parts would have just one pose in the stationary frame.

For closed surfaces the choice of lift is continuous in all these data. Every physical path deforms to the chosen lift with its two endpoints and the entire timed reading fixed. Reversal resets the device and every goal or cost on that reading transfers. The decoder can depend on all pose coordinates. We assume arbitrary continuous control and unrestricted speed, precision and travel. The closed-surface family assertion does not extend to all families at a boundary, by the [family obstruction](section_extension.md#the-obstruction-at-a-boundary-ridge).

**With nonempty boundary**, one body can still lift every compact metric family of covering dimension at most two. More generally the [exact minimum with decoder-preserving contraction](#the-extra-dimension-for-a-contraction) is $\lceil(q+4)/6\rceil$ movers for parameter dimension at most $q$. Orientability is unrestricted.

## The gluing plan

Tile a convex polygon by $c$ convex polygons. Replace the interior of each tile by a Möbius band with the same boundary, identifying the two copies of every shared edge. Cap the outside perimeter by a disk. This gives the indicated surface. Indeed inside each tile keep a collar and replace a smaller disk by a Möbius band. This is connected sum with a projective plane at each of $c$ disjoint disks in a sphere.

The difficulty is making the cap. A simple station test also inserts a triangle for each internal edge, filling unintended cycles. We remove just **one small triangular hole per shared edge**, then collapse the remaining annuli onto the original triangle perimeters.

Use a central strictly convex rational polygon with an even number $n\ge\max(6,c)$ of vertices and the origin in its interior. Attach one hexagon externally to each of $c-1$ distinct sides so the whole outer polygon is strictly convex. For example take the successive points $(i,i^2)$ for $0\le i<n$ and close by the long chord. On each selected short side insert four more points of the parabola at steps of $1/5$. Translate everything by minus the mean of the original vertices. Thus each internal side is an edge of the central polygon and its endpoints are outer vertices. Let $\Gamma$ consist of all tile edges. Take rational $M,\rho>0$ so every point of $\Gamma$ has sup norm between $\rho$ and $M$. A centered square strictly inside the central tile supplies $\rho$.

## What one distant contact observes

Use the [finite-lever argument](surface_body.md#why-a-large-finite-lever-works). Its limiting coordinates are a translation $q=(x,y,d)$ and a scaled rotation $\omega$. A station at $p$ sees $q+\omega\times p$. Write
$$
X=(x,y),\qquad Y=(u,v)=(x+\omega_y,y-\omega_x).
$$
Station zero therefore sees $(X,d)$, and $e_z$ sees $(Y,d)$. Fix a rational $0<L<1$ to be chosen below and impose $\omega_z=-Ly$ by testing the second coordinate at $p=(1/L,0,0)$. This leaves exactly five independent coordinates $X,Y,d$.

At a horizontal station $(a,b,0)$ the displacement becomes
$$
(x+Lb y,\ (1-La)y,\ d+a(x-u)+b(y-v)).
$$
If $La\ne1$, this gives $X$ and $d-au-bv$ by an invertible linear change in the observation. In particular a scalar inequality
$$
\alpha\cdot X+\beta\cdot Y+\gamma d\le k,\qquad \gamma\ne0,
$$
can be imposed **only inside a chosen open angular sector in the $X$ plane**. Use $(a,b)=-\beta/\gamma$, and forbid the simultaneous strict sector inequalities and strict violation of the displayed bound. All sectors here are intersections of two open half-planes through zero. Clip the closure of this forbidden polyhedron inside a box larger than the station working range. The patch can escape along the signed last observation coordinate keeping $X$ fixed and increasing the violation. Its swept interior still satisfies every strict inequality. Empty open patches are omitted.

All tests below work on a sufficiently large compact pose box containing the resulting compact diagram in its interior. Clipping any obstacle patch uses a larger box. The [common-point rule](../universal/track_dimension.md#an-exception-in-every-dimension) implements a permitted union of compact rational convex polytopes with a point in common. Other patches are explicitly given escape directions for the opposed rods. Group repeated stations and use the [separated backings and columns](surface_body.md#a-projective-plane-by-matching-two-polygons) with a generic rational physical vertical direction. Horizontal in the coordinate formula above refers to the diagram, independent of the mounting direction of the rods.

## A sector for each band

Number tiles $i=1,\ldots,c$. Choose a rational number
$$T>100c,\qquad (M+12c+2)/(T+1)<\rho/2.$$
Take $D_i$ within sup distance $1/4$ of $(-T-3,12i)$, with a finite genericity condition below. For each tile of $2m$ successive vertices $b_j$ choose a strictly convex rational $m$-gon about zero inside the unit square, with vertices $a_k$ in cyclic order. Here $m\ge3$. Denote its gauge by $r_i$, the maximum of its side functionals normalized to one. Use indices modulo $2m$ and $m$ respectively.

For this tile take the five-dimensional hull $H_i$ of points in $(X,Y,d)$ coordinates
$$
\begin{aligned}
A_k&=(D_i+a_k,\ 0,\ 0),\\
C_j&=(D_i/2+3a_{j\bmod m}/4,\ b_j/2,\ 1/2),\\
B_j&=(0,\ b_j,\ 1).
\end{aligned}
$$
The two end polygons span independent planes at different heights. The middle layer bulges out in the $X$ coordinate. In fact throughout the hull
$$
r_i(X-(1-d)D_i)\le R(d),\qquad
R(d)=\min(1-d/2,\ 3(1-d)/2).
$$
The hull also satisfies $Y\in d\,\mathrm{tile}_i$.

Every nonzero $X$ in this hull has $d<1$ and lies in a private sector. Indeed $R(d)/(1-d)\le3/2$, so
$$
x\le -T(1-d),\quad |y|\le(12c+2)(1-d),\quad
\frac{12i-2}{T+5}<\frac{y}{-x}<\frac{12i+2}{T+1}.
$$
The closed slope intervals are disjoint by $T>100c$. Use these closed sectors, restricted to a large box and $0\le d\le1$, as a unary union test on $(X,d)$ sharing the central axis. Use slightly larger disjoint open sectors, still excluding $X=0$, to turn on the corresponding hull tests. This leaves no untested seams between sectors.

**Making every hull facet observable.** Start with the same hull at $D_i=0$. A facet with coefficients $(\alpha,\beta,\gamma)$ changes its height coefficient to $\gamma+\alpha\cdot D_i$ under the translation and shear $X\mapsto X+(1-d)D_i$. There is no facet depending only on $Y$. A nonzero functional on $Y$ with positive maximum is maximized among the $B_j$ alone. At maximum zero, the supporting line through zero contains at most one tile vertex, since no tile edge line passes through zero. For the specified construction this last condition holds because every tile edge line either supports the outer polygon or supports the central polygon. Even with that one vertex, the maximizing face spans at most three dimensions. The $A_k$ give two, and the extra $(Y,d)$ columns of $C_j,B_j$ are proportional. A negative maximum is impossible. Hence finitely many forbidden lines in $D_i$ suffice to make all height coefficients nonzero. Choose rational offsets avoiding them, then choose $L$ avoiding the finitely many failures $La=1$ in the station formula. All hull facets are now available in their respective sectors.

**Selecting the sides.** Apply the unary condition $(Y,d)\in\{(d b,d):b\in\Gamma,\ 0\le d\le1\}$, a union of triangles sharing the origin. In a sector this selects the tile perimeter at each $d>0$, since $\Gamma$ has no edge in the interior of a tile.

To force equality in the $X$ gauge bound forbid
$$r_i(X-(1-d)D_i)<R(d)$$
at station zero for every $i$. This is a convex open polyhedron, an intersection of the strict side bounds against both affine height functions. Its escape vector in $(X,d)$ is $(D_i,-1)$, keeping the argument of the gauge fixed and increasing both bounds. Throughout the working range every forbidden point has $d<1$ and is inside the designated sector, by the same slope bounds. No axis point is forbidden.

## The exact polyhedron before the holes

On $X=0$ the tests give precisely the cone from $O=(0,0,0)$ over the graph $\Gamma$ at height one. Off the axis each closed band piece, including its top rim, is the union of the following tetrahedra:
$$
A_k A_{k+1} C_j C_{j+1},\qquad
C_j C_{j+1} B_j B_{j+1},\qquad k=j\bmod m.
$$
To verify this, choose a saturated side of the small polygon in the gauge bound and a saturated tile side in $Y\in d\,\mathrm{tile}_i$. Both are supporting equalities on the hull, so every vertex of any positive convex representation must saturate both. Below half height, the selected gauge side keeps two consecutive $A$ labels and their middle copies, and excludes all $B$ labels. The tile side allows only consecutive $C$ indices. If just one middle vertex remains, its incident edge projecting to the selected small polygon side supplies the indicated tetrahedron. Above half height the gauge excludes all bottom labels and the tile side retains the matching pair of middle and top indices. At exactly half height the two gauge bounds force the middle polygon. The endpoints follow directly. Conversely all listed tetrahedra satisfy the equalities.

Distinct tetrahedra in a band intersect in at most edges or vertices. At intermediate lower heights $Y/d$ fixes the middle edge parameter, then $X$ fixes the bottom point. At intermediate upper heights $X$ fixes the small polygon point, and $Y/d$ selects the particular tile edge and the remaining parameter. At a tile vertex both upper labels must project to that vertex. These descriptions also show the two opposite segments spanning each tetrahedron have independent directions. Different bands meet only in the shared top graph.

In each tetrahedron on vertices $a,b,c',d'$ ordered as displayed, collapse across the face $abd'$ and remove the remaining face $ac'd'$ across $ad'$. This leaves the two triangles $abc',bc'd'$, fixing the two end edges and the matching edges $ac',bd'$. No shared face is lost. The upper pieces give a cylinder and the lower ones give the mapping cylinder of the twofold covering $C_j\mapsto A_{j\bmod m}$. The two local half-strips interchange on a single bottom circuit, giving a Möbius band. This is the [polygon collapse](surface_body.md#a-projective-plane-by-matching-two-polygons) with a variable number of sides.

## Opening the unwanted triangles

At station $(1,0,1)$ use the linearly transformed observation
$$Y'=(u,v-Ly),\qquad h'=d+x.$$
The actual third coordinate is $d+x-u$. On the axis this is exactly $(Y,d)$ after transformation. At every off-axis pose with $h'>0$ one has $1-d<1/(T+1)$ by the sector bounds. Hence
$$
\|Y'-Y/d\|_\infty\le(M+12c+2)(1-d)<\rho/2,
\qquad \|Y'\|_\infty>\rho/2.
$$
All off-axis poses are therefore absent from the entire half-cylinder $h'>0,\ \|Y'\|_\infty<\rho/2$.

For an internal side let $b$ be its midpoint. Put $\delta=\rho/(8M)$ and take the point $(\delta b,\delta)$ in its axis triangle. The ray vertically upward in $h'$ stays in the empty half-cylinder as far as off-axis poses are concerned. It misses all other axis triangles. Indeed at larger heights through one the normalized planar point is strictly between zero and $b$, inside the central tile. At the starting height $b$ lies on only this edge. Above one there are no axis points.

The vertical direction is transverse to the triangle because its supporting line in the planar drawing misses zero. Take a small rational triangle $P$ in its relative interior around the indicated point, and thicken $P$ slightly in both vertical directions. The swept prism still misses all other triangles by positive separation of the ray from their compact union. Choose it inside the same half-cylinder. Its swept interior removes exactly the relative interior of $P$ from the designated triangle. Pull this field back by the invertible observation change. Use one such field for each internal edge.

Each punctured triangle collapses to its perimeter by triangulating the annulus between two nested triangles. The two radial sides already belong to the outside fan since both endpoints are outer vertices. The third side belongs to the tiled graph. What remains on the axis is precisely the outside fan and the internal edges. Thus after all collapses we have exactly the planned surface.

## From the core to all timed lifts

The [finite-lever proof](surface_body.md#why-a-large-finite-lever-works) gives an actual finite assembly whose strict component is semialgebraically homeomorphic to the interior of a PL regular neighborhood of the tested polyhedron. The explicit collapses above make this a regular neighborhood of the surface itself. One cannot infer this conclusion from uniform convergence of the displacement fields alone. The positive trim there is fixed at a regular PL level first, then the lever is made sufficiently long.

For clarity, any such PL surface in six-space can be compared to a smooth semialgebraic model. Take the smooth connected sum of $c$ projective planes and embed it smoothly in six-space, for instance by the Whitney embedding theorem. [Tognoli, Theorem 3](https://www.numdam.org/item/ASNSP_1973_3_27_1_167_0.pdf#page=11) supplies a compact nonsingular real algebraic surface of the same smooth type since $6>2\cdot2$.

A sufficiently small closed distance tube about that model is a normal disk bundle. Indeed normal addition $(p,z)\mapsto p+z$ has invertible differential on the zero section. Compactness gives injectivity at a uniform small radius, since a sequence of conflicting pairs at radii tending to zero would converge along a subsequence to the same zero-section point, contradicting local injectivity. Nearest points exist and satisfy the normal condition. The maps and their inverses are semialgebraic. Triangulate squared distance in a large box as in the [projector comparison](surface_body.md#a-tube-for-the-projective-plane). At sufficiently small radius the tube becomes a PL regular neighborhood. Its zero set is PL homeomorphic to the constructed surface by surface classification. The [ambient comparison in six-space](surface_body.md#a-tube-for-the-projective-plane) and regular neighborhood uniqueness give a semialgebraic homeomorphism between the actual component and the open normal bundle of that radius.

Read the base point, use zero normal for the section, and scale normals to zero for the deformation. For a prescribed base path interpolate the two endpoint errors linearly in the ambient six-space, then project orthogonally to the normal space at the current base point. Projection cannot increase norm, is continuous in that point, and fixes the errors at both endpoints. Interpolate any existing normal lift pointwise to this one. These formulas prove the timed and family guarantees, including fixed endpoints and arbitrary restrictions on the visible path.

## The extra dimension for a contraction

Here $q\ge0$ is the integer bound on parameter dimension. Use the [relative family requirement](section_extension.md#scope) for compact metric parameter spaces of covering dimension at most $q$, retaining a section $j$ and a deformation $H_s$ from the identity to $jD$ with $DH_s=D$. In the same semialgebraic decoder model on open pose manifolds:

* For a compact connected PL $d$-manifold with nonempty boundary the minimum abstract source dimension is $d+q+2$.
* For such a surface the minimum number of independently loose rigid movers in three-space is $\lceil(q+4)/6\rceil$.

The additional requirement matters. The [earlier abstract minimum](section_extension.md) without the contraction is $d+q+1$.

**Necessity.** Suppose equality in that earlier bound, with pose dimension $n=d+q+1$. In any source ball over an open boundary ridge, let $F$ be the inverse image of the flat boundary. If $\dim F\ge d$, the [shrinking-sphere obstruction](section_extension.md#the-obstruction-at-a-boundary-ridge) applies at a regular point of its highest-dimensional stratum. Its normal dimension $c$ satisfies $c-1\le q$. Thus every such $F$ has dimension at most $d-1$. Some ball maps part of $F$ onto a set of dimension $d-1$ by the countable chart and Baire argument there. Semialgebraic cell decomposition over the image gives a reading $p$ with a nonempty zero-dimensional fiber in that ball. Indeed the set of base points having positive-dimensional fibers there has dimension at most $d-2$.

Take a small closed coordinate ball $B$ about an isolated preimage of $p$ so $p\notin D(\partial B)$. Choose $x$ in its interior, off the section, with $D(x)\notin D(\partial B)$. This is possible by compactness of the boundary, continuity and the empty interior of a section of dimension $d<n$. For all $s$ the map $H_s$ takes $\partial B$ away from $x$ since it preserves $D$. Therefore on relative homology with coefficients in $\mathbb Z/2$ its restriction induces the same map throughout,
$$
H_n(B,\partial B)\longrightarrow H_n(\text{poses},\text{poses}\setminus\{x\}).
$$
At time zero it is an isomorphism, by radial retraction of the punctured ball onto its boundary and excision. At time one it vanishes since the image lies in the section. This contradiction excludes equality. It also gives the claimed lower bound for $N$ loose movers by $n\le6N$.

**A collar in several normal coordinates.** Use the [exterior collar](collar_lift.md#first-an-open-manifold-and-a-collar) $E$ of the target, with coordinate $x\le1$ along the extended collar, and a rank $r\ge q+2$ real vector bundle over $E$ trivialized orthonormally in that collar. Use semialgebraic data, the trivial bundle sufficing for the abstract case. Outside the collar read the base point. On the collar write the pose as $(x,y)$ suppressing its boundary label, with $y\in\mathbb R^r$. Represent it as
$$
(x,y)=\big(u-(1-u)\|v\|,\ uv\big),\qquad 0\le u\le1.
$$
Read $u$ by the [scalar inverse formula](collar_lift.md#first-an-open-manifold-and-a-collar) replacing $|y|$ by $\|y\|$. At $u>0$ this fixes $v$. At $u=0$ only its norm is fixed. In fact $\rho=\|v\|=\|y\|+u-x$ throughout the collar. This agrees at the seam with the ordinary bundle norm outside. The section uses $v=0$. Scaling $v$ to zero acts by $(x,y)\mapsto((1-s)x+su,(1-s)y)$, a continuous decoder-preserving contraction fixing the section.

For a family on $A\times[0,1]$ prescribe the endpoints and any given lifts on $A_0\times[0,1]$ for closed $A_0\subset A$. Extend the prescribed nonnegative norms $\rho$ to the full product by Tietze and truncation at zero. A direction is needed only on the open set where $\rho>0$ and the visible point is interior. There the prescribed directions form a continuous section on a relatively closed subset of the pulled-back unit sphere bundle, using the collar trivialization to place the vectors at the **visible** points.

Cover this open set by countably many compact subsets whose relative interiors cover it and on each of which the bundle is trivial. Extend successively over these subsets, prescribing all previous choices and the original data. At each step the prescribed part is closed in that compact subset. Its ambient compact subset has covering dimension at most $q+1$, and the sphere has dimension $r-1\ge q+1$, so the [sphere extension theorem](section_extension.md#sphere-directions-give-the-matching-extension) applies. The relative interiors ensure continuity everywhere on the open set. Multiply by $\rho$ and apply the displayed map in the collar, using ordinary bundle vectors elsewhere. Where $\rho=0$ or $u=0$ the direction disappears continuously. This proves the full relative extension, including all boundary returns. Taking $r=q+2$ gives the abstract upper bound.

**Physical supply of the coordinates.** For a bordered surface reuse [the one-mover interval bundle](surface_min.md#one-mover-for-every-surface-with-boundary). Its strict component is the product of three open intervals with the interior of the thickened surface $W$. Transport the latter to the exterior collar as there. Reparametrize each fiber interval by $t/(1-|t|)$, which commutes with sign changes. Thus the four hidden coordinates form three trivial real lines and the orientation line of the surface. The latter is trivial over each boundary collar since that collar is an annulus. This is exactly the bundle just used, even on a nonorientable surface. Each additional [loose cube](collar_lift.md#six-real-controls-from-a-loose-cube) contributes six more trivial real lines. Consequently $N$ movers supply $r=6N-2$ and $q\le6N-4$, attaining the lower bound. This statement requires the contraction. A count one smaller at the exceptional values $q\equiv3\bmod 6$ is not ruled out by this argument if that requirement is dropped.

## Checks and limits

Run **python -B lab/test_surface_twist.py** for the [rational checks](../../lab/test_surface_twist.py) at $c=1$ through $12$. They test sector separation and hole-ray bounds, extract simultaneous support faces of the two polygons and verify each proposed free-face collapse. The resulting complexes have connected dual graph, one circle at each vertex link, Euler characteristic $2-c$ and an orientation conflict. A separate four-coordinate calculation checks the collar inverse, reflected directions and contraction. These checks cover the finite diagrams and selected formulas. They do not construct the complete physical fields or verify the limiting argument.

The construction is a mathematical existence proof. No efficiency of the calibration, prototype, numerical tolerance, historical priority or Lean verification is claimed.
