# One loose body, many handles and the number of contact tests

One moving part suffices for every compact connected PL surface in the
[strict pose model](surface_twist.md). How much geometry must that one
part and its enclosure carry? Count **convex pieces**, allowing overlaps
within each solid. Each convex polytope must have at most a fixed number of vertices.
Equivalently one can count tetrahedra in a union, allowing overlaps. This
charge excludes the description of the decoder.

Write $b=\dim H_1(S;\mathbb Q)$ for the target surface. Then

* **$O(1+\sqrt b)$ pieces suffice** if the surface is orientable or has
  boundary. For the remaining closed nonorientable surfaces **$O(1+b)$
  pieces suffice**. Both counts include the fixed enclosure.
* If the movable and stationary solids use $p$ and $r$ pieces, respectively,
  then **$b=O((pr)^5)$**. In particular $p+r=\Omega((1+b)^{1/10})$.
  This bound needs only a continuous decoder and section.

The constants in the lower bound may depend on the vertex limit. One can
fix that limit at four for both results. There is a wide gap between
the bounds.

For the upper bound allow translations and rotations in three-space.
Touching is forbidden. Use the whole collision-free component of an
assembled pose. The continuous semialgebraic decoder and section admit
a reading-preserving strong deformation onto the section. Each continuous
surface path lifts at its exact times between any prescribed poses over its
endpoints. Read the goal and cost from this history and reset by reversal.
On closed surfaces the choice of lift is continuous in all data. The
construction uses unpriced hidden travel, unrestricted precision and a
calibrated reading of the full pose. The count provides no size, minimum
clearance, precision, mesh quality or manufacturing guarantee.

## What the earlier results already imply

**Even the stronger path conclusions have a linkage precedent.**
[King, Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3) realizes
the entire configuration space of a cabled linkage as a prescribed compact
set defined by polynomial equations and weak inequalities. Take the set
$S\times[-1,1]$ using a compact nonsingular real algebraic model of a
closed surface. Such models follow from
[Tognoli, Theorem 3](https://www.numdam.org/item/ASNSP_1973_3_27_1_167_0.pdf#page=11).
For a surface with boundary start with the capped surface and remove
disjoint small open disks by inequalities $\|x-p_i\|^2\ge\epsilon_i^2$.
The squared distance has a nondegenerate minimum at the chosen center
on the surface, so the excluded pieces are disks for small radii.
Surface classification and semialgebraic triangulation identify the
result with the desired PL model. In King's theorem the retained
coordinates give the inverse of the analytic parametrization. Its graph
is semialgebraic since the full realization space is.

Projection to $S$, the zero section and scalar interpolation now give
the deformation and continuous lifting between prescribed hidden
endpoints immediately. This path argument is our deduction from King's
configuration theorem. The linkage has distance constraints
and potentially many moving joints. Its realization space need not be an
open six-manifold. Thus even the boundary obstruction to continuous choice
for all data in the loose model does not conflict with this example.

[Miranda, Corollary 1.2 and §2](https://arxiv.org/pdf/2502.16855#page=2)
uses embedded polyhedral linkages. The algebraic set there is an image
of an input map on a linkage component. Specifying this image alone
does not identify the topology of the component or guarantee
arbitrary-endpoint lifts. The moving faces of such a linkage are joined.

**Two solid shapes are also an established design problem.**
[Ilieș and Shapiro](https://cdl.engr.uconn.edu/papers/ilies2004equivalence.pdf)
study equivalent shapes for moving parts in contact.
[Morris and Behandish](https://arxiv.org/pdf/2205.05760#page=1)
co-generate pairs avoiding collision along a given one-parameter motion.
[Varava et al.](https://www.csc.kth.se/~fpokorny/static/publications/varava2018a.pdf)
analyze free-space components and caging for specified rigid shapes.
Preserving a given motion does not control additional motions or
components. The specific combination here is free rigid motion of one
connected solid, a connected stationary enclosure, a specified reading
on an entire strict component, and the path and deformation guarantees.
These sources do not establish priority for that combination.

## A lower bound from five simultaneous collision tests

Work with ordered poses, tracking the orientation of a body frame.
Compactify **only translation**. In the closed orientable six-manifold
$M=S^3\times SO(3)$ let $D$ consist of the slice at infinity and the
$pr$ closed collision sets of individual pairs of convex pieces. The
latter are compact, since the pieces are bounded and rotation preserves
norm. The complement $U$ is the full strict pose space.

An intersection of at most five collision sets has uniformly bounded
Betti numbers. Use translation coordinates and the nine entries of the
rotation matrix. For each pair, collision means zero lies in the convex
hull of all differences of transformed moving vertices and fixed vertices.
Indeed the difference of two convex hulls is exactly that hull of
differences. Augment each difference by a final one. It suffices to express
$(0,0,0,1)$ as a nonnegative combination of at most four independent
augmented columns. Dependence lets one adjust the coefficients until a
positive coefficient disappears. Enumerate those column choices, solve
on invertible square minors and check the remaining equations. This uses
boundedly many polynomial sign tests of bounded degree. The same holds
for membership in $SO(3)$. Apply
[Gabrielov and Vorobjov, Theorem 1](https://www.math.purdue.edu/~gabriea/GV03.pdf#page=1).

Use rational coefficients throughout. By
[relative duality, Hatcher Theorem 3.44](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=263)
and the sequence of $(M,U)$,
$$
b_1(U)=\dim H_2(M,U)=\dim H^4(D).
$$
Indeed $b_1(M)=b_2(M)=0$ since $SO(3)$ is a real projective three-space.
Compact semialgebraic sets are triangulable and locally contractible.
The slice at infinity contributes no fourth cohomology and meets none
of the collision sets. For the remaining union, write $D_I$ for the
intersection of the sets indexed by $I$. The Mayer–Vietoris bound is
$$
b_4(D)\ \le\ \sum_{j=1}^5\sum_{|I|=j} b_{5-j}(D_I)
=O((pr)^5).
$$
Indeed triangulate the compact sets compatibly. Add one at a time and use
$b_i(A\cup B)\le b_i(A)+b_i(B)+b_{i-1}(A\cap B)$, stopping at degree
zero where the first two terms suffice. The section injects first
homology into that of one component of $U$, proving the bound.
The fivefold intersections count forbidden poses in ambient configuration
space. No such contacts occur during legal play.

## How to count an upper bound

The [finite-lever construction](surface_body.md#why-a-large-finite-lever-works)
uses station readings $q+\omega\times p$ in a compact limiting pose
box. Each forbidden open convex patch is clipped in a larger box. Its
closure is swept in a direction chosen so the interior of the sweep
misses the permitted set. If each patch has boundedly many inequalities,
each [opposed pair of rods and terminal joins](../universal/exact_rods.md#joining-the-contacts)
costs a bounded number of convex pieces of bounded complexity. Taking
a Minkowski sum with a segment or the convex hull with a projected
copy at a backing plane at most doubles a vertex list. The trim does
not increase its size. Local backings and columns add a constant per
station. The common slabs and outer box use a constant total. A bounded
vertex convex solid triangulates into boundedly many tetrahedra.

## A square array of obstacles from two rows of rods

Use the classical [configuration-space difference](https://lis.csail.mit.edu/pubs/tlp/spatial-planning.pdf)
for each pair of pieces. Suppose one station requires all the translates
of a forbidden patch
$Q$ by vectors $\alpha_i+\beta_j$, with the same escape direction $e$.
Use a single field with several rods on each side. Put
$$
C=Q/2+[0,10B]e,\qquad
A_i=-C-\alpha_i,\quad B_j=C+\beta_j.
$$
The closed displacement obstacle of this pair is
$Q+[0,20B]e+\alpha_i+\beta_j$. **All** pairs across the field now
correspond to desired tests. Thus two groups of $m$ rods implement
$m^2$ copies. Rods in the same solid may overlap.

Here is why this identity survives the passage to an actual rotating
mechanism in the sense needed for the topology. Choose the spacing
unit $B$ much larger than every shift, patch radius and displacement
bound in the earlier construction. Use the same terminal joins on
each translated rod, with backing heights increased if needed. The
terminal separation estimate uses a horizontal coordinate of size at
least $9B$ before accounting for the patch radius and shifts. All
these offsets and working displacements together can be kept below
$B$. Field spacing can likewise be increased by a constant factor.
Choose $c_0$ inside $C$ and trim each rod about its translated copy
of $\pm c_0$. Relative to the local origin $(\beta_j-\alpha_i)/2$ the
two rods of pair $i,j$ are opposite, with opposite trim centers.
This is precisely a pair in the finite-lever proof with a fixed
pair-dependent field offset. The limit and its collar estimate hold
for all finitely many pairs simultaneously. The number of pairs may
affect the required lever length and trim.

For $h$ holes, take $m=\lfloor\sqrt h\rfloor$. Make a planar square
$P$ with $h$ open squares removed from the interiors of distinct cells
of a square grid of side $m+1$. Use an $m$ by $m$ block and any $h-m^2$
of the remaining cells. Use identical centered holes, positive gaps
and a separate outer collar beyond the grid. The complete block needs
only $2m$ rods for the vertical extrusions of its forbidden hole
interiors, translating by the row and column vectors. Use separate
fields for the $O(1+m)$ remaining cells. In each translated test clip
the original patch in a common box large enough to contain **all**
inverse translates of the working range in its interior before shifting.

For a **closed orientable** surface of genus $g$, use $h=g$ and the
[double of the planar region](surface_body.md#the-limiting-pose-diagram).
Here $b=2g$. Use axis-parallel square collars around the holes,
strictly inside their cells. Triangulate a single cell with its collar
and repeat the template on the complete block. The height is zero
on each hole rim and one near each cell boundary. Each triangle supplies
the [two height patches](surface_body.md#from-a-graph-of-heights-to-connected-solids)
with one common Lipschitz constant. The patches outside the template
cell are harmless by the same Lipschitz inequality on all of $P$.
Every translated triangle uses translated copies of those same two
patches. Thus each template triangle costs $O(m)$ rods in total.
All remaining cells and the outer collar use $O(1+m)$ more triangles.
The other stations have constant complexity.

For a **bordered** surface take $h=b$. At station zero require
$q=(x,y,d)$ with $(x,y)\in P$ and $d=0$, using the hole tests, the
outside half-planes and two tests for height. Impose
$x+\omega_y=y-\omega_x=0$ at $e_z$ and $y+\omega_z=0$ at $e_x$.
Each scalar equality uses two half-space tests. Mount the rods with a
generic vertical direction. After a linear shear the limiting core is
$P$ with four zero coordinates. Both $P$ and the desired bordered
surface collapse to a bouquet of $b$ circles. Indeed present either
as a disk with $b$ bands, possibly twisted. Collapse each band to its
core arc and its end edges, then collapse the disk to spokes to the
attachment midpoints. For $b=0$ use a point.
The [ambient shears and interval bundle argument](surface_min.md#one-mover-for-every-surface-with-boundary)
identify the regular neighborhoods in six-space as before. This also
supplies the starting bundle for [the boundary family counts](surface_limit.md).

## Hexagons for all closed nonorientable surfaces

For $c$ crosscaps we have $b=c-1$. The central polygon in the
[sector construction](surface_twist.md#a-sector-for-each-band) grows
with $c$. To bound all the hulls by the same constant, keep the central
polygon a **hexagon** and attach $c-1$ smaller hexagons to disjoint
subintervals of one side. The outer boundary may now be nonconvex.

Take successive central vertices
$$
(-1,1),(-2,0),(-1,-1),(1,-1),(2,0),(1,1).
$$
Put $l=1/(16c)$ and, for $1\le i<c$, set $a=1/2+(2i-1)l$ and $b_i=a+l$.
Attach the hexagon
$$
(a,1),(b_i,1),(b_i,1+l),(b_i-l/3,1+2l),
(a+l/3,1+2l),(a,1+l).
$$
The attachments are strictly convex, disjoint and strictly inside the
five nontop half-planes of the central tile. No side line contains zero.
For example the rising roof line has intercept $1+l-3a<0$.
All endpoints of internal edges are outer vertices. These disks still
tile a disk. The cone on its outside polygon is a PL disk since its
positive-height sections are scaled copies of that simple polygon.

Here are the changes needed for the contact proof.

1. **Selecting the diagram.** In $(X,d)$ use the same separated sectors
   and $0\le d\le1$. For ordered slope intervals $[\ell_i,u_i]$ the
   planar complement is the union of $x>0$, $y<-\ell_1 x$, $y>-u_c x$
   and the gaps $-u_i x<y<-\ell_{i+1}x$. These tests use open cones.
   Each tile hull now has only 15 listed vertices. Its facet
   count is at most $\binom{15}{5}$ since five affinely independent
   vertices determine a supporting hyperplane in five dimensions. The
   argument excluding pure $Y$ facets still works since no side line
   passes through zero. The patch for each gauge, the angular tests for
   the facets, the equality cutting the sixth coordinate and the hole
   prisms all have bounded complexity.
2. **Selecting the top graph.** At station $e_z$ require
   $\|Y\|_\infty\le2d$, in particular $Y=0$ at $d=0$. For $d>0$ write
   $(u,v)=Y/d$. Exclude all open tile interiors and each strict violation
   of a nontop central half-plane. Above $v=1$ exclude every open vertical
   gap in the complement of the closed attachment intervals, including
   unbounded gaps. For each attachment also exclude, above $v=1$, the
   strict violations of its three upper supporting lines within its
   vertical strip widened on both sides by $l/4$. Each violation gives
   a separate patch. The widened strip meets no other attachment. The
   widening catches exterior points directly above a vertical side,
   while points past that side in a gap were already exterior. Thus
   exactly the tile edges survive. Multiply the inequalities by $d$ and
   include $d>0$ in each patch. Every nonempty resulting open cone
   admits any interior ray as an escape direction. This gives $O(c)$
   bounded-complexity fields without expanding a product of facet lists.
3. **Making the holes.** Subdivide the central top edge at all attachment
   endpoints before taking the axis fan. Each shared segment has just
   one triangle in the fan. The ray argument in
   [opening the unwanted triangles](surface_twist.md#opening-the-unwanted-triangles)
   applies because the open segment from zero to each shared midpoint
   lies in the central interior. Use $M=2$ and $\rho=1/2$ there. The
   normalization $Y/d$ on a band belongs to its own tile perimeter,
   since no edge of any other tile crosses its interior.
4. **Collapsing a subdivided rim.** Only one upper tetrahedron of the
   central tile needs modification. Write its middle edge as $AB$ and
   its subdivided top edge as $v_0\ldots v_t$ in matching order. Split
   it into $ABv_jv_{j+1}$. For $j=t-1,\ldots,0$ remove that tetrahedron
   across $ABv_{j+1}$, then remove $Av_jv_{j+1}$ across $Av_{j+1}$.
   The preceding removal has freed the next face. The other bands and
   fan meet only the top edge, and adjacent central tetrahedra meet
   the matching edges $Av_0,Bv_t$ or end edges. The survivors are
   $ABv_0$ and all $Bv_jv_{j+1}$. This is the original quadrilateral
   strip with its rim subdivided. All other collapses are unchanged.

The result is again $c$ Möbius bands glued on the tiled disk pattern and
capped along its outer perimeter. A coarse upper bound is **$3011c+11$
fields**. Allow $3003c$ hull facets, $c$ gauge exclusions, $c+2$ sector
complement patches, two height bounds, two patches for the rotation
equality, four bounds on $Y$, $c$ tile interiors, five nontop violations,
$c$ gaps, $3(c-1)$ upper line violations and $c-1$ prisms.

### A smaller count by exact enumeration

Choosing the small triangle to have vertices $(1,0),(0,1),(-1,-1)$
divided by three improves the bound to **$42c+7$ fields**.
The central hull has 30 facets and each attachment hull has 34.
In the sum above replace $3003c$ by $30+34(c-1)$.
These counts precede removal of any redundant tests in the working box.

One can reproduce the two facet counts with the following exact Python
calculation. Remove the $D_i$ shear and scale the $X$ coordinates by 12.
For an attachment the planar affine change
$(x,y)\mapsto(3(x-a)/l,(y-1)/l)$ amounts to a linear change on $(Y,d)$
by multiplying its constant terms by $d$. Finally double $(Y,d)$.
For every five vertices, signed minors compute a normal to their affine
span. A nonzero normal and a common weak sign certify a facet. Identify
duplicates by their entire vertex sets.

~~~python
from itertools import combinations

def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x)

def facets(b):
    a = [(1, 0), (0, 1), (-1, -1)]
    points = [(4*x, 4*y, 0, 0, 0) for x, y in a]
    points += [(3*a[i%3][0], 3*a[i%3][1], u, v, 1)
               for i, (u, v) in enumerate(b)]
    points += [(0, 0, 2*u, 2*v, 2) for u, v in b]
    found = set()
    for p, *q in combinations(points, 5):
        rows = [tuple(x-y for x, y in zip(u, p)) for u in q]
        n = [(-1)**i*det([r[:i]+r[i+1:] for r in rows]) for i in range(5)]
        if not any(n):
            continue
        signs = [sum(h*(x-y) for h, x, y in zip(n, v, p)) for v in points]
        if max(signs) == 0 or min(signs) == 0:
            found.add(tuple(i for i, s in enumerate(signs) if s == 0))
    return len(found)

assert facets([(-1,1),(-2,0),(-1,-1),(1,-1),(2,0),(1,1)]) == 30
assert facets([(0,0),(3,0),(3,1),(2,2),(1,2),(0,1)]) == 34
~~~

For an incidence check, after the collapses there are $3c$ bottom
vertices, $6c$ middle vertices, $6c$ rim vertices
and the cone point. The $24c$ strip triangles gain $2(c-1)$ from the
subdivision, and the outer fan adds $6c$. Hence
$(V,E,F)=(15c+1,48c-3,32c-2)$ and $\chi=2-c$.

An independent in-memory check used these hexagons for $c=1,\ldots,12$,
$20$ and $32$. To reproduce the incidence test, use the face enumeration
in [the original checker](../../lab/test_surface_twist.py) on each hexagon
separately, then subdivide the one designated tetrahedron as above.
Add the outer fan, starting after the annuli have collapsed. For each
removal check that the named face has exactly the specified strict
coface, delete that pair, and compare the three face counts. For every
vertex join the opposite two vertices of each incident triangle in a
link graph. All tested links were connected with every degree two.

The top graph test also agreed with direct membership in the union of
tile perimeters on 2,136 rational queries. For $c=1,\ldots,12$ take each
tile vertex and edge midpoint, counting shared vertices repeatedly.
Add 100 samples per $c$ of $(1/2+i l/8,1+j l/8)$, using a single
Python random generator with seed 562. In order draw $i,j$ as uniform
integers on $[-6,24c]$ and $[-6,24]$ inclusive.

## Scope of the comparison

The move from the limiting diagram to a real finite mechanism uses the
positive trim and the uniform crossing estimate of the finite-lever
proof. Pointwise closeness of motions alone would leave the topology
unproved. A collapse to the surface inside a regular neighborhood is
essential for the bundle comparison. See
[Hudson, Theorem 2.11](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hudson.pdf#page=62)
and [Shiota, Theorem 2.2](https://arxiv.org/pdf/1002.1508#page=6).
For closed surfaces, given the normal bundle model, linear interpolation
of the endpoint errors followed by orthogonal projection to the current
normal fiber preserves both endpoints and stays in the open disk. This
selects a physical lift given a **whole visible path**. It does not choose
that visible path from its endpoints.

The size bounds above are written proofs. The
[earlier surface tests](../../lab/test_surface_twist.py) use a different
polygon layout. They do not certify these field counts, the gap between
upper and lower bounds, or fabrication of a working puzzle.
