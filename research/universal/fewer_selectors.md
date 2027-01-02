# Four loose movers without the extra chambers

**Every nonempty finite simplicial complex of dimension at most two is a strong deformation retract of the entire captive configuration space of four loose polyhedral movers in one connected enclosure.** A simpler five-mover version has exactly the specified poses before adding clearance, with no branches to collapse. More generally $3d-1$ movers suffice for that stronger guarantee in dimension $d\ge2$. Both constructions use the [calibrated hardware theorem](ray_hardware.md#the-hardware-theorem), with positive clearance on the registered copy, independent small offsets in a nonempty open box, and either contact convention.

The [earlier four-mover theorem](four_bodies.md) controls the region reachable from setup. Even its five-mover variant can leave isolated poses where a vertex outside a triangle passes the same contact test as an allowed pair. Our change is to the surface on which the three masses move. A forbidden pair and a rival pair may produce exactly the same displacement, but require different **ratios** of masses to do so. Limit the total stroke at the rival ratio while allowing more stroke at the forbidden ratio. We first explain the one-pair modification for five movers. [The four-mover construction](#four-movers-by-ordering-the-stroke-limits) coordinates three such changes.

The enclosure sets the frame. All moving parts can turn and translate simultaneously. Read the registered translations, using the continuous correction away from registration. One can seek a specified pose or ask whether a return motion contracts with its start fixed. Reversal gives a reset. We count bodies, with no limit on travel, feature count or scale. Captivity and the [controlled deformations of path families](loose_path.md#a-single-collapse-at-all-small-clearances) have the same meaning as in the hardware theorem.

## Which pair needs protection?

Subdivide barycentrically and color each vertex by the size of its original nonempty face. A simplex is a set of pairwise comparable faces. First suppose the colors are vertices, edges and triangles. The three primary selectors have translations
$$U_i=t_i u_v,\qquad 0\le t_i\le1,$$
using one rational direction per label $v$ with its $i$th coordinate one and the others in $(0,1)$. Include zero, also for an empty color. Use a duplicate edge selector with new directions, and the fifth mover for $(t_1,t_2,t_3)$, tying its coordinates to the primary selectors by equality tests. These supply all orientation certificates.

Keep the [duplicate synchronization and two independent displacement tests](ray_hardware.md#rejecting-the-wrong-pair) on pairs involving an edge. In brief, test the difference of the two edge selectors against the union of segments from zero to corresponding direction differences. This enforces equal masses and equal positive labels for generic choices. Against each other color, both edge selectors must produce a difference in the union of triangles from zero to an allowed pair of signed directions, including all single-color segments. False positive pairs require two identical determinant ratios, excluded by genericity. This only uses $t_i+t_j\le1$ and works in either order of subtraction. All generic requirements below can be imposed simultaneously.

One pair remains. If a vertex $v$ outside a triangle $w$ is selected with both masses positive, no edge can be comparable to both. Consequently **the edge mass must vanish**. The only place to eliminate this error is on the boundary where the vertex and triangle use all the available mass.

## List the dangerous ratios

Write $A_v$ for a vertex direction and $B_w$ for a triangle direction. Assume every three distinct directions are independent and every two are independent. For a forbidden pair $(v,w)$ and allowed pair $(a,b)$ solve
$$
s A_v-(1-s)B_w=x A_a-y B_b,\qquad 0<s<1,\quad x,y>0 .
$$
Pairs sharing an endpoint and single-color witnesses are impossible by independence. For four distinct directions the homogeneous dependence is unique up to scale. Hence at most one displayed solution exists, and it is rational. For every solution record
$$
\text{actual fraction }s,\qquad
\text{rival fraction }r=\frac{x}{x+y},\qquad
\text{rival scale }m=x+y .
$$
Fractions measure the share of the two-color sum assigned to the first color. Record all solutions, including those with $m>1$. We will arrange that the list of actual fractions and the list of rival fractions are disjoint. This is the only extra generic requirement.

### Why the lists can be separated

For any four distinct columns consisting of two directions of each color, let $c$ be their null vector of signed maximal minors. The positive mass ratio for a pair of columns $i,j$ of different colors is $-c_i/c_j$, with first color in the numerator. This handles both the actual and rival pairs, independent of which side of the equality they occupy. Equality of fractions is equivalent to equality of ratios.

Compare an actual ratio and a rival ratio. Their designated pairs differ since one is forbidden and the other allowed.

* If the four-column sets differ, vary a column in the first set absent from the second. The first ratio varies nontrivially. For a designated column this follows because it occurs in just one of the two determinants. The supporting plane of the other pair cannot have normal parallel to its designated axis, since the other pair has a column with coordinate one on that axis. For a nondesignated column the two determinants are independent linear forms on that column by independence of the remaining three. Their ratio cannot be constant on an open square at coordinate one, which spans three-space.
* If the sets agree, the null vector can be prescribed sufficiently freely to separate all four pair ratios. To verify the polynomial is nonzero it suffices to work over the real coordinate planes without the open-square bounds. Order columns with first color first. Prescribe null vector $(2,5,7,11)$. In the first designated row use $(1,1,p,q)$ orthogonal to that vector with $p\ne q$. In the other designated row use $(a,b,1,1)$ orthogonal to it. These rows are independent, so complete them to a basis of its orthogonal complement with the remaining row. This matrix has the required fixed coordinates and distinct ratios.

After clearing denominators, every unwanted equality therefore excludes a proper polynomial zero set. Finitely many such sets cannot cover the open product of direction squares. Rational directions exist and can be found by enumeration with exact determinant tests. This works for any two distinct designated axes.

## Change the mass surface

Choose a rational $0<\epsilon<1$ strictly below every recorded $m$, or $1/2$ if there are no records. Take the two endpoints 0 and 1 together with all recorded fractions in sorted order, removing duplicates. At a fraction $z$ put
$$
P_z=\rho_z(z,1-z),\qquad
\rho_z=\begin{cases}\epsilon& z\text{ is a rival fraction},\\1&\text{otherwise}.\end{cases}
$$
Join successive points by straight segments. Consecutive directions span a sector in the positive quadrant, so every nonzero nonnegative ray meets the polygonal chain exactly once. The triangles from zero to successive points fill a star-shaped region $D$ inside the usual unit triangle. Define $g$ on each sector to be the linear form taking value one at the two chain endpoints. Then $g$ is continuous, positively homogeneous, piecewise linear, and satisfies
$$
D=\{(a,b)\ge0:g(a,b)\le1\},\qquad
a+b\le g(a,b)\le(a+b)/\epsilon .
$$

Make two changes to the five bodies.

1. On the mass mover impose $g(t_1,t_3)+t_2=1$ with nonnegative coordinates. This surface is a union of triangles from the edge unit vector $(0,1,0)$ to consecutive chain points in the plane $t_2=0$. Thus all pieces have the common point required by the hardware theorem.
2. On $U_1-U_3$ allow the union over all comparable pairs $(a,b)$ of the linear images of $D$ under $(x,y)\mapsto x A_a-y B_b$. Include all single-color segments. Every constituent triangle or segment contains zero.

All intended choices pass. A surviving forbidden pair would have $t_2=0$, so $(t_1,t_3)$ lies on the chain. Dividing its displacement identity by $t_1+t_3$ gives one of the recorded solutions. At its actual fraction $s$ the chain has total mass one. Thus the rival witness must use total mass $m$ at fraction $r$. The region $D$ allows only mass at most $\epsilon<m$ there. This contradiction rules out every extra pose at zero trim.

To identify the registered space, start with ordinary barycentric masses $p_1,p_2,p_3$ on a chain. Divide them all by $g(p_1,p_3)+p_2$ to obtain the new masses. The denominator is positive, and the inverse divides by the ordinary coordinate sum. Both maps respect faces, zero masses and labels. The scaled directions and the mass mover give a continuous bijection onto the zero-trim poses. Compactness gives the homeomorphism. The hardware theorem now supplies the strong deformation retraction and the open range of trims. In particular a registered straight segment within one sector maps to a straight segment up to reparametrization by this central projection. A rational polygonal loop in the subdivision therefore has a rational polygonal representative after cutting at sector boundaries.

## Higher dimensions

With $k=d+1$ colors leave only the two extreme colors unduplicated. A vertex outside a top face has no common comparable label of intermediate size. Thus the same proof applies, with every intermediate mass forced to zero at a forbidden extreme pair. Every other pair has at least one duplicate and uses the independent tests as before.

Order the masses for the [partial sum movers](ray_hardware.md#the-sum-and-its-orientation-certificates) with the two extreme colors first. Call the reordered masses $a_1,\ldots,a_k$. Use the designated axes of that construction, so the first two are distinct. For $k>3$ replace just the first sum triangle by
$$\{(x,y,g(x,y)):(x,y)\in D\}.$$
It is a union of triangles through zero. The remaining movers sum as before to impose $g(a_1,a_2)+a_3+\cdots+a_k=1$. For $k=3$ use the final mass surface directly as above. All ordinary pair sums are at most one. The count is
$$ k+(k-2)+(k-2)=3d-1 $$
for primary selectors, duplicates and mass movers respectively. Empty colors are fixed at zero by the unary tests. The same construction can be padded to three colors for a nonempty lower-dimensional input.

## Four movers by ordering the stroke limits

Now remove the duplicate altogether. The three selector axes are respectively $1,2,3$, as in the original four-body construction. List the actual fractions $s$, rival fractions $r$ and rival scales $m$ **separately** for each pair of colors $12,13,23$, using the same signed displacement equation as above. Use generic rational directions, so the actual and rival lists are disjoint within each pair. If a pair has no records its lists are empty.

Use ordinary barycentric coordinates $\tau_i$ on the closed triangle $\Delta$, writing $b_{ij}=\tau_i+\tau_j$. Each fraction $z$ for pair $ij$ cuts a line segment
$$\tau_i=z b_{ij}$$
from the opposite corner to the corresponding point on side $ij$. Name the actual lines $A_{ij}$ and the rival lines $R_{ij}$. Coincident lines of the same type can carry multiple records. Take all these lines, cut at their crossings, and triangulate the resulting polygons without introducing new vertices.

We may require **no concurrent lines of three different pairs in the interior**. Such a concurrence would require $r_{12}r_{23}=r_{13}$ for three positive mass ratios, here written as ratios of coordinates rather than fractions. Each ratio is a quotient of two signed three-column determinants. After clearing denominators this is a proper polynomial condition. To see it, make just one determinant from pair $12$ vanish. Choose its three columns on the plane $x+y+z=0$ in their respective designated coordinate slices, pairwise independent. This is possible by avoiding finitely many points of the slice lines. Choose the other columns successively so every other triple is independent, by avoiding finitely many planes in each affine slice. The other determinant from pair $12$ uses a different triple, and all determinants for $13,23$ involve color three. Thus only one product vanishes. As before these specializations need only respect the fixed coordinates for the polynomial argument. We may now impose all finitely many exclusions in the open direction squares.

### The three inequalities

Choose a continuous function $h\ge1$ affine on each small triangle, to be specified at its vertices. Register
$$t_i=\tau_i/h(\tau).$$
This is a homeomorphism onto a rational polyhedral surface when the vertex values of $h$ are rational. Its inverse divides by the ordinary sum. Indeed on each small triangle the image is the triangle of the scaled vertices, since dividing an affine combination by the same combination of the positive heights just reweights its coefficients.

For each pair $ij$ let $D_{ij}$ be the projection of this whole surface on coordinates $i,j$, filled radially to zero. Concretely it is the union of the convex hulls of zero with the projected small triangles. Use the linear images of $D_{ij}$ for the allowed label pairs and include the single-color segments as before. Every constituent polytope contains zero.

Fix a stroke limit $\epsilon_{ij}\in(0,1)$ for each pair. Impose
$$ h\ge b_{ij}/\epsilon_{ij}\quad\text{on }R_{ij},\qquad
 h=1/\epsilon_{ij}\quad\text{at its endpoint on side }ij .$$
It follows that $D_{ij}$ has **exactly** total mass $\epsilon_{ij}$ as its maximum on each rival ray. A projected point of positive sum on that ray must come from the corresponding line, and equality is attained at the side. Radial filling preserves the bound.

Consequently for an actual forbidden pair of positive colors $i,j$ a given record accepts precisely when
$$
\tau\in A_{ij}\text{ for that record},\qquad
h(\tau)\ \ge\ m b_{ij}/\epsilon_{ij}.
$$
Indeed the witness must use the rival ratio with total mass $m b_{ij}/h$. There are no other positive witnesses by the list construction. This criterion includes equality.

### Assigning the heights

Take height one at the three corners and at every actual side endpoint. Use $1/\epsilon_{ij}$ at each rival side endpoint. Choose every $\epsilon_{ij}$ strictly below one and every $m$ in its own list. All actual records then fail at their side endpoints. Choose the constants in this order.

1. Choose $\epsilon_{12}$. Set a baseline $H>1$ larger than $1/\epsilon_{12}$ and every $m/\epsilon_{12}$ on that pair.
2. Choose $\epsilon_{13}$ so small that $m b_{13}/\epsilon_{13}>H$ for every record at each crossing of its $A_{13}$ with $A_{12}$. The list is finite and all these sums are positive.
3. Choose $\epsilon_{23}$ so small that $m b_{23}/\epsilon_{23}>\max(H,1/\epsilon_{13})$ for every record at **every interior crossing** on its $A_{23}$.

At each interior crossing set the height to the maximum of $H$ and all $1/\epsilon_{ij}$ for rival lines passing through it. All choices can be rational. Interpolation gives the required rival inequalities along the full lines, since both sides are affine on each cut segment. At a crossing of $A_{12}$ and $A_{13}$ the height is exactly $H$ by nonconcurrence. At a crossing on $A_{23}$ it is at most $\max(H,1/\epsilon_{13})$, since $R_{23}$ cannot meet that line in the interior.

It follows that two forbidden pairs cannot pass simultaneously. At a crossing involving an actual $23$ line, that record fails. At a crossing of actual $12$ and $13$ lines, the $13$ record fails. This checks every combination of witnesses.

For a **single** forbidden pair the following extra check is essential. Rejecting only the crossings could split a branch into disconnected pieces.

* On $A_{12}$ the acceptance inequality holds strictly at the opposite corner and at every interior crossing by the baseline, then fails at the side. By piecewise affinity it holds on a single initial interval from the corner.
* On $A_{23}$ it holds strictly at the opposite corner, fails at every interior crossing and fails at the side. Again it holds on a single initial interval.
* On $A_{13}$ the inequality could hold on many pieces. But a vertex outside a triangle has no common edge, so it cannot be the only forbidden pair in the interior. At the side all witnesses fail.

The corner itself has both masses zero and is interpreted as an ordinary registered vertex. For $12$ the common neighbor of a vertex outside an edge can only be their union triangle. For $23$ the common neighbor of an edge absent from a triangle can only be their one shared vertex. Thus either there is no branch or the interval attaches to a unique registered vertex. Multiple records on the same line for the same labels give the longest such interval. All these closed intervals are disjoint off the registered copy because positive labels, the unique bad pair and its fraction are determined by the pose. Shrink each interval toward the corner in $\tau$ coordinates. Finite closed gluing gives a strong deformation retraction fixing the registered copy. No isolated components remain.

### Enforcing the mass surface using only unary tests

The surface need not itself be a union of triangles through a common point. Here is a general way to impose it with several tests on the same mass mover, all against the enclosure.

Write $\Sigma$ for the union of scaled triangles $F$ just constructed. One test allows the solid $W=\bigcup_F\operatorname{conv}(0,F)$. For a rational apex $a$ an additional test allows
$$W_a=\bigcup_F\operatorname{conv}(a,F).$$
All tests contain $\Sigma$, and each meets the common-point hypothesis separately. Finitely many apices suffice to exclude every point of $W\setminus\Sigma$.

First take $x\in\Sigma$ and $a=2x$. If $x\notin F$, then $x\notin\operatorname{conv}(a,F)$ because the only surface point on the ray through $x$ is $x$ itself. So these finitely many hulls miss a neighborhood of $x$. If $x\in F$, the hull stays in the cone over $F$ and on or beyond its outer plane. Indeed that plane is given by a linear functional equal to one on $F$ and two at $a$. Inside that cone the solid $W$ stops exactly at $F$. Thus near $x$ the test eliminates every nonsurface point of $W$. For a rational apex choose $2x'$ with $x'$ rational and sufficiently close to $x$ in the same smallest face of the surface triangulation. All incident triangles still contain $x'$ and all the nonincident hulls still miss a neighborhood of $x$.

For $x\in W\setminus(\Sigma\cup\{0\})$, take $a$ twice the unique surface point farther along its ray. Now $x\notin W_a$ by the same ray argument. At zero take any strictly positive apex. These exclusions are open and persist under sufficiently close rational approximation. A finite subcover of the compact $W$ proves the assertion. One may also search over finite rational apex lists, testing the polyhedral set difference by linear inequalities.

This implements the entire algebraic model with four movers. Apply the hardware deformation to the whole captive region and then the interval collapse. The latter need not preserve an extra observation or motion cost. The four-mover theorem allows those attached intervals before collapse, whereas the five-mover theorem eliminates every extra solution of its zero-trim equations.

## Exact checks on three examples

### Five movers

Use the primary quadratic directions in [the earlier checker](../../lab/test_four_bodies.py), taking its lexicographic orders. The two fraction lists are disjoint on each of these examples. The choice $\epsilon=1/2$ removes all the listed coincidences without changing a single direction.

| Triangle facets | Positive witness records | Smallest rival scale | Full-scale hits before | After |
|---|---:|---:|---:|---:|
| 012 and 023 | 3 | 90436/99271 | 2 | 0 |
| 012 and 345 | 6 | 1024519/1122946 | 3 | 0 |
| Boundary of 0123 | 16 | 10031/11374 | 8 | 0 |

To reproduce, run this in Python from the repository root. Each witness is computed by a three-column solve. The assertion checks the third coordinate as well.

~~~python
from itertools import combinations, product
from lab.test_four_bodies import F, faces, marks, det, scaled, sub

examples = [[[0,1,2],[0,2,3]], [[0,1,2],[3,4,5]], list(combinations(range(4),3))]
for facets in examples:
    groups = faces(facets)
    V, _, T = groups
    u = marks(groups)
    rows = []
    for v, w, a, b in product(V, T, V, T):
        if v < w or not a < b or v == a or w == b:
            continue
        den = det(u[a], u[b], u[v])
        ratio = det(u[a], u[b], u[w]) / den
        if ratio <= 0:
            continue
        s = ratio / (1 + ratio)
        point = sub(scaled(u[v], s), scaled(u[w], 1-s))
        x = det(point, u[b], u[v]) / den
        y = -det(u[a], point, u[v]) / den
        if x > 0 and y > 0:
            assert point == sub(scaled(u[a], x), scaled(u[b], y))
            rows.append((s, x/(x+y), x+y))
    left, right, masses = map(set, zip(*rows))
    assert left.isdisjoint(right) and len(left) == len(rows)
    print(len(rows), min(masses), *(sum(m <= h for _, _, m in rows) for h in (1,F(1,2))))
~~~

### Four movers

The directions can matter. For the disjoint triangles the preceding quadratic directions have five fractions shared by the two lists on pair $12$. The four-mover argument uses disjoint lists for **every** pair. For a second exact arithmetic check use the [integer recurrence from the hardware example](ray_hardware.md#finite-direction-search-and-check) for the primary directions, starting over at 71 for each example. The record counts and numbers of interior crossings are as follows.

| Triangle facets | Pair 12 | Pair 13 | Pair 23 | Crossings checked |
|---|---:|---:|---:|---:|
| 012 and 023 | 18 | 1 | 4 | 376 |
| 012 and 345 | 63 | 2 | 4 | 1,544 |
| Boundary of 0123 | 29 | 9 | 29 | 5,452 |

For reproduction, run the same record calculation on all three pairs. Take the union of actual and rival **ratios** for each pair. Check disjointness of the two types and exclude a product of a $12$ ratio and a $23$ ratio equal to a $13$ ratio. For any two pairs and one ratio from each, solve those two coordinate ratios and normalize the three coordinates to sum to one. This gives one crossing. For each stroke limit in order take half the smallest of one and all its strict upper bounds in the assignment above. Use $H=2\max(1,\max m_{12})/\epsilon_{12}$. At all crossings the rival inequalities hold. The $12$ actual records pass wherever present, the $23$ actual records fail wherever present, and the $13$ actual records fail at all crossings with actual $12$ lines. There is no required status for $13$ at the other crossings.

Run **python -B lab/test_fewer_selectors.py** for the [exact checks of both constructions](../../lab/test_fewer_selectors.py) and the failing cases.

These checks do not validate the physical surfaces. Small stroke limits or very close fractions can require fine profile details. The result gives no minimum printable feature size, optimal mover count, physical trial or historical priority claim.
