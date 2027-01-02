# Three readings from one loose body

One polyhedron can carry a choice among finitely many spatial rays, with an adjustable weight along the chosen ray. Another such body can test the difference of their positions in three coordinates. **Every finite simplicial complex of dimension $d\ge2$ can be retained with $3d$ loose moving polyhedra and a connected enclosure**, using extra copies to reject conflicting readings. The guarantee covers the entire captive region, with positive clearance on the registered copy. A [different mass constraint](fewer_selectors.md) saves one mover in every dimension above one and two movers in dimension two if additional intervals can be contracted.

## The hardware theorem

Use translation variables $q_i\in[-1,1]^3$ and the fixed $q_0=0$ for the enclosure. Require finitely many tests
$$q_i-q_j\in T,\qquad i\ne j,$$
where each $T$ is a finite union of compact rational convex polytopes **with a common point within that test**. Different tests can have different common points. Several tests on the same pair are allowed. A test against the enclosure is unary.

Assume the movers can be ordered so each has one of these certificates.

1. A unary test confines it to finitely many closed segments from zero. A single point at zero works too.
2. In each of two distinct coordinate directions, its coordinate equals the corresponding coordinate of an earlier variable, possibly plus a rational constant. The two earlier variables can be different, and the enclosure counts as earlier. Use plane sections of a large box for these tests.

For a nonempty solution set there is a realization with **one connected moving polyhedron per variable and one connected fixed enclosure**. At registration the bodies translate by their $q_i$ with original orientations. Every registered pose has positive clearance. The registered copy of the solution set is a strong deformation retract of the entire captive region. Captivity follows from collision alone for continuous motion starting there. The claim holds with or without boundary contact and on an open box of independent small trim offsets in the [calibrated model](loose_path.md#how-to-open-the-mechanism).

Moves allow arbitrary simultaneous rigid motion. Read the registered translations and use the continuous retraction to correct poses away from registration. A goal may be another registered pose or a family of paths to it. Reversal resets a play. The [closed tests and path guarantees](loose_path.md#a-single-collapse-at-all-small-clearances) transfer, with no charge for moving hidden parts. There is no bound here on raw marker travel, number of facets, packing size or required precision.

**Four-body interface.** For $i=1,2,3$ let $q_i=t_i u_{v_i}$ for a choice from a finite list with $u_{v_i}\in[-1,1]^3,\ u_{v_i}[i]=1$ and $0\le t_i\le1$. Include zero even for an empty list. Use a fourth body $c$ with the unary triangle $c_i\ge0,\ \sum c_i=1$, imposing $(c-q_i)[i]=0$ for all three directions. All four bodies have the required certificates. For any list of allowed pairs the test on $q_i-q_j$ can use the union of triangles
$$\operatorname{conv}\{0,u_v,-u_w\}$$
for listed pairs, plus the single-color segments. They all meet at zero. The hardware realizes **these displacement tests**. Different pairs can give the same displacement. The separate four-body argument treats the resulting extra poses.

## Small rotation and the local error bound

First build a zero-trim mechanism permitting boundary contact. Use the square rings and shell of the [loose path proof](loose_path.md#first-lock-the-orientations-at-zero-gap), with one level per mover and allowance $[-1,1]^3$ on every tray. Write the pose of a point $p$ on a mover as
$$p\longmapsto p+q+(U-I)(p-o),$$
where $o$ is its ring center and $U\in SO(3)$. Use the sup norm and its induced matrix norm unless indicated otherwise. Take the same compact chart with $\alpha=\|U-I\|\le1/8$, $\|q\|\le R/8$, and all eight reference corners in the assigned tray enlarged by $1/4$. Choose the outer half-width $R$ last. At zero trim all eight corners of a legal pose in this chart lie in the unenlarged tray since they are well outside the central shaft and cannot enter shell material.

The corner half extents $E_i=R(|u_{i1}|+|u_{i2}|)+|u_{i3}|$ obey $E_1,E_2\le R+1,\ E_3\le2$. Thus $|u_{31}|+|u_{32}|\le2/R$ and by orthogonality $|u_{13}|,|u_{23}|\le2/R$. Putting $a=|u_{12}|$ gives $a-a^2\le1/R+4/R^2$ since $1-u_{11}\le a^2+u_{13}^2$. For $R>100$ this gives $a<2/R$, and likewise for $|u_{21}|$. Diagonal losses are at most $8/R^2$. Hence
$$\alpha\le6/R,\qquad \|q\|\le1+8/R.$$
The second estimate uses $E_1,E_2\ge R-8/R$ and $E_3\ge1$. Once rotations are eliminated the tray gives exactly $q\in[-1,1]^3$.

Use the [common-point displacement construction](track_dimension.md#an-exception-in-every-dimension) at thickness zero on the working box $D=[-6,6]^3$. Choose the plane tests on the full relevant section of $D$. Build patches in a larger cube containing $D$ and the common point in its interior. Each test gives a finite bank of fields with full-dimensional closed patches $Q$. Their interiors cover the complement of $T$ in $D$ and miss $T$. In each field the first body contains $-Q/2$, the second contains $Q/2$, measured from a common field origin. The swept rods and attachments preserve every displacement in $T$ at the original orientations. This uses the displacement obstacle operation of [Lozano-Pérez](https://dspace.mit.edu/entities/publication/b9b90ab6-10d9-4934-8d7e-5eedd65680d6).

For each orientation certificate put its new mover on the first side, reversing the set if needed. Whenever its other body is upright, the displacement of a bank origin $v$ relative to that body is
$$d_v=q_i-q_j+(U-I)(v-o).$$
Choose $R$ greater than 100 times the largest distance from a ring center to its moving bank origins and cores. Thus $d_v\in D$. There is a constant $K$ independent of the placements of the repeated banks such that at a legal pose
$$\operatorname{dist}_\infty(d_v,T)\le K\alpha.$$

Indeed write the facets of each patch as $a\cdot d\le b$ with $\|a\|_1=1$. On $D$ use
$$f(d)=\max\left(0,\max_Q\min_{(a,b)\text{ of }Q}(b-a\cdot d)\right).$$
This is piecewise affine with zero set $T\cap D$. If $f(d_v)>2C_0\alpha$, the two interior points $\pm d_v/2$ in a maximizing field would give interior overlap. Before local rotation they match, and the first point moves by at most $C_0\alpha$ relative to its bank origin while the second has interior margin at least $f(d_v)/2$. Here $C_0$ bounds all local first rod points relative to the bank origin, fixed before placing any banks. Triangulate the affine regions in $D$. For smallest positive vertex value $m$, the total weight of positive vertices in a simplex is at most $f/m$. Discarding them and normalizing the other weights gives distance at most $12f/m$ from the zero set, using the box diameter if all weight is on positive vertices. Thus $K=24C_0/m$ suffices. We only need this estimate for the ray and plane certificates.

## Repeated contacts fix the rotations

For a ray certificate with $M$ segments use $3M+1$ identical banks, counting the isolated zero as one degenerate segment when needed. For each coordinate certificate use four identical banks. Other tests need only one bank. Number all banks globally by distinct positive integers $h$. Put their reference origins at
$$v_h=L b_h,\qquad b_h=(h,h^2,h^3).$$
Every four $b_h$ are affinely independent by the Vandermonde determinant. Let $D_*$ bound the norms of the inverses of all matrices of three column differences from a fourth among these points. These constants are fixed before $L$.

For the ray certificate at least four actual displacements $d_{v_h}$ are within $K\alpha$ of a single supporting line. Use any fixed line through the point in the degenerate case. Let $P$ be Euclidean orthogonal projection perpendicular to that line, with $\|P\|\le2$. Subtracting the first sample from each of the other three cancels both translation and center. If $B$ is the matrix of the three column differences of the $b_h$, each entry of $P(U-I)B$ has absolute value at most $4K\alpha/L$. Hence
$$\|P(U-I)\|\le12KD_*\alpha/L.$$
For a coordinate certificate all four samples are close to its plane. Use projection onto the corresponding coordinate axis instead. Combining the two row bounds gives the same estimate for projection onto their coordinate plane.

In either case $P$ has rank two. A nonidentity rotation difference $U-I$ maps the plane perpendicular to the rotation axis onto itself by a Euclidean similarity of ratio $\beta=2|\sin(\theta/2)|$. This plane intersects the range of $P$ in at least a line. Thus the Euclidean operator norm of $P(U-I)$ is $\beta$, whereas $\alpha\le\sqrt3\,\beta$. Conversion back to the induced sup norm gives $\|P(U-I)\|\ge\alpha/3$. Choose $L>36KD_*$ for all certificates. The two bounds force $U=I$. Induction locks every orientation without requiring any unprocessed mover to stay upright.

## Joining the solids

Spatial duplication has to keep every bank accessible to its own supports. Here is one layout. All choices can be rational.

1. Use a common spacing unit $B>40$ and the [rod and backing dimensions](exact_rods.md#joining-the-contacts) in each bank, with $B$ also larger than the patch radii. Put fields in a horizontal row. At vertical offsets $-H,H$ from the bank center take the lower and upper backings of thickness $2B$, with $H>10B\max_e|e_z|+10B$ for the rod directions normalized there. Include the usual horizontal margins. The terminal convex attachments overlap both their rods and their backings in positive volume.
2. Choose a common $X$ larger by at least $20B$ than all horizontal bank and backing extents before adding supports. Extend only the lower backing to local $x=-X$ and only the upper to $x=X$, along local $y=0$, using beams of half-width and half-thickness one. Run a vertical mast upward from each end at these offsets. The lower mast misses the upper backing by the overhang, and both miss the contact fields. Choose $L>10X$ as well as satisfying the rotation bound. All mast first coordinates are then separated by at least $2X$, and distinct banks have disjoint first-coordinate ranges even allowing the strokes. These masts are excluded from $C_0$.
3. Above all banks give the enclosure and then each mover its own horizontal support level, with initial gap and level spacings at least $10B$. End each mast at its owner's level. From there run a beam parallel to $y$ to $y=-B$. Join these ends by a trunk parallel to $x$ on that level at $y=-B$. Use half-widths one throughout and extend joins into each other. Only masts and the posts below cross other support levels. Masts have distinct first coordinates and positive second coordinates. Thus they miss other owners' beams and trunks.
4. At its own level extend mover $i$'s trunk to $x=-10Bi$. Run a short beam from there to $y=-3B$ and take the post upward from that point. These posts stay behind all trunks and away from other short beams by the distinct first coordinates. The fixed trunk on the lowest support level extends toward positive $x$ to $R+2B$, joining the shell inside its wall. It misses all rising masts because their second coordinates are positive.
5. Place the ring levels above the support levels with the same $10B$ separations. Center each on the vertical axis. Join each post at its ring level with a bridge toward $y=-3R/4$. Use the [free plate widths](free_plate.md#one-ring-on-each-body) for posts and bridges, square rings of half-thickness one with inner half-width $R/2$, and the same open central shaft of half-width $R/3$. Set the outer shell half-width to $R+3B$. Extend the shell $4B$ past the highest ring and at least $4B$ below the lowest field, and the posts $8B$ past the highest ring. Choose $R$ last, more than 100 times the largest mover extent about its own ring center before rings and bridges, and large enough for all preceding bounds. Every support except the fixed trunk extension and ring assemblies fits deep inside the shaft. Each post crosses other rings inside their holes. The bridges miss other posts by first-coordinate separation.

The upright motions have no accidental interference. At zero trim the legal set in the compact chart is precisely the registered solution set. It lies strictly inside that chart. All material is a finite union of full-dimensional polyhedra with positive-volume joins, using the [overlapping shell decomposition](loose_path.md#how-to-open-the-mechanism). Apply the [small-trim collapse](loose_path.md#a-single-collapse-at-all-small-clearances) to these pieces. This permits positive clearance on the registered copy and removes the need for exact orientation during actual play. The argument gives no tolerance to arbitrary surface replacements.

## Three movers per dimension, with no extra components

Here is an application where all conflicts in the displacement tests can be ruled out. Start with a finite simplicial complex of dimension $d\ge2$. In its barycentric subdivision a vertex names a nonempty face and its color is the size of that face. A collection is a simplex exactly when each pair is comparable by inclusion. Set $k=d+1$. As in the [eleven-body construction](eleven_bodies.md), the target data are masses $t_i\ge0$ summing to one and one vertex $v_i$ for every positive color, all chosen pairs comparable.

Give each color $i$ a designated coordinate $a_i\in\{1,2,3\}$ as specified below. Choose a rational direction $u_v$ for each vertex of that color, with coordinate $a_i$ equal to one and the other two components freely chosen in $(0,1)$. Take another, independently chosen direction $w_v$ with the same unit coordinate for every color **except the last**. Use $2k-1$ movers with unary ray tests
$$U_i=t_i u_{v_i},\qquad V_i=t'_i w_{v'_i}\quad(i<k),$$
where $U_k$ is also present and any zero vector is allowed. All weights are in $[0,1]$. To synchronize the two copies impose
$$U_i-V_i\in\bigcup_{v\text{ of color }i}[0,u_v-w_v].$$
Include zero. Coordinate $a_i$ forces $t'_i=t_i$. At positive mass this forces $v'_i=v_i$ if every $u_v-w_{v'}$ for $v\ne v'$ is noncollinear with every nonzero $u_z-w_z$ of that color and none of the differences vanish. These are generic conditions on planar differences. Even if $z=v$ or $z=v'$, one independent endpoint can vary in an open square off the prescribed line.

### The sum and its orientation certificates

Take $k-2$ further movers $C_h$, $1\le h\le k-2$. Order their three coordinates as $(1,2,3)$ for odd $h$ and $(3,2,1)$ for even $h$. In that local order the first two coordinates read the partial sum $t_1+\cdots+t_h$ and the next mass $t_{h+1}$. To enforce this, match the first coordinate to $U_1$ on axis one at the first step, then to the preceding mover's output on its actual axis. Match the second coordinate to $U_{h+1}$ on axis two. These two equalities are the orientation certificates.

If $h<k-2$, the unary test on $C_h$ is the triangle $(x,y,x+y)$ for $x,y\ge0,\ x+y\le1$ in local order. At the last step use $(x,y,1-x-y)$ instead, and match the output to $U_k$ on its corresponding axis. Thus set $a_1=1$, $a_2=\cdots=a_{k-1}=2$, and $a_k$ to the last output axis. This construction works also at $k=3$ with just the final triangle. All masses now sum to one.

### Rejecting the wrong pair

For each $i<j$ impose two displacement tests. For $U_i-U_j$ allow the triangles $\operatorname{conv}\{0,u_v,-u_w\}$ for comparable pairs of the two colors. For $V_i-U_j$ use $\operatorname{conv}\{0,w_v,-u_w\}$ for the same pairs. Include all the single-color segments from zero, even for unmatched vertices. This explains why the last color needs no second copy.

Every intended pair passes using its actual masses. Suppose a forbidden pair $v,w$ with positive masses passes the first test. Require all triples of distinct direction variables to be linearly independent. This is generic even when their designated coordinate is the same, since an open square in a coordinate plane at height one spans three-space. Therefore a single-color segment cannot witness the test. A witnessing triangle for a pair $v',w'$ cannot share just one vertex with the true pair either, as the unmatched positive coefficient would have to vanish. The same observations apply to the second test.

For the first witness write $n=u_{v'}\times u_{w'}$. For a possibly different second witness $v'',w''$ put $n'=w_{v''}\times u_{w''}$. The two plane equations require
$$
\frac{t_i}{t_j}
=\frac{n\cdot u_w}{n\cdot u_v}
=\frac{n'\cdot u_w}{n'\cdot w_v}.
$$
All displayed factors are nonzero. Hold every direction except $w_v$ fixed. Neither normal uses $w_v$, since the second witness has $v''\ne v$. The last denominator varies nontrivially on the open square for $w_v$. Otherwise $n'$ would be parallel to axis $a_i$, impossible since $w_{v''}$ has component one on that axis. Thus the coincidence is a proper polynomial condition after clearing denominators. Avoid all such conditions at once, together with the earlier finitely many exclusions. Rational choices exist by density and can be found by enumeration with exact determinant checks.

There are now no extra solutions. Each point of a simplex gives the corresponding scaled directions and partial sums. These maps are affine on simplices, agree at zero mass and recover every feasible tuple uniquely. The continuous bijection from the compact subdivision is a homeomorphism. The total is
$$ (2k-1)+(k-2)=3d.$$
In particular **six moving bodies suffice in dimension two**. No separate selection of accessible components is needed. The construction is a mathematical upper bound. Assembly, friction, physical testing, formal verification, optimality and historical priority remain outside the claim.

### Finite direction search and check

If there are $N$ direction variables, the forbidden equations consist of at most $N^3$ triple determinants, $N^2$ squared difference norms, $N^3$ planar difference determinants and $N^6$ cross-multiplied ratio coincidences. Each has degree at most six. Their product is nonzero of degree at most $24N^6$. It cannot vanish on a product grid of $24N^6+1$ distinct values per free coordinate, by applying the univariate root bound one variable at a time. Thus denominator $24N^6+2$ suffices for the directions. This does not bound the denominators needed in the hardware.

For a reproducible check use two disjoint triangles on vertices $0,1,2$ and $3,4,5$. List faces by increasing size and then lexicographic order. Generate $u$ in that order and then $w$ in the same order skipping the two maximal faces. Start at $x=71$ and replace $x$ by $(x^2+17)\bmod 1000003$ at every coordinate, even the designated ones. Use the new value divided by $1000003$ except for the designated coordinates, which equal one. On the 26 integer triples after clearing that denominator, the minimum absolute determinant of three distinct directions is $56\,670\,026\,009\,568$. For each ordered triple $v,v',z$ of one duplicated color with $v\ne v'$, the planar determinant of $u_v-w_{v'}$ and $u_z-w_z$ is nonzero, 360 checks. For each forbidden pair enumerate ordered pairs of comparable witnesses on those colors, each witness sharing neither selected vertex. All 1,584 resulting cross-multiplications gave unequal products. The check exercises the label arithmetic only. Run [the exact determinant tests](../../lab/test_ray_hardware.py) with **python -B lab/test_ray_hardware.py**.
