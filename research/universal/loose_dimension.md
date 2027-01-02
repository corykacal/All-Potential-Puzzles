# How many loose bodies does topology cost?

**Every nonempty finite two-dimensional simplicial complex can be retained by at most 65 loose polyhedral movers in one connected enclosure.** The entire captive configuration space strongly deformation retracts to the registered complex. Permitting semialgebraic curved faces reduces the bound to **29**. In both versions the number of movers is independent of the number of vertices, triangles and holes. The [shared projection construction](eleven_bodies.md) improves both counts to eleven polyhedral movers. The larger designs here use only binary profile gates and are useful when one wants to avoid the three-coordinate contact banks.

More generally for dimension $d\ge0$ put $k=d+1$. The respective upper bounds are
$$5k-1+17\binom{k}{2}\quad\text{and}\quad 5k-1+5\binom{k}{2}.$$
These are construction counts. For graphs [two bodies already suffice](loose_path.md#two-movers-for-a-command-graph). The number of facets, separation between features, and precision needed for the contacts are unbounded here.

Choose a starting registered configuration. A move is any simultaneous continuous rigid motion avoiding collisions. The enclosure sets the frame. Read the registered coordinates described below, using the [continuous retraction](loose_path.md#a-single-collapse-at-all-small-clearances) to interpret play away from registration. A goal may be another registered pose, or a return loop which can be contracted with its base fixed. Reversing a path gives a reset. The resource being bounded is the number of moving bodies, with no time or travel restriction.

## Two readings per color

Barycentrically subdivide the input complex. A vertex $v$ now names a nonempty original face. Give it color $i$ equal to the size of that face. Vertices of a simplex have distinct colors. A collection is a simplex exactly when its members are pairwise comparable by inclusion.

Assign every such vertex a different prime $p_v$ and put $a_v=p_v/P$ for an integer $P$ larger than all the primes. Two marks are separated by at least $1/P$. For different colors the ratio $a_v/a_w$ identifies the ordered pair uniquely.

For each color reserve two bar readings $t_i,s_i$ in $[0,1]$. Test
$$
\sum_i t_i=1,\qquad (t_i,s_i)\in\bigcup_{v\text{ of color }i}\{(t,a_vt):0\le t\le1\}.
$$
Here $t_i$ is the barycentric weight, and $s_i$ selects a vertex whenever that weight is positive. At zero both readings vanish. Require also that for each pair of positive colors the selected faces be comparable.

These requirements realize exactly the subdivided complex by a homeomorphism. In each simplex send a vertex to its two nonzero entries $(1,a_v)$ at its color and extend linearly. The definitions agree on overlaps. The weights and positive labels recover the point uniquely, and every feasible tuple arises this way by the chain condition. A continuous bijection from a compact space to this subset of a box has continuous inverse.

## Charging for the hardware

Use the [profile circuit](profile_gate.md) with the ordered first-input fields of the [loose assembly](loose_path.md#first-lock-the-orientations-at-zero-gap). Each binary arithmetic operation costs a plate and a new output bar. Each planar set test costs a plate, comparing distance to that set, clipped at one, with a **single shared** zero-stroke bar. Sup distance to a finite union of rational segments and points is rational piecewise affine, by eliminating the segment parameter in linear inequalities and taking a minimum. Every test has a continuous extension across the entire input square.

The initial cost is $2k$ input bars, $k$ planar tests, one shared zero bar and $2(k-1)$ movers for the running average of the $t_i$, pinning its final value to $1/k$. For $k=1$ pin the input directly. This gives $5k-1$. Zero-stroke bars count as movers because they too are loose once gaps are opened.

For colors $i<j$ let $D_{ij}$ be the origin together with all segments from the origin to $(a_v,a_w)$ for comparable faces of these colors. To enforce comparability it suffices to test the point
$$t_i t_j(a_v,a_w)\in D_{ij}$$
when both weights are positive, with the origin otherwise. Distinct ratios prevent accidental acceptance.

### Curved faces

Compute $s_i t_j$ and $t_i s_j$ using two product gates. Apply one planar test for $D_{ij}$. This uses five movers per pair. The multiplication gates admit continuous semialgebraic faces with a piecewise affine modulus of continuity. The zero set and every intermediate reading are determined uniquely.

### Flat faces

The products can be avoided. The key is to copy each label to a smaller weight without dividing by a possibly vanishing coordinate. Set $u=\min(t_i,t_j)$ and $\lambda=1/(2P)$. Introduce two free auxiliary bars $w_i,w_j$ local to this pair. For each $h=i,j$ impose
$$
0\le w_h\le u,\qquad
\left(\frac{t_h+\lambda u}{1+\lambda},\frac{s_h+\lambda w_h}{1+\lambda}\right)
\text{ lies in the original color }h\text{ test}.
$$

If $u=0$ both auxiliary bars are forced to zero. Otherwise the slope in the second test differs from $a_v=s_h/t_h$ by
$$
\frac{\lambda |w_h-a_vu|}{t_h+\lambda u}\le\lambda<1/P .
$$
The slope must therefore be $a_v$ itself. This forces $w_h=a_vu$. Conversely those choices always pass. Test $(w_i,w_j)\in D_{ij}$ to finish. The auxiliary values are continuous even as a vertex disappears, since $0\le w_h\le u$.

| Per pair | Movers |
|---|---:|
| Minimum gate and its bar | 2 |
| Two auxiliary bars | 2 |
| Two triangular tests enforcing the bounds | 2 |
| Four weighted averages and their output bars | 8 |
| Two repeated color tests | 2 |
| One test for allowed pairs | 1 |
| **Total** | **17** |

Treat the auxiliary bars as additional primary inputs with the displayed tests. On the feasible set their uniqueness gives the required homeomorphism by projection. Every other wire is an acyclic evaluation. All operations in this version are rational piecewise affine.

## Opening the gaps

The [trim and orientation theorem](loose_path.md) now applies with no extra movers. Its registered graph includes every test plate, arithmetic wire and auxiliary bar. Under either contact convention and for sufficiently small positive trims it is a strong deformation retract of the captive pose space. Compatibility with a fixed finite list of closed semialgebraic tests and an open box of dimension offsets follows there. One can choose rational offsets and scale for the polyhedral version. This is a statement about calibrated trims. Arbitrary perturbations of the whole surface are outside this result.

## A fixed mechanism with an undecidable loop question

Every finite presentation has a finite simplicial model of dimension at most two with the specified fundamental group. Start with polygonal circles sharing a basepoint for the generators. For each nonempty relator map a subdivided circle along its edge word. Attach the mapping cylinder and cap the separate source circle by a cone. Each strip of the cylinder has a distinct source edge and maps onto a nondegenerate target edge. Subdivide the rectangular strips with private center vertices and triangulate the cap, keeping separate source circles. The cylinder and cap together impose exactly the relator by van Kampen.

Apply the 65-mover construction. Choose a finite presentation with undecidable word problem by [Novikov–Boone](loop_space.md#the-undecidable-question). The resulting **one fixed polyhedral assembly** has an undecidable based loop contraction problem, even when the input is a word in fixed registered polygonal loops. Indeed the registration of each generator is piecewise linear with rational coordinates in the flat construction. A null homotopy in the loose assembly projects to a null homotopy in the registered copy, and the converse holds by inclusion. A deformation cannot leave the captive region. For any allowed fixed calibration this reduction uses the same loops.

This concerns continuously deforming a prescribed closed motion. Reachability between registered seats remains a distinct problem. The [nine-reading result](group_axes.md) puts the group in a **space of paths** with travel restrictions. Here the group is in the **space of poses**, and no travel meters are needed.

[King](https://arxiv.org/pdf/math/9811138#page=3) and [Kapovich and Millson](https://arxiv.org/abs/math/9803150) give earlier universality results for linkages. The proposed bound here pays for the dimension in loose bodies and places the size of the input in the contact faces. The [exact arithmetic checks](../../lab/test_loose_dimension.py) exercise the two encodings and failures. No physical trial, Lean verification, minimality or historical priority is claimed.
