# Packing, matching and the route into a fit

**Try this with [False Twin](../puzzles/false_twin.md).** Put one dot on each identical piece, on the outward +z face of its local cube 001. Try to make the specified rectangular solid with all four dots on the same broad face. Next try two dots on each broad face, diagonally opposite. Both descriptions have exact geometric solutions. Only the second can be assembled from loose ideal pieces. The dots identify which physical fit to attempt.

This note develops the two tests behind that example. First identify every permitted placement. Then ask what can move between those placements. The dot rule, rail example, and applications of the site separation test below are project proposals or derivations. They make no historical priority claim. The general methods have precedents linked in the relevant sections.

## Distinguish the questions at the start

| Task | Known at the start | Required witness |
| --- | --- | --- |
| Pack | Inventory, allowed poses and container | Every required piece inside with disjoint interiors. Empty space is legal. |
| Tile | Region and allowed pieces | A packing whose union equals the region. State whether supplies are limited. |
| Match | Pieces with edge or face interfaces | A legal arrangement and a check of every required contact and boundary condition. |
| Dissect | One or more target shapes | A choice of cuts and congruent copies of the resulting pieces in each target. |
| Nest | Stock, candidate parts and objective | A feasible layout with a value. Optimality also needs a matching bound. |
| Assemble | Starting components, access, tools and allowed motions | A collision-free trajectory to some accepted fit. |
| Reconfigure | Initial fit and final condition | A path keeping all required constraints in force, including intermediate poses. |

A single kit may support several rows. Define whether the container remains present during movement. Specify free space for handoff, whether simultaneous motion is permitted, and which seams can open. For unilateral constraints such as a ratchet, reversing a successful disassembly may violate the assembly rules. See the [model contract](model_contract.md).

## Finite placement model

Let B be a finite set of target cells and p an allowed placement of a part. Retain its occupied cells, piece type, orientation, face labels and any hidden state that can affect the mission. Let xₚ be 1 when p is used and 0 otherwise. For exact filling require

$$
\sum_{p:\,c\in p}x_p=1\quad(c\in B),\qquad
\sum_{p:\,\mathrm{type}(p)=j}x_p=m_j .
$$

Here $m_j$ is the number of required copies of type j. Change the cell equations to upper bounds of one for spare space. If stock is optional, change only the corresponding inventory constraints and state the objective. For named parts give each a separate identity. With interchangeable copies, multiplying a solution count by all copy permutations usually counts the same physical layout repeatedly.

[Knuth’s Dancing Links](https://arxiv.org/abs/cs/0011047) describes exact cover with piece identities. For exact tilings, a branching question may be either “Which placement covers this unfilled cell?” or “Where can this required part still go?” Prefer few remaining options. With legal empty space, branching on a cell needs an explicit option to leave it vacant. A checker can verify any proposed layout by scanning its chosen placements. A claim of impossibility needs an obstruction or an exhaustive, reproducible case split.

**Simultaneous dissection.** For several targets give each its own placement variables and use the same unknown integer multiplicities $m_j$ in every inventory equation. Supply a finite catalog of allowed connected parts. Minimize $\sum_j m_j$ if the intended puzzle uses as few pieces as possible. This is exact for dissection along the given cell boundaries with the allowed catalog and independent rearrangement. Hinges, cut order, saw access, losses to kerf and a motion between the targets require further constraints. A common inventory can also become a [Ferry Relay](../puzzles/ferry_relay.md) challenge by choosing which lifts are allowed between packings.

### Symmetry and handedness

- A planar fixed piece only translates. A one-sided piece may also rotate. A free piece may additionally turn over. For square grids the respective orientation sets use 1, 4 or 8 transformations before deduplication.
- In a cubic lattice use the 24 determinant-positive signed permutations for physical rotations. The other 24 reverse handedness. A mirror is a different inventory item if no proper motion superposes the two. For an ordered noncoplanar quadruple of features the sign of its oriented volume is preserved by proper rotations. If the features are interchangeable, check all allowed correspondences before using this obstruction.
- Deduplicate orientations by the stabilizer of the whole decorated part. A square footprint can carry four distinct settings of a hidden contact. A square tray with a fixed inlet can have fewer symmetries than its outline.
- Global equivalence uses the group G preserving all fixed geometry, inventory, clues, controls, costs and goals. Count orbits by canonical representatives or by $|G|^{-1}\sum_{g\in G}|\mathrm{Fix}(g)|$. Dividing by the group size alone fails at symmetric arrangements. An ordered departure and arrival generally forbid exchanging the ends. A geometry-only quotient can merge opposite settings in [Two Cells](../puzzles/two_cells.md).

A proof that a grid suffices is part of the model. The corner argument in [False Twin](../puzzles/false_twin.md) covers exact filling of a rectangular solid by unions of congruent unit cubes. It does not imply that a loose part in a larger bin stays aligned. In a tray puzzle grid alignment may instead be an explicit rule or a consequence of physical rails.

## Matching interfaces and an exterior diagnostic

Treat a seam as a shared variable. Two neighboring placements must agree on the same seam value, after transforming both into the same world coordinates. For complementary connectors, invert the sign on the designated side before comparing. Reverse a directed edge word when opposing boundary traversals run in opposite directions. For a keyed 3D plug, rotate the entire pattern in the tangent plane using a specified face frame. A common normal alone loses the angle about that normal.

General compatibility may need a relation rather than equality. For each forbidden pair of selected placements impose $x_p+x_q\le 1$. Add boundary rules separately. If an exposed plug requires an actual mate, also require the sum of its compatible neighboring placements to be at least $x_p$. An empty adjacent cell otherwise passes a test that only rejects conflicts. This is a physical use of the correspondence between [edge matching and polyomino packing](https://erikdemaine.org/papers/Jigsaw_GC/). Abstractly compatible joints can still be impossible to seat through their available approach directions.

### Why the four dots work

Take the [two placement tables](../puzzles/false_twin.md#the-two-packings) and use their local coordinate conventions. The 3 × 4 × 2 bounding box of each part forces its short axis along the two-cell depth of the target. The dot therefore lies on an exterior face in every exact fit.

| Packing | Images of local +z for pieces 0, 1, 2, 3 | Dots observed from the two broad faces |
| --- | --- | --- |
| A | +z, −z, −z, +z | (0,0) and (3,3) on top, (0,3) and (3,0) below |
| B | +z, +z, +z, +z | All four corners on top |

Use a common x,y frame for both faces. The dot sits on a boundary face because the local cube 001 is in the upper layer of every copy in its own frame. A whole-box rotation preserves this distinction. The exact-cover result excludes a third class. In A a pair split gives the path. In B the positive contact weights and full-rank minor exclude a path even if rotations are allowed. This makes the external clue an observable test of **which assembly claim** is in question.

There is also an internal seam version. Tag local exposed +z and −z faces by their signs and keep lateral faces neutral. For pieces i and j meeting across the depth, write $s_i,s_j$ for the signs of their local +z directions in world z. The two tags read $s_i$ and $-s_j$. In A every unlike-piece depth contact has equal tags. In B all such contacts have complementary tags. Thus either rule selects a class. These are checks on a finished fit. Cutting actual sockets or gluing protrusions changes the geometry and triggers a fresh [clearance audit](../puzzles/cage_tolerance.md).

More generally, if each part carries a genuinely free binary setting and each seam specifies $s_i s_j=r_{ij}$, then every cycle must have product of r equal to +1. This is sufficient without other guards. Choose a root setting in each connected component and propagate along a spanning tree. The remaining seams close exactly when their cycles pass. Fixed settings and pose-dependent signs require additional checks. In False Twin the poses already determine the signs.

### When the endpoint fits but the route does not

In [Ferry’s solved departure and arrival](../puzzles/ferry.md#solution-and-witness), mark one end of the vertical domino D. Use zero-based coordinates from the top left. Require the mark at (1,3) initially. It must finish at (0,0) because translation keeps its upper end uppermost. Requiring (0,1) at arrival instead leaves a packable end considered alone. It kills the crossing. The unmarked problem has a unique viable start and reachable finish, and its slide rule forbids a turn. Relax the rule to allow flipping that domino during a lift and this argument no longer decides the question.

## Impossibility tests before search

1. **Measure and separation.** Compare area or volume. Split disconnected free regions and test whether remaining connected pieces can supply their sizes. This assumes face-connected placement regions and disallows crossing narrow point contacts.
2. **Cell weights.** Choose weights in an additive group, for example alternating +1 and −1. The target sum must equal a possible sum from all required pieces over their allowed placements. Using all placement weights independently is a relaxation. Failure is conclusive, success can ignore overlapping placements.
3. **Capacity.** A set of required contacts cannot depend on more mutually exclusive sockets than are available. For ordinary grid dominoes, use cells of one checkerboard color on each side of a bipartite graph. Neighbors are legal domino placements. A perfect matching is exactly a tiling. By [Hall’s theorem](https://math.mit.edu/~goemans/18433S09/matching-notes.pdf#page=6), for equal-sized sides, finding a subset with fewer available neighbors than its size certifies failure. If a maximum matching leaves a left vertex unmatched, alternating reachability from unmatched left vertices gives such a subset. [Propp’s treatment](https://arxiv.org/abs/math/0111034) develops the matching formulation.
4. **Boundary order.** For a simply connected region tiled by simply connected cells or polygonal pieces, choose a shared edge subdivision. Assign oriented edge symbols with reversal giving the inverse. Impose the allowed tile boundary words as relations, covering all allowed orientations. Filling the disk makes its perimeter word trivial by gluing the tile faces. An evaluation into a group satisfying the tile relations but giving a nonidentity perimeter proves impossibility. Holes introduce additional boundary loops. [Conway and Lagarias](https://www.komal.hu/kep/abra/2c/1f/39/43dca0a5f04ffc973681258f4/conway-lagarias.pdf) develop this approach. The related [tangle model](../words/tangles.md) reads ordered crossings along a motion instead of around a region.

### A family that defeats a balanced coloring

Make two horizontal rails of odd length $2a+1$ with $a\ge1$. Put an even number $h\ge2$ of otherwise empty rows between them. In each such row include only the cell in column k, numbered from 0. This joins the rails by a single straight stem. Use ordinary dominoes. Each board has equal checkerboard populations. The two rails start on opposite colors, and the stem itself balances.

**There is exactly one tiling for even k and none for odd k.** Each odd rail must send one domino into the stem. The two arms left on each rail have lengths k and $2a-k$. Both must be even. If so each arm tiles uniquely, and the remaining $h-2$ stem cells tile uniquely. For the smallest centered example the two end cells of the upper rail compete for the same middle cell. Moving the stem to the side preserves area and color counts and restores a solution. Attaching posts as in [Breakwater](../puzzles/breakwater.md) would add a second question about paths through the finished board.

## Dense nesting, steric exclusion and access

For fixed orientations let A be stationary and t translate B. The full set of shifts causing any contact or overlap is $A\oplus(-B)$, the set of all differences $a-b$. When touching is allowed, forbid precisely $\mathrm{int}(A)\oplus(-\mathrm{int}(B))$ for interior collision. Computing the interior after forming a closed forbidden set can erase exact fits in cavities. Retain lower-dimensional legal contacts where the rules permit them. The container constraint is $t+B\subseteq C$. [Burke and colleagues](https://www.graham-kendall.com/papers/bhkw2007.pdf) discuss the geometry of irregular nesting, including cavities.

This formulation gives three different tests.

- **Endpoint.** The reference point lies inside all containment constraints and outside the union of forbidden sets.
- **Insertion.** The reference point connects to the access region by a permitted path. Check the whole segment for straight insertion. A closed hollow shell admits a smaller enclosed ball in its final cavity but supplies no entry from outside.
- **Release under control.** Add angles, group translations, gear relations or holder positions as necessary. In each pose use the relevant rotated shapes. Check the joint path, since feasible individual motions can demand mutually incompatible control values. Compare [rotational guards](rotations.md) and the [shared-coordinate argument](../travel/height_bounds.md).

For full-dimensional convex polytopes in 3D, [a separating axis](https://www.geometrictools.com/Documentation/MethodOfSeparatingAxes.pdf) for a disjoint pair can be found among face normals and nonzero cross products of edge directions. With fixed orientations, projection overlap on each such axis during a linear sweep gives a time interval. Intersect the intervals, using strict overlap for forbidden interior intersection. For nonconvex parts use a solid decomposition and test all relevant convex pairs. Sampling angles between clear endpoints cannot certify the rotating sweep. A shape enclosing all possible manufactured material can certify a clear route. Guaranteed inner cores can certify a blockage. These two directions explain why a single nominal clearance often fails to settle a puzzle.

**Density is only one objective.** For a fixed inventory inside fixed stock the volume ratio is constant over successful layouts. To optimize, vary the stock size, the number of parts or another explicit quantity. For a rectangular strip of width W and variable length L, area gives $L\ge\sum_i A_i/W$. A feasible placement gives an upper bound. To certify optimality, close the gap by a stronger lower bound or complete exclusion of smaller lengths. A heuristic search that fails at a shorter length leaves an open interval.

The [Kepler theorem](https://arxiv.org/abs/1501.02155) bounds the asymptotic density of congruent balls in Euclidean three-space by $\pi/\sqrt{18}$. A finite rectangular box containing complete congruent balls inherits this upper bound by repeating the box periodically. The argument does not transfer to every finite container. A spherical cavity can be filled exactly by one equal ball. [Donev et al.](https://arxiv.org/abs/cond-mat/0208502) distinguish local, collective and strict jamming for hard spheres with stated boundary conditions. A tray that blocks individual motion can still admit a collective slide.

## A generator for polyhedral parts, and a test that rejects easy separations

To explore beyond cubic voxels choose sites and divide space into nearest-site cells. Clip to the target. Merge face-connected groups of cells into parts. This guarantees static fit up to shared boundaries. Require every intended part to remain connected after clipping. The following regular choices give different mating directions. Coordinates are relative to a cell at the origin.

| Sites | Centered cell | Face count |
| --- | --- | ---: |
| Integer triples | Cube, each $\lvert x_i\rvert\le1/2$ | 6 |
| Integer triples of even coordinate sum | Rhombic dodecahedron, $\lvert x_i\rvert+\lvert x_j\rvert\le1$ for each pair | 12 |
| Integer triples with all coordinates of the same parity | Truncated octahedron, each $\lvert x_i\rvert\le1$ and $\sum_i\lvert x_i\rvert\le3/2$ | 14 |

For example, in the last lattice the six neighbors at twice a coordinate unit give the axial bounds. The eight sign choices of (1,1,1) give the sum bound. More remote even vectors v satisfy $2x\cdot v\le \|v\|^2$ directly from the axial bounds. For an odd vector with a coordinate of magnitude at least 3, that coordinate contributes at least 3 units of slack to $\|v\|^2-2x\cdot v$. Each other coordinate can lose at most 1. This proves the listed constraints suffice. [Lángi](https://arxiv.org/pdf/2102.11621#page=1) gives context for these lattice cells and the five combinatorial families of three-dimensional parallelohedra. The face counts alone cannot determine tiling or release behavior.

### Site separation lemma

Give site p an optional scalar weight $w_p$. Its cell consists of points minimizing $\|x-p\|^2-w_p$ among all sites. This is a [power diagram](https://www.cs.jhu.edu/~misha/Spring20/Aurenhammer87.pdf). Use distinct sites, a finite assembly and free exterior workspace. The target clip is removed before disassembly. All material must stay inside the assigned union of initial cells.

**If a plane strictly separates the sites of a group from all the other sites, the group can be extracted by one straight translation.** Let d point toward the moving side. For p moving and q stationary, $(p-q)\cdot d>0$. The p cell obeys

$$
2(p-q)\cdot x\ \ge\ \|p\|^2-w_p-\|q\|^2+w_q .
$$

The q cell obeys the opposite inequality. Translating the first by $td$ for $t>0$ gives strict separation for every cross-group pair. The full sweep works for any weights and for subsets of the assigned cells. For unit d, the minimum of $(p-q)\cdot d/\|p-q\|$ over those pairs is a positive direction margin. Perturbing d by a vector shorter than the margin keeps all inequalities strict.

Three consequences guide discovery.

1. With a separate piece at every site, choose a unique maximizer of a generic projection, remove it and repeat. No finite unconstrained collection of these single-site cells can enforce a pair-first assembly. Group sites, introduce an external guide or change the cell construction to seek interlock.
2. With grouped sites, a necessary condition for a complete initial lock is that every nontrivial group’s site hull intersects the hull of its complement. Otherwise a strict separating plane exists. This test is one-sided. In a 3 × 2 square grid give the middle cell of the top row to one piece and the other five cells to a U-shaped piece. The singleton site lies between the two upper corners of the U, yet slides straight out.
3. With m sites in three dimensions the number of oriented strict plane splits is at most $2\sum_{j=0}^{3}\binom{m-1}{j}$. Append a constant coordinate 1 to each site and apply [Cover’s function-counting theorem](https://isl.stanford.edu/~cover/papers/paper2.pdf) in four dimensions. Degeneracies and requiring each piece to stay on one side can only reduce the count. This is a bound on distinct sign patterns. A general motion search still needs to consider separations missed by planes.

The lemma uses a fixed point per cell. [VoroNoodles](https://midl.tamu.edu/data/papers/aem_voronoodles_2024.pdf) uses a different construction with varying cross sections and extended sites. Applying the point argument directly there would discard promising mechanisms without justification.

## Dissection and three-dimensional obstructions

When cuts can be chosen freely, two plane polygons of equal area have a common finite polygonal dissection. [Abbott et al.](https://erikdemaine.org/papers/HingedDissections_DCG/paper.pdf#page=1) give the stronger hinged result for any finite collection of equal-area polygons, including continuous planar folding of an ideal chain. A specified inventory, fixed hinges, a maximum part count or nonzero joint thickness changes the question.

In Euclidean three-space equal volume alone fails. The Dehn invariant is

$$
D(P)=\sum_e |e|\otimes [\theta_e]
\quad\text{in}\quad
\mathbb R\otimes_{\mathbb Q}(\mathbb R/\pi\mathbb Q),
$$

using edge lengths and interior dihedral angles. Subdividing edges adds lengths. Angles along newly introduced internal and flat edges sum to multiples of $\pi$, so the invariant adds across a dissection. [Sydler’s theorem](https://www.e-periodica.ch/cntmng?pid=com-001%3A1965%3A40%3A%3A7#page=39) gives sufficiency of equal volume and equal Dehn invariant for ordinary finite polyhedral scissors congruence in three dimensions. [Nanavaty](https://arxiv.org/abs/2502.03380) reviews the theorem.

**A test case.** A cube has invariant zero. A regular tetrahedron of edge length s has invariant $6s\otimes[\arccos(1/3)]$. If the angle were a rational multiple of $\pi$, twice its cosine would be a sum of two roots of unity and hence an algebraic integer. The rational number $2/3$ is not an integer. The angle class is therefore nonzero and so is this simple tensor. Matching the volumes cannot make the two solids a common kit. Conversely, zero Dehn invariant does not guarantee that copies of an uncut solid tile space. [Chentouf and Sun](https://arxiv.org/abs/2312.01654) give tetrahedral counterexamples.

## Where the computational guarantees end

- For a finite catalog with k named pieces and $M_i$ placements per piece, the direct product contains at most $\prod_i M_i$ candidate tuples before overlap tests. For k identical pieces chosen from M distinct possibilities, use $\binom{M}{k}$ unordered subsets. These are elementary search bounds for the specified domains.
- For grid polyomino packing into a target of area n, [Bodlaender and van der Zanden, Theorem 4 and Corollary 1](https://cris.maastrichtuniversity.nl/ws/portalfiles/portal/141064349/Zanden_2020_On_the_exact_complexity_of.pdf#page=6) give a $2^{O(n/\log n)}$ decision upper bound for fixed, one-sided and free pieces. Under the Exponential Time Hypothesis there is no $2^{o(n/\log n)}$ algorithm in general, even for exact filling of a $3\times n$ box with pieces fitting $2\times O(\log n)$ bounds. The factor of three in area does not change the asymptotics. This concerns worst-case decision with varying inputs. Counting covers, sliding distances and a particular fixed kit have different scopes.
- [Bosboom et al.](https://arxiv.org/abs/1701.00146) show hardness even for arranging and rotating n square edge-matching tiles in one row. That result allows the input tiles and labels to vary. It does not say that every one-row kit is difficult.
- In continuous planar packing, [Abrahamsen, Miltzow and Seiferth](https://arxiv.org/abs/2004.07558) show completeness for the existential theory of the reals even for convex polygons with at most seven vertices packed in a square when rotations and translations are allowed. Failure of a sampled orientation grid cannot exclude an unsampled exact fit.
- Unlimited supplies and an unbounded goal region change the problem fundamentally. [Tiling with Three Polygons Is Undecidable, Theorem 1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/html/LIPIcs.SoCG.2025.39/LIPIcs.SoCG.2025.39.html) concerns deciding whether three given simple polygon types can tile the entire plane. It imposes no such limit on a finite tray with enumerated placements.

## Discovery experiments to run next

Start with a finite target, a catalog or a rule for grouping cells, and two explicit missions. Seek instances where the first test passes and the second sharply separates otherwise similar solutions.

- **Change the cut.** Keep the external shape and total inventory volume fixed. Vary handedness, site grouping and seam settings. Search for both a certified straight split and a rigorously blocked packing, as in False Twin. Report any unclassified fits separately.
- **Change the route.** Use a shared inventory with multiple vacancy shapes. Test which lifts, flips or linked controls connect the accepted packings. Preserve the initial and final clues when reducing symmetries. See [Ferry](../puzzles/ferry.md) and [Ferry Relay](../puzzles/ferry_relay.md).
- **Change the probe.** Keep the packing fixed. Test all paths for an independent small body, then repeat after each permitted component removal as in [Breakwater](../puzzles/breakwater.md). The easiest packing can hide a difficult routing question.

Retain a placement witness, the exact action rules, a route or obstruction and the assumptions behind the transfer to material. None of the new diagnostic marks, alternative lattices or manufacturing options in this note has been physically tested.
