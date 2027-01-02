# Eleven loose polyhedra for every finite two-dimensional complex

**Eleven moving solids in one connected enclosure suffice to retain any nonempty finite simplicial complex of dimension at most two as a strong deformation retract of the captive configuration space.** The moving solids can rotate freely. Rational calibration gives connected rational polyhedra. The guarantee holds for a nonempty open box of small independent trims under either contact convention. This is an upper bound in the [calibrated model](loose_path.md), with no bound here on the number of facets or the useful trim size. See [nine movers with two mass readings](loose_prior.md), [six with spatial selectors](ray_hardware.md) and [four on the components reachable from setup](four_bodies.md).

The consequence for groups is immediate. Every finite presentation has a realization with at most eleven moving bodies. In one fixed assembly the question of continuously contracting a given return loop with its base fixed is undecidable. Use the [presentation and word reduction](loose_dimension.md#a-fixed-mechanism-with-an-undecidable-loop-question) with the smaller construction below. It concerns a given closed motion, with no imposed travel limit. Reversing a motion resets the parts.

The earlier [eleven travel readings](universal_layers.md) count a different resource. There the target complex describes the space of successful paths. Here it describes the space of poses up to a deformation fixing the registered copy throughout.

## What the eleven parts do

Use the [three-color representation](loose_dimension.md#two-readings-per-color) obtained by subdividing a two-dimensional complex. There is one vertex per nonempty face, colored by its size. For each vertex $v$ use a different prime $p_v<P$ with integer $P$, and set $a_v=p_v/P$. A color $i$ with mass $t_i>0$ selects one vertex through $s_i=a_v t_i$. At zero mass take $s_i=0$. Require total mass one. Selected vertices must be pairwise comparable by inclusion. Empty colors allow only $(0,0)$.

Use these bodies, with all readings in $[0,1]$.

| Count | Registered motion | Role |
|---:|---|---|
| 6 | One vertical bar for each of $t_1,t_2,t_3,s_1,s_2,s_3$ | Record the three masses and three marks |
| 1 | A vertical bar at reading $T$ | Supply a second projection to all three pairs |
| 1 | A horizontal plate at $(t_1,t_2)$ | Enforce the total and compute $T$ |
| 3 | One horizontal plate at $(s_i,s_j)$ for each $i<j$ | Check the individual marks and both pair projections |

The bars move by the negative of their readings along the vertical axis. The physical plates and bars carry contact fields. No joint or external controller enforces any of the equations.

Choose an integer $q>P^4+1$, for example $P^4+2$, and put
$$
(b_1,b_2,b_3)=(q,1,0)/(q+1),\qquad T=b_1t_1+b_2t_2.
$$
The mass plate reads its inputs by ordinary [paired contacts](profile_gate.md#two-contact-fields-for-an-equation). At the $t_3$ column impose the single triangle $t_1+t_2+t_3=1$ in the unit cube by a three-coordinate test. At the $T$ column impose the weighted average by paired contacts.

Each pair plate reads $s_i,s_j$ by paired contacts. In the $t_i$ column test the union of rectangles
$$\{(s_i,s_j,t_i):s_i=a_vt_i,\ 0\le s_j,t_i\le1\}$$
over vertices $v$ of color $i$. Always include the segment $s_i=t_i=0$. These sets have the origin in common. Do the same for $j$ at its own column. The remaining two tests use the bars at $t_k$ and $T$, for $k$ the third color.

## Two projections reject every false match

Fix $i<j$ and let $c$ be a vector of three rational coefficients. To test $(s_i,s_j,\sum_h c_ht_h)$, use the union of triangles with vertices
$$
(0,0,c_k),\qquad (a_v,0,c_i),\qquad (0,a_w,c_j)
$$
over all comparable pairs $v,w$ of the indicated colors. Include the first vertex and all single-color segments from it even when a vertex has no partner. This handles zero weights. The triangles and segments all contain the first vertex.

Use first $c_k=1,c_i=c_j=0$, reading $t_k$, then $c=b$, reading $T$. Every legitimate pair passes both tests by using masses $t_k,t_i,t_j$ as its convex coefficients.

Conversely suppose $t_i,t_j>0$ and the actual pair $v,w$ is forbidden. Since both marked readings are positive, any passing test must use a triangle. A proposed pair $v',w'$ forces the two non-apex coefficients to be $t_i p_v/p_{v'}$ and $t_j p_w/p_{w'}$. The height equation requires
$$
(c_i-c_k)t_i R+(c_j-c_k)t_j S=0,\qquad
R=p_v/p_{v'}-1,\quad S=p_w/p_{w'}-1 .
$$
Neither $R$ nor $S$ can vanish alone, and both zero would give the actual forbidden pair. Write $R,S$ for a witness in the first test and $R',S'$ for a possibly different witness in the second. Dividing their equations gives
$$
\frac{b_j-b_k}{b_i-b_k}=\frac{R'S}{S'R}.
$$
The right side in lowest terms has denominator at most $P^4$. Each of its four factors before multiplication or division has numerator and denominator bounded in magnitude by $P$. But the left side is $1/q$, $-1/(q-1)$ or $q/(q-1)$, depending on the omitted color. All reduced denominators are larger. This contradiction is why two projections suffice even when they try different pairs.

**Why one projection can fail.** Give the four faces $A,B,AB,BC$ the primes $2,3,13,23$ respectively. The forbidden pair $A,BC$ with weights $30/43,13/43$ has the same two marks and remaining mass zero as the allowed pair $B,AB$ at $20/43,23/43$. Both marks have numerators $60$ and $299$ over $43P$. The first projection accepts. The second separates the two heights by $10(b_1-b_2)/43$ and the denominator proof rules out all other witnesses.

## How much separation is necessary

[ColorProjection.lean](../../proofs/ColorProjection.lean) proves the two-test equivalence even when different triangles supply the two witnesses. The first test reads the remaining mass. The second uses a shared weighted average. Run **python -B lab/check_station.py**.

* `paper_iff` covers the stated bound. For positive integer labels in $[L,H]$, `projection_iff` allows $q>((H-L)H)^2+1$. The bound comes from a product of two factors each bounded by $(H-L)H$. By `labels_iff`, labels can be reused between colors if they are injective within each.
* With distinct primes $p,r>H$, replace the shared weights by $(p,r,0)/(p+r)$. Then `prime_iff` gives the same test. This avoids a large power in the ratio. For the many-color pair test with first reading the sum of the two masses, `many_prime_iff` needs only one prime greater than $H$.
* For the vertex-edge relation of a triangle the three forbidden pairs form a permutation. With just one rational projection the test can pass a forbidden pair. After clearing denominators and ordering the two lists by their weighted labels in opposite directions, `triangle_obstruction` constructs a false match of strictly positive integer mass triples with equal totals. `degenerate_obstruction` covers a coefficient equal to the remaining-mass coefficient. Divide both triples by the same total. This obstruction applies to the indicated test, leaving other encodings open.

Lean uses explicit additive and faithful integer-scaling laws, with an instance for integer numerators. Sorting, normalization into the simplex, finding primes, the contact construction and the topological argument remain outside the formalization.

## Geometry of a shared plate

Each three-coordinate test uses the relative displacement of its plate and bar. The target is a finite union of rational convex polytopes with one common point. Use the [common-point construction](track_dimension.md#an-exception-in-every-dimension) at zero thickness, with a separate opposed rod pair for every required exterior patch. It forbids exactly the complement in the working box. The ordinary paired contacts and all the rod pairs at one crossing connect to the same two backings.

Here are details needed to put those individual tests on the same solids.

1. For every plate use the ordered, unclipped first input comparison from the [orientation proof](loose_path.md#first-lock-the-orientations-at-zero-gap). Its fields lie at the column of its first input bar. All other tests on that plate use different columns. The two positive and negative fields for a comparison lie at different horizontal offsets in that crossing.
2. Choose the common $B$ of the [rod attachments](exact_rods.md#joining-the-contacts) larger than 40 and all required patch and working box radii. Keep horizontal field separations at least $100B$ within rod banks. Choose a common $H>10B\max_e |e_z|+10B$ over the field directions. Put lower and upper backings at heights $-H,H$, of thickness $2B$. Extend the ordinary profile posts to these same heights with their original side clearances. Thicken the row and column beams only at these separated levels. The attachments on each side overlap its backing in positive volume. No opposite attachment reaches that backing.
3. There are finitely many bounded crossings. Choose a grid pitch larger than four times the maximum horizontal radius of any local crossing including backing ends, the translated features and the ordinary profile connectors. At height $-H$ run continuous beams only along plate rows. At $H$ run them only along bar columns, with local transverse pieces to join displaced posts. This separates distinct rows below and distinct columns above. At intermediate heights different crossings have disjoint footprints.
4. Bring the posts out along unused row and column zero as in the [loose circuit](free_circuit.md#opening-the-contacts-and-bringing-the-posts-out). Put the two ring stacks beyond the entire backing assembly, increasing the vertical separation to allow for the chosen $H$ and $B$. Choose the shaft and ring radius last using the maximum core and post extent. The ring argument fixes all bar rotations and reduces plate rotation to yaw at zero trim. The ordered first-input pairs remove that yaw before any other comparison is used.

At zero trim the legal poses in the captive chart are exactly the registered complex. All extra readings are linear on each simplex. The correspondence is a homeomorphism by the color argument. Each attached piece is a polyhedron with a positive-volume path through its own body. The [small-trim deformation](loose_path.md#a-single-collapse-at-all-small-clearances) applies to all the field inequalities simultaneously. It provides the promised open tolerance range for calibrated offsets and positive clearance on the registered copy. Arbitrary changes to the shapes are outside this claim.

## More colors

For $k=d+1\ge2$ colors one can use $2k$ input bars and at most $2(k-1)$ movers for a running average pinned to $1/k$. For each color pair add four movers. One plate reads its two masses and outputs two bars
$$z_1=(t_i+t_j)/2,\qquad z_2=(t_i+q t_j)/(1+q).$$
The second plate reads the marks and tests the single-color rectangles and the two projections at $z_1,z_2$. In the triangle construction replace the omitted color by a dummy apex of height zero, with residual mass $1-t_i-t_j$. The ratio in the proof becomes $q$. Its **numerator** now exceeds $P^4$, which is just as impossible. All bar and plate crossings again have distinct assignments within each row. This gives $4k-2+4\binom{k}{2}$ polyhedral movers. For three colors sharing the two projection sources as above saves eleven movers from that count.

[Exact checks](../../lab/test_eleven_bodies.py) enumerate rival pairs and every possible coincidence ratio on a sample complex. They include a false pair that passes one projection. They do not validate the clearance geometry. These are written proofs without a Lean formalization or a physical trial. Historical priority is unverified.
