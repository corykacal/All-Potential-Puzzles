# Folding, linkages and elastic puzzles

A folded shape answers one question about fit. A puzzle also needs a way to reach it and a rule for what the player can change. Start by deciding whether two configurations with the same outline allow the same next moves. A folded stack can hide a different layer order. A bent strip can store a different twist. A linkage can be on another branch of its motion.

This note uses the [model contract](model_contract.md). Published results are linked next to the claims they support. The graph construction, stability bounds, aperture calculation and memory challenge below are mathematical deductions for this project. They have no claim of historical priority, Lean verification or prototype testing.

## State variables for a folding puzzle

| Mechanism | Design variables | State to keep during play | Decisive check |
|---|---|---|---|
| Pinned bars and cables | Joint graph, anchors, lengths, travel stops | Joint positions, active contacts, and cable routing if constrained | Can the joint trajectory preserve all lengths, inequalities and clearances? |
| Hinged tiles | Polygons, hinge locations, permitted angle intervals | Tile poses and joint angles, including which face is up | Do the tiles cover the target exactly and remain disjoint during the move? |
| Flat origami | Sheet, crease network, required creases and any assigned fold signs | Folded face maps and overlap order | Are the maps and local layer orders globally consistent? |
| Rigid origami | Facets, crease axes, angle ranges | Signed fold angles, branch, contact mode | Does one continuous motion close every loop of hinges? |
| Kirigami | Cuts, hinge strips or pins, openings, sheet boundary | Tile orientations, hinge state, aperture sizes | Can all linked openings change compatibly, including along the route? |
| Elastic rod or snap element | Section, rest shape, stiffness, support and load limits | Centerline, material orientation, equilibrium branch, and rates if dynamic | Does the permitted load history drive a stable transition within material limits? |

A pose test, an existence proof for a continuous path, and a strategy using only available controls are three separate tasks. For example, an arm can reach both sides of an obstacle under independent joint control while a single geared handle confines it to one side.

## Ideal bar and cable linkages

Represent a joint by a point \(p_i\) and fix its position for each anchor. A rigid bar gives \(\|p_i-p_j\|^2=L_{ij}^2\). An ideal cable gives \(\|p_i-p_j\|^2\le L_{ij}^2\). This cable model allows slack to go anywhere. A cord passing around posts needs additional routing data as in [Tangles](../words/tangles.md). For puzzle pieces with physical volume, add nonpenetration and joint limits separately.

For an enclosed mechanism, a generator can search over lengths, pin placements and contact stops. The solver then tests a particular design by following its allowed configurations. Fix one reference body if overall rigid motion is irrelevant. Keep the pose relative to the case whenever the case blocks movement.

### What linkage universality gives us

[Kapovich and Millson](https://arxiv.org/abs/math/9803150) establish realizability results for planar linkages. [King, Theorems 1 and 3](https://arxiv.org/pdf/math/9807023) distinguishes ordinary bars, which can introduce multiple copies of a desired compact real algebraic set, from bars with ideal cables. For any compact set described by finitely many simultaneous polynomial equations and weak polynomial inequalities, the cable theorem supplies a planar linkage with an analytically isomorphic configuration space. Its map back to the set can be polynomial. The theorem uses mathematical joints and distance constraints. Links may pass through one another.

**Consequence for puzzle design.** Any finite, nonempty, undirected simple graph \(G=(V,E)\) can be the exact configuration space of such an ideal linkage, with edges represented by intervals. Here is an explicit input to the theorem. Give each vertex one coordinate and impose

\[
x_i\ge0,\qquad \sum_i x_i=1,\qquad
x_i x_j=0 \text{ for every distinct nonadjacent pair},\qquad
x_i x_j x_k=0 \text{ for every distinct triple}.
\]

The feasible set is closed in the compact simplex. The triple constraints allow at most two positive coordinates. With one, the point is a vertex \(e_i\). With two, the pair must be an edge and the point is on its straight segment. Every such segment qualifies. Two segments without a common endpoint are disjoint. This proves the representation, including isolated vertices. Dropping the triple constraint fills every triangle, introducing motion through its interior.

The resulting linkage preserves continuous paths in both directions by the isomorphism. Count one event on reaching a different vertex. Integer costs can be represented by subdividing edges if auxiliary stations have no other use. Distinct parallel actions can have distinct intermediate stations provided their extra reversals and costs are accounted for. Passive path connectivity is reversible. A one-way latch, a particular touch cue or a goal requiring the player to remember an encounter needs a separate mechanism or rule. A realization of the [synchronized track graph](../travel/height_bounds.md) could be far larger than the tracks themselves.

### A quantitative test against shortcut motions

The next claim concerns a continuous readout \(x\) in the same coordinate space. It gives tolerances in **readout units**. Deriving a bound from joint play or a manufacturing error is a separate engineering step.

Suppose every reachable readout lies within distance \(\epsilon<1/6\) of the embedded graph in the maximum-coordinate norm. Declare a closed neighborhood of radius \(r\) about each \(e_i\), where \(3\epsilon<r<1/2\). The neighborhoods are disjoint. Record the initial neighborhood and then each entrance into a different one.

1. A segment joining \(i,j\) cannot come within \(\epsilon\) of a point in a third vertex's neighborhood. Its coordinate for that vertex is zero. Segments with disjoint endpoints are at least \(1/2\) apart because one coordinate of each point is at least \(1/2\).
2. A point within \(\epsilon\) of both \(ij\) and \(ik\), for distinct \(j,k\), has every coordinate except \(i\) of magnitude at most \(\epsilon\). Its comparison point on \(ij\) has coordinate \(j\) at most \(2\epsilon\), hence coordinate \(i\) at least \(1-2\epsilon\). The readout is within \(3\epsilon\) of \(e_i\).
3. Outside the neighborhoods the possible edge regions are therefore disjoint. A continuous passage to a different neighborhood follows a single permitted edge. On a finite time interval uniform continuity and the positive gaps between neighborhoods imply finitely many such changes. Repeated boundary contacts need no event.

Every physical play satisfying these assumptions projects to a legal walk. Its event count is bounded below by graph distance. Equality follows from a compatible physical witness of matching cost. To preserve **all** routes, provide lifts that concatenate at each station, for example by reaching the same canonical pose there from every incident edge. A disconnected pair of poses giving the same reading can otherwise prevent continuation.

### Replacing many polynomial constraints with two residuals

For a nonnegative readout with sum exactly one, calculate

\[
D=\frac{1-\sum_i x_i^2}{2}-\sum_{\{i,j\}\in E} x_i x_j,\qquad
P=1-3\sum_i x_i^2+2\sum_i x_i^3 .
\]

\(D\) is the sum of the products for missing pairs. \(P\) is the probability of three distinct results in three independent draws with probabilities \(x_i\). Both are nonnegative and vanish together exactly on the graph. The expressions require only one sum over the edges and sums over vertices.

Order the two largest coordinates as \(x_a\ge x_b\) and put \(t=1-x_a-x_b\). The single-vertex case is immediate. The second draw avoids the first with probability at least \(t\), and given distinct first draws the third avoids both with probability at least \(t\). Thus \(t\le\sqrt P\). If \(a,b\) are adjacent, move the tail mass to \(a\) to get a point on the edge within \(t\). Otherwise \(x_b^2\le x_a x_b\le D\), so the vertex \(e_a\) is within \(t+\sqrt D\). Consequently

\[
\operatorname{dist}_\infty(x,G)\le\sqrt P+\sqrt D .
\]

A uniform upper bound below \(1/6\) supplies the previous test. An experimental trace only checks the sampled run. For proof, bound the residuals over **all** admissible motion and measurement error. If the raw readout needs normalization, specify it and prove continuity, including a positive denominator. The estimate does not require the mechanism to measure the polynomial probabilities physically.

## Planar chains, spatial locks and hinged dissections

The motion class can decide whether a family is worth searching at all.

- [Connelly, Demaine and Rote](https://erikdemaine.org/papers/Linkage/) prove that a simple open polygonal chain in the unobstructed plane can be straightened continuously at fixed link lengths without crossing. Avoid spending a search budget trying to lock that exact model. Anchors, branching, obstacles and joint stops change the problem.
- [Biedl and colleagues](https://arxiv.org/abs/cs/9910009) exhibit locked spatial chains. The extra coordinate admits initial arrangements absent from the planar class. An already planar chain still has its planar escape.
- [Alt, Knauer, Rote and Whitesides](https://www.cs.mcgill.ca/~sue/papers/unfolding.pdf) show PSPACE-completeness for deciding continuous collision-free reconfiguration between given embeddings of fixed-length trees in the plane and of chains in three dimensions. These are worst-case decision results over growing inputs. They give no move count or human difficulty for a specific specimen.
- [Abbott and colleagues](https://erikdemaine.org/papers/HingedDissections_DCG/) prove that any finite family of equal-area polygons admits a common chain of vertex-hinged pieces that can form the targets by continuous planar motion without self-intersection. Their construction may refine the pieces. A prescribed set of six pieces, their thickness and a prescribed hinge graph must still be tested.

For a hinged dissection, first solve the static fit constraints over candidate placements, requiring exact coverage and hinge coincidence. Then search the collision-free component containing the reset pose. A useful discovery target is a design with two exact covers and just one reachable under the chosen hinge limits. This extends the [packing and extraction distinction](../puzzles/false_twin.md).

### A continuous clearance check for one moving joint

A circular follower rotating about a pin at \(o\) sweeps an arc. Against a round fixed obstacle centered at \(p\), minimize center distance at both endpoints and at the direction of \(p-o\) if that direction lies in the sweep. At this interior candidate the distance is \(|\|p-o\|-r|\), with \(r\) the follower's orbit radius. A concentric obstacle has constant distance. Compare with the sum of radii and the required gap.

A unit-radius orbit from east to north around the origin with an obstacle at \((3/5,4/5)\) defeats an endpoint test. Both endpoint distances exceed \(1/2\), yet the centers coincide inside the sweep. For a body made of disks undergoing one rigid rotation, test every moving and fixed disk pair. Two free hinges moving together need a joint trajectory. The [Breakwater arm](../puzzles/breakwater.md) avoids that extra search because only its tip can hit posts and every escape has an explicit lift.

## Flat origami, rigid motion and panel thickness

**Flat endpoint.** Map each face into the plane by consistent reflections across the folded creases. Resolve which face lies above which wherever faces overlap, checking compatibility along folds and throughout shared regions. Local angle tests at vertices alone leave global layer order undecided. [Akitaya, Demaine and Ku](https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf) give a finite facewise formulation for convex faces and a cubic worst-case verification bound in the number of faces for a proposed layer order.

**Rigid trajectory.** Represent each facet by a spatial rigid pose. Neighboring facets agree along their shared axis and differ by a rotation through a signed fold angle. Compose relative transforms around every independent loop and require the identity. Detect facet interference during the motion and track the selected branch at singular configurations. Reaching a specified nonflat target requires more than having some initial motion away from the sheet.

For a flat-foldable degree-four vertex with successive sector angles \(\alpha,\beta,\pi-\beta,\pi-\alpha\), define \(t_i=\tan(\rho_i/2)\) for the signed fold angles. With the indexing and conventions of [Akitaya et al., Theorem 2.5](https://erikdemaine.org/papers/RigidOrigamiHard_JoCG/paper.pdf), the two modes away from fully folded endpoints have the form

\[
(t,-p_+t,t,p_+t),\qquad (-p_-t,t,p_-t,t).
\]

Here \(A=\tan(\alpha/2)\), \(B=\tan(\beta/2)\), \(p_+=(1-AB)/(1+AB)\), \(p_-=(B-A)/(B+A)\). For \(A=1/2,B=2/3\), the two factors are \(1/2\) and \(1/7\). This gives a small exact test for branch selection. Where transmission factors are nonzero, multiplying the signed ratios around a loop must return 1 for a nonzero input. Treat zero factors, unused creases and the flat singularity separately. A fully closed crease at \(|\rho|=\pi\) needs another coordinate chart or a limit with layer tests.

The same paper proves weak NP-completeness for its **finite-precision degree-four flat-foldable** all-creases problem and strong NP-hardness for the **exact optional-crease** rigid-foldability problem. The finite-precision tolerance applies to multiplier closure. A physical clearance must be specified separately. These results concern the ability to fold, without a requirement to achieve an arbitrary specified final shape.

**Thick panels.** Replace each ideal facet with a solid and specify the actual spatial hinge axis, offset, pin diameter, recesses, stops and backlash. An offset axis changes both translation and rotation of the neighboring panel. Recompute closure before checking collision. Two equal plates sharing a midplane hinge and folding through 180 degrees would occupy the same volume at closure. A surface hinge can separate the two layers in that example but may invalidate a loop elsewhere. [Chen, Peng and You](https://doi.org/10.1126/science.aab2870) develop thick-panel mechanisms, and [Tachi](https://tsg.ne.jp/TT/cg/ThickRigidOrigami_tachi_5OSME.pdf) analyzes thickness accommodation for rigid folding. Any specific latch or hard stop still needs a swept-volume check.

## Kirigami as a puzzle about openings

Retain cuts as changes in connectivity. A cut frees neighboring boundaries. A remaining ligament can act as a flexure with a limited strain range. In a planar pin approximation, model each tile by two translations and an angle and require its hinge points to match those on adjacent tiles. Count independent constraints at regular configurations. At a singularity, infinitesimal freedom can disappear under finite displacement.

[Choi, Dudte and Mahadevan](https://www.nature.com/articles/s41563-019-0452-y) address inverse design of cut patterns for target shapes. [Compact Reconfigurable Kirigami](https://arxiv.org/abs/2012.09241) distinguishes compact configurations from continuous rigid deployment for its quadrilateral family. [Dudte et al.](https://arxiv.org/abs/2207.01810) use the four-bar linkage around each opening to construct compatible designs.

**Proposed experiment.** Use several openings as gates for a physical probe. An ideal rhombus of side \(s\) and included angle \(\theta\) has inradius \(s|\sin\theta|/2\), from its area divided by its semiperimeter. A circular probe of radius \(b\) with prescribed radial allowance \(g\) fits centrally when \(2(b+g)\le s|\sin\theta|\). A common drive can make different openings pass this test at different times. Check the intersection of the allowed center regions as well as each inradius.

**A pairwise test that fails for three openings.** Consider three centered rhombi with equal side \(s\), each in its own layer. Specify an ideal common rotary control \(u\), the threshold \(2(b+g)/s=11/20\), and the acute opening angles

\[
\sin\theta_j(u)=\frac35+\frac15\cos(u+2\pi j/3),\qquad j=0,1,2.
\]

Every pair passes simultaneously at some setting. Aim the omitted phase at \(\pi\). The other two cosines are \(1/2\), giving opening ratios \(7/10\). Yet at every setting a phase lies within \(\pi/3\) of \(\pi\). Its cosine is at most \(-1/2\), giving an opening ratio at most \(1/2\). Triple passage with the specified allowance is impossible. The ratio stays between \(2/5\) and \(4/5\), so this example never needs to flatten a rhombus. To make a solvable variant, provide a selector that brings two phases into coincidence. The remaining pair then determines passage. The control law is a target for mechanism synthesis. A compatible cut pattern or cam assembly still needs to be found.

For an actual simultaneous test, guide the shaft perpendicular to the layers and keep its full-diameter section longer than the stack during passage. A short tip can enter sequentially, defeating a simultaneous constraint. Test whether the inserted probe itself forces open another gate. The [Crescent](../tracks/crescent.md) observer offers a parallel experiment with a light path that exerts no contact force.

## Flexible rods, twist and contact

A point chain omits cross-section orientation. Following [Bergou et al., Discrete Elastic Rods](https://www.cs.columbia.edu/cg/rods/index.html), retain a piecewise-linear centerline and a material frame on each segment. Measure twist relative to parallel transport between adjacent tangents. Two rods following the same centerline may store different torsion. Rest curvature, bending stiffness, twist stiffness and length constraints determine which paths are accessible.

For a quasistatic search, specify actuator displacement and force limits, admissible strain, contact and friction laws, and what must stay put when released. Continue stable equilibria under a control change. Detect loss of stability and check where the snap lands. For fast release, include inertia and dissipation. An energy minimum at one setting cannot certify the transition. A computed centerline must also respect physical tube radius, self-contact and obstacles. A topology check such as the [wire cut bound](../puzzles/wire_projection.md) can rule out forbidden crossings while leaving elastic feasibility open.

## A puzzle that stores the order of bends

An ideal hysteretic switch has two stable states in a range of the control. Its upward and downward thresholds differ. [Terzi and Mungan](https://doi.org/10.1103/PhysRevE.102.012122) study the transition graphs of independent switches. [Sequential Snapping and Pathways](https://arxiv.org/abs/2204.06488) studies mechanical implementations. [Shohat and van Hecke](https://doi.org/10.1103/PhysRevLett.134.188201) analyze when spring networks map to switching models and when that mapping can fail.

**Proposed game.** A single handle has signed displacement \(u\). For \(i=1,\dots,n\), switch \(i\) sets to 1 on reaching \(+i\) from below and clears to 0 on reaching \(-i\) from above. Prepare all zeros by going below \(-n\) and returning to zero before play. Begin and end the scored motion at zero. Charge one stroke per nonconstant monotone run. The readout at zero must match a target bit string, written from switch \(n\) down to 1.

**Exact solution.** Drop leading zeroes. If nothing remains, the cost is zero. Otherwise let \(k\) be the number of consecutive constant runs in the remaining target. The minimum is \(k+1\) strokes.

For each run, take its first switch index \(j\). Go to \(+(j+1/2)\) for a run of ones and \(-(j+1/2)\) for a run of zeroes. Return to zero after the last run. Each excursion writes the whole inner block through \(j\) while leaving all larger indices unchanged. For the lower bound, the largest required one must have been set. At that instant every smaller switch was also one. The next run therefore requires a later negative threshold crossing. At that crossing all still smaller switches are zero. Repeat. The forced readings alternate in sign, requiring at least \(k\) strokes from zero and one more to return.

For example, a four-switch target \(1010\) takes five strokes through \(0,4.5,-3.5,2.5,-1.5,0\). Target \(1100\) takes three although the same number of switches finish set. Independent threshold errors of magnitude strictly below \(1/2\) preserve the order and these witnesses if the stated extrema are reached exactly. Under uncertain commands the combined threshold and displacement error must stay below that margin.

A physical version could expose a probe opening only when the handle is centered and the switches hold the correct pattern. Test for coupling, simultaneous snaps, hidden branches, drift and the possibility of manually moving an individual leaf. Concealed switches turn this into a [policy problem](hidden_state.md). The optimal-stroke proof applies only while the independent switching rules hold.

## Transfer experiments and failure criteria

| Experiment | Evidence required | What invalidates the claim |
|---|---|---|
| Realize a fork with a loop using ideal cables | Identify every measured vertex region, bound the polynomial residuals throughout admissible travel, and lift both directions at the fork | A slack cable takes another route around a pin, or two arrival modes at the same marked vertex prevent a required continuation |
| Compare the two degree-four modes in a loop | Solve signed transmission and full pose closure, then verify clearance over the complete angle interval | The proposed path changes branch away from a common configuration or relies on stretching a facet |
| Thicken a working fold | Verify actual joint axes and sweep every panel, fastener and stop | Any new contact blocks a witness or an extra degree of freedom bypasses the intended gate |
| Couple a spring memory to a probe | Record every reachable state on both load directions, reset repeatably and test off-axis attempts | A single drive admits an unmodeled transition or the probe writes a bit itself |

These are research tests. Until a realization passes the applicable checks, retain its mathematical puzzle and report the physical version as unverified.
