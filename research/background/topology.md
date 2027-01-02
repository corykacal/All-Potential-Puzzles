# What stays tangled when a puzzle changes form?

[Choose the object](#choose-the-object) · [Closed-link tests](#closed-link-tests) · [Endpoints and braids](#endpoints-and-braids) · [Thickness and gaps](#thickness-and-gaps) · [Motion graphs](#motion-graphs) · [Two beads on a cross](#two-beads-on-a-cross) · [Failure tests](#failure-tests)

**A knot class, a reachable position and a history of motion answer three different questions.** A loop of motion can return every part to its start and still resist continuous contraction. The cross example below makes the order-sensitive record in [Tangles](../words/tangles.md) visible as a path of just two beads.

## Choose the object

| Object | Equivalence or test | What must stay fixed |
| --- | --- | --- |
| Closed knot or link | Ambient isotopy of embedded circles in three-space | Component labels, orientations and permitted symmetries as specified |
| Spatial graph | Ambient isotopy of an embedded network | Incidences, vertex rules and any fixed attachments |
| Tangle in a ball | Isotopy relative to the boundary | Ports and which objects may leave through them |
| Braid | Deformation of collision-free strand histories | Time direction, endpoints and whether strands are labelled |
| Rigid disentanglement | Path between allowed poses in collision-free configuration space | Shapes, clearance, allowed motions and separation goal |
| Recorded route | Homotopy of paths keeping their endpoints fixed, or an explicit game rule | The motion space, observation rule and reference path |

For tame curves, ambient isotopy means continuously deforming the surrounding space from the identity by homeomorphisms. The embedded object cannot pass through itself. In a homotopy of motions the **trace** may cross itself at different times. Every instantaneous state must still be legal. A route invariant obstructs some histories while leaving the endpoint reachable by others.

The direction of inference matters. If every physical solution projects to a solution of a relaxed problem, impossibility there rules out the physical solution. Success in the relaxation still needs a physical witness. A restricted simulator can supply a valid witness when every simulated move lifts to hardware. Failure in that simulator leaves open the possibility of an omitted move.

## Closed-link tests

For a tame knot in $S^3$, the unknot is characterized by a solid-torus exterior. This is the one-component route in [knots.py](../../knots.py). For multiple components a **split** link admits a separating sphere disjoint from all components with some components on each side. An unlink additionally consists of mutually separated unknots. A trefoil in one ball and a circle in another are split without forming an unlink.

### Inexpensive certificates

* A disconnected classical diagram exhibits a split. A connected drawing may depict a split link. A Reidemeister II pair of mixed crossings can make two otherwise separate circles overlap in projection.
* For each pair of oriented components, half the signed sum of their mixed crossings gives the linking number. Connect components with nonzero linking in an auxiliary graph. **Connectedness of this graph proves nonsplitting** because a separating sphere would give a partition with all cross-part linking numbers zero. A disconnected graph is inconclusive. A Hopf pair plus a distant circle shows why just one nonzero pair cannot decide the whole link. See [Hepworth on linking numbers](https://homepages.abdn.ac.uk/r.hepworth/pages/files/Knots_Notes.pdf).
* [Regina's Link reference](https://regina-normal.github.io/engine-docs/classregina_1_1Link.html) explains the doubled exponents of its Jones polynomial. With $x=\sqrt t$, the project's evaluation at $x=i$ uses **$t=-1$**. A split union contributes a factor $-(x+x^{-1})$, which vanishes there. A nonzero result certifies nonsplitting. The magnitude is the [link determinant](https://faculty.cst.temple.edu/~dfuter/research/determinants.pdf#page=5).

The recorded [Whitehead link](../../knots.json) has linking number zero and evaluation $8i$. The Borromean rings have pairwise linking numbers zero and the recorded evaluation is $16$. Both defeat the pairwise test. A separate input trap is that planar diagram tuples omit components with no crossings. The project's unknot and two-component unlink both have an empty PD list. Preserve the original diagram and the component information through serialization.

### A zero-determinant counterexample

Take the four-strand full twist $T(4,4)$, the closure of $(\sigma_1\sigma_2\sigma_3)^4$. Every pair crosses twice positively, so every pair has linking number one. Yet the determinant vanishes. Here is a short check using [integer link colorings](https://arxiv.org/pdf/1908.00857#page=1).

At a positive braid crossing with left strand over right, transport colors $(a,b)$ to $(2a-b,a)$. One three-crossing block therefore sends $(a,b,c,d)$ to $(2a-b,2a-c,2a-d,a)$. Four blocks give

$$
(0,1,1,0)\to(-1,-1,0,0)\to(-1,-2,-2,-1)
\to(0,0,-1,-1)\to(0,1,1,0).
$$

This nonconstant coloring closes, proving determinant zero. It is a useful test for extending the current two-component linking check to the connected graph above. The existing filters alone leave this connected four-component example undecided.

### Recognition is a separate search problem

[Hass, Lagarias and Pippenger](https://arxiv.org/abs/math/9807016) give certificate results for polygonal knots. [Burton and Özlen](https://arxiv.org/abs/1211.1079) develop a practical branching approach. [Lackenby](https://arxiv.org/abs/1302.0180) bounds the number of Reidemeister moves needed to simplify an unknot or reveal a split diagram. Existence of a bounded witness does not select those moves for a solver. [Burton et al.](https://arxiv.org/abs/2104.14076) exhibit unknot diagrams requiring at least three additional crossings en route. A search that only simplifies can falsely report a lock.

For welded networks, testing each constituent knot misses joint obstructions. In [Ozawa and Taylor's analysis of Kinoshita's theta graph](https://personal.colby.edu/~sataylor/KinoshitaGraphKnottedV2.pdf), deleting any one of three edges yields an unknot, yet the whole embedded graph cannot be flattened by ambient isotopy. This is a reason to test removing each constraint **and** to retain the full assembly.

## Endpoints and braids

An isolated flexible polygonal arc with unrestricted endpoints and no minimum length can shrink through embedded subarcs into its first segment. The argument immediately fails for fixed bar lengths, anchored ports or a thick cable. Closing an arc with an arbitrary extra path changes the question. Record the closure, and prove it remains admissible throughout the proposed moves.

* For rational two-string tangles in a ball with four marked boundary points, a fraction in $\mathbb Q\cup\{\infty\}$ classifies the tangle under the standard fixed-boundary convention. The 0 and 2 tangles share endpoint pairings while differing by two half twists. The classification assumes rational tangles. See [Kauffman and Lambropoulou](https://arxiv.org/abs/math/0311499).
* [Turaev's knotoids](https://arxiv.org/abs/1002.4133) retain open diagrams and forbid sliding endpoints across strands. A mechanism allowing such an endpoint passage invalidates the obstruction. A projection direction can also change the diagram of a spatial arc.
* In a disk, histories of distinct moving points form braids. Fixing the strands individually on return gives pure braids. The full twist $\sigma_1^2$ returns both labels but is nontrivial. Conversely $\sigma_1\sigma_2\sigma_1$ and $\sigma_2\sigma_1\sigma_2$ give the same braid. A stack cancelling only adjacent inverses misses that relation. Closing a braid introduces further identifications, including Markov stabilization. See [Birman and Brendle, §§1–2](https://arxiv.org/pdf/math/0409205).

## Thickness and gaps

For a regular closed $C^{1,1}$ curve, normal-tube thickness is limited both by the least radius of curvature and by half the shortest chord perpendicular to the tangents at both ends. The smaller bound governs. See [Cantarella, Kusner and Sullivan](https://arxiv.org/pdf/math/0103224#page=3). The nearest two sampled vertices are a poor substitute because nearby points along the same smooth arc approach one another under refinement. Corners, end caps, junctions and flattened print sections need an explicit solid model.

[Coward and Hass](https://www.math.ucdavis.edu/~hass/Research/Papers/3Manifolds/PhysicalLinks.pdf) exhibit a classically split link that cannot be separated while preserving thickness and each component's length. [Work on Gehring ropelength](https://arxiv.org/abs/2506.04644) distinguishes intercomponent distance from embedded tube constraints. Even zero-thickness open chains can lock if bar lengths are fixed in three dimensions, as [Biedl et al.](https://martindemaine.org/papers/SODA99c/) show.

For two rigid pieces, fixing one usually leaves six relative pose coordinates. [Zhang et al.](https://xinyazhang.gitlab.io/puzzletunneldiscovery/) search narrow passages in that space. A missed passage gives no certificate of impossibility.

**Why the virtual chords in [Relay and Switchback](../puzzles/wire_projection.md) work.** The artificial closures may cross at designated gates. Real centerlines cannot reach the other part's virtual chord because each point of it lies within 6.4 mm of a tip while real axes need at least 7 mm separation. Thus the parity of intersection with a cut region can change only through a gate. These are conditional invariants between encounters. They give a lower bound on gates touched, with a separate collision-free witness for attainability. [Przytycki and Sikora](https://arxiv.org/pdf/math/0007134) also count crossings of an auxiliary arc, under different elastic-ring rules.

Shortening **both** chords to 9 mm actually blocks the crossing. Intersecting chords would put some tip pair at squared distance at most $2(9/2)^2=40.5<49$. This changes reachability while leaving the abstract dual graph intact.

## Motion graphs

The graph drawn on the object, the graph of legal positions and the space of all continuous motions are different inputs. In a position graph, two independent moves in either order form a square. When the moves can also run concurrently throughout that square, fill its interior. A loop around the filled square contracts. Treating it as a free generator counts a spurious puzzle. [Abrams and Ghrist](https://www2.math.upenn.edu/~ghrist/preprints/IJRR.pdf) use cubes for commuting moves. A diagonal collision or shared latch can invalidate the filling.

For moving particles on a track, collisions delete part of the product of their individual position spaces. A track with no cycles can give a motion space with many cycles. [Ghrist on graph braid groups](https://arxiv.org/abs/math/9905023) and [research on thick particles on metric graphs](https://msp.org/agt/2011/11-4/agt-v11-n4-p01-p.pdf) provide the background. The example below uses Euclidean disk separation, including across adjacent arms.

## Two beads on a cross

**Proposed bridge to [Reprise](../words/tangles.md#reprise-requires-returning-to-a-position).** A marker on each of two disks follows the centerline of a planar cross with four unit arms. The markers are the disk centers. Arms meet at $O$ and end at tips $0,1,2,3$. Equal diameter $0<d<1$ is required. Centers must stay at least $d$ apart. Assume no lifting and sufficient body room around the tracks. Initially the two centers are at $O$ and tip 0. First ignore their labels.

### Reduce every pose without creating a collision

1. Scale both positions radially outward by the same factor until the farther center reaches a tip. This continuously increases or preserves separation. The larger radius is positive, and ties send both to tips.
2. If both centers now occupy one arm, move the inner one to $O$. Otherwise leave them in place. Separation never decreases. The rule is continuous at $O$ because the inner displacement goes to zero there. The excluded collision keeps the two centers from tying on one arm.

Both steps fix the resulting skeleton throughout. It consists of one occupied tip and a second center at $O$ or on a different arm. Distances there are at least one because arm angles are at least $90^\circ$. This proves a strong deformation retraction, with the same construction valid for distinct point particles.

Write $P_i=\{O,i\}$ and $Q_{ij}=\{i,j\}$. Each pair $i\ne j$ gives the route $P_i,Q_{ij},P_j$. These exhaust the skeleton, a subdivided complete graph on four vertices. It has ten vertices and twelve edges. Contracting a spanning tree leaves three independent circles, so based loop classes form the free group of rank three.

### A route that even ordinary planar braids miss

Use the tree joining $P_0$ to each other $P_i$ in the unsubdivided graph. Denote routes by their successive $P$ indices, with the intervening $Q$ stops understood. Choose **a** as 0–1–2–0 and **b** as 0–1–3–0. Each traverses a different edge outside the tree. Reverse routes give **A** and **B**.

Play **abAB**. The beads return to their original locations and labels. Each triangle exchanges them once. The two signed counts vanish, yet the reduced word is nonempty, so this motion cannot contract on the cross. In the whole plane, the two-strand braid group is cyclic and this commutator vanishes. Removing the guide loses the obstruction.

Each triangle takes six single detent moves. The 24-step sequence has no immediate edge reversal. A based walk on a graph has a unique reduced edge path in its homotopy class, so 24 is minimal **for this class and detent metric**. This makes the order of [Reprise's gate letters](../words/tangles.md) a genuine motion invariant if each gate requires the corresponding triangle. It does not automatically retain a readable record at the finish. A player, recorder or extra mechanism must observe the history.

### A tolerance bound for the order effect

Suppose an actual guide contains the ideal paths, and each center $(x,y)$ obeys $\min(|x|,|y|)\le\delta$ and $\max(|x|,|y|)\le1+\delta$. Map a center to its dominant signed axis at radius $\min(1,\big||x|-|y|\big|)$. At a tie it maps continuously to $O$. This fixes the ideal cross, and each coordinate changes by at most $\delta$.

If $2\sqrt2\,\delta<d$, projected centers remain distinct. Any proposed contraction in the wider guide would therefore project to one in the distinct-point cross, contradicting the same skeleton proof. The argument protects the ideal loop classes. Extra physical routes or shorter gestures still need investigation. For $d>1$ on the **exact** cross, a center can no longer occupy $O$ at all. The exchange move disappears.

## Failure tests

| Perturbation | Required conclusion |
| --- | --- |
| Drop the zero-crossing component count from PD data | Reject ambiguous round trips |
| Use only pairwise winding on Whitehead or Borromean | Inconclusive |
| Use only determinant on the four-strand full twist | Inconclusive despite a connected linking graph |
| Apply a knot detector to a split ring | Specify and justify an endpoint or closure rule first |
| Fill a square of mutually blocking motions | Reject the filling unless the entire interpolation is safe |
| Replace the cross by a free plane | The commutator loses its obstruction |
| Treat 24 detent moves as 24 hand gestures | Reject the cost transfer |

The cross derivation and dimensional checks concern the stated ideal model. The literature establishes the surrounding mathematical tools. There is no physical test or historical-priority claim here.
