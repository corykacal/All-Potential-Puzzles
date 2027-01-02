# Rigid motion, narrow passages and proofs of escape

**Question.** Given pieces that fit at the start and finish, can the player actually get between those arrangements? For rigid pieces under purely geometric rules, a solution is a continuous path in the set of legal configurations. A design search needs evidence in both directions. It should construct the intended route and actively look for cheaper routes enabled by the proposed geometry.

This is a research guide and a proposed verification procedure. The small capsule example below is an analytic benchmark. No general rigid-motion planner or fabrication test is assumed.

## A diagnostic puzzle with a sharp answer

Take a solid capsule, the radius-$r$ neighborhood of a line segment of length $2a$. Mark one end. Center it along the $x$ axis in a rectangular chamber of half-dimensions $(L,w,h)$, with $L>a+r$ and $w,h\ge r$. Reverse the marked end and return the center to the origin. Allow free rigid motion, including sliding contact. Ignore gravity and how the piece is grasped. A direction mark matters because an unmarked capsule already coincides with the requested end shape.

Write $u$ for the unit vector pointing along the segment toward the mark. Every successful path crosses $u_x=0$ since $u_x$ changes from $+1$ to $-1$. The part extends $a|u_y|+r$ and $a|u_z|+r$ on each side of its center in the transverse directions. Moving the center off-axis can only decrease the available clearance to the closer wall. Hence a necessary condition is

$$
(w-r)^2+(h-r)^2\ \ge\ a^2.
$$

It is also sufficient. Choose $v$ along $(0,w-r,h-r)$ normalized to unit length. Rotate the capsule at the origin through the directions $u(t)=e_x\cos t+v\sin t$ for $0\le t\le\pi$. The largest transverse spans occur halfway through. To demand additional clearance $m$, replace $r$ by $r+m$ in every inequality, including the endpoint and axial fits.

| Parameters in mm, with $a=10$, $r=2$, $L=15$ | Answer | Failure this exposes |
|---|---|---|
| $w=h=10$ | Both coordinate-plane turns fail. A diagonal turn achieves the optimal margin $8-5\sqrt 2\approx0.929$ mm. | Testing only principal rotations misses a valid solution. |
| $w=10$, $h=8$ | Exactly four feasible directions at the compulsory section, $(0,\pm0.8,\pm0.6)$. The optimum margin is zero. | Strict separation rejects the contact path. A generic sample on the section misses all four directions with probability one. |
| $w=10$, $h=7.9$ | Blocked since $64+5.9^2<100$. | Both end poses pass every static fit check. |

The middle case has four **directions**, not four complete poses. Axial position and roll may remain free. This distinction matters when choosing what to sample. The construction generalizes to a discovery tactic. Choose a compulsory intermediate section, constrain the feasible directions on it, and then prove whether each surviving direction has an approach and an exit.

## Configuration spaces and legal contact

For a fixed solid $B_i$ in its local coordinates write $X_i(q)=R_i B_i+t_i$. A free planar pose lies in $SE(2)$ with two translational coordinates and one orientation on a circle. A free spatial pose lies in $SE(3)$ with three translational and three rotational degrees of freedom. For $n$ independently moving spatial solids start with $SE(3)^n$. If all the rules are unchanged by a common rigid transformation, fix a reference piece and use relative transforms $g_1^{-1}g_i$. This leaves $6(n-1)$ continuous coordinates. A fixed tray, absolute orientation sensor or gravity can break that symmetry.

- Store a planar direction as $(c,s)$ with $c^2+s^2=1$. Treat the ends of an angular chart as neighbors. In space, impose $R^\top R=I$ and $\det R=1$. A unit quaternion is another representation, with $q$ and $-q$ representing the same rotation. Eliminate artificial seams when computing adjacency. A marked number of full turns requires extra memory.
- Represent joints by their own coordinates or equations. Track mechanical stops, engaged teeth, latch states and allowed mode changes. A configuration including a released latch cannot be joined across a still-locked contact merely because the solids touch.
- Specify how boundaries work. For regular solid parts allowing touch, forbid intersections of their **interiors**. For strict separation of compact parts, require positive set distance. For a specified positive margin $m$, require distance at least $m$. Setting $m=0$ in this last test admits every interpenetration. Sliding guides with prescribed contact need separate equality and nonpenetration conditions.
- Use the correct motion class. Connectivity alone applies when every continuous legal geometric path is allowed. A ratchet, collision with momentum, a restricted control sequence or hidden feedback requires the transition or strategy model in [the model contract](model_contract.md).

At a fixed rotation $R$, translations of $B$ that touch or overlap obstacle $O$ form the Minkowski sum $O\oplus(-RB)$. This follows by solving $Rb+t=o$ for $t$. For a circular puck one can simply expand each obstacle by the puck radius. For a rotating bar the forbidden set changes with orientation. [Lozano-Pérez's configuration-space construction](https://lis.csail.mit.edu/pubs/tlp/spatial-planning.pdf) and [Brooks and Lozano-Pérez's subdivision with rotation](https://ijcai.org/proceedings/1983/0194.pdf) give the geometric foundations.

**Escape to infinity.** If all fixed obstacles are contained in a radius-$R$ ball about the origin and one moving rigid group in a radius-$b$ ball about its moving reference point, choose a shell of radius $S>R+b+m$ enclosing the start. Any escape crosses it. From any point on that shell, translating along the outward ray at fixed orientation preserves margin $m$. This reduces an unbounded escape query to reaching a compact goal when no leash, joint or further obstacle restricts the continuation. It does not establish that *every* internal part of the moving group can be disassembled.

## Exact decision methods and their limits

For finitely many rigid bodies with semialgebraic solids, joints and goals over rational or real algebraic data, a legal set can be specified by Boolean combinations of polynomial tests with quantifiers. For example, overlap is the existence of a common point in two transformed interiors. Rotations can use the polynomial equations above. Quantifier elimination can remove auxiliary point variables. The resulting pose-feasibility test answers one part of the question. One still has to decide **connectivity**.

| Method | Evidence to keep | Limit |
|---|---|---|
| Sign-invariant cell decomposition | Legal cells with valid boundary incidences and a chain or separating partition | A common boundary lying entirely in forbidden space supplies no transition. Include admissible lower-dimensional strata when touch is allowed. |
| Semialgebraic roadmap | A one-dimensional subset meeting and connecting each component, with paths attaching the endpoints | Connectors and their validity are essential. A graph of random poses has a different guarantee. |
| Geometric separator | A continuous quantity that must cross a specified value, plus an exhaustive obstruction on that entire section | A feasible point on the section alone gives neither access nor exit. |
| Exact finite reduction | A legal projection for every continuous play and a lift of a matching witness | Event counts transfer only with a cost argument. Equal component counts alone do not transfer them. |

[Schwartz and Sharir, *Piano Movers II*](https://www.sciencedirect.com/science/article/pii/0196885883900143) give a polynomial dependence on geometric input complexity for fixed degrees of freedom in their setting. [Basu, Pollack and Roy](https://doi.org/10.1090/S0894-0347-99-00311-2) give a roadmap construction with arithmetic complexity $s^{k'+1}d^{O(k^2)}$ for their class of sets defined by $s$ polynomials of bounded degree $d$ in $k$ variables, lying on a variety of real dimension $k'$. This bound concerns their algebraic representation. Bit lengths, preprocessing, and the number and degrees of polynomials after eliminating variables still matter.

For the generalized movers' problem where the number of degrees of freedom grows, [Canny's PSPACE result](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/6041.html), together with Reif's hardness result, gives PSPACE-completeness. This says little about the difficulty of a particular two-piece puzzle. None of these results automatically optimizes gestures, proves a bound on player time, or covers general dynamics with arbitrary feedback.

### A finite map always exists

Finitely many rigid bodies with semialgebraic shapes have a finite map of their motions, turning included. [Schwartz and Sharir](https://www.math.tau.ac.il/~michas/ss2.pdf) cut the legal positions into finitely many cells with known neighbors. Two positions are joined exactly when a chain of neighboring legal cells joins them. What stays open is size. Counting components and holes takes singly exponential bounds in the number of bodies, while every known triangulation is doubly exponential ([Basu's survey](https://arxiv.org/abs/1409.1534)). [Basu and Karisani](https://arxiv.org/abs/2009.13365) give a singly exponential complex that is right up to a chosen dimension.

### Few bodies are easy

**Claim.** Fix K. Given at most K polyhedral solids as lists of tetrahedra with rational corners, and two rational arrangements, one can decide in time polynomial in the number of input bits whether a continuous motion joins them. Parts may slide, turn and touch, and their interiors may not overlap.

*Proof.* Write each pose as a matrix R and a shift t with $R^\top R=I$ and $\det R=1$. This uses 12K variables on a variety of dimension 6K. The interiors of two solids meet exactly when two of their open tetrahedra meet, since a nonempty open overlap is not covered by finitely many faces. Two open tetrahedra are disjoint exactly when some face normal, or some nonzero cross product of an edge of each, separates them weakly. That is one of at most 44 directions, and each test compares corner values. So N tetrahedra give O(N²) polynomials of bounded degree with coefficients about as long as the input. A roadmap through the two arrangements takes $s^{6K+1}d^{O(K^2)}$ steps on numbers longer than the input by a factor $d^{O(K^2)}$ ([Basu, Pollack and Roy](https://doi.org/10.1090/S0894-0347-99-00311-2), Theorem 3.6 of the survey). For fixed K this is polynomial. ∎

**Consequence.** It is PSPACE-complete to decide whether two solutions of a formula are joined by single changes through solutions (`solution_graphs` in the [index](../../index/known.md)). Suppose a polynomial-time recipe turned every formula and two of its solutions into such a puzzle with at most K bodies, with start and goal joined exactly when the solutions are. Then P = PSPACE. A compact machine for every rule therefore needs a growing number of bodies, unless P = PSPACE. Few bodies remain possible when their shapes may have very many faces or digits. This is a direct use of known bounds. [Reif](https://doi.org/10.1109/SFCS.1979.10) proved the hardness for growing linkages.

### The same map for every small gap

**Claim.** Let the parts, the tray, the start and the goal depend semialgebraically on a gap $\varepsilon>0$. Then there is an $\varepsilon_0>0$ such that all gaps below it give homeomorphic motion spaces, and the start reaches the goal for all of them or for none.

*Proof.* The pairs of a gap and a legal arrangement form a semialgebraic set. Hardt's theorem ([Theorem 2.15 here](https://arxiv.org/abs/0709.3283)) cuts the gaps into finitely many points and intervals over which the motion space has one type. Take the interval that ends at zero. The gaps at which the start reaches the goal form a semialgebraic set as well, because connected components of a semialgebraic family can be described with finitely many tests. So it is a finite union of points and intervals, and near zero it is everything or nothing. ∎

With more parameters the same argument gives finitely many different motion maps for a whole family of dimensions. It covers turning parts. It gives no size for $\varepsilon_0$, and gap zero can behave differently. To settle every small gap it is enough to settle a sequence of gaps that tends to zero. [Davis](https://cs.nyu.edu/~ed1/papers/path.pdf) proves a related result for shapes that are slightly smaller everywhere.

## Topological reductions and negative certificates

For ordinary geometric reachability, the relevant invariant is the path component of the start. Semialgebraic connected components are path connected. Winding, linking or a parity label may distinguish some components. Equality of an incomplete invariant can leave several components possible. A path constrained to collect a word or visit a checkpoint also needs the mission history.

Three useful reductions differ in their hypotheses.

1. **Overlapping regions.** A finite collection of path-connected legal regions with verified nonempty overlaps yields paths along its intersection graph. To prove a negative result one must account for the entire legal domain and all possible connections. For a finite cover by closed convex sets in Euclidean space the [nerve theorem](https://arxiv.org/abs/2203.03571) also recovers homotopy type using the full intersection complex. The graph alone invents a loop around three pairwise-overlapping regions with a common triple intersection.
2. **Level components.** Collapse each connected component of a level of a scalar function, such as radius, to a point. A [Reeb graph](https://arxiv.org/abs/1501.04147) records how these pieces join under suitable regularity. Preserve components that have the same height but different exits. Contracting all states with the same radius would destroy the folds in [the disc construction](../tracks/dial_transfer.md). Use complete gate strips and an explicit lift when counting crossings.
3. **Certified separating sets.** Show that the feasible space cannot traverse a barrier between start and goal. For a bounded domain a closed separating surface made entirely of forbidden poses is one option. [Li and colleagues](https://wpcdn.web.wsu.edu/wp-labs/uploads/sites/3527/2024/12/li2020towards.pdf) study constructing such infeasibility evidence. A learned surface is a proposal until separation, including periodic seams, and collision on the whole surface have been verified.

### A two-graph search that can return unknown

Cover the entire bounded query domain by finite closed cells, including the necessary charts and their identifications. Classify cells as wholly legal, wholly forbidden or mixed with conservative bounds. Keep all three distinctions when splitting a cell. This is a proposed use of the principles behind [soft subdivision search](https://www.sciencedirect.com/science/article/pii/S0925772115000280).

- **Inner graph.** Join legal, path-connected regions with verified legal connectors. A start-to-goal path gives a motion witness. A box intersected with a joint manifold can be disconnected, so a plain box label may not suffice.
- **Outer graph.** Retain all cells except those proved wholly forbidden. Include every possible touching adjacency, even corners and chart identifications, and all possible start and goal cells. A missing path proves impossibility. Otherwise a physical path would connect two disjoint finite unions of closed cells without leaving their union.
- **Refinement.** Split mixed cells along the apparent bottleneck. Retain an unbiased refinement schedule if relying on a resolution guarantee. If the inner graph still fails and the outer graph still connects, report the unresolved cells and the resolution. Equality-only passages can stay unresolved indefinitely.

For shortest-path lower bounds, mark each mandatory event on a strip or another guard with a proved counting convention. Every physical play must trace an outer walk whose charged cost is at most the play cost. Counting grid steps as hand motions violates this requirement. A lifted inner witness of matching cost closes the gap.

## Practical search for narrow tunnels

Start with a pose metric scaled to the moving geometry. A translation of 1 mm and rotation by 1 radian have very different effects on a long piece. If all points lie within radius $b$ of the pose origin, a relative rotation through the smaller angle $\phi$ displaces each by at most $2b\sin(\phi/2)$. Add the translation magnitude for a conservative pose-change bound. For unit quaternions the smaller angle is $2\arccos(|q_1\cdot q_2|)$. Use this for proximity and subdivision. A cost that counts gate crossings needs its own labels.

| Situation | Candidate generator | Verification question |
|---|---|---|
| Many starts on one fixed assembly | [Probabilistic roadmaps](https://kavrakilab.rice.edu/publications/kavraki-svestka1996probabilistic-roadmaps-for.html) reuse samples and local edges. | Did every reused edge survive the last geometry and contact-policy change? |
| Single start and goal | [Rapidly exploring random trees](https://msl.cs.uiuc.edu/~lavalle/papers/Lav98c.pdf) grow toward samples. Bidirectional growth is useful for reversible paths. | Are the backward edges traversable in the forward sense? |
| Narrow channel between two collision regions | [Bridge sampling](https://adacomp.org/wp-content/uploads/2016/01/tro05.pdf) proposes a free midpoint between nearby colliding poses. Mix with general sampling. | Do the two sides connect to the needed components, or only to a pocket? |
| Rigid wire disentanglement | [Zhang, Belfer, Kry and Vouga](https://xinyazhang.gitlab.io/puzzletunneldiscovery/) match features to seed narrow tunnels, explore routes out, then connect those routes. | Can exact tip and tube checks validate the entire approach, twist and departure? |
| Exact joint equalities | [AtlasRRT](https://www.iri.upc.edu/people/porta/Docs/tro13a.pdf) uses local coordinates on a constraint manifold. | Are rank changes, singular branches and switches between contact sets covered? |
| Nearly touching assembly surfaces | The [Critical-Manifold Guided RRT preprint](https://arxiv.org/abs/2607.17898) biases sampling toward contact neighborhoods. | Does the claimed positive-clearance assumption hold in the intended model? |

For an open target of probability mass $p$, $N$ independent samples miss it with probability $(1-p)^N$. This estimate concerns hitting that region, not connecting a whole path. Equality constraints of lower dimension have zero ambient volume. An ambient sampler with a density almost surely never hits them exactly. Use intrinsic parameters, analytic guards or validated projection.

[Geometric RRT completeness](https://arxiv.org/abs/1809.07051) concerns the large-sample limit under assumptions including clearance. Optimality is a further property. Compare [Karaman and Frazzoli](https://arxiv.org/abs/1105.1186) with [Solovey and colleagues' analysis of the RRT* proof](https://arxiv.org/abs/1909.09688). Match the actual algorithm, connection rule and cost to the theorem. A finite failed run establishes no lock, and an asymptotic path-length result supplies no exact event minimum.

## Assemblies, groups and rotating contacts

Specify whether one independent piece, a rigid group, two groups, or several independently moving parts may move at once. A disassembly sequence is reversible as a geometric assembly recipe only under reversible rules. Record support, fixtures and grasp access separately.

**Rigid subset moving along a prescribed path.** For each ordered pair $i,j$, draw $i\to j$ if moving $i$ along the specified common rigid transformation would violate the collision policy with stationary $j$ at some time. A proper nonempty subset can follow that transformation as a group exactly when it has no outgoing edge to the complement, assuming no other constraints. Internal relative poses are fixed. Exterior obstacles can be represented by permanently fixed nodes. With no external obstacles a sink strongly connected component gives a candidate whenever there is more than one component. [Wilson and Latombe](https://www.sciencedirect.com/science/article/pii/0004370294900485) develop directional blocking graphs. A graph built for one initial translation does not test a later turn or all other directions.

**Choosing a subset and a path.** [Two-handed assembly sequencing](https://lis.csail.mit.edu/pubs/tlp/two-handed-sequencing.pdf) shows NP-completeness of finding a removable rigid subassembly under the paper's arbitrary-path formulation, even for polygonal assemblies in the plane. This is distinct from planning a known rigid pair against a fixed obstacle, and from allowing independently moving groups. In [False Twin](../puzzles/false_twin.md), checking only one-piece removals would discard the assembly made by joining two pairs. The isolated packing needs a stronger argument involving simultaneous rotations.

**Infinitesimal tests.** At a smooth frictionless contact point $p$ let $n$ point from piece $i$ toward $j$. For a velocity $v_i$ at body origin $o_i$ and angular velocity $\omega_i$, write $V_i(p)=v_i+\omega_i\times(p-o_i)$. The first-order separation condition is

$$
n\cdot\big(V_j(p)-V_i(p)\big)\ge 0.
$$

Account for every active contact and joint, and remove the common rigid motion. A nonzero solution can be spurious. At the origin $y\ge x^2$ and $y\le0$ permit a linearized horizontal velocity even though the feasible set contains only the origin. [First-order contact mobility](https://www.sciencedirect.com/science/article/pii/0094114X9500002G) motivates testing the contact model explicitly.

Conversely, if a finite set of differentiable necessary local constraints admits only the zero normalized displacement after fixing symmetries, the configuration is isolated. Otherwise take a convergent sequence of distinct feasible poses approaching it in a local chart, normalize their displacement vectors, and pass to a unit subsequential limit. First-order expansion makes that nonzero limit satisfy the linearized constraints, a contradiction. At nonsmooth edge contacts, prove the constraints are necessary on **every** allowed branch. Incorrectly imposing several alternative normals together can manufacture a false lock.

**How many contacts hold a part.** Three points hold any flat polygon without parallel edges against sliding and turning, and four always suffice ([Czyzowicz, Stojmenovic and Urrutia](https://www.matem.unam.mx/~urrutia/online_papers/IMMOB.pdf)). Two touching objects that can reach another touching position can get there without losing contact ([Hopcroft and Wilfong](https://doi.org/10.1177/027836498600400403)). [Halperin, Latombe and Wilson](https://doi.org/10.1007/s004539910025) split the motions of an assembly into cells with the same blocking relation and find every first move by a shift or a tiny turn. A lock against tiny turns settles real turns only when the isolation argument above applies.

**Many hands.** Convex parts always come apart when each has its own hand. [Ten problems in geobotics](https://arxiv.org/abs/2408.12657) lists what is open with two hands and with turning.

Physics-based methods such as [Assemble Them All](https://arxiv.org/abs/2211.03977) can propose contact-rich moves. [ASAP](https://arxiv.org/abs/2309.16909) addresses sequence planning with physical feasibility. A simulated extraction that relies on numerical penetration, an unavailable grip or an unsupported stack still needs an independent geometric and handling check.

## Continuous collision certificates

For each moving pair, specify the entire interpolation law. Two poses alone do not identify a motion. A rotation through a full turn has identical endpoints. Linear interpolation of triangle vertices follows chords rather than the corresponding rigid arcs.

### A checkable separation bound on one time interval

At a reference time $t_0$ obtain a validated lower bound $d_0$ on separation of the nominal solids. For each piece $i$ and every time in the interval bound the reference-point translation by $\Delta_i$ and relative rotation angle from $t_0$ by $\Phi_i\le\pi$. Let $b_i$ bound the radius about that reference point. If each physical point stays within $\epsilon_i$ of the nominal posed solid, then

$$
L_{ij}=d_0-\sum_{k\in\{i,j\}}\left(\Delta_k+2b_k\sin(\Phi_k/2)+\epsilon_k\right)
$$

is a lower bound on true separation throughout the interval. Apply the triangle inequality to a pair of points, then take the infimum. For bounded speeds one may instead use $(v_k^{\max}+b_k\omega_k^{\max})\max|t-t_0|$ for the motion term. Angle bounds must cover intermediate excursions.

For example, a 30 mm lever arm with at most 1° excursion and 0.1 mm translation loses at most 0.624 mm to motion, rounded upward. A certified static gap of 1.05 mm with a stationary second body and combined geometry error 0.20 mm leaves at least 0.226 mm. This arithmetic example does not assign those tolerances to a particular printer.

If $L_{ij}$ exceeds the requested margin, accept that pair for that interval. Otherwise subdivide, obtain a tighter bound or return unknown. A negative lower bound leaves the collision question undecided. For enduring contact, use a distinct nonpenetration proof, such as exact support inequalities along a known sliding face.

### How to get a defensible static bound

- For unit direction $n$, the projected gap $\inf_{y\in B} n\cdot y-\sup_{x\in A} n\cdot x$ is a separation lower bound. Compute extrema conservatively. A single pair of nearby points supplies an **upper** bound on minimum distance. It cannot certify a gap. [Gilbert, Johnson and Keerthi](https://graphics.stanford.edu/courses/cs164-09-spring/Handouts/paper_GJKoriginal.pdf) give a classic convex distance method. A candidate separating direction can be independently verified.
- For nonconvex parts use certified enclosing volumes and refine overlapping pairs down to solid primitives. Inclusion in a convex hull gives a useful one-sided test. Overlapping hulls leave the original solids undecided. Surface-only intersection tests can miss one closed solid wholly inside the other.
- Record the inequalities, interval endpoints, motion bounds, shape version and numerical error treatment. Directed rounding or exact comparisons matter near equality. [Controlled conservative advancement](https://gamma-web.iacs.umd.edu/papers/documents/articles/2009/tang09.pdf) and [inclusion-based collision detection](https://continuous-collision-detection.github.io/tight_inclusion/CCD-benchmark-paper.pdf) address different trajectory models. [Intersection-free rigid body dynamics](https://ipc-sim.github.io/rigid-ipc/assets/rigid_ipc_paper.pdf) discusses bounding the discrepancy between curved trajectories and piecewise linear approximations.

## Tolerance and transfer to a physical puzzle

Suppose measured or justified bounds give nested solids $B_i^-\subseteq B_i^{\rm actual}\subseteq B_i^+$ in the same part coordinates. With the same motions, frames, goals and monotone collision policy, their legal spaces satisfy

$$
F(B^+)\subseteq F(B^{\rm actual})\subseteq F(B^-).
$$

Check the intended route with the larger solids. Attack the claimed lower bound with the smaller solids. A common feasible witness on the first side and a no-shortcut argument on the second prove a robust optimum if the event map and costs remain valid across the family. A jam for the largest solids or a shortcut for the smallest alone does not establish what happens on every actual build. If clearances also change stops, sensing or allowed motion, bound those changes separately. A single witness for every build is a stronger statement than allowing a different witness for each build.

| Project question | First check | Deliberate challenge |
|---|---|---|
| [Relay and Switchback](../puzzles/wire_projection.md) | Bound the upright route over each entire leg. | Permit full spatial rotation when testing the parity obstruction. Check whether altered tips invalidate the virtual-chord argument. |
| [Breakwater](../puzzles/breakwater.md) | Expand posts by puck radius and test planar connectivity. | Permit a tilted or lifted puck to identify which guides or rules keep the reduction valid. |
| [False Twin](../puzzles/cage_tolerance.md) | Test prescribed rigid splits, then all relative motions at the locked packing. | Shrink solids before extrapolating an exact-contact lock to a positive-clearance cage. |
| [Ferry](../puzzles/ferry.md) | Check the packed endpoints and the swept unit translations separately. | Enable simultaneous slides or slight rotations. A shorter path changes the physical interpretation of the grid count. |
| [Crescent discs](../tracks/dial_transfer.md) | Project complete strip crossings and lift the witness. | Vary eccentricity, tilt, pin engagement and optical registration independently. |

For discovery, retain a candidate's **best validated path**, **best obstruction or lower bound**, and **remaining uncertainty** separately. A puzzle with a narrow gap between proved cost bounds is attractive for certification. A puzzle whose verdict changes under a tiny perturbation is useful as a stress test. Neither observation alone estimates human difficulty.
