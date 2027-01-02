# How to check a discovery independently

**Strongest new check.** On the three-disc puzzle, parity alone admits an invalid 91-beat solution. Keep that same parity bit and charge a signed correction on each step. An independent calculation then proves the true **135-beat** minimum and recovers all **2,304** optimal index walks. The correction vanishes on valid solutions. This gives a small proof obligation even though the full signed winding can grow without bound.

The first two sections give the calculation and ways to falsify it. Later sections cover proofs about other mechanisms, mathematical software and physical tests. These are research notes. The weighted graph experiment was run in memory. The proposed general checkers and fabrication tests have not been implemented here.

## A compact lower bound for the combined Crescent mission

Use the [three tracks and headings](../tracks/crescent.md) and [signed crossing rules](../tracks/interaction_search.md). A move advances or retreats each of the three indices by one and changes all three heights in the same direction. The sighting is available at the reachable triple $(11,9,3)$ by adjusting headings at no beat cost. Mark it seen on arrival. Stop **at the first** $(19,11,19)$, even if the mission failed.

Let $x$ indicate that C's index is in $[7,9]$ and let $y$ indicate that A's index is in $[5,7]\cup[10,13]$. For a directed edge $e:u\to v$ set

$$
w(e)=(1-y(u))(x(v)-x(u)),\qquad W=\sum_{e\text{ in walk}}w(e).
$$

No move changes both bits. Every complete walk starts and ends at the same corner of the bit square. Reduced closed walks on this square wind around it in one direction, possibly zero times. Thus $W=0$ is equivalent to the required cancellation here. This equivalence would need a new proof for a different letter system.

### A signed cost that leaves every real solution unchanged

Store only the triple, a seen flag and $W\bmod 2$. Accept the seen exit with even parity. For an integer $\lambda$, give each edge the auxiliary cost

$$
c_\lambda(e)=1+\lambda w(e).
$$

A complete walk of length n has auxiliary cost $n+\lambda W$. Every true solution has that same cost n for **every** multiplier. Minimizing the auxiliary cost over the enlarged set of even-winding walks therefore gives a lower bound on the true minimum. A nonzero-winding minimizer might say nothing about feasibility. This is a use of [Lagrangian relaxation for shortest paths](https://onlinelibrary.wiley.com/doi/10.1002/net.3230100403) with a signed equality and a finite remainder state.

The following results use the same graph each time. The last column counts walks by their actual signed winding among the minimum auxiliary-cost walks.

| Multiplier | Lower bound | Winding and count |
| ---: | ---: | --- |
| 0 | 91 | $W=2$ gives 512 |
| 22 | 135 | $W=0$ gives 2,304 and $W=2$ gives 512 |
| 23, 24, 25 or 26 | 135 | $W=0$ gives 2,304 |
| 27 | 135 | $W=0$ gives 2,304 and $W=-2$ gives 512 |
| 28 | 133 | $W=-2$ gives 512 |

For $\lambda=24$, the edge costs can be −23, 1 or 25. Ordinary breadth-first search and Dijkstra's nonnegative-cost guarantee do not apply to these costs. Reproduce the calculation as follows.

1. Generate successors directly from the three level lists. Explore from the start, updating both flags deterministically. Keep the exit copies terminal. The reachable graph has 1,058 vertices and 2,416 directed edges. Exactly three vertices cannot reach the accepting exit. These are the unsuccessful terminal copies.
2. Set the accepting exit label to zero and other labels to infinity. Relax $d(u)\gets\min(d(u),c_\lambda(u,v)+d(v))$ on every edge until stable. For a finite graph with N vertices, a strict improvement after $N-1$ full passes warrants checking for a negative cycle. A repeatable negative cycle reachable from the start and able to reach acceptance makes that multiplier useless for this bound.
3. Check the labels independently. Require zero on the accepting exit, and $d(u)\le c_\lambda(u,v)+d(v)$ on **every** edge with a finite successor label. Every predecessor of a finite label must be finite. The infinite-label set must exclude acceptance and be closed under outgoing edges. Summing inequalities on any successful walk proves the lower bound. For 24 the finite labels range from −6 to 138 and the start label is 135.
4. Retain finite edges attaining equality and reachable from the start along equality edges. For 24 this gives 337 vertices and 359 edges. A topological sort processes all 337, so there are no cycles in this subgraph. Give the start count one and add counts along all retained edges in topological order. The accepting count is 2,304. Each optimal walk must use only equality edges because the individual slacks are nonnegative and sum to zero.

There is a short way to prove that the count excludes false positives. Every 24-minimizer has $n+24W=135$. The bounds at 23 and 25 give $135-W\ge135$ and $135+W\ge135$. Consequently **every such minimizer has $W=0$**, and every true 135-beat solution appears among them. For another puzzle, a tie at only one multiplier may leave invalid minimizers. Count exact cumulative offsets on the equality graph, refine the remainder, or retain a stronger history model. Never assume a graph of equality edges is acyclic when costs can be zero or negative.

### Full witness without a search order

Each digit represents one edge. Read the digit as three binary bits for A, B and C in that order, most significant first. A 1 increments the local index and a 0 decrements it. For example, 1 means $(-1,-1,+1)$. Concatenate all nine rows. Recheck bounds and equal heights at every step.

~~~text
777117727272771
141414117711772
727277441414144
224466363636644
141414422636363
414141553363636
331141414113355
772727277441414
144772727277477
~~~

At beat 75 the triple is $(11,9,3)$ and $W=1$. Register the sighting at headings $(9,16,2)$. At beat 135 the triple is $(19,11,19)$ and $W=0$. The [two-mark tally](../tracks/dial_transfer.md) ends at 2. This is an abstract witness. The plate clearance and visibility arguments are separate.

### Counterexamples to overgeneralizing the compression

An independent search kept the full integer W through a finite depth. For a fixed triple, seen flag and integer W, two prefixes have identical futures. Retaining only the shortest length and its multiplicity for that state suffices to find the **first** arrival for each winding.

| Final W after sighting | First exit length | Walks at that length |
| ---: | ---: | ---: |
| 2 | 91 | 512 |
| 1 | 109 | 256 |
| 0 | 135 | 2,304 |
| 3 | 135 | 5,120 |
| −1 | 153 | 512 |
| 4 | 171 | 4,096 |

These are all final windings attained through 171 beats. Modulo three gets the optimal length but counts 7,424 walks at 135. Modulo four is the smallest plain modulus that gets this instance's length and count. It first accepts false positives at 171. The [interaction search](../tracks/interaction_search.md) gives a different marking where modulo four fails even for the optimum.

For discovery, vary the multiplier and the modulus separately. A cheap invalid walk with a large positive W can be penalized by increasing $\lambda$. A negative-W rival can then become cheap. The best bound is obtained by taking the maximum of valid lower bounds. A gap to the best true witness remains unresolved. For several independent signed equalities, use a dot product of multipliers and increments. Do not assume that signed totals recognize a general noncommutative word.

## What to ask a solver to prove

Start from the [model contract](model_contract.md). Freeze initial states, command permissions, observed outcomes, event weights, mission memory, failure and first-exit rules. Keep a compact witness or obstruction and a procedure for regenerating the legal transitions independently. This follows the [certifying algorithms approach](https://people.mpi-inf.mpg.de/~mehlhorn/ftp/CertifyingAlgorithms.pdf).

| Claim | Sufficient evidence | Adversarial check |
| --- | --- | --- |
| A tiling exists | A placement for each required piece with verified inventory, proper rotations, coverage and no overlap | Reflect one chiral piece or permit an unintended duplicate |
| An arrangement can be assembled | A sequence of allowed group motions with collision-free swept volumes | Hold all but one piece fixed in [False Twin](../puzzles/false_twin.md) and compare with its pair split |
| Minimum cost is K | A legal witness of cost K and a lower-bound potential of K with all required edge inequalities | Add a previously omitted simultaneous move or change a slide into an arbitrary glide |
| No solution exists | A set containing every allowed start, closed under every allowed transition, excluding every goal | Remove a gate from the solver's adjacency list while retaining it in the drawing |
| Every shorter route fails | A proof covering every smaller allowed cost or a matching all-depth bound | Test an exit reachable in one step but unreachable in exactly two |
| Every player can force success with the given clues | A strategy indexed by observable histories and a decreasing rank for all allowed outcomes | Give indistinguishable hidden states different required first actions |
| There are exactly N solutions | A complete, duplicate-free enumeration or a proved counting recurrence with explicit equivalences | Count direction words, index walks, symmetry classes and continuous poses separately |

For shortest paths, an admissible distance-to-go label vanishes at all accepted goals and decreases by at most the edge cost. If only a subset of the state space is represented, prove closure or show why any omitted state cannot improve the bound. Replaying the search's favorite path tests only that path.

## Linear-program certificates for a physical lock

The [False Twin tolerance proof](../puzzles/cage_tolerance.md) turns a possible first exit into a finite set of linear inequalities. Three separate obligations matter.

1. The moving reference frame stays regular until the proposed boundary. The initial state is strictly inside it.
2. Every physically attainable boundary pose satisfies the relaxation. In particular, reversing the order of inset face samples would force a common interior point in the retained voxel cores. A linearized velocity argument alone would leave finite clearances untreated.
3. The relaxation, together with the known boundary bounds, places every monitored quantity **strictly inside** its threshold. Thus continuity forbids the first exit.

An independent checker can use approximate dual multipliers with exact arithmetic. For $Cv\le b$, $|v_j|\le r_j$, a desired upper bound on $a^\top v$, and **any** nonnegative rational vector p,

$$
a^\top v \le p^\top b+\sum_j r_j\,\big|a_j-(C^\top p)_j\big|.
$$

Multiply the inequalities by p and bound the residual component by component. A small residual without a proved variable bound is insufficient. For the cage, all $r_j=0.19$ at a hypothetical first exit. The 204 rows and 240 objectives can be rebuilt from the two labeled layers. The reported displacement and slope bounds are below 0.172436 and 0.052282, against thresholds 0.190 and 0.055. The original dual weights were transient. Regenerate and check them before claiming a portable machine certificate.

The method extends to pose boxes with different component bounds and to intervals for uncertain coefficients if the final upper bound includes their worst-case effect. [Obua's proof of bounds for real linear programs](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol05021/DagSemProc.05021.18/DagSemProc.05021.18.pdf) and [Jansson's rigorous linear programming bounds](https://epubs.siam.org/doi/10.1137/S1052623402416839) give relevant precedents.

## Lean and the boundary of a formal claim

[Puzzle.lean](../../Puzzle.lean) contains generic walk, invariant, projection and bit-debt theorems. In particular the hypotheses of the Relay and Switchback bounds include a walk of flips. The [continuous contact argument](../puzzles/wire_projection.md) is what connects a moving hoop to those combinatorial events.

A useful order of formalization is as follows.

1. Generalize the unit-cost walk lemma to signed integer edge weights and potentials. Prove the inequality by induction on a finite walk. Nonnegativity of the auxiliary weights is unnecessary for telescoping. Add a separate lemma for silent steps whose projection leaves the state unchanged.
2. Define a finite checker for the instance, goal, legal successors, witness and potential. Prove that acceptance implies feasibility and the claimed bound. Verify that the enumerated successor function is complete for the stated rules. A theorem quantified only over a supplied edge list allows a dishonest list to hide shortcuts.
3. Formalize the residual inequality above over integers after clearing positive denominators. Require dimensions, signs, scale factors, all input bounds and every objective. Prove the physical-to-linear implication separately.
4. Bind the theorem to the canonical data. Reject −1 as a gate identifier before indexing, check every stored route against recomputation and confirm orientations, units and rounding conventions. A theorem about an unconnected literal does not authenticate the file a printer used.

For a formal result, record the actual Lean version, imported modules, theorem statement and the output of a dependency audit with `#print axioms`. Review extra axioms, admissions and any compiler-dependent reduction. [The Lean 4 system paper](https://lean-lang.org/papers/lean4.pdf) describes the prover. The [Lean reference on axioms](https://lean-lang.org/doc/reference/latest/Axioms) explains the additional trust in native evaluation. Tools available in newer versions are not automatically present in a minimal installation.

## Symbolic reachability and independently checked search

For larger finite puzzles represent a set of states by a Boolean predicate. With initial predicate I and transition relation T, iterate

$$
R_0=I,\qquad R_{j+1}(s')=R_j(s')\lor\exists s\,[R_j(s)\land T(s,s')].
$$

Here $R_j$ covers states reachable in at most j transitions. Include state validity, observer memory and terminal behavior in T. A fixed point excluding the goal is a complete obstruction on the finite model. Binary decision diagrams can share repeated subfunctions but may grow exponentially with an unfavorable encoding or variable order. See [Burch and colleagues on symbolic model checking](https://www.cs.cmu.edu/~modelcheck/ed-papers/smctsab.pdf).

| Method | Product to check | Limit |
| --- | --- | --- |
| Bounded SAT | Encode a legal prefix reaching the goal at any depth through K. Check a satisfying witness or an independently validated refutation | Exact-depth UNSAT can miss earlier wins. With absorbing exits, explicitly allow termination of the prefix |
| IC3 or property-directed reachability | Obtain an invariant J and check $I\Rightarrow J$, $J\land T\Rightarrow J'$ and $J\Rightarrow\neg G$ | This is a safety proof. A progress guarantee needs extra reasoning |
| Proof-logged integer or Boolean optimization | Verify the incumbent and an infeasibility proof for a strictly better objective | Recheck the physical encoding, symmetry restrictions, variable domains and objective |
| Counterexample-guided refinement | Start with a model containing all concrete behaviors. Replay each candidate violation and split the abstraction where a concrete prefix first becomes impossible | A spurious shortcut is not evidence of a real one. An underapproximation cannot exclude missed behaviors |

Relevant primary accounts include [Bradley's IC3 paper](https://theory.stanford.edu/~arbrad/papers/IC3.pdf), [Clarke and colleagues on abstraction refinement](https://cs.uwaterloo.ca/~bbonakda/teaching/ECE725/papers/CEGAR.pdf) and [Cruz-Filipe and colleagues on LRAT certificates](https://arxiv.org/abs/1612.02353). For optimization, [Demirović and colleagues](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CP.2024.9) cover state and transition proofs for dynamic programming. [Koops and colleagues](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CP.2025.21) describe proof logging with VeriPB and CakePB. These are potential verification tools, with no dependency on them in the current project.

In a physical model the same refinement idea can split a falsely merged pair of slot branches, add a missing contact mode or restore a hidden rotation. To prove a lower bound, preserve every genuine solution and give its projection no greater cost. To prove the matching upper bound, lift one actual optimal witness through all its intermediate poses.

## Clearance over time, including adversarial motion

For a swept-motion witness, a simple certified bound can replace dense sampling. On a time interval suppose a body translates by at most d relative to its midpoint pose, rotates by at most $\alpha\le\pi$ and lies within R of its rotation reference. Each point moves by at most

$$
d+2R\sin(\alpha/2).
$$

If a verified lower bound on midpoint separation exceeds the sum of both bodies' motion bounds plus geometric uncertainty, the whole interval is clear. Otherwise subdivide or switch to an exact contact argument. This test requires proven bounds throughout the interval. Endpoint angles alone can conceal a complete revolution. A required sliding contact with zero gap needs a one-sided nonpenetration proof.

For global obstruction, cover all relevant relative poses and orientation charts, including transitions across chart seams. Classify regions as proved free, proved impossible or unresolved. Keep unresolved regions in any overapproximation used to exclude paths. Include every possible adjacency, even point contacts allowed by the rules. To infer a positive path from free regions, exhibit connected crossings between them. A bounded search box needs an argument that reaching its boundary already counts as escape or that no relevant pose lies beyond it.

Use outward-rounded interval enclosures, validated transcendental bounds and a record of the domain partition. [Solovyev and Hales](https://arxiv.org/abs/1301.1702) demonstrate formal nonlinear inequality checks with Taylor bounds. [Subdivision motion planning with soft predicates](https://cs.nyu.edu/~exact/doc/motion-planning-socg12.pdf) highlights an indeterminate range between robust passage and robust exclusion. For a bounded nonlinear satisfiability query, [Gao, Avigad and Clarke](https://arxiv.org/abs/1204.3513) distinguish exact unsatisfiability from satisfiability of a weakened formula. A weakened witness needs independent validation. A solver tolerance on a squared-distance expression is not directly a distance in millimeters.

## Hidden outcomes, control and irreversible moves

For a finite puzzle with uncertainty and an observable, absorbing win, group states consistent with the player's history into a belief B. To certify a forced win in k commands, require one command legal in every state of B and a lower-rank certificate for **every** nonempty successor belief after every possible observation. Blocked moves, ambiguous clicks and failed attempts are outcomes when the player can experience them. Start at rank zero only when all remaining possibilities are already successful. To prove a worst-case lower bound, show that each proposed command permits some losing or sufficiently slow outcome. These tests apply to finite-horizon sure winning under the specified adversarial model. Different probability or fairness assumptions change the problem.

For [Night Crossing](hidden_state.md), adding tactile feedback splits beliefs and can invalidate a blind lower bound. See [games with imperfect information](https://arxiv.org/abs/0706.2619). For a moving physical controller, ensure the abstract command is executable and every concrete outcome has a permitted abstract successor, as in [feedback refinement relations](https://arxiv.org/abs/1503.03715). A tilt or impact puzzle also needs velocity, timing, laws of contact and bounds on disturbances. [Taylor-model flowpipes](https://home.cs.colorado.edu/~xich8622/papers/rtss12.pdf) can enclose trajectories for specified dynamics and transitions over a bounded horizon. An enclosure meeting a forbidden region can be inconclusive. Missing a contact mode invalidates an exclusion claim.

## Fabrication tests that could overturn the claim

Fix which claim is being tested. One nominal route, a common route for every admissible build, and a route individually adapted to each build have different quantifiers. A player who cannot observe a tolerance may need one policy that works across all of them.

| Puzzle | Check that the intended route works | Try to defeat the lower bound |
| --- | --- | --- |
| Relay and Switchback | Check axes, gate spacing, smallest surface clearance and back flattening over the swept path | Look for a thin section that defeats the retained-ball argument, excessive flex or a tip crossing a solid wall |
| Crescent | Check peg movement through all turns and five clear axial rays at the registered pose | Tilt or partially withdraw the pin within permitted play, turn two discs together, approach the outer rim early and try a mirrored stack |
| False Twin | Verify the open pair split and insertion in reverse | Check the whole retained core after corner relief. At 20 mm pitch, a local inward loss above 0.16 mm leaves the particular cage proof inapplicable |
| Breakwater | Test small-puck release along the full intended corridor | Try a diagonal passage with the large puck, post displacement and each allowed removal. Record any out-of-plane lift separately |

For the [two-mark tally](../tracks/dial_transfer.md), observe both flanks at 44.7 and 45.7 mm. A return to the entry flank is not a completed crossing. For aligned marks, count inward as +1 and outward as −1. Check the sign in both directions. A click at the centerline alone does not implement the full traversal rule.

Use a small feature coupon in the intended orientation before committing to a larger build. Include the actual pin diameter, holes, narrowest wall, slot turns and representative overhang. Measure after cooling. Repeat at the relevant plate locations when variation matters. Record material, settings, measurement method and reference surfaces. [NIST's additive manufacturing artifact](https://www.nist.gov/publications/additive-manufacturing-test-artifact) illustrates process characterization with targeted features.

Keep measurement uncertainty separate from modeled fabrication variation. For a deterministic minimum limit L, a measurement m with a justified absolute error bound u certifies a strict pass only if $m-u>L$. If u is a statistical coverage interval instead, state the confidence assumptions and decision rule. [JCGM 106](https://www.bipm.org/documents/20126/2071204/JCGM_106_2012_E.pdf) discusses conformity decisions and guard bands. One successful print establishes a witnessed instance. A jam falsifies that tested route under those conditions, and a verified shortcut falsifies the claimed lower bound under the same rules.
