# One framework for testing mechanical puzzle models

**What would convince us that two different machines pose the same puzzle?** Specify which experiments an outsider can perform and which answers must agree. A path, a winning strategy, a sequence of clicks and a bound on two kinds of effort can each give a different verdict.

A concrete example is [Soundings](#soundings). Adding a route changes which travel limits a player can meet, even though it never changes the cheapest route at any linear price. Join enough identical copies and even that difference disappears. The [general replacement test](#the-single-extra-route-test) predicts when this will happen without examining arbitrarily long chains.

This note develops the [atlas](atlas.md) and [model contract](model_contract.md). The proposals and proofs concern ideal mathematical devices. The cited fields supply precedents. No claim of priority, fabrication or measured performance is implied.

## A world, an interface and a question

Start with the least data an experiment actually needs. A *history* can include continuous motion, discrete events, attempted interventions and their outcomes. For every admissible history give the possible continuations, including who chooses what and when. Keep the initial alternatives, every feasible prefix and the maximal executions, including blocked attempts and failure to return control. Specify which infinite executions and limiting endpoints exist. Arbitrarily long feasible prefixes alone need not determine them.

| Part | Data to declare | A small omission that changes the answer |
|---|---|---|
| World | Configurations $Q$, starts and feasible executions $\Gamma$. Include restrictions on simultaneous actions and compatible joins. | A tray admits a final fit but has no insertion path. A slider can be reached from two sides in different latch states. |
| Interface | Typed interventions, outcomes, player observations $O$, housing events $w$ and any extra verification record $E$. Identify the party who controls each choice. | An analyst sees a mark inside the housing. Giving that mark to the player supplies information that can solve the puzzle. |
| Mission | An evaluator $M$ on executions, with stopping, acceptance, failure, reset and resource rules. A register updated at events suffices in many cases. | A mark may have to be visited on the current passage even though the player remembers an earlier visit. |
| Claim | Which starts, parameters, players, environments and experiments are quantified, in what order, with what cost or evidence. | A separate path for each hidden setting does not give a player one reliable plan. |

A world may use a complete history as its state. Appending feasible fragments then represents any specified play process of this form. This is a modest universality statement about describing experiments. A useful small state requires proof that omitted history cannot affect the selected future tests. With deterministic commands, two histories with identical future reports, admissibility and verdicts for every suffix remain equivalent after any common next command. This follows by prefixing that command to each suffix. Their classes form a quotient. With nondeterminism the same argument concerns sets of residual records and may lose branching or control information.

At a physical cut, two positions that look alike may differ in velocity, force, slack, stored energy, orientation, contact mode or a fixed hidden parameter. Include these in the join condition or retain the history. At a logical cut, keep any mission memory needed to continue. If a cost is charged for a change of direction, retain the previous direction. If a device returns to the same position with a wound tether, retain the winding or the embedding. Probability questions need measurable events and specified conditional laws. A set of possible runs discards their probabilities.

This treatment draws on [Lynch, Segala and Vaandrager's hybrid input/output automata](https://groups.csail.mit.edu/tds/papers/Lynch/LSV-hybrid.pdf) and [LaValle's planning framework](https://lavalle.pl/planning/). The four rows are responsibilities. A single mathematical structure can carry several of them.

## What a map has to prove

For a complete example in both directions see the [shared plate theorem](../universal/lane_plate.md). The plate trajectory determines the command word, even if other parts move independently. Any legal word has a continuous lift from a canonical seat and reaches a new canonical seat. This gives exact shortest metered travel. A partially blocked pose may still require backing out.

**What does that give a puzzle designer?** For every finite list of partially defined reversible commands, the [exact version](../universal/exact_rods.md) has one family of hand motions for each legal sequence after cancelling adjacent reversals. With fixed starting and ending seats, each family is contractible once its required horizontal travel is affordable. The [formal decoder](../../proofs/LaneDecoder.lean) starts after extraction of discrete strokes. The contact and path-space arguments are written proofs. The [dimension threshold](../universal/track_dimension.md) concerns complete relative displacement sets for two bodies. It does not assert that every planar realization of the abstract game is impossible.

**Why specify the direction?** Suppose the only forward command sends 1 to 2, 2 to 3 and 3 to 1. Reaching 3 from 1 takes two forward commands. Physically undoing the last arrow gets there in one. Even a single permutation can therefore invalidate a directed distance claim. [Branch splitting](../boards/branch_slots.md) extends forward simulation to functions that merge states. It neither blocks inverses nor automatically shows players which branch is available. A mechanism preserving directed prices under unrestricted handling would need another assumption about its dynamics or cost.

### Which universality results can be combined?

There are two precise senses in which a mechanism can already be universal. The remaining question is what a single construction can guarantee simultaneously.

* **Rules.** For every finite table of partial injections, [two loose moving bodies in an enclosure](../universal/free_plate.md) realize its signed words and exact shortest metered travel between registered seats. Rotation, simultaneous movement and small shape errors are allowed. The [exact guided geometry](../universal/exact_rods.md) retains contractible solution components at all metered distance budgets. The [loose version](../universal/loose_path.md) now retains those components at all upper budgets on counts of high excursions separated by lows, with calibrated tolerances. Repeated motion within a band can cost nothing on that meter while accumulating arbitrary travel.
* **Configurations.** For a fixed number of readings, [one dial and a smooth contact surface](../universal/smooth_dial.md) can realize every compact set of permitted readings. Exact contact gives unique continuous lifts. Fine geometry can encode infinite information. A [continuous sweep](../universal/dial_sweep.md) does not make the trip finite in output travel. If one allows loose parts and shape errors, [a different argument](../universal/free_circuit.md) retains any given nonempty finite complex as a retract. A retract can have extra paths in the surrounding space. With an open box of calibrated offsets in place of arbitrary shape changes, [a strong deformation retraction](../universal/loose_path.md#a-single-collapse-at-all-small-clearances) rules out extra homotopy classes. On the entire captive region [four movers suffice through dimension two and $3d-1$ thereafter](../universal/fewer_selectors.md). The [earlier layout](../universal/four_bodies.md) could leave inaccessible chambers even for a circle.

**Resuming play from an arbitrary pose.** The [departure theorem](../departure/departure.md) combines a configuration result with a guarantee about all continuations. For any two physical endpoints in the four-mover model, the space of plays has the homotopy type of the specified solution space whenever the restrictions concern decoded paths and tolerate initial and final waits. This holds simultaneously for all such budgets. The hidden parts can move while the reading stays fixed. Without a wait even a three-way fork precludes every departure from every pose in an open configuration manifold with semialgebraic branch fibers. This gives a concrete obstruction to requiring exact timing in a universal theorem.

**Following each clock separately.** For [every finite connected four-complex](../departure/bridge_atlas.md), inspect each vertex link and the fundamental group after removing conical singularities. In this model, if every starting pose can follow every individual path on some device, a possibly different device can also accept every compatible final pose. A construction uses at most fourteen loose movers with a continuous semialgebraic reading on the strict component. It leaves hidden travel, speed and precision unrestricted. A cycle of singular edges can pass this test even though it rules out continuous setup.

**Following every clock with a standard setup.** Given a continuous way to select one pose per reading, [face links characterize the finite targets](../departure/section_links.md) that admit every continuation. The test is unconditional through dimension four. Higher dimensions have a PL four-sphere proviso. For individual paths [one loose mover](../departure/surface_twist.md) suffices on every compact connected PL surface. With boundary the [number of bounded-complexity convex pieces](../departure/surface_mesh.md) grows as the tenth root of one plus the first Betti number when overlaps within a solid are allowed. A surface path can start and finish at any compatible hidden poses.

**Varying the request continuously.** In dimension four, requiring joint lifts on [one planar parameter space](../departure/compact_probe.md) already recovers the standard setup test even with free final poses. The space has infinitely many circles shrinking to one point. At a boundary ridge of a qualifying $d$-dimensional target, a finite polyhedron of parameters of dimension at most $q$ [costs $d+q$ pose dimensions if the final pose is free and $d+q+1$ if prescribed](../departure/finite_lifts.md). The $q=0$ free case has an additional proviso in higher dimensions. [General compact metric parameter spaces](../departure/section_extension.md) always cost the larger amount at such a ridge. For closed PL manifolds there is a single physical construction with a continuous choice of lifts and contractible lift spaces. These dimension prices are abstract. [Rigid mover counts for bordered surfaces and products](../departure/surface_limit.md) and the cost of travel are separate. In particular the [geared reset experiment](../departure/hidden_control.md) exhibits an unbounded ratio between the best deterministic travel guarantees with and without knowledge of the future.

Two instructive tests isolate the remaining gaps.

1. **Can every visible motion actually be performed?** [Four interval sliders](../departure/slider_menu.md) suffice to present a countable list of arbitrary compact planar sets. For all compact sets at once they can match the feasible positions by a Cantor encoding, but that encoding allows only stationary motions. No finite collection of such sliders can continuously lift all parallel segments selected by a control setting, even with arbitrary pairwise contacts. For a universal dial with direct readings the transition from one output to two forces a planar guide in the interval-or-plane model. If the visible readings may pause at a dense set of times, [six hidden sliders](../departure/escape_gap.md) attain the [lower bound](../departure/slider_pause.md) for the parallel segments under arbitrary closed pair constraints.
2. **Which returns can the player choose?** A direct test for any attempted combination is the [two-button return puzzle](../boards/branch_back.md). Give the family eight red states. Correct forward reports require one branch per button, every signed trace requires two, and every available return choice requires eight. Compiling the individual branches as reversible commands preserves the common controller path for **each branch**. To treat them as one button one must specify how the player selects a working branch and whether the exposed posts reveal a branch number or a hidden copy. [Crown Key](../puzzles/hand_switch.md) gives the same warning in a different form. Requiring all nine splits of an eight-washer tower is stronger than undoing its actual last merge. [Lean](../../proofs/SignedReturn.lean) verifies the three prices in the button family. The [PSPACE-completeness proof](../travel/trace_price.md) for signed histories extends to [two total buttons and a constant display](../boards/trace_binary.md). The reference states in that extension differ only when reversal is available.

**Next test.** For a fixed, finite description of a mechanism, specify which actions may be tried without knowing the hidden state. Prove that every required action and reset lifts from every allowed realization of that state, and that every permitted physical continuation projects back with its observation and cost. Include failures and partial withdrawals. An exact match of configuration sets alone leaves this obligation open. The paused lift may choose a different action for each hidden starting pose. The next question is when a player who sees only the reading can implement one prescription that works from all those poses.

### Transferring observations and budgets

A **projection** names what is retained. A **transfer** proves a consequence. An **equivalence** specifies a class of experiments for which both answers agree.

For finite successful runs with additive nonnegative resources, let a map from $A$ to $B$ translate port records by a word homomorphism $f$ and resource vectors by a nonnegative matrix $D$. It suffices that for every successful $A$ run of record $w$ and cost $r$ there exists a successful $B$ run of record $f(w)$ with cost at most $Dr$ coordinatewise. This includes the terminal check. One may erase events if the erased events are irrelevant to the specified experiments. Units and event meanings belong in the declaration.

- A map from a physical machine to a simpler reference gives a lower bound in the translated units. If the reference cannot succeed within $Db$, the machine cannot succeed within $b$.
- A map from the reference to the machine supplies an existence bound in the other direction. For a particular upper bound it suffices to lift one reference witness. For a reusable module, retain required input and output conditions and prove compatibility at every join.
- Two such maps compose with $f_2\circ f_1$ and $D_2D_1$ by choosing the two witnesses in succession. Nonnegativity preserves the resource inequality. Identity maps work. For agreement in common coordinates use both directions with the same record meanings and units, or prove that the round trips preserve the requested tests.

A practical, stronger certificate relates states. Cover the starts. From **each** related landing, match every required source step with an executable target fragment ending in the relation. Check that each final landing permits completion. Quiet approaches, pauses and withdrawals must be physically allowed and charged. Induction gives a finite run transfer. A path may also be rearranged globally without any such stepwise match. [Lifting](lifting.md) develops local certificates and [Spindle](../words/braid_family.md) illustrates a global one. In the [compliant bend example](../tilt/barrier_models.md#where-serial-composition-fails), every visible position admits an internal shape, yet no motion joins the two end positions. For a finite cover by compact convex pieces, path-connected fibers along a polygonal route restore lifting if pauses and internal changes are free.

For guarantees, fix the information available when a command is chosen. To implement a reference strategy, a sufficient condition supplies a causal decoder of observed history and a common implementable response to each prescribed command over **all** possible current worlds. Every concrete outcome must lead to a compatible reference outcome, with a consistent ongoing match. Include maximal failures and progress conditions so endless silent motion cannot stand in for a completed command. See [alternating refinement](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf) and [Calbert and colleagues on controller architecture](https://arxiv.org/abs/2410.06083).

For one deterministic perfect-recall player against arbitrary outcomes, equality of complete maximal records can also suffice. Include public choices, observations and legal menus plus evaluator-only verdicts and costs. Filter by compatibility with the player's policy using only the public fields. The resulting sets of outcomes agree for every policy. Successful records alone omit losing branches. [Limits](universal_limits.md) gives counterexamples with hidden wear, delayed choices, unbounded histories and continuous sensing. Its sealed dials with pitches $12/29$ and $29/70$ both release after one press. The first distinguishing release trial takes 32 presses.

## One solution record in two physical models

Ask for four binary choices and exactly nine shortest wins. The [minimum state theorem](../universal/solution_size.md) proves that seven states suffice and every smaller machine fails. At each of two stages allow 00, 01 or 10. The same nine records have two realizations.

| What a player controls | What the experiment preserves |
|---|---|
| Full tilts of a voxel maze | Each winning record has a unique shortest spelling in [24 tilts](../tilt/tilt_depth.md), or [44 tilts](../tilt/tilt_space.md) on the original board. Arbitrary commands remain legal. |
| Continuous translation through a [reversible maze](../universal/universal_compile.md) | Every winning record gives one contractible family of hand motions under the specified caps. The horizontal costs recover the two letter counts. |

The same construction works for every positive length and every possible nonzero number of shortest wins. It gives an exact comparison of winning records without identifying the two devices' individual trajectories. [The constructor and independent searches](../universal/solution_size.md#reproduce) test both. The [tilt space lower bound](../tilt/tilt_bound.md) concerns the full transition table at designated ports. A requirement to preserve just the winning words can permit different mechanisms.

The continuous comparison survives a second substitution. For [a translating shape](../universal/round_compiler.md) small enough in the constructed housing, its full bounding box has equivalent timed solution families, even though individual corner turns can disappear. Under permitted rotations the box must stay fixed relative to the tracked point for the [orientation theorem](../travel/rotor.md) to apply. A constant-width key with a turning box center produces an exact elliptical boundary of feasible travel.

A [checkpoint after every settled command](../tilt/attempt_transfer.md#a-checkpoint-after-every-command) now transfers mistakes and restarts too. The second hand board uses alternating phases and two travel caps per checkpoint. Another bit reports whether an unfinished approach can still succeed. An open question is what the player could deduce about the same events from observations during a free slide, without the checkpoint signal.

## The smallest model for a declared workshop

Suppose a workshop has typed parts, assembly operations and basic experiments. A housing is any allowed assembly expression with one slot left open, including the empty housing. Declare which other parts can be fixed around that slot. Include an incompatible fit as a distinct result, propagating it through larger assemblies. For the following argument the operations are total on complete part descriptions of the right types, including that failure result. Hidden choices can be stored as a set of possible executions.

Call two parts interchangeable if **every** housing and basic experiment gives the same answer after either part is inserted. This is the coarsest equivalence that preserves the experiments and respects the operations. Indeed, enclosing a slot in one more operation gives another allowed housing, so interchangeability is preserved in each argument and thus in all arguments by successive substitution. Conversely any operation-compatible equivalence preserving the basic experiments preserves each enclosing experiment by induction. This is the context argument behind the [Myhill–Nerode theorem for trees](https://www.eecs.harvard.edu/shieber/Projects/Transducers/Papers/comon-tata.pdf#page=29).

For a finite catalogue closed under finitely many operations, with finitely many tests and available parts as constants, start by grouping same-type descriptions with identical basic answers. Split groups whenever applying one operation with all other arguments fixed produces results in different groups. Save the operation and the earlier distinguishing experiment at every split. Each strict refinement increases the number of groups. At stability the quotient is exact for this workshop. The saved expressions are playable distinguishing experiments whenever the specified housing and test can be realized. A new clamp, a different view of a hidden port or a new test can separate old classes. Preserve the original models and the evidence for the quotient.

## How much information does the experiment need?

Use finite port words over a finite alphabet in this section. Fix internal success and the admissible starts. For a device $P$ let $S_P(w)$ be all attainable finite resource vectors on successful runs with word $w$. The **budget profile** is

$$
U_P(w)=\{b\in\mathbb R_{\ge0}^m:\exists r\in S_P(w),\ r\le b\}.
$$

**Exact test.** Two profiles agree precisely when every external finite-state word filter and every vector of upper limits give the same existential answer. The forward implication follows by taking a union over accepted words. Conversely, a differing budget at one word is exposed by a finite filter accepting just that word. The experiment must allow that word to be distinguished. An observer that hears only the final click can use only the projected profile.

**Independent composition.** For successive independent modules, take the union over all permitted splits $w=uv$ of the sets $U_P(u)+U_R(v)$, where $+$ adds vectors pairwise. This is exact because each pair of witnesses can be joined and any unused allowance can be assigned to either module. For fully synchronized modules sharing exactly the same word, use $U_P(w)+U_R(w)$ if every pair with matching words can actually run together and the resources add. A common clock, narrow passage, repeated hidden setting or spring spanning the joint may violate that premise. Refine the interface before composing. These operations are related to [Censi's theory of monotone co-design](https://arxiv.org/abs/1512.08055).

**Linear prices.** For fixed $w$ and each nonzero $\lambda\ge0$, take the infimum of $\lambda\cdot r$, with empty infimum $+\infty$. Equality for all these prices is exactly equality of the **closed convex hulls** of the two budget profiles. Linear infima survive upward closure, convexification and closure. If one hull contains a point $x$ outside the other nonempty hull, let $y$ be the nearest point of the other hull. The separating normal $y-x$ has nonnegative coordinates since $y$ may be increased in any coordinate while remaining in its hull. This price gives a strictly smaller value at $x$ than anywhere in that hull. An empty hull is distinguished by any positive price. This proof concerns infima. A strict clearance limit can admit costs approaching a value without ever reaching it. See [supported solutions in discrete optimization](https://arxiv.org/abs/2501.13842).

**A constructive check.** For a finite state graph with nonnegative integer charges, a fixed integer budget and a finite mission register, add remaining-budget counters to the state and discard unaffordable edges. Close over unreported steps before and after each symbol. Paired reachable subsets give a search for a shortest word accepted by exactly one device. This checks one budget. For a single unfiltered reachability query with finite state and additive nonnegative charges, cycles between identical complete states can be excised, so simple witnesses suffice for the Pareto frontier. Both arguments require the stated finite memory. A hidden adversary changes the quantifiers. The [finite comparison tool](compare.md) implements record comparisons under fixed budgets, including the one- and two-stage Soundings examples.

**Where the linear test is complete.** Fixing a named reduced route in a [convex passage network](../gates/convex_words.md#a-network-of-sliding-passages) gives a closed convex budget profile. Every affordable route contributes one contractible component. Hence [weighted minimum readings](../spaces/meter_probes.md#what-linear-prices-recover-in-a-passage-network) recover the full labelled component diagram. The [triangle challenge](../spaces/meter_probes.md#a-missed-corner) shows why the number of dial readings can still be unbounded.

## When is the complete route test computable?

Fix a single travel meter and use every named reduced crossing sequence as an observation. The following results describe different levels of access to a convex passage model.

| Input | What can be determined |
|---|---|
| One word and explicit rational polytopes | A [rational linear program](../gates/convex_words.md#what-a-short-price-list-misses) prices the word. |
| Two signed sum and difference gates with rational data | [Half-grid sampling and finite comparisons](../travel/signed_gates.md) settle all words and give an explicit witness if prices differ. |
| Exact word prices with no geometry and no slope bound | Even [two windows](../gates/long_returns.md#a-sharp-bound-when-the-tilt-is-known) can agree on every trial seen by a terminating comparison and disagree later. |
| Two openings in a plane | [One finite set of positions](../gates/planar_passages.md) suffices for every positive scalar price. Rational simultaneous meters also admit an exact comparison. |
| Two openings with more sliders | [Three sliders](../gates/planar_passages.md#three-sliders-force-unbounded-precision) can force unbounded denominators. [Nine sliders](../gates/two_prior.md) suffice for undecidable exact comparison, and [thirteen](../gates/two_integer.md#thirteen-sliders) suffice even for eventual agreement of anonymous counts at integer limits. |
| A fixed simplex with one adjustable position | The [four-opening construction](../gates/orbit_review.md) can compare two settings separated by a fixed displacement. A general equality test would decide strict probabilistic automaton emptiness. |
| Long-run observations only | [Joint rates](../travel/route_rates.md) and [solution growth](../travel/price_entropy.md) can be approximated to any positive tolerance. With three labels one cannot always decide whether rates match on every instruction stream or whether the two growth rates coincide. |

These are upper bounds on how many sliders suffice to encode each problem. In particular unbounded precision in dimension three does not by itself settle decidability in that dimension. The [formal checks](experiments.md#finite-tests-and-their-limits) verify separate stages of the reductions. The programs, geometric compilation and proofs of undecidability are mathematical arguments.

## What does this mean outside puzzle design?

A [network of possible mergers](../spaces/flat_orders.md) asks which winning motions will become deformable into each other. The minimum number of adjustable limits is the order dimension of its lattice of flats. This gives a testable prediction in graph theory. For a connected simple graph with at least two vertices, that dimension equals the number of vertices minus one exactly when a crossing-free drawing puts all the vertices on the outer face. The [binary coordinate argument](../spaces/flat_orders.md#the-binary-order-theorem) also covers vector configurations given without a graph. Lean verifies the [binary rank criterion from the original columns](../spaces/flat_orders.md#what-lean-checks). For the historical question see the [search for earlier proofs](../spaces/flat_prior.md#historical-boundary). The same binary structure determines which sliding bars release which buttons in [Long Clasp](../puzzles/flat_puzzle.md). The [matroid extension](../spaces/ternary_orders.md) drops binary representability. In the equality case it constructs a representation over every sufficiently large field. That extension currently has a written proof and finite checks.

The reverse direction is constructive. Begin with [any finite diagram of simplicial maps over tuple grades](../spaces/filtration.md#the-finite-diagram-theorem). A [moving piece with positive tolerance on all readings](../spaces/stable_diagrams.md) with [one adjustable travel limit per grade coordinate](../spaces/face_meters.md#one-adjustable-reading-per-grade-coordinate) realizes its spaces and maps up to natural homotopy equivalence. This can preserve higher-dimensional features even when the housing is only three-dimensional. [Two ordinary travel limits](../spaces/two_meter_sphere.md) suffice for a sphere of any dimension. The unrestricted diagram construction can require many permanent comparisons. It does not identify all timed paths or handle arbitrary infinite diagrams.

What does specifying the observation buy us? For a [finite diagram of component sets](../universal/merger_slots.md#which-diagrams-does-this-cover), the number of required readings is at most the number of grade coordinates plus five, independent of the number of stations and levels. To preserve a specific network of opening links, use [two permanent readings alongside three or more grade readings](../universal/merger_slots.md). If time is totally ordered and stations persist, [one dial and two fixed axis readings](../spaces/axis_graph.md) preserve every merger and cycle up to natural homotopy equivalence. The latter comparison can reroute trees. A [prescribed subdivision](../spaces/incidence_limits.md) has a different cost. Letting the [horizontal limit](../spaces/axis_births.md) vary handles vertex births as well.

### Existence and optimization can separate

For any finite presentation, [nine fixed readings](../universal/group_axes.md) suffice for a three-dimensional motion space with exactly that fundamental group. The [eleven-reading construction](../universal/universal_layers.md) also preserves arbitrary finite two-dimensional complexes. The [marked loop alphabet](../universal/loop_space.md) makes this concrete. Its [decoder](../spaces/stable_audit.md#decoding-without-trusting-the-walls) preserves the marked loop test even with small errors in both solids. Contraction of all input loops can remain undecidable even when a first winning path is supplied.

Can the apparatus stay fixed when the specification changes? For each finite panel, [one universal housing](../universal/universal_panel.md) embeds every diagram of finitely presented groups as marked subgroups. Raising a limit discards factors from a product. Each remaining factor records what the current element will become at one future setting. The current setting itself records the full element. [Lean verifies this embedding](../../proofs/UniversalPanel.lean) from the stated group hypotheses. The full universal group and its physical housing have no implementation here. The [working product compiler](../../lab/universal_panel.py) uses a supplied presentation.

**An explicit choice with an exact solver.** For diagrams of finite groups, the [fixed Thompson group construction](../words/fixed_v.md) produces an actual travel model. It can keep old loop classes unchanged through [compatible upgrades](../words/fixed_v.md#keeping-old-loops-through-every-upgrade). For a given puzzle ask separately whether we want its whole group, a marked action inside a larger group, or only a yes or no test. For order seven, the [25-triangle complex](../spaces/order_seven.md), [one dial with several orders](../spaces/loop_dial.md) and the fixed housing answer different versions of this question.

**Can a reversible puzzle model an irreversible rule?** With a fresh starting mark for each input, [four fixed scans](../words/run_marker.md) can test every finite-state language. The rejected loops all have order two. [Four counters](../words/pass_steps.md) already force all four levels of this hierarchy. A [stack](../words/run_stack.md) can need fewer scans than a four-state counter because a correct run returns every stored bit. To count paths instead of deciding membership, the [number of moved rows](../words/run_fork.md) can report every accepting run up to linear ambiguity. These costs depend on what is read out. A short test need not give a short simulation of all states.

**If the slot count is the cost.** With $k$ buttons and $k$ colors, an arbitrary finite rule can require [all but $H+1$ slots](../boards/slot_peak.md) of the full input tree through horizon $H$ from five steps onward. For buttons that undo themselves, the [cone test](../boards/flip_colors.md) either builds a minimal device for all radii or exhibits a missing branch forcing growth. An [actual winding rule](../puzzles/hand_thread.md) has a different price. Two pentagons sharing one hub save four turns over winding each puzzle separately.

**If the starting solution may move.** [Three synchronized powers](../words/power_relations.md) of two fixed marks and the inverse of their product can encode arbitrary equations at lengths with distinct differences. In a [separate fixed presentation](../words/power_decide.md), equality of any two marked words with the base solution held fixed is decidable. Allow that same base solution to move during comparison and even designated pairs can realize every computably enumerable equivalence relation. The physical endpoints of each motion stay fixed. For [several loops at once](../words/power_words.md), two noncommuting words reduce the test to one list of required label matches. Each match can still be undecidable. The [Lean orbit proof](../words/power_decide.md#formal-scope) checks the list criterion for individual probes under its algebraic hypotheses. The geometric construction and decidability transfer remain outside Lean.

**Higher observations.** A [fixed panel for loop actions on spheres](../universal/next_panel.md) carries marked modules in every requested degree through a chosen finite bound. Even one fixed sphere in degree two can have an undecidable stabilizer test. This is an existence theorem. The [cyclic dial](../spaces/loop_dial.md#one-sphere-also-counts-all-later-orders) gives a finite, computable instance of sphere transport where the return time is exactly the current loop order.

### Choose what the puzzle must preserve

| Required observation | What can be realized | Where the guarantee stops |
|---|---|---|
| Which button strings win through a chosen length | [One target slot](../boards/delay_slots.md) gives an exact feasibility test and minimum. [Several slots per color](../boards/delay_colors.md) can reproduce every table, simultaneously minimizing each color. | An extra command can introduce new wins. The price of matching a fixed rule grows as a constant, a polynomial or exponentially. |
| All counters return home | A [varying finite kit](../words/finite_scans.md) can test exactly the regular rules whose minimal complete machines use permutations. | Fixing the kit changes which answers are possible. Cutting one slot can [double the required scans](../words/three_scans.md#what-one-fewer-counter-costs) when a second run must reset every failure. |
| Every win is a loop that can shrink | [Four passes in one fixed housing](../words/run_universal.md) suffice for every computably enumerable language. Unlisted inputs give loops of exact order two. | Universal acceptance by existence of a deformation cannot supply a general terminating solver. |
| Which equations still hold among failures | [Sparse repetition counts](../words/free_powers.md) give freely independent failures of infinite order. [Central failures](../words/run_universal.md#central-outputs) give parity checks. | The sparse encoding changes the input length. The central case forgets the order of the factors. |

To see a cost of reversing a fixed substitution, [two opposite scans](../words/opposite.md) force a fourth win whenever three corners of a word rectangle win. If every output must also commute with every loop, those two passes become a single additive check. These limitations apply to the specified observations and scan order. They cannot justify ruling out a more expressive mechanism.

For an object that can be made with paper, [Notched Quilt](../puzzles/hand_probe.md) exposes the same failure of moves to commute. A row and column flip repeated in sequence half-turn just their intersection. Combining many such tests gives a matrix-rank bound on play and a path-cover problem when only specified pairs may move together.

### What still resists a universal cost bound

What if we prescribe only the first number of laps that contracts? In [one eight-stage housing](../spaces/third_row.md#one-loop-with-four-different-orders) the same loop has infinite order at the bottom, order three or four at the middle settings and order one at the top. This search led to a [candidate proof of small torsion bounds](../spaces/third_row.md#small-complexes-without-any-weight-hypothesis). For several loops, [product tests](../spaces/loop_panel.md) turn switch minimization into hypergraph coloring. Even a single setting has an [undecidable realization problem](../spaces/loop_panel.md#a-length-threshold-for-one-setting) with three-letter equations and one specified order-two letter. The [order-five construction](../spaces/order_five.md) yields an exact 22-triangle minimum, and [Last Domino](../puzzles/loop_game.md) turns discrete contractions into a tabletop challenge.

For four prescribed settings, minimizing **adjustable** readings while preserving group maps can itself be [undecidable](../spaces/diagram_cost.md#four-settings-and-one-input-word). Recording first homology instead can make these same instances cost one switch throughout. For finite sets and binary homology there is an [exact search](../spaces/diagram_cost.md#exact-finite-search). Even knowing every small restriction separately can [miss arbitrarily many controls](../puzzles/arrow_puzzle.md#four-outcomes-can-hide-the-entire-gap).

The strongest known obstruction here depends on how geometry represents algebra. [Two additive tests](../spaces/two_rows.md) permit only a wedge of spheres with extra graph components. With any fixed number of these tests, [long enough cup products vanish](../universal/universal_axes.md#a-cup-product-obstruction-for-additive-tests). Yet a single height meter with a sequence of frame openings gives tori of arbitrary dimension. With more vertical travel [one reading](../spaces/roof_gates.md) can even produce higher homotopy groups of infinite rank. In [independently priced rooms with nested planar levels](../spaces/roof_forests.md), every noncontractible component then has infinitely many spheres in each represented dimension. A fixed number of ordinary travel meters for **every** finite homotopy type in general three-dimensional housings remains an open question here.

### A question that goes back to combinatorics

A budget for the number of states in a machine can also bound the number of full chains of subsets of a finite set. The [pair and triple theorem](../words/word_resources.md#maximal-chains-and-prior-work) converts the first problem into a sharp inequality for the second. Keeping only one scalar price allows more solutions than [every fixed product of permutation blocks](../words/sidon_words.md) at larger budgets, so that counterexample cannot simply be carried back to equal letter counts.

### Infinite paths

Take a fixed list of linear inequalities in the current and next state, with every state in a unit cube. From a given starting point, can we choose successive states forever? Every finite horizon is a linear program. Yet the [five-coordinate comparison](../departure/five_survival.md) encodes halting when the relation varies, and even [one fixed transition polytope](../gates/fixed_guard.md) suffices in eight coordinates when only the starting point varies. The viable starting points form a compact convex set with [no finite description by polynomial inequalities](../departure/fixed_survival.md#fixed-transition-rules). This is a problem in the theory of computation and convex geometry that can be stated without mentioning a puzzle.

A [single bounded control](../departure/viability_prior.md) gives an especially sharp example in seventeen coordinates. The safe set is the unit ball of a norm approximable in polynomial time. Deciding whether its value at a rational state is exactly one is nevertheless undecidable. Here the time horizon is unbounded and the comparison is exact. A finite puzzle instance does not inherit that conclusion simply by being hard to solve.

A surprising change comes from letting the initial point be chosen freely. With a compact convex transition relation we can simply test for a state that leads to itself. If any infinite path exists, averaging its first $n$ transitions gives another legal transition whose endpoints get arbitrarily close together. Compactness then gives a fixed point. This [distinction in quantifiers](../departure/survival_prior.md#why-the-initial-condition-matters) explains why a decision procedure for arbitrary initialization can coexist with undecidability at a prescribed start.

There is a connection in **both directions**. A single word with two labels has essentially no branching. Its optimized price still depends on a continuous choice of settings. The [integer comparison](../gates/two_integer.md) turns the existence of an infinite path into agreement of puzzle counts. In reverse, finitely many questions about infinite paths determine the eventual arithmetic patterns of the rounded prices and allow exact count comparison. A general solution of either problem would transfer to the other.

For a designer, the immediate distinction is between proving behavior and discovering it. We can optimize one route, check a proposed finite challenge and approximate a long-run target. In a sufficiently expressive model there can be no algorithm guaranteed to certify agreement of every pair of designs across all horizons. This leaves room for certified subclasses, error bounds and targeted searches. None of these reductions says that every physical puzzle belongs to this model or that an actual printed mechanism can process unbounded precision.

## Soundings

Two travel counters record total horizontal and vertical movement through a chain of guided passages. Each stage of the chain has the same entrance and exit behavior. A housing hears one completion per stage. The player may choose the channel. Only the final aggregate travel limits matter.

Choose integers $N\ge5$, $d\ge1$ and $k\ge1$. A **sparse** stage offers the indices $I=\{0,1,N-1,N\}$. A **full** stage additionally offers every intervening integer. For channel $i$ define

$$
(X_i,Y_i)=(1+2i,\ 1+2(N-i+d\,\mathbf 1_{i\notin I})).
$$

At $N=5,d=1$ the sparse costs are $(1,11),(3,9),(9,3),(11,1)$. The two additional costs are $(5,9)$ and $(7,7)$. The first is dominated. Only the full stage fits $(7,7)$. Yet two sparse stages already match every aggregate budget achievable by two full stages.

**Theorem.** At every nonzero nonnegative linear price the two chains have exactly the same minimizing forward index sequences. For extra allowances $A,B\ge0$, every full chain route can be matched by a sparse route using at most $A$ more horizontal and $B$ more vertical travel exactly when

$$
N\le k+d+2+\lfloor A/2\rfloor+\lfloor B/2\rfloor .
$$

Hence with identical limits they agree on all aggregate budgets exactly when $k\ge N-d-2$. Choosing $d=1$ and $N=t+3$ makes the first agreement occur at any desired $t\ge2$.

**Proof.** Without the extra vertical detour all channel costs lie on the line segment between the endpoint costs. Each additional choice is strictly worse than some endpoint when vertical travel has positive price. With only horizontal travel priced, index zero wins. Independent minimization proves the first assertion, including ties among sparse channels.

A full sequence has index sum $T$ and uses $b$ additional channels, counted with multiplicity. Its cost is

$$
(k+2T,\ k+2(kN-T+db)).
$$

Each sparse index is $(N-1)e+f$ with $e,f$ independent bits. Thus the attainable sparse sums are the integer intervals

$$
S_k=\bigcup_{j=0}^{k}[j(N-1),j(N-1)+k]\cap\mathbb Z .
$$

Write $a=\lfloor A/2\rfloor$ and $c=\lfloor B/2\rfloor$. A matching sparse sum must lie in $[T-db-c,T+a]$. If $b=0$ use the same sequence. Otherwise the interval contains at least $d+c+a+1$ consecutive integers. It contains $T\in[0,kN]$, and both endpoints of $[0,kN]$ are sparse sums. The largest internal run of missing integers has length $\max(0,N-2-k)$. The stated inequality ensures a match.

When the inequality fails take one extra channel $i=k+d+c+1$ and every other index zero. Then $2\le i\le N-2$ and the entire allowed interval $[k+1,k+d+c+1+a]$ lies strictly between $k$ and $N-1$. No sparse route fits. This also gives a concrete separating budget.

**Physical interpretation.** In the plane $z=i$ guide a point along the successive planar vertices

$$
(0,0),\ (-i,0),\ (-i,1+N-i+\delta),\ (1,1+N-i+\delta),\ (1,1),
\qquad \delta=d\,\mathbf1_{i\notin I}.
$$

Omit zero-length legs. Two shafts through the endpoints serve as selectors, with depth travel uncharged. Distinct channels meet only through the shafts. Horizontal and vertical total variations give the claimed costs. Chain isolated copies by exit-to-entrance transfers with fixed common charges subtracted from both budgets. Backtracking cannot improve either counter because each crossing still contains a complete channel passage. Count forward choices only. There are $4^k$ and $(N+1)^k$ such sequences even after aggregate budgets agree. Charging depth, monitoring intermediate travel limits, imposing wear, leaking index labels or allowing jumps between channels changes the model.

The [two-deck route construction](../universal/realization.md) can realize the channel alternatives as parallel rows with assigned charges. The table of charges transfers. The literal travel of the ball on those decks requires a different calculation.

**Reproduction.** A separate in-memory check formed repeated pairwise sums of actual channel costs and deleted dominated points after each addition. For $5\le N\le20$, $1\le d\le6$, $1\le k\le20$, the frontiers agreed in 1,324 of 1,920 cases and the explicit witness separated the other 596. For each case and $A=0,\ldots,7$, the least required $B$ matched the formula in all 15,360 comparisons. To reproduce that last step, for each full frontier point $(x,y)$ find the least sparse ordinate at abscissa at most $x+A$, subtract $y$ and maximize over all points and zero. These finite checks supplement the proof. They do not measure physical clearances. The [Lean account](../travel/budgets_lean.md) covers the integer slack law, linear prices with natural weights and general monotone threshold tests. For arbitrary nonnegative real allowances the floor formula still applies because coordinate differences are even integers.

### How many future moves must the player see?

The preceding match may depend on the entire future. Now an opponent feeds a length-$k$ full sequence to a player operating the sparse machine. Before committing sparse choice $j_t$, the player sees full indices through position $\min(k,t+h-1)$, where $1\le h\le k$. Thus $h=1$ sees the current input alone, and $h=k$ sees all inputs in advance. The player remembers every disclosure and earlier choice. The final sparse pair must be no larger than the full pair plus $(A,B)$ for **every** input. No final budget or other hint about the suffix is announced in advance.

**Exact preview law.** Such a deterministic strategy exists precisely when

$$
\boxed{N\le h+d+2+a+c},\qquad a=\lfloor A/2\rfloor,\quad c=\lfloor B/2\rfloor .
$$

At $N=5,d=1,k=2$ and zero allowances, a first input 3 followed by 0 forces sparse indices $(1,1)$. Following 3 by 5 forces $(4,4)$. Complete aggregate budgets agree for these machines. A player who must react immediately cannot make the right first choice for both endings.

**Necessity.** If the displayed inequality fails, withhold the final input and show only zeros up to that point. After $k-h$ commitments their sum $U$ must be at most $a$, since an all-zero continuation permits no larger sum. For $h=k$ there are no previous commitments and $U=0$. Choose the final input

$$
i=h+d+c+1+U.
$$

Failure of the bound ensures $2\le i\le N-2$. The $h$ remaining sparse choices must sum to a value in $[i-d-c-U,i+a-U]$, which lies strictly between $h$ and $N-1$. This contradicts the gap in $S_h$. For a fixed deterministic strategy the opponent can compute this bad word before play.

**Sufficiency.** Keep a provisional plan for all $h$ visible but uncommitted places. Initially the aggregate result at length $h$ supplies it. With revealed full index sum $T$, number of extras $b$ and already committed sparse sum $U$, the plan's sum must belong to

$$
S_h\cap[T-db-c-U,T+a-U].
$$

Commit its first choice. If all inputs have been seen, finish the plan. Otherwise reveal the next input $i$ and update $T,b,U$. The remaining $h-1$ planned choices plus $i$ give a sum in $[0,hN]$ inside the updated interval. If $i$ is sparse this already works. Otherwise $b\ge1$ and the interval spans at least $d+a+c$ units. The gap bound for $S_h$ supplies a new sparse plan. Repeating this rule requires no access to later inputs.

**A check independent of the interval argument.** Start a game with remaining allowances $(A,B)$. At a disclosure branch over all full inputs and add the chosen cost. At a commitment branch over sparse outputs and subtract the chosen cost. Take logical AND at disclosures, OR at commitments and test both remaining allowances for nonnegativity only after the last output. Memoize by the two counts and both balances. For $N=5,\ldots,10$, $d=1,\ldots,3$, $1\le h\le k\le6$ and $A,B$ independently zero or two, this agreed with the formula in all 1,512 games. Exactly 898 admitted a strategy.

A physical game could expose a sliding window of an opponent's route card while a ratchet records each response. Increasing the preview by one has exactly the same effect on feasibility as granting two extra units on one counter, until the entire route is visible. The preview proof and small game check are separate from the formal proof of aggregate budgets.

## The single extra route test

How far does the Soundings effect generalize? Consider independent identical stages with one common completion event, free choice of any stage route and total upper budgets. Let $P$ be a nonempty **finite** set of cost vectors and $Q\supseteq P$ any extension, possibly infinite. Here $Q$ denotes route costs. Write $kP$ for sums of exactly $k$ independently selected elements, allowing repetition. All comparisons are componentwise in $\mathbb R_{\ge0}^m$.

**Criterion.** The following statements are equivalent.

1. For some positive $k$, every member of $kQ$ dominates a member of $kP$.
2. This holds for every sufficiently large $k$.
3. For each $p\in P$ there is a positive integer $n_p$ such that for **every** $q\in Q$, the sum $n_p p+q$ dominates a sum of $n_p+1$ elements of $P$.

Condition 3 asks about one extra route in a stack otherwise made of a single repeated route. The repeat count must work uniformly over the extras. With finite $Q$ take the maximum count over individual successes, padding with copies of $p$.

**Persistence.** If 1 holds, replace the first $k$ terms of a $(k+1)$-term sum by $k$ old choices at no greater cost. The last $k$ terms now consist of $k-1$ old choices and the remaining new one. All belong to $Q$, so replace those too. This proves 2 by induction. The empty stack would give no such conclusion. Condition 2 gives 3 by testing a sufficiently large stack with one extra route. The [formal persistence argument](../../proofs/Interfaces.lean) works more generally for associative products with a compatible preorder.

**Constructive converse.** Suppose 3 holds. Form

$$
h=1+\sum_{p\in P}(n_p-1),\qquad H=hP,\qquad L=|H|.
$$

Any $h$ old choices contain $n_p$ copies of some $p$. Thus for every $z\in H$ and $q\in Q$ we can produce $z'\in H$ and $u\in P$ with $z+q\ge z'+u$. Use condition 3 and separate one of the resulting old choices.

Start at any $z_0\in H$. Feed any list of $L$ extra routes through this relation. Among the $L+1$ visited sums, two coincide. Add the inequalities between equal visits. The two endpoint sums cancel, so a nonempty block of extra routes can be replaced by equally many old routes without any additional resources. The starting sum was purely auxiliary.

Now take any $k\ge h+L-1$. While an extra route remains, either at least $h$ old choices are available, allowing one direct replacement, or at least $L$ extras are available, allowing the repeated-sum replacement. Each step strictly reduces the number of extras. This proves 2 with an explicit, possibly loose, bound. The proof uses commutative addition, cancellation of an identical vector and the freedom to redistribute choices between stages.

**Decision procedure for finite rational input.** For each pair $p,q$ seek nonnegative integer counts $c_u$ for $u\in P$ satisfying

$$
\sum_{u\in P} c_u(u-p)\le q-p.
$$

A solution is exactly a replacement with $\sum c_u$ output choices, padding by copies of $p$ to make at least two outputs if needed. These are finitely many integer linear feasibility tests after clearing denominators. Infeasibility for one pair proves that every positive stack length admits a distinguishing budget. Otherwise use the bounds above and compare frontiers to find the first equality. The bound can grow quickly. For infinite $Q$ this proof gives a criterion with a universal quantifier and requires separate evidence for it.

**A permanent difference.** Let $P=\{(0,4),(4,0)\}$ and add $q=(2,3)$. Every nonzero nonnegative price still prefers an old route. For $p=(0,4)$, a stack with one $q$ has horizontal allowance two, forcing every old choice to be $p$. Its vertical travel exceeds the limit by one. Thus no length achieves agreement. Equal closed convex hulls can conceal a lasting mechanical distinction.

### When a separate replacement for each route is insufficient

If the old costs all have rational coordinates, pointwise replacements imply a uniform one even for infinitely many new choices. Scale $P$ to integers and scale every $q$ by the same factor. In condition 3 we may round each scaled $q$ down componentwise since every other term is integral. The set of rounded extras has finitely many minimal vectors by [Dickson's lemma](https://agag-jboehm.math.rptu.de/~boehm/lehre/20_CA/ca.pdf#page=54). Each rounded vector dominates a minimal one. Take the largest required repeat count over those minimal vectors, padding shorter replacements. Finding those minima from an arbitrary description of a continuum is a separate problem.

Here is a counterexample with an irrational old cost from the [adversarial review](universal_limits.md). Put

$$
p_x=(x,4-x),\quad P=\{p_x:x\in\{0,1,\sqrt2,3,4\}\},\qquad
q_j=(2+1/j,2+1/j),\quad j=2,3,\ldots.
$$

With just one additional type $q_j$, the first successful stack length is exactly

$$
K_j=1+\min\{\ell\ge1:\operatorname{dist}(\ell\sqrt2,\mathbb Z)\le1/j\}.
$$

To see this, two extras can always become $p_0,p_4$. One extra together with an integer-index old choice $0,1,3,4$ can respectively become the pairs $(1,1),(0,3),(1,4),(3,3)$ of old indices. This leaves only the case of one extra and $k-1$ copies of $p_{\sqrt2}$. A replacement using all irrational indices misses by $2-\sqrt2>1/2$. Keeping exactly $k-1$ irrational indices would require an integer old index within $1/j$ of two, which is absent. If $\ell\ge1$ of the old irrational indices are also exchanged, the $\ell+1$ new integer indices must sum to within $1/j$ of $2+\ell\sqrt2$. Every integer from zero to $4(\ell+1)$ can be formed because two copies of $\{0,1,3,4\}$ already sum to the full integer interval and the property persists. This gives the formula.

Pigeonhole the fractional parts of $0,\sqrt2,\ldots,j\sqrt2$ into $j$ equal subintervals to obtain $K_j\le j+1$. Conversely, if $m$ is a qualifying nearest integer then $1\le|2\ell^2-m^2|\le(2\sqrt2\ell+1/j)/j$. Hence $K_j$ is unbounded. Every finite selection of extras passes the replacement test eventually, while adding all of them gives **no** common length. The extra costs deliberately approach an unavailable limiting choice.

### A continuous setting with no common replacement length

Use three travel counters. Give each earlier $p_x$ a zero third coordinate. Add an old setting $c=(2,2,1)$ and an adjustable setting

$$
q(t)=(2+t,2+t,1-t),\qquad 0\le t\le1/2.
$$

For $t=0$ the first agreement length is one. For a fixed positive $t$ added to the old choices it is exactly

$$
K(t)=1+\min\{\ell\ge1:\operatorname{dist}(\ell\sqrt2,\mathbb Z)\le t\}.
$$

The proof for $q_j$ applies with $t$ replacing $1/j$. A pair of extras, or one extra and $c$, can be replaced by $p_0,p_4$. In the difficult stack with one extra and only irrational old indices, the third allowance $1-t<1$ prohibits using $c$. All integer approximations from the two-axis example still work. Thus the first agreement length becomes arbitrarily large as the slider approaches zero and drops to one right at zero.

This gives a **compact** extension with no uniform length. It can even be connected. For each old choice $p$, include both straight segments from $p$ to the coordinatewise maximum of $p,c$ and then to $c$. Each added point is dominated by $p$ or $c$. Every finite selection of settings still passes eventually. [The two-counter result](universal_limits.md#compact-route-families-with-two-costs) shows why the third coordinate matters for compact families with finitely many old choices.

One geometric reading assigns a setting $r$ the three positive offsets $a_i=(1+r_i)/2$. From the origin move in order to $x=-a_1$, $y=-a_2$, $z=-a_3$, then successively to $x=1$, $y=1$, $z=1$, changing only the named coordinate at each step. Each axis travels $2+r_i$. The fixed two units cancel on equal-length stacks. A guide would have to lock the selected setting throughout the passage and prevent shortcuts between settings. The equality and limiting discontinuity use exact real travel. Finite measurement precision needs its own tolerance analysis.

**Where the idea fits.** For nonnegative integer costs, encode a vector $v$ as the exponent of a monomial. A budget dominates a route exactly when its monomial is divisible by the route monomial. Products encode successive stages. Equality of all large powers is a classical subject of [Ratliff–Rush closure, surveyed by Heinzer, Johnston, Lantz and Shah](https://www.math.purdue.edu/~heinzer/preprints/colconf10.pdf). Their two-variable example already exhibits disappearance of a difference at length two. [Granville and Shakan](https://arxiv.org/abs/2003.04076) study eventual structure of iterated sumsets. The argument above spells out the replacement witnesses, a finite bound and the assumptions needed for real travel costs and arbitrary additional routes.

## How to discover a puzzle with this framework

1. Choose a pair of judgments to separate. Examples include a final fit versus an insertion, cheapest scalar route versus feasible resource limits, and a route one can see versus a route one can guarantee.
2. Generate small models that agree on the first test. Search for a short counterexample to the second. Retain the witness, the quantified range and a separate verifier.
3. Determine which operations preserve the difference. Try repetition, changes of scale, observation loss, intermediate resets, additional hands or simultaneous movement. A threshold where the result changes can itself be a puzzle rule.
4. Construct distinct mechanisms realizing the useful record. Prove the desired lift and exclude unwanted shortcuts. Keep fabrication choices and measured tolerances in the realization record.

| Research example | What survives | What requires another check |
|---|---|---|
| [False Twin](../puzzles/false_twin.md) and [packing](packing.md) | An assignment establishes a static fit. | Insertion order, swept space and removal are path questions. |
| [Continuous Ferry](../puzzles/continuous_ferry.md) | For the specified translation model the minimum is $\min(11p+15q,13p+11q,15p+9q)$. | The formula by itself does not give the full budget profile. Rotations or new handling rules need separate proofs. |
| [Last Light](../puzzles/sacrifice.md) | One common shortest height record admits $3^{(n-1)3^{n-2}}$ shortest index walks. | For $n\ge3$ the same two marks add zero beats when remembered across passages and $2\cdot3^{n-2}$ when cleared at each departure. |
| [Route audit](connections.md#route-audit) | With $E=(n-1)3^{n-2}$, at most $t$ false replies and the specified access to a shortest route's log, identification costs $2E(t+1)+t$ adaptive tests or $2E(2t+1)$ preset. | Inspection of the stored past and live interrogation of a moving puzzle have different outcomes. |
| [Passing Bay](../boards/partial_actions.md) | A timed record carried by legal paths admits a 24-beat solution with 42 exchanges. | Every solution minimizing exchanges uses 26 of them and takes 26 beats. Parallel motion must be represented explicitly. |
| [Spindle](../words/braid_family.md) | A six-bead display preserves attainable undirected edge multiplicities for the stated gated family by rearranging cycles, hence all symmetric additive edge costs. | A particular accepted trace can still carry a nonzero true record. Pricing the display's own transfers changes the objective. |
| [Tagged probes](../boards/probes_lean.md) | Under the stated widening rule terminal relations can be reproduced across all tested devices at once. | The command can change. Elapsed cost and decoding untagged gestures need extra arguments. |
| [Two-deck board](../universal/realization.md) | Every finite rooted reversible multigraph can be represented by a captive sphere with specified port crossings. | A directed table instead has a bounded-horizon scored construction. Reversibility alone cannot prohibit a physical reverse traversal. |
| [Tactile mechanisms](../puzzles/tactile.md) and [hidden state](hidden_state.md) | Public histories can support a policy. | Physical belief alone can omit accumulated wear, past observations and control memory. |
| [Folding](folding.md), [topology](topology.md) and [physics](physics.md) | Continuous geometry, embeddings and dynamic trajectories fit the same experimental description. | Exact finite quotients, clearance, stability, hand control and sampling completeness are separate claims. |

There is a hard boundary. In the abstract [two-record construction](complexity.md), arbitrary unbounded cancellation records already allow an undecidable family of reachability questions. A universal description need not admit an exact universal solver. The practical output is a choice of tractable submodel, a falsifiable interface and evidence for the particular claim being transferred.
