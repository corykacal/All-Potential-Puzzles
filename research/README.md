# Physical puzzle research index

We study which rules force a behavior and whether a physical mechanism preserves it. For **[THEORY](../CONTRIBUTING.md#theory)**, use the [model contract](model_contract.md) to state a testable claim. For **[PROCEDURAL](../CONTRIBUTING.md#procedural)**, use the [inventory](manifestations.md) to find a rule to implement or a generator to test. The [Crossgrain example](../CONTRIBUTING.md#follow-one-example) connects a paper to both kinds of work.

Pick one note. Each gives the assumptions behind its claims. For a narrower lookup, run `rg -n '^## ' filename.md` here, then read the matching section. Use `rg -il 'term' -g '*.md'` for filenames only.

From the project root, try `python -B lab/catalog.py ring_swap --related` to find the relevant lines in the papers and adjacent claims. Search multiple words to require all of them. Run `python -B lab/catalog.py --check` to validate the catalog and local paper links.

## Start here

See the [publication shortlist](papers.md) for the main theorem candidates, their proof status and the closest questions to check before submission. The [open questions index](open_questions.md) lists remaining mathematical gaps and ways to test them. Search it with `python -B lab/open_questions.py --detail cone`.

For a short path from theory to geometric parts, follow [Blind Beacon](tilt_beacon.md). Its [shortest blind program](beacon_rate.md) tolerates any specified number of omissions. [Lean checks the exact minimum and every discrete move](../proofs/BeaconRate.lean). The generator emits four oriented plates. Fabrication, real contact dynamics and play tests remain open.

**How close are we to a universal physical model?** Two loose parts can realize [every finite reversible rule table](free_plate.md). With [excursion meters](loose_path.md) two loose parts can also preserve the solution families at every budget. [Four movers](fewer_selectors.md) suffice for the entire captive topology of any finite two-dimensional complex. With an exact clock and continuous setup, [local links characterize all finite targets through dimension four](section_links.md). Without a continuous setup, [a second local test](bridge_atlas.md) characterizes all finite four-complexes that admit every individual path. Fourteen loose parts suffice with a calibrated reading and unpriced hidden travel. [A single planar family of requests](compact_probe.md) recovers the stronger setup criterion. At a three-way fork, [allowing a pause](departure.md) can decide whether every hidden pose can take every exit. With ideal guides and unlimited precision a [single smooth surface](smooth_dial.md) can select every compact configuration set of a fixed dimension. These results preserve different observations. The [open problem](universal.md#which-universality-results-can-be-combined) is to match the intended plays, choices, reset and costs together.

| What must agree? | What we can prove | Where the result stops |
|---|---|---|
| An arbitrary finite or periodic permutation table | [Two moves and one formula](power_period.md) suffice. [Lean](../proofs/TapeReadout.lean) verifies both schedules and restoration of every auxiliary slot. | The moves depend on the table. The query is a prescribed word in the elementary controls. |
| All signed words of a finite reversible system | [One shared plate](lane_plate.md) enforces any family of partial bijections under continuous joint motion with exact shortest metered travel. | Ideal planar guides, specified seats and horizontal travel measured over the middle of the stroke. |
| Signed commands even when all bodies can turn | [Two loose movers](free_plate.md) suffice with positive shape margins. | Registered seats and metered controller travel. The construction may be enormous. |
| Solution components with free rotation | [Two moving polyhedra](loose_path.md) suffice at all upper budgets on measured excursions. | Calibrated trims and fixed registered endpoints. A meter counts peaks separated by low readings. |
| Every compact set of allowed readings in a box | [A sharp surface regularity threshold](smooth_dial.md) for one dial, with [unique paths over visible inputs](profile_gate.md). | Exact guides and touching, unlimited precision and [infinite output travel on a full sweep](dial_sweep.md). |
| Every prescribed visible history of two sliders | [Four interval sliders](slider_menu.md) can present any countable menu of compact planar sets. Selecting all parallel line segments requires more freedom. | Pair constraints and direct readings. With dense pauses [six hidden sliders suffice](escape_gap.md) and [five cannot work](slider_pause.md). |
| Retaining a chosen finite complex with positive shape error | [Loose bodies](free_circuit.md) preserve it as a retract. | Additional motions and extra topology can remain. |
| Full topology for calibrated shape changes | [A strong deformation retraction](loose_path.md) removes extra motions. [Four movers in dimension two and $3d-1$ in higher dimensions](fewer_selectors.md) cover the whole captive region. | No size or print-tolerance estimate. The word problem can remain undecidable even in a fixed assembly. |
| Resuming from arbitrary physical poses | [Endpoint waits](departure.md) preserve constrained path families. With exact timing the graphs admitting every departure have maximum degree two. | Open pose manifold with semialgebraic branch fibers for the obstruction. Hidden motion is free in the paused construction. |
| Every exact continuation with a standard setup | [A link test](section_links.md) gives both prescribed endpoints. [One loose mover](surface_twist.md) suffices for every compact connected PL surface. | Strict motion, a decoder on the whole pose and free hidden travel. The general link test has a PL four-sphere proviso above dimension four. |
| Jointly varying requests | [Sharp pose dimensions](section_extension.md) for compact parameter spaces and a [finite parameter distinction](finite_lifts.md). For parameter dimension q, [bordered surfaces](surface_limit.md) need ⌈(q + 3)/6⌉ movers or ⌈(q + 4)/6⌉ with a contraction over each reading. | Dimension counts coordinates. The choice may use future readings and hidden poses. [Unknown initial angles](hidden_control.md) require separate analysis. |
| Every continuous solution family at every metered budget | [Exact contacts](exact_rods.md) give one contractible component per affordable reduced walk. [Dimension](track_dimension.md) explains why space can help. | Exact nominal geometry. Changing the contact surfaces can change the topology. |
| Directed commands on named states or just win and loss | [Hidden seats](branch_slots.md) and [distinguishable states](branch_dfa.md) yield sharp branch requirements. | All physical branches have inverses. The forward experiment omits these extra moves. |
| All signed histories or every available undo | [Two buttons](branch_back.md) separate these costs by an unbounded factor. [Lean](../proofs/SignedReturn.lean) verifies that family. In general [signed width feasibility](trace_price.md) is PSPACE-complete even for [two total buttons and one color](trace_binary.md). With two colors [one spare seat already makes width two hard](trace_narrow.md). | Branch numbers are hidden and every physical seat is forward accessible in the trace model. |
| A prescribed shortest length and solution count | [Fewest states](solution_size.md) gives one plan and [two 3D realizations](solution_size.md#two-physical-realizations-of-every-optimum). | Winning words correspond to continuous motion families. Individual hand motions need not agree. |
| Each command on a binary table | [Six tilts per bit](tilt_depth.md) attain optimal volume for any binary table. [Three tilts per arc](tilt_three.md) attain optimal volume with a known starting pad and at most two incoming and two outgoing arcs. [Four tilts suffice at degree three](tilt_degree.md), or [three with at most three neighbors in total](tilt_sharp.md). [Eight tilts](tilt_router.md) handle permutations even with several balls. | The six-tilt words work from every pad. The three-tilt words can depend on the pad. [Settled mistakes and restarts](attempt_transfer.md) and [continuous drives for a finite bead](tilt_turn.md) have separate assumptions. |
| A bead that must reach one chamber despite missed calls | [Bypass](tilt_corner.md) chooses when the best strategy changes. [An eleven-cell maze](corner_slope.md) always benefits from one move away from the goal. | [Lean proves the slope gap](../proofs/CornerSlope.lean) for abstract commands. A real bead must satisfy the motion assumptions, including [wall tolerances](tilt_tolerance.md). |
| Three travel limits on directed choices | A [reversible maze](universal_compile.md) works for [rigid pieces](round_compiler.md) of prescribed dimensions. | Acyclic programs, a bounded vertical allowance and fixed orientation. [Turning a key](rotor.md) can introduce an ellipse of prices. |
| Solution spaces and their maps at specified readings | [Stable finite diagrams](stable_diagrams.md) tolerate errors in all travel limits. [Two axis readings](two_meter_sphere.md) give spheres of any dimension. [Three ordinary axes](axis_graph.md) realize a growing graph. | Fixed orientation and exact geometry. The number of fixed comparisons for general diagrams can grow with [chain height](incidence_limits.md). |
| Which controls can change the solution space | [One adjustable reading per input coordinate](face_meters.md#one-adjustable-reading-per-grade-coordinate) suffices for finite diagrams. There are sharp counts for [labeled trials](face_meters.md), [finite precision](detent_width.md) and [network mergers](flat_orders.md) and [fixed position counts](flat_packing.md). | The lower bounds depend on which trials or maps must agree. The drawing criterion tests equality at rank. |
| The same travel budgets across a continuous range | [Flat-sided gates](gate_roundtrip.md) convert to pairwise handle rules. [The joint allowance](gate_boundary.md) covers the first complete return. | Identical crossing costs can conceal different return costs. |
| Exact readings for curved constraints | [Compact semialgebraic gates](curved_gate.md) allow any finite test list and a uniform approximation between readings. | Even one curved track can rule out every finite flat replica over a continuum. |
| All budgets and all reversals | In a [network of convex passages](convex_words.md#a-network-of-sliding-passages), each feasible reduced route gives one contractible family of plays. [Weighted bills](meter_probes.md) determine the labelled families. | Requires convex adjustment regions, compatible attachments, additive travel and distinguishable passages. |
| Predicting every named route from short trials | [Single crossings and short returns](return_words.md) suffice for isolated settings. [Rectangular openings](box_readings.md) have sharp bounds on trial count and length. | [A single sloping wall](long_returns.md) can delay the first detectable difference arbitrarily long. |
| Rebuilding a device from travel readings | Recover [all possible rail prices](rail_range.md), [shared prices for several meters](joint_rails.md) and [matching boxes](../lab/rail_range.py). | The guarantee assumes a box model and exact minima. [Giving each slider some play](positive_width.md) can require arbitrarily many extra sliders. |
| Deciding whether two explicit designs agree forever | [Signed constraints](signed_gates.md) admit a finite comparison. So do [two polygons](planar_passages.md) in a plane. | Even [two openings](two_integer.md) can encode undecidable comparison at integer budgets. [Four translations](orbit_review.md) suffice with fixed simplex geometry. |
| Comparing long-run behavior | Approximate [the full set of rate combinations](route_rates.md) or [growth in solution counts](price_entropy.md) to any prescribed accuracy. | Three labels already allow undecidable exact comparisons. [Three sliders](rate_corners.md) can produce infinitely many exposed optimal rates. |
| The minimum number of adjustable limits | [A common solution](axis_gap.md) can save a limit. [Two readings](fork_square.md) prove that signed combinations can hide the missing choice. | [One more limit](fork_bound.md) suffices under a condition on the starting stages. [Some orders](smaller_minima.md) fall outside it. |

These results concern ideal motion. See the [proof and experiment guide](experiments.md#how-many-travel-limits-do-we-need) for the exact Lean, numerical and mathematical evidence. Use `python -B lab/catalog.py gate_roundtrip --related` or `python -B lab/catalog.py return_words --related` for a narrow starting point.

**Which problem is difficult?** Each specified route through rational polytopes has a finite linear program. A test covering every route can encode a [halting computation](two_passages.md). See [what this means outside puzzle design](universal.md#what-does-this-mean-outside-puzzle-design) or try the [nineteen-crossing example](two_integer.md#a-nineteen-crossing-example). With two sliders the general comparison question for three or more rational polygons remains open here. [Unbounded precision](poly_words.md) alone does not settle it.

**Try a discovery experiment.** Run `python -B lab/solution_size.py 4 9 --audit` for nine shortest wins in seven states. [Three Clocks](three_clocks.md) optimizes a shared challenge against every smaller set of trays. [Two Laps](sleeve.md) instead optimizes the continuous range of a closed linkage. [Choose a count on one kit](inverse_growth.md) by changing the starting positions.

**How many separate travel limits does a puzzle need?** [Generate two versions of a twelve-setting game](axis_gap.md). Adding one shared solution saves a whole budget axis. [The proof guide](experiments.md#how-many-travel-limits-do-we-need) links the Lean obstruction, the search and the extension to arbitrary chains. [Try a physical example](experiments.md#what-can-we-make-with-changing-budgets) or [compile a diagram](filtration.md).

To play a new puzzle, run a search or locate its proof, start with [experiments with changing solution spaces](experiments.md). The [universal route construction](universal_realization.md) covers changing prices and budgets. The [Lean evidence table](face_trade.md#lean-evidence-and-where-the-proof-stops) separates the checked timing and cycle results from the physical arguments.

For a list by mechanism, start with the [physical algorithms and puzzle inventory](manifestations.md). It separates printable families, design compilers, physical rules, unbuilt models and verification tools.

For the latest work on **what a station must remember**, start with [nine experiments](experiments.md#what-must-a-station-remember) or [the proof guide](experiments.md#which-conclusion-is-proved). A [point landing](dock_rank.md) and a [sliding joint](universal_interfaces.md#one-paid-sliding-interval-realizes-every-finite-table) obey different composition rules. [The slider threshold](slider_persistence.md) shows how long the original solutions survive extra travel. [Matched gates](gate_transport.md) show what observations can miss.

**Which universal model fits?** For an explicit solver use [one fixed apparatus for finite groups](fixed_v.md). For finitely presented groups use the [general existence theorem](universal_panel.md). For loop actions on higher-dimensional spheres see [groups with modules](next_panel.md). For an entire prescribed fundamental group see [nine travel readings](group_axes.md).

**Try a common algorithm in two forms.** [Four counters](pass_steps.md) and the [fixed loop model](fixed_v.md) test the same words. Follow the [scan experiments](experiments.md#which-tests-fit-a-fixed-number-of-scans) for finite-state rules, stacks and counts of accepting paths. For a challenge with a single solid try [Three Landings](hand_motion.md).

**Start from desired wins.** Give the [single-goal compiler](delay_slots.md) the winning words and a move limit, or [match any color rule](delay_colors.md) using the fewest reversible slots. The [worst-case formula](slot_peak.md) identifies rules that take nearly one slot per possible input. Use [paired buttons](flip_colors.md) for commands that undo themselves. For a paper puzzle with a proven shortest solution see [Notched Quilt](hand_probe.md).

**Where does universality end?** [Choose the observation](universal.md#choose-what-the-puzzle-must-preserve) before comparing [four-pass universality](run_universal.md), [two fixed loops with sparse powers](free_powers.md) and [a finite counter kit](finite_scans.md). The [three-power theorem](power_relations.md) prescribes every relation between selected outputs. In another [fixed housing](power_decide.md), moving the starting solution changes the comparison from decidable to universal for enumerable equivalences. Try the [shared seam puzzle](power_words.md) or [Hub and Rim](hand_thread.md) with six pencils and thread.

For a worked example, [two switches](third_row.md#one-loop-with-four-different-orders) change the same loop from infinite order to three, four or one. The search for fewer readings led to a [candidate proof on small simplicial complexes](third_row.md#small-complexes-without-any-weight-hypothesis). For a puzzle to set up by hand, try [Night Line](hand_trial.md) or [One Necklace](weave_puzzle.md). Try [Last Domino](loop_game.md) to see why clearing one lap can take more work than clearing three.

For small-complex research follow [the order-five minimum and rigidity](order_five.md), [the 25-triangle order-seven theorem](order_seven.md), [the disputed two-plane bound](double_plane.md#a-discrepancy-worth-checking), [the exact cost of shared tests](row_trades.md) and [integer flows for odd orders](branch_flows.md).

To see where universality stops, compare [eleven, thirteen and fifteen readings](universal_layers.md#exact-examples-and-limits) with [one vertical reading](roof_gates.md) and the [obstruction for nested rooms](roof_forests.md). The [switch count](loop_panel.md#exact-price-of-the-product-tests) links loops to hypergraph coloring. Other links to combinatorics include [chains of subsets](word_resources.md#maximal-chains-and-prior-work) and [exact maxima at intermediate sizes](tower_prior.md#theorem).

For recent questions about originality, look for the `review` evidence label. It marks a comparison with published results, with no assumption of priority. Start with [the closest precedents for the face construction](face_prior.md).

Read the [universal framework](universal.md) for the general model, [its limits](universal_limits.md) for counterexamples, or the [atlas](atlas.md) for a survey. Jump directly to the [family catalog](families.csv) or [connections across papers](connections.md). These are working papers, mathematical models and engineering proposals. Claims of physical performance need hardware tests.

| Original investigation | Select a paper |
|---|---|
| Can identical fastest solutions hide different rules? | [Language census](behavior.md) · [Independent witnesses](discriminators.md) · [The missing track](diagnosis.md) · [Probing at different scales](stretch.md) |
| Can a change of proportions switch the best solution? | [Three routes through one tray](ferry_family.md) · [Continuous motion](continuous_ferry.md) |
| Can a barrier encode a difficult sliding problem? | [Four dials for Breakwater](breakwater_family.md) |
| Can different solids preserve a locked assembly? | [Two continuous families](twin_family.md) |
| What if a tactile comparison swaps pieces and may lie? | [Crosscheck](tactile.md) |
| How many progress markers have to go dark? | [Forced reversals](sacrifice.md) |
| Which signed histories reach the checkpoint? | [Lean proof of 135](history_proof.md) |
| Which history can a finite bead mechanism detect? | [Spindle](braid_family.md) |
| Can subdivision expose an invisible track? | [Necessary conditions](probe_search.md) |
| Which scaled tests are interchangeable? | [Lean proof of width transfer](probes_lean.md) |
| When are 42 exchanges faster than 26? | [Passing Bay and partial actions](partial_actions.md) |
| Does every budget follow from shortest solutions? | [Soundings in Lean](budgets_lean.md) |
| How do moving barriers become coupled tracks? | [Barrier transfer](barrier_models.md) |
| How can I compare two finite models? | [Executable checker](compare.md) |
| Which graphs can become physical mazes? | [Two-deck construction](realization.md) |
| Which papers connect two models? | [Claims by family](families.csv) · [Connections and Route audit](connections.md) |
| When do comparisons transfer to a player's strategy? | [Ordered interfaces in Lean](interfaces_lean.md) |
| Can a single sheet change the puzzle without changing any move-type counts? | [Ring Census](rings.md) |
| How many observations distinguish hidden rings? | [Observation horizons](ring_observer.md) |
| Can equal record counts conceal a different coverage challenge? | [Lean proof of record counts](counts_lean.md) |
| What can a single movable marker change? | [Counterweight](overlays.md) |
| When can one mark replace a higher motion price? | [The fork with one marked row](sprint_links.md) |
| How long can an ambiguous sensor record hide? | [Lean proof of sensor bounds](sensors_lean.md) |
| What is the price of excluding every backward shortcut? | [Minimum tolls](price_limits.md) |
| When can a reversible board implement a directed program without copies? | [Symmetric price theorem](prices.md) |
| When do layers exactly preserve a directed algorithm? | [Lean proof of the layered construction](layers_lean.md) |
| Can an actual travel distance replace written tolls? | [Scoring physical motion](stroke_cost.md) |
| How much information must an observer remember? | [Passive sensor limits](sensor_bounds.md) |
| How many backward steps can a counterexample require? | [Pricing experiments](price_lab.md) |
| How many passive marks suffice to recognize every successful play? | [Executable sensor synthesis](sensor_lab.md) |
| How much can a movable comb learn per press? | [Adaptive reader](adaptive_reader.md) |
| Which comb identifies the most settings? | [Optimal gaps with no span cap](comb_order.md) |
| Can the order of inspections reveal hidden state? | [Seven crossings and topological memory](topological_computation.md) |
| How many physical marks recover the score? | [Sensor synthesis](sensor_synthesis.md) |
| How far can a station visit count underestimate board size? | [Station bounds](spine_bounds.md) |
| When does an identical dial stop being interchangeable? | [Context and tactile layouts](context_models.md) |
| How much can adaptive motion save with five marks? | [Optimal adaptive and preset costs for five marks](reader_bound.md) |
| What is the smallest board that implements every affordable solution? | [Minimum station theorem](spine.md) · [Compiler](../lab/spine.py) |
| How many small graphs force additional station copies? | [Independent census](spine_census.md) · [Checker](../lab/spine_census.py) |
| Which parts of station minimization already appear in compilers? | [Scheduling precedents and a proof connecting the searches](spine_prior.md) |
| When can extra stations lower the required price cap? | [Integer tradeoffs](spine_tradeoff.md) |
| How precise does a reversible mechanism have to be? | [Price tolerance](price_tolerance.md) · [Pair compiler](../lab/tolerance.py) |
| How does a change of puzzle rules affect the memory needed by a reader? | [Transfer and observation](model_transfer.md) |
| When does one entrance need several copies? | [Minimal examples and a determinant bound](partition_examples.md) |
| How many physical contacts can recognize a table of allowed pairs? | [Robust comb fit](comb_fit.md) · [Grid compiler](../lab/comb_fit.py) |
| Can one precise piece compensate for a less precise partner? | [Unequal tooth tolerances](unequal_teeth.md) |
| Can the same nine tiles reassemble with every adjacency changed? | [Crossgrain](comb_puzzle.md) · [Independent checker](../lab/test_comb_puzzle.py) |
| Can four sliders force a unique 78-click solution? | [Crossbar 78](crossbar.md) · [Continuous proof](crossbar_retract.md) · [Travel curve](crossbar_travel.md) |
| Can stopping a slider halfway save a push, and which slotted plates print in one piece? | [Crossbar windows](crossbar_windows.md) · [Tests](../lab/test_crossbar_windows.py) |
| Can a rotating shaft enforce any choice of three slider conditions? | [Cam Bank](cam_bank.md) · [Layout and replay](../lab/cam_bank.py) |
| Can two mechanisms force extra moves that neither requires alone? | [Handoff](handoff.md) · [Layout and audit](../lab/handoff.py) |
| Can a physical test avoid adding a spurious loop? | [Triangular selector plates](triangle_selector.md) · [Contact geometry](../lab/triangle_selector.py) |
| Can one rigid selector enforce a list of any length? | [Crossed arms](face_selector.md) |
| Can all distances stay fixed while the number of shortest solutions changes? | [Sharp multiplicity theorem](face_census.md) · [Independent census](../lab/test_face_census.py) |
| Which parts of the face puzzle theorem are already in the literature? | [Prior results and distinctions](face_prior.md) |
| Can any finite family of forbidden groups be built from moving contacts? | [Face construction](face_lift.md) · [Compiler](../lab/face_lift.py) |
| Why must some hidden controls move while visible ones pause? | [Auxiliary sliders](face_fibers.md) |
| What changes if a puzzle has a maximum number of active controls? | [Sharp occupancy bound](face_capacity.md) |
| Can one clamped handle switch between 36, 648 and 684 shortest solutions? | [Exchange](exchange.md) · [Motion program](../lab/exchange.py) |
| Which shortest solutions differ only by local reordering? | [Triangle test for strategies](face_swaps.md) |
| What is the shape of all monotone solutions? | [Equal-weight slice and directed transfer](face_path_space.md) · [One ring or two](face_gate.md) |
| How many switches can hide a hole from all k-switch timing observations? | [Sharp minimum and generator](face_trade.md) · [Tests](../lab/test_face_trade.py) |
| How far must the sliders actually move? | [Shortest motion and a torus of solutions](face_length.md) · [Contact tests](../lab/test_face_length.py) |
| Can two timing-matched puzzles ask for different numbers of swaps? | [Sharp rerouting costs](face_reroute.md) · [Tests](../lab/test_face_reroute.py) |
| Can one machine realize an independent space of solutions for each pair of goals? | [Simultaneous realization theorem](face_atlas.md) · [Generator](../lab/face_atlas.py) · [Tests](../lab/test_face_atlas.py) |
| How much topology can identical seven-switch observations hide? | [Exhaustive census and four questions](face_twin_census.md) · [Checks](../lab/test_face_twin_census.py) |
| Can each switch drive the internal checks automatically? | [Seven handles and thirteen stops](face_mechanism.md) · [Pose calculator](../lab/face_levers.py) · [Independent tests](../lab/test_face_levers.py) |
| What is invisible from every pair of stations? | [Station limits](face_atlas_limits.md) · [Three stations and the 377-state pair](face_three.md) · [Checks](../lab/test_face_three.py) |
| What was already known about timing ambiguity? | [Trades, pair projections and directed spaces](face_trade_prior.md) · [Lean parity proof](../proofs/GateParity.lean) |
| Can all station spaces agree while their maps hide a winding number? | [Cover realization](atlas_cover.md) · [Winding generator](../lab/winding.py) · [Integral checks](../lab/test_winding.py) |
| Can deliberate joint play preserve optimal motions? | [Running fits and price ties](guided_robustness.md) · [Shared averages and contact sleeves](lever_prior.md) |
| How can hidden constraints become a physical assembly puzzle? | [Three Empty Seats](incidence_assembly.md) · [The Fifth Question](active_probe.md) · [Crown Relay](solid_mission.md) |
| Which known results constrain the number of stations? | [Prior work and closed surfaces](atlas_prior.md) · [Sharp torsion bound](atlas_cover.md#a-sharp-switch-minimum) |
| How many stations realize higher sphere products? | [Exact costs for products and projective spaces](station_gap.md) |
| Can we search for several different challenges in the same shortest words? | [Two windows](mission_search.md) · [Search and verifier](../lab/mission_search.py) |
| Can one mechanism preserve every price and give each route its own solution space? | [Universal realization](universal_realization.md) · [Weighted checks](../lab/test_universal_realization.py) · [Rolling die](rolling_mission.md) |
| Can movable pegs and a cord encode solution spaces? | [Six-peg winding missions](rope_station.md) · [Word and geometry checks](../lab/test_rope_station.py) |
| When does a junction split a solution? | [Reading a dial](interface_prior.md) · [Record theorem](../proofs/Docking.lean) · [Memory theorem](../proofs/StationMemory.lean) |
| When do two individually minimal stages fail together? | [The Seventh Junction](memory_cuts.md) · [Exhaustive check](../lab/test_memory_cuts.py) |
| How many states does a geared handoff need? | [Two hands and a hidden revolution](rotor_interface.md) · [Tests](../lab/test_rotor_interface.py) |
| How can equal costs, counts and homology hide an arbitrarily large memory requirement? | [Hidden poses](dock_rank.md) · [Several stops](dock_separator.md) · [Lean bound](../proofs/DockRank.lean) · [Experiment](../lab/dock_rank.py) |
| Which seven cards show exactly one light when their labels overlap? | [Mirror light](memory_search.md) · [Deck search](../lab/memory_search.py) |
| How far must one hand travel when both hands could move together? | [One hand at a time](rotor_interface.md#one-hand-at-a-time) · [Checks](../lab/test_rotor_interface.py) |
| Can a deliberate block save moves? | [Shuttle](dock_probe.md) · [Strategies](../lab/test_dock_probe.py) |
| What can twelve counters tell us that every pair timing misses? | [Pinched Gate](pinched_gate.md) · [Enumeration](../lab/test_pinched_gate.py) |
| What can pass through one physical joint? | [Universal interfaces](universal_interfaces.md) · [Missing wedges](assembly_memory.md) · [Hidden winding](rope_memory.md) |
| How can matched gates hide a product at any observation order? | [General construction](gate_transport.md) · [Lean matching](../proofs/GateTransport.lean) · [Experiments](../lab/gate_transport.py) |
| Which mechanical joints retain the same routes under travel slack? | [Seven or Nine](interface_play.md) · [A captive cube](mechanical_router.md) |
| When does more travel erase an entire family of solutions? | [Exact slider threshold](slider_persistence.md) · [Rational tests](../lab/test_slider_persistence.py) |
| How much variation keeps a coordinate positive at every recorded crossing? | [Finite recovery proof](../proofs/SliderRecovery.lean) · [Check the dependencies](../lab/check_station.py) |
| Can we prescribe overlapping solution families as the budget increases? | [One slider](slider_stack.md) · [Compiler](../lab/slider_stack.py) · [Tests](../lab/test_slider_stack.py) |
| How can a loop double or disappear although both budget levels look identical? | [The diagram theorem](filtration.md) · [Compiler](../lab/filtration.py) · [Checks](../lab/test_filtration.py) |
| When do reversals leave the entire affordable play space unchanged? | [All-budget theorem](universal_sublevels.md) · [Finite witnesses](../lab/test_universal_sublevels.py) |
| Does the flat-profile deformation survive the endpoint? | [A closed bound and the exact price of a compatible control](price_flat.md) |
| Can a longer trip bypass a prescribed family? | [Exact slider window](slider_escape.md) · [Winding shortcut](sublevel_prior.md) · [Path checks](../lab/test_slider_escape.py) |
| How does one more slide separate labels? | [Afterglow](mirror_budget.md) · [Search](../lab/mirror_budget.py) |
| When does a longer arm preserve every best move but erase a family later? | [The low bridge](fold_budget.md) · [Checks](../lab/test_fold_budget.py) |
| How far can two quick tests underestimate station size? | [Switchyard](dock_partitions.md) · [Search](../lab/test_dock_partitions.py) |
| Why are two dial turns cheaper than one? | [Peg and dial](gear_map.md) · [Motion checks](../lab/test_gear_map.py) |
| Which extra pen stroke connects two solutions, fills a loop or fills a sphere? | [Three chords](portal_cost.md) · [Budget tests](../lab/test_portal_cost.py) |
| Why does a vacancy test pass after any single deletion? | [Eight plaques](assembly_budget.md) · [Every subboard](../lab/test_assembly_budget.py) |
| How much simultaneous leakage can a gate tolerate? | [Three checks](gate_margins.md) · [Margin calculator](../lab/gate_margins.py) |
| How many independent travel limits can four markers force? | [Counter puzzle](resource_dimension.md) · [Exact solver](../lab/merge_prices.py) · [Lean bounds](../proofs/ResourceDimension.lean) |
| What changes if a puzzle has no common reference play? | [Unmarked diagrams](bare_diagrams.md) · [Exact order census](../lab/test_bare_diagrams.py) |
| Can adding a shared solution save an entire budget axis? | [Twelve settings](axis_gap.md) · [Generate both games](../lab/fork_gap.py) |
| Which intermediate setting first forces a third axis? | [All chain lengths](partial_forks.md) · [Check the orders](../lab/test_partial_forks.py) |
| What do arbitrary linear maps forget about adding a budget? | [Factorizations and component maps](fork_prior.md) |
| Can one sideways slide implement the fork puzzle? | [Three Sills](fork_mechanism.md) · [Constructor](../lab/fork_mechanism.py) |
| How far can removing a reference choice raise the budget count? | [One more limit](fork_bound.md) · [Lean](../proofs/ForkBound.lean) |
| Can integral homology miss an entire travel limit? | [Three exits](fork_twins.md) · [Permutation games](../lab/fork_twins.py) |
| When can we keep the starting stages incomparable? | [Census through eight stages](fork_bound.md#can-a-different-plane-keep-the-minima-apart) |
| Can even an ordered word hide a missing solution? | [Two readings of one choice](fork_square.md) · [Generator](../lab/fork_square.py) |
| Can a plane force two starting settings into order? | [Fifteen settings](forced_minima.md) · [Two realizations](../lab/test_forced_minima.py) |
| How small can the forced comparison be? | [A twelve-stage witness and exclusion through nine](pointed_gap.md) |
| Can we start with a physical gate and recover a different mechanism? | [Two-way construction](gate_roundtrip.md) · [Polytope compiler](../lab/poly_gate.py) · [Box compiler](../lab/box_gate.py) |
| What do curved contacts change? | [Finite readings and a curved counterexample](curved_gate.md) · [Constructor](../lab/curved_gate.py) |
| How much of the forced comparison survives deletion? | [Thirteen settings and three outcomes](smaller_minima.md) · [Check all subsets](../lab/test_smaller_minima.py) |
| How simple can the shape of a universal gate be? | [Congruent cubes](cube_diagram.md) · [Generate a gate](../lab/cube_diagram.py) |
| At what cost does a full reversal defeat the conversion? | [Two heights and a sharp distinction](gate_boundary.md) |
| How much do short trials reveal about unlimited returns? | [Words and distances](return_words.md) · [Enumerate](../lab/return_words.py) |
| How many trials teach a machine every future crossing cost? | [The five-pass challenge](box_readings.md) · [Construct twins](../lab/box_readings.py) |
| Does using equal-sized openings reduce the testing burden? | [Equal cubes](box_readings.md#equal-cubes-attain-both-bounds) |
| Do unlimited reversals split a solution with sliding contacts? | [Convex passage theorem](convex_words.md) · [Rational solver](../lab/convex_words.py) |
| Can moving farther be required to stay within both limits? | [Three Shunts](sliding_returns.md) · [Detent trials](../lab/test_sliding_returns.py) |
| How many sliders keep two games indistinguishable until the last possible trial? | [Packing levels](window_parity.md) · [Constructor](../lab/window_parity.py) |
| Can identical all-budget counts hide different mechanisms? | [Which gate am I holding?](unmarked_words.md) · [Search](../lab/unmarked_words.py) |
| Can a small tilt postpone a difference arbitrarily long? | [Two windows](long_returns.md) · [Constructor](../lab/long_returns.py) |
| How many handles does a prescribed box design need? | [Prior results and minimum width](return_prior.md) |
| What if we cannot read the rail charge? | [Price identity](return_words.md#predicting-without-a-rail-calibration) · [Boxes](box_readings.md#unknown-rail-price) · [Lean checks](../lab/check_station.py) |
| How much of the travel bill belongs to the rail? | [Two-opening inverse problem](rail_pairs.md) · [Lean proof](../proofs/RailPairs.lean) |
| Can allowing a little motion in each opening cost arbitrarily many extra sliders? | [Two layouts with the same readings](positive_width.md) |
| Can the hidden rail price have a prescribed range? | [Four openings suffice](rail_range.md) · [Run the inverse solver](../lab/rail_range.py) |
| Can two travel meters share a physical mechanism at all their separate prices? | [Two compatible corners](joint_rails.md) · [Constructor](../lab/joint_rails.py) |
| Can one dial recover the joint budget limits? | [Triangle challenge and proof](meter_probes.md) · [Adaptive experiment](../lab/meter_probes.py) |
| How can integer openings force a half step? | [Offset](half_detent.md) · [Checker](../lab/test_half_detent.py) |
| Can we always compare two explicit gates on every route? | [Undecidability by translation](orbit_gate.md) · [Simplex generator](../lab/orbit_gate.py) |
| Can all openings be translations of one shape? | [A fixed simplex](congruent_orbit.md) · [Exact rank and price tests](../lab/test_congruent_orbit.py) |
| Can the translated simplex comparison use fewer sliders? | [Source problems and a binary decoder](orbit_prior.md) |
| Which coupled gates still have a finite exact test? | [Signed walls](signed_gates.md) · [Comparison tool](../lab/signed_gates.py) |
| Can four trapezoids force exact settings of ever finer precision? | [A nine-crossing trial](poly_words.md) · [Direct solver check](../lab/test_poly_words.py) |
| Can the minimum bill alone encode an entire route? | [Eight slots](infinite_detents.md) · [Constructor and decoder](../lab/infinite_detents.py) |
| How much can hidden crossing names conceal? | [A two-window challenge at 47](residual_counts.md) · [Count comparison](../lab/residual_counts.py) |
| Can a single three-slider gate produce every rational tradeoff? | [Four guides](growing_front.md) · [Frontier generator](../lab/test_growing_front.py) |
| When do irrational prices destroy a finite comparison? | [Three openings and a dial](signed_prior.md) · [Checks](../lab/test_signed_prior.py) |
| How can I generate the smaller fixed simplex? | [114-slider construction](orbit_prior.md#construct-and-check-the-114-slider-geometry) · [Generator](../lab/signed_orbit.py) |
| Can the counts disagree for arbitrarily long intervals? | [Lean proof and assumptions](orbit_formal.md) |
| How few openings make exact comparison undecidable? | [Two alternating passages](two_passages.md) |
| Can optimal play force an irrational frequency? | [Four labels and an irrational rate](rate_prior.md) |
| How can one repeat a tiny saving? | [A third congruent opening](third_passage.md) |
| Which price combinations can a single itinerary approach? | [Joint rate sets](route_rates.md) · [Calculator](../lab/route_rates.py) |
| How late can a fifth slider reveal a changed wall? | [A delayed price change](fold_test.md) |
| How small can the fixed simplex construction be? | [Four translations](orbit_review.md) |
| How can a finite graph estimate the worst price gap? | [Positions and prices](rate_machine.md) |
| How small can a calculation inside two openings be? | [Nine sliders and four control states](two_prior.md) |
| When do two apertures have a finite pricing table? | [Polygons and tetrahedra](planar_passages.md) |
| When does a small saving change the exponential growth of solutions? | [Growth of route counts](price_entropy.md) |
| Can the same curved opening square and reset a setting? | [Four slots](slot_dynamics.md) |
| Which folding estimates are formal? | [Lean coverage](two_passages.md#lean-coverage-of-the-folding-argument) |
| Can one certify the entire price-minimizing path? | [Two sweeps](orbit_formal.md#an-optimum-for-the-entire-path) |
| How long is the first distinguishing route? | [Tracing the five labels](orbit_formal.md#how-long-is-the-first-successful-test) |
| Can integral tetrahedra have a rate set with infinitely many corners? | [Three sliders](rate_corners.md) |
| How few openings force a nonperiodic optimum? | [Three openings and a sharp irrational rate](price_gap.md) |
| How many sliders can force a nonperiodic optimum? | [Three per device with tetrahedral openings](price_handles.md) |
| How does whole-number comparison encode an infinite path? | [Two openings](two_integer.md) · [Seven-dimensional survival](survival_prior.md) |
| How many sliders can hide a computation at integer prices? | [Eleven sliders and one extra halfspace](price_boundary.md) |
| Can the wall directions stay fixed? | [One five-coordinate survival relation and eleven fixed-slope sliders](slider_limit.md) |
| Can five real state coordinates already hide a halt? | [Projected distributions](five_survival.md) |
| Can the starting point alone encode a program? | [One fixed polytope](fixed_survival.md) |
| What is formal in the survival comparison? | [The finite test in Lean](survival_prior.md#lean-coverage) |
| Can upper bounds replace an exact launch product? | [Eight fixed coordinates](fixed_guard.md) |
| Which compressed survival estimates are formal? | [Projected probabilities in Lean](five_survival.md#lean-scope) |
| How much space is necessary for a tilt puzzle? | [A lane bound and sparse board](tilt_bound.md) · [Compiler](../lab/tilt_board.py) |
| How much space can knowing the starting pad save? | [Four tilts at optimal volume and three with a phase bit on bipartite graphs](tilt_gap.md) |
| Can every directed move use three tilts at optimal volume? | [A sharp three-tilt construction and a five-pad lower bound](tilt_three.md) |
| What if a pad can have three or four exits? | [Shared bends with four or five tilts and optimal volume](tilt_degree.md) |
| What does a common arrival axis cost? | [A two-class test and a ladder that saves quadratic space](tilt_sharp.md) |
| Can a finite sphere really turn at the stops of the lattice maze? | [A solid geometry theorem with nominal CAD source](tilt_solid.md) |
| Can we turn continuously between tilt commands? | [A uniform error bound and a slow reversal that fails](tilt_turn.md) |
| Can a maze tolerate rough walls? | [Timed readings and the limits of waiting for rest](tilt_tolerance.md) |
| Can one program solve a maze from every hidden start? | [Blind Beacon with four vertically supported plates](tilt_beacon.md) |
| How much do any number of skipped commands cost on Blind Beacon? | [A sharp formula from two forced cuts](beacon_rate.md) |
| How much does the next omission cost on a staircase? | [A computable eventual length law and a family with an arbitrarily late change](tilt_chain.md) |
| Which tilt boards pay only two more calls per omission? | [A one-budget test and the Bypass family](tilt_corner.md) |
| When does each further omission cost exactly one call per axis? | [The sink test and an eleven-cell board where retreat always pays](corner_slope.md) |
| How many ways can the shortest Bypass solution change? | [Every optimum before and after the switch](bypass_count.md) |
| Which prices per ignored move can we design? | [A cover theorem and a ring with any rational price at least one](arc_omissions.md) |
| How hard is optimizing the constant term? | [An Euler tour reduction and a finite order solver](chain_order.md) |
| Can one assembled ring survive every motion of its sleeves? | [Two Laps](sleeve.md) · [Constructor](../lab/sleeve.py) |
| Can one bounded control create an undecidable safety boundary? | [A scalar shift register](viability_prior.md) |
| How large a whole-number penalty is guaranteed? | [Sharp coefficient](two_integer.md#a-sharp-uniform-estimate-in-lean) |
| How long can two rational settings appear identical? | [The three-slider rotation](phase_puzzle.md) |
| Can a three-dimensional maze execute any binary table? | [Eleven tilts](tilt_space.md) · [Voxel constructor](../lab/tilt_space.py) |
| Can every occupancy use the same two permutations? | [Eight-tilt router](tilt_router.md) · [Compiler](../lab/tilt_router.py) |
| Can continuous motion enforce all finite reversible commands? | [One shared plate](lane_plate.md) · [Track compiler](../lab/lane_plate.py) · [Connected contact bodies](relative_rods.md) |
| Can a player rotate the parts freely without finding a shortcut? | [Two loose solids and one enclosure](free_plate.md) |
| Does solution topology survive free rotation? | [A retract despite shape errors](free_circuit.md) |
| Can two loose bodies preserve solution families at every budget? | [Excursion counts and deformation](loose_path.md) |
| Can a fixed number of pieces realize any group presentation? | [Bounds by dimension and a fixed undecidable loop problem](loose_dimension.md) |
| How small is the bound for a two-dimensional complex? | [Eleven moving solids](eleven_bodies.md) · [Checks](../lab/test_eleven_bodies.py) |
| What is the ambient dimension threshold for the loop problem? | [Four box coordinates and a nine-mover construction](loose_prior.md) |
| How many loose solids for an entire captive space? | [Four in dimension two and $3d-1$ thereafter](fewer_selectors.md) · [Hardware](ray_hardware.md) |
| How many moving bodies for just the reachable space? | [Four suffice through dimension two](four_bodies.md) |
| Can the four movers keep the whole captive topology? | [Ordered stroke limits and a smaller construction in higher dimensions](fewer_selectors.md) |
| Can every hidden pose take every exit on cue? | [A sharp fork obstruction and a paused lifting theorem](departure.md) |
| How can a player solve a priced fork puzzle? | [Eleven Bells](hand_resume.md) |
| How short can a cord holding on any three pegs be? | [The Third Peg and a matching growth bound](hand_gap.md) |
| How many pegs can alternating passes support? | [A sharp capacity when clockwise passes follow one order or its reverse](peg_orders.md) |
| How many pegs fit in ten passes over a binary tree? | [32,768 via noncrossing pairings](peg_codes.md) |
| Can mixing passes remove the winding lower bound? | [A stronger bound for arbitrary interleavings](peg_cover.md) |
| When does every timed path lift in two or three dimensions? | [Exit directions and the projective cone](exit_links.md) |
| How many loose solids can follow a prescribed surface path? | [Five with arbitrary hidden endpoints](collar_lift.md) |
| Can one rigid part track a surface path? | [Earlier bounds by surface type](surface_min.md) |
| Can a single loose part follow every path on a closed surface? | [One mover for all orientable surfaces and the projective plane](surface_body.md) |
| Can one mover also handle every nonorientable surface? | [All crosscap numbers and a sharp family cost with a contraction](surface_twist.md) |
| How much geometry does one loose mover need? | [Counting pieces and comparing with linkages](surface_prior.md) |
| Is the tenth-root size bound attainable? | [Five simultaneous grids give a sharp count on bordered surfaces](surface_mesh.md) |
| What does the last mover buy near a boundary? | [Optimal counts for surfaces and their products](surface_limit.md) |
| When does every path lift with a continuous standard setup? | [The section theorem and a physical realization](section_links.md) |
| How much room does a continuous family of solutions need? | [Sharp dimensions and hidden topology at fixed history](section_extension.md) |
| How much travel can advance knowledge save? | [An unbounded gap for reversible hidden controls](hidden_control.md) |
| Does knowing the whole route always save motion? | [Exact optimal shared-drive rates and a globe experiment](advance_control.md) |
| When does knowing the whole trip help with unequal gears? | [A sharp family and a general arithmetic test](drive_opt.md) |
| How tight is the price of steering a frame? | [Quaternionic bounds within 0.65 percent and sharper globe estimates](frame_price.md) |
| How much of the mechanism needs a continuous choice of poses? | [The graph and triangle criteria for advance and causal play](spine_control.md) |
| How much does fixing the final pose cost for finite parameter spaces? | [A sharp one-dimensional gap](finite_lifts.md) |
| Can a local link rule out every pose dimension? | [Sphere folds and the four-dimensional cone test](cone_fold.md) |
| Can an extra dimension defeat the doubled link obstruction? | [Five pose dimensions are optimal for the cone over a spherical shell](shell_lift.md) |
| Which four-dimensional cones allow every departure? | [A complete test and a sharp dimension bound for any number of cavities](many_shells.md) |
| Can we add a cavity without disconnecting wall poses? | [Join caps and control each wall preimage](shell_prior.md) |
| Which cone motions allow arbitrary initial and final poses? | [Both endpoints on every punctured sphere cone and eight pose dimensions for the shell](cone_endpoints.md) |
| Can both ends be prescribed after identifying the shell walls? | [All two-cavity quotients with dimension bounds](shell_quotient.md) |
| What if an involution pairs arbitrarily many walls? | [A lift for each generator and all order-two actions](shell_action.md) |
| Does requiring both ends exclude more four-dimensional cones? | [Open passages for arbitrary finite deck groups](bridge_tip.md) |
| Which four-dimensional complexes permit every timed path? | [A local test with six abstract dimensions and fourteen loose movers](bridge_atlas.md) |
| Can one planar family detect every obstruction to a standard setup? | [Shrinking circles distinguish joint motion from individual paths](compact_probe.md) |
| Can a finite reversible system retain all its solution families at every budget? | [Exact contact theorem](exact_rods.md) |
| What makes three dimensions sufficient for all straight track drawings? | [Sharp dimension threshold](track_dimension.md) |
| Can connected solids compute a continuous circuit exactly? | [Paired contact profiles](profile_gate.md) |
| What can one real setting and arbitrary continuous profiles represent? | [All compact input sets](compact_dial.md) |
| Which smooth surfaces are universal? | [Sharp derivative threshold and clearance cost](smooth_dial.md) |
| How many planar puzzles can one dial present? | [Sharp countable limit for scalar sliders](slider_menu.md) |
| Does waiting while hidden parts move help? | [Six hidden sliders are necessary](slider_pause.md) |
| Are six hidden sliders enough for all diagonals? | [A sharp construction using 23 pair tests](escape_gap.md) |
| Can one dial sweep reach each seat from a common home? | [Sections and infinite variation](dial_sweep.md) |
| Which universal dial paths have bounded variation of order p? | [A sharp variation threshold and separate linear range construction](dial_gap.md) |
| What does one-dimensional motion rule out? | [Sharp torus bound and a two-cube sphere](guide_limit.md) |
| How much memory can spare reversible paths save? | [Reset costs](branch_slots.md) · [Compiler](../lab/branch_slots.py) |
| When does a single win bit force an extra branch? | [Minimum witnesses](branch_dfa.md) · [Tests](../lab/test_branch_dfa.py) |
| What does it cost to preserve returns? | [Signed traces and choices](branch_back.md) · [Tests](../lab/test_branch_back.py) |
| How hard is the signed width decision? | [Intersection and vertex-cover reductions](trace_price.md) · [Tests](../lab/test_trace_price.py) |
| How few buttons suffice for PSPACE-completeness? | [Two total buttons and one color](trace_binary.md) |
| Is width two already hard for signed histories? | [PSPACE-completeness for every fixed width above one](trace_fixed.md) |
| Can hardness coexist with forward distinction at fixed width? | [Earlier construction from six branches onward](trace_distinct.md) |
| Is one spare seat enough to make two branches hard? | [A two-button construction with a sharp seat and width tradeoff](trace_narrow.md) |
| Can a single row of captive counters run two different programs? | [A drum and two banks of masks](mask_bank.md) |
| How can a fixed puzzle admit exactly the requested number of winning routes? | [Two different mechanisms](inverse_growth.md) |
| How can a reversible solid realize three independent prices? | [A 3D maze for directed programs](universal_compile.md) |
| Does changing a piece's shape change the solution space? | [Bounding boxes and exact calibration](round_compiler.md) |
| How much harder can a task be than all its proper subsets? | [Three Clocks](three_clocks.md) · [Pick goals](../lab/three_clocks.py) |
| Is the optimal omission gap formally checked? | [Proof scope](three_clocks.md#what-lean-proves) · [Lean](../proofs/ClockGap.lean) |
| Can orientation alone change which budgets work? | [Rotation, winding and a quarter ellipse](rotor.md) |
| How few states give a chosen number of shortest wins? | [Minimum state theorem](solution_size.md) · [Two realizations](../lab/solution_size.py) |
| Can three position coordinates realize every finite solution space? | [One point on flat panels](projection_surface.md) · [Constructor](../lab/projection_surface.py) |
| Can turning keys tie at every price while their limits differ? | [Designing a savings profile](rotor_prior.md) |
| What changes if every shaft must unwind? | [Two Stops](turn_puzzle.md) · [Solver](../lab/turn_puzzle.py) |
| How many commands are necessary at optimal volume? | [Six tilts in 3D](tilt_depth.md) · [Compiler](../lab/tilt_depth.py) |
| How much memory do equally priced wins require? | [Constant-weight capacity](solution_prior.md) |
| Can a hand maze reproduce every wrong command and restart? | [Checkpoint transfer](attempt_transfer.md) |
| Can the puzzle repair a corrupted solution record? | [Seven turns](repair_puzzle.md) · [Search](../lab/repair_puzzle.py) |
| Which minimum-state results have formal proofs? | [Scope and exact theorem](solution_size.md#lean-verification) |
| Which parts of the one-point theorem does Lean verify? | [Travel and support](projection_surface.md#the-arithmetic-in-lean) |
| Do the high-dimensional holes survive solid channels? | [Three axis readings in a 3-ball](solid_surface.md) |
| Does a positive-volume moving piece preserve the whole motion space? | [The six-tip test](probe_tips.md) · [Housing](../lab/probe_tips.py) |
| Can only two contact points certify an entire rigid piece? | [Opposite tips](opposite_tips.md) |
| Can just two ordinary meters give arbitrarily high-dimensional holes? | [A sliding box through peak gates](two_meter_sphere.md) |
| Can one more move save many states? | [The maximum drop](state_drop.md) |
| Can a finite contact test prove clearance? | [Six shift theorem](probe_tips.md#what-lean-certifies) |
| How many limits must change to select any complex? | [Sharp count for labeled trials](face_meters.md) · [Constructor](../lab/face_meters.py) |
| How precise must the travel readings be? | [Detents and dynamic range](detents.md) · [Exact search](../lab/detents.py) |
| When does the drawing predict the minimum number of controls? | [Outerplanarity and binary flats](flat_orders.md) · [Lean](../proofs/FlatOrders.lean) |
| Are the minimum tick weights forced? | [Mixed radix uniqueness](detents.md#uniqueness-and-lean-verification) · [Lean](../proofs/MeterProduct.lean) |
| Can every reading have slack at once? | [Stable diagrams in 3D](stable_diagrams.md) · [Tests](../lab/test_stable_diagrams.py) |
| How does the graph test relate to earlier work? | [Historical boundary and stronger packing](flat_prior.md) |
| Is the whole binary rank criterion formal? | [Scope](flat_orders.md#what-lean-checks) · [Lean](../proofs/FlatLattice.lean) |
| How many readings suffice for a complex of bounded dimension? | [Five readings for every graph](incidence_limits.md) · [Constructor](../lab/incidence_limits.py) |
| How do the minimum control ranges grow? | [Sharp values through fifteen labels](detent_width.md) · [Certificates](../lab/detent_width.py) |
| Can a few extra clicks save arbitrarily many presses? | [Long Clasp](flat_puzzle.md) · [Solver](../lab/flat_puzzle.py) |
| Can a single switch preserve the whole graph of open links? | [Two permanent readings in the square examples](merger_slots.md) · [Compiler](../lab/merger_slots.py) |
| How many finite settings survive when trial names disappear? | [Sharp counts plus path bundles](flat_packing.md) · [Checks](../lab/test_flat_packing.py) |
| Can one dial control all the mergers and cycles of a growing graph? | [Three axis theorem](axis_graph.md) · [Compiler](../lab/axis_graph.py) |
| Can one fixed 3D puzzle have undecidable loops of successful motions? | [An explicit alphabet](loop_space.md) · [Compiler](../lab/loop_space.py) |
| Can a sliding window increase variation of a difference? | [Advancing windows](stable_diagrams.md#a-sliding-maximum-lemma) · [Lean](../proofs/SlidingMaximum.lean) |
| How small can the integer charges in the graph template be? | [Exact scale](axis_graph.md#smaller-integer-charges) · [Lean](../proofs/AxisGraph.lean) |
| Can a single travel limit add disconnected cycles? | [Vertex births](axis_births.md) · [Constructor](../lab/axis_births.py) |
| Can two travel limits reproduce every merger of graphs? | [One fixed limit and a linear dial with arbitrarily close to optimal spacing](twin_bound.md) |
| When can one travel limit merge two solutions? | [An obstruction and an exact word algorithm](single_meter.md) |
| What survives errors in the walls and moving piece? | [Two clearance tests](stable_audit.md) · [Tests](../lab/test_stable_audit.py) |
| Which nonbinary flat menus need only rank many orders? | [Matroids and rotating orders](ternary_orders.md) · [Solver](../lab/ternary_orders.py) |
| When can an unaffordable stage still move? | [Three nested supports](stable_diagrams.md#which-stages-can-be-partially-active) · [Lean](../proofs/StableRows.lean) |
| How many equal-price shortest solutions fit in a machine? | [Sharp bounds and maximal chains](word_resources.md) · [Lean estimates](../proofs/TowerNorm.lean) |
| Can equal-price solutions outperform every product of permutation blocks? | [Four commands](sidon_words.md) · [Tests](../lab/test_sidon_words.py) |
| Can a minimum control panel be computed? | [Extension theorem and undecidability](diagram_cost.md) · [Solver](../lab/diagram_cost.py) · [Lean](../proofs/FourSettings.lean) |
| When do all small tests miss the true number of controls? | [Four-outcome diagrams](arrow_puzzle.md) · [Tests](../lab/test_arrow_puzzle.py) |
| Can changing just two seams require a long detour? | [One Necklace](weave_puzzle.md) · [Optimal moves](../lab/weave_puzzle.py) |
| What topologies can exactly two additive tests produce? | [Classification](two_rows.md) · [Constructor and counts](../lab/two_rows.py) |
| Can one travel limit beat many weighted tests? | [Universal axes](universal_axes.md) · [Checks](../lab/test_universal_axes.py) |
| How much precision does a shared comparison require? | [Exact tolerance](universal_axes.md#a-sharp-precision-cost-for-one-shared-comparison) · [Four orders](universal_axes.md#seventeen-readings-with-linear-denominators) |
| What has to be tight at optimal precision? | [Shared comparison](universal_axes.md#a-sharp-precision-cost-for-one-shared-comparison) · [Lean](../proofs/SharedPrecision.lean) |
| What does Lean verify about the tower bound? | [Global product](../proofs/TowerProduct.lean) · [Assumptions](word_resources.md#short-segments-and-equality) |
| How many keys let every railway signal travel its minimum? | [Night Line](hand_trial.md) · [Solver](../lab/hand_trial.py) |
| How fast does the two-key puzzle grow? | [An exact recurrence and a six-lock challenge](night_law.md) |
| What changes with three or more keys? | [A growth law for every key count and a six-row price puzzle](night_three.md) |
| How many shortest scripts fit a Night Line board? | [A counting recurrence and the optimal washer supply](night_count.md) |
| How large an edit separates two shortest scripts? | [An exponential jump at three washers](night_frame.md) |
| Can a single height meter produce holes of arbitrary dimension? | [Annular rooms](roof_gates.md) · [Constructor](../lab/roof_gates.py) |
| What can a trace certify about changing windings? | [Sample arithmetic](../proofs/RoofGates.lean) · [Rooms](roof_gates.md#finite-trace-certificates) |
| Can the topology recover every post height? | [Integral persistence](roof_persistence.md) · [Inverse constructor](../lab/roof_persistence.py) |
| What is the exact solution count between tower sizes? | [Integer budget theorem](tower_prior.md) · [Rational certificate](tower_prior.md#reproducible-certificate) |
| How far do four orders on flags reduce the cost? | [Eleven travel limits](universal_layers.md) · [Constructor](../lab/universal_layers.py) |
| How few stages and readings force torsion? | [Three rows](third_row.md) · [Checker](../lab/third_row.py) |
| Which edge signatures can give order four? | [Circuit reduction](third_row.md#excluding-order-four-below-the-claimed-counts) · [Lean](../proofs/TorsionCircuit.lean) |
| Which counts survive the order-four inequalities? | [Core and band](third_row.md#excluding-order-four-below-the-claimed-counts) · [Lean](../proofs/TorsionCounts.lean) |
| Can adding roof levels isolate one finite sphere? | [Nested planar levels](roof_forests.md) · [Grid example](roof_gates.md) |
| How can two switches change the order of one loop? | [Four settings](third_row.md#one-loop-with-four-different-orders) · [Constructor](../lab/turn_orders.py) |
| How many switches must keep every product at order two? | [Coloring law and decision boundary](loop_panel.md) · [Compiler](../lab/loop_panel.py) |
| Which short equations are decidable? | [Identities and commutators](loop_panel.md#a-length-threshold-for-one-setting) · [Lean](../proofs/ShortWords.lean) |
| Why do exceptional edge relations propagate? | [Sparse circuits](third_row.md#the-few-exceptional-edges) · [Lean](../proofs/TorsionVertex.lean) |
| Can every finite presentation use fewer readings? | [Nine readings](group_axes.md) · [Constructor](../lab/group_axes.py) |
| Can a loop of order five use just 22 triangles? | [Two disks](order_five.md) · [Constructor](../lab/order_five.py) |
| What does equality force in the order-five proof? | [Signed circuits](order_five.md#a-lower-bound-from-two-integer-circulations) · [Lean](../proofs/FifthFlow.lean) |
| Why can one lap cost more than three? | [Last Domino](loop_game.md) · [Route checker](../lab/loop_game.py) |
| Which puzzles can share a set of weights? | [Mixed trades](row_trades.md) · [Exact solver](../lab/row_trades.py) |
| How few faces can support two independent involutions? | [Two planes](double_plane.md) · [Literature discrepancy](double_plane.md#a-discrepancy-worth-checking) |
| How many additive rows do projective planes need? | [A six-row minimum and a two-switch cup product experiment](plane_min.md) |
| Can identical timing hide more than four scores? | [Three trades give all seven ranks on ten labels](ten_trades.md) |
| Can a bounded search cover arbitrarily large complexes? | [Branch flows](branch_flows.md) · [Triangulator](../lab/branch_flows.py) |
| What does a first win on lap 257 cost? | [Sharp cactus bounds and a fifteen-lap trap](thread_bound.md) |
| What geometry is forced by exact order five? | [The two-disk characterization](order_five.md#every-minimum-support-has-the-same-two-disks-after-cutting) |
| Can one fixed housing serve all group diagrams? | [Universal panel](universal_panel.md) · [Lean](../proofs/UniversalPanel.lean) · [Compiler](../lab/universal_panel.py) |
| Can the short-word decision boundary use one fixed housing? | [Three distinct letters](loop_panel.md#one-fixed-housing-and-three-distinct-letters-per-equation) |
| Can the two order-five triangles share an edge? | [Cone argument](order_five.md#every-minimum-support-has-the-same-two-disks-after-cutting) · [Lean](../proofs/FifthPatch.lean) |
| Can one finite test reject every bad panel placement? | [Universal masks](universal_panel.md#one-test-for-all-placements) · [Lean](../proofs/PanelRanks.lean) |
| What is the smallest support for seven laps? | [Three disks](order_seven.md) · [Hand proof](seven_bounds.md) |
| Can a fixed panel keep old loops forever? | [Computable finite groups](fixed_v.md) · [Lean](../proofs/CosetRefinement.lean) |
| How many scans turn every finite-state rule into a loop? | [Four are necessary and sufficient](run_marker.md) · [Compiler](../lab/run_marker.py) |
| How much period can one small command hide? | [Sharp bounds and Hanoi](v_periods.md) |
| Can one brick land three ways on one script? | [Three Landings](hand_motion.md) · [Solver](../lab/hand_motion.py) |
| Can the universal panel also carry sphere classes and loop actions? | [Groups with modules](next_panel.md) · [Orbit theorem](next_panel.md#one-sphere-and-a-freely-generated-list-of-probes) |
| Can the same lap count through a sequence of orders? | [One dial and a sphere](loop_dial.md) · [Compiler](../lab/loop_dial.py) |
| How many stages to dial every consecutive order? | [A sharp cube root bound for the numerical menu](cube_dial.md) |
| Does arbitrary score precision remove the permutation cost? | [The square root bound still holds](cube_dial.md#arbitrarily-fine-margins) |
| Can a loop count every successful branch? | [Linear ambiguity criterion](run_fork.md) · [Compiler](../lab/run_fork.py) |
| Can a short table encode exponentially many accepting runs? | [Four scans and a uniform chain counter](trace_runs.md) |
| How many passes verify unbounded nesting? | [Two passes for a stack](run_stack.md) · [Compiler](../lab/run_stack.py) |
| Can four counters separate every pass count through four? | [The four tests](pass_steps.md) · [Lean](../proofs/FourSlots.lean) |
| When are five counters unavoidable? | [Four scans and finite groups](finite_scans.md) |
| Which wins force others under two opposite scans? | [The rectangle condition](opposite.md) · [Lean](../proofs/OppositeScans.lean) |
| How far do four passes go in a fixed presentation? | [All enumerable languages](run_universal.md) · [Equations between outputs](run_universal.md#all-equations-between-probes) |
| How many slots reproduce a rule up to a move limit? | [Exact single-goal cost](delay_slots.md) · [Compiler](../lab/delay_slots.py) |
| Does duplicated input make every enumerable rule testable in two scans? | [Payload length and direction](opposite.md#how-much-extra-input-buys-two-opposite-scans) |
| Can each outcome color achieve its own minimum at once? | [Finite memory prices](delay_colors.md) · [Compiler](../lab/delay_colors.py) |
| Can two differently hinged sweeps draw any target? | [Notched Quilt](hand_probe.md) · [Solver](../lab/hand_probe.py) |
| Which counts can three scans accept? | [Missing triangles and seven-cycles](three_scans.md) · [Search](../lab/test_seven_cycles.py) |
| Can two fixed loops give independent failures of infinite order? | [Power equality](free_powers.md) |
| Which parts of the missing triangle proof are formal? | [Scope](free_powers.md#what-lean-verifies) · [Lean](../proofs/TriangleWords.lean) |
| When can a pair of involutions reproduce all output equations? | [Exact criterion](run_universal.md#formal-scope) · [Lean](../proofs/ProbeInversion.lean) |
| Can central outputs encode any binary vector labels? | [Formal scope](run_universal.md#formal-scope) · [Lean](../proofs/CentralPairs.lean) |
| Can you wind two five-peg rims around one shared center? | [Hub and Rim](hand_thread.md) · [Solver](../lab/hand_thread.py) |
| Which equations can two loops realize at sparse lengths? | [Substitution theorem](power_relations.md) · [One repeated instruction](power_conjugates.md) |
| How much memory do self-inverse commands need? | [Six slots and a coin](flip_colors.md) · [Compiler](../lab/flip_colors.py) |
| Which color rules force the most reversible slots? | [Sharp bound and binary maximizers](slot_peak.md) · [Generator](../lab/slot_peak.py) |
| Can a short path certify the most expensive device? | [All colors](slot_peak.md#every-maximizer-with-more-colors) · [Path checker](../lab/slot_peak.py) |
| Can every based word be decidable while moving the seam is universal? | [Free homotopy and computable power tests](power_decide.md) |
| How do path swaps give one common conjugator? | [Formal hypotheses](power_decide.md#formal-scope) · [Lean](../proofs/OrbitConjugacy.lean) |
| Can several signed loops share one moving start? | [Word puzzle and proof](power_words.md) · [Compiler](../lab/power_words.py) |
| Does the binary border test preserve every off-path word? | [Scope](slot_peak.md#evidence-and-limits) · [Lean](../proofs/PeakPath.lean) |
| Do all two-outcome tests fit solvable groups? | [Six-address obstruction](power_barrier.md) · [Finite criterion](power_barrier.md#a-complete-test-for-metabelian-realizations) |
| What exactly is Sidon necessary for? | [Weight criterion and counter action](power_conjugates.md#formal-scope) · [Lean](../proofs/PowerWeights.lean) |
| Can every distinct reduced history need its own slot? | [Full tables](flip_peak.md) · [Constructor](../lab/flip_peak.py) |
| Can two swaps rescue a sharing plan if any one pair is skipped? | [Eight Cups](hand_spokes.md) · [Solver](../lab/hand_spokes.py) |
| What does a spare open lid save? | [Two Clips](hand_echo.md) · [Solver](../lab/hand_echo.py) |
| Can a ratchet cost nothing? | [Crown Key](hand_switch.md) · [Solver](../lab/hand_switch.py) |
| How long until a photograph matches again? | [Half Turn](hand_shuttle.md) · [Solver](../lab/hand_shuttle.py) |
| Which bounded moves untangle the whole hard braid family? | [Sharp window threshold](braid_window.md) · [Checks](../lab/test_braid_window.py) |
| What does a temporary bend buy? | [One Bight and the exact crossing costs](hand_bight.md) |
| How many extra crossings free a band braid? | [Window size versus crossing cost](band_loops.md) |
| Can a movable cut lower the peak? | [Two extra crossings versus at least four](band_peak.md) |
| What if the bands have different widths? | [Exact fixed-cut peak and incompatible prices](band_locked.md) |
| Can wider strip moves eliminate extra crossings? | [Exact prices for every window width](band_width.md) |
| Does the window obstruction survive odd twists? | [Sharp windows and exact elementary traffic for both parities](clasp_power.md) |
| Can three passes output every even permutation of five objects? | [110 counters](power_simple.md) · [Lookup](../lab/power_simple.py) |
| Which finite tables can share a single run length per request? | [Synchronizing rotation groups and arbitrary abelian tables](pass_gap.md) |
| How long can a single run cycle through an entire answer group? | [Sharp bound and every optimum](power_single.md) · [Checks](../lab/test_power_single.py) |
| Can two moves read any finite permutation table and clear every other slot? | [Square grid](power_tape.md) · [Compiler](../lab/power_tape.py) |
| How short a cyclic line can read arbitrary permutations? | [Interference criterion](power_line.md) · [Constructor](../lab/power_line.py) |
| Can repeated power queries run for ever without drifting? | [Periodic lookup](power_period.md) · [Checks](../lab/test_power_period.py) |
| Is the universal finite table theorem verified in Lean? | [Both schedules](power_period.md#what-lean-proves) · [Joint proof](../proofs/TapeReadout.lean) |
| What groups can be the entire range of a fixed power formula? | [Exact range](power_range.md) · [Prescribed lists](power_range.md#when-the-output-list-is-prescribed) |
| Can we prescribe which outsiders all finite tests miss? | [Closure and balanced clocks](range_clock.md) · [Checks](../lab/test_range_clock.py) |
| How many repetitions are necessary if every move generates a finite p-group together? | [Sharp prime theorem](power_prime.md) |
| Can we minimize slots for a specified prime-power period? | [Sharp bound](prime_slots.md) · [Replay](../lab/test_power_prime.py) |
| When does a physical route preserve an abstract optimum? | [Lifting with Lean](lifting.md) · [Base theorems](../Puzzle.lean) |

## Decisions and evidence

| Question | Read first |
|---|---|
| What defines a puzzle? What can change safely? | [Model contract and taxonomy](model_contract.md) |
| How do we find different behaviors, prune copies or measure choice? | [Search design](search_design.md) |
| Has this been done before? | [Precedents by mechanism](precedents.md) |
| Where did two approaches agree or fail? | [Independent checks](independent_checks.md) |
| Which conclusions survive a change of medium? | [Embodiments](embodiments.md) |
| How should printable parts be constructed and shared? | [Slot construction](slot_construction.md) · [Export profile](export_contract.md) · [Earlier proposal](offline_draft.md) · [Shared API](../maker/CONTRACT.md) |

## Research by question

| Question | Mathematical tools and related work |
|---|---|
| How hard is the problem as it grows? | [Complexity](complexity.md) · [Logic and constraints](logic.md) · [Verification](verification.md) |
| Which pieces fit, reconfigure or fold? | [Packing](packing.md) · [Reconfiguration](reconfiguration.md) · [Folding](folding.md) |
| Which motions are possible? | [Motion](motion.md) · [Planning](planning.md) · [Physical effects](physics.md) |
| Which invariants and replacements are valid? | [Algebra](algebra.md) · [Topology](topology.md) · [Replacement](replacement.md) |
| What can a player infer and force? | [Information](information.md) · [Control](control.md) · [Games](games.md) |
| How do we discover and test new designs? | [Synthesis](synthesis.md) · [Human difficulty](human.md) |

## Physical fit and movement

| Topic | Read first |
|---|---|
| False Twin, polycubes, disassembly, rotational lock | [Packing and contact proof](false_twin.md) · [Clearance bound](cage_tolerance.md) |
| Ferry, fitting then sliding | [16 slides](ferry.md) · [Repeated lifts](ferry_relay.md) · [Flip parity](two_cells.md) |
| Breakwater, dominoes, posts, continuous escape | [Construction and dynamics](breakwater.md) · [Escape test and counts](barrier_census.md) |
| Relay and Switchback, wires and gate parity | [Contact proof](wire_projection.md) · [Original theory](../THEORY.md) |
| Knots, winding, cancellation and revisiting a pose | [Tangles](tangles.md) · [Original knot experiments](../knots.json) |
| Gear trains, blocked twists, selectors | [Rotations](rotations.md) |
| Hidden controls, locks, gravity, strategy | [Hidden state](hidden_state.md) |

## Synchronized tracks

| Topic | Read first |
|---|---|
| Why is escape possible? How long can it take? | [Height bounds](height_bounds.md) |
| Six exhaustive populations, removal tests | [Track census](track_census.md) |
| Why 57, 75, 91 and 135 crossings on one mechanism? | [Interaction search](interaction_search.md) |
| How can light identify a detour? | [Crescent masks](crescent.md) |
| Can the pin skip a step? How can I read winding physically? | [Dial transfer](dial_transfer.md) |

Search results apply to the specified populations and costs. Ideal geometry, physical test results and historical originality are separate claims.
