# Physical puzzle research index

We study which rules force a behavior and whether a physical mechanism preserves it. For **[THEORY](../CONTRIBUTING.md#theory)**, use the [model contract](background/model_contract.md) to state a testable claim. For **[PROCEDURAL](../CONTRIBUTING.md#procedural)**, use the [inventory](background/manifestations.md) to find a rule to implement or a generator to test. The [Crossgrain example](../CONTRIBUTING.md#follow-one-example) connects a paper to both kinds of work.

Pick one note. Each gives the assumptions behind its claims. For a narrower lookup, run `rg -n '^## ' filename.md` here, then read the matching section. Use `rg -il 'term' -g '*.md'` for filenames only.

From the project root, try `python -B lab/catalog.py ring_swap --related` to find the relevant lines in the papers and adjacent claims. Search multiple words to require all of them. Run `python -B lab/catalog.py --check` to validate the catalog and local paper links.

## Start here

See the [publication shortlist](papers.md) for the main theorem candidates, their proof status and the closest questions to check before submission. The [open questions index](open_questions.md) lists remaining mathematical gaps and ways to test them. Search it with `python -B lab/open_questions.py --detail cone`.

For a short path from theory to geometric parts, follow [Blind Beacon](tilt/tilt_beacon.md). Its [shortest blind program](tilt/beacon_rate.md) tolerates any specified number of omissions. [Lean checks the exact minimum and every discrete move](../proofs/BeaconRate.lean). The generator emits four oriented plates. Fabrication, real contact dynamics and play tests remain open.

**How close are we to a universal physical model?** Two loose parts can realize [every finite reversible rule table](universal/free_plate.md). With [excursion meters](universal/loose_path.md) two loose parts can also preserve the solution families at every budget. [Four movers](universal/fewer_selectors.md) suffice for the entire captive topology of any finite two-dimensional complex. With an exact clock and continuous setup, [local links characterize all finite targets through dimension four](departure/section_links.md). Without a continuous setup, [a second local test](departure/bridge_atlas.md) characterizes all finite four-complexes that admit every individual path. Fourteen loose parts suffice with a calibrated reading and unpriced hidden travel. [A single planar family of requests](departure/compact_probe.md) recovers the stronger setup criterion. At a three-way fork, [allowing a pause](departure/departure.md) can decide whether every hidden pose can take every exit. With ideal guides and unlimited precision a [single smooth surface](universal/smooth_dial.md) can select every compact configuration set of a fixed dimension. These results preserve different observations. The [open problem](background/universal.md#which-universality-results-can-be-combined) is to match the intended plays, choices, reset and costs together.

| What must agree? | What we can prove | Where the result stops |
|---|---|---|
| An arbitrary finite or periodic permutation table | [Two moves and one formula](words/power_period.md) suffice. [Lean](../proofs/TapeReadout.lean) verifies both schedules and restoration of every auxiliary slot. | The moves depend on the table. The query is a prescribed word in the elementary controls. |
| All signed words of a finite reversible system | [One shared plate](universal/lane_plate.md) enforces any family of partial bijections under continuous joint motion with exact shortest metered travel. | Ideal planar guides, specified seats and horizontal travel measured over the middle of the stroke. |
| Signed commands even when all bodies can turn | [Two loose movers](universal/free_plate.md) suffice with positive shape margins. | Registered seats and metered controller travel. The construction may be enormous. |
| Solution components with free rotation | [Two moving polyhedra](universal/loose_path.md) suffice at all upper budgets on measured excursions. | Calibrated trims and fixed registered endpoints. A meter counts peaks separated by low readings. |
| Every compact set of allowed readings in a box | [A sharp surface regularity threshold](universal/smooth_dial.md) for one dial, with [unique paths over visible inputs](universal/profile_gate.md). | Exact guides and touching, unlimited precision and [infinite output travel on a full sweep](universal/dial_sweep.md). |
| Every prescribed visible history of two sliders | [Four interval sliders](departure/slider_menu.md) can present any countable menu of compact planar sets. Selecting all parallel line segments requires more freedom. | Pair constraints and direct readings. With dense pauses [six hidden sliders suffice](departure/escape_gap.md) and [five cannot work](departure/slider_pause.md). |
| Retaining a chosen finite complex with positive shape error | [Loose bodies](universal/free_circuit.md) preserve it as a retract. | Additional motions and extra topology can remain. |
| Full topology for calibrated shape changes | [A strong deformation retraction](universal/loose_path.md) removes extra motions. [Four movers in dimension two and $3d-1$ in higher dimensions](universal/fewer_selectors.md) cover the whole captive region. | No size or print-tolerance estimate. The word problem can remain undecidable even in a fixed assembly. |
| Resuming from arbitrary physical poses | [Endpoint waits](departure/departure.md) preserve constrained path families. With exact timing the graphs admitting every departure have maximum degree two. | Open pose manifold with semialgebraic branch fibers for the obstruction. Hidden motion is free in the paused construction. |
| Every exact continuation with a standard setup | [A link test](departure/section_links.md) gives both prescribed endpoints. [One loose mover](departure/surface_twist.md) suffices for every compact connected PL surface. | Strict motion, a decoder on the whole pose and free hidden travel. The general link test has a PL four-sphere proviso above dimension four. |
| Jointly varying requests | [Sharp pose dimensions](departure/section_extension.md) for compact parameter spaces and a [finite parameter distinction](departure/finite_lifts.md). For parameter dimension q, [bordered surfaces](departure/surface_limit.md) need ⌈(q + 3)/6⌉ movers or ⌈(q + 4)/6⌉ with a contraction over each reading. | Dimension counts coordinates. The choice may use future readings and hidden poses. [Unknown initial angles](departure/hidden_control.md) require separate analysis. |
| Every continuous solution family at every metered budget | [Exact contacts](universal/exact_rods.md) give one contractible component per affordable reduced walk. [Dimension](universal/track_dimension.md) explains why space can help. | Exact nominal geometry. Changing the contact surfaces can change the topology. |
| Directed commands on named states or just win and loss | [Hidden seats](boards/branch_slots.md) and [distinguishable states](boards/branch_dfa.md) yield sharp branch requirements. | All physical branches have inverses. The forward experiment omits these extra moves. |
| All signed histories or every available undo | [Two buttons](boards/branch_back.md) separate these costs by an unbounded factor. [Lean](../proofs/SignedReturn.lean) verifies that family. In general [signed width feasibility](travel/trace_price.md) is PSPACE-complete even for [two total buttons and one color](boards/trace_binary.md). With two colors [one spare seat already makes width two hard](boards/trace_narrow.md). | Branch numbers are hidden and every physical seat is forward accessible in the trace model. |
| A prescribed shortest length and solution count | [Fewest states](universal/solution_size.md) gives one plan and [two 3D realizations](universal/solution_size.md#two-physical-realizations-of-every-optimum). | Winning words correspond to continuous motion families. Individual hand motions need not agree. |
| Each command on a binary table | [Six tilts per bit](tilt/tilt_depth.md) attain optimal volume for any binary table. [Three tilts per arc](tilt/tilt_three.md) attain optimal volume with a known starting pad and at most two incoming and two outgoing arcs. [Four tilts suffice at degree three](tilt/tilt_degree.md), or [three with at most three neighbors in total](tilt/tilt_sharp.md). [Eight tilts](tilt/tilt_router.md) handle permutations even with several balls. | The six-tilt words work from every pad. The three-tilt words can depend on the pad. [Settled mistakes and restarts](tilt/attempt_transfer.md) and [continuous drives for a finite bead](tilt/tilt_turn.md) have separate assumptions. |
| A bead that must reach one chamber despite missed calls | [Bypass](tilt/tilt_corner.md) chooses when the best strategy changes. [An eleven-cell maze](tilt/corner_slope.md) always benefits from one move away from the goal. | Lean proves [the slope gap for every finite board](../proofs/LatticeBoard.lean), [both prices of the maze](../proofs/RetreatBoard.lean) and [the whole Bypass family](../proofs/BypassBoard.lean). A real bead must satisfy the motion assumptions, including [wall tolerances](tilt/tilt_tolerance.md). |
| Three travel limits on directed choices | A [reversible maze](universal/universal_compile.md) works for [rigid pieces](universal/round_compiler.md) of prescribed dimensions. | Acyclic programs, a bounded vertical allowance and fixed orientation. [Turning a key](travel/rotor.md) can introduce an ellipse of prices. |
| Solution spaces and their maps at specified readings | [Stable finite diagrams](spaces/stable_diagrams.md) tolerate errors in all travel limits. [Two axis readings](spaces/two_meter_sphere.md) give spheres of any dimension. [Three ordinary axes](spaces/axis_graph.md) realize a growing graph. | Fixed orientation and exact geometry. The number of fixed comparisons for general diagrams can grow with [chain height](spaces/incidence_limits.md). |
| Which controls can change the solution space | [One adjustable reading per input coordinate](spaces/face_meters.md#one-adjustable-reading-per-grade-coordinate) suffices for finite diagrams. There are sharp counts for [labeled trials](spaces/face_meters.md), [finite precision](spaces/detent_width.md) and [network mergers](spaces/flat_orders.md) and [fixed position counts](spaces/flat_packing.md). | The lower bounds depend on which trials or maps must agree. The drawing criterion tests equality at rank. |
| The same travel budgets across a continuous range | [Flat-sided gates](gates/gate_roundtrip.md) convert to pairwise handle rules. [The joint allowance](gates/gate_boundary.md) covers the first complete return. | Identical crossing costs can conceal different return costs. |
| Exact readings for curved constraints | [Compact semialgebraic gates](gates/curved_gate.md) allow any finite test list and a uniform approximation between readings. | Even one curved track can rule out every finite flat replica over a continuum. |
| All budgets and all reversals | In a [network of convex passages](gates/convex_words.md#a-network-of-sliding-passages), each feasible reduced route gives one contractible family of plays. [Weighted bills](spaces/meter_probes.md) determine the labelled families. | Requires convex adjustment regions, compatible attachments, additive travel and distinguishable passages. |
| Predicting every named route from short trials | [Single crossings and short returns](travel/return_words.md) suffice for isolated settings. [Rectangular openings](observation/box_readings.md) have sharp bounds on trial count and length. | [A single sloping wall](gates/long_returns.md) can delay the first detectable difference arbitrarily long. |
| Rebuilding a device from travel readings | Recover [all possible rail prices](universal/rail_range.md), [shared prices for several meters](universal/joint_rails.md) and [matching boxes](../lab/rail_range.py). | The guarantee assumes a box model and exact minima. [Giving each slider some play](universal/positive_width.md) can require arbitrarily many extra sliders. |
| Deciding whether two explicit designs agree forever | [Signed constraints](travel/signed_gates.md) admit a finite comparison. So do [two polygons](gates/planar_passages.md) in a plane. | Even [two openings](gates/two_integer.md) can encode undecidable comparison at integer budgets. [Four translations](gates/orbit_review.md) suffice with fixed simplex geometry. |
| Comparing long-run behavior | Approximate [the full set of rate combinations](travel/route_rates.md) or [growth in solution counts](travel/price_entropy.md) to any prescribed accuracy. | Three labels already allow undecidable exact comparisons. [Three sliders](travel/rate_corners.md) can produce infinitely many exposed optimal rates. |
| The minimum number of adjustable limits | [A common solution](spaces/axis_gap.md) can save a limit. [Two readings](spaces/fork_square.md) prove that signed combinations can hide the missing choice. | [One more limit](spaces/fork_bound.md) suffices under a condition on the starting stages. [Some orders](spaces/smaller_minima.md) fall outside it. |

These results concern ideal motion. See the [proof and experiment guide](background/experiments.md#how-many-travel-limits-do-we-need) for the exact Lean, numerical and mathematical evidence. Use `python -B lab/catalog.py gate_roundtrip --related` or `python -B lab/catalog.py return_words --related` for a narrow starting point.

**Which problem is difficult?** Each specified route through rational polytopes has a finite linear program. A test covering every route can encode a [halting computation](gates/two_passages.md). See [what this means outside puzzle design](background/universal.md#what-does-this-mean-outside-puzzle-design) or try the [nineteen-crossing example](gates/two_integer.md#a-nineteen-crossing-example). With two sliders the general comparison question for three or more rational polygons remains open here. [Unbounded precision](travel/poly_words.md) alone does not settle it.

**Try a discovery experiment.** Run `python -B lab/solution_size.py 4 9 --audit` for nine shortest wins in seven states. [Three Clocks](travel/three_clocks.md) optimizes a shared challenge against every smaller set of trays. [Two Laps](words/sleeve.md) instead optimizes the continuous range of a closed linkage. [Choose a count on one kit](spaces/inverse_growth.md) by changing the starting positions.

**How many separate travel limits does a puzzle need?** [Generate two versions of a twelve-setting game](spaces/axis_gap.md). Adding one shared solution saves a whole budget axis. [The proof guide](background/experiments.md#how-many-travel-limits-do-we-need) links the Lean obstruction, the search and the extension to arbitrary chains. [Try a physical example](background/experiments.md#what-can-we-make-with-changing-budgets) or [compile a diagram](spaces/filtration.md).

To play a new puzzle, run a search or locate its proof, start with [experiments with changing solution spaces](background/experiments.md). The [universal route construction](universal/universal_realization.md) covers changing prices and budgets. The [Lean evidence table](spaces/face_trade.md#lean-evidence-and-where-the-proof-stops) separates the checked timing and cycle results from the physical arguments.

For a list by mechanism, start with the [physical algorithms and puzzle inventory](background/manifestations.md). It separates printable families, design compilers, physical rules, unbuilt models and verification tools.

For the latest work on **what a station must remember**, start with [nine experiments](background/experiments.md#what-must-a-station-remember) or [the proof guide](background/experiments.md#which-conclusion-is-proved). A [point landing](boards/dock_rank.md) and a [sliding joint](universal/universal_interfaces.md#one-paid-sliding-interval-realizes-every-finite-table) obey different composition rules. [The slider threshold](spaces/slider_persistence.md) shows how long the original solutions survive extra travel. [Matched gates](spaces/gate_transport.md) show what observations can miss.

**Which universal model fits?** For an explicit solver use [one fixed apparatus for finite groups](words/fixed_v.md). For finitely presented groups use the [general existence theorem](universal/universal_panel.md). For loop actions on higher-dimensional spheres see [groups with modules](universal/next_panel.md). For an entire prescribed fundamental group see [nine travel readings](universal/group_axes.md).

**Try a common algorithm in two forms.** [Four counters](words/pass_steps.md) and the [fixed loop model](words/fixed_v.md) test the same words. Follow the [scan experiments](background/experiments.md#which-tests-fit-a-fixed-number-of-scans) for finite-state rules, stacks and counts of accepting paths. For a challenge with a single solid try [Three Landings](puzzles/hand_motion.md).

**Start from desired wins.** Give the [single-goal compiler](boards/delay_slots.md) the winning words and a move limit, or [match any color rule](boards/delay_colors.md) using the fewest reversible slots. The [worst-case formula](boards/slot_peak.md) identifies rules that take nearly one slot per possible input. Use [paired buttons](boards/flip_colors.md) for commands that undo themselves. For a paper puzzle with a proven shortest solution see [Notched Quilt](puzzles/hand_probe.md).

**Where does universality end?** [Choose the observation](background/universal.md#choose-what-the-puzzle-must-preserve) before comparing [four-pass universality](words/run_universal.md), [two fixed loops with sparse powers](words/free_powers.md) and [a finite counter kit](words/finite_scans.md). The [three-power theorem](words/power_relations.md) prescribes every relation between selected outputs. In another [fixed housing](words/power_decide.md), moving the starting solution changes the comparison from decidable to universal for enumerable equivalences. Try the [shared seam puzzle](words/power_words.md) or [Hub and Rim](puzzles/hand_thread.md) with six pencils and thread.

For a worked example, [two switches](spaces/third_row.md#one-loop-with-four-different-orders) change the same loop from infinite order to three, four or one. The search for fewer readings led to a [candidate proof on small simplicial complexes](spaces/third_row.md#small-complexes-without-any-weight-hypothesis). For a puzzle to set up by hand, try [Night Line](puzzles/hand_trial.md) or [One Necklace](puzzles/weave_puzzle.md). Try [Last Domino](puzzles/loop_game.md) to see why clearing one lap can take more work than clearing three.

For small-complex research follow [the order-five minimum and rigidity](spaces/order_five.md), [the 25-triangle order-seven theorem](spaces/order_seven.md), [the disputed two-plane bound](spaces/double_plane.md#a-discrepancy-worth-checking), [the exact cost of shared tests](spaces/row_trades.md) and [integer flows for odd orders](boards/branch_flows.md).

To see where universality stops, compare [eleven, thirteen and fifteen readings](universal/universal_layers.md#exact-examples-and-limits) with [one vertical reading](spaces/roof_gates.md) and the [obstruction for nested rooms](spaces/roof_forests.md). The [switch count](spaces/loop_panel.md#exact-price-of-the-product-tests) links loops to hypergraph coloring. Other links to combinatorics include [chains of subsets](words/word_resources.md#maximal-chains-and-prior-work) and [exact maxima at intermediate sizes](spaces/tower_prior.md#theorem).

For recent questions about originality, look for the `review` evidence label. It marks a comparison with published results, with no assumption of priority. Start with [the closest precedents for the face construction](spaces/face_prior.md).

Read the [universal framework](background/universal.md) for the general model, [its limits](background/universal_limits.md) for counterexamples, or the [atlas](background/atlas.md) for a survey. Jump directly to the [family catalog](families.csv) or [connections across papers](background/connections.md). These are working papers, mathematical models and engineering proposals. Claims of physical performance need hardware tests.

| Original investigation | Select a paper |
|---|---|
| Can identical fastest solutions hide different rules? | [Language census](background/behavior.md) · [Independent witnesses](boards/discriminators.md) · [The missing track](observation/diagnosis.md) · [Probing at different scales](background/stretch.md) |
| Which puzzles deserve more work? | [Scores for 36 puzzles from model judges](puzzles/puzzle_ranking.md) |
| What are the Chinese rings or Hanoi as a box of plates and hidden rods? | [Ten classic puzzles, rule by rule](puzzles/classic_rod_boxes.md) · [Program](../lab/classic_rod_boxes.py) |
| Which moves will stick in printed plastic? | [When friction stops a move](puzzles/friction.md) · [Website audit](puzzles/friction_audit_site.md) · [Lab audit](puzzles/friction_audit_lab.md) |
| Do the generated parts have the gaps they promise? | [Measured gaps, walls and plates, partial](puzzles/print_measurements.md) |
| When can tipping into one corner reset a tray? | [Landslide resets](puzzles/landslide_reset.md) |
| How long can the way out of a Loom card get? | [Length against choice](puzzles/loom_length.md) |
| Which puzzles are worked out but not built? | [Seventeen that turn, tip, roll or fold](puzzles/puzzle_ideas_turning.md) · [Twelve that slide or lock](puzzles/puzzle_ideas_sliding.md) |
| Which puzzle ideas were dropped, and what did they teach? | [Dropped ideas and print numbers](puzzles/puzzle_dead_ends.md) |
| How often must one ring turn back to free several claws? | [At most the number of claws minus two](travel/claw_ring.md) · [Checks](../lab/test_claw_ring.py) |
| Can a change of proportions switch the best solution? | [Three routes through one tray](puzzles/ferry_family.md) · [Continuous motion](puzzles/continuous_ferry.md) |
| Can a barrier encode a difficult sliding problem? | [Four dials for Breakwater](puzzles/breakwater_family.md) |
| Can different solids preserve a locked assembly? | [Two continuous families](puzzles/twin_family.md) |
| What if a tactile comparison swaps pieces and may lie? | [Crosscheck](puzzles/tactile.md) |
| How many progress markers have to go dark? | [Forced reversals](puzzles/sacrifice.md) |
| Which signed histories reach the checkpoint? | [Lean proof of 135](observation/history_proof.md) |
| Which history can a finite bead mechanism detect? | [Spindle](words/braid_family.md) |
| Can subdivision expose an invisible track? | [Necessary conditions](boards/probe_search.md) |
| Which scaled tests are interchangeable? | [Lean proof of width transfer](boards/probes_lean.md) |
| When are 42 exchanges faster than 26? | [Passing Bay and partial actions](boards/partial_actions.md) |
| Does every budget follow from shortest solutions? | [Soundings in Lean](travel/budgets_lean.md) |
| How do moving barriers become coupled tracks? | [Barrier transfer](tilt/barrier_models.md) |
| How can I compare two finite models? | [Executable checker](background/compare.md) |
| Which graphs can become physical mazes? | [Two-deck construction](universal/realization.md) |
| Can a board show the missing moves of any puzzle as posts? | [A board that shows its own rules](bars/weave_board.md) · [Constructor](../lab/weave_board.py) · [Checker](../lab/test_weave_board.py) |
| What does it cost to keep at least one bar in? | [Keep one bar in](bars/keep_one_in.md) · [Checker](../lab/test_keep_one_in.py) |
| How many bars and how much travel does a universal machine need? | [Long bars or many bars](bars/relay_bars.md) · [Checker](../lab/test_relay_bars.py) |
| Can a machine be built so that no two moves can ever be exchanged? | [Puzzles on rails](bars/on_rails.md) · [Checker](../lab/test_on_rails.py) |
| Can one object be every small puzzle? | [One machine for every small puzzle](bars/one_plate.md) · [Checker](../lab/test_one_plate.py) |
| Can three flat mazes in one piece play every graph? | [Mazes that do not fall apart](universal/hole_free.md) · [The smallest cubes](universal/hole_free_small.md) · [Knotted ones](universal/knot_cube.md) |
| Can a hidden part hold a loose wall? | [A hidden slider in place of a loose wall](universal/hole_free_bars.md) · [Tests](../lab/test_hole_free_bars.py) |
| Which papers connect two models? | [Claims by family](families.csv) · [Connections and Route audit](background/connections.md) |
| When do comparisons transfer to a player's strategy? | [Ordered interfaces in Lean](boards/interfaces_lean.md) |
| Can a single sheet change the puzzle without changing any move-type counts? | [Ring Census](puzzles/rings.md) |
| How many observations distinguish hidden rings? | [Observation horizons](observation/ring_observer.md) |
| Can equal record counts conceal a different coverage challenge? | [Lean proof of record counts](travel/counts_lean.md) |
| What can a single movable marker change? | [Counterweight](puzzles/overlays.md) |
| When can one mark replace a higher motion price? | [The fork with one marked row](background/sprint_links.md) |
| How long can an ambiguous sensor record hide? | [Lean proof of sensor bounds](observation/sensors_lean.md) and of [machines that need all of them](../proofs/LongAmbush.lean) |
| What is the price of excluding every backward shortcut? | [Minimum tolls](travel/price_limits.md) |
| When can a reversible board implement a directed program without copies? | [Symmetric price theorem](universal/prices.md) · [Lean](../proofs/PriceTheorem.lean) |
| When do layers exactly preserve a directed algorithm? | [Lean proof of the layered construction](boards/layers_lean.md) |
| Can an actual travel distance replace written tolls? | [Scoring physical motion](universal/stroke_cost.md) |
| How much information must an observer remember? | [Passive sensor limits](observation/sensor_bounds.md) |
| How many backward steps can a counterexample require? | [Pricing experiments](travel/price_lab.md) |
| How many passive marks suffice to recognize every successful play? | [Executable sensor synthesis](observation/sensor_lab.md) |
| How much can a movable comb learn per press? | [Adaptive reader](travel/adaptive_reader.md) |
| Which comb identifies the most settings? | [Optimal gaps with no span cap](words/comb_order.md) |
| Can the order of inspections reveal hidden state? | [Seven crossings and topological memory](universal/topological_computation.md) |
| How many physical marks recover the score? | [Sensor synthesis](observation/sensor_synthesis.md) |
| How far can a station visit count underestimate board size? | [Station bounds](boards/spine_bounds.md) |
| When does an identical dial stop being interchangeable? | [Context and tactile layouts](boards/context_models.md) |
| How much can adaptive motion save with five marks? | [Optimal adaptive and preset costs for five marks](travel/reader_bound.md) |
| What is the smallest board that implements every affordable solution? | [Minimum station theorem](boards/spine.md) · [Compiler](../lab/spine.py) · [Lean](../proofs/StationTheorem.lean) |
| How many small graphs force additional station copies? | [Independent census](boards/spine_census.md) · [Checker](../lab/spine_census.py) |
| Which parts of station minimization already appear in compilers? | [Scheduling precedents and a proof connecting the searches](boards/spine_prior.md) |
| When can extra stations lower the required price cap? | [Integer tradeoffs](boards/spine_tradeoff.md) |
| How precise does a reversible mechanism have to be? | [Price tolerance](travel/price_tolerance.md) · [Pair compiler](../lab/tolerance.py) |
| How does a change of puzzle rules affect the memory needed by a reader? | [Transfer and observation](background/model_transfer.md) |
| When does one entrance need several copies? | [Minimal examples and a determinant bound](boards/partition_examples.md) |
| How many physical contacts can recognize a table of allowed pairs? | [Robust comb fit](puzzles/comb_fit.md) · [Grid compiler](../lab/comb_fit.py) |
| Can one precise piece compensate for a less precise partner? | [Unequal tooth tolerances](tracks/unequal_teeth.md) |
| Can the same nine tiles reassemble with every adjacency changed? | [Crossgrain](puzzles/comb_puzzle.md) · [Independent checker](../lab/test_comb_puzzle.py) |
| Can four sliders force a unique 78-click solution? | [Crossbar 78](universal/crossbar.md) · [Continuous proof](universal/crossbar_retract.md) · [Travel curve](universal/crossbar_travel.md) |
| Can stopping a slider halfway save a push, and which slotted plates print in one piece? | [Crossbar windows](universal/crossbar_windows.md) · [Tests](../lab/test_crossbar_windows.py) |
| In how many directions must the parts slide? | [One is too few, two are planned](universal/directions.md) · [Lean](../proofs/Directions.lean) |
| Can one gap be small enough for a box of any size when the parts can turn? | [Bars that stay level](universal/level_rods.md), proof unfinished · [Checker](../lab/level_rods.py) |
| How loose may crossed bars be before they cheat or jam? | [Crossbar tolerance](universal/crossbar_tolerance.md) · [Tests](../lab/flush-drawers/theory/test_tolerance.py) |
| Can a rotating shaft enforce any choice of three slider conditions? | [Cam Bank](puzzles/cam_bank.md) · [Layout and replay](../lab/cam_bank.py) |
| Can rigid parts that collide only in pairs forbid a three-way combination? | [Two fit, three never do](bars/two_fit.md) · [Windows for any rule](../lab/pair_gates.py) |
| Can a whole row of bars forbid only "all off" without a hidden part? | [Arrows that cannot all be wrong](bars/or_bars.md) · [Checker](../lab/test_pair_gates.py) |
| How many hidden bars do plain switches need? | [Two hidden bars for every three switches](bars/hidden_two_thirds.md) |
| When does a mechanism have a loop that its switches do not show? | [The loop that changes nothing](bars/idle_loop.md) |
| Is a forbidden corner the only reason for a hidden loop? | [Two gates on one bridge](universal/curvature_rule.md) · [Checker](../lab/test_curvature_rule.py) |
| How much travel makes sliding bars hard? | [Three positions per bar are enough](bars/three_positions.md) |
| Is there a quick test for whether a box of plates and rods can be solved? | [Not in general, but some kinds of box are quick](universal/rod_box_hardness.md) |
| How long can a puzzle be when parts touch only in pairs? | [Long plays](bars/long_plays.md) · [Lean for the rings](../proofs/LongPlays.lean) · [Lean for the chain](../proofs/ContactChain.lean) · [Checker](../lab/test_long_plays.py) |
| Which statements about bars that collide in pairs are formal? | [What Lean has checked](bars/pair_gates_lean.md) · [Least number of hidden bars](../proofs/HiddenTeams.lean) · [Arrow chain](../proofs/ArrowChain.lean) |
| How many switches move a token on a board for any graph? | [Two rows of lamps](bars/pair_gates_lean.md#try-a-price-on-paper) · [Lean](../proofs/PairBoard.lean) · [Board without hidden bars](../proofs/ArrowBoard.lean) |
| Can two mechanisms force extra moves that neither requires alone? | [Handoff](departure/handoff.md) · [Layout and audit](../lab/handoff.py) |
| Can a physical test avoid adding a spurious loop? | [Triangular selector plates](universal/triangle_selector.md) · [Contact geometry](../lab/triangle_selector.py) |
| Can one rigid selector enforce a list of any length? | [Crossed arms](spaces/face_selector.md) |
| Can all distances stay fixed while the number of shortest solutions changes? | [Sharp multiplicity theorem](spaces/face_census.md) · [Independent census](../lab/test_face_census.py) |
| Which parts of the face puzzle theorem are already in the literature? | [Prior results and distinctions](spaces/face_prior.md) |
| Can any finite family of forbidden groups be built from moving contacts? | [Face construction](spaces/face_lift.md) · [Compiler](../lab/face_lift.py) |
| Why must some hidden controls move while visible ones pause? | [Auxiliary sliders](departure/face_fibers.md) |
| What changes if a puzzle has a maximum number of active controls? | [Sharp occupancy bound](spaces/face_capacity.md) |
| Can one clamped handle switch between 36, 648 and 684 shortest solutions? | [Exchange](puzzles/exchange.md) · [Motion program](../lab/exchange.py) |
| Which shortest solutions differ only by local reordering? | [Triangle test for strategies](spaces/face_swaps.md) |
| What is the shape of all monotone solutions? | [Equal-weight slice and directed transfer](spaces/face_path_space.md) · [One ring or two](spaces/face_gate.md) |
| How many switches can hide a hole from all k-switch timing observations? | [Sharp minimum and generator](spaces/face_trade.md) · [Tests](../lab/test_face_trade.py) |
| How far must the sliders actually move? | [Shortest motion and a torus of solutions](spaces/face_length.md) · [Contact tests](../lab/test_face_length.py) |
| Can two timing-matched puzzles ask for different numbers of swaps? | [Sharp rerouting costs](spaces/face_reroute.md) · [Tests](../lab/test_face_reroute.py) |
| Can one machine realize an independent space of solutions for each pair of goals? | [Simultaneous realization theorem](spaces/face_atlas.md) · [Generator](../lab/face_atlas.py) · [Tests](../lab/test_face_atlas.py) |
| How much topology can identical seven-switch observations hide? | [Exhaustive census and four questions](spaces/face_twin_census.md) · [Checks](../lab/test_face_twin_census.py) |
| Can each switch drive the internal checks automatically? | [Seven handles and thirteen stops](spaces/face_mechanism.md) · [Pose calculator](../lab/face_levers.py) · [Independent tests](../lab/test_face_levers.py) |
| What is invisible from every pair of stations? | [Station limits](spaces/face_atlas_limits.md) · [Three stations and the 377-state pair](spaces/face_three.md) · [Checks](../lab/test_face_three.py) |
| What was already known about timing ambiguity? | [Trades, pair projections and directed spaces](spaces/face_trade_prior.md) · [Lean parity proof](../proofs/GateParity.lean) |
| Can all station spaces agree while their maps hide a winding number? | [Cover realization](spaces/atlas_cover.md) · [Winding generator](../lab/winding.py) · [Integral checks](../lab/test_winding.py) |
| Can deliberate joint play preserve optimal motions? | [Running fits and price ties](universal/guided_robustness.md) · [Shared averages and contact sleeves](travel/lever_prior.md) |
| How can hidden constraints become a physical assembly puzzle? | [Three Empty Seats](spaces/incidence_assembly.md) · [The Fifth Question](observation/active_probe.md) · [Crown Relay](puzzles/solid_mission.md) |
| Which known results constrain the number of stations? | [Prior work and closed surfaces](spaces/atlas_prior.md) · [Sharp torsion bound](spaces/atlas_cover.md#a-sharp-switch-minimum) |
| How many stations realize higher sphere products? | [Exact costs for products and projective spaces](boards/station_gap.md) |
| Can we search for several different challenges in the same shortest words? | [Two windows](spaces/mission_search.md) · [Search and verifier](../lab/mission_search.py) |
| Can one mechanism preserve every price and give each route its own solution space? | [Universal realization](universal/universal_realization.md) · [Weighted checks](../lab/test_universal_realization.py) · [Rolling die](puzzles/rolling_mission.md) |
| Can movable pegs and a cord encode solution spaces? | [Six-peg winding missions](words/rope_station.md) · [Word and geometry checks](../lab/test_rope_station.py) |
| When does a junction split a solution? | [Reading a dial](boards/interface_prior.md) · [Record theorem](../proofs/Docking.lean) · [Memory theorem](../proofs/StationMemory.lean) |
| When do two individually minimal stages fail together? | [The Seventh Junction](boards/memory_cuts.md) · [Exhaustive check](../lab/test_memory_cuts.py) |
| How many states does a geared handoff need? | [Two hands and a hidden revolution](travel/rotor_interface.md) · [Tests](../lab/test_rotor_interface.py) |
| How can equal costs, counts and homology hide an arbitrarily large memory requirement? | [Hidden poses](boards/dock_rank.md) · [Several stops](boards/dock_separator.md) · [Lean bound](../proofs/DockRank.lean) · [Experiment](../lab/dock_rank.py) |
| Which seven cards show exactly one light when their labels overlap? | [Mirror light](observation/memory_search.md) · [Deck search](../lab/memory_search.py) |
| How far must one hand travel when both hands could move together? | [One hand at a time](travel/rotor_interface.md#one-hand-at-a-time) · [Checks](../lab/test_rotor_interface.py) |
| Can a deliberate block save moves? | [Shuttle](boards/dock_probe.md) · [Strategies](../lab/test_dock_probe.py) |
| What can twelve counters tell us that every pair timing misses? | [Pinched Gate](gates/pinched_gate.md) · [Enumeration](../lab/test_pinched_gate.py) |
| What can pass through one physical joint? | [Universal interfaces](universal/universal_interfaces.md) · [Missing wedges](tilt/assembly_memory.md) · [Hidden winding](words/rope_memory.md) |
| How can matched gates hide a product at any observation order? | [General construction](spaces/gate_transport.md) · [Lean matching](../proofs/GateTransport.lean) · [Experiments](../lab/gate_transport.py) |
| Which mechanical joints retain the same routes under travel slack? | [Seven or Nine](boards/interface_play.md) · [A captive cube](universal/mechanical_router.md) |
| When does more travel erase an entire family of solutions? | [Exact slider threshold](spaces/slider_persistence.md) · [Rational tests](../lab/test_slider_persistence.py) |
| How much variation keeps a coordinate positive at every recorded crossing? | [Finite recovery proof](../proofs/SliderRecovery.lean) · [Check the dependencies](../lab/check_station.py) |
| Can we prescribe overlapping solution families as the budget increases? | [One slider](spaces/slider_stack.md) · [Compiler](../lab/slider_stack.py) · [Tests](../lab/test_slider_stack.py) |
| How can a loop double or disappear although both budget levels look identical? | [The diagram theorem](spaces/filtration.md) · [Compiler](../lab/filtration.py) · [Checks](../lab/test_filtration.py) |
| When do reversals leave the entire affordable play space unchanged? | [All-budget theorem](universal/universal_sublevels.md) · [Finite witnesses](../lab/test_universal_sublevels.py) |
| Does the flat-profile deformation survive the endpoint? | [A closed bound and the exact price of a compatible control](travel/price_flat.md) |
| Can a longer trip bypass a prescribed family? | [Exact slider window](departure/slider_escape.md) · [Winding shortcut](spaces/sublevel_prior.md) · [Path checks](../lab/test_slider_escape.py) |
| How does one more slide separate labels? | [Afterglow](observation/mirror_budget.md) · [Search](../lab/mirror_budget.py) |
| When does a longer arm preserve every best move but erase a family later? | [The low bridge](travel/fold_budget.md) · [Checks](../lab/test_fold_budget.py) |
| How far can two quick tests underestimate station size? | [Switchyard](boards/dock_partitions.md) · [Search](../lab/test_dock_partitions.py) |
| Why are two dial turns cheaper than one? | [Peg and dial](tracks/gear_map.md) · [Motion checks](../lab/test_gear_map.py) |
| Which extra pen stroke connects two solutions, fills a loop or fills a sphere? | [Three chords](travel/portal_cost.md) · [Budget tests](../lab/test_portal_cost.py) |
| Why does a vacancy test pass after any single deletion? | [Eight plaques](puzzles/assembly_budget.md) · [Every subboard](../lab/test_assembly_budget.py) |
| How much simultaneous leakage can a gate tolerate? | [Three checks](gates/gate_margins.md) · [Margin calculator](../lab/gate_margins.py) |
| How many independent travel limits can four markers force? | [Counter puzzle](spaces/resource_dimension.md) · [Exact solver](../lab/merge_prices.py) · [Lean bounds](../proofs/ResourceDimension.lean) |
| What changes if a puzzle has no common reference play? | [Unmarked diagrams](spaces/bare_diagrams.md) · [Exact order census](../lab/test_bare_diagrams.py) |
| Can adding a shared solution save an entire budget axis? | [Twelve settings](spaces/axis_gap.md) · [Generate both games](../lab/fork_gap.py) |
| Which intermediate setting first forces a third axis? | [All chain lengths](spaces/partial_forks.md) · [Check the orders](../lab/test_partial_forks.py) |
| What do arbitrary linear maps forget about adding a budget? | [Factorizations and component maps](spaces/fork_prior.md) |
| Can one sideways slide implement the fork puzzle? | [Three Sills](spaces/fork_mechanism.md) · [Constructor](../lab/fork_mechanism.py) |
| How far can removing a reference choice raise the budget count? | [One more limit](spaces/fork_bound.md) · [Lean](../proofs/ForkBound.lean) |
| Can integral homology miss an entire travel limit? | [Three exits](spaces/fork_twins.md) · [Permutation games](../lab/fork_twins.py) |
| When can we keep the starting stages incomparable? | [Census through eight stages](spaces/fork_bound.md#can-a-different-plane-keep-the-minima-apart) |
| Can even an ordered word hide a missing solution? | [Two readings of one choice](spaces/fork_square.md) · [Generator](../lab/fork_square.py) |
| Can a plane force two starting settings into order? | [Fifteen settings](spaces/forced_minima.md) · [Two realizations](../lab/test_forced_minima.py) |
| How small can the forced comparison be? | [A twelve-stage witness and exclusion through nine](spaces/pointed_gap.md) |
| Can we start with a physical gate and recover a different mechanism? | [Two-way construction](gates/gate_roundtrip.md) · [Polytope compiler](../lab/poly_gate.py) · [Box compiler](../lab/box_gate.py) |
| What do curved contacts change? | [Finite readings and a curved counterexample](gates/curved_gate.md) · [Constructor](../lab/curved_gate.py) |
| How much of the forced comparison survives deletion? | [Thirteen settings and three outcomes](spaces/smaller_minima.md) · [Check all subsets](../lab/test_smaller_minima.py) |
| How simple can the shape of a universal gate be? | [Congruent cubes](spaces/cube_diagram.md) · [Generate a gate](../lab/cube_diagram.py) |
| At what cost does a full reversal defeat the conversion? | [Two heights and a sharp distinction](gates/gate_boundary.md) |
| How much do short trials reveal about unlimited returns? | [Words and distances](travel/return_words.md) · [Enumerate](../lab/return_words.py) |
| How many trials teach a machine every future crossing cost? | [The five-pass challenge](observation/box_readings.md) · [Construct twins](../lab/box_readings.py) |
| Does using equal-sized openings reduce the testing burden? | [Equal cubes](observation/box_readings.md#equal-cubes-attain-both-bounds) |
| Do unlimited reversals split a solution with sliding contacts? | [Convex passage theorem](gates/convex_words.md) · [Rational solver](../lab/convex_words.py) |
| Can moving farther be required to stay within both limits? | [Three Shunts](gates/sliding_returns.md) · [Detent trials](../lab/test_sliding_returns.py) |
| How many sliders keep two games indistinguishable until the last possible trial? | [Packing levels](spaces/window_parity.md) · [Constructor](../lab/window_parity.py) |
| Can identical all-budget counts hide different mechanisms? | [Which gate am I holding?](gates/unmarked_words.md) · [Search](../lab/unmarked_words.py) |
| Can a small tilt postpone a difference arbitrarily long? | [Two windows](gates/long_returns.md) · [Constructor](../lab/long_returns.py) |
| How many handles does a prescribed box design need? | [Prior results and minimum width](travel/return_prior.md) |
| What if we cannot read the rail charge? | [Price identity](travel/return_words.md#predicting-without-a-rail-calibration) · [Boxes](observation/box_readings.md#unknown-rail-price) · [Lean checks](../lab/check_station.py) |
| How much of the travel bill belongs to the rail? | [Two-opening inverse problem](universal/rail_pairs.md) · [Lean proof](../proofs/RailPairs.lean) |
| Can allowing a little motion in each opening cost arbitrarily many extra sliders? | [Two layouts with the same readings](universal/positive_width.md) |
| Can the hidden rail price have a prescribed range? | [Four openings suffice](universal/rail_range.md) · [Run the inverse solver](../lab/rail_range.py) |
| Can two travel meters share a physical mechanism at all their separate prices? | [Two compatible corners](universal/joint_rails.md) · [Constructor](../lab/joint_rails.py) |
| Can one dial recover the joint budget limits? | [Triangle challenge and proof](spaces/meter_probes.md) · [Adaptive experiment](../lab/meter_probes.py) |
| How can integer openings force a half step? | [Offset](tracks/half_detent.md) · [Checker](../lab/test_half_detent.py) |
| Can we always compare two explicit gates on every route? | [Undecidability by translation](gates/orbit_gate.md) · [Simplex generator](../lab/orbit_gate.py) |
| Can all openings be translations of one shape? | [A fixed simplex](universal/congruent_orbit.md) · [Exact rank and price tests](../lab/test_congruent_orbit.py) |
| Can the translated simplex comparison use fewer sliders? | [Source problems and a binary decoder](gates/orbit_prior.md) |
| Which coupled gates still have a finite exact test? | [Signed walls](travel/signed_gates.md) · [Comparison tool](../lab/signed_gates.py) |
| Can four trapezoids force exact settings of ever finer precision? | [A nine-crossing trial](travel/poly_words.md) · [Direct solver check](../lab/test_poly_words.py) |
| Can the minimum bill alone encode an entire route? | [Eight slots](universal/infinite_detents.md) · [Constructor and decoder](../lab/infinite_detents.py) |
| How much can hidden crossing names conceal? | [A two-window challenge at 47](travel/residual_counts.md) · [Count comparison](../lab/residual_counts.py) |
| Can a single three-slider gate produce every rational tradeoff? | [Four guides](spaces/growing_front.md) · [Frontier generator](../lab/test_growing_front.py) |
| When do irrational prices destroy a finite comparison? | [Three openings and a dial](travel/signed_prior.md) · [Checks](../lab/test_signed_prior.py) |
| How can I generate the smaller fixed simplex? | [114-slider construction](gates/orbit_prior.md#construct-and-check-the-114-slider-geometry) · [Generator](../lab/signed_orbit.py) |
| Can the counts disagree for arbitrarily long intervals? | [Lean proof and assumptions](gates/orbit_formal.md) |
| How few openings make exact comparison undecidable? | [Two alternating passages](gates/two_passages.md) |
| Can optimal play force an irrational frequency? | [Four labels and an irrational rate](travel/rate_prior.md) |
| How can one repeat a tiny saving? | [A third congruent opening](travel/third_passage.md) |
| Which price combinations can a single itinerary approach? | [Joint rate sets](travel/route_rates.md) · [Calculator](../lab/route_rates.py) |
| How late can a fifth slider reveal a changed wall? | [A delayed price change](gates/fold_test.md) |
| How small can the fixed simplex construction be? | [Four translations](gates/orbit_review.md) |
| How can a finite graph estimate the worst price gap? | [Positions and prices](travel/rate_machine.md) |
| How small can a calculation inside two openings be? | [Nine sliders and four control states](gates/two_prior.md) |
| When do two apertures have a finite pricing table? | [Polygons and tetrahedra](gates/planar_passages.md) |
| When does a small saving change the exponential growth of solutions? | [Growth of route counts](travel/price_entropy.md) |
| Can the same curved opening square and reset a setting? | [Four slots](universal/slot_dynamics.md) |
| Which folding estimates are formal? | [Lean coverage](gates/two_passages.md#lean-coverage-of-the-folding-argument) |
| Can one certify the entire price-minimizing path? | [Two sweeps](gates/orbit_formal.md#an-optimum-for-the-entire-path) |
| How long is the first distinguishing route? | [Tracing the five labels](gates/orbit_formal.md#how-long-is-the-first-successful-test) |
| Can integral tetrahedra have a rate set with infinitely many corners? | [Three sliders](travel/rate_corners.md) |
| How few openings force a nonperiodic optimum? | [Three openings and a sharp irrational rate](travel/price_gap.md) |
| How many sliders can force a nonperiodic optimum? | [Three per device with tetrahedral openings](travel/price_handles.md) |
| How does whole-number comparison encode an infinite path? | [Two openings](gates/two_integer.md) · [Seven-dimensional survival](departure/survival_prior.md) |
| How many sliders can hide a computation at integer prices? | [Eleven sliders and one extra halfspace](travel/price_boundary.md) |
| Can the wall directions stay fixed? | [One five-coordinate survival relation and eleven fixed-slope sliders](departure/slider_limit.md) |
| Can five real state coordinates already hide a halt? | [Projected distributions](departure/five_survival.md) |
| Can the starting point alone encode a program? | [One fixed polytope](departure/fixed_survival.md) |
| What is formal in the survival comparison? | [The finite test in Lean](departure/survival_prior.md#lean-coverage) |
| Can upper bounds replace an exact launch product? | [Eight fixed coordinates](gates/fixed_guard.md) |
| Which compressed survival estimates are formal? | [Projected probabilities in Lean](departure/five_survival.md#lean-scope) |
| How much space is necessary for a tilt puzzle? | [A lane bound and sparse board](tilt/tilt_bound.md) · [Compiler](../lab/tilt_board.py) |
| How much space can knowing the starting pad save? | [Four tilts at optimal volume and three with a phase bit on bipartite graphs](tilt/tilt_gap.md) |
| Can every directed move use three tilts at optimal volume? | [A sharp three-tilt construction and a five-pad lower bound](tilt/tilt_three.md) |
| What if a pad can have three or four exits? | [Shared bends with four or five tilts and optimal volume](tilt/tilt_degree.md) |
| What does a common arrival axis cost? | [A two-class test and a ladder that saves quadratic space](tilt/tilt_sharp.md) |
| Can a finite sphere really turn at the stops of the lattice maze? | [A solid geometry theorem with nominal CAD source](tilt/tilt_solid.md) |
| Can we turn continuously between tilt commands? | [A uniform error bound and a slow reversal that fails](tilt/tilt_turn.md) |
| Can a maze tolerate rough walls? | [Timed readings and the limits of waiting for rest](tilt/tilt_tolerance.md) |
| Can one program solve a maze from every hidden start? | [Blind Beacon with four vertically supported plates](tilt/tilt_beacon.md) |
| How much do any number of skipped commands cost on Blind Beacon? | [A sharp formula from two forced cuts](tilt/beacon_rate.md) |
| How much does the next omission cost on a staircase? | [A computable eventual length law and a family with an arbitrarily late change](tilt/tilt_chain.md) |
| Which tilt boards pay only two more calls per omission? | [A one-budget test and the Bypass family](tilt/tilt_corner.md) |
| When does each further omission cost exactly one call per axis? | [The sink test and an eleven-cell board where retreat always pays](tilt/corner_slope.md) |
| How many ways can the shortest Bypass solution change? | [Every optimum before and after the switch](spaces/bypass_count.md) |
| Which prices per ignored move can we design? | [A cover theorem and a ring with any rational price at least one](tilt/arc_omissions.md) |
| How hard is optimizing the constant term? | [An Euler tour reduction and a finite order solver](tilt/chain_order.md) |
| Can one assembled ring survive every motion of its sleeves? | [Two Laps](words/sleeve.md) · [Constructor](../lab/sleeve.py) |
| Can one bounded control create an undecidable safety boundary? | [A scalar shift register](departure/viability_prior.md) |
| How large a whole-number penalty is guaranteed? | [Sharp coefficient](gates/two_integer.md#a-sharp-uniform-estimate-in-lean) |
| How long can two rational settings appear identical? | [The three-slider rotation](travel/phase_puzzle.md) |
| Can a three-dimensional maze execute any binary table? | [Eleven tilts](tilt/tilt_space.md) · [Voxel constructor](../lab/tilt_space.py) |
| Can every occupancy use the same two permutations? | [Eight-tilt router](tilt/tilt_router.md) · [Compiler](../lab/tilt_router.py) |
| Can continuous motion enforce all finite reversible commands? | [One shared plate](universal/lane_plate.md) · [Track compiler](../lab/lane_plate.py) · [Connected contact bodies](universal/relative_rods.md) |
| Can a player rotate the parts freely without finding a shortcut? | [Two loose solids and one enclosure](universal/free_plate.md) |
| Does solution topology survive free rotation? | [A retract despite shape errors](universal/free_circuit.md) |
| Can two loose bodies preserve solution families at every budget? | [Excursion counts and deformation](universal/loose_path.md) |
| Can a fixed number of pieces realize any group presentation? | [Bounds by dimension and a fixed undecidable loop problem](universal/loose_dimension.md) |
| How small is the bound for a two-dimensional complex? | [Eleven moving solids](universal/eleven_bodies.md) · [Checks](../lab/test_eleven_bodies.py) |
| What is the ambient dimension threshold for the loop problem? | [Four box coordinates and a nine-mover construction](universal/loose_prior.md) |
| How many loose solids for an entire captive space? | [Four in dimension two and $3d-1$ thereafter](universal/fewer_selectors.md) · [Hardware](universal/ray_hardware.md) |
| How many moving bodies for just the reachable space? | [Four suffice through dimension two](universal/four_bodies.md) |
| Can one loose part keep every loop and patch of a finite complex? | [One body for every two-dimensional complex](universal/one_body.md) |
| How far does one loose body reach in dimension three? | [Every shape in four-space, a trap, and the dimension count](universal/one_body_three.md) |
| Can the four movers keep the whole captive topology? | [Ordered stroke limits and a smaller construction in higher dimensions](universal/fewer_selectors.md) |
| Can every hidden pose take every exit on cue? | [A sharp fork obstruction and a paused lifting theorem](departure/departure.md) |
| How can a player solve a priced fork puzzle? | [Eleven Bells](puzzles/hand_resume.md) |
| How short can a cord holding on any three pegs be? | [The Third Peg and a matching growth bound](words/hand_gap.md) |
| How many pegs can alternating passes support? | [A sharp capacity when clockwise passes follow one order or its reverse](words/peg_orders.md) |
| How many pegs fit in ten passes over a binary tree? | [32,768 via noncrossing pairings](words/peg_codes.md) |
| Can mixing passes remove the winding lower bound? | [A stronger bound for arbitrary interleavings](words/peg_cover.md) |
| When does every timed path lift in two or three dimensions? | [Exit directions and the projective cone](departure/exit_links.md) |
| How many loose solids can follow a prescribed surface path? | [Five with arbitrary hidden endpoints](departure/collar_lift.md) |
| Can one rigid part track a surface path? | [Earlier bounds by surface type](departure/surface_min.md) |
| Can a single loose part follow every path on a closed surface? | [One mover for all orientable surfaces and the projective plane](departure/surface_body.md) |
| Can one mover also handle every nonorientable surface? | [All crosscap numbers and a sharp family cost with a contraction](departure/surface_twist.md) |
| How much geometry does one loose mover need? | [Counting pieces and comparing with linkages](departure/surface_prior.md) |
| Is the tenth-root size bound attainable? | [Five simultaneous grids give a sharp count on bordered surfaces](departure/surface_mesh.md) |
| What does the last mover buy near a boundary? | [Optimal counts for surfaces and their products](departure/surface_limit.md) |
| When does every path lift with a continuous standard setup? | [The section theorem and a physical realization](departure/section_links.md) |
| How much room does a continuous family of solutions need? | [Sharp dimensions and hidden topology at fixed history](departure/section_extension.md) |
| How much travel can advance knowledge save? | [An unbounded gap for reversible hidden controls](departure/hidden_control.md) |
| Does knowing the whole route always save motion? | [Exact optimal shared-drive rates and a globe experiment](departure/advance_control.md) |
| When does knowing the whole trip help with unequal gears? | [A sharp family and a general arithmetic test](travel/drive_opt.md) |
| How tight is the price of steering a frame? | [Quaternionic bounds within 0.65 percent and sharper globe estimates](travel/frame_price.md) |
| How much of the mechanism needs a continuous choice of poses? | [The graph and triangle criteria for advance and causal play](departure/spine_control.md) |
| How much does fixing the final pose cost for finite parameter spaces? | [A sharp one-dimensional gap](departure/finite_lifts.md) |
| Can a local link rule out every pose dimension? | [Sphere folds and the four-dimensional cone test](departure/cone_fold.md) |
| Can an extra dimension defeat the doubled link obstruction? | [Five pose dimensions are optimal for the cone over a spherical shell](departure/shell_lift.md) |
| Which four-dimensional cones allow every departure? | [A complete test and a sharp dimension bound for any number of cavities](departure/many_shells.md) |
| Can we add a cavity without disconnecting wall poses? | [Join caps and control each wall preimage](departure/shell_prior.md) |
| Which cone motions allow arbitrary initial and final poses? | [Both endpoints on every punctured sphere cone and eight pose dimensions for the shell](departure/cone_endpoints.md) |
| Can both ends be prescribed after identifying the shell walls? | [All two-cavity quotients with dimension bounds](departure/shell_quotient.md) |
| What if an involution pairs arbitrarily many walls? | [A lift for each generator and all order-two actions](departure/shell_action.md) |
| Does requiring both ends exclude more four-dimensional cones? | [Open passages for arbitrary finite deck groups](departure/bridge_tip.md) |
| Which four-dimensional complexes permit every timed path? | [A local test with six abstract dimensions and fourteen loose movers](departure/bridge_atlas.md) |
| Can one planar family detect every obstruction to a standard setup? | [Shrinking circles distinguish joint motion from individual paths](departure/compact_probe.md) |
| Can a finite reversible system retain all its solution families at every budget? | [Exact contact theorem](universal/exact_rods.md) |
| What makes three dimensions sufficient for all straight track drawings? | [Sharp dimension threshold](universal/track_dimension.md) |
| Can connected solids compute a continuous circuit exactly? | [Paired contact profiles](universal/profile_gate.md) |
| What can one real setting and arbitrary continuous profiles represent? | [All compact input sets](universal/compact_dial.md) |
| Which smooth surfaces are universal? | [Sharp derivative threshold and clearance cost](universal/smooth_dial.md) |
| How many planar puzzles can one dial present? | [Sharp countable limit for scalar sliders](departure/slider_menu.md) |
| Does waiting while hidden parts move help? | [Six hidden sliders are necessary](departure/slider_pause.md) |
| Are six hidden sliders enough for all diagonals? | [A sharp construction using 23 pair tests](departure/escape_gap.md) |
| Can one dial sweep reach each seat from a common home? | [Sections and infinite variation](universal/dial_sweep.md) |
| Which universal dial paths have bounded variation of order p? | [A sharp variation threshold and separate linear range construction](spaces/dial_gap.md) |
| What does one-dimensional motion rule out? | [Sharp torus bound and a two-cube sphere](universal/guide_limit.md) |
| Which plays are the same up to harmless changes, and which is the shortest? | [Unwinding a play](universal/unwind.md) · [Lean](../proofs/Unwind.lean) · [Straight bars](../proofs/UnwindBars.lean) · [Procedure](../lab/unwind.py) |
| Do dials and branched tracks add anything? | [No. Straight bars with four places replace them](universal/branched_tracks.md) · [Lean](../proofs/BranchedTracks.lean) · [List the bars](../lab/branched_tracks.py) |
| Can straight bars have a closed surface or a hyperbolic manifold as their space of positions? | [Five bars for every genus](universal/manifold_bars.md) · [Machines and homology](../lab/manifold_bars.py) · [Checker](../lab/test_manifold_bars.py) |
| What can one sliding plate add to parts on tracks? | [Every two-dimensional complex, and the exact border](universal/planar_part.md) · [Generator](../lab/planar_part.py) · [Tests](../lab/test_planar_part.py) |
| Can three sliders that touch only in pairs play any map? | [One flat maze and one comb used twice](bars/three_mazes_lean.md) · [Lean](../proofs/OneMaze.lean) · [Two positions fail](../proofs/TwoPositions.lean) · [Board printer](../lab/three_mazes_lean.py) |
| How much memory can spare reversible paths save? | [Reset costs](boards/branch_slots.md) · [Compiler](../lab/branch_slots.py) |
| When does a single win bit force an extra branch? | [Minimum witnesses](boards/branch_dfa.md) · [Tests](../lab/test_branch_dfa.py) |
| What does it cost to preserve returns? | [Signed traces and choices](boards/branch_back.md) · [Tests](../lab/test_branch_back.py) |
| How hard is the signed width decision? | [Intersection and vertex-cover reductions](travel/trace_price.md) · [Tests](../lab/test_trace_price.py) |
| How few buttons suffice for PSPACE-completeness? | [Two total buttons and one color](boards/trace_binary.md) |
| Is width two already hard for signed histories? | [PSPACE-completeness for every fixed width above one](boards/trace_fixed.md) |
| Can hardness coexist with forward distinction at fixed width? | [Earlier construction from six branches onward](boards/trace_distinct.md) |
| Is one spare seat enough to make two branches hard? | [A two-button construction with a sharp seat and width tradeoff](boards/trace_narrow.md) |
| Can a single row of captive counters run two different programs? | [A drum and two banks of masks](puzzles/mask_bank.md) |
| How can a fixed puzzle admit exactly the requested number of winning routes? | [Two different mechanisms](spaces/inverse_growth.md) |
| How can a reversible solid realize three independent prices? | [A 3D maze for directed programs](universal/universal_compile.md) |
| Does changing a piece's shape change the solution space? | [Bounding boxes and exact calibration](universal/round_compiler.md) |
| How much harder can a task be than all its proper subsets? | [Three Clocks](travel/three_clocks.md) · [Pick goals](../lab/three_clocks.py) |
| Is the optimal omission gap formally checked? | [Proof scope](travel/three_clocks.md#what-lean-proves) · [Lean](../proofs/ClockGap.lean) |
| Can orientation alone change which budgets work? | [Rotation, winding and a quarter ellipse](travel/rotor.md) |
| How few states give a chosen number of shortest wins? | [Minimum state theorem](universal/solution_size.md) · [Two realizations](../lab/solution_size.py) |
| Can three position coordinates realize every finite solution space? | [One point on flat panels](universal/projection_surface.md) · [Constructor](../lab/projection_surface.py) |
| Can turning keys tie at every price while their limits differ? | [Designing a savings profile](travel/rotor_prior.md) |
| What changes if every shaft must unwind? | [Two Stops](puzzles/turn_puzzle.md) · [Solver](../lab/turn_puzzle.py) |
| How many commands are necessary at optimal volume? | [Six tilts in 3D](tilt/tilt_depth.md) · [Compiler](../lab/tilt_depth.py) |
| How much memory do equally priced wins require? | [Constant-weight capacity](spaces/solution_prior.md) |
| Can a hand maze reproduce every wrong command and restart? | [Checkpoint transfer](tilt/attempt_transfer.md) |
| Can the puzzle repair a corrupted solution record? | [Seven turns](tilt/repair_puzzle.md) · [Search](../lab/repair_puzzle.py) |
| Which minimum-state results have formal proofs? | [Scope and exact theorem](universal/solution_size.md#lean-verification) |
| Which parts of the one-point theorem does Lean verify? | [Travel and support](universal/projection_surface.md#the-arithmetic-in-lean) |
| Do the high-dimensional holes survive solid channels? | [Three axis readings in a 3-ball](universal/solid_surface.md) |
| Does a positive-volume moving piece preserve the whole motion space? | [The six-tip test](universal/probe_tips.md) · [Housing](../lab/probe_tips.py) |
| Can only two contact points certify an entire rigid piece? | [Opposite tips](departure/opposite_tips.md) |
| Can just two ordinary meters give arbitrarily high-dimensional holes? | [A sliding box through peak gates](spaces/two_meter_sphere.md) |
| Can one more move save many states? | [The maximum drop](boards/state_drop.md) |
| Can a finite contact test prove clearance? | [Six shift theorem](universal/probe_tips.md#what-lean-certifies) |
| How many limits must change to select any complex? | [Sharp count for labeled trials](spaces/face_meters.md) · [Constructor](../lab/face_meters.py) |
| How precise must the travel readings be? | [Detents and dynamic range](tracks/detents.md) · [Exact search](../lab/detents.py) · [Lean](../proofs/DetentTheorem.lean) |
| When does the drawing predict the minimum number of controls? | [Outerplanarity and binary flats](spaces/flat_orders.md) · [Lean](../proofs/FlatOrders.lean) |
| Are the minimum tick weights forced? | [Mixed radix uniqueness](tracks/detents.md#uniqueness-and-lean-verification) · [Lean](../proofs/MeterProduct.lean) |
| Can every reading have slack at once? | [Stable diagrams in 3D](spaces/stable_diagrams.md) · [Tests](../lab/test_stable_diagrams.py) |
| How does the graph test relate to earlier work? | [Historical boundary and stronger packing](spaces/flat_prior.md) |
| Is the whole binary rank criterion formal? | [Scope](spaces/flat_orders.md#what-lean-checks) · [Lean](../proofs/FlatLattice.lean) |
| How many readings suffice for a complex of bounded dimension? | [Five readings for every graph](spaces/incidence_limits.md) · [Constructor](../lab/incidence_limits.py) |
| How do the minimum control ranges grow? | [Sharp values through fifteen labels](spaces/detent_width.md) · [Certificates](../lab/detent_width.py) |
| Can a few extra clicks save arbitrarily many presses? | [Long Clasp](puzzles/flat_puzzle.md) · [Solver](../lab/flat_puzzle.py) |
| Can a single switch preserve the whole graph of open links? | [Two permanent readings in the square examples](universal/merger_slots.md) · [Compiler](../lab/merger_slots.py) |
| How many finite settings survive when trial names disappear? | [Sharp counts plus path bundles](spaces/flat_packing.md) · [Checks](../lab/test_flat_packing.py) |
| Can one dial control all the mergers and cycles of a growing graph? | [Three axis theorem](spaces/axis_graph.md) · [Compiler](../lab/axis_graph.py) |
| Can one fixed 3D puzzle have undecidable loops of successful motions? | [An explicit alphabet](universal/loop_space.md) · [Compiler](../lab/loop_space.py) |
| Can a sliding window increase variation of a difference? | [Advancing windows](spaces/stable_diagrams.md#a-sliding-maximum-lemma) · [Lean](../proofs/SlidingMaximum.lean) |
| How small can the integer charges in the graph template be? | [Exact scale](spaces/axis_graph.md#smaller-integer-charges) · [Lean](../proofs/AxisGraph.lean) |
| Can a single travel limit add disconnected cycles? | [Vertex births](spaces/axis_births.md) · [Constructor](../lab/axis_births.py) |
| Can two travel limits reproduce every merger of graphs? | [One fixed limit and a linear dial with arbitrarily close to optimal spacing](spaces/twin_bound.md) |
| When can one travel limit merge two solutions? | [An obstruction and an exact word algorithm](spaces/single_meter.md) |
| What survives errors in the walls and moving piece? | [Two clearance tests](spaces/stable_audit.md) · [Tests](../lab/test_stable_audit.py) |
| Which nonbinary flat menus need only rank many orders? | [Matroids and rotating orders](spaces/ternary_orders.md) · [Solver](../lab/ternary_orders.py) |
| When can an unaffordable stage still move? | [Three nested supports](spaces/stable_diagrams.md#which-stages-can-be-partially-active) · [Lean](../proofs/StableRows.lean) |
| How many equal-price shortest solutions fit in a machine? | [Sharp bounds and maximal chains](words/word_resources.md) · [Lean estimates](../proofs/TowerNorm.lean) |
| Can equal-price solutions outperform every product of permutation blocks? | [Four commands](words/sidon_words.md) · [Tests](../lab/test_sidon_words.py) |
| Can a minimum control panel be computed? | [Extension theorem and undecidability](spaces/diagram_cost.md) · [Solver](../lab/diagram_cost.py) · [Lean](../proofs/FourSettings.lean) |
| When do all small tests miss the true number of controls? | [Four-outcome diagrams](puzzles/arrow_puzzle.md) · [Tests](../lab/test_arrow_puzzle.py) |
| Can changing just two seams require a long detour? | [One Necklace](puzzles/weave_puzzle.md) · [Optimal moves](../lab/weave_puzzle.py) |
| What topologies can exactly two additive tests produce? | [Classification](spaces/two_rows.md) · [Constructor and counts](../lab/two_rows.py) |
| Can one travel limit beat many weighted tests? | [Universal axes](universal/universal_axes.md) · [Checks](../lab/test_universal_axes.py) |
| How much precision does a shared comparison require? | [Exact tolerance](universal/universal_axes.md#a-sharp-precision-cost-for-one-shared-comparison) · [Four orders](universal/universal_axes.md#seventeen-readings-with-linear-denominators) |
| What has to be tight at optimal precision? | [Shared comparison](universal/universal_axes.md#a-sharp-precision-cost-for-one-shared-comparison) · [Lean](../proofs/SharedPrecision.lean) |
| What does Lean verify about the tower bound? | [Global product](../proofs/TowerProduct.lean) · [Assumptions](words/word_resources.md#short-segments-and-equality) |
| How many keys let every railway signal travel its minimum? | [Night Line](puzzles/hand_trial.md) · [Solver](../lab/hand_trial.py) |
| How fast does the two-key puzzle grow? | [An exact recurrence and a six-lock challenge](travel/night_law.md) |
| What changes with three or more keys? | [A growth law for every key count and a six-row price puzzle](puzzles/night_three.md) |
| How many shortest scripts fit a Night Line board? | [A counting recurrence and the optimal washer supply](travel/night_count.md) |
| How large an edit separates two shortest scripts? | [An exponential jump at three washers](travel/night_frame.md) |
| How far apart can two shortest scripts be? | [The exact maximum and the rules that reach it](travel/night_gap.md) · [Lean](../proofs/NightReach.lean) |
| Which Night Line theorems has a computer checked? | [Every price and the largest edit](travel/night_formal.md) · [Lean](../proofs/NightLine.lean) |
| Can a single height meter produce holes of arbitrary dimension? | [Annular rooms](spaces/roof_gates.md) · [Constructor](../lab/roof_gates.py) |
| What can a trace certify about changing windings? | [Sample arithmetic](../proofs/RoofGates.lean) · [Rooms](spaces/roof_gates.md#finite-trace-certificates) |
| Can the topology recover every post height? | [Integral persistence](spaces/roof_persistence.md) · [Inverse constructor](../lab/roof_persistence.py) |
| What is the exact solution count between tower sizes? | [Integer budget theorem](spaces/tower_prior.md) · [Rational certificate](spaces/tower_prior.md#reproducible-certificate) |
| How far do four orders on flags reduce the cost? | [Eleven travel limits](universal/universal_layers.md) · [Constructor](../lab/universal_layers.py) |
| How few stages and readings force torsion? | [Three rows](spaces/third_row.md) · [Checker](../lab/third_row.py) |
| Which edge signatures can give order four? | [Circuit reduction](spaces/third_row.md#excluding-order-four-below-the-claimed-counts) · [Lean](../proofs/TorsionCircuit.lean) |
| Which counts survive the order-four inequalities? | [Core and band](spaces/third_row.md#excluding-order-four-below-the-claimed-counts) · [Lean](../proofs/TorsionCounts.lean) |
| Can adding roof levels isolate one finite sphere? | [Nested planar levels](spaces/roof_forests.md) · [Grid example](spaces/roof_gates.md) |
| How can two switches change the order of one loop? | [Four settings](spaces/third_row.md#one-loop-with-four-different-orders) · [Constructor](../lab/turn_orders.py) |
| How many switches must keep every product at order two? | [Coloring law and decision boundary](spaces/loop_panel.md) · [Compiler](../lab/loop_panel.py) |
| Which short equations are decidable? | [Identities and commutators](spaces/loop_panel.md#a-length-threshold-for-one-setting) · [Lean](../proofs/ShortWords.lean) |
| Why do exceptional edge relations propagate? | [Sparse circuits](spaces/third_row.md#the-few-exceptional-edges) · [Lean](../proofs/TorsionVertex.lean) |
| Can every finite presentation use fewer readings? | [Nine readings](universal/group_axes.md) · [Constructor](../lab/group_axes.py) |
| Can a loop of order five use just 22 triangles? | [Two disks](spaces/order_five.md) · [Constructor](../lab/order_five.py) |
| What does equality force in the order-five proof? | [Signed circuits](spaces/order_five.md#a-lower-bound-from-two-integer-circulations) · [Lean](../proofs/FifthFlow.lean) |
| Why can one lap cost more than three? | [Last Domino](puzzles/loop_game.md) · [Route checker](../lab/loop_game.py) |
| Which puzzles can share a set of weights? | [Mixed trades](spaces/row_trades.md) · [Exact solver](../lab/row_trades.py) |
| How few faces can support two independent involutions? | [Two planes](spaces/double_plane.md) · [Literature discrepancy](spaces/double_plane.md#a-discrepancy-worth-checking) |
| How many additive rows do projective planes need? | [A six-row minimum and a two-switch cup product experiment](spaces/plane_min.md) |
| Can identical timing hide more than four scores? | [Three trades give all seven ranks on ten labels](spaces/ten_trades.md) |
| Can a bounded search cover arbitrarily large complexes? | [Branch flows](boards/branch_flows.md) · [Triangulator](../lab/branch_flows.py) |
| What does a first win on lap 257 cost? | [Sharp cactus bounds and a fifteen-lap trap](travel/thread_bound.md) |
| What geometry is forced by exact order five? | [The two-disk characterization](spaces/order_five.md#every-minimum-support-has-the-same-two-disks-after-cutting) |
| Can one fixed housing serve all group diagrams? | [Universal panel](universal/universal_panel.md) · [Lean](../proofs/UniversalPanel.lean) · [Compiler](../lab/universal_panel.py) |
| Can the short-word decision boundary use one fixed housing? | [Three distinct letters](spaces/loop_panel.md#one-fixed-housing-and-three-distinct-letters-per-equation) |
| Can the two order-five triangles share an edge? | [Cone argument](spaces/order_five.md#every-minimum-support-has-the-same-two-disks-after-cutting) · [Lean](../proofs/FifthPatch.lean) |
| Can one finite test reject every bad panel placement? | [Universal masks](universal/universal_panel.md#one-test-for-all-placements) · [Lean](../proofs/PanelRanks.lean) |
| What is the smallest support for seven laps? | [Three disks](spaces/order_seven.md) · [Hand proof](spaces/seven_bounds.md) |
| Can a fixed panel keep old loops forever? | [Computable finite groups](words/fixed_v.md) · [Lean](../proofs/CosetRefinement.lean) |
| How many scans turn every finite-state rule into a loop? | [Four are necessary and sufficient](words/run_marker.md) · [Compiler](../lab/run_marker.py) |
| How much period can one small command hide? | [Sharp bounds and Hanoi](words/v_periods.md) |
| Can one brick land three ways on one script? | [Three Landings](puzzles/hand_motion.md) · [Solver](../lab/hand_motion.py) |
| Can the universal panel also carry sphere classes and loop actions? | [Groups with modules](universal/next_panel.md) · [Orbit theorem](universal/next_panel.md#one-sphere-and-a-freely-generated-list-of-probes) |
| Can the same lap count through a sequence of orders? | [One dial and a sphere](spaces/loop_dial.md) · [Compiler](../lab/loop_dial.py) |
| How many stages to dial every consecutive order? | [A sharp cube root bound for the numerical menu](spaces/cube_dial.md) |
| Does arbitrary score precision remove the permutation cost? | [The square root bound still holds](spaces/cube_dial.md#arbitrarily-fine-margins) |
| Can a loop count every successful branch? | [Linear ambiguity criterion](words/run_fork.md) · [Compiler](../lab/run_fork.py) |
| Can a short table encode exponentially many accepting runs? | [Four scans and a uniform chain counter](words/trace_runs.md) |
| How many passes verify unbounded nesting? | [Two passes for a stack](words/run_stack.md) · [Compiler](../lab/run_stack.py) |
| Can four counters separate every pass count through four? | [The four tests](words/pass_steps.md) · [Lean](../proofs/FourSlots.lean) |
| When are five counters unavoidable? | [Four scans and finite groups](words/finite_scans.md) |
| Which wins force others under two opposite scans? | [The rectangle condition](words/opposite.md) · [Lean](../proofs/OppositeScans.lean) |
| How far do four passes go in a fixed presentation? | [All enumerable languages](words/run_universal.md) · [Equations between outputs](words/run_universal.md#all-equations-between-probes) |
| How many slots reproduce a rule up to a move limit? | [Exact single-goal cost](boards/delay_slots.md) · [Compiler](../lab/delay_slots.py) |
| Does duplicated input make every enumerable rule testable in two scans? | [Payload length and direction](words/opposite.md#how-much-extra-input-buys-two-opposite-scans) |
| Can each outcome color achieve its own minimum at once? | [Finite memory prices](boards/delay_colors.md) · [Compiler](../lab/delay_colors.py) |
| Can two differently hinged sweeps draw any target? | [Notched Quilt](puzzles/hand_probe.md) · [Solver](../lab/hand_probe.py) |
| Which counts can three scans accept? | [Missing triangles and seven-cycles](words/three_scans.md) · [Search](../lab/test_seven_cycles.py) |
| Can two fixed loops give independent failures of infinite order? | [Power equality](words/free_powers.md) |
| Which parts of the missing triangle proof are formal? | [Scope](words/free_powers.md#what-lean-verifies) · [Lean](../proofs/TriangleWords.lean) |
| When can a pair of involutions reproduce all output equations? | [Exact criterion](words/run_universal.md#formal-scope) · [Lean](../proofs/ProbeInversion.lean) |
| Can central outputs encode any binary vector labels? | [Formal scope](words/run_universal.md#formal-scope) · [Lean](../proofs/CentralPairs.lean) |
| Can you wind two five-peg rims around one shared center? | [Hub and Rim](puzzles/hand_thread.md) · [Solver](../lab/hand_thread.py) |
| Which equations can two loops realize at sparse lengths? | [Substitution theorem](words/power_relations.md) · [One repeated instruction](words/power_conjugates.md) |
| How much memory do self-inverse commands need? | [Six slots and a coin](boards/flip_colors.md) · [Compiler](../lab/flip_colors.py) |
| Which color rules force the most reversible slots? | [Sharp bound and binary maximizers](boards/slot_peak.md) · [Generator](../lab/slot_peak.py) |
| Can a short path certify the most expensive device? | [All colors](boards/slot_peak.md#every-maximizer-with-more-colors) · [Path checker](../lab/slot_peak.py) |
| Can every based word be decidable while moving the seam is universal? | [Free homotopy and computable power tests](words/power_decide.md) |
| How do path swaps give one common conjugator? | [Formal hypotheses](words/power_decide.md#formal-scope) · [Lean](../proofs/OrbitConjugacy.lean) |
| Can several signed loops share one moving start? | [Word puzzle and proof](words/power_words.md) · [Compiler](../lab/power_words.py) |
| Does the binary border test preserve every off-path word? | [Scope](boards/slot_peak.md#evidence-and-limits) · [Lean](../proofs/PeakPath.lean) |
| Do all two-outcome tests fit solvable groups? | [Six-address obstruction](words/power_barrier.md) · [Finite criterion](words/power_barrier.md#a-complete-test-for-metabelian-realizations) |
| What exactly is Sidon necessary for? | [Weight criterion and counter action](words/power_conjugates.md#formal-scope) · [Lean](../proofs/PowerWeights.lean) |
| Can every distinct reduced history need its own slot? | [Full tables](boards/flip_peak.md) · [Constructor](../lab/flip_peak.py) |
| Can two swaps rescue a sharing plan if any one pair is skipped? | [Eight Cups](puzzles/hand_spokes.md) · [Solver](../lab/hand_spokes.py) |
| What does a spare open lid save? | [Two Clips](puzzles/hand_echo.md) · [Solver](../lab/hand_echo.py) |
| Can a ratchet cost nothing? | [Crown Key](puzzles/hand_switch.md) · [Solver](../lab/hand_switch.py) |
| How long until a photograph matches again? | [Half Turn](puzzles/hand_shuttle.md) · [Solver](../lab/hand_shuttle.py) |
| Which bounded moves untangle the whole hard braid family? | [Sharp window threshold](words/braid_window.md) · [Checks](../lab/test_braid_window.py) |
| What does a temporary bend buy? | [One Bight and the exact crossing costs](puzzles/hand_bight.md) |
| How many extra crossings free a band braid? | [Window size versus crossing cost](words/band_loops.md) |
| Can a movable cut lower the peak? | [Two extra crossings versus at least four](words/band_peak.md) |
| What if the bands have different widths? | [Exact fixed-cut peak and incompatible prices](words/band_locked.md) |
| Can wider strip moves eliminate extra crossings? | [Exact prices for every window width](words/band_width.md) |
| Does the window obstruction survive odd twists? | [Sharp windows and exact elementary traffic for both parities](words/clasp_power.md) |
| Can three passes output every even permutation of five objects? | [110 counters](words/power_simple.md) · [Lookup](../lab/power_simple.py) |
| Which finite tables can share a single run length per request? | [Synchronizing rotation groups and arbitrary abelian tables](words/pass_gap.md) |
| Does every finite group have a table with one run length per request? | [A written proof by a complex of squares](words/every_group.md) · [Two quaternion groups on 264 slots](words/two_quaternions.md) · [Two exchanged rows](words/swapped_blocks.md) |
| How long can a single run cycle through an entire answer group? | [Sharp bound and every optimum](words/power_single.md) · [Checks](../lab/test_power_single.py) |
| Can two moves read any finite permutation table and clear every other slot? | [Square grid](words/power_tape.md) · [Compiler](../lab/power_tape.py) |
| How short a cyclic line can read arbitrary permutations? | [Interference criterion](words/power_line.md) · [Constructor](../lab/power_line.py) |
| Can repeated power queries run for ever without drifting? | [Periodic lookup](words/power_period.md) · [Checks](../lab/test_power_period.py) |
| Is the universal finite table theorem verified in Lean? | [Both schedules](words/power_period.md#what-lean-proves) · [Joint proof](../proofs/TapeReadout.lean) |
| What groups can be the entire range of a fixed power formula? | [Exact range](words/power_range.md) · [Prescribed lists](words/power_range.md#when-the-output-list-is-prescribed) |
| Can we prescribe which outsiders all finite tests miss? | [Closure and balanced clocks](words/range_clock.md) · [Checks](../lab/test_range_clock.py) |
| How many repetitions are necessary if every move generates a finite p-group together? | [Sharp prime theorem](words/power_prime.md) |
| Can we minimize slots for a specified prime-power period? | [Sharp bound](words/prime_slots.md) · [Replay](../lab/test_power_prime.py) |
| When does a physical route preserve an abstract optimum? | [Lifting with Lean](background/lifting.md) · [Base theorems](../Puzzle.lean) |
| Which claims has a computer checked? | [Every Lean file and where it stops](../audit/lean_coverage.md) · [One verdict for each file](../audit/lean_audit.md) |

## Toward one universal theorem

The [index](../INDEX.md) states the goal, what is proved and what is missing. These notes carry the arguments. A review records a second reading of the note beside it.

| Question | Notes |
| --- | --- |
| Can every puzzle become a physical object? Start here | [Any puzzle as a box of sliding parts](universal/puzzles.md) |
| Which few parts make every puzzle, and which kinds of puzzle does nobody seem to have made? | [The raw parts of all puzzles](universal/puzzle_space.md) · Combinations no known puzzle uses: [first half, unfinished](puzzles/unused_combinations_1.md), [second half](puzzles/unused_combinations_2.md), [whole table](puzzles/unused_combinations_3.md) |
| Does smooth sliding add ways around? | [Smooth sliding has the loops of whole steps](universal/smooth_loops.md) |
| Which universal results are only partly done? | [Unfinished work](universal/in_progress.md) |
| Which properties can a machine keep? | [Levels](universal/levels.md) |
| Can any checkable rule become a small machine? | [Compact compiler](universal/compact_compiler.md) · [Prior work](universal/compact_machine_prior.md) |
| Do sliding rods keep loops and different ways of solving? | [Plate and rod paths](universal/plate_paths.md) · [Lean proof for fixed endpoints](../proofs/PlatePaths.lean) · [Sharp gap bound](universal/plate_paths.md#a-sharp-bound-for-trimming-boxes) |
| What if every plate and rod can rotate freely? | [Assembled poses and small gaps](universal/plate_turns.md) · [An explicit bound against shortcuts](universal/plate_turn_bounds.md) · [An end-for-end assembly](universal/plate_turns.md#a-rod-installed-end-for-end) · [A tilt that erases a loop](universal/plate_turns.md#why-the-gap-must-depend-on-the-design) |
| How do I turn a finite simplicial complex into that box? | [Switches for faces and a count of the moving parts](universal/plate_turns.md#building-a-prescribed-space) |
| Can one box make every puzzle when only one part is exchanged? | [Two loose parts](universal/two_keys.md) |
| Can one bag of standard parts build every puzzle? | [One bag of parts](universal/parts_bag.md) |
| What does the universal theorem for puzzles still lack? | [Missing pieces and how far along it is](universal/subtheorems.md) · [Earlier work on the machine theorems](universal/universal_puzzle_prior.md) · [Clique box check](../lab/clique_box_check.py) |
| Can one loose bar and a punched card play any list of rules? | [One bar and a punched card](universal/punched_card.md), [second reading](universal/punched_card_review.md) |
| Can every puzzle lie flat in one layer? | [One flat layer is enough](universal/flat_puzzles.md) |
| Can one machine keep rules, solutions, prices and departure together? | [One machine](universal/one_machine.md) |
| How many readings does an exact price need? | [One dial and two](universal/one_dial.md) · [Review](universal/one_dial_review.md) |
| When does one command work from every hidden pose? | [Tracking fibers](universal/tracking_fibers.md) · [Hidden starts in finite machines](universal/hidden_start_games.md) |
| Can strategies survive hidden parts? | [Hidden parts](universal/hidden_parts.md) · [Review](universal/hidden_parts_review.md) |
| How many travel meters reach every solution space? | [No fixed number](universal/travel_meters.md) · [Review](universal/travel_meters_review.md) · [At minimum travel](universal/exact_travel.md) |
| Which targets allow departure on time from every pose? | [Criterion](universal/departure_criterion.md) · [Review](universal/departure_criterion_review.md) · [Review of the first half](universal/departure_criterion_section2_review.md) · [Limits](universal/departure_limits.md) |
| Can loose parts keep exact distance budgets? | [Windowed meter](universal/loose_distance.md) · [Review](universal/loose_distance_review.md) · [Where the plain recipe fails](universal/loose_recipe.md) |
| How many loose bodies can hold a given shape? | [Review of the one body proof](universal/one_body_review.md) · [Four movers](universal/fewer_selectors.md) |
| Which steps do all these results share? | [Shared steps](universal/shared_steps.md) · [Prior work](universal/unified_prior.md) |

## Decisions and evidence

| Question | Read first |
|---|---|
| What defines a puzzle? What can change safely? | [Model contract and taxonomy](background/model_contract.md) |
| How do we find different behaviors, prune copies or measure choice? | [Search design](background/search_design.md) |
| Has this been done before? | [Precedents by mechanism](background/precedents.md) |
| Where did two approaches agree or fail? | [Independent checks](background/independent_checks.md) |
| Which conclusions survive a change of medium? | [Embodiments](background/embodiments.md) |
| How should printable parts be constructed and shared? | [Slot construction](background/slot_construction.md) · [Export profile](background/export_contract.md) · [Earlier proposal](background/offline_draft.md) · [Shared API](../maker/CONTRACT.md) |

## Research by question

| Question | Mathematical tools and related work |
|---|---|
| How hard is the problem as it grows? | [Complexity](background/complexity.md) · [Logic and constraints](background/logic.md) · [Verification](background/verification.md) |
| Which pieces fit, reconfigure or fold? | [Packing](background/packing.md) · [Reconfiguration](background/reconfiguration.md) · [Folding](background/folding.md) |
| Which motions are possible? | [Motion](background/motion.md) · [Planning](background/planning.md) · [Physical effects](background/physics.md) |
| Which invariants and replacements are valid? | [Algebra](background/algebra.md) · [Topology](background/topology.md) · [Replacement](background/replacement.md) |
| What can a player infer and force? | [Information](background/information.md) · [Control](background/control.md) · [Games](background/games.md) |
| How do we discover and test new designs? | [Synthesis](background/synthesis.md) · [Human difficulty](background/human.md) |

## What makes a puzzle fun

| Question | Notes |
| --- | --- |
| What does this area hold, and what is still missing? Start here | [Fun and good difficulty](fun/fun_overview.md) · [Twelve rules for designers](../guides/fun_and_difficulty.md) |
| Which numbers can a solver compute? | [Ten measures](fun/measures.md) · [Players with short memories](fun/people_like_solvers.md) · [Easy, medium and hard from one design](fun/difficulty_levels.md) |
| Why do people go on, and why do they stop? | [Insight, getting stuck and breaks](fun/solving_and_quitting.md) |
| What do designers and buyers say? | [Designers and prizes](fun/what_designers_say.md) · [Shop reviews and sales](fun/what_buyers_say.md) |

## Physical fit and movement

| Topic | Read first |
|---|---|
| False Twin, polycubes, disassembly, rotational lock | [Packing and contact proof](puzzles/false_twin.md) · [Clearance bound](puzzles/cage_tolerance.md) |
| Ferry, fitting then sliding | [16 slides](puzzles/ferry.md) · [Repeated lifts](puzzles/ferry_relay.md) · [Flip parity](puzzles/two_cells.md) |
| Breakwater, dominoes, posts, continuous escape | [Construction and dynamics](puzzles/breakwater.md) · [Escape test and counts](puzzles/barrier_census.md) |
| Relay and Switchback, wires and gate parity | [Contact proof](puzzles/wire_projection.md) · [Original theory](../THEORY.md) |
| Knots, winding, cancellation and revisiting a pose | [Tangles](words/tangles.md) · [Original knot experiments](../knots.json) |
| Gear trains, blocked twists, selectors | [Rotations](background/rotations.md) |
| Hidden controls, locks, gravity, strategy | [Hidden state](background/hidden_state.md) |

## Synchronized tracks

| Topic | Read first |
|---|---|
| Why is escape possible? How long can it take? | [Height bounds](travel/height_bounds.md) |
| Six exhaustive populations, removal tests | [Track census](tracks/track_census.md) |
| Why 57, 75, 91 and 135 crossings on one mechanism? | [Interaction search](tracks/interaction_search.md) |
| How can light identify a detour? | [Crescent masks](tracks/crescent.md) |
| Can the pin skip a step? How can I read winding physically? | [Dial transfer](tracks/dial_transfer.md) |

Search results apply to the specified populations and costs. Ideal geometry, physical test results and historical originality are separate claims.
