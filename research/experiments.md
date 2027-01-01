# Experiments with changing solution spaces

These are research puzzles. Each paper gives the rules, the proof or computation, and the physical assumptions. For a quick hands-on trial, use the first three rows. Each can be played with household materials. The guided mechanisms below are theoretical designs. None of these experiments reports a successful print or a user trial.

## Try a puzzle

| What you need | Challenge | Where to check the answer |
|---|---|---|
| Six paper tiles | Rearrange 12A3BC into 13B2AC under the two window rules. One change makes the task impossible. | [Two windows](mission_search.md) · [Discovery algorithm](../lab/mission_search.py) <!-- claims mission_search mission_min --> |
| Nine paper squares with off-center notches | Flip lines of tiles about two axes to half-turn just the diagonal. There are 16 shortest scripts. | [Notched Quilt](hand_probe.md) · [Pose search](../lab/test_hand_probe.py) <!-- claims hand_probe quilt_rank quilt_cover --> |
| A marked 1 × 2 × 3 brick and squared paper | Tip one brick by the same 16 directions from three starts. Only one of 48 shortest scripts fits the mat. | [Three Landings](hand_motion.md) · [Check the corners](../lab/test_hand_motion.py) <!-- claims hand_motion hand_mat hand_dihedral --> |
| A die, squared paper and four counters | Visit each lower lane and restore the orientation. Swapping two forks changes 48 rolls to 80. | [Rolling missions](rolling_mission.md) · [Tests](../lab/test_rolling_mission.py) <!-- claims rolling_mission rolling_windows --> |
| Ten reversible cards and six piles of counters | Change the exposed triples while keeping the vacancies together. Try the short version before the 90-move rail. | [Three Empty Seats](incidence_assembly.md) · [Census](../lab/test_incidence_assembly.py) <!-- claims incidence incidence_search --> |
| Seven markers and a keeper | Secretly choose one of seven boards. First use independent probes. Then play without resets and price every refusal. | [Seven boards](face_twin_census.md) · [The Fifth Question](active_probe.md) <!-- claims face_twin face_twin_census active_probe --> |
| Six numbered tiles and a gate tile G | Delay G by one place while every intermediate order still solves the gate puzzle. | [One swap versus four](face_reroute.md) · [Checks](../lab/test_face_reroute.py) <!-- claims face_reroute face_reroute_dist --> |
| Six marked sectors and a crown | Work out how one changed contact can double the effort to move the crown, then study the wedge geometry. | [Crown Relay](solid_mission.md) · [Checks](../lab/test_solid_mission.py) <!-- claims solid_mission solid_gap --> |
| Eight cups and 32 beans | [Eight Cups](hand_spokes.md) has two optimal repairs. Repair a sharing schedule so every single skipped pair still leaves four beans in each cup. | [Solver](../lab/hand_spokes.py) · [Tests](../lab/test_hand_spokes.py) <!-- claims hand_spokes spoke_layers spoke_faults --> |
| Eight washers and a pivoting key | [Crown Key](hand_switch.md) needs 22 actions or 29 with one silent omission. | [Solver](../lab/hand_switch.py) · [Tests](../lab/test_hand_switch.py) <!-- claims hand_switch switch_turns switch_catalan switch_undo --> |
| Twelve coins and two clips | [Half Turn](hand_shuttle.md) restores two watched faces in at most 16 feeds, but a third watch can cost 23. | [Solver](../lab/hand_shuttle.py) · [Tests](../lab/test_hand_shuttle.py) <!-- claims hand_shuttle shuttle_design --> |
| Four cords behind a movable window | [How long a strip must you replace?](braid_window.md) A proposed answer to Vernitski's fourth question. | [Window checks](../lab/test_braid_window.py) · [Lean](../proofs/BlockOrder.lean) <!-- claims braid_window braid_inventory braid_formal --> |
| Can one extra bend always free both twists? | [One Bight](hand_bight.md) gives simultaneous minima for all four operations. | [Replay](../lab/hand_bight.py) · [Checks](../lab/test_hand_bight.py) <!-- claims hand_bight bight_projection --> |
| How many extra crossings free the bands? | [One pair at width twice the band size](band_loops.md) for bands of size at least two. | [Replay detours](../lab/test_band_loops.py) <!-- claims band_loops band_elementary --> |
| What does a movable cut save? | [One trip around the circle](band_peak.md) reduces the elementary peak to two. | [Replay](../lab/test_band_peak.py) <!-- claims band_peak band_cyclic --> |
| Can the penalty for fixing the ends grow arbitrarily? | [Twice the smallest band width](band_locked.md) and conflicting optima. | [Unequal bands](../lab/test_band_locked.py) <!-- claims band_locked band_prices --> |
| Can wider strip moves eliminate extra crossings? | [Exact prices for every window width](band_width.md) | [Tests](../lab/test_band_width.py) <!-- claims band_width --> |
| Does the window obstruction survive odd twists? | [Sharp windows and exact elementary traffic for both parities](clasp_power.md) | [Replay checks](../lab/test_clasp_power.py) <!-- claims clasp_power --> |
| How does the first lost crossing constrain cost? | [Formal lower bounds for two lists](band_locked.md#lean-coverage-of-the-lower-bounds) | [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/BandBarrier.lean) <!-- claims band_barrier --> |
| Four boxes, five stones and two clips | [Two Clips](hand_echo.md) needs ten visits. A third clip saves two. | [Solver](../lab/hand_echo.py) · [Tests](../lab/test_hand_echo.py) <!-- claims hand_echo echo_count echo_price echo_table --> |
| Six pencils, a thread and modeling clay | [Hub and Rim](hand_thread.md) costs 14 turns for one pentagon and 24 for two. [Two passes](hand_thread.md#two-scans-of-the-survivors) trade extra cords for fewer turns. | [Solver](../lab/hand_thread.py) · [Tests](../lab/test_hand_thread.py) <!-- claims hand_thread thread_weight thread_scans --> |
| A word on paper or the ideal six-peg model | Cross out the withdrawn pegs and cancel inverse letters. How can three missions of 960 orders each have different strategy groups? | [Winding missions](rope_station.md) · [Checks](../lab/test_rope_station.py) <!-- claims rope_station rope_twins --> |
| Twelve cords with tagged ends | Keep [One Necklace](weave_puzzle.md) closed while exchanging the two target seams. Try the blocked twin. | [Checks](../lab/test_weave_puzzle.py) <!-- claims weave_puzzle weave_price weave_hard --> |
| Four counters and two washers | Keep [Night Line](hand_trial.md) connected while moving the last signal. Try for 30 clicks with one key and 20 with two. | [Tests](../lab/test_hand_trial.py) <!-- claims night_line night_keys --> |
| How fast does the two-key puzzle grow? | [An exact recurrence and a six-lock challenge](night_law.md) | [Tests](../lab/test_night_law.py) <!-- claims night_law --> |
| What changes with three or more keys? | [A growth law for every key count and a six-row price puzzle](night_three.md) | [Tests](../lab/test_night_three.py) <!-- claims night_three --> |
| How many shortest scripts fit a Night Line board? | [A counting recurrence and the optimal washer supply](night_count.md) | [Tests](../lab/test_night_count.py) <!-- claims night_count --> |
| How large an edit separates two shortest scripts? | [An exponential jump at three washers](night_frame.md) | [Tests](../lab/test_night_frame.py) <!-- claims night_frame --> |
| Nine erasable dominoes and a spare | Clear three laps under triangle exchanges in [Last Domino](loop_game.md). Try to score 19 plays. | [Tests](../lab/test_loop_game.py) <!-- claims last_domino domino_gap --> |

## Find a model or a counterexample

| Design goal | First result to read | Experiment |
|---|---|---|
| Count solutions while hiding a structural change | [Gate and rings](face_gate.md) · [Sharp timing theorem](face_trade.md) | [Generator](../lab/face_gate.py) · [Known trade bounds](face_trade_prior.md) <!-- claims face_gate face_gate_test face_trade face_trade_test face_trade_prior face_twofold --> |
| Understand the difference between positions and paths | [Equal-weight slice](face_path_space.md) · [Torus of shortest plays](face_length.md) | [Contact tests](../lab/test_face_length.py) <!-- claims face_path face_length face_length_test --> |
| Give each station pair a distinct type of solution | [Simultaneous realization](face_atlas.md) · [Limits](face_atlas_limits.md) | [Generator](../lab/face_atlas.py) · [Three-station twins](face_three.md) <!-- claims face_atlas face_atlas_test face_atlas_limits face_three face_three_test --> |
| Preserve every pairwise mission while changing the whole puzzle | [Winding numbers](atlas_cover.md) · [Surface bounds and prior work](atlas_prior.md) | [Generator](../lab/winding.py) · [Integer checks](../lab/test_winding.py) <!-- claims atlas_cover atlas_winding atlas_torsion atlas_prior atlas_bounds --> |
| How many stations realize higher sphere products? | [Exact costs for products and projective spaces](station_gap.md) | [Tests](../lab/test_station_gap.py) <!-- claims station_gap --> |
| Move all internal checks automatically | [Seven handles](face_mechanism.md) · [Fewer levers](lever_prior.md) | [Pose calculator](../lab/face_levers.py) · [What clearance changes](guided_robustness.md) <!-- claims face_mechanism face_mean_length lever_pairs lever_universal lever_slack lever_tie --> |
| Change the winning routes by repricing travel | [Route theorem and common landings](universal_realization.md) | [576 weighted comparisons](../lab/test_universal_realization.py) <!-- claims universal_routes universal_cuts universal_dock universal_prices --> |

## What must a station remember?

Pick the rule that sounds like the mechanism. A point dock lets any incoming play continue with any compatible departure. On a dial two arrivals can look the same while permitting different next moves. A free adjustment and a paid adjustment can produce different families of solutions on the same joint.

| What to try | Prediction under the stated rules | Paper and check |
|---|---|---|
| On seven cards mark holes in a three-by-three grid, then flip the second card | Two given cards force the other five. Nine positions are necessary. | [Mirror light](memory_search.md) · [Find a deck](../lab/memory_search.py) <!-- claims mirror_light mirror_decks --> |
| Wire two switch plates for 13 accepted crossings | Either bank alone needs three junctions. Together they need seven. | [The Seventh Junction](memory_cuts.md) · [Census](../lab/test_memory_cuts.py) <!-- claims memory_cuts memory_five rail_budget --> |
| Guess four hidden partners while pivoting at each landing | Seven adaptive probes or nine on a preset walk. A known block can help. | [Shuttle](dock_probe.md) · [Optimal traces](../lab/test_dock_probe.py) <!-- claims dock_probe --> |
| How much can adaptive motion save with five marks? | [Optimal adaptive and preset costs for five marks](reader_bound.md) | [Layout tests](../lab/test_reader_bound.py) <!-- claims reader_bound --> |
| Which comb identifies the most settings? | [Optimal gaps with no span cap](comb_order.md) | [Tests](../lab/test_comb_order.py) <!-- claims comb_order --> |
| Place twelve counters on a triangular design | Every pair of timings agrees across two gates. A marking test separates them. | [Pinched Gate](pinched_gate.md) · [All 76 designs](../lab/test_pinched_gate.py) <!-- claims pinched_gate pinched_census --> |
| Change the budget on a twenty-seat ring | At eight, ten and twelve strokes the referee needs five, three and five bits. | [Missing wedges](assembly_memory.md) · [Repair tests](../lab/test_assembly_memory.py) <!-- claims assembly_memory assembly_open --> |
| Try winding around two posts before hitting a payout stop | Two histories with equal payout and zero net winds need four probes in the first challenge. | [Hidden winding](rope_memory.md) · [Checks](../lab/test_rope_memory.py) <!-- claims rope_memory rope_probe --> |
| Turn the hands of a geared puzzle one at a time | One coordinated sweep can take 31 single-hand strokes. A coarse grid misses conflicts. | [Hidden revolution](rotor_interface.md) · [Tests](../lab/test_rotor_interface.py) <!-- claims rotor_interface rotor_sample rotor_strokes rotor_optima --> |
| Keep three dials set while transferring a marker through three sleeves | Reversing a driver changes seven families to nine. Omitting any sleeve hides the difference. | [Seven or Nine](interface_play.md) · [Checks](../lab/test_interface_play.py) <!-- claims interface_play interface_band --> |
| Route a captive cube under a planar display | Different depth histories can have an identical visible trace, including timing. | [Mechanical router](mechanical_router.md) · [Clearance tests](../lab/test_mechanical_router.py) <!-- claims mechanical_router router_slack --> |

## Which conclusion is proved?

| Modeling question | Result and assumptions | How to verify |
|---|---|---|
| Can I multiply two solution counts? | [Exact splitting](../proofs/Docking.lean) for positive edge prices and one selected state per shortest word. [Membership](../proofs/StationMemory.lean) separates chosen and deterministic arrival. | [Lean checker](../lab/check_station.py) <!-- claims dock_words station_memory --> |
| Can I merge actual landing points? | [Station lower bound](dock_rank.md) and [several stops](dock_separator.md). The [Lean argument](../proofs/DockRank.lean) assumes the products on winning ties. | [Board builder](../lab/dock_rank.py) · [Tests](../lab/test_dock_rank.py) <!-- claims dock_rank dock_separator dock_algebra dock_ring --> |
| Can I watch more controls to infer the number of poses? | [Any observation order](gate_transport.md) can hide the distinction even with matching integral homology. [Lean](../proofs/GateTransport.lean) checks the tagged record matching. | [Generator](../lab/gate_transport.py) · [Cochain tests](../lab/test_gate_transport.py) <!-- claims gate_transport gate_records --> |
| What if a landing retains a continuous setting? | [Station theorem](universal_interfaces.md) distinguishes strict matching, free motion, and paid adjustment. A single paid slider realizes every finite table of nonempty finite simplicial motion types. | [Dial comparison](interface_prior.md) · [Strict realization](universal_interfaces.md#realizing-strict-matching-by-positive-travel) <!-- claims universal_interfaces universal_free universal_erase universal_slider universal_strict dial_matching dial_transfer --> |
| How much extra motion destroys the intended family? | [Exact slack interval](slider_persistence.md) for the canonical slider family, even on paths with reversals. Other families can survive. | [Rational tests](../lab/test_slider_persistence.py) · [Finite recovery in Lean](../proofs/SliderRecovery.lean) <!-- claims slider_persistence slider_budget slider_lean --> |
| Can I program several overlapping lifetimes at once? | [One slider with overlapping families](slider_stack.md) gives two different contraction budgets for loops at the same reading. | [Compiler](../lab/slider_stack.py) · [Tests](../lab/test_slider_stack.py) <!-- claims slider_stack slider_compile --> |

## How many travel limits do we need?

A limit caps one measured cost across all plays. Several handles can contribute to a single cost. The number of limits counts independent settings on the same mechanism.

| Question | Result | Reproduce |
|---|---|---|
| Can adding one solution make the specification simpler? | [Twelve settings](axis_gap.md) need three limits. Adding the same reference choice everywhere reduces the minimum to two. | [Generator](../lab/fork_gap.py) · [Order search](../lab/test_fork_gap.py) · [Lean](../proofs/ForkGap.lean) <!-- claims axis_gap fork_test fork_lean --> |
| When does the third limit first become necessary? | [Every chain length](partial_forks.md) is covered. Leaving even one of the six increases direct keeps two limits sufficient. | [3,899 support cases](../lab/test_partial_forks.py) <!-- claims partial_forks partial_census --> |
| Which extra comparisons are safe? | [Unmarked diagrams](bare_diagrams.md) characterizes the worst case with a compatible reference solution. | [Six-stage census](../lab/test_bare_diagrams.py) <!-- claims bare_diagrams bare_search --> |
| Which settings make named solutions merge? | [Four counters](resource_dimension.md) need three limits for all six comparisons and two for every proper subset. | [Solver](../lab/merge_prices.py) · [Lean](../proofs/ResourceDimension.lean) <!-- claims resource_dimension resource_sharp resource_search --> |
| Can I prescribe how solution spaces connect? | [Priced gates](filtration.md) realize commuting finite simplicial diagrams up to natural homotopy equivalences. Two circles can have matching counts and different winding. | [Compiler](../lab/filtration.py) · [Lean](../proofs/FilteredDiagram.lean) · [Error bounds](gate_margins.md) <!-- claims filtration filtration_square filtration_laps filtered_lean gate_margins --> |
| Can reversals hide extra solutions? | [One chamber](universal_sublevels.md) has a deformation respecting every budget under a price condition. [Changing the height profile](sublevel_prior.md) can introduce winding. | [Trace tests](../lab/test_universal_sublevels.py) · [Finite bounds in Lean](../proofs/PeakRecovery.lean) <!-- claims universal_sublevels universal_peak universal_peak_test peak_lean sublevel_winding --> |
| Does the flat-profile deformation survive the endpoint? | [A closed bound and the exact price of a compatible control](price_flat.md) | [Tests](../lab/test_price_flat.py) <!-- claims price_flat price_apex price_words --> |
| Does the slider account for all solutions? | [One exit](slider_escape.md) gives the full homotopy type below three additional travel units. Parallel lanes add components indefinitely. | [Checks](../lab/test_slider_escape.py) <!-- claims slider_escape slider_parallel --> |
| Do arbitrary linear maps need fewer limits? | [Component maps](fork_prior.md) require three limits for a game that linear maps alone can realize in two. | [Proof over every field](fork_prior.md#what-linear-extensions-of-the-maps-can-lose) <!-- claims fork_prior fork_linear --> |
| What parts suffice in the fork game? | [Three Sills](fork_mechanism.md) uses one sideways slide and two or three lifts. A finite test decides whether a component diagram fits this design. | [Six checks](../lab/test_fork_mechanism.py) <!-- claims fork_mechanism fork_decision fork_safety --> |
| Can we bound the increase across a whole class? | [One extra limit](fork_bound.md) suffices for consecutive ancestor sets. In a plane with incomparable starting stages, three is sharp. | [Proof](../proofs/ForkBound.lean) · [Layout census](../lab/test_fork_bound.py) <!-- claims fork_bound fork_bound_lean fork_layout --> |
| Can two games agree in every integral homology group and map? | [Three exits](fork_twins.md) forces a common fixed label. Even with permutation readings the minimum can differ. | [Integer inverse check](../lab/test_fork_twins.py) <!-- claims fork_twins fork_integral --> |
| Does another plane separate the starting stages? | [Through eight stages](fork_bound.md#can-a-different-plane-keep-the-minima-apart), every order with an interval-preserving plane admits such a layout. | [Census](../lab/test_planar_minima.py) <!-- claims planar_minima --> |
| What does the algebra forget? | [Two readings](fork_square.md) gives identical augmented free group diagrams with different minimum travel limits. | [Check substitutions](../lab/test_fork_square.py) <!-- claims fork_square fork_word --> |
| Does the small-order pattern persist? | [Fifteen settings](forced_minima.md) force six extra arrows on every interval-preserving plane. Three limits still suffice. | [Enumeration](../lab/test_forced_minima.py) <!-- claims forced_minima forced_game --> |
| Can we translate physical gates in both directions? | [Polytope unions](gate_roundtrip.md) convert to pairwise handle rules at unchanged meter readings. The cut prevents extra travel during conversion. | [Polygon and contact tests](../lab/test_poly_gate.py) · [Boxes](../lab/test_box_gate.py) <!-- claims gate_roundtrip box_gate gate_lift --> |
| Is a finite test list sufficient? | [A curved gate](curved_gate.md) admits exact replicas for any finite test list. No finite flat design in this class matches every budget. | [Error checks](../lab/test_curved_gate.py) <!-- claims curved_gate curved_finite curved_rate --> |
| Which settings can we remove? | [Thirteen settings](smaller_minima.md) force the starts into order. Any deletion removes that constraint. Two individual deletions preserve the need for three budgets. | [8,191 subsets](../lab/test_smaller_minima.py) <!-- claims smaller_minima smaller_search --> |
| How small can the forced comparison be? | [A twelve-stage witness and exclusion through nine](pointed_gap.md) | [Tests](../lab/test_pointed_gap.py) <!-- claims pointed_gap --> |
| Can every finite diagram use one shape for all openings? | [Congruent cubes](cube_diagram.md) work in a growing number of control dimensions. | [Round-trip checks](../lab/test_cube_diagram.py) <!-- claims cube_diagram --> |
| How far can we extend the comparison? | [Joint travel allowances](gate_boundary.md) include equality. A one-handle puzzle has three solution components at nine while its replacement has two. | [Replay](gate_boundary.md#the-two-height-puzzle) <!-- claims gate_return gate_heights gate_fiber --> |
| Can we predict the answer at every budget? | [Isolated crossings](return_words.md) reduce to a tree of rooms. Short trials determine every word cost, even after unlimited reversals. | [Direct replay](../lab/test_return_words.py) <!-- claims return_words return_measure return_loss --> |
| What is the exact cost of learning a box gate? | [Five passes](box_readings.md) suffice for four openings. Both query length and quantity have sharp bounds for every size. | [Independent tests](../lab/test_box_readings.py) <!-- claims box_readings box_horizon --> |
| Are equal cubes easier to identify? | [Both bounds persist](box_readings.md#equal-cubes-attain-both-bounds) with every opening a translated unit cube. | [Generate cube pairs](../lab/box_readings.py) <!-- claims box_cubes --> |
| What if a player can move inside a crossing? | [Each reduced word](convex_words.md) determines one contractible component at every budget where it is feasible. | [Solver tests](../lab/test_convex_words.py) <!-- claims convex_words convex_network convex_search --> |
| Do the shortest handle motions win? | [Three Shunts](sliding_returns.md) makes seven travel units necessary at limits 31 and 31, even though six can complete the sequence. | [Tradeoff](sliding_returns.md#a-sharp-tradeoff) <!-- claims sliding_returns shunt_cover shunt_hidden --> |
| Can fewer sliders hide the seventh crossing? | [Seven sliders per game](window_parity.md) give costs 69 and 71, agreeing on all shorter odd words. | [Dimension checks](../lab/test_window_parity.py) <!-- claims window_parity window_chain --> |
| What if crossing labels are hidden? | [Eight-position rings](unmarked_words.md) can agree on every budget. Two larger designs reverse their ranking in handle count when half steps are allowed. | [Tests](../lab/test_unmarked_words.py) <!-- claims unmarked_words hidden_ring ninth_test half_steps --> |
| Can short trials identify a tilted opening? | [Two windows](long_returns.md) can agree through any chosen number of short trials. Six exact birth prices and a count can exclude all finite box mechanisms in the model. | [Tests](../lab/test_long_returns.py) <!-- claims long_returns wall_program wall_heights wall_count --> |
| Can a smaller mechanism reproduce every reading? | [Width of threshold patterns](return_prior.md) gives the exact handle minimum for one meter. For five openings the parity examples require seven and five handles. | [Checks](../lab/test_handle_width.py) <!-- claims return_prior handle_width parity_width --> |
| Do short trials still predict costs with an unknown rail rate? | [Yes for isolated crossings](return_words.md#predicting-without-a-rail-calibration) and [boxes](box_readings.md#unknown-rail-price). A forced backtrack adds information. | [Return proof](../proofs/ReturnWords.lean) · [Box proof](../proofs/BoxReadings.lean) <!-- claims rail_freedom box_unknown return_lean box_lean --> |
| Can separate meters all reach their largest rail prices together? | [Two openings](rail_pairs.md) give an open box with at most the upper corner added. Positive widths can leave one isolated price vector. | [Proof scope](rail_pairs.md#what-lean-checks) <!-- claims rail_pairs rail_joint rail_pair_lean --> |
| What does positive width cost? | [A family with identical readings](positive_width.md) requires two sliders with pins and arbitrarily many without. | [Rebuild both layouts](../lab/test_positive_width.py) <!-- claims positive_width pin_gap --> |
| Which rail prices are compatible with all observations? | [An exact range and a construction](rail_range.md) for each feasible price. Four cube openings are minimal for an interval of nonzero length with a positive lower bound. | [Tests](../lab/test_rail_range.py) <!-- claims rail_range rail_four rail_three rail_solve --> |
| Which price vectors coexist on one mechanism? | [All interior prices and up to two opposite corners](joint_rails.md) in the variable case. A single forced vector is also possible. | [Replay](../lab/test_joint_rails.py) <!-- claims joint_rails joint_support joint_construct --> |
| Can weighted trials predict every budget? | [Convex passages](meter_probes.md) admit exact reconstruction for a fixed polyhedral route, with no uniform bound even for one triangle. | [160 comparison cases](../lab/test_meter_probes.py) <!-- claims meter_probes meter_adapt meter_triangle --> |

## Repeat the crossing experiments

Run the following commands from the root with Python 3.10 or newer. Each prints its result directly. No geometry files or solver packages are needed.

| Experiment | Run | Expected result |
|---|---|---|
| [Can we fit both budgets?](convex_words.md) | `python -B lab/convex_words.py --word 1 2 3 --caps 11 11` | Both meters read 11. |
| [When do two boxes first differ?](box_readings.md) | `python -B lab/box_readings.py 2 --show probes` | Four ties, then 31 versus 27. |
| [What changes with tilt?](long_returns.md) | `python -B lab/long_returns.py --delay 2` | The fifth crossing gives a total of 104/5. Append `--late` for 21. |
| [Can we recover a physical layout?](rail_range.md) | `python -B lab/rail_range.py 11 15 23 25 31 --at 3` | Rail prices in (0, 3] and a layout at three. |
| [Can several meters share one layout?](joint_rails.md) | `python -B lab/test_joint_rails.py` | Five checks, including the two opposite corners. |
| [Can one dial reveal both budgets?](meter_probes.md) | `python -B lab/meter_probes.py 32` | Thirteen readings recover (69, 5) and (7, 7). |

The [return proof](return_words.md#what-lean-checks), [box proof](box_readings.md#evidence) and [two-opening inverse](rail_pairs.md#what-lean-checks) describe the first formal checks. See the separate Lean coverage of [five-label decoding](orbit_formal.md), [folding](two_passages.md#lean-coverage-of-the-folding-argument) and [finite survival](survival_prior.md#lean-coverage). The continuous route classification and full undecidability reductions are mathematical proofs. For two sliders there is a [finite comparison for two polygons](planar_passages.md). The general case with more polygons remains open here.

## Finite tests and their limits

Start with [Offset](half_detent.md) to see how crossing constraints interact. The [eight-slot puzzle](infinite_detents.md) then asks how much information two moving sliders can carry. The [translated simplex](orbit_gate.md) addresses the algorithmic question for explicit designs in higher dimensions.

| Question | Result | Check |
|---|---|---|
| Can a single meter force half steps at an integral gate? | [Offset](half_detent.md) requires 10 with continuous sliders and 11 with whole detents. The ratio can grow arbitrarily with more handles and visits. | [Grid and LP checks](../lab/test_half_detent.py) <!-- claims half_detent detent_gap --> |
| Is there a computable test length for explicit rational polytopes? | [Five simplex openings](orbit_gate.md) already encode a strict acceptance test. Equality on all routes is undecidable even for anonymous counts at integer budgets. | [Independent LP](../lab/test_orbit_gate.py) · [Lean scope](orbit_gate.md#what-lean-checks) <!-- claims orbit_gate orbit_integer orbit_force orbit_check --> |
| Do five translated copies of one simplex admit a general equivalence test? | [A fixed full-dimensional shape](congruent_orbit.md) still encodes the undecidable comparison. | [Constructor and checks](../lab/test_congruent_orbit.py) <!-- claims congruent_orbit congruent_price --> |
| What does the reduction add to prior work? | [Source comparison and signed decoder](orbit_prior.md) reduce the five-opening construction to 114 sliders. | [Decoder checks](orbit_prior.md#why-optimal-visits-copy-the-signal) <!-- claims orbit_prior orbit_binary --> |
| How can we certify all-route equality for coupled sliders? | [Signed walls](signed_gates.md) admit a finite half-grid and a bounded table of arrival differences. | [Rounding proof](../proofs/SignedRounding.lean) · [Comparison proof](../proofs/ResidualTest.lean) <!-- claims signed_gates signed_grid residual_test residual_rank --> |
| Do fixed rational openings admit a universal grid of optimal poses? | [Four trapezoids](poly_words.md) multiply the needed denominator by sixteen per lap at slope one half. | [LP tests](../lab/test_poly_words.py) <!-- claims poly_words poly_denominator --> |
| How does estimating a price compare with achieving it on detents? | [Eight slots](infinite_detents.md) encode every bit of a route and separate bounded estimation error from linearly growing physical error. | [Experiments](../lab/test_infinite_detents.py) <!-- claims infinite_detents detent_memory detent_rate --> |
| Can a single mechanism hide one choice at each odd length? | [One geometry](residual_counts.md) gives all assignments of the cheaper start while preserving every anonymous count. | [Replay](../lab/test_residual_counts.py) <!-- claims residual_counts hidden_assignment --> |
| How many tradeoffs fit in a length L sequence? | [Four fixed openings](growing_front.md) program any rational decreasing convex chain up to scaling and translation. The sharp worst-case corner and query growth is L to the two-thirds power. | [Checks](../lab/test_growing_front.py) <!-- claims growing_front front_growth front_trials --> |
| Do rational and irrational meter mixtures behave the same? | [A three-opening family](signed_prior.md) admits finite deterministic pricing exactly at rational dial settings. | [Checks](../lab/test_signed_prior.py) <!-- claims signed_prior dial_dense --> |
| Does the signed decoder work at the claimed dimension? | [One test fixture](orbit_prior.md#construct-and-check-the-114-slider-geometry) produces a 114-dimensional simplex with 115 vertices. The first saving is 5/25769803776. | [Barycentric replay](../lab/test_signed_orbit.py) <!-- claims orbit_small --> |
| Can a single trial separate a whole interval of budgets? | [One word suffices](orbit_formal.md) under the repetition and dominance laws. | [Lean](../proofs/OrbitTransfer.lean) <!-- claims orbit_transfer --> |
| Can a forced alternation still simulate a computer? | [Two congruent polytopes](two_passages.md) encode counter-machine halting. | [Even blocks](two_passages.md#even-blocks-between-two-resets) <!-- claims two_passages folded_orbit --> |
| Can repeating a pattern attain the worst price gap? | [Even a rational optimum](rate_prior.md) can require aperiodic choices. | [Tests](../lab/test_rate_prior.py) <!-- claims rate_prior rate_shape --> |
| Can a whole-number counter detect any eventual halt? | [A third opening](third_passage.md) turns a late change into arbitrary gaps. | [Lean](../proofs/ResetPrice.lean) <!-- claims third_passage reset_price --> |
| How precisely can periodic instructions estimate arbitrary rates? | [Exact cyclic pricing](route_rates.md) gives inner and outer bounds. | [Tests](../lab/test_route_rates.py) <!-- claims route_rates rate_zero --> |
| Does a fixed budget grid reveal every difference? | [Five sliders](fold_test.md) hide a delayed change and test the contraction bound. | [Exact LP tests](../lab/test_two_folds.py) <!-- claims fold_test fold_lp --> |
| Can a single movable opening launch and read a calculation? | [Four translations](orbit_review.md) in 65 slider coordinates suffice. | [Checks](../lab/test_orbit_review.py) <!-- claims orbit_four --> |
| Can an algorithm certify a long-run discrepancy? | [A pair of finite graphs](rate_machine.md) gives two independent approaches. | [Graph tests](../lab/test_rate_machine.py) <!-- claims rate_machine rate_lap --> |
| Can a single bound carry an entire machine input? | [A universal machine](two_prior.md) fits in nine sliders at fixed wall slopes. | [Sample](two_prior.md#reproducible-small-example) <!-- claims two_prior two_control --> |
| How few sliders defeat exact sampling? | [Two polygons admit a finite table](planar_passages.md) while two tetrahedra can require unlimited precision. | [Tests](../lab/test_two_passages.py) <!-- claims planar_passages tetra_passages --> |
| Can two computable growth rates resist exact comparison? | [Three labels](price_entropy.md) suffice and two are decidable. | [Bounds and tests](../lab/test_price_entropy.py) <!-- claims price_entropy entropy_three entropy_joint --> |
| Can a flat replica track every successful record to sublinear error? | [Repeated squaring](slot_dynamics.md) prevents this even for real polytope data. | [Solver tests](../lab/test_slot_dynamics.py) <!-- claims slot_dynamics slot_flat slot_trials --> |
| Do even runs need identical middle poses? | [The lower bound](two_passages.md#lean-coverage-of-the-folding-argument) holds without symmetry. | [Lean](../proofs/FoldBound.lean) <!-- claims fold_bound --> |
| Do two incoming messages spoil optimality? | [The global estimate](orbit_formal.md) includes these sinks. | [Lean](../proofs/OrbitPath.lean) <!-- claims orbit_path --> |
| Can malformed words trigger a shorter test? | [Bidirectional decoding](orbit_formal.md) yields an exact shortest-length formula. | [Lean](../proofs/OrbitTrace.lean) <!-- claims orbit_trace --> |
| Can a score select arbitrarily long optimal periods? | [Six tetrahedra](rate_corners.md) give a rate set beyond finite polynomial inequalities. | [Exact tests](../lab/test_rate_corners.py) <!-- claims rate_corners --> |
| How few openings force a nonperiodic optimum? | [Three openings and a sharp irrational rate](price_gap.md) | [Tests](../lab/test_price_gap.py) <!-- claims price_gap --> |
| How many sliders can force a nonperiodic optimum? | [Three per device with tetrahedral openings](price_handles.md) | [Tests](../lab/test_price_handles.py) <!-- claims price_handles --> |
| Can two openings defeat integer-only comparisons? | [A permanent penalty](two_integer.md) encodes failure of [a convex path problem](survival_prior.md). | [Eight LP checks](survival_prior.md#small-independent-check) <!-- claims survival_prior survival_margin two_integer two_tail --> |
| How many sliders can hide a computation at integer prices? | [Eleven sliders and one extra halfspace](price_boundary.md) | [Tests](../lab/test_price_boundary.py) <!-- claims price_boundary price_delay --> |
| Can the wall directions stay fixed? | [One five-coordinate survival relation and eleven fixed-slope sliders](slider_limit.md) | [Tests](../lab/test_slider_limit.py) <!-- claims slider_limit --> |
| How does a lost step reach the next integer budget? | [Nineteen crossings](two_integer.md#a-nineteen-crossing-example) distinguish a guarded halving mechanism. | [Full LP checks](../lab/test_two_integer.py) <!-- claims five_survival integer_trials --> |
| Can a fixed mechanism have a noncomputable test for viable starts? | [Two changing entries](fixed_survival.md) encode unary input using a finite multiplication check. | [Tests](../lab/test_fixed_survival.py) <!-- claims fixed_survival fixed_product fixed_walls --> |
| Can the forward guard and backward minimum be optimized together? | [Finite-horizon construction](survival_prior.md#lean-coverage) under scalar and machine laws. | [Lean](../proofs/Survival.lean) <!-- claims survival_core --> |
| Can a fixed-slope family use fewer sliders? | [Nineteen sliders](fixed_guard.md) use only an upper bound on one product. | [LP tests](../lab/test_fixed_guard.py) <!-- claims fixed_guard fixed_nineteen --> |
| Can omitted probabilities change the failure horizon? | [Projection preserves the estimate](five_survival.md#lean-scope) without requiring agreement of the missing components. | [Lean](../proofs/FiveSurvival.lean) <!-- claims survival_projected --> |
| Can longer maneuvers always save space? | [Port splicing](tilt_bound.md) forces quadratic open area in the planar worst case. | [Lean](../proofs/TiltRuns.lean) · [Cell tests](../lab/test_tilt_board.py) <!-- claims tilt_bound tilt_runs tilt_board --> |
| What changes when a second set doubles the ring? | [One kit fits a stroke that defeats every larger order](sleeve.md). | [Checks](../lab/test_sleeve.py) <!-- claims sleeve sleeve_order sleeve_check --> |
| How accurately can the safe states be approximated? | [An exponential bound](viability_prior.md) gives arbitrary precision but leaves exact boundary membership undecidable. | [LP tests](../lab/test_viability.py) <!-- claims viability_prior viability_norm --> |
| What prefix defect guarantees separation? | [A uniform bound](two_integer.md#a-sharp-uniform-estimate-in-lean) gives an explicit sufficient horizon. | [Lean](../proofs/IntegerPenalty.lean) <!-- claims integer_penalty --> |
| Can a trial rule hide a change before a positive fraction of disagreements? | [The rotation example](phase_puzzle.md) gives an exact limiting density. | [Tests](../lab/test_phase_puzzle.py) <!-- claims phase_puzzle phase_delay --> |

## Two ways to realize winning words

The [comparison](universal.md#one-solution-record-in-two-physical-models) explains which experiments agree. Run `python -B lab/solution_size.py 4 9 --audit` to follow one design through both constructions.

| Question | Model result | Evidence |
|---|---|---|
| Can a player change an input by turning at a merge? | [A common decoder](tilt_space.md#a-common-decoder-for-arbitrary-tilts) covers arbitrary commands. | [Voxel tests](../lab/test_tilt_space.py) <!-- claims tilt_space tilt_space_check --> |
| Can five tilts per bit always attain optimal volume? | [The command and volume tradeoff](tilt_depth.md) gives a sharp six-tilt compiler in three dimensions. | [Checks](../lab/test_tilt_depth.py) <!-- claims tilt_depth tilt_six tilt_delay --> |
| How much space can knowing the starting pad save? | [Four tilts at optimal volume and three with a phase bit on bipartite graphs](tilt_gap.md) | [Voxel checks](../lab/test_tilt_gap.py) <!-- claims tilt_gap tilt_phase tilt_color --> |
| Can every directed move use three tilts at optimal volume? | [A sharp three-tilt construction and a five-pad lower bound](tilt_three.md) | [Voxel and partition checks](../lab/test_tilt_three.py) <!-- claims tilt_three tilt_two --> |
| What if a pad can have three or four exits? | [Shared bends with four or five tilts and optimal volume](tilt_degree.md) | [Tests](../lab/test_tilt_degree.py) <!-- claims tilt_degree --> |
| What does a common arrival axis cost? | [A two-class test and a ladder that saves quadratic space](tilt_sharp.md) | [Tests](../lab/test_tilt_sharp.py) <!-- claims tilt_sharp --> |
| Can a finite sphere really turn at the stops of the lattice maze? | [A solid geometry theorem with nominal CAD source](tilt_solid.md) | [CAD description tests](../lab/test_tilt_solid.py) <!-- claims tilt_solid --> |
| Can we turn continuously between tilt commands? | [A uniform error bound and a slow reversal that fails](tilt_turn.md) | [Tests](../lab/test_tilt_turn.py) <!-- claims tilt_turn --> |
| Can a maze tolerate rough walls? | [Timed readings and the limits of waiting for rest](tilt_tolerance.md) | [Tests](../lab/test_tilt_tolerance.py) <!-- claims tilt_tolerance tilt_rest --> |
| Can one program solve a maze from every hidden start? | [Blind Beacon with four vertically supported plates](tilt_beacon.md) | [Independent checks](../lab/test_tilt_beacon.py) <!-- claims tilt_beacon --> |
| How much do any number of skipped commands cost on Blind Beacon? | [A sharp formula from two forced cuts](beacon_rate.md) | [Tests](../lab/test_beacon_rate.py) <!-- claims beacon_rate --> |
| Can Lean check the maze and every skip budget? | [An exact certificate](beacon_rate.md#checks-and-limits) | [Lean](../proofs/BeaconRate.lean) <!-- claims beacon_lean --> |
| How much does the next omission cost on a staircase? | [A computable eventual length law and a family with an arbitrarily late change](tilt_chain.md) | [Tests](../lab/test_tilt_chain.py) <!-- claims tilt_chain --> |
| Which tilt boards pay only two more calls per omission? | [A one-budget test and the Bypass family](tilt_corner.md) | [Tests](../lab/test_tilt_corner.py) <!-- claims tilt_corner --> |
| Can the signed lower bound and positive upper be checked together? | [All budgets given a three-command solution](tilt_corner.md) | [Lean](../proofs/CornerBlock.lean) <!-- claims corner_block --> |
| When does each further omission cost exactly one call per axis? | [The sink test and an eleven-cell board where retreat always pays](corner_slope.md) | [Tests](../lab/test_corner_slope.py) <!-- claims corner_slope retreat --> |
| Does the slope proof require lattice geometry? | [Abstract repair commands with bounded rank](corner_slope.md) | [Lean](../proofs/CornerSlope.lean) <!-- claims corner_lean --> |
| How many ways can the shortest Bypass solution change? | [Every optimum before and after the switch](bypass_count.md) | [Tests](../lab/test_bypass_count.py) <!-- claims bypass_count --> |
| Does Lean verify the eventual slope for any finite set of tracks? | [Ordered embeddings and the bounded excess proof](tilt_chain.md#the-inverse-problem) | [Lean](../proofs/ChainGrid.lean) <!-- claims chain_grid --> |
| Which prices per ignored move can we design? | [A cover theorem and a ring with any rational price at least one](arc_omissions.md) | [Tests](../lab/test_arc_omissions.py) <!-- claims arc_omissions --> |
| Can a staircase change price at any chosen budget? | [A formal certificate](tilt_chain.md#formal-certificate) | [Construction](../proofs/StairUpper.lean) · [Lower bound](../proofs/StairLower.lean) <!-- claims stair_lean --> |
| How hard is optimizing the constant term? | [An Euler tour reduction and a finite order solver](chain_order.md) | [Tests](../lab/test_chain_order.py) <!-- claims chain_order --> |
| What do repeated commands guarantee against omissions? | [Exact criteria and sharp box lengths](../proofs/BlindTilt.lean) with idempotent moves | [Lean](../proofs/BlindTilt.lean) <!-- claims blind_tilt_lean --> |
| Do mistakes or extra balls enable shortcuts? | [Eight commands per bit](tilt_router.md) preserve shortest word counts on every nonempty subset. | [Voxel audit](../lab/test_tilt_router.py) <!-- claims tilt_router tilt_series --> |
| What if a player changes direction halfway? | [One plate and planar followers](lane_plate.md) enforce simultaneous partial bijections. [Opposed rods](relative_rods.md) leave positive clearance. | [Projection and cost](lane_plate.md#cost-and-topology) · [Compiler](../lab/lane_plate.py) · [Field tests](../lab/test_lane_plate.py) <!-- claims lane_plate relative_rods lane_graph --> |
| Can we allow all bodies to twist freely? | [Two loose bodies inside a frame](free_plate.md) realize finite reversible rules with positive shape margins. | [First exit estimate](free_plate.md#why-twisting-cannot-unlock-a-shortcut) <!-- claims free_plate free_ring --> |
| Can every finite complex survive free rotation and shape errors? | [A retraction from loose solids](free_circuit.md) retains the prescribed topology. | [Seven movers for a sphere](free_circuit.md#a-sphere-with-explicit-slack) <!-- claims free_circuit free_sphere --> |
| Can the extra paths be removed? | [Two loose movers retain all solution components at every excursion cap](loose_path.md). | [Closed tests and tolerances](loose_path.md#a-single-collapse-at-all-small-clearances) <!-- claims loose_path loose_bank loose_collapse --> |
| What part of peak preservation is formal? | [Ordered samples and affordable walk classes](loose_path.md#what-lean-checks-about-peak-counts). | [Lean](../proofs/PeakBudget.lean) <!-- claims peak_formal --> |
| Does the number of loose pieces grow with the number of holes? | [65 polyhedral movers suffice for every finite two-dimensional complex](loose_dimension.md). | [Exact encoding and failure checks](../lab/test_loose_dimension.py) <!-- claims loose_dimension loose_fan loose_group --> |
| Can one bar check many pairs at once? | [Eleven polyhedral movers suffice](eleven_bodies.md) using two projections. | [False-match tests](../lab/test_eleven_bodies.py) <!-- claims eleven_bodies eleven_projection loose_colors --> |
| When are two projected views necessary? | [Sharper arithmetic and a one-view obstruction](eleven_bodies.md#how-much-separation-is-necessary). | [Lean](../proofs/ColorProjection.lean) <!-- claims projection_formal --> |
| When can loop contraction become undecidable? | [Four coordinates suffice for a union of boxes](loose_prior.md) and nine movers for the plate construction. | [Pair arithmetic](loose_prior.md#the-pair-checks) <!-- claims box_threshold nine_bodies --> |
| Can the body count grow linearly with dimension? | [Three bodies per dimension](ray_hardware.md) for dimension at least two. | [Exact checks](../lab/test_ray_hardware.py) <!-- claims ray_hardware ray_complex --> |
| What can a player reach from setup? | [Four movers in dimension two](four_bodies.md) and the extra components. | [Enumerate spurs](../lab/test_four_bodies.py) <!-- claims four_bodies four_spurs --> |
| Can one more piece remove every extra component? | [A five-mover test](four_bodies.md#an-exact-test-for-adding-one-more-selector) reduces the question to forbidden vertex-triangle ratios. | [Order census](../lab/test_four_bodies.py) <!-- claims five_selector --> |
| Can four movers cover every chamber? | [Changing the mass surface](fewer_selectors.md) removes isolated errors and saves a mover in higher dimensions. | [Stroke tests](../lab/test_fewer_selectors.py) <!-- claims four_captive gauge_exact --> |
| Which unwanted poses survive pair checks? | [Formal classification](four_bodies.md#what-lean-checks-about-the-extra-pieces) from finite ratio and cap tables. | [Lean](../proofs/FourSpurs.lean) <!-- claims spur_formal --> |
| Can the player take every exit immediately? | [A fork obstructs immediate lifts but waits restore constrained path families](departure.md). | [Fold checks](../lab/test_departure.py) <!-- claims departure departure_pause departure_fold --> |
| How expensive is a blocked exit? | [Eleven Bells](hand_resume.md) gives the worst score for every horizon and exact counts of optimal programs. | [Solve and enumerate](../lab/test_hand_resume.py) <!-- claims hand_resume bell_clock bell_price --> |
| How short can a cord holding on any three pegs be? | [The Third Peg and a matching growth bound](hand_gap.md) | [Exact checks](../lab/test_hand_gap.py) <!-- claims hand_gap peg_growth --> |
| How many pegs can alternating passes support? | [A sharp capacity when clockwise passes follow one order or its reverse](peg_orders.md) | [Tests](../lab/test_peg_orders.py) <!-- claims peg_orders --> |
| How many pegs fit in ten passes over a binary tree? | [32,768 via noncrossing pairings](peg_codes.md) | [Pack and replay](../lab/test_peg_codes.py) <!-- claims peg_codes pass_cover --> |
| Does the pairing test handle every tree and sign schedule? | [A formal capacity theorem](peg_codes.md#formal-scope) | [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/PegCodes.lean) <!-- claims peg_tree --> |
| Can mixing passes remove the winding lower bound? | [A stronger bound for arbitrary interleavings](peg_cover.md) | [Tests](../lab/test_peg_cover.py) <!-- claims peg_cover --> |
| Do endpoint waits preserve whole families of solutions? | [Formal path theorem](departure.md#formal-scope) covers composition and ordered samples. | [Lean](../proofs/Departure.lean) <!-- claims departure_lean --> |
| Which surfaces and three-dimensional spaces work on cue? | [Link classification](exit_links.md) including a finite-length obstruction. | [Classifier](../lab/exit_links.py) · [Tests](../lab/test_exit_links.py) <!-- claims exit_links exit_frontier exit_torus --> |
| Can loose blocks track the exact clock? | [Five movers for any compact connected surface](collar_lift.md) including boundary and nonorientable cases. | [Control checks](../lab/test_collar_lift.py) <!-- claims collar_lift surface_lift cube_controls --> |
| Can one rigid part track a surface path? | [One for any surface with boundary and two to four for closed surfaces](surface_min.md) | [Proof and limits](surface_min.md#higher-dimensions-and-limits) <!-- claims surface_min --> |
| Can a single loose part follow every path on a closed surface? | [One mover for all orientable surfaces and the projective plane](surface_body.md) | [Core checks](../lab/test_surface_body.py) <!-- claims surface_body --> |
| Can one mover also handle every nonorientable surface? | [All crosscap numbers and a sharp family cost with a contraction](surface_twist.md) | [Tests](../lab/test_surface_twist.py) <!-- claims surface_twist surface_relative --> |
| Which parts of the twisted strip have a formal proof? | [Integer coordinates and the band collapse](surface_twist.md) | [Lean](../proofs/SurfaceCore.lean) <!-- claims surface_core --> |
| How much geometry does one loose mover need? | [Counting pieces and comparing with linkages](surface_prior.md) | [Scope](../research/surface_prior.md#scope-of-the-comparison) <!-- claims surface_prior --> |
| Is the tenth-root size bound attainable? | [Five simultaneous grids give a sharp count on bordered surfaces](surface_mesh.md) | [Tests](../lab/test_surface_mesh.py) <!-- claims surface_mesh --> |
| What does the last mover buy near a boundary? | [Optimal counts for surfaces and their products](surface_limit.md) | [Tests](../lab/test_surface_limit.py) <!-- claims surface_limit surface_product --> |
| Which targets have both a continuous setup and every exit? | [A link criterion](section_links.md) with exact physical lifts, unconditional through dimension four. | [Profile checks](../lab/test_section_links.py) <!-- claims section_links circle_source section_physical --> |
| Which parts of the section theorem are formal? | [Link inheritance and the reduction to directions](section_links.md#what-lean-verifies) | [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/SectionLinks.lean) <!-- claims section_lean --> |
| How many pose coordinates can a sweep of paths require? | [Exact dimension and spaces of solutions](section_extension.md) | [Profile cases](../lab/test_section_links.py) <!-- claims family_price physical_families lift_history --> |
| How much travel can advance knowledge save? | [An unbounded gap for reversible hidden controls](hidden_control.md) | [Tests](../lab/test_hidden_control.py) <!-- claims hidden_control --> |
| Does knowing the whole route always save motion? | [Exact optimal shared-drive rates and a globe experiment](advance_control.md) | [Travel checks](../lab/test_advance_control.py) <!-- claims advance_control globe_control --> |
| When does knowing the whole trip help with unequal gears? | [A sharp family and a general arithmetic test](drive_opt.md) | [Tests](../lab/test_drive_opt.py) <!-- claims drive_opt drive_latch --> |
| How tight is the price of steering a frame? | [Quaternionic bounds within 0.65 percent and sharper globe estimates](frame_price.md) | [Tests](../lab/test_frame_price.py) <!-- claims frame_price --> |
| How much of the mechanism needs a continuous choice of poses? | [The graph and triangle criteria for advance and causal play](spine_control.md) | [Proof and assumptions](../research/spine_control.md#three-tests) <!-- claims spine_control spine_travel --> |
| Can an adversary choose a finite set of tests in advance? | [Finite witnesses and asymmetric travel prices](spine_control.md) | [Lean](../proofs/SpineTravel.lean) <!-- claims spine_lean --> |
| How much does fixing the final pose cost for finite parameter spaces? | [A sharp one-dimensional gap](finite_lifts.md) | [Exact samples](../lab/test_finite_lifts.py) <!-- claims finite_lifts --> |
| Can a local link rule out every pose dimension? | [Sphere folds and the four-dimensional cone test](cone_fold.md) | [Proof](../research/cone_fold.md#the-example-fails-in-every-source-dimension) <!-- claims cone_fold cone_four --> |
| Can an extra dimension defeat the doubled link obstruction? | [Five pose dimensions are optimal for the cone over a spherical shell](shell_lift.md) | [Phase checks](../lab/test_shell_lift.py) <!-- claims shell_lift --> |
| Which exact cone reductions are formal? | [Suspension equivalences and algebra](shell_lift.md#formal-scope) | [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/ShellLift.lean) <!-- claims shell_formal --> |
| Which four-dimensional cones allow every departure? | [A complete test and a sharp dimension bound for any number of cavities](many_shells.md) | [Phase and branch examples](../lab/test_many_shells.py) <!-- claims many_shells --> |
| Can we add a cavity without disconnecting wall poses? | [Join caps and control each wall preimage](shell_prior.md) | [Wall obstruction](../research/shell_prior.md#what-every-wall-forces) <!-- claims shell_prior --> |
| Which cone motions allow arbitrary initial and final poses? | [Both endpoints on every punctured sphere cone and eight pose dimensions for the shell](cone_endpoints.md) | [Coordinate checks](../lab/test_cone_endpoints.py) <!-- claims cone_endpoints --> |
| Can both ends be prescribed after identifying the shell walls? | [All two-cavity quotients with dimension bounds](shell_quotient.md) | [Group actions](../research/shell_quotient.md#two-independent-sign-changes) <!-- claims shell_quotient --> |
| What if an involution pairs arbitrarily many walls? | [A lift for each generator and all order-two actions](shell_action.md) | [Classification proof](../research/shell_action.md#the-possible-identifications) <!-- claims shell_action --> |
| Does requiring both ends exclude more four-dimensional cones? | [Open passages for arbitrary finite deck groups](bridge_tip.md) | [Passage construction](../research/bridge_tip.md#the-pose-manifold) <!-- claims bridge_tip --> |
| Which four-dimensional complexes permit every timed path? | [A local test with six abstract dimensions and fourteen loose movers](bridge_atlas.md) | [Tests](../lab/test_bridge_atlas.py) <!-- claims bridge_atlas bridge_decide --> |
| Can one planar family detect every obstruction to a standard setup? | [Shrinking circles distinguish joint motion from individual paths](compact_probe.md) | [Tests](../lab/test_compact_probe.py) <!-- claims compact_probe --> |
| Which part of the physical construction is formal? | [Discrete decoding](lane_plate.md#formal-boundary) proves the correspondence of shortest scripts under common control. | [Lean](../proofs/LaneDecoder.lean) <!-- claims lane_formal --> |
| Can contact pockets create additional solutions? | [Exact relative tracks](exact_rods.md) give one contractible component per affordable reduced walk. | [Every budget](exact_rods.md#the-topology-of-every-budget) <!-- claims exact_rods exact_lane --> |
| Why do some planar tracks need a third dimension? | [A sharp dimension threshold](track_dimension.md) holds even at zero clearance. | [Common point exception](track_dimension.md#an-exception-in-every-dimension) <!-- claims track_dimension track_common --> |
| Can every value on a hidden bar be forced? | [Two contacts per comparison](profile_gate.md) implement continuous gates with a unique lift. | [Exact path projection](profile_gate.md#why-every-lifted-path-is-unique) <!-- claims profile_gate profile_circuit --> |
| What if the contact surfaces can contain infinitely fine detail? | [One setting for each compact subset](compact_dial.md) under exact contact. | [Algebraic barrier](compact_dial.md#why-finite-algebraic-surfaces-cannot-do-this) <!-- claims compact_dial compact_profiles --> |
| Where is the limit for smooth contacts? | [A sharp threshold for one universal dial](smooth_dial.md) with a single stationary profile. | [Clearance bound](smooth_dial.md#the-price-in-clearance) <!-- claims smooth_dial smooth_gate smooth_limit smooth_slack --> |
| Which universal dial paths have bounded variation of order p? | [A sharp variation threshold and separate linear range construction](dial_gap.md) | [Finite examples](../lab/test_dial_gap.py) <!-- claims dial_p_threshold dial_ticks --> |
| Can the same surface work on an interval slider? | [Two sliders can sweep all compact subsets of a line](smooth_dial.md#when-a-planar-guide-is-necessary). | [Why moving the profile matters](smooth_dial.md#when-a-planar-guide-is-necessary) <!-- claims smooth_pair static_limit --> |
| What changes at two outputs? | [Four sliders for any countable menu](slider_menu.md), yet no finite set can lift all parallel segments. | [Positions alone allow a motionless universal device](slider_menu.md#what-happens-if-motion-is-ignored) <!-- claims slider_menu slider_four slider_static --> |
| Why can two settings conflict? | [Freezing and the local obstruction](slider_menu.md#formal-scope). | [Lean](../proofs/ScalarBox.lean) <!-- claims slider_formal --> |
| Could hidden motion during pauses evade the bound? | [At least six hidden sliders](slider_pause.md) would be needed. | [Excursion argument](slider_pause.md#four-one-sided-excursions) <!-- claims slider_pause pause_groups --> |
| Are six hidden sliders enough for all diagonals? | [A sharp construction using 23 pair tests](escape_gap.md) | [Tests](../lab/test_escape_gap.py) <!-- claims escape_gap --> |
| Can every seat be visited from the same start? | [Continuous parameter sweep](dial_sweep.md) gives a section through every seat but forces infinite output travel. | [Pair obstruction](dial_sweep.md#finite-dial-travel-infinite-output-travel) <!-- claims dial_sweep dial_variation --> |
| Why are scalar sliders weaker? | [One-dimensional constraints](guide_limit.md) exclude a two-sphere and require two sliders per torus factor. | [Two-cube exception](guide_limit.md#a-sharp-change-with-one-planar-mover) <!-- claims guide_limit guide_rank guide_shell --> |
| How much hidden memory does a reset need? | [Branch budgets](branch_slots.md) give the exact worst-case tradeoff for named states. | [Compiler](../lab/branch_slots.py) · [Tests](../lab/test_branch_slots.py) <!-- claims branch_slots branch_width --> |
| Is the branch count proved for actual injections? | [Construction and converse](branch_slots.md#formal-boundary) include exact seat budgets. | [Lean](../proofs/BranchSlots.lean) <!-- claims branch_lean --> |
| How many distinguishable states force an extra branch? | [Exact first size](branch_dfa.md) for each alphabet. | [Threshold tests and census](../lab/test_branch_dfa.py) <!-- claims branch_dfa branch_sink --> |
| How much more does it cost to watch the way back? | [One branch forward, two for traces and any number for choices](branch_back.md). | [Compiler and bounded checks](../lab/test_branch_back.py) <!-- claims branch_back branch_trace branch_group branch_private --> |
| Can the three prices be verified formally? | [Sharp seat and branch counts](branch_back.md#what-the-proof-assistant-checks). | [Lean](../proofs/SignedReturn.lean) <!-- claims signed_formal --> |
| How hard is it to save a branch? | [Signed histories give a PSPACE-complete decision](trace_price.md), even with a linear seat budget. | [Intersection and marker checks](../lab/test_trace_price.py) <!-- claims trace_price trace_cover trace_cycle --> |
| Do two working buttons make the problem easy? | [PSPACE-complete even with one color](trace_binary.md) for total buttons. | [Signed replays](../lab/test_trace_binary.py) <!-- claims trace_binary --> |
| Is width two already hard for signed histories? | [PSPACE-completeness for every fixed width above one](trace_fixed.md) | [Tests](../lab/test_trace_fixed.py) <!-- claims trace_fixed --> |
| Can hardness coexist with forward distinction at fixed width? | [Yes from six branches onward](trace_distinct.md) | [Mask checks](../lab/test_trace_distinct.py) <!-- claims trace_distinct --> |
| Is one spare seat enough to make two branches hard? | [A two-button construction with a sharp seat and width tradeoff](trace_narrow.md) | [Tests](../lab/test_trace_narrow.py) <!-- claims trace_narrow --> |
| Can two controls move the very same counters? | [A drum and masks](mask_bank.md) select any two permutations using 12n plus 3 plates. | [Tilt estimate](mask_bank.md#allowing-the-counters-to-tilt) <!-- claims mask_bank --> |
| Can one geometry change the number of winners while keeping every anonymous budget count? | [Choosing home positions](inverse_growth.md) programs the target and the winning words transfer to a tilt maze. | [Tests](../lab/test_inverse_growth.py) <!-- claims inverse_growth inverse_router --> |
| Can one maze recover all three travel budgets? | [Three meters](universal_compile.md) give one contractible point solution family per accepted route. | [Constructor and checks](../lab/test_universal_compile.py) <!-- claims universal_compile --> |
| Can the bead have thickness? | [A shape comparison](round_compiler.md) preserves solution families for a fixed orientation and a prescribed bounding box. | [Checks](../lab/test_round_compiler.py) <!-- claims round_compiler round_box --> |
| Can the two 3D models agree after mistakes? | [Two alternating phases](attempt_transfer.md) implement all settled commands and one bit describes recoverability. | [Checks](../lab/test_attempt_transfer.py) <!-- claims attempt_transfer attempt_live --> |
| Can three trays take 324 tilts when every pair takes at most 44? | [Three Clocks](three_clocks.md) maximizes the ratio for any odd middle size. | [Search](../lab/three_clocks.py) · [Tests](../lab/test_three_clocks.py) <!-- claims three_clocks clock_gap --> |
| Which part of the optimum is formal? | [The omission bound](three_clocks.md#what-lean-proves) and optimal centered triple follow from signed distances and congruences. | [Lean](../proofs/ClockGap.lean) <!-- claims clock_lean --> |

## How many states must a solution use?

| Question | Model result | Evidence |
|---|---|---|
| Can seven states give exactly nine shortest wins of length four? | [Optimal state counts](solution_size.md) carry the same winning words to two different motion models. | [Constructor](../lab/solution_size.py) · [Tests](../lab/test_solution_size.py) <!-- claims solution_size solution_capacity solution_bridge --> |
| Does the construction always meet the lower bound? | [The deterministic theorem](solution_size.md#lean-verification) includes recovery and a rejecting-sink variant. | [Combined proof](../proofs/BlockMinimum.lean) <!-- claims block_size block_build block_minimum --> |
| Why do 117,649 shortest wins need fewer states at length 18 than at 17? | [One extra letter](state_drop.md) can save order d divided by log d states. | [Cell checks](../lab/test_state_drop.py) <!-- claims state_drop --> |
| Can a 19-state design allow 68 equal-weight wins and still rule out 53? | [Fibonacci and Stern bounds](solution_prior.md) prove the gap. | [Checks](../lab/test_solution_prior.py) <!-- claims solution_weight solution_stern --> |
| Can every shortest solution survive two transcription errors? | [A fourteen-pad tray](repair_puzzle.md) attains the maximum odd count while correcting two entries. | [Checks](../lab/test_repair_puzzle.py) <!-- claims repair_puzzle repair_tilt --> |
| What do solution counts say about towers of cubes? | [Pairs and triples](word_resources.md) are extremal for their Boolean lattice budgets. | [Tests](../lab/test_word_resources.py) · [Lean](../proofs/TowerNorm.lean) <!-- claims word_resources tower_chains tower_norm --> |
| Where do permutation blocks stop maximizing solutions? | [A 365-state machine](sidon_words.md) starts a family with an exponentially growing advantage. | [Tests](../lab/test_sidon_words.py) <!-- claims sidon_words --> |
| What makes the pair and triple codes optimal? | [Equality and stability](word_resources.md#short-segments-and-equality) follow from local energy certificates. | [Lean](../proofs/TowerProduct.lean) <!-- claims tower_product --> |
| When does an alternative prerequisite beat any precedence order? | [A or B](tower_prior.md#theorem) allows 24 completions where every six-task partial order allows at most 22 at the same budget. | [Certificate](tower_prior.md#reproducible-certificate) <!-- claims tower_budget tower_or --> |

## What does rotation change?

| Question | Model result | Evidence |
|---|---|---|
| Can identical caliper widths hide different solution costs? | [Turning a key](rotor.md) separates a fixed box from a constant-width body with a moving box center. | [Exact samples](../lab/test_rotor.py) <!-- claims rotor_box rotor_arc --> |
| How far can a weighted bill miss the true joint limits? | [Constant-width keys](rotor_prior.md) give a sharp one-sided bound and a continuum with identical linear prices. | [Checks](../lab/test_rotor_prior.py) <!-- claims rotor_prior rotor_prices --> |
| Can the same dial reading hide an exponential gap? | [Two Stops](turn_puzzle.md) doubles the price ratio with every added disk. | [Checks](../lab/test_turn_puzzle.py) <!-- claims turn_puzzle turn_shapes --> |

## Which solution spaces can a moving piece have?

| Question | Model result | Evidence |
|---|---|---|
| Can the space of motions have arbitrarily high-dimensional holes? | [Four meters](projection_surface.md) realize every sphere. Extra projection readings encode arbitrary finite diagrams. | [Exact checks](../lab/test_projection_surface.py) <!-- claims projection_surface projection_sphere --> |
| What forces a legal nonempty face? | [The trimming rule](projection_surface.md#the-arithmetic-in-lean) is formal for rational caps and settings. | [Lean](../proofs/ProjectionTrim.lean) <!-- claims projection_trim --> |
| What if the point has a three-dimensional room to move? | [A solid with connected interior](solid_surface.md) realizes every sphere with three axis limits. | [Constructor and checks](../lab/test_solid_surface.py) <!-- claims solid_surface solid_sphere --> |
| What if the moving token also has thickness? | [Six extremal tips](probe_tips.md) recover exactly the target center space. | [Expanded hulls](../lab/probe_tips.py) · [Checks](../lab/test_probe_tips.py) <!-- claims probe_tips --> |
| When do two extremities suffice to detect every illegal move? | [Order convexity](opposite_tips.md) is necessary and sufficient at all scales for a box expansion. | [Checks](../lab/test_opposite_tips.py) <!-- claims opposite_tips --> |
| Are all intermediate clearance shifts safe? | [Six extreme shifts](probe_tips.md#what-lean-certifies) suffice for the prescribed envelope and no individual test is redundant in general. | [Lean](../proofs/ProbeTips.lean) <!-- claims probe_lean --> |
| Will the sphere survive changes to the two budgets? | [A stable interval](two_meter_sphere.md) and a sharp height cutoff for the moving box. | [Checks](../lab/test_two_meter_sphere.py) <!-- claims two_meter_sphere two_meter_box --> |
| Can every pair of motions be connected when loop contraction is undecidable? | [Eleven readings](loop_space.md) realize arbitrary finite group presentations. | [Experiments](../lab/test_loop_space.py) <!-- claims loop_space loop_word loop_diagram --> |
| Can two additive comparisons produce torsion? | [The two-row theorem](two_rows.md) classifies the spaces and gives compatible integral cycle bases. | [Tests](../lab/test_two_rows.py) <!-- claims two_rows two_betti --> |
| Can a single height reading realize the twelve-torus? | [One meter](universal_axes.md) works where six additive tests fail, and 13 readings suffice in dimension two. | [Tests](../lab/test_universal_axes.py) <!-- claims height_fibers cup_rows aspherical_rows grouped_rows --> |

## How many controls must change?

| Question | Model result | Evidence |
|---|---|---|
| Can six limits select all 167 patterns on four labels? | [Weighted slots](face_meters.md) attain the exact minimum and also encode arbitrary finite diagrams with one varying limit per grade coordinate. | [Every labeled pattern through four stages](../lab/test_face_meters.py) <!-- claims face_meters homology_meters graded_meters --> |
| How coarse can the controls be on one solid? | [The product test](detents.md) gives exact counts for additive scores and finitely many thresholds. | [Direct integer search](../lab/test_detents.py) <!-- claims meter_detents detent_search --> |
| Is there a second way to attain the same minimum span? | [Uniqueness](detents.md#uniqueness-and-lean-verification) holds label by label for a prescribed chain. | [Lean](../proofs/MeterProduct.lean) <!-- claims meter_product --> |
| When do extra positions first save ticks at minimum width? | [Thirteen labels](detent_width.md) require 111 ticks at six positions and 97 at seven. | [Certificates](../lab/test_detent_width.py) <!-- claims detent_width detent_scale --> |
| What changes when we remove the trial names? | [Counting dial positions](flat_packing.md) gives exact results at fixed counts and an obstruction from several paths between stations. | [Checks](../lab/test_flat_packing.py) <!-- claims flat_binary flat_fixed flat_paths flat_batches --> |
| Are four settings enough for an undecidable minimum? | [One varying map](diagram_cost.md#four-settings-and-one-input-word) separates group data from identical homology. | [Tests](../lab/test_diagram_cost.py) · [Lean](../proofs/FourSettings.lean) <!-- claims diagram_cost diagram_solver diagram_word four_settings --> |
| How large can the cost hidden by local checks be? | [Four outcomes](arrow_puzzle.md#four-outcomes-can-hide-the-entire-gap) suffice to hide an unbounded gap even with integral homology. | [Tests](../lab/test_arrow_puzzle.py) <!-- claims arrow_puzzle arrow_twins --> |
| What happens when loop tests share letters? | [Coloring law](loop_panel.md) gives the exact binary panel and a short-word test changes from decidable to undecidable. | [Tests](../lab/test_loop_panel.py) <!-- claims loop_panel loop_criterion loop_short --> |

## When can a network use the minimum number of controls?

| Question | Model result | Evidence |
|---|---|---|
| Does adding a second diagonal force another control? | [Outerplanarity](flat_orders.md) characterizes rank equality and strengthens the lower bound for unlabelled maps. | [Orders and checks](../lab/test_flat_orders.py) · [Lean](../proofs/FlatOrders.lean) <!-- claims flat_orders flat_lean flat_recognition outer_mergers flat_homology --> |
| Can Lean derive the basis as well? | [The rank criterion](flat_orders.md#what-lean-checks) now starts with the original columns. | [Binary lattice proof](../proofs/FlatLattice.lean) <!-- claims flat_lattice --> |
| Does the gap over rank grow? | [Disjoint subdivisions](flat_prior.md) give an improved homology obstruction and place the graph criterion in prior work. | [Original order argument](flat_orders.md) <!-- claims flat_prior flat_blocks --> |
| Why can clearing two catches require 201 presses? | [Long Clasp](flat_puzzle.md) gives a scalable indexed mechanism and a sharp six-catch contact tradeoff. | [Solver checks](../lab/test_flat_puzzle.py) <!-- claims flat_puzzle flat_contacts --> |
| What does a minimum bar count imply about a simple matroid? | [Local tests](ternary_orders.md) force representation over all sufficiently large fields. | [Checks](../lab/test_ternary_orders.py) <!-- claims matroid_orders matroid_fields disk_three --> |

## How many readings hold the whole solution space together?

| Question | Model result | Evidence |
|---|---|---|
| Can a whole diagram survive changes in every limit? | [Sliding maxima](stable_diagrams.md) allow arbitrary reversals with open margins for all the comparisons. | [Cells and budgets](../lab/test_stable_diagrams.py) <!-- claims stable_diagrams window_variation stable_piece --> |
| Does the reading count have to grow with the graph? | [Two subdivisions](incidence_limits.md) give a bound depending only on dimension with open tolerance. | [Incidence checks](../lab/test_incidence_limits.py) <!-- claims incidence_limits incidence_single --> |
| Can we replace hundreds of comparisons with two fixed ones? | [One housing](merger_slots.md) handles both four-station menus at their minimum adjustable counts. | [Graph recovery](../lab/test_merger_slots.py) <!-- claims merger_slots component_slots --> |
| Do ordinary axis readings suffice for a whole sequence of graph changes? | [Two fixed caps and one dial](axis_graph.md) preserve stations and cycle births through edge additions. | [All 720 orders on four vertices](../lab/test_axis_graph.py) <!-- claims axis_graph --> |
| Can moving maxima manufacture extra travel? | [Ordered samples](stable_diagrams.md#a-sliding-maximum-lemma) give a variation bound without matching endpoints. | [Lean](../proofs/SlidingMaximum.lean) <!-- claims window_lean --> |
| How much dial error can the graph construction tolerate? | [Compact template](axis_graph.md#smaller-integer-charges) more than doubles the guaranteed margin. | [Lean](../proofs/AxisGraph.lean) <!-- claims axis_lean --> |
| How can three readings add genuinely new components? | [Horizontal travel](axis_births.md) realizes every finite graph filtration, including empty starts. | [Tests](../lab/test_axis_births.py) <!-- claims axis_births axis_circles --> |
| Can two travel limits reproduce every merger of graphs? | [One fixed limit and a linear dial with arbitrarily close to optimal spacing](twin_bound.md) | [Filtration checks](../lab/test_twin_bound.py) <!-- claims twin_bound --> |
| When can one travel limit merge two solutions? | [An obstruction and an exact word algorithm](single_meter.md) | [Tests](../lab/test_single_meter.py) <!-- claims single_meter --> |
| Can imperfect walls preserve a prescribed puzzle? | [A retraction and an image](stable_audit.md) separate single-specimen and two-clearance guarantees. | [Tests](../lab/test_stable_audit.py) <!-- claims stable_audit stable_word --> |
| Which stages can be active without paying their full price? | [Three nested supports](stable_diagrams.md#which-stages-can-be-partially-active) classify the rational regions and a single probe tests a segment. | [Lean](../proofs/StableRows.lean) <!-- claims stable_rows stable_probe --> |
| Can we save comparisons while increasing travel tolerance? | [A 17-reading construction](universal_axes.md#seventeen-readings-with-linear-denominators) attains 1/179 on the marked example. | [Checks](../lab/test_universal_axes.py) <!-- claims linear_rows row_precision --> |
| How rigid is a shared comparison? | [Optimal precision](universal_axes.md#a-sharp-precision-cost-for-one-shared-comparison) forces both extreme charges and the cap. | [Lean](../proofs/SharedPrecision.lean) <!-- claims precision_lean --> |
| What happens beyond near-minimum travel? | [One meter](roof_gates.md) realizes filtered integer grids and arbitrarily high homotopy groups. | [Geometry tests](../lab/test_roof_gates.py) <!-- claims roof_grid roof_spheres roof_cube --> |
| Can repeated retreats hide a post crossing? | [Finite witnesses](roof_gates.md#finite-trace-certificates) charge progress reversals on top of selected peak heights. | [Lean](../proofs/RoofGates.lean) <!-- claims roof_lean --> |
| Can motion-space transitions specify the whole obstacle set? | [Inverse design](roof_persistence.md#inverting-the-experiment) uses first appearances and one final disappearance. | [Tests](../lab/test_roof_persistence.py) <!-- claims roof_bars roof_contract roof_inverse --> |
| Can a 3D mechanism realize every finite two-dimensional complex? | [Eleven readings](universal_layers.md) suffice, with two alternatives for improved precision. | [Tests](../lab/test_universal_layers.py) <!-- claims layer_axes layer_precision layer_order --> |
| Can more open levels give exactly one sphere? | [Filtered forests](roof_forests.md) force a point or infinitely many spheres in each component up to homotopy. | [Geometric hypotheses](roof_forests.md#physical-scope) <!-- claims forest_basis forest_wedge --> |

## Which group diagrams fit a fixed housing?

| Question | Model result | Evidence |
|---|---|---|
| How many readings realize arbitrary finite presentations? | [Two stations and a ring](group_axes.md) reduce the commutator to 48 stages and 16 marked legs. | [Tests](../lab/test_group_axes.py) <!-- claims group_axes group_roles --> |
| Can one apparatus support every diagram on a finite panel? | [Coordinates indexed by future settings](universal_panel.md) preserve group words in marked subgroups. | [Lean](../proofs/UniversalPanel.lean) · [Tests](../lab/test_universal_panel.py) <!-- claims universal_panel panel_formal panel_ranks --> |
| Do bounded occurrences make the loop assignment problem decidable? | [Three distinct letters per identity](loop_panel.md#one-fixed-housing-and-three-distinct-letters-per-equation) still suffice for undecidability in a fixed housing. | [Embedding](universal_panel.md) <!-- claims fixed_short --> |
| Which parts of the short-word reduction are formal? | [A positive compiler and the two-coordinate witness](loop_panel.md#a-length-threshold-for-one-setting) preserve exact solvability. | [Lean](../proofs/ShortWords.lean) <!-- claims loop_short_lean --> |
| What changes when a common word must work everywhere? | [A single binary probe](universal_panel.md#one-test-for-all-placements) checks subgroup and shared-word criteria. | [Lean](../proofs/PanelRanks.lean) <!-- claims rank_probe --> |
| Can a fixed housing keep the same marks as groups grow? | [A computable compiler](fixed_v.md) upgrades complete regular codes by coset refinement. | [Tests](../lab/test_fixed_v.py) · [Lean](../proofs/CosetRefinement.lean) <!-- claims fixed_v coset_update --> |
| What else can a universal panel remember? | [Higher homotopy actions](next_panel.md) embed module diagrams and encode a prescribed order profile in a single sphere orbit. | [Finite detector tests](../lab/test_next_panel.py) <!-- claims next_panel universal_module sphere_action --> |

## What forces the order of a loop?

| Question | Model result | Evidence |
|---|---|---|
| What makes the same loop contract after three laps or four? | [Two switches](third_row.md#one-loop-with-four-different-orders) give infinite order, three, four and one. | [Group checks](../lab/test_third_row.py) <!-- claims turn_orders turn_cost --> |
| Can a housing use fewer rows by changing the number of cap positions? | [Seven or eight](row_trades.md#seven-rows-or-eight-on-one-marked-loop) preserve the same four support families. | [Tests](../lab/test_row_trades.py) <!-- claims mixed_trades joint_rows fifth_rows --> |
| Can a loop first contract after two traversals? | [Eight stages](third_row.md) realize a real projective plane with three support rows. | [Tests](../lab/test_third_row.py) <!-- claims torsion_rows torsion_cost torsion_small --> |
| Can local degree relations determine a circuit? | [Signed incidence](third_row.md#the-few-exceptional-edges) eliminates leaves and propagates relations along a circuit. | [Lean](../proofs/TorsionVertex.lean) <!-- claims torsion_vertex --> |
| When can a single relation leave order four? | [Two faces contribute the same sign](third_row.md#excluding-order-four-below-the-claimed-counts) and the third identifies the shared binary summand. | [Lean](../proofs/TorsionCircuit.lean) <!-- claims torsion_circuit --> |
| How do the face counts follow from the graph reduction? | [Two colors](third_row.md#excluding-order-four-below-the-claimed-counts) leave six same-color edge incidences for eight triangles. | [Lean](../proofs/TorsionCounts.lean) <!-- claims torsion_bounds --> |
| Can two order-two loops multiply to a loop of infinite order? | [Two planes](double_plane.md) give the infinite dihedral group using 19 triangles. | [Count check](double_plane.md#reproduce-the-count-check) <!-- claims double_plane double_word --> |
| How many additive rows do projective planes need? | [A six-row minimum and a two-switch cup product experiment](plane_min.md) | [Support checks](../lab/test_plane_min.py) <!-- claims plane_min plane_trade --> |
| Can identical timing hide more than four scores? | [Three trades give all seven ranks on ten labels](ten_trades.md) | [Tests](../lab/test_ten_trades.py) <!-- claims ten_trades --> |
| Is the six-row obstruction formal? | [Lower bound and all 512 supports](plane_min.md#why-five-fail) | [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/PlaneMinimum.lean) <!-- claims plane_six --> |
| How small can an order-five loop be? | [Two integral circulations](order_five.md#a-lower-bound-from-two-integer-circulations) give a sharp bound of 9 vertices, 30 edges and 22 triangles. | [Tests](../lab/test_order_five.py) <!-- claims fifth_order fifth_min --> |
| Which edges can occur in the smallest order-five support? | [Two length-three flows](order_five.md#a-lower-bound-from-two-integer-circulations) share at most one edge. | [Lean](../proofs/FifthFlow.lean) <!-- claims fifth_lean --> |
| Must the smallest order-five examples have the same underlying space? | [Cutting along six edges](order_five.md#every-minimum-support-has-the-same-two-disks-after-cutting) recovers both disks and their attaching words. | [Example](../lab/order_five.py) <!-- claims fifth_rigid --> |
| How much branching does odd torsion need? | [Integer circulations](branch_flows.md) reduce the exact minimum to a finite search and generate complexes from flows. | [Tests](../lab/test_branch_flows.py) <!-- claims branch_flows branch_spectrum branch_growth --> |
| What does a first win on lap 257 cost? | [Sharp cactus bounds and a fifteen-lap trap](thread_bound.md) | [Tests](../lab/test_thread_bound.py) <!-- claims thread_bound --> |
| Does the fourfold edge survive the geometry? | [Closed cones](order_five.md#every-minimum-support-has-the-same-two-disks-after-cutting) contradict patch connectivity. | [Lean](../proofs/FifthPatch.lean) <!-- claims fifth_patch --> |
| What forces 25 triangles for order seven? | [Color and chord bounds](seven_bounds.md) and [finite exclusions](order_seven.md#a-finite-lower-bound-on-size) match a [six-limit construction](order_seven.md#six-additive-limits). | [Reproduce](../lab/test_order_seven.py) <!-- claims seventh_order seventh_min seventh_census --> |
| Can a dial change the whole cyclic group? | [One marked loop](loop_dial.md) counts down a divisor chain and two controls select interval gcds. | [Check the orders](../lab/test_loop_dial.py) <!-- claims loop_dial dial_gcd dial_sphere --> |
| How many stages to dial every consecutive order? | [A sharp cube root bound for the numerical menu](cube_dial.md) | [Tests](../lab/test_cube_dial.py) <!-- claims cube_dial --> |
| Can unlimited precision make arbitrary menu order inexpensive? | [A counting proof using only half the singleton settings](cube_dial.md#arbitrarily-fine-margins) | [Earlier construction](loop_dial.md) <!-- claims dial_permutation --> |
| Can a fixed panel encode Hanoi switches in constant space? | [Period bounds](v_periods.md) force linear maximum word length and give a matching construction. | [Finite search](v_periods.md#prior-work-and-a-bounded-check) <!-- claims v_periods hanoi_cost --> |

## Which tests fit a fixed number of scans?

| Question | Model result | Evidence |
|---|---|---|
| Can one tiny kit separate four scan counts? | [Four counters](pass_steps.md) realize each minimum with order-two failures. | [Finite actions](../proofs/FourSlots.lean) · [Obstructions](../proofs/PassSteps.lean) <!-- claims pass_steps slot_group --> |
| How can a reversible puzzle test a reset? | [Four passes](run_marker.md) give identity or order two and three fail in every group for some rules. | [Upper proof](../proofs/RunMarker.lean) · [Lower proof](../proofs/ThreePass.lean) <!-- claims run_marker three_pass --> |
| Can reversible letters check matching brackets? | [Return to the starting cylinder](run_stack.md) tests several stacks together and verifies context-free certificates. | [Finite replay](../lab/test_run_stack.py) <!-- claims run_stack stack_certificate --> |
| How many branches can a reduced table count? | [The linear growth criterion](run_fork.md) is necessary and sufficient for four moved rows per accepting path. | [Conversion checks](../lab/test_run_fork.py) <!-- claims run_fork fork_split --> |
| Can a short table encode exponentially many accepting runs? | [Four scans and a uniform chain counter](trace_runs.md) | [Tests](../lab/test_trace_runs.py) <!-- claims trace_runs --> |
| Which finite kits test every subset of their word evaluations? | [A quotient criterion](finite_scans.md#which-groups-can-select-every-subset) and the price of choice. | [Five counters](finite_scans.md#a-hand-test-with-two-cycles) <!-- claims finite_scans finite_select finite_cost --> |
| Does scan direction affect a solution? | [Rectangles and counterexamples](opposite.md) separate parallel from opposing scans. | [Tests](../lab/test_opposite.py) · [Lean](../proofs/OppositeScans.lean) <!-- claims opposite_scans opposite_fold opposite_enum --> |
| Can the readout commute with every move? | [Central tests](opposite.md#central-outputs-collapse-to-one-commuting-scan) reduce to addition for opposite scans. | [Payload bounds](opposite.md#how-much-extra-input-buys-two-opposite-scans) <!-- claims opposite_center opposite_payload --> |
| How many scans does dropping a slot cost? | [Three-power identity tests](three_scans.md) distinguish sets without arithmetic progressions. | [Seven-cycle tradeoff](three_scans.md#what-one-fewer-counter-costs) <!-- claims three_scans scan_four scan_seven --> |
| Can a missed triangle ever cancel another? | [Free generators](free_powers.md) encode all enumerable tests at selected powers of two marks in a torsion-free host. | [Finite checks](free_powers.md#checks-and-precedents) <!-- claims free_powers sparse_powers --> |
| What if the fixed housing has no general decision procedure? | [Every computably enumerable language](run_universal.md) has a four-pass test with order-two failures. | [Pair proof](../proofs/GraphReadout.lean) · [Shift proof](../proofs/ShiftReadout.lean) <!-- claims run_universal shift_readout probe_kernel --> |

## Which equations can we program on loops?

| Question | Model result | Evidence |
|---|---|---|
| Can different projection conventions change the three-scan test? | [A zero-face move](free_powers.md#what-lean-verifies) identifies their fillings. | [Lean](../proofs/TriangleWords.lean) <!-- claims triangle_words --> |
| Can a guard that undoes itself preserve every equation? | [Inverting each letter](run_universal.md#formal-scope) must preserve the same equations, even with repeated addresses. | [Lean](../proofs/ProbeInversion.lean) <!-- claims probe_inversion --> |
| Which batches of central outputs vanish? | [A sum of labels](run_universal.md#formal-scope) decides every signed equation for these probes. | [Lean](../proofs/CentralPairs.lean) <!-- claims central_pairs --> |
| Can three passes program an entire group table? | [Arbitrary equations](power_relations.md) at sparse addresses survive together. Allowing the base motion to vary can make comparison undecidable. | [Six-element test](power_relations.md#replay-the-six-element-example) · [Eight counters](power_conjugates.md#an-order-seven-instruction-with-infinite-order-outputs) <!-- claims power_relations power_kernel power_free power_pack power_conjugates power_seven --> |
| What changes when the starting solution can move? | [One housing](power_decide.md) has decidable based words but realizes every enumerable equivalence relation on three-scan queries. | [Filling proof](power_decide.md#why-the-search-suffices) · [Shared start](power_decide.md#several-loops-sharing-a-moving-base-motion) <!-- claims power_decide power_fill power_tuples --> |
| Can we formalize the orbit test for several probes at once? | [Swaps and separation](power_decide.md#formal-scope) give the exact criterion and transfer. | [Lean](../proofs/OrbitConjugacy.lean) <!-- claims power_orbit --> |
| Can several words share a successful change of base? | [One conjunction](power_words.md) suffices when two fail to commute. A single word can need quadratically many pair occurrences. | [Compiler](../lab/power_words.py) · [Tests](../lab/test_power_words.py) <!-- claims power_words power_rotate power_trace --> |
| Which tests defeat solvable groups? | [Three prescribed hits](power_barrier.md) force all others for solvable groups and for projective two-dimensional matrices over any field. | [Exhaust eight slots](power_barrier.md#reproduce-the-eight-slot-exclusion) <!-- claims power_barrier power_abelian power_finite --> |
| Can the same weights work without the Sidon condition? | [Short closed walks](power_conjugates.md#formal-scope) detect every violation. | [Lean](../proofs/PowerWeights.lean) <!-- claims power_weights --> |
| Which noncommuting tables fit a finite kit? | [One pair of permutations](power_simple.md) gives all 60 elements of the alternating group on five letters. Two scans cannot. | [All products](../lab/test_power_simple.py) <!-- claims power_simple power_fibers --> |
| Which finite tables can share a single run length per request? | [Synchronizing rotation groups and arbitrary abelian tables](pass_gap.md) | [Tests](../lab/test_pass_gap.py) <!-- claims pass_gap --> |
| Must the obstruction request all sixty outputs? | [Twelve suffice](power_simple.md#twelve-outputs-already-rule-out-two-scans) | [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/PowerClosure.lean) <!-- claims power_twelve --> |
| How long can one run cycle through an entire group? | [Sharp period and equality cases](power_single.md) force the affine group modulo the center. | [Tests](../lab/test_power_single.py) <!-- claims power_single power_field power_center --> |
| What follows from a single missing pair? | [Subgroup rigidity](power_single.md#what-lean-proves) for three powers. | [Lean](../proofs/SinglePeriod.lean) <!-- claims single_formal --> |
| Which tables must miss at least two pairs? | [Central kernel and invariant bounds](power_single.md#why-a-complete-cycle-is-impossible). | [Lean](../proofs/FullPeriod.lean) <!-- claims full_period --> |
| How much does repeating the same three scans buy? | [Two repetitions](power_tape.md) realize arbitrary finite permutations at linear addresses and restore all other slots. | [Compiler](../lab/power_tape.py) · [Support](../proofs/TapeSupport.lean) · [Action](../proofs/TapeAction.lean) <!-- claims power_tape tape_support tape_action tape_extension --> |
| Can two repetitions clear all unwanted actions on a ring? | [Progression-free addresses](power_line.md) give a line of almost linear length. | [Replay 119 layouts](../lab/test_power_line.py) <!-- claims power_line line_size line_parity --> |
| Can any periodic sequence be read on two controls? | [A six by six residue check](power_period.md) realizes every period with the two fixed moves and restores every other counter. | [Compiler](../lab/power_tape.py) · [Tests](../lab/test_power_period.py) <!-- claims power_period --> |
| Are the endpoint hypotheses discharged? | [Two complete proofs](power_period.md#what-lean-proves) cover arbitrary finite request lists and the same table repeated indefinitely. | [Residues](../proofs/TapePeriod.lean) · [Theorems](../proofs/TapeReadout.lean) <!-- claims tape_period tape_readout --> |
| How far do the finite tables extend? | [Every countable residually finite group](power_range.md) can occur as the entire set of outputs. For infinite groups even a bijection is possible. | [Finite Lean theorem](../proofs/TapeReadout.lean) · [Profinite indices](power_range.md#continuous-tables-on-profinite-integers) <!-- claims power_range power_marked power_continuous --> |
| Which infinite lists work without reordering? | [Periodic separation](power_range.md) is necessary and sufficient for a prescribed generating sequence. | [Lean](../proofs/TapeRange.lean) <!-- claims range_formal --> |
| Does the construction cover every countable residually finite group? | [Yes, including an arbitrary radix](power_range.md) for periods of separating projections in the infinite case. | [Full Lean proof](../proofs/TapeEnumeration.lean) <!-- claims range_exact --> |
| Can every outsider be distinguished by finite observations? | [Prescribe the closure](range_clock.md) with a sharp extra visit under balanced observations. | [Reflection checks](../lab/test_range_clock.py) <!-- claims range_clock range_balance --> |
| How does a prime-power constraint change the universal formula? | [Exactly multiples of p](power_prime.md) suffice at the stated addresses, with a sharp maximum order of the controls. | [Direct simulation](power_prime.md#a-check-at-the-prime-three) <!-- claims power_prime prime_range --> |
| How many slots buy a prescribed period? | [Exact prime-power minima](prime_slots.md) include a binary on/off table on 32 slots. | [Full replay](../lab/test_power_prime.py) <!-- claims prime_slots --> |

## How many slots does reversible play require?

| Question | Model result | Evidence |
|---|---|---|
| Can a finite kit hide every invalid return until time runs out? | [Distance deficits](delay_slots.md) give the exact slot count and a unique optimal distance profile. | [Lean](../proofs/DelayProfile.lean) · [Census](../lab/test_delay_slots.py) <!-- claims delay_slots delay_profile delay_census --> |
| What changes with more than one winning position? | [Sharp color counts](delay_colors.md) give bounded, polynomial or exponential growth. | [Enumeration](../lab/test_delay_colors.py) <!-- claims delay_colors delay_growth delay_pattern --> |
| Can every button undo itself? | [Pair demands](flip_colors.md) give exact slot minima. A missing branch forces linear growth for two buttons and exponential growth for more. | [Tests](../lab/test_flip_colors.py) <!-- claims flip_colors flip_growth --> |
| Can four ordinary states tax almost every reversible slot? | [Five presses](slot_peak.md) need 57 slots at worst. The binary extremizers are encoded by path borders. | [Lean arithmetic](../proofs/PeakCharge.lean) · [Tests](../lab/test_slot_peak.py) <!-- claims slot_peak slot_border peak_charge --> |
| Which paths need almost the full tree of slots? | [Compare pairs of prefixes](slot_peak.md#every-maximizer-with-more-colors) in quadratic time. | [Exhaustive checks](../lab/test_slot_peak.py) <!-- claims slot_paths --> |
| Can we verify the path policy and count its successes? | [Binary borders](slot_peak.md#the-exact-binary-maximizers) exactly characterize the normalized policies that retain every off-path word. | [Lean](../proofs/PeakPath.lean) <!-- claims peak_path --> |
| How many slots can a self-inverse button rule require? | [The whole ball](flip_peak.md) is necessary except at three short cases. | [Constructor](../lab/flip_peak.py) · [Census](../lab/test_flip_peak.py) <!-- claims flip_peak flip_line --> |

## What can we make with changing budgets?

| Puzzle | Prediction | Check |
|---|---|---|
| [Eight Plaques](assembly_budget.md) | Three vacancies allow a solution. Five cannot exchange the opposing sweeps. Six can. | [All proper subboards](../lab/test_assembly_budget.py) <!-- claims assembly_budget assembly_census assembly_loops --> |
| [Peg and dial](gear_map.md) | With an exact guide, one revolution requires 18 mm and two require just 10 mm. | [Guide and clearance](../lab/test_gear_map.py) <!-- claims gear_map gear_windows --> |
| [Three Chords](portal_cost.md) | The three thresholds of 80, 100 and 120 mm join solutions, fill a loop and fill a sphere. | [Integer calculations](../lab/test_portal_cost.py) <!-- claims portal_cost portal_integer --> |
| [Folding arm](fold_budget.md) | Identical cheapest motions can conceal a sphere of solutions that disappears in just one design. | [Lengths and lifetimes](../lab/test_fold_budget.py) <!-- claims fold_budget fold_intervals --> |
| [Afterglow](mirror_budget.md) | Six of 2,592 sliding card decks meet the timing condition. Five columns can program arbitrary flash schedules on distinct pairs. | [Search and compiler](../lab/mirror_budget.py) <!-- claims mirror_budget mirror_program --> |
| [Switchyard](dock_partitions.md) | Two quick tests predict only four docks. The wiring forces five. | [Dock census](../lab/test_dock_partitions.py) <!-- claims dock_partitions dock_gap dock_census --> |

The Lean checks cover discrete records, state counts, algebraic conclusions and recovery from finite samples. The proofs about continuous motion and ideal linkages are separate. The physical constructions still need hardware trials.

## Evidence to reproduce

From the repository root use Python 3 and its standard library. The default lab suite includes smoke tests for the larger searches. The commands below reproduce additional experiments without keeping generated data.

~~~console
python -B lab/mission_search.py --mode challenge
python -B lab/mission_search.py --mode verify
python -B lab/face_atlas.py
python -B lab/winding.py 2
python -B lab/test_face_trade.py --full
python -B lab/test_face_twin_census.py --full
python -B lab/test_incidence_assembly.py --full
python -B lab/memory_search.py --mode verify
python -B lab/test_memory_cuts.py --full
python -B lab/dock_rank.py --entries 3 --link pinched
python -B lab/gate_transport.py 3 --compact
python -B lab/slider_stack.py --at 1/2
python -B lab/filtration.py --turns ++
python -B lab/filtration.py --turns +-
python -B lab/test_bare_diagrams.py --full
python -B lab/test_dock_partitions.py --full
python -B lab/mirror_budget.py --mode verify
python -B lab/fork_gap.py
python -B lab/fork_gap.py --pointed
python -B lab/test_fork_gap.py
python -B lab/test_partial_forks.py
python -B lab/check_station.py
python -B lab/check_gate.py
~~~

The last two commands need Lean 4.12. The station check reports axiom dependencies for 526 named conclusions in thirty-one modules. [Read the gate proof coverage](face_trade.md#lean-evidence-and-where-the-proof-stops) before citing it. The [general theorem](../proofs/GateLink.lean) connects the actual top faces with the exact timing counts. The [lower bound](../proofs/GateTiming.lean) and individual small cases complete the discrete evidence. The transfer to physical motion uses separate mathematical arguments. <!-- claims gate_threshold gate_link gate_timing gate_boundary gate_parity gate_small gate_four gate_cycles -->

For the rest of the catalog see the [puzzle inventory](manifestations.md). To find a proof by identifier use `python -B lab/catalog.py gate_link --related`.
