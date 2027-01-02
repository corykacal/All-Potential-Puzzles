# Routes that fail

Read this before trying a shortcut. Each entry names what was tried, why it fails and what to use in its place. [INDEX.md](../INDEX.md) explains the step codes.

### two_copies_full_square
- tried: Keep the full shape of a puzzle with two stored copies of the switches.
- why: Two copies leave the filled square unfilled. The number of copies has to exceed the dimension.
- where: research/universal/compact_compiler.md; proofs/TwoCopy.lean `two_copies`
- instead: compact_topology with at least dim+1 copies. Two copies are enough for solutions and move counts.
- for: M

### instant_rod_change
- tried: Lift every plate path without slowing down or changing any plate reading.
- why: For the clause a or b, the two successive open edges from 01 through 11 to 10 require disjoint closed sets of rod positions. There is no continuous lift at that speed.
- where: research/universal/plate_paths.md
- instead: Use the inverse on fixed-endpoint path classes from `plate_equivalence`. An edge walk can wait at the common vertex.
- for: M D

### rough_print_loops
- tried: Transfer all loops from the nominal box by bounding an arbitrary print between full and trimmed cells.
- why: Matching tabs on a plate and two walls create a loop detected by winding around a missing point. The relative size of the tabs can tend to zero while whole placements retain the same reachability.
- where: research/universal/plate_paths.md; lab/test_plate_paths.py
- instead: Use the integer box covers and the sharp bound of `plate_trim` when all solution classes matter.
- for: M T

### every_orientation
- tried: Count all legal rigid placements of the closed plate box as the puzzle.
- why: A half-turn of the rod in the one-clause box exchanges its end bars and moves the arm to the other layer. A false reading fits in a component unreachable from the true seat.
- where: research/universal/plate_turns.md; proofs/PlateReverse.lean `other_assembly`
- instead: Take the components reached from correctly assembled seats. Their entire topology is controlled by `plate_turns` and `plate_turn_gaps`.
- for: M

### uniform_turn_gap
- tried: Use a fixed fraction of one cell as the permissible trim for freely turning plates of every length.
- why: A tilt of sine one over the plate width changes the stroke by a whole cell from one end to the other. At trim 5/(8m+2) the two end arms clear together. One family of motions joins the two incompatible settings of a two-switch example and contracts the solution hexagon of a three-switch example.
- where: research/universal/plate_turns.md; proofs/PlateTilt.lean
- instead: Use the design-specific threshold of `plate_turn_gaps`. The sharp uniform bound `plate_trim` applies only to sliding.
- for: M T limit

### plain_gate_bits
- tried: Store each gate of the circuit in one ordinary hidden bit.
- why: Changing an input strands the stored values, so legal moves are lost.
- where: research/universal/compact_compiler.md
- instead: compact_circuit, whose copies can be rewritten one at a time.
- for: M

### crossbar_connectivity
- tried: Use the plain crossbar compiler for every small formula.
- why: It keeps the legal settings but can disconnect the hidden positions behind one setting.
- where: research/universal/levels.md; research/universal/crossbar.md
- instead: clause_mechanism
- for: M

### pair_rules_alone
- tried: Compile every rule on switches without loose or hidden parts, using contacts between pairs.
- why: Two-position plates with contacts between pairs express only rules on pairs.
- where: research/universal/two_keys.md
- instead: pair_relay for more positions or hidden bars, and clause_mechanism for turning-free plates.
- for: M

### one_hidden_bar
- tried: Enforce "at least one of k" with one hidden bar on its own straight track.
- why: One bar never suffices for three or more two-position switches. Exactly two thirds of k, rounded up, are needed. A hidden piece carried by a switch is not covered.
- where: proofs/PairGates.lean `one_hidden_bar`; proofs/HiddenTeams.lean `least_hidden`; research/bars/hidden_two_thirds.md
- instead: pair_relay, two_thirds_hidden or arrow_chain
- for: M

### no_idle_loops_by_pairs
- tried: Remove every idle loop by a better arrangement of parts with one coordinate each and contacts between pairs.
- why: A rule that forbids one of eight settings of three switches always leaves a loop that cannot be shrunk.
- where: research/bars/idle_loop.md
- instead: Contacts of three parts or parts with two coordinates, as in clause_mechanism.
- for: M

### short_third_bar
- tried: Play every graph with a third bar of two positions.
- why: Three houses and three wells already fail.
- where: proofs/TwoPositions.lean `three_needed`
- instead: one_maze with three positions.
- for: M

### one_way_moves
- tried: Build a one-way move in a machine whose single piece moves can all be undone.
- why: Every play of such a machine runs backward, so each puzzle move could be undone.
- where: proofs/UniversalPuzzle.lean `machine_iff_undoable`
- instead: A further resource such as a ratchet, gravity or friction, which needs its own model.
- for: M limit

### one_meter_exact
- tried: Read exact prices from one scalar travel meter.
- why: A filled square already breaks the four-point inequality.
- where: research/universal/one_dial.md; proofs/ScalarMeter.lean `one_meter_fails`
- instead: two_readings
- for: A-

### fixed_meter_count
- tried: Show that a constant number of capped travel meters reaches every finite homotopy type.
- why: Closed hyperbolic manifolds of growing dimension need ever more meters.
- where: research/universal/travel_meters.md
- instead: Let the number of meters grow with the complex.
- for: C

### raw_travel_prices
- tried: Keep exact nominal prices with loose parts by charging raw travel.
- why: Play inside the clearance shortens a path, so closed budgets include solutions that should be too expensive.
- where: research/universal/loose_distance.md; research/universal/loose_recipe.md
- instead: windowed_distance, or the true least prices where they are known.
- for: E

### unrestricted_recipe
- tried: Take the free_plate recipe as it stands as an exact distance device.
- why: The recipe allows bad devices, and forbidding contact removes paths at closed budgets.
- where: research/universal/loose_recipe.md
- instead: windowed_distance
- for: E

### hide_plate_followers
- tried: Get hidden information by covering the followers of the lane plate.
- why: A hidden follower can block the plate and its state can be felt with a few short pushes.
- where: research/universal/hidden_parts.md
- instead: opaque_box
- for: B

### silent_block
- tried: Let a forbidden command do nothing and give no sign.
- why: Unless the command with its blocked states left alone is a permutation, motion cannot do it. A blocked push also tells the player something and can be pulled back.
- where: research/universal/hidden_parts.md
- instead: opaque_box with the corrected puzzle.
- for: B

### instant_partial_command
- tried: Read only a shared controller and let every play leave without a wait.
- why: If the same signed command is legal at one state and not at another with the same controller pose, the controller cannot leave at once for both.
- where: research/universal/one_dial.md
- instead: one_machine_six with a wait.
- for: A D

### straighten_all_bars
- tried: Prove that loose bars cannot cheat by moving all shifts straight back to zero at once.
- why: With more than about 0.05 mm of drift a pin can hit a round corner on the way.
- where: research/universal/crossbar_tolerance.md
- instead: Round every bar to its nearest stop. All nearest positions are legal, and motions can be reversed.
- for: T

### bar_dropped_level
- tried: Drop a long bar straight down into sliders and let every prong test its own slider.
- why: The proof needs a level bar. A leaning bar brings one end in alone once about 0.4 mm of height is lost.
- where: research/universal/punched_card.md; lab/manifest/punchcard/tip.py
- instead: Let all teeth go in by one turn of a key, or guide both ends of the bar over a long way. Neither is checked.
- for: M T

### bridge_one_cell
- tried: Hold a loose island of a three rod maze by a thin wall across one corridor cell.
- why: The wall closes that cell for every value of the third coordinate, so moves are lost.
- where: research/universal/hole_free.md
- instead: whole_faces without loose walls, or hidden_slider with one hidden part.
- for: M T

### post_between_faces
- tried: Hold the islands of two opposite faces by a post through the cube.
- why: The other two rods sweep the inside and hit the post.
- where: research/universal/hole_free.md
- instead: whole_faces or hidden_slider.
- for: T

### every_polyhedron_by_contacts
- tried: Cut out an arbitrary compact polyhedron in pose space by finitely many contacts and get all complexes of dimension three at once from their embedding in six-space.
- why: On the screws q = omega every station reads an invertible linear map, so the centre of a small hollow tetrahedron is enclosed everywhere and no contact can forbid it. The failure survives small changes.
- where: research/universal/one_body_three.md
- instead: Place the shape in the tied five-space, where no such screw space exists, or use the convex surface of four_space_body.
- for: A

### parts_times_length
- tried: Unwind every play in a number of operations proportional to its length times the number of parts, asking the rules on the way.
- why: With arbitrary rules two bars and a play of 3n steps already need n(n-1) questions about pairs of places.
- where: research/universal/unwind.md
- instead: unwind_cost, which counts gaps in place of parts, or prepares the rules of straight bars first.
- for: cost

### reverse_by_pairs
- tried: Play a puzzle in which a loop equals its own reverse, or has finite order, with parts on tracks and rules between pairs.
- why: Such a closed play would be shrinkable already.
- where: proofs/Unwind.lean `never_reverses` `repeat_shrinks`
- instead: A part with two coordinates, as in `one_body`, or rules on three parts.
- for: M limit

### three_bars_as_part
- tried: Replace a part on a graph inside a larger machine by the machine with three bars that plays any graph.
- why: The other parts have to learn the position from single bars. A straight bar can tell at most two positions of a graph without cut vertices, so at least n/2 bars are needed.
- where: research/universal/branched_tracks.md
- instead: straight_bars
- for: M

### bar_counts_for_dials
- tried: Carry lower bounds on the number of straight bars over to dials.
- why: One hidden dial with three places serves three switches, where two hidden straight bars are needed. Plays, solutions and loops carry over, numbers of parts do not.
- where: research/universal/branched_tracks.md; research/bars/hidden_two_thirds.md
- instead: Divide the bound by the number of bars that straight_bars needs for one dial.
- for: M bound

### shorter_guards
- tried: Keep the rings but let each place forbid only one place of another bar, for instance "bar i-1 is not out" in place of "bar i-1 is in".
- why: The track gets short cuts. With three bars the distance falls from 14 to 6.
- where: research/bars/long_plays.md
- instead: rings_length, where a bar at half names the exact place of every earlier bar, or contact_chain.
- for: M cost

### product_of_long_plays
- tried: Multiply two lengths by letting a fast machine run between any two moves of a slow one, to show that the growth rate has a limit.
- why: While the fast machine runs the slow one must stand still, also with bars half way. Conditions on pairs hold a bar at 0 or 2 by forbidding 1, but they cannot hold it at 1 without forbidding both 0 and 2, which needs a bar that knows the pose.
- where: research/bars/long_plays.md
- instead: Theorem 3 there, which adds one bar at a time.
- for: cost bound

### corner_as_only_cause
- tried: Treat the seven-of-eight corner as the only cause of hidden loops in machines with pair contacts.
- why: It is the only cause through four switches and for rules without loops, but a rule on seven switches without a corner still forces a hidden loop.
- where: research/universal/curvature_rule.md
- instead: Test for a double crossing as well, see double_crossing and bridge_gates.
- for: M limit

### klein_bottle_rule
- tried: Find a rule without a seven-of-eight corner whose loops contain the group of the Klein bottle, which embeds in no right-angled Artin group.
- why: A wall kept by a power of a loop is kept by the loop itself, because every wall belongs to one switch. This excludes the group.
- where: research/universal/curvature_rule.md
- instead: double_crossing, which needs no property of the group.
- for: M limit

### group_test_enough
- tried: Decide from the loop group of a rule whether a machine without hidden loops exists.
- why: The loops of bridge_gates form the integers, and still every exact machine with pair contacts hides a loop.
- where: research/universal/curvature_rule.md
- instead: Look at the walls in the universal cover.
- for: M limit

### crossing_and_touching
- tried: Show that two walls that cross in one place and touch in another force a hidden loop.
- why: A rule on five switches with 15 settings has such walls, and one hidden part with seven places on a circle repairs it.
- where: research/universal/curvature_rule.md
- instead: double_crossing asks for crossings on both sides of a translate that only touches.
- for: M

### wall_graphs_with_loops
- tried: Use the hidden parts of median_machine, one on the graph of regions and walls of each switch, for a rule whose complex has a loop.
- why: Places can meet in pairs without a common point. For the three-switch rule that forbids 000 and 111 the machine gets isolated poses that show 000 and 111.
- where: research/universal/curvature_rule.md; lab/curvature_rule.py
- instead: graph_part for single rules. A general construction is open.
- for: M

### plate_with_one_bar
- tried: Carry every complex of dimension two with one sliding plate and one straight bar or ring.
- why: All positions then lie in ordinary space, so first homology has no torsion and the projective plane is impossible.
- where: research/universal/planar_part.md
- instead: planar_part, a track with one branch or a second bar.
- for: M limit

### shared_walls_rise
- tried: Turn a page while the point stands on any wall inside it.
- why: The inner walls are carried along and each room is filled on its own, which kills every loop.
- where: research/universal/planar_part.md
- instead: Turn pages only on their outlines. This needs a station between closed and fully turned.
- for: M

### private_station_per_page
- tried: Give every page its own arm in the plane of two straight bars, each arm with a station of its own.
- why: With one station of its own per arm, the arms from one center can have it only at the left, right, top and bottom ends. So at most four arms fit.
- where: research/universal/planar_part.md
- instead: Let pages that do not meet share an arm. Three arms serve every complex of dimension two.
- for: M

### manifold_with_2d_bars
- tried: Realize a closed hyperbolic surface or manifold of dimension d with 2d straight bars, using longer tracks.
- why: With 2d bars the homology in degree d is spanned by products of d flat rings, so the only closed d-manifold is that torus.
- where: research/universal/manifold_bars.md
- instead: 2d+1 bars. Five bars give every orientable surface of genus at least two.
- for: M limit

### davis_space_itself
- tried: Take a homology sphere for the halfway rule to get a closed manifold not covered by Euclidean space as the pose space itself.
- why: The pose space has cone points that are not manifold points. Only its homotopy type is that of the manifold.
- where: research/universal/manifold_bars.md
- instead: Use a true sphere for a manifold, and state the other case up to homotopy.
- for: M

### level_bar_ends
- tried: Make "push every bar until its end is level with the frame" the goal of a puzzle with crossed bars (Flush).
- why: Level ends do not read as a win. AI judges who saw only the pictures gave it 3.9 of 10. The mechanism works and its solids pass the digital checks, so only the goal fails.
- where: lab/flush-drawers/README.md; research/puzzles/puzzle_ranking.md
- instead: Let something open, come out or become whole. Drawers uses the same bars to free a gem.
- for: example

### tilt_reset_with_coin
- tried: Bring the bars and the coin of a tilt box with an open slot to one start by a fixed series of side tips, with the coin inside.
- why: None of 40 candidates passed the complete check over all legal layings, although random trials had suggested that they work.
- where: lab/landslide/README.md
- instead: Keep the coin in the hand, bring the bars home with two rounds of left, back, right, front, then drop the coin in.
- for: example
