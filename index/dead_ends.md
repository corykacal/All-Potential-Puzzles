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
