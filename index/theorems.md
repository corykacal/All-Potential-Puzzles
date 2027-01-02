# Theorems that serve the universal theorem

[INDEX.md](../INDEX.md) explains the step codes, the status words and how to search. `needs` names other entries, Lean files in `lean.csv` or claims in `research/families.csv`. Keep each field on one line.

## Compact compiler

### compact_circuit
- status: written
- where: research/universal/compact_compiler.md; lab/check_compact_compiler.py
- says: If a circuit C decides which settings of n switches are legal, there are O(n+|C|) hidden bits and O(n+|C|) clauses of at most three literals whose solutions show exactly the legal settings, have connected hidden fibers, join two settings exactly when the puzzle does, keep the least number of visible moves, and form a complex homotopy equivalent to the move graph.
- limits: Logic only. Hidden moves are free and each visible move can need about n+|C| of them. Topology is that of the graph of moves, not of commuting squares.
- for: M

### compact_topology
- status: written
- where: research/universal/compact_compiler.md; lab/check_compact_compiler.py
- says: If a circuit D decides which faces [y,z] of the cube are legal and m is at least dim X(R)+1, then O(m(n+|D|)) hidden bits and O(m(n+|D|)+m^2 n) clauses give a complex homotopy equivalent to the cubical complex X(R) through the reading. For each fixed dimension a circuit for the legal settings is enough.
- limits: Testing a face is a coNP question for a general circuit, so full topology at polynomial size from C alone is open. Two copies fail for one full square.
- for: M
- needs: compact_circuit quillen_fibre

### clause_splitting
- status: written
- where: research/universal/compact_compiler.md
- says: Splitting a long clause into clauses of three literals with new hidden bits is a homotopy equivalence of the cubical complexes, also over every fixed reading.
- limits: The equivalence is due to Schnider and Weber (`solution_topology` in known.md), Lemmas 2.4, 2.5 and 2.7. New here is that it holds over each fixed reading.
- for: M
- needs: quillen_fibre

### compact_lean
- status: lean
- where: proofs/CompactMachine.lean `compact_machine` `circuit_machine` `every_puzzle`; proofs/TwoCopy.lean `two_copies` `written_rules`
- says: A rule with h formula bits and m clauses on n switches becomes a machine with 16n+4h+4m+5 hidden bits and 20n+8m+2 rules of at most three pieces. From g gates it takes 16n+16g+9 hidden bits and 20n+24g+10 rules. Solutions, visible lengths and connected fibers are kept, for every set of legal settings.
- limits: Logic only, with no solids, friction or hidden prices.
- for: M

### universal_puzzle_lean
- status: lean
- where: proofs/UniversalPuzzle.lean `machine_iff_undoable` `one_box` `small_machine`
- says: A finite puzzle, even one where a move shifts many parts at once, is a machine of two-position pieces moved one at a time with rules of at most three pieces exactly when every move can be undone. Plays with k changes of the reading match solutions with k moves. One box with a switch per pair serves all puzzles on N positions with 12N^2+28N+4 further pieces. With g NAND gates telling same or joined positions it takes 4n+3g+4 pieces and a k-move solution needs at most (k+3)(4n+6g+6) piece moves.
- limits: Logic only. It does not exclude idle loops and it does not build the pieces. `clique_box` does the work of `one_box` with far fewer pieces. A one-way move excludes every machine of this kind. That plans which flip one switch at a time can be hard is known (`unary_planning` in known.md).
- for: M limit

### clique_box
- status: written
- where: research/universal/universal_puzzle_prior.md; lab/clique_box_check.py
- says: For N at least four, one list of rules on at most three pieces serves every puzzle on N positions whose moves can be undone. It has a switch for each pair of positions and 2N-3 other pieces, in N(N-1)/2 + N-2 rules. Two positions may be on together only when their switch allows it, at least one is on, and the reading is the least one that is on. From every hidden state a play with k changes of the reading exists exactly when the puzzle has a play with k moves. No box uses fewer switches.
- limits: Logic only and not in Lean. A program checked all graphs on up to five positions. The long rule is split as a chain, so a move can need about N hidden moves. A balanced split should need about log N and is not checked.
- for: M bound

### loops_kept
- status: lean
- where: proofs/LoopsKept.lean `every_puzzle_keeps_loops` `rods_keep_loops` `split_keeps_loops` `same_loops` `no_loops` `two_places_fail`
- says: Every set of legal settings of n two-place pieces has a machine of plates and rods with the same solutions of every visible length and the same loops, so the same fundamental group. A rod slides in two directions and each condition is about one plate and one rod. Each illegal setting costs n+1 hidden plates and n+2 rods. Cutting long rules and giving each short rule one rod keep the loops of any given list of rules. Parts with two places each and conditions about two parts cannot do this.
- limits: Logic only, with no solids. Loops only, not higher holes. Size follows the number of illegal settings or the length of the rules, not a circuit. Hidden moves are free.
- for: M

### clause_mechanism
- status: written
- where: research/universal/triangle_selector.md; lab/triangle_selector.py
- says: Every conjunction of clauses on one, two or three sliders has an ideal mechanism with one bar per slider and one translating plate per clause whose whole configuration space is homotopy equivalent to the cubical space of legal settings.
- limits: Plates may translate but not turn. Travel length is not kept.
- for: M T

### crossbar_grid
- status: written
- where: research/universal/crossbar_retract.md
- says: For crossed sliders and notched wheels, each with at least two stations, and with collision radius between one half and one pitch the continuous legal space strongly deformation retracts onto the grid cells with legal corners.
- limits: Parts are ideal and move separately, so a flip that drops several parts at once is not covered. Travel distance can change.
- for: M T

### compact_solid
- status: written
- where: research/universal/compact_compiler.md; research/universal/triangle_selector.md
- says: Every rule with a polynomial circuit has an ideal mechanism of polynomial size with constant clearance that keeps legal settings and connections, and the topology too when legal faces can be tested.
- limits: Combines two written proofs and was not checked as a whole. Guides forbid turning. The clearance belongs to the ideal model. Whether the closed mechanism can be assembled, and works for every part within a tolerance, is not shown (`two_handed_assembly` and `toleranced_assembly` in known.md).
- for: M T
- needs: compact_circuit compact_topology clause_mechanism

### universal_box
- status: lean
- where: proofs/UniversalBox.lean `universal_box` `same_puzzle` `box_opens`; lab/check_universal_box.py; research/universal/two_keys.md
- says: For every n there is one fixed closed box of unit-cube solids with n two-place plates and one loose comb. For every set of legal settings one exchanged loose key makes it the same puzzle, and plays with exactly k plate moves match solutions with exactly k moves. The walls of the box and every moving part are one piece. Two flat cuts divide the walls into three layers that are one piece each, and single slides put the layers and the loose parts together from any distance, with every legal setting.
- limits: Parts slide by whole cells, one at a time, and do not turn. The size follows the number of positions, and by counting some key needs 2^n cells. The box has to be opened to exchange the key. What holds its layers together is not treated.
- for: M A

### one_key
- status: lean
- where: proofs/OneKey.lean `one_key` `one_key_two_axes` `five_regions` `no_drawing`; research/universal/two_keys.md
- says: With pushes of one cell, one loose part is not enough. Take seven pieces with two places that are one cell apart and allow a position exactly when one or two of them are pushed in. No box of unit-cube solids with one plate for each piece and one loose key of any shape is the same puzzle, also when groups of parts slide together. With `universal_box` two is the exact number of loose parts for pushes of one cell. When the plates use only two of the three axes, five plates are enough for the same conclusion. The lemma `five_regions` stands on its own: five connected regions of the plane grid cannot be joined two by two by ten connected regions that avoid all others.
- limits: Only pushes of one cell. For longer pushes the answer is different. There one loose bar that stays level and a fixed card play every list of single moves (`punched_card`, written and not in Lean). Parts do not turn and have no gaps. The smallest number of pieces for which one key fails is open.
- for: M limit
- needs: plane_drawing_parity universal_box

### grid_motion
- status: lean
- where: proofs/GridMotion.lean `glide_iff_rounded` `glide_iff_whole` `whole_steps` `glide_iff_single` `hook_needs_groups` `printed_iff_whole`; research/universal/two_keys.md
- says: For parts made of unit cubes that only translate, a continuous motion joins two arrangements exactly when steps that slide a group of parts one full cell along one axis join the rounded arrangements. Shapes, sizes and the number of axes are free. Rectangular blocks can move one at a time. A motion in n small steps needs at most 2n whole steps for every axis. Printed parts, a little smaller than their cells, reach the same whole arrangements as long as one gap for every moving part and one more add up to less than a cell.
- limits: Parts only translate, so tilting within the gaps is not covered. Parts that never move sit at whole places. Hooked parts need group steps. A continuous motion gets no bound on the number of steps, and loops and travel distance are not covered. The nearest earlier result is `hard_squares` in known.md. It covers equal squares in a rectangle and keeps the loops and the shape of the whole space, not only what can be reached. `sliding_squares` rounds the motion of equal squares in the plane. Other shapes and sizes, more axes, hooked groups, gaps and the converse for all of them are added here.
- for: M T

### punched_card
- status: written
- where: research/universal/punched_card.md; research/universal/punched_card_review.md; lab/check_punched_card.py; lab/manifest/punchcard/exact.js; lab/manifest/punchcard/test.js; lab/manifest/punchcard/meshes.py
- says: Every list of rules of the form "slider i moves between two neighboring places while the others stand in given sets" is a tray with one slider for each piece, one loose bar and one fixed card. A hole in the card switches on one rule. Plays with k pushes match solutions with k moves. The sliders and the bar are the same for all cards. The tray grows by one dock for each rule.
- limits: The bar stays level and does not turn. In the drawn parts a leaning bar slips past a stop once about 0.4 mm of height is lost (lab/manifest/punchcard/tip.py), so they should not be printed. Bar travel is not counted. A tray that takes every card for n two-place sliders has n 2^(n-1) docks. Moves can be undone and change one slider. No print has been made.
- for: M T

### plates_on_rods
- status: lean
- where: proofs/PlatesOnRods.lean `rules_box` `every_box` `circuit_box` `machine_box` `box_iff_undoable` `undoable_of_box` `pushes_play` `steps_route` `box_opens`
- says: Every list of m rules of at most three pieces each on N two-place pieces is a closed box of loose unit-cube solids with one flat plate for each piece and one rod for each rule. It shows exactly the legal positions, and plays with exactly k visible slides match solutions with exactly k moves. Pushing several parts at once gains nothing. The walls are one connected piece and so is every part, and the outside measures 8m+N+3 by 3N+2m+3 by N+7 cubes. One level cut through the walls and the plates opens the box. Then every piece lifts straight up past the pieces that are still in place, so the box is filled from above. From a circuit with g gates on n switches the box has 37n+40g+19 parts. A finite puzzle whose moves change many parts at once is such a box under a reading of the plates exactly when every move can be undone. With `grid_motion`, continuous sliding joins two full arrangements exactly when the puzzle has a solution, also for printed parts a little smaller than their cubes when one gap for each part and one more add up to less than a cube.
- limits: Parts are whole cubes and never turn, and a rod has room to tilt in its windows. To put the box together every plate is cut in two, and how its halves are joined is not treated. Friction, larger gaps and a way for the hand to reach the plates are not treated. Hidden slides are not counted and loops are not treated. That the hidden settings have to be joined and shared is known (`solution_graphs` in known.md).
- for: M
- needs: compact_lean universal_puzzle_lean grid_motion

### plate_equivalence
- status: lean
- where: proofs/SlidingPlates.lean `sliding_iff` `Cubes.choice_on_face`; proofs/PlateHomotopy.lean `plate_equivalence` `stop_fixed` `fiber_contracts`; proofs/PlatePaths.lean `read_path` `every_class` `path_classes` `loop_contracts`; research/universal/plate_paths.md
- says: Reading all plate positions in the sliding box is a homotopy equivalence onto the filled cubes of legal settings. For any two full arrangements the reading induces a bijection on paths up to continuous deformation fixing both ends. This includes loops at any pose. With the plates held at any legal reading all rod choices contract in place.
- limits: Exact unit-cube geometry with a fixed wall and translations only. The reading includes helper plates. Following a prescribed time schedule can fail even for a single clause. See `plate_trim` for controlled gaps and `plate_graph` for a further reading into a graph.
- for: M
- needs: plates_on_rods grid_motion

### plate_turns
- status: written
- where: research/universal/plate_turns.md; proofs/PlateTurns.lean `slot_lock` `end_patch` `stop_blocks_roll` `arm_lane` `unroll`; proofs/PlateReverse.lean `other_assembly`
- says: Allow arbitrary simultaneous proper rigid motions. At zero gap the union of components reached from legal whole placements strongly deformation retracts onto the sliding space while fixing the plate readings. Reading the plates keeps all homotopy groups and all fixed-endpoint path classes. In particular the reversible graph box keeps its reduced solution words.
- limits: Closed housing and contact allowed at zero gap. The assertion for every possible assembly is false even for one positive unit clause. Installing the rod end for end admits the negative reading in a different component. Lean checks the local inequalities and the reversed fit. The confinement and deformation are written proofs.
- for: M T
- needs: plate_equivalence plate_graph

### independent_gaps
- status: written
- where: research/universal/plate_turns.md
- says: In a compact semialgebraic region let a semialgebraic family of sets contain a common closed semialgebraic subset A and grow under coordinatewise increases of nonnegative parameters. If every limiting pose as the parameters vanish belongs to A then every sufficiently small member strongly deformation retracts to A. The deformation can respect any fixed finite list of closed semialgebraic tests.
- limits: Continuity is in pose and time at fixed parameters. The proof uses nested arcs in marked triviality pieces and an explicit cutoff to fix A pointwise. A rational sufficient threshold can be found by real quantifier elimination for rational data.
- for: M T
- needs: finitely_many_maps marked_families

### plate_turn_gaps
- status: written
- where: research/universal/plate_turns.md; proofs/PlateTilt.lean `footprint` `chamber` `left_arm` `right_arm` `finish` `common_gap`
- says: For each fixed plate box with independent inward trims of a fixed cover the assembled equivalence persists under unrestricted turns for all sufficiently small trims. A calibration of the plate centers gives an equivalence. No positive trim is safe uniformly in size. With m rods a retreat of 5/(8m+2) and tilt of sine at most 1/(8m+2) suffice to join two nominal components or kill a nominal loop.
- limits: The threshold depends on geometry and cover. Arbitrary fine features between nominal and trimmed shapes can add loops even to a single plate although sufficiently small defects cannot merge nominal classes for a fixed design. Lean checks the long-plate inequalities. The homotopy and winding arguments are written.
- for: M T limit
- needs: plate_turns independent_gaps plate_trim

### plate_turn_bound
- status: written
- where: research/universal/plate_turn_bounds.md; proofs/PlateMargin.lean `near_row` `side_column` `vertical_band` `separated_probes`; research/universal/plate_turns.md
- says: For N plate slots and m rods put L = max(8, 8m+N+2, 3N+m+2, N+5). Arbitrary shapes inside the nominal ones retaining each cell core trimmed by 1/(10^6 L) preserve reachability between seats and cannot merge different nominal classes under free rigid motion. The reciprocal length order is sharp across designs.
- limits: Extra loops remain possible. The number is a conservative geometric bound for one direction. Full equivalence uses the fixed cover and a possibly smaller threshold of `plate_turn_gaps`.
- for: M T bound
- needs: plate_turns plate_turn_gaps

### plate_turn_budgets
- status: written
- where: research/universal/plate_turns.md; research/universal/plate_paths.md; research/universal/loose_distance.md
- says: For every sufficiently small independent trim in the free graph box a finite menu of progress calibrations contains one giving a contractible component of physical solutions per affordable reduced walk at every budget. The measured intervals can occupy arbitrarily close to the entire progress range.
- limits: Select a calibration for the given trim. The endpoints display vertices. Contact is allowed and cost is length on the calibrated graph. No raw travel price for the parts is asserted.
- for: M T cost
- needs: plate_turn_gaps plate_budgets windowed_distance marked_families

### plate_complex
- status: written
- where: research/universal/plate_turns.md; research/universal/plate_paths.md
- says: A finite nonempty simplicial complex on n vertices with f nonempty faces and p incomparable face pairs occurs as a strong deformation retract of a box with f+1+2 max(f-3,0)+p+ceil(n/2) moving solids. The same embedded copy works for all sufficiently small independent trims of a fixed cover under unrestricted rotations.
- limits: Union of components reached from ordinary seats. The construction uses the explicit face list. The last ceil(n/2) rods store coordinates on the embedded copy and can be omitted for homotopy equivalence alone.
- for: M T
- needs: plate_turn_gaps visible_plate_classes solution_topology cell_quotients

### visible_plate_classes
- status: written
- where: research/universal/plate_paths.md; proofs/LoopsKept.lean `every_puzzle_keeps_loops`
- says: For a table of legal switch settings, reading only the original switches of the plate-and-rod box is a homotopy equivalence onto their filled legal cubes. In every fixed-endpoint class between whole arrangements, minimum weighted visible travel equals the least weighted flip cost.
- limits: The table construction spends n+1 helper plates and n+2 rods per forbidden n-bit setting. The cost gives rods and helper plates weight zero. This conclusion uses the specific splitting of the table clauses.
- for: M cost
- needs: plate_equivalence clause_splitting loops_kept

### plate_graph
- status: written
- where: research/universal/plate_paths.md; proofs/NoIdleLoops.lean `small_exact` `plain_rules` `exact_circuit`; proofs/UniversalPuzzle.lean
- says: A nonempty reversible simple puzzle graph with distinct n-bit pictures and a g-gate NAND test of validity and adjacency is realized up to homotopy by a sliding box of 94n+10g+117 moving solids. Between arrangements showing vertices, solution classes are precisely walks modulo cancellation of immediate reversals. Every walk can be played with waits. For switch puzzles with filled squares, three copies of the compact compiler suffice to keep all path classes from a vertex circuit.
- limits: The graph construction uses one accepted orientation per move. Simply forgetting hidden plates can lose loops. Keeping the two-skeleton of a switch complex need not keep higher holes. The continuous graph and switch deductions are written proofs.
- for: M
- needs: plate_equivalence NoIdleLoops compact_topology cell_quotients

### plate_trim
- status: written
- where: research/universal/plate_paths.md; lab/test_plate_paths.py
- says: Cover nominal solids by integer boxes and independently retreat each face by at most d on movers and w on the wall. If 3d+w is below half a cell, inclusion of the nominal sliding space is a homotopy equivalence relative to whole placements. The bound is sharp. At equality two disconnected settings can join. Arbitrary fine detail within the same error envelope cannot merge nominal classes below the bound but can add arbitrarily many independent loops.
- limits: Axis-aligned translations only. Touching is allowed. The sharpness example uses two plates and two rods. The roughness example uses the one-plate box and modifies both wall and plate.
- for: M T
- needs: plate_equivalence kinematic_tolerance

### plate_budgets
- status: written
- where: research/universal/plate_paths.md
- says: In the graph box, at every budget on length traveled in the displayed graph, there is one contractible component of physical paths per affordable reduced walk. This holds for exact solids and under the controlled trim bound.
- limits: The two prescribed arrangements read vertices. Movement within a vertex is free. The price is computed from the graph reading and does not charge the distance moved by all plates.
- for: M T cost
- needs: plate_graph plate_trim cell_quotients exact_lane return_words

### free_rules
- status: written
- where: research/universal/free_plate.md
- says: Two loose solids in a connected enclosure, free to turn, realize every finite family of reversible partial commands with the exact clipped travel of a marker as the price.
- limits: Starts from assembled seats. Size can be enormous and raw travel is not exact.
- for: A E
- needs: free_plate lane_plate

### lane_rules
- status: written
- where: research/universal/lane_plate.md
- says: One plate in planar guides enforces any family of partial bijections under continuous joint motion. Every word lifts, every seated play decodes, and the least clipped travel is exact.
- limits: Ideal guides.
- for: A word
- needs: lane_plate

## One machine with every property

### one_machine_four
- status: draft
- where: research/universal/one_machine.md
- says: For every finite complex of dimension at most two with words as commands, four loose polyhedral movers in a connected enclosure keep the rules and the whole solution space up to deformation, and the least travel in each class of plays is the length of its reduced word.
- limits: Needs a reading of the full pose. Class prices are supported by ClassPrice in Lean, the geometry has no second reading.
- for: A
- needs: four_captive ray_hardware loose_path ClassPrice

### one_machine_six
- status: draft
- where: research/universal/one_machine.md
- says: Six movers do the same when only a controller shared by all states is read, and plays may leave after a wait.
- limits: Same as the four-mover theorem. Departure without a wait is impossible here by shared_controller.
- for: A
- needs: one_machine_four hidden_control departure_pause

### uncomputable_price
- status: draft
- where: research/universal/one_machine.md
- says: One fixed six-mover machine has no algorithm for the least price of a play in the class of an input word.
- for: A limit
- needs: one_machine_six word_problem

### few_bodies_easy
- status: written
- where: research/background/motion.md
- says: For a fixed number of freely moving and turning polyhedral solids with rational corners one decides in polynomial time whether two arrangements are joined. So no polynomial-time recipe turns every circuit rule and two of its solutions into such a machine with a fixed number of bodies, unless P = PSPACE.
- limits: Conditional on P and PSPACE being different. It does not exclude few bodies with very long descriptions, as in one_machine_four. The roadmap bound is cited.
- for: A limit
- needs: compact_circuit

### class_price
- status: lean
- where: proofs/ClassPrice.lean `class_price` `alike_price` `fibred_iff` `shortest_price` `controller`
- says: In every machine that reads into the fine rule space the least price of a class of plays is the length of its shortest word. Fibered is exactly the condition needed, and the controller label alone recovers the word.
- limits: Discrete model of the machine.
- for: A

### one_reading_fails
- status: reviewed
- where: research/universal/one_machine.md; research/universal/one_dial.md; research/universal/one_dial_review.md; proofs/ScalarMeter.lean `square_no_meter` `filled_polygon_no_meter` `one_meter_fails`
- says: On a compact simply connected region the variation of one continuous semialgebraic reading obeys the four-point inequality of a tree. So no single reading gives the exact price of a commuting square or a filled polygon.
- limits: A hole in the region removes the obstruction.
- for: A-

### two_readings
- status: reviewed
- where: research/universal/one_dial.md; research/universal/one_dial_review.md; proofs/ScalarMeter.lean `two_meters`
- says: Every finite connected complex of any dimension has two piecewise linear readings whose joint variation gives the exact edge distance between vertices. Two is the least number in general.
- for: A-

### one_reading_ratio
- status: draft
- where: research/universal/one_dial_review.md; lab/unified/A2_review_R6_examples.py
- says: The best factor for one reading on a filled n-gon is min(floor(n/2), n/3+1) for n at least 4. One reading is exact exactly when the graph of the universal cover is a block graph.
- limits: Found during the second reading and not read again.
- for: A- cost

### directed_price
- status: reviewed
- where: research/universal/one_dial.md; research/universal/one_dial_review.md
- says: A price from one reading with different rates up and down is a symmetric distance plus a potential difference, so directed prices obey the same four-point limit.
- for: A- cost

### departure_shape
- status: reviewed
- where: research/universal/one_dial.md; research/universal/one_dial_review.md
- says: Immediate departure from every pose limits the complex that is read. Where a graph branches with three ways, a wait is needed.
- for: A D
- needs: departure

### shared_controller
- status: reviewed
- where: research/universal/one_dial.md; research/universal/one_dial_review.md
- says: If one controller pose serves two states and a signed command is legal at only one of them, then not every play can depart without a wait.
- for: A D

### all_at_once
- status: reviewed
- where: research/universal/one_dial.md; research/universal/one_dial_review.md
- says: Through dimension two four loose movers with two readings of the full pose have rules, solution space, exact prices and departure after a wait at the same time.
- limits: Depends on the four-mover hardware theorem. Hidden information is not included.
- for: A A-
- needs: one_machine_four two_readings

### one_body
- status: reviewed
- where: research/universal/one_body.md; research/universal/one_body_review.md
- says: For every nonempty finite complex of dimension at most two there are one connected polyhedral body and one connected room whose whole captive region strongly deformation retracts onto a copy of it. So every finitely presented group is the group of closed motions of one loose body, and one fixed body in one fixed room has an undecidable loop question.
- limits: The three small repairs of the review are part of the note. Lean has the explicit contact list and its exact free set (`one_body_contacts`). The rods, the true rotation and the shape of the free space are only in the written proof. Prices and a bound on size are not treated.
- for: A limit
- needs: one_body_contacts

### one_body_contacts
- status: lean
- where: proofs/OneBody.lean `free_iff` `few_contacts` `window_only` `windows_apart` `window_needed` `contacts_escape`
- says: For every number of rooms and pages and every list of the rooms that each page shows, one explicit list of contacts read from one rigid body leaves free exactly a floor plan puzzle. At height zero the point is on a wall, above it the tilt shows one page, at full height the point is anywhere on the page, and each wall between the hall and a room of the page has one forbidden patch. No two patches meet, each is needed, every forbidden set is open in one direction, and the number of contacts is at most of order (n+1)(m+1)^2.
- limits: A contact at s sees the exact motion q + w x s, the limit of long levers. Rods of finite size, true rotations and the homotopy type of the free set are not in Lean.
- for: A

### exact_projection
- status: lean
- where: proofs/StepGraphs.lean `project` `lift` `reach` `exits` `neighbours` `homotopy`
- says: If a machine maps to a graph with connected fibers that can use every exit, every play projects, every walk lifts from every pose, and two plays are deformable into each other exactly when their walks are.
- limits: Graphs only, so the puzzle has no filled squares.
- for: A M

## Few bars and flat mazes

### one_maze
- status: lean
- where: proofs/OneMaze.lean `one_maze`; research/bars/three_mazes_lean.md
- says: Every finite graph is played exactly by three bars with rules between pairs. Two rules are one fixed comb and only one flat maze depends on the graph. The third bar has three positions, and each play deforms to one reduced walk.
- limits: The number of positions on two bars grows with the graph. Loose islands in the maze are not excluded.
- for: M example

### three_positions_needed
- status: lean
- where: proofs/TwoPositions.lean `three_needed` `threshold`
- says: With only two positions on the third bar some graph, such as three houses and three wells, has no such machine. Three is the least number that serves all graphs.
- for: M limit

### three_mazes
- status: lean
- where: proofs/ThreeMazes.lean `three_mazes`
- says: Every finite graph is played exactly by three pages, two free mazes and one fixed gate.
- for: M example

### whole_faces
- status: written
- where: research/universal/hole_free.md
- says: Every finite graph is the map of moves of three joined rods in a cube whose three faces are each one piece. With n vertices 2n+3, 4n-1 and 3n-1 positions suffice, and two faces depend only on n.
- for: M T

### knot_cube
- status: written
- where: research/universal/knot_cube.md
- says: Every knot, link and finite graph drawn in space is the position space of such a cube up to dead ends and a deformation of space.
- for: example

### small_cubes
- status: computed
- where: research/universal/hole_free_small.md
- says: The smallest cube with a loop has 2 by 3 by 3 positions, which is also proved. Two loops need 2 by 3 by 5 or 3 by 4 by 4, and K4 and the first nonplanar graph need 50 positions. With two positions in one direction at most floor((b-1)/2) floor((c-1)/2) loops occur.
- for: example bound

### missing_moves
- status: lean
- where: proofs/PairBoard.lean `board_distance` `board_connected`; research/bars/weave_board.md
- says: Keep a set of states in on each of two sides, at least one per side, with a post where two states are not joined. Different states of a simple graph at distance d are then exactly 2d+2 single changes apart, and the board connects two states exactly when the graph does.
- limits: Travel is not measured and the player keeps one bar in on each side. If no side of the board may be empty, crossing boards reach every finite homotopy type (`universal_hom` in known.md).
- for: M cost

### missing_moves_shape
- status: written
- where: research/bars/weave_board.md
- says: With posts inside the two sides as well, states at distance d are exactly 4d changes apart. The space of the board keeps the shape of the graph exactly when short cycles are absent.
- for: M cost
- needs: missing_moves

### no_hidden_bars
- status: lean
- where: research/bars/keep_one_in.md; proofs/ArrowBoard.lean `arrow_board` `arrow_board_short` `arrow_board_price`
- says: Any simple graph on n states is played by 2n bars with at most four places each and no hidden part. The machine is exact for the settings of the board with a post at every missing move, and different states at distance d are 2d+2 changes apart.
- limits: The version with the shape of the puzzle and its price 4d is a written proof in the note.
- for: M O

### bars_times_places
- status: written
- where: research/bars/relay_bars.md
- says: To play every graph on n named states the number of bars times the places of the longest bar is at least n, and 24n suffices for every number of bars from 3 to 6n-1. Two bars give only planar puzzles and bars with two places give only contractible pieces. So do bars of any length when every contact blocks only a corner (`corner_contacts`).
- for: M bound

### bars_without_names
- status: written
- where: research/bars/on_rails.md
- says: Without assuming how states are read the same product is at least 0.4n for large n when no two moves commute, and 26n suffices.
- for: M bound

### one_plate
- status: written
- where: research/bars/one_plate.md
- says: Two bars, a latch, a pin and 28 settable posts play all puzzles on eight states. If nothing can be set, a board with N bars that contains all puzzles on n states needs a longest bar of about 2^(n(n-1)/(2N)) places within a factor 4n^2.
- for: M bound

## Rules between pairs of bars

### pair_relay
- status: lean
- where: proofs/PairGates.lean `relay_exact` `orThree_exact` `two_short_bars` `one_hidden_bar`
- says: A row of 2m+3 three-position bars with m of them hidden is exactly "at least one of m+3". Bars with 2, 3 and 3 positions do it for three with nothing hidden. Two short bars cannot, and one hidden bar on its own fixed straight track never does it for three or more two-position switches.
- for: M O

### exact_cost
- status: lean
- where: proofs/PairGates.lean `cheapest` `distance`
- says: On an exact machine every price list for visible changes has the same least value as on paper.
- limits: Hidden moves are free.
- for: cost M

### two_thirds_hidden
- status: lean
- where: proofs/HiddenThirds.lean `two_thirds`; proofs/HiddenTeams.lean `least_hidden`; research/bars/hidden_two_thirds.md
- says: For k two-position switches with k at least 3, "not all off" with pair contacts needs exactly two thirds of k hidden bars, rounded up.
- limits: Both bounds are in Lean for hidden bars on their own straight tracks with arbitrary pair rules and unrestricted travel. One hidden cam with three angles replaces two bars for k = 3. If only the legal settings matter and not the motion, one hidden variable with k values is enough (`hidden_variables` in known.md). A hidden piece carried by a switch is not covered.
- for: M O bound

### arrow_chain
- status: lean
- where: proofs/ArrowChain.lean `arrows_exact` `arrows_positions` `arrows_short`; research/bars/or_bars.md
- says: k bars with at most four positions and 4k-4 positions in all enforce "not all off" with nothing hidden.
- limits: Lean covers exactness for every k, the 4k-4 positions for k at least 2 and the four places per bar. Three positions per bar suffice only through k=4. That limit and the least off positions 2, 5, 8, 11, 14, 16 for k from 2 to 7 are computed.
- for: M bound

### every_rule
- status: lean
- where: proofs/PairSwitches.lean `every_rule` `or_chain`; research/bars/pair_gates_lean.md; research/bars/three_positions.md
- says: Every set of legal settings of finitely many two-position switches has an exact machine with finitely many hidden straight bars and contacts between pairs only.
- limits: The number of hidden bars is finite and not small. One condition on k switches uses 3k-7 of them, and a rule can need exponentially many conditions.
- for: M

### idle_loop
- status: written
- where: research/bars/idle_loop.md
- says: If parts with one coordinate each and pair contacts realize exactly seven of the eight settings of some three switches, there is a closed play that changes nothing visible and cannot be shrunk.
- for: M limit

### smallest_lock
- status: computed
- where: research/bars/two_fit.md
- says: The smallest three-bar lock for "any two, never all three" has eight positions and three studs. Three bars realize all 256 rules on three switches and four bars all 65,536 rules on four, with nothing hidden.
- for: M example

### three_position_hardness
- status: written
- where: research/bars/three_positions.md
- says: With two positions per bar every helpful move is safe. With three positions, at most four contacts per bar and a planar contact graph of bounded bandwidth, reaching a pose is PSPACE-complete. The hard machines need a contact between two middle positions (`corner_contacts`). Hidden straight bars realize every set of legal settings of n switches.
- limits: The hardness is written and the bars are not laid out in space. Lean covers only the last sentence, see every_rule.
- for: M limit

### corner_contacts
- status: written
- where: research/bars/three_positions.md; lab/test_pair_gates.py
- says: If every contact blocks only a corner of two bars' positions, the shortest play between joined poses is the sum of the distances of the bars, and any legal step toward the goal is safe. Every connected piece, with all its cubes filled, is contractible. The number of positions is free. The graphs of such machines are exactly the finite median graphs, and the fewest bars is the lattice dimension (`lattice_dimension` in known.md).
- limits: Bars move one position at a time and every step can be undone. Checked on random machines with up to four bars.
- for: M limit

## Hidden information

### fiber_tracking
- status: draft
- where: research/universal/tracking_fibers.md
- says: When controls act by a Lie group and one fiber is incompressible, one command can follow a reading from every hidden pose exactly when the fibers are translates of each other.
- for: B
- needs: hidden_control

### euler_obstruction
- status: draft
- where: research/universal/tracking_fibers.md
- says: The Euler class of a closed oriented reading space must vanish on the pose space. So even spheres of dimension at least four, quaternionic projective spaces and the Cayley plane are never read this way by any number of rigid bodies.
- for: B limit
- needs: fiber_tracking

### surface_readings
- status: draft
- where: research/universal/tracking_fibers.md
- says: One free body reads every closed surface, two read the three-sphere, and SE(2d-1) reads every closed d-manifold. With reset on all requests only the torus remains among closed surfaces. Feedback helps only when an error is allowed.
- for: B example
- needs: fiber_tracking

### hidden_games
- status: draft
- where: research/universal/hidden_start_games.md
- says: The winning sets of hidden poses form one greatest family, and for reversible commands winning from a pose set reduces to whole fibers. Exact hidden reset is EXPTIME-complete even when commands commute, are reversible and work from everywhere.
- limits: Finite mechanisms. The note has the full table of cases. The polynomial-space argument for reaching a state without readings of success is published (`adaptive_synchronizing` in known.md).
- for: B limit
- needs: knowledge_sets

### opaque_box
- status: reviewed
- where: research/universal/hidden_parts.md; research/universal/hidden_parts_review.md
- says: A mechanism with at most 6n+|O|+1 moving bodies in an opaque housing has the same winning strategies as the finite puzzle with hidden state, after a correction that the theorem names.
- limits: Ideal guides, not loose parts. The review repaired one drawn part and limits the contract to prices w up to beta and beta up to 2w.
- for: B

### opaque_limits
- status: reviewed
- where: research/universal/hidden_parts.md; research/universal/hidden_parts_review.md
- says: Clues arrive in order along a motion, a pull back costs travel, and a blocked command cannot fail silently in such a device. Hiding a follower of the lane plate does not hide its state.
- for: B limit
- needs: lane_plate

## Travel meters

### no_fixed_meters
- status: reviewed
- where: research/universal/travel_meters.md; research/universal/travel_meters_review.md
- says: A closed hyperbolic n-manifold is the solution space of a point in a housing with m capped travel meters only if m is at least (n-7)/2. So no fixed number of meters reaches every finite homotopy type.
- limits: The sharper bound n at most D+m-1 is unconfirmed.
- for: C limit
- needs: hyperbolic_products

### minimum_travel
- status: draft
- where: research/universal/exact_travel.md
- says: With every meter at its exact minimum the solution space has only aspherical components with poly-free groups. Near the minimum higher homotopy dies. Four meters with three at the minimum already give every sphere.
- for: C

## Departure

### departure_all_dimensions
- status: reviewed
- where: research/universal/departure_criterion.md; research/universal/departure_criterion_section2_review.md; research/universal/departure_criterion_review.md
- says: A finite complex of any dimension has a device that departs on time from every hidden pose exactly when a condition on its links holds. For a cone on a compact connected manifold of dimension at least two the condition is a finite fundamental group. The cone on S^2 x S^2 has one.
- limits: Both halves passed a second reading after small repairs, which are in the text. Nothing is in Lean. The size of the device is not bounded in terms of the complex. For the cone on S^2 x S^2 the source has dimension at most 11.
- for: D
- needs: bridge_atlas section_links

### departure_undecidable
- status: reviewed
- where: research/universal/departure_criterion.md; research/universal/departure_criterion_review.md; research/universal/departure_limits.md
- says: In every fixed dimension from five on no algorithm decides whether a finite complex has such a device. In dimension four it is in NP.
- limits: Follows from `departure_all_dimensions` and classical theorems on fundamental groups and three-manifolds that are quoted, not proved. The separate argument in the limits note has no second reading.
- for: D limit
- needs: departure_all_dimensions manifold_undecidable

### departure_necessary
- status: draft
- where: research/universal/departure_limits.md
- says: Departure forces a pure complex with at most two facets at each codimension-one face and conditions on every link. Suspensions of closed manifolds of positive Ricci curvature have it. With a section the dimension-five case is tied to the smooth four-dimensional Poincare conjecture.
- for: D
- needs: exit_links

## Exact distance with loose parts

### windowed_distance
- status: reviewed
- where: research/universal/loose_distance.md; research/universal/loose_distance_review.md
- says: Travel counted only inside narrow windows gives loose parts exact prices, also separate prices for each command, with contractible solution components at every budget and for an open set of shapes.
- limits: The meter must ignore travel outside the windows. An arbitrary small shape error gives a weaker statement.
- for: E T
- needs: loose_path

### true_prices_loose
- status: reviewed
- where: research/universal/loose_recipe.md
- says: In explicit planar loose devices the true least prices give the right solution families at every budget.
- limits: Planar. A device whose parts turn freely in space is open.
- for: E
- needs: loose_path

### ladder
- status: reviewed
- where: research/universal/shared_steps.md
- says: Lists what every target depends on. The least supported shared step is loose_path, then ray_hardware.
- limits: An inventory, not a theorem.
- for: A B C D E
- needs: loose_path ray_hardware

## Lengths and examples

### forced_edit
- status: lean
- where: proofs/NightGap.lean `widest` `six` `four`; proofs/NightReach.lean `width_exact` `far_exact`; research/travel/night_formal.md; research/travel/night_gap.md
- says: For hereditary permission rules on n rows at unit prices the largest stretch in which neighboring shortest solutions must differ is exactly 2^(n-3) for n at least 7, and three washers suffice. It is 0 through n=4 and 2 for n=5 and 6.
- for: cost bound
- needs: night_frame

### never_stuck
- status: lean
- where: proofs/Pockets.lean `never_stuck` `room_theorem` `block_theorem` `turning_theorem` `shapes_never_matter` `block_is_not_enough` `ring_is_not_enough`; lab/snake-cube/pockets/THEOREM.md
- says: A cube with six pockets rolls over a board and picks up pegs. If the start can be won, every position reached from it can be won. If bare cells lead the cube to a bare 2 by 3 block, the board can be won exactly when no peg is walled off. Shapes and the first twist then make no difference. A 2 by 2 block or a ring around a post is not enough.
- limits: At most six pegs with different shapes, and pegs never return to the board. It is about the rules. No printed cube has been tried.
- for: example limit

### lean_backing
- status: written
- where: audit/lean_audit.md; audit/lean_coverage.md
- says: Maps catalog claims to the Lean files that support them. At that count 122 of 949 claims had one and none of them said more than its Lean theorem.
- for: example

### quaternion_table
- status: computed
- where: lab/two_quaternions.py
- says: An exact one-pass table for the group Q8 x Q8 on 264 slots passes its checker.
- limits: Unconfirmed whether its selected addresses meet the terms of the open question.
- for: word example
