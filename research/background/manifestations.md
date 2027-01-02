# Physical algorithms and puzzle inventory

This list answers two questions. What operation does the puzzle encode, and what does the player actually do with their hands? It includes the complete research catalog at this snapshot, plus physical examples inside papers that have no standalone catalog row. Several rows share a mechanism. For example Ring Census is a Channel mission, and Tracks can use the Dials engine. The row count is **not** a count of inventions, separate software engines or hardware tests.

The [Workshop](https://corykacal.github.io/All-Potential-Puzzles/) has six main families, including the new Relay engine. The [offline Research Kit](../../downloads/Puzzle-Research-Kit.zip) has five experiments, including Tracks in two media. The two tools share the Dials engine. The [wire search](../../search.py) and [CAD builder](../../build.py) are separate. The first and last tables cover current geometry generators and variants. The coupled mechanisms in the middle have design files and tests.

| Status | What is available |
|---|---|
| STL | Committed parts and an assembly guide in the [Relay](../../Relay) or [Switchback](../../Switchback) folder. |
| Workshop or Kit | A working geometry generator or an option inside one. A proof about the ideal instance does not certify a print. |
| Compiler | A runnable theory tool returns a design, such as tooth lengths, connections or prices. Completing a solid or adding a scorer may still be necessary. |
| Specified | The paper describes a physical mechanism or dimensions. Check the assumptions before attempting a build. |
| Rule | A physical trial, often with a human following an extra rule, holding a register or verifying a score. |
| Model | A mechanism described at the level of actions and constraints. Some are intentionally idealized counterexamples. |
| Analysis | A design or verification algorithm used on a concrete physical family. These entries are separated from playable puzzles. |

No entry is marked as a tested physical prototype. Proofs, exhaustive enumerations, CAD and hardware tests answer different questions. The general research background on materials and algorithms without a concrete puzzle experiment is in the [research index](../README.md). Search claims with `python -B lab/catalog.py --related crossgrain`. HTML comments in each applicable row preserve the exact [catalog IDs](../families.csv).

## Jump to a group

[Newer work on multiple choices and shared motion](#multiple-choices-and-shared-motion)

[Printable designs and working model generators](#printable-designs-and-working-model-generators) · [Static fitting, assembly and disassembly](#static-fitting-assembly-and-disassembly) · [Sliding, selective removal and carried state](#sliding-selective-removal-and-carried-state) · [Barriers, tilings and constrained motion](#barriers-tilings-and-constrained-motion) · [Synchronized tracks, detours and diagnosis](#synchronized-tracks-detours-and-diagnosis) · [Topology, cancellation and mechanical memory](#topology-cancellation-and-mechanical-memory) · [Controls, stored state and synchronized movement](#controls-stored-state-and-synchronized-movement) · [Sensing, tactile reasoning and hidden information](#sensing-tactile-reasoning-and-hidden-information) · [Physical cost as computation](#physical-cost-as-computation) · [Forces, timing and flexible bodies](#forces-timing-and-flexible-bodies) · [Multiple players or uncertain outcomes](#multiple-players-or-uncertain-outcomes) · [Design and verification algorithms attached to physical mechanisms](#design-and-verification-algorithms-attached-to-physical-mechanisms) · [Further constructions inside the papers](#further-constructions-inside-the-papers) · [Coupled mechanisms and new physical algorithms](#coupled-mechanisms-and-new-physical-algorithms) · [Workshop physical variants](#workshop-physical-variants)

## Printable designs and working model generators

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 1 | **Relay** | STL | Free the split ring by traversing five necessary gaps. The route first takes you inward. Also available in the Workshop. | [wire projection](../puzzles/wire_projection.md) · [assembly.svg](../../Relay/assembly.svg) · [relay.js](../../docs/relay.js) <!-- claims wire --> |
| 2 | **Switchback** | STL | Free the ring from the longer frame through nine compulsory crossings. | [wire projection](../puzzles/wire_projection.md) · [assembly.svg](../../Switchback/assembly.svg) <!-- claims wire --> |
| 3 | **Ferry** | Workshop | Remove one key tile, slide the remaining pieces without turning them, then reseat the key in a target footprint. | [ferry.js](../../docs/ferry.js) · [ferry](../puzzles/ferry.md) <!-- claims ferry_kit ferry --> |
| 4 | **Sliders** | Workshop | Move axis-constrained bars one cell at a time until the target reaches the wall. The small reference solver also checks three bars. | [sliders.js](../../docs/sliders.js) · [systems.py](../../systems.py) <!-- claims slides bars --> |
| 5 | **Dials** | Workshop | Turn grooved discs and translate one shared pin to release it. The slot transfer constrains which moves really count. | [dials.js](../../docs/dials.js) · [dial transfer](../tracks/dial_transfer.md) · [slot construction](slot_construction.md) <!-- claims dials dial_gap --> |
| 6 | **Breakwater** | Workshop | Flip neighboring pairs of dominoes in a square to change which sides a puck can reach and match a goal pattern. | [breakwater.js](../../docs/breakwater.js) <!-- claims puck_kit --> |
| 7 | **Interlocks** | Workshop | Build a block from pieces by finding a legal sequence of axial joins or extractions. | [blocks.js](../../docs/blocks.js) <!-- claims interlocks --> |
| 8 | **Facets** | Kit | Assemble four bonded pieces made from eight printed clusters. Change the pad geometry while retaining the ideal fit pattern. | [facets.js](../../maker/facets.js) · [twin family](../puzzles/twin_family.md) <!-- claims facets twin_shape --> |
| 9 | **Aspect** | Kit | Slide a packing between layouts. Changing cell proportions changes which route minimizes travel. | [aspect.js](../../maker/aspect.js) · [ferry family](../puzzles/ferry_family.md) <!-- claims aspect_kit aspect --> |
| 10 | **Tracks on discs** | Kit | Guide one pin through stacked polar grooves. The Research 57 preset uses the ordinary escape objective. | [crescent](../tracks/crescent.md) · [slot construction](slot_construction.md) <!-- claims crescent --> |
| 11 | **Tracks on cards** | Kit | Translate cut cards around the pin to carry the same synchronized path in a second medium. | [cards.js](../../maker/cards.js) · [slot construction](slot_construction.md) <!-- claims cards --> |
| 12 | **Ghost** | Kit | Move two visible followers together and eliminate every possible hidden follower by the finish. | [ghost.js](../../maker/ghost.js) · [discriminators](../boards/discriminators.md) <!-- claims ghost invisible --> |
| 13 | **Channel** | Kit | Compile a graph into a two-deck ball maze. Cross a named lower row and surface at another station. | [channel.js](../../maker/channel.js) · [realization](../universal/realization.md) <!-- claims channel decks --> |
| 14 | **Ring Census** | Kit | Exchange a single Channel port sheet between one ring and two. Cover every row and finish. Equal counts of possible records need not give equal coverage paths. | [rings](../puzzles/rings.md) · [counts lean](../travel/counts_lean.md) · [rings.js](../../maker/rings.js) <!-- claims ring_swap ring_counts --> |

## Static fitting, assembly and disassembly

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 15 | **Crossgrain** | Specified | Seat nine reversible tiles on paired posts in either of two full arrangements. Every neighbor changes. | [comb puzzle](../puzzles/comb_puzzle.md) · [test comb puzzle.py](../../lab/test_comb_puzzle.py) <!-- claims crossgrain --> |
| 16 | **Crossgrain transfer** | Rule | Reach the other assembly while minimizing loose tiles. The best sequence needs four off the tray and 18 lifts or placements. | [comb puzzle](../puzzles/comb_puzzle.md) <!-- claims crossgrain_moves --> |
| 17 | **Registered combs** | Compiler | Give each piece a height profile so exactly the allowed left and right pairs seat together. Minimize the number of contact lanes under bounded errors. | [comb fit](../puzzles/comb_fit.md) · [CombFit.lean](../../proofs/CombFit.lean) · [comb fit.py](../../lab/comb_fit.py) <!-- claims comb_fit comb_grid --> |
| 18 | **Seven exclusive pairs** | Compiler | Seven three-tooth keys each fit just their corresponding opposite profile with a 41-tick gap. | [comb fit](../puzzles/comb_fit.md) · [comb fit.py](../../lab/comb_fit.py) <!-- claims comb_id --> |
| 19 | **Precise master** | Specified | Space opposing teeth geometrically when one mating side is more precise than the other. Feature size limits how many levels survive. | [unequal teeth](../tracks/unequal_teeth.md) <!-- claims asym_fit --> |
| 20 | **False Twin** | Specified | Four identical octacubes fill a box in two ways. One packing comes apart in pairs. The other is isolated in the ideal rigid model. | [false twin](../puzzles/false_twin.md) <!-- claims twin --> |
| 21 | **Recessed False Twin** | Specified | Vary clearance and ask which trapped assembly can actually be released. | [cage tolerance](../puzzles/cage_tolerance.md) <!-- claims twin_gap --> |
| 22 | **False Twin shape families** | Specified | Replace cubic cells with shaped pads and necks while preserving which packings exist. This is the theory behind Facets. | [twin family](../puzzles/twin_family.md) <!-- claims twin_shape --> |
| 23 | **Four Dots** | Rule | Use face marks to select between seemingly equivalent solid placements. | [packing](packing.md) <!-- claims dots --> |
| 24 | **Two Seams** | Rule | Ask whether two visible sites belong to one piece to identify a hidden packing. | [logic](logic.md) <!-- claims seams --> |

## Sliding, selective removal and carried state

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 25 | **Ferry reversal** | Rule | Slide the tray while minimizing how far an apparent measure of progress must first get worse. | [human](human.md) <!-- claims ferry_cut --> |
| 26 | **Continuous Ferry** | Specified | Allow coordinated off-grid translations of the flat pieces and test whether the forced setback remains. | [continuous ferry](../puzzles/continuous_ferry.md) <!-- claims ferry_area --> |
| 27 | **Three routes through one tray** | Specified | Vary horizontal and vertical travel costs in a four-piece packing. Three different routes can each become best. | [ferry family](../puzzles/ferry_family.md) · [continuous ferry](../puzzles/continuous_ferry.md) <!-- claims aspect aspect_cont --> |
| 28 | **Ferry Relay** | Rule | Alternate lifting one tile, sliding the others and returning it until the second full packing is reached. | [ferry relay](../puzzles/ferry_relay.md) <!-- claims relay --> |
| 29 | **Two Cells** | Rule | Flip marked pieces as they leave the tray. Return every footprint home with just the domino inverted if the board permits it. | [two cells](../puzzles/two_cells.md) <!-- claims cells --> |
| 30 | **Three Badges** | Rule | Combine conditional badge swaps with tray motion to target a particular permutation and face pattern. | [algebra](algebra.md) <!-- claims badges --> |
| 31 | **Ferry winding** | Rule | Make one named piece circle another and return to the initial arrangement. The route matters even with identical endpoints. | [reconfiguration](reconfiguration.md) <!-- claims loop --> |
| 32 | **Passing Bay** | Specified | Use the temporary opening of a bay to exchange pieces and reverse their order. | [rotations](rotations.md) <!-- claims bay --> |
| 33 | **Geared Passing Bay** | Specified | Couple exchanges to gears and reverse the pieces while homing the drive. | [rotations](rotations.md) <!-- claims geared --> |
| 34 | **Passing Bay schedule lock** | Rule | Use single and double exchanges under a changing lock schedule. Extra work can shorten the elapsed solution. | [partial actions](../boards/partial_actions.md) <!-- claims schedule --> |

## Barriers, tilings and constrained motion

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 35 | **Two-puck Breakwater** | Specified | Find a post layout that releases the smaller puck but holds the larger one even after any single deletion. | [barrier census](../puzzles/barrier_census.md) <!-- claims puck --> |
| 36 | **Breakwater rings** | Rule | Find the smallest set of posts whose removal opens an escape route. | [breakwater](../puzzles/breakwater.md) <!-- claims rings --> |
| 37 | **Hinged Breakwater** | Specified | Swing an arm through the post field. Tip-only collision and full-link collision are different tests. | [breakwater](../puzzles/breakwater.md) <!-- claims arm --> |
| 38 | **Turn the Tide** | Rule | Use local square flips to reach a rotated layout while protecting the required sides. | [breakwater](../puzzles/breakwater.md) <!-- claims tide --> |
| 39 | **Four strips and four dials** | Specified | Represent removable gates by four strip matchings or corresponding dial settings. Find a breach under the deletion rules. | [breakwater family](../puzzles/breakwater_family.md) <!-- claims strips --> |
| 40 | **Breakwater relay** | Rule | Add or remove gates to change one gate pair while maintaining a prescribed barrier resistance. | [breakwater family](../puzzles/breakwater_family.md) <!-- claims strip_relay --> |
| 41 | **Sliding gates** | Rule | Exchange a gate with a singleton to move groups between ends of a strip. | [breakwater family](../puzzles/breakwater_family.md) <!-- claims strip_slide --> |
| 42 | **Guarded zigzags** | Specified | Couple two rise-and-fall tracks with occupancy conditions that can stop a turn. | [barrier models](../tilt/barrier_models.md) <!-- claims channels --> |
| 43 | **Thick-wall maze** | Specified | Replace guarded track turns with passages between actual chambers and preserve the prescribed score. | [barrier models](../tilt/barrier_models.md) <!-- claims walls --> |
| 44 | **Marked capsule** | Specified | Translate and rotate a rigid capsule so its end mark reverses. A point-only path misses the orientation test. | [motion](motion.md) <!-- claims capsule --> |

## Synchronized tracks, detours and diagnosis

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 45 | **Shared-height tracks** | Specified | Encode one scalar displacement in straight strips, polar discs or guided followers. Every participant must be able to take the next step. | [height bounds](../travel/height_bounds.md) · [interaction search](../tracks/interaction_search.md) · [embodiments](embodiments.md) <!-- claims nested tracks --> |
| 46 | **Crescent** | Specified | Satisfy the five-window registration along the way out. The ordinary escape takes 57 crossings and the sighting mission takes 91. | [crescent](../tracks/crescent.md) <!-- claims crescent --> |
| 47 | **Crescent with winding** | Rule | Remember signed gate history while moving the shared pin, then leave with the required history cleared. | [interaction search](../tracks/interaction_search.md) <!-- claims winding --> |
| 48 | **Combined Crescent** | Rule | Meet the sighting and neutral-history requirements on a first exit. The checked challenge takes 135 crossings. | [history proof](../observation/history_proof.md) <!-- claims combined --> |
| 49 | **Last Light** | Rule | Escape while minimizing how many followers must leave their final climbing segments after appearing to make progress. | [sacrifice](../puzzles/sacrifice.md) <!-- claims last --> |
| 50 | **Last Light counters** | Rule | Collect both required progress marks before the exit and account for reversals. | [sacrifice](../puzzles/sacrifice.md) <!-- claims marks --> |
| 51 | **Passive steering** | Specified | Constrain which branches a follower can choose at a turn. A player-chosen path and a guaranteed escape can differ. | [control](control.md) <!-- claims steering --> |
| 52 | **Missing Track** | Rule | Submit whole escape sequences to infer which hidden track was installed. | [diagnosis](../observation/diagnosis.md) <!-- claims missing --> |
| 53 | **Invisible Track** | Rule | Find the first synchronized word that distinguishes a pair of tracks from the same stack plus an extra constraint. | [discriminators](../boards/discriminators.md) <!-- claims invisible --> |
| 54 | **Stretched tracks** | Rule | Subdivide bands to change the first affordable separating experiment. | [stretch](stretch.md) <!-- claims stretch --> |
| 55 | **Tagged channel probes** | Rule | Choose a marked passage and test an outward or returning move. Compare which endpoints can be reached after the probe. | [probes lean](../boards/probes_lean.md) · [probe search](../boards/probe_search.md) <!-- claims probes probe --> |
| 56 | **Route audit** | Rule | Inspect one indexed beat of an otherwise hidden successful route and recover which route was followed. | [connections](connections.md) <!-- claims audit --> |
| 57 | **Taut-cord synchronizer** | Specified | Run a cord through moving eyes. A minimum-length constraint enforces common height in the ideal model. | [embodiments](embodiments.md) <!-- claims cord --> |
| 58 | **Two-axis balance synchronizer** | Specified | Use masses and two moment constraints to enforce common progress without a shared pin. | [embodiments](embodiments.md) <!-- claims balance --> |

## Topology, cancellation and mechanical memory

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 59 | **Echo** | Rule | Cross labeled gates, cancel adjacent inverse crossings and exit with no unresolved history. | [tangles](../words/tangles.md) <!-- claims echo --> |
| 60 | **Reprise** | Rule | Change a gate in a track puzzle and restore the reduced word before escaping. | [tangles](../words/tangles.md) <!-- claims reprise --> |
| 61 | **Afterimage** | Rule | Traverse nested loops at a hub until the entire crossing history cancels. Short stacks can require exponentially long routes. | [tangles](../words/tangles.md) <!-- claims afterimage --> |
| 62 | **Spindle** | Specified | Let crossings permute beads and restore the bead display. A finite permutation register can forget parts of a crossing history. | [braid family](../words/braid_family.md) <!-- claims spindle --> |
| 63 | **Two beads on a cross** | Specified | Move two tokens on a branched track without collision and test whether a loop can contract. | [topology](topology.md) <!-- claims cross --> |
| 64 | **Knots and links** | Model | Try to separate closed flexible loops. Pairwise linking counts can miss a collective obstruction. | [topology](topology.md) <!-- claims links --> |
| 65 | **Ring observer** | Rule | Probe a marked return or a named predecessor or successor to infer the hidden ring partition or its coverage optimum. | [ring observer](../observation/ring_observer.md) <!-- claims ring_view named_rings --> |
| 66 | **Counterweight** | Rule | Earn and spend lap credits on a Channel board, reach the exit and settle the clip balance to zero. | [overlays](../puzzles/overlays.md) <!-- claims counterweight --> |
| 67 | **Seven crossings** | Specified | Use copies of stations and two inspections to verify the intended seven-crossing route. An external pulse count is assumed. | [topological computation](../universal/topological_computation.md) <!-- claims seven_cross cover_count --> |

## Controls, stored state and synchronized movement

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 68 | **Crossfeed** | Specified | Switch between gear trains and click the drive until its input is home and its output is at the requested phase. | [rotations](rotations.md) <!-- claims crossfeed --> |
| 69 | **Guarded bits** | Model | Flip a bit only when the other positions permit it. A four-bit reference instance goes from 15 to zero. | [systems.py](../../systems.py) <!-- claims guarded --> |
| 70 | **Coupled dials** | Model | Turn four- and six-position dials with a common signed click to reach a joint setting. | [systems.py](../../systems.py) <!-- claims sync --> |
| 71 | **Detent follower** | Model | Traverse a selected channel between stations, including the reference route from 10 to 11. | [systems.py](../../systems.py) <!-- claims detents --> |
| 72 | **Guarded channel** | Model | Alternate moving the follower with flipping a permission bit at a designated pad. | [systems.py](../../systems.py) <!-- claims hybrid --> |
| 73 | **Two latches** | Model | Apply the same button sequence to two latch systems. Find a shortest record that distinguishes their accepting behavior. | [compare](compare.md) · [compare.py](../../lab/compare.py) <!-- claims click --> |
| 74 | **Catching latch** | Model | Seat a latch in a housing. A push or release can expose behavior the loose part never revealed. | [replacement](replacement.md) <!-- claims latch --> |
| 75 | **Paired studs** | Model | Apply a common stroke to two adjustable heights. Compare which outputs are jointly attainable. | [interfaces lean](../boards/interfaces_lean.md) <!-- claims stud_pair --> |
| 76 | **Hidden selector** | Model | Choose an irreversible button action with only partial information. Matching lists of successful commands can conceal different guarantees. | [interfaces lean](../boards/interfaces_lean.md) <!-- claims selector --> |
| 77 | **Twin Rails** | Model | Alternate left and right presses while keeping the more worn rail within its limit. | [universal limits](universal_limits.md) <!-- claims rails --> |
| 78 | **Drift Dial** | Model | Advance an ideal irrational angle and test for arrival in a window. Exact unlimited precision is assumed. | [universal limits](universal_limits.md) <!-- claims drift --> |
| 79 | **Finite paired rotors** | Model | Use presses, resets and tests to distinguish very close periodic mechanisms or uncover a long delay before they differ. | [universal limits](universal_limits.md) <!-- claims threshold late_rotors --> |

## Sensing, tactile reasoning and hidden information

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 80 | **Night Crossing** | Rule | Bring a hidden shuttle to the center from an unknown stop. Transparent, aperture and opaque housings require different strategies. | [hidden state](hidden_state.md) <!-- claims night --> |
| 81 | **Tactile Night Crossing** | Rule | Use a felt end stop as feedback to restore a known position and then reach the center. | [hidden state](hidden_state.md) <!-- claims touch --> |
| 82 | **Eight-position shutter** | Rule | Place masks over eight hidden locations and identify the occupied one from the responses. | [information](information.md) <!-- claims shutter --> |
| 83 | **Adaptive shutter** | Model | Press and depress a control to identify a concealed block using the previous result. | [universal limits](universal_limits.md) <!-- claims stud --> |
| 84 | **Crosscheck** | Rule | Compare neighboring tokens by touch, then swap them. Infer the hidden bits and restore the labels despite an unreliable answer. | [tactile](../puzzles/tactile.md) <!-- claims tactile --> |
| 85 | **Late Address** | Model | Read bits once and later answer a requested position. A timed capture signal changes the required memory. | [universal limits](universal_limits.md) · [sensor bounds](../observation/sensor_bounds.md) <!-- claims late capture --> |
| 86 | **Early and Late Coin** | Model | Push a mechanism and read its public outcome. Changing when a hidden choice is made affects what a coupling can guarantee. | [universal limits](universal_limits.md) <!-- claims coin --> |
| 87 | **Matchgate** | Rule | Choose outward and return pins. Determine whether the two hidden choices coincide using fixed lane readings. | [sensors lean](../observation/sensors_lean.md) · [sensor bounds](../observation/sensor_bounds.md) <!-- claims matchgate lane_code --> |
| 88 | **Movable reading comb** | Specified | Slide a rigid set of threshold contacts and choose subsequent presses adaptively to identify a setting or compare the return. | [adaptive reader](../travel/adaptive_reader.md) <!-- claims comb comb_span --> |
| 89 | **Sensor Switchboard** | Model | Choose a hidden operation on a mission state, then recover the answer from a limited alphabet of labels. | [sensor bounds](../observation/sensor_bounds.md) <!-- claims switchboard --> |
| 90 | **Two openings** | Rule | After seeing a pair of openings, distinguish the lower hidden slot with a minimum set of marks. | [sensor bounds](../observation/sensor_bounds.md) <!-- claims slot_color --> |
| 91 | **Echo return codes** | Rule | Observe the outward and return dial selections through a code and decide whether they match. | [sensor bounds](../observation/sensor_bounds.md) <!-- claims echo_reader --> |
| 92 | **Seven wells** | Rule | Tap two wells on the seven-card experiment and infer which route was taken. | [sensor synthesis](../observation/sensor_synthesis.md) <!-- claims seven_cards --> |
| 93 | **Returning reader** | Model | Inspect a device, put it back, and answer a request that arrives only after restoration. Add an entry signal if needed. | [context models](../boards/context_models.md) <!-- claims restore restore_color --> |
| 94 | **Returning tactile dial** | Specified | Find the orientation of a marked dial without sight and return it home. Three and four marks give different adaptive possibilities. | [context models](../boards/context_models.md) <!-- claims returning_dial --> |
| 95 | **Passive Counterweight reader** | Rule | Use sparse row markings to verify legal lap-balance histories or discover two histories the reader confuses. | [overlays](../puzzles/overlays.md) · [sensor lab](../observation/sensor_lab.md) · [sensor synthesis](../observation/sensor_synthesis.md) · [sensors.py](../../lab/sensors.py) <!-- claims counter_reader counter_lab counter_bit counter_family --> |
| 96 | **Fork with one marked row** | Rule | Identify one of two concealed exits from crossing pulses. Changing a surcharge or a mark changes the verdict. | [sprint links](sprint_links.md) <!-- claims fork_reader fork_marks --> |
| 97 | **Ambiguous display chain** | Model | Choose a row at each stage and recover the logical inputs from readings subject to a cap. Some caps make unique decoding impossible. | [model transfer](model_transfer.md) <!-- claims decoder_chain --> |
| 98 | **Correcting versus echoing** | Model | Inspect a reversible sheet register a limited number of times. Recovering the true input and repeating its displayed value can need different memory. | [model transfer](model_transfer.md) <!-- claims sheet_cost --> |

## Physical cost as computation

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 99 | **Directed maze by layers** | Specified | Unroll time into copies of each station. A symmetric price per row excludes all backward finishes under a fixed cap. | [realization](../universal/realization.md) · [layers lean](../boards/layers_lean.md) <!-- claims directed layer_price --> |
| 100 | **Directed maze by potential** | Compiler | Assign prices to an ordered layout so any successful walk pays the source cost plus one constant. Check induced reverse shortcuts. | [prices](../universal/prices.md) · [price limits](../travel/price_limits.md) · [prices.py](../../lab/prices.py) <!-- claims arc_price potential best_cap --> |
| 101 | **Minimum station compiler** | Compiler | Turn a bounded directed route family into a reversible board. Compute a shortest station list, then place and price its rows. | [spine](../boards/spine.md) · [Greedy.lean](../../proofs/Greedy.lean) · [StationBound.lean](../../proofs/StationBound.lean) · [spine.py](../../lab/spine.py) <!-- claims spine spine_search leftmost station_bound --> |
| 102 | **Opposite orders** | Rule | Reach T via either A then B or B then A on the five-station board. Four routes qualify and no single backward crossing does. | [StationBound.lean](../../proofs/StationBound.lean) · [spine](../boards/spine.md) <!-- claims two_orders --> |
| 103 | **Visit-count obstruction** | Model | Compare a board sized for repeat visits with one that must also support conflicting orders of visits on different solutions. | [spine bounds](../boards/spine_bounds.md) · [spine census](../boards/spine_census.md) · [spine prior](../boards/spine_prior.md) <!-- claims spine_gap spine_count spine_prior --> |
| 104 | **Settlement path** | Specified | Force the player to finish a private chain of unit strokes after reaching the checkpoint. This uses up spare travel that could fund a reversal. | [stroke cost](../universal/stroke_cost.md) <!-- claims raw_price settlement --> |
| 105 | **Two-move table** | Compiler | Build a start, a set of intermediate rooms and an exit for any small Boolean table. Only correct entry and exit pairs can finish within the allowance. | [price tolerance](../travel/price_tolerance.md) · [Tolerance.lean](../../proofs/Tolerance.lean) · [tolerance.py](../../lab/tolerance.py) <!-- claims tolerance rated rated_lean --> |
| 106 | **Triangular gate** | Rule | Accept exactly the pairs with entrance index no greater than exit index. More middle rooms lower the required integer cap. | [spine tradeoff](../boards/spine_tradeoff.md) <!-- claims cap_triangle row_triangle --> |
| 107 | **Split entrance puzzle** | Rule | Distribute the same entrance label among several rooms to realize an irregular pair table with fewer rooms. Each accepted pair must remain unique. | [partition examples](../boards/partition_examples.md) <!-- claims partition_gap --> |
| 108 | **Soundings** | Model | Choose a path through stages that stays under two travel budgets. A preview changes which smaller route sets can substitute. | [budgets lean](../travel/budgets_lean.md) · [universal](universal.md) <!-- claims soundings preview permanent --> |

## Forces, timing and flexible bodies

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 109 | **Split Incline** | Specified | Tilt a common platform to release just one slider using known ranges of static friction. | [hidden state](hidden_state.md) <!-- claims incline --> |
| 110 | **Four Corners** | Rule | Roll a marked sphere around a square until the mark points up at home and the latch has toggled. | [physics](physics.md) <!-- claims roll --> |
| 111 | **Bend order** | Specified | Use monotone bends of a hysteretic strip to write a chosen bit pattern and return the input to center. | [folding](folding.md) <!-- claims switches --> |
| 112 | **Vented receiver** | Specified | Control a valve to change air pressure and liquid transfer until a float trips. | [physics](physics.md) <!-- claims vent --> |
| 113 | **Brake trigger** | Specified | Choose where to signal a stop so a moving part lands in a catch despite bounded response delay. | [physics](physics.md) <!-- claims brake --> |

## Multiple players or uncertain outcomes

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 114 | **Retractable pursuit** | Rule | Move or wait on a changing track. Removing an edge converts a cycle into a path and can turn evasion into forced capture. | [games](games.md) <!-- claims chase --> |
| 115 | **Linked clips** | Rule | Compete to release the last clip. A shared lever couples choices that would otherwise be independent. | [games](games.md) <!-- claims clips --> |
| 116 | **Two-handle lock** | Rule | Two people receive separate trit clues and choose outputs whose sum must equal a prescribed product modulo three. | [games](games.md) <!-- claims handles --> |
| 117 | **Hidden countdown** | Model | Press until a concealed finite counter releases. Every individual start can finish without a common deadline. | [universal limits](universal_limits.md) <!-- claims countdown --> |
| 118 | **Repeated release** | Model | Retry a fallible action. Eventual release with probability one differs from a fixed move guarantee. | [universal limits](universal_limits.md) <!-- claims fault --> |

## Design and verification algorithms attached to physical mechanisms

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 119 | **Track population search** | Analysis | Enumerate track profiles and their subsets, retain hard escapes and identify removable tracks. Includes the fourteen-track core. | [independent checks](independent_checks.md) · [track census](../tracks/track_census.md) <!-- claims census six_runs core --> |
| 120 | **Successful-word comparison** | Analysis | Compare two sets of physical tracks by every accepted sequence of heights. Extract the first observable difference. | [behavior](behavior.md) · [track languages.py](../../lab/track_languages.py) <!-- claims languages --> |
| 121 | **Branch and leakage search** | Analysis | Pick mechanism triples by how a player branches or finds shortcuts, even when shortest distance agrees. | [synthesis](synthesis.md) <!-- claims choices --> |
| 122 | **Reversal witness search** | Analysis | On a priced board, find the cheapest incorrect backward route. Some shortcuts involve many backward crossings. | [price limits](../travel/price_limits.md) · [price lab](../travel/price_lab.md) · [prices.py](../../lab/prices.py) <!-- claims first_reverse many_reverse --> |
| 123 | **Paired ambiguity test** | Analysis | Run two candidate histories that produce the same observations and seek their first differing verdict under one or two budgets. | [sensors lean](../observation/sensors_lean.md) · [sprint links](sprint_links.md) · [sensors.py](../../lab/sensors.py) <!-- claims sensor_pair pair_price priced_pairs --> |
| 124 | **Static mark synthesis** | Analysis | Enumerate conflicting histories, turn them into requirements on visible sites, and minimize physical marks. | [sensor synthesis](../observation/sensor_synthesis.md) · [sensors.py](../../lab/sensors.py) <!-- claims site_clauses --> |
| 125 | **Motion transfer** | Analysis | Project continuous motion onto physical events, then construct a lift of an optimal record to certify actual route cost under stated assumptions. | [lifting](lifting.md) <!-- claims route_lift --> |
| 126 | **Sequential and adaptive replacement** | Analysis | Check whether two interchangeable control stages retain guarantees when joined in order or operated from earlier public readings. | [interfaces lean](../boards/interfaces_lean.md) <!-- claims ordered policies --> |

## Further constructions inside the papers

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 127 | **Rectangular C-key** | Specified | Walk a C-shaped wire key between rooms in a rectangular frame. The maze is controlled by which walls have gaps. | [wire projection](../puzzles/wire_projection.md) |
| 128 | **Odd rails and movable bridge** | Rule | Shift the vertical stem between two odd rails by one column. The board switches between a unique domino tiling and none. | [packing](packing.md) |
| 129 | **Marked Ferry endpoint** | Rule | Track which end of a domino can reach a specified endpoint when a footprint-only solution would forget that information. | [packing](packing.md) |
| 130 | **Signed internal seams** | Specified | Use positive and negative face labels to constrain which hidden seams can meet across a packing. | [packing](packing.md) |
| 131 | **Thread-through probe** | Specified | Test an apparent solid assembly by sending a thin probe along the free space left by shaped cells. | [twin family](../puzzles/twin_family.md) |
| 132 | **Two-bar winding corridor** | Rule | Return both bars to their starting places after winding one around the other while minimizing total travel. | [reconfiguration](reconfiguration.md) |
| 133 | **Multiple Aspect bays** | Specified | Tune several sliding bays with one common proportion to program a sequence of changes in the cheapest route. | [ferry family](../puzzles/ferry_family.md) |
| 134 | **Five-point sighting gauge** | Specified | Use finite windows to detect a joint registration of the Crescent discs. Also test the signed tally with aligned marks. | [embodiments](embodiments.md) · [dial transfer](../tracks/dial_transfer.md) |
| 135 | **Stepped captive pin** | Model | Use a collar and two stem sizes to turn the sighting into a change of mechanical mode. Capture and clearance still need proof. | [embodiments](embodiments.md) |
| 136 | **Ring Census every-stop variant** | Rule | Change the mission from counting labeled records to visiting every required ring station. | [counts lean](../travel/counts_lean.md) |
| 137 | **Variable-depth toll rows** | Specified | Make travel cost depend on the depth of a passage, including what is charged on a same-port return. | [stroke cost](../universal/stroke_cost.md) |
| 138 | **Three travel counters** | Model | Select a locked setting and follow guided passages with three independently metered displacements. A continuum of exact settings is an idealization. | [universal](universal.md) |
| 139 | **Seam-toggle dial** | Model | A hidden winding register can remain changed after the visible dial returns home. Restore the whole state before answering. | [context models](../boards/context_models.md) |
| 140 | **Ten-socket probe** | Rule | Identify the occupied socket using a limited family of probes. A balanced first split can waste a later move. | [information](information.md) |
| 141 | **Contiguous windows** | Rule | Identify a hidden position with contiguous shutter openings, adapting the next window to the last answer. | [information](information.md) |
| 142 | **Counterfeit token** | Rule | Use an equal-arm balance to locate a lighter or heavier token and determine its sign. | [information](information.md) |
| 143 | **Pooled obstruction comb** | Rule | Test groups of stops with a single comb. A positive result means at least one protrudes. | [information](information.md) |
| 144 | **Reset-threshold springs** | Model | Alter the reset thresholds of a pair of switches to make a previously unreachable stored pattern writable. | [physics](physics.md) |
| 145 | **Three rhombus apertures** | Model | Synchronize several hinged or cut openings to admit a common shaft. Pairwise alignment can fail to give a joint solution. | [folding](folding.md) |
| 146 | **Bar-and-cable linkage** | Model | Encode finite joint and edge constraints using fixed bars and bounded cable spans. Continuous interference is a separate obligation. | [folding](folding.md) |

## Coupled mechanisms and new physical algorithms

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 147 | **Crossbar 78** | Compiler | Four translating sliders read arbitrary pair tables by bump contacts. A unique 78-click solution drops to 6–10 clicks after removing any crossing. | [crossbar](../universal/crossbar.md) · [crossbar retract](../universal/crossbar_retract.md) · [crossbar.py](../../lab/crossbar.py) <!-- claims crossbar contact_cube --> |
| 148 | **Crossbar travel** | Analysis | Find the continuous optimum when a slider can stop early. The nominal 78-click layout permits 60.5 units of total travel. | [crossbar travel](../universal/crossbar_travel.md) · [crossbar.py](../../lab/crossbar.py) <!-- claims crossbar_cost --> |
| 149 | **Cam Bank** | Compiler | Rotate a three-lobe shaft to select an ongoing true condition. Four shafts permit a six-flip route and constrain simultaneous motion. | [cam bank](../puzzles/cam_bank.md) · [cam bank.py](../../lab/cam_bank.py) <!-- claims cam_bank cam_phase --> |
| 150 | **Handoff** | Compiler | Couple four cam shafts to a fifth translating rail through shared sliders. A mandatory reset forces one 20-step route. Verify all 64 rule combinations. | [handoff](../departure/handoff.md) · [handoff.py](../../lab/handoff.py) <!-- claims handoff handoff_audit --> |

## Workshop physical variants

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 151 | **Corner gap** | Workshop | Move the single vacant cell from one corner to the opposite corner by sliding a tiling. | [corners.js](../../docs/corners.js) |
| 152 | **Grips** | Workshop | Lift the smooth key and slide the ribbed pieces to make room at the goal. | [grips.js](../../docs/grips.js) |
| 153 | **Key lid** | Workshop | Slide Ferry pieces so the tall key can return at the goal and a fitted lid will close. | [gates.js](../../docs/gates.js) |
| 154 | **Posts** | Workshop | Match every domino and the dot to the diagram. In Moving dot, swap the square tile with a domino or flip a pair. | [Breakwater](../../docs/breakwater.js) · [Moving dot](../../guides/dot.md) |
| 155 | **Rails** | Retired | Rotate pairs of rails while preserving an open path of joins. This differs from the hidden operation problem named Switchboard. | [Current variants](../../guides/workshop.md) |
| 156 | **Canopy** | Retired | Maintain the escape route and match the posts to a perforated lid. The current Posts version uses a goal diagram. | [Current variants](../../guides/workshop.md) |

## Multiple choices and shared motion

| # | Algorithm or puzzle | Status | What the player or designer does | Sources |
|---:|---|---|---|---|
| 157 | **Triangular plates** | Compiler | Shift a planar selector to keep a bar condition true. Its guided translations avoid the extra free rotation of a shaft. | [Mechanism](../universal/triangle_selector.md) · [Compiler](../../lab/triangle_selector.py) <!-- claims triangle_plate triangle_shift --> |
| 158 | **Crossed arms** | Specified | Select from a list of any length with one moving part. Handoffs retain visible routes but can add loops. | [Motion and dimension limit](../spaces/face_selector.md) <!-- claims face_selector face_selector_loops selector_dimension --> |
| 159 | **Nonempty face puzzle** | Compiler | Keep at least one vertex active while avoiding forbidden groups. Every registered route lifts to bars and plates with possible pauses for unscored controls. | [Construction](../spaces/face_lift.md) · [Compiler](../../lab/face_lift.py) · [Hidden movements](../departure/face_fibers.md) <!-- claims face_bank face_fibers --> |
| 160 | **Graph transfer** | Analysis | Compare a graph and the version with all its triangles filled. A shortest transfer between single active bars still has twice the original graph distance. | [Lean](../../proofs/FaceLift.lean) · [Prior work](../spaces/face_prior.md) <!-- claims face_steps face_prior --> |
| 161 | **Occupancy and route counts** | Analysis | Keep pairwise permissions fixed and vary which larger groups can be active. Measure the largest possible change in shortest solutions. | [Counts](../spaces/face_census.md) · [Capacity law](../spaces/face_capacity.md) · [Checker](../../lab/test_face_census.py) <!-- claims face_counts face_census face_capacity --> |
| 162 | **Exchange** | Compiler | Clamp a handle at one of three heights, then transfer the active triple. There are 36, 648 or 684 shortest six-toggle solutions. | [Design](../puzzles/exchange.md) · [Compiler](../../lab/exchange.py) · [Checks](../../lab/test_exchange.py) · [Lean](../../proofs/Exchange.lean) <!-- claims exchange exchange_audit exchange_lean --> |
| 163 | **Local reorderings** | Analysis | Try swapping consecutive flips without making a position illegal. In Exchange this gives nine strategies in Bridge and one each in Shell and Open. | [Proof](../spaces/face_swaps.md) · [Test](../../lab/test_face_swaps.py) <!-- claims face_swaps --> |
