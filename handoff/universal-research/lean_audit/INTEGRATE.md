# How to merge the lean_audit folder

Everything below was applied by a script to a private copy of the repository at commit 4b20650. There `lab/catalog.py --check`,
`lab/open_questions.py --check`, both new test files and the station check passed.

Files to copy:

* `proofs/BoardProduct.lean`
* `proofs/BypassBoard.lean`
* `proofs/DelaySlots.lean`
* `proofs/DetentTheorem.lean`
* `proofs/LatticeBoard.lean`
* `proofs/LongAmbush.lean`
* `proofs/PegTable.lean`
* `proofs/PlanarBoard.lean`
* `proofs/PlaneRows.lean`
* `proofs/PriceTheorem.lean`
* `proofs/RetreatBoard.lean`
* `proofs/SpineSearch.lean`
* `proofs/StationTheorem.lean`
* `proofs/SwitchTimes.lean`
* `proofs/TwoScans.lean`
* `lab/check_station.py` (replaces the existing file)
* `lab/test_check_station.py`
* `lab/test_lean_coverage.py`
* `lab/test_lean_networks.py`
* `research/lean_audit.md`
* `research/lean_coverage.md`

`lab/check_station.patch` is the same change of the checker as a patch against commit 4b20650. Apply it with `git apply`.
If other researchers have changed `lab/check_station.py` too, run `python3 scratch/patch_station.py THEIR_FILE OUTPUT` from this folder instead.
It keeps every entry of their `CLAIMS` table and replaces only the code around it. New Lean files need no entry any more.
A file that must be joined with others needs one line in the table `DEPS`, unless it uses `import` lines.

`GAPS.md` lists the best targets for further Lean work with the status of each.

## (a) Rows for research/families.csv

Append these lines.

~~~csv
lean_coverage,What the Lean files prove and where they stop,lean_coverage.md,What a check means,record,every Lean file of the repository,compile and list the axioms of every theorem,statements with definitions and hypotheses,compare each claim with its theorem,theorems and unproved steps,review,every Lean file compiles from the three standard axioms and every cited claim agrees with its theorem,the comparison of prose and statement is a reading by one reviewer and covers no written proof outside Lean,corner_lean peg_tree layer_price gate_link
peg_table,The largest peg trees through ten passes in Lean,../proofs/PegTable.lean,theorem ten_hold,graph,pegs on a binary tree with a list of signed passes,choose the signs and one tag at every branching,pairs release and triples hold,hold as many pegs as possible,tree depth,lean,the largest depths for two to ten passes are one two three eight and fifteen and only alternating signs attain them while an odd number of passes never works,complete passes over one fixed tree with the free group model and no physical cord,peg_tree peg_codes peg_growth
lattice_slope,The slope theorem for every finite blind tilt board in Lean,../proofs/LatticeBoard.lean,theorem slope,control,finite list of cells in an integer lattice,slide until the next cell is missing,coordinates and immediate neighbors,reset every start despite k omissions,calls,lean,on a corner with one positive sink the least length is eventually dk plus a constant between d and dR and on every other board it is at least (d+1)(k+1),every axis must vary and every cell must be a possible start and no formula for the constant or its cutoff is given,corner_slope corner_lean tilt_corner tilt_chain
planar_budget,Two-axis boards and the one-budget test in Lean,../proofs/PlanarBoard.lean,theorem one_budget,control,finite planar list of cells,slide until the next cell is missing,ordinary optimum and forward words,decide whether every omission costs two calls,calls,lean,for ordinary optimum L a price L+2(L-2) at budget L-2 holds exactly when the price is L+2k at every k and exactly when some shortest winning script uses only the two calls towards the goal,two varying axes and every cell a possible start with full slides,tilt_corner corner_block lattice_slope
bypass_lean,The Bypass family for every switch point in Lean,../proofs/BypassBoard.lean,theorem price,control,explicit planar board for every H at least three,slide until the next cell is missing,printed cells,reset every start despite k omissions,calls,lean,the least length is the smaller of 3(k+1) and H+2k for every H at least three and every k,counts of shortest scripts and real motion are separate,tilt_corner corner_block bypass_count planar_budget
retreat_lean,The eleven chambers and their retreat in Lean,../proofs/RetreatBoard.lean,theorem one_retreat,control,eleven cells in three dimensions,six tilts or only three positive tilts,goal cell,reset every start despite k omissions,calls,lean,the least length is 3k+4 with all six calls and 3k+5 with three while every shortest script steps back exactly once,the number of shortest scripts is separate and complete slides are assumed,retreat corner_slope lattice_slope
board_product,Prices of independent boards add in Lean,../proofs/BoardProduct.lean,theorem shortest_sum,control,finite list of boards with separate calls,play one board at a time in one common script,all boards at their goals,survive k omissions in total,calls,lean,a common script survives exactly when its part on every board survives and the least lengths add,no two boards may share a call,corner_slope bypass_lean
switch_times,Every list of switch times in Lean,../proofs/SwitchTimes.lean,theorem increment,control,several Bypass boards with separate calls,call one board at a time,all goals together,choose when the marginal price drops,calls,lean,with boards that switch after T(i) omissions the next omission costs two calls for each board and one more for each board that has not switched,one Bypass board for each switch time and no calls in common,board_product bypass_lean corner_slope
two_scans,Two opposite scans for every rectangle rule in Lean,../proofs/TwoScans.lean,theorem two_scans,control,words over any alphabet,two scans with reversed order and fixed substitutions,one value in a group,recognize a language,two scans,lean,a language is accepted by two opposed scans in some group exactly when it obeys the rectangle condition and then a failing word can always give an element of order two,no claim of finite presentation or of an embedding into V,opposite_scans run_stack pass_steps
price_theorem,One price for both directions in Lean,../proofs/PriceTheorem.lean,theorem exact_iff,graph,finite directed network with weights and a budget,walk every useful arc in either direction at one price,plays within one cap,accept exactly the solutions,positive integer prices,lean,such prices exist exactly when the useful arcs contain no directed cycle for both stopping conventions and a common offset forces a potential,real channels and the reading of arc names are assumptions about the board,arc_price potential prices_lean station_bound
station_theorem,The fewest stations of a reversible board in Lean,../proofs/StationTheorem.lean,theorem minimum,graph,boards with named stations and named rows at positive prices,walk in either direction until the finish,plays within one cap,accept every solution exactly once and nothing else,stations,lean,the fewest stations equal the length of a shortest list of places that contains every solution as a subsequence and five are needed in the printed example,the set of solutions must be nonempty and a real board needs its own motion audit,spine station_bound price_theorem leftmost
spine_state,A search for the fewest stations without a list of solutions in Lean,../proofs/SpineSearch.lean,theorem fewest,graph,one number for every place,append one place to the tape,cheapest unfinished beginning waiting for each place,find the fewest stations,letters of the tape,lean,a tape serves every solution exactly when it empties all groups so a shortest path between search states gives the minimum,the number of search states is not bounded here and the compiler in Python is tested separately,spine_search station_theorem spine
plane_rows,Six rows for any number of planes in Lean,../proofs/PlaneRows.lean,theorem rows_iff,graph,p projective planes on a common triangle,add prices of labels in every row,allowed sets of labels,reject exactly the forbidden sets,rows,lean,six explicit integer rows work for every p and no smaller number does for p at least two with any additive prices,the horizontal limit and the margin of the rows are separate,plane_min plane_six double_plane
long_ambush,Referee puzzles with the latest possible first ambiguity in Lean,../proofs/LongAmbush.lean,theorem early_last,query,machines with any number of states,two equally reported histories,reports of every move,delay the first ambiguous record,readings,lean,for every size at least two one machine needs n(n+1)/2-1 readings when stopping is optional and for every h at least one another needs h(h+1)/2 when ends are final,directed moves and as many different reports as the construction needs,sensor_pair matchgate
delay_lean,The fewest slots for a finite move limit in Lean,../proofs/DelaySlots.lean,theorem exact,control,partial machine in which every state and move lies on a short win,complete every button to a permutation of slots,wins among words of at most N presses,win on exactly the prescribed words,slots,lean,the least number of slots is the number of states plus the sum of worst deficits and every further press finally costs as many slots as one letter has missing moves and a nonempty list of wins is possible exactly when such a partial machine has it,the folding procedure that finds the partial machine is a written argument,delay_slots delay_profile opposite_fold
detent_lean,The fewest adjustable readings with a product test in Lean,../proofs/DetentTheorem.lean,theorem readings,motion,whole ticks for every label on each reading,choose one position on every reading,trials passed by all readings,admit exactly any requested downward closed family of trials,adjustable readings,lean,the fewest readings equal the fewest chains that partition all trials and pass the product test and six readings for four labels need four positions and eight ticks while ten for five labels need five and seventeen,additive nonnegative whole scores with a fixed scale on every reading and the solid that carries them is a separate argument,meter_detents meter_product detent_search
prices_lean,When prices can keep the cheap plays of a directed network in Lean,../proofs/Prices.lean,theorem exact_records,graph,finite directed network with a budget,walk in either direction at one symmetric price,records of walks within a cap,keep exactly the cheap forward records,integer prices,lean,a rank that rises along every row gives positive symmetric prices and a cap that keep exactly the cheap forward records and no such prices exist when every row is useful and the network has a directed cycle,walks may pass the finish and a rank is given while price_theorem treats first visits and sorting,arc_price potential leftmost station_bound price_theorem
lifting_lean,Lifted routes certify minima in Lean,../proofs/Lifting.lean,theorem exact_by_potential,graph,fine states over a coarse graph,lift one coarse route,coarse potential,certify a physical minimum,steps,lean,one lifted route and a potential on the coarse graph prove the exact minimum between two sets of fine states,the map from motion to the coarse graph is an assumption,route_lift layer_price
readout_lean,One hidden graph decides every batch of pairs in Lean,../proofs/GraphReadout.lean,theorem batch_detect,graph,two families of involutions and an edge predicate,multiply the four-letter words of distinct pairs,equality with the identity,read many adjacency questions at once,number of pairs,lean,the word of a pair is trivial on an edge and has order two otherwise and a batch of distinct pairs is trivial exactly when all of them are edges,an embedding of this group into a finitely presented host is separate,run_universal shift_readout central_pairs
gate_flips,Gates that must all change certify a shortest solution in Lean,../Puzzle.lean,theorem concrete_optimum,graph,puzzle with a list of two-state gates,change exactly one gate at each step,parity of every gate,change all gates,steps,lean,k gates that must all change need k steps so a concrete solution with k steps is shortest,that a real step changes one gate is a geometric argument outside Lean,layer_price route_lift
~~~

Change these cells of existing rows.

| id | column | old | new |
|---|---|---|---|
| corner_lean | limit | requires sole deficit repair and idle laws plus bounded rank and excludes board specific counting | requires sole deficit repair and idle laws plus bounded rank which lattice_slope derives for boards and excludes board specific counting |
| corner_block | limit | assumes axis absorption and corner predicates with Bypass geometry separate | assumes axis absorption and corner predicates which planar_budget and bypass_lean derive for boards |
| peg_tree | limit | ten pass packing computed separately and no physical wire assumptions | packing numbers through ten passes are in peg_table and no physical wire assumptions |
| delay_profile | limit | formal matching proof assumes time lists and language reduction is mathematical | formal matching proof assumes time lists which delay_lean derives from the machine |
| plane_six | limit | more copies and asymptotic margins outside Lean | more copies are in plane_rows and asymptotic margins are outside Lean |
| opposite_scans | limit | concrete markers and embedding into V for regular languages are separate | concrete markers are in two_scans and the embedding into V for regular languages is separate |

## (b) Line for the topic table of research/README.md

Insert after the line that begins `| When does a physical route preserve an abstract optimum?`.

~~~text
| Which claims has a computer checked? | [Every Lean file and where it stops](lean_coverage.md) · [One verdict for each file](lean_audit.md) |
~~~

## (c) Row for research/background/experiments.md

Insert as the first row of the table under "Which conclusion is proved?".

~~~text
| Does a Lean file prove what the note says? | [A comparison of every file with its claims](lean_coverage.md), with one command for all files and a test that replays the new theorems by brute force. | [Lean checker](../lab/check_station.py) · [Checker tests](../lab/test_check_station.py) · [Replay](../lab/test_lean_coverage.py) <!-- claims lean_coverage prices_lean price_theorem station_theorem spine_state long_ambush lifting_lean readout_lean gate_flips --> |
~~~

## (d) Changes in research/open_questions.md

No row is settled by this work. Two rows now cite a Lean theorem for boards.

1. `research/open_questions.md`. The dichotomy now holds in Lean for boards. The question about C stays open.

   Old text:

   ~~~text
   and the [Lean dichotomy](../proofs/CornerSlope.lean). A long plateau by itself does not certify C.
   ~~~

   New text:

   ~~~text
   and the [Lean theorem for every finite board](../proofs/LatticeBoard.lean), which gives d ≤ C ≤ dR without a formula. A long plateau by itself does not certify C.
   ~~~

2. `research/open_questions.md`. The closed case now has a Lean proof.

   Old text:

   ~~~text
   attaining L + 2k at k = L − 2 is equivalent to attaining it for every k.
   ~~~

   New text:

   ~~~text
   attaining L + 2k at k = L − 2 is equivalent to attaining it for every k. [Lean proves this test](../proofs/PlanarBoard.lean) for every board on which both axes vary.
   ~~~

## (e) Lean modules

All files pass Lean 4.12 without `sorry` and use only `propext`, `Classical.choice` and `Quot.sound`.
The new checker finds the theorem names by itself, so the lists are for reference only.

* **BoardProduct** (17 theorems). Put CornerSlope before it. Theorems: `total_le`, `total_same`, `on_self`, `on_other`, `on_append`, `run_on`, `on_sublist`, `lift`, `robust_iff`, `total_succ`, `length_total`, `on_block`, `off_block`, `on_serial`, `combine`, `shortest_sum`, `shortest_split`.
* **BypassBoard** (39 theorems). Put CornerSlope, CornerBlock, LatticeBoard, PlanarBoard before it. Theorems: `pt_eta`, `next_X`, `next_Y`, `next_W`, `mem_box`, `free_row`, `free_last`, `free_top`, `free_range`, `mem_pt`, `mem_cells`, `printed`, `slide_X`, `slide_W`, `slide_Y`, `drop_one`, `drop_two`, `rest`, `run_track`, `solves_track`, `size`, `two`, `shape`, `left_end`, `right_end`, `column`, `short`, `alt_length`, `alt_calls`, `alt_odd`, `alt_even`, `tip`, `fall`, `settle`, `forward`, `late_step`, `late_length`, `least`, `price`.
* **DelaySlots** (55 theorems). Put DelayProfile before it. Theorems: `Rule.run_append`, `Rule.run_cons`, `Rule.run_split`, `Rule.run_join`, `Rule.back`, `Buttons.run_append`, `Buttons.press_inj`, `Buttons.back`, `times`, `perm_of_same`, `map_nodup`, `append_nodup`, `fits_map`, `assign`, `mem_copies`, `copies_nodup`, `copies_get`, `copies_length`, `mem_lacking`, `mem_missed`, `balanced`, `data`, `Times.start`, `Times.goal`, `Times.ahead`, `Times.behind`, `pinned`, `clock`, `contains`, `button`, `builds`, `exact`, `profile`, `peak_congr`, `one_more`, `Times.later`, `bound`, `never`, `sub`, `crossed_live`, `core_move`, `core_press`, `core_win`, `core_follows`, `core_agrees`, `core_trim`, `possible`, `no_wins`, `two_stuck`, `two_late`, `two_start`, `two_wins`, `two_times`, `two_cost`, `challenge`.
* **DetentTheorem** (34 theorems). Put MeterProduct before it. Theorems: `total_perm`, `score_perm`, `score_mono`, `score_none`, `filter_perm`, `least`, `arrange`, `needs`, `builds`, `readings`, `nodup_le`, `mem_copies`, `copies_length`, `all_used`, `bind_length`, `mem_parts`, `labels_out`, `labels_append`, `product_append`, `product_floor`, `faces_length`, `faces_split`, `on_split`, `pick_iff`, `nested_members`, `level`, `room`, `chain_nodup`, `member_size`, `possible`, `good`, `crowd`, `four`, `five`.
* **LatticeBoard** (55 theorems). Put CornerSlope before it. Theorems: `filter_le`, `filter_lt`, `copies_self`, `copies_other`, `erased`, `kept`, `crowd`, `quota`, `mem_every`, `every_length`, `map_nodup`, `every_nodup`, `total_le`, `total_lt`, `next_same`, `next_other`, `past_next`, `Past.trans`, `past_irrefl`, `Slides.unique`, `Slides.inside`, `Slides.blocked`, `Slides.other`, `Slides.along`, `room_next`, `go_slides`, `slide_spec`, `step_iff`, `idle_iff`, `past_back`, `persist`, `still`, `needed`, `varies_iff`, `calls_length`, `mem_calls`, `calls_nodup`, `sign_true`, `needs_sign`, `corner_iff`, `not_corner`, `at_most`, `settled`, `laws`, `far_le`, `sink_iff`, `at_least`, `corner_price`, `other_price`, `shortest_unique`, `slope`, `forward_iff`, `repeated`, `two_more_from`, `two_more`.
* **LongAmbush** (17 theorems). Put Sensors before it. Theorems: `tri_eq`, `far_symm`, `far_lt`, `far_same`, `ahead_column`, `ahead_row`, `slow`, `ahead_start`, `down`, `climb`, `early_distance`, `early_sharp`, `early_last`, `final_stops`, `final_distance`, `final_sharp`, `final_last`.
* **PegTable** (24 theorems). Put PegCodes before it. Theorems: `eat_iff`, `fits_iff`, `parses_all`, `matchings_all`, `hitting`, `tagged`, `live_all`, `few`, `packs_sound`, `mask_length`, `upper_sound`, `lower_sound`, `signs_length`, `row`, `zero_passes`, `two_passes`, `four_passes`, `six_passes`, `eight_passes`, `ten_passes`, `ten_hold`, `parity`, `odd_passes`, `at_most_ten`.
* **PlanarBoard** (21 theorems). Put CornerSlope, CornerBlock, LatticeBoard before it. Theorems: `next_back`, `return_slide`, `absorb`, `solves_iff`, `axis_back`, `call_cmd`, `cmd_call`, `run_turn`, `back_again`, `robust_turn`, `robust_call`, `forward_call`, `corner`, `positive_iff`, `solves_turn`, `planar_lower`, `planar_upper`, `planar_price`, `planar_blocked`, `forward_price`, `one_budget`.
* **PlaneRows** (29 theorems). Put PlaneMinimum before it. Theorems: `mem_copies`, `copies_nodup`, `fin3`, `mem_labels`, `bind_nodup`, `labels_nodup`, `sum_erase`, `score_le`, `le_score`, `within_le`, `legal_passes`, `total_le`, `one_copy`, `miss`, `tri_eq`, `local_check`, `off_of`, `triangle`, `passes_iff`, `six_exact`, `labels_split`, `score_none`, `score_lift`, `small_eq`, `none3_iff`, `part_iff`, `legal_lift`, `at_least_six`, `rows_iff`.
* **PriceTheorem** (30 theorems). Put Prices, StationBound before it. Theorems: `cost_append`, `Ahead.join`, `Ahead.split`, `Useful.sides`, `rest_exists`, `bill_encode`, `rises`, `acyclic_of_rank`, `replay`, `finish_of`, `prefix_of`, `ordered`, `topological`, `ranked`, `spread`, `cost_map`, `lower`, `cost_kept`, `play_walk`, `play_route`, `route_play`, `route_path`, `priced`, `exact_iff`, `path_keep`, `path_forget`, `path_cut`, `walk_of`, `endpoint_iff`, `potential`.
* **RetreatBoard** (22 theorems). Put CornerSlope before it. Theorems: `follow_append`, `level_iff`, `robust_level`, `slides`, `slides_once`, `left_drop`, `left_run`, `positive_bound`, `signed_bound`, `pairs_length`, `after_Y`, `after_pairs`, `one_more`, `signed_safe`, `positive_safe`, `signed_length`, `positive_length`, `positive_sub`, `price`, `forward_price`, `one_retreat`, `no_trap`.
* **SpineSearch** (19 theorems). Put Prices, StationBound, PriceTheorem, StationTheorem before it. Theorems: `left_nil`, `left_length`, `left_done`, `left_suffix`, `left_append`, `waits`, `ahead_ends`, `word_append`, `rest_edge`, `fold_min`, `right_initial`, `waiting_step`, `right_step`, `empty_iff`, `search`, `fewest`, `low_of`, `still_rest`, `two_orders_search`.
* **StationTheorem** (33 theorems). Put Prices, StationBound, PriceTheorem before it. Theorems: `replay`, `straight`, `needs`, `grab`, `fins`, `part`, `next_exists`, `next_spec`, `size`, `first_label`, `last_label`, `below`, `tail_ne`, `path_play`, `play_walk`, `same_rows`, `only_last`, `path_route`, `follow`, `builds`, `ends`, `word_ends`, `first_split`, `skip_pre`, `normal`, `minimum`, `attained`, `listed`, `unit_cost`, `two_spine`, `two_first`, `two_second`, `five`.
* **SwitchTimes** (2 theorems). Put CornerSlope, CornerBlock, LatticeBoard, PlanarBoard, BypassBoard, BoardProduct before it. Theorems: `exact`, `increment`.
* **TwoScans** (13 theorems). Put ThreePass, OppositeScans, ProbeInversion before it. Theorems: `swap_at`, `swap_off`, `swap_twice`, `mark_twice`, `mark_inj`, `moves`, `square`, `spare_injects`, `spare_onto`, `spare_walk`, `single_target`, `two_markers`, `two_scans`.

## (f) Corrections to existing files

In `lab/check_station.py` three entries were wrong. All three are repaired by the patch.

* The entry for `TowerProduct` named the structures Energy, End, Inside, Score, Verified and Tight, some of them twice, instead of the
  fourteen theorems. A structure depends on no axioms, so this entry tested nothing.
* The key `IntegerPenalty` was written twice. Python keeps the second and silently drops the first.
* Twenty-three files and `Puzzle.lean` were not audited at all.

The remaining corrections are replacements of text. Each old text occurs exactly once in its file.

1. `research/background/experiments.md`. The numbers 526 and thirty-one are out of date. The old checker already listed 3,112 names in 98 modules.

   Old text:

   ~~~text
   The station check reports axiom dependencies for 526 named conclusions in thirty-one modules.
   ~~~

   New text:

   ~~~text
   The station check reports the axioms of every theorem in every Lean file. Use `--jobs 4` to run several files together, and see [what the files cover](lean_coverage.md).
   ~~~

2. `research/departure/spine_control.md`. The sentence understates what exists. The ledger row `spine_lean` already points to that file.

   Old text:

   ~~~text
   The argument is mathematical. It has no Lean verification, numerical experiment or physical validation here.
   ~~~

   New text:

   ~~~text
   The topological arguments have no Lean verification, numerical experiment or physical validation here. [SpineTravel.lean](../proofs/SpineTravel.lean) checks the combinatorial step of the second guarantee, the reduction to finite menus and the integer price criterion, with compactness and open failures as hypotheses.
   ~~~

3. `research/words/peg_codes.md`. The packing number is now a Lean theorem.

   Old text:

   ~~~text
   Computing the specific ten-pass packing number remains a separate exhaustive Python check.
   ~~~

   New text:

   ~~~text
   [PegTable.lean](../proofs/PegTable.lean) proves every row of the table in the column of maximum depths, and that only alternating signs attain it, with [fifteen pairings that meet every balanced string](lean_coverage.md#ten-passes-hold-32768-pegs). The final column of the table remains outside Lean.
   ~~~

4. `research/tilt/corner_slope.md`. The listed steps are now in Lean.

   Old text:

   ~~~text
   The reduction to lattice corners, enumeration on eleven cells, tower construction and product rule are separate mathematical arguments.
   ~~~

   New text:

   ~~~text
   [LatticeBoard](../proofs/LatticeBoard.lean) derives these laws from full slides on every finite list of cells and proves the theorem above for boards. [RetreatBoard](../proofs/RetreatBoard.lean) proves both prices of the eleven chambers and the single retreat, [BoardProduct](../proofs/BoardProduct.lean) the product rule and [SwitchTimes](../proofs/SwitchTimes.lean) every list of positive switch times. The number of shortest scripts and the tower remain separate mathematical arguments.
   ~~~

5. `research/tilt/tilt_corner.md`. The listed steps are now in Lean.

   Old text:

   ~~~text
   The derivation of these hypotheses and of the specific value of H from the chamber list is mathematical.
   ~~~

   New text:

   ~~~text
   [PlanarBoard](../proofs/PlanarBoard.lean) derives these hypotheses from full slides on every board in which both axes vary and proves the one-budget test. [LatticeBoard](../proofs/LatticeBoard.lean) says when H is finite, and [BypassBoard](../proofs/BypassBoard.lean) proves the price of the family above for every $H\ge3$. Removing axes that never vary, the solver and the enumerations are outside Lean.
   ~~~

6. `research/tilt/tilt_chain.md`. The lower bound is now in Lean.

   Old text:

   ~~~text
   An alternating XY chain attains this bound because its periodic extension adds just $2k$ commands.
   ~~~

   New text:

   ~~~text
   An alternating XY chain attains this bound because its periodic extension adds just $2k$ commands. Lean checks the lower bound for every finite board and every set of starts as `two_more_from` in [LatticeBoard](../proofs/LatticeBoard.lean).
   ~~~

7. `research/words/opposite.md`. The marker group is now constructed in Lean.

   Old text:

   ~~~text
   The concrete marker group, finite-presentation embedding, V implementation and motion transfer are external.
   ~~~

   New text:

   ~~~text
   [TwoScans](../proofs/TwoScans.lean) builds the marker group and proves the equivalence for every alphabet without that assumption. The finite-presentation embedding, V implementation and motion transfer are external.
   ~~~

8. `research/spaces/filtration.md`. The file holds 45 theorems and the checker now audits all of them.

   Old text:

   ~~~text
   audits six named conclusions.
   ~~~

   New text:

   ~~~text
   audits every theorem in the file.
   ~~~

9. `research/spaces/flat_orders.md`. The number changes because private lemmas are audited too.

   Old text:

   ~~~text
   prepends the coordinate file in memory and checks 55 named conclusions across both files with Lean 4.12.
   ~~~

   New text:

   ~~~text
   prepends the coordinate file in memory and checks every theorem of both files with Lean 4.12.
   ~~~

10. `research/spaces/fork_bound.md`. The file holds 23 theorems and the checker now audits all of them.

   Old text:

   ~~~text
   audits eleven named conclusions.
   ~~~

   New text:

   ~~~text
   audits every theorem in the file.
   ~~~

11. `research/universal/universal_sublevels.md`. The file holds 54 theorems and the checker now audits all of them.

   Old text:

   ~~~text
   audits nine named conclusions.
   ~~~

   New text:

   ~~~text
   audits every theorem in the file.
   ~~~

12. `research/README.md`. The board versions are now in Lean.

   Old text:

   ~~~text
   [Lean proves the slope gap](../proofs/CornerSlope.lean) for abstract commands. A real bead must satisfy
   ~~~

   New text:

   ~~~text
   Lean proves [the slope gap for every finite board](../proofs/LatticeBoard.lean), [both prices of the maze](../proofs/RetreatBoard.lean) and [the whole Bypass family](../proofs/BypassBoard.lean). A real bead must satisfy
   ~~~

13. `research/papers.md`. The audit asked for is done for the discrete part.

   Old text:

   ~~~text
   [The lattice classification](corner_slope.md) and [abstract Lean proof](../proofs/CornerSlope.lean) give the slope gap. [Bypass](tilt_corner.md) sets the switch time and [counts every optimum](bypass_count.md). Lean checks the [two-axis price inequalities](../proofs/CornerBlock.lean). Independently audit the enumerations, the three-dimensional retreat and prior work on fault-tolerant synchronization.
   ~~~

   New text:

   ~~~text
   [The lattice classification](corner_slope.md) gives the slope gap, and Lean proves it for [every finite board](../proofs/LatticeBoard.lean) from [abstract laws](../proofs/CornerSlope.lean). [Bypass](tilt_corner.md) sets the switch time, with [the whole family](../proofs/BypassBoard.lean) and the [one-budget test](../proofs/PlanarBoard.lean) in Lean, and [counts every optimum](bypass_count.md). Lean also proves [both prices of the three-dimensional retreat](../proofs/RetreatBoard.lean). Independently audit the enumerations and prior work on fault-tolerant synchronization.
   ~~~

14. `research/background/experiments.md`. New files.

   Old text:

   ~~~text
   | Can the signed lower bound and positive upper be checked together? | [All budgets given a three-command solution](tilt_corner.md) | [Lean](../proofs/CornerBlock.lean) <!-- claims corner_block --> |
   ~~~

   New text:

   ~~~text
   | Can the signed lower bound and positive upper be checked together? | [All budgets given a three-command solution](tilt_corner.md) | [Lean](../proofs/CornerBlock.lean) · [every two-axis board](../proofs/PlanarBoard.lean) · [every Bypass board](../proofs/BypassBoard.lean) <!-- claims corner_block planar_budget bypass_lean --> |
   ~~~

15. `research/background/experiments.md`. New files.

   Old text:

   ~~~text
   | Does the slope proof require lattice geometry? | [Abstract repair commands with bounded rank](corner_slope.md) | [Lean](../proofs/CornerSlope.lean) <!-- claims corner_lean --> |
   ~~~

   New text:

   ~~~text
   | Does the slope proof require lattice geometry? | [Abstract repair commands with bounded rank](corner_slope.md) | [Lean](../proofs/CornerSlope.lean) · [finite boards](../proofs/LatticeBoard.lean) · [eleven chambers](../proofs/RetreatBoard.lean) · [separate boards](../proofs/BoardProduct.lean) · [switch times](../proofs/SwitchTimes.lean) <!-- claims corner_lean lattice_slope retreat_lean board_product switch_times --> |
   ~~~

16. `research/background/experiments.md`. New file.

   Old text:

   ~~~text
   | [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/PegCodes.lean) <!-- claims peg_tree --> |
   ~~~

   New text:

   ~~~text
   | [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/PegCodes.lean) · [the table through ten passes](../proofs/PegTable.lean) <!-- claims peg_tree peg_table --> |
   ~~~

17. `research/background/experiments.md`. New file.

   Old text:

   ~~~text
   [Tests](../lab/test_opposite.py) · [Lean](../proofs/OppositeScans.lean) <!-- claims opposite_scans opposite_fold opposite_enum --> |
   ~~~

   New text:

   ~~~text
   [Tests](../lab/test_opposite.py) · [Lean](../proofs/OppositeScans.lean) · [without an assumption on markers](../proofs/TwoScans.lean) <!-- claims opposite_scans opposite_fold opposite_enum two_scans --> |
   ~~~

18. `research/universal/prices.md`. The listed steps are now in Lean.

   Old text:

   ~~~text
   The first-hit reduction for the negative theorem, trimming, the necessity of a potential and finite graph sorting above are handwritten.
   ~~~

   New text:

   ~~~text
   [PriceTheorem.lean](../proofs/PriceTheorem.lean) proves both theorems of this page completely, with trimming, both stopping conventions, the sorting of a finite graph and the forced potential.
   ~~~

19. `research/boards/spine.md`. Both arguments are now in Lean.

   Old text:

   ~~~text
   The combined construction and compressed search argument above remain handwritten.
   ~~~

   New text:

   ~~~text
   [StationTheorem.minimum](../proofs/StationTheorem.lean) proves the minimum station theorem in both directions with the prices above, and that the first board on this page has the fewest stations. [SpineSearch.fewest](../proofs/SpineSearch.lean) proves that the compressed search finds this minimum.
   ~~~

20. `research/spaces/plane_min.md`. The theorem for all p is now in Lean.

   Old text:

   ~~~text
   The precision argument and the remaining constructions below are separate written proofs.
   ~~~

   New text:

   ~~~text
   [PlaneRows.lean](../proofs/PlaneRows.lean) proves that six is the minimum for every $p\ge2$, with the rows of the next section. The precision argument and the constructions after it are separate written proofs.
   ~~~

21. `research/observation/sensors_lean.md`. The families are now in Lean.

   Old text:

   ~~~text
   The families attaining both bounds at arbitrary sizes are proved on this page.
   ~~~

   New text:

   ~~~text
   [LongAmbush.lean](../proofs/LongAmbush.lean) checks the families that attain both bounds at every size.
   ~~~

22. `research/README.md`. New file.

   Old text:

   ~~~text
   | [Lean proof of sensor bounds](sensors_lean.md) |
   ~~~

   New text:

   ~~~text
   | [Lean proof of sensor bounds](sensors_lean.md) and of [machines that need all of them](../proofs/LongAmbush.lean) |
   ~~~

23. `research/README.md`. New file.

   Old text:

   ~~~text
   | [Symmetric price theorem](prices.md) |
   ~~~

   New text:

   ~~~text
   | [Symmetric price theorem](prices.md) · [Lean](../proofs/PriceTheorem.lean) |
   ~~~

24. `research/README.md`. New file.

   Old text:

   ~~~text
   | [Minimum station theorem](spine.md) · [Compiler](../lab/spine.py) |
   ~~~

   New text:

   ~~~text
   | [Minimum station theorem](spine.md) · [Compiler](../lab/spine.py) · [Lean](../proofs/StationTheorem.lean) |
   ~~~

25. `research/background/experiments.md`. New file.

   Old text:

   ~~~text
   [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/PlaneMinimum.lean) <!-- claims plane_six --> |
   ~~~

   New text:

   ~~~text
   [Lean audit](../lab/check_station.py) · [Formal proof](../proofs/PlaneMinimum.lean) · [every number of planes](../proofs/PlaneRows.lean) <!-- claims plane_six plane_rows --> |
   ~~~

26. `research/boards/delay_slots.md`. The listed steps are now in Lean.

   Old text:

   ~~~text
   Pinning, the language reduction and the rejection argument above are separate mathematical steps.
   ~~~

   New text:

   ~~~text
   [DelaySlots.lean](../proofs/DelaySlots.lean) starts from the machine and proves the pinning, the rejection argument and the boxed minimum for every $N$ above the threshold, the cost $D$ of one more press, and $2N+1$ for the opening challenge. It also proves that a nonempty list of wins is possible exactly when some trim partial machine has these wins through $N$. That folding finds this machine is a separate written argument.
   ~~~

27. `research/background/experiments.md`. New file.

   Old text:

   ~~~text
   [Lean](../proofs/DelayProfile.lean) · [Census](../lab/test_delay_slots.py) <!-- claims delay_slots delay_profile delay_census --> |
   ~~~

   New text:

   ~~~text
   [Lean](../proofs/DelayProfile.lean) · [from the machine](../proofs/DelaySlots.lean) · [Census](../lab/test_delay_slots.py) <!-- claims delay_slots delay_profile delay_census delay_lean --> |
   ~~~

28. `research/tracks/detents.md`. The theorem for all readings together is now in Lean.

   Old text:

   ~~~text
   The global partition search, physical slots and continuous topology are outside the formalization.
   ~~~

   New text:

   ~~~text
   [DetentTheorem.lean](../proofs/DetentTheorem.lean) proves the product test for all readings together, the condition $Q\ge n$ and $k\ge2$, and the two exact limits in the next section. The search, its table for smaller limits, physical slots and continuous topology are outside Lean.
   ~~~

29. `research/background/experiments.md`. New file.

   Old text:

   ~~~text
   [Direct integer search](../lab/test_detents.py) <!-- claims meter_detents detent_search --> |
   ~~~

   New text:

   ~~~text
   [Direct integer search](../lab/test_detents.py) · [Lean](../proofs/DetentTheorem.lean) <!-- claims meter_detents detent_search detent_lean --> |
   ~~~

30. `research/README.md`. New file.

   Old text:

   ~~~text
   | [Detents and dynamic range](detents.md) · [Exact search](../lab/detents.py) |
   ~~~

   New text:

   ~~~text
   | [Detents and dynamic range](detents.md) · [Exact search](../lab/detents.py) · [Lean](../proofs/DetentTheorem.lean) |
   ~~~
