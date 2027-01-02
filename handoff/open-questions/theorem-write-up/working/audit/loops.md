# Audit: loops, limits and play without looking

Repository at commit 912ffad, read only. Files audited: `proofs/NoIdleLoops.lean`, `LoopsKept.lean`, `StepGraphs.lean`, `PuzzleLimits.lean`, `BlindPlay.lean`, `SlideBlind.lean`. Statements of `SlidingPlates.lean`, `PlateHomotopy.lean` and `PlatePaths.lean` were read only for the comparison in section 2.

How this report came about. No earlier draft of it was found, and the numbered questions of the original task for this group are not known to the writer, who also wrote `solid.md`. Section 2 answers what was asked about the rod and the new files.

Lean was used once per file to print types (`loops/run.sh`, output in `loops/*.log`, list in `loops/summary.txt`). All six files pass with their "Prepend" file, no error and no `sorry`. The theorems for which axioms were printed use at most `propext`, `Classical.choice`, `Quot.sound`. `StepGraphs.lean` has no `#print axioms` lines of its own. The four that were printed here (`homotopy`, `lift`, `unique_play`, `merge_sharp`) use the same three. Three remarks below are supported by the small finite search `loops/small.py`.

## 1. Five meanings of "the same puzzle"

The files of this group use different relations under similar words. Prose that names them in one breath rounds up.

| Name | File | What is matched | Loops |
|---|---|---|---|
| `Plays L read Z d` | UniversalPuzzle 82 | every position is shown, and between any two legal states a play with exactly k changes of the reading exists iff a solution with exactly k moves does, with at most (k+3)d piece moves | not mentioned |
| `NoIdleLoops.Exact L read Z d` | NoIdleLoops 1379 | as above, move by move | two walks with the same ends deform iff their solutions agree after cancelling moves undone at once. The puzzle is a **graph**. A ring of four positions is a loop |
| `LoopsKept.SameLoops e R S` | LoopsKept 141 | as above, for a set R of legal settings read off some of the switches | the puzzle is a set of settings with every legal **square filled**. Two commuting flips are not a loop |
| `StepGraphs.Exact` of a `Reading` | StepGraphs 698 | a condition on places (rooms and corridors), from which the matching follows | graph, as in NoIdleLoops. Loops and parallel edges allowed |
| `BlindPlay.Blind L read Z` | BlindPlay 1235 | for every route one fixed list of pushes plays it from every legal state with the right reading and ends in one state | not mentioned |

On the machine side all three notions of deformation agree: insert or delete a step undone at once, and pass a legal square on the other side. NoIdleLoops allows "squares" that are not proper (the two middle states equal, or start and end equal). These add nothing (`small.py`, check 3, for two and three pieces; the general argument is the same case split and is not written in Lean).

## 2. The four places of a rod, and the new files

**My analysis, from `PlatesOnRods.lean` alone.** At whole steps a rod has four places (p, q). The place picks one literal of its rule: number 2 if q, else number 1 if p, else number 0 (`use`, the same function as `LoopsKept.pick`). `Allowed c s w` says that the picked literal is true at the plates s, or that the rule asks for both places of one plate and so says nothing. So the allowed places are a nonempty union of {(0,0)}, {(1,0)} and {(0,1),(1,1)} inside one filled square. Each of the seven unions is connected and contractible. This gives the `joined` and `flat` conditions of `LoopsKept.Tight`. Over one plate move, and over a legal square of plate moves, one literal stays true at all corners, because otherwise the corner that makes every named literal false would be illegal. This gives `edge`, `edge_joined` and `square`. So whole-step walks of the box have exactly the loops of the plates.

**What the new files prove.** The same statement for continuous sliding, in all dimensions, and in Lean. `sliding_iff` turns the whole continuous space of the box into plate values, rod values and one test per rod, where the test asks the corner condition above on the smallest face. `Cubes.choice_on_face` is the "one literal stays true" step for a face of any dimension. `fiber_contracts` is the "allowed places contract" step, also with plates halfway. `plate_equivalence` gives the homotopy equivalence onto the filled cubes, and `path_classes` gives: for any two fitting arrangements a, b and any two paths from a to b, the paths deform into each other with ends fixed iff their plate readings do. `every_class` adds that every class of plate paths occurs. Hypotheses: rules of at most three literals, distinct plate numbers below N. Zero gap, translations only, fixed wall. So my whole-step analysis is contained in the new result as far as content goes, and it adds nothing beyond a shorter route to a purely combinatorial version.

**What exactly is left for "different ways to solve stay different" with sliding parts.**

1. *From continuous plate paths to walks. Written, not in Lean.* `path_classes` compares paths with continuous plate paths in the space of filled cubes. `Exact`, `SameLoops` and `Walk` speak of lists of single flips. No Lean file mentions both (`Cubes` occurs only in the three new files). The missing lemma, for finitely many switches and a list F of rules: between two legal settings s, t, every path in `Cubes F` is `Same` as the path that follows some walk in `Meets F`, and the paths of two walks are `Same` iff the walks are related by `Deform`. `plate_paths.md` proves it in words ("Clauses on switches" and "Reading a continuous play and its price").
2. *From all plates to what the player sees. Written, not in Lean.* The reading in the new files includes every helper plate. For a table of legal settings `visible_plate_classes` forgets the helpers, and for a puzzle graph `plate_graph` reads the box of `small_exact` with 94n + 10g + 117 moving parts. With the lemma of point 1 both would follow from `path_classes` and the Lean theorems `split_keeps_loops` or `small_exact`, except for holes of higher dimension and the continuous reading into the graph. This is a short deduction that nobody wrote down.
3. *Exact counts and loops in one statement.* `every_box` counts visible slides. `path_classes` counts nothing. That the reduced solution of a class can be played with exactly its number of moves is written (`plate_paths.md`), not in Lean.
4. *Gaps and turning.* `plate_trim`, `plate_turns` and `plate_turn_gaps` are written. Lean checks only local inequalities.
5. *The box with the latch.* Missing. The latch makes moves that cannot be reversed, so "deform" itself has to be restated for directed moves. Another agent's early record (`handoff/open-questions/counterexamples/filing/final.md`) argues that the present box of `OneLatch.lean` does have extra loops, already for two positions with a move each way. I did not check that argument.

**A purely combinatorial join is also open and smaller.** `small_exact` gives a list F of short rules, `rods_keep_loops` adds one rod for each rule and keeps the loops, and `fits_iff` says that these are the whole-step places of the solid box. Three things stand between them: the two `Deform` relations live in different namespaces (section 1), `small_exact` promises only `Short F` and not that no rule asks for both places of one piece (drop such rules first, then the number of rules is "at most"), and `SameLoops` gives no bound on hidden moves, so the bound (k+3)d of `Exact` is lost. Nobody wrote this down.

## 3. NoIdleLoops.lean

### `NoIdleLoops.lean` `same_trace` (line 1338), `every_chain` (2115), `quiet_walks` (2141)
- Says: Take the machine `Fits C out σ` of `UniversalPuzzle.lean` for any circuit C and any fixed switches σ. Two walks with the same ends deform into each other iff their lists of crossings agree after cancelling a crossing followed by its reverse. A crossing is an ordered pair (x, y) of different pictures that the circuit accepts, together with a direction. Every chain of crossings between the pictures of two legal states is the crossing list of some walk between them. If two walks with the same ends never change the uncovered picture, they deform into each other.
- Definitions it rests on: `Walk` 101, list of visited states, each step moves one piece. `Deform` 109, see section 1. `Same inv` 226, equal up to inserting or deleting e followed by inv e. `trace` 976. `Chain` 985.
- Hypotheses easy to overlook: finitely many picture bits (`Listed V`). Nothing is assumed about the circuit, so nothing here is about a puzzle yet.
- Does not say: anything about a space of states, squares and cubes, or about solids.
- Mismatch with prose: none. The header marks the statement about the whole space as "an argument on paper, not checked by Lean".

### `NoIdleLoops.lean` `both_orders` (2200), `right_idles` (2220), `right_not_exact` (2236)
- Says: If the circuit accepts x, y in both orders (x ≠ y), there is a closed walk from a legal state that shows the move and then its reverse and does not deform to waiting. If `Right` holds and one position has two pictures, there is a closed walk that shows nothing and does not deform to waiting. If `Right` holds, every move can be reversed, every position has a picture and there is at least one move, then the machine is not `Exact` for any d.
- Definitions it rests on: `Right` (UniversalPuzzle 868), the circuit accepts different x, y iff they show one position or are joined by a move, hence in both orders.
- Does not say: that a machine with idle loops is a bad puzzle. Reachability and lengths stay exact (`machine_plays`).
- Mismatch with prose: none. `research/open_questions.md` line 19 says "The small machine in Lean keeps reachability and may have idle loops." True of `small_machine`. The row does not say that Lean also has `small_exact`, a small machine without them. It should.

### `NoIdleLoops.lean` `exact_of_once` (1958)
- Says: If every position has exactly one picture, and for all x ≠ y there is a move between their positions iff the circuit accepts (x, y) or (y, x), and never both, then the machine is `Exact` with d = 2(4n + 6g + 6), n bits, g gates.
- Hypotheses easy to overlook: the map from pictures to positions is onto and injective. Reversibility is not assumed by name, but the condition forces it.
- Mismatch with prose: none.

### `NoIdleLoops.lean` `small_exact` (2660), `small_exact_pictures` (2682)
- Says: Let Z be a puzzle whose moves can all be reversed, with a start, and let different positions have different pictures of n bits. Let one circuit of g gates tell, for any two pictures, whether the first shows a position, whether the second does, and for two different positions whether they are joined. Then there are 28n + 3g + 37 two-position pieces and 66n + 7g + 80 rules on at most three pieces that are `Exact` for Z with d = 104n + 12g + 144. If every picture shows a position, 19n + 3g + 19 pieces and 45n + 7g + 38 rules do, with d = 68n + 12g + 72. I recomputed the numbers from `exact_circuit` (g' = g + 8n + 11, or g + 5n + 5) and the counts 4n + 3g' + 4 and 10n + 7g' + 3. They agree.
- Hypotheses easy to overlook: the circuit must recognise invalid pictures. The list F is given only as "short".
- Does not say: how to get the circuit, or that the same machine can be played blind (section 9).
- Mismatch with prose: none in `plate_graph`, which uses these numbers (28n+3g+37 plates and 66n+7g+80 rods, together 94n+10g+117).

### `NoIdleLoops.lean` `one_box_exact` (2871)
- Says: For a list of N positions without repetition and a start there is one list F of 28N² + 206N + 101 short rules on a switch for each ordered pair and 12N² + 88N + 46 further pieces. For every reversible puzzle Z on these positions, with σ(p, q) on iff p → q is a move, the box with switches fixed at σ is `Exact` for Z.
- Hypotheses easy to overlook: the positions are listed without repetition (not needed in `one_box`). The switches are constants in `Setting F σ`. They are never part of a walk, so this says nothing about a player who touches them. `one_box` in UniversalPuzzle has 60N + 42 fewer further pieces, but it has idle loops as soon as the puzzle has a move (`right_not_exact`).
- Mismatch with prose: none.

### `NoIdleLoops.lean` `exact_iff_undoable` (2926), `Exact.plays` (1491), `Exact.shorten` (1549)
- Says: For a nonempty finite set of positions, every move can be reversed iff some finite list of short rules with some reading is `Exact` for the puzzle with some d. `Exact` implies `Plays` with the same d. In an exact machine every walk deforms to one whose solution undoes no move at once.
- Does not say: a size. The size is in `small_exact` and `one_box_exact`.
- Mismatch with prose: `research/universal/subtheorems.md` line 59, "The machine can have exactly the loops of the puzzle, in logic | `exact_iff_undoable`, `LoopsKept.lean`". Correct, but it names two different readings of "loops" (section 1) in one row, and it omits `small_exact`, which is the useful one.

## 4. LoopsKept.lean

### `LoopsKept.lean` `same_loops` (845)
- Says: Let R be a set of visible settings and L(x, h) a relation between visible and hidden settings that is `Tight`: L(x, h) implies R(x). Every x in R has some h. For fixed x any two h are joined by hidden walks and all hidden walks with the same ends deform. For a legal visible flip x → y some h fits both, and any two such h are joined by hidden walks that fit both. For a legal visible square some h fits all four corners. Then `SameLoops` holds for the machine L.
- Definitions it rests on: `seen` 128, the list of new visible settings along a walk. `SameLoops` 141, `Tight` 647.
- Hypotheses easy to overlook: no finiteness. Enough, not necessary.
- Mismatch with prose: none.

### `LoopsKept.lean` `rods_keep_loops` (1113), `split_keeps_loops` (1321)
- Says: (rods) Give each rule r of a finite family three literals, which may repeat, such that no rule asks for both places of one piece. The machine in which each rod has two bits that pick a true literal has `SameLoops` with the puzzle "every rule has a true literal". (split) For a finite family of rules cut into m + 1 blocks each, with the same condition across all blocks, the machine with m hidden links per rule has `SameLoops` with the long rules.
- Hypotheses easy to overlook: finitely many rules. Sharpness, which `PlatesOnRods.lean` does not need, since its rods are free for rules that say nothing. Same number of blocks for every rule.
- Does not say: any bound on hidden moves.
- Mismatch with prose: none.

### `LoopsKept.lean` `every_puzzle_keeps_loops` (1486)
- Says: For every n and every set R of settings of n switches there is a relation `fits plate rod a p q` such that the machine with plates n + (number of illegal settings)(n + 1), rods (number of illegal settings)(n + 2) with two bits each, and the condition "every plate fits every rod" has `SameLoops` with R, where the first n plates are read.
- Hypotheses easy to overlook: `fits` is existential. The statement does not reveal that it is the rod rule of `PlatesOnRods.lean`, so the solid box cannot be attached to this theorem as it stands. One has to repeat its two-line composition (`split_keeps_loops`, then `rods_keep_loops`). Up to 2^n illegal settings.
- Mismatch with prose: `index/theorems.md` `loops_kept` says "the same loops, so the same fundamental group". The second half is standard but not in Lean. Otherwise none.

### `LoopsKept.lean` `no_loops` (412), `pairs_major` (288), `two_places_fail` (1603)
- Says: In a set of settings of finitely many switches that contains the majority of any three members, any two walks with the same ends deform into each other. Conditions on pairs of switches give such sets. No machine of finitely many switches with conditions on pairs has `SameLoops` with "three switches are not all equal", whatever three parts are read.
- Does not say: that such a machine cannot *play* a puzzle with a loop. It can, in the sense of `Plays`. See `ring_iff` below.
- Mismatch with prose: none.

## 5. StepGraphs.lean

### `StepGraphs.lean` `project` (918), `lift` (979), `reach` (997), `exits` (1004), `neighbours` (1016)
- Says: Let `R` be a reading of the legal poses by a graph: each pose lies in exactly one station or corridor, and the only steps between places are one step at each end of each corridor. Every play projects to a walk. If R is `Exact` and steps can be reversed, every walk lifts to a play between any two poses over its ends. Two poses are joined iff their vertices are. From every pose of a station one reaches every exit without leaving the station. One gets from station u to station v without entering a third station iff u = v or they are joined by an edge.
- Definitions it rests on: `Reading` 675. `Exact` 698, every place is nonempty, connected, and any two plays inside it with the same ends deform inside it (`Simple` 464), and every legal square is degenerate or stays in one place. `Sharp` 704, places are trees and there are no proper squares. `home` 722, the station of v with the corridors of the edges that start at v.
- Hypotheses easy to overlook: steps can be reversed. `neighbours` is for poses in stations, not in corridors. `project` needs no exactness.
- Mismatch with prose: see `homotopy`.

### `StepGraphs.lean` `homotopy` (1179), `unique_play` (1276), `merge_sharp` (1520)
- Says: In an exact reading two plays with the same ends deform into each other iff their walks agree after cancelling edges undone at once. In a sharp reading every walk without immediate return is traced by exactly one play that never returns to the pose two steps back, for fixed first and last pose. Drawing each vertex as a strand of vertices keeps a reading sharp.
- Mismatch with prose: **yes.** `index/theorems.md` `exact_projection` (line 381): "If a machine maps to a graph with **connected fibers** that can use every exit, every play projects, every walk lifts from every pose, and two plays are deformable into each other exactly when their walks are." Connected is not enough for the last part. Each place must also have no loop of its own, and no legal square may cross between places. Counterexample: one station and no corridor whose poses are the six settings of three switches that are not all equal. It is connected, the graph is a point, and the closed play around the six settings does not deform to waiting (`small.py`, check 2). The Lean theorem is right. The entry should say "connected fibers without loops of their own, with every legal square inside one fiber, and reversible steps". `research/bars/three_mazes_lean.md` states the conditions correctly.

## 6. PuzzleLimits.lean

### `PuzzleLimits.lean` `closed_of_width` (302), `rules_of_closed` (2534), `shown_closed` (331), `one_of_three_out_of_reach` (340), `shortest_play` (436)
- Says: Rules on at most two pieces give sets closed under majority, and for finitely many pieces every such set comes from such rules. So do the pictures shown by any choice of visible pieces. For n ≥ 3 no such machine shows exactly the pictures with at least one of n pieces on. If two legal states are joined, some play moves exactly the pieces on which they differ, once each, and no play is shorter.
- Hypotheses easy to overlook: finiteness is needed only in `rules_of_closed`.
- Mismatch with prose: `research/universal/universal_puzzle_prior.md` line 134 says of `shortest_play` that the file "should cite" Gopalan and others. The header now does. Stale.

### `PuzzleLimits.lean` `every_loop_shrinks` (705), `two_piece_iff` (2650), `no_big_ring` (892), `ring_iff` (1033), `no_odd_loop` (755), `no_odd_tally` (2704)
- Says: If a majority-closed machine `Plays` Z with any reading, every closed solution of Z shrinks to nothing by cancelling a move with its reverse and by replacing two moves with one or with two others that have the same ends. For finite nonempty P the converse holds: Z has a machine with rules on at most two pieces iff every move can be reversed and every closed solution shrinks. Rings with n ≥ 3 positions have one iff n ≤ 4. A puzzle without three pairwise joined positions and with a closed solution of odd length has none.
- Definitions it rests on: `Alike` 471. It fills **every** triangle and **every** square of the puzzle graph, whether or not anything commutes.
- Hypotheses easy to overlook: "machine" means `Plays` here, so loops are not kept. No size is given, and the header says so.
- Does not say: that two-piece rules can play such puzzles without extra identifications. A short deduction nobody wrote down: with `no_loops`, a machine with rules on at most two pieces that is `Exact` in the sense of NoIdleLoops can exist only if the puzzle graph has no cycle at all. So with loops kept, even the rings of three and four are out of reach. It needs the comparison of the two `Deform` relations from section 1.
- Mismatch with prose: none in `index/lean.csv` and the header.

### `PuzzleLimits.lean` `three_is_least` (1120), `rubik_needs_three` (3003), `rubik_iff` (3075)
- Says: "Every finite nonempty reversible puzzle has a machine with rules on at most w pieces" holds iff w ≥ 3. The puzzle `rubik` has one iff w ≥ 3. Its positions are the colourings that come from the solved cube by face turns. A move turns one of six faces by one, two or three quarters. `same_colours` (2897) says the colours determine where every sticker is.
- Hypotheses easy to overlook: face turns only, no slice turns and no turning of the whole cube. Logic, no size.
- Mismatch with prose: none.

### `PuzzleLimits.lean` `hidden_work` (3938), `hidden_work_iff` (4299), `some_trip_is_long` (3973)
- Says: n visible pieces, rules on at most m + 1 pieces, no legal state has all visible pieces on. If from one state s every goal "exactly j is off" can be reached by a play whose piece moves exceed its picture changes by at most r, then n ≤ m^(r+1) + 1. For given n, m, r such a finite machine with a legal s exists iff 1 ≤ n ≤ m^(r+1) + 1. If n is larger, then from every s some goal j has the property that every play to it uses more than r hidden moves.
- Hypotheses easy to overlook: the bound is about the worst goal from one state, not about every state or an average. `some_trip_is_long` also holds when the goal j cannot be reached at all.
- Mismatch with prose: the header, point 2, "Then from every state there is a goal that **costs** hidden moves". For a machine that cannot reach the goal this is true only in the empty sense. Say "a goal that costs more than r hidden moves or cannot be reached". `subtheorems.md` line 61 "some hidden work is unavoidable" is fine.

### `PuzzleLimits.lean` `no_hidden_piece` (4377), `hidden_move_needed` (4402), `at_least_one` (4473)
- Says: Let a machine with rules on at most w pieces show exactly the pictures in R. Suppose R is joined by moves of one visible piece, and in every state every visible move inside R is legal at once. Then one fixed hidden setting serves all of R, and R is given by rules on at most w visible pieces. So if R is joined and is not given by such rules, some legal state blocks a visible move inside R. Example: at least one of n pieces is on, w < n.
- Hypotheses easy to overlook: R is joined.
- Mismatch with prose: **small.** `index/lean.csv` line 128 says "hidden pieces that never have to move can be removed", and the header says "Hidden pieces that never have to be moved are of no use. They can be removed." Without "the pictures are joined" this is false. Six visible pieces with an even number on, checked through three hidden running parities by rules on three pieces: there is no visible move, so no hidden piece ever has to move, and no rules on three visible pieces describe the set (`small.py`, check 1). The list in the header states the condition.

## 7. BlindPlay.lean

### `BlindPlay.lean` `blind_play` (1200), `blind_play_short` (1215), `no_short_program` (2502)
- Says: Take the machine of `machine_plays` (reversible, every position has a picture, `Right`). For every route with k moves from p there is one list of exactly (2·2^n + k + 2)(2n + 4g + 10) pushes. From every legal state that reads p the player reads the positions of the route in order and nothing else, and ends in one fixed legal state. If every position has one picture, (k + 2)(2n + 4g + 10) pushes do. For every n some such machine with pictures of n + 1 bits and 10n + 17 pieces, for the puzzle with two positions, needs at least 2^n pushes for any list that changes the reading from all states that read `false`.
- Definitions it rests on: `push` 109, the piece goes where it is pushed if the new state is legal, else nothing happens. `record` 120, the changes of the reading. `Blindly` 908.
- Hypotheses easy to overlook: the player must know the starting position p and the rules (the program is built from them). `Right`, which accepts both orders and so excludes `Exact`.
- Mismatch with prose: none in the header or `index/lean.csv`.

### `BlindPlay.lean` `blind_solution` (1263), `blind_strategy` (1305), `blind_box` (1381), `blind_box_short` (1607), `blind_iff_undoable` (1466)
- Says: If a machine is `Blind`, then every solution is a legal play of one program with exactly k changes of the reading, and every strategy that looks at the positions so far can be followed by a player who sees only the reading, even if the box is shaken between rounds without changing the reading. The box with the numbers of `one_box` is `Blind` for every reversible puzzle on N positions, after its switches are set. Another box with at most 48N² + 8N pieces and 112N² + 20N rules has programs of at most (4N + k + 2)(64N² + 4N) pushes. A nonempty finite puzzle is reversible iff it has a machine that `Plays` it and is `Blind`.
- Hypotheses easy to overlook: in `blind_box` the switches are only said to exist (∃ σ), while `one_box_exact` names them. They are constants, so a blind player must not push them. `shake` may not change the switches or the reading.
- Mismatch with prose: `subtheorems.md` line 60, "The player can play every solution without seeing the hidden pieces". True for the machines of this file in logic. `not_every_machine` shows it is not true of every machine, and nothing here is about the solid box, `small_exact` or the latch box. In the table "What is settled" it reads as a property of one common machine.

### `BlindPlay.lean` `not_every_machine` (2262), `solve_blind` (1837), `solve_puzzle` (1849), `one_list` (1896), `meet` (1732), `turns_keep_apart` (1916)
- Says: Four pieces with three short rules play three positions in a row, but no program moves from the middle position to the last one from all states of the middle. For finitely many pieces, any legal set and any legal goal state, one list of pushes ends at the goal from every state from which it can be reached. For fixed pieces one list passes through the goal for all legal sets, starts and goals at once. Two states n moves apart can be merged by at most n(n+1)/2 pushes. A list of one-to-one turns keeps different positions different.
- Hypotheses easy to overlook: `one_list` passes **through** the goal and does not stop there, so the player has to notice. `solve_blind` gives no length.
- Mismatch with prose: none.

## 8. SlideBlind.lean

### `SlideBlind.lean` `one_program` (295), `sliding_puzzle` (404), `meet` (184), `turns_keep_apart` (429)
- Says: Positions are tuples of integers. A push adds a fixed vector if the way is free and does nothing otherwise. If a finite list of N positions is closed under pushes, each coordinate stays in a range of length B, and the goal is at most D pushes away from every position, then one list of at most N(BD(D+1)/2 + D) pushes ends at the goal from all of them. For finitely many coordinates in a box 0..B, any legal set, and pushes that each have an opposite push, one list ends at the goal from every legal position from which the goal can be reached.
- Hypotheses easy to overlook: the shift depends only on the push. Every push has an exact opposite. In `sliding_puzzle` the way is free iff the **end** position is legal, so for pushes longer than one step a part may jump over an obstacle. No length is stated there.
- Does not say: that every puzzle with sliding parts is covered. Pieces that slide until they hit something, and wheels that turn without end, are excluded.
- Mismatch with prose: the title, "Every sliding puzzle can be solved with closed eyes", is wider than the theorem. "What is not covered" in the same header corrects it. `index/lean.csv` line 148 "every sliding puzzle with finitely many positions and moves that can be taken back" omits the fixed shift.

## 9. How the theorems of this group fit together

Joined in Lean:
- `UniversalPuzzle` → `NoIdleLoops`, `PuzzleLimits`, `BlindPlay` by concatenation, with the same definitions. `three_is_least` and `rubik_iff` use the machine of `UniversalPuzzle`.
- `split_keeps_loops` and `rods_keep_loops` are composed inside `every_puzzle_keeps_loops`.
- `StepGraphs` is used by `OneMaze`, `ThreeMazes`, `TwoPositions` and `UnwindBars`.
- `GridMotion`, `PlatesOnRods` → `SlidingPlates` → `PlateHomotopy` → `PlatePaths`, by `import`.

Joined only in prose, or not at all:
- `NoIdleLoops`, `LoopsKept` and `StepGraphs` with each other. Three copies of walk and deformation.
- Any of them with the solid box (section 2, points 1 and 2).
- **Exact loops and blind play.** `Blind` is proved for machines that satisfy `Right`, and `right_not_exact` shows that exactly these are not `Exact` as soon as there is a move. So no machine is known in Lean to have both. It looks repairable. For a move accepted in one order only, the program can first swing from a picture to the same picture on the other side, which the machine allows, and then make the move. In `small_exact` the start position also has all invalid pictures, so a program from there may have to search through them. Status: missing.
- Blind play and the latch, or blind play in solids: missing.

So the rows of the table "What is settled" in `subtheorems.md` about loops, blind play, exact lengths in solids and one-way moves are proved for four different machines: `small_exact`, `one_box`, `every_box` and `latchBox`. The page should say that they are not yet one machine. Its item 6 says so for size, loops and limits, but not for blind play.

## 10. Mistakes or stale sentences found, most serious first

1. `index/theorems.md` line 381, `exact_projection`: "connected fibers" is too weak for the statement about deformations. The fibers must have no loops of their own and contain every legal square. A counterexample with six poses is in section 5.
2. `index/lean.csv` line 128 and the header of `PuzzleLimits.lean`, take-away 3: "hidden pieces that never have to move can be removed" is false without "the pictures are joined by single visible moves" (section 6).
3. `research/universal/subtheorems.md` lines 55 to 60: loops, blind play and solids are listed side by side as "parts of the puzzle theorem" without saying that no single machine has them together. Exact loops and blind play are even proved for machines that exclude each other.
4. `research/universal/puzzles.md` line 67, "Round trips stay apart in solids | open", and the section "What is not proved", "Turning ... Nobody has proved that it still blocks". Stale. The first is `lean` for zero gap, sliding, and the reading of all plates (`path_classes`), and `written` for the visible plates. The second is `written` for each fixed design (`plate_turns`, `plate_turn_gaps`).
5. `index/theorems.md` has no entry for `NoIdleLoops` (only named inside `plate_graph`), `PuzzleLimits`, `BlindPlay`, `SlideBlind` or `OneLatch`. So `small_exact`, `two_piece_iff`, `hidden_work_iff`, `blind_box`, `sliding_puzzle` and `one_latch` cannot be found there, although they are finished Lean results.
6. `research/open_questions.md` line 19: the first sentence speaks of idle loops in "the small machine in Lean". It should add that `small_exact` is a small machine in Lean without them, and that only its solid and continuous reading is written.
7. `LoopsKept.lean` header: names `StepGraphs.lean` and `CompactMachine.lean` as the related files and says nothing about `NoIdleLoops.lean`, which has small machines with exact loops. Its "the two files are not joined" (with `PlatesOnRods.lean`) is still true, but `PlatePaths.lean` now answers the same question for solids directly.
8. `NoIdleLoops.lean` header, end: "the parts that do this may bring idle loops back". Answered since. Plates and rods do not, for the reading of all plates (`path_classes`).
9. `PuzzleLimits.lean` header, take-away 2: "a goal that costs hidden moves" includes goals that cannot be reached (section 6).
10. `research/universal/universal_puzzle_prior.md` line 134: "which should cite it". It does now. Section 5b there, "to be checked", is settled by `hidden_work_iff`.
11. `lab/check_station.py`, table `DEPS`: `NoIdleLoops`, `PuzzleLimits` and `BlindPlay` lack their "Prepend" file, so the station run reports them as failed. They pass when `UniversalPuzzle.lean` is put in front (see the top of this report).
