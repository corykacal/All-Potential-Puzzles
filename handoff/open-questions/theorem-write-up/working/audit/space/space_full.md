> Long version, written at commit 912ffad, about 11:50 UTC. The short version `../space.md` is newer and wins where they differ. Main difference: `CompactAll.lean` now also has `puzzle_all` and `pictures_all`.

# Audit: the theorem for motion in space, steps M and A to E

Repository at commit 912ffad, read only. Unfiled material under `/mnt/project-files/handoff/open-questions/` (below: OQ) was read as of 2 January 2027, about 11:50 UTC. It changes while other agents write.

How this report came about. The first task of its writer was `loops.md`. Later he was told to finish `space.md`. No earlier draft of `space.md` existed. `loops.md` is written by another agent, and the four new plate notes are audited in `plates.md`. This report uses them only to say how M, A and E change.

Status words: `lean`, `reviewed` (second reading done), `written` (complete proof, no second reading), `draft`, `missing`. If I recomputed something I say so.

## Short answers

1. **No single construction has all properties of steps M to E.** This is still true. Two joins are new and both concern plates and rods.
   - Rules, loops, exact counts and the least number of shown moves in every class of plays, in one closed box of solids, with size linear in the circuit: `lean` for whole steps (`CompactAll.circuit_all`, unfiled). I ran it once, no error, three standard axioms.
   - One contractible family of plays per affordable walk at every budget, with all turns and small gaps, in one box of 94n+10g+117 parts: `written` (`plate_turn_budgets`).
2. **Step A cannot have "compact size" together with a fixed number of movers**, if compact means polynomial in a circuit. This is now `written` without any assumption such as P ≠ PSPACE (OQ `few_bodies.md`). Polynomial size in the number of faces of an explicitly given complex is not excluded and is open.
3. **Step D has its missing bound**, `written`: the number of movers is bounded by the dimension alone. A limit follows that the goal should name: departure on time is impossible for every puzzle graph with a branching position.
4. **Step E has a raw price with parts that turn**, `written` (OQ `ball_cage.md`), for exact shapes.
5. **Step B has loose parts**, `written` (OQ `hidden_loose.md`), at a size that can grow like n!.
6. **Step C**: the number of meters needed grows linearly with the dimension, between (n-7)/2 (`reviewed`) and 2n+5 (`written`).
7. Eight entries of `index/theorems.md` say more than is proved (section "Mistakes"). None of the underlying notes has a false main theorem, except `hidden_parts.md` Theorem 4.

### Proposed step table for INDEX.md

| Step | Stands | Missing |
|---|---|---|
| M | As printed, and: every rule given by a circuit has a box of at most 151n+72g+40 solids with its exact loops, counts and class prices (`circuit_all`, `lean`, whole steps) | Holes of dimension two and more from a circuit for single positions. A quantitative bound that excludes new classes |
| A | `one_machine_four`, `one_machine_six` (`reviewed` after the repairs are filed), `all_at_once`, `one_body` | One machine with circuit size, filled relations and prices. Not possible with a fixed number of movers (`few_bodies_faces`) |
| A- | `one_reading_fails`, `two_readings` | For prices class by class: the least number of readings. Two do not suffice in dimension three |
| B | `opaque_box` (guided), `loose_secret_box` (`written`), `fiber_tracking`, `hidden_games` | Small size with loose parts |
| C | `no_fixed_meters`, `linear_meters` (`written`) | The number between (n-7)/2 and 2n+5 |
| D | `departure_all_dimensions`, `departure_undecidable`, `departure_size` (`written`) | A linear bound or a proof that none exists |
| E | `windowed_distance`, `true_prices_spatial` (`written`) | Raw prices with rough shapes. One hand motion per command |

## Step M: compact compiler into solids

### compact_compiler.md Theorem 1 (line 12), index `compact_circuit` (`written`)
- **Says:** if a circuit C with bounded fan-in accepts exactly the legal settings of n switches, there are O(n+|C|) hidden bits and O(n+|C|) clauses of at most three literals. They show exactly the legal settings, hidden fibers are connected, two settings are joined exactly when the puzzle joins them, the least number of visible moves is the same, and the clause complex is homotopy equivalent to the graph of moves.
- **Definitions:** the complex of a clause list is the union of the closed cube faces on which every clause holds. The graph of moves has no filled squares.
- **Easy to overlook:** bounded fan-in. Hidden moves are free.
- **Does not say:** anything about squares, solids or gaps.
- **Mismatch:** the index entry drops "bounded fan-in". Without it the claim is false by counting (OQ `counterexamples/filing/circuits.md`: n²+1 gates can describe at least 2^(c n³) legal sets).

### compact_compiler.md Theorem 2 (line 20), index `compact_topology` (`written`)
- **Says:** if a circuit D of bounded fan-in accepts exactly the legal **faces**, and m ≥ dim X(R)+1, then O(m(n+|D|)) hidden bits and O(m(n+|D|)+m²n) clauses give a complex homotopy equivalent to X(R) through the reading.
- **Easy to overlook:** the circuit tests faces, not settings. For a fixed dimension k a circuit for settings gives one of size O(2^k|C|+poly(n)).
- **Gap, repaired:** the construction as written uses order m²n more hidden bits than stated. A shared bit per copy and place repairs it (`circuits.md`, example with m = n+1 and a table of counts). The bound is then right.
- **Does not say:** full shape at polynomial size from a circuit for settings. Testing a face is a coNP question. This stays open.
- **Mismatch:** index `clause_splitting` is false for a clause with a literal and its opposite: (p or p or not p or not p) is an edge and its split is two points. Drop such clauses first.

### compact_compiler.md Corollary (line 27) with triangle_selector.md (line 47), index `compact_solid` (`written`)
- **Says:** a rule with a polynomial circuit has an ideal mechanism of polynomial size with constant clearance that keeps legal settings and connections, and the shape too if faces can be tested.
- **Easy to overlook:** guides forbid turning. Assembly is not shown. The index says itself that the combination was not checked as a whole.
- **Now superseded** for connections, loops and prices by plates and rods, which are loose, can be put together (`box_opens`) and are in Lean. It is still the only statement with constant clearance that is independent of the size, for guided parts.

### OQ universal/proofs/CompactAll.lean `circuit_all` (line 745), unfiled, `lean`
- **Says:** let a circuit of g NAND gates recognise the legal positions of n two-place pieces. There is one closed box of plates and rods with 54n+24g+15 hidden plates, at most 96n+48g+25 rods, so at most 151n+72g+40 parts, such that: walls and parts are one block each with stated measures. After one level cut all parts lift out. The box shows exactly the legal positions, and plays with k shown moves exist exactly when solutions with k moves do. Pushing several parts at once gains nothing. Two plays with the same ends deform into each other exactly when their shown solutions do.
- **Definitions:** `Keeps` (line 99 ff.). A solution flips one switch per move. Solutions are equal up to removing undone moves **and** exchanging two moves of different switches when all four positions are legal. `Keeps.cheapest` (584): in each class the least number of shown moves is the length of the shortest solution of that class.
- **Easy to overlook:** whole steps, no gaps, no turning. The price counts shown moves, not travel. The reading uses only the n shown plates. The file is a part file: it needs six other files in front, one of them `ThreeCopies.lean`, which is also unfiled.
- **Does not say:** the version for puzzles on pictures, where several bits change in one move. The header says "still to come". Nothing about holes of dimension two or more.
- **Mismatch:** INDEX row M and `plate_graph` ("the continuous graph and switch deductions are written proofs") do not know it yet. `open_questions.md`, "Idle loops in the small machine", is settled by it in the sense of `LoopsKept.lean`, and by `small_exact` in the sense of `NoIdleLoops.lean`.

### Plates and rods, continuous
See `plates.md`. In one line each: `plate_equivalence` and `path_classes` (`lean`, zero gap, sliding, **all** plates read). `plate_graph` (`written`, 94n+10g+117 parts, classes are walks up to undone moves). `plate_turns` (`written`, zero gap, all turns, only from correct assembly). `plate_turn_gaps` (`written`, small trims that depend on the design). `plate_turn_bound` (`written`, trim 1/(10^6 L), no merging, extra loops possible). `plate_trim` (`written`, sliding, 3d+w below half a cell).

A second, independent proof exists: OQ `second-team/research/universal/free_motion_box.md` (`written`). Any print between the full shape and the shape trimmed by e, with e ≤ 1/(400(8M+3N+9)) for N plates and M rods, keeps exact numbers of shown moves under all rigid motions from a full arrangement. Its constant is better by more than a thousand. It does not treat classes of plays. Lean has only its last step.

## Step A: one machine with every property

### one_machine.md Theorem 1 (line 22), index `one_machine_four` (`draft`)
- **Says:** let K be a finite connected complex of dimension at most two whose edges are labelled by commands that act as partial one-to-one maps, with any legal relations filled. Four loose polyhedral movers in one connected enclosure have a captive region that strongly deformation retracts onto a copy of K. For every play M(play) is at least the length of its reduced word, and the least price in a class is the least word length in it. This holds for every budget. Departure is possible after a visible wait.
- **Definitions:** M is the length of the **decoded** path in K, computed from the full visible pose. It is not travel of a material point.
- **Hypotheses:** the hardware theorem of `ray_hardware.md`, the four-mover theorem of `fewer_selectors.md` and the small-trim collapse.
- **Does not say:** a size, a number for the gap, hidden information, departure on time.
- **Second reading:** OQ `universal/research/universal/one_machine_review.md`, verdict "SOUND AFTER WORDING REPAIRS". Repairs: W1 (equivalence inserts boundary walks of cells **of K**. The literal wording is false: two commuting squares, one filled, a b a⁻¹ b⁻¹ at the other). W2 (read λ(K) instead of Q). W3 (characteristic map). W4 (waits with rescaling). It proposes `reviewed` with the limit "rests on the hardware theorem, whose solid layout has one reading".
- **Mismatch:** index "the least travel in each class of plays is the length of its reduced word". Least travel of a class is the least length over the **class**. If relations are filled, a class has many reduced words.

### one_machine.md Theorem 2 (line 24), index `one_machine_six` (`draft`)
- **Says:** the same with six movers, where the price and the word are read from a controller that all states share. All seats have one controller pose.
- **Easy to overlook:** fixed trim rates and all small scales, not an open set of independent trims (the note says so at line 158). Departure on time is impossible here (`shared_controller`).
- Same second reading, same proposal.

### one_machine.md Corollary (line 47), index `uncomputable_price` (`draft`)
- **Says:** one fixed six-mover machine has no algorithm for the least price of a play in the class of an input word.
- The second reading does not name it. It is a short deduction from Theorem 2 and the word problem. Keep `draft` until someone signs it.

### one_dial.md Theorem 7 (line 122), index `all_at_once` (`reviewed`)
- **Says:** for the same K, four movers with two readings of the full pose have rules, shape, exact distances between states and departure after an arbitrarily short wait at once.
- **Easy to overlook:** exact **class by class** only under the condition 4N ≥ every relation length (review E5). The command track is a function of all visible poses. No hidden information, no size.
- **Mismatch:** it is `reviewed` and needs `one_machine_four`, which is `draft`. This is resolved only when the review above is filed.

### one_body.md, index `one_body` (`reviewed`)
- **Says:** for every nonempty finite complex of dimension at most two one loose polyhedral body in one room has a captive region that strongly deformation retracts onto a copy of it.
- **Does not say:** prices, size, commands.
- OQ `one_body_prices.md` claims that one body also carries exact class prices. It is an outline (`draft`). If it is completed, "four movers" in step A becomes "one".

### OQ few_bodies.md Theorems 1 to 5 (`written`), FewBodies.lean (`lean` for the arithmetic, the published bound is a hypothesis)
- **Says:** a machine with m loose polyhedral bodies that do not touch and F faces has at most (2⁸F²)^(6m) components of its free space, for any real coordinates. So the rule "the two switches of each pair agree" (circuit 7n/2 gates, 2^(n/2) components) needs at least 2^(n/(24m)-4) faces, while n/2 cubes with O(n) faces serve it. A connected rule of linear circuit size is as dear when loops are kept. For one rule exactly ceil(n/12) bodies are needed for the shape, whatever the number of faces.
- I recomputed the two exponents from the bound. They agree.
- **Easy to overlook:** the bound of Basu, Pollack and Roy is cited. In the pairs rule no move is possible.
- **Consequence, a short deduction:** polynomial size in the circuit needs about n/log n movers. So "Compact size" can never be added to `one_machine_four`, `all_at_once` or `one_body` for rules given by circuits. For a complex given by its list of faces the bound allows polynomial size, and nobody has bounded the size of the four-mover machine.

## Step A-: exact prices from few readings

### one_machine.md Theorem 3 (line 39) and one_dial.md Theorem 1 (line 39), index `one_reading_fails` (`reviewed`)
- **Says:** on a compact simply connected region the least variation of one continuous **semialgebraic** reading obeys the four-point inequality of a tree. So one reading never prices a filled square exactly.
- **Does not say:** anything for readings that are only continuous (review E4 has a wild reading that escapes), or for regions with a hole.

### one_dial.md Theorem 2 (line 56), index `two_readings` (`reviewed`)
- **Says:** every finite connected complex has two piecewise linear readings whose joint variation gives the exact edge distance between **vertices**.
- **Does not say:** exact class by class. For a complex of the type of a three-torus no two readings are exact class by class, and the n-torus needs n (review E5).
- The attack in `counterexamples/filing/readings.md` found no error and adds: the larger of the two variations alone is already exact.
- **Mismatch:** INDEX "Missing: Nothing in the abstract statement" is right for distances only.

### one_dial_review.md E1 and one_dial.md Theorem 3, index `one_reading_ratio` (`draft`), `directed_price` (`reviewed`)
- `one_reading_ratio`: first sentence holds for semialgebraic readings and corners (n ≥ 3). The second sentence is false without "in every class of plays". Example: four states all joined, two triangles filled.
- `directed_price`: the second half is **false**. A line with states 0, 1, 2, 3, price 1 up and 0 down gives 4 against 2 and 1. I checked this by hand. Only the round trip obeys the limit. Nothing depends on it.

## Step B: hidden information

### hidden_parts.md Theorem 1 (line 40), index `opaque_box` (`reviewed`)
- **Says:** for a finite puzzle with hidden state there is a mechanism with at most 6n+|O|+1 moving bodies on ideal guides in which a strategy that guarantees cost C exists exactly when one exists in the corrected puzzle P*. In P* the player may also push a command part of the way, pay for it and learn something.
- **Hypotheses:** ideal translation guides **and** the no-jam rule (NJ): a push is refused only if no hidden motion lets it go on. Prices w ≤ β ≤ 2w for a refused push.
- **Does not say:** secrecy beyond P*, loose parts, a size from a circuit.
- **Mismatch:** the index does not name NJ. The repairs R0 to R6 of `hidden_parts_review.md` are not in `hidden_parts.md`. Its section 5 (line 143) says that any β < 2w is not realizable. By repair R3 prices w ≤ β < 2w are realizable with other shapes.

### hidden_parts.md Theorem 4 (line 147), index `opaque_limits` (`reviewed`)
- **Broken as stated** (`counterexamples/filing/plates.md`): with more than one display a hidden follower need not leak. Two visible displays at 1 and n imply every limit that the hidden one sets. True for one display. Old: "Hiding a follower of the lane plate does not hide its state." New: "Hiding the only follower of a one-display lane plate does not hide its state. With more displays this can fail." Theorem 1 does not use it.

### OQ hidden_loose.md Theorems 1 and 2, `closed_rooms`, `question_moves` (`lean`), `loose_secret_box` (`written`)
- **Says:** every finite puzzle with hidden state, reversible commands and yes or no answers is a fixed box with one visible loose ball and hidden loose balls. All turns and all play are allowed. Two secrets that the puzzle does not separate give the same records of pushes and stops, exactly.
- **Size:** up to n! homes for n hidden states. About k·n^c rooms if each command is allowed in at most c states or in all but c.
- **Easy to overlook:** a push counts as refused only if no hidden motion lets it go on (the same as NJ). Force, sound and weight are not in the record.
- So step B is no longer "Missing: Loose parts". Missing is small size with loose parts. `same_shadow` shows that loosening the guides of `opaque_box` leaks which slider blocks.

### hidden_start_games.md Theorems 1 to 4, index `hidden_games` (`draft`)
- **Second reading done** (OQ `hidden_start_games_review.md`): all theorems correct after small repairs. Logical core `lean` in `HiddenStarts.lean` (passed in my run).
- **Mismatch:** "for reversible commands winning from a pose set reduces to whole fibers" is false for play from one known reading in general. That question is EXPTIME-complete. It is right if play may start at any reading, or if commands never join two poses and all fibers are equally large. The filing sheet has the corrected entry and then `reviewed`.

### tracking_fibers.md Theorems 1 to 6, index `fiber_tracking`, `euler_obstruction`, `surface_readings` (`draft`)
- **Second reading done** (OQ `tracking_fibers_review.md`): all six theorems right.
- **Mismatches:** the Euler class vanishes on the bundle P, not on the pose space X (counterexample: SE(3), 1 < |x| < 2, reading x/|x|). X must be open. The incompressible fiber is a hypothesis.
- New and `written`: with exact reset free bodies read exactly the manifolds with trivial tangent bundle. Of the spheres only dimensions 1, 2, 3 and 7 are read, the last two by exactly two and three bodies (OQ `body_readings.md`, `manifolds_converse.md`).

## Step C: travel meters

### travel_meters.md Theorem (line 15), index `no_fixed_meters` (`reviewed`)
- **Says:** if a closed hyperbolic n-manifold is a homotopy retract of the plays of a point in a polyhedron of dimension D with m capped meters, then n ≤ 2(D+m)+1. So in space m ≥ (n-7)/2.
- **Easy to overlook:** the lower bound is for these manifolds, not for every complex of dimension n. Spheres need a fixed number.
- **Mismatch:** line 3 of the note still says "not refereed". Line 151 and the row in `open_questions.md` give the upper bound 2(n+1)(n-1)+5.

### OQ meter_count.md Theorems 1 and 2, `linear_meters` (`written`), MeterCount.lean (`lean` for the discrete part)
- **Says:** for every finite complex of dimension n there is one solid and 2n+5 capped linear meters such that the affordable plays of one point form a space of the same homotopy type, for an open set of caps. For n = 2 this is 9 instead of 11, for n = 3 it is 11 instead of 21.
- **Does not say:** that the precision is useful. It falls like 2^(-N) with the number N of faces.
- So the number is linear in n in both directions. The sharp factor, between 1/2 and 2, is open.

### exact_travel.md Theorems 1 and 2 (lines 15, 17), index `minimum_travel` (`draft`)
- **Second reading done** (OQ `exact_travel_review.md`): theorems hold.
- **Mismatch:** the index omits three hypotheses: at least three independent linear meters, each capped at its straight-line minimum, and a solution space of the type of a finite complex. With no meter the sentence is false (paths on a hollow cube). "Near" depends on the housing. Use the text in `counterexamples/filing/readings.md` or `universal/filing/exact-travel.md`, then `reviewed`.
- Line 5 of the note says "The full question C remains OPEN". `no_fixed_meters` has answered it.

## Step D: departure on time

### departure_criterion.md Theorem 2 (line 13), index `departure_all_dimensions` (`reviewed`)
- **Says:** a finite connected simplicial complex K of dimension d has a device in which every requested path can be followed on time from every hidden pose exactly when (*) holds: K is pure, every face of codimension one lies in at most two facets, links of faces of codimension two are connected, and for codimension c ≥ 3 the link L is connected and the complement of its faces of codimension three and more in L has finite fundamental group. Then also both ends can be prescribed.
- **Definitions:** a device is a nonempty manifold of poses without boundary with a continuous semialgebraic reading. Single paths are lifted. The lift need not depend continuously on the path.
- **Does not say:** prices, secrecy, a section, or a bound on size.
- **Consequence for the goal, a short deduction nobody wrote down:** for d = 1 condition (*) says that at most two edges meet at each vertex. So a graph with departure on time is a path or a ring. Every puzzle with a position that has three moves needs a wait. The universal theorem has to promise play **with waits**, as `plate_graph`, `one_machine_four` and `all_at_once` do, and departure on time only for spaces with (*).

### OQ departure_dimension.md Theorems 1 to 4, `departure_six`, `departure_size` (`written`)
- **Says:** for the cone on S²×S² the least number of pose dimensions is exactly six, seven with both ends. If a complex of dimension d ≥ 2 has a device, it has one of dimension at most D(d) = (9·5^(d-2)-1)/2, that is 4, 22, 112, 562 for d = 2 to 5, with at most 3D-1+ceil(D(D+1)/6) movers.
- I recomputed the recursion n → 5n+2 and the values. Lean has only this arithmetic and one identity.
- **Second reading in progress** (`departure_dimension_review.md`, `draft`): three small repairs, and a better bound (3^d-1)/2, that is 4, 13, 40, 121. The recursion n → 3n+1 gives these numbers. Its proof was not in the file yet.
- **Filing sheet says `draft`**, the note says written. By our words the theorem is `written` and the improved bound is `draft`.

### departure_limits.md Theorems 1 to 5, index `departure_necessary` (`draft`), `departure_undecidable` (`reviewed`)
- **Second reading** (OQ `departure_limits_review.md`): all verdicts "Correct" after small repairs, but "reasons being written out". So not yet `reviewed`.
- Theorem 1 is the same as the necessary half of (*) and is thereby already covered by the reviewed criterion.
- The review remarks that the smooth four-dimensional Poincaré conjecture was reported false in December 2026. No step of ours needs it. The entry should not rest on that report.

## Step E: exact distance with loose parts

### loose_distance.md Theorem 1 (line 20), index `windowed_distance` (`reviewed`)
- **Says:** for a finite transition graph with two loose movers and travel of one marked point counted only inside m windows of width w, for an open set of shapes: at every budget B the plays between registered seats form one contractible component per reduced word with 2wm·(length) ≤ B, and nothing else. Contact may be allowed or forbidden.
- **Easy to overlook:** the windows avoid finitely many levels that are not computed. Theorem 3 for general complexes promises no word length. Proposition 4: raw travel at the nominal price is wrong.

### OQ ball_cage.md Theorems 1 to 3, filing name `true_prices_spatial` (`written`)
- **Says:** two loose parts in one enclosure, free to turn, realize every finite graph without loops so that the raw variation of one coordinate of the center of a ball is exact at every budget. With contact allowed there is one contractible family for each reduced walk of d edges from price (233d+2)/10 on. With contact forbidden the same holds except exactly at these prices. I recomputed the prices 23.5, 46.8 and 70.1.
- **Easy to overlook:** trays allow only small turns. A part that can turn completely never works (Proposition 4). Exact spheres and planes, no open set of shapes. Every edge has its own lane, so a command has no common hand motion. BallCage.lean has collision checks and the price bound only.
- No second reading. The note names Lemma D as its weakest step.

### OQ ExactTravel.lean `least_travel` (line 704), `least_travel_words` (`lean`)
- **Says:** on tracks for commands that are partial one-to-one maps, the least travel over plays between two seats is the price of a letter times the length of the shortest word, for every budget and for separate caps. Plays are finite lists of positions with whole heights. No solids and no loops of plays.

## How the theorems of this group fit together

### What each construction has

| Construction | Rules | Shape kept | Price that is exact | Hidden state | Departure | Gaps and turns | Size | Status |
|---|---|---|---|---|---|---|---|---|
| Plates and rods, `circuit_all` | circuit, one switch per move | path classes, squares filled | shown moves, every class | no | with waits | none in Lean. Small ones by `plate_turn_gaps` | 151n+72g+40 parts | `lean`, whole steps |
| Plates and rods, `plate_graph` with `plate_turn_budgets` | reversible graph given by a circuit | graph, all of its shape | length in the displayed graph, every budget | no | with waits | small trims, all turns | 94n+10g+117 parts | `written` |
| `plate_complex` | face list | any finite complex | none | no | with waits | same | polynomial in the face list | `written` |
| `one_machine_four`, `all_at_once` | commands as partial maps | dimension ≤ 2 | decoded length, every class and budget | no | after a visible wait | fixed design, small trims, all turns | 4 movers, no size | `draft`, `reviewed` |
| `one_body` | none | dimension ≤ 2 | none | no | no | small gap, all turns | 1 mover, no size | `reviewed` |
| `opaque_box` | finite puzzle with hidden state | not treated | guaranteed cost in P* | yes | no | ideal guides, NJ | 6n+\|O\|+1 movers | `reviewed` |
| `loose_secret_box` | reversible commands, yes or no answers | not treated | not treated | yes, exact | no | loose, all turns | up to n! | `written` |
| `windowed_distance` | transition graph | words, contractible families | windowed travel of one point | no | no | open set of shapes | 2 movers | `reviewed` |
| `true_prices_spatial` | graph without loops | walks, contractible families | raw travel in one coordinate | no | no | exact shapes, turns | 2 movers | `written` |
| Departure device | spaces with (*) | not claimed | none | every hidden pose | on time | manifold of poses | movers bounded by d | `reviewed`, bound `written` |

### Exact joins

- **In Lean:** circuit → short rules with three copies → plates and rods → classes and least shown moves (`circuit_all`). The hypotheses fit without change: `SameLoops` with at most three literals, tautological rules dropped (`trim`), padding handled by `choice`.
- **Written:** `small_exact` + `path_classes` + the passage from continuous plate paths to walks = `plate_graph`. Then `plate_turn_gaps` + `windowed_distance` (the idea of the windows) = `plate_turn_budgets`.
- **Written, short deduction missing:** `circuit_all` is about whole steps, `path_classes` about continuous motion. Both describe the same box. What lies between is one lemma: for finitely many switches, paths in the filled cubes of a rule list, up to deformation, are walks up to undone steps and squares. `plate_paths.md` proves it in words. In OQ, `StepCells.lean` `loops_kept` has one direction in Lean for all cube solids. With this lemma the strongest sentence for solids would be `lean` at zero gap.
- **A with A-:** `two_readings` + the four-mover retraction = `all_at_once`. The join is exact on distances, conditional class by class.
- **D with A:** the two cannot be joined on time except for (*). With waits they are joined in Theorem 1 (v) and Theorem 7.
- **B with everything else: no join at all.** No theorem keeps a secret and loops, or a secret and class prices, or a secret at circuit size. This is the emptiest column.
- **E with M:** `plate_turn_budgets` charges the displayed graph, not the travel of any part. No raw travel theorem exists for a box of circuit size.

### The strongest true sentence today for motion in space (`written`)

For every reversible puzzle whose positions are distinct n-bit pictures, with a circuit of g gates for validity and moves, there is a closed box of 94n+10g+117 loose solids. For all sufficiently small independent trims of a fixed cover, under all simultaneous rigid motions from the correct assembly, the plays between two displayed positions are, up to deformation, exactly the walks without undone moves. Every walk can be played with waits. At every budget on a calibrated length in the displayed graph there is one contractible family per affordable walk.

It lacks: an explicit size of the gap that excludes new loops, filled relations, secrets, raw travel, a second reading.

## How the four new notes change M, A and E

- **M.** Before, the solid half of M was `compact_solid`, guided parts, never checked as a whole. Now loose plates and rods keep the full shape of their clause complex (`lean` at zero gap, `written` with turns and gaps), so every shape statement in logic carries over to solids. What remains is logic only: from a circuit for settings to a complex with higher holes. Row M is right as printed, once `circuit_all` is added. `puzzles.md` states none of this. It still lists turning and round trips as open.
- **A.** The notes give a second road to A: circuit size, many movers, graph shape, exact budgets, all turns. The older road has four movers, filled relations of dimension two and no size. `few_bodies.md` shows that the roads cannot be merged at a fixed number of movers. The conjecture "Strongest next theorem" in `subtheorems.md` asks for the right merger: many movers, polynomial size, prescribed relations, prices. None of its four points is refuted by what I read. Point 1 and part of 3 are `written` if the relations are all legal squares (`circuit_all` and `plate_turn_gaps`), which is a useful first case. Then classes may be deformed across squares and the least number of shown moves per class is known in Lean.
- **E.** No change for raw travel. New is an exact budget theorem at circuit size for a **calibrated** reading, and the calibration may depend on the trim. The notes say this clearly.

## Status changes supported by the unfiled material

| Entry | Now | Proposed | Condition |
|---|---|---|---|
| `one_machine_four`, `one_machine_six` | `draft` | `reviewed` | file W1 to W4, S1 to S3, name the hardware theorem in the limits |
| `uncomputable_price` | `draft` | `draft` | not named in the review |
| `hidden_games` | `draft` | `reviewed` | replace the sentence on whole fibers |
| `fiber_tracking`, `euler_obstruction`, `surface_readings` | `draft` | `reviewed` | replace X by P, name the incompressible fiber and open X |
| `minimum_travel` | `draft` | `reviewed` | name the three hypotheses |
| `departure_necessary` | `draft` | `draft` until the reasons are in the review | verdicts are complete |
| `opaque_limits` | `reviewed` | `reviewed` after correction | last sentence is false for several displays |
| `directed_price` | `reviewed` | `reviewed` after correction | second half is false |
| `one_reading_ratio` | `draft` | first sentence `reviewed`, second corrected | `readings.md` read both proofs again |
| `compact_topology` | `written` | `written` | add the shared bits and "bounded fan-in" |
| new: `circuit_all` | | `lean` | needs `ThreeCopies.lean` filed with it |
| new: `few_bodies_faces`, `few_bodies_loops`, `shape_needs_twelfth` | | `written` | |
| new: `linear_meters`, `departure_size`, `departure_six`, `true_prices_spatial`, `loose_secret_box` | | `written` | |
| new: `question_moves`, `closed_rooms`, `least_travel_words`, `hidden_starts_lean` | | `lean` | logic only, say so |

No change from: all notes in OQ `hidden-parts` (marked UNFINISHED), `second-team/research/universal/right_statement.md` and the other drafts there except `free_motion_box.md`, `raw-algorithms`, `shared_bounds.md`, `one_opening.md`, `second_try.md`.

## Mistakes or stale sentences found

Most serious first. Items marked (K) were found by the counterexample team and only confirmed by me.

1. `index/theorems.md` `directed_price` (line 289): "so directed prices obey the same four-point limit". False (K).
2. `index/theorems.md` `opaque_limits` (785), `hidden_parts.md` Theorem 4 (147): false with more than one display (K).
3. `index/theorems.md` `hidden_games` (770): "reduces to whole fibers". False from one known reading.
4. `index/theorems.md` `euler_obstruction` (756): "must vanish on the pose space". It vanishes on the bundle P.
5. `index/theorems.md` `minimum_travel` (802): three hypotheses missing. False without meters.
6. `index/theorems.md` `clause_splitting`, `compact_circuit` (7), `compact_topology` (14): opposite literals, bounded fan-in, count of hidden bits (K).
7. `INDEX.md` row A, missing "Compact size": not possible with a fixed number of movers for rules given by circuits. The row should say which size is meant.
8. `index/theorems.md` `opaque_box` (778): the no-jam rule is a hypothesis and is not named. The repairs of the review are not in `hidden_parts.md`.
9. `index/theorems.md` `all_at_once` (308) is `reviewed` and rests on a `draft`.
10. `index/theorems.md` `one_machine_four` (231): "the length of its reduced word" should be "the least length of a word in the class".
11. `subtheorems.md` line 28: "Lean checks the ideal contact model" is right. The next rows say "The combined construction remains a draft". Stale once the review is filed.
12. `subtheorems.md` "The number of parts has to grow": the heading has no condition, the text needs P ≠ PSPACE. `few_bodies.md` now gives an unconditional form for polynomial size.
13. `INDEX.md` row D "A bound on the number of movers", `departure_all_dimensions` "The size of the device is not bounded" and "at most 11": answered (`written`), six.
14. `INDEX.md` row E "Raw travel with parts that turn freely", `true_prices_loose` "is open": answered (`written`) for exact shapes.
15. `INDEX.md` row B "Loose parts": answered (`written`) without a small size.
16. `open_questions.md` line 22 and `travel_meters.md` 151: upper bound 2(n+1)(n-1)+5, now 2n+5 (`written`). `travel_meters.md` 3: "not refereed", a second reading exists.
17. `exact_travel.md` 5: "The full question C remains OPEN". Answered by `no_fixed_meters`.
18. `open_questions.md` line 24: says that four notes were checked only by their authors. Three now have a second reading, the fourth has verdicts without reasons.
19. `INDEX.md` row A-: "Nothing in the abstract statement" holds for distances, not class by class.
20. The goal in `INDEX.md` and step D say "departure on time from every hidden pose" without the limit. For graphs it is possible only for paths and rings.

## Smallest next steps

- **M:** write the lemma "paths in filled cubes are walks up to squares" in Lean for finitely many switches, and join `circuit_all` with `path_classes`. Then file `ThreeCopies.lean` and `CompactAll.lean` together.
- **A:** prove the conjecture first for the case "all legal squares are filled", where `circuit_all` already has the classes and prices in logic. Missing is a contractible family of plays at every budget when squares are filled. In `plate_budgets` the displayed space is a graph, and that proof uses it.
- **A-:** the least number of readings that is exact class by class, as a function of the complex.
- **B:** a box for hidden state that also keeps loops. Smallest test: two hidden states, one visible ring.
- **D:** sign the two open reviews. State the rule "on time only for paths and rings" in the goal.
- **E:** a second reading of Lemma D in `ball_cage.md`. Then ask which of its surfaces may be rough.

## What I ran

One Lean process at a time, in `space/lean/` (`lean.log`, `*.out`, `md5.txt`). Passed without error and without `sorry`: DepartureSize, BallCage, ClearanceInterval, HiddenLoose, FiberTracking, ExactTravel, HiddenStarts, CompactMachine, FewBodies, FourSelectors, FourMovers, and `AllJoined.lean`, which is the repository files UniversalPuzzle, CompactMachine, LoopsKept, NoIdleLoops, PlatesOnRods with the first 2197 lines of `ThreeCopies.lean` and `CompactAll.lean` (44 seconds). MeterCount failed once at line 818. Its author changed the file afterwards, and the new version (11:45 UTC) passed. These are snapshots. Later versions of the unfiled files were not run.

Files run but not used above because no status depends on them: FourMovers (`four_movers`, line 2699: poses that pass all tests are the copy of the complex and finitely many arms, tests and not solids).
