# Audit: the theorem for motion in space, steps M and A to E

First written at commit 912ffad, checked again at 2743f34 (2 January 2027, 16:45 UTC). The step table and the entries quoted here did not change in between. OQ is `/mnt/project-files/handoff/open-questions/`, unfiled. Every theorem with its hypotheses is in the long version, `space/space_full.md`. The plate notes are audited in `plates.md`.

Status words: `lean`, `reviewed` (second reading done), `written` (no second reading), `draft`, `missing`.

## Short answers

1. **No construction has all properties of M and A to E.** Still true.
2. **Item 3 of `subtheorems.md` is `lean` for whole steps**, with circuit size and least solution in every class (`puzzle_all`, unfiled, accepted in my run). Continuous motion of the same box is one lemma away.
3. **A:** "compact size" and a fixed number of movers exclude each other for rules given by circuits (`written`, no assumption on P and PSPACE).
4. **B, D, E:** the entry "Missing" in `INDEX.md` is answered by unfiled `written` notes, each with a smaller gap left. **C** is narrowed from a quadratic to a linear upper bound.
5. Second readings are done for seven `draft` entries. At least seven index sentences are false as printed.

| Step | Stands | Missing |
|---|---|---|
| M | as printed, and `puzzle_all`, `circuit_all` (`lean`, whole steps) | Holes of dimension two and more from a circuit for single positions. A useful bound that excludes new classes |
| A | `one_machine_four`, `one_machine_six` (`reviewed` after repairs), `all_at_once`, `one_body` | Circuit size, filled relations and prices in one machine with many movers |
| A- | `one_reading_fails`, `two_readings` | Least number of readings that is exact class by class |
| B | `opaque_box` (guided), `loose_secret_box` (`written`), `fiber_tracking`, `hidden_games` | Small size with loose parts |
| C | `no_fixed_meters`, `linear_meters` (`written`) | The number between (n-7)/2 and 2n+5 |
| D | `departure_all_dimensions`, `departure_undecidable`, `departure_size` (`written`) | Linear bound on movers |
| E | `windowed_distance`, `true_prices_spatial` (`written`) | Raw prices with rough shapes, one hand motion per command |

## Questions of the first task

`loops.md` has the details.

**(1) `Exact`.** On the machine side all files agree: remove undone steps, pass a legal square on the other side. On the puzzle side they differ. `NoIdleLoops.Exact` (1379) removes undone moves only, so a ring of four positions is a loop. `LoopsKept.SameLoops` (141) also fills every legal square. `StepGraphs.Exact` (698) is a condition on rooms and corridors from which the matching follows. Neither of the first two gives the other.

**(2) Different ways to solve stay different in the solid box.** Exact statement, now `CompactAll.puzzle_all`. Let Z be a puzzle with reversible moves, whose positions have different n-bit pictures, and let g NAND gates decide validity and moves. There is a closed box of at most 94n+10g+117 plates and rods with a reading such that:
- every position is shown, and every walk of the box shows a solution,
- between any two full arrangements every solution can be played move by move,
- two walks with the same ends deform into each other exactly when their solutions agree after undone moves are removed,
- each class has a walk that shows exactly the reduced solution, and no walk of the class shows fewer moves (`Plays.cheapest`).

`pictures_all`: 64n+10g+57 if every picture is a position. `circuit_all`: switches moved one at a time, with independent moves exchangeable.

*Is the rod the same?* Yes. `pick_use` in that file proves that `LoopsKept.pick` and `PlatesOnRods.use` are one function. It was not a corollary as it stood. Missing were rules of fewer than three literals, rules with opposite literals, two namespaces and the joint count. All are now proved in Lean, so I wrote no search of my own. For other boxes of short rules the sentence is false in both directions (OQ `counterexamples/filing/solidloops.md`: two plates without a rod, three plates with two rods).

*What is left:* whole steps against continuous motion. `path_classes` is `lean` for continuous sliding with all plates read. The missing lemma: paths in the filled cubes of a rule list, up to deformation, are walks up to undone steps and squares. It is in words in `plate_paths.md`.

**(3) Limits that belong in the universal theorem.**
- `two_piece_iff`: rules on two pieces suffice exactly for reversible puzzles in which every closed solution shrinks when all triangles and squares are filled. Say that loops are not kept there.
- `three_is_least`: three is the least width for all reversible puzzles.
- `hidden_work`: with n shown pieces, never all on, and rules on at most m+1 pieces, reaching every goal "only j is off" with at most r hidden moves forces n ≤ m^(r+1)+1. Say "the worst goal".
- `switches_needed` (`SwitchCount.lean`): at least N(N-1)/2 switches for all reversible puzzles on N positions. Say "with one fixed reading". Without it about log N are enough (`free_labels`).
- From space: no latch, no one-way move. Few movers, exponential size. On-time departure only under condition (*) below.

## The steps

### M. `compact_circuit`, `compact_topology`, `compact_solid` (`written`)
- **Says:** a circuit for legal settings gives linearly many short clauses whose complex has the shape of the **graph** of moves. A circuit for legal **faces** gives the full shape.
- **Overlooked:** bounded fan-in. No opposite literals in a clause. Guides forbid turning in `compact_solid`, which nobody checked as a whole.
- **Gap, repaired:** the construction uses order m²n more hidden bits than `compact_topology` states. Shared bits repair it (OQ `counterexamples/filing/circuits.md`).
- **Open:** full shape from a circuit for settings.

### A. `one_machine.md` Theorems 1 and 2, `one_dial.md` Theorem 7
- **Says:** for a finite complex of dimension at most two, four loose movers keep the rules and the shape. The least price in a class is the least word length in it, and departure needs a visible wait. With six movers a shared controller alone is read.
- **Overlooked:** the price is the length of a path computed from the pose, not travel of a point. The hardware theorem of `ray_hardware.md` is used as given. Theorem 2 holds for fixed trim rates.
- **Does not say:** size, gap in numbers, hidden information.
- **Second reading:** "SOUND AFTER WORDING REPAIRS" (OQ `one_machine_review.md`). One wording is false as printed: equivalent words may insert boundaries of cells of K only.
- **New limit:** m movers with F faces leave at most (2⁸F²)^(6m) components. The rule "the switches of each pair agree" has 7n/2 gates and needs at least 2^(n/(24m)-4) faces, while n/2 cubes with O(n) faces serve it (OQ `few_bodies.md`, `written`. The bound of Basu, Pollack and Roy is cited). Polynomial size in the number of faces of an explicit complex is not excluded, and nobody has bounded it.

### A-. `one_reading_fails`, `two_readings` (`reviewed`)
- **Overlooked:** semialgebraic readings on a region without holes. Two readings are exact between vertices, not class by class. An n-torus needs n.

### B. `hidden_parts.md` Theorem 1, `opaque_box` (`reviewed`)
- **Says:** with at most 6n+|O|+1 guided bodies a guaranteed cost can be reached exactly when it can in a corrected puzzle, where a push may be tried part of the way for a price.
- **Overlooked:** the no-jam rule (a push is refused only if no hidden motion lets it go on) is a hypothesis, and the index does not name it.
- **New:** OQ `hidden_loose.md`. Every finite puzzle with hidden state, reversible commands and yes or no answers is a fixed box of loose balls. Secrets that the puzzle does not separate give equal records. The size can grow like n!. The logic is `lean`, the solids `written`.

### C. `no_fixed_meters` (`reviewed`), `minimum_travel` (`draft`)
- **Says:** closed hyperbolic n-manifolds need at least (n-7)/2 capped meters in space.
- **New:** 2n+5 linear meters suffice for every finite complex of dimension n (OQ `meter_count.md`, `written`).
- `minimum_travel` needs three independent linear meters at their straight-line minimum. Without meters it is false.

### D. `departure_criterion.md` Theorem 2 (`reviewed`)
- **Says:** departure on time from every hidden pose is possible exactly under condition (*): the complex is pure, at most two facets meet at each face of codimension one, and the links satisfy connection and finite group conditions.
- **Short deduction nobody wrote down:** for a graph (*) allows at most two edges at a vertex. So on-time departure exists only for paths and rings. A puzzle with a position that has three moves needs waits. The goal in `INDEX.md` should say so.
- **New:** the source has dimension at most (9·5^(d-2)-1)/2, so the number of movers depends on d alone (OQ `departure_dimension.md`, `written`). I recomputed the recursion. A second reading is under way and announces (3^d-1)/2 (`draft`). For the cone on S²×S² the least dimension is six, not "at most 11".

### E. `loose_distance.md` Theorem 1, `windowed_distance` (`reviewed`)
- **Says:** two loose movers, travel of one point counted inside windows. At every budget there is one contractible family per affordable reduced word, for an open set of shapes.
- **New:** OQ `ball_cage.md` (`written`). Raw travel of a ball center in one coordinate is exact for every finite graph without loops, with turning parts and exact shapes. Each edge has its own lane. The note calls Lemma D its weakest step.

## How the theorems fit together

| Construction | Shape | Exact price | Hidden state | Gaps, turns | Size |
|---|---|---|---|---|---|
| `puzzle_all` (`lean`) | classes of solutions | shown moves, each class | no | whole steps | 94n+10g+117 parts |
| `plate_graph`, `plate_turn_budgets` (`written`) | graph | length in the displayed graph, each budget | no | small trims, all turns | same |
| `all_at_once` (`reviewed`, rests on a `draft`) | dimension ≤ 2 | computed length | no | small trims, all turns | 4 movers, no size |
| `opaque_box` (`reviewed`) | not treated | guaranteed cost | yes | ideal guides | 6n+\|O\|+1 movers |
| `loose_secret_box` (`written`) | not treated | no | yes | loose, all turns | up to n! |
| `windowed_distance` (`reviewed`) | words | windowed travel | no | open set of shapes | 2 movers |
| `true_prices_spatial` (`written`) | walks | raw travel | no | exact shapes, turns | 2 movers |

- **In Lean:** circuit, short rules, exact loops, solids, least shown moves, in one chain.
- **In prose:** the passage to continuous motion, turning and gaps.
- **No join at all:** hidden state with loops, with class prices, or with circuit size. Raw travel with circuit size.
- **On-time departure and A** cannot be joined beyond (*). With waits they are joined.

**How the new notes change the steps.** M: the solid half is now loose plates and rods, so what remains is logic. A: a second road with many movers, circuit size and graph shape, which cannot be merged with the four-mover road at fixed movers. The conjecture "Strongest next theorem" asks for the right merger. Nothing I read refutes it. Its first useful case is "all legal squares filled", where `circuit_all` has classes and prices in logic. E: nothing for raw travel. The budget theorem charges a calibrated display, and the calibration may depend on the trim.

## Status changes supported by OQ

- To `reviewed` once the named repairs are filed: `one_machine_four`, `one_machine_six`, `hidden_games`, `fiber_tracking`, `euler_obstruction`, `surface_readings`, `minimum_travel`.
- Stay `draft`: `uncomputable_price` (not named in the review), `departure_necessary` (verdicts without reasons).
- New, `lean`: `puzzle_all`, `pictures_all`, `circuit_all`, `closed_rooms`, `question_moves`, `least_travel_words`.
- New, `written`: `few_bodies_faces`, `few_bodies_loops`, `linear_meters`, `departure_size`, `departure_six`, `true_prices_spatial`, `loose_secret_box`.
- A second proof for turning with a gap about a thousand times larger than `plate_turn_bound`, for counts and not for classes: OQ `second-team/research/universal/free_motion_box.md` (`written`).

## Mistakes or stale sentences, most serious first

(K) means found by the counterexample team. I rechecked 1 by hand.

1. `index/theorems.md` `directed_price` (313): "directed prices obey the same four-point limit". False (K): states 0, 1, 2, 3 on a line, price 1 up, 0 down.
2. `opaque_limits` (817) and `hidden_parts.md` Theorem 4: false with more than one display (K).
3. `hidden_games` (802): "reduces to whole fibers". False from one known reading, where the question is EXPTIME-complete.
4. `euler_obstruction` (788): the class vanishes on the pose bundle, not "on the pose space".
5. `minimum_travel` (834): three hypotheses missing.
6. `clause_splitting` (22): false with opposite literals (K). `compact_circuit` (7), `compact_topology` (14): bounded fan-in missing (K).
7. `INDEX.md` row A "Compact size": say which size. At fixed movers it is impossible for circuits.
8. `INDEX.md` goal and row D: on-time departure without its limit.
9. `all_at_once` (332) is `reviewed` and needs a `draft`.
10. `one_machine_four` (255): "length of its reduced word" should be "least length of a word in the class".
11. `opaque_box` (810): name the no-jam rule. `hidden_parts.md` does not contain the repairs of its review.
12. Stale once OQ is filed: rows B, D and E of `INDEX.md`, `departure_all_dimensions` (842), `true_prices_loose` (875), `open_questions.md` 22 and 24, `exact_travel.md` 5, `travel_meters.md` 3 and 151.
13. `loops.md` section 9 says that exact loops are joined with the solid box only in prose. `puzzle_all` has changed that.

## What I ran

One Lean process at a time, in `space/lean/`. Accepted without `sorry`: DepartureSize, BallCage, ClearanceInterval, HiddenLoose, FiberTracking, ExactTravel, HiddenStarts, CompactMachine, FewBodies, FourSelectors, FourMovers, MeterCount (second version, the first had an error), and `CompactAll.lean` behind its six files (`AllJoined3.out`).

**Before filing:** `CompactAll.lean` passes with the `ThreeCopies.lean` of commit 912ffad (kept as `space/lean/ThreeCopies_912ffad.lean`). With today's file, `circuit_all` fails because the counts there have improved to 48n+24g+15 plates and 84n+48g+25 rods. With the new numbers the bound should be 133n+72g+40. `puzzle_all` and `pictures_all` pass with both.
