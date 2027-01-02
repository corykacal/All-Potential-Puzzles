# Which discrete steps still lack a Lean proof?

Status: version 2. The statement audit is finished and changed no statement below. Each target says whether it is done, in work or free.
All Lean names below exist in `REPO/proofs`. Sizes are estimates of Lean lines with core only:
S up to 150, M 150 to 400, L 400 to 800, XL more than 800.

Rank is importance of the claim times feasibility. "In work" means that the `lean_audit` folder is working on it.
Before starting a target, look at `/home/user/swarm/*/proofs` in case somebody already has it.

Conventions that the existing files use and that make the work compose:

* join dependencies with `/home/user/swarm/shared/leancheck.sh FILE.lean DEP1.lean DEP2.lean`;
* a script is a `List`, omissions are `v.Sublist w` with `w.length ≤ v.length + k` (`CornerSlope.Safe`, `BlindTilt`, `BeaconRate`);
* finite sets are duplicate-free lists that contain every element, no `Fintype`.

## The best 25 targets

### 1. Ten passes hold exactly 32,768 pegs (DONE, `lean_audit/proofs/PegTable.lean`)

* **Statement.** For every `s : Signs` with `s.length = 10`, `PegCodes.Pack s bs → bs.length ≤ 15`, and for the alternating schedule some packing has length 15.
  Hence `(∀ s t, s.length = 10 → Wins s t → (skeleton t).pegs ≤ 2^15)` and some `s, t` attain it.
* **Written proof.** `peg_codes.md`, "Short finite certificates". The note calls the number 15 a separate exhaustive Python search.
* **Short certificate found today.** For alternating signs fifteen noncrossing matchings meet the matching set of every one of the 126 balanced tags, so no packing can have sixteen members.
  A nonalternating schedule has two equal neighbours and then at most Catalan(4) = 14 matchings, so its packings are smaller. No branch and bound is needed.
* **Build on.** `PegCodes.finite_bound`, `Optimal`, `final_capacity`.

### 2. The corner slope theorem for real boards (DONE, `lean_audit/proofs/LatticeBoard.lean`)

* **Statement.** Let `S` be a finite set of cells in `Fin d → Int` and let `slide S i σ x` be the last cell reached from `x` by unit steps in direction `σ i` that stay in `S`.
  Suppose the goal is maximal in every coordinate and every coordinate takes two values on `S`. Then `slide` satisfies `CornerSlope.Corner` with the `d` positive commands and `CornerSlope.Descent` with rank
  `Σ (g i - x i)`. Therefore `CornerSlope.dichotomy` applies, and `Sink` holds exactly when a cell other than the goal has no open positive neighbour.
  Second part: if some goal coordinate is strictly between two values taken on `S`, or is not extremal after any reflection, every script safe against `k` omissions has length at least `(d+1)*(k+1)`.
* **Written proof.** `corner_slope.md`, "The minimum possible slope", first two paragraphs and "Bounded excess".
* **Build on.** `CornerSlope.lean` (all of it). The same lemmas discharge the hypotheses of `CornerBlock.lean` for `d = 2` ("absorption of repeated calls on an axis").
* **Why it matters.** This is the only discrete gap between the Lean dichotomy and the theorem printed in the note.

### 3. Eleven chambers where one retreat always saves a call (DONE, `lean_audit/proofs/RetreatBoard.lean`)

* **Statement.** On the eleven cells listed in the note, for every `k`, the least length of a script safe against `k` omissions is `3*k+4` with all six commands and `3*k+5` with the three positive commands.
* **Written proof.** `corner_slope.md`, "Eleven chambers that need a retreat", before "How many shortest scripts?".
* **Build on.** `CornerSlope.bill`, `CornerSlope.trim_robust`, `CornerSlope.trim_length`. Pattern to copy: `BeaconRate.optimal`.

### 4. Prices of independent boards add (DONE, `lean_audit/proofs/BoardProduct.lean`)

* **Statement.** For boards `(step₁, goal₁)` and `(step₂, goal₂)` on disjoint command sets, a script over `C₁ ⊕ C₂` is safe against `k` omissions on the product board exactly when both projections are safe against `k`.
  If both boards have a shortest safe script at `k`, of lengths `n₁` and `n₂`, the product has one of length `n₁ + n₂`.
* **Written proof.** `corner_slope.md`, "A tower and a product rule", last paragraph.
* **Build on.** `CornerSlope.run`, `Robust`, `Shortest`.

### 5. The minimum station theorem, both directions in one file (DONE, `lean_audit/proofs/StationTheorem.lean`, the compressed search in `SpineSearch.lean`)

* **Statement.** Source: finite edge list with source, target and weight, start `s`, terminal `t`, budget `B`, and `W` the set of station words of first-hit walks of weight at most `B`, assumed nonempty.
  An implementation is a labelled finite reversible board with positive row prices and a cap such that the submissions (two-way walks that first reach the finish within the cap) use only forward rows and their arc words are in bijection with the successful source records.
  Then the least number of stations of an implementation equals the least length of a list containing every word of `W` as a sublist.
* **Written proof.** `spine.md`, "Minimum station theorem", necessity and sufficiency.
* **Build on.** `StationBound.lower_bound` gives necessity. For sufficiency use one station per tape position, edges to the next copy from `Greedy.scan`, prices from `Prices.compile`, and `Prices.exact_records` for exactness. The missing part is uniqueness of the greedy lift and the first-hit convention at the last position.

### 6. Reversible pricing exists exactly for acyclic trimmed networks (DONE, `lean_audit/proofs/PriceTheorem.lean`)

* **Statement.** Finite network, weights `w`, budget `B`, start `s`, terminal `t` with no outgoing arc, and every arc on a first-hit walk of weight at most `B`. There are positive symmetric prices `c` and a cap `C` for which the two-way walks that first hit `t` within `C` are exactly the forward records of weight at most `B`, if and only if the network has no directed cycle.
* **Written proof.** `prices.md`, "Theorem 1". Missing in Lean: the first-hit version of necessity (rows into `t` are omitted from the second test), trimming, and a natural rank for a finite acyclic edge list.
* **Build on.** `Prices.live_order`, `Prices.no_live_cycle`, `Prices.compile`, `Prices.exact_records`. The finite rank is the length of a longest walk, which is bounded because a walk in an acyclic network repeats no edge.

### 7. Six additive rows for every number of planes (DONE, `lean_audit/proofs/PlaneRows.lean`)

* **Statement.** For `p ≥ 2` take shared labels `s₀ s₁ s₂` and private labels `u h i` with `h < p`, `i < 3`. The six explicit integer rows of the note admit a finite set of labels exactly when it is a face of the shared-triangle complex.
  Together with `PlaneMinimum.Price.at_least_six`, restricted to one pair of planes, the minimum number of rows is six for every `p ≥ 2`.
* **Written proof.** `plane_min.md`, "Six suffice for all copies" and "Why five fail".
* **Build on.** `PlaneMinimum.lean` (`six_exact`, `Price.at_least_six`). Every inequality is linear in `p`, `h`, `h'` and falls to `omega` after splitting on the labels.

### 8. Two opposite scans, without an assumption about markers (DONE, `lean_audit/proofs/TwoScans.lean`)

* **Statement.** For every language `L` over any alphabet, `OppositeScans.Rectangle L` holds if and only if there are a group `G`, two opposed scans `a b : Scan A G` and constants `l m r d` with `L w ↔ Hit a b l m r d w` for all `w`.
* **Written proof.** `opposite.md`, "The two scans suffice". Lean currently assumes that conjugation moves distinct markers.
* **Build on.** `OppositeScans.rectangle`, `minimal`, `escape`, `complete`. Take the group of permutations of `Q × Bool`, or finitely supported functions `Q → Bool` extended by permutations of `Q`, where `Q` is the completed state space.

### 9. Referee puzzles with the longest possible first ambiguity, for every size (DONE, `lean_audit/proofs/LongAmbush.lean`)

* **Statement.** For every `n ≥ 2` there is a `Sensors.Machine` on `n` states whose shortest `Conflict` from the start has length `n*(n+1)/2 - 1`, and for every `h ≥ 1` one with `h` nonterminal states and no move out of a terminal whose shortest conflict has length `h*(h+1)/2`.
* **Written proof.** `sensors_lean.md`, "Sharp families for both ending rules".
* **Build on.** `Sensors.Potential` is the right tool: give the distance table `d i j` explicitly and check the local inequality. The upper bounds are already formal.

### 10. Exact number of slots for a finite move limit, starting from the machine (DONE, `lean_audit/proofs/DelaySlots.lean`)

* **Statement.** Trim partial deterministic machine with injective letters, one start, one goal, and horizon `N` as in the note. The least number of states of a permutation machine that agrees with it on all words of length at most `N` is `n + Σ b_i`.
* **Written proof.** `delay_slots.md`, "First force the useful transitions" and "A sum of worst deficits".
* **Build on.** `DelayProfile.lean` has matching, the lower bound for lists of times and the attaining profile. Missing: pinning the old states inside any competitor, the cardinality inequality at each threshold, and the last-matched-edge argument.

### 11. How many exclusive shapes fit in d lanes (M, free)

* **Statement.** The largest family of pairwise incomparable vectors in `{0,…,R-1}^d` has as many members as the middle rank. With `CombFit.exclusive` this gives the exact number of exclusive left and right pairs for `d` lanes and `R` levels.
* **Written proof.** `comb_fit.md`, "Why seven is exact", cites the symmetric chain decomposition.
* **Build on.** `CombFit.exclusive`. Represent a chain as a list of vectors, prove by induction on `d` that the product splits into symmetric chains. The cases 3, 7 and 19 for `R = 3` need only an explicit chain number checked by `decide`.

### 12. Coarsest controls, the global optimum (DONE, `lean_audit/proofs/DetentTheorem.lean`, with both exact limits for four and five labels)

* **Statement.** For downward closed requests on `n` labels, the least number of integer readings with at most `k` positions and span at most `Q` equals the least number of chains in a partition of the nonempty subsets with `t+1 ≤ k` and `Π (1+d_i) ≤ Q+1` on every chain.
* **Written proof.** `detents.md`, "The product test".
* **Build on.** `MeterProduct.feasible_iff` handles one chain, `MeterProduct.program` the sufficiency. Missing: assigning each nonempty set to one failing reading and turning that assignment into a chain partition.

### 13. Bypass boards with every prescribed switch point (DONE, `lean_audit/proofs/BypassBoard.lean`, lists of switch times in `SwitchTimes.lean`)

* **Statement.** For every `H ≥ 3` the explicit planar board of the note satisfies the hypotheses of `CornerBlock.exact_triple` with that `H`, so its price is `min (3*(k+1)) (H+2*k)` for all `k`.
* **Written proof.** `tilt_corner.md`, "Choosing when the shortcut loses".
* **Build on.** `CornerBlock.exact_triple`, and target 2 for the axis laws. The positions after an initial X form a short explicit list, so the induction is on the row.

### 14. Two-key Night Line for every permission table (L to XL, done by the folder `o_night` in `NightLine.lean`)

* **Statement.** For `m` rows, positive row prices `c` and any symmetric table `E`, the least price of a walk from all left to only the last counter right is `D m`, where `D` and `a` satisfy the recurrence in the note with `r m` the last compatible row.
* **Written proof.** `night_law.md`, "The last compatible row wins".
* **Build on.** Nothing yet. `Puzzle.Walk` and `History.lean` show two ways to handle weighted walks. State the local three-rule version first, prove the boundary table `Q m i j = D m - a i - a j` by induction on `m`, and leave the wiring test as a separate finite statement.

### 15. Ring clasps: from braid words to two lists (M to L)

* **Statement.** Define braid words with fixed ends and the moves inverse-pair insertion, inverse-pair deletion, far commutation and the mixed triangle moves of the note. Each word move projects to the list moves assumed in `BandBarrier`, and each insertion is charged at most once. Hence the peak and cumulative bounds of `BandBarrier` hold for actual words.
* **Written proof.** `band_locked.md`, "What a four-strand record remembers" and "The first pair to lose a meeting".
* **Build on.** `BandBarrier.lean`. Note that the Lean file already allows a relaxation of the elementary edits.

### 16. From local factors to every window of a monotone braid (M)

* **Statement.** Signed pair counts of a positive word are unchanged by braid moves, and the local rigidity of `BlockOrder` forces every window shorter than the stated length to stay fixed.
* **Written proof.** `braid_window.md`, "The local rigidity lemma" and "The sharp boundary".
* **Build on.** `BlockOrder.lean`.

### 17. The general signed trace compiler (L to XL)

* **Statement.** For a finite forward-reachable reference with partial deterministic commands, a device of width `b_a` with at most `M` seats and the same signed traces exists exactly when the integer system of the note has a solution with total at most `M`.
* **Written proof.** `branch_back.md`, "Exact signed trace compiler".
* **Build on.** `SignedReturn.lean` for traces and counting, `BranchSlots.works_iff` for distributing arrivals over branches. A useful first step is the easier criterion under bisimulation in "Preserving each actual return option": least width equals the largest indegree of the quotient.

### 18. Peak number of slots for reversible buttons (L to XL)

* **Statement.** Duality: the least number of slots for a table of horizon `H` equals the largest number of words surviving one reverse policy. Exact peak: the largest minimum over all tables is `B (H+1)` minus `H` or `H+1` as stated.
* **Written proof.** `slot_peak.md`, "A reverse policy counts slots" and "Why a path of exceptions is necessary".
* **Build on.** `PeakPath.lean`, `PeakCharge.lean`. Duality alone is an M target and is useful by itself.

### 19. No shorter calibration test for box puzzles (M)

* **Statement.** For every `k ≥ 3` there are two games with `2^(k-2)` sliders each that have equal price on every reduced odd word shorter than the stated length and prices differing by four on one word of that length.
* **Written proof.** `box_readings.md`, "Why no shorter or smaller test suffices", part "Length".
* **Build on.** `BoxReadings.Slider.cost`, `BoxReadings.bounded_tests`. The sum over even minus odd subsets is an induction on the letter list.

### 20. Sharp length for comparing two additive machines (M)

* **Statement.** For every `k ≥ 2` and odd `d ≥ 3` the machine of the note has `n = d + 2*k - 1` paired states, agrees with the constant machine on all odd words shorter than `d+2`, and differs on one of length `d+2`. This matches `ResidualTest.two_layer_bound`.
* **Written proof.** `signed_gates.md`, "Sparse tests and a sharp length bound", last paragraph.
* **Build on.** `ResidualTest.lean`.

### 21. Crossing-free drawings give as many controls as the rank (S to M)

* **Statement.** Points `0 … d` on a circle and a set of pairwise noncrossing chords that includes the `d` sides `i, i+1`. The lattice of flats of this graph embeds in a product of `d` orders. Conversely every laminar basis yields such a drawing.
* **Written proof.** `flat_orders.md`, "Outerplanarity", first two paragraphs.
* **Build on.** `FlatLattice.rank_embedding_iff`. Chord `a b` has support `a … b-1`, and noncrossing chords have nested or disjoint supports.

### 22. Counting shortest solutions between far apart faces (M to L)

* **Statement.** For disjoint faces at graph distance `δ ≥ 2` the number of shortest solutions is `Σ L_A(x) * g(x,y) * L_B(y)`.
* **Written proof.** `face_census.md`, "Disjoint faces separated by at least two graph edges".
* **Build on.** `FaceLift.alternates`, `FaceLift.geodesic_size`, `Docking.product`.

### 23. Exactly 2,304 best plays of Combined Crescent (M)

* **Statement.** The number of walks of length 135 in the History model that start at the start, visit the checkpoint, first reach the exit at the end and have zero winding is 2304.
* **Written proof.** `verification.md`, count on the tight edges, and `history_proof.md`, "Checking and scope".
* **Build on.** `History.Crescent.tight_iff` reduces the count to tight edges at price 24. Then a layered count by `decide` on 135 steps.

### 24. The stated cutoff for blind subsequence scripts (XL)

* **Statement.** For a family of words with total symbol count `D` over `m` symbols the optimum equals `m*k + B` for all `k ≥ D^6`, where `B` is the least number of retained ticks in a periodic schedule.
* **Written proof.** `tilt_chain.md`, "Constructing the shortest long-run script".
* **Build on.** `ChainGrid.criterion`, `ChainGrid.eventual_linear`. Needs a small theorem on potentials in a finite graph without nonpositive cycles.

### 25. A complete three-scan cycle is impossible (XL)

* **Statement.** For a finite group and a three-scan table with more than two outputs the period is at most `N^2 - 2`, without the extra hypotheses of `FullPeriod.invariant_bound` and `FullPeriod.noncentral_bound`.
* **Written proof.** `power_single.md`, "Why a complete cycle is impossible".
* **Build on.** `FullPeriod.lean`, `SinglePeriod.lean`. Missing: an affine permutation of `V^2` is never a single cycle when `V` has more than two elements, and the quotient induction.

## Gaps that are not good Lean targets now

Continuous motion, topology, manifold recognition, embeddings of Higman type, undecidability of the halting problem, finite presentations and manufactured parts.
They are listed note by note in `research/lean_coverage.md`.
