# Two written proofs in Lean: the ring of claws and nested tracks

**Finished.** Lean 4.12 accepts both files without `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`. All rows and links are in `../merged.patch`.

| File | Claim | What Lean proves |
|---|---|---|
| `proofs/ClawRing.lean` | `claw_ring` | A solvable ring of K claws needs at most K-2 changes of direction from any start, for any number of teeth. Nested rings need exactly that many. |
| `proofs/NestedTracks.lean` | `nested` | n tracks that turn in nested places have a shortest escape of an exact length, which is 2*3^n-1 beats for three runs each. |

Not covered: the distance that the ring turns, pegs that change lanes, slots and pins with clearance. For nested tracks the number of runs of the bar and the single simple route stay on paper.

## Good next candidates, tilt to puzzles

Claims with a written proof and no Lean file in research/tilt, tracks, travel and puzzles. A script scored the 181 such rows by how many claims and notes cite them, by exact or finite wording, and by length of the note, and took points off for geometry, topology and undecidability. The order below comes from reading. "Read" means the whole proof was read for this list, "skimmed" means only its statement. None is a row in research/open_questions.md.

| | Claim | Note | Why it is worth doing |
|---|---|---|---|
| 1 | switch_turns | puzzles/hand_switch.md | Read. Exact test for a list of tips that still works when h-1 of them fail, on every contact graph. Half a page, one theorem covers the whole row. |
| 2 | arc_omissions | tilt/arc_omissions.md | Read. Price of k lost moves for every machine that never returns to a position, and the exact value ceil(p(r+k)/q) for a ring of counters. Use whole-number weights with a common denominator and no linear programming is needed for the two bounds. |
| 3 | night_keys | puzzles/hand_trial.md | Read. n(n+1) clicks are enough exactly from ceil(n/2) keys on. The total should follow from `keys_exact` in NightLine.lean, the separate bound for each signal needs its own short argument. |
| 4 | spoke_layers | puzzles/hand_spokes.md | Read. A script that survives any k skips contains k+1 separate solutions, so safety costs a factor k+1. Needs only a field, subspaces as predicates and one induction. |
| 5 | last | puzzles/sacrifice.md | Read. The player must lose all n-1 lit lights. Builds on NestedTracks.lean, where the rank already orders the positions. Cited by eight rows. |
| 6 | hand_echo | puzzles/hand_echo.md | Read. Exact length 2m+e with two clips and 2m with three for every goal. Needs cycle counts of permutations, so it is longer. |
| 7 | counterweight | puzzles/overlays.md | Read. Exact cost 2+2(pq+p+q)/gcd(p,q) and the least scale for two rings of any lengths. Whole numbers only. The row itself quotes 16 against 64. |
| 8 | strip_relay | puzzles/breakwater_family.md | Read. Two changed pairs can force 2k extra moves, and the largest distance is 8k or 8k-4. Only the rule on matchings fits Lean, the geometry of the pucks stays on paper. |
| 9 | many_reverse | travel/price_lab.md | Read. How many backward crossings a test of a reversible board has to try. Needs cheapest paths with first_reverse below. |
| 10 | first_reverse, best_cap | travel/price_limits.md | Read. Exact test that prices allow no backward step, and the cheapest cap. Check the overlap with Prices.lean and DirectedPrice.lean first. |
| 11 | hand_switch | puzzles/hand_switch.md | Read. d(n-d) clicks and h(n-1) tips. Do switch_turns first. The sum of the distances of kd to multiples of n is the hard step. |
| 12 | quilt_rank | puzzles/hand_probe.md | Skimmed. Fewest flips for a pattern is twice its rank plus two. Needs rank over two elements and an Euler argument. |
| 13 | bell_clock | puzzles/hand_resume.md | Skimmed. Fewest slides equals the shortest closed walk with a given number of descents, for every finite graph. |
| 14 | switch_undo | puzzles/hand_switch.md | Read. n+1 ways back for heights and 2^n for named washers. Short counting. |
| 15 | assembly_budget | puzzles/assembly_budget.md | Read. Five free seats cannot exchange the two sweeps of eight plaques and six can. A finite check with one invariant. |
