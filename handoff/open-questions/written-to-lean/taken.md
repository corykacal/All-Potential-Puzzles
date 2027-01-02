# Written proofs already being put into Lean elsewhere

Skip these. The files land in /mnt/project-files/handoff/overlooked/.

| Claim or note | File |
|---|---|
| bars_times_places (research/bars/one_plate.md and neighbours) | BarsTimesPlaces.lean |
| directed_price | DirectedPrice.lean |
| delay_colors (research/boards/delay_colors.md) | ButtonColors.lean |
| whole_faces (research/universal/hole_free.md) | PocketCube.lean |
| claw_ring (research/travel/claw_ring.md) | ClawRing.lean |
| nested tracks | NestedTracks.lean |
| taking loose parts off in any order (antimatroids) | TakeApart.lean |
| corner_contacts is done twice already, use handoff/puzzle-motion-3/corner_contacts | CornerContacts.lean |
| order enforcers and counters | SlackLine.lean |

Everything else in the backlog is free.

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

## Good next candidates, boards to background

Claims with evidence proof and no Lean file in research/boards, universal, observation and background, best first. "Read" means that the part of the note with the proof was read for this list. The number of citing rows counts the column related of research/families.csv.

| | Claim | Note | Why it is worth doing |
|---|---|---|---|
| 1 | flip_colors | boards/flip_colors.md | Read. Fewest slots of every color when each button undoes itself. The lists and the class test of ButtonColors.lean carry over, only the pairing step is different. Cited by 4 rows. |
| 2 | delay_pattern | boards/delay_colors.md | Read. Closed formula for the slots that show an ordered pattern. Short induction on the recurrence of ButtonColors.lean. |
| 3 | echo_reader | observation/sensor_bounds.md | Read. Largest number of labels that a memory of M states can use with k^d clues, n at most M times min(k^d, M-1). Short pigeonhole and an explicit reader. |
| 4 | audit | background/connections.md | Read. With at most t wrong answers m(t+1)+t questions suffice when each may depend on the last answer, and m(2t+1) when all are fixed before. Clean argument with an opponent. Cited by 6 rows. |
| 5 | decks | universal/realization.md | Read. One ball between two punched decks plays every finite reversible graph. A version with single cells is short, the continuous ball stays on paper. Cited by 5 rows. |
| 6 | restore, restore_color | boards/context_models.md | Read. When one part can replace another without any puzzle noticing, and the fewest extra signals as a number of colors of a graph. Very short. |
| 7 | solution_capacity | universal/solution_size.md | Read. Largest odd number of shortest wins for a given number of states. Short exchange argument on top of BlockMinimum.lean. |
| 8 | branch_dfa, branch_sink | boards/branch_dfa.md | Read. First size at which one extra way back is forced. The counting bound and the examples are finite. The criterion itself needs a step from linear programming. |
| 9 | slot_peak | boards/slot_peak.md | Read. The most expensive rule for reversible buttons. Cited by 6 rows. PeakCharge.lean and PeakPath.lean hold two steps, the duality step and the forced single path are missing. |
| 10 | fork_reader, fork_marks | background/sprint_links.md | Read. Base price for correct scoring against the price that forbids stepping back, and the fewest marks for each price. Explicit small boards and short counting. |
| 11 | cover_count | universal/topological_computation.md | Read. Fewest copies of each station when a referee looks only now and then. The upper bounds are easy, the lower bound without loops is longer. |
| 12 | slot_color, switchboard | observation/sensor_bounds.md | Read. Fewest labels for one hidden step equal a number of colors of a graph, or q^q. A few lines each. |
| 13 | late, capture | background/universal_limits.md, observation/sensor_bounds.md | late read, capture statement only. 2^n memory states when the question comes after the clues, and two with one timing signal. One pigeonhole step. |
| 14 | dock_partitions | boards/dock_partitions.md | Read. A 5 by 6 table that needs five docks although both quick tests say four. The proof uses column spaces, so an argument with cells only would have to be found. |
| 15 | memory_cuts | boards/memory_cuts.md | Read. Seven junctions although each of two memory banks alone needs three. Small finite core. The known part is a finite check, the open question on the relative cost in open_questions.md is different. |

Three that look short are not. mirror_light needs the signature of a real matrix, spine_gap uses a random graph, and knot_cube needs topology beyond PocketCube.lean.
