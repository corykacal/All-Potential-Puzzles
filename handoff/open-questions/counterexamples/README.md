# Counterexamples to unproved claims

**Searches for counterexamples to claims of this library that were written down but not checked by Lean.** The notes in `filing/` give one verdict for each claim, the example or the exact range searched, and replacement text for the note or index entry that is wrong. The verdicts are *broken*, *wrongly stated* (true in spirit, false as worded), *gap* (a proof step does not follow) and *survived* (nothing found in the stated range, which proves nothing beyond it).

Nothing here is filed yet. The replacement texts were written for an earlier state of the pages, so compare each old text with the page before replacing it.

## What matters most

| Claim | Verdict | Where | Status |
|---|---|---|---|
| Plays of the solid box are the same exactly when they show the same solution | Wrongly stated. It is true for the box built from an exact machine, and false for two free plates or for three plates with two rods | `filing/solidloops.md`, `proofs/SolidLoops.lean` | Lean-accepted |
| The switches of the small solid box can rest, with at most 165 M parts | The missing step is closed. Nothing in the box holds the switches, so this is a rule for the player | `filing/prose.md`, `proofs/RestingSwitches.lean` | Lean-accepted |
| With a small gap, parts that may turn reach nothing new | Broken for every gap that does not shrink with the size of the box, for the box of `PlatesOnRods.lean` as drawn. For `UniversalBox.lean` the break is unconfirmed | `filing/turning.md` | Smallest case confirmed with exact fractions, its path and the larger cases with floating point. Draft |
| All parts of the puzzle theorem hold at once | The box of `OneLatch.lean` has idle loops, so it does not keep different solutions apart. Another machine, with a free pointer and one latch, does | `filing/final.md` | Written proof for the other machine, tested on small puzzles. No solid version |
| One latch is exactly what one-way moves need | Wrongly stated. It needs a release button, and the rods must decide when the button may go in | `filing/latch.md`, `proofs/LatchNeeds.lean` | Lean-accepted limits. That one-time latches suffice is only searched |
| The falling latch can be joined to the box | Survived if the falling part rests directly on the latch plate. Broken if a rod stands between them | `filing/latch.md` | Searched in small boxes. No general proof |
| A balanced split of the long rule needs about log N hidden moves | Broken. It can need N - 2, however the rule is split | `filing/cliquebox.md` | Written proof and search |
| A hidden follower of the lane plate shows itself to a short push | Broken for plates with two or more displays | `filing/plates.md` | By hand and by exact search |
| Every mechanism of rigid parts is a finite reversible puzzle | Wrongly stated, repaired | `filing/prose.md` | Written proof |
| Small circuits give small machines with the same shape | Survived. One size count is repaired and two index entries miss a condition | `filing/circuits.md` | Written repair and search |
| Prices from one reading | The formula survived to n = 10. The block graph sentence and the one-way price are wrongly stated | `filing/readings.md` | Written and searched |

## Finished pieces

Each note in the table above is complete except `filing/turning.md` and `filing/blocks.md`.

| File | Status | Next step |
|---|---|---|
| `proofs/SolidLoops.lean` | Lean-accepted, no `sorry`. Put `PlatesOnRods`, `LoopsKept`, `UniversalPuzzle` and `NoIdleLoops` in front | Compare with `PlateHomotopy.lean` and `PlatePaths.lean`, which treat loops of plate boxes too. Then file and update item 3 of `research/universal/subtheorems.md` |
| `proofs/RestingSwitches.lean` | Lean-accepted, no `sorry`. The header says how to compile it | File and update the paragraph on the small solid box |
| `proofs/LatchNeeds.lean` | Lean-accepted, no `sorry`, stands alone | File with the new wording for one-way moves |
| `proofs/MiddleRelay.lean` | Lean-accepted, stands alone. A contact between two middle places can be replaced by one bar with two places | File with `research/bars/three_positions.md` |
| `lab/test_*.py` | All fourteen run from the root of the repository and pass, most in under a minute | File with the notes that cite them |

## Partial work

**These items stopped halfway.** The programs are in `partial/<name>/`, their output is in `partial/raw_output/`. The programs are working copies without comments for a reader. Some expect to be started in their own folder or need arguments. Names in `code` are index entries.

| Item | What is there | Status | Next step |
|---|---|---|---|
| Parts that turn (`filing/turning.md`, `partial/turning/`) | The break above. At gap zero no escape was found | Draft | Use a gap that shrinks with the size. A written proof with such a gap is in `../second-team/` and needs a second reading |
| Plates, blockers, three-way rods and a latch make every puzzle (`filing/blocks.md`, `partial/blocks/`) | The helper trick passed all puzzles with three positions and 1026 with four. Two theorems and `free_machine` are accepted by Lean | `helpers_same` fails in Lean. The full statement is unchecked | Repair `part_built`, then state which puzzles need which block |
| Sixteen bars for every puzzle that may choose its own stations (`lab/test_free_stations.py`, no note) | A machine whose longest bar has about 2.4 n^(2/3) places. `research/bars/on_rails.md` says that it is not known whether machines with exchanges can beat machines on rails. For large n this one does. The checker confirms pieces and loops for all 24 labelled puzzles with at most four states and three with five | Draft. The construction is only in the program, with no written proof | Write the construction and the proof into `research/bars/on_rails.md`. It touches the open question "Three bars with stations chosen for each puzzle" |
| Rings of bitten moons (`lab/test_moon_ring.py`, no note) | The formula 4(n-2)+3 of `lab/engine/moonlock/README.md` holds in random samples with three to five moons. A sharper guess for n moons, k of which can show both neighbours a bite, is at most 4n - 2k - 1 turns for k ≥ 2 and 2n - 2 for k = 1. One family reaches 4n - 5 for n = 4, 5, 6 | Searched only | Prove the bound |
| `clause_mechanism` and `crossbar_grid` (`filing/geometry.md`, `partial/geometry/`) | Exact cell counts agree with the cubical space in 237 random clause plates, 600 with shifted edges, and 17,479 crossed sliders and wheels. A radius of exactly half a pitch fails for open contacts, and exactly one pitch fails for closed ones, which the theorem already excludes | Survived so far. Homology only. No verdict note | Write the note, then test `compact_solid` as a whole, which was not reached |
| `loose_path` and `ray_hardware` (`partial/loosepath/`) | The bounds on turning and the rod contacts held for the seven ray sets tried, with optimisation and random turns. The four-mover check finished for two triangles that share an edge, for two that share a point and for two apart | No break found. Numerical, unread | Turn the runs into a note and read the collapse in `loose_path`, which was not tested |
| `hidden_slider`, `groups_of_bars`, `attached_walls`, `whole_faces`, `small_cubes`, `knot_cube` (`partial/mazes/`) | 17,946 random machines and 834 tables of joined rods agree with the claims. The smallest cube with a loop was confirmed by a full search. The search for two loops in 3 by 4 by 4 did not finish | No break found. No note | Write the note |
| `bars_times_places`, `one_plate`, `missing_moves_shape`, `tracks_same_shape` (`partial/barcounts/`) | Constructions rebuilt for up to four states (relay, rails, one plate), up to six states (woven board) and 400 random machines on graphs. All agree | No break found for the upper bounds. Lower bounds were not attacked | Write the note, then search for machines that beat a lower bound |
| `idle_loop`, `corner_contacts`, `long_play_bound`, `box_pieces`, `median_machine`, `bridge_gates`, `unwind_cost` (`lab/test_pair_rule_edges.py`, `partial/pairrules/`) | The checker lists edge cases of the wording. Example: places 0 and 2 without 1 are closed under medians and not joined. The median machine was rebuilt for all 261 rules on up to three switches and 150 on four and five | No claim broken. Wording not judged. No note | Decide for each edge case whether the note needs a word more |
| Claims about the built puzzles (`partial/engines/`) | Searches of Stopper, Cageball, Tumble and the dial layout. The dial layout of `lab/manifest/dials.js` stopped with overlapping circles on one of 30 large flat maps, a random map with up to 40 places | Unchecked | Decide whether that is rounding or a fault. Read the Stopper runs, where some searches hit a limit |
| Sweep of `research/spaces` (`filing/sweep-spaces.md`, `partial/sweep-spaces/`) | Three groups survived. Nine more programs were started. Only the output of `b1` was kept, in `partial/raw/` | Partly unchecked | Rerun `a3` to `a12` and record the ranges |
| Sweep of travel, tilt and tracks (`filing/sweep-travel.md`, `lab/test_sweep_travel.py`) | Ten groups survived. The checker prints the exact ranges | Searched, note unfinished | Copy the ranges into the note |
| Sweep of boards, gates and puzzles (`filing/sweep-boards.md`, `partial/sweep-boards/`) | Eleven groups survived, with ranges | Searched. Later programs unrecorded | Rerun `bight`, `brick`, `flows`, `relay` and `roll` |
| Sweep of `research/universal`, `research/departure` and `research/observation` (`partial/sweep-universal/`) | Programs for rails, detents, strokes, probes and tolerances. `rows.txt` lists the claims to try | Unchecked. No result was recorded | Rerun and judge |

### Raw files

`partial/raw/` holds working files and printed output exactly as they were left. Nobody has edited or judged them, and paths inside them point to folders that no longer exist. Short programs that were typed straight into a command line were not kept as files. Only their results, where a `filing/` note gives them, remain.

| File | What it is | Status |
|---|---|---|
| `run_b4f4f8zxd.txt` | Output of `partial/sweep-spaces/b1_tors.cpp`: random search for triangulations with torsion 2, 3 and 5 and the fewest triangles and edges, started from worse examples. Best found: 10 triangles and 15 edges for 2, 17 and 24 for 3, 22 and 30 for 5, 19 and 27 for two copies of 2 | Searched, not compared with the notes |
| `run_bwkdpwpm0.txt` | Output of `partial/sweep-universal/cover_sat.py`: smallest numbers of stations by a satisfiability solver, stopped before the end | Unfinished, unread |
| `run_b6zxq55xs.txt` | Output of `partial/engines/moons.cpp`: climbing searches for deep rings of six and seven bitten moons, best 19 and 23 turns. Both agree with 4n - 5 | Searched |
| `run_bazwkhxi1.txt` | Output of `partial/sweep-travel/nightw.py`: predicted and found widths for Night Line, equal in all nine cases that were small enough | Searched |
| `run_b8on93fp3.txt` | Output of `partial/loosepath/four.py` for fifteen small complexes, stopped by a time limit | Unfinished, no break found |
| `run_bzj5ri8xi.txt` | The leaning plate for 2, 3, 4, 6 and 8 plates: every path passes with positive clearance | Floating point |
| `run_bavtc67qc.txt`, `run_boqvzv9x6.txt`, `turning_ub_path_*.npy`, `turning_q2.npy` | The leaning key of `UniversalBox.lean`. The path at gap 0.15 is almost free (the test needs a margin it just misses), and the one at 0.135 collides. The paths are numpy files. A run with six plates and gap 0.11 failed | Failed attempts at a smaller gap |
| `run_bgitcxj6j.txt` | Full run of `lab/test_free_stations.py` | Passed |
| `blocks_lean_PuzzleLimits_new.lean`, `blocks_lean_pl.lean`, `blocks_lean_pl2.lean` | `PuzzleLimits.lean` with `free_machine` added, final and two earlier versions. Put `UniversalPuzzle.lean` in front | Final version Lean-accepted |
| `blocks_lean_FourBlocks.lean` | The building blocks proof as it was left. `partial/blocks/FourBlocks.lean` differs by one line | `helpers_same` unfinished |
| `solidloops_*` | Drafts of `proofs/SolidLoops.lean` and two trial scripts | Superseded |
| `lc_*.out` | What Lean printed: `s` for SolidLoops, `r` for RestingSwitches, `l` for LatchNeeds, `pp` for `free_machine`, `f` and `f2` for FourBlocks | The errors are all in `f` and `f2` |
| `turning_exact_lib.py`, `jobs.txt` | Helper for the exact check of the leaning plate, and the list of programs behind `partial/raw_output/` | Helpers |

## Failed attempts

- A rod between the latch plate and the falling part (`filing/latch.md`).
- No click of the latch while the two stored pictures agree, as a way to remove idle loops. It fails when a solution has no move (`filing/final.md`).
- The planned machine with two pictures and swapped roles. It cannot play a one-way move as first worded. The repaired form counts correctly and still has idle loops (`filing/final.md`).
- A balanced split to save hidden moves. Two copies of the positions do it, with about 4 log2 N hidden moves (`filing/cliquebox.md`).
