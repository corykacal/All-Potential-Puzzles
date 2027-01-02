# Finite experiments and two classic puzzles: results and unfinished work

**Seventeen [open questions](../../../research/open_questions.md) about small puzzles were taken up. Six are answered, ten are narrowed, and one was not started.** This folder holds the notes, proofs, programs and raw output. Nothing here is filed in the index yet.

`research/`, `proofs/`, `lab/` and `classics/` mirror the places the files are meant for, and links in the notes assume those places. `rows/` has the replacement rows for the list of open questions and the lines for the index. `partial/` has unfinished pieces.

## What the words mean

| Word | Means |
|---|---|
| `Lean-accepted` | Lean 4.12 accepts the named theorem without `sorry`, and it rests on the three standard axioms at most |
| `written` | A complete written proof that only its author has read |
| `computed` | A finite search. It says nothing beyond its range |
| `draft` | Incomplete or unsure |
| `unchecked` | Nobody has tested it |

No claim of priority is made. Every note says what was searched.

## Answered

| Question | Answer | Status | Files |
|---|---|---|---|
| Can extra stations on the tracks reveal a hidden difference? | No, for stacks of tracks. It can happen when a track has a closed loop | `Lean-accepted`, the loop example `computed` | [note](research/boards/subdivision_invariance.md), [SubdivisionSafe](proofs/SubdivisionSafe.lean), [SubdivisionFirst](proofs/SubdivisionFirst.lean) |
| What is the smallest order that forces two starts to be comparable? | Twelve stages | Lower bound `computed` by two programs over all orders with at most eleven stages. Upper bound `written` earlier | [note](research/spaces/comparable_starts.md), [ComparableStarts](proofs/ComparableStarts.lean) for the lemma on blocks |
| How many clicks does a reader with six marks need? | 2⌈n/4⌉ + 2 on n sites, n at least 12 | `written` from 41 sites on, `computed` from 9 to 100 | [note](research/travel/six_marks.md) |
| Does dropping the names of the trials save a control? | No. Four labels need six, and n labels need the middle binomial coefficient | `written` for homology modulo 2, finite core `Lean-accepted` | [note](research/spaces/natural_meters.md), [NaturalMeters](proofs/NaturalMeters.lean), [FiveOrders](proofs/FiveOrders.lean) |
| How few sliders can hide a price difference until seven crossings? | Six in one box and four in the other | `Lean-accepted` | [note](research/spaces/delayed_sliders.md), [SixSliders](proofs/SixSliders.lean), [DelayedPair](proofs/DelayedPair.lean) |
| Does a seventh row help the precision for many projective planes? | No. The eighth does | `written`, small cases `computed` | [note](research/spaces/plane_precision.md) |

## Narrowed

| Question | What is known now | Status | Next step |
|---|---|---|---|
| [Which solver number predicts what players find hard?](research/background/player_difficulty.md) | Shortest length, on two of three sets of player data. The website's levels rise in length and guided walk together except for Stopper and one step of Dials | `computed` | Write the player trial on Stopper puzzles with equal length and different walks |
| [Do three tilts per step suffice?](research/tilt/three_exits.md) | Yes for every graph on at most seven pads, and for regular graphs on eight | `computed`, the local lemma `written` | A proof for all graphs |
| [When does a blind tilt price prove itself?](research/tilt/round_price.md) | A script that repeats rounds often enough fixes the price for all larger budgets | `Lean-accepted`, [RoundPrice](proofs/RoundPrice.lean) | Show that such a script always exists and bound its budget |
| [Must a shortest script touch a line four times?](research/puzzles/paired_sweeps.md) | Yes for two menus on eight lines, 22 sweeps against 23 | The 22 is replayed. The 23 is `computed` by one program | A second program for the 23 |
| [Does every list of rank profiles lift?](research/spaces/profile_lifting.md) | Yes through six labels. A general yes would prove a known conjecture of Griggs | Five labels `Lean-accepted` in [RankLift](proofs/RankLift.lean), six `computed` | Search seven labels for a failure |
| [How many tiles must be rearranged at once?](research/travel/night_reorder.md) | 144, 320, 672 and 1402 on eight to eleven rows, with a formula that is reached for every n | Values `computed`, formula as lower bound `written` | Is the formula the maximum from twelve rows on? |
| Finite steps that Lean did not cover | Four named steps are now in Lean: [a hidden bar with two positions](proofs/HiddenBar.lean), [the idle loop](proofs/IdleLoop.lean), [safe moves](proofs/SafeMoves.lean) and [studs](proofs/StudBounds.lean) | `Lean-accepted` | File them. Compare first with `handoff/puzzle-motion-3/idle_loop_lean` and `handoff/overlooked/safemoves`, which treat the idle loop and corner contacts too |
| [When can three balls on one cube be brought home?](research/puzzles/tilt_cube.md) | How common tips couple the balls. [A picture](classics/tiltcube/look.png) is drawn | `Lean-accepted` in [TiltCube](proofs/TiltCube.lean), counts `computed` | Judge the picture, then design trays, lids and loading |
| How small can a board be on which two bars never move together? | See the first item of partial work | `computed` | |
| How many mazes does one set of gears hold? | See partial work | `computed` in part | |

## Partial work

Programs in `partial/` are kept as they were used. Most have no help text. File names of inputs are relative to their own folder, and some expect library programs from `lab/` on the Python path. Large caches were left out and can be made again.

| Folder | What is there | Status | Next step |
|---|---|---|---|
| `five_room_board/` | A board of 5 by 5 cells and three levels on which five mutually joined rooms touch in single steps, without legal squares. The known board has 14 by 19 cells. Run `python -B check_board.py b55contact.txt` | `computed`, checked by a second program. It is not a board on which every passage has its own position. `conv.py` shows that | Search with `sat2.py` in strict mode for that stronger kind. The sizes 5 by 6 and larger were started and gave no answer. `ev.cpp` and `evlist.cpp` list the best steps minus positions for small boards, which is the quantity for a lower bound |
| `gear_maze/` | Tray types for three, four and five gears, exact counting for three gears (`count3.cpp`), and a search for the discs with the most long mazes (`opt.cpp`, output `o5_6.txt`). The best five-gear set found needs six changes in 65 percent of its 5,760 settings | `computed`, one program, no second check | Finish [the note](research/puzzles/gear_kit.md) with the table. Play in the teeth and jamming were never examined |
| `plane_precision/` | `lean/Down.lean` proves that levels with the pair property give rows with gap one and prices of at most 4L + 4. `lean/Up.lean` has the facts on anchored rows for the upper bound. Put `PlaneMinimum.lean` and `PlaneRows.lean` one after the other into `PlaneBase.lean` first | Both files `Lean-accepted`. The theorem on the order of the margin is not in Lean | Levels for every r, then the count of types |
| `six_marks/` | `lean/A.lean`, `B.lean` and `C.lean` model the reader, a nearby mark and the sweep. `D.lean` is meant to prove the upper bound | A, B, C `Lean-accepted`. D `draft`, it has nine errors, the first a timeout in `units_unique` | Split the cases of `units_unique` |
| `comparable_starts/` | A longer Lean file with the twelve-stage example, its generator `partB.py`, lists of orders without a plane, and two parts of the census on twelve stages | Lean file `draft`, seven errors, mostly lemma names that Lean 4.12 lacks. Output `computed` | Repair the names. The census on twelve stages would show whether the example is the only one |
| `player_difficulty/` | Raw tables for the player data and the presets, and `GuidedWalk.lean` | Tables `computed`. Lean has only the uniqueness of the walk equations | Prove the error bound and the independence of the numbers |
| `rank_profiles/` | `RankPairs.lean` with Hall's theorem and the exchange step, and earlier search programs | `Lean-accepted` for these tools. The theorem on two small levels is not in it | Finish the two cases. The price question was not studied |
| `tilt_cube/` | `TiltCubeSmall.lean` for small cubes, measurements of sixty generated cubes, and census output | Lean file `draft`, four errors. Output `computed`. `c7_0.txt` covers half of all cubes | Repair the file, run the other half |
| `tilt_depth_three/` | All lists of graphs, logs, earlier searches, and the first lines of a Lean file | Lists `computed` and complete by their own count. Lean `draft`, definitions only | Use the list of 13 stubborn graphs on seven pads to guess the theorem |
| `tilt_intercept/` | Search programs for boards with an unusual constant, and `check_least.cpp`, an independent search for least lengths | **Failed attempt.** `s6.txt` reports savings from unequal rounds. They are an error of that search. `check_least.cpp` gives the larger value on the three boards where it finished through budget 2, and replay shows that all five scripts cost four calls per loss | Do not use the lines marked FOUND |
| `reordering_window/` | Counts for all rules, output for ten to twelve rows, and `lean/Reo.lean` | Output `computed`. At twelve rows the search was cut off after finding 2874, the value of the formula. Lean `draft`, with gaps and eight errors. It needs `NightLine.lean`, `NightGap.lean` and `NightReach.lean` joined into `NightAll.lean` | Repair the Lean file. It would prove the lower bound for every n |
| `paired_sweeps/` | Tables through six lines, and the steps from thirteen lines down to eight | `computed` | Second program for the lower bounds |
| `subdivision_probes/` | Searches for pairs that extra stations separate, including targets with loops and spurs | `computed` | None needed for stacks of tracks |
| `four_labels/`, `delayed_difference/` | Searches and certificates behind the finished notes | `computed` | None needed |

**Not started:** the relative cost of sharing two memory banks. Nothing was found or ruled out.

## Checks

These programs passed on the files as they are here, each in a few seconds.

~~~sh
python -B lab/test_bar_steps.py
python -B lab/test_natural_meters.py
python -B lab/test_night_reorder.py
python -B lab/test_six_marks.py
python -B lab/test_subdivide_tracks.py
python -B lab/test_three_exits.py
python -B lab/round_price.py
python -B lab/paired_sweeps_replay.py < lab/paired_sweeps_eight.txt
~~~

They need the folders merged into the repository. All files in `proofs/` compile with Lean 4.12. Files that import others need those compiled first: `PairGates`, `StepGraphs`, `Unwind`, `UnwindBars`, `LongPlays`, `BoxReadings` and `CornerSlope` from the library, and `SubdivisionSafe` for `SubdivisionFirst`.

The written proofs have had no second reading. Read six marks, natural meters, plane precision and night reorder before using them.
