# Hidden starts, price and travel: results and unfinished work

**Fifteen [open questions](../../../research/open_questions.md) were taken up: every row of "Exact departure and affordable paths" except the one on closed surfaces, and three rows on travel meters. Eight are answered as asked, six are narrowed, and one has no result.** This folder holds the notes, second readings, proofs, programs and raw output. Nothing here is filed in the index yet.

`research/`, `proofs/` and `lab/` mirror the places the files are meant for, and links in the notes assume those places. `filing/` has the replacement rows for the list of open questions and the lines for the index. `partial/` has unfinished pieces.

## What the words mean

| Word | Means |
|---|---|
| `Lean-accepted` | Lean 4.12 accepts the named theorem without `sorry` or added axioms |
| `reviewed` | A complete written proof that passed a complete second reading, with repairs recorded |
| `written` | A complete written proof with no complete second reading |
| `draft` | Incomplete, or resting on an unconfirmed step |
| `unchecked` | Nobody has tested it |

All fourteen files in `proofs/` were compiled again after the last change, and every test in `lab/` was run again and passes (`test_slider_pool.py` and `test_tip_push.py` when started as scripts from the repository root). No claim of priority is made. Each note says what was searched, if anything.

## Answered

| Question | Answer | Status | Files | Next step |
|---|---|---|---|---|
| How many pose dimensions does departure need? | A number that depends only on the dimension d of the complex. The cone on a product of two 2-spheres needs exactly six | `written`. A second reading is incomplete, see below. Arithmetic `Lean-accepted` | [dimension](research/universal/departure_dimension.md), [growth](research/universal/departure_growth.md), [DepartureSize](proofs/DepartureSize.lean), [DepartureGrowth](proofs/DepartureGrowth.lean) | Finish the second reading |
| How many loose solid parts is that? | At most ⌈(7·2^(d−2)−1)/6⌉ free bodies for every complex of dimension d that has a device at all. The cone above needs one | `written` | [movers](research/universal/departure_movers.md) | Second reading of Proposition 4. Then finish the quadratic bound below |
| Do finite graphs of requests detect every obstruction? | No. One device follows every finite graph and fails on shrinking circles. A cube of dimension d−2 detects everything over complexes of dimension d | Graphs: `reviewed`. Cube: `written`, and its converse from d = 5 on keeps the four-sphere hypothesis | [graphs](research/departure/graph_sweeps.md), [second reading](research/departure/graph_sweeps_review.md), [rule](research/departure/parameter_rule.md) | Second reading of Theorems 1 and 2 of the rule |
| What does steering a globe cost? | Exactly 1.3226930981 times the route in the worst case | `reviewed`. Disc counting `Lean-accepted` on a grid | [price](research/travel/frame_exact.md), [second reading](research/travel/frame_exact_review.md), [DiscPieces](proofs/DiscPieces.lean) | Write up the explicit tours in `partial/globe/` |
| What do quaternionic frames cost? | Exactly 15π/32, and no single route attains it. The number of arcs must grow without bound near the price | Price: `reviewed`. Label step `Lean-accepted`. Number of arcs: `written` | [price](research/travel/polar_average.md), [second reading](research/travel/polar_average_review.md), [arcs](research/travel/arc_number.md), [PlaneLabels](proofs/PlaneLabels.lean), [HalfTurnLoop](proofs/HalfTurnLoop.lean) | Second reading of the note on arcs |
| Can loose parts that turn in space keep exact budgets on raw travel? | Yes, with a ball in a cage. The parts have no joints, but can turn by less than a twentieth of a degree | `reviewed`. Collisions, prices and ball places `Lean-accepted` | [ball in a cage](research/universal/ball_cage.md), [second reading](research/universal/ball_cage_review.md), [BallCage](proofs/BallCage.lean), [BallMaze](proofs/BallMaze.lean) | Allow small shape errors. No result on them is recorded here |
| Are two sliders enough for an optimal rate that no repeating route attains? | Yes | `reviewed`. The bound 100 and its approach on closed routes `Lean-accepted` | [two sliders](research/travel/two_sliders.md), [second reading](research/travel/two_sliders_review.md), [TwoSliders](proofs/TwoSliders.lean) | See one slider below |
| Is p + 3d enough for a control that fits every label? | Yes, and it is the exact threshold for every complex that is not contractible | `written`. Price inequalities `Lean-accepted` | [inner cut](research/universal/inner_cut.md), [InnerDiamond](proofs/InnerDiamond.lean) | Second reading, with the continuity step first. One deformation for all budgets at exactly p + 3d is open |
| How many stations when cup products are short? | The suspension of projective three-space has no cup products and needs five. The count is exact for simply connected complexes of dimension at most four | `written`. Two finite evaluations `Lean-accepted` | [square stations](research/boards/square_stations.md), [SquareStations](proofs/SquareStations.lean) | Second reading, starting with the splitting in Theorem 2 and the d + 1 construction in `station_gap.md` |

## Narrowed

| Question | What is known now | Status | Files | Next step |
|---|---|---|---|---|
| Can the four-sphere hypothesis be dropped? | Yes in dimension five, if the source may be larger than the target. With equal dimension it is equivalent to a known open problem | `reviewed`. Algebra `Lean-accepted` | [bypass](research/departure/four_sphere_bypass.md), [second reading](research/departure/four_sphere_bypass_review.md), [PushLift](proofs/PushLift.lean) | Dimension six, near one nonstandard link point |
| How many hidden sliders trace all short paths? | Ten are enough, at least six are needed | `written`. That no legal pose shows a wrong reading is `Lean-accepted` | [shared bounds](research/departure/shared_bounds.md), [SharedBounds](proofs/SharedBounds.lean) | Paths with one corner between two diagonal pieces |
| What does a second try add at a stack with one exit? | Nothing at allowance three and for a definite stretch above it. At eight, one stack has a loop that cannot be shrunk | `written`. Three price inequalities `Lean-accepted` | [second try](research/departure/second_try.md), [words](research/departure/one_exit_model.md), [SecondTry](proofs/SecondTry.lean) | Second reading. Then decide the range between |
| What changes for a folding arm beyond the window? | Turning past horizontal changes nothing before a full turn, under the stated conditions. Returning past the bridge first pays at 2C + 3α. A short last link has its own rule | Theorem 1 and Proposition 2: `reviewed`. The rest: `written`. One price inequality `Lean-accepted` | [beyond](research/travel/fold_beyond.md), [second reading, part one](research/travel/fold_beyond_review.md), [short last link](research/travel/fold_tip_over.md), [FoldReturnPrice](proofs/FoldReturnPrice.lean) | Second reading of Theorems 3 and 4, then the higher families |
| Can one meter give a single higher sphere? | Not with one connected opening, and not when each connected piece of a critical section has at most one hole. With a fourth coordinate, yes | `written` | [one opening](research/spaces/one_opening.md), [several levels](research/spaces/letter_sections.md) | Second reading of Lemma 4. Then two rooms with two openings and tangled holes |
| What is the exact factor for the gears (2,3,4)? | Between 5.8992 and 5.9164. No mixture of integer rules is optimal, since they cost at least 5.9171 | `written`, constants of the lower bound in floating point | [torn programs](research/travel/torn_programs.md) | Prove 5.9019 with main loops at two levels |

## Partial work

| Item | What is there | Status | What to do next |
|---|---|---|---|
| [A quadratic bound for departure](research/universal/departure_quadratic.md) | (3d²−d−2)/2 pose dimensions, so about d²/4 free bodies | `draft` | Work through the open steps at its end. If it holds, the exponential bounds are obsolete |
| [Second reading of the departure dimension](research/universal/departure_dimension_review.md) | Three small repairs, which are **not yet in the note**, and an idea for a smaller bound that the growth note proves. No verdict for each step | `draft` | Put in the repairs, write the verdicts. Programs in [partial/departure_dimension](partial/departure_dimension) |
| Second readings of inner cut and square stations | Not written down, so both notes stay `written` | none | Start from the definitions |
| [Continuity bound for the inner cut](partial/inner_cut) | `CenterModulus.lean` **does not compile**: `press_near`, `center_modulus` and `three_arcs` fail. The numerical test passes on 210 plays | `draft` | Repair the three proofs |
| [Explicit tours of the globe](partial/globe) | Three great circles (12 arcs) force at least 1.2071, six (36 arcs) at least 1.2585, by program without tracked rounding. The run with nine circles never finished. A symbolic check of the closed form of the price | `draft` | Write the argument up, track the rounding, and correct the sentence in the globe note that gives no number of arcs |
| [One slider on the cheaper device](research/travel/rotation_carrier.md) | Five openings are enough for the dearer device alone. Necessary conditions for the cheaper one | `written`. The search in [partial/two_sliders](partial/two_sliders) is `unchecked`: both runs used a wrong penalty and count as no evidence | Run the corrected search |
| [Three or more walls](research/departure/parameter_rule.md) | Theorem 3 there. It quotes a theorem of Sha and Yang that was not checked at the source | `draft` | Check the source |
| [Words of tries at one exit](partial/one_exit_model) | Exact prices of words are `written`. The coarse count of loops is a guess and disagrees with what is proved at eight | `draft` | Record labels beyond halfway, then compute first homology at eight |
| [Exploration for the gears (2,3,4)](partial/unequal_gains) | Programs that point to a value between 5.905 and 5.9162 | `unchecked` | Use them only to guess |
| [Folding arm tables](partial/folding_tip), [globe checks](partial/globe_review), [polar checks](partial/polar_average), [ball and cage checks](partial/ball_cage_review) | Extra numerical tests. No proof uses them | `computed` samples | None needed |

### Raw files

[partial/raw](partial/raw) holds the working files behind the notes, copied unchanged. **All of them are `unchecked`, and no proof relies on them.** Some have fixed folder names inside and need small edits to run. Left out are compiled files, empty files and copies of programs that are already in `lab/`. Where a note, program or proof exists above, that version replaces the one here.

| Folder in `partial/raw/` | Files |
|---|---|
| `drive_opt` | Search for the best program for the gears (2,3,4). `lp.py`, `scan.py`, `tab.py` price the integer rules. `relax.py`, `fd.py`, `fem.py`, `circ.py`, `mlev.py`, `lev2.py`, `refine.py`, `search.py`, `run1.py`, `strips.py` lower the cost on grids. `torn.py`, `strip.py`, `one.py`, `cg.py`, `cg2.py`, `saw.py`, `saw2.py`, `t1.py` price torn programs. `exact.py` solves the optimality system to forty digits. The `.npy` files are the grids they found, the `.pkl` files the sets of programs found by `cg2.py`. `out/torn_programs.md` is an earlier copy of the note |
| `drive_dual` | A try at the same factor from below. `geo.py` has the lattice and the linear program, `sec.py` and `en.c` lower the cost of a general program, `ev.py` and `look.py` read the grids of `drive_opt`, `exact.py` is the same as there. `o345.txt` is output for the gears (3,4,5) |
| `one_meter_build` | A try at building a device with one meter and a single sphere. `chi.cpp` to `chi4.cpp` go through small trees of rooms and compute the series of Euler characteristics of the capped play spaces, looking for finite ones. `ratf.py` does this with exact fractions for ten cases. `c3.txt`, `d31.txt`, `d32.txt` are output. Nobody has interpreted it |
| `globe` | `a.py`, `b.py`, `c.py`, `d.py`, `mc.py` test the inequalities and the charge argument. `arr.py`, `patt.py` and `lab/globe_circles.py` treat tours of great circles, `cf.py` the closed form, `gen.py` starts a Lean file that was never written. Two earlier texts |
| `review_globe` | `mine/`: an interval check and three numerical attacks on the lower bound. Three earlier texts of the note and its review |
| `quaternion` | `opt.py`, `opt2.py` lower the mean cost of a polynomial frame by descent. Earlier copies of the note and its filing text |
| `review_polar` | `t1.py`, tests with wild frames. Three earlier texts. `chk.lean` and `lean/c.lean` are the two proofs with their axioms printed |
| `folding_arm` | `tri.cpp`, a finer grid for the collapse of plays of two links. A copy of the Lean proof with its axioms printed |
| `folding_tip` | `explore.py`, `ex.py`, `try1.py`, `try2.py`, `try3.py`: first versions of the tables and random arms in `partial/folding_tip` |
| `price_handles` | `lp.py`, `c4.py` price short laps. `Part1.lean` to `Part3.lean`, `body2.txt`, `body3.txt` and `chk.lean` are stages of `TwoSliders.lean`, and `edit.py`, `e2.py`, `e3.py`, `e4.py` are the edits between them. Earlier copies of the note and its filing text |
| `review_two_sliders` | `one/`: the search for a cheaper device with one slider. `opt5.py` has the wrong penalty named above, `b1.npy`, `b2.npy` are its two faulty results. `core.py`, `d5.py`, `t1.py` price devices. `fix.py` and `filing.md` belong to the note on five openings. `Tax.lean` is the proof with its axioms printed |
| `hidden_sliders` | `run.py`, `run2.py` count wrong readings for variants of the device. `lean/T.lean` is the proof with its axioms printed |
| `review_ball_cage`, `loose_distance` | First versions of two check programs and a test, `edit.py` with the repairs, and earlier copies of the note and its filing text |
| `review_four_sphere`, `four_sphere` | `check_device.py` tests the cone device with an identification that is not the identity. `edit.py` and `save.py` hold the repairs. Earlier copies of the note and its filing text |
| `review_graphs`, `finite_graphs` | `edit.py` with the repairs, an earlier text of the review, earlier copies of the note and its filing text |
| `review_inner_cut` | Earlier copies of `CenterModulus.lean`, which does not compile, and of its test |
| `review_stations`, `departure_growth` | The two Lean proofs with their axioms printed |
| `scratch_checks` | `t.py`, `t2.py` try small stacks with one exit. `ed.py` edits `InnerDiamond.lean`. The `.lean` files are copies of proofs in `proofs/` with their axioms printed, or stages of them |
| `test_logs` | Output of every test in `lab/` and of every proof in `proofs/`. Proofs that pass print nothing. `test_slider_pool` and `test_tip_push` show an import error because they were started as modules. They pass as scripts |

**Attempts that left no file at all:** both tries at the cone with both endpoints, stations beyond dimension four, the lower bound for hidden sliders, and small shape errors for the ball in a cage. For the second readings of the inner cut and of the square stations only the test files and proofs above exist, and no verdicts.

## No result

* **Fewest pose dimensions for both endpoints on a cone.** Five or six for the two-wall shell is still undecided. No partial result and no failed route is recorded, so leave its row as it is.
* **More than six hidden sliders as a lower bound** and **stations beyond dimension four** were also tried. Nothing from these attempts is on file, and that says nothing about whether the routes work.
* **A device with one meter and a single sphere** and **a dual certificate for (2,3,4)** left only raw programs and output, listed under Raw files.

## Routes that failed

* Mixtures of integer rules for the gears (2,3,4): torn programs are strictly cheaper.
* Hopf maps for parameter tests over odd dimensions from five on: see Proposition 4 of the [rule](research/departure/parameter_rule.md).
* Rerouting defects of a frame field on the sphere: see [the globe note](research/travel/frame_exact.md).
* Shortest prefixes at cone apexes of a stack with one exit: see Proposition 4 of [second try](research/departure/second_try.md).
* A part that can turn with no restriction at all: see Proposition 4 of [ball in a cage](research/universal/ball_cage.md).

## Order of filing

Several texts in `filing/` replace the same row. Use them in this order.

1. Departure: `departure_dimension`, then `departure_movers`, whose row wins, then `departure_growth`.
2. Parameter test: `graph_sweeps`, `graph_sweeps_review`, then `parameter_rule`, whose row wins.
3. Frames: `frame_exact`, `polar_average`, then `arc_number`, whose single row replaces both frame rows.
4. Folding arm: `fold_beyond`, then `fold_tip_over`.
5. Two sliders: `two_sliders`, then `rotation_carrier`.
6. The others stand alone.

`inner_cut`, `square_stations` and the departure notes must not be marked `reviewed`.
