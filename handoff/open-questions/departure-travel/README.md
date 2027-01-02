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

## No result

* **Fewest pose dimensions for both endpoints on a cone.** Five or six for the two-wall shell is still undecided. No partial result and no failed route is recorded, so leave its row as it is.
* **More than six hidden sliders as a lower bound**, **a single sphere from a built device with one meter**, **stations beyond dimension four** and **a dual certificate for (2,3,4)** were also tried. Nothing from these attempts is on file, and that says nothing about whether the routes work.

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
