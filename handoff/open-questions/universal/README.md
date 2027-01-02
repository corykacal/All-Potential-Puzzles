# Open questions behind the universal theorem

**This folder holds work on nine questions from the section "Universal theorem" of [the list of open questions](../../../research/open_questions.md). Six are answered, two of them by earlier work in this library that got a second look here. Three are partly done. Nothing here is filed yet, and the index does not list it.**

`research/`, `proofs/` and `lab/` mirror the places the files are meant for. `filing/` has ready entries for the index, with exact corrections to existing notes. `partial/` holds fragments and searches without a note. `output/` holds what the programs printed.

## What the status words mean here

| Word | Meaning |
| --- | --- |
| Lean | Lean 4.12.0 accepts the whole file without `sorry`. The main theorems rest only on `propext`, `Quot.sound` and `Classical.choice` |
| written | A complete written proof that nobody has read a second time |
| second reading | An independent check of a proof that was already in the library |
| draft | Statements with an outline. Treat them as conjectures |
| computed | A finite search. It says nothing beyond its range |
| unchecked | Saved as it was, without an explanation or a test |

Where a search for earlier work was made, a note says "no earlier result found". That is no claim that a result is new.

## Results

| Question | Outcome | Status | Files |
| --- | --- | --- | --- |
| Everything at once, compact machine | One closed box of loose solid blocks plays any reversible puzzle with exactly its solutions, move counts and loops. If every picture of n bits is a position and a circuit of g gates tells the moves, at most 64n + 10g + 57 blocks are enough. If only some pictures are positions, 94n + 10g + 117 are enough | Lean, for sliding by whole cells. Loops are those of the graph of positions and moves | `proofs/CompactAll.lean` |
| Loops from a circuit alone | The machine with three copies keeps solutions and loops, where two independent moves may be swapped. It has 54n + 24g + 15 hidden pieces | Lean. This closes the step left open in `handoff/puzzle-motion-3/three_copies` | `proofs/ThreeCopies.lean` |
| Everything at once, four and six movers | The constructions are sound after four changes of wording and three added sentences. They rest on the hardware theorem, whose solid layout has had one reading | second reading | `research/universal/one_machine_review.md` |
| How many travel meters a dimension needs | 2n + 5 meters are enough in dimension n. The library had 2(n + 1)(n − 1) + 5. With the known lower bound of about (n − 7)/2 the true number grows linearly. The factor between 1/2 and 2 is open | written. The finite part is in Lean | `research/universal/meter_count.md`, `proofs/MeterCount.lean`, `lab/meter_count.py` |
| Few bodies or a compact machine | For one explicit rule with 7n/2 gates, m loose bodies need at least 2^(n/(24m) − 4) triangular faces, while n/2 loose cubes with O(n) faces serve it. This needs no assumption such as P ≠ PSPACE | written. The discrete part is in Lean, with one published bound as a named hypothesis | `research/universal/few_bodies.md`, `proofs/FewBodies.lean`, `lab/few_bodies.py` |
| Which manifolds do free bodies read? | With exact reset, exactly the closed manifolds with trivial tangent bundle, by smooth readings. 6n ≥ 2d + 1 makes n bodies enough. Among spheres only dimensions 1, 2, 3 and 7 are read | written. Explicit frames and two generating screws are in Lean | `research/universal/body_readings.md`, `research/universal/manifolds_converse.md`, `proofs/SphereFrames.lean`, `lab/body_readings.py` |
| Hidden starts | No theorem of the note is wrong. Eight small repairs. The index sentence "reduces to whole fibers" is false for one known start | second reading. The core is in Lean | `research/universal/hidden_start_games_review.md`, `proofs/HiddenStarts.lean`, `lab/hidden_starts.py` |
| Hidden starts, follow-up | Two commands that never join states already make the question EXPTIME-complete, three if one command always leads home. A way home of k moves forces a time exponent of about k/8 | written | `research/universal/hidden_starts_limits.md` |
| Tracking fibers | All six theorems are right. Three side statements are wrong as worded and two index entries claim too much. Repairs are given | second reading. Finite and algebraic steps are in Lean | `research/universal/tracking_fibers_review.md`, `proofs/FiberTracking.lean` |
| Exact travel | The theorems hold after repairs to the window lemma. The header and section 8 are out of date | second reading. Least travel equals letter price times shortest word length is in Lean for finite lists of moves | `research/universal/exact_travel_review.md`, `proofs/ExactTravel.lean`, `lab/exact_travel_check.py` |
| A hidden piece carried by a switch | Answered in `handoff/puzzle-motion-3/riding_pieces`. The counts hold. Four corrections are given, among them a wrong example | second reading. Both counts are in Lean for every k | `research/bars/riding_pieces_review.md`, `proofs/RidingPieces.lean`, `proofs/HiddenRiders.lean` |

Two warnings. The theorems on manifolds use two published theorems that were read only in a paraphrase, and two facts are quoted from memory. The bound for few bodies uses a theorem of Basu, Pollack and Roy of which only the statement was read, also in a paraphrase. Compare all of them with the sources before filing.

## Partial work

| Topic | What is there | Missing | Next step |
| --- | --- | --- | --- |
| Four movers in Lean | `proofs/FourMovers.lean` is accepted by Lean. `four_movers` gives the exact solution set for every complex of dimension at most two. `read_off` turns a play into an edge walk that is no longer than the travel | The converse, a play along a given edge walk with travel equal to its length. No note | Finish `partial/four_movers/M.lean`. It belongs at the end of `FourMovers.lean`, fails in `Cut.and` and `Bent.max2` and ends in a `sorry` in `edge_play`. `K1.lean` is an unfinished replacement for `step_close`, and only needed if the stronger statement is wanted |
| Limits of departure | `research/universal/departure_limits_review.md` has all verdicts: correct, two theorems after small repairs. `proofs/DepartureLimits.lean` is accepted by Lean and holds finite steps of the proofs | Reasons for the verdicts. The Lean file mentions a note `departure_limits_movers.md` that was never written | Write out the reasons, then compare with `handoff/open-questions/departure-travel` on the number of movers |
| Median graphs to bars | `lab/median_bars.py` takes a graph, proves that it is not median or prints the bars, contacts and a stud layout. Its tests pass. `proofs/MedianBars.lean` is accepted by Lean: the builder is right, and every tree needs at most two relay bars | The note `research/bars/median_bars.md`. Five results are listed in `filing/median-bars.md` | Write the note from that list |
| Which median graphs need a relay | `partial/raw/relay-bars/proofs/RelayBars.lean` proves that with k directions and no relays a bar machine cannot show a star with more than 2k tips (`no_star`). Lean accepts this theorem and the versions for flat layers (`no_star_flat`, `no_star_thick`), but not the whole file: `star_fits` fails in one step. `lab/relay_bars.py` runs. Computed: with two directions the smallest graph that needs a relay is the star with five tips. Among graphs with up to eight vertices one relay was always enough, though one graph with eight vertices can use one more bar in its place | The theorems on relays that the head of the Lean file announces are not in it. The note it names, `relay_bars_median.md`, does not exist. No tests | Repair `star_fits`, then prove the announced theorems from `Shows.exact` on |
| One body with exact travel prices | `research/universal/one_body_prices.md` is a draft. It claims that one body is enough and four are not needed. `proofs/OneBodyPrices.lean` is accepted by Lean and holds lemmas on the lower half of the room | The proof for the whole room and the theorem on least travel. Theorem A rests on the s-cobordism theorem and is an outline | Finish the Lean bound piece by piece after `roof_step` |
| A hidden slider in place of a wall | The question is answered in [hole_free_bars](../../../research/universal/hole_free_bars.md). `proofs/HiddenSlider.lean` is accepted by Lean and proves a more general slider with any number of places (`dial_plays`). The draft `research/universal/hidden_slider.md` lists further claims. Programs and tests pass | Concrete bars, two posts with one slider, lower bounds | Keep what goes beyond `hole_free_bars.md` and prove items 2 to 4 of the draft |
| What a compact machine cannot keep | `research/universal/compact_limits.md` is a draft with a plan. Computed for the 149 classes of rules on four switches that no list of rules on three switches describes: one hidden piece is enough for 146 of them when its moves are free, and for 28 when they are counted. The table is `partial/compact_limits/one_hidden_piece.txt`. The programs beside it are unchecked | The program `lab/compact_limits.py` and every proof | Prove plan item A, that counted hidden moves break exact lengths |
| Few bodies, upper bounds | `research/universal/few_bodies_upper.md` is a plan with five claims | All proofs | Start with claim 2, one body for every rule with 5V + 30E + 25 tetrahedra |
| Which manifolds cannot be read, search | `partial/reading_limits/search.py` looks for explicit readings by optimisation. In nine runs it found none: three each for the torus with one body, and for the three-sphere and the three-torus with two bodies. This proves nothing. For two bodies [the written proof](research/universal/body_readings.md) says that readings exist. The output is in `partial/raw/runs/reading-limits.txt`. Needs the Python packages `jax` and `numpy` | A note and a conclusion | Use richer families of maps, or use the search only to test [the converse](research/universal/manifolds_converse.md) |
| Fewest hidden sliders | `partial/fewest_sliders` searches small mazes with a SAT solver. Unchecked, needs `python-sat`. The printed tables are in `output/fewest_sliders_*.txt` | A note and a conclusion | Say what the search proves for two and three posts |
| Lower bound for travel meters | Nothing. No program was run on this question and no script, note or output exists. Only the notes `travel_meters.md` and `travel_meters_review.md` were read | Everything | Check the bound n ≤ D + m − 1 in the addendum of `travel_meters_review.md`. Then ask whether one fixed number of meters serves all simply connected complexes |

### Raw files

`partial/raw` holds 112 working files exactly as they were left, sorted by topic, and the folder `runs` with the commands that were run and what they printed. They are unchecked unless a row above says otherwise. Most are earlier stages or pieces of files in `proofs/`, so use those first. Paths inside them point to folders that no longer exist.

| Folder in `partial/raw` | Holds |
| --- | --- |
| `relay-bars` | The Lean file described above, which is nowhere else, and a second copy of the program |
| `everything` | Stages of `CompactAll.lean` and the script that joins them |
| `four-movers` | Stages and pieces of `FourMovers.lean`, with the unfinished ends `K1` and `M` |
| `fewer-priced` | The five parts of `OneBodyPrices.lean` |
| `median-bars` | The parts of `MedianBars.lean` |
| `hidden-slider`, `hidden-starts`, `few-bodies`, `manifolds`, `departure-limits` | Earlier stages of the Lean files on these topics |
| `compact-limits` | The search program and its table in Python's pickle format |
| `exact-travel`, `riders` | Small scripts for the filing sheet and the second reading |
| `runs` | For thirteen topics, the programs and Lean checks of the second round of work with their printed output, failed tries included. Some entries hold programs that were typed in and never stored as files |
| `search-output` | Printed output of four searches: hidden starts (two), layouts for median graphs and hidden sliders |

Nothing was left on upper bounds for few bodies beyond the plan.

Small helpers without explanation are in `partial/scratch` and `partial/riders`. They are unchecked and can be deleted once the rows above are finished.

## Failed attempts

* Counting machines does not separate few bodies from many. It bounds both alike (`counting_for_few_bodies` in `filing/few-bodies.md`).
* A machine in which each move lifts only from some hidden pose loses strategies. It has to lift from every pose (`lift_from_some_pose` in `filing/hidden-starts.md`).
* The Lean file in `handoff/puzzle-motion-3/riding_pieces` stops with errors in Lean 4.12.0. Use the one here.

## How the Lean files were checked

All fifteen files in `proofs/` were run one by one. Files with an `import` line need that file compiled first.

| File | Needs |
| --- | --- |
| CompactAll | UniversalPuzzle, CompactMachine, LoopsKept, ThreeCopies, NoIdleLoops, PlatesOnRods |
| ThreeCopies | CompactMachine, LoopsKept |
| MedianBars | PairGates, CornerContacts from `handoff/puzzle-motion-3/corner_contacts` |
| RidingPieces | PairGates, HiddenThirds, HiddenTeams, OneKey |
| FewBodies | CompactMachine |
| FourMovers | FourSelectors |
| HiddenRiders | HiddenThirds |
| HiddenSlider | StepGraphs |
| DepartureLimits | Departure |
| OneBodyPrices | OneBodyLoops |
| ExactTravel, FiberTracking, HiddenStarts, MeterCount, SphereFrames | nothing |

`NoIdleLoops.lean` has no import line of its own. Put `import UniversalPuzzle` in front of it before compiling.

## Before filing

Entries are ready in `filing/` for exact travel, few bodies, hidden starts and manifolds. They still have to be written for CompactAll, ThreeCopies, FiberTracking, MeterCount, MedianBars, FourMovers and the second readings of one machine, tracking fibers and riding pieces. The row "Departure and hidden starts, second reading" covers four notes, so merge the four outcomes into one row.
