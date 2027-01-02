# Fewest parts: results and partial work

These files take up fourteen questions from the section "Extremal constructions" of [the list of open questions](../../../research/open_questions.md). Most ask how many parts, positions or travel a puzzle needs. **Three questions are answered. Eight more have new bounds or values, and three are still open.** Nothing here is filed yet, and the index does not list it.

Status words: **Lean-accepted** means that Lean 4.12 compiled the file without `sorry` and with only the three standard axioms. **Written** is a proof by hand without a second reading. **Computed** is a finite search or check. **Draft** has a named gap. **Unchecked** was seen once and not repeated. Where a short search found no earlier result, the notes say so. None of this is a claim of priority.

## Answered

| Question | Answer | Status | Files | Next step |
|---|---|---|---|---|
| Do n bars realize every rule on n switches? | Yes, for every n ≥ 2, without hidden bars | Lean-accepted | [note](partial/every_rule_bars.md), [proof](proofs/EveryRuleBars.lean), [checker](lab/test_every_rule_bars.py) | Write the research note the proof cites |
| Can four trades on twelve labels give all twelve ranks? | Yes | Computed, two separate examples | [note](partial/twelve_trades.md), [checker](lab/test_twelve_trades.py) | Write the research note |
| Do 25 triangles force 33 edges at order seven? | Yes, when only edges in triangles are counted | Written, and two separate programs agree | [note](research/spaces/seven_excess.md), [checker](lab/test_seven_patches.py), [index rows](filing/seven_bounds.md) | Second reading, then file |

## New bounds

| Question | What is known now | Status | Files | Next step |
|---|---|---|---|---|
| One travel reading for mergers | No finite merger with at most three holes in a section. In four dimensions k components can merge into one | Written. The list model of the four-dimensional example is Lean-accepted | [note](research/spaces/planar_mergers.md), [proof](proofs/FiniteMerger.lean), [checker](lab/test_planar_mergers.py), [index rows](filing/single_meter.md) | Second reading. Then four holes |
| Hidden bars with at most three places | Three to six switches need exactly 2, 4, 6 and 7. Seven need 8 or 9 | Written lemmas, computed machines and searches | [note](partial/hidden_bars_three_places.md), [machines](lab/hidden_parts_small.py) | Decide seven switches |
| Hidden dials in place of hidden bars | Three, four, five and seven switches need exactly 1, 2, 3 and 4 dials. From four switches on at least half the number of switches | Written bound, computed machines | [note](partial/hidden_dials.md), [machines](lab/hidden_parts_small.py) | Decide eight switches with five parts |
| The best constant for three bars | 3n + 7 places suffice. About √3·n for large n, and 1.5n if stations need only be connected. 1.5n is necessary for machines with one post per pair | Lower bound Lean-accepted. Constructions computed for small n, proofs sketched | [note](partial/three_plates.md), [proof](proofs/PlateCount.lean), [checker](lab/test_three_plates.py) | Write the three constructions in full |
| Travel for "at least one of k" | f(k) ≥ 2k + 2 for k ≥ 7, given the computed value f(7) = 16 | Written | [note](partial/off_positions.md) | Lean for the bound |
| Explicit hard menus | Bit reversal and similar lists are cheap. Three kinds of argument cannot work | Written and computed | [note](research/spaces/rearranged_dial.md), [what is left](partial/hard_menus.md), [checker](lab/test_rearranged_dial.py), [index rows](filing/cube_dial.md) | Second reading |
| Three bars with stations chosen for each puzzle | Exchanging moves helps for one family of puzzles | Computed on small cases, no proof yet | [note](partial/three_bars_with_exchanges.md), [checker](lab/test_swap_bars.py) | Write the proof |
| Rules without idle loops | 101 of 633,852 kinds of rules on five switches have walls that cross and touch | Computed once, unchecked | [note](partial/hidden_loops_census.md) | Find a hidden part for each of the 101 |

## Partial work

These pieces stopped in the middle. Each note names the gap and the next step.

| Piece | State | Where |
|---|---|---|
| Hidden bars with three places: k + O(√k) suffice | Draft. The rules pass a check for 4 and 9 switches, the full machine is not built | [note](partial/hidden_bars_three_places.md) |
| Off positions: is the limit of f(k)/k equal to 2? | Draft | [note](partial/off_positions.md) |
| Eight bars with 18 off positions | Search tree built through six bars, not finished. Ten studs for seven bars not touched | [note](partial/off_positions.md) |
| Every rule with tracks of about 2^(n/2) | Draft. The Lean file stops at line 341 | [note](partial/every_rule_bars.md), `raw/two_fit/lean/EveryRuleTeams.lean` |
| Six switches need four dials | Draft. A discrete version of one step is missing | [note](partial/hidden_dials.md) |
| Three bars for every puzzle with fewer than n places | Draft. One example with 8 states passed | [note](partial/three_bars_with_exchanges.md) |
| General lower bound for three bars, 1.2534n | Sketch, unchecked | [note](partial/three_plates.md) |
| Pointed cost two and unpointed cost four | Open. Two lemmas, searches without an example, one failed recipe | [note](partial/forks.md) |
| Cost of odd torsion, 1.68 in place of 1.41 | Draft claims, not tested | [note](partial/odd_torsion.md) |
| Thirteen and fifteen labels | Best found 14 of 15 ranks and 19 of 22 | [note](partial/twelve_trades.md) |
| Order seven with ten or more vertices | Search partly done | [note](partial/order_seven_more.md) |
| Fewest loose movers in dimension three | Not worked on here | none |

## Failed attempts worth knowing

* Hidden dials do not obey 2k ≤ 3m from six switches on. Four dials serve seven switches.
* Hidden bars with three places do not follow 2k − 4. Seven serve six switches.
* Counting walls cannot improve the lower bound for three bars that exchange moves.
* Spectral bounds on comparison matrices, and arguments from inclusions alone, say nothing about explicit hard menus.
* Finite index and finitely many double cosets do not give a finite merger in flat sections with at most three holes.

## Folders

| Place | Holds |
|---|---|
| `research/`, `proofs/`, `lab/` | Files in the form they should have in the library. Their links assume the library's own folders |
| `partial/` | Notes on answers without a research note yet and on unfinished work |
| `filing/` | Index rows and corrections to existing notes, ready to paste |
| `raw/` | Search programs, their output and working notes, as they were. Names ending in `_b` are a second attempt at the same question. `raw/notes/` holds the working notes, which the files above replace where they differ |

Run a check from the root of the repository, for example

~~~console
PYTHONPATH=lab python -B handoff/open-questions/fewest-parts/lab/test_twelve_trades.py
~~~

All eight programs listed here passed, each in under a minute. `test_swap_bars.py` and some raw programs need numpy, and the searches need python-sat or OR-Tools. The Lean files need `PairGates` from `proofs/` and no library.
