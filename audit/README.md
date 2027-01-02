# Claim audit, January 1, 2027

This is a check of the 949 rows that `research/families.csv` held on that date. Every row had a first look. The second look covers only part of the catalog.

- **First look:** all 949 rows in `batches/`. 939 confirmed, 4 weaker, 6 unresolved, none broken.
- **Second look at hand-checked rows:** 143 rows in `second/`. 138 confirmed, 5 weaker. The `foundations` and `panels` groups had no second look.
- **Lean 4.12.0:** all 122 files compile with no `sorry`, using only `propext`, `Quot.sound` and `Classical.choice`.
- **Lean and the notes:** [every Lean file and where it stops](lean_coverage.md), with [one verdict for each file](lean_audit.md).
- **Python:** all 271 `lab/test_*.py` files pass. The JavaScript tests and the root `test_model.py` were not run.

Many proof rows still rest on one reader's hand derivation. These are model checks and say nothing about printed parts.

## Corrections

The notes and the catalog now carry these corrections. The table keeps the reason for each.

| Claim | Where | What was wrong and what changed |
|---|---|---|
| `convex_words`, `convex_network` | `research/gates/convex_words.md`, "One witness" step 1, "Reduction to the convex table", and the network section | The theorem stands after a repair. As written, the rail can slide into the strip while the handles are outside the opening. First trim each piece to its marked rail span, using chords at levels strictly inside the edge (at a tip, chords to the fixed tip setting). Notes that reuse this deformation were not checked for the same step. Scripts: `evidence/convex_words.py`, `evidence/convex_network.py`. |
| `cover_count` | `research/universal/topological_computation.md`, third table row and the `B=1` upper bound | False for `B=1` in general. K4 with H=3 and q=2 has no exact two-sheet cover, and neither does K3 with H=4 and q=3. Script: `evidence/cover_count.py`. |
| `seventh_census` | `research/spaces/order_seven.md`, `research/spaces/seven_bounds.md` | The case (s,v,g)=(7,9,1), with (v,e,f)=(9,34,25), is missing. One checker's enumeration ruled it out, so the minima 9, 33 and 25 should survive. That enumeration was not saved, so the notes leave equality at 25 triangles open. Script for the omission: `evidence/seventh_census.py`. |
| `smooth_pair` | `research/universal/smooth_dial.md:69` and its catalog row | Say that the readings must lift continuously. |
| `cone_endpoints` | its catalog row | The limit calls open what `research/departure/bridge_tip.md:3-11` settles. |
| `height_fibers` | its catalog row | Add "in three-space", as the note already says. |
| `universal_interfaces` | its catalog row | Add "latched road choices", as the note already says. |
| `double_plane` | its catalog row | Drop "candidate". The search finds nothing at 18 or fewer triangles and one complex at 19 (`evidence/double_plane.py`, 16 seconds). The published 18 (arXiv 1501.01173, Example 1) credits a manuscript that could not be opened. |

The last column for `smooth_pair`, `cone_endpoints`, `height_fibers` and `universal_interfaces` comes from a single checker each.

## Left unresolved

`orbit_prior`, `return_prior` and `flat_prior` are statements about earlier papers that were not opened. No flaw was found in them.

The first look also left `compact_probe`, `bridge_atlas` and `bridge_decide` open. The second look derived and confirmed all three, by one checker whose last computation is not complete.
