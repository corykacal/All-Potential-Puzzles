# Unfinished work on puzzle motion

**These folders are a backup of work in progress. Nothing here has been filed, and nothing here counts as a result of the library yet.** The index does not list these claims. Statements such as "proved" or "checked" in a note are its author's and still have to be confirmed.

| Folder | Contents |
| --- | --- |
| `bar_groups` | Which loops machines of bars can have |
| `closed_surfaces` | Which closed surfaces puzzles can have |
| `corner_contacts` | Contacts at the ends of tracks, with a correction to the library |
| `curvature_rule_review` | Second reading of [the curvature rule](../../research/universal/curvature_rule.md) |
| `endless_bars` | Bars that never end. `EndlessBars.lean` does not compile yet |
| `every_group_review` | Second reading of [tables for every finite group](../../research/words/every_group.md), with a repaired note |
| `hole_free_lean` | Lean proof on [hidden sliders](../../research/universal/hole_free_bars.md) |
| `idle_loop_lean` | Lean proof that seven of eight settings leave a loop. `DoubleCrossing.lean` does not compile yet |
| `longest_plays` | A bound for [long plays](../../research/bars/long_plays.md) |
| `manifold_bars_review` | Second reading of [bars that form a closed surface](../../research/universal/manifold_bars.md), with a repaired note |
| `many_hands` | Plays in which several parts move at once, with a Lean proof |
| `one_body_solid` | One loose part for shapes of dimension three with a free group of loops |
| `one_handle` | One handle and one hidden dial for each piece, with a Lean proof |
| `planar_part_review` | Second reading of [one plate](../../research/universal/planar_part.md) |
| `riding_pieces` | Hidden pieces that ride on other pieces |
| `separate_worlds` | How many separate pieces straight bars can have, with a Lean proof |
| `shape_from_circuit` | Shapes from a circuit with a hidden checker |
| `solving_rules` | When one steady rule solves every goal, with a Lean proof |
| `symmetric_machines` | Machines as symmetric as their puzzle, with long search output |
| `three_copies` | Three copies keep every loop, with a Lean proof that has no open step left |
| `three_rooms_lean` | Lean proof on three rooms |
| `turning_stops` | Programs on stops that turn |

The first line of each Lean file marks it as unfiled. Remove that line when filing.

Where a folder has an `INTEGRATE.md`, it says where each file belongs and which index entries to add. Links inside the notes are written for those places. `scratch/` holds search programs and their output, with paths from the machine they ran on. Programs in `closed_surfaces/scratch` and `manifold_bars_review/scratch` need the Python package `python-sat`, which is not included.

To finish, take one folder at a time, check it, file its pieces, update the index and delete the folder in the same commit.
