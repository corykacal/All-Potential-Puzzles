# Unfinished work on puzzle motion

**These folders are a backup of work in progress. Nothing here has been filed, and nothing here counts as a result of the library yet.** The index does not list these claims. Statements such as "proved" or "checked" in a note are its author's and still have to be confirmed.

| Folder | Contents |
| --- | --- |
| `bar_groups` | Which loops machines of bars can have |
| `closed_surfaces` | Searches for closed surfaces, without a note |
| `corner_contacts` | Contacts at the ends of tracks, with a correction to the library |
| `curvature_rule_review` | Second reading of [the curvature rule](../../research/universal/curvature_rule.md), program only |
| `every_group_review` | Second reading of [tables for every finite group](../../research/words/every_group.md), with a repaired note |
| `hole_free_lean` | Lean proof on [hidden sliders](../../research/universal/hole_free_bars.md) |
| `idle_loop_lean` | Lean proof that seven of eight settings leave a loop |
| `longest_plays` | A bound for [long plays](../../research/bars/long_plays.md) |
| `manifold_bars_review` | Second reading of [bars that form a closed surface](../../research/universal/manifold_bars.md), with a repaired note |
| `planar_part_review` | Second reading of [one plate](../../research/universal/planar_part.md), a draft |
| `riding_pieces` | Hidden pieces that ride on other pieces |
| `shape_from_circuit` | Shapes from a circuit with a hidden checker |
| `three_copies` | Lean proof with one step still open (`sorry`) |
| `three_rooms_lean` | Lean proof on three rooms |

The first line of each Lean file marks it as unfiled. Remove that line when filing.

Where a folder has an `INTEGRATE.md`, it says where each file belongs and which index entries to add. Links inside the notes are written for those places. `scratch/` holds search programs and their output, with paths from the machine they ran on. Programs in `closed_surfaces/scratch` and `manifold_bars_review/scratch` need the Python package `python-sat`, which is not included.

To finish, take one folder at a time, check it, file its pieces, update the index and delete the folder in the same commit.
