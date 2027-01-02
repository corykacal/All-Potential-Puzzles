# Handoff: turn any set of parts into a puzzle map

The files are laid out with their places in the repository. Read [lab/parts_map/README.md](lab/parts_map/README.md) first. It says how to run the programs, what was tested, and lists the **partial work** with the next step for each item.

| Here | Goes to |
|---|---|
| `lab/parts_map/` | the same place |
| `proofs/PartsMap.lean`, `proofs/BoxPuzzleCheck.lean` | `proofs/`. Both accepted by Lean 4.12.0. The second imports `GridMotion` |
| `research/universal/parts_to_map.md`, `parts_to_map_limits.md` | the same place. Proofs written, no second reading |
| `research/universal/certified_turns.md`, `flat_turns_map.md` | the same place. Drafts |
| `research/background/parts_to_map_prior.md` | the same place. Earlier work, with what was read of each source |
| `index_rows/theorems_*.md` | `index/theorems.md` |
| `index_rows/known_*.md` | `index/known.md` |
| `index_rows/dead_ends_parts_to_map.md` | `index/dead_ends.md` |
| `index_rows/lean_*.csv` | `index/lean.csv` |
| `lit_shared/` | `lab/parts_map/tools/` or leave out. Converter and level counter for published puzzles, reading notes, and the check of the tilt bound. Correct the link in `certified_turns.md` if it moves |
| `partial/` | `lab/parts_map/partial/`. Raw scripts, inputs, logs and generated Lean files |

The notes also need links in `research/README.md`.
