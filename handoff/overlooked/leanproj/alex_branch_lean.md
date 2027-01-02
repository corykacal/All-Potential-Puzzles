# The seven plate files on the branch `t3/abstract-to-physical-bridge`

**Lean 4.12.0 accepts all seven files, exactly as they stand in commit 9cf3b91.** No file has a `sorry`, an added axiom or `native_decide`. Every theorem, helpers included, rests only on `propext`, `Quot.sound` and `Classical.choice`.

| File | Result | Time | Memory | Theorems in the source | Main theorems (row of `index/lean.csv` on the branch) | Imports |
|---|---|---|---|---|---|---|
| SlidingPlates | accepted | 0.7 s | 204 MB | 25 | `sliding_iff`, `Cubes.choice_on_face` | GridMotion, PlatesOnRods |
| PlateHomotopy | accepted | 1.4 s | 221 MB | 65 | `plate_equivalence`, `stop_fixed`, `fiber_contracts` | SlidingPlates |
| PlatePaths | accepted | 0.8 s | 200 MB | 34 | `read_path`, `every_class`, `path_classes`, `loop_contracts` | PlateHomotopy |
| PlateReverse | accepted | 1.6 s | 214 MB | 13 | `reversal`, `same_shapes`, `must_read_true`, `other_assembly` | PlatesOnRods |
| PlateTurns | accepted | 1.7 s | 628 MB | 19 | `slot_lock`, `end_patch`, `stop_blocks_roll`, `arm_lane`, `unroll`, `unrolled` | OneBody |
| PlateTilt | accepted | 2.1 s | 627 MB | 11 | `start`, `finish`, `footprint`, `chamber`, `left_arm`, `right_arm`, `common_gap` | PlateTurns |
| PlateMargin | accepted | 1.1 s | 616 MB | 8 | `near_row`, `tab_row`, `Frame.interior`, `side_column`, `vertical_band`, `separated_probes` | PlateTurns |

The times are for one file once its imports are compiled. The imports that are already on `main` took 11 s (GridMotion), 26 s (PlatesOnRods) and 21 s (OneBody). The branch does not change them.

All 32 names exist and are theorems. `PlateTilt.start` and `PlateTilt.finish` do not even need `Classical.choice`.

## How it was checked

1. Each file was taken from the commit and compiled with `lean -j1 FILE -R FOLDER -o FILE.olean`, imports first. All exit codes were 0, with no warning.
2. The text was searched for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `extern` and `implemented_by`. None occurs.
3. A short Lean program loaded the seven compiled files, listed the axioms they declare (none) and collected the axioms under every theorem they contain.

With `lakefile.lean` in place, `lake build` finds these files by itself, because all of them use `import`.

## What this does not say

- The statements were not compared with the notes line by line.
- `PlateTurns`, `PlateTilt` and `PlateMargin` prove inequalities about numbers. That the inequalities describe the real solids, and the deformations built on them, are written arguments in `research/universal/plate_turns.md` and `plate_turn_bounds.md`. The files say so themselves, and the branch marks `plate_turns`, `plate_turn_gaps` and `plate_turn_bound` as `written`.
- `SlidingPlates`, `PlateHomotopy` and `PlatePaths` are about solids that slide without turning and without gaps. Here the whole statement is in Lean, and the branch marks `plate_equivalence` as `lean`. That label is right as far as the compiler goes.

The branch merges into `main` (7311f26) without a conflict.
