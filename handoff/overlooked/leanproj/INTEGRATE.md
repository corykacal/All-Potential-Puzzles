# Build and check all proofs with one command

**Finished.** `lake build` compiles `Puzzle.lean` and every file in `proofs/`, those without an `import` line included. `lab/axioms.py` then lists the axioms under every main theorem that `index/lean.csv` names.

On January 2, 2027 both ran on main at ab5f3d7 together with the thirteen Lean files of this folder. The first build took 8 minutes with three threads. The report covers 669 theorems in 215 files and shows nothing beyond `propext`, `Quot.sound` and `Classical.choice`. It is saved as `../raw/lean/axioms_all.txt`.

| File | Place |
|---|---|
| `lakefile.lean`, `lean-toolchain`, `lake-manifest.json` | top of the repository |
| `lab/axioms.py`, `lab/test_axioms.py` | `lab/` |
| `guides/check_the_proofs.md` | `guides/`, with ten statements to read |
| `../merged.patch` | ten missing lines in the list `DEPS` of `lab/check_station.py`, without which that checker fails on `PuzzleLimits` and others, and a link in `INDEX.md` |
| `plate_files_in_lean.md` | Report: Lean accepts the seven plate files of commit 9cf3b91. It was written before they were merged. |

A new file that joins other files without an `import` line needs a line in `lakefile.lean` and the same line in `DEPS`. `lab/test_axioms.py` notices when the two lists differ. One file alone cannot be built by name with `lake build NAME`.

**Next step.** Run `lake build` and `lab/axioms.py` on every push, for example as a GitHub action.
