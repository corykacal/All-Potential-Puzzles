# First save. The full build and the axiom report are still running.

- lakefile.lean, lean-toolchain, lake-manifest.json: compile Puzzle.lean and proofs/ with `lake build`. Draft.
- lab/axioms.py, lab/test_axioms.py: axioms of every theorem named in index/lean.csv. Draft.
- guides/check_the_proofs.md: how to run it and what to read. Draft, no times yet.
- changes.patch: ten missing entries in DEPS of lab/check_station.py, one test line and one link in INDEX.md. Without them check_station.py fails on PuzzleLimits and other files.
