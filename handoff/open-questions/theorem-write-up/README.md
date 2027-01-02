# The universal theorem, step by step

`research/universal/universal_theorem.md` is the exact write-up of the universal theorem for puzzles. It has the statement to be proved, what is proved today, all definitions, every step with its status and file, the open gaps in the order to close them, the limits, what comes from earlier papers, and how to check the proofs.

## Files

| File | Status |
| --- | --- |
| `research/universal/universal_theorem.md` | Every link and theorem name in it was checked against the files |
| `proofs/JoinedBoxes.lean` | Accepted by Lean 4.12.0 with standard axioms. Joins the theorems on solid boxes, so that `box_iff_undoable`, `every_box` and `circuit_box` have no open hypotheses |
| `proofs/UniversalTarget.lean` | Accepted by Lean 4.12.0 with standard axioms. States the target as two definitions. The target itself is not proved |
| `filing/lean_rows.csv` | Two rows for `index/lean.csv` |
| `filing/links.md` | Three links to the note |
| `filing/check_station.md` | Entries for the table `DEPS` in `lab/check_station.py`. Tested on a copy of the library: all files named there pass |
| `filing/mismatches.md` | Sentences in the notes and the index that say more than the proofs |
| `working/audit/` | Notes of the comparison, file by file. Working notes, not for the library |

File the two proofs and the note together with SmallLatch, SolidLoops, BuildingBlocks, RodKinds, RodKindsAll, SmallestRatchet, OneTimeParts, GoalDoor, LongSolutions, EndlessParts, BlindLatch and the notes `smooth_loops.md` and `in_progress.md`, because the note links to them.

## Partial work

Section 7 of the note lists all unfinished work on the theorem, sorted into accepted by Lean, written, started, and computed or only an idea. The largest gaps, in order:

1. One small list of rules with one latch and exact solutions. Written proof, no second reading, nothing in Lean.
2. From this list to solid blocks, with the one-way plate. Open. Lean has the case without one-way moves.
3. The latch as a falling part inside the box. Lean has all but the shapes of the chamber.
4. Continuous sliding with exact solutions. Written.
5. Parts that turn. Two written proofs, no second reading, and gaps that are far too small to print.
