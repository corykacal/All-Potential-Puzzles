# Results waiting to be filed

These folders hold theorems about bars, mazes, loose bodies and forced edits. Each result already has an entry in the [index](../../INDEX.md), which gives its exact statement, its status and its limits. This page only says what each folder contains.

```
python -B lab/index.py --kind theorem bars       look up results by word
python -B lab/index.py --show one_body           one whole entry
```

| Folder | Holds |
| --- | --- |
| `lean_mazes/` | Lean proofs that one maze with three bars plays every finite graph and that the third bar needs three positions |
| `lean_gates/` | Lean proofs about the rule "at least one is on" built from pairs of bars |
| `lean_audit/` | Lean proofs of fifteen earlier written theorems, with [the files each one needs](lean_audit/INTEGRATE.md) and [what Lean does not cover yet](lean_audit/GAPS.md) |
| `o_night/` | Lean proofs of the largest forced edit in Night Line |
| `pair_gates/` | Notes on hidden bars, the idle loop, the smallest three-bar lock and hard three-position puzzles |
| `weave_board/` | Notes on boards made of missing moves and the law of bars and travel |
| `hole_free/` | Notes on three flat mazes in one piece, knots and the smallest cube with a loop |
| `o_movers/` | The proof that one loose body can hold any finite shape of dimension two |
| `three_mazes/`, `o_powers/` | Programs without a note |
| `shared/` | Seed programs used by several folders |
| `scratch/` | Unfinished drafts and searches. Nothing there is a result |

Lean results use only the standard axioms and no `sorry`. Nothing here has been printed or built.

## Filing a folder

Notes go to `research/<area>/`, programs to `lab/` and Lean files to `proofs/`. Follow the order in the folder's `INTEGRATE.md` where it has one. Point the index entries at the new paths, run `python -B lab/index.py --relink` and `python -B lab/index.py --check`, and delete the folder in the same commit. Unfinished pieces are listed in the [open questions](../../research/open_questions.md).
