# Turning parts and clearance: answers and unfinished work on eleven open questions

This folder takes up eleven rows of [the open questions](../../../research/open_questions.md). Ten have results and one has none. **Nothing here is filed in the index yet, and no written proof here has passed a full second reading.** The folders `research/`, `proofs/` and `lab/` mirror the places the files are meant for, so links in the notes work once they are filed. `index_rows/` holds ready text for the index, except for the items that only have a folder in `partial/`. `partial/` holds unfinished work and raw output.

| Mark | Means |
|---|---|
| Lean-accepted | The file was rerun with Lean 4.12.0. No `sorry`, standard axioms only |
| Written | A complete proof on paper without a second reading |
| Computed | True for the cases that were run |
| Draft | An argument with a named gap |
| Unchecked | Nobody has tested it |

`BarTilt.lean` imports `OneBody.lean`. `StepCells.lean` and `CrossbarTriangleSmooth.lean` import `GridMotion.lean`, and the last one also imports `CrossbarTriangle.lean`. All seven Lean files were accepted on 2 January 2027. The tests of the six programs that have one passed the same day. No physical print was made for any item.

## Finished enough to file

### Do whole steps keep loops for cube solids? Yes, when parts only slide
- **Lean-accepted:** an arrangement is legal exactly when all whole corners of its cell are legal. Routes that deform into each other differ only by triangles (two groups on one axis) and squares (two axes). [`StepCells.lean`](proofs/StepCells.lean)
- **Written:** the space of positions is exactly the complex of whole steps, for hooked solids too. Play r keeps its shape while (n + 1) r is below one cell for n moving parts, and that bound is sharp. [`whole_step_loops.md`](research/universal/whole_step_loops.md)
- **Computed:** about 100 small random puzzles agree with an independent count.
- **Next:** second reading, then file with `index_rows/loops-cubes.md`. See also `partial/loops-second` for single pieces.

### When does clearance change a puzzle?
- **Lean-accepted:** opening directions for blocks and cubes, and equal contact patterns with and without gaps. [`ClearanceInterval.lean`](proofs/ClearanceInterval.lean)
- **Written:** for flat-faced parts the shape can change only at a clearance where contact pushes balance. That is a linear program. The literal statement in the open question is false for flat faces. [`clearance_critical.md`](research/universal/clearance_critical.md)
- **Computed:** the Sliders kit has no critical gap between 0 and 18/7 mm (2.57 mm) for sliding. It is printed at 0.5 mm.
- **Partly read a second time.** No theorem fell, but eight errors or gaps with repairs are listed in `partial/clearance-second/NOTES.md`. The main one is the wrong triangulation in Theorem 7, part 3.
- **Next:** put those repairs into the note, then file with `index_rows/clearance-change.md`.

### How loose may crossed bars be?
- **Lean-accepted:** the tilt inequalities and the final statement that no closed place is passed. [`BarTilt.lean`](proofs/BarTilt.lean)
- **Written:** the step from solid bars to these inequalities, and a safe limit of 2.25 mm for Flush with a turning lid. **Computed:** a passing motion near 2.34 mm. [`crossbar_tilt.md`](research/universal/crossbar_tilt.md)
- **Engineering arithmetic, not a test:** the worst curled wall of Flush in PLA gives 1 to 2 mm under 100 N, which uses up the margin.
- **Next:** second reading, above all of the lever A in Theorem 2. Close the interval from 2.25 to 2.34 mm. `lab/tolerance.py` assumes too little air above the bars, see `partial/crossbar-looseness/NOTES.md`.

### Hidden information with loose parts
- **Lean-accepted:** the player's record of pushes and stops is equal for two secrets until a room is entered where they differ, with play and turning. Every finite puzzle with a hidden state, reversible commands and yes or no answers can be asked this way. [`HiddenLoose.lean`](proofs/HiddenLoose.lean)
- **Written:** the solid box with one visible ball, and the example with three doors. [`hidden_loose.md`](research/universal/hidden_loose.md)
- **Draft:** the claim that the older box leaks once its guides are loose. The second reading found that its sliders could turn.
- **Partly read a second time.** No leak was found in the new box. Eight wording errors or gaps are in `partial/hidden-reader/NOTES.md`. The main one: "entered" must also cover refused pushes.
- **Next:** make those repairs and finish the second reading of the solid box. The size can reach n! hidden places for n hidden states.

### Can one relief lock three crossing families in a closed triangle? Yes, in a changed design
- **Lean-accepted:** the fit for every choice of mazes, and assembly when loose fingers go in last. [`CrossbarTriangle.lean`](proofs/CrossbarTriangle.lean), [`CrossbarTriangleSmooth.lean`](proofs/CrossbarTriangleSmooth.lean)
- **Written:** with fixed fingers some mazes cannot be assembled. A gap below a quarter cube is safe when parts only slide. [`crossbar_triangle.md`](research/universal/crossbar_triangle.md)
- **Computed:** Snug as drawn falls into pieces for mazes with loops, its published example included. See `partial/snug-second`.
- **Next:** tilt. A plate can lean out with much less play than the sliding bound allows.

## Partial work

Each folder has a `NOTES.md` with statements, proof sketches, failures, files and the next step.

| Question | What stands | Status | Next step |
|---|---|---|---|
| Do half positions stay useless for bitten discs? [`bitten_discs.md`](research/universal/bitten_discs.md), `partial/bitten-discs`, `partial/bitten-second` | Half positions reach nothing more, in no fewer turns, when one click exceeds both m + r and 2r. Elbow Room qualifies. A locked ring of four discs with ten clicks slips through | Combinatorial step Lean-accepted ([`BittenDiscs.lean`](proofs/BittenDiscs.lean)), geometry written. **The loops theorem is a draft with a wrong step** | Repair the loops proof for discs with bites on neighbouring clicks |
| Which flips can a half-turned wheel spoil? `partial/half-wheel`, `partial/half-wheel-second` | Half turns change nothing if one click governs all bars in every gap between clicks. Otherwise the saving has no bound. One added tooth gives Hourglass its 14 moves back but leaves one bar idle | Condition written. Growing family is a proof sketch, computed for small sizes. Hourglass computed. PSPACE-completeness is a draft | Lean for the condition and for the family |
| When does a ring board with shaped doors keep every mix solvable? `partial/ring-doors`, `partial/ring-doors-second`, skeleton [`ring_doors_many.md`](research/puzzles/ring_doors_many.md) | **The pattern in the open question is false in general**, for example on rings of 4 and 6. Exact criterion found. Doors whose edges share no place always have a stuck mix | Counterexamples written. Sufficiency written when each crossing distance is coprime to its ring and the crossings are not adjacent. Otherwise only computed | Prove the remaining cases, first two rings of 12 with crossings 4 apart |
| When does a twisty solid need endless cuts? `partial/twisty-cuts`, [`ball_cuts.py`](lab/ball_cuts.py) | Two caps on perpendicular axes that turn by a third stay finite up to a cap angle of exactly arctan 2 (63.435°) and not beyond. Table of critical angles for other turns | Written for this case, computed for the table. Infinite order in the table is checked in floating point only. The program has no test | Compare with other work on this question, second reading, then Lean |
| Single pieces instead of groups, `partial/loops-second` | Single steps and squares keep the whole shape for rectangular blocks of any size. A U pentomino and a unit square lose a loop | Written for blocks, counterexamples computed, general repair is a draft | Second reading of the block theorem |
| Turning at a safe clearance, `partial/clearance-second` | A 1 by n bar in a square tray gets round at a gap of about 1/(2n + 2), which sliding does not see | Example written. Theorem for limited turns is an untested draft. **One numerical test failed and was not diagnosed** | Test the draft on random tilted contacts |
| A small box for hidden information, `partial/hidden-reader` | A ball swept past n stations might need only polynomially many parts | Idea, unproved | Prove in coordinates that the ball cannot jam at one station |
| Four crossing plates, `partial/snug-second` | Exact condition for assembly. Four plates along x, y and z cannot carry all six tables. A flat stack in four directions should | Condition and limit written, flat stack is a draft | Check the stack with exact polygons |
| Which unbuilt puzzle survives a real print? [`unbuilt_checks_turning.md`](research/puzzles/unbuilt_checks_turning.md), `lab/unbuilt_checks`, `partial/unbuilt-checks` | Overhand passes. About Face needs a finger on each end. Clean Break needs slices that give a little. Gimbal Lock and Two-Step fail. Ten of 15 turning ideas were not checked | Computed. The appeal of these ideas is unknown | Print three Overhand elbows |
| The same for sliding ideas, `lab/unbuilt_sliding`, `partial/unbuilt-sliding` | Locksmith passes in one lane after changes. Ten of the 12 sliding ideas were not checked, and Snug is treated above | Computed, no automatic tests. Verdicts on the other ideas are opinions | Print the one-lane test part in `partial/unbuilt-sliding/stl` |
| Is the crossed bar bound exact with turns? `partial/crossbar-second` | Three programs for the plane and their output, no conclusion. See `partial/raw/crossed_bar_bound_with_turns.md` | **Unchecked, record nothing from it** | Use `crossbar_tilt.md`, which narrows the same question |
| Geometry of one mover on closed surfaces | No result and no files | **Not answered.** The open question stands as it was | Start from the row in the open questions |

Large raw output is compressed (`.gz`). The programs in `partial/` were written for single runs and are run from their own folder.

### Raw files in `partial/raw`

These are unedited copies of leftover scripts, drafts and run output. All of it is **unchecked**. The paths inside are those of the original runs. Use the finished files above where both exist.

| Folder or file | Holds |
|---|---|
| `snug-relief/` | Earlier Lean parts and a first note for `CrossbarTriangle.lean`, two trial scripts |
| `loops-cubes/` | Earlier Lean parts and a first note for `StepCells.lean` |
| `hidden-loose/turn_check.py` | The sampling of turned parts for the three doors |
| `clearance-change/kit.js`, `clearance-second/`, `bitten-discs/`, `snug-second/`, `twisty-cuts/`, `unbuilt-sliding/`, `ring-doors-second/` | First versions of files kept elsewhere in this folder |
| `crossbar-second/plane.py`, `crossed_bar_bound_with_turns.md` | The attempt to break the crossed bar bound with turns: three programs with everything they printed, recovered from the run log. No conclusion was recorded |
| `one_mover_on_closed_surfaces.md` | The notes that were read for this question. Nothing was computed |
| `ring-doors-ff.bin` | A compiled ring door search whose source was not kept |
| `run-output/` | Output of seven runs: wheels (3), About Face (3) and rings through one common place (1) |

**One mover on closed surfaces left no script, draft or computed output.** The run log shows only reading. What the repository already knows is in [`surface_prior.md`](../../../research/departure/surface_prior.md), [`surface_mesh.md`](../../../research/departure/surface_mesh.md) and [`surface_twist.md`](../../../research/departure/surface_twist.md).
