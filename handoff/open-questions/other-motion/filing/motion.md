# Filing for the common language, and corrections to the other rows

## index/lean.csv

Motion,Mech.is_iff Puzzle.play_iff Match.of_steps Alike.trans Mech.Small.twins,"The common language for all kinds of motion: a mechanism is states, steps and what is seen; two are alike when the same plays with the same number of visible changes can be made on both, now and later; it plays a puzzle exactly when it is alike to the puzzle itself; a mechanism that is like a finite one cannot have endlessly many states that play differently",,M limit

## research/open_questions.md

| [One theorem for all kinds of motion](motion/soft_parts.md) | Draft idea: a mechanism plays like the box with one latch exactly when it is like a finite one (`Mech.Small` in Motion.lean). If each step can also be taken back, no latch is needed (`soft_parts_bridge`, written). | (M limit) Take the states of the finite mechanism as positions, use `every_puzzle` and `free_box` of OneLatch.lean, then count only changes that are seen. |
| [Plates and rods for a flexagon](motion/flexagons.md) | 2t plates and at most 2t - 2 rods play the tree of t triangles (computed for random trees with t up to 6). | (M bound) Prove the list of rules for every tree. |

## Corrections to make while the other rows are entered

These are slips of form in the rows of the other files here. With them corrected, a trial in a copy of the repository passed `python -B lab/index.py --check`. Without them the check stops.

- `ball.md`: under `one_ball` write `needs: Motion` with a capital M.
- `knob.md`: the four status lines are `lean`, without the letters in brackets. The letters already stand under `for`.
- `hinges.md`: the status of `hinges_add_nothing` is `written`. Move the words about what Lean has to `limits`.
- `return_point_memory` stands in `knob.md` and `magnets.md`, and `tilt_automata` in `ball.md` and `tilttable.md`. Enter each once, with both notes under `where`.
- `clock.md`, `friction.md`, `oneuse.md`, `oneway.md` and `springs.md` have a sentence under `index/known.md` that says which existing entries get one more note under `where`. Do that and don't copy the sentence.
- `gravity.md`: a line of everyday words has to name entries and not a note. Use `one_ball one_weight two_jugs one_knob one_lever train_puzzles`.
- `hinges.md` and `knob.md` explain words under `index/plain_words.md`. They are not search lines. Leave them in the notes.
- Lines that begin with "add" under `index/plain_words.md` extend a line that exists.
