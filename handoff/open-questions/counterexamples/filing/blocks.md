# Which building blocks are needed (draft, results so far)

* The helper trick is right, except for rules that name a piece both in and out. Smallest failure: one plate `a`, rule
  "a is in or a is out". Drop such rules first.
* Plates, blockers, three-way rods and one latch make every puzzle with at least one position. Tested on all puzzles with three positions
  and 1026 random puzzles with four.
* Plates without any rule already make every connected graph on at most five positions except the ring of five (at most six plates).
* For undoable puzzles a latch never helps.
* Two-plate rules with one latch do not make the one-way path 0 -> 1 -> 2.

## State of the proofs

* `FourBlocks.law_useless` and `FourBlocks.condition_needed` in `partial/blocks/FourBlocks.lean` are accepted by Lean without `sorry`. The first says that a latch never helps a puzzle whose moves can be undone. The second is the one-plate example above.
* `FourBlocks.helpers_same`, the helper trick in general, is **not** finished. Lean reports errors in `part_built` and in the step that sets one helper after another. The rest of the file follows from it.
* `free_machine` in `partial/blocks/free_plates.patch` is accepted by Lean, after `UniversalPuzzle.lean`. It is a patch for `proofs/PuzzleLimits.lean`. A connected puzzle whose moves can be undone and whose closed solutions all shrink is a machine of free plates with no rule at all. So blockers and rods are not needed for such puzzles.
* The statement about all four blocks together is only tested. The guess "none of the four can be left out" needs the words "for some puzzle". The last line of the list above was found by a search and has no proof.
