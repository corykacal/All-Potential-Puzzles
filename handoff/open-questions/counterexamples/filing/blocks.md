# Which building blocks are needed (draft, results so far)

* The helper trick is right, except for rules that name a piece both in and out. Smallest failure: one plate `a`, rule
  "a is in or a is out". Drop such rules first.
* Plates, blockers, three-way rods and one latch make every puzzle with at least one position. Tested on all puzzles with three positions
  and 1026 random puzzles with four.
* Plates without any rule already make every connected graph on at most five positions except the ring of five (at most six plates).
* For undoable puzzles a latch never helps.
* Two-plate rules with one latch do not make the one-way path 0 -> 1 -> 2.
