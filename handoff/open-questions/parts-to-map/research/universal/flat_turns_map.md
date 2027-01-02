# The map of flat parts that slide and turn all the way round

**Draft. The statements describe what [flat_turns.py](../../lab/parts_map/flat_turns.py) does. The proofs are sketches and have had no second reading.**

## Method

A position is a list of freedoms: shifts in the plane and angles. Meshed gears share one angle. Every circle of angles is cut into arcs, and a *cell* picks one arc for every angle.

Two convex polygons are apart exactly when an edge line of one has the whole other polygon on its far side. In a cell this condition is a linear expression in shifts and angles up to an error. For a half width W of the arcs the curved terms are at most W²/2 and W³/24 times the lengths involved. For two turning parts W belongs to the difference of their angles. Adding the error gives an *outer* room that holds every real position with this edge. Subtracting it gives an *inner* room in which every position is real.

- Rooms are convex. So rooms with a common position are joined by a straight motion, and a chain of inner rooms is a real motion.
- A real motion always stays in outer rooms. So if no chain of outer rooms joins start and goal, no motion does.
- Arcs are halved where the two maps disagree.
- Round outlines are replaced by polygons inside them, and the inner map adds the difference.
- A cyclic angle joins its two ends. A chain of rooms that comes back one turn later is a loop of the map.

Each claim that a room is empty rests on multipliers of a linear program. They are checked again with an allowance for rounding. A found motion is checked along its whole length by separate arithmetic.

## What was measured

| Puzzle | Exact answer on paper | Bracket found |
|---|---|---|
| Square of side 10 turning in a square room | 14.142135624 | 14.142135382 to 14.142135859 |
| Rectangle 17 × 6 in a room s × (s + 1) | 18.027756377 | 18.027756369 to 18.027756398 |
| Longest rod of width 0.001 round a corner, corridors 30 and 40 | 98.654616351 | 98.654615328 to 98.654617384 |
| The same, width 8 | 82.562351594 | 82.562351507 to 82.562351616 |
| Width 5, corridors 25 and 25 | 60.710678119 | 60.710678064 to 60.710678139 |
| Width 10, corridors 20 and 50 | 74.440058120 | 74.440058019 to 74.440058142 |

Each bracket took 1 to 3 seconds. Run [test_flat_turns.py](../../lab/parts_map/test_flat_turns.py).

## Open

Puzzles of this library were started and are not finished: the flower bed (`lab/engine/roundblock`), the gear maze (`classics/gears`) and the six moons (`lab/engine/moonlock`). See [the handoff](../../lab/parts_map/README.md#partial-work). [flat_turns_axles.cpp](../../lab/parts_map/flat_turns_axles.cpp) floods the positions of parts on fixed axles from tables of open arc pairs. Its theorem is not written and the program is untested.
