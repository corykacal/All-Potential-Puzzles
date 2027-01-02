# One bag of parts

Three printed shapes, a tile, a bar and a cube, are enough to build every puzzle of plates and rods.

Unfinished. The design and a program check are complete. The [Lean file](../../proofs/PartsBag.lean)
so far has the definitions and the cubes of every solid. Still missing are the proof that the rack
plays by its rules, the count of the copies and the order of assembly.

## The parts

| Shape | Cubes | Size | Used for |
| --- | --- | --- | --- |
| tile | 15 | 5 wide, 4 high, 1 thick, with a hole of five cubes | walls and plates |
| bar | 3 | 3 in a row | rails and rods |
| cube | 1 | 1 | knobs on the rods, handles |

The hole has two cubes in the lower row and three cubes in the upper row:

```text
# # # # #
# . . . #
# . . # #
# # # # #
```

## The rack

Take N pieces and M rules with at most three letters each. The rack has N + 1 walls. Each wall is a
row of M tiles, one for each rule. Two layers are free between neighboring walls, and plate i slides
in them: in the first layer for the position false, in the second for the position true. A plate is
also a row of M tiles. Four straight rails of bars hold the walls together, and nothing else closes
the rack.

Rod r runs through hole r of all walls and plates. It is a row of N + 1 bars with three cubes around
it at each end. The ends do not fit through a hole, so the rod cannot move lengthwise. It can only
shift sideways in the hole. The core of the rod has exactly five places there, and they form one path:

```text
. 2 4
1 3 5
```

Each letter of a rule is one more cube on the rod, on the left, right or upper side. It sits in the
layer where the plate of its piece is when the letter is wrong. In that layer the cube has to fit in
the hole too. So a wrong letter closes some of the five places:

| Side of the cube | Places that stay open when its letter is wrong |
| --- | --- |
| left | 3, 4 and 5 |
| right | 1 and 2 |
| above | 1, 3 and 5, and of these only 1 and 3 |

