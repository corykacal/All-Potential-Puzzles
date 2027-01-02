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

Rod r runs through hole r of all walls and plates. It is a row of N + 1 bars with three knobs around
it at each end. The ends do not fit through a hole, so the rod cannot move lengthwise. It can only
shift sideways in the hole, where its core has exactly five places.

Each letter of the rule is one more knob on the rod, on the left, on the right or above. It sits in
the layer where the plate of its piece is when the letter is wrong. In that layer core and knob
have to fit in the hole together. So a wrong letter leaves only some of the five places:

| Side of the knob | Places that are left when its letter is wrong |
| --- | --- |
| left | lower right, upper middle, upper right |
| right | lower left, upper left, upper middle |
| above | lower left, lower right |

With all three letters wrong no place is left. In every other case the places that are left are
connected. So the rod blocks exactly the forbidden positions and never gets stuck.

The tiles, the walls and the plates are the same for all puzzles of the same size. Only the knobs on
the rods know the rules.

## Why not the earlier box

The solids of [the closed box](../../proofs/PlatesOnRods.lean) also split into modules, one for each
pair of a plate and a rod. Their chambers get longer and lower from plate to plate, so the number of
module shapes grows with the number of pieces. Over all rules with one to three letters and for up to
four rules, [the program](../../lab/parts_bag.py) finds 24 plate modules for three pieces, 32 for
four and 40 for five. The rods have 5, 7 and 11 module shapes for one, two and four rules, and the
walls have up to 26. The rack repeats one chamber instead.

## Checks

[The program](../../lab/parts_bag.py) builds the rack from copies of the three shapes. It confirms
that the copies never overlap and that every solid is joined through full faces. Then it pushes all
groups of parts in all directions, from all arrangements that it can reach, and compares the result
with the rules. This was done for all 78 rules on three pieces, all 248 rules on four pieces and some
random lists of two to four rules. Every shown position was legal, every legal position was reached
when the puzzle allows it, and the fewest plate slides were always the fewest moves. No part ever
left its place in the open rack. This is a program check of the model. No rack was printed.
