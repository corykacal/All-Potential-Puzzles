# Programs for take-apart puzzles

All programs need Python 3 or a C++17 compiler. Run them from this folder.

| Program | What it does | State |
|---|---|---|
| `solve.py`, `test_solve.py` | Exact solver for voxel parts: states, levels, orders, assemblies. The test compares it with six-piece burrs whose levels are published | Tests pass |
| `make_interlock.py`, `make_interlock.cpp` | Cuts a shape into parts that come off in a wanted order, with a wanted level. Every result is checked by `solve.py` | Works for level one and for orders. Hard levels are found slowly |
| `all_orders.py` | Asks for a filled cube for every removal order of few parts | 32 of 34 orders of 4 parts and a core found in a cube of side 4 |
| `census.cpp`, `core.hpp`, `count_dp.py`, `test_census.py`, `runs/` | Lists all small puzzles | See below |
| `pair_solids.py` | Builds the solids of `PairSolids.lean` for random rules and compares every step | 60 random rule sets agree |
| `universal_take_apart.py` | Plays the bars of `universal_take_apart.md` for small puzzles | Runs to the end without a mismatch |
| `first_moves.py` | Builds the solids of `FirstMoves.lean` | All 262,144 triples of arrow sets on 3 parts agree, and samples up to 8 parts |
| `interlock_check.py` | Chains with one forced order in filled cubes | A single line of states for every size that it builds, up to 7 parts in a cube of side 8 |
| `latch_families.py` | Out-sets with and without one latch | All families of up to 3 prizes agree |
| `levels.py tower_piece_28.txt 5` | Level of a tower of equal pieces | 1, 5, 13, 29 for 2 to 5 pieces in a minute. An earlier longer run gave 61 and 125 for 6 and 7 |
| `solve.py locked_triple_17.txt` | Three parts that are locked only all together | Locked, one arrangement. Each pair alone comes apart in one or two moves |
| `one_hole.py`, `hollow_solver.py` | Three parts and one hollow cube | Levels 3, 5, 7, 9, 11 |
| `one_assembly.py` | Grooves that leave only one assembly | The first parts pass. The full run takes more than a minute and was not repeated |
| `out_sets.py` | Counts families of out-sets, and with `--play` plays the box of lanes | Counts up to 4 parts agree with the known 2, 7, 61, 2480 |
| `packing.cpp` | Arguments `W D H a b w d`. All ways to fill a box with blocks, and which cannot be packed through the opening | 83 of 182,624 for `3 3 2 0 0 2 2` |
| `turn_apart.py` | Looks for a filled box in which a group can turn but not slide | No example in about 190,000 random tests. Needs `python-sat` |

## The census

`runs/*.csv.gz` holds the output for 12,968,302 cuts, each counted once up to symmetry. These ranges are complete:

- blocks 2 by 2 by 2 and 2 by 2 by 3, cut into 2 to 5 parts, with 0 to 3 hollow cubes
- the block 2 by 3 by 3, cut into 2 to 4 parts, with 0 to 3 hollow cubes
- flat plates 1 by a by b up to 1 by 2 by 6, 1 by 3 by 5 and 1 by 4 by 4, cut into 2 to 5 parts, with 0 to 3 hollow cubes
- all connected shapes of 4 to 9 cubes, cut into 2 to 5 parts

What the lines say: `total` gives the range, the number of parts, the number of cuts and counters. `stuck` counts puzzles in which nothing can move. `key` counts those in which only one part can move. `recursive` counts those with a key at every stage. `trapped` counts those in which something moves but nothing comes off. A name starting with `b`, `p` or `n` is a block, a plate or a number of cubes, and the number after the dash is the number of hollow cubes.

What came out:

- No cut breaks the laws. Every filled shape from which something comes off has level one (`badFilled=0`). The sets of parts that can be gone are always closed under union (`badUnion=0`).
- The smallest block with two stuck parts is 2 by 2 by 3 (one cut).
- Only the block 2 by 3 by 3 gives keys: 2,161 of its 22,175 filled cuts into three parts, 38 of them with a key at every stage.
- The largest level in these ranges is two, and it needs at least one hollow cube.

Not done: blocks 2 by 2 by 4, 2 by 3 by 4 and 3 by 3 by 3, and shapes of ten or more cubes. The list of planned runs is in `partial/data/jobsA.txt` and `jobsB.txt` of the handoff folder.
