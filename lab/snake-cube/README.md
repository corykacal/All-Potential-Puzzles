# Shape Snake and Keyed Cube

Two puzzles in development. Nothing here has been printed or played by a person yet. Each has a generator, an exact solver, a second solver written separately, and solids ready for export.

![Shape Snake: start brick, half open, solved heart](pictures/shape-snake.png)

## Shape Snake

Thirty-six cubes on one elastic cord. It starts as a 4 × 3 × 3 brick. Unfold it, then fold it into a heart, a dog, a chair or one of 20 other solids. The goal is the picture itself.

**Theory it uses.** One chain that closes into several given shapes comes from the hinged dissection results in [folding](../../research/background/folding.md). The rule that a fit at the end does not prove a route to it comes from [packing](../../research/background/packing.md), so the folding motion is searched separately from the fold.

| Piece | State | Files |
| --- | --- | --- |
| Chain search and counter | Working. 64 chains over 23 of the 25 solids | `search.cpp`, `snake.js`, `catalog.json`, `build_catalog.py` |
| Independent count | SAT solver agrees on all 132 counts | `verify_folds.py` |
| Folding route | Every move replayed for collisions on the heart chains | `snake-motion.js`, `test_motion.js` |
| Printed parts | Straight, corner and end cubes plus a goal tray. Digital checks pass at 16, 18 and 20 mm | `snake-mesh.js`, `parts_check.py`, `test_parts.js` |
| Solids | 25 shapes, judged by eye from one view by their designer, not by strangers | `shapes.json`, `shape_sheet.py` |
| Website engine | Not started | |

"Unique" means one fold once turns and mirror images of the solid count as the same. A heart is mirror symmetric, so a hand can build it in two mirrored ways. Plane and cactus cannot share a chain with the brick at all (SAT proof).

The motion needs one joint at a time pulled open by a whole cube width. Without that stretch, the heart chains tested are locked. The cord must allow it, and only a print can show whether it feels good.

## Keyed Cube

![Keyed Cube at the start](pictures/keyed-cube-start.png)

A shape sorter you roll. Each face of the cube has a different hole. A cell with a peg only lets the matching face sit flat.

**Theory it uses.** The 24 cube orientations, the odd parity of a roll and the 12 orientations reachable on any one cell, from [rolling_mission](../../research/puzzles/rolling_mission.md). These are checked as invariants.

| Piece | State | Files |
| --- | --- | --- |
| Basic version: bring the star hole to the star peg | Generator and four proven levels, 8, 14, 20 and 28 rolls, one shortest route each. All checks pass | `keyed.js`, `boards.json`, `verify_keyed.py`, `test_keyed.js` |
| Solids for the basic version | Cube and board. Wrong pegs blocked by at least 0.78 mm at 34 mm | `shapes.js`, `keyed-mesh.js`, `fit_check.py`, `test_mesh.js` |
| Variant study | Eight variants searched and scored. Finds the basic version too much like a corridor and recommends **Fill the cube**: the cube collects each shape until no hole is left | `variants.md`, `variants_code/` |
| Fill the cube | Rules and one example board solved by two solvers. Generator, pickup hardware and solids not started | `variants.md` |

[Roll](../../docs/roll.js) decides the route with bridges. Here the floor is open and the face decides.

## Run the checks

From the repository root, with Node 22 and Python packages numpy, scipy, shapely, trimesh, manifold3d and python-sat.

```sh
node lab/snake-cube/shape-snake/test_snake.js
node lab/snake-cube/shape-snake/test_motion.js
node --test lab/snake-cube/shape-snake/test_parts.js
python lab/snake-cube/shape-snake/verify_folds.py
python lab/snake-cube/shape-snake/parts_check.py
node --test lab/snake-cube/keyed-cube/test_keyed.js
node lab/snake-cube/keyed-cube/test_mesh.js
python lab/snake-cube/keyed-cube/verify_keyed.py
python lab/snake-cube/keyed-cube/fit_check.py
```

Pictures come from `render_snake.py` and `render_keyed.py` with the `bpy` package. They use the exported meshes, with edges softened about 0.3 mm. The peg colours are for the picture only.
