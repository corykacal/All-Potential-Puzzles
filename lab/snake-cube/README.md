# Snake and Pockets

Two puzzles, each with a generator, an exact solver, a second solver written separately, printable solids and a page for the website. Nothing here has been printed or played by a person yet.

## Pockets

![Pockets at the start: a cube with empty pockets among loose pegs](pictures/pockets.png)

Six loose pegs lie on a 4 × 4 board. The cube has six pockets, one for each shape. Set the cube on the star, any way round, and the star clicks in. Then roll the cube over its edges, one cell at a time. A cell with a peg only lets the matching empty pocket come down on it, and the cube takes that peg along. Posts block their cells. Fill all six pockets to win.

If a board can be won, no roll can spoil it. One printed kit plays every board, because a seed only moves the pegs and posts.

**Theory it uses.** The 24 ways to turn a cube, the parity of a roll and the 12 turns possible on any one cell, from [rolling_mission](../../research/puzzles/rolling_mission.md). [THEOREM.md](pockets/THEOREM.md) adds two results, accepted by Lean: you are never stuck, and a bare 2 × 3 block the cube can reach is enough to win whenever no peg is walled off.

| Piece | State | Files in `pockets/` |
| --- | --- | --- |
| Rules, solver, boards | Typical shortest solutions of 12, 18, 23 and 28 rolls. A second solver agrees on 16 boards | `pockets.js`, `boards.json`, `test_pockets.js`, `verify_pockets.py` |
| Full search | Code that searched 4 × 4 boards with up to 4 posts | `search/` |
| Solids | Digital checks pass at 40 mm. Wrong pegs are blocked by at least 0.79 mm. About 142 g | `pockets-mesh.js`, `pockets-shapes.js`, `pockets_fit.py`, `test_pockets_mesh.js` |
| Theorem | `Pockets.lean` has no `sorry`. A script checks the statements that are not in Lean | `THEOREM.md`, [Pockets.lean](../../proofs/Pockets.lean), `check_theorem.py` |
| Website page | Won at the shortest length in Chromium by keyboard and touch | `../site/pockets/` |

**Limits.** At 34 mm the peg springs fail their strain check. At 46 mm the rolling sweep has not been run. The 213 × 234 mm plate needs splitting on a 220 mm bed. Seeds start to repeat after a few hundred to a few thousand boards, depending on level. The longest Expert boards can freeze the page for about 2.6 seconds. Only a print can show the real click, the wear and whether the cube tips cleanly. Print the small test plate first.

## Snake

![Snake: start brick, half open, solved heart](pictures/shape-snake.png)

Thirty-six cubes on one elastic cord. It starts as a 4 × 3 × 3 brick. Unfold it, then fold it into a heart, a dog, a chair or another picture. The front of the picture is red and the rest is blue, so the brick is a jumble and the finished heart shows one clean red face. An empty heart-shaped tray waits beside it. The website lists the pictures from easy to hard, with the number of solutions on each.

![The pictures it folds into](pictures/snake-shapes.png)

**Theory it uses.** One chain that closes into several given shapes comes from the hinged dissection results in [folding](../../research/background/folding.md). The rule that a fit at the end does not prove a route to it comes from [packing](../../research/background/packing.md), so the folding motion is searched separately.

| Piece | State | Files in `shape-snake/` |
| --- | --- | --- |
| Chain search and counter | 64 chains over 23 of the 25 solids | `search.cpp`, `snake.js`, `catalog.json`, `build_catalog.py` |
| Independent count | A SAT solver agrees on all 132 counts of those 64 chains | `verify_folds.py` |
| Folding route | Moves replayed for collisions | `snake-motion.js`, `test_motion.js` |
| Printed parts | Straight, corner and end cubes and a goal tray. Digital checks pass at 16, 18 and 20 mm | `snake-mesh.js`, `parts_check.py`, `test_parts.js` |
| Build | Cubes are numbered by their place on the cord and lie on the plate in that order. Ink marks and a clothes peg set the tension, six cubes at a time | `snake-mesh.js` |
| Engine checker | `lab/engine/check.js` passes: no supports, moves run free, jammed turns jam, also with tighter and looser parts | `../site/snake/PATCH.md` |
| Website page | 82 chains, and a grid to draw your own picture. All 82 walkthroughs replay without a collision | `../site/snake/` |

The website adds chains to the catalog. An independent search confirmed the 22 new ones, but the SAT solver has not counted them.

A fold counts once, however the solid is turned or mirrored. Most pictures have one fold. Boat, umbrella, key and E have two. Plane and cactus cannot share a chain with the brick at all (SAT proof).

**Limits.** Each move needs one joint pulled open by a whole cube width. Without that stretch the heart chains tested are locked. Only a print can show whether the cord allows it and feels good. The page has no Try it panel for folding by hand.

## Keyed Cube, the first version

`keyed-cube/` holds the puzzle that led to Pockets: bring one hole to one peg. It works and its checks pass, but it plays too much like a corridor. [variants.md](keyed-cube/variants.md) compares eight alternatives.

## Add them to the website

```sh
node lab/snake-cube/site/snake/install.js docs --tests .
node lab/snake-cube/site/pockets/install.js docs --tests .
```

Either order works, and a second run changes nothing. If a shared file no longer has the line the script looks for, it stops before writing. See [the Snake list](site/snake/PATCH.md) and [the Pockets list](site/pockets/PATCH.md).

## Run the checks

From the repository root, with Node 22 and the Python packages numpy, scipy, shapely, trimesh, manifold3d and python-sat. Each finishes in about a minute or less.

```sh
node lab/snake-cube/pockets/test_pockets.js
python lab/snake-cube/pockets/verify_pockets.py
node lab/snake-cube/pockets/test_pockets_mesh.js
python lab/snake-cube/pockets/pockets_fit.py
python lab/snake-cube/pockets/check_theorem.py
node lab/snake-cube/site/test_pockets_site.js
node lab/snake-cube/shape-snake/test_snake.js
node lab/snake-cube/shape-snake/test_motion.js
node --test lab/snake-cube/shape-snake/test_parts.js
python lab/snake-cube/shape-snake/verify_folds.py
python lab/snake-cube/shape-snake/parts_check.py
node lab/snake-cube/site/test_snake_site.js
```

`pockets/render_pockets.py` and `shape-snake/render_snake.py` draw the pictures from the exported meshes, with the `bpy` package.
