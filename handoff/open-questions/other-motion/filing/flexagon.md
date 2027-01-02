# Filing for flexagons

## index/theorems.md

### flexagon_trees
- status: lean
- where: proofs/Flexagon.lean `flexagon_iff` `exact_size` `no_long_loop` `tour` `adds_nothing` `strip_kept`; research/motion/flexagons.md
- says: A puzzle is played by the pinch flexes of a hexaflexagon with t+2 faces exactly when it is a tree of t triangles, with the same move counts. It has 2t+1 positions and 3t moves, and every loop has length three. The ring is a finite mechanism with reversible steps, so with `soft_parts_bridge` it adds nothing to sliding solids.
- limits: A flexagon is a pair of stacks here. Paper without thickness, pinch flex only, threefold symmetry. That every list of stacks folds from a strip is known and not proved here.
- for: M limit example
- needs: Motion

## index/lean.csv
Flexagon,flexagon_iff exact_size no_long_loop tour adds_nothing strip_kept,The puzzles played by the pinch flexes of a hexaflexagon with t+2 faces are exactly the trees of t triangles with exact move counts,Motion,M limit example

## index/known.md

### flexagon_map
- cite: Conrad, Hartline, Flexagons, RIAS report 62-11 (1962), https://erikdemaine.org/flexagons/Conrad-Hartline-1962/
- says: Slitting sheets gives a map of triangles without an enclosed corner, and a tour of n faces takes 3n-6 flexes.
- read: statements
- gives: The map and the tour. The exact class of puzzles is left.
- use: The model of `flexagon_trees`.
- for: M example
- where: research/motion/flexagons.md

## research/open_questions.md
| [Flexagons with the V-flex](motion/flexagons.md) | With pinch flexes alone a hexaflexagon plays exactly the trees of triangles (`flexagon_trees`). | (M example) List the states of the ring with four faces and all V-flexes by program. |

## index/plain_words.md
Add `flexagon_trees` to the lines for fold and loop.
