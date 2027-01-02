# The puzzles of a hexaflexagon are the trees of triangles

A hexaflexagon is a paper hexagon that shows hidden faces when it is pinched and opened. Its pinch moves can play a puzzle exactly when the puzzle is built from triangles that hang together at corners like a tree. A loop of four positions without a shortcut is out of reach.

## The theorem

All statements are accepted by Lean in [Flexagon.lean](../../proofs/Flexagon.lean).

- **Exactly these puzzles** (`flexagon_iff`). A puzzle is played by the pinch flexes of a hexaflexagon with t + 2 faces exactly when it is a tree of t triangles. Move counts are the same in both directions.
- **Exact size** (`exact_size`). Such a puzzle has 2t + 1 positions and 3t moves. So a flexagon with n faces shows 2n - 3 pairs of faces and has 3n - 6 flexes.
- **No long loop** (`no_long_loop`). Every loop of different positions has length three.
- **A tour** (`tour`). A round trip with 3t moves shows every pair of faces.
- **Nothing beyond sliding solids** (`adds_nothing`). The ring plays like a mechanism with finitely many states, and every flex can be taken back.
- **The strip stays whole** (`strip_kept`). No flex changes the order of the sheets along the strip.

## Why it works

The ring is a pair of stacks. A stack is one sheet or two smaller stacks, so it is a binary tree. Three pairs of faces around one split form a triangle of moves. Slitting a sheet into two layers adds one new face, and with it one triangle at a position that had only one. Every flexagon and every tree of triangles arises in this way.

## What was known

Tuckerman's traverse, the map of triangles and the slitting of sheets are in [Conrad and Hartline, Flexagons (1962)](https://erikdemaine.org/flexagons/Conrad-Hartline-1962/). They also state the number 3n - 6. Stacks as binary trees go back to Oakley and Wisner (1957), see [arXiv 1005.5736](https://arxiv.org/abs/1005.5736). The exact statement about puzzles in both directions was not compared with more literature.

## What is not covered

Paper has no thickness here. Only the pinch flex of a ring with three equal thirds is treated. The V-flex, turning the whole ring over, tetraflexagons and rings of cubes are left out.

## For a designer

A flexagon is a puzzle without a box and without loose parts. A small program (`raw/flexagon_box.py` of the same handoff) finds that plates and rods need 2t plates and at most 2t - 2 rods for the same puzzle. It tried random trees with up to six triangles. This is a computed result, not a proof.

## Open

- Which puzzles appear when the V-flex is allowed? First step: list the states of the ring with four faces and all V-flexes by program.
