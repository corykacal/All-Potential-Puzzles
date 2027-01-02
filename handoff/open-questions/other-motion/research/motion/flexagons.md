# The puzzles of a hexaflexagon are the trees of triangles

Status: accepted by Lean for a hexaflexagon given as a pair of stacks. That every pair of stacks folds from a strip is taken from the literature. Read a second time, with repairs listed at the end. The place of this note among string, wire, hinges and paper is in [soft_parts.md](soft_parts.md).

A hexaflexagon is a paper hexagon that shows hidden faces when it is pinched and opened. Its pinch moves can play a puzzle exactly when the puzzle is built from triangles that hang together at corners like a tree. No loop is longer than three positions.

## The theorem

A position is what the player sees, the face on top together with the face below. Each face has its own color. A move is one pinch flex, with the spokes folded up or down. Turning the ring by one sixth shows nothing new and is not counted.

A **tree of triangles** starts with one position. Again and again a triangle with two new positions is hung on an old position that lies on at most one triangle so far. Two positions are joined by a move when they are corners of one triangle.

All statements are accepted by Lean in [Flexagon.lean](../../proofs/Flexagon.lean).

- **Exactly these puzzles** (`flexagon_iff`). A puzzle is played by the pinch flexes of a hexaflexagon with t + 2 faces exactly when it is a tree of t triangles. Move counts are the same in both directions.
- **Exact size** (`exact_size`). Such a puzzle has 2t + 1 positions and 3t moves. So a flexagon with n faces shows 2n - 3 pairs of faces and has 3n - 6 flexes.
- **No long loop** (`no_long_loop`). Every loop of different positions has length three.
- **A tour** (`tour`). A round trip with 3t moves shows every pair of faces.
- **Nothing beyond sliding solids** (`adds_nothing`). The ring plays like a mechanism with finitely many states, and every flex can be taken back. This holds also if several faces have one color. That a box of sliding solids then does the same is [the bridge](soft_parts.md#the-bridge), a written step between Lean files.
- **The strip stays whole** (`strip_kept`). No flex changes the order of the sheets along the strip.

## Why it works

The ring is a pair of stacks. A stack is one sheet or two smaller stacks, so it is a binary tree. Three pairs of faces around one split form a triangle of moves. Slitting a sheet into two layers adds one new face, and with it one triangle at a position that had only one. Every pair of stacks and every tree of triangles arises in this way.

There is a picture for it. For n at least 3, cut a polygon with n corners into n - 2 triangles by lines between corners. The corners are the faces of the flexagon, and the 2n - 3 lines and sides are the positions. A flex goes from one side of a triangle to another side of it.

## What was known

Tuckerman's traverse, the map of triangles and the slitting of sheets are in [Conrad and Hartline, Flexagons (1962)](https://erikdemaine.org/flexagons/Conrad-Hartline-1962/). They also state the number 3n - 6 and that a triangle can't be enclosed by others. They go from a flexagon to its map and do not claim the converse. Stacks as binary trees go back to Oakley and Wisner (1957), see [arXiv 1005.5736](https://arxiv.org/abs/1005.5736). The exact statement about puzzles in both directions was not compared with more literature.

## What is not covered

Paper has no thickness here and bends as far as it has to. Lean shows that the order of the sheets along the strip stays, and not that each pair of stacks can be folded from one strip. Only the pinch flex of a ring with three equal thirds is treated. The V-flex, turning the whole ring over, tetraflexagons and rings of cubes are left out.

## For a designer

A flexagon is a puzzle without a box and without loose parts. A small program (`raw/flexagon_box.py` of the same handoff) finds that 2t plates and at most 2t - 2 rods (none for t = 1) are enough for the same puzzle. It tried twelve random trees for each t up to six. This is a computed result, not a proof, and it does not say that fewer parts fail.

## Open

- Which puzzles appear when the V-flex is allowed? First step: list the states of the ring with four faces and all V-flexes by program.

## Second reading

Every definition and main statement was compared with this note, and the file was run again. It has no gaps and uses only the three usual axioms. The program `lab/flexagon.py` lists all hexaflexagons with up to six faces. They have 1, 3, 5, 7, 9 positions and 0, 3, 6, 9, 12 flexes, as the theorem says.

| Claim | Verdict |
| --- | --- |
| `flexagon_iff` | Right for pairs of stacks. The rule of the flex was compared with the colors. With the spokes folded down the old lower face is hidden, the old upper face comes below, and a new face comes up. With the spokes folded up it is the other way round. |
| `exact_size`, `no_long_loop`, `tour`, `strip_kept` | Right. |
| `adds_nothing` | Right. Lean has "finite and reversible", and the box of solids comes from the bridge. |
| Plates and rods "need" 2t plates | Overstated. The program shows that they are enough. |

One more web search found a count of hexaflexagons ([Hampton](https://arxiv.org/abs/1704.07775)) and no earlier statement that exactly the trees of triangles occur.
