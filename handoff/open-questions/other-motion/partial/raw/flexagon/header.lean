-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The puzzles of a hexaflexagon are exactly the trees of triangles.

Prepend `Motion.lean`.

A hexaflexagon is a hexagon folded from one strip of paper triangles. Pinch three of its six spokes,
open it in the middle, and a hidden face comes to light. This file says which puzzles can be
played in this way.

The model. Around the middle lie six stacks of triangles, alternately of two kinds, `one` and
`two`. A stack is a single sheet, or two smaller stacks that lie on each other and hang together at
the rim. A pinch flex turns the upper part of `one` over and puts the turned stack `two` under its
lower part. It can also be done with the spokes folded up, and after turning the ring by one sixth
the other stacks are opened. What the player sees is the pair of faces above and below. Every face
has its own color.

A tree of triangles is a puzzle that starts with one position. Again and again a triangle with two
new positions is hung on an old position, which until then lies on at most one triangle. Two
positions are joined by a move when they are corners of one triangle.

What is proved:

* `flexagon_iff`. A puzzle is played by the pinch flexes of a hexaflexagon with t + 2 faces exactly
  when it is a tree of t triangles. Everything that can be done with the ring can be done in the
  puzzle with the same number of moves, and the other way round. So each hexaflexagon is such a
  puzzle, and each such puzzle comes from a strip. The proof slits one sheet into two layers for
  each triangle.
* `exact_size`. With t triangles there are 2 t + 1 positions and 3 t moves. So n faces give
  2 n - 3 pairs of faces that can be seen and 3 n - 6 flexes.
* `no_long_loop`. In these puzzles every loop of different positions has length three. So a
  puzzle with a loop of four or more positions is not played by any hexaflexagon.
* `tour`. A round trip with 3 t moves shows every pair of faces.
* `adds_nothing`. However the faces are colored and read, a ring plays like a mechanism with
  finitely many states, and every step can be taken back. So sliding solids can do the same.
* `strip_kept`. No flex cuts the strip. The sheets keep their order and their colors along it.
* `joined_flex`, `step_back`. Every move is a single flex, if need be after a turn by one sixth,
  and every flex can be taken back.

What was known. Tuckerman's traverse, the map of a flexagon as an array of triangles and the
slitting of sheets are in Conrad and Hartline, "Flexagons", RIAS report 62-11 (1962),
https://erikdemaine.org/flexagons/Conrad-Hartline-1962/ . They state that slitting gives a map of
triangles without an enclosed corner and that a tour of N faces takes 3 N - 6 flexes. Stacks as
binary trees and their number go back to Oakley and Wisner, "Flexagons", American Mathematical
Monthly 64 (1957), see also https://arxiv.org/abs/1005.5736 .

What is not covered. Paper has no thickness here and bends as far as it has to. Only the pinch flex
of a ring with three equal thirds is treated. The V-flex and other moves that break the threefold
symmetry, and the turning over of the whole ring, are left out. That each list of stacks can be
folded from a straight or bent strip is known and is not proved here, only that the order of the
sheets along the strip stays.
-/

