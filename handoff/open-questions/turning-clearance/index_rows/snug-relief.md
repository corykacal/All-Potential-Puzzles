# Changes for the index files

## research/open_questions.md

The question is answered for an explicit design. Remove the row "Can one relief lock three crossing families in a closed triangle?" and, if wanted, add this smaller one:

| [Tilt in the closed triangle of plates](universal/crossbar_triangle.md) | Three families of plates carry any table on each pair (`crossbar_triangle`). A gap below a quarter cube is safe for plates that only shift, for any number of plates. | (T) Which gap is safe when the plates may also tilt in their slits? `uniform_turn_gap` excludes one number for all lengths. Start with one plate in each family and walls g thick, and bound the lean of a finger by gap, g and the length of the plate. |

## research/puzzles/puzzle_ideas_sliding.md, entry Snug

Replace "proved for two crossing families, the closed triangle of three is an extension" by "the closed triangle of three is proved in [crossbar_triangle.md](../universal/crossbar_triangle.md) for a design of the same plan".
Add to "Biggest risk" or "Computed": With pins that are part of the plates, studs and pins may overlap in height by at most twice the sideways play of a pin. Otherwise some mazes cannot be put together. Pins pushed in last have no such limit.

## research/universal/crossbar.md

Add one sentence at the end of "A universal construction for pairwise rules": Three families, along x, y and z, work as well, see [the closed triangle](crossbar_triangle.md).

## research/README.md, next to the crossbar notes

| Can three families of plates each cross the other two? | [Three families in a closed triangle](universal/crossbar_triangle.md) · [Checker](../lab/crossbar_triangle.py) |

## index/theorems.md, after `crossbar_grid`

### crossbar_triangle
- status: lean
- where: proofs/CrossbarTriangle.lean `triangle` `fits_iff` `slides_iff` `walk_iff` `kit_fits`; proofs/CrossbarTriangleSmooth.lean `smooth` `with_gaps` `printed`; research/universal/crossbar_triangle.md; lab/crossbar_triangle.py
- says: Plates that slide along x, along y and along z, m of each with n stops, carry any table of forbidden pairs of stops for every two plates of different directions. All parts are connected solids of unit cubes in a cube with edge 2m(n+3)+2n+5+g. Single slides match moves one for one, and groups in any directions reach nothing more. Continuous sliding agrees, also with gaps when 3m+1 gaps add up to less than a cube. Every legal position is put together by straight slides with the fingers pushed in last.
- limits: Rules on pairs only. Parts slide and never turn. What holds the fingers in, friction and strength are not treated. The drawing of Snug itself is not covered.
- for: M T
- needs: grid_motion
- plain: slide, sliding, push, slider, block, maze, assembly

### triangle_play
- status: written
- where: research/universal/crossbar_triangle.md; lab/crossbar_triangle.py `split_reading`
- says: In the closed triangle of plates, trims of at most d on plates and w on the frame with 3d+w below half a cube leave the same plays, for any number of plates. With equal trims this is a gap below a quarter cube. At exactly a quarter two disconnected positions of three plates with two stops join, so the gap bound of `grid_motion` is sharp for three moving parts.
- limits: Plates shift in their slits and do not tilt. The route at a quarter is computed exactly. Loops are not treated.
- for: T
- needs: crossbar_triangle plate_trim
- plain: clearance, gap, trim, loose

### pocket_depth
- status: written
- where: research/universal/crossbar_triangle.md; proofs/CrossbarTriangle.lean `trio_locked` `pocket_example`; proofs/CrossbarTriangleSmooth.lean `trio_smooth`
- says: Three plates in a ring with fingers fixed to them, each finger in a pocket, can be assembled by sliding exactly when studs and fingers overlap in height by at most twice the sideways play. Then one plate at a time is enough, for every table. Deeper, no motion of all three helps. The reason: the two readings of a plate differ by the lift between the other two. Beyond n-1 stops plus twice the play no maze at all can be assembled in one piece.
- limits: Lean covers the locked half for studs one cube deep with a gap below a third of a cube. No turning.
- for: M T limit
- needs: crossbar_triangle
- plain: assembly, take apart, locked, pin

## index/dead_ends.md

### one_piece_triangle
- tried: Make the fingers part of the plates in a ring of three crossing plates with deep studs.
- why: In a pocket the plates cannot be brought together by any sliding, also not by all three at once. The two readings of a plate would have to differ by more than twice the sideways play.
- where: research/universal/crossbar_triangle.md; proofs/CrossbarTriangle.lean `trio_locked`
- instead: Push the fingers in last, or keep the overlap in height at most twice the sideways play.
- for: M T

## index/lean.csv

CrossbarTriangle,triangle fits_iff slides_iff walk_iff kit_fits trio_locked pocket_example measures,Three families of plates along x y and z carry every table on each pair of plates from different families; all parts are connected; single slides match moves one for one and groups gain nothing; straight slides put every legal position together when the fingers go in last; finished plates with every finger in a pocket stay locked to each other,GridMotion,M T
CrossbarTriangleSmooth,smooth with_gaps printed trio_smooth,Continuous motion of all plates of the closed triangle joins exactly the positions that the puzzle joins and the same with gaps when 3m+1 gaps are less than a cube; finished plates in pockets stay locked when three gaps are less than a cube,CrossbarTriangle GridMotion,M T
