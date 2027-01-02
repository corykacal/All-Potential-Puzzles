# Changes for the index files

## research/open_questions.md

Replace the row "Do whole steps keep loops for cube solids?" by:

| [When do steps of single parts keep the loops of cube solids?](universal/whole_step_loops.md) | Whole steps keep the whole shape of the sliding space for solids of any shape made of unit cubes. Loops are routes of group steps up to triangles on one axis and squares on two axes (`whole_step_complex`). Steps of single parts and squares are enough for rectangular blocks, for one moving part, and whenever no moving parts hold each other in a locked ring (`single_step_squares`). Small gaps change nothing (`play_keeps_shape`). Fine surface features can add loops. | (M T) Find an exact condition for single parts. A square in a snug U is locked, yet single steps still give the same counts, because the square can leave through the open side. Start with two moving parts in the plane and compare `locked`, `single_steps` and `whole_steps` in `lab/whole_step_loops.py`. |

## index/theorems.md, after `grid_motion`

In `grid_motion`, field limits, replace "and loops and travel distance are not covered" by "and travel distance is not covered. Loops are in `whole_step_complex`".

### whole_step_complex
- status: lean
- where: proofs/StepCells.lean `corner_flock` `legal_iff_corners` `triangle_shared` `square_shared` `cell_filled` `trace_exists` `trace_film` `loops_kept`; research/universal/whole_step_loops.md; lab/whole_step_loops.py
- says: For solids made of unit cubes that only slide, an arrangement is legal exactly when all corners of its cell are legal whole arrangements, where a cell is a product over the axes of simplices of whole group steps. Every motion has a route of whole steps as its trace. If two motions through whole steps can be deformed into each other with their ends held still, their routes differ by triangles (two groups, one axis) and squares (two axes) only.
- limits: Written and not in Lean: that the space is therefore the full complex with the same homotopy type, that a motion deforms into its trace, and that triangles and squares are deformations. No turning. Hooked parts need group steps. The number of whole arrangements can be exponential.
- for: M T
- needs: grid_motion
- plain: slide, sliding, loop, loops, solution, same solution, block, push

### single_step_squares
- status: written
- where: research/universal/whole_step_loops.md; lab/whole_step_loops.py
- says: The cubes of independent whole slides of single parts have the same homotopy type as the whole sliding space if no moving parts hold each other in a locked ring, a ring of bonds on one axis whose gaps add up to zero. This covers rectangular blocks of any sizes in any number of dimensions among fixed cells of any shape, and puzzles with one moving part.
- limits: The condition is sufficient and not necessary. Checked on random small puzzles by an independent count with convex pieces. It extends `hard_squares` but gives no explicit deformation.
- for: M T
- needs: whole_step_complex functorial_nerve
- plain: slide, sliding, block, loop, loops, one at a time

### play_keeps_shape
- status: written
- where: research/universal/whole_step_loops.md; proofs/StepCells.lean `play_piece`; lab/whole_step_loops.py
- says: Trim every cell so that neighbours have a gap of r cells. If (n + 1) r < 1 for n moving parts, the exact sliding space lies in the trimmed one as a homotopy equivalence, for solids of any shape. With different trims, twice the sum of all trims, the box counted once, has to be below 1. The bound is sharp for the class. Parts whose outer faces all move inwards evenly have exactly the same legal arrangements as parts with every cell trimmed.
- limits: Lean has the step that any set of bonds can be met with the gap exactly when it can be met without it. Sliding only. Free detail inside the gap can add loops and pieces (see `plate_trim`) but cannot lose or merge any. For plates and rods `plate_trim` has a bound that does not depend on the number of parts.
- for: M T
- needs: whole_step_complex functorial_nerve
- plain: gap, play, loose, tolerance, clearance, print, printed, loop

## index/known.md

In `hard_squares`, field gives, replace the last sentence by: "For other solids, loops are kept by `whole_step_complex`, and by single steps of blocks in `single_step_squares`." Replace the field use by: "Cite as the case of equal squares."

### functorial_nerve
- cite: Bauer, Kerber, Roll, Rolle, A unified view on the functorial nerve theorem and its variations, https://arxiv.org/abs/2203.03571
- says: If a simplicial complex is covered by subcomplexes whose nonempty finite intersections are contractible, it has the homotopy type of the nerve of the cover, in a way that respects inclusions of covered complexes (Theorem 4.8).
- read: statements only
- gives: Two spaces, one inside the other, are equivalent if their pieces meet in the same way. Used for `single_step_squares` and `play_keeps_shape`.
- for: M T
- where: research/universal/whole_step_loops.md

### alcoved_polytopes
- cite: Lam, Postnikov, Alcoved polytopes I, https://arxiv.org/abs/math/0501246
- says: The planes z_i - z_j = k with whole k cut space into unit simplices. Polytopes bounded by such planes are unions of them (section 2.3).
- read: definitions and statements only
- gives: The cells of `whole_step_complex` on one axis. It does not treat solids or motion.
- for: M
- where: research/universal/whole_step_loops.md

### squares_like_points
- cite: González, Kahle, Wawrykow, The 15 puzzle and homological stability in the space direction, https://arxiv.org/abs/2602.21300
- says: If w ≥ h ≥ 3 and at least 6 cells of a w by h rectangle stay empty, n unit squares in it have the same first homology as n points in the plane (Theorem 1.5).
- read: statements only
- gives: A tray of that kind has n(n-1)/2 independent loops. Used as a check of `lab/whole_step_loops.py`.
- for: bound example
- where: research/universal/whole_step_loops.md

## index/lean.csv, after StandIn or in alphabetical order

StepCells,legal_iff_corners corner_flock triangle_shared square_shared cell_filled trace_exists trace_film loops_kept play_piece,Solids made of unit cubes: an arrangement is legal exactly when all whole corners of its cell are legal; every sliding motion has a route of whole group steps as trace; deformable motions have routes that differ by triangles and squares only; any set of demands can be met with a small gap exactly when it can be met without one,GridMotion,M T

## index/plain_words.md

Add `whole_step_complex single_step_squares` to the line "slide, sliding, push, slider, block" and `play_keeps_shape` to the line about gaps and play.

## research/README.md

Add under the universal notes: [Whole steps keep the loops of cube solids](universal/whole_step_loops.md)

## Lab

`lab/whole_step_loops.py` with its test `lab/test_whole_step_loops.py` (about 10 seconds, no packages needed).
