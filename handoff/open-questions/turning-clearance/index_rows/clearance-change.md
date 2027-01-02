# Index rows for clearance_critical

Files: `research/universal/clearance_critical.md`, `proofs/ClearanceInterval.lean`, `lab/clearance_critical.py`, `lab/test_clearance_critical.py`.

## research/open_questions.md

Replace the row "When does clearance change a puzzle?" by

| [From what gap on can tilting bars change a puzzle?](universal/clearance_critical.md#what-is-open) | The clearances at which the shape of the position space can change are those where pushes at the touching places can balance without friction. This is a linear program, also for turning parts (`opening_direction`). For sliding parts they form an explicit list (`row_rule`, `cube_gaps`), and Sliders has none from gap 0 to 18/7 mm. For turning parts the list is finite, but without a number. | (T) Give a bound in length and number of parts for loose bars in a tray below which the linear test never fails at small tilts. First test two and three bars by exact search for a jam at a small gap. |

In the row "Do whole steps keep loops for cube solids?" add to what has been established: "`cube_gaps` proves (written) that the exact sliding space of any cube solids is a finite simplicial complex. Its corners are the whole legal arrangements and its edges are group steps, along one or several axes at once. So two walks of such steps are equivalent exactly when triangles of this complex join them." Keep "When do single-piece squares suffice?" as the open part.

## index/theorems.md

Section "Compact compiler", after `grid_motion`.

### opening_direction
- status: written
- where: research/universal/clearance_critical.md; lab/clearance_critical.py `opening` `turning_rows`; lab/test_clearance_critical.py
- says: For parts made of convex pieces with flat faces that slide or turn, the position spaces at all clearances of an interval are ambient isotopic if every position with a contact has one motion whose speed of separation is positive at every contact point for every separating normal. Extreme normals and contact corners suffice, so this is a linear program. It fails exactly when pushes at the contacts balance on every moving part without friction. If shapes depend on the clearance by polynomials and touching pairs shrink, it fails for only finitely many clearances. For sliding parts these values are explicit quotients, and a finite complex gives the homotopy type, constant up to and including the left end of each interval.
- limits: The position space is compact. Failure does not prove a change. No number for the first failing clearance of turning parts. Flat faces are essential for the finite test. No second reading.
- for: T

### row_rule
- status: written
- where: proofs/ClearanceInterval.lean `row_opens` `row_jams` `row_exists`; research/universal/clearance_critical.md; lab/clearance_critical.py `row_values`
- says: Blocks of any sizes slide in a box. The shape of their position space depends only on which sets of blocks fit in a row along each axis, as long as no set fits exactly. For the 11 bars of the Sliders kit with 18 mm cells nothing changes for gaps from 0 to 18/7 mm, and at the printed gap of 0.5 mm every flat face may be shifted by less than 1/6 mm.
- limits: Lean checks the opening direction for each axis and the jam of a full row. The isotopy is a written proof. Blocks do not turn or lift, and corners are sharp. Whether the shape really changes at a full row depends on the other blocks. No print has been made.
- for: T
- needs: opening_direction

### cube_gaps
- status: written
- where: proofs/ClearanceInterval.lean `opening` `same_demands`; research/universal/clearance_critical.md
- says: Parts are finite unions of unit cubes that only slide, k of them moving, each trimmed evenly. If k+1 times the largest gap is less than a cell, all positive gaps give ambient isotopic position spaces, and the space without gaps sits in them by a homotopy equivalence. That space is a finite simplicial complex whose corners are the whole legal arrangements and whose edges are group steps. The bound is sharp.
- limits: Lean checks the opening direction and that the same families of demands can be met with and without gaps. The step to the shape is written. Edges may move a group along several axes at once. Rough prints between trimmed and full cubes can have extra loops (`rough_print_loops`). No turning.
- for: M T
- needs: grid_motion opening_direction

Also change the limits of `grid_motion`: replace "and loops and travel distance are not covered" by "and travel distance is not covered. Loops are treated in `cube_gaps`".

## index/lean.csv

ClearanceInterval,opening same_demands row_opens row_jams row_exists,Every position of sliding cube parts with small gaps has one straight trip to a whole arrangement that stays legal and opens all touching faces; the same families of demands can be met with and without gaps; blocks in a box always have an opening direction unless some of them exactly fill a row and a full row has none,,M T

## index/known.md

In `tolerance_topology` replace `use` by
- use: For flat faces use `opening_direction`. Every touching face has to open, not only every gap (`widen_every_gap`).

New, section "Taking parts apart, and how they fit":

### feasible_set_stability
- cite: Guddat, Jongen, Rückmann, On stability and stationary points in nonlinear optimization, J. Austral. Math. Soc. B 28, 1986, https://doi.org/10.1017/S033427000000518X
- says: A compact set given by finitely many smooth equations and inequalities keeps its shape under all small changes exactly when the equations are independent and one direction opens all active inequalities at every point (Theorem B).
- read: statement of the theorem
- gives: The smooth model of the clearance test. All inequalities must hold there. Two solids need only one separating face.
- use: Compare with `opening_direction`.
- for: T
- where: research/universal/clearance_critical.md

### disjunctive_critical_points
- cite: Jongen, Rückmann, Stein, Disjunctive optimization: critical point theory, JOTA 93, 1997, https://doi.org/10.1023/A:1022650006477
- says: For sets given by conditions of the form "at least one of these smooth inequalities" there is a deformation theorem away from stationary points and a cell attachment at nondegenerate ones.
- read: abstract only
- gives: The general idea behind `opening_direction` for smooth functions.
- use: The cell attachment could decide whether a critical clearance really changes the shape.
- for: T
- where: research/universal/clearance_critical.md

### square_sizes
- cite: Plachta, Configuration spaces of squares in a rectangle, Algebr. Geom. Topol. 21, 2021, https://doi.org/10.2140/agt.2021.21.1445
- says: The critical sizes of n equal squares in a rectangle are the side lengths divided by whole numbers, as in full rows, and some of them change the homotopy type.
- read: abstract and an extract of the statements
- gives: The case of equal squares of `row_rule`.
- use: His conditions say when a full row really changes the shape.
- for: T
- where: research/universal/clearance_critical.md

## index/dead_ends.md

### widen_every_gap
- tried: Call a clearance harmless if some direction widens every gap that is at its limit, also for flat faces.
- why: A gap between flat parts is a maximum over faces. A square between two blocks that meet it at opposite corners can move so that both gaps grow, yet its passage opens or closes exactly there.
- where: research/universal/clearance_critical.md; lab/test_clearance_critical.py `test_two_corners`
- instead: Ask for one direction that opens every touching face (`opening_direction`).
- for: T

## research/README.md

| When does a little more room change a puzzle? | [Critical clearances](universal/clearance_critical.md) · [Program](../lab/clearance_critical.py) · [Lean](../proofs/ClearanceInterval.lean) |

## index/plain_words.md

Add `row_rule cube_gaps opening_direction widen_every_gap` to the line "tilt, lean, clearance, gap, trim, loose".
