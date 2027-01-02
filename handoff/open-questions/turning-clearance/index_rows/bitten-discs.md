# Changes for the index files

## research/open_questions.md

Replace the row "Do half positions stay useless for bitten discs?" by:

| [Do half positions of bitten discs add loops?](universal/bitten_discs.md) | For positions and turns they are useless when a click exceeds m + r, and with bites on neighbouring clicks when these stay separate at the rim (`bitten_discs`). Elbow Room qualifies. With ten clicks the same discs in a ring of four slip through a lock. For loops the proof has a gap: when both discs have two bites near the overlap, two pairs of bites can share the work. | (T) Describe the free set with two bites on each disc and decide whether the extra part hangs together with the whole and half clicks. |

## index/theorems.md, after `crossbar_grid`

### bitten_discs
- status: lean
- where: proofs/BittenDiscs.lean `whole_clicks` `turns_kept` `glide_iff_whole` `waiting_ring`; research/universal/bitten_discs.md; lab/bitten_discs.py
- says: Overlapping discs with bites gain nothing from half positions. Whole clicks reach the same positions with the same turns if one click exceeds m + r and 2r. Here m is the half width of a bite at the rim and r the half width over which it clears the neighbour's nearest rim point. Bites on neighbouring clicks for the same neighbour must be joined or have 2m below a click.
- limits: The geometry and the step from continuous motion to small steps are written. Loops are a draft with a gap. A marble in the wheels is not covered.
- for: T

### disc_ring_slip
- status: written
- where: research/universal/bitten_discs.md; lab/test_bitten_discs.py
- says: An even ring of bitten discs in which each waits for the next is locked on whole clicks. If the click is small enough all discs turn through together. Without clearance this happens exactly up to half the angle of the overlap.
- limits: The example with ten clicks is computed. No print.
- for: T example

### disc_boards_hard
- status: written
- where: research/universal/bitten_discs.md
- says: Deciding whether equal bitten discs with twelve clicks, each touching at most three others, can reach a position is PSPACE-complete.
- limits: Uses bites joined to slots. Hardness of constraint logic is cited. No second reading.
- for: M limit
- needs: bitten_discs

## index/lean.csv

BittenDiscs,whole_clicks turns_kept glide_iff_whole waiting_ring,Overlapping discs with bites reach by half positions only what whole clicks reach and with the same turns if offsets above m and r collide and a click exceeds m + r and 2r; discs that wait in a circle never click,,T
