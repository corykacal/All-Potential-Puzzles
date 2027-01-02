# Filing for research/universal/ball_cage.md

Files: research/universal/ball_cage.md, research/universal/ball_cage_review.md (second reading), proofs/BallCage.lean (about 2 seconds), proofs/BallMaze.lean (about 5 seconds), partial/ball_cage_review/ (two check programs of the second reading), lab/ball_cage.py, lab/test_ball_cage.py (needs numpy, about one minute).

## research/open_questions.md

The question is settled by an explicit device. Replace the row "Loose parts with exact distance budgets" in "Travel meters and infinite tests" by

| [Raw travel with rough parts](universal/ball_cage.md) | Two loose parts that turn freely in space keep the true raw price of a ball center exact at every budget, with one contractible family of plays per affordable word. The proof needs exact faces and an exact ball. [Windowed readings](universal/loose_distance.md) allow independent errors in every face. | (A T) Let the surfaces be rough. Find which contact surfaces have to be exact for one contractible family per word. |

## index/theorems.md

In the section "Exact distance with loose parts", after `true_prices_loose`:

### true_prices_spatial
- status: reviewed
- where: research/universal/ball_cage.md; research/universal/ball_cage_review.md; proofs/BallCage.lean `centre_height` `centre_width` `raw_price` `raw_price_sharp`; proofs/BallMaze.lean `level` `lane`
- says: Two loose parts in one connected enclosure, free to turn in space, realize every finite graph without loops so that the raw travel of one material point is exact at every budget. Each reduced walk of d edges has one contractible family of plays from price (233d+2)/10 on, and there are no other plays. Every play can be untwisted without moving the charged point.
- limits: Contact allowed. With contact forbidden the same holds except exactly at the prices. Exact shapes. The trays allow turns about every axis, but of less than a twentieth of a degree. The charged point is the center of a ball inside the maze. Each edge has its own lane, so one command has no common hand motion. Lean covers the collision checks for centering, the places of the ball in the maze and the price of sampled readings, not the geometry or the contraction.
- for: E
- needs: true_prices_loose

In `true_prices_loose` replace the limits line by

- limits: Planar. For parts that turn freely in space see `true_prices_spatial`.

## INDEX.md

In the row of step E replace "`windowed_distance`" by "`windowed_distance`, `true_prices_spatial`" and "Raw travel with parts that turn freely" by "Raw travel with a common hand motion for each command".

## research/families.csv

ball_cage,Exact raw travel with free turning in space,universal/ball_cage.md,Theorem 2. Every budget,motion,a ball in a maze block with both parts caged in box trays,translate and turn both parts,travel of the ball center along one axis,keep all solution families at every raw budget,total variation of one coordinate,proof,one contractible component per affordable reduced walk at price (233d+2)/10 and none else,exact shapes with contact allowed and a separate lane for every edge,loose_path free_plate exact_rods exact_lane
free_round_part,A part that turns with no bound never has simple solution families,universal/ball_cage.md,Proposition 4. A round part without a cage never works,motion,any device with one part of unrestricted orientation,turn the part about its center,a price that ignores its orientation,ask for contractible families,any price of the other coordinates,proof,every nonempty budget space has at least two components and none is contractible because the loop space of the rotation group is a factor,needs orientation fully independent of everything else,ball_cage

## index/lean.csv

BallCage,centre_height centre_width slide raw_price raw_price_sharp,A ball that fits in a tunnel still fits while it moves to the middle and a marker that makes d strokes with lowest turning height lo and top hi travels at least 2d(hi-lo)+2lo with equality for the direct strokes,,E
BallMaze,slab band euclid level lane,A unit ball that fits in the maze of the ball and cage device is within 1/4 of one state level or within 1/20 of the middle of one lane for every finite graph,,E

## index/known.md

Nothing.

## index/dead_ends.md

### free_round_part
- tried: Use a round part whose turning is free and costs nothing, so that turning can be ignored.
- why: The space of paths of its orientation has two components and nonzero second homotopy. No budget then has a contractible family of plays.
- where: research/universal/ball_cage.md
- instead: Put the part in a cube-shaped cage in a box tray. Turning needs room there, so every turn can be reversed with the ball center fixed.
- for: E
