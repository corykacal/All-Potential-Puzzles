# Bitten discs: state of the work

**Question.** Two overlapping wheels with round bites click. Does a player gain anything by resting between clicks? See the row "Do half positions stay useless for bitten discs?" and Elbow Room in `research/puzzles/puzzle_ideas_turning.md`.

Full text: `research/universal/bitten_discs.md`. This file adds the state of each part and the gap found last.

## Results

Notation: radius R, axles D apart, bite radius R + e centred D from the axle, one click d. cos f = D/2R, cos m = (R^2 + D^2 - (R+e)^2)/(2RD), sin^2(r/2) = (2Re + e^2)/(4D(D-R)).

- **lean** (`proofs/BittenDiscs.lean`, accepted): if offsets above r and above m always collide, r < d/2 and m + r < d for every disc, then motion in small steps joins the same whole positions as whole clicks, with the same discs turning in the same order. A disc with a horn between bites on neighbouring clicks for one neighbour also needs m < d/2. Discs waiting in a circle never click.
- **written**: the collision hypothesis, from the rim point that faces the other axle. Also the step from continuous motion to small steps.
- **written**: exact free set for one bite on each disc.
- **written**, example **computed**: for d at most d* = min(a + g(a)) an even ring that is locked on whole clicks turns through. Elbow Room discs with ten clicks do this, four discs on a 72/108 degree rhombus.
- **written**: reachability is PSPACE-complete for equal discs with twelve clicks when slots are allowed. No second reading.
- **draft, gap**: loops (Theorem B), and "no sneaky path" for d between d* and m + r.

## The gap

Theorem B treats one bite of each disc at a time. That is wrong when both discs have bites on neighbouring clicks for each other. Let disc 1 have bites at offsets a and a - d, disc 2 at b and b - d. One pair of bites can cover the rim arc of disc 2, the other pair the rim arc of disc 1. The position is then free, although neither pair frees it alone. The condition overlooked is x <= g(d - y) and y <= g(d - x).

Found on a grid of offsets with lens points as test (no clearance): f = 35, d = 90 degrees, 8 positions, among them (25.5, 27). Also f = 44 and 42 with d = 90, f = 35 with d = 72, f = 40 with d = 82, f = 29.9 with d = 60, many more. For some further positions the lens boundary is covered but a hole stays inside, so a boundary test alone is not exact with four bites. Whether this happens with Elbow Room's own numbers (f = 25.01, m = 27.09, d = 60) was not settled.

**What survives.** Inner coverage and outer exclusion hold whenever r, m < d/2. The end map of the retraction in `crossbar_retract.md` uses only these two. So the click complex is a retract of the legal space and no loop of the complex is lost (proof sketch, in the note). Extra loops or pockets are not excluded.

**Also true and useful elsewhere (written):** in `crossbar_retract.md` condition 3, convexity inside cells, can be weakened. It is enough that in every face of a cell the collision set is star-shaped about the pivot. The proof there joins a colliding point only to the pivot. For bitten discs convexity fails: the boundary has an inward corner.

## Numbers for Elbow Room (R 28, D 50.75, e 0.8)

f 25.01, m 27.09, r 11.39, both discs off at most 20.97, m + r 38.48, d* 38.27 degrees. Six clicks pass. With 1 mm lost everywhere m is 28.14 and r 20.93, which still passes. Seven to nine clicks pass only without horns. The marble is not covered.

## Literature

- Hearn and Demaine, *PSPACE-Completeness of Sliding-Block Puzzles and Other Problems through the Nondeterministic Constraint Logic Model of Computation*, https://arxiv.org/abs/cs/0205005. Theorems 5, 6 and 9 give hardness for planar AND/OR graphs. Read as a summary of the text.
- *Reachability of Independent Sets and Vertex Covers*, https://arxiv.org/html/2510.24226v1. Its introduction lists known hardness of token sliding and jumping. Read as a summary; authors not noted.
- Keister, locking disc puzzle, https://patents.google.com/patent/US3637215. Discs in a row with the same neighbour rule. Read as a summary.
- Searches for two-shaft interlocks found no result on half positions.

## Scripts

- `lab/bitten_discs.py`: formulas, table for Elbow Room, ring example. `free_bites` misses the shared positions above.
- `lab/test_bitten_discs.py`: tests. They passed in spite of the gap, because random designs rarely have both discs with close bites and a large f.
- `t1.py`: first numeric check of g(g(a)) >= a and of the ring limit.
- `t2.py`: finds the shared positions.
- `orsearch.py`: looks for an OR disc at a T-junction with 4, 8 or 12 clicks. None found with its strict test. The OR disc in the note has neighbours at 120 degrees.

## Next step

Describe the free set when both discs have two bites near the lens, with holes. Then decide whether the extra free part always hangs together with the click complex. If so, Theorem B can be repaired. Start with Elbow Room's numbers, where a check with intervals may show that the extra part is empty.
