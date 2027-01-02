# Filing note: which in-between stops dials need

Files: `proofs/DialStops.lean`, `research/universal/dial_stops.md`, `lab/dial_stops.py`, `lab/test_dial_stops.py`.
To check the Lean file, join `proofs/GridMotion.lean` and `proofs/DialStops.lean` in this order and run Lean on the result. It takes about 20 seconds. The tests take about 10 seconds.

## For index/theorems.md

### dial_stops
- status: lean
- where: proofs/DialStops.lean `turning_iff_steps` `test_exact` `one_turn` `test_iff_valleys` `clicks_capture` `reach_clicks` `legal_open` `legal_closed`; research/universal/dial_stops.md; lab/dial_stops.py
- says: Dials and sliders on fixed axles block each other in pairs, and every blocked set is a union of arc times arc. Continuous turning of many dials at once joins two arrangements exactly when a walk joins their cells in which one dial at a time enters a neighboring cell. The cells are the ends of the arcs and the arcs between them. A list of stops is safe in all machines made of these dials exactly when every valley has a stop, a valley being a run of positions where a dial blocks less than on both sides. Three dials show every failure. Whole clicks that pass this test join the same arrangements as continuous turning. A program gives the stops and a motion that clicks miss.
- limits: Axles are fixed and collisions come in pairs. Touching has to be allowed everywhere or blocked everywhere. That thin walls give arcs is written only. For one single machine fewer stops can do, and a finite search decides.
- needs: grid_motion
- for: M T

### dial_clicks_keep_loops
- status: written
- where: research/universal/dial_stops.md section D; lab/test_dial_stops.py
- says: When touching is allowed and every valley of every dial has a click, the cube complex of the clicks is homotopy equivalent to the whole continuous space of legal arrangements. So clicks also keep loops and higher holes.
- limits: Sets made of arcs only. For other collision sets see `crossbar_grid`.
- needs: dial_stops
- for: M

### pairs_not_enough
- status: lean
- where: proofs/DialStops.lean `pairs_not_enough`; research/universal/dial_stops.md section E; lab/dial_stops.py
- says: There are three dials with two clicks each such that whole clicks capture every two of them and not all three. Written: for every n at least 3 there are n dials of which every n - 1 are captured and all n are not. The valley test needs only two partners of a dial at a time.
- limits: The family for all n is written and tested for n up to 5. A machine with six stops in all is given in the note, and a search finds none with five among three sliders.
- needs: dial_stops
- for: M limit example

### joint_turn_price
- status: lean
- where: proofs/DialStops.lean `staircase` `exact_turns`; research/universal/dial_stops.md section G
- says: Let n parts turn together with clearance c in every angle while the fastest part travels L. Let Q be L/(2c) rounded up. Then (n-1)Q+1 turns of single parts do the same, and for parts that mesh with play 2c this number is exact. Stops at distances of 2c on every dial are enough for every motion with clearance c, and larger distances are not.
- limits: Lean starts from Q+1 arrangements on the way with a legal box between neighbors. That a motion with clearance c gives them, and the statement on stops, are written.
- for: M cost bound

### one_touching_group
- status: lean
- where: proofs/DialStops.lean `one_group`; research/universal/dial_stops.md section F
- says: Let finitely many parts of any shape move at once in independent ways, with collisions in pairs. The motion can be replaced by finitely many moves of single groups of touching parts along the old motion. Written: for two dials with algebraic shapes, single turns are enough, with one bound for all motions, exactly when every thin part of the legal set is horizontal or vertical and every wedge of it contains a horizontal or vertical line from its tip. Otherwise finitely many joint turns have to be added (Theorem H).
- limits: Each group can need to move as a whole, as gears without play do. The exact condition for three and more dials is open.
- for: M limit

## For index/lean.csv

DialStops,turning_iff_steps test_exact one_turn test_iff_valleys clicks_capture reach_clicks pairs_not_enough staircase exact_turns one_group,"Dials that block each other in unions of arc times arc: continuous turning of many dials is a walk through finitely many cells with one dial moving at a time; clicks are safe in every machine of these dials exactly when every valley of what a dial blocks has a click; such clicks capture every motion; three dials of which every two are captured by clicks and all three are not; n meshing parts need exactly (n-1)Q+1 single turns; parts of any shape move one touching group at a time",GridMotion,M T

## For index/known.md

### clearance_grid
- cite: Dayan, Solovey, Pavone, Halperin, Near-optimal multi-robot motion planning with finite sampling, https://arxiv.org/abs/2011.08944
- says: If robots have clearance, a finite grid of samples for each robot contains a motion at most 1+e times as long as the best one with this clearance (Theorem 4). The motion in the proof moves one robot at a time.
- read: abstract and Theorem 4 in summary
- gives: The nearest earlier statement to `joint_turn_price`. It counts stops, not moves.
- limits: No count of moves, and no lower bound that fits it.
- use: Cite it when a joint motion is replaced by moves of single parts.
- for: T cost
- where: research/universal/dial_stops.md

### substitutable_values
- cite: Freuder, Eliminating interchangeable values in constraint satisfaction problems, AAAI 1991, https://mlanthology.org/aaai/1991/freuder1991aaai-eliminating; Brightwell and Winkler, Hard constraints and the Bethe lattice, https://arxiv.org/abs/math/0304468
- says: A value can be dropped when another value leaves every neighbor at least as much room. A graph folds to a point in this way exactly when all its colorings of every finite board are joined by single changes (Theorem 8.1 of the survey by Brightwell and Winkler).
- read: theorems
- gives: The form of `dial_stops`: test one part, and know all machines. There the values lie on a circle and steps go to neighbors only.
- limits: No order on the values, so nothing about turning past a value.
- use: Look here first when stops or positions shall be merged.
- for: M
- where: research/universal/dial_stops.md

### two_arm_diagram
- cite: O'Donnell and Lozano-Perez, Deadlock-free and collision-free coordination of two robot manipulators, ICRA 1989, https://www.scilit.net/publications/9b36292024daa0edd5236a5e7cc6ca88; LaValle, Planning Algorithms, section 7.2, https://lavalle.pl/planning/node325.html
- says: The progress of two arms on fixed paths is a point in a square with blocked regions. For more robots the blocked set is a union of cylinders over pairs.
- read: abstract and section 7.2
- gives: The picture behind `dial_stops`.
- limits: The square is searched on a grid. Which grid lines are needed is not asked.
- use: Cite it for the space of several parts on fixed tracks.
- for: M
- where: research/universal/dial_stops.md

The entries for Ghrist and LaValle (nonpositive curvature) and for Joskowicz and Sacks (computational kinematics) are in known.md. Add research/universal/dial_stops.md to their `where` lines.

## For index/dead_ends.md

### check_dials_in_pairs
- tried: Test for every two dials alone that whole clicks capture all motion, and conclude it for the whole machine.
- why: A dial can wait between two clicks for two partners at once. Each partner alone would let it wait at a click.
- where: research/universal/dial_stops.md section E; proofs/DialStops.lean `pairs_not_enough`
- instead: The valley test of `dial_stops`, with every two partners of a dial together.
- for: M

## For research/open_questions.md

Row to change, "Which flips can a half-turned wheel spoil?": no change needed. `pairs_not_enough` shows that a wheel between two clicks can matter even without flips when its two partners are linked. In Hourglass the test of `crossbar_retract.md` excludes this.

New row:

| [When are single turns enough for three meshing dials?](universal/dial_stops.md) | For two dials with curved rules the exact condition is known: thin parts of the legal set have to be horizontal or vertical, and every wedge has to contain such a line from its tip. For more dials no test near a single point can be exact, because a gear can be slid out of mesh, turned and slid back. | (M) Find the exact condition for three dials of which only two can touch. Ask which groups of dials can be brought apart by single turns from every point where they mesh. |

## For index/plain_words.md

Add `dial_stops pairs_not_enough` to the line "turn, twist, rotate, dial, wheel", `joint_turn_price one_touching_group` to a line for "gear, mesh, play, backlash", and `dial_stops` to "stop, click, detent, halfway".
