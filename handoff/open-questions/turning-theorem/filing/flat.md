# Filing note: flat puzzles of overlapping discs

Files: `proofs/FlatDiscStops.lean`, `research/universal/flat_disc_stops.md`, `lab/flat_disc_stops.py`, `lab/test_flat_disc_stops.py`.
To check the Lean file, join `proofs/FourSelectors.lean` and `proofs/FlatDiscStops.lean` in this order and run Lean 4.12 on the result. It takes about 20 seconds.
The tests take about ten seconds. `python -B lab/flat_disc_stops.py --check` runs the longer searches in two to three minutes.
Link the note from research/README.md under universal.

## For index/theorems.md

### flat_stop_list
- status: lean
- where: proofs/FlatDiscStops.lean `stop_list` `later_stop` `finitely_many_stops` `free_iff` `three_points`; research/universal/flat_disc_stops.md
- says: In a flat puzzle of overlapping discs, turn one disc partway. It lets an overlapping disc go exactly when the turn carries the center of some disc with the same radius onto the center of that disc. So the useful stops are the angles between centers that are equally far from the turning center and have equal radii, and a compass finds them. In every later position the same holds for the circles that are then cut all along inside the disc, and there are finitely many useful stops. A disc can turn exactly when each overlapping disc lets it go.
- limits: Discs turn about fixed centers and the cuts are exact circles. Play, bites and sliding are not covered. Layouts are finite in Lean.
- needs: full_stop_list
- for: M T

### clean_discs
- status: written
- where: research/universal/flat_disc_stops.md; proofs/FlatDiscStops.lean `clean_forever` `inside_clean`; lab/flat_disc_stops.py `check_clean`
- says: Stops of a flat disc puzzle never leave anything blocked exactly when around every disc the neighbors of equal distance and radius form regular polygons with one number of corners. Then the cuts never change. For equal radii the number is at most 6, number 6 gives exactly the triangular lattice, and crowded squares give exactly the square lattice. All other clean layouts are glued from separate stars, may have number 5 and need not fit a lattice. With different radii every number occurs. In a finite clean layout the outermost discs never turn usefully, so a finite puzzle in which every disc turns has a stop that blocks something, unless it has extra cuts at the start.
- limits: Lean has the step from clean to unchanged cuts and the case of a layout inside a clean one. The description by polygons and the classification are written and were checked on 19,371 sets of equal discs. No disc lies inside another.
- needs: flat_stop_list
- for: limit example

### regular_disc_stops
- status: written
- where: research/universal/flat_disc_stops.md (Theorem 8); lab/flat_disc_stops.py `check_units`
- says: Two overlapping discs with cuts made by turns of 1/n and 1/m never have a useful stop at an irregular angle. All useful stops are multiples of 1/N, where N is the least common multiple of 2, n and m. The radii do not matter, even if endless cuts are needed. The same holds for discs at points of a regular pattern when overlapping discs are always one unit apart, such as rings at the corners of a regular polygon.
- limits: Says nothing about the number of cuts. It fails when overlapping discs have other distances.
- needs: flat_stop_list
- for: limit example

### smallest_partial_stop
- status: written
- where: research/universal/flat_disc_stops.md (Theorems 9 and 10, section 6); proofs/FlatDiscStops.lean `row_stops` `row_rigid` `four_legal` `four_cycle` `irregular`; lab/flat_disc_stops.py
- says: When no point lies inside three discs and no disc has a regular turn, stopping partway changes what can be reached exactly when the layout contains three equal discs in an equilateral triangle or four discs in a row of equal steps with alternating radii, bent by any angles. Of three discs only that triangle works, with radius at most the distance over the square root of 3. So four discs and seven pieces are the least for an irregular angle. The bent row has 24 positions, the rhombus with corners (3, 0), (0, 4), (-3, 0), (0, -4) and radius 2.8 has 8 pieces and 540. A disc with half turns and one irregular stop needs six discs and gets 120 arrangements in place of 12.
- limits: Lean has the stops of the bent row, the four turns that cycle its lenses and the irregular angle. The general test is written and agrees with 400 random layouts. The counts of positions are complete searches in exact arithmetic. Layouts with triple overlaps and more than three discs are open. Nothing was printed.
- needs: flat_stop_list
- for: example limit

`full_stop_list` stands for the entry of proofs/StopLists.lean (`stop_list_complete`). Use the name under which it is filed.

## For index/lean.csv

FlatDiscStops,stop_list later_stop finitely_many_stops free_iff clean_forever inside_clean row_stops row_rigid four_legal four_cycle irregular,"In a flat puzzle of overlapping discs a partial turn of one disc lets another go exactly when it carries a center onto that center and the radii agree; the same in every later position, with finitely many stops; layouts in which every stop clears everything keep their cuts forever; four discs of radius 6 at (-6 8) (0 0) (10 0) (16 8) do nothing with full stops alone, and with the stop of cosine -3/5 four legal turns cycle the three lenses; that angle is no fraction of a turn",FourSelectors,M T

## For research/families.csv

flat_disc_stops,Where a turning disc can usefully stop,universal/flat_disc_stops.md,The criterion,motion,overlapping discs in a tray,turn a free disc by any angle,pieces cut by the circles,rearrange the lenses,positions,lean,useful stops are angles between centers of equal distance and equal radius and the smallest irregular puzzle has four discs and seven pieces,test for triple overlaps open and general classification written only,discrete_turns

## For index/known.md

Change `two_disc_jumbling`:
- gives: add "Its turns are fixed. `regular_disc_stops` shows that for two discs stopping in between adds nothing."
- limits: replace the sentence on Wu by "Wu (TU Delft thesis, 2025) has an entry of its own."
- where: add research/universal/flat_disc_stops.md

### three_disc_groups
- cite: Wu, Compound symmetry groups, bachelor thesis, TU Delft 2025, https://repository.tudelft.nl/record/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948
- says: Discs turn by fixed fractions 1/n of a circle. The theorems are about two discs. For three discs at the corners of an equilateral triangle the radii at which pieces become endless are estimated by search. Conjecture 1 says that the group is finite for every radius exactly when the least common multiple of the three orders is 2, 3 or 6.
- read: extracts on the theorems and on three discs
- gives: A question and numbers for three discs. One half of the conjecture is `discrete_turns`: such turns keep a triangular lattice.
- limits: The other half is open there. Stops in between are not treated.
- use: Cite it for three discs with fixed turns.
- for: example
- where: research/universal/flat_disc_stops.md

### jumbling_named
- cite: van Deventer and Cohen, Twisty puzzles that jumble, 2010, https://mail.twistypuzzles.com/articles/other-twistypuzzlesthatjumble
- says: A puzzle jumbles when no extra cuts make every turn possible at all times. Examples are the Helicopter Cube with its stop of about 70.5 degrees and flat puzzles of circles.
- read: extracts
- gives: The definition used by designers and a flat example with two circles.
- limits: No proof and no rule for finding stops.
- use: Cite it for the word jumbling.
- for: example
- where: research/universal/flat_disc_stops.md

### kronecker_units
- cite: Kronecker, Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten, Journal für die reine und angewandte Mathematik 53 (1857) 173-175
- says: If a root of an integer polynomial with leading coefficient 1 and all its conjugates have length 1, it is a root of unity.
- read: standard textbook fact, paper not read
- gives: Turns between points one unit apart in a regular pattern are regular.
- use: Apply it when stops must be shown to be fractions of a turn.
- for: limit
- where: research/universal/flat_disc_stops.md

## For index/dead_ends.md

### clean_means_lattice
- tried: Classify the flat disc puzzles without blocking stops as parts of lattices, by the argument that limits the symmetries of crystals.
- why: The condition is local. Stars with five or more neighbors that do not overlap each other can be glued to other discs. Seven equal discs already give orders 5 and 2. Three rows with spacings 1, 1.1 and an irrational number between 1 and 1.2 fit no lattice, and every disc turns.
- where: research/universal/flat_disc_stops.md
- instead: clean_discs
- for: limit

## For research/open_questions.md

New rows, under puzzle ideas or background:

| [When does stopping partway matter if three discs share a point?](universal/flat_disc_stops.md) | Without triple overlaps the test is short: an equilateral triangle of equal discs or four discs in equal steps (`smallest_partial_stop`). For three discs the answer is known for every radius. | (example) Search all layouts of four equal discs on a small grid with `later_stops` in `lab/flat_disc_stops.py`, and look for the patterns that matter. |
| [Is the rhombus of four discs fun?](universal/flat_disc_stops.md) | Four equal discs of radius 2.8 at (3, 0), (0, 4), (-3, 0), (0, -4) make 8 pieces and 540 positions. Every disc stops at an irregular angle. Nothing was drawn or printed. | (example) Draw it on a screen with marks at the stops, count the farthest position and try it with a few people. |

Row to change, "When does a twisty solid need endless cuts?": add that for two discs stops in between are always regular angles (`regular_disc_stops`).

## For index/plain_words.md

- turn, twist, rotate, dial, wheel, roll, spin: add flat_stop_list smallest_partial_stop
