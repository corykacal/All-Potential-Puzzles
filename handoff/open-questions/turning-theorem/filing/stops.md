# Filing note: where a partial turn can stop

Files: `proofs/TurningStops.lean`, `research/universal/turning_stops.md`, `lab/turning_stops.py`, `lab/test_turning_stops.py`.
To check the Lean file, join `proofs/FourSelectors.lean` and `proofs/TurningStops.lean` in this order and run Lean 4.12 on
the result. It takes about half a minute. The tests take about 15 seconds.

## For index/theorems.md

### turning_stops
- status: lean
- where: proofs/TurningStops.lean `stop_carries` `next_exact` `start_read` `reach_stops` `outside_free` `axis_free` `helicopter`; research/universal/turning_stops.md; lab/turning_stops.py
- says: In a ball cut by circles let cap i turn by any angle. Another turn j whose circle enters cap i is open afterwards exactly when the turn carries one of the present circles onto circle j, that circle was wall inside cap i, and circle j was wall outside it. So both axes have the same distance from axis i and the same depth, and the angle is the one between them around axis i. From the start the two conditions on walls hold by themselves, so the list is read from axes and depths alone. After n turns by any angles all next stops belong to a list of 2m^2 2^n angles for m cuts. For the twelve edge axes of the Helicopter Cube the stops from the start are exactly 0, 180, 70.53 and 109.47 degrees in both directions, at every depth at which neighbors overlap.
- limits: Lean covers circles on the sphere and takes "open" as "the whole circle is wall". That this means no piece is crossed is a short written proof, as are planes, cones, other surfaces inside a solid and carved shapes. One turn moves at a time.
- needs: FourSelectors
- for: M T

### stops_of_standing_turns
- status: written
- where: research/universal/turning_stops.md
- says: If several turns with disjoint regions stand partway, another turn is open exactly when each of them, taken alone, is at an angle on its own list for that turn and the rest of the cut is wall. Two caps whose circles cross cannot both turn at the same moment in a full ball.
- limits: The second part is for two turns, and assumes that no two walls are tangent at the crossing points. Motions with more moving zones are open.
- needs: turning_stops
- for: M

### number_of_stops
- status: written
- where: research/universal/turning_stops.md; lab/test_turning_stops.py `test_largest_list`
- says: With m axes and positive depths one turn has at most (m-1)(m-2)+1 stops from the start, and this is attained for every m from 3 on. All turns together have at most 2m^(5/2)+32m^2+m stops.
- limits: The second bound is probably not sharp.
- needs: turning_stops
- for: limit

## For index/lean.csv

TurningStops,three_points stop_carries next_exact start_exact start_read next_stops reach_stops outside_free axis_free helicopter helicopter_matrix helicopter_overlap,"In a ball cut by circles a partial turn opens another turn exactly when it carries a present circle onto the circle of that turn with both parts of that circle wall; so the stops are a finite list read from axes and depths, exact from the start, and after n turns by any angles at most 2m^2 2^n; the Helicopter Cube has exactly the stops with cosine 1, -1, 1/3 and -1/3; that open means no piece is crossed and the passage to solids are written only",FourSelectors,M T

## For research/families.csv

turning_stops_table,Stops of the standard axis systems,universal/turning_stops.md,The standard axis systems,motion,axes of the faces corners and edges of the five regular solids with equal depths,turn one cap by any angle,one partial turn from the start,open another turn,stops,census,only edge axes of the cube and the axes of icosahedron faces and edges have stops that do not keep the axis system,caps of one depth and the first turn from the start only,turning_stops discrete_turns

## For index/known.md

### designers_stops
- cite: M. Galla, Jumble Prism: Shape Space Exploration and Puzzle Analysis, 2021, https://www.twistypuzzles.com/cgi-bin/link.cgi?link=4907 and T. Frisby, A Graph Theory Approach to Permutation Puzzle Design, https://mail.twistypuzzles.com/articles/other-graphtheory-permutations/A%20Graph%20Theory%20Approach%20to%20Permutation%20Puzzle%20Design%20v1.pdf
- says: Designers list for each axis the angles at which it may stop so that another may turn. The Jumble Prism has five, with cosines 1, 1/8 and -3/4. Its shapes form a graph of 495 shapes.
- read: secondary
- gives: Stops as a working tool, and published numbers that the rule of `turning_stops` reproduces.
- limits: The angles are stated without a rule or proof.
- use: Check a list of stops against it.
- for: example
- where: research/universal/turning_stops.md

### helicopter_simulator
- cite: Twisty-Lab, notes on the Helicopter Cube, https://github.com/Mjx121418/Twisty-Lab/blob/main/docs/helicopter-model.md
- says: The six stops are multiples and sums of arccos(1/3) and half turns. The turn about (1,1,0) has a matrix of fractions with denominator 3. The icosahedron with turning faces has a stop at 44.477512 degrees.
- read: secondary
- gives: Exact arithmetic for positions of the Helicopter Cube.
- limits: No derivation of the angles.
- for: example
- where: research/universal/turning_stops.md

Change `jumbling_solids`: the article by O. van Deventer and B. Cohen, Twisty Puzzles that Jumble, 2010, https://mail.twistypuzzles.com/articles/other-twistypuzzlesthatjumble, defines "jumble" and gives 70.5 degrees for the Helicopter Cube. Add research/universal/turning_stops.md to its `where` line.

`twisty_joints`, if it has an entry: the paper of Sun and Zheng could not be opened and was not read for this note.

## For index/dead_ends.md

Nothing tried here failed.

## For research/open_questions.md

New rows:

| [Which motions move several zones at once?](universal/turning_stops.md) | Two caps whose circles cross cannot turn at the same moment in a full ball. Stops of one turn at a time are a finite list (`turning_stops`). | (M) Show that every motion of finitely many pieces that fill a ball is a sequence of turns about circles that do not cross. Compare relative velocities at a corner of the moving zones. |
| [How many stops can all turns have together?](universal/turning_stops.md) | One turn has up to (m-1)(m-2)+1. All together have at most about 2m^(5/2). | (limit) Count triangles with two equal sides among m points of a sphere, or find axes with more than m^2 log m stops. |

Row to change, "When does a twisty solid need endless cuts?": add that the extra stops are now known for every position (`turning_stops`), so the turns to be listed can be read from the axes.

## For research/universal/subtheorems.md, item 2 (parts that turn)

The last paragraph asks for a finite list of stops read from the axes and cuts, a proof that every motion is a walk between
them, and a bound on their number. The list is `turning_stops` (TurningStops.lean). The walk is in StopLists.lean, for caps
that cross or are apart. The number is in `number_of_stops`. Replace the paragraph by these three links. Still open: motions
in which more than two zones move at once.

## For research/background/rotations.md

After "A Helicopter Cube also stops at about 70.5 degrees": link to research/universal/turning_stops.md for the rule.
