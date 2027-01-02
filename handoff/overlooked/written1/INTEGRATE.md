# Two written proofs are now in Lean

**The changes to existing files are now part of `../merged.patch`.** The older patch that this page calls `changes.patch` is kept as `../raw/old_patches/written1.patch`. It was made for an older commit.

ButtonColors.lean and PocketCube.lean are Lean-accepted. Each proves the whole claim of its row in research/families.csv, so both rows change from proof to lean. No gap was found in either written proof.

Base: origin/main at 8bc63da. changes.patch holds every edit of an existing file.

## Files

| File | Status |
|---|---|
| proofs/ButtonColors.lean | Lean-accepted. Claim delay_colors, research/boards/delay_colors.md. No imports. About 6 seconds. |
| proofs/PocketCube.lean | Lean-accepted. Claim whole_faces, research/universal/hole_free.md. Imports StepGraphs. About 1 to 2.5 minutes. |
| changes.patch | Edits of index/lean.csv, index/theorems.md, research/families.csv, research/README.md, the two notes and audit/lean_audit.md. |

Both were compiled with Lean 4.12.0 in their final form. They contain no sorry, no native_decide and no Mathlib. Axioms of all 95 theorems together: propext, Classical.choice, Quot.sound.

## What is proved

**ButtonColors.** Every button permutes finitely many slots and every slot has a color. A rule with finitely many states says which color to show after every sequence of at most H presses.

* exact: the recurrence of the note gives the fewest slots of each color, and one set of buttons attains all these minima at once.
* region: a supply of slots is enough exactly when no color is below its minimum (finitely many colors).
* same_iff: two states are in one class exactly when no sequence of the remaining length tells them apart.
* last_button: to show which of two buttons was pressed last through H+1 presses takes exactly 2^H slots of each color.
* ordered_counts and six_meets: the small example of the note, a before b, with 3 red and 3 green slots at H=3 and 4 and 6 at H=4.

Not covered: growth for large H (delay_growth), the closed pattern formula (delay_pattern), buttons that undo themselves (flip_colors), cost of routes, hardware.

**PocketCube.** Three joined rods, one step changes one coordinate by one, and three flat mazes decide which positions are legal.

* table_cube: for every table with p columns and q rows the three drawn mazes, with 2p+3, 4p-1 and 3q-1 positions, are each in one piece and play exactly the graph of the table.
* whole_faces: every graph with n vertices, without loops and without two edges of the same start and end, with 2n+3, 4n-1 and 3n-1 positions. Two mazes depend only on n.
* simple_plain: the same for simple graphs in elementary words.
* every_graph: loops and parallel edges too, with n+m in place of n for m edges. The note needs fewer.
* A triangle in a box of 9 by 11 by 8 satisfies the hypotheses. A second example shows one pocket open with its mark and closed without it.

Not covered: least sizes, the smaller table from a vertex cover, the second design in lab/hole_free.py, the version with loose walls, the bound on the area, the statement that one maze without a hole allows nothing but graphs, rods with thickness, bending. Nothing has been printed.

handoff/puzzle-motion-3/hole_free_lean/proofs/HoleFreeBars.lean is a different theorem. It uses hidden sliders and three positions of one bar. This file uses no hidden part and longer bars.

## Rows

index/lean.csv, in alphabetical place

~~~
ButtonColors,exact region same_iff last_button,"A color rule followed for H presses of reversible buttons: one count for each class of states that the remaining presses cannot tell apart gives the fewest slots of every color, and one machine attains all of them at once; showing which of two buttons was pressed last takes exactly 2^(H-1) slots of each color for H at least one",,O cost
PocketCube,table_cube whole_faces simple_plain every_graph,"Every finite graph is exactly the map of moves of three joined rods whose three flat mazes are each in one piece; n vertices of a simple graph need 2n+3, 4n-1 and 3n-1 positions and only one maze depends on the edges",StepGraphs,M T
~~~

research/families.csv, only the evidence changes

~~~
delay_colors,Minimum number of positions per color,boards/delay_colors.md,Count by remaining suffixes,control,one token with a fixed color per slot,permutation buttons,output on every word through H,simulate an arbitrary deterministic rule,positions of each color,lean,coarsening the remaining suffix partition gives simultaneous minima for all colors,finite horizon with complete commands and no external memory,delay_slots delay_growth delay_pattern flip_colors slot_peak
whole_faces,Every finite graph from three flat faces in one piece,universal/hole_free.md,The pocket cube,motion,three joined rods in a box with three flat mazes,move the rods by one step,all three positions,play any finite graph with no loose piece of wall,positions in each direction,lean,2n+3 and 4n-1 and 3n-1 positions suffice for a simple graph with n vertices and two faces depend only on n,ideal rods and exact cells with no claim of least size and nothing printed,one_maze_lean knot_cube small_cubes
~~~

index/theorems.md, replaces the entry. There is none for ButtonColors because that file lists only theorems that serve the universal theorem.

~~~
### whole_faces
- status: lean
- where: proofs/PocketCube.lean `table_cube` `whole_faces` `simple_plain` `every_graph`; research/universal/hole_free.md; lab/hole_free.py
- says: Every finite graph is the map of moves of three joined rods in a cube whose three faces are each one piece. With n vertices 2n+3, 4n-1 and 3n-1 positions suffice, and two faces depend only on n. If just one face has no hole, nothing but graphs occurs.
- limits: The third face has one open room. The sizes are not claimed to be least. With loops or parallel edges the Lean theorem puts the number of vertices plus edges in place of n. The last sentence, that nothing but graphs occurs, is written and not in Lean.
- for: M T
~~~

audit/lean_audit.md, at the end of the table. The verdicts come from the author of the two files, so a second reader should confirm them. The sentence at the top of that file now says seventeen in place of fifteen.

~~~
| [ButtonColors](../proofs/ButtonColors.lean) | exact; region; same_iff; last_button | delay_colors | coarsening the remaining suffix partition gives simultaneous minima for all colors (finite horizon with complete commands and no external memory) | matches | same_iff joins the class test to "no word of the remaining length tells the states apart". The rule has finitely many states. The closed pattern formula and the growth rates stay on paper. |
| [PocketCube](../proofs/PocketCube.lean) | table_cube; whole_faces; simple_plain; every_graph | whole_faces | 2n+3 and 4n-1 and 3n-1 positions suffice for a simple graph with n vertices and two faces depend only on n (ideal rods and exact cells with no claim of least size and nothing printed) | matches | every_graph adds loops and parallel edges with n+m in place of n. A triangle satisfies the hypotheses. The smaller tables and "nothing but graphs" stay on paper. |
~~~

research/README.md, two rows get a link

~~~
| Can three flat mazes in one piece play every graph? | [Mazes that do not fall apart](universal/hole_free.md) · [Lean proof](../proofs/PocketCube.lean) · [The smallest cubes](universal/hole_free_small.md) · [Knotted ones](universal/knot_cube.md) |
| Can each outcome color achieve its own minimum at once? | [Finite memory prices](boards/delay_colors.md) · [Compiler](../lab/delay_colors.py) · [Lean proof](../proofs/ButtonColors.lean) |
~~~

index/known.md: nothing to add. No new source was used.

## Check

~~~sh
git apply <this folder>/changes.patch
cp <this folder>/proofs/*.lean proofs/
python3 -B lab/check_station.py --only ButtonColors PocketCube --quiet
python3 -B lab/index.py --check
python3 -B lab/catalog.py --check
~~~

All three checks passed with these files and rows in place. lab/check_station.py audits files without an entry in CLAIMS too, so none is needed.

## The next 15 candidates

Claims with evidence proof and no Lean file in research/boards, universal, observation and background, best first. "Read" means that the part of the note with the proof was read for this list. The number of citing rows counts the column related of research/families.csv.

| | Claim | Note | Why it is worth doing |
|---|---|---|---|
| 1 | flip_colors | boards/flip_colors.md | Read. Fewest slots of every color when each button undoes itself. The lists and the class test of ButtonColors.lean carry over, only the pairing step is different. Cited by 4 rows. |
| 2 | delay_pattern | boards/delay_colors.md | Read. Closed formula for the slots that show an ordered pattern. Short induction on the recurrence of ButtonColors.lean. |
| 3 | echo_reader | observation/sensor_bounds.md | Read. Largest number of labels that a memory of M states can use with k^d clues, n at most M times min(k^d, M-1). Short pigeonhole and an explicit reader. |
| 4 | audit | background/connections.md | Read. With at most t wrong answers m(t+1)+t questions suffice when each may depend on the last answer, and m(2t+1) when all are fixed before. Clean argument with an opponent. Cited by 6 rows. |
| 5 | decks | universal/realization.md | Read. One ball between two punched decks plays every finite reversible graph. A version with single cells is short, the continuous ball stays on paper. Cited by 5 rows. |
| 6 | restore, restore_color | boards/context_models.md | Read. When one part can replace another without any puzzle noticing, and the fewest extra signals as a number of colors of a graph. Very short. |
| 7 | solution_capacity | universal/solution_size.md | Read. Largest odd number of shortest wins for a given number of states. Short exchange argument on top of BlockMinimum.lean. |
| 8 | branch_dfa, branch_sink | boards/branch_dfa.md | Read. First size at which one extra way back is forced. The counting bound and the examples are finite. The criterion itself needs a step from linear programming. |
| 9 | slot_peak | boards/slot_peak.md | Read. The most expensive rule for reversible buttons. Cited by 6 rows. PeakCharge.lean and PeakPath.lean hold two steps, the duality step and the forced single path are missing. |
| 10 | fork_reader, fork_marks | background/sprint_links.md | Read. Base price for correct scoring against the price that forbids stepping back, and the fewest marks for each price. Explicit small boards and short counting. |
| 11 | cover_count | universal/topological_computation.md | Read. Fewest copies of each station when a referee looks only now and then. The upper bounds are easy, the lower bound without loops is longer. |
| 12 | slot_color, switchboard | observation/sensor_bounds.md | Read. Fewest labels for one hidden step equal a number of colors of a graph, or q^q. A few lines each. |
| 13 | late, capture | background/universal_limits.md, observation/sensor_bounds.md | late read, capture statement only. 2^n memory states when the question comes after the clues, and two with one timing signal. One pigeonhole step. |
| 14 | dock_partitions | boards/dock_partitions.md | Read. A 5 by 6 table that needs five docks although both quick tests say four. The proof uses column spaces, so an argument with cells only would have to be found. |
| 15 | memory_cuts | boards/memory_cuts.md | Read. Seven junctions although each of two memory banks alone needs three. Small finite core. The known part is a finite check, the open question on the relative cost in open_questions.md is different. |

Three that look short are not. mirror_light needs the signature of a real matrix, spine_gap uses a random graph, and knot_cube needs topology beyond PocketCube.lean.

clique_box (universal/universal_puzzle_prior.md) is left out because CliqueBox.lean exists in handoff/open-questions/written-to-lean.

Several base claims stay proof in the ledger although Lean proves them, because the Lean part has a row of its own. Examples are spine with StationTheorem.lean and solution_size with BlockMinimum.lean. They need no new file.
