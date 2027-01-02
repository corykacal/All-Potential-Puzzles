# Entries to file for the census of raw puzzle types

Files: `research/universal/raw_type_census.md`, `proofs/CorridorForm.lean`, `lab/raw_types.py`, `lab/raw_types_puzzles.py`, `lab/raw_types_holes.py`, `lab/raw_types.csv`, `lab/test_raw_types.py`. Link the note from `research/README.md`. The Lean file is checked with Lean 4.12.0 and the test passes.

## For index/theorems.md

### corridor_form
- status: lean
- where: proofs/CorridorForm.lean `corridor_iff`, `switches`; research/universal/raw_type_census.md
- says: A puzzle whose moves can all be undone can be matched move by move with a straight corridor of D+1 rooms exactly when no move leaves the number of moves still needed unchanged, this number is never more than D, and every position below D has a move that makes it one worse. A row of n switches is the corridor of n+1 rooms.
- limits: The matching keeps solution lengths and dead ends. It forgets how many wrong moves there are and how many solutions.
- for: example

### wolf_is_rings
- status: lean
- where: proofs/CorridorForm.lean `wolf_is_rings`; research/universal/raw_type_census.md
- says: The wolf, goat and cabbage puzzle matches, move by move, the puzzle with three Chinese rings of which only the last is on. Seven crossings answer seven ring moves.
- limits: Number of positions, number of solutions and names of moves are not kept.
- for: example

### puzzle_census
- status: computed
- where: research/universal/raw_type_census.md; lab/raw_types.py; lab/raw_types_puzzles.py; lab/raw_types.csv; lab/test_raw_types.py
- says: Among 128 small real puzzles from 20 physical families 112 are different as exact copies, 96 when each move is answered by exactly one move, and 6 when moves are free. 48 are corridors in disguise. Three pancakes, three books and the 2 by 2 by 1 cube are the same puzzle.
- limits: The sample was chosen by hand and has at most 181,440 positions per puzzle.
- for: example
- needs: corridor_form

### six_features
- status: computed
- where: research/universal/raw_type_census.md; lab/raw_types_holes.py
- says: Six plain features of a puzzle give 96 combinations. 24 are impossible, because loops that come only from swapping two moves are never odd. The other 72 all occur. 31 occur in the sample and 41 in puzzles with at most seven positions.
- limits: The impossibility has a written proof. Sizes up to five are smallest among puzzles with at most three pieces. Sizes six and seven are only the smallest found.
- for: example bound
- needs: puzzle_census

### snap_rings
- status: written
- where: research/universal/raw_type_census.md
- says: If Chinese rings can always be pushed on but come off only under the usual rule, n rings that are all on have one shortest solution with n^2/2 moves rounded up. The usual rings need about 2^(n+1)/3.
- limits: No mechanism is designed. That the puzzle can never be lost and has no loops besides swaps is computed for n up to 6.
- for: example cost

## For index/known.md

### problem_isomorphs
- cite: Gunzelmann and Blessing, Why Are Some Problems Easy? New Insights into the Tower of Hanoi, 2000, https://escholarship.org/content/qt1z35z517/qt1z35z517.pdf?t=recjkx
- says: Hanoi and two retellings with the same rules differ strongly in difficulty for people.
- gives: The same raw puzzle can be easy or hard depending on its body. It does not treat puzzles that are equal only after merging positions.
- for: example
- where: research/universal/raw_type_census.md

### hanoi_and_spinout
- cite: Merrill and Van, A Tale of Two Puzzles, 2010, https://sites.science.oregonstate.edu/math_reu/proceedings/REU_Proceedings/Proceedings2010/2010MerrillVan.pdf
- says: The positions of SpinOut follow the binary Gray code (Theorem 4.6). The paper joins it with Hanoi in one combined puzzle.
- gives: The sequence used for the rings in the census. It states no equality between the two puzzles.
- for: example cost
- where: research/universal/raw_type_census.md

### unique_parts
- cite: Sabidussi, as cited in Section 2 of https://arxiv.org/pdf/1308.2101
- says: Every connected graph is a Cartesian product of prime graphs in one way only.
- gives: The independent parts of a reversible puzzle are well defined. Only the citing paper was opened.
- for: example
- where: research/universal/raw_type_census.md; lab/raw_types.py

## For index/lean.csv

CorridorForm,corridor_iff switches wolf_is_rings,Exact test for when a puzzle with reversible moves matches a straight corridor move by move and two examples,,example

## For index/dead_ends.md

### fair_form_as_difficulty
- tried: Use the smallest fair form of a puzzle as a measure of how hard it is.
- why: A row of independent switches and the Chinese rings have the same kind of form, a corridor. The form forgets the number of wrong moves.
- where: research/universal/raw_type_census.md; proofs/CorridorForm.lean
- instead: The counting form of lab/raw_types.py, which keeps how many moves lead to each kind of position.
- for: example

## For research/open_questions.md

| Question | What is known | Use and first step |
|---|---|---|
| [A box with rings that snap on](universal/raw_type_census.md) | The rule has one shortest solution with n²/2 moves rounded up. It is never lost for n up to 6. No mechanism exists here. | (example) It restarts by pressing everything in. Draw one ring with a spring that needs its neighbour to release it, then prove for every n that it is never lost. |
| [A tray with one choice of risk](universal/raw_type_census.md) | Stretched number 5 exists in the abstract. 128 real puzzles have only 2, 3 and 4. | (example) It offers a safe and a dangerous game in one object. Search tilt trays with two one-way gates for number 5. |
| [Blocks that click in with one shuttle](universal/raw_type_census.md) | By hand, k blocks give one solution with 2k-1 moves on a move graph without loops. | (example) It fills an empty kind. Enter the rule in lab/raw_types_puzzles.py and confirm the kind, then look for shapes. |
| [Is ignoring corridor lengths a true equality of puzzles?](universal/raw_type_census.md) | Cutting blind alleys and shortening corridors leaves 72 types among 128. It is only a procedure. | (example) It would be a level between fair and stretched. Define the relation that answers a walk through a corridor by one move and prove that the result is smallest. |
| [Do six positions suffice for every kind?](universal/raw_type_census.md) | 15 kinds were filled only with six or seven positions. All smaller puzzles with at most three pieces were tried. | (bound) It makes the table of holes exact. Try all puzzles with six positions. |

## Partial work

See the section of the same name in the note. The scratch file that must be kept is `handoff/open-questions/raw-algorithms/partial/census/fam.py`, the only record of the check of the snapping rings.
