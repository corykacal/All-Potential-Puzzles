# Entries for the index: kinds of puzzles under fair and stretched moves

Files to move into the library: `research/universal/fair_transformations.md`, `proofs/FairMoves.lean`, `lab/fair_forms.py`, `lab/test_fair_forms.py`, `lab/fair_forms_count.c`. The Lean file is accepted by Lean 4.12.0 in about 20 seconds, without `sorry`, and its main theorems use propext, Quot.sound and Classical.choice only. The test passes in 6 seconds, and in 20 seconds with `--full`. The written proofs have had no second reading.

## For index/theorems.md

### puzzle_kinds
- status: lean
- where: proofs/FairMoves.lean `kind_decides` `every_kind` `kinds_differ` `kind_le_size`; research/universal/fair_transformations.md; lab/fair_forms.py
- says: Let one move be answered by any number of moves and let solved puzzles stay solved. Then a puzzle is one number, its kind. Solved is 0, and any other position is one more than the least number that no position in reach has. Two puzzles are the same exactly when the numbers agree, every number occurs, and kind n needs at least n positions.
- limits: Forgets lengths, loops and names of moves. Only the end of a walk is compared. Watching every step gives far more types. The ladder itself is classical, see `one_variable_ladder` in known.md.
- for: M limit

### one_reversible_kind
- status: lean
- where: proofs/FairMoves.lean `reversible_one` `kind_two` `undoable_kind`; research/universal/fair_transformations.md
- says: Under stretched moves all solvable unsolved puzzles whose moves can be undone are the same. A puzzle is of this kind exactly when it is unsolved and the goal stays in reach whatever is played. So finer kinds come from moves that can lose the game, not from moves without a way back as such.
- for: M limit

### two_raw_parts
- status: lean
- where: proofs/FairMoves.lean `two_raw_parts` `only_walks` `only_traps`; research/universal/fair_transformations.md
- says: Up to stretched moves every finite solvable puzzle that stays solved is joined from walks (one move, solved) and traps (one move, solved or lost) by solving both, solving either, or solving one and then the other. Neither part can be left out.
- limits: Says nothing about lengths. The recipe uses about n/3 parts for kind n and exponentially many positions.
- for: M
- needs: puzzle_kinds

### rows_of_four
- status: lean
- where: proofs/FairMoves.lean `rows_of_four` `both_rows` `either_is_both_shifted`; research/universal/fair_transformations.md
- says: If puzzles stand side by side and all must be solved, the kinds 2, 3, 4 and 6 give every kind from 2 on, and a box of kind 6 adds six. Solving either of two is solving both with all kinds one higher.
- limits: That none of the four can be left out is a written argument with a finite check, not Lean.
- for: M
- needs: puzzle_kinds

### no_finite_part_list
- status: lean
- where: proofs/FairMoves.lean `no_finite_list` `bait_is_part` `halls_differ` `halls_same`; research/universal/fair_transformations.md
- says: If one move must answer one move, no finite list of puzzles gives all finite puzzles by solving both, solving either, or solving one and then the other. A hall with the exit one move away, whose other steps can all be undone, already escapes every list.
- limits: These three joins only. Parts that look at each other are not covered.
- for: M limit

### two_way_imitation
- status: lean
- where: proofs/FairMoves.lean `two_ways_not_same`; research/universal/fair_transformations.md
- says: Two puzzles of four positions imitate each other move by move, solved exactly with solved, and still only one of them can be lost.
- for: M limit example

### fair_type_counts
- status: computed
- where: research/universal/fair_transformations.md; lab/fair_forms.py; lab/fair_forms_count.c
- says: The puzzles whose smallest fair form has 1 to 5 positions number 3, 4, 34, 1072, 110976 when play stops at the goal and 4, 20, 584, 58536, 18504028 when it may go on. With reversible moves they number 3, 2, 8, 60, 692 and 4, 8, 60, 692, 13060. With play stopping, exactly 2^(N(N-1)/2) types with N positions have shortest solution N-1 (written).
- limits: Nothing beyond five positions.
- for: bound

### peg_triangle_kind
- status: computed
- where: lab/fair_forms.py `peg_kind`; research/universal/fair_transformations.md
- says: Peg solitaire on the triangle with 15 holes has kind 4 for every empty hole when one peg has to remain. When it has to return to the empty hole, the kind is 3 for nine holes, 4 for the three middle side holes and 1 (impossible) for the three inner holes.
- for: example

## For index/known.md

### one_variable_ladder
- cite: Bezhanishvili and de Jongh, Intuitionistic logic, https://eprints.illc.uva.nl/id/document/492, and Bezhanishvili, de Jongh, Tzimoulis and Zhao, Universal models for the positive fragment of intuitionistic logic, https://eprints.illc.uva.nl/id/document/1347. The origin is Nishimura, On formulas of one variable in intuitionistic propositional calculus, 1960.
- says: Every finite rooted model with n variables matches exactly one point of the n-universal model (Lemma 8 of the second). For one variable this model is the Rieger-Nishimura ladder (Definition 88 and Theorem 90 of the first).
- read: extracts of the two page texts. Nishimura was not opened
- gives: The numbers behind `puzzle_kinds`. Joining of puzzles was not found there.
- use: Read "solved" as the one variable. Anything known about the ladder then speaks about puzzles that stay solved.
- for: M limit
- where: research/universal/fair_transformations.md

## For index/lean.csv

FairMoves,kind_decides every_kind kinds_differ kind_le_size kind_two reversible_one two_raw_parts only_walks only_traps rows_of_four both_rows either_is_both_shifted two_ways_not_same no_finite_list halls_same,"Up to stretched moves a puzzle that stays solved is one number and all reversible solvable puzzles share one number; every finite solvable puzzle is joined from walks and traps by both, either and then, and neither part can be left out; with both alone the kinds 2, 3, 4 and 6 suffice; with fair moves no finite list of parts gives all finite puzzles by these joins; two puzzles can imitate each other move by move and still differ in dead ends",,M limit

## For index/dead_ends.md

### finite_list_of_raw_puzzles
- tried: Find a finite list of puzzles so that each puzzle is a fair copy of something joined from the list side by side or one after the other.
- why: A hall with the exit next to the start and a long detour behind it is never joined from other puzzles, and there are infinitely many halls.
- where: proofs/FairMoves.lean `no_finite_list`
- instead: Allow stretched moves, where a walk and a trap suffice (`two_raw_parts`).
- for: M limit

### fixed_stretch_factor
- tried: Call two puzzles the same when each move is answered by at most c moves for a fixed c of at least 2.
- why: Corridors of lengths 1 and c match, also c and c^2, but not 1 and c^2. So this is not an equivalence.
- where: research/universal/fair_transformations.md
- instead: Use the least factor as a distance, or compare infinite families up to some constant factor.
- for: cost limit

### sameness_by_two_reductions
- tried: Treat puzzles as the same when each can imitate the other.
- why: The imitation never has to enter a dead end, so traps are forgotten.
- where: proofs/FairMoves.lean `two_ways_not_same`
- instead: One matching that works in both directions at once.
- for: M limit

## For index/plain_words.md

- "how risky is this puzzle", "point of no return", "can it still go wrong": puzzle_kinds, one_reversible_kind
- "building blocks of all puzzles", "raw puzzles": two_raw_parts, rows_of_four, no_finite_part_list

## For research/open_questions.md

| Question | What has been established | Next test |
| --- | --- | --- |
| [Do finitely many parts suffice when every step is watched?](universal/fair_transformations.md) | With walks compared only at their ends, a walk and a trap give all puzzles. When a walk may not pass through other classes unseen, there are 2, 4, 10 and 970 types of depth at most 0, 1, 2 and 3. | (M limit) Compute which of the 970 types are joined from others by both, either and then. An infinite family that is not joined from others would settle it. |
| [Do finitely many parts suffice for fair moves when parts may look at each other?](universal/fair_transformations.md) | Not for the three joins without contact (`no_finite_part_list`). | (M limit) Try to wire the halls from a fixed list of parts. |
| [How fast does the number of reversible fair types grow?](universal/fair_transformations.md) | 3, 2, 8, 60, 692 types with 1 to 5 positions when play stops at the goal. At least 2^(N-1) types with N positions. | (bound) Build a family with 2^(c N^2) members, or prove a smaller upper bound. |

## Partial work

The table "Partial work" at the end of `research/universal/fair_transformations.md` lists what is unfinished, guessed or unchecked, with a next step for each. The most important items are these.

- The closed form for the kind of two joined puzzles is in Lean for the kinds 0, 1, 2, 3, 4 and 6 beside any other, and computed for all pairs below 24.
- Counts for puzzles that may be played on after the goal are a draft.
- Three sources were found in a search and not opened: Nishimura 1960, Domaratzki, Kisman and Shallit on counts of automata, and van Glabbeek on imitation.
- The number sequences were not looked up in the OEIS.
- The kind of real puzzles was computed only for peg solitaire on the triangle.
