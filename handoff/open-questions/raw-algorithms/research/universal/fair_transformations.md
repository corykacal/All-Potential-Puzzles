# When are two puzzles the same, and how many kinds are there?

## The answer

Is there a finite list of raw puzzles under all others? It depends on what may count as the same.

- **If every move must match one move, no.** The list is infinite, and it stays infinite when puzzles may be joined side by side or one after the other. It is infinite even if every step before the exit can be undone and the exit is one move away.
- **If moves may be stretched, so that one move can become many, almost.** A puzzle is then a single number, its kind. All puzzles whose moves can be undone have the same kind, 2. Moves with no way back give the kinds 3, 4, 5 and so on without end. Every one of them is joined from **two raw parts**: a *walk* (one move and it is solved) and a *trap* (one move and it is solved or lost for good). Three ways of joining are enough: solve both, solve either, solve one and then the other.
- **If only "can it still be solved" counts, yes.** There are three kinds of position: solved, lost, and still open.

So the idea of a finite set of raw algorithms holds for stretched moves together with joining. It fails for exact moves. What makes puzzles different under stretching is not that a move cannot be undone, but that a move can lose the game.

Files: `proofs/FairMoves.lean`, `lab/fair_forms.py`, `lab/test_fair_forms.py`, `lab/fair_forms_count.c`. Status words: *Lean-accepted*, *written* (complete proof in this note), *computed* (finite check, range given), *draft*, *known*, *unchecked*.

## The ladder of definitions

"Reversible" means that every move can be taken back. Unless stated otherwise a solved puzzle stays solved.

| Two puzzles are the same when | Kept | Reversible puzzles | All puzzles | Finite? | Status |
|---|---|---|---|---|---|
| Exact copy | Everything | One type per drawing | One type per drawing | No | known |
| Fair: one move answers one move | Lengths, dead ends | Infinitely many, also with shortest solution 1 | Infinitely many | No, and not by joining either | Lean-accepted |
| Within a fixed factor c of 2 or more | Lengths up to c | Not an equivalence | Not an equivalence | Not applicable | written |
| Within some constant factor, for infinite families | Growth of lengths | Infinitely many | Infinitely many | No | written |
| Stretched, watching every step | Dead ends, and what can be entered directly | One solvable kind | 2, 4, 10, 970 types of depth at most 0, 1, 2, 3, then about 2^970 | No | written, computed |
| **Stretched, watching where a walk ends** | Dead ends | **One solvable kind** | **Kinds 0, 1, 2, 3, ..., exactly one for each number** | No, but two raw parts give all | **Lean-accepted** |
| Same lengths of solutions | Lengths only | Two numbers: shortest even and shortest odd solution | Infinitely many | No | written |
| Each can imitate the other, stretched | Less than it seems | Solved, lost, open | Solved, lost, open | Yes, three | written |
| Still solvable or not | One bit | Solved, lost, open | Solved, lost, open | Yes, three | written |

## The kind of a puzzle

**Rule.** A solved position has kind 0. Any other position has kind 1 + k, where k is the least number that is not the kind of any position in reach.

This is the rule for Grundy numbers in games, applied to everything in reach and not only to the next move. One walk through the positions computes it.

| Kind | In words | Example |
|---|---|---|
| 0 | Solved | |
| 1 | Lost | A jammed latch |
| 2 | Nothing can go wrong any more | Any solvable sliding block puzzle |
| 3 | It can go wrong until the very last move | A peg that drops home or jams |
| 4 | One can become safe before the end, and never enters a stretch of kind 3 | Peg solitaire on the triangle with 15 holes |
| 5 | One can become safe, or enter a stretch of kind 3, but meets no kind 4 | A sliding block puzzle beside a one-shot peg, both to be solved |
| 6, 7, ... | Finer differences of the same sort. A person would hardly name them | |

**Theorem 1 (`kind_decides`, `every_kind`, `kinds_differ`, Lean-accepted).** Two puzzles that stay solved are the same under stretching exactly when their kinds agree. Every number is a kind, and different numbers are different kinds. The model is the puzzle `ladder`: positions 0, 1, 2, ..., position i moves to j when j + 2 ≤ i, and 0 is solved. Infinite puzzles add at most one more kind, "reaches every number".

*Idea.* A position of kind n reaches kind n and the kinds up to n - 2, and nothing else. So equal kinds answer each other's moves. In the other direction a matching keeps the set of kinds in reach, by induction on the number.

**Theorem 2 (`kind_le_size`, Lean-accepted).** A puzzle of kind n has at least n positions. The ladder below n shows that n positions suffice for n at least 2 (written). So puzzles with at most N positions have exactly the N + 1 kinds 0 to N. With k parts of two places each there are at most 2^k positions, so the kind is at most 2^k.

**Theorem 3, the dividing line (`kind_two`, `reversible_one`, Lean-accepted).** A position has kind 2 exactly when it is unsolved and the goal stays in reach whatever is played. If all moves can be undone, all solvable unsolved puzzles are the same, also if play may continue after the goal. Hence kind 3 or more means that some move in reach leads from an open position to a lost one. A ratchet that cannot lose anything creates no new kind. *Example:* the 15 puzzle, the Chinese rings and a straight hall are one kind.

## Two raw parts

Joins: in "both" and "either" the puzzles stand side by side and one of them moves at a time. "Either" stops when one is solved. In "first A, then B" the solved positions of A are the start of B.

**Theorem 4 (`two_raw_parts`, `only_walks`, `only_traps`, Lean-accepted).** Every finite puzzle that stays solved, is not solved yet and can be solved is, under stretching, joined from walks and traps. Walks alone give kind 2 only and traps alone give kind 3 only, so both are needed.

*Recipe.* A trap and then a walk is kind 4, the fork. For n from 5 on take a puzzle of kind n - 3. If n is odd, put a trap beside it and ask for both. If n is even, put a fork beside it and ask for either. The rules behind this: "both" with a trap raises an even kind by 3 and keeps an odd one (`both_three`). "Either" with a fork raises an odd kind by 3 and keeps an even one (`either_four`).

**Theorem 5 (`rows_of_four`, `both_rows`, Lean-accepted).** With "both" alone, the kinds 2, 3, 4 and 6 give every kind from 2 on, because a box of kind 6 adds six to every kind from 2 on. *Example:* a shelf with some equal boxes of six positions and at most two smaller boxes, all to be opened, is every solvable finite puzzle up to stretching. None of the four can be left out (written and computed): a pair of kinds m, n of at least 2 gives at least the larger one, so only pairs up to 6 have to be looked at.

**Theorem 6 (`either_is_both_shifted`, Lean-accepted).** If kinds a and b give c with "both", then a + 1 and b + 1 give c + 1 with "either". Being lost in both plays the part that being solved in both plays.

Raw lists for each set of joins, from 2 on: both {2, 3, 4, 6}, either {2, 3, 4, 5, 7}, both and either {2, 3, 4}, all three {2, 3} (computed: no other kind up to 60 is missing and none of these is joined from others).

**The list depends on the joins.** If a new start may choose between puzzles by one move, all puzzles without loops are joined from "solved" and "lost" even under fair moves (written: add the positions one by one, the last ones first). That join does all the work, so such a list says little.

## Fair moves: no finite list

**Known.** Every finite puzzle has one smallest fair form, and two puzzles are fairly the same exactly when these forms are copies of each other. The form is found by splitting classes (Paige and Tarjan, already cited in `research/background/search_design.md`). The smallest form of a reversible puzzle is reversible (written: if a class has a move to another class, the way back exists for one member and so for all).

**Theorem 7 (`no_finite_list`, `halls_differ`, Lean-accepted).** Take any finite list of puzzles whose play stops at the goal. Some finite puzzle is not joined from them by both, either and then, however often each is used. It can be chosen as a hall: a row of rooms with the start next to the exit. The exit is one move away and every other step can be undone. All halls are the same under stretching (`halls_same`).

*Idea.* Call a puzzle a bait if the goal is one move away, a wrong move exists, and after a wrong first move the goal is never one move away. Both and then need two moves. In either, the second part would leave its own way open. So a joined puzzle that is a bait is fairly the same as one of its parts (`bait_is_part`). Halls of different lengths are all different baits.

**Exact counts (computed, all puzzles whose smallest form has N positions).**

| N | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| Play stops at the goal | 3 | 4 | 34 | 1,072 | 110,976 |
| The same, other moves reversible | 3 | 2 | 8 | 60 | 692 |
| Play may go on | 4 | 20 | 584 | 58,536 | 18,504,028 |
| The same, all moves reversible | 4 | 8 | 60 | 692 | 13,060 |
| Stretched, for comparison | 2 | 1 | 1 | 1 | 1 |

The program prints them by shortest solution. Two facts explain part of the table (written).

- *Shift.* Types with a goal where play stops, N + 1 positions and shortest solution L + 1 correspond to types where play may go on, N positions and shortest solution L. Read "one move from solved" as the new goal.
- *Longest possible shortest solution.* With play stopping, exactly 2^(N(N-1)/2) types with N positions have shortest solution N - 1. All positions lie on the one shortest solution, position i must move to i - 1, may not move lower, and is free to move to the N - i positions from i on. Distances keep all of them apart.

Fixing the shortest length does not make the list finite, by Theorem 7. Fixing the longest play does (written): with play stopping there are at most 2, 5, 33, 2^33 + 1 types for longest play at most 0, 1, 2, 3, by b(L+1) = 1 + 2^b(L). With free play the numbers are 2, 8, 512, 2^513, by a(L+1) = 2 · 2^a(L).

## The readings in between

**Stretched, watching every step.** A walk may not pass through other classes unseen. An unsolved type is then the set N of types it can enter directly. A set is allowed when no unsolved member q satisfies N \ {q} ⊆ N(q), since then the position is q itself. So the number of types of depth at most d + 1 is 1 + 2^T(d) minus the sum of 2^|N(q)| over unsolved q of depth at most d. This gives 2, 4, 10, 970 and then 2^970 less about 2^15 (written, computed against all puzzles with at most four positions). Here the guess "like hereditarily finite sets" is right. It is wrong for the looser reading, where each depth from 1 on adds exactly two kinds.

**A fixed factor.** If a move may be answered by at most c moves, straight corridors of lengths m and n match exactly when c is at least m/n and n/m (written: n moves are answered by at most cn. Computed for lengths up to 8). So lengths 1 and 2 match within 2, also 2 and 4, but not 1 and 4. The relation is not an equivalence. Factors multiply along a chain, so the logarithm of the least factor is a distance on each kind (written). Any two finite puzzles of one kind match within some factor, and a chain of steps with factor 2 joins them (written: replace moves by walks of at most 2, 4, 8, ... moves). A constant factor therefore only says something about infinite families, as in big-O notation. There corridors of lengths n, n², n³, ... are all different, just as there are infinitely many big-O classes. Rates between physical families are in `exchange_rates.md`.

**Two-way imitation (`two_ways_not_same`, Lean-accepted).** Two puzzles can answer each other's moves one by one, solved exactly with solved, and still differ: one can be lost and the other cannot. *Example:* a box with a side room, and the same box with a pit beside the room. The player of the plain box answers the fall by walking into the room. With stretching, two-way imitation sees only solved, lost and open (written: an open position answers everything by waiting or by going to the goal. Computed for up to three positions). Reductions in computer science are of this two-way sort, so "each reduces to the other" forgets traps.

**Lengths of solutions.** If all moves can be undone and the start has a move, two more moves are always possible. The set of lengths is then given by the shortest even and the shortest odd solution, and every pair of numbers occurs, also "none" (written: a start with two arms of these lengths. Checked for all puzzles with up to four positions and lengths below 20).

**Named buttons.** If each button does one thing in each position and the player sees its name, nothing is unseen and nothing can be stretched. Then fair sameness is equality of the sets of winning and of playable button sequences, two-way imitation already gives it (written: answers are forced), and reversible puzzles no longer collapse. One button that turns a wheel with n stops, one of them the goal, is a different puzzle for every n. Hide the names and the table above applies.

**Cost.** A fair transformation can shrink or blow up the number of positions without limit. A row of n equal switches with the goal "all on" has 2^n positions and a smallest fair form with n + 1. The recipe of Theorem 4 uses about n/3 parts for kind n but exponentially many positions, where n would do.

**Peg solitaire (computed).** On the triangle with 15 holes, one peg left anywhere: kind 4 for every empty hole. Last peg back in the empty hole: kind 3 for nine holes, 4 for the three middle side holes, and 1, which means impossible, for the three inner holes.

## What was known

| Source | Used for | How it was read |
|---|---|---|
| Bezhanishvili and de Jongh, Intuitionistic logic, https://eprints.illc.uva.nl/id/document/492, Definitions 37 and 88, Theorems 38 and 90 | The ladder is the Rieger-Nishimura ladder. Finite models with one variable are pieces of it up to matching | Extracts of the page text, not the last sections |
| Bezhanishvili, de Jongh, Tzimoulis and Zhao, Universal models for the positive fragment, https://eprints.illc.uva.nl/id/document/1347, Definition 7, Lemma 8 | Each finite rooted model has exactly one matching point | Extracts of the page text |
| Nishimura, On formulas of one variable in intuitionistic propositional calculus, 1960 | Origin of the ladder | Found in a search, not opened |
| Domaratzki, Kisman and Shallit, number of languages of automata with n states, https://cs.uwaterloo.ca/~shallit/Papers/enum.pdf | Counts for named buttons | Found in a search, not opened |
| van Glabbeek, The linear time - branching time spectrum, https://cgi.cse.unsw.edu.au/~rvg/3152/spectrum1.pdf | Imitation against matching | Found in a search, not opened |

Theorem 1 is the classical ladder in the language of puzzles. For Theorems 4 to 7 no earlier result was found. The search was short: this library, and a few web searches on the ladder, its products and counts of such systems, two of which were refused. That is weak evidence.

## Partial work

| Item | State | Next step |
|---|---|---|
| Full table for "both" and "either" | Rows 0, 1, 2, 3, 4, 6 of "both" are in Lean. Rows 5 and 7 follow because 5 = 2 with 3 and 7 = 3 with 4, and "both" is associative. All pairs below 24 computed | State the closed form `both_formula` of the program in Lean |
| Raw lists {2, 3, 4, 6}, {2, 3, 4, 5, 7}, {2, 3, 4} are least | Written for "both", and for "either" by Theorem 6. The list for the two joins together rests on the computed table | Prove in Lean that the kinds other than 4 are closed under both joins |
| Stretched, watching every step, with joins | Open whether a finite list of parts suffices. The bait argument does not carry over, since a part can lose its direct way to the goal without being seen | Compute which of the 970 types of depth 3 are joined from others |
| A solved puzzle can be left again | Draft. Counted by groups of positions that reach each other: 3 of depth 1 and 16 more of depth 2. Each new group stands on any set of incomparable older ones, so growth is at least exponential at each step | Write the count for depth 3 and compare with the free S4 algebra on one generator, which is from memory and unchecked |
| The same, watching every step | Guess. Alternating solved and unsolved rooms before one exit to a lost room seem to give infinitely many types with one point of no return | Write out the example and check it with `tight` |
| Number of reversible fair types | 3, 2, 8, 60, 692 and 4, 8, 60, 692, 13,060. Only the lower bound 2^(N-1) is known, from corridors with a resting move in any of the rooms | Find the growth rate. Random graphs do not help, since most of them collapse |
| Counts in the OEIS | Not looked up | Search 4, 20, 584, 58536, 18504028 and 3, 4, 34, 1072, 110976 |
| Any set of lengths that repeats in the end is the set of solution lengths of a one-way puzzle | From memory, unchecked | Cite a source on automata with one letter |
| Kinds of real puzzles | Only the peg triangles with 10 and 15 holes | Run the rule on the sample of `lab/raw_types.py`, and on the peg board with 33 holes |
| Parts that look at each other | Not treated. Theorem 7 covers the three joins only | Ask whether baits can be wired from a finite list of parts |
| Second reading | None of the written proofs has been read by a second person | Read Theorem 5 and the section on the readings in between first |
