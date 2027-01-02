# Entries for kinds_of_moves, WiredParts and the coin machine

Files: research/universal/kinds_of_moves.md, proofs/WiredParts.lean, lab/kinds_of_moves.py, lab/test_kinds_of_moves.py, lab/fewest_coins.cpp. Run `lean proofs/WiredParts.lean` (about 12 seconds) and `python -B lab/test_kinds_of_moves.py` (about 4 seconds). Both passed.

## For index/theorems.md

### wired_parts
- status: lean
- where: proofs/WiredParts.lean `match_one_at_a_time` `match_together` `exact_together` `exact_never`; research/universal/kinds_of_moves.md
- says: Parts may look at each other in circles, and one press answers one press. If one part moves per press, a finite list of parts carries every finite button puzzle exactly when one part can leave a place and come back. If all parts may move, it needs a place with two different ways out that can both lead back. For exact copies it needs two places with all four steps, and with one part per press no finite list is enough.
- limits: The rule of the network may be any function of all parts and its cost is not counted. Logic only, no solids. The two cases with all parts moving are theorems of Letichevsky and Glushkov.
- for: M limit

### coin_machine
- status: lean
- where: proofs/WiredParts.lean `coins` `coins_least`; research/universal/kinds_of_moves.md; lab/kinds_of_moves.py
- says: Every button puzzle with at most 2^d positions whose moves change the position, one-way moves included, is carried by 2^d - 1 coins, and each press turns over exactly one coin. N positions that all lead to each other need at least N - 1 two-position parts when one part moves per press.
- limits: The rule looks at all coins. Five positions need 6 coins (computed). Six positions need 6 or 7.
- for: M bound cost
- needs: wired_parts

### circles_needed
- status: lean
- where: proofs/WiredParts.lean `circles_are_enough_and_needed`
- says: If each two-position part looks only at itself and at earlier parts, no number of them carries the wheel with three positions, even if all may move at every press. With circles coins carry every finite puzzle.
- limits: Two-position parts. Larger parts are in proofs/LayeredWheels.lean.
- for: M limit
- needs: coin_machine

### undoable_networks
- status: lean
- where: proofs/WiredParts.lean `match_undoable` `undoable_of_carries`
- says: Networks in which every press can be undone carry only puzzles with this property. With one part per press a list carries all of them exactly when one part can go somewhere and straight back.
- limits: One-way moves come from the rule, which is not built here.
- for: M limit
- needs: wired_parts

### passage_levers
- status: written
- where: research/universal/kinds_of_moves.md Theorem 9; lab/kinds_of_moves.py `levers`
- says: A connected puzzle whose moves can be undone is the set of legal settings of one two-position lever per passage. Every move turns one lever and there are no inner moves. A setting is legal if exactly one position is odd.
- limits: Arrangements remember which loops were walked an odd number of times. The rule is not short. The least number of levers is open.
- for: M

### two_neighbours
- status: written
- where: research/universal/kinds_of_moves.md Theorem 8; lab/kinds_of_moves.py `TwoNeighbours`
- says: If no press is blocked and all coins move at once, every puzzle is carried press for press by coins that each read at most two other coins and the button.
- limits: The number of coins grows like a power of the number of positions that depends on the number of buttons.
- for: M cost

### three_alike
- status: written
- where: research/universal/kinds_of_moves.md Theorem 10; lab/kinds_of_moves.py `families`
- says: If a move turns over any k coins that show the same face, then for n at least 2k - 1 coins two settings can be joined exactly when their numbers of heads agree modulo k.
- limits: No physical puzzle of this kind was found in one web search.
- for: example

## For index/known.md

### letichevsky_criterion
- cite: Letichevsky 1961, stated in Dömösi, Ésik, On the hierarchy of ν_i-products of automata, https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3338/3323
- says: With feedback a class of automata represents every automaton homomorphically exactly when one member has a state with two inputs that lead to different states and words that lead back from both. Feedback of length 2 (the α_2-product) is as good.
- read: extract of the remark, the 1961 paper was not read
- gives: The condition for press for press networks in which all parts may move.
- use: Test a planned set of parts by looking for two round trips from one place.
- for: M limit
- where: research/universal/kinds_of_moves.md

### bounded_feedback
- cite: Dömösi 1981, https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3242/3227, and Imreh 1977, https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3156/3141
- says: Two-state parts that look at most one place ahead represent every automaton homomorphically, and without looking ahead no finite list does. For exact copies every fixed bound on looking ahead is too small for two-state parts.
- read: extracts with damaged symbols
- gives: How much feedback is needed.
- use: Order the parts in a row and let each one see only the next.
- for: M limit
- where: research/universal/kinds_of_moves.md

### bounded_neighbours
- cite: Dömösi, Ésik 1990, https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3381/3366, and Dömösi, Gécseg 1992, https://publi.math.unideb.hu/paper/3988/download/10_5486_PMD_1992_40_1-2_09.pdf
- says: For general lists each further neighbour adds power (1990, Theorem 1). If one press may take several steps, products with at most i neighbours equal the general product exactly for i above 1 (1992, Corollary 3.3).
- read: extracts
- gives: The frame for `two_neighbours`, which keeps one press for one press.
- use: Check chapter 5 of the book of Dömösi and Nehaniv (SIAM 2005) before claiming a new bound.
- for: M cost
- where: research/universal/kinds_of_moves.md

### asynchronous_networks
- cite: Nehaniv, Asynchronous automata networks can emulate any synchronous automata network, https://uhra.herts.ac.uk/id/eprint/161/1/900614.pdf
- says: Parts with a second copy of their state and a counter modulo 3 emulate every synchronous network under any order of updates (Theorem 1).
- read: extract
- gives: Order of moves does not matter if waiting is allowed.
- use: Build networks whose parts a player may move in any order.
- for: M
- where: research/universal/kinds_of_moves.md

### gates_three_places
- cite: Gu, Some results on reversible gate classes over non-binary alphabets, https://ar5iv.arxiv.org/html/1606.00804
- says: For three or more places some class of reversible moves is not finitely generated (Theorem 4.1). Whether there are uncountably many classes is open (Remark 4.2).
- read: extract
- gives: No list like the one for two places is known.
- use: Do not promise a complete list of move kinds for wheels with three places.
- for: limit
- where: research/universal/kinds_of_moves.md

### chessboard_coins
- cite: Weisstein, Chessboard Coin Puzzle, https://mathworld.wolfram.com/ChessboardCoinPuzzle.html
- says: One turned coin among 2^k can name any of 2^k squares, by the exclusive or of the numbers of the heads. It works only for powers of two.
- read: page
- gives: The code behind `coin_machine`.
- use: Show a position with coins such that every other position is one turn away.
- for: example
- where: research/universal/kinds_of_moves.md

## For index/lean.csv

WiredParts,exact_together exact_never match_together match_one_at_a_time match_undoable coins coins_least circle_needed circles_are_enough_and_needed,Exact conditions for a finite list of parts to carry every finite button puzzle press for press when parts may look at each other in circles; 2^d - 1 coins carry every puzzle with 2^d positions with one coin turned per press and this is the least number; without circles two-position parts never carry the wheel with three positions,,M limit bound

## For index/dead_ends.md

### exact_copies_one_part_at_a_time
- tried: Build exact copies of all puzzles from a finite list of parts when one part moves per press.
- why: A puzzle in which N positions all lead to each other needs a part with N places.
- where: proofs/WiredParts.lean `exact_one_at_a_time`
- instead: Let several arrangements show the same position, as in coin_machine.
- for: M limit

### move_kinds_as_raw_puzzles
- tried: Use the classes of reversible moves as the list of raw puzzles.
- why: Every puzzle whose buttons permute the positions is carried by the smallest class, which only swaps pieces. A class limits what can be reached in one box and not which puzzles can be carried.
- where: research/universal/kinds_of_moves.md
- instead: Use the classes to find hidden quantities for new puzzles.
- for: limit

## Correction

Lights Out is often called the linear puzzle. Its buttons do not look at the lights. In the classification its moves are fixed shifts of the kind NOT, and the linear kind CNOT needs a move that depends on a light.

## Open questions

- **Six positions on six coins.** Can some settings of six coins get one of six names so that each has a neighbour with every other name? It decides the first open case of the coin count. First step: the unused settings form subcubes at distance at least three, so search each pattern of them.
- **Few neighbours for every sufficient part.** Is there one number i such that every list that passes Letichevsky's criterion carries all puzzles press for press with at most i neighbours per part? It was asked in 1987 and would bound the wiring of real boxes. First step: read chapter 5 of Dömösi and Nehaniv, then combine Theorems 2 and 8 of the note, which suggests i = 5.
- **Least number of levers.** How many two-position pieces does a puzzle need if the legal settings alone are the rule and each move turns one piece? It compares rules with looking to plain blocking. First step: small graphs by exhaustive search.

Drafts, failed attempts and unchecked examples are in the section "Partial work" of the note.
