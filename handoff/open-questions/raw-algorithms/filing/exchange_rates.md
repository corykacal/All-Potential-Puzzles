# Filing for the exchange rates between kinds of puzzles

Files: research/universal/exchange_rates.md, research/universal/exchange_rates_proofs.md, proofs/ExchangeRates.lean, lab/exchange_rates.py, lab/test_exchange_rates.py.

## index/theorems.md

### undoable_buttons
- status: lean
- where: proofs/ExchangeRates.lean `buttons_exact`; research/universal/exchange_rates.md; lab/exchange_rates.py `walker`
- says: Let every move of a finite puzzle be undone by one move and every position have a move. A box of k buttons that work in every position and can be undone is fairly this puzzle exactly when no position has more than k moves. No press is ever idle and the box has one position for every move, counted in both directions. Button b says: go out by door number b, counted from the door by which you came in.
- limits: The reading has to be looked up from the position of the box. Nothing is said about solid parts. Knobs that turn both ways (half as many) and buttons that are their own undo (the same number, without Vizing's extra one) are written and not in Lean.
- for: M bound
- needs: even_degree_buttons

### buttons_one_way
- status: lean
- where: proofs/ExchangeRates.lean `undoable_buttons_iff`; research/universal/exchange_rates.md
- says: A finite puzzle, with one-way moves allowed, is fairly a finite box of reversible buttons exactly when every move can be taken back by further moves. One button for each move is enough, with the same positions, if presses without effect are allowed.
- limits: Written only: k reversible buttons, every press a move, are enough for at most k moves at a position, on at most N k^(N-1) positions, and the least number of positions is a weight of Friedman if every position has exactly k moves.
- for: M limit
- needs: road_weights

### price_of_a_reset
- status: lean
- where: proofs/ExchangeRates.lean `reset_price` `reset_price_idle` `reset_exact`; research/universal/exchange_rates.md
- says: The ladder with n rungs lets the player climb one rung or drop to the floor. A box of k reversible buttons, every press a move, that is fairly this ladder has at least (k/(k-1))^n positions. For two buttons the least number is exactly 2^n. A ring of n two-faced discs that turns by one place with or without a flip attains it. If presses may be idle the bound is (k/(k-1))^(n-1).
- limits: Positions are counted, not pieces. The ring has only n discs. With n buttons and idle presses n+1 positions are enough (written).
- for: M bound limit

### tray_returns
- status: lean
- where: proofs/ExchangeRates.lean `tray_returns` `ring_gap`; research/universal/exchange_rates_proofs.md; lab/test_exchange_rates.py
- says: If a tilting tray with round marbles of one cell each is fairly a puzzle, then after every move p to q there is a move from q to some q' that can be taken back at once. So no one-way ring of three or more positions is fairly a tray, while one reversible button is.
- limits: Lean starts from two laws of trays, which have a written proof and a test on random trays. Pieces that catch on each other can break them. With unnamed stops trays play every directed graph with two moves in and out (research/tilt/tilt_three.md).
- for: limit

### places_law
- status: written
- where: research/universal/exchange_rates.md; research/universal/exchange_rates_proofs.md; lab/exchange_rates.py `machine` `plays`
- says: Let P parts with at most c places each, rules on at most w parts at a time and one reading play every reversible puzzle on N named positions when only the rules change. Then (Pc)^w is at least N(N-1)/2. For every w from 3 on and every c from 2 to 2 N^(2/w) there are such machines with Pc at most a constant times N^(2/w), the constant depending on w. All settings with one reading are joined by unseen steps.
- limits: Lower bound for one fixed reading. Rules are not counted. If they are, the worst case is about N^2/log N for every w (`some_puzzle_needs_many_rules` in proofs/SwitchCount.lean and circuits of Lupanov). Random puzzles with up to seven positions were explored completely.
- for: M bound
- needs: bars_times_places clause_splitting

### free_dials_one_ring
- status: written
- where: research/universal/exchange_rates.md; research/universal/exchange_rates_proofs.md; lab/exchange_rates.py `two_dials` `ring_map`
- says: Let a finite box have reversible buttons whose presses can be exchanged, like free dials, free switches or Lights Out. If it plays a connected reversible puzzle without rings of three or four positions, fairly or with unseen steps, the puzzle has at most one ring. Two free dials with a map of islands play every such puzzle with at most one ring, with unseen steps. In general the closed plays of the puzzle, with closed walks of length at most four filled, have an abelian subgroup of finite index.
- limits: Not read a second time. Which trees free dials play without unseen steps is open.
- for: M limit

### door_flaps
- status: written
- where: research/universal/exchange_rates_proofs.md; lab/exchange_rates.py `door_switches`
- says: Every connected reversible puzzle with E pairs of joined positions is fairly a set of E two-place switches with nothing hidden and no unseen step. Rules name at most twice as many switches as a position has moves.
- limits: The number of positions of the box is about N 2^(E-N+1). Rules on three switches are not enough for this construction.
- for: M

### pegs_without_return
- status: written
- where: research/universal/exchange_rates_proofs.md; lab/exchange_rates.py `peg_tree`
- says: On boards of holes with lines of three, jumping pegs are fairly exactly the finite puzzles in which no play returns. The tree of plays with one peg on every branch and one walker at the root does it. At least one peg more than the longest play is needed.
- limits: Boards are abstract. A square peg board is not covered.
- for: example limit

## index/known.md

### even_degree_buttons
- cite: Gross, Every connected regular graph of even degree is a Schreier coset graph, Journal of Combinatorial Theory B 22, 1977. Read through Up to a double cover, every regular connected graph is isomorphic to a Schreier graph, https://arxiv.org/pdf/2010.06431
- says: A finite connected graph with 2d moves at every position is the graph of d reversible buttons and their reverses. With 2d+1 moves this holds exactly when the graph has a perfect matching (Lemma 8). Every regular connected graph has this property itself or after doubling its positions (Proposition 1).
- read: statements in the second paper. The paper of Gross was not opened.
- gives: The regular case of `undoable_buttons`. Unequal numbers of moves are not covered.
- use: Turn mazes into twisty puzzles.
- for: M
- where: research/universal/exchange_rates.md

### exploration_sequences
- cite: Koucky, Universal traversal sequences with backtracking, 2002. Definition read in Faster treasure hunt and better strongly universal exploration sequences, https://arxiv.org/pdf/1204.5442
- says: A walker leaves by the door that comes t places after the door of arrival. Such a walk can be run backward.
- read: definition in the second paper
- gives: The rule of the buttons in `undoable_buttons`. The purpose there is one list of numbers that explores every graph.
- use: One list of presses for many mazes.
- for: M word
- where: research/universal/exchange_rates.md

### road_weights
- cite: Friedman, On the road coloring problem, Proceedings of the AMS 110, 1990, https://www.cs.ubc.ca/~jf/pubs/web_stuff/roadmap.pdf
- says: A graph with two moves from every position, each position reachable from each, has least whole weights with twice the weight of a position equal to the weights of the positions before it. Their sum constrains which sets of positions two named buttons can bring together.
- read: first two sections
- gives: The weight that is the least number of positions in the written part of `buttons_one_way`. The paper does not state this use.
- for: bound
- where: research/universal/exchange_rates_proofs.md

## index/lean.csv

ExchangeRates,buttons_exact undoable_buttons_iff reset_price reset_price_idle reset_exact tray_returns ring_gap,Every finite reversible puzzle is a box of always possible reversible buttons and the exact number of buttons is the greatest number of moves at a position; with one-way moves this holds exactly when every move can be taken back by further moves; two reversible buttons for climb or drop on n rungs need exactly 2^n positions; no tilting tray is fairly a one-way ring of three or more positions,,M bound limit

## index/dead_ends.md

### blocking_as_a_feature
- tried: Separate mazes from twisty puzzles by the fact that in a maze some moves are blocked.
- why: With the door of arrival as part of the position, buttons that always work play every maze with the same numbers of moves.
- where: proofs/ExchangeRates.lean `buttons_exact`
- instead: Ask whether every move can be taken back, `buttons_one_way`, or count positions, `price_of_a_reset`.
- for: limit

### all_positions_alike
- tried: Show that a puzzle with unlike positions is no twisty puzzle because all positions of a twisty puzzle look alike.
- why: This excludes exact copies only. The box with one position for each element of the group of its buttons plays the same puzzle under a reading.
- where: research/universal/exchange_rates.md
- instead: `buttons_one_way`
- for: limit

### dials_for_every_maze
- tried: Play every maze by enough free dials or a large enough Lights Out board with a clever reading.
- why: Presses that can be exchanged leave at most one ring when the maze has no rings of three or four rooms.
- where: research/universal/exchange_rates_proofs.md
- instead: Buttons that cannot be exchanged, `undoable_buttons`, or rules between the dials, `straight_bars`.
- for: M limit

## research/open_questions.md

| Question | What has been established | Next test |
| --- | --- | --- |
| [Trees on free dials](universal/exchange_rates.md) | Two free dials play every tree with unseen steps. Without them corridors and some hubs work, and a hub with three dead-end corridors of two rooms fails for up to four free switches. | (M limit) Decide that maze of seven rooms for free switches. Place the three far rooms on words of a code of distance four in which every word of odd weight has one neighbor, and color the code so that every other even word sees three colors at distance two. Length eight fails for the extended Hamming code, so start with length 16. |
| [Reversible pieces for one-way moves](universal/exchange_rates.md) | Two reversible buttons for climb or drop need 2^n positions, but a ring of n discs does it. | (M bound) Is every one-way puzzle on N positions, in which every move can be taken back, fairly a box of reversible buttons that permute a number of pieces polynomial in N? Begin with all puzzles on three positions with two moves each, where the box needs at most nine positions. |
| [Bars without unseen steps](universal/exchange_rates.md) | Rules on many switches play every reversible puzzle without unseen steps. With rules on pairs of bars only the version with unseen steps is known. | (M) Find the smallest reversible puzzle that no bars with rules on pairs play fairly. Begin with three doors at one room. |
| [The worst weight](universal/exchange_rates_proofs.md) | For two reversible buttons the largest least boxes have 3, 9 and 23 positions for 2, 3 and 4 positions of the puzzle. In general the number lies between 2^N - 1 and N 2^(N-1). | (bound) Compute the case of five positions with exact arithmetic and compare the extremal graphs. |

## index/plain_words.md

- one-way, oneway, ratchet, irreversible, return: add price_of_a_reset buttons_one_way
- turn, twist, rotate, dial, wheel, roll, spin: add undoable_buttons free_dials_one_ring
- tilt, ball, marble, gravity: add tray_returns
- maze, labyrinth, path: add undoable_buttons
