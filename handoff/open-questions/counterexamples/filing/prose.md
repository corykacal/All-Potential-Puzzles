# Sentences on the front pages that say more than Lean proved

Compared: the statements and definitions in `proofs/*.lean` with `research/universal/subtheorems.md`, `INDEX.md`, the entries with status `lean` in `index/theorems.md`, the mechanism rows of `index/lean.csv`, the universal section of `research/open_questions.md`, `research/universal/two_keys.md` and `research/universal/universal_puzzle_prior.md`. Rows of `index/lean.csv` with the code `word` or about undecidability were left out. Rows with the codes O, B, C, D and cost were only skimmed. No Lean proof was rechecked.

Checker: `lab/test_prose_bounds.py` (half a minute, numbered as below where a check is named). New Lean file: `proofs/RestingSwitches.lean`. The most damaging point comes first.

## 1. A finite map for every mechanism (`subtheorems.md`, item 2)

**Verdict: WRONGLY STATED, and the deduction had a gap. It is repaired here on paper.**

The text says that finitely many rigid parts always have a finite map, that a move passes from a cell to a touching one, and that a box plays the same graph.

- "Always" drops a hypothesis. `finite_motion_map` is about algebraic bodies. A room with infinitely many separate pockets, at the places 1/2, 1/3, 1/4 and so on, and one block give infinitely many separate pieces of the position space.
- "Touching" is not defined, and the natural reading is wrong. Take two open squares with one common corner, where the corner itself is not legal. The borders of the two cells meet, but no motion leads from one to the other. If the corner is legal, it is a cell of its own, and the way takes two passes and not one. Check 4: in 400 random plane spaces of at most 25 cells the reading "the borders meet" joined pieces that no motion joins in 209 cases. The reading "one cell contains a border point of the other" gave the right pieces in all 400. The truth was computed separately, by legal straight steps on a grid four times as fine.
- The number of passes belongs to the chosen cells and not to the mechanism. A segment is one cell, or two halves and a middle point. The same trip then takes 0 or 2 passes. So the box has the exact counts of the map and not of the turns of a hand.

**Repair.** Call two cells A and B neighbors when A contains a border point of B or the other way round. Cells are connected and given by finitely many polynomial conditions. So there is a path inside A to such a point p and, by the curve selection lemma, a path from p into B that stays in B after p. Hence every walk in the graph is a motion with exactly that many passes, from every arrangement in the first cell to every arrangement in the last. In the other direction, take the union of the cells that can be reached in the graph. No cell in it has a neighbor outside. So the union and the rest are both closed in the space of legal arrangements, and no motion leaves it. The relation is symmetric, so the graph is an undoable puzzle and `box_iff_undoable` applies.

Old text: "Finitely many rigid parts always have a finite map, also when they turn. The space of arrangements splits into finitely many connected cells, and it can be computed which cells touch (`finite_motion_map`). So every such mechanism already is a finite reversible puzzle. Its positions are the cells, and a move passes from a cell to a touching one. By `box_iff_undoable` a box of blocks that only slide plays the same graph. This is a short deduction and has not been written out."

New text: "Finitely many rigid parts whose shapes are given by finitely many polynomial conditions have a finite map, also when they turn. The space of legal arrangements splits into finitely many connected cells (`finite_motion_map`). Call two cells neighbors when one of them contains a border point of the other. It is not enough that their borders meet. Two arrangements are joined by a motion exactly when their cells are joined in this graph, and every walk in the graph is a motion with the same number of passes from cell to cell. The graph is a finite reversible puzzle, so by `box_iff_undoable` a box of blocks that only slide plays it. The number of passes depends on how the space was cut into cells. It is not the number of moves of a hand. The argument is written out on paper and not in Lean."

## 2. One small solid box for all puzzles (`subtheorems.md`)

**Verdict: GAP, closed. The box is also WRONGLY STATED as a plain puzzle box, because nothing holds the switches.**

The missing step is that the other plates and the rods can do everything while the switch plates rest. It follows from `slides_iff` of `OneLatch.lean` with the house rule "no switch plate moves". `switches_rest` in `proofs/RestingSwitches.lean` proves it for every list of short rules. `one_solid_box` in the same file states the whole sentence: a closed box, every part one block, at most 165 M loose parts, every puzzle with a move test of at most g gates, exact numbers of moves. Lean accepts both with its three standard axioms. Check 2 agrees: 60 random boxes with two to four plates and one to three rods, built cube by cube, every set of resting plates, 2910808 pairs of arrangements, no difference.

The switches are free to slide, and this matters. Smallest case: pictures of one bit, a circuit without gates whose answer is the switch. That is 9 plates and 13 rods. With the switch off and held, the box has no move. With the switch off and not held, the player turns it on and makes the move that the puzzle does not have (check 1). By hand: start with `free` on and all else off. Turn on the covered bit and its twin, turn on the switch, turn `free` off, swing the pointer. The rule "`free` or `alike` or switch" is the only one that the switch meets.

The bound itself is right. For all n and g below 60 the exact number is at most 163 M (check 3).

Old text: "This follows from the files above." New text: "This is `one_solid_box` in `RestingSwitches.lean`."

Old text: "They are set once and then left alone. The step that is not written out in Lean is that the other plates and the rods can do everything while the switches rest. It is part of item 1."

New text: "They are set once. That they then rest is a house rule, like the latch. Nothing in the box holds them, and a player who pushes one gets another puzzle. While they rest, the other plates and the rods can do everything (`switches_rest`). The logarithm has base two and is rounded down."

Row for `index/lean.csv`: `RestingSwitches,switches_rest one_solid_box,"In the solid box of any list of short rules the switch plates can rest while the other plates and the rods play the puzzle with exact counts; one closed box with at most 165 M parts for M = N(log N + 1) and N = 2n+3g+1 is every puzzle with a move test of g gates on n bits; that the switch plates rest is a house rule",OneLatch SlimBox,M A`

## 3. The largest edit on six rows (`index/lean.csv`, `research/open_questions.md`)

**Verdict: BROKEN.** The row `NightGap` says "0 for n up to 4 then 2 and 6", and the list of settled cases in `open_questions.md` says "2 for five, 6 for six". Lean says 2 for five and for six rows (`six` in `NightGap.lean`, `largest` and `width_exact` in `NightReach.lean`). `index/theorems.md` and `night_gap.md` have it right. Confirmed by a separate search: all 72 rules on five rows and all 1706 rules on six rows, all shortest scripts of each, largest value 2 in both cases (check 6).

- `index/lean.csv`, `NightGap`: old "0 for n up to 4 then 2 and 6 and exactly 2^(n-3) from n = 7 on", new "0 for n up to 4 then 2 for n = 5 and 6 and at most 2^(n-3) from n = 7 on (NightReach shows that this is exact)".
- `research/open_questions.md`: old "2 for five, 6 for six and 2^(n−3) clicks from seven rows on", new "2 for five and six and 2^(n−3) clicks from seven rows on".

## 4. The order of the number of switches (`index/lean.csv`, `SlimBox`)

**Verdict: WRONGLY STATED.** The row says that the order N log N cannot be improved. `order_of_switches` proves it only for pictures of 2 m bits with 14 m + 6 gates, m a power of two. For all n and g it is false. For n = 1 and every g, one switch is enough: the only question is whether the two pictures are joined or the same. The box of check 1 with 1 switch, 8 pieces and 13 rules answers it, while 6 M grows with g without bound. In general 4^n switches are enough for pictures of n bits, one for every ordered pair.

Old text: "the order of the number of switches cannot be improved". New text: "when the number of gates is a fixed multiple of the number of bits, the order of the number of switches cannot be improved". The header of `SlimBox.lean` needs the same words where it says "it proves that this order cannot be improved".

## 5. One-way moves: two pages contradict each other (`subtheorems.md`, item 1; `open_questions.md`)

**Verdict: WRONGLY STATED, in both directions.**

- `subtheorems.md` says "The other half is not finished" and counts the item as 0. `one_latch` and `every_puzzle` of `OneLatch.lean` prove it, with exact counts, with the latch as a house rule.
- `open_questions.md` says "One box of solid blocks with one latch plays every finite puzzle". The quantifiers are in the wrong order. Lean has one box for each N from 3 on. No single box can do it, since p plates with two places show at most 2^p positions.
- `index/lean.csv`, `OneLatch`, gives 3N^2+4N-8 parts for "at most N positions" and drops "N from 3 on". The formula gives -1 for N = 1. For N = 1 and 2 use the box with 31 parts for N = 3. `every_puzzle` uses the number of positions plus three.

Replacements:

- `subtheorems.md`, status of item 1: "**Status.** Proved in Lean with the latch as a house rule (`one_latch`, `every_puzzle`, `one_way_needed` in `OneLatch.lean`). For each N from 3 on there is one box with 3 N^2 + 4 N - 8 parts for all puzzles with at most N positions. Two things are open: a box with a real falling part in place of the house rule (`falling_latch` is not yet joined to it), and a size that follows a circuit." The table row "Reversible and one-way together" and the percentage should be counted again.
- `open_questions.md`: "For each N from 3 on, one box of solid blocks with one latch plays every puzzle with at most N positions, also with one-way moves, as long as the player leaves the switches alone (`proofs/OneLatch.lean`). The latch is a house rule there."
- `lean.csv`: "For each N from 3 on one closed box of loose solid blocks with 3N^2+4N-8 parts and one latch is every puzzle with at most N positions ...".

## 6. "Exactly the loops of the puzzle" has two meanings (`subtheorems.md`, settled table and item 3)

**Verdict: WRONGLY STATED.** The table puts `exact_iff_undoable` and `LoopsKept.lean` in one row. In `NoIdleLoops.lean` two solutions are the same only after moves that are undone at once are removed. In `LoopsKept.lean` two independent moves may also change their order. Smallest difference: two switches that are both free. The round trip through the four positions shrinks to nothing in the second sense and does not shrink in the first. So neither theorem gives the other. Item 3 uses the first sense.

`open_questions.md`, "Idle loops in the small machine", is behind the files. `small_exact` already has exact loops in the first sense with 28n + 3g + 37 pieces and 66n + 7g + 80 rules. Only the second sense is open at that size.

Table row, new text: "The machine can have exactly the loops of the puzzle, in logic. If the puzzle is a graph, nothing shrinks except moves that are taken back at once (`exact_iff_undoable`, at circuit size `small_exact`). If independent moves may also be exchanged, see `LoopsKept.lean`, where the size follows the number of illegal positions."

Open question cell, add: "When the puzzle is only a graph this is settled at circuit size (`small_exact` in `NoIdleLoops.lean`). What is open is the version in which two independent moves may change their order."

## 7. "The number of parts has to grow" (`subtheorems.md`, limits)

**Verdict: WRONGLY STATED.** The heading is unconditional and false as it stands. The same paragraph names `one_maze`, three bars for every finite graph. What follows from `few_bodies_easy` is a choice. It needs P ≠ PSPACE, a recipe that runs in polynomial time and also gives the start and the goal arrangement, polyhedral parts, and the length of all coordinates counted in the size. "Small machine" hides the last point, because three bars with very long mazes do play every circuit puzzle.

New text: "**Few parts or a short description, not both.** With a fixed number of polyhedral parts one decides in time polynomial in the length of the whole description, coordinates included, whether two arrangements are joined (`few_bodies_easy`). For puzzles given by circuits the same question is PSPACE-complete. So no polynomial-time recipe turns every small circuit, with a start and a goal, into a machine with, say, 100 parts and these two arrangements, unless P = PSPACE."

## 8. "needs" where Lean has "is enough" (`index/lean.csv` `PlatesOnRods`, `open_questions.md`)

**Verdict: WRONGLY STATED.** Both say that a circuit with n pieces and g gates "needs 37n + 40g + 19 parts". `circuit_box` gives a box with this number and no lower bound. Example: at least one of three pieces is in. The rule itself gives three plates and one rod, 4 parts. A circuit of six NAND gates for it gives 370. New text in both places: "37n + 40g + 19 parts are enough". The circuit tests single positions here. In `SlimBox.lean` it tests a move between two pictures. The two numbers g must not be mixed.

## 9. The number of switches (`subtheorems.md`, settled table)

**Verdict: WRONGLY STATED.** "The number of switches is exact" drops the fixed reading. With a new label for each puzzle `free_labels` gives n switches exactly when N ≤ 2^n, for example 3 and not 28 for eight positions. New text: "with one fixed reading the number of switches is exactly N(N - 1)/2 for all puzzles on N positions". Section 5c of `universal_puzzle_prior.md` needs "with one fixed reading" in its heading.

## 10. Counting keys (`index/theorems.md`, `universal_box`, limits)

**Verdict: GAP.** The entry says "by counting some key needs 2^n cells". The count in `two_keys.md` and in the Lean header is about the cells of the room. It bounds the room and not the key. For n = 2 there are 16 sets and already 19 connected shapes with at most 3 cells. For n = 3 there are 256 sets and 639 connected shapes with at most 5 cells (check 5). So counting gives 3 and 5 cells and not 4 and 8. Old text: "by counting some key needs 2^n cells". New text: "by counting the room needs at least 2^n cells".

## 11. Smaller repairs

All **WRONGLY STATED**.

- `subtheorems.md`: "Continuous sliding, and small gaps between printed parts, add nothing". `GridMotion.lean` is about which whole arrangements can be reached. Numbers of moves and loops are not covered, and one gap for each moving part and one more must stay below one cube. New text: "Continuous sliding reaches no whole arrangement that whole steps miss. The same holds for printed parts when one gap for each moving part and one more add up to less than a cube".
- `subtheorems.md`: "One fixed box plays everything on n plates". `universal_box` covers sets of legal positions with moves of one plate at a time and no other reading. New text: "For each n one fixed box becomes every set of legal positions of n plates, moved one plate at a time, when one loose key is exchanged".
- `subtheorems.md`: "The player can play every solution without seeing the hidden pieces". This holds for the machines built in the file. `not_every_machine` has one with four pieces where it fails. Add "in the machine built there, not in every machine".
- `subtheorems.md`: "Most puzzles are not small" stands above a theorem that says "some". The heading is true by the same count. At most 2^(3m b) of the 2^(2^n) sets have m or fewer rules, with b the logarithm of 2(n + 3m) + 1. For m = 2^n/(3n), rounded down, this share is at most 1/4 for n = 1 and below 1/15 for n = 2, 3, 4, 5, 8 and 12 (check 3). Lean does not state it. Write "Some puzzles are not small" or add "by the same count, not in Lean".
- `index/lean.csv`, `ArrowChain`: "4k-4 in all are exact ... for every k". Exactness needs k at least 1 and the number needs k at least 2. For k = 1 the formula gives 0 positions. New text: "for every k from 2 on". `index/theorems.md` is right.
- `index/lean.csv`, `CircuitBox`: "a box of 783481 pieces" leaves out 27648 switches, which are pieces too. New text: "a box of 27648 switches and 783481 further pieces".
- `index/lean.csv`, `PrintedBox`: "when all gaps together stay below one cell". The condition is one gap for each moving part and one more. The statement for the trimmed parts of this box is still open, as the file says.

## Survived

- 3N^2 + 4N - 8 for N from 3 on, 37n + 40g + 19 as a sum of its parts, and 165 M.
- The entries `plates_on_rods`, `compact_lean`, `universal_puzzle_lean`, `loops_kept`, `one_key`, `grid_motion`, `falling_latch`, `one_maze`, `three_mazes`, `three_positions_needed`, `pair_relay`, `two_thirds_hidden`, `arrow_chain`, `every_rule`, `rings_length`, `contact_chain`, `straight_bars`, `no_flips`, `one_body_contacts` and `forced_edit` in `index/theorems.md` agree with their Lean statements. This was a comparison by reading and not a search.
- "Without the latch no box can play a one-way move" holds for boxes with parts of any shape (`one_way_needed`).
