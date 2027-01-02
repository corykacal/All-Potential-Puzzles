# A census of real puzzles by their raw form

**Answer.** We took 128 small instances of real puzzles from 20 physical families and removed everything physical. What is left of a puzzle is its positions, its moves, its start and its goal. Many puzzles that look different are then exactly the same puzzle. Three pancakes, three books and the 2 by 2 by 1 cube are one puzzle. So are six light switches, a lock with three dials and a suitcase with six things. But the number of raw types depends on what may count as the same.

| Two puzzles count as one if | Different among 128 |
|---|---:|
| positions, moves, start and goal match one to one | 112 |
| every move is answered by exactly one move, and the number of ways is kept | 112 |
| every move is answered by exactly one move (fair form) | 96 |
| as before, and blind alleys and the lengths of corridors are ignored | 72 |
| a move may be answered by any number of moves (stretched form) | 6 |
| as before, and a solved puzzle stays solved | 3 |

So the sample does not shrink to a short list while the length of a solution still matters. It shrinks to three types when only "can I still win" matters. One type stands out in between. 48 of the 128 puzzles are a straight corridor in disguise, among them the Chinese rings, the wolf with the goat and the cabbage, Lights Out 3 by 3 and five queens. The rest are nearly all different from each other. [CorridorForm](../../proofs/CorridorForm.lean) gives the exact test for a disguised corridor.

Status of the numbers in this note: computed for the 128 instances listed in `lab/raw_types.csv`, unless another status is given. The sample was chosen by hand, so counts describe the sample and not all puzzles.

## How a puzzle is measured

`lab/raw_types.py` explores all positions that can be reached and prints the features below. `lab/raw_types_puzzles.py` holds the rules of the 128 puzzles and states what counts as one move. For 93 puzzles the file states the expected solution length: a well-known or published one, the one stored with the website puzzle, or for boards found by search the one found then. The program stops if it gets another. `lab/test_raw_types.py` compares the methods with slower ones on random small puzzles and passes in about ten seconds.

- **Fair form.** The smallest puzzle in which each move is still answered by exactly one move. It keeps the lengths of solutions and the dead ends. It forgets how many good and bad moves there are. Each fair form gets a code, so equal forms are found automatically.
- **Counting form.** The same, but it also keeps how many moves lead to each kind of position. It keeps the number of shortest solutions.
- **Stretched form and stretched number.** Only "solved or not" is seen and moves are free. If a solved puzzle stays solved, one number decides everything, by `kind_decides` in [FairMoves](../../proofs/FairMoves.lean) (Lean-accepted).
- **Independent parts.** The prime factors of the move graph as a Cartesian product.
- **Loops left.** Loops that remain when two moves of different pieces may be swapped, as in [reconfiguration](../background/reconfiguration.md).
- **Comebacks.** In one shortest solution with the fewest changes of the moving piece, how often a piece moves again after another one moved.
- **Backward.** Whether fewer positions lie within the solution length of the goal than of the start. Only positions that can be reached from the start are counted, which favours working backward when moves are one-way.

## Twins: exactly the same puzzle

Each row is one puzzle in several bodies. Positions, moves, start and goal match one to one.

| Twins | Why |
|---|---|
| Pancakes 3, sorting 3 books by swapping neighbours, cube 2 by 2 by 1 | Two self-undoing moves reach all six orders of three things. The positions form a ring of six and the start lies opposite the goal. |
| Lights Out 2 by 2 (all lit), suitcase with 4 things in any order | Each button is used once at most and the order does not matter. Pressing a button is packing a thing. |
| Lights Out 3 by 3 (all lit), the same with only the middle lamp lit, Merlin 3 by 3 | In all three the nine buttons are independent and five of them must be pressed. They are nine separate switches with five turned wrong. |
| Six light switches, lock with 3 dials of 4 digits, coupled lock where each knob turns the next dial too, suitcase with 6 things | A dial with four digits is a ring of four places, which is also two switches side by side. The coupled lock has the same moves after renaming its positions. |
| Hanoi 3 discs with moves to the next peg only, ternary sweep lock with 3 bolts | All 27 positions lie on one line and the goal is at the far end. |
| Chinese rings and SpinOut with 4 or 6 pieces | The same rule in metal and in plastic. Known, see below. |
| Hanoi 3 discs, monsters passing three globes | The same rules told as a story. Known from psychology, see below. |
| Jugs 3 and 5 with a tap, jugs 8, 5 and 3 without a tap | The 8 jug holds exactly what the other two can hold together, so it never runs short. It is the tap. |
| Four knights change places on 3 by 3, four trains on a ring of 8 stations | The knight moves on the outer eight squares form one ring. This is the well-known string and buttons trick. |
| Nested bowls 5 deep, bar held by a bolt, straight corridor of 6 rooms | Every step allows only going on or going back. |

If start and goal may be chosen anew, the binary disc lock with 4 discs joins Chinese rings 4.

## Twins under fair moves

These pairs have different numbers of positions or of solutions, but each move in one is answered by exactly one move in the other.

| Same fair form | Why |
|---|---|
| Wolf, goat and cabbage; Chinese rings 3 with only the last ring on | Both are the corridor of 8 rooms entered at the far end. Lean-accepted as `wolf_is_rings`. Seven crossings match seven ring moves. |
| 5 queens, Lights Out on a ring of 5, nested bowls 5 deep, bar held by a bolt, corridor of 6 rooms | A board with queens is 0 to 5 single moves from a full solution. Each move changes this by one, and unless it is 5 some move makes it worse. |
| 3-puzzle 2 by 2, sorting 4 books by swapping neighbours, brick pyramid of 6, jigsaw strip of 6, suitcase with 6 things, six switches, the three locks with 4 digits or switches above, the website puzzle Exchange under all three rules | The corridor of 7 rooms. The three rules of Exchange differ only in the number of shortest solutions: 684, 648 and 36. |
| Lights Out 2 by 2, cube 2 by 2 by 2 with half turns only, pin in a bent channel, suitcase with 4 things | The corridor of 5 rooms. |
| Missionaries and cannibals, jealous couples (2 or 3 pairs) | Forget who is married to whom. Any legal crossing of numbers can be made by some legal choice of persons. For 3 pairs both are the corridor of 14 rooms and need 11 crossings, with 4 and 486 shortest solutions. |
| Hanoi 4 discs from a corner, the same from the mixed start with discs on pegs 1, 2, 3, 1 from the smallest | Both need 15 moves, and no fair test tells the two starts apart. |
| Pancakes 3 and its twins, website Relay level 2 | The corridor of 4 rooms. |

**Unexpected.** A puzzle with one forced path and a puzzle where order does not matter at all can have the same fair form. Chinese rings seem to be the model of a hard puzzle and a row of switches the model of an easy one, and both are corridors. The difference is the number of wrong moves, which only the counting form sees. This is the physical evidence for the idea that few raw algorithms appear in many bodies. It is also a warning that a fair form does not measure difficulty.

## The corridor theorem

Let all moves be reversible and let d be the number of moves still needed.

**Theorem** (Lean-accepted, `corridor_iff`). The puzzle has the fair form of a corridor with D+1 rooms exactly when, among the positions that can be reached, no move leaves d unchanged, d is never more than D, and every position with d below D has a move that raises d by one.

**Physical example.** In a suitcase every thing put in or taken out changes the work left by one, and until the case is empty something can be taken out. So it is a corridor. `switches` (Lean-accepted) says this for any number n of switches: they are the corridor of n+1 rooms.

In Hanoi with three pegs the smallest disc can move between the two wrong pegs without changing d, so Hanoi is no corridor.

## What the features show

- **Undoing.** 97 puzzles are reversible. 16 have one-way moves but can never be lost. 15 can be lost.
- **Stretched number.** 113 puzzles have number 2, which means that nothing can go wrong for good. Five have number 3: the three Sokoban levels, Theseus and the Minotaur, and the peg solitaire cross. They can be lost at every moment until they are solved. Ten have number 4: they can be lost, but also be brought to a position where they cannot. No puzzle of the sample has a higher number, though every number occurs for some puzzle (`every_kind` in FairMoves, Lean-accepted).
- **Independent parts.** Only the 12 instances made of switches, dials, packing and Lights Out split. In Lights Out 3 by 3 the nine parts are invisible to the player, since every button touches several lamps.
- **Greed.** Taking any move that puts a piece right solves 10 puzzles: packing, switches, Exchange, and sorting by any swap. In 75 puzzles such a move can lead away from the goal. In 27 it never does but the player gets stuck without one. For 16 no count of misplaced pieces was defined.
- **Working backward** meets fewer positions in 35 puzzles, the same number in 79 and more in 14. The strongest case is Sokoban Microban 2, with 13 times fewer.

**Number of kinds.** Six features give 96 combinations: reversible, one-way but never lost, or can be lost; one or several shortest solutions; an odd loop or none; loops besides swaps or none; comebacks or none; fewer positions backward or not. 24 combinations are impossible by the rule below. The 128 puzzles fill 31 of the other 72. If the same features are dealt out at random, they fill 41 of the 72 on average, in 3,000 trials between 31 and 48. So the features are linked, but they do not split puzzles into a handful of kinds. The five fullest kinds hold 65 puzzles.

**Rule** (written). If all loops come from swapping two moves, then no loop is odd. Proof: modulo two, every loop is then a sum of squares. A square has four moves, so each sum has an even number of moves. Example: a box where parts only get in each other's way in pairs of independent moves can be coloured like a chessboard.

## Holes: combinations that no puzzle of the sample has

All 41 holes can be filled, each with at most seven positions. So the rule above is the only logical law among the six features. The search tried every puzzle with at most five positions and at most three pieces, where each move changes the place of one piece. From six positions on it drew 2.3 million puzzles at random, so a size of 5 or less is the true minimum within this class, and a size of 6 or 7 is the smallest found.

In the last column each number names a position by the places of its pieces. `a-b` is a move that can be undone and `a>b` is one-way.

| Undoing | Shortest solutions | Odd loop | Loops besides swaps | Comebacks | Fewer backward | Positions | Smallest example |
|---|---|---|---|---|---|---:|---|
| reversible | several | yes | yes | no | yes | 5 | 0 to 1 in 2: 0-2 0-3 0-4 1-3 1-4 3-4 |
| reversible | several | yes | yes | yes | yes | 7 | 310 to 012 in 4: 000-300 000-002 300-330 300-310 300-302 330-310 002-012 002-302 |
| reversible | several | no | no | yes | no | 6 | 001 to 111 in 4: 000-100 000-001 100-101 100-110 101-001 110-111 |
| reversible | several | no | no | yes | yes | 7 | 202 to 100 in 4: 000-001 000-100 002-022 002-001 002-202 001-101 100-101 |
| reversible | several | no | yes | yes | yes | 7 | 12 to 31 in 4: 00-10 00-30 02-12 20-10 20-30 10-12 30-31 |
| reversible | one | no | yes | no | yes | 5 | 0 to 1 in 2: 0-3 0-4 1-4 2-3 2-4 |
| reversible | one | no | yes | yes | no | 6 | 00 to 01 in 3: 00-30 30-32 30-31 33-32 33-31 31-01 |
| one-way, never lost | several | yes | yes | no | yes | 5 | 0 to 1 in 2: 0>2 0>3 0>4 3>1 4>1 2>4 |
| one-way, never lost | several | yes | yes | yes | no | 6 | 00 to 01 in 4: 01>00 00>10 20>00 01>11 21>01 10>20 10>11 20>21 11>21 |
| one-way, never lost | several | no | no | no | no | 4 | 00 to 11 in 2: 00>01 00>10 01>11 10>11 |
| one-way, never lost | several | no | no | no | yes | 5 | 00 to 11 in 2: 00>01 00-02 00>10 01>11 10>11 |
| one-way, never lost | several | no | no | yes | no | 6 | 002 to 200 in 4: 000-020 000-200 000>002 020-220 020-022 200-220 002>022 |
| one-way, never lost | several | no | no | yes | yes | 7 | 100 to 111 in 4: 000-100 000-010 100-101 100-110 010-110 010-011 111>101 111>110 111-011 |
| one-way, never lost | several | no | yes | no | yes | 5 | 0 to 1 in 2: 0>2 0>3 0-4 2>1 3>1 |
| one-way, never lost | several | no | yes | yes | no | 6 | 111 to 001 in 4: 000>001 010>000 011>001 010>011 110>010 011>111 111>110 |
| one-way, never lost | several | no | yes | yes | yes | 7 | 100 to 010 in 4: 010>000 000-100 010-011 010>110 100-101 100>110 101-111 011-111 110>111 |
| one-way, never lost | one | yes | yes | no | no | 3 | 0 to 1 in 2: 1>0 0>2 2>1 |
| one-way, never lost | one | no | no | no | no | 2 | 0 to 1 in 1: 0>1 |
| one-way, never lost | one | no | no | no | yes | 4 | 0 to 1 in 2: 0>2 0-3 2>1 |
| one-way, never lost | one | no | no | yes | no | 4 | 00 to 01 in 3: 00>10 11>01 10>11 |
| one-way, never lost | one | no | no | yes | yes | 5 | 01 to 00 in 3: 10>00 01-02 01>11 11>10 |
| one-way, never lost | one | no | yes | no | no | 4 | 0 to 1 in 3: 1>0 0>3 2>1 3>2 |
| one-way, never lost | one | no | yes | yes | no | 4 | 00 to 10 in 3: 00>01 10>00 01>11 11>10 |
| one-way, never lost | one | no | yes | yes | yes | 5 | 00 to 10 in 3: 00>01 10>00 01-02 01>11 11>10 |
| can be lost | several | yes | yes | no | no | 5 | 0 to 1 in 2: 0>3 0>4 3>1 4>1 4>2 3>4 |
| can be lost | several | yes | yes | no | yes | 5 | 0 to 1 in 2: 0>2 0>3 0>4 3>1 4>1 3>4 |
| can be lost | several | yes | yes | yes | no | 7 | 010 to 110 in 4: 000-100 010>000 000-020 110>100 100-120 110-120 120-020 120>122 |
| can be lost | several | yes | yes | yes | yes | 7 | 01 to 20 in 4: 02>00 20>00 10>00 01>00 22>02 02>12 01>02 22>20 10>20 12>22 12>10 |
| can be lost | several | no | no | no | no | 5 | 00 to 11 in 2: 00>01 00>10 01>02 01>11 10>11 |
| can be lost | several | no | no | yes | no | 7 | 010 to 100 in 4: 001>000 000>010 000-100 001-011 001-101 010-011 100>110 100-101 |
| can be lost | several | no | no | yes | yes | 7 | 122 to 020 in 4: 000-100 000-002 000-020 100-102 100>110 002-102 122>102 |
| can be lost | several | no | yes | no | no | 5 | 0 to 1 in 2: 0>3 0>4 3>1 4>1 4>2 |
| can be lost | several | no | yes | yes | no | 7 | 011 to 001 in 3: 010>000 000-001 000>100 011>010 001>011 011>111 001-101 101>100 111>101 |
| can be lost | one | yes | yes | no | no | 3 | 0 to 1 in 1: 0>1 0>2 1>2 |
| can be lost | one | yes | yes | yes | no | 5 | 11 to 01 in 3: 00>01 00>02 10>00 01>02 11>10 |
| can be lost | one | yes | yes | yes | yes | 5 | 00 to 01 in 3: 00>02 00>10 01>02 11>01 10>11 |
| can be lost | one | no | no | no | no | 3 | 0 to 1 in 1: 0>1 1>2 |
| can be lost | one | no | no | no | yes | 4 | 0 to 1 in 2: 0>2 0>3 3>1 |
| can be lost | one | no | no | yes | no | 5 | 00 to 01 in 3: 00>10 01>02 11>01 10>11 |
| can be lost | one | no | no | yes | yes | 5 | 01 to 00 in 3: 10>00 01>02 01>11 11>10 |
| can be lost | one | no | yes | yes | no | 5 | 10 to 11 in 3: 00>01 10>00 01>02 01>11 11>10 |

Many holes are empty only because the sample has few puzzles with snap-in parts. An empty cell does not show that nobody has made such a puzzle.

## The three most promising holes

**1. Rings that snap on.** *Chinese rings with a spring: a ring can always be pushed on, but it comes off only under the usual rule.* One-way moves, never lost, one shortest solution, no loops besides swaps, and pieces have to come back. No puzzle of the sample is like this. The player can always start again by pressing everything in, yet can undo almost nothing directly.

Theorem (written). With n rings, all on at the start, the shortest solution has exactly n²/2 moves rounded up, and it is unique. The ordinary rings need about 2^(n+1)/3.
Proof. Ring k comes off only when ring k-1 is on and all before it are off. Let c(k) be the cost of clearing when only ring k is on. Consider the last time ring k comes off. Before it, ring k-1 had to be pushed on. After it, only ring k-1 is on below k. The rule for the lower rings does not look at ring k. Hence c(k) = 2 + c(k-1) and c(1) = 1, so c(k) = 2k-1. Now let T(n) be the cost from all on. When ring n comes off for the last time, rings 1 to n-2 have been cleared, which costs at least T(n-2). Then comes the removal and then c(n-1). This gives T(n) = T(n-2) + 2n-2 with T(1) = 1 and T(2) = 2, which is n²/2 rounded up. Equality leaves no free move in any step, so the solution is unique. Computed for n from 2 to 6: lengths 2, 5, 8, 13, 18, one solution each, every position can be reached from every other, and no loops besides swaps.

**2. One choice of risk.** *A tilt tray with two one-way gates: one lane is long and has no holes, the other is short with a hole beside every stop.* This is stretched number 5. The player can still choose between a game that cannot be lost and a game that can be lost until the last move, and there is no way from the second to the first. The smallest such puzzle has five positions: solved, lost, safe, risky and the start (`ladder` in FairMoves). Real puzzles of the sample stop at number 4. No tray has been designed.

**3. Blocks that click in for good with one shuttle.** *A box with a slide that must stand left, right, left, right while blocks click in between, and a block put in too early shuts out an earlier one.* It can be lost, has one shortest solution, no loops at all, the slide has to come back, and working backward is easier. Argument by hand for k blocks: block i fits only if the slide is left for odd i and right for even i, and only while no later block is in. Then each set of blocks can be built in one order only, so the move graph is a tree and the only solution has 2k-1 moves. For k = 3, 13 positions lie within the solution length of the start and 6 within that of the goal. This count was made by hand and not by the program.

## What is known

- Same puzzle in different stories: psychologists call these problem isomorphs. [Gunzelmann and Blessing 2000](https://escholarship.org/content/qt1z35z517/qt1z35z517.pdf?t=recjkx) compare Hanoi with two retold versions, one of them a monster story, and find large differences in difficulty for people. So equal raw form does not mean equal difficulty. The older papers of Hayes, Simon and Kotovsky were not opened.
- [Merrill and Van 2010](https://sites.science.oregonstate.edu/math_reu/proceedings/REU_Proceedings/Proceedings2010/2010MerrillVan.pdf) treat Hanoi and SpinOut together and show that the SpinOut positions follow the binary Gray code (Theorem 4.6).
- [Goertz and Williams 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/html/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.html) give unique shortest and longest solutions for the Ziggu puzzles. Those are not in the sample.
- [Schwandtner's compendium of ring-like puzzles](https://puzzles.schwandtner.info/compendium/printview.html) lists many bodies of one rule and calls one of them equivalent to Hanoi (entry CR061). His [Kugellager paper](https://www.schwandtner.info/publications/Kugellager.pdf) says that each position allows one way on, with 5^n - 1 ball moves. Our model follows this statement and not his table of conditions.
- [Bockholt and Zweig 2015](https://aalab.cs.rptu.de/gruppe/Former%20Members/bockholt/PDFs/Bockholt_WhyIsThisSoHard.pdf) measure the move graphs of 173 Rush Hour cards. They do not compare different puzzles.
- Every connected graph splits into prime parts in one way only (Sabidussi, cited in Section 2 of [this paper](https://arxiv.org/pdf/1308.2101)).
- No earlier census of different puzzle families by bisimulation was found in six web searches and in this library. That is not a proof that none exists.

## Partial work

- **Sources of some known lengths** (unchecked). The numbers for Panex (3, 13, 42), Klotski (81), Sokoban Microban 1 (33), the 8-puzzle start (31) and the Rush Hour cards were recalled and agree with the program, but no source was opened for them. Next step: open one source for each.
- **The hardest Rush Hour card.** The program finds 60 moves and 2,332 positions. The layout was recalled from a published list and the name is unchecked. Next step: compare with the list.
- **Kugellager** (model only). Next step: enter the published table of conditions and check that it gives the same line of 5^n positions.
- **The level between fair and stretched forms** (computed, no theory). "Ignore blind alleys and corridor lengths" is a procedure applied to the fair form, called `shape` in the program. Whether it is the smallest form under some relation between puzzles was not examined. Next step: state that relation and prove it.
- **Comebacks** are counted in one chosen solution, so the number can be too high when several solutions have the fewest changes. Next step: minimise over all of them.
- **Board comparison** was limited to the 118 puzzles with at most 3,000 positions. Among these there are 99 boards when start and goal are ignored. Next step: raise the limit for the ten large ones.
- **Rings that snap on.** That all 2^n positions reach each other and that swaps explain all loops is computed for n up to 6 only. No mechanism was drawn. Next step: prove both for every n and design a spring for one ring.
- **The click-in box and the risk tray** are pictures and not designs. Next step: enter the click-in rule in `lab/raw_types_puzzles.py` and confirm the count by hand above.
- **Holes of six or seven positions.** It is not known that they are smallest. Next step: try all puzzles with six positions.
- **Flat burrs.** A random search for three-piece flat burrs with long solutions found at most three moves, so the two assembly puzzles of the sample were drawn by hand. Real burrs with known piece numbers are missing. Next step: enter published ones.
- **Missing families.** Disentanglement, Ziggu, Crazy Elephant Dance, and full-size cubes are not in the sample. Crazy Elephant Dance was left out because its exact rule was not found.
- **Scratch files** in `handoff/open-questions/raw-algorithms/partial/census/`. `fam.py` computes the rings that snap on and is the only record of that check. `holes.txt` is the full output of the search for holes. `stats.py` gives the counts in this note and the comparison with random features. `same.py` lists all groups of equal puzzles, which `lab/raw_types.py --same` also does. `run1.txt` is the full list of features. `find_maze.py` and `find_small.py` chose boards for the sample. They and `cells.py`, `check.py`, `run1.py`, `table.txt` and `q.txt` can be deleted.
