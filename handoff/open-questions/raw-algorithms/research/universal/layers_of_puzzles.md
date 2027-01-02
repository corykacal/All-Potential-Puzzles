# Puzzles built in layers

**Is there a finite list of raw parts under all puzzles, if no part may look back?** The answer depends on two things: whether the names of the buttons count, and whether moves can be reversed.

- **Names count, or some moves are one-way: no.** A wheel with 997 stops that turns one way cannot be built from smaller parts, however many you use. The same holds for every prime number of stops. The full list is known. It is one small latch and the finite simple groups.
- **Names do not count and every move can be reversed: yes, and two parts are enough.** Every finite reversible puzzle is then a layered machine of toggles and latches with two positions each.

In the terms of software: a layered machine is a pipeline of small state machines. Each stage reads the input and the states of the stages before it. It never reads a later stage. An odometer is the model. The ones digit looks at nothing, and the tens digit looks at the ones digit.

Each claim carries one of these marks: **Lean-accepted**, **written** (complete proof, no second reading), **computed** (finite check), **known** (published) or **unchecked**.

## What "builds" means

A button puzzle has a finite set of positions, and each button is a partial map of it. A button is blocked where its map is undefined. A **layered machine** is a row of parts. On every push, each part moves by a rule that depends on the button and on the positions of the parts before it. The machine **builds** the puzzle if

1. each button of the puzzle is answered by one fixed sequence of pushes,
2. a reading sends some places of the machine to positions, and every position is shown,
3. whenever the puzzle allows a button, the answer leads to a place that shows the right result.

This is the "covering" or "division" of the literature. A blocked button asks nothing of the machine. If you want a blocked push to do nothing, make that part of the button's map. The choice matters below.

## The theorem of Krohn and Rhodes in puzzle words

**Known** (1962 and 1965, stated as Theorem 1.2 in [Margolis, Rhodes and Schilling](https://arxiv.org/pdf/2501.00770)). Every finite button puzzle is built by a row of parts of two kinds.

- **A reversible part for a finite simple group H.** Each input turns it by an element of H. Only groups that already occur in the puzzle are used. H occurs if some sequences of buttons act on some set of positions like H, perhaps after positions are lumped together.
- **The latch.** It has two positions and three inputs: keep, set in, set out. It forgets its old position when it is set.

No part can be dropped. If a prime part occurs in the puzzle, it already occurs inside one of the layers. The latch is the only one-way prime. All other one-way behaviour is made of copies of it.

Simple groups are for reversible puzzles what prime numbers are for whole numbers. The smallest are the wheels with a prime number of stops. The next is A5, the 60 even arrangements of five things.

## Two theorems that say "one latch is enough"

[OneLatch.lean](../../proofs/OneLatch.lean) and the theorem above sound alike and say different things.

| | One latch in a box | Krohn and Rhodes |
| --- | --- | --- |
| How many latches | One copy for the whole puzzle | One kind, many copies |
| May parts look back | Yes, plates block each other freely | No |
| Names of moves | Forgotten | Kept |
| What one move costs | One visible change and any number of hidden slides | One fixed answer for each button |
| Other parts | Plates, 3N² + 4N − 8 solid parts for N positions | An endless list of simple groups |
| When a latch is needed | Exactly when some move cannot be reversed | Exactly when a button merges positions inside a loop (below) |
| The latch itself | Goes in at any time, comes out only while a button is in | Keep, set in, set out |

[FallingLatch.lean](../../proofs/FallingLatch.lean) is a body for the first latch: three dominoes, one of which falls. It is not a theorem about how many latches a puzzle needs.

**When layers need a latch** (written). *A finite button puzzle can be built from layers whose inputs all permute their positions exactly when no button brings two different positions p and q to one position from which p can be reached again.*

*Needed.* Suppose button b brings p and q to r, and the sequence w leads from r back to p. Take a place x that shows q. The answer to bw permutes the finite set of places, so some number c ≥ 1 of rounds brings x back to itself. After every round from the first on the machine shows p. So x shows p, and p = q.

*Enough.* Let the puzzle have n positions, numbered 1 to n. Let level(s) be the number of positions that lead to s but cannot be reached from s. A place is a pair (s, h) with 0 ≤ h < (n+1)^level(s). If button b sends p to r and r leads back to p, the levels agree, and the machine keeps h. If r does not lead back to p, then level(p) < level(r), and the machine changes h to h + p(n+1)^level(p). This map is one-to-one for each b. Two arrivals at r of the second kind show their level and their p in the leading digit of the new h. An arrival of the first kind has no partner, by assumption. A one-to-one partial map of a finite set extends to a permutation. ∎

So the two tests for a latch differ in both directions.

- **A one-way wheel needs no latch in layers.** Its moves cannot be reversed, but no button merges positions.
- **A slider on a rail needs latches in layers, if a push at the end does nothing.** Every change of its position can be reversed. But the push to the right sends the last two stops to the same stop. If a push at the end counts as blocked, no latch is needed.

Nothing in the library is contradicted. The sentence "a latch is needed exactly when some move is one-way" is about machines whose parts may look at each other and whose moves have no names.

## No finite list, with exact counts

All statements in this section are **Lean-accepted** in [LayeredWheels.lean](../../proofs/LayeredWheels.lean). A layer may be any device with at most m positions, one-way ones included.

- **Wheels** (`wheel_layers`). A wheel with n stops and one button can be built from d layers of at most m positions exactly when n is a product of d numbers from 1 to m. *Example: a 1000-stop wheel is three decimal digits. A 997-stop wheel needs a part with 997 stops.*
- **No finite list** (`no_finite_list`). For every m some wheel cannot be built from any number of layers with at most m positions. `fair_wheel` proves the same when button names are forgotten.
- **Repetition** (`repetition`). In any puzzle with such a build, a repeated sequence of buttons enters a loop after at most (m−1)m^(d−1) rounds, and the length of the loop divides a product of d numbers from 1 to m. *Example: some sequence of turns of the Rubik's Cube moves 11 edge pieces in one cycle, so a layer with at least 11 positions is needed.*
- **Ratchets** (`ratchet_layers`). A ratchet with n stops that moves on and then rests at the end can be built from d layers exactly when n ≤ (m−1)m^(d−1) + 1. *Example: three layers with two positions give a five-stop ratchet: two toggles that count and a latch that remembers the overflow.*
- **Ratchets from latches alone** (`ratchet_latches`). Exactly n − 1 latches are needed.

*Why wheels fail.* Push one button forever. The first part has at most m positions, so it enters a loop of length a ≤ m. From then on the second part sees an input of period a. Over one period it applies a fixed map to at most m positions, so it enters a loop of length ab with b ≤ m. Go on through all parts. The period of the machine is a product of numbers up to m, and the number of stops divides it.

The qualitative statement is **known**: Gécseg showed in 1965 that no finite set of automata is complete for the product without feedback. We found no earlier statement of the exact counts for wheels and ratchets in the sources below.

## How wide must the widest part be?

Call the **width** of a puzzle the least m for which layers with at most m positions are enough.

**Width theorem** (written, from known theorems). *Let every button be defined everywhere, and let the puzzle have at least two positions. Its width is the largest of 2 and the numbers μ(H), where H runs through the simple groups that occur in it and μ(H) is the smallest number of points on which H acts faithfully.* Here μ of a wheel with a prime number p of stops is p, μ(A_n) = n for n ≥ 5, and μ(M12) = 12.

*Enough.* Use the parts of the theorem above. Replace a part for H by several copies of H acting on μ(H) points, all turned by the same input. A tuple of points that only the identity fixes shows the element. *Needed.* If H occurs, it occurs in one layer, so it is a quotient of a group K of permutations of at most m points. For H of prime order p this gives p ≤ m. For other H, a theorem of Kovács and Praeger gives μ(H) ≤ μ(K) ≤ m. ∎

**What one look is worth** (written). *If no part may look at any other part, the Rubik's Cube needs a part with at least 24 positions, and 24 are enough. If parts may look at one earlier part, 12 are enough, and fewer than 12 never are.*

*With looks.* Take one part for the place of each of 11 edge pieces (12 positions) and each of 7 corner pieces (8 positions). Add one part for the flip of each of those edges (2 positions) and the twist of each of those corners (3 positions). A flip or twist reads only the place of its own piece. The last piece of each kind is determined. These are 36 parts. Twelve are needed because A12 occurs. *Without looks.* One part for each piece with 24 positions, place and orientation together, is enough. For the lower bound, the group lifts to a group G of permutations of a product of parts, and every chief factor of G appears in the action on one orbit of one part. The even flips of 12 edges give a chief factor of order 2^10 on which A12 acts. So some transitive group of degree r has this factor and A12 above it. If r ≤ 23 and the group is primitive, a simple part A12 forces r = 12, and then the group is A12 or S12, which has no such factor. If it has a blocks of size b, then A12 occurs in S_a or S_b, so a or b is at least 12 and r = ab ≥ 24. ∎

## The layers of real puzzles

**Computed** by [puzzle_layers.py](../../lab/puzzle_layers.py) with a full check of each stabilizer chain. The simple parts multiply to the size of the group, and no other set of simple parts is possible (Jordan and Hölder). The size counts all effects of button sequences.

| Puzzle | Effects | Width | Simple parts | What the layers mean |
| --- | ---: | ---: | --- | --- |
| Rubik's Cube | 43252003274489856000 | 12 | A12, A8, Z3^7, Z2^12 | Places of edges, places of corners, twists, flips and one shared parity |
| Rubik's 2×2×2, whole turns included | 88179840 | 8 | A8, Z3^7, Z2 | Places of corners, then twists |
| Megaminx | about 1.01 × 10^68 | 30 | A30, A20, Z3^19, Z2^29 | The same with 30 edges and 20 corners |
| Skewb | 3149280 | 6 | A6, Z3^7, Z2^2 | Centers, then four corners and their twists |
| Pyraminx without tips | 933120 | 6 | A6, Z3^4, Z2^5 | Edges, flips, and four free wheels |
| 15 puzzle, hole back home | 653837184000 | 15 | A15 | One layer that does not split |
| 8 puzzle, hole back home | 20160 | 8 | A8 | One layer that does not split |
| Wilson's seven-place board, hole back home | 120 | 5 | A5, Z2 | Six tokens move like five |
| Top Spin, 20 discs | 20! | 20 | A20, Z2 | Parity, then everything else |
| Hungarian Rings, 38 balls | 38! | 38 | A38, Z2 | Parity, then everything else |
| Lights Out 5×5 | 8388608 | 2 | Z2^23 | 23 toggles side by side |
| Chinese rings, 6 rings | 128 | 2 | Z2^7 | Each ring looks at the rings before it |
| Rubik's Clock | 1283918464548864 | 3 | Z3^14, Z2^28 | 14 dials, each a wheel of 12 |
| Tower of Hanoi, 4 discs, 3 pegs | about 1.63 × 10^27 | 3 | Z3^40, Z2^27 | One layer for each disc, smallest first |
| Tower of Hanoi, 3 discs, 4 pegs | about 3.01 × 10^27 | 3 | Z3^21, Z2^58 | The same |
| Tower of Hanoi, 2 discs, 5 pegs | 1492992000000 | 5 | A5^6, Z2^5 | The same |
| Perfect shuffles of 12 cards | 7680 | 5 | A5, Z2^7 | Mirror pairs of cards, then order in the pairs |
| Perfect shuffles of 24 cards | 194641920 | 12 | M12, Z2^11 | The same |
| Perfect shuffles of 52 cards | 2^26 · 26! | 26 | A26, Z2^27 | The same |
| Reversing and Mongean shuffle of 12 cards | 95040 | 12 | M12 | One layer that does not split |

**Solving by layers** means putting the first layer right, and from then on using only sequences that leave it right. Egri-Nagy and Nehaniv describe this for the pocket cube and call it killing by levels.

**Very different objects with the same primes:**

- Skewb and Pyraminx (A6, Z3, Z2).
- Rubik's Clock and the Tower of Hanoi with three or four pegs (Z3, Z2). A fifth peg brings in A5.
- Wilson's seven-place sliding board, perfect shuffles of 12 cards and the Tower of Hanoi with five pegs (A5, Z2).
- The 8 puzzle and the places of the cube's corners. A8 is the only large part of both.

Having the same primes does not make two puzzles the same. The way the layers look at each other also counts.

## Puzzles that are made of latches only

**Known** (Corollary 1.3 of Margolis, Rhodes and Schilling). Latches alone are enough exactly when no sequence of buttons permutes a set of positions in a nontrivial way. For the player this means that repeating anything, however clever, stops having an effect. With d latches it stops after d rounds (`latches_stop`, **Lean-accepted**).

| Puzzle | Latches only? | Mark |
| --- | --- | --- |
| Peg solitaire, or any puzzle that never returns to a position | Yes, because no sequence loops | written |
| One slider on a rail, pushed left or right | Yes, because both pushes keep the order of the stops | written |
| A lock that starts again after a wrong key | Yes. Checked for one code with four keys | computed |
| One marble on a tilting board | Usually. All boards up to 3×3 cells are latch-only, whatever the walls, and 16 of the 4083 boards with 4×3 cells are not. At least two cells were left open | computed |
| Small versions of Tetris | Yes for the boards computed. Open in general | known, [Exploring Tetris as a transformation semigroup](https://arxiv.org/pdf/2004.09022), section 3.2 |
| Anything with a button that always changes the position | No | Lean-accepted |

The smallest tilting board with a hidden toggle that we found has walls at `#...`, `...#`, `.#..`. The tilts right, down, left, down, left, up exchange the left cell of the middle row and the third cell of the top row.

**How often must the two kinds alternate?** The complexity of a puzzle is the least number of reversible stages in any build, where a stage may be any group. It is 0 for latch-only puzzles. It is at most 1 if every button is one-to-one where it is allowed. Put one marble on n places with buttons that can rotate all places, swap two of them and pour one into another. This puzzle has only n positions, and its complexity is n − 1. All three facts are **known** (section 1 of Margolis, Rhodes and Schilling).

## Reversible puzzles need only toggles and latches

**Theorem** (written, read a second time; rests on the theorem of Krohn and Rhodes). *Take any finite reversible puzzle in which every move changes the position, and forget the names of the moves. Then it has a fair transformation to a layered machine whose parts all have two positions. Each part is a toggle or a latch.* Every button of the machine is a legal move at every place, every move of the puzzle is offered by some button, and the lengths of solutions are kept.

*Example.* A wheel with 2k stops that turns both ways is a slider with k stops and one toggle. The slider says how high you are, and the toggle says on which side. The two buttons are "up" and "down" in place of "clockwise" and "back". At the top, "up" changes the side. A wheel with 997 stops has a fair transformation to one with 1994 stops. So the prime 997 disappears, although the one-way wheel with 997 stops needs it.

*Buttons.* Keep only the positions that can be reached from the start. This leaves a connected puzzle, and we may assume that it has a move. If its graph has no two-coloring, replace each position by two copies and let each move change the copy. This is a fair transformation. Now fix one edge, called home, with ends r and c. The level of a position is its distance from home. The button H sends r to c, c to r, and every other position to a fixed neighbor one level lower. For each move from x to y there is a button that sends x to y and every other position as H does.

*No large groups.* Let some sequences of buttons form a nontrivial group. It acts faithfully on a set of positions. Put a token on each. Take a sequence that permutes the tokens. At each push at most one token, the exception, does not follow H. Tokens at levels above 0 that follow H go down by one. The exception goes up by at most one. Tokens at level 0 that follow H stay at level 0, and there are at most two tokens there. So the sum of the levels changes by at most 1 minus the number of tokens that follow H from a level above 0. Over the whole sequence the sum returns to its value.

- *Five or more tokens.* The sum drops at every push. This is impossible.
- *Four tokens.* The sum never rises, so it stays the same at every push. Then two tokens stand at r and c and follow H at every push. They are the same two tokens all the time. So the group permutes two pairs and lies in Z2 × Z2.
- *Three tokens.* Suppose a sequence moves them in a cycle of three. Every push changes the color of every position. If the sequence has an even number of pushes, the three positions have the same color. If it has an odd number, each two neighbors in the cycle have different colors, which is impossible with two colors. So the three tokens always have the same color, and at most one is at home. Then the sum never rises, so it is constant. This forces one token to be at home and to follow H at every push. It is the same token all the time and stands at the only home position of the set, so the sequence fixes it. This contradicts the cycle. So the group has at most two elements.
- *Two tokens.* The group has two elements.

So every group in the puzzle has order 2 or 4 and its only simple part is the toggle. The theorem of Krohn and Rhodes gives the layers. The pairs of a place and the position that it shows form the fair transformation. ∎

**Computed:** for all 43 connected reversible puzzles on two, three or four labeled positions, these buttons generate loops of length 1 and 2 only. Without the two colors, loops of length 3 appear.

**Toggles cannot be left out** (from `latches_stop`). If every move changes the position, a button that is pushed again and again never stops having an effect. So latches alone are never enough.

**The obstruction is the period.** In a one-way wheel all round trips have a length divisible by p. In a reversible puzzle a move and its return make a round trip of length 2. This leaves no room for other primes.

## What layers cost

| Puzzle | Layers of two-position parts | Parts that may look at each other |
| --- | --- | --- |
| Ratchet with n stops, latches only | exactly n − 1 | ⌈log2 n⌉ |
| Ratchet with n ≥ 2 stops, toggles allowed | exactly ⌈log2(n−1)⌉ + 1 | ⌈log2 n⌉ |
| One-way wheel, n a power of 2 | exactly log2 n | log2 n |
| One-way wheel, n divisible by an odd prime | impossible | ⌈log2 n⌉ |
| Slider with n stops, latches only | at least n − 1 layers, and exponentially large rule tables are needed (known, Maler and Pnueli) | ⌈log2 n⌉ |

The last column holds for every puzzle with n positions, because parts that may all look at each other can store the position as a binary number. Ésik showed that much less feedback suffices: two-state parts are enough when each part may also look at itself and at the next one (**known**).

## Sources

All pages were read on January 2, 2027 through an automatic extraction of their text, and only the parts cited here. None was read from cover to cover.

- S. Margolis, J. Rhodes, A. Schilling, [Complexity of finite semigroups: history and decidability](https://arxiv.org/pdf/2501.00770). Theorem 1.2, Corollary 1.3, Definition 1.4, Theorem 2.1.
- A. Egri-Nagy, C. L. Nehaniv, [0908.3091](https://arxiv.org/pdf/0908.3091v2). Theorems 1 and 2, and layers for the pocket cube. It gives no list of simple parts for the 3×3×3 cube. Their software SgpDec is described in [1501.03217](https://arxiv.org/pdf/1501.03217), which was seen only as a search result.
- F. Gécseg, [On quasi-products of tree automata](https://www.jucs.org/jucs_8_2/on_quasi_products_of/G_cseg_F.pdf). Its introduction reports the theorem of 1965. The paper of 1965 was not opened.
- A [paper in Acta Cybernetica](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3242/3227) reports that a finite complete set exists exactly when each part may look at least at itself and the next one. Author and title were not noted.
- R. Borelli and others, [On cascades of reset automata](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/html/LIPIcs.STACS.2025.20/LIPIcs.STACS.2025.20.html), STACS 2025. Lemma 5.7 shows that each further reset layer adds something, with a language close to our ratchet. [A later paper](https://arxiv.org/pdf/2607.16884) treats words of length at least h in Theorem 10 and Proposition 15.
- O. Maler, A. Pnueli, [Tight bounds on the complexity of cascaded decomposition of automata](https://www-verimag.imag.fr/~maler/Papers/decomp.pdf), FOCS 1990. Exponential bounds, with the slider as the example. Formulas in the extract were damaged.
- L. Kovács, C. Praeger, [On minimal faithful permutation representations of finite groups](https://archives.maths.anu.edu.au/people/Kovacs/K084.pdf). Theorem 1. The inequality sign was damaged in the scan and was taken from the abstract.
- [A complete classification of shuffle groups](https://arxiv.org/pdf/2304.01037), Theorem 1.1, quotes the theorem of Diaconis, Graham and Kantor. Our three sizes agree with it.
- Wilson's theorem on sliding tokens, as reported in [Involve 7 (2014)](https://msp.org/involve/2014/7-1/involve-v7-n1-p03-s.pdf). Our size 120 agrees.
- R. Grigorchuk, Z. Šunić, [Asymptotic aspects of Schreier graphs and Hanoi Towers groups](https://arxiv.org/pdf/math/0601592). The button for two pegs acts disc by disc.

## Partial work

| Item | State | Next step |
| --- | --- | --- |
| Reversible puzzles need only toggles and latches | Written proof, read a second time without finding a gap, not in Lean. Rests on Krohn and Rhodes. Only one web search for earlier work, which led to road colouring and not to this statement | Lean for the statement that all groups have order 1, 2 or 4. Search again under "road colouring" and "group-free colouring" |
| Can latches be dropped for reversible puzzles? | Open. A slider with n+1 stops is n independent toggles read by how many are on, so sliders need no latch. For the triangle we know no machine of toggles | Search for a group of order 8 or 16 and a three-coloring of it in which every fixed step changes the color and every element has steps to both other colors |
| One-way puzzles without names | Necessary part by the argument of `fair_wheel`: if all round trips have a length divisible by n, the layers need every prime of n. Guess: the primes of the period, toggles and latches are enough | Prove the necessary part in Lean for any puzzle. Test the guess on wheels with one chord |
| When layers need a latch | Written proof. The program `needs_latch` and the counts from `weights` were compared for all pairs of buttons on three positions | Lean. The first half needs only `rounds_settle` |
| Width theorem and the 24 to 12 result for the cube | Written proofs with no second reading. Exact wording of the theorem of Kovács and Praeger should be read in a clean copy | Independent reading |
| Slider with n stops and two pushes, toggles allowed | Fewest two-position layers unknown. At least ⌈log2(n−1)⌉ + 1, by the ratchet inside it | Compute n = 4 and 5 |
| Fewest parts of a layered Rubik's Cube | 36 parts of width 12 are given. At least 19 are needed, by counting positions | Look for parts that carry several twists or flips |
| Latch-only boards | Boards of 4×4 cells were checked with at most four walls. 102 of 2517 are not latch-only, and some have loops of length 3 | Describe the walls that make a loop |
| Puzzles of this library | No tower was computed for them, because their moves are mostly blocked by other pieces | Use `loop_lengths` on a small board |

## Reproduce

`lean proofs/LayeredWheels.lean` takes a few seconds. `python -B lab/test_puzzle_layers.py` takes two seconds. `python -B lab/puzzle_layers.py` prints the table in about two minutes, most of it for the Megaminx.
