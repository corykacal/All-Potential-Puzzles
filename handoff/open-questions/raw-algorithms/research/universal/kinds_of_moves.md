# Kinds of moves, and parts that look at each other

Is there a finite list of raw parts from which every puzzle can be built? **Yes, as soon as parts may look at each other in circles.** One part is then enough, and it can be as simple as a coin with two sides. Every finite puzzle with at most 64 positions, one-way moves included, can be played on a row of 63 coins. Each move of the puzzle turns over exactly one coin, so solutions keep their length and dead ends stay dead ends. Without circles of looking no finite list is enough.

The answer depends on two choices. Must the built puzzle be an exact copy, or may several arrangements of the parts show the same position? And may all parts move at once, or only one?

| Parts may look at each other in circles | Exact copy | Several arrangements may show one position |
|---|---|---|
| All parts may move at each press | Enough if one part has two places with all four steps: stay, go, come back, stay | Enough if one part has a place with two different ways out that can both lead back |
| One part moves at each press | Never enough | Enough if one part can leave a place and come back |

Each entry is an exact condition. If no part of the list meets it, the list is not enough. Without circles the answer is "never" in all four cases (`circle_needed` for two-position parts, [LayeredWheels.lean](../../proofs/LayeredWheels.lean) for larger ones).

The second half of this note asks what kinds of moves exist when a move changes several two-position pieces at once. That list is infinite but completely known, and each kind comes with a hidden quantity that a player can discover.

## 1. Exact statements

A **part** has finitely many places and arrows between them. A **network** is a finite collection of parts with a rule. The rule sees the place of every part and the pressed button. It either refuses the press or sends parts along arrows. Since the rule sees everything, only the arrows of a part matter, not the names of its signals. A network **carries** a puzzle if every position can be shown, a press is refused exactly when it is blocked in the puzzle, and otherwise the network shows the next position. One press is one press. This is the fair transformation of a button puzzle. All statements below hold for finite lists of finite parts, and the proofs are in [WiredParts.lean](../../proofs/WiredParts.lean).

**Theorem 1 (Glushkov; Lean-accepted, `exact_together`, `exact_size`).** If all parts may move at each press, a list gives an exact copy of every finite button puzzle if and only if one part has places a ≠ b with arrows a→a, a→b, b→a, b→b. For at most 2^k positions k parts are enough. *Example:* lamps that a controller can leave alone or switch.

**Theorem 2 (Letichevsky 1961; Lean-accepted, `match_together`, `match_size`).** If all parts may move and several arrangements may show one position, a list is enough if and only if one part has a place a with arrows to two different places b and c, from both of which a can be reached again. For at most 2^k positions L(k+2) parts are enough, where L depends only on the part. *Example:* a railway turntable that must move at every press and has two round trips from its home. A carousel that always goes on by one place fails, because after enough presses it stands where it stands whatever was pressed.

*Idea of the proof.* Two round trips from a can be given one common length L. Keep L groups of parts, each one step later on its trip than the next. At every moment exactly one group has just left a, and its choice of trip spells the current position in binary. The group that is at a reads it, computes the next position and chooses its trips. Two clock parts per group tell which group is which. For the converse, go to an arrangement to which one can always return, and press two buttons that lead to different positions. Some part is sent to two different places, and it can come back from both.

**Theorem 3 (one part at a time; Lean-accepted, `match_one_at_a_time`, `one_size`).** If exactly one part moves at each press and several arrangements may show one position, a list is enough if and only if one part can leave a place for another and come back. If its shortest round trip has m places, m^d copies carry every puzzle with at most m^d positions. *Example:* a counter wheel that only turns forward is enough here. It fails under Theorem 2, where it is not allowed to rest. A fuse that can only burn down fails.

*Construction.* Number the positions and write the numbers in base m. Give every part a number too. The shown position is the digit-by-digit sum, modulo m, of (turns of the part) times (number of the part). To go from p to q, turn the one part whose number is q - p, digit by digit.

**Theorem 4 (one part at a time, exact copies; Lean-accepted, `exact_one_at_a_time`, `exact_never`).** No finite list is enough. The puzzle in which each of N ≥ 3 positions leads to every other needs a part with at least N places. Three arrangements that differ pairwise in one part all differ in the same part. *Example:* an exact copy of a dial with ten stops, all joined to each other, needs a part with ten places.

**Theorem 5 (moves that can be undone; Lean-accepted, `match_undoable`, `undoable_of_carries`).** Ask that every press of the network can be undone by one press. Such networks carry only puzzles with the same property. With one part per press, a list carries all of these puzzles if and only if one part can go from one place to another and straight back. So any reversible slider is enough. One-way moves come from a rule that treats the two directions differently, not from the parts.

**Theorem 6 (coins; Lean-accepted, `coins`, `coins_least`).** Let every move change the position. A puzzle with at most 2^d positions is carried by 2^d - 1 coins, with exactly one coin turned per press. If every position leads to every other one, N positions need at least N - 1 two-position parts when one part moves per press. So 2^d - 1 is exact for N = 2^d.

The position is the exclusive or of the numbers of the coins that show heads, and the coin to turn is p xor q. This is the solution of the [chessboard coin puzzle](https://mathworld.wolfram.com/ChessboardCoinPuzzle.html), which is therefore a machine for every puzzle with at most 64 positions. One more coin is needed if some press is allowed to keep the position.

*When N is not a power of two (written).* N - 1 coins are not enough. Each setting would need its N - 1 neighbours to show the N - 1 other positions, so all 2^(N-1) settings are in use and each position takes the same share of them. Then N divides a power of two. So N = 3 and N = 7 need exactly 3 and 7 coins. Five positions need exactly 6 (computed: an exhaustive search finds nothing on 5 coins, and `SIX_COINS` in the program is a solution on 6). Six positions need 6 or 7.

**Theorem 7 (circles; Lean-accepted, `circle_needed`, `circles_are_enough_and_needed`).** Number the parts and let each part look only at itself and at earlier parts. Then no number of two-position parts carries the wheel with three positions, whatever the parts do and even if all may move at every press. The first k parts repeat after 2^k presses in the end, and 3 does not divide 2^k. With circles the same coins carry everything.

**Theorem 8 (two neighbours are enough; written, and computed for 12 random puzzles with at most 4 positions).** Let no press be blocked, and let all coins move at once. Then every puzzle is carried press for press by coins that are each set by a rule reading at most two other coins and the button.

*Proof.* Let k be the number of bits of a position. The next position after a list w of presses is a table with 2^k entries, and a tree of k choices by one bit reads it out. Each choice splits into two steps that read two coins each, so the tree takes 2k steps. Work ahead: for every list w of presses that may still come, keep the half-finished trees that compute the position after w. When button b is pressed, every tree for the list "b, then w" makes one step and becomes a tree for w. Older bits are passed along a row of coins. By induction each tree, finished with the bits that are still kept, gives the position after its list, so the finished trees always show the present position. As a start fill every tree for w with the position after w. ∎ The number of coins is at most a constant times (2B)^(2k) k for B buttons, far more than in Theorem 6.

**Theorem 9 (one lever per passage; written, and computed for 60 random graphs with at most 9 passages).** Take a connected puzzle in which every move can be undone and no two passages join the same two positions. Give each passage a lever that turns whenever the passage is used. A setting is legal if exactly one position is odd, where a position counts its turned levers and the start counts one more. That odd position is the one shown. Then any legal setting can turn exactly the levers of the passages at its position, and each turn is that move.

*Proof.* Turning the lever of passage ab changes the parity of a and b only. If the odd position is p, exactly one position stays odd if and only if p is a or b, and then it is the other one. ∎ So the legal settings alone are the rule, one piece moves per move, and there are no inner moves. In [UniversalPuzzle.lean](../../proofs/UniversalPuzzle.lean) inner moves are needed because any two arrangements that show the same position must be joined. Here the levers remember which loops were walked an odd number of times. This is the Z/2 homology cover of the graph. *Example:* a maze with a flag at each door that flips when you pass. The flags tell where you are.

## 2. Kinds of moves on two-position pieces

Aaronson, Grier and Schaeffer classify all reversible moves on two-position pieces. A kind contains everything that can be composed from given moves if pieces may be swapped freely and spare pieces in known positions may be used, as long as they return (Theorem 3). There are 13 affine kinds and, beyond them, one kind per k ≥ 3 and four more. `kind` in [kinds_of_moves.py](../../lab/kinds_of_moves.py) finds the kind of a move. "Smallest" is the fewest pieces of a move of exactly this kind. "Families" says what can never change when the smallest move may be used on any pieces without spare pieces.

| Kind | Smallest move | What never changes | Physical puzzle |
|---|---|---|---|
| Swaps only | swap 2 | number of heads | token and tile puzzles with two colours |
| NOTNOT | turn 2 | parity of heads | three cups, turn two at a time |
| NOT | turn 1 | nothing | Lights Out and every panel of plain switches |
| CNOT | 2: if A is up, turn B | the all-down setting stays alone | lit-only light games |
| CNOTNOT | 3: if A is up, turn B and C | parity, all-down | lit-only games with even neighbourhoods |
| CNOTNOT, NOT | 3 | whether two plays differ in parity | none found |
| T4 | 4: if an odd number is up, turn all | parity, all-down and all-up stay alone, overlap parity of two plays | none found |
| F4 | 4: if an even number is up, turn all | heads modulo 4 | none found |
| T4 with NOTNOT, or with NOT | 4 | overlap parity of differences between plays | none found |
| T6 | 6: if an odd number is up, turn all | heads modulo 4, all-down, all-up | none found |
| T6 with NOTNOT, or with NOT | 6 | differences keep their count modulo 4 | none found |
| Fredkin | 3: if A is up, swap B and C | number of heads | exchange puzzles with a lock |
| C_k, k ≥ 3 | k: turn k pieces that are all alike | heads modulo k | none found |
| Fredkin, NOTNOT | 3 | parity of heads | none found |
| Fredkin, NOT | 3 | parity of the difference between two plays | none found |
| Toffoli | 3: if A and B are up, turn C | nothing | Chinese rings, Spin-Out |

"None found" means that neither this library nor one web search for coin games showed one. The names of existing puzzles are from memory and unchecked. Three warnings:

- **Lights Out is not the linear kind.** Its buttons ignore the lights, so each one is a fixed shift and the kind is NOT, or NOTNOT if each button turns an even number of lights. The linear kind needs a move that looks: turn B only if A is lit.
- **A fixed board adds further hidden quantities.** The table assumes that a move may be used on any pieces. Peg solitaire has moves of the last kind, and its known invariants come from the board.
- **Spare pieces matter.** With the Toffoli move alone, n pieces fall into n + 2 families (computed, n = 3 to 7), since nothing can start with fewer than two heads. With spare pieces everything is joined.

**Theorem 10 (Three Alike; written, computed for k = 3 and 4 up to 2k + 1 pieces).** In a row of n ≥ 2k - 1 coins a move turns over any k coins that show the same face. Two settings can be joined if and only if their numbers of heads agree modulo k. *Proof.* A move changes the number of heads by k. Conversely let t tails and h heads be given with t ≥ k and h ≥ 1. Turn k tails including b, then turn back the other k - 1 together with a head a. This swaps a and b in two moves. By symmetry it works for h ≥ k, and one of the two holds since n ≥ 2k - 1. So all settings with h heads are joined, and h is joined to h + k whenever h + k ≤ n. ∎ With 2k - 2 coins the setting with k - 1 heads is stuck.

**Every move on three switches (computed, all 40,320).** Toffoli 37,980. CNOT 1,152. Fredkin with NOT 480. Fredkin with NOTNOT 450. CNOTNOT 72. CNOTNOT with NOT 72. C_3 36. Fredkin 30. NOT 24. NOTNOT 18. Swaps only 6. A move picked at random almost never hides a quantity, so a puzzle with a discoverable one has to be designed.

**The kind never limits which puzzles can be carried (written).** If each button of a puzzle permutes the N positions, use N coins of which one shows heads, and let the button permute the coins. This uses swaps only, the smallest kind. So the kinds describe what a player can reach inside one given box. They are not a list of raw puzzles.

**Spare pieces that are not returned.** If they may end in another position that does not depend on the play, the list stays the same except that each kind with NOTNOT merges with its partner with NOT (known, Section 2.3 of the paper; its proof in the appendix was not read).

**Three places.** No such list is known for wheels with three or more places. Some kind there cannot be made from finitely many moves, and it is open whether there are uncountably many kinds (known, Gu, Theorem 4.1 and Remark 4.2).

**Holes for designers,** smallest first: three alike (C_3, at least 5 coins), four with an odd count (T4), four with an even count (F4), six with an odd count (T6), and a lamp that turns two others (CNOTNOT with a free switch). Each is a flat row of discs and a tool that closes only on allowed groups.

## 3. What was known

| Source | Used for | How read |
|---|---|---|
| Letichevsky 1961, as stated in [Dömösi and Ésik, On the hierarchy of ν_i-products](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3338/3323) | Theorem 2, also for feedback of length 2 | machine extract of the page with damaged symbols; the 1961 paper was not read |
| Glushkov 1961, as cited by [Gécseg and Imreh, On star-products](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3364/3349) | Theorem 1 | the citing page names the result but not the condition; the four steps are from memory and now proved in Lean |
| [Dömösi, On homomorphically α_i-complete systems](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3242/3227) | each part may look at most one place ahead (α_2): two-state parts are enough for matching positions, and α_0 and α_1 have no finite list | extract |
| [Imreh, On α_i-products of automata](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3156/3141) | with bounded looking ahead no fixed bound gives exact copies from two-state parts (Theorems 2 to 5) | extract, the bound in Theorem 4 was unreadable |
| [Dömösi and Ésik, Product hierarchies](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3381/3366), Theorem 1 | for general lists, each further neighbour adds power | extract |
| [Dömösi and Gécseg 1992](https://publi.math.unideb.hu/paper/3988/download/10_5486_PMD_1992_40_1-2_09.pdf), Corollary 3.3 | if one press may take several steps, two neighbours are as good as all, and one is not | extract |
| [Dömösi and Nehaniv, Algebraic Theory of Automata Networks, chapter 5](https://epubs.siam.org/doi/abs/10.1137/1.9780898718492.ch5) | Letichevsky's criterion and two neighbours | abstract only |
| [Nehaniv, Asynchronous networks can emulate any synchronous network](https://uhra.herts.ac.uk/id/eprint/161/1/900614.pdf), Theorem 1 | parts that move in any order, at the price of waiting | extract |
| [Bridoux, Castillo-Ramirez, Gadouleau, Complete simulation](https://arxiv.org/pdf/1504.00169), Theorems 2 and 6 | one network that simulates all maps, one part at a time, over many steps | extract |
| [Aaronson, Grier, Schaeffer](https://arxiv.org/abs/1504.05155), Theorems 3, 7, 8 | Section 2 | extract of the first part of the paper |
| [Gu, Non-binary alphabets](https://ar5iv.arxiv.org/html/1606.00804), Theorem 4.1 | three places | extract |
| [Arzhantseva, Guentner, Špakula](https://arxiv.org/pdf/1101.1993), Section 2.3 and Lemma 3.3 | Theorem 9 | extract |

No earlier result was found for Theorems 3, 4, 5 and the use of the chessboard coins as a machine for all puzzles. The search covered the papers above and about ten web searches. That does not show that none exists. Theorems 1 and 2 are old. What is added there is the Lean proof, the part counts, and blocked presses.

Related in this library: [OneLatch.lean](../../proofs/OneLatch.lean) needs one latch for one-way moves because its parts only block each other. Theorem 5 is the same fact for networks.

## 4. Partial work

Nothing in this section is established.

- **Six positions on six coins (open).** The random search reached 16 unmet needs as its best value in about 27,000 restarts. A need is a setting in use together with a position that no single turn leads to. Zero would be a solution. So it came nowhere near one, which suggests that 7 coins are needed, but it proves nothing. The same search found the solution for five positions on six coins at once. The exhaustive search (`fewest_coins.cpp`, arguments `6 6`) was stopped after ten minutes without an answer. *Next step:* the settings not in use form subcubes at distance at least three from each other. Run the exhaustive search once for each such pattern.
- **One neighbour is not enough (draft argument, read once by its author).** If each two-position part reads only one part and the button, the places after a list of presses depend on one earlier bit each, and the source depends only on the length of the list. In a group of such lists, those of equal length differ by sign changes, and the rest is cyclic. So the symmetric group on three cups, with the buttons "swap" and "rotate", cannot occur. *Next step:* write it out with the minimal ideal of the finite semigroup and test small cases.
- **Few neighbours for every part of Theorem 2 (idea).** Combining Theorem 8 with the clocks of Theorem 2 should give a network in which each part looks at no more than five others, for every list that passes Letichevsky's criterion. This would answer two questions printed by Dömösi and Ésik in 1987. Chapter 5 of the book of 2005 may already contain it. *Next step:* read that chapter, then write the proof with the count.
- **Theorem 9 in Lean, and the least number of levers.** Not attempted. The number of passages is an upper bound only. Sixty-three coins show that wired rules need fewer, while a rule that is only a set of legal settings may need more.
- **T6 on more than 7 pieces, and the longest solution of Three Alike.** Not computed. `families` and `longest` in the program do it for small n.
- **Physical examples in the table.** They need a check against real puzzles, above all the lit-only games and Spin-Out.
- **The wording of Glushkov's and Letichevsky's papers.** Both are quoted from later papers. Check them in the book of Dömösi and Nehaniv.
