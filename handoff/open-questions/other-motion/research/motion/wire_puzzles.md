# Closed rings on one bar play exactly the trees

The Chinese rings are closed rings on posts beside one long bar. Each ring goes round the post of the ring before it. What can be built if each ring may go round any of the earlier posts?

**Exactly the puzzles without a loop.** Every finite tree can be built, with one ring fewer than it has positions. No threading makes a loop, so there is always exactly one direct way to the goal. A loop needs a ring that can pass the bar in more than one way. Rings add no puzzle that loose sliding blocks can't play.

## The model

There are n rings in a row, each on the bar or off it. Ring i goes round the posts of a set S of earlier rings.

**Law.** Ring i can pass the bar exactly when the earlier rings on the bar are those in S.

Why this law fits: when ring i drops through the bar, it takes the posts inside it along. These posts must already run through the bar, so their rings must be on it. An earlier ring outside S that is on the bar holds the tip of the bar back. For S = {i-1} this is the known law of the Chinese rings. For other sets it is an assumption of the model, and no wire was bent to test it.

The player may see all rings or only some reading of them. So several settings may count as one position of the puzzle.

## The theorem

All statements marked Lean are in [WirePuzzles.lean](../../proofs/WirePuzzles.lean), which builds on [Motion.lean](../../proofs/Motion.lean).

1. **Exactly the trees** (Lean, `rings_iff_tree`). A finite puzzle is played by plain rings, with some threading and some reading, exactly when its moves can be taken back, all positions are joined and it has no loop.
2. **One ring per position** (Lean, `tree_rings`, `rings_needed`). A tree with N positions needs at most N-1 rings, each around at most one post. At least log2(N) rings are needed for any puzzle with N positions.
3. **One direct way** (Lean, `one_direct_way`, `far_exact`). For every threading there is exactly one way between two settings that never turns straight back. Its length is found ring by ring from the last one. If the last ring stands right in both settings, leave it out. If not, add the way to its pattern, one move, and the way from its pattern to the goal.
4. **The longest ones** (Lean, `longest_iff`, `chinese_longest`). No two settings are more than 2^n-1 moves apart. This length occurs exactly when each ring from the third on goes round the same posts as the ring before it, except for the post two places back, which it treats the other way. Each ring is free to go round its direct neighbor or not. So 2^(n-1) of the 2^(n(n-1)/2) threadings are as long as possible (written, counted by program up to four rings).
5. **The price of depth** (Lean, `branch_price`). Let each ring go round one earlier post or none. A ring at the end of a chain of d links gets onto the empty bar, with all others off, in exactly 2^d-1 moves.
6. **Several ways** (Lean, `ways_iff_joined`). Let a ring pass at any of several patterns of the earlier rings, at least one for each ring. Then exactly the finite puzzles are played whose moves can be taken back and whose positions are all joined.
7. **Rings around the last k posts** (written). Let a(n) be the number of moves from all on to all off. Then a(n) = a(n-1) + 2a(n-k-1) + 1, with a(n) = 0 for n at most 0. A program agrees for k up to 6 and n up to 16.
8. **Nothing added** (Lean, `wire_small`, `wire_fair`). There are finitely many settings and every move can be taken back. By the comparison in `Motion.lean` such a mechanism belongs to the boxes of sliding solids without a latch.

| Each ring goes round | 4 rings | 8 rings | 12 rings | Growth per ring |
|---|---|---|---|---|
| the post before it | 10 | 170 | 2730 | 2 |
| the last two posts | 6 | 54 | 446 | 1.70 |
| the last three posts | 4 | 28 | 164 | 1.54 |
| all earlier posts, or none | 4 | 8 | 12 | one move each |

The growth rate for the last k posts is the largest root of x^(k+1) = x^k + 2.

## Why it works

**No loop.** The last ring moves at one pattern of the others only. Suppose a walk moves it twice. Between the two moves the other rings start and end at the same pattern. By induction they turned straight back somewhere, or nothing happened between the two moves and the last ring itself turned back. Hidden moves don't help. Cut out every hidden detour that turns back, until only visible turns are left.

**Every tree.** Take a position with one neighbor and remove it. Build the rest. Add one ring that goes round the post of the neighbor's ring. While the new ring is on the bar, the new position is seen. For a puzzle with loops the new ring gets one pattern for each neighbor.

**The last k posts.** Let b(n) be the number of moves from "ring n can move" to all off, for the first n-1 rings. The length rule gives a(n) = a(n-k-1) + 1 + b(n). It also gives b(n) = (2b(n-k-1)+1) + 1 + b(n-1) for n above k+1. For smaller n all n-1 rings are on, so b(n) = a(n-1). Induction shows b(n) = a(n-1) + a(n-k-1), and the formula follows.

## What was known

- The states of the Chinese rings form one path along the Gray code. See [Höck's thesis](https://edoc.ub.uni-muenchen.de/21207/7/Hoeck_Andreas.pdf), lemmas 1.4 to 1.7. It was read as a summary of the full text.
- [Przytycki and Sikora](https://arxiv.org/pdf/math/0007134), theorem 1.1, answer a question of Kauffman. An elastic ring tangled with n columns must pass a chosen arc at least 2^(n-1) times. So elastic material does not avoid the long work. The proof counts letters in reduced words of a free group. Höck, theorem 5.5, extends the count to all pairs of settings. It counts only the moves of ring 1, for the chain S = {i-1}. Other threadings are not treated there. Both were read in summary, with the theorems.
- [Cull, Merrill and Van](https://www.jstage.jst.go.jp/article/ipsjjip/21/3/21_378/_article/-char/en) define a family that joins the Tower of Hanoi and Spin-Out (abstract read).
- [US 4221386](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/4221386) is a loop puzzle in which most rings go round two posts. So such threadings exist as objects. The patent states no general law.
- The [compendium of puzzles like the Chinese rings](https://puzzles.schwandtner.info/compendium/definition.html) asks for the same condition at every ring. A branching set of rings falls outside it.
- `rings_length` in this repository plays the chain with bars that touch in pairs and have three places each.

No earlier result was found for the theorems on trees, for the list of longest threadings or for the formula with k posts. The search covered this repository and about ten web searches on Chinese rings, Gray code puzzles and wire puzzles.

## What is not covered

- The law is not derived from the shape of the wire. Large sets S may need rings too wide to handle.
- In real Chinese rings the first two rings can move together. Here one ring moves at a time.
- Strings, friction, thickness and bending are left out. Bent nails and other wire puzzles with one free part are not ring puzzles in this sense.

## For a designer

**The building block** is a closed ring around a post. It checks all earlier rings at once, and it can't get lost. One bar and N-1 rings on posts give any tree with N positions, without a box or hidden parts. The threading alone decides the difficulty.

**To try:** seven rings that branch like a family tree. Ring 1 goes round no post, rings 2 and 3 round post 1, rings 4 and 5 round post 2, rings 6 and 7 round post 3. Hang a token on one of the four end rings. Each of them costs exactly 7 moves from the empty bar, and a wrong branch must be walked back. A second version goes round the last two posts each time and takes 31 moves from all on to all off, against 85 for seven Chinese rings.

## Open

- **Does the law hold in wire for two posts?** First step: bend three rings with S = {1, 2} for the third one and try all eight settings.
- **How few rings for a given tree?** The bounds are log2(N) and N-1. A star with 2^(n-1) tips needs only n rings that go round no post. First step: list by program the trees with up to eight positions that three rings can play.
- **A branching set of rings with a string in place of the bar.** Is the least number of passes still the number of moves of ring 1? First step: write the word of the string for three rings with two branches and count its letters after all cancellations.
