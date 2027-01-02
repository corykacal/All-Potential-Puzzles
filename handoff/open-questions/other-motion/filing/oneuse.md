# Filing for parts that work once

## index/theorems.md

### single_use
- status: lean
- where: proofs/SingleUse.lean; research/motion/single_use.md
- says: A puzzle can be played with k parts that work once exactly when no solution route has more than k one-way moves. Parts with several uses can be mixed and only the sum of uses counts. For a finite puzzle some number is enough exactly when no one-way move lies on a loop, and then N-1 is enough. A play with m one-way moves uses at least m uses, and this is the least price of a reset. A part whose wear no position depends on is not needed. Weights that only fall play the same finite puzzles (`OneWayParts.same_class`).
- limits: Every step that uses nothing can be taken back. Forces, chance and unreliable parts are not treated. The right behavior is asked from every state, not only from a fresh start.
- for: M limit
- needs: Motion

### single_use_box
- status: lean
- where: proofs/SingleUseBox.lean; research/motion/single_use.md
- says: A finite puzzle is a closed box of loose sliding blocks with k parts that go in and never come out exactly when no route has more than k one-way moves. For N positions, N at least 3, (2k+1)N^2+3(k+1)N+k-1 parts are enough, move counts are exact, and m one-way moves push in exactly m of the single-use plates.
- limits: That the plates never come out is a house rule. The number of ordinary parts is not the least. Nothing turns.
- for: M limit
- needs: single_use plates_on_rods OneLatch

## index/lean.csv

SingleUse,single_use_iff uses_iff loops_iff stairs_iff none_iff from_start Kit.price stock_price Kit.no_return Kit.show_wear,"The fewest parts that work once is the largest number of one-way moves on a route; only the sum of uses counts; finitely many are enough exactly when no one-way move lies on a loop; the price of a reset is at least the number of one-way moves made; wear that nothing feels is worth nothing",Motion,M limit
SingleUseBox,box_iff single_use_box once_price,"A finite puzzle is a closed box of loose solid blocks with k plates that go in and never come out exactly when no route has more than k one-way moves; (2k+1)N^2+3(k+1)N+k-1 parts are enough for N positions; m one-way moves use exactly m of these plates",PlatesOnRods OneLatch Motion SingleUse,M limit

## index/known.md

### devices_that_end
- cite: Demaine, Hendrickson, Lynch, Toward a general theory of motion planning complexity, ITCS 2020, https://arxiv.org/abs/1812.03592
- says: Every device whose states never repeat, and that does anything, has a passage that works once (Lemma 17). One-player mazes of such devices are in NP (Lemma 18). They are NP-complete if using a passage can open another one or must close another one, and in NL otherwise (Theorem 22).
- read: statements about these devices
- gives: The difficulty of mazes made only of parts that wear out. It does not count how many are needed.
- use: If every move of a puzzle wears something out, its solutions are short and quick to check.
- for: M B limit
- where: research/motion/single_use.md

The entry `gadget_reset_hardness` in known.md is also used here.

## index/dead_ends.md

### unfelt_uses
- tried: Get several one-way moves from a part with several uses when nothing else feels how many are left.
- why: A player can waste the uses. The arrangements with all uses gone must still be the whole puzzle, so the part was not needed.
- where: proofs/SingleUse.lean `Kit.show_wear`; research/motion/single_use.md
- instead: Let every use block or free another part, as the teeth of a ratchet bar can.
- for: M limit

## research/open_questions.md

| [Fewest plates beside the single-use parts](motion/single_use.md) | k parts that work once are enough exactly when no route has more than k one-way moves (`single_use_box`). The box has k + 1 rows of plates. | (M cost) Use two rows in turn, with two more plates that say which row is being prepared. Write the legal states and test them on all puzzles with three positions. |

## index/plain_words.md

- add to "one-way, oneway, ratchet, irreversible, return": single_use single_use_box unfelt_uses
- add to "dead, end, mistake, trap, undo, safe": single_use
- new line: break, tab, glue, seal, drop, once, wear, reset: single_use single_use_box unfelt_uses devices_that_end gadget_reset_hardness
