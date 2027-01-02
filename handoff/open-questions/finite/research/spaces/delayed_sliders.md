# Six sliders can hide the last price difference, and five cannot

**With five named openings, two puzzles can charge the same for every play of one, three or five crossings and differ at seven. The larger of the two needs six sliders. The other can have four. Neither number can be lowered.**

Status: `Lean-accepted`. [SixSliders.lean](../../proofs/SixSliders.lean) proves `six_and_four`, the bound for any number of sliders, any integer prices and any rail price. [DelayedPair.lean](../../proofs/DelayedPair.lean) holds the pair below and proves that it agrees on every play of at most five crossings (`early`) and differs on the seven-crossing play for every rail price (`differ`).

## The pair

Intervals [low, high] on each slider, one row per opening, every slider and the rail at unit price.

Game with six sliders

    0: [4,5] [4,5] [4,5] [2,3] [2,3] [3,4]
    1: [2,4] [2,4] [2,4] [0,1] [0,1] [0,1]
    2: [2,4] [0,1] [2,3] [0,2] [0,2] [0,1]
    3: [2,3] [2,4] [0,1] [0,2] [0,1] [0,2]
    4: [0,1] [2,3] [2,4] [0,1] [0,2] [0,2]

Game with four sliders

    0: [5,6] [5,6] [5,6] [4,5]
    1: [2,5] [2,4] [2,4] [0,2]
    2: [2,4] [0,1] [2,4] [0,4]
    3: [2,4] [2,5] [0,1] [0,3]
    4: [0,1] [2,4] [2,5] [0,3]

The play 0 1 2 3 4 1 0 costs 73 in the first and 75 in the second. All 1365 reduced odd words of length at most five cost the same (`Lean-accepted`, `early`).

## Why five sliders fail

Cut a slider at a height. Each opening is then forced high (H), forced low (L) or free (N). Let d(H,F) be the weight of cuts with high set H and free set F in one game minus the other. Agreement up to five crossings and a later difference force, for some opening 0 and every F not containing 0, that the sum of d(H,F) over H containing a and b vanishes for a ≠ b outside F, while for a = b = 0 it is a nonzero constant times (-1)^|F|. For F = all but 0, x, y, the product (h0 - hx)(h0 - hy) is 1 on H = {0} and H = {x,y} and 0 on every other H. So one fixed game has, for each of the six pairs F, a cut ({0},F) or ({x,y},F). Cuts of this kind for different F are never on one slider, as heights only move openings from H through N to L. That gives six sliders. The same with (h0)(h0 - hx) on the four triples F gives four sliders in the other game.

## Scope and limits

This answers the question left in [the note on window parity](window_parity.md), where the larger count was known to lie between two and seven. The theorem is about ideal sliders with integer intervals. The comparison of SixSliders.lean with the argument above was made by its author only. No earlier result was found in the library, and the wider literature was not searched thoroughly.
