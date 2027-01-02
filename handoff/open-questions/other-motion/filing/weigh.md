# Entries for index/theorems.md

### two_jugs
- status: lean
- where: proofs/WeighPour.lean `two_jugs` `measure`; research/motion/weigh_and_pour.md
- says: Two jugs that hold p and q units without a common divisor, with a tap and a sink, reach exactly 2(p+q) contents. All but one form a ring of 2(p+q)-1 places joined both ways, the last is both full, and every other move ends where both jugs are full or empty. The fewest moves from both empty to a place are its distance along the ring. To have d units in the right jug, 0<d<q, takes exactly 2 min(k, p+q-1-k) moves with kp = d modulo p+q.
- limits: Exact amounts, no stopping in between, two jugs only. From other places than both empty the one-way moves can be shorter than the ring.
- for: example

### jugs_finite
- status: lean
- where: proofs/WeighPour.lean `small_iff` `fair_iff` `silver_not_small`; research/motion/weigh_and_pour.md
- says: Two jugs that start empty are like a finite mechanism exactly when some number of fillings of one is as much as some number of fillings of the other. Jugs of sizes 1 and √2 are not. Every move can be taken back by one move exactly when the sizes are equal.
- limits: The contents can be seen, so not finite only means that infinitely many contents come up. Real jugs have errors, so the infinite case is an ideal.
- for: M limit

### seesaw_compare
- status: lean
- where: proofs/WeighPour.lean `compare` `rods_needed`; research/motion/weigh_and_pour.md
- says: The rule that one row of n plates shows a number at most that of another row is one balance, and it takes exactly 2^n-1 rods even if a rod looks at any number of plates.
- limits: No hidden pieces. With them far fewer rods can do. That the seesaw stops a forbidden setting is a rule of the model. The same rule from slotted levers takes 2n-1 levers with three points each (`lever_count`).
- for: M bound

### seesaw_even
- status: lean
- where: proofs/WeighPour.lean `even_rule` `balances_needed`; research/motion/weigh_and_pour.md
- says: The rule that an even number of n+1 plates is on needs 2^n balances side by side, and 2^n rods are enough.
- limits: Known as a bound for inequalities (Jeroslow 1975). All balances have to allow the setting, and nothing is hidden.
- for: M bound

### beam_latch
- status: lean
- where: proofs/WeighPour.lean `beam_fair` `no_memory` `beam_small` `rocker_moves`; research/motion/weigh_and_pour.md
- says: A beam that settles at once after each move of a weight can be taken back step by step exactly when no single step leads out of its dead zone. Without a dead zone it has no memory. With one weight on the left pan, the table or the right pan it remembers which pan had the weight last.
- limits: The beam blocks nothing and is not joined to the box of `OneLatch.lean`. It is not the latch of that box, since both sides need the weight.
- for: M limit

# Row for index/lean.csv

WeighPour,two_jugs measure small_iff fair_iff silver_not_small compare even_rule balances_needed rods_needed beam_fair no_memory beam_small rocker_moves rocker_one_way,"Two jugs with sizes p and q without a common divisor are a ring of 2(p+q)-1 places and both full, with the exact fewest moves; two jugs are like a finite mechanism exactly when their sizes have a common measure; one balance compares two n-digit numbers where rods need exactly 2^n-1; the even rule on n+1 plates needs 2^n balances; a beam that settles is one-way exactly when one step leads out of its dead zone",Motion,M bound limit example

# Entries for index/known.md

### jug_steps
- cite: Shieh, Tsai, Jug measuring: Algorithms and complexity, Theoretical Computer Science 396 (2008), 50-62, https://ir.lib.nycu.edu.tw/bitstream/11536/9338/1/000256199100005.pdf
- says: The amounts that n jugs can measure are the multiples of the greatest common divisor up to the total size (Theorem 1). With m the least number of fillings and emptyings that add up to x, the fewest steps lie between max(2m-n, m) and 2m (Theorems 11 and 12). Improves bounds of Boldi, Santini and Vigna. Finding the fewest steps is hard to approximate.
- read: summary of the theorems
- gives: The classical background of `two_jugs`.
- use: Bounds for puzzles with more than two jugs.
- for: example
- where: research/motion/weigh_and_pour.md

### even_inequalities
- cite: Jeroslow, On defining sets of vertices of the hypercube by linear inequalities, Discrete Mathematics, 1975, cited in Kaibel and Weltge, https://arxiv.org/abs/1311.3255
- says: Every set of settings of n switches is cut out by at most 2^(n-1) linear inequalities, and the settings with an even number on need that many.
- read: the introduction of the second paper
- gives: The bound in `seesaw_even`.
- use: A seesaw is no better than rods for even and odd.
- for: M bound
- where: research/motion/weigh_and_pour.md

# Entry for index/dead_ends.md

### balance_for_parity
- tried: Save rods for the rule "an even number is on" by using seesaws side by side.
- why: No balance forbids two odd settings, so each odd setting needs its own.
- where: proofs/WeighPour.lean `even_rule`
- instead: Hidden pieces that pass the parity on from plate to plate.
- for: M

# Row for research/open_questions.md

| [Jugs seen only as full or empty](motion/weigh_and_pour.md) | Two jugs without a common measure are not like a finite mechanism when the contents can be seen (`jugs_finite`). | (M limit) Decide the same when only full and empty can be seen. First show that two different totals are at some time on different sides of q. |

# Words for index/plain_words.md

- water, jug, pour, fill, empty, measure: two_jugs jugs_finite jug_steps
- balance, seesaw, scale, weight, heavy, compare: seesaw_compare seesaw_even beam_latch even_inequalities balance_for_parity
- latch, one-way: beam_latch
