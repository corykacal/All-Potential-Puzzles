# Filing for moves_nobody_chooses

## index/theorems.md

### one_coin
- status: lean
- where: proofs/NobodyChooses.lean `one_coin` `coin_as_latch` `three_sides`; research/motion/moves_nobody_chooses.md
- says: A finite puzzle in which every move can be taken back, plus one coin that falls from a ridge to either side, plays exactly the finite games in which some outcomes are chosen by nobody. The same coin is also the latch, so it gives every finite puzzle with one-way moves. Numbers of visible moves are exact.
- limits: The player knows the whole state and finishes every move that was begun. The second is needed: with stops in between, throws with two sides never make one with three. Chances are not counted. Luck is compared one end at a time (`luck_one_end`). The coin may fall at once or stand for a while. The coin is a rule, and its joint with the solid box is not built.
- for: M limit
- needs: falling_latch

### no_die
- status: lean
- where: proofs/NobodyChooses.lean `every_outcome` `some_outcome` `no_die` `shaking_no_die`; research/motion/moves_nobody_chooses.md
- says: Chance adds nothing exactly when the player can have every outcome of every action for sure. For a player who never relies on luck, some outcome of every action is enough. So for a player who knows how all parts lie no box with any number of latches is a die, and a coin that is shaken where it lies is none either.
- limits: States that no plan can tell apart count as the same. The player knows everything. A closed box whose parts lie in an unknown way may look like a die.
- for: M limit

### best_plan
- status: lean
- where: proofs/NobodyChooses.lean `best_plan` `must_iff` `may_not_must` `only_delay`; research/motion/moves_nobody_chooses.md
- says: In a finite game with chance one action for each state is the best plan. Either it surely reaches the goal within n actions, n smaller than the number of states, and bad luck can force n. Or bad luck keeps every player away for ever. If every outcome may be worked back with luck, then luck only costs time.
- limits: The first part is the standard solution of games on graphs. Actions are counted, and they equal visible moves if every action changes what is seen. That the patient player arrives with chance one is a written proof.
- for: M B

## index/lean.csv

NobodyChooses,every_outcome some_outcome no_die shaking_no_die one_coin coin_as_latch three_sides luck_one_end best_plan must_iff may_not_must only_delay like_iff,A reversible finite puzzle plus one coin that falls from a ridge plays exactly the finite games in which nobody chooses some outcomes and also every finite puzzle with one-way moves; no mechanism whose steps are all chosen by a player who knows its whole state is a die; in finite games one action for each state is the best plan with the exact worst number of actions,Motion,M limit

## index/known.md

### alternating_refinement
- cite: Alur, Henzinger, Kupferman, Vardi, Alternating refinement relations, CONCUR 1998, https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf
- says: One system can replace another for a group of players if each of their moves has an answer after which every reply of the others is matched. This holds exactly when all statements about what the group can force carry over (Theorem 6). It is decided in polynomial time (Theorem 3).
- read: definitions and theorems, through a digest
- gives: The comparison of games in NobodyChooses.lean.
- use: Check whether a replacement mechanism keeps every sure plan.
- for: M B
- where: research/motion/moves_nobody_chooses.md; research/background/replacement.md

### may_must_patient_plans
- cite: Cimatti, Pistore, Roveri, Traverso, Weak, strong, and strong cyclic planning via symbolic model checking, Artif. Intell. 147 (2003), https://cris.fbk.eu/handle/11582/353
- says: With uncertain outcomes a plan may reach the goal, must reach it, or reaches it by trial and error. Algorithms find each kind and are correct and complete.
- read: abstract
- gives: The names and algorithms for the three promises that a puzzle with chance can make.
- use: Test a level with a ball or a die for a sure plan, not only for a lucky one.
- for: M example
- where: research/motion/moves_nobody_chooses.md

## index/dead_ends.md

### shaken_coin
- tried: Make a die from a coin that is shaken where it lies, with latches around it.
- why: The coin may come to lie as before, so the player shakes again until it suits.
- where: proofs/NobodyChooses.lean `shaking_no_die`
- instead: A coin that has to be lifted onto a ridge before it can fall, `one_coin`.
- for: M limit

### three_from_two
- tried: A throw with three outcomes from throws with two, where every state in between counts as a position.
- why: A player who stops after the first throw knows something that no state of the three-sided throw knows.
- where: proofs/NobodyChooses.lean `three_sides`
- instead: Show no position until the move is finished.
- for: M limit

## research/open_questions.md

| [A real box with one falling coin](motion/moves_nobody_chooses.md) | A reversible finite puzzle plus one coin on a ridge plays every finite game with chance (`one_coin`). The coin is a rule and has no shape. | (M) Let the fallen coin press one of two plates of `PlatesOnRods.lean`, and check that it is lifted only where the control allows it. |

## index/plain_words.md

- chance, luck, dice, die, coin, random, shake, surprise: one_coin no_die best_plan shaken_coin may_must_patient_plans
- add one_coin to the line "one-way, oneway, ratchet, irreversible, return"
- add one_coin to the line "tilt, ball, marble, gravity"
