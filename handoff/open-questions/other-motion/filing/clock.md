# Filing for self_movers

## index/theorems.md

### clock_or_box
- status: lean
- where: proofs/SelfMovers.lean `solutions_same` `slow_hands` `free_small` `box_iff` `deadline_no_box` `once_at_rest`; research/motion/self_movers.md
- says: A part that moves by itself has exactly the solutions that it would have if the player turned it by hand, always the same way round, provided the player may act as often as he likes between two ticks. With one act for every tick solutions can be lost. A mechanism in time is like a box at rest exactly if in every state a tick can pass without loss and the player can do at once what the tick does.
- limits: One beat, a fixed result of each tick, and no act during a tick.
- for: M limit

### one_clock
- status: lean
- where: proofs/SelfMovers.lean `every_turn` `hook_needed` `one_clock`; research/motion/self_movers.md
- says: Every mechanism in time is a box of n plates for its acts plus one shaft that turns by itself, one test plate and n note plates. Each pull of the shaft moves one plate and has at most one hook. Without hooks it fails.
- limits: The box for the acts is an assumption. The rods must let go while the shaft turns. The list of pulls is longer than 2^n.
- for: M
- needs: OneLatch

### clock_for_latch
- status: lean
- where: proofs/SelfMovers.lean `clock_for_latch` `wound_play` `solids_and_clock` `at_once_iff`; research/motion/self_movers.md
- says: One clock replaces the latch. Every puzzle, also with one-way moves, is played by acts that can be taken back and one clock, with the same number of moves and one tick for each. A one-way move that happens at once still needs the latch.
- limits: That a box of solids without a latch plays the acts is taken from UniversalPuzzle.lean and PlatesOnRods.lean and is joined only in writing.
- for: M limit
- needs: one_clock

### lossless_clock
- status: lean
- where: proofs/SelfMovers.lean `lossless_clock` `always_back`; research/motion/self_movers.md
- says: Take acts that can be taken back and a clock whose tick never brings two states together, as without friction. The finite puzzles that can be played with it are exactly those in which every move lies on a round trip. So a clock that replaces the latch in every puzzle has to forget something at its tick.
- limits: Finitely many states and one beat. That friction is what forgets in a real clock is an explanation and not part of the theorem.
- for: M limit
- needs: clock_for_latch

### slow_player
- status: lean
- where: proofs/SelfMovers.lean `calm_iff` `late_is_forever` `no_hurry_iff` `around_no_hurry`; research/motion/self_movers.md
- says: In a finite mechanism a player who may need any time to think before each act plays an ordinary box, whose steps are the acts that come again and again. In the end he may also wait for what comes by itself. What is possible after as many ticks as there are states stays possible for ever. A clock that only runs around hurries nobody.
- limits: After thinking, the player can hit one exact tick.
- for: M example

### momentum
- status: lean
- where: proofs/SelfMovers.lean `roll_iff` `running_start` `stops_inside` `counter_states` `free_pushes` `sweep`; research/motion/self_movers.md
- says: Without friction r pushes of size F bring a ball exactly to the places reached without going higher than its first energy plus rF. If it rests after each push, effort does not add up. With free and uncounted pushes the ball gets everywhere that a walker on a flat track gets.
- limits: Whole units of energy and a ball that is a point. Every push adds energy. A ball with exactly the energy of a hump passes it here, and a real one needs a little more.
- for: M example

### gravity_filters
- status: lean
- where: proofs/SelfMovers.lean `nested` `filter_iff`; research/motion/self_movers.md
- says: The relation "from rest at x the ball can get to y" is exactly a relation that is reflexive, transitive, and in which two places that reach a common third one are comparable. Regions of two starts are nested or apart.
- limits: Lean treats tracks with junctions. Straight tracks are written.
- for: M limit

### two_knocks
- status: lean
- where: proofs/SelfMovers.lean `slows_down` `two_knocks` `rhythm_no_box`; research/motion/self_movers.md
- says: A ball in a cup with rim H, pushes F below H with 2F at least H, and a loss of c for each tick gets out at the second push exactly if g ticks between the pushes satisfy gc at most 2F - H. No box at rest is like this cup.
- limits: At most one push for each tick in the last statement, which speaks about all energies.
- for: M example

## index/lean.csv

SelfMovers,solutions_same box_iff one_clock hook_needed clock_for_latch solids_and_clock at_once_iff lossless_clock slow_hands calm_iff no_hurry_iff roll_iff running_start filter_iff sweep two_knocks rhythm_no_box,"For quick hands a part that moves by itself has the solutions of a crank turned by hand and takes away waiting; one clock is enough for every mechanism in time and replaces the latch; a clock that never brings two states together plays exactly the puzzles in which every move lies on a round trip; a slow player plays an ordinary box; momentum adds up pushes and friction makes an exact deadline",Motion,M limit

## index/known.md

### moving_obstacles
- cite: Reif, Sharir, Motion planning in the presence of moving obstacles, J. ACM 41 (1994), https://www.cs.hmc.edu/courses/2001/spring/cs154/assignments/Papers/p764-reif.pdf
- says: Planning among obstacles that move on a given schedule is PSPACE-hard with a speed limit (Theorem 2.1) and NP-hard without one (Theorem 4.1).
- read: statements, through a digest
- gives: Hardness of planning in time. It does not compare a clock with a box at rest.
- use: A puzzle with a turning obstacle and a slow player piece.
- for: M limit
- where: research/motion/self_movers.md

### interval_merge_trees
- cite: Curry, The fiber of the persistence map for functions on the interval, https://arxiv.org/abs/1706.06059
- says: Studies functions on an interval through the trees in which their low regions join.
- read: title only
- gives: The closest relative of `gravity_filters`. Read it before claiming anything about straight tracks.
- for: M
- where: research/motion/self_movers.md

The entry `input_output_gadgets` exists already. Add research/motion/self_movers.md to its `where`.

## index/dead_ends.md

### waiting_never_hurts
- tried: Call a mechanism in time a box as soon as waiting never hurts.
- why: The tick can also give something that the player can't do alone. Both directions are needed.
- where: research/motion/self_movers.md
- instead: clock_or_box
- for: M

### visible_speed
- tried: Show that a ball with momentum is no finite mechanism, or that it differs from a walker, when pushes are free and not counted.
- why: The player can always push more, so no play shows the energy.
- where: proofs/SelfMovers.lean `free_pushes`
- instead: Count the pushes, or allow one push for each tick.
- for: M

## research/open_questions.md

| [How long must the shaft be?](motion/self_movers.md) | One shaft with hooks carries out every tick rule on n plates with n + 1 hidden plates (`one_clock`), but the proof uses more than 2^n pulls. | (M bound) For a rule given by a circuit, let the shaft follow the gates and count pulls and hidden plates. |

## index/plain_words.md

- time, clock, timer, wait, hurry, quick, slow, rhythm, knock: clock_or_box one_clock slow_player two_knocks
- ball, marble, momentum, speed, hump, running start: momentum gravity_filters two_knocks
- one-way, latch: add clock_for_latch lossless_clock
- friction, forget, pendulum: lossless_clock slow_player
