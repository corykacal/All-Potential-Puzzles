# Entries for index/theorems.md

### one_weight
- status: lean
- where: proofs/OneWeight.lean `one_weight` `two_heights` `weight_is_latch` `solid`; research/motion/one_weight.md
- says: Parts whose moves can be taken back, one weight that the hand never touches and a box that may be turned over play every finite puzzle, also with one-way moves. The weight needs three heights, and the other parts have 3N arrangements for N positions. With two heights every play can be taken back. For any parts with a latch and a button, the weight replaces the rule that the latch comes out only while the button is in. Latch, button and weight can be three solid parts in a hollow of eighteen cubes.
- limits: The weight comes to rest before the next push. The box stands on its feet or on its head and never lies on its side. Friction and momentum are left out. The hollow is not joined to the plates of `OneLatch.lean` in Lean.
- for: M limit
- needs: falling_latch

### only_falling
- status: lean
- where: proofs/OneWeight.lean `only_falling` `no_lift`; research/motion/one_weight.md
- says: If weights only fall and nothing lifts them or turns the box, then a finite puzzle can be played exactly when every move that lies on a round trip can be reversed. This holds for any number of weights, and one weight is enough.
- limits: One weight may need as many heights as the puzzle has positions, plus one. Parts that move by themselves for ever are not covered.
- for: M limit

# Rows for index/lean.csv

OneWeight,one_weight two_heights only_falling weight_is_latch solid,"One weight with three heights that the hand never touches, in a box that may be turned over, makes every finite puzzle from parts whose moves can be taken back; two heights give reversible puzzles only, and without turning over exactly those puzzles are played in which every move on a round trip can be reversed",Motion,M limit

# Entries for index/dead_ends.md

### weight_with_two_heights
- tried: Make a one-way move with one weight that has two heights, in a box that may be turned over, without lifting it by hand.
- why: Both heights are ends of a fall, so turning the box over brings the weight back to where it was.
- where: proofs/OneWeight.lean `two_heights`
- instead: Three heights with a part that holds the weight in the middle (`one_weight`), or a button that lifts the weight (`falling_latch`).
- for: M limit

# Rows for research/open_questions.md

| [A weight latch for six poses](motion/one_weight.md) | One weight with three heights is a latch in a box that stands on its feet or on its head (`one_weight`). On its side the weight is loose and the latch can be taken back. | (M limit) Give the weight two directions of motion and search small tables for a one-way move that survives all six poses. |

# Words for index/plain_words.md

- weight, heavy, fall, gravity, turn over, upside down: one_weight only_falling falling_latch

# More entries for index/theorems.md

### shared_command
- status: lean
- where: proofs/SharedTilt.lean `two_places` `two_places_short` `three_places` `long_play`; research/motion/shared_tilt.md
- says: Balls in separate mazes obey every command together and never meet. If n balls have two places each and a repeated command does nothing more, then every list of commands can be cut to at most n of them with the same effect, so no shortest solution is longer than n. With a pit as third place, n balls play every puzzle whose positions have different words of n bits, plus one position for the lost game. For the Chinese rings this gives shortest solutions of exactly 2^n - 1 moves with rolling balls.
- limits: Mazes are given by tables and no walls are built. Many commands are used. Balls do not block each other. The polynomial test for two places and PSPACE-completeness for three are written in the note and not in Lean.
- for: M B bound

### one_empty_place
- status: lean
- where: proofs/SharedTilt.lean `together` `one_empty_place`; research/motion/shared_tilt.md
- says: Balls run in copies of one maze under shared commands, and a repeated command does nothing more. Balls that are together stay together, and a list of commands that changes anything leaves some place empty. With the commands that take the balls from one place to another and leave the rest, the herd gets from x to y exactly when y = x, or when balls together in x are together in y and y leaves a place empty.
- limits: All places are in view. The balls may share a place because each has its own copy of the maze. That a maze has these commands is not shown.
- for: M limit
- needs: howie_arcs

# More rows for index/lean.csv

SharedTilt,two_places two_places_short three_places long_play together one_empty_place,"Balls in separate mazes that obey one shared command: with two places each n balls never need more than n commands, with a pit as third place n balls play every puzzle on words of n bits plus a lost position and have shortest solutions of 2^n - 1 moves; in copies of one maze the herd gets from x to y exactly when balls that are together stay together and a place is left empty",Motion,M B limit

# Entries for index/known.md

### howie_arcs
- cite: J. M. Howie, The subsemigroup generated by the idempotents of a full transformation semigroup (1966) and Idempotent generators in finite full transformation semigroups (1978), as reported in https://arxiv.org/abs/1704.00937
- says: The maps of a finite set to itself that are not one-to-one are exactly the products of arcs, which take one element to another and fix the rest. For n at least 3 the least number of arcs that generate them is n(n-1)/2, and a set of arcs generates them exactly when it is strongly connected and joins every pair.
- read: the report in the later paper
- gives: The full list of rearrangements that a shared tilt can make, and the least number of commands.
- use: Six tilts serve at most four places in view.
- for: M bound
- where: research/motion/shared_tilt.md

### unit_balls_no_copy
- cite: Becker, Demaine, Fekete, Lonsford, Morris-Wright, Particle computation: complexity, algorithms, and logic, https://arxiv.org/abs/1712.01197
- says: Unit particles under shared tilts can't make a conservative gate that copies a signal (Theorem 14). One domino makes copying possible. Finding a shortest list of tilts that reaches an arrangement is PSPACE-complete (Theorem 10).
- read: statements
- gives: The limit of gates made of equal balls that block each other.
- use: Put one domino into a tilt puzzle that has to copy.
- for: M limit
- where: research/motion/shared_tilt.md

### one_word_many_automata
- cite: D. Kozen, Lower bounds for natural proof systems (1977), as reported in Blondin, Krebs, McKenzie, The complexity of intersecting finite automata having few final states, https://www7.in.tum.de/~blondin/backup/papers/BKM16.pdf
- says: Deciding whether many finite automata accept a common word is PSPACE-complete.
- read: statements in the later paper
- gives: Hardness of a herd of balls in separate mazes, without any contact.
- for: B
- where: research/motion/shared_tilt.md

# More entries for index/dead_ends.md

### herd_with_two_places
- tried: Get long puzzles from many balls with two places each under shared commands.
- why: Only the last command that puts a ball somewhere counts, so n balls never need more than n commands.
- where: proofs/SharedTilt.lean `two_places`
- instead: A pit as third place (`shared_command`).
- for: M bound

# More rows for research/open_questions.md

| [A herd of balls with four tilts](motion/shared_tilt.md) | With 2n + 1 commands n balls with two places and a pit have shortest solutions of 2^n - 1 moves (`shared_command`). | (M bound) Code the commands as lists of four tilts and find the fewest places for each ball, first for three balls by computer. |

# More words for index/plain_words.md

- many balls, same tilt, shared command, together, pit: shared_command one_empty_place tilt_many_tiles unit_balls_no_copy
