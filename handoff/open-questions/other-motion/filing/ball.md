# Filing for one_ball

## For index/theorems.md

### one_ball
- status: lean
- where: proofs/OneBall.lean `one_ball` `few_tilts` `size_of_tray` `door_iff` `only_doors` `tray_small` `hand_reverses`, research/motion/one_ball.md
- says: Every finite puzzle with N positions, also with one-way moves, is a flat tray of square cells with one ball that rolls until a wall stops it. The stripe in which the ball rests is the position. From every resting place the plays with exactly k changes of the stripe match the solutions with k moves. Each move takes at most 4N + 6 tilts. The tray has 10N - 1 by 8N - 1 cells and only one cell for each ordered pair of positions depends on the puzzle. If the ball is pushed by hand and can stop anywhere, every move can be reversed.
- limits: The ball fills one cell and every tilt is held until it rests. One tilt that is changed while the ball passes a crossing leads past the doors to every position (computed for 2 to 6 positions). No bouncing, friction or diagonal tilt. `BallCard.lean` has a box with one falling ball and a punched card for the same job, with an unfinished proof. Tilts inside a position are not moves.
- for: M limit
- needs: motion

### tray_by_hand
- status: written
- where: research/motion/one_ball.md
- says: A finite flat tray with one ball that is pushed by hand plays a puzzle that can be reversed exactly when the graph of the puzzle has a finite planar emulator. Seven positions with a move between any two have none. Six have one, the icosahedron with opposite corners in the same color.
- limits: Flat trays only. Which graphs have a finite planar emulator is not settled.
- for: M limit
- needs: one_ball planar_emulators

### tray_bounds
- status: written
- where: research/motion/one_ball.md
- says: Trays with one common outline and painting for all puzzles on N named positions have at least N(N - 1) cells. If a position has D moves, one of them takes at least log3(2D/3 + 1) tilts from some resting place, and a third dimension changes only the base to 5.
- limits: Far below the 4N + 6 tilts of the known tray. `tilt_bound` has the order N^2 for trays with one marked cell for each position, already for two moves at each position.
- for: bound
- needs: one_ball

## For index/lean.csv

OneBall,one_ball few_tilts size_of_tray door_iff only_doors tray_small hand_reverses,"One ball that rolls in a tilted flat tray until a wall stops it plays every finite puzzle exactly, also with one-way moves; at most 4N+6 tilts for each move, 10N-1 by 8N-1 cells, one door for each ordered pair; a ball pushed by hand only makes moves that can be reversed",Motion,M limit

## For index/known.md

### tilt_automata
- cite: Fekete, Friemel, Kramer, Reinhardt, Rieck, Scheffer, Tilt Automata, Gathering Particles With Uniform External Control, 2026, https://arxiv.org/abs/2603.02796
- says: One ball in a flat tray of quadratic size follows any finite automaton with two letters, with four tilts for each letter. Every row of tilts between marked cells can be replaced by letters and is not shorter (section 4, Lemma 14 in the preprint).
- read: section 4 in extracts
- gives: A flat tray of order N^2 is enough for two arrows from each state.
- use: Ready layout when each position has exactly two moves.
- for: M example
- where: research/motion/one_ball.md

### planar_emulators
- cite: Chimani, Derka, Hliněný, Klusáček, How not to characterize planar-emulable graphs, 2011, https://arxiv.org/abs/1107.0176 and Rieck, Yamashita, Finite planar emulators for K4,5 - 4K2 and K1,2,2,2 and Fellows' conjecture, 2008, https://arxiv.org/abs/0812.3700
- says: Seven vertices that are all joined have no finite planar emulator (Euler's formula). Connected graphs that can be drawn on the projective plane have one. Graphs with emulators are closed under taking minors. Some graphs have a finite planar emulator although they can't be drawn on the projective plane.
- read: definitions and listed facts of the first, title and abstract of the second
- gives: Exactly the graphs that one ball pushed by hand plays in a flat tray.
- use: Look here before drawing a flat maze for a map with crossings. Repeated rooms can remove them.
- for: M limit
- where: research/motion/one_ball.md

## For index/dead_ends.md

### reversible_lane
- tried: Give each position of a tilt tray a row of resting places that can be walked in both directions, with an exit at each.
- why: Where the ball can go back and forth between ends of corridors, each place has only two neighbors. A third corridor at such a place lets the ball roll past it in one direction.
- where: research/motion/one_ball.md
- instead: Let the ball go around in a loop and give each fork a way up to the exit and a way down to go on.
- for: M

### touching_shafts
- tried: Put the outer corridors of the tray side by side without a wall between them to save room.
- why: A ball that starts in the middle of a corridor rolls sideways into the next one and rests in a wrong stripe.
- where: research/motion/one_ball.md
- instead: Leave one wall cell between parallel corridors.
- for: cost

## For research/open_questions.md

| [How few tilts for each move?](motion/one_ball.md) | One ball in a flat tray plays every puzzle with N positions with at most 4N + 6 tilts for each move (`one_ball`). At least about log3 N are needed. | (bound) Replace the round trip through all forks by a branching tree of forks with a way back to the root. Check whether the shafts still fit in order N^2 cells. |

## For index/plain_words.md

- tilt, ball, marble, gravity: one_ball tray_by_hand tray_bounds tilt_automata
- one-way, no way back, trap: one_ball
- maze, labyrinth, path: one_ball tray_by_hand planar_emulators
