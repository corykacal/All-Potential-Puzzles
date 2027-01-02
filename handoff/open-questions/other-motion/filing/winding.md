# Index rows for the winding string

## index/theorems.md

### thread_unfolds
- status: lean
- where: proofs/WindingString.lean `thread_is_unfolding` `routes_are_walks` `one_taut_shape` `price_needed` `price_enough` `price_from_home`; research/motion/winding_string.md
- says: A thread tied to the start of a maze and carried by the walker turns the maze into its tree of taut walks, for every maze, start and supply of thread, with exact move counts. Endless thread reaches a taut shape in k moves exactly when a walk of k ways cancels to it. The fewest moves between two shapes are the ways outside the longest shared piece at the tied end.
- limits: No thickness, friction or self-knotting. Length is counted in corridors. The tied end and the posts stay.
- for: M example
- needs: Motion

### thread_size
- status: lean
- where: proofs/WindingString.lean `lamp_tells_all` `nothing_iff_no_loop` `thread_size` `count_closed` `one_post` `posts_size`; research/motion/winding_string.md
- says: If only the walker's place and a lamp for a free thread are seen, different taut threads still play differently. An endless thread is replaced by a finite mechanism exactly when the walker can reach no loop. With d+1 ways at every place a thread that reaches L corridors needs exactly 2L+1 states for d = 1 and ((d+1)d^L-2)/(d-1) for larger d.
- limits: The numbers count states and not parts. The lamp theorems need a maze without double corridors, and the finite ones need finitely many corridors. For posts with one place the shape itself has to be seen. The box of solids comes from `soft_parts_bridge`.
- for: M bound
- needs: thread_unfolds

### unseen_turns
- status: lean
- where: proofs/WindingString.lean `dark_is_switch`; research/motion/winding_string.md
- says: If the player sees only whether the thread is free, a thread of any length in any maze is one switch with two positions. At least one corridor leaves from the start and the thread is long enough for it.
- limits: Hidden moves are free and not counted.
- for: M limit
- needs: Motion

## index/lean.csv

WindingString,thread_is_unfolding routes_are_walks nothing_iff_no_loop thread_size posts_size dark_is_switch,A thread tied to the start turns a maze into its tree of taut walks with exact move counts and adds nothing exactly when there is no loop; the fewest states for each length are counted,Motion,M bound

## index/known.md

### picture_hanging
- cite: Demaine, Demaine, Minsky, Mitchell, Rivest and Patrascu, Picture-Hanging Puzzles, https://arxiv.org/abs/1203.3602
- says: Every monotone rule on n nails is the falling rule of one string (Theorem 3), with length c^d for a circuit of depth d. Almost all such rules need exponential length (Theorem 6).
- read: theorems
- gives: One string carries any rule in which pulling more nails never hangs the picture again. The nails move and the string rests.
- use: One string in place of many rods when the rule is monotone.
- for: M example
- where: research/motion/winding_string.md

### tethered_robots
- cite: Kim, Bhattacharya and Kumar, Path planning for a tethered mobile robot, 2014, https://www.lehigh.edu/~sub216/local-files/tethered_robot_ICRA14_a2c0f.pdf, and https://arxiv.org/abs/2512.07303
- says: The states of a robot on a cable are a place and a reduced word for the cable, and a length limit removes some of them. The later paper links the positions to the universal cover.
- read: secondary
- gives: The states of `thread_unfolds` for a robot. Fewest states of a replacement are not its subject as far as was read.
- use: Planning with true lengths around corners.
- for: example cost
- where: research/motion/winding_string.md

### taut_walks
- cite: Stallings, Topology of finite graphs, Inventiones mathematicae 71 (1983), https://doi.org/10.1007/BF02095993
- says: Walks in a graph have one taut form, and the taut walks from a place form the tree that covers the graph.
- read: secondary
- gives: The tree in `thread_unfolds`. The Lean file proves what it uses.
- for: M
- where: research/motion/winding_string.md

## index/dead_ends.md

### winding_seen_only_when_free
- tried: Count turns around a post with a thread where the player sees only whether the thread is free.
- why: All bound states play alike, since hidden turns are not counted. Two positions are left.
- where: proofs/WindingString.lean `dark_is_switch`
- instead: Show the place of the walker too, as in thread_size.
- for: M

## research/open_questions.md

| [A thread and a post that can be pulled](motion/winding_string.md) | With fixed posts the states of a thread of each length are counted exactly (`thread_size`). | (M bound) Let one post be lifted and lowered. For one post and length at most 4 list the states and compare them by play. |

## index/plain_words.md

- loop, loops, ring, knot, rope, string, cord: thread_unfolds thread_size unseen_turns picture_hanging tethered_robots
- maze, labyrinth, path: thread_unfolds thread_size
- hidden, secret, blind, unseen, feel: unseen_turns winding_seen_only_when_free
