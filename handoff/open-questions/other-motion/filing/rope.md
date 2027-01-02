# Index rows for the thick rope

## index/theorems.md

### rope_between
- status: lean
- where: proofs/ThickRope.lean `finite_between` `tolerant_small` `slack_needed`; research/motion/thick_rope.md
- says: If the states of a mechanism fall into finitely many cells and a looser mechanism can pass inside each cell without a visible change, then a finite mechanism with at most one state per cell lies between the two, and it is reversible if the strict one is. Without the slack there are mechanisms with three signs that no finite one can imitate.
- limits: The cells are a hypothesis in Lean. The finite mechanism may allow plays that the strict one refuses.
- for: M limit

### rope_cells
- status: written
- where: research/motion/thick_rope.md
- says: In a bounded room with finitely many solid parts and ropes of radius 1 and fixed length, slack ε up to 0.4 in radius, room and zones gives finitely many such cells. One rope of length L needs about 15 L/√ε bits and a term logarithmic in the room.
- limits: Read a second time. No friction or stiffness. Ends may be tied but not held in a direction.
- for: M limit
- needs: rope_between thickness_by_distance relaxed_rope_classes

### ring_on_rope
- status: lean
- where: proofs/ThickRope.lean `ring_on_rope` `no_loop`; research/motion/thick_rope.md
- says: A ring on a rope of fixed length that comes out of a hole plays exactly the finite connected reversible puzzles without a round tour. This holds for every rule on where the rope fits, and a rope that fits once into each place gives all of them.
- limits: Only the sign at the place of the ring is seen, and it has to tell which moves are possible. The ring moves from place to place. Slack rope is always pulled in.
- for: M limit

### rope_memory_bound
- status: lean
- where: proofs/ThickRope.lean `rope_memory` `every_rope_counts` `ropes_at_most` `same_place` `tied_rope`; research/motion/thick_rope.md
- says: With a thick rope and places that all look different, no mechanism that plays the same has fewer states than there are ways for the rope to lie. With n posts in a row and a rope through 2n doors these are at least 2^n and at most 5^(2n). A rope tied at both ends keeps its side at each of n posts even if it may run through itself.
- limits: It counts states and not parts. Flat grid model. Nothing is lifted over a post. The ropes that are tied at both ends have different lengths.
- for: M bound cost

## index/lean.csv

ThickRope,finite_between ring_on_rope rope_memory tied_rope,A mechanism with slack inside finitely many cells has a finite one next to it; a ring on a rope plays exactly the finite connected reversible puzzles without a round tour; a rope past n posts needs at least 2^n states,Motion,M limit bound

## index/known.md

### relaxed_rope_classes
- cite: Ozawa, Ropelength-Filtered Knot Spaces, https://arxiv.org/abs/2604.17905
- says: For thick closed curves of one knot type and bounded length, only finitely many components stay apart after a small relaxation (Corollary 6.22). Finiteness without relaxation is Question 6.28.
- read: extracts of Section 6
- gives: The closed curve case of `rope_cells`, without room, parts or explicit numbers.
- use: Cite it for the straight motion between two close ropes.
- for: limit
- where: research/motion/thick_rope.md

### thickness_by_distance
- cite: Boissonnat, Lieutier, Wintraecken, The reach, metric distortion, geodesic convexity and the variation of tangent spaces, https://pmc.ncbi.nlm.nih.gov/articles/PMC6777504/
- says: A closed set has reach at least r exactly when points closer than 2r are joined inside the set by a way of length at most 2r arcsin of their distance over 2r (Theorem 1).
- read: theorem
- gives: One inequality that says how thick a rope is.
- use: Check thickness along a motion.
- for: limit
- where: research/motion/thick_rope.md

### tethered_robot
- cite: Kim, Bhattacharya, Kumar, Path Planning for a Tethered Mobile Robot, https://www.lehigh.edu/~sub216/local-files/tethered_robot_ICRA14_a2c0f.pdf
- says: A search on pairs of a place and the way of a cable of fixed length, with a thin cable.
- read: extracts
- gives: The state graph of a ring on a thin rope. It does not say which graphs arise.
- use: Cite it for the state graph.
- for: M
- where: research/motion/thick_rope.md

## index/dead_ends.md

### round_tour_on_a_rope
- tried: Play a puzzle with a round tour by a ring that drags a rope of fixed length behind it.
- why: The ring can always go on around the tour and the rope would get longer without end.
- where: proofs/ThickRope.lean `no_loop`
- instead: A ring without a rope, or one_maze.
- for: M limit

### exact_rope_is_finite
- tried: Show that a mechanism with a rope plays like a finite one with no slack at all.
- why: Compactness gives finitely many cells only after a little relaxation. One ball in a room with infinitely fine walls already fails.
- where: research/motion/thick_rope.md
- instead: rope_between
- for: M limit

## research/open_questions.md

| Question | What has been established | Next test |
| --- | --- | --- |
| [A rope without slack](motion/thick_rope.md) | With slack a rope puzzle has a finite one next to it. Without slack this fails for infinitely fine walls. | (limit) Decide it for a rope in a room with finitely many flat walls. Begin in the plane with a rope of the shortest length between two clamps. |
| [A rope that folds](motion/thick_rope.md) | A ring on a rope that is always pulled in plays exactly the puzzles without a round tour. | (M limit) Let each corridor hold two strands, let slack stay in the room, and search rooms with at most five places. |

## index/plain_words.md

- loop, loops, ring, knot, rope, string, cord: add ring_on_rope rope_between rope_cells rope_memory_bound
- slack, loose, tolerance: rope_between rope_cells
- memory, remember: rope_memory_bound
