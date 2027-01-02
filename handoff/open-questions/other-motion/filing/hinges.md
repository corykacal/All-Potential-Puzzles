# Filing for hinged parts and levers

## index/theorems.md

### one_lever
- status: lean
- where: proofs/OneLever.lean `only_allowed` `which_puzzles` `builds` `one_lever` `every_puzzle` `one_of_three` `parts_count`; research/motion/hinged_parts.md
- says: The position of a finite puzzle is read directly on plates with two places, and one push may move many parts. Boxes of sliding blocks are exactly the puzzles with reversible moves in which, for some way to mount the plates, every move pushes all its plates the same way. With one lever they are exactly the puzzles with reversible moves. With one latch and no lever the moves may be one-way if all one-way moves go the way of the latch. With one lever and one latch they are all finite puzzles. The box has n+N+3m+7 connected parts for n plates, N positions and m moves.
- limits: No two positions may look the same on the plates. The lever and the latch are rules and not solids. Faces are square, and a wedge can replace the lever. Parts move by whole cubes and do not turn. The box counts as built in every position, and assembly is not treated. Hidden pushes are not counted.
- for: M limit

### contact_list
- status: lean
- where: proofs/OneLever.lean `Plan.meet_iff` `Plan.wall_iff` `Plan.wall_stops` `Plan.shape_whole` `Plan.wall_whole`; research/motion/hinged_parts.md
- says: For parts that slide in one plane every finite list of forbidden displacements between two parts is realized by connected blocks of cubes between a floor and a lid. Two parts collide exactly when the list says so, and no part can leave its layers.
- limits: The blocks reach through many layers, three for each entry of the list, and how they are assembled is not treated. Displacements in all three directions at once are not covered.
- for: M

### hinges_add_nothing
- status: lean for the step from finitely many pieces to finitely many states, written for hinged parts
- where: proofs/HingedParts.lean `small_of_pieces`; research/motion/hinged_parts.md
- says: A mechanism whose states fall into finitely many pieces, each joined without a visible change, plays like a finite one, and reversible steps stay reversible. So finitely many rigid parts joined by hinges, with finitely many looks given by polynomial conditions, play a finite puzzle whose moves can be reversed.
- limits: That such sets have finitely many connected pieces is cited. Plays with infinitely many changes are left out.
- for: M limit

### levers_no_maze
- status: lean
- where: proofs/HingedParts.lean `straight` `straight_clean` `every_set`; research/motion/hinged_parts.md
- says: Straight slotted levers with stops give linear rules on the travel of parallel plates. They can allow any set of settings, but every allowed setting is then one straight push away from every other one, and no third setting shows up on the way. So a maze needs parts that block each other.
- limits: Plates move by fractions t/m of their way. Hinges without straight guides are not linear.
- for: M limit

### lever_count
- status: written
- where: research/motion/hinged_parts.md
- says: A rule that a weighted sum of n plates is at most b, with no weight zero and n at least 2, needs exactly n-1 levers when each lever ties three points and there is one stop.
- limits: Several stops, and bars that hold more than three points, are not covered.
- for: M bound

## index/lean.csv

OneLever,only_allowed which_puzzles builds one_lever every_puzzle one_of_three parts_count,"With positions read directly on plates boxes of sliding blocks are exactly the reversible puzzles in which every move pushes its plates the same way; one lever gives all reversible puzzles; one latch alone allows one-way moves in one direction only; one lever and one latch give every finite puzzle; n+N+3m+7 connected parts; three plates with exactly one up need a lever; any finite list of forbidden displacements in a plane is a set of connected blocks",Motion,M limit
HingedParts,small_of_pieces straight straight_clean every_set,"A mechanism with finitely many pieces that are joined without a visible change plays like a finite one; linear rules of levers allow any set of settings and every two allowed settings are one straight push apart",Motion,M limit

## index/known.md

### king_linkages
- cite: King, Configuration spaces of linkages in R^n, https://arxiv.org/abs/math/9811138
- says: Up to free motion of components without a fixed point, the space of a linkage is a compact real algebraic set and the space of a linkage with cables is a compact set given by polynomial equations and weak inequalities. Conversely every such set is the space of a cabled linkage, and for plain linkages this holds up to finitely many copies (Theorems 1.1 and 1.2).
- read: theorems
- gives: Ideal hinged parts have finitely many connected pieces of states.
- use: With `small_of_pieces` it puts hinged parts among the finite reversible puzzles.
- for: M limit
- where: research/motion/hinged_parts.md

## index/dead_ends.md

### maze_of_levers
- tried: Build a puzzle with detours from slotted levers and stops alone.
- why: All rules are linear, so every allowed setting is one straight push away from every other one.
- where: research/motion/hinged_parts.md
- instead: Let levers move plates and let blocks forbid moves, as in `one_lever`.
- for: M

### trade_by_blocks
- tried: Let one push of sliding blocks lift one plate and lower another one.
- why: Square faces push only in the direction of motion, for solids of any shape and number.
- where: research/motion/hinged_parts.md
- instead: one_lever, or a wedge
- for: M

## research/open_questions.md

| [Fewest hidden parts with one lever](motion/hinged_parts.md) | One lever and three parts for each move make every reversible puzzle with positions read directly on plates (`one_lever`). | (M bound) Count the fewest hidden parts for three plates of which exactly one is up. |
| [Free sliding with a lever](motion/hinged_parts.md) | Without a lever free sliding adds nothing to whole steps (`grid_motion`). | (M T) Round the positions and check two parts that move against each other. |

## index/plain_words.md

- trade: one push in which one plate goes up and another one goes down.
- grip: a part that ties plates to one end of a lever while it is pushed in.
- mounted: whether a plate counts as on at the top or at the bottom of its slot.
