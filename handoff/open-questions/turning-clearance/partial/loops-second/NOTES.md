# When do steps of single parts keep the loops?

**Question.** Parts made of unit cells slide without turning; touching is allowed. X is the continuous space of placements. Y has the legal whole placements as corners, steps of one part as edges, and every cube with all corners legal filled in. When does Y have the loops of X? (Row "Do whole steps keep loops for cube solids?" in `research/open_questions.md`; group steps are in `research/universal/whole_step_loops.md`.)

## Results

1. **Boxes (written, no second reading).** If all moving parts are rectangular blocks, of any sizes, in any dimension, with fixed walls of any shape, X deformation retracts onto Y. Single steps and squares suffice; higher holes are kept too.

   Proof. Take a grid cube c and its floor corner f. Coordinates t_i^a in [0,1] belong to the parts moving inside c. Inside c, two blocks are legal when one of several conditions "t_j^a >= t_i^a" holds, where i stands directly behind j along a at f; other conditions are constant there, and so are wall conditions. "Directly behind" raises the place along a, so it has no cycle. Choose p inside c with p_i^a > p_j^a for each such condition. If some condition is not constant, p is illegal. Push c ∩ X away from p along rays: t_j - t_i grows by a multiple of p_i - p_j > 0, so legality is kept until the boundary of c. If all are constant, c lies in X and in Y. Treat cubes from the top dimension down. This extends the proof of Lemma 3.4 in the paper below.

2. **Plane (written, no second reading).** The same holds if every moving part is connected and meets every row and column in an interval. Drop a diagonal condition if a stronger direct one covers it. Put P before Q if they share a row and P is left, or share none, have adjacent rows, and P's interval is left. This has no cycle: in a cycle take A with the highest bottom row; its two neighbours reach that row or the one below, and are ordered there, so A can be cut out. Then use the same push.

   **Converse, any dimension (written).** If a connected part j misses a cell between two of its cells on a line, singles can fail even to reach. Fill one gap of length g with g unit cubes. Let the room be exactly j, the cubes, and both shifted by one. All can shift together. But j fits only in its two places, and while it changes only g-1 gap cells are free for g cubes.

3. **Repair (draft: only sketched here; also computed).** For all cube solids X has the loops of this complex. Edges: group steps whose blocking graph is strongly connected. Patches: squares for two independent groups on one axis; and, for S along a and T along b with all four corners legal, one polygon when S is strongly connected under the blocking at x and x+T together, and T likewise at x and x+S. Longer sides are replaced by their locked groups in order. Reason: any other square splits into two legal squares.

4. Blocking at whole placements alone is not enough: a pair can lock only midway (example B). Even without locks, two parts touching at opposite corners can change a two-dimensional hole (idea, not run).

5. **Three dimensions (idea, not run).** Line-convex parts do not suffice: cells (0,0,0),(0,0,1),(1,0,1),(2,0,1),(2,1,1),(2,1,0) with domino (1,0,0),(1,1,0). A U with a cube passing through it sideways should add a loop.

## Computed

- A, loop missed: U pentomino and unit square, room with rows `..#.`, `####`, `####`, `###.`. X has one loop, Y none; both have two pieces. Smallest (12 cells) among connected rooms for these parts, and no pair in the plane has fewer cells.
- B, loops added: unit square and an 8-cell part (0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0),(2,1) in a 5 by 5 room. X has 1 loop, Y 4. Only such pair of at most nine cells in that room without walls.
- 1681 random puzzles: result 3 always matched (loops mod 2). No failure among 1166 planar cases of result 2, nor 388 line-convex cases in space.

## Literature

- Alpert, Bauer, Kahle, MacPherson, Spendlove, https://arxiv.org/abs/2010.14480 (Lemma 3.4, Theorem 3.5, read through extracts): equal squares in a rectangle.
- Wawrykow, https://arxiv.org/abs/2504.10406 (partly read): unit squares on some surfaces.
- Short search: no earlier result found for mixed sizes, walls or space.

## Files

- `single_piece_squares.py`: the three complexes and Betti numbers. Its header promises a `--search` and examples that do not exist.
- `rnd.py`: random comparison. `srch.py`: smallest rooms for A. `srch2.py`: pairs up to nine cells.
- No test, Lean or output file.

## Next step

A second reading of result 1, then Lean for its loop part: sort each group front first and show that two single-step walks related by triangles and squares are related by single squares.
