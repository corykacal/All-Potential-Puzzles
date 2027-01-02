# A ball in a maze that nobody can see (UNFINISHED NOTES)

> **How far this got.** Short working notes, not a finished note. Nothing here is in Lean. The numbers for small mazes are **computed**. The bounds of order n log n are a proof sketch, **draft**, that agreed with a program.


Computed so far, shortest fixed list of one-step tilts (all wall patterns on the grid, exit in reach):
2x2 corner to opposite corner 5 (DRURD), corner to next corner 4 (RDRU), corner to every cell 8, every start to every cell 11.
2x3 corner to opposite corner 11 (RDRURDLLDRR), corner to every cell 17. Trees only gives the same numbers in all these cases.
1xn: start at the end n-1, every start to every cell 2(n-1).
Ideas: two balls in corridors of lengths a<b: reachable pairs are exactly those with y1<=y2 and z1<=z2 (distances from both ends).
Upper bound 16N^3 by random walk (known method, Aleliunas et al. 1979).
K1 kills full-roll traps when every cell can be a start and the exit catches the ball; traps need a restricted set of starts, or an exit that does not catch.
Sources to read: The Simultaneous Maze Solving Problem (Funke, Nusser, Storandt, AAAI 2017); Tilt Automata (SoCG 2026).
More computed: 2x4 corner to opposite 20, corner to NE 20, corner to SW 10 (trees only the same 20).
Full roll, smallest trap for every kind of sound: 6 cells, unique shape (rows: A-B-C / D-G / E, passages A-B,B-C,A-D,B-G,D-G,D-E), starts B and D. With starts only at places where a ball can come to rest: 7 cells, unique. Click saves but silence fails: first at 9 cells. Distance saves but click fails: first at 10 cells. (all mazes up to 10 cells)
Full roll, knowing the place: plus of 5 cells silent never, click 3, distance 3 (smallest). H of 6 cells: never with any sound (smallest). 7 cells: click never, distance 2 (smallest).
One step, star with 2d arms of length a: silent exactly (3d-1)a (computed d<=4), click about 2a+2d. Easy proof of silent >= (2d-1)a. So click can save an unbounded factor.
Conjecture computed to 9 cells: one step with click needs at most N-1 tilts, equality only for the straight corridor.
Known: Tilt Automata (arXiv 2603.02796): full-roll gathering decidable in O(n^2), SubsetGathering PSPACE-complete (Cor 19); AAAI 2017 paper table for blocked-cell mazes, O((nm)^3) upper bound (Thm 6).
Main result so far (proof sketch, agrees with lab/unseen_maze.py, no earlier result found in a short search):
2 by n, corner to far end: shortest list is of order n log n, both bounds.
 Lower: >= 2*sum_{l>=1} floor((n-1)/(l+1)). For a word w and each l build a maze with stages of l+1 columns, one vertical at the stage start, and close the row by which the word first tries to leave the stage. So the ball goes back exactly l and forward l. Turns lemma: number of R,L letters >= 2*sum_l V_l, V_l = number of back-and-forth of size l (remove a shortest run).
 m by n: blocks of 3 rows give 2*floor((m+1)/3)*sum floor((n-1)/(l+1)), plus the same with rows and columns exchanged: order N log N.
 Upper: ruler sequence k=1,2,1,4,..; for each k and a in D,U: R^{2k}(aL)^k a R^{k+1}; 3n rounds. Obstacle intervals are disjoint.
2 by n, corner to the near corner at the other row: exactly 3n-2, list (DR)^{n-1} D L^{n-1}.
Star with click: <= 2a+2d-2.
