# UNFINISHED: how many pushes does a maze with invisible walls cost?

> **How far this got.** Short working notes, not a finished note. The bounds E+N-2 and E+N-3, the bound for k walls and the exact price of separate ways are **Lean-accepted** in `proofs/WallsByTouch.lean`. The price of complete graphs, plane maps and ladders is **draft**. The tables are **computed** by `lab/walls_by_touch.cpp`.

Raw results so far (proofs being written):
* General bound E+N-2 (potential: untried passages + unvisited rooms + length of the way back), E+N-3 for N>=3.
* Complete graph: exactly E+N-3 for N>=3 (rule: a passage into a new room opens only if it is the last one).
* K_{2,m}: exactly 3m-1 = E+N-3. Separate ways of length L with k walls: exactly (2k+1)L-k, upper bound for every graph.
* Plane map with start and goal on the rim: at most rim way + sum over inner faces of (length-1). Grid r x c corner to corner: r+c-2+3(r-1)(c-1), with at most k walls r+c-2+3k. Hand on the wall.
* Computed equal: 2x2..2x6, 3x3, 3x4. Ladder 2xn = 4n-3 proved on paper (potential with coordinate on the rim).
* Learn all walls: 2x2 6, 2x3 11, 2x4 16, 2x5 21, 3x3 19, K3 4, K4 8, K5 13, cycle N 2N-2.
