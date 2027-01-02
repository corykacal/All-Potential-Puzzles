# Sketch: three stops are enough for anything

**Status: replaced.** `three_position_hardness` in the [list of theorems](../../../index/theorems.md) settles three stops. Cite that. What follows is an unchecked sketch of another construction, and its cited source has not been read for this.

- **Two stops per bar are easy.** Each wall is a two-literal clause, so legal positions are the solutions of a 2-SAT formula. Shortest distance is the number of bars that differ (Gopalan, Kolaitis, Maneva and Papadimitriou 2009), so no bar moves twice.
- **Three stops are PSPACE-complete**, by reduction from nondeterministic constraint logic with AND and protected OR vertices.
  - An edge is a variable with stops 0, 1, 2: points to one end, in transit, points to the other. In transit counts at neither end.
  - Give each edge an upper and a lower bar. Forbid only (0,2) and (2,0) between them, so the edge never counts at both ends.
  - An AND vertex is "c or a" and "c or b". Each clause is a 2 by 2 block of walls in a corner of the window.
  - A protected OR gets a witness bar with stops in the order a, c, b. At each stop that edge must point in. Since a and b are never both in, the witness never needs to jump past c.
  - Every wall touches the rim of its window, so each slider is still one printable piece.
- Reaching one position gives Flush. Bringing one bar to one stop gives Drawers.
