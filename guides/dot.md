# Moving dot

Match the whole goal diagram, including the square tile with the raised dot. A move is either of the following.

- **Swap.** Lift the dot tile next to the short end of a domino. Slide the domino one cell lengthwise into the gap. Set the dot in the newly empty cell. In a three-cell strip, `●AA` becomes `AA●`. This works in either direction, horizontally or vertically.
- **Flip.** Lift two parallel dominoes filling a 2 × 2 square and turn them together a quarter turn inside that square.

Each counts as one move. The dot must finish in a different cell from its start. The diagrams change between challenges, so the same printed set works at every level for a given board size and fit.

## Why the rules differ

The fixed-dot model tests whether a path remains open from the center. Here the dot occupies a cell and changes the tiling itself. Both move types are reversible. There is no escape test or protected edge.

On a checkerboard every domino covers one square of each color. On an odd board the dot must cover the majority color. A swap changes **one coordinate by two**, and a flip leaves both coordinates alone. Row parity and column parity are each fixed. From a corner the dot can only reach odd rows and odd columns when counting from one. For example, cell (2, 2) has the same checkerboard color as the corner and is still unreachable.

## Shortest solutions

The [generator](../docs/dot.js) chooses a different starting dot cell and records a legal route to the goal. It splits the requested shortest lengths across four disjoint levels whenever at least four lengths are allowed. For example, with a 7 × 7 board and the default minimum of two moves the bands are 2–4, 5–8, 9–11 and 12–15. The rating measures the fewest moves required. It does not predict solving time.

| Board | Supported shortest lengths | Verification |
| --- | --- | --- |
| 5 × 5 | 1–12 | Breadth-first search over 1,730 layouts reachable from the corner goal |
| 7 × 7 | 1–15 | Matching route and lower bound |
| 9 × 9 | 1–24 | Matching route and lower bound |
| 11 × 11 | 1–35 | Matching route and lower bound |
| 13 × 13 | 1–48 | Matching route and lower bound |

For larger boards the dot needs at least half its Manhattan distance in swaps. A swap preserves the number of horizontal dominoes in each row and vertical dominoes in each column. To bound flips, let `ΔH[y]` be the change in the horizontal count of row `y`. Each flip adds or removes one horizontal domino in each of two adjacent rows. Starting with `f[0] = 0`, compute

```
f[y] = ΔH[y] − f[y−1]
```

This recovers the net signed flips across each row boundary. At least `sum(abs(f))` flips are needed. Columns give another bound by the same argument using vertical dominoes. Add the larger flip bound to the swap bound. Every generated large-board route attains this total, proving it shortest even among routes that leave the sampled layouts.

For a board of side `2k+1`, a fallback route reserves one outer column and one outer row for `2k` swaps around a corner. The remaining `k²` separate 2 × 2 squares can each turn once, with every square in a two-row band initially facing the same way. The swaps never backtrack and the flips never cancel across a row boundary. This supplies every length through `k²+2k`. These are generator limits. Longer solutions may exist outside this construction.
