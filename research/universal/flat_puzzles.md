# One flat layer is enough

Every finite puzzle whose moves can be undone can be laid out as a flat tray. All tiles lie loose in one layer and only slide. Each two-place piece of the puzzle has one visible tile with two places. The other tiles move for free. The parts can be cut from one sheet, and everything can be seen from above.

In space this was known here: one plate for each piece and one rod for each rule (`plates_on_rods`). Rods can cross plates. In the plane two strips cannot cross, so a signal needs another way through. The way is one square tile that slides in both directions. Its place from left to right carries one signal and its place up or down carries the other.

## The result

A puzzle has n pieces, each in place 0 or 1. A rule names some pieces with one place each, and asks that at least one of them is in its named place. A list of rules describes the legal positions. A move changes one piece. Every set of legal positions is such a list: take one rule for each forbidden position, which says that some piece is elsewhere. A rule that names one piece in both places always holds and is left out.

**Theorem.** Let m rules on n pieces be given. The tray below has n + 2nm loose flat tiles in one layer. One tile for each piece is visible. Start from any home arrangement, which means that every tile is in its own room.

1. No slide takes a tile out of its room.
2. The visible tiles show exactly the legal positions.
3. Between two home arrangements there is a play with exactly k visible slides exactly when the puzzle has a solution with k moves from the one reading to the other. Slides of hidden tiles are not counted.

Status: written proof below, and a [program](../../lab/flat_puzzles.py) that checks it on small trays by moving the actual tiles. No tray has been made by hand.

## The tray

Columns have width 3 and belong to the rules r = 0, …, m - 1. Rows have height 7 and belong to the pieces k = 0, …, n - 1. Cells are named by (x, y).

| Tile | Cells at its drawn place | Room |
| --- | --- | --- |
| Frame k, visible | a C around all lower frames: arms in row y = 7k + 2 that end at x = -1 and start again at x = 3m + 1, legs at x = -3k - 3 and x = 3m + 3k + 3, and a bar below at y = -2k - 2 | one step right |
| Crossing (k, r) | the square x = 3r … 3r + 2, y = 7k … 7k + 2, with notches | two steps right, one step up |
| Push bar (k, r) | x = 3r + 2, y = 7k + 3 … 7k + 6, and a bump at (3r + 3, 7k + 4) | one step up |

The crossing (k, r) has a notch in its lower left corner when rule r names piece k in place 1, and in its lower right corner when rule r names piece k in place 0. At the bottom of column r a fixed pin fills the cell (3r + 2, 0). Everything from row 7n up is wall. The free floor is what the tiles cover in their rooms, without the pins and the top wall.

This is the tray for the two rules "A or B is in place 1" and "A or B is in place 0", which make the two pieces differ. `#` is wall, `.` is free floor, `A` and `B` are the frames.

```
######################
#########H##J#########
#########H.#J.########
#########HH#JJ########
#######..H..J..#######
#.BBBBBB.GGGIIIBBBBBB#
#.B####..GGGIII####.B#
#.B#####.DGGII#####.B#
#.B######D##F######.B#
#.B######DD#F.#####.B#
#.B######D.#FF#####.B#
#.B####CCC..F..####.B#
#.B#AAACCCEEE.AAA.#.B#
#.B#A.#.CCEEE..#A.#.B#
#.B#A.##.#EE#.##A.#.B#
#.B#A.##########A.#.B#
#.B#AAAAAAAAAAAAA.#.B#
#.B################.B#
#.BBBBBBBBBBBBBBBBBBB#
######################
```

## Why it is the same puzzle

Write c(k) for the place of frame k, (p, q) for the place of crossing (k, r) with p in 0, 1, 2 and q in 0, 1, and u(k, r) for the place of a push bar. Let u(-1, r) = 1 stand for the pin.

**Which tiles touch.** Row y = 7k + 2 is full in every crossing of row k, at each of its places. Two tiles of the same row therefore meet exactly when they overlap along that row. This gives

c(k) ≤ p(k, 0) ≤ p(k, 1) ≤ … ≤ p(k, m - 1) ≤ c(k) + 1.

So p = 2 needs c = 1, and p = 0 needs c = 0. The crossing passes the place of its piece along, in both senses, without saying more than is true. In a column, a push bar that is up presses the next crossing up, unless a notch stands over the bar. A crossing that is up presses its own bar up. The last bar cannot go up, because the wall is there. Say that crossing (k, r) *swallows* when p = 2 and rule r names piece k in place 1, or p = 0 and rule r names piece k in place 0. Then

- u(k - 1, r) = 1 and no swallowing at (k, r) give q(k, r) = 1,
- q(k, r) = 1 gives u(k, r) = 1,
- u(n - 1, r) = 0.

No other two tiles can meet inside their rooms. So these conditions describe the home arrangements completely.

**No tile leaves its room.** Take one slide from a home arrangement.

- A frame that goes up or down, or too far to either side, runs into a wall at its left leg.
- A crossing that goes too far to the left meets its left neighbor in row 7k + 2, or the arm of the frame. The same holds on the right.
- A crossing that goes too far up or down has a full cell in a column that is not a slot. Slots have x = 2 or 0 modulo 3 above it and x = 2 modulo 3 below it. A rule does not name a piece twice, so one of the two lower corners is there.
- A push bar that goes sideways runs into the wall beside the narrow slot in row 7k + 6. If it goes too far down it meets its own crossing in row 7k + 2. If it goes too far up, its bump meets the wall.

**Only legal positions.** Suppose rule r is not met. Then no crossing in column r can swallow. The pin pushes, so by induction every crossing and every bar of the column is up. But the last bar cannot be up.

**Hidden tiles never get stuck.** For a legal position the *resting* arrangement has p(k, r) = 2c(k), and q(k, r) = u(k, r) = 1 exactly when no crossing of column r in the rows up to k swallows. From any home arrangement with the same reading the hidden tiles can go there. First shift the crossings. In a row with c = 1 go from right to left and bring each p to 2. In a row with c = 0 go from left to right and bring each p to 0. A crossing at p = 1 does not swallow, so no needed notch is lost. Then go upward through each column and lower every crossing and bar that is not pushed.

**Every legal move can be played.** Let two legal positions differ in piece i. Take the resting arrangement, but with p(i, r) = 1 for all r, and compute the pushes without the notches of row i. Every rule holds before and after the move. No rule names piece i in both places. So in every rule another piece is in its named place, and its crossing swallows. This arrangement is at home for both places of frame i, so the frame can slide.

Plays can be run backward. So any home arrangement with reading a can be brought to any home arrangement with reading b along every solution from a to b, and each visible slide is one move. ∎

**Pushing several tiles at once gains nothing.** Let a group of tiles move one step to the right or left together, and let several frames be in it. The bars and the up-down places stay. In column r take the lowest crossing with q = 0. It is pushed from below, so it swallows before and after the step. A rule does not name a piece twice, so this crossing has not moved, and its piece has not moved either. So every rule holds throughout while the frames of the group change one after the other.

## How many tiles

There are n frames, nm crossings and nm push bars. The last row of bars only has to keep the top crossings down, and a wall in row 7n - 4 does the same. This leaves 2nm + n - m tiles. The tray has about 3m + 6n + 4 by 9n + 2 cells.

For a set of legal positions on n pieces, at most 2ⁿ rules are needed, one for each forbidden position. For a large puzzle that is given by a circuit with g gates, `circuit_machine` gives 17n + 16g + 9 pieces and 20n + 24g + 10 rules. Its additional pieces are hidden frames. So the number of tiles grows like the square of the size of the circuit. A puzzle whose moves change several parts at once is first written with two-place pieces (`compact_lean`).

A column only needs the rows from its lowest to its highest named piece. Rows between them that the rule does not name still need a crossing. So short rules about neighboring rows need few tiles.

## Earlier work

Hearn and Demaine (2005, [paper](https://arxiv.org/abs/cs/0205005)) build planar sliding-block layouts for constraint logic. Their crossing (Lemma 7) is a small planar network. It keeps the same relation that is used here: of two opposite ends at most one points outward. They use it for three yes-or-no questions about reachability. They do not say that the hidden parts of the crossing stay connected, and they do not count visible moves. Flake and Baum (2002) built a crossing for Rush Hour, also for a decision question. We found no earlier tray that keeps the exact plays, and no crossing made of a single tile that slides in both directions.

That hidden settings have to be connected over each position and shared between neighbors is the notion of a faithful expression of Gopalan, Kolaitis, Maneva and Papadimitriou (`solution_graphs`).

## Limits

- Tiles slide without turning. In a tray with gaps the crossings could turn a little. This is not treated.
- The theorem is about arrangements that can be reached by sliding. Somebody who lifts the tiles out can put equal tiles into each other's rooms.
- Friction and the strength of thin frames are not treated.
