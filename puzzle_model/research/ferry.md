# Ferry

**Which packing will let the key change berths?** On a 5 × 5 tray, 66 packings accept the key at departure. Only one lets the player remove the key, slide the other six pieces, and put the key back at arrival. The shortest crossing costs 16 single-piece unit slides. All six pieces travel.

## Player brief

Make one of each shape below. Each letter occupies one square of its piece. The key P is a 2 × 2 square with a fifth cell extending one column. The other six pieces occupy 20 cells in total.

```text
DD   AAA   BB   LL   OO   T    PP
           B    L    OO   TT   PP
                L         T     P

Departure     Arrival
..PP.         .....
..PP.         .....
...P.         P....
.....         PP...
.....         PP...
```

1. Put P at departure. Pack the remaining pieces around it, turning and flipping them freely. Keep the board orientation fixed.
2. Lift out P alone. Each move slides **one whole piece one grid cell** left, right, up or down. Finish each move aligned to the grid. No turning, flipping, stacking, lifting or moving other pieces at the same time.
3. Seat P at arrival. P can turn over the tray while it is out. Its two berths differ by a half-turn and translation. Removing and replacing it cost zero.

For a puzzle handout, stop here. The diagrams below give away the packing.

## Solution and witness

Dots now denote empty cells. Read the rows from top to bottom.

```text
After lifting P     Before seating P
OO..A               DLLOO
OO..A               DLTOO
LLT.A               .LTTA
LDTTB               ..TBA
LDTBB               ..BBA

O→ O→ L↑ L↑ D← T← B← A↓ A↓ O→ T↑ T→ L→ D↑ D↑ D↑
```

There are five shortest unit-slide sequences. The start packing and reachable finish packing are both unique. Their corresponding pieces have different positions, so every successful play moves all six. The net Manhattan displacements sum to 14. In this witness T goes left and later right, accounting for two extra slides.

## How the kit was searched

Use each free polyomino's distinct rotations and reflections in the plane. Normalize each orientation by subtracting its minimum x and y, deduplicate equal cell sets, then enumerate translations in the tray. During packing, each cell and each piece identity must be covered exactly once. During sliding, retain the six identities, their occupied cells and their fixed orientations. P's old location is simply the initial vacancy. A slide may leave a disconnected vacancy.

For each full cover remove P and associate the resulting six-piece layout with that berth. Build the undirected graph of one-cell slides, allowing intermediate layouts with any five vacant squares. Two berths are compatible from a particular starting layout exactly when its component contains a layout admitting the arrival key. Count **starting layouts** that work, then minimize distance to any finish from each. An orientation match alone misses jams.

Two in-memory checks used separate representations. One enumerated piece placements as bit masks, grouped layouts by orientation and searched forward. The other filled the first vacant cell recursively and moved letters on a board, searching backward from all finishes. When flattening a board, explicitly forbid horizontal wrap at both edges. For example a vertical domino in column zero must never slide left into column four of the preceding rows.

| Population or test | Count |
|---|---:|
| Geometric key placements | 96 |
| Berths admitting a packing | 88 |
| Full covers with board coordinates distinguished | 5,120 |
| Ordered distinct pairs among packable berths | 7,656 |
| Pairs with at least one orientation match | 5,216 |
| Pairs connected by some sliding solution | 680 |
| Pairs with exactly one viable starting layout | 304 |
| Such pairs attaining the largest minimum of 16 | 16 |

The distribution within the 304 gives a check on the selection rule.

| Minimum slides | 3 | 4 | 5 | 6 | 7 | 8 | 12 | 13 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Ordered pairs | 96 | 48 | 16 | 16 | 16 | 64 | 16 | 16 | 16 |

These counts retain board symmetries and both travel directions. A rotated or reversed challenge can appear multiple times. The maximum applies to this kit and selection rule only.

## Independent checks on the chosen berths

There are 178 arrival packings. Of the 66 departures, 19 have an orientation match with at least one arrival, making 23 pairs of compatible layouts before testing movement. Reverse breadth-first search from all arrivals visits 3,491 layouts. Exactly one departure occurs, at distance 16. Its component contains 61 layouts and one arrival. Reverse layer sizes from distance zero through 23 are

```text
178 199 313 390 422 399 417 374 255 143 94 62
40 38 31 30 31 24 21 15 7 4 3 1
```

For a lower-bound check, require distance zero at every arrival, closure of the enumerated set under every slide, and labels differing by at most one along each edge. Every route from the selected start must then spend at least 16 slides. The witness attains this bound. By reversibility, a start outside the closed set cannot reach an arrival. Layer sizes are regression checks. Checking the proof requires reconstructing the labels and adjacency.

## Which rules change the answer?

For the same two berths, the following variants all retain the same unique viable departure. A glide is a positive whole number of cells in one direction with every intervening placement legal. A group is any nonempty subset translating together in the same direction. Check its members against the tray and the stationary complement.

| Unit of cost | Minimum | Shortest sequences |
|---|---:|---:|
| One piece, one cell | 16 | 5 |
| One piece, one straight glide | 11 | 4 |
| One group, one cell | 12 | 10 |
| One group, one straight glide | 7 | 2 |
| One group, one cell, charging one per moving piece | 16 | 64 |

The grouped searches try all 63 nonempty subsets. For the last row use shortest paths weighted by subset size. A seven-glide witness is

```text
O→2  L↑2  (DBT)←1  T↑1  A↓2  (LOT)→1  D↑3
```

Thus the counting rule matters even for perfectly fitting pieces. The tray on its own need not enforce one piece per hand movement.

## A clearance bound for preserving the viable packing

The following sufficient condition concerns reachability between aligned states. Normalize one grid pitch to 1. Assume fixed orientations and continuous planar translation, with all pieces engaged at a common cross-section. Each occupied cell must contain an axis-aligned square of side at least `1 − s` at its nominal translated center. The tray may extend up to `s/2` beyond each nominal wall. Require **0 ≤ s < 1/7**. These are conservative geometric hypotheses, not measured printer tolerances.

Under these hypotheses even simultaneous sliding cannot create a new viable departure for this instance.

1. For each pair of cells belonging to different pieces choose one separating direction, left, right, above or below. Each choice gives a difference inequality between translations, such as `x_i − x_j ≤ k + s`, with integer k determined by the cell offsets. Wall constraints use a fixed reference coordinate. The inner squares and wall bounds guarantee that some choices hold at every physical pose.
2. Each complete set of choices gives a closed convex region. The motion passes through a finite chain of intersecting regions. To see this, start in a covering region, jump to its last visit on the path, then select another region containing that point and some later visits. Finiteness and closedness permit this choice. No discarded region recurs.
3. Each nonempty intersection remains feasible on setting s to zero. In one axis its difference graph has at most seven vertices, six pieces plus the fixed reference. A negative simple cycle at zero would have integral weight at most −1. Relaxing its at most seven edges adds less than 1, contradicting relaxed feasibility. Integer shortest-path potentials give a grid point for the exact constraints after subtracting the reference. Repeat for the other axis. Aligned endpoints satisfy their exact inequalities because the slack is less than one cell.
4. Within one exact region, two integral poses connect by unit group slides. Their coordinatewise minimum also satisfies every difference inequality. From either pose lower all coordinates in one axis that exceed this minimum by one unit together, repeating until the minimum is reached, then do the other axis. A tight upper bound `x_i − x_j ≤ k` cannot break when j decreases, because tightness and feasibility of the minimum force i to decrease too. A loose bound has at least one unit of slack. Convexity covers the whole slide. Reverse the second path to finish.

Consequently every such physical path implies a path in the enumerated group graph. In the other direction the displayed 16-slide witness has a collision-free ideal sweep, since adjacent aligned legal placements of unit cells admit the entire axial step. It also works for pieces contained in their nominal outlines in a tray containing the nominal board, ignoring friction. Inner squares alone do not guarantee this latter fit.

### Corner relief, tolerances and cost

A centered square core is a direct test for rounded or clipped corners. For example, if an axis-aligned cell is inset by e on each side and has a further 45° corner cut with leg c, then `s ≥ 2e + c` suffices for that core. Check the actual profile and wall play. Free rotation, tilt, lifting or smaller cores invalidate the stated guarantee. Do not infer an extra route solely from a failed sufficient test.

At zero slack the minimum **total Manhattan travel of all pieces** is also 16 pitches. Replace visits through the exact regions above by straight chords, which cannot increase travel. Round every waypoint down after adding a common uniform offset in [0,1) per axis, shared by all pieces and waypoints. Integral difference constraints survive rounding, and the expected absolute displacement of each coordinate equals its original displacement. Step 4 realizes each rounded segment with weighted group cost equal to that Manhattan displacement. The weighted lower bound of 16 therefore also bounds the original motion.

Positive clearance can shorten continuous travel. If every piece is uniformly eroded inward by a small square margin, there is positive separation along the ideal witness. Shorten T's outward and return horizontal excursions by the same sufficiently small amount, keeping the intermediate T position that much farther right. The route still fits. For repeatable scoring use the declared grid rule and count aligned moves. A printed grid or alignment stops can help. No physical print test is claimed.

## Background and prior art

- [Knuth, Dancing Links](https://arxiv.org/abs/cs/0011047) explains the cell and piece constraints in exact cover.
- [Hearn and Demaine, Sliding-Block Puzzles and Constraint Logic](https://arxiv.org/abs/cs/0205005) gives context for continuous sliding and motion restrictions.
- [MIT 6.046J, difference constraints](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2012/a9e76885a78c729f2375e14830caebf2_MIT6_046JS12_lec07.pdf#page=6) supplies the negative-cycle criterion used above.
- [IPP 2022, entry 11, Detour](https://puzzleworld.org/DesignCompetition/2022/IDC22Guide.pdf#page=11) documents an earlier pack-then-slide puzzle. The berth selection and counts here concern this particular kit. Historical priority is unverified.

Related experiments explore [repeated key lifts](ferry_relay.md) and [flip parity](two_cells.md).
