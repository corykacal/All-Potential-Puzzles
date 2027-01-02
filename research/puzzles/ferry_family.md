# Three routes through one tray

## Abstract

Stretch the cells of a sliding puzzle horizontally and vertically. Cut the pieces to the new proportions. A player can now stop between the old grid lines. Can those extra positions yield a cheaper route?

For fixed-orientation pieces and single-piece unit slides, the answer is **no**. Sampling the fine board at different offsets gives a family of legal routes on the original board. Their average cost is the exact cost of the fine route. There is a stronger restriction at a tie. Although several strategies can cost the same, a fine-grid optimum cannot blend their horizontal and vertical travel counts to make a new optimal pair.

We use these facts to design a four-piece tray with two changes of optimal strategy. A family of k independent bays with one common stretch ratio gives exactly 2k + 1 open intervals of optimal travel counts.

## 1. A four-piece experiment

The pieces are a domino D, straight tromino A, bent tromino B and square O. They are four of the six sliders in [Ferry](ferry.md). Fix their orientations as drawn. In a 5 × 4 rectangle, transform the left layout into the right. Dots are free space. No rotation, lift, stacking or team pushes are allowed.

```text
Start      Goal
BB...      .OO..
BAAA.      .OOBB
DDOO.      AAAB.
..OO.      DD...
```

Choose positive integers p and q. Replace **every** cell, including the vacant ones, by a p-wide, q-high rectangle of fine cells. One move translates one piece by one fine cell parallel to an axis. A stop anywhere on that fine grid is legal if the piece fits.

**Claim.** The minimum move count for every such build is

$$
D(p,q) = \min\{15p+9q,\;13p+11q,\;11p+15q\}.
$$

| Width / height of one cell | Optimal horizontal and vertical fine slides | Sample build | Minimum |
|---|---|---|---:|
| Below 1 | (15p, 9q) | p = 1, q = 2 | 33 |
| Exactly 1 | (15p, 9q) or (13p, 11q) | p = 2, q = 2 | 48 |
| Between 1 and 2 | (13p, 11q) | p = 3, q = 2 | 61 |
| Exactly 2 | (13p, 11q) or (11p, 15q) | p = 2, q = 1 | 37 |
| Above 2 | (11p, 15q) | p = 3, q = 1 | 48 |

At p = q = 2, a 48-slide route could arithmetically have 28 horizontal and 20 vertical slides. Neither optimal class permits this pair. Section 3 proves why.

### Witnesses

Each letter names a piece. Each arrow means **one original cell**. Expand every horizontal arrow into p fine moves and every vertical arrow into q. All three sequences start and end at the layouts above.

```text
15 horizontal, 9 vertical
D↓ A→ A↑ O↑ D→ D→ D→ O← O↓ A↓ B→ O←
D← A↓ B→ B→ O↑ D← D← O↑ A← A← B↓ O→

13 horizontal, 11 vertical
A→ A↑ O→ D→ D↑ D→ B↓ A← A← B↓ D← D←
B→ O↑ O↑ B→ D↓ D↓ A↓ B→ A↓ O← O← B↑

11 horizontal, 15 vertical
D↓ A→ A↑ B↓ B→ O→ B→ D↑ D↑ D↑ B← B↓ D↓
A← A← O↑ O↑ B→ D↓ D↓ A↓ B→ A↓ O← O← B↑
```

## 2. Dilation preserves the exact weighted optimum

**Model.** A board and its fixed obstacles consist of whole square cells. Each rigid piece is a finite set of cells with an integer translation anchor. A legal state places the pieces inside the board with no shared cell. Start and target are specified aligned layouts. Only one piece translates at a time. The board may have holes and the pieces need not be rectangles.

On the original board assign cost p to a horizontal step and q to a vertical step. On the enlarged board replace each cell by a p × q block, multiply all original anchors by the corresponding scale factors, and allow the fine moves of Section 1.

**Theorem.** The two tasks have equal minimum cost, including the case of unreachable targets.

**Projection.** Choose a column residue r from 0 through p−1 and a row residue s from 0 through q−1. Look only at fine cells whose coordinates are (pi+r, qj+s). Report their contents at the original board position (i,j).

Every translated p × q block contributes exactly one sampled cell. To see that its whole piece keeps the correct shape, write the piece's horizontal anchor as ap+t with 0 ≤ t < p. Every block of that piece has sampled horizontal anchor a when r ≥ t, or a+1 when r < t. The same calculation works vertically. Disjointness survives sampling and the sampled board is exactly the original board.

For one horizontal fine step, the sampled anchor changes for exactly one r and **every** s. These q projections see a legal one-cell horizontal slide. All other projections see no change. A vertical fine step similarly produces p vertical slides. Delete the unchanged states in each projection. Alignment of both endpoint layouts guarantees that all pq projected walks solve the same original problem.

Every horizontal fine step contributes pq total weighted cost across the projections, since it costs p in each of q walks. The same total holds vertically. **The average projected weighted cost is precisely the fine walk length.** No projection can cost less than the original optimum.

**Lifting.** Take any original move and interpolate the corresponding p or q fine steps. Each intermediate sampled layout is either the old layout or the new one. Every fine cell belongs to one of the samples, so a collision or excursion outside the tray would appear in a sample. Hence the lift is legal and has the prescribed cost. Together the two directions prove equality.

## 3. Why optimal counts cannot mix at a tie

Let Hᵣ be the number of horizontal moves visible to column residue r. This count is independent of s, because horizontal anchor changes depend only on the column residue. Similarly the number Vₛ of vertical moves depends only on s.

For a shortest fine walk, the average in Section 2 equals the original optimum D. Every term in the average is at least D, so

$$
p H_r + q V_s = D \qquad \text{for every pair } (r,s).
$$

Fix s and subtract two equations. All Hᵣ are equal. Fix r and all Vₛ are equal. Each horizontal fine slide contributed to exactly one Hᵣ, so the total horizontal count is pH for one original optimal count H. Likewise the total vertical count is qV. The pair (H,V) occurs in every projection. Lifting supplies the converse.

Thus the complete set of optimal count pairs scales exactly. The number of paths can still grow dramatically. Projections can differ in the scheduling of moves. For arbitrary, possibly nonoptimal walks, the average argument gives a weaker result. The fine counts divided by their respective scale factors are an average of feasible original count pairs. Since every original walk lifts, the two sets of count pairs have the same convex hull after this normalization.

The proof works in any number of orthogonal dimensions. In dimension i with scale pᵢ, one step is visible at one residue of that coordinate and every combination of the other residues. Charge pᵢ on the original grid. This gives a direct test case for axis-translating polycubes.

## 4. A finite check for an infinite family

Four lower bounds suffice for all positive p and q. Write H,V for the two original counts on any route from start to finish. Search the small board under each indicated nonnegative weight pair. Zero-cost edges are permitted in these four auxiliary searches.

| Coefficients of (H,V) | Lower bound at start | Sum of all goal distances | Sum of squared distances | Largest distance |
|---|---:|---:|---:|---:|
| (0,1) | 9 | 4,071 | 29,495 | 11 |
| (1,1) | 24 | 9,890 | 172,740 | 26 |
| (2,1) | 37 | 15,283 | 410,567 | 42 |
| (1,0) | 11 | 5,227 | 47,291 | 14 |

For p ≤ q, combine p copies of H+V ≥ 24 with q−p copies of V ≥ 9. For q ≤ p ≤ 2q, combine 2q−p copies of H+V ≥ 24 with p−q copies of 2H+V ≥ 37. For p ≥ 2q, combine q copies of 2H+V ≥ 37 with p−2q copies of H ≥ 11. Each bound is met by one displayed witness. The open intervals use both inequalities strictly positively, so equality fixes both counts. At the boundaries the enumeration below checks exactly which count pairs occur.

### Reproduce the board and lower bounds

1. Index columns and rows from zero at top left. Each anchor is the top-left corner of its bounding box. In order D, A, B, O the start anchors are (0,2), (1,1), (0,0), (2,2). The goal anchors are (0,3), (0,2), (3,1), (1,0). B lacks the bottom-right square of its 2 × 2 box.
2. Enumerate the 16 × 12 × 12 × 12 in-bounds placement tuples. Reject shared squares. There are 1,606 legal layouts. From the goal, try all four unit directions on each piece, checking x and y separately. The reachable component has 670 vertices and 1,513 undirected edges. It contains the start.
3. For each row of the table set the goal label to zero and all other labels to infinity. Repeatedly lower each endpoint label to the other label plus the edge weight whenever that is smaller, until stable. Alternatively use Dijkstra's algorithm. Verify goal zero, finite labels, closure under every legal move and absolute label differences no greater than their edge weights. Summing this last inequality along a route proves the start bound. The table totals are checksums, not substitutes for these tests.
4. Independently propagate pairs (H,V) from the start, in increasing H+V. Increment the count of the traversed axis. Discard a new pair if a pair already at that vertex is no larger in either count. The same suffix is available after either prefix, which proves the discard safe. A cycle adds moves, so a retained pair has a simple witness. The goal retains exactly the three pairs in Section 1.

### Search record

The exploratory search varied fixed orientations and legal placements of small mixed sets of bars and polyominoes. It sought **different optimal count pairs on open intervals** of positive aspect ratios. For the selected 670-state component every unordered pair of distinct layouts was then evaluated by the propagation rule above. The two columns are separate marginal distributions.

| Number of pairs of counts | Endpoints with this many nondominated pairs | Endpoints with this many pairs winning on an open interval |
|---:|---:|---:|
| 1 | 197,494 | 197,494 |
| 2 | 25,361 | 26,306 |
| 3 | 1,246 | 315 |
| 4 | 14 | 0 |
| **Total endpoint pairs** | **224,115** | **224,115** |

To reproduce the second column of results, keep a candidate (H,V) if the simultaneous inequalities ρH+V < ρH′+V′ against every distinct competitor admit a nonempty interval with ρ > 0. Compare rational bounds by cross multiplication. This distinguishes a strategy that wins for some range of builds from one that is merely undominated. The featured start and goal are one of the 315 pairs with three winning ranges.

### Check the enlarged boards directly

A second enumeration used independent integer anchors for the enlarged pieces. Each original occupied cell became a rectangle with side lengths p and q. Two rectangles from different pieces overlap exactly when both absolute anchor-coordinate differences are smaller than the corresponding side lengths. Search from the enlarged goal by one fine step per edge. Count shortest sequences by summing counts from the preceding distance layer. Sequences distinguish piece identity and direction at each step.

| (p,q) | Component vertices | Edges | Minimum | Optimal fine counts (horizontal, vertical) | Shortest sequences, in listed order |
|---|---:|---:|---:|---|---|
| (1,1) | 670 | 1,513 | 24 | (15,9), (13,11) | 316,288 and 20,544 |
| (1,2) | 1,649 | 4,218 | 33 | (15,18) | 45,062,640 |
| (2,1) | 2,610 | 7,112 | 37 | (26,11), (22,15) | 300,043,520 and 43,120 |
| (2,2) | 4,833 | 14,023 | 48 | (30,18), (26,22) | 26,053,128,244,416 and 93,315,639,060 |
| (3,1) | 7,371 | 22,378 | 48 | (33,15) | 1,134,000 |
| (3,2) | 11,789 | 37,322 | 61 | (39,22) | 3,152,218,054,322,400 |

## 5. A generator with prescribed changes of strategy

One physical unit is a rectangular tray of inner dimensions 5pu by 4qu where u is one fine pitch. The bar lengths are 2pu and 3pu, each of breadth qu. O is a 2pu by 2qu rectangle. B has this same bounding box with its bottom-right pu by qu rectangle removed. Give each piece a small orientation mark for setup. Label identities matter, especially when dimensions permit a rotated piece to mimic another. Score the distance in fine pitches, with one body moving at a time.

**Program one threshold.** For a desired positive rational width-to-height ratio b/a, manufacture a bay with scales ap and bq for positive integers a and b. The two changes now occur at p/q = b/a and 2b/a. The player can compare separately fabricated trays or select which inserts to play.

**Program a family.** Use k separate bays with a = 1 and b = 1,3,5,…,2k−1. A single parameter p/q sets the proportions throughout a given build. Each bay must finish. The total optimum is the sum of the individual optima because every action belongs to one bay and optimal witnesses concatenate. The k odd thresholds and their k doubles are distinct. Each threshold strictly decreases the slope of the cost as a function of p/q with q factored out. Thus there are exactly **2k + 1** optimal ranges. All are accessible at rational ratios. The bays share a design parameter only. Coupling their moves mechanically would require a new proof.

**Use the same test on a packing puzzle.** If a full board is tiled by these enlarged fixed-orientation pieces, every piece is automatically aligned. In each horizontal row the occupied intervals of a piece have widths divisible by p and fill a board interval beginning at a multiple of p. Reading the intervals from the left forces every start to be a multiple of p. Reading columns similarly forces vertical alignment. This works for an enlarged board with enlarged holes. It permits a packing phase with a removable key, followed by a sliding phase like Ferry. Only allow initial orientations that are genuine dilations of the chosen original orientations. A quarter-turn after anisotropic scaling need not satisfy that requirement.

## 6. Limits and counterexamples

- **Change the event and the formula can fail.** At p = q = 1, let any subset slide together one cell at cost one. The displayed start now reaches the goal in 16 actions. Parentheses here mean simultaneous motion of all enclosed pieces.

```text
(DAO)→ (DA)↑ O← O← O← D→ (DA)↓ B→
(DA)↓ B→ O↑ O↑ (BO)→ (DA)← (DA)← B↓
```

- **The score matters.** Counting a long uninterrupted push as one gesture would make a lift of one original move cost one, independently of its distance. A physical tray does not enforce unit scoring by itself.
- **Endpoints matter.** A target between the original grid lines can give different sampled goals. If intermediate orientations, partial key lifts, deformation or other moves are allowed, check the projection again. The proof above is for integer grid moves. See [the continuous analysis](continuous_ferry.md) for the separate question of Manhattan travel. No physical validation is claimed.

The research builds on [Martins on multicriteria shortest paths](https://www.sciencedirect.com/science/article/pii/0377221784900778) and [Gajjar and Radhakrishnan on parametric path costs](https://arxiv.org/abs/1811.05115). [Hearn and Demaine](https://arxiv.org/abs/cs/0205005) give broader sliding-block complexity context. The residue argument, four-piece instance and enumerations are project results. Historical priority has not been established.
