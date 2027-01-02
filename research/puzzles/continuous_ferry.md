# Continuous Ferry · what survives between grid points?

Two findings hold for ideal rectangular cells with fixed orientations.

- The four-piece crossing has the same minimum total horizontal and vertical travel whether the player uses grid slides or moves freely in the plane, even with several pieces moving at once.
- In the original six-piece [Ferry](ferry.md), a player can skip both exact positions in the [forced slide](../background/human.md#a-forced-reversal-in-ferry). Even so, every continuous solution must increase the occupied area of the target berth from three cells to five. The setback survives the change of rules.

The proofs below use exact geometry. The graph counts are independent in-memory enumerations, with reconstruction methods and checks below. These are mathematical results and proposed physical interpretations. No prototype test or proof-assistant check is claimed.

## Rules and units

Scale every cell to width \(p>0\) and height \(q>0\), and scale the tray and both layouts with them. Work in coordinates divided by the respective pitches. Each piece is a fixed union of unit cells. Only translations in the plane are allowed. Boundaries can touch. Interiors cannot overlap, and pieces must remain inside the tray. A key that has already been lifted is absent.

Let \(X\) be the sum over pieces of the total variation of their horizontal coordinates, including all reversals. Define \(Y\) likewise vertically. The physical cost is \(pX+qY\). A diagonal displacement pays for both components. If two pieces move, both contribute. Time, Euclidean path length, number of pushes and the player's effort are different objectives.

## Four pieces and three optimal routes

Read rows from top to bottom. Dots are vacancies. Match the finish exactly.

    Start     Finish
    BB...     .OO..
    BAAA.     .OOBB
    DDOO.     AAAB.
    ..OO.     DD...

**Minimum cost**

\[
\min\{11p+15q,\ 13p+11q,\ 15p+9q\}.
\]

For \(p/q<1\) choose the route with nine vertical steps. Between 1 and 2 choose the middle route. Above 2 choose the route with eleven horizontal steps. Adjacent choices tie at the two thresholds.

For positive integer pitches this also gives the exact count when each original cell is expanded into \(p\) by \(q\) small squares and one piece moves one small square at a time. Every such move is a continuous translation of length one. Conversely the witnesses below subdivide into exactly that many legal small steps. There is no requirement to stop only at original cell boundaries.

Each token below names a moving piece and a direction R, L, U or D. For example, DD moves piece D down one cell.

| \((X,Y)\) | One witness |
|---|---|
| (11,15) | AR AU DD BD BR OR BR DU DU DU BL BD DD AL AL OU OU BR BR DD AD DD AD OL OL BU |
| (13,11) | AR AU OR DR DU DR BD BD BR AL AL DL DL OU OU BR BR DD AD DD AD OL OL BU |
| (15,9) | AR AU DD OU DR DR DR OL OD AD BR OL AD BR BR DL OU DL DL OU AL AL BD OR |

### A finite check for every positive pitch ratio

Represent a vertex by the four bounding-box origins in order B, A, D, O. From the start, test each nonempty subset of pieces translating together by one cell in each cardinal direction. Reject wall penetrations and overlapping final cells. A legal endpoint is sufficient for a whole one-cell axial sweep because every cell starts aligned, the subset translates rigidly, and the rest stay fixed.

The grouped graph has **670 vertices and 2,919 undirected edges**. Restricting to one moving piece gives the same vertices and 1,513 edges. The grouped graph already bounds all continuous motions, as proved below.

For each weight pair \((a,b)\) in the table, charge a moving subset of size \(k\) either \(ka\) horizontally or \(kb\) vertically. Label the finish 0 and the other states infinity. Repeatedly lower a label to the minimum of its old value and a neighbor's label plus edge cost until no label changes. Zero-cost edges are intentional. In each column of results, check that the finish is zero and that the absolute label difference across **every** edge is at most its cost. Telescoping proves the lower bound at the start.

| \((a,b)\) | Start label | Maximum label | Sum of all 670 labels |
|---|---:|---:|---:|
| (1,0) | 11 | 14 | 5,227 |
| (0,1) | 9 | 11 | 4,071 |
| (1,1) | 24 | 26 | 9,890 |
| (2,1) | 37 | 42 | 15,283 |

Both graphs gave these checks. The sums are regression targets. The proof requires the edge inequalities, which can be regenerated from the diagrams. The witnesses supply the upper bounds. For the lower bounds take nonnegative combinations of the four rows.

- When \(p\le q\), use \(p(X+Y)+(q-p)Y\).
- When \(q\le p\le 2q\), use \((2q-p)(X+Y)+(p-q)(2X+Y)\).
- When \(p\ge 2q\), use \((p-2q)X+q(2X+Y)\).

As a separate check, retain all cost pairs at each vertex that no other pair improves in at least one coordinate without worsening the other. Extend each retained pair over adjacent edges until stable. Both graphs give 772 retained pairs across the 670 vertices, at most three per vertex. The finish has exactly the three pairs displayed above.

**A change that breaks the answer.** Charge one unit for an entire group moving one cell, irrespective of group size, at equal pitches. The grouped optimum becomes 16. The two undominated horizontal and vertical group counts are (10,6) and (9,8). The difference comes from the meaning of cost.

## A transfer theorem for continuous translations

For **any finite set** of exact fixed-orientation polyominoes with integral start and finish in a rectangular integer tray, the continuous minimum of \(pX+qY\) equals the minimum in the grouped unit graph charging every moving piece. Disconnected integral endpoints remain disconnected. This extends the rounding argument in [Ferry](ferry.md#corner-relief-tolerances-and-cost). The theorem does not require a finite number of direction changes.

1. **Cover the legal poses.** For each pair of unit cells on different pieces, choose one separating direction that holds. Together with the walls, these choices define a closed convex region by difference inequalities \(u_i-u_j\le k\) with integral \(k\), separately for each axis. The legal space is the union of finitely many such regions.
2. **Reduce a path to ordered waypoints.** Begin in a region covering the start and go to its last visit on the path. Unless this is the finish, a region containing path points arbitrarily soon afterward also contains the current point by finiteness and closedness. Choose it next and repeat. Each discarded region is exhausted. This gives a finite chain of waypoints in time order, each consecutive pair sharing a region.
3. **Round together.** Choose one uniform offset \(u\) in \([0,1)\) for all horizontal coordinates of every piece at every waypoint. Replace \(x\) by \(\lfloor x+u\rfloor\). Do the same vertically with another offset. Integral endpoints stay fixed. All chosen inequalities survive since floor is monotone and commutes with integer translation. For any two numbers the expected absolute difference after this common rounding equals their original absolute difference. Their order is preserved and each rounded value has the original mean.
4. **Connect two rounded waypoints.** Their coordinatewise minimum satisfies the same difference inequalities and walls. From either waypoint decrease by one simultaneously all coordinates in one axis above that minimum. Repeat until reaching the minimum and do the same for the other axis. A tight bound \(u_i-u_j\le k\) cannot fail when \(u_j\) decreases, because feasibility of the minimum forces \(u_i\) to decrease too. A loose bound has at least one unit of slack. Reverse the second descent. The connector costs precisely the weighted sum of absolute coordinate differences between the rounded waypoints.
5. **Compare costs.** The expected connector cost summed over waypoints is at most the original path cost, by total variation. Some rounding is therefore no more expensive. Conversely each grouped slide is a permitted continuous motion of equal cost. This gives equality, with the four-piece single-body witnesses also attaining it.

The argument transfers any fixed nonnegative coordinate weights. The favorable rounding may depend on those weights. It does not say one rounding simultaneously reduces both coordinates. For context, [Hearn and Demaine](https://arxiv.org/abs/cs/0205005) study how permitted motions affect sliding puzzles.

### Why this kit needs no simultaneous action

Each grouped step of the four-piece kit can also be serialized. For a rightward step one piece blocks another if it occupies the next cell of that piece in some row. Along every blocking relation, the blocker has strictly larger horizontal bounding-box center. This is immediate for rectangles. B is the only nonrectangle and spans two columns, so even a contact in its shorter row puts the adjacent rectangle's center strictly farther along. The same reasoning holds for the other three directions. Move the most advanced members first. The claim need not extend to mutually hooked pieces in other kits.

## The original six-piece Ferry · audit of the cut

Use the [25-position table](../background/human.md#a-25-position-proof-of-the-forced-slide) and call its union \(C\). The following independent check used occupied cell sets and the fixed tray. Reconstruct each row by choosing one allowed bounding origin for each piece and rejecting overlaps. Enumerate cardinal shifts from every survivor. Here an internal edge has both ends in one row.

| Row | Positions | Internal single-piece edges | Internal grouped edges |
|---|---:|---:|---:|
| U | 5 | 5 | 7 |
| V | 6 | 6 | 8 |
| W | 14 | 18 | 29 |

For single-piece slides there is one U–V edge, one U–W edge and one exit. Thus there are \(5+6+18+2=31\) undirected edges inside \(C\) and 63 directed moves starting there. This confirms the reported cut. With groups there are two U–V edges, one U–W edge and **four** exits, giving 47 internal edges and 98 directed moves from the set. The reachable component has 61 vertices in both models, with 83 single-piece or 157 grouped undirected edges.

All exits move left. In the table each two-digit number gives the bounding origin xy. The order here is **O A L T D B**. Moving pieces translate together by one cell.

| Inside | Moving pieces | Outside |
|---|---|---|
| 20 40 00 22 03 33 | T | 20 40 00 12 03 33 |
| 20 40 00 22 03 33 | T B | 20 40 00 12 03 23 |
| 20 40 00 22 13 33 | T D | 20 40 00 12 03 33 |
| 20 40 00 22 13 33 | T D B | 20 40 00 12 03 23 |

This list can be checked with just \(25\cdot63\cdot4\) attempted shifts before filtering. No vertical shift leaves \(C\). Every horizontal exit changes T's x coordinate from 2 to 1.

### A counterexample to requiring the exact poses

After the first four unit slides of the original witness, replace moves five through seven by

    D left ½, T left ½, D left ½, B left ½, T left ½, B left ½.

This moves one piece at a time. Continue with the original eighth slide. The total cost is unchanged. When D first reaches x = 0, T has already moved. When T first reaches x = 1, B has already moved. Neither of the two distinguished grid positions occurs in this solution.

### A continuous setback that cannot be avoided

Let \(h\) be the area occupied by the six pieces inside the five-cell arrival berth, divided by \(pq\). Grid positions give the earlier cell count. **Every continuous solution from the viable departure passes through \(h=3\) and subsequently \(h=5\)**, even when arbitrary groups move. The exact minimum of the largest rise above a previous low is 2.

For a real pose let \(f\) be the fraction of offset pairs in the rounding square \([0,1)^2\) that put it in \(C\). This function is continuous. Moving any coordinate a small amount changes its rounding on at most that fraction of offsets, so a sum of coordinate changes bounds the change in \(f\). At the start \(f=1\). At any finish \(f=0\), because rounding preserves nonoverlap with the fixed integral arrival key, whereas every member of \(C\) blocks the berth.

Consider a pose with \(0<f<1\).

1. Hold the horizontal offset fixed. Changing the vertical offset changes the rounded state only by vertical unit steps of subsets. Both endpoints of each such step fit by rounding, so the step is legal. None can cross the cut. Thus membership in \(C\) depends only on the horizontal offset.
2. Increase the horizontal offset. At each jump a subset moves one cell right. Every change of membership must go from outside to inside, with T moving from x = 1 to x = 2. It happens exactly once since both outcomes occur. Hence \(x_T=1+f\).
3. For every vertical offset the two states at this jump have y coordinates \(0,0,0,2,3,3\) in the displayed order. The real y coordinates must be exactly these integers. Row zero is filled by L, O and A in that order. Their combined width is five, forcing their x coordinates to be 0, 2 and 4. At the jump D rounds to 0 on the outside and B rounds to 3 on the inside. Hence \(x_D<1\) and \(x_B>2\). Nonoverlap in the last row implies \(0\le x_D\le x_T-1\) and \(x_T+1\le x_B\le3\).
4. L covers one target cell and D contributes exactly two cells of area. T contributes \(2(2-x_T)\), one strip on each of the bottom two rows. The other pieces contribute zero. Consequently

\[
h=3+2(2-x_T)=5-2f.
\]

Take the first time \(f=0\) and the last time \(f=1\) preceding it. On the intervening open interval the formula holds. Continuity gives \(h=3\) at its start and \(h=5\) at its end. This proves the lower bound even with detours. The original 16-slide witness has no larger setback because its area varies linearly on each axial unit step and its vertex counts attain exactly 2.

This argument suggests a search beyond Ferry. Find a finite cut with all exits in one direction and controlled geometry at each exit. Examine the fraction of common roundings on the starting side. A narrow collection of possible poses whenever this fraction is strictly between zero and one can force a visible physical event even if the particular grid witness can be bypassed.

## Where the proof stops

The arguments require exact full cells. For instance, shrink each piece uniformly inward by a sufficiently small positive margin. The ideal four-piece witnesses now have spare clearance throughout. In the (15,9) witness, shorten A's initial rightward move and its first later leftward move by the same sufficiently small amount. This offsets A slightly between them, keeps the final layout unchanged and reduces the total cost. Thus even small clearance can invalidate an exact continuous length. The earlier [reachability bound for Ferry](ferry.md#a-clearance-bound-for-preserving-the-viable-packing) answers a different question.

No bound here includes rotation, tipping, flexibility, lifting, sliding outside the walls, friction, or uncertain dimensions. The area reversal is a property of the geometry and cue. How often people notice it remains a [playtest question](../background/human.md).
