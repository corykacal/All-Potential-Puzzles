# How the size of a moving solid changes the puzzle

Take a direct route and a two-choice detour with identical total prices in the [three-meter maze](universal_compile.md). A spherical bead of radius $r$ pays exactly **$32r$ more travel** for the detour. This discrepancy can decide a challenge even when the bead clears every opening. We can remove the discrepancy for all routes at once, including ties at real-valued limits.

## Translation theorem

Use the program, fixed endpoints, total coordinate variations and guard $B$ of the [box construction](universal_compile.md#geometry). Translate any nonempty compact rigid shape, even one with holes or disconnected parts. Take the center of its tight axis-aligned bounding box as reference and write $r_x,r_y,r_z$ for the half-widths in the three axes. Each must be below $a/2$. Keep the orientation fixed. A position is legal when the whole solid is inside the closed housing, with contact allowed. This includes spheres, ellipsoids, boxes, prisms and asymmetric pieces. We charge motion of the reference point.

Let $\pi$ be a directed route with $j$ choices. Its **simultaneous minimum** readings on the original board are
$$
C+2w(\pi)+((8j-2)r_x,\ 8jr_y,\ (16j+2)r_z).
$$
A single board still works for the whole range of these solids at integer source limits with the previous one unit of allowance. No adjustment is needed in that case.

For exact real thresholds, tune the housing to the bounding box. In the three formulas defining $Q,H_2,h$ subtract respectively $4r_x,4r_y,8r_z$ from the corresponding $D_x,D_y,D_z$ **before** dividing the last by four. Leave everything else unchanged. Then the three simultaneous minima become
$$
C^*+2w(\pi),\qquad C^*=C+(-2r_x,0,2r_z).
$$
The deviation now vanishes even in the offset of a spherical bead's sum meter. **One tuning works for every admissible shape of those dimensions.**

On the tuned board use limits $C^*+2b$ with $b_x,b_y\ge0$ and $0\le b_z\le B$. Or use one limit $\sum_i C_i^*+2b$ with $0\le b\le B$. In either case each qualifying directed route has precisely one contractible component of timed solutions and there are no others. This also holds on the original board under its integer-limit rule. In fact the same component conclusion works for arbitrary physical thresholds with the vertical cap at most $C_z^*+2B+1$ or a sum cap at most $\sum_i C_i^*+2B+1$, comparing against the actual formula above. Use $C$ instead of $C^*$ on the untuned board.

Here a solution includes every continuous translation on $[0,1]$ with the required endpoints and budgets. We use uniform distance. A deformation can reschedule, pause and backtrack. Orientations of an unmarked sphere are ignored. The component labels agree as limits increase within the stated range.

## Shape of the legal passages

Write $E$ for a shaft footprint. Its **core** has the horizontal positions obtained by moving each side in by the corresponding $r_x$ or $r_y$. The same inset convention applies to a room footprint. The separation proof for the point maze still works. The changes to $Q$ and $H_2$ translate each entire band together. Every pair of nonincident boxes remains separated by at least $a$ in some coordinate and the different shaft mouths in each room are likewise separated. Each shaft footprint is contained in its incident room footprints.

Take the reference level of each column room to be $-r_z$, each row room $h+r_z$ and each tip $K$. Collapse the extra depths beyond these levels vertically by linear interpolation. The section in each extra depth is the full inset of its room or tip wherever the body fits vertically. There the body must fit the single box at every point. Its reference point can lie outside the body itself. Every excursion beyond a chosen level returns through the same level. The [flattening argument](universal_compile.md#what-any-continuous-play-can-do) thus fixes endpoints and never increases any axis variation above its original value.

The remainder is a graph of rooms with **varying** cross-sections. Rounding a corner can admit motions excluded by simply narrowing all the boxes separately.

* At a vertex level the entire inset room is legal. At the tips use the inset shaft.
* At $r_z<z<h-r_z$ in a row shaft the full core is necessary and sufficient. For a tip use $r_z<z\le K$.
* In a lower collar $-r_z<z\le r_z$ keep the whole horizontal footprint inside the column footprint. In addition, for a body $S$ in local coordinates, require the translated horizontal projection of
  $$
  \{b\in S:b_z>-z\}
  $$
  to lie in $E$. Use the row footprint and the cap $\{b\in S:b_z<h-z\}$ for an upper collar $h-r_z\le z<h+r_z$.

These are exact tests. Any two occupied boxes must be incident because the body spans less than $a$ in every coordinate. At most a room and one shaft can participate. Points exactly on their seam may use the room, which accounts for the strict inequalities. A protruding cap is nonempty by tightness, and identifies the shaft even if the reference point lies outside it. Since $E$ is inside the room footprint, requiring the whole footprint in that room's horizontal range is necessary and the two conditions suffice together.

The cap shrinks by inclusion toward the room. Every allowable section is an intersection of translated rectangles and hence convex. Moving from the core toward either vertex can only **enlarge** the permitted set, possibly with jumps. No continuity of the sections in height is needed. For a sphere at $-r<z<0$, the second condition insets $E$ by $\sqrt{r^2-z^2}$. This taper explains why eroding each box separately misses valid positions.

Project to the graph by forgetting horizontal positions, with vertices at room levels. The projection is continuous. At an interior collar height the extremal point of the body furthest into the shaft remains through the mouth on a neighborhood. Its horizontal position identifies the same separated shaft throughout that neighborhood. At a vertex all incident graph distances to it tend to zero. Conversely the graph position and two horizontal coordinates recover the reference point continuously. Each row shaft has length $W=h+2r_z$ and each tip shaft length $K+r_z$. Graph travel is precisely vertical variation. As for the point board, lift to the tree of reduced walks and refine sampled intervals at all vertices along each joining arc. This compares length and vertical variation in both directions.

## Where the extra travel comes from

In the core of every mandatory shaft the full horizontal inset applies. Sample one such position per shaft on the reduced walk in order. Count net changes plus twice the decreases on disjoint intervals as in the [point calculation](universal_compile.md#exact-meter-readings-and-exclusion-of-wrong-turns).

* Each $P$ to $R$ and each $Q$ to an intermediate station adds $2r_x$ to the minimum decrease. On the final arrival the fixed finish replaces the station edge, so that last increase is only $r_x$.
* Each high to low pair adds $2r_y$ to the minimum decrease. There are two per choice.
* Each of eight shafts per choice adds $2r_z$, and each tip adds $r_z$.

These bounds are simultaneous. Use the inset extremes nearest the opposite end of every counted decrease, with the original tip positions for start and finish. Travel at constant horizontal position in every shaft, joining consecutive positions by straight segments on each inset room. This proves the first formula. Tuning subtracts $8r_x,8r_y,16r_z$ per choice in total variation by changing the two peaks and eight shaft lengths. This proves the second. Without tuning the aggregate extra cost is at most $(16j+1)a<1$, so the integer rule preserves every decision.

Let $J$ be the sum of rank gaps of all backward choices in the reduced walk. On a tuned board the vertical cost is at least $C_z^*+4KJ$. Counting decreases on the forward choices alone gives at least $C_y^*+2KJ$ and $C_x^*+(2K-a)J$. Indeed an earlier visit to the sink may use its right inset boundary, saving at most $a$ of variation compared with a fixed final arrival. Each such visit requires a subsequent backward choice. The untuned bounds with $C$ follow by dropping nonnegative extra costs. These estimates exclude $J>0$ even with one unit of allowance.

Consequently the reduced chain is directed. If $L$ is its graph length, the actual graph travel is at most $L+E_0$, where
$$
E_0=2B+1<\tfrac12 W_{\min},\qquad W_{\min}\ge4(B+1).
$$
For a sum cap this uses the two horizontal lower bounds just proved. In particular even one complete cancellation is impossible. A path can still make infinitely many small reversals.

## Contracting all the detours

A core-to-room contraction cannot start at the opposite mouth where the body might already be using extra width. Here is a continuous way to avoid that problem, including for paths that wait on a boundary.

Work in the tree with the same fixed initial lift. The terminal lift is locally constant in the uniform topology by path lifting for a graph covering. Equivalently divide a path into finitely many pieces inside evenly covered neighborhoods and lift nearby paths in the same sequence. The lifted paths vary continuously. Fix one terminal lift and hence its mandatory chain. Along that chain, projecting a walk to its nearest point gives a coordinate from $0$ to $L$. Its total backward travel is at most $E_0/2$. Any side excursion reaches depth at most $E_0/2$ since it must return.

For each mandatory edge of length $W$, put a triangular function $\chi$ of height one at its midpoint, vanishing at distance $W/16$ and beyond. Mark the time
$$
\tau=\frac{\int_0^1 u\chi(\gamma(u))\,du}{\int_0^1 \chi(\gamma(u))\,du}
$$
on the lifted graph path $\gamma$. Every midpoint is crossed. Thus the denominator is positive and the mark depends continuously on the play. All positive times for one bump precede all positive times of the next. A reversal of their order would use more backward travel than allowed. Between any two positive times for the same bump the chain coordinate stays within $W/16+E_0/2<5W/16$ of that midpoint. There is no branch in this interval. Hence the marked visit lies in the core, even if the bump itself vanishes at the mean time.

From one mark to the next the path stays in the star of the common vertex. On the incoming edge take a positive bump time at or before its mark. The backward bound keeps the rest at least $3W/16$ away from the remote end of that edge. Use a positive time at or after the next mark for the outgoing edge. All other excursions have depth at most $E_0/2$. Thus no remote collar occurs on this segment since $2r_z<a<3W_{\min}/16$. The initial and terminal pieces obey the same description at the tip vertices. Reschedule linearly between marks to give fixed break times, interpolating the old and new clocks. Variation is unchanged.

For each piece insert pauses on its first and last thirds. In the middle third shrink graph distances to its vertex by a factor $1-v$ for $0\le v\le1$. Keep both horizontal coordinates. Use the pauses for straight radial joins to the original endpoints of the piece, keeping their horizontal positions fixed. Motion toward this vertex is legal by nesting. The graph length of the new piece is
$$
(1-v)V+v(d_1+d_2)\le V,
$$
where $V$ was its old length and $d_i$ are the endpoint distances to the vertex. The two ends lie on different incident edges or one is the vertex. Horizontal variations have not changed. The operation is continuous even for excursions shrinking to the vertex.

At $v=1$ straighten the horizontal motion at each room to a chord, by linear interpolation in its convex inset. Neither horizontal variation increases. Slide each marked graph position to the edge midpoint with its horizontal position held fixed, adjusting both adjacent radial joins. They still traverse that edge monotonically once. This leaves a fixed schedule of horizontal chords and vertical strokes determined by a tuple of core positions. The allowed tuples are convex since the horizontal variations are sums of absolute differences and vertical travel is fixed. Interpolate to the common minimizing witness above. All these operations are continuous on timed paths and respect the original bounds. This contracts each nonempty route space. The same contraction works under every larger admissible limit.

## A stronger comparison by inclusion

Replace the moving shape by its **entire bounding box**. This can eliminate genuine corner-cutting motions. Nevertheless the inclusion of box plays into shape plays is a homotopy equivalence at every allowed budget. The minimizing representative for each route fits the box. Send each play to this representative, continuously since the route is locally constant. The two composites contract to the respective identities by the argument above. A box play projects to exactly the same graph walk under either interpretation. Both maps work simultaneously at every allowed limit. This explains precisely in what sense we can change the physical piece without changing the puzzle.

## Reproduction and limits

Run `python -B lab/test_round_compiler.py` and `python -B lab/test_universal_compile.py`. The [constructor](../../lab/test_universal_compile.py) accepts a rational `tune=(rx, ry, rz)` and returns the corrected offset. The [independent checks](../../lab/test_round_compiler.py) read shaft boxes, minimize each horizontal variation over interval endpoints and add the measured shaft heights. This finite search is exact because the objective is linear on each cell of fixed coordinate order and a vertex of such a cell pins every group of equal coordinates to an interval boundary or fixed endpoint. The tests include the broken tie, its repair and 24 routes with parallel choices for each of two different sizes on both versions of the board.

The configuration space calculation uses the [standard translation model](https://lavalle.pl/planning/node161.html) with the exterior of the closed housing forbidden. The comparison by inclusion and budget bounds depend on this particular layout. A separate test evaluates the collar rule at 78 placements of a disconnected two-point piece by direct containment in the union of boxes. It includes a position that rejects the bounding box.

This is a mathematical argument with finite arithmetic checks. There is no Lean proof of the deformation, fabrication test or player study. Free rotation of a nonspherical piece, strict avoidance of contact at exact thresholds, gravity and friction require separate models.

[Turning a key](../travel/rotor.md) proves a version with orientation freedom and locates the failure when widths stay constant but the box center moves.
