# A reversible 3D board for three independent route costs

**Theorem.** Give each choice in a finite acyclic directed program three nonnegative integer prices. A single point moving freely both ways through a union of $n+15m+2$ closed rectangular boxes in three dimensions can realize the program, for $n$ states and $m$ choices. The three readings are actual total travel along $x,y,z$. Each accepted route has one contractible family of timed solutions. A common vector offset and factor two recover all three prices exactly. No row counter, one-way contact or chain of unit-price parts is required.

This combines the [two-deck incidence board](realization.md), [potential pricing](prices.md), the [motion interpretation](stroke_cost.md) and the [continuous passage theorem](../gates/convex_words.md#a-network-of-sliding-passages). The extra step is to generate two prescribed horizontal travel losses independently while the vertical strokes exclude every wrong-way traversal. Changing the price of a choice changes dimensions without changing the number of boxes.

## What the compiler promises

Number the states $0,\ldots,n-1$ in topological order, with start $0$ and distinct finish $t=n-1$. Every directed choice $e:u\to v$ has $u<v$ and independent prices $w_e=(w_{ex},w_{ey},w_{ez})$. Parallel choices have distinct identities. A source solution is a directed path from $0$ to $t$. Write $w(\pi)$ for the sum on path $\pi$.

The physical start and finish are fixed points. Allow every continuous path between them inside the board, including contact, pauses, reversals and simultaneous moves. Equip timed paths on $[0,1]$ with uniform distance. The player must bring the point to the finish under limits on the three coordinate variations. A visit to a branch inside the maze does not by itself win. Reset by reversing the play, outside the scored attempt.

Choose an integer $B\ge0$. For any limits $b_x,b_y\ge0$ and $0\le b_z\le B$, use the physical limits
$$
C+2b .
$$
The constant $C$ is computed below, independent of the selected path and limits. The components of the resulting play space correspond exactly to the directed paths satisfying $w(\pi)\le b$ coordinatewise. The comparison commutes with increasing the limits in this range.

For a single Manhattan travel meter, one may instead bound the **sum** of all travel by $\sum C_i+2b$ for $0\le b\le B$. This realizes the directed program with scalar prices $\sum_j w_{ej}$. The finite guard range is essential because every move is physically reversible. One can take $B$ at least the sum of all relevant prices in the program. In particular the choice $w_{ez}=0$ and $B=0$ allows every pair of horizontal limits on one device with a fixed vertical cap.

For a cyclic graph with a finite move horizon, first form the usual [layered program](realization.md#7-directed-puzzles-using-a-symmetric-price), with one copy of a state per step, and add a common sink by zero-price final edges. Delete outgoing edges at first-hit goals when appropriate. A prescribed start with immediate victory can use a direct edge to that sink. No elapsed-price copies are needed. Distinguish all these concrete choices when counting components. Projecting their names to the same command can identify distinct paths.

### Three choices

Use parallel choices from state 0 to 1 costing $(2,0,1)$ and $(0,2,1)$, then one choice to 2 costing $(1,1,1)$. Add a direct choice from 0 to 2 costing $(2,2,0)$. With the offset removed and prices divided by two, the complete profiles are

| Route | $x$ | $y$ | $z$ |
| --- | ---: | ---: | ---: |
| First parallel choice and finish | 3 | 1 | 2 |
| Second parallel choice and finish | 1 | 3 | 2 |
| Direct | 2 | 2 | 0 |

Limits $(3,1,2)$ allow only the first branch. Limits $(2,2,2)$ allow only the direct branch. Raising them to $(3,3,2)$ allows three distinct components.

## Geometry

Put
$$
a=\frac{1}{100(n+m+1)},\qquad K=16(B+1),\qquad c_v=2+4va.
$$
The station column of $v$ has $x$ interval $[c_v-a,c_v]$. Put $X_s=c_0-a/2$ and $X_t=c_t-a/2$.

Sort choices by increasing destination, breaking ties by their identity. For choice $e:u\to v$ at zero-based position $j$ define
$$
D_i=w_{ei}+K(v-u)\quad(i=x,y,z),\qquad
d_v=\begin{cases} c_v & v\ne t,\\ X_t & v=t.\end{cases}
$$
Introduce three private columns and four private rows in the order
$$
u \ \xrightarrow{H_1}\ P
\ \xrightarrow{L_1}\ R
\ \xrightarrow{H_2}\ Q
\ \xrightarrow{L_2}\ v .
$$
The arrows indicate the intended route. Each row is accessible from either end. Use these values for the $x$ boundaries of the columns and the $y$ boundaries of the rows.

| Boundary | Value | Interval |
| --- | --- | --- |
| $P$ | $4+4ja$ | $[P,P+a]$ |
| $R$ | $1+8ja$ | $[R-a,R]$ |
| $Q$ | $D_x+d_v+R-P$ | $[Q,Q+a]$ |
| $H_1$ | $4+4ja$ | $[H_1,H_1+a]$ |
| $L_1$ | $1+8ja$ | $[L_1-a,L_1]$ |
| $L_2$ | $2+4ja$ | $[L_2-a,L_2]$ |
| $H_2$ | $D_y+L_1+L_2-H_1$ | $[H_2,H_2+a]$ |

The reason for the two excursions is
$$
(P-R)+(Q-d_v)=D_x,\qquad
(H_1-L_1)+(H_2-L_2)=D_y.
$$
They let the compiler separate all private lanes even if many transitions have identical prices.

### Making the boxes

1. For each of the $n+3m$ columns form a box on its $x$ interval with $-a\le z\le0$. Its $y$ range extends from $-a$ through all row intervals and at least to five, with a further margin $a$ above the highest row.
2. For each of the four rows of $e$, use height $h=D_z/4$. The row box has its specified $y$ interval, the full $x$ span of its two endpoint intervals and $h\le z\le h+a$.
3. At either endpoint of that row, add a shaft on the product of the column and row intervals, with $0\le z\le h$. Thus each row costs two shafts.
4. Add a tip shaft in column 0 on the $y$ interval $[-a/2,a/2]$, and another in column $t$ on $[3-a/2,3+a/2]$. Each spans the full corresponding column interval and $0\le z\le K+a$. Start at $(X_s,0,K)$ and finish at $(X_t,3,K)$.

This gives $(n+3m)+4m+8m+2$ boxes. A row passing above a column is inaccessible there unless connected by a shaft.

**Separation check.** The regular bands near one, two, three and four stay separate since $8(n+m)a<1/10$. All second peaks are far beyond these bands. In fact $H_2=D_y-1+8ja$, and
$$
Q=D_x-1+4(v+j)a-\tfrac12a\,\mathbf1_{v=t}.
$$
Different integer parts from $D_i$ separate the intervals. For equal $D_x$, sorting by $v$ forces consecutive $Q$ boundaries in that subsequence to differ by at least $7a/2$. The analogous $H_2$ spacing is at least $8a$. Within each other band, distinct parallel intervals have spacing between corresponding boundaries of at least $4a$. The only intersections are whole intended shaft faces. This argument includes identical parallel choices.

## What any continuous play can do

First collapse each column box vertically onto $z=0$, each row box onto its own floor $z=h$, and the extra tip ends onto $z=K$. Leave all remaining points fixed. This is continuous, since at every attachment the formulas agree. Straight interpolation to this collapse stays inside the boxes, fixes the endpoints, leaves $x,y$ unchanged and never exceeds the original $z$ variation. Indeed each excursion beyond a room's designated level returns through that same level. Flattening finitely many such excursions only reduces variation. For infinitely many intervals take the uniform limit by continuity of the original trajectory, and use lower semicontinuity of total variation. The intermediate bound follows by convexity.

After collapse there is an exact description by a graph with convex sets of horizontal positions. Column and row floors are its vertices. Shafts are edges, with their own rectangular horizontal cross-sections permitted throughout the shaft. Each such rectangle is contained in both incident floor regions. The two tip vertices use their shaft rectangles. This gives the physical space itself after collapse since the finitely many closed pieces intersect only as specified.

**The height meter is exact on this graph.** For each complete shaft traversal it charges the shaft height. More generally its total variation equals metric length of the graph projection with the indicated edge lengths. One inequality follows since height changes no faster than motion on any graph edge. For the other, lift to the tree of reduced graph paths. Between any two sampled times the lifted path must visit in order all intervening vertices on the unique tree arc. Splitting there gives height variation at least the arc length. Sum over a partition and take the supremum.

Consequently the [network theorem](../gates/convex_words.md#a-network-of-sliding-passages) applies with $x,y$ as the two handle coordinates. Its deformation respects each coordinate variation and each shaft length separately, so it also works with independent axis caps. In detail, its detour removals and timing adjustments never increase the graph length or either coordinate variation above the initial bounds. This argument does not require charging vertical travel to the horizontal meters. The vertical bound is finite. The same coordinatewise deformation respects the sum cap.

For each reduced shaft route, the continuous play space at the chosen limits is homotopy equivalent to its convex set of crossing positions under those limits. Thus a feasible reduced route is one contractible component. The reduced route is locally constant and the same projection works at every budget. We next show precisely which components are present.

## Exact meter readings and exclusion of wrong turns

Suppressing the degree-two row vertices and the private columns, every reduced tip-to-tip path projects to a walk of the original graph with either orientation allowed. In particular, reaching the far end of one private chain requires all four rows. A trajectory can try to retreat, but a complete trip along a shaft and back then contributes extra vertical cost.

For a forward path $\pi$ the three simultaneous minimum readings are
$$
C+2w(\pi),\qquad C=(X_t-X_s+2Kt,\ 3+2Kt,\ 2K+2Kt).
$$
Here $t=n-1$.

**Lower bounds.** Every real coordinate's total variation is at least its net change plus twice any sum of its decreases on disjoint time intervals. Use ordered samples along the surviving shaft visits, as in the network theorem.

* From column $P$ to $R$ the point must lose at least $P-R$ in $x$. From $Q$ to the next station it loses at least $Q-c_v$. At the final arrival use the endpoint itself instead, giving $Q-X_t$. Thus each choice contributes decreases of at least $D_x$.
* The two high-to-low row pairs require $y$ decreases of at least $H_1-L_1$ and $H_2-L_2$. Their sum is $D_y$.
* The two tips cost $2K$ and every choice costs $8h=2D_z$ vertically.

Summing the differences $v-u$ gives $t$. All partial attempts are included in the actual meter readings.

**Attainment.** Follow the sequence of floors and shafts using the indicated boundary positions in both horizontal coordinates. Use $X_s,X_t$ at the two endpoint columns, $c_v$ at every intermediate station, and exactly $P,R,Q$ at private columns. Use the listed high and low row coordinates, and zero and three at the tips. Move along $y$ on the column floors, along $x$ on the row floors and monotonically in $z$ in the shafts. All horizontal decreases are exactly the ones counted above. This is one common witness for all three minima.

**Reversals.** In a general reduced walk let $J$ be the sum of positive rank lengths $v-u$ of the choices used backwards. The forward rank lengths sum to $t+J$. Consequently the vertical bill alone is at least $C_z+4KJ$. For clarity, neither horizontal axis can offset this excess in a sum meter. Count only the decreases on forward choices. The $y$ bound is at least $C_y+2KJ$. An earlier forward visit to the terminal column may use $c_t$ instead of $X_t$, saving at most $a$ in the $x$ variation bound. Each such visit must leave along a backward choice because the terminal is a sink. The final arrival still uses $X_t$. Thus the $x$ bound is at least $C_x+(2K-a)J$.

If $J>0$ the vertical or sum budget fails, even after adding one unit of allowance. With a directed reduced path, any pair of completed shaft traversals lost in cancellation costs at least $2\min(K,K/4)=K/2$ in addition to that path's bill. This also exceeds the largest allowed slack $2B+1$. Hence every **completed** shaft record within the stated caps is already directed and has no extra traversal. Incomplete attempts can consume spare travel but cannot create new solution components. This proves the theorem.

## A positive-clearance version

For integer source limits add one unit to each translated axis cap, or to the translated sum cap. Every rejected directed record still fails since its excess in a failed comparison was at least two. The reversal argument still applies.

Now use the center of each narrow interval. Move on the column level $-a/2$ and row level $h+a/2$. Keep the fixed tips. A cube of radius $a/2$ in maximum coordinate distance about the point remains within the union throughout this route. On each horizontal leg it lies inside the appropriate room. During a vertical stroke the same cross-section lies in the shaft or its incident rooms, and the extra tip lengths protect the two endpoints.

On a path of $j$ choices each horizontal axis has $2j$ counted decreases. Each increases by at most $a$, so each variation increases by at most $4ja$. The $8j$ row shafts add at most $8ja$ and the two tips together add $a$. The total increase is at most $(16j+1)a<1$, since $j\le n-1$. The single unit of slack therefore suffices even for the sum meter.

A rigid sphere of radius below $a/2$ has the indicated lift in the ideal housing, with positive clearance. Its center is subject to the same lower bounds since it can only move in a subset of the point region. This [two-sided lift](../background/lifting.md) preserves accepted records. The [translation theorem](round_compiler.md) proves contractibility for a sphere and more general rigid pieces, and removes the allowance with an exact geometric correction.

## Reproduce and limits

Run `python -B lab/test_universal_compile.py` from the root. The [constructor](../../lab/test_universal_compile.py) exposes `make_board(n, edges, bound)`. Its result includes closed coordinate intervals for every box, tip centers and the offset vector. The tests check all pairwise box intersections, including eight identical parallel choices, and verify all 32 paths in a complete seven-state acyclic graph.

The price check independently minimizes horizontal travel through the successive rectangular shaft sections. In one dimension, take the closest point of the next interval to the current reading. Every route to any point of that interval goes through this projection on the straight segment. Thus imposing the projected reading first cannot hurt, by the triangle inequality to the following interval. This induction computes the minimum, separately on both axes. The tests also replay the central route and verify its total excess is below one.

The size bound counts boxes. Large prices require long channels and high aspect ratios. Distinct routes are visible in the layout. This construction does not preserve secrecy, impose one-way mechanics, model force or friction, or certify a manufactured kit. The point and sphere statements are geometric predictions without hands-on trials.
