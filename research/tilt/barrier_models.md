# When do a wall maze and two coupled tracks play alike?

A chamber can have many doors, and one key can operate several doors at once. Can the same puzzle live on two zigzag tracks, with every door replaced by a condition on **when two followers may pass a turn**?

For a finite collection of keys, every monotone escape test has such a realization. A more precise transfer preserves the best travel score for every key setting. Even a continuous maze with thick walls and positive-width openings works under a sharp width bound. **The bound depends on whether the number of walls is odd or even.**

This note derives an ideal construction and its limits. The minimal-cut duality is classical. The proposed contributions are the two-track construction, its score transfer, a sharp parity correction for real openings, and the cross-puzzle tests below. They are mathematical claims with no assertion of historical priority or hardware validation.

## A small puzzle to try first

Use two tracks A and B. Each has five vertical edges with alternating heights 0, 1, 0, 1, 0, 1. Draw successive edges one column apart and join them horizontally at the alternating turns. Keep the followers level. Each up or down crossing of the common ruler costs one beat. Sideways motion along a turn costs nothing. Start both at their left ends and finish both at their right ends. Number the six positions from 0 to 5.

- At turn 2 of A, the follower may pass from one column to the next only while B is at position 4.
- At turn 4 of A, require B at position 0.
- A may always enter the near end of a turn and go back down or up the same vertical edge. Only the horizontal connector is gated.

The minimum is **13 beats**. A must travel 2, 2, 1 positions in the three stages. B must travel 4, 4, 5. The greater displacement in each stage is attainable by bouncing A on a vertical edge to use spare beats. Reversals do not change the lower bound because every route must pass both guarded turns in order at least once.

Now forbid even **occupying** the two turns with the wrong B position. The puzzle becomes impossible. The last visit to A2 before the first A4 must be two beats earlier, through A3. B cannot go from 4 to 0 in two beats. This distinction matters when deciding where a physical stop belongs.

## What a cut records

Let $K$ be a finite set of independent permissions. Set $U\subseteq K$ before starting, and hold it fixed during play. Let $F(U)$ say some winning execution exists. Assume monotonicity. A winning execution remains possible when more permissions are granted. No finite description of physical motion is needed for this definition.

Call $C\subseteq K$ a minimal cut if withholding $C$ prevents success even when all other keys are granted, and no proper subset does. Then

$$
F(U)=1 \quad\Longleftrightarrow\quad U\cap C\ne\varnothing\quad\text{for every minimal cut }C.
$$

Indeed any failed setting has a finite inclusion-minimal set of missing keys that still causes failure. Conversely, withholding even one such whole cut suffices. Dually, the inclusion-minimal winning sets are exactly the minimal sets hitting every cut. This is [Edmonds and Fulkerson’s blocker duality](https://web.vu.lt/mif/s.jukna/EC_Book_2nd/Edmonds-Fulkerson.pdf). A system always open has no cuts. A system always shut has the empty cut.

This makes two different kinds of challenge explicit.

- The least cost to enable escape is the minimum total nonnegative key price of a hitting set. Pay once for a key used in several places.
- The fewest granted keys that must fail to **prevent** escape is $\min_C |U\cap C|$, taking the empty minimum as infinity. Failures occur before the player chooses a route, with the surviving setting known.

At a fixed travel budget $t$, use $F_t(U)$ for success within that budget whenever it is monotone. This may give different cuts. An experiment for separating two mechanisms is to withhold a cut of one while retaining a route of the other. For exact comparison, every minimal winning set of each must win on the other. Monotonicity then covers all settings. The analogous test uses each side's maximal failed settings.

For two serial chambers whose exits and entries genuinely connect, take the union of their cut lists and remove strict supersets and duplicates. For alternative branches take all unions of one cut from each list, then minimize. These follow from conjunction and disjunction. A serial join with mismatched landings, history or shared budget needs more information than a Boolean.

## From any cut table to two tracks

Write $K=\{0,\ldots,m-1\}$, with $m\ge1$. Give each of $r\ge1$ successive walls a set $C_i$ of door labels. For a fixed setting, row $i$ offers $C_i\cap U$. The rows need not be minimal. Redundant rows can change travel. Taking the minimal cuts as rows implements any nonconstant monotone test.

Choose even integers $0=a_0<a_1<\dots<a_r$ and an odd $a_{r+1}=N>a_r$. Put $H=2m-1$. Draw alternating tracks as in the small puzzle with A of length $N$ and B of length $H$. Guard the horizontal connector at each A turn $a_i$. Allow passage in either direction exactly when B is at an even position $b_i=2j$ with $j\in C_i\cap U$. Both vertical edges abutting that connector remain available from their own sides. B's turns are always free. This extends the [two-level passages in Last Light](../puzzles/sacrifice.md#many-choices-inside-a-compulsory-passage).

### Exact score for any spacing

Set $b_0=0$, $b_{r+1}=H$, $g_i=a_{i+1}-a_i$. For a choice of allowed $b_1,\ldots,b_r$, let

$$
P(b)=\sum_{i=0}^r \max\{g_i,|b_{i+1}-b_i|\}.
$$

**Theorem 1.** The minimum beat count is $D(U)=\min_b P(b)$, with infinity if any row has no available label. Every finite score $P(b)$ is odd.

**Lower bound.** Record the first crossing of each marked connector. Their order is fixed by the first track. At those times the second track supplies an allowed label. Between any two recorded positions a beat changes each index by just one and a horizontal turn preserves its index. The greater displacement is compulsory. The starting and terminal positions are included in this argument. All summands except the last are even and the last is odd.

**Construction.** In each stage advance each follower toward its target index. The shorter distance needs an even number of extra beats since both endpoints have common parity. A can spend this surplus bouncing on the first vertical edge after its entry connector, without recrossing the connector. B can bounce on any incident edge. Both then reach the next required turn after exactly the greater distance. Cross A's connector while B stays at its turn. This realizes every chosen sequence. The proof also works if the final gap is one.

For fixed $U$, keep the best cost at each allowed label of the current row. Add the stated pairwise stage cost and take minima at the next row. This uses $O(rm^2)$ work and $O(m)$ working storage for the value. To trade off distinct keys and beats, keep pairs of key set and cost at each label. Discard a pair whenever a subset already reaches that same label no more expensively, because every suffix preserves that comparison. These lists can grow exponentially.

Making every gap at least $H$ makes the optimum equal to $N$ for every feasible setting. Thus **all** permission logic can be changed without varying the shortest common beat count among successful settings. The price is one marked A turn per cut, possibly exponentially many. Compression is a separate design question.

## A planar maze with the same score

Use coordinates $(x,z)$ in a rectangular tray $[-2,N+2]\times[-2,H+2]$. Start a puck center at $(0,0)$ and finish at $(N,H)$. Wall $i$ occupies the strip $|x-a_i|\le t$ from rim to rim except for through openings $|z-2j|<\rho$ for the allowed labels. Close disabled openings completely. One bar above the playing layer at each $z=2j$ could carry several shutters, operating the same label across the tray. Assume each bar can be set independently before play, with no hidden openings under or above a closed shutter.

Score a rectifiable center path by its length in the maximum norm. A straight change $(u,v)$ costs $\max(|u|,|v|)$. Equivalently measure total travel separately along $(x+z)/2$ and $(x-z)/2$ and add, by the identity $(|u+v|+|u-v|)/2=\max(|u|,|v|)$. This specifies a measurable coordinate score. It does not predict elapsed human time. The setup is related to [touring ordered geometric targets](https://www2.cs.arizona.edu/~alon/papers/parts.pdf) with a different metric and choice of ports.

With point openings at their centers and ideal walls of zero thickness, first passages through successive openings cost at least $P(b)$. Joining the chosen centers by straight segments attains it. The following result handles actual positive openings and avoids requiring exact passage through a point.

### The sharp parity correction

Let the puck radius be $\delta>0$ and wall half-thickness $t>0$. Require positive clearance and

$$
0<\rho<1,\qquad H(t+\delta)+\delta<\rho.
$$

Write $V_r=2r$ for even $r$ and $V_r=2r-1$ for odd $r$. Score the maze by the **least positive odd integer budget** admitting a route of length at most that budget. An impossible trial has infinite score. Using an attainable budget avoids assuming a shortest path exists in an open free space.

**Theorem 2.** If $V_r\rho\le2$, then for **every** setting the maze score equals the two-track beat optimum. For every larger $\rho<1$ with $V_r\rho>2$, there is a table and positive $t,\delta$ meeting the clearance condition for which the maze wins at least two beats earlier.

**Upper bound.** The polygonal route through the chosen opening centers has absolute slope at most $H$ on every segment because each gap is at least one. Within $t+\delta$ of a wall's central line, its height differs from the chosen opening center by at most $H(t+\delta)$. The clearance assumption gives room for the whole puck. Thus the ideal $P(b)$ cost is attainable. An empty row prohibits both games.

**Lower bound.** Take the first passages through $x=a_i$. Their heights are $b_i+e_i$ with $|e_i|<\rho$. Set $e_0=e_{r+1}=0$. For $\Delta_i=b_{i+1}-b_i$ put $s_i=\operatorname{sign}(\Delta_i)$ if $|\Delta_i|>g_i$ and $s_i=0$ otherwise. The stage cost $f_i(v)=\max(g_i,|v|)$ satisfies

$$
f_i(\Delta_i+h)\ \ge\ f_i(\Delta_i)+s_i h.
$$

This follows by keeping just the active constant or signed linear term. Apply it to $h=e_{i+1}-e_i$ and add. The route length is at least

$$
P(b)+\sum_{j=1}^{r}(s_{j-1}-s_j)e_j.
$$

The possible saving is bounded by the total variation of $s$ times $\rho$. Each of the $r$ differences contributes at most 2. Also $s_0,s_r\in\{0,1\}$ since the start is lowest and the finish highest. For odd $r$, attaining $2r$ would require alternating $+1,-1$ at every step and ending with $-1$. Integrality therefore saves another unit in the bound. The total saving is strictly less than 2 when $V_r\rho\le2$, including equality because the openings are strict. More generally, for unequal half-widths $\rho_j$ the same proof works if every allowed sequence satisfies $\sum_j|s_{j-1}-s_j|\rho_j\le2$ and the centerline path clears each wall. An odd budget below $D(U)$ is impossible.

**Sharpness.** Use $m=4$, $H=7$, gaps of 4 up to the last wall and a final gap of 3. Require the single heights $6,0,6,0,\ldots$ in succession. Every incoming leg costs 6. The last costs 7 for even $r$ and 3 for odd $r$. Choose $2/V_r<\eta<\rho$. Shift each high crossing down by $\eta$ and each low crossing up by $\eta$. The first leg saves $\eta$, each interior leg saves $2\eta$, and the last saves $\eta$ for even $r$ and zero for odd $r$. All the steep legs remain steep because $\eta<1$. The route saves $V_r\eta>2$. Select positive $t,\delta$ small enough that $H(t+\delta)+\delta<\rho-\eta$. This route still clears every wall. The failure thus occurs with finite thickness and a positive-radius puck.

For example with three walls the sharp limit is $\rho=2/5$. The required heights $6,0,6$ give 21 beats. With $\rho=0.45$, moving each crossing inward by 0.42 gives length 18.90 and wins on budget 19. A half-thickness and radius of 0.001 each satisfy the inequalities. These are abstract length units.

## A mechanical reading of the conditional turn

The track theorem also has a finite-width motion interpretation. This section specifies sufficient geometric conditions. A particular linkage, friction profile or part drawing still needs verification.

For a track of length $d$, put its vertical edges at horizontal coordinates $0,\ldots,d-1$, spanning ruler heights 0 and 1. Connector $k$ spans $[k-1,k]$ at height $k\bmod2$. End positions are single points. Use separate panels with a common height $y$. Let $p,q$ be A's and B's horizontal coordinates. Crossed slides can in principle register $(p,q)$ on a separate plate. The plate reads the two **horizontal** coordinates, with the common height maintained by the ruler.

Assume every reachable $(p,y)$ and $(q,y)$ is within $1/16$ in maximum norm of its respective track. Assume the registered pair differs from $(p,q)$ by at most another $1/16$ per axis. At every forbidden combination of guarded turn $a_i$ and even index $b$, exclude this closed rectangle in the **registered** plane

$$
[a_i-1/2-1/8,\ a_i-1/2+1/8]\ \times\
[b-1-1/4,\ b+1/4].
$$

Clip a turn to the track endpoint before enlarging its interval if desired. These are exclusions for the center of the reading pin, including its radius. A row of stops can share a control, or a preset mask can impose the whole setting.

1. Whenever $p=a_i-1/2$, A is too far horizontally from a vertical edge. It must be within $1/16$ in height of the lower turn. B is then in the neighborhood of exactly one lower position. An incident vertical edge belongs to that same lower position. The B interval, enlarged by both errors, lies inside the corresponding forbidden strip if that label is blocked. Thus the entire crossing is intercepted. A stop at just the middle of B's turn could be bypassed at either end.
2. Score only complete traversals between $y=1/3$ and $y=2/3$. Inside that band both followers stay near unique vertical edges. Below it, neighboring lower turns have disjoint horizontal neighborhoods. The corresponding fact holds above for upper turns. Partial excursions returning on the same side cannot switch to another position. Each complete traversal therefore changes both indices by one. Uniform continuity of a finite-duration path bounds the number of complete traversals. Pauses near a stop need no event count here, since touching or revisiting a mark has no memory effect. This follows the [dial strip argument](../tracks/dial_transfer.md#no-shortcuts-through-the-corners).
3. For sufficiency require that both panels admit the nominal centerline movements, including a sideways turn on one while the other follower rests. On vertical legs $p$ is an integer, separated by half a unit from a guard center. On a required A crossing, B can wait on the allowed lower turn, at least one unit away from any other lower interval before enlargement. The registration error fits inside these margins. Thus the constructive walk lifts if the rest of the mechanism permits those motions.

The two error sources and the centerline lift are separate obligations. A pair of guides might satisfy the outer bounds yet jam on the nominal path. Test reversals on both sides of each stop, simultaneous sideways motion, lost motion in the crossed slides, pin lift and whether disabled shutters leave a gap. The [lifting certificate](../background/lifting.md) explains why bounding every physical play and realizing a single optimal play suffice for an optimum. The maze and track constructions operate at the same score interface. They need not have the same hand motions, number of paths, observations or strategies.

## Two ways to translate a Breakwater board

**Preserve every individual deletion.** In [Breakwater](../puzzles/breakwater.md), index all posts by keys. Granting a key removes that post. Preserve the floor. Use one row for each inclusion-minimal set of posts that, left standing alone, traps the large puck. For disks these can be certified by [winding barriers](../puzzles/barrier_census.md#proving-a-barrier-survives-deletion). The same removal set opens the track exactly when it frees the original puck. A failed board leaves a minimal enclosing subset intact. Conversely such an intact subset suffices for failure. This preserves all weighted deletion optima and all choices of protected posts. It trades a two-dimensional enclosure for an ordered list of synchronization tests. Finding the full list can be expensive.

An equivalent certification method needs no census of physical trajectories. Supply a physical escape for each claimed minimal winning set and a blocking witness for every complement of a claimed minimal cut. Check that the two lists are dual on the finite key set. Every other setting then follows by monotonicity. Missing a minimal cut can allow a false positive despite a correct single resistance number.

**Preserve only the failure count.** In [Four dials](../puzzles/breakwater_family.md), the deletion threshold for a set $A$ of enabled sides is $n-\max(\{0\}\cup\{m_d\mid d\in A\})$. Build just four rows with $n$ distinct door labels per row, using disjoint banks of labels. On enabled row $d$ initially close the last $m_d$ doors, leaving disabled rows completely open. The fewest further single-key failures that shut the track is the smallest number of open doors on any row. This equals the original threshold for all sixteen side selections. The roles reverse. On the board the adversary frees the puck. On the tracks the adversary stops it. This compressed construction does not identify individual post failures.

## Where serial composition fails

**A compatible bend everywhere can still jam.** Suppose a body advances along $x\in[0,1]$ with a hidden signed deflection $z$. A housing permits precisely

$$
[0,2/3]\times[-1,-1/2]\quad\cup\quad[1/3,1]\times[1/2,1].
$$

Every location has at least one admissible shape. Nevertheless a continuous insertion from 0 to 1 is impossible. A follower in a lower slot would have to jump to a separate upper slot. A snap-through description that omits intermediate configurations would need independent dynamics and clearance evidence.

One sufficient repair applies when the allowed set is a finite union of compact convex pieces in the visible and hidden coordinates, and every fiber over a proposed polygonal route is path connected. On one straight segment the projected pieces cover its parameter interval by finitely many closed intervals. Subdivide at their endpoints. Each resulting subsegment lies in one projected piece. Choose lifts of both endpoints in that piece and interpolate. At joins pause the visible motion and connect the two landings inside the fiber. Handle prescribed initial and final hidden states the same way. This lifts the route with unchanged visible travel, provided such pauses and internal motions are allowed and free. It does not price strain energy or hidden work. Compare [Ferry's convex coverage](../puzzles/continuous_ferry.md) and [why replacement needs an interface](../background/replacement.md).

**One physical key can cross many cuts.** If every wall needs only the same single key, a thousand walls cost one key to open. Adding local minimum prices overcounts. Counting disjoint geometric walls as independent failure barriers also fails if a single movable linkage opens them together. The required disjointness is in **control labels**.

**Surviving faults is different from choosing blindly.** A row with two open doors survives either single closure if the player can see which one remains. If the player must commit to a single irreversible lane before learning of the closure, neither lane guarantees success. Use a [strategy model](../background/universal_limits.md) for that game. Likewise a moving shutter, a counter cleared upon retreat as in [Last Light](../puzzles/sacrifice.md), or a schedule that changes at a turn as in [Passing Bay](../boards/partial_actions.md) requires more state. The static cut test alone cannot justify dropping that history.

## Reproducible finite checks

I checked the score formula against an independent shortest-path search with explicit left and right ends of each connector. Use states $(p,q,y)$ with integer columns $0\le p<N$, $0\le q<H$ and $y=0,1$. A vertical move changes $y$ at cost one. At fixed $y$, either column $x$ can independently change to $x-1$ when $x\bmod2=y$ and to $x+1$ otherwise, provided the new column is in bounds. This costs zero. For an A turn inspect the larger of its two columns to identify the connector. At a guarded turn the B label is $\lceil q/2\rceil$ because $y=0$. Search from $(0,0,0)$ to $(N-1,H-1,1)$, relaxing zero-cost neighbors before advancing to the next cost.

For each gap pattern below, take $m=1,\ldots,5$ and every triple of subsets of the $m$ labels, including empty subsets. Compare that search to direct enumeration of the selected heights in $P(b)$.

| Gaps | Tables | Solvable | Solvable with cost above $N$ | Largest finite optimum |
|---|---:|---:|---:|---:|
| 2, 2, 2, 1 | 37,448 | 33,537 | 32,878 | 27 |
| 4, 4, 4, 3 | 37,448 | 33,537 | 12,351 | 29 |
| 6, 4, 8, 5 | 37,448 | 33,537 | 4,340 | 33 |

All 112,344 comparisons agreed. The checks ran in memory. They exercise the discrete connector semantics. The width theorem and mechanical margins above are analytical, with no fabricated sample or measured tolerances claimed.
