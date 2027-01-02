# Crossbar 78 · what a reversal saves

[Crossbar 78](crossbar.md) has four independent sliders with settings 0 through 4. The state lists \(H_0,H_1,V_0,V_1\) in that order. Go from **1430 to 2121**. The unique shortest walk takes 78 single-slider unit moves. How much travel can a player save by stopping between marks, turning back early or moving several sliders together?

Take one setting interval as the length unit. At a crossing, each forbidden digit pair \((i,j)\) excludes exactly

\[
|H-i|<\alpha \quad\text{and}\quad |V-j|<\alpha .
\]

Touching a boundary is legal. Each slider stays in its closed range. Charge the total variation of every slider, summed over all sliders. Simultaneous moves still contribute the distance each part travels. Under these assumptions the exact optimum is

\[
D(\alpha)=
\begin{cases}
6 & 0<\alpha\le 1/2,\\
8+70\alpha & 1/2<\alpha\le 1.
\end{cases}
\]

At \(\alpha=3/4\) the player needs **60.5** units. Just above half width the cost approaches 43. At exactly half width an entirely different route costs six. The jump matters when a physical mechanism can touch a boundary.

## The short route at half width

Every digit differs between the two endpoints. First move each slider half a unit toward its goal. During this stage each slider can activate only its starting digit. At a half-integer it activates no digit at all. With all sliders parked there, move each in turn to the half-integer immediately before its destination, keeping the others parked. Finally move each the remaining half unit. Only destination digits can activate in the last stage. Every move is monotone toward its destination, so the endpoint Manhattan bound is attained. This works for every \(0<\alpha\le 1/2\) and survives any deletion of a crossing.

## An exact reduction for wider bumps

The following argument applies to any finite number of independent sliders on integer ranges with the same exclusion rule and integer endpoints. Put

\[
\delta=1-\alpha,\qquad c=2\alpha-1>0.
\]

An active digit at position \(x\) is an integer \(i\) in range with \(|x-i|<\alpha\). Only \(i\) is active on its closed interval \([i-\delta,i+\delta]\), clipped to the slider's range. Call this the slab of \(i\). Between adjacent slabs is an open band of length \(c\) where both neighboring digits are active. A pose is legal exactly when every combination of its active digits gives a legal integer state.

**Record a walk.** Remember each slider's most recently visited slab. Record an event when it enters a different one. Leaving a slab and returning to it without reaching another records nothing. Every event crosses a whole band and consumes at least \(c\) travel, so a finite-length path has finitely many events. Between events every remembered digit is active.

If several sliders arrive at once, just before that instant each arriving slider is in its final open band. Both its old and new digits are then active. All combinations of those choices with the other remembered digits are legal. Order the simultaneous arrivals arbitrarily. This gives a walk of legal single-slider unit moves even for an original motion involving several hands.

**Price a walk.** Let \(N\) be its event count. For each slider read only its own sequence of signs. Charge one point for its first sign, if present, and one for each sign equal to the previous sign on that slider. Write \(J\) for the total points. For example, \(++-+\) contributes two. The least summed travel realizing this walk is

\[
cN+2\delta J.
\]

To prove the lower bound, each band traversal costs \(c\). Every used slider starts and ends at integer centers, costing an additional \(\delta\) on departure and \(\delta\) on final arrival. Between successive events on that slider, continuing in the same direction requires crossing a slab from side to side, another \(2\delta\). Reversing may use the very boundary just reached. Clipping at a range endpoint never removes a required straight crossing because the slider must reverse there. Excursions that record no event cannot reduce these costs.

To attain equality, leave each slider parked at the boundary where it entered its current slab. When its next event is due, cross the slab only if needed, then cross the open band to the boundary of the next slab. All other sliders remain in their remembered slabs. Legality follows from the two valid ends of that unit edge. Return all sliders to their final centers inside their final slabs. Thus sequential motion attains the continuous optimum, even though the lower bound allows simultaneous motion.

## How to verify the numbers

Expand each legal integer vertex by the last sign of each slider, initially unset. A unit edge changes only the moving slider's sign. It costs one event and either zero or one point under the rule above. Accept any final signs at the goal. Ordinary breadth-first search minimizes \(N\). A deque search with zero-cost edges pushed to the front and unit-cost edges to the back minimizes \(J\). In this example the minima coincide on a common walk in each row. For a reproducible check, minimize \(J\) among walks attaining minimum \(N\) by propagating point costs in increasing distance along shortest-path edges, then compare to unrestricted minimum \(J\).

| Crossing removed | Minimum \(N\) | Minimum \(J\) | Minimum \(J\) at minimum \(N\) | Travel for \(1/2<\alpha\le1\) |
|---|---:|---:|---:|---:|
| None | 78 | 43 | 43 | \(8+70\alpha\) |
| \(H_0,V_0\) | 8 | 7 | 7 | \(6+2\alpha\) |
| \(H_0,V_1\) | 10 | 8 | 8 | \(6+4\alpha\) |
| \(H_1,V_0\) | 6 | 6 | 6 | \(6\) |
| \(H_1,V_1\) | 10 | 8 | 8 | \(6+4\alpha\) |

The intact witness gives point counts \(7,15,9,12\) in slider order. A separate weighted grid check using integer marks and the in-range boundaries \(i\pm\alpha\) gave intact distances \(6,43.7,164/3,60.5,71,78\) at \(\alpha=1/2,51/100,2/3,3/4,9/10,1\), respectively. The sign argument covers the whole interval.

For another board the two minima might require different walks. In that case minimize the weighted sum on the expanded graph. Repeated expanded states can be removed without increasing cost. There are finitely many simple paths, so the optimum on the wider-bump interval is the lower envelope of finitely many affine functions. This gives a way to search for boards whose preferred route changes with bump width.

## Four ways to count a move

The intact integer complex contains 139 vertices, 178 unit edges and 40 unit squares. There are no higher-dimensional cells. All vertices are connected. For two proposed integer stops, the **box test** checks every integer tuple in the closed coordinate box they span. A permitted box allows those sliders to be moved in any order within that box. It is a conservative rule for counting multi-slider commands.

| One command | Distance | Shortest stop sequences | Distance after deleting each crossing in table order |
|---|---:|---:|---|
| One slider, one tick | 78 | 1 | 8, 10, 6, 10 |
| Each slider at most one tick, box test | 78 | 124,416 | 6, 9, 4, 9 |
| One slider, any distance through legal marks | 57 | 8 | 6, 9, 5, 8 |
| Any distance, box test | 57 | 65,536 | 5, 9, 3, 8 |

These are exhaustive graph results. Enumerate all \(5^4\) tuples, keep the valid ones, test every distinct pair under each command rule and run breadth-first search from each valid vertex. Sum counts over predecessors one level nearer the source. Under each of the four rules the intact graph has the same sole unordered diameter pair, 1430 and 2121. Deletion columns keep those endpoints fixed. A count distinguishes sequences of integer stops only. The uniqueness of the 78-step walk says nothing about uniqueness of timing or continuous trajectories.

These results assume exact exclusion rectangles, rigid guides and free contact. The half-width passage in particular has zero margin at equality. Clearance, play, friction and fabrication error require separate measurements.
