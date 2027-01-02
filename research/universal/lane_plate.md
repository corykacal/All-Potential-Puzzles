# One shared plate for every finite reversible move system

A plate slides in two directions. Follow a loop with it and several displays change together. Turn around anywhere, drag the displays directly or try to move between loops. Can that change a display in a way the rules forbid?

**Realization theorem.** Each of finitely many displays has finite readings. Each command gives a partial injection on each set. A command acts on the tuple when every component is defined. Its reverse applies the inverse partial injections. A single plate and **one connected follower per display** suffice in three dimensions. All bodies have fixed orientation and rectangular planar translation guides. Contacts are between the plate and each follower.

* Every legal signed word lifts between canonical seats, with a common plate motion independent of the input values. Every continuous play between seats decodes to a legal signed word. The decoder uses the plate alone. This includes pauses, halfway reversals and simultaneous motions.
* Minimum travel on a specified part of the horizontal stroke is exactly proportional to shortest word length. With sufficiently small clearance the optimum raw travel also determines that length.
* The subdivided transition graph is a homotopy retract of the configuration space. Additional loops in the clearance regions are possible. The [exact contact variant](exact_rods.md) rules out those loops at nominal dimensions and classifies paths at every metered budget.

We assume ideal rectangular guides, arbitrary joint manipulation and a readout at seats. Forces, automatic following, assembly, printability and physical trials are open. We use the sup norm throughout.

## An example worth trying

Two displays each read 1, 2 or 3. The first command cycles the first display forward. The second cycles the second display forward **only when the first reads 3**. Start at $(1,1)$ and finish at $(1,2)$. Wind the first backward once, use the second, then restore the first. Any solution must reach 3, change the second and return. With the dimensions below the minimum metered travel is 228.

Run `python -B lab/lane_plate.py` to recover the strokes `1 0 2 3 0 1` directly from the relative tracks, plus a blocking field for displacement $(20,96,4)$ on the first display. The [compiler](../../lab/lane_plate.py) returns the track list and computes individual contact fields on demand. The [tests](../../lab/test_lane_plate.py) recover all 209 partial injections on four slots and reject the other 416 tables. For 96 sample displacements an independent rational linear feasibility test checks that each constructed ray stays clear of every intended segment. These checks concern the [two-sided clearance guarantee](relative_rods.md), with no attempt to build its full grid.

## Drawing the tracks

Number each display's values from 1 and let $n$ be the largest alphabet size. Number the $k\ge1$ commands from zero. Put
$$S=12(n+1),\quad L=12n+4,\quad \delta=1/8.$$
The plate translates by $(x,y,0)$ with $-1\le x\le L+1$ and $-1\le y\le(2k-1)S+1$. Each follower translates by $(0,p,-z)$ with $p,z\in[-1,4n+1]$. A seat has $x=y=0$ and each follower at $p=0,z=4i$ for its reading $i$.

The [two-solid construction](relative_rods.md) imposes the following tracks in **relative coordinates** $(x,y-p,z)$. Draw a separate track set for each follower. Exact tracks have positive clearance. All feasible displacements must be within $\delta$ of the tracks. These are the only two requirements on the contacts.

1. Draw a left spine at $x=0$, spanning $[0,(2k-1)S]$ in the second coordinate at every height $4i$.
2. For a command $a$ and each allowed $i\mapsto j$ draw a strand at nominal plate lane $y=2aS$. Begin with $(p,z)=(0,4i)$ for two horizontal units. Over three successive intervals of length $4n$ linearly change $p$ to $4i$, then $z$ to $4j$, then $p$ back to zero. Keep $z=4j,p=0$ for the last two units. Only one coordinate changes on each interval.
3. At $x=L$, height $4j$, draw a connector from $2aS$ to $(2a+1)S$. Include the straight return strand with $p=0,z=4j$ at $y=(2a+1)S$ over the full stroke. Omit all other right connectors and return strands.

The plate follows a rectangle for each letter. Select its first lane on the spine, traverse the active strands, change to the other lane on the connector, traverse the returns and go home on the spine. Invert this path for the negative letter. While traversing a connector or spine each follower holds its reading with $p=0$. Thus any legal word lifts simultaneously. On a missing component transition no joint crossing is promised.

## Why unplanned motion cannot cheat

Read the plate on $1\le x\le L-1$. Here no connector is close enough. A strand nominally at $y=bS$ requires
$$bS-4n-1-\delta\le y\le bS+4n+1+\delta.$$
These bands are disjoint. Thus the plate alone specifies one common lane. Within a lane the $(p,z)$ strand profiles are 1-Lipschitz in $x$. Any displacement near a strand differs by less than $2\delta$ in its last two coordinates from that strand at the actual $x$. At equal $x$ the strands separate by at least four. In the first stage their starting heights differ, in the middle their offsets differ, and in the last their target heights differ by injectivity. Return strands are straight. Consequently the strand index cannot change continuously inside the band.

For $x\le1$ each height is within $\delta$ of a unique $4i$ because the first two units are straight. For $x\ge L-1$ each is within $\delta$ of a unique $4j$ in the output. Each right connector belongs to just one command, since the interval from $2aS$ to $(2a+1)S$ expanded by $4n+1+\delta$ at either end remains disjoint from its neighbors. The endpoint labels agree with those on the strands.

Count alternating visits to $x\le1$ and $x\ge L-1$, starting on the left. Take the last departure before each first arrival. There are finitely many complete traversals on a compact time interval by uniform continuity. Arbitrary excursions returning to the same side preserve its labels. Indeed the input tuple is locally constant everywhere on $x<L-1$ and the pair of command and output tuple is locally constant on $x>1$.

Two successive full strokes from the left use lanes of the same command. Active then return gives the forward map. Return then active gives its inverse. Two equal lanes give identity. Drop such bounces. Concatenation yields the decoder. A noninjective active lane would allow returning to the wrong input.

## Cost and topology

Meter total variation of $x$ clipped to $[1,L-1]$. Every decoded letter costs at least $2(L-2)$ and its canonical realization attains that. For raw horizontal variation $V$, let $d$ be the shortest word length to a reachable seated goal. Repeat the threshold argument with any $0<\eta\le1$, using $\delta=\eta/8$ and clipping to $[\eta,L-\eta]$. Then
$$2(L-2\eta)d\le\inf V\le 2Ld.$$
If there are $P$ tuple states, choose $2P\eta<L$. Since $d<P$, we recover $d=\lceil\inf V/(2L)\rceil$. Even the shortest word length can therefore be read from a raw optimum with no assumption that the optimum is attained.

Make a graph with one vertex per tuple on the left, one per command and output tuple in its image on the right. Use one edge per active and return stroke, retaining parallel edges. Project each mechanical configuration onto the corresponding edge at fractional progress given by rescaling the clipped coordinate to $[0,1]$. In the two end regions use the vertex labels. The agreement of labels makes the projection continuous even where the edge ceases to be determined. Map the graph back by taking canonical left seats and right seats at the return end of each connector, then lifting edges by their prescribed paths. The composite on the graph only changes the edge timings with pauses at vertices. Linear interpolation of each timing to the identity gives a homotopy fixing vertices. In particular loops distinct in the graph stay distinct after lifting.

## Formal boundary

[LaneDecoder.lean](../../proofs/LaneDecoder.lean) starts with the two branch relations after extracting strokes. It proves that erasing equal-branch pairs is sound exactly when an output has at most one source (`sound_iff`). It gives a bijection between shortest stroke lists and shortest signed words (`shortest_iff` and `decode_encode`). It treats different follower state types under one control word, including simultaneous nonnegative integer budgets on strokes (`common_budgets`). The scaled integer interval test `threshold_iff` proves the sharp condition $2\eta d<L$ for recovery from the stated bounds alone.

The physical argument here also uses forward uniqueness to keep the strands apart. Continuous path extraction, contact geometry, the homotopy and statements about real infima are outside this Lean proof. The bijection counts stroke lists. Uncountably many hand trajectories can share one list.

## Scope and precedents

This covers every finite reversible labelled graph if each edge can have its own command name. With prescribed names it covers systems of partial bijections. A single display for all states suffices. Using several displays can avoid listing an exponential product. For instance $r$ binary displays with individually selectable flips give a hypercube using $r+1$ moving bodies and $O(r^2)$ track segments. The number of contact fields can be much larger.

Apply this to the [two permutations reading any periodic table](../words/power_period.md). Use one follower for each tracked letter, initially at its own index. A common rectangular path for each generator realizes both permutations and their inverses. A query of index $i$ uses $8(6i+3)$ rectangles and restores every auxiliary letter. The theorem preserves shortest words in the elementary generators. It does not oblige a player to use the programmed query or make that query shortest.

The [drum construction](../puzzles/mask_bank.md) realizes two permutations by moving the same captive counters on a common row. Here the displays run in their own guides and can have distinct command tables, including disabled commands.

[King](https://arxiv.org/abs/math/9811138) and [Kapovich and Millson](https://arxiv.org/abs/math/9803150) prove broader universality results for linkage configuration spaces. [Ghrist](https://www2.math.upenn.edu/~ghrist/preprints/singaporetutorial.pdf) discusses braids in coordinated motion. Our question concerns a shared controller, connected contact bodies, planar translation per body, positive margins and shortest words under arbitrary continuous manipulation. Compare the [settled tilt model](../tilt/tilt_router.md) where counters share one maze. No historical priority claim is made.
