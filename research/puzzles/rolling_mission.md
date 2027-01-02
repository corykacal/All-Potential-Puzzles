# Four forks and a rolling die

Roll a die down four forks. Cross each lower lane forward at least once and finish with the die facing exactly as it started. You can back up. The lanes have equal lengths.

Arrange the four tiles as **X X R Q** and the minimum is **48 rolls**. Move one X past R and the minimum becomes **80 rolls**. The extra 32 rolls are compulsory even if you can see the entire board. The die carries the effect of each choice into the next fork.

The same tile design gives a second game. Two six-fork boards have 16 shortest solutions each. Every three recorded lane choices have the same joint counts. On one board you can transform any solution into any other by rewriting three consecutive choices at a time. On the other, half the solutions are out of reach.

## Draw the track

Use a six-sided die with distinguishable faces, squared paper and four counters. The grid pitch equals the edge of the die. Mark the initial top and east labels on a scrap of paper. A move tips the die over one bottom edge onto an adjacent square along a drawn link. No sliding, lifting or spinning. Every link works both ways.

At each fork start at $(0,0)$ in local coordinates. Draw the **upper** lane by joining successive cell centers according to **NNEEEESS**. Draw just one lower lane from the table. E means east, N north and S south. Both lanes finish at $(4,0)$. Only drawn links count, including where two unused sides of adjacent squares touch.

| Lower lane | Draw these eight links | Effect on the labels facing east, north and up |
|---|---|---|
| X | SEESEENN | $(x,-y,-z)$ |
| Y | SESEENEN | $(-x,y,-z)$ |
| Z | SEESENNE | $(-x,-y,z)$ |
| R | SESENEEN | $(z,x,y)$ |
| Q | SESENENE | $(y,z,x)$ |

Here $-x$ means the face opposite $x$. The upper lane preserves all six labels. To verify the table, one east roll takes $(x,y,z)$ to $(z,y,-x)$ and one north roll gives $(x,z,-y)$. Use the inverse for south. The letters X, Y and Z describe half turns around the three axes. R and Q are inverse third turns about a body diagonal.

For the first game put **four east links after every fork**, including the last. The next fork starts at the far end of this connector. The board uses 33 columns and five rows. Place one counter beside each fork. Take its counter after crossing the lower lane all the way from the left junction to the right. Crossing backward gives no credit. A partial excursion from either end earns nothing. Finish at the far right with all four counters and both original face labels in place.

Here is one X fork with its connector. Each dot represents the center of a die-sized cell.

~~~text
·──·──·──·──·
│           │
·           ·
│           │
·           ·──·──·──·──·
│           │
·──·──·     ·
      │     │
      ·──·──·
~~~

### Why swapping two tiles costs 32 rolls

A direct trip costs $4(8+4)=48$. Taking every lower lane on XXRQ restores orientation because $X^2=RQ=I$ in travel order. On XRXQ it fails. Conjugating X by R makes a half turn about a different axis. Their product is the third half turn.

An exact **80-roll solution** on XRXQ is to use the following pattern at each X. Go forward on the lower lane, backward on the upper, then forward on the lower again. Each X now contributes the identity. Cross R and Q once on their lower lanes. Traverse each connector once.

For the lower bound discard partial lane excursions. They retrace, restore the die and earn nothing. Each complete traversal of a connector preserves orientation. Each fork must be crossed forward once more than backward, so extra lane crossings come in pairs, costing 16 rolls per pair.

Suppose only one extra pair occurs. Only one fork can be repeated. Its three crossings are consecutive after ignoring connector travel, since visiting another fork and returning would require repeating that fork too. Every other fork must use its lower lane.

* Repeating an X can leave its net effect X or identity. With both X effects present the original failure remains. With only one, a single unmatched half turn remains.
* Repeating R gives a power of R. Ignore signs in the face table. The two X tiles now do nothing, so restoration requires that power to cancel Q. It must equal R, giving the original failure. Repeating Q works the same way.

Thus at least two extra pairs are necessary. The order also matters without counters. Among direct trips on XRXQ the restored words are exactly **0000, 1010 and 0101**, with 1 denoting the lower lane. An additive score in any abelian group with one contribution per local choice cannot have just those three pass at a fixed target. The two disjoint changes from 0000 each preserve such a score, so applying both would also accept 1111.

**Arbitrarily large penalty.** In both lanes replace the second E with $1+4q$ copies of E for integer $q\ge0$. The extra straight rolls preserve orientation. The upper lane stays strictly above the center line between its endpoints. The lower lane stays on or below it. With $L=8+4q$ the two minima become $4(L+4)$ and $4(L+4)+4L$.

## A second game with records that conceal the difference

Use only X, Y and Z forks. Shorten each connector to **two east rolls**, including the final connector. Put away the counters. Match the orientation of the all-upper trip in the fewest rolls. For an even number of forks that is the initial orientation. With $n$ forks the minimum is $10n$ because the all-upper trip achieves the geometric lower bound. At this length each fork is crossed exactly once.

Record each solution as a row of coins, tails for upper and heads for lower. A turn changes any subset of coins in a window of at most $w$ consecutive positions. The new row must still represent a shortest solution. This is a game of editing complete routes between plays.

| Board | Shortest rolls | Solutions | Groups at width 2 | Groups at width 3 | Groups at width 4 |
|---|---:|---:|---:|---:|---:|
| XXYYZZ | 60 | 16 | 2 | 2 | 1 |
| XYZXYZ | 60 | 16 | 16 | 1 | 1 |

**Try reaching 101010 from 000000.** On XYZXYZ, width three allows the sequence 000000 → 111000 → 100100 → 101010. On XXYYZZ it is impossible at width three. At width four use 000000 → 011010 → 101010.

### The exact window law

The three half turns commute. Each squares to the identity and $XY=Z$. The two-roll connector is Y, the same in the reference trip. Thus a direct route wins exactly when the lower counts on X, Y and Z all have the **same parity**. Write $v_X=(1,0)$, $v_Y=(0,1)$ and $v_Z=(1,1)$ over the two-element field. A word $b$ wins if $\sum_i b_i v_i=0$, using the axis of each fork for $v_i$.

Divide the board into maximal constant runs. For any $w\ge2$ the number of connected groups of winning words is

$$
2^{\#\{\text{runs strictly between the first and last of length at least }w-1\}}.
$$

**Proof.** Every legal change adds a zero-sum word supported in a window. Process positions from left to right. At position $i$ a change ending there with bit 1 exists exactly when $v_i$ lies in the span of the preceding at most $w-1$ vectors. Choose one such change whenever possible. Their distinct last bits make them independent. They generate every window change by canceling its rightmost bit and repeating. The remaining support still fits in the window ending at the new rightmost bit.

The first position fails the span test. For a board with at least two axes, the first change of axis also fails. After that, failure occurs precisely upon leaving a run of at least $w-1$ letters, since any two distinct vectors span both dimensions. If $m$ internal runs are that long, there are $n-2-m$ independent changes and $n-2$ independent winning bits. Each group has $2^{n-2-m}$ members. A single-axis board instead has $n-1$ independent changes and $n-1$ winning bits, also giving the formula.

For $r\ge2$, compare $X^rY^rZ^r$ and $(XYZ)^r$. The grouped board first becomes connected at width **$r+2$**. The interleaved board is completely frozen at width two and becomes connected at **three**. At width three its only nonempty changes are consecutive triples. They form a basis, so its graph is a cube of dimension $3r-2$. The sample three-turn solution above uses three different basis changes and is shortest.

### Exactly when the counts reveal the layout

Suppose each axis occurs $r$ times. Keep separate histograms of the joint upper or lower choices at named forks over all shortest successes. Each arrival time is fixed. The observer gets no direction strings, intermediate orientations, linked records across histograms or access to the drawing. These limits matter on a paper board where the printed paths are visible.

Fix any $k\le2r-1$ positions and their values. The remaining positions include at least two axes. They span both dimensions, so exactly $2^{3r-k-2}$ completions work, independent of the layout and the chosen bits. At **$k=2r$**, some patterns are absent precisely when the remaining $r$ positions all share one axis. The complements of the deficient histograms recover the three axis classes up to renaming. This is sharp for distinguishing different partitions.

As in [The Fifth Question](../observation/active_probe.md), deliberately choosing a play changes the experiment. To distinguish the two six-fork boards behind a screen, ask a keeper to play **110000** and report only whether the die finished restored. Two X half turns cancel on XXYYZZ. X followed by Y leaves a Z half turn on XYZXYZ.

## How much can one fork program?

The common eight-roll footprint supports **every possible even cube orientation** as its lower lane. In addition to the five choices above, use these seven. Each stays within columns 0 through 4 and rows 0 through −2.

| Lane | Route | Result |
|---|---|---|
| I | SSEEEENN | $(x,y,z)$ |
| A | SSEEENEN | $(y,-z,-x)$ |
| B | SSEENENE | $(-z,x,-y)$ |
| C | SSENEEEN | $(-y,-z,x)$ |
| D | SESEENNE | $(-z,-x,y)$ |
| F | SESENNEE | $(z,-x,-y)$ |
| G | SSENENEE | $(-y,z,-x)$ |

There are 24 orientations, six choices of top face and four adjacent east faces. A quarter roll induces a four-cycle on the four unoriented body diagonals. Its permutation is odd. Exactly half the orientations are even by pairing each with an extra east roll. The tables give 12 distinct even results, exhausting the possibilities. This action on diagonals is faithful. A rotation fixing each diagonal line acts by signs on their unit vectors. The pairwise dot products are nonzero, so all signs agree, and overall negation reverses orientation. Thus the available group is the alternating group $A_4$.

**Eight is minimal for this displacement.** To go four cells east takes an even number of rolls. Four straight rolls preserve orientation. At six rolls a route using only east and west also preserves it. Otherwise there are four east rolls with a north and a south inserted. The original north face turns vertical at the first north or south step. To restore it facing north, the number of intervening east rolls must be zero or four. Both choices give the identity. No six-roll path produces Y, which fixes north and reverses east and up.

With four-roll connectors, any ordered list of these tiles therefore asks a concrete question about a noncommuting product. Choose which operations to perform, in place and in order, to reach a desired even orientation. The stamped game shows what happens when unlimited reversible motion is allowed beyond this shortest layer.

## Motion, evidence and limits

In the ideal motion model each link tips about one fixed bottom edge. During a tip the only choices are to continue, pause or reverse. A full roll costs $\pi/2$ in total absolute tip angle. A partial reversal adds positive cost when it retraces a nonzero angle. Hence the roll minima translate directly into angular lengths. For the second game the shortest continuous plays form one contractible component per winning word. Within a word, progress is a continuous nondecreasing scalar with fixed endpoints, so interpolation straightens timing. Different shortest words separate at a fork, with the midpoint of the chosen lane a positive distance from the other lane. This separates them in the uniform topology. Coin edits connect different components by a separate rule.

The [motion atlas](../spaces/face_atlas.md) prescribes pairwise missions. Here a station also carries a frame, so concatenation depends on the previous route. The [visible length theorem](../spaces/face_length.md) uses variations of independent controls. The tip cost above follows from a one-dimensional track per move. The [hidden boards](../spaces/face_twin_census.md) compare timing histograms, and [gate rerouting](../spaces/face_reroute.md) uses adjacent swaps. Here the observable is a named lane choice and the edit is a consecutive window. [Four Corners](../background/physics.md#four-corners-a-rolling-puzzle-with-a-twelve-step-solution) has one loop generator. This board can compare different orders of two generators.

The [simultaneous realization theorem](../universal/universal_realization.md) assigns resources to graph routes. For a faithful graph of the stamped game, include the frame and collected counters at each junction. Projecting to the printed junctions alone would incorrectly certify that the direct 48-roll trip meets every requirement on both layouts. Counters update in one direction. When applying the undirected theorem, treat the stamp requirement as a separate mission filter on the reversible rolling graph.

[Buchin and colleagues](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2007-On_Rolling_Cube_Puzzles.pdf) analyze rolling-cube puzzles, and [Tuggle, Murphy and Lorch](https://www.torontomu.ca/content/dam/canadian-conference-computational-geometry-2022/papers/CCCG2022_paper_14.pdf) study shortest paths with a prescribed top label on an unobstructed board. [Bonsma](https://arxiv.org/abs/1009.3217) studies shortest-path reconfiguration by single-vertex changes. Related work on linear words includes [Kiely and colleagues on generator spans](https://authors.library.caltech.edu/records/b1pat-qd236). The tile library and games here are design proposals without a claim of historical priority.

**Reproduction.** Run `python -B lab/test_rolling_mission.py -v` from the project root. The [six tests](../../lab/test_rolling_mission.py) track six face labels by permutation. They enumerate 40 simple eight-roll lower lanes with no west steps in the stated strip, all shorter simple possibilities without the strip restriction, and every axis board of lengths one through seven. They search the explicit graph of winning words at each window width and check all named histograms through the threshold on balanced three- and six-fork boards and the two nine-fork examples. A separate single-roll breadth-first search tracks coordinates, orientation, collected counters and whether a lower passage began at the left. It verifies all 12 arrangements of XXRQ at $q=0,1,3$, allowing retreats and partial reversals. All tests passed. No physical tolerances, captive guide or human trials have been verified.
