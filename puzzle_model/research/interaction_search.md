# Interaction search for three synchronized tracks

## Main finding

One physical route can support four different missions. In the abstract system below, adding the two extra requirements together costs 26 more beats than adding their separate penalties. A beat is one shared unit change in height. Turning a track in place, reading a signal and remembering a checkpoint cost zero beats.

| Mission | Shortest beats | Number of shortest walks |
| --- | ---: | ---: |
| Escape | 57 | 6 |
| Escape with the crossing word cleared | 75 | 1 |
| Visit the optical checkpoint and escape | 91 | 512 |
| Visit the checkpoint and clear the word before escape | **135** | **2,304** |

Every one of the 512 shortest checkpoint walks would fool a one-bit parity check. All 512 leave a word that still needs to be untangled. Solving the two tasks independently would predict $75+91-57=109$. Their joint minimum is 135.

These are finite mathematical results for the specified rules. The counts refer to ordered walks of local index tuples. They exclude different ways of spending time or turning at the same tuple. They do not measure perceived difficulty, fabrication accuracy or historical novelty. The study used in-memory enumeration. The following specification and checks are sufficient to repeat it without the original search program.

## Track scores and event graph

Each row lists radial heights at the start, turns and finish. Expand every adjacent pair by unit steps, including a turn only once. Number vertices and edges from zero. Local edge $k$ joins vertices $k$ and $k+1$. A track can move either way.

| Track | Heights at endpoints and turns | Expanded height sequence | Heading of each straight run in 24ths of a turn |
| --- | --- | --- | --- |
| A | 0,4,1,4,1,4,3,5 | `01234321234321234345` | 0,3,6,9,13,15,19 |
| B | 0,3,2,3,2,3,2,5 | `012323232345` | 0,4,6,9,11,13,16 |
| C | 0,3,1,4,1,3,1,5 | `01232123432123212345` | 0,3,6,9,12,15,18 |

For expanded paths $P_i$, a state $u=(i_A,i_B,i_C)$ has equal $P_i[i_i]$ on all three tracks. Start at $(0,0,0)$ and stop on first arrival at $(19,11,19)$. To enumerate neighbors at common height $h$, choose $s\in\{-1,+1\}$ and take the Cartesian product of the three sets

$$
\{j\in\{i_k-1,i_k+1\}: 0\le j<|P_k|,\ P_k[j]=h+s\}.
$$

Keep only states reachable from the start. Before making the exit absorbing, there are 265 vertices and 303 undirected edges. The degree histogram is 2 leaves, 224 vertices of degree two and 39 of degree four. A shortest walk may revisit a tuple when the mission remembers history.

## Optical observation as a predicate

At a local vertex inside a straight run, the allowed heading is the run heading. At a turning vertex, allow the entire closed interval between its incident headings. At each endpoint use its only heading. For headings $(a,b,c)$, the indicated phase is $((b-a)\bmod24,(c-a)\bmod24)$. A checkpoint can be recorded if the phase occurs during the walk, even if no new beat is taken at that instant.

For integer phases, enumeration over integer headings is exact in this ideal model. Fix the relative offsets and wrap choices. Admissible values of $a$ form an intersection of three closed intervals with integer endpoints. Any nonempty such intersection contains an integer. An occurrence in the interior of a radial edge is also available at its incident vertices.

Phase $(7,17)$ occurs at just one state, $t=(11,9,3)$ at height 3 with headings $(9,16,2)$. The distances from start to $t$ and from $t$ to exit are 49 and 42. Phase $(7,16)$ is another way to observe the same state. The phase detector and its physical tolerances are separate from the event calculation.

## History as a word with inverse crossings

Assign two bits to different tracks, each zero at its start and finish. For the main example use

$$
x=[7\le i_C\le9],\qquad
y=[5\le i_A\le7\ \lor\ 10\le i_A\le13].
$$

The changes occur on local edges 6 and 9 of C and 4, 7, 9 and 13 of A. Define a band's number as the lower height on its edge. Changes of $x$ lie in band 2. Changes of $y$ lie in bands 1 and 3. No beat changes both bits.

A rise of $x$ writes `a` and a fall writes `A`. A rise of $y$ writes `b` and a fall writes `B`. Hold both steady to write nothing. Delete adjacent inverse pairs `aA`, `Aa`, `bB` or `Bb` until none remain. One can check this online with a stack by popping if the new letter inverts the top, pushing otherwise. A cleared word reduces to the empty word. The counts of each letter and its inverse balance automatically on every escape, since both bits return to zero. For instance `abAB` balances but cannot cancel.

This rule uses the order of crossings, as in [Jeff Erickson's treatment of crossing sequences in the punctured plane](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/03-homotopy-testing.html). The model records a word. It does not assert that the printed mechanism contains a literal rope or a three-dimensional knot.

## Exact reduction to square winding

Ignore silent steps. The pair of bits walks along the edges of a square from $(0,0)$ to itself. Adjacent inverse letters are exactly immediate backtracks. Define the signed edge weight and total winding by

$$
w(u,v)=(1-y(u))(x(v)-x(u)),\qquad W=\sum_{u\to v} w(u,v).
$$

Each backtrack contributes zero. Once a nonempty closed walk on this square has no backtracks, every step must continue in the same direction around the square. The walk consists of one or more full laps and each lap contributes $+1$ or $-1$ to $W$. Thus **cleared word if and only if $W=0$**. A length-$n$ escape satisfies $4|W|\le n$. The equivalence uses both the two-bit square and disjoint transitions. It need not hold for three bits or simultaneous changes.

Swapping the two letter names changes the sign of the winding on complete walks, since $\Delta(xy)=x\Delta y+y\Delta x$ when the two bits never change together. This permits one unordered pair of tracks in the full enumeration.

## Lower bounds and evidence against parity

Lift the event graph to states $(u,r,f)$, where $r$ is accumulated $W$ modulo $m$ and $f$ records whether a qualifying checkpoint has appeared. Advance $r$ by $w$ and update $f$ on entry to a checkpoint. Initialize the flag at the start if appropriate. Omit the flag if there is no checkpoint requirement. Stop expanding the exit and accept there only when the requested conditions hold. Breadth-first distances give lower bounds because every exact solution projects to this graph. A shortest modular walk with verified true $W=0$ certifies the matching upper bound.

| Modulus | Cleared-word lower bound | With checkpoint | What goes wrong |
| ---: | ---: | ---: | --- |
| 1 | 57 | 91 | Ignores winding |
| 2 | 57 | 91 | Accepts two laps |
| 3 | 75 | 135 | At 135 also accepts 5,120 walks of winding 3 |
| 4 | 75 | 135 | Exact witnesses attain both bounds for this assignment |

Of the six shortest ordinary escapes, two have $W=1$ and four have $W=2$. The shortest 91-beat checkpoint walks all have $W=2$. The counts in the main table were cross-checked with modulus 128. In fact modulus 40 suffices through 135 beats because $4|W|\le135$ rules out a nonzero multiple of 40. To count shortest walks, initialize the start count to one. On every edge into the next breadth-first layer add the predecessor count, including ties.

A distance certificate can be checked by verifying a zero start label, closure under transitions up to the claimed depth, and $d(v)\le d(u)+1$ for every allowed step. A legal witness of the claimed length and no lower label on an accepting state complete the check. A small modulus is a relaxation. For instance in the larger search, A marks `1,3,7,9,13,15` and C marks `0,2,3,6,9,12` give a 99-beat checkpoint walk of winding $-4$ passing modulo 4. The true combined minimum is 107.

## Compact witnesses for the four missions

Read each sign triple in A, B, C order. A plus increments a local index and a minus decrements it. Leave the start by its only edge. Each time a degree-four vertex is reached, apply the next sign triple. At degree two take the edge other than the one just used, except for the explicitly specified immediate reversal. The reversal happens after the listed number of completed beats. Use the undirected degrees before making the exit absorbing. At the checkpoint rotate to headings $(9,16,2)$ to register it.

| Beats | Signs at degree-four vertices | Reverse at $t$ after beat | Final reduced word |
| ---: | --- | ---: | --- |
| 57 | `--+ +-- +++ +-+ -++ +-+ +++` | — | `abABabAB` |
| 75 | `--+ --+ --+ +++ +++` | — | empty |
| 91 | `--+ +-- +++ +-- -+- ++- ++- ++- +-- +-- +-+ -++ +-+ -++ +-+ +++` | 49 | `abABabAB` |
| 135 | `--+ --+ --+ -+- +-- ++- +-- -+- ++- ++- ++- +-- +-- +-+ -++ --+ -++ +-+ +++ +++` | 75 | empty |

## Independent check by context-free shortest walks

The word rule admits a check that never computes $W$. Use the grammar $S\to\epsilon\mid SS\mid \ell S\ell^{-1}$ for every signed letter $\ell$, including uppercase openings. In any nonempty word reducing to empty, its first letter must cancel with a later inverse after the intervening segment has cleared. The rest also clears, which proves completeness. This is a special case of [Barrett, Jacob and Marathe's formal-language constrained shortest walks](https://wwwmayr.in.tum.de/personen/jacob/Publications/regpath.pdf).

On the directed event graph, optionally doubled by the checkpoint flag, let $D(i,j)$ be the best empty-reducing walk length from $i$ to $j$. Initialize diagonal costs to zero, silent edges to one and other pairs to infinity. Relax until no entries decrease.

* Concatenation permits $D(i,k)\gets\min(D(i,k),D(i,j)+D(j,k))$.
* For $i\to j$ writing $\ell$ and $k\to l$ writing $\ell^{-1}$, permit $D(i,l)\gets\min(D(i,l),2+D(j,k))$.

A finite table of lower bounds follows by checking that no rule can lower an entry, along with the base inequalities. Induction over derivations proves admissibility. Following the relaxations from the bases supplies witnesses. There is no stack-depth cutoff. In-memory independent evaluation returned 75 and 135. For reproducibility, with no outgoing exit edges and both flag copies retained for all vertices, including impossible flag states, 25,822 of $265^2$ entries and 77,377 of $530^2$ entries were finite. The flag updates on arrival.

## Searching all binary assignments

Search all nonempty subsets of internal vertices on each of two distinct tracks, with bits forced off at both ends. Keep an assignment exactly when the sets of changed bands are disjoint. The disjoint-band condition is a sufficient restriction chosen for these experiments. Other forms of history are outside this search. The objective is

$$
I = D_{\text{both}}-D_{\text{word}}-D_{\text{phase}}+D_{\text{escape}}.
$$

Here positive $I$ means the combination imposes an extra cost and negative $I$ means the two detours overlap. Skip blocked instances when maximizing. An alternative ranking can retain the number of shortest witnesses or the fewest marked crossings at a given $I$.

| Track pair | Assignments | Solvable | Signature classes | Solvable classes |
| --- | ---: | ---: | ---: | ---: |
| A and B | 1,290,318 | 922,238 | 4 | 1 |
| A and C | 7,213,554 | 6,736,930 | 313 | 310 |
| B and C | 431,214 | 336,178 | 3 | 1 |
| **Total** | **8,935,086** | **7,995,346** | **320** | **312** |

For the chosen phase, 939,740 assignments block clearing the word, 5,120 attain $I=26$ and 135 is the greatest joint minimum. The 5,120 count is the multiplicity of one signature class. These counts describe assignments, not distinct mechanisms.

### Frequency table at phase $(7,17)$

Every row gives the cleared-word minimum, followed by each joint minimum and its assignment count in parentheses. Totals include equivalent assignments at their multiplicities.

| Word alone | Joint minimum and frequency |
| --- | --- |
| 57 | 91 (6,275,058) · 95 (11,264) · 99 (53,216) · 107 (8,704) · 109 (782,080) |
| 65 | 91 (7,680) · 95 (17,856) · 99 (40,192) · 107 (3,072) |
| 73 | 91 (3,296) · 95 (1,024) · 103 (7,168) · 107 (2,048) |
| 75 | 91 (49,376) · 95 (1,024) · 109 (2,304) · 117 (687,744) · 135 (5,120) |
| 83 | 95 (24,320) · 117 (1,024) |
| 93 | 109 (3,584) · 127 (2,304) |
| 101 | 135 (5,888) |
| blocked | blocked (939,740) |

### Voltage signatures and reproducible compression

Treat the signed changes as a [voltage graph](https://mathworld.wolfram.com/VoltageGraph.html). [Spanning-tree reduction of voltage assignments](https://www.mdpi.com/2073-8994/16/3/375) provides a compact way to compare them.

1. For each unordered pair build the corresponding two-track event graph from its start. Fix a breadth-first tree. Use one directed tree path from start to exit, then a fundamental loop for each non-tree edge $u\to v$. The loop goes from start to $u$ along the tree, crosses to $v$ and returns on the tree. These lists have 1, 10 and 7 walks for AB, AC and BC respectively.
2. For each assignment, collect the sums of $w$ on these walks in a fixed order. Normalize the overall sign, for instance by making the first nonzero coordinate positive. Retain one representative per vector and its multiplicity within the track pair.
3. To prove soundness, let $p(v)$ be the tree sum from start to $v$. On each edge the residual $p(u)+w(u,v)-p(v)$ vanishes for tree edges and equals the corresponding loop sum otherwise, with sign reversed for reverse travel. Every escape of the three tracks projects to a pair walk. Its $W$ equals the tree exit sum plus its sum of residuals. Equal signatures therefore preserve every escape's winding up to sign, including the escapes visiting any specified checkpoint.
4. **Evaluate representatives on the full three-track graph.** A solution on a pair alone may fail to lift through the third track. For a general feasibility check on the full graph, let $g$ be the gcd of absolute residuals on that graph. The possible exit windings form $p(\mathrm{exit})+g\mathbb Z$. Concatenating fundamental loops or their reverses realizes any multiple of $g$, and the exit is a leaf. For $g=0$ the only possible value is the tree sum. A reachable interior checkpoint can always be inserted as an out-and-back trip without changing the winding.
5. For a fast enumeration, bucket local vertex masks by the set of bands changed. Only try disjoint bucket pairs. On a complete basis walk the sum of $w$ is $-\sum y\Delta x$ because $x$ starts and ends at zero. With $x$ fixed, precompute the coefficient of each local $y$ index on every basis walk. Lookup tables for low and high halves of a $y$ mask then give all signature sums by addition. Plain integer tuples also work. If packing, the longest basis walk for these breadth-first trees had 62 steps. Five signed coordinates per base-128 block are collision-free here because each digit difference has magnitude at most 124.
6. To reproduce the same breadth-first ordering, try height changes $-1,+1$ in that order and each local index change $-1,+1$ in track order. Enqueue previously unseen tuples, orient undirected edges from earlier to later discovery, and use the first incoming edge as tree parent.

### All relative phase predicates

For every tuple, insert it in every phase set given by its heading intervals. Of 576 phase pairs, 504 occur and 176 have exactly one registered tuple of three headings. For each solvable representative compute distances on $(u,W\bmod m)$ both from start and from exit. For the backward search use the reverse of the first-exit graph with reversed weights. Equivalently, start from the exit with zero, walk reversed physical edges with their own signed increments, and forbid entering the exit again. For an observed state $t$, concatenate a prefix with the reverse of an exit-to-$t$ walk. Minimize

$$
\min_{t\ \text{allowing phase}}\min_r
       (D_{\text{start}}(t,r)+D_{\text{exit}}(t,r)).
$$

The two residues must agree because the second walk is reversed. This formula gives distances. To count visits only once, use the flag graph for counts. For the unrestricted phase-only distance use ordinary distances and the same minimum over states.

The modular minima agreed at $m=8$ and $m=40$ across all vertices and all solvable representatives. The largest $m=40$ result was 135, proving exactness by the winding bound. Maximum interaction over phase-only checkpoints was 26. The only phases attaining both 26 and 135 were $(7,16)$ and $(7,17)$ with the same 5,120 assignments. These extrema concern this score and heading schedule only.

### Smaller searches and minimum number of marks

Two changes per bit give 16,111 permitted assignments. Each bit then has one connected active interval. In this smaller domain 1,258 are blocked and the maximum $I$ is 18. With two changes on one track and four on another, trying both role orders gives 243,630 assignments. Exactly 64 reach the full maximum $I=26$ at phase $(7,17)$. Each nonempty bit starts and ends off, so each requires a positive even number of changes. This proves six is the smallest total number of changes reaching that interaction at the chosen phase, within this model.

## Alternative missions and counterexamples

The mark lists in the table toggle the corresponding bit when crossing the numbered local edge in either direction. Each bit starts at zero.

| $x$ marks | $y$ marks | Checkpoint | Word alone | Checkpoint alone | Both | $I$ |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| C 6,9 | A 4,7,9,13 | $(11,9,3)$ | 75 | 91 | 135 | +26 |
| A 0,13 | C 3,18 | $(11,9,3)$ | 83 | 91 | 95 | −22 |
| A 9,15 | C 1,10 | $(11,9,3)$ | 57 | 91 | 109 | +18 |
| A 4,15 | C 1,10 | $(11,9,3)$ | 75 | 91 | 117 | +8 |
| A 0,2,5,11 | C 5,7,15,17 | $(9,3,17)$ | 57 | 57 | 87 | +30 |

The 83/95 example illustrates an especially deceptive parity relaxation. At 83 beats, 8 parity-passing walks have $W=0$ and 8 have $W=2$. At 95 beats through the checkpoint, 512 have each winding. Sample words at either length are `abBAbaAB` and `abABabAB`. The first clears and the second survives. The parity bound happens to predict both optimum lengths correctly but admits invalid witnesses.

The last example has **no separate penalty for either rule**. The two rules select incompatible subsets of the six ordinary shortest walks. Their combination costs 30 extra beats. This uses a direct state checkpoint, available at height 3 with pin-referenced headings $(6,2,18)$. A detector that reads only relative phase cannot distinguish that state here. The maximum over all direct single-state checkpoints in this experiment was 30. Independent context-free checks reproduced the word and combined distances in every row above.

## Limits of the conclusion

This study certifies the ideal synchronized walks, the history rule and the registered observations on a fixed family. It assumes first exit ends play, each charged crossing is resolved separately, and a player may reverse on any edge before exit. The proof of a practical two-mark readout and the conditions for projecting actual continuous motion into these events belong to the physical realization. A different observation, forbidden reversal, simultaneous tags, deformed track or pin lifted out of the stack requires a new equivalence argument.
