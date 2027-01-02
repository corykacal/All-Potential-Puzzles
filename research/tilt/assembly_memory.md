# What the missing wedges remember

Build a ring, remove five marked wedges and give the ring to a second player. The visible list of remaining pieces is always the same. **Which bores they sit on** determines what the second player can build, which piece must go in temporarily and how many strokes the repair takes.

The exact information needed at the handoff depends on the question. On a 20-seat ring, predicting whether the repair fits in 8, 10 or 12 strokes requires **5, 3 and 5 bits** respectively. The fall and recovery can be made arbitrarily large, repeatedly, on one fixed ring.

## Play with thirteen seats

Draw thirteen circles around a plate. Mark seats **3, 5, 9, 11 and 13** as bridge seats. Use reversible counters showing low or high. Write A or B on both faces of each counter.

* When two consecutive seats are occupied, look at the first counter clockwise. A requires equal heights. B requires different heights. Never compare across a gap.
* Change one seat per stroke. Lift its counter to the table, or place its assigned counter on either face. A seated counter cannot turn over. All contacts must fit after every stroke.
* Ordinary seats always use A. A bridge uses only the letter specified for it in the current phase. In particular, no spare B can temporarily replace an A.

**First player.** In clockwise bridge order use **B B B A B**. Fill the whole ring, with seat 1 low. Then lift the five bridge pieces. Hand over the ring. For the next phase the five bridge positions are empty and their previous letters are no longer required.

**Second player.** Use **A A A A A**. Fill the ring in the fewest strokes. Either final height is acceptable. Never have more than five empty seats, including during a lift. The first piece you insert will have to come out again if you play optimally. Repeat with six vacancies allowed.

**Solution.** The remaining high pieces are at 4, 10 and 12. With five vacancies the only opening is a high A at 11. Read a minus as a lift and a plus as a placement.

~~~text
+11 high   -4    +3 low    +4 low    +5 low
-11       -10    +9 low   +10 low
-12       +11 low         +12 low   +13 low
~~~

That costs **13 strokes**. With one extra vacancy omit the first placement and the lift at 11 for **11 strokes**. The first phase is preparation and does not count toward either price.

**Prediction game.** The first player can instead choose any bridge list with an even number of Bs. Either starting height works. Hide the resulting ring behind a screen. Before the new bridge list is drawn, send the referee a fixed-length message. For an agreed vacancy limit and stroke budget, the referee must answer whether the repair is possible for **every** second list, without seeing the ring or trying moves. Then uncover the ring and attempt the repair. Playing the repair and predicting feasibility are separate tasks. The optimum assumes the repairing player can see all heights.

## The physical record

Use [Crown Relay's dimensional construction](../puzzles/solid_mission.md#why-these-are-three-dimensional-contacts) with every seam reversal set to zero and the crown set aside. Short wedges A and tall wedges B have two separated, keyed radial bores with centers one pitch $h$ apart. Opposing corrugated side faces have triangular wave amplitude $h/4$ and nominal gap $h/8$. A height change shifts the wave by half a period. A tall wedge also reverses the wave on its outgoing side. Correct phase leaves the gap. Wrong phase overlaps by $3h/8$ at one of two test heights. A radial withdrawal of distance $s$ increases clearance on each side by $s\sin(\pi/d)$ for $d$ seats. This gives exactly the neighbor rule above and permits any single removal or its reverse.

Remove unused bridge variants from play between phases. A departing wedge counts as absent as soon as it leaves its stop, and an arriving one counts only when seated. Require full withdrawal before changing bores. The numbering, supplied pieces, vacancy limit, screen and sequential play are rules. A screen is needed only for the prediction experiment. The exposed mechanics make no claim of secrecy.

## Generate the handoff

Choose $r\ge3$ bridge seats separated by runs of $w_1,\ldots,w_r\ge1$ permanently assigned A wedges. There are $d=r+\sum_i w_i$ seats. Bridge $i$ follows run $i$, with indices cyclic. Each run has one common height $x_i\in\{0,1\}$. Every string $x$ can be written by first completing the ring with bridge types

$$
p_i=x_i\oplus x_{i+1},
$$

where A is zero, B is one and $\oplus$ is addition modulo two. The bridge height equals the height of the run before it. Remove all bridges. The same $d-r$ identities remain in every case, in $2^r$ possible registered poses.

A second bridge list $q$ can form a complete ring only when its number of Bs is even. For such a list choose $t_1=0$ and propagate $t_{i+1}=t_i\oplus q_i$. The only possible final run heights are $t$ and its bitwise complement. The bridge heights follow the preceding runs. Subtract $t_i$ modulo two from every seat height in run $i$ and its following bridge. Every contact now requires equality. The handoff in these coordinates is $a_i=x_i\oplus t_i$, and the final target is a uniform bit $u$.

This relabeling works through **every intermediate arrangement**, including missing wedges. It preserves each vacancy count and stroke. It is useful to solve a varied set of bridge lists by reasoning only about the spread of a single height.

## Exact repair prices

Write $W_u=\sum_{i:a_i\ne u} w_i$ for the number of seated wedges that disagree with the target. Let $P$ contain each bit that occurs in two cyclically adjacent runs of $a$. Allow $r+e$ vacancies during repair. Assume the second list has even parity.

| Condition | Minimum strokes |
|---|---|
| $e\ge1$ | $r+2\min(W_0,W_1)$ |
| $e=0$, $P$ empty | Impossible |
| $e=0$, $P$ nonempty | $r+2\min_{u\text{ present in }a}\big(W_u+[u\notin P]\big)$ |

Here the bracket is one for a true condition. A target absent from $a$ is dominated by completing the already uniform ring. In the thirteen-seat example $a=01011$, $P=\{1\}$, $W_0=3$ and $W_1=5$. The target that requires a temporary wedge is still cheaper.

**Lower bound.** Every gap must be filled. Every wrong seated wedge must be lifted and replaced. Without extra room the first stroke must fill a gap, possible only between runs of equal height. If none agree, the ring is frozen. If only the opposite height can go in, that temporary placement and its subsequent lift add two strokes.

**Sweep attaining the bound.** With no spare vacancy, first bridge two adjacent runs of the target height if possible. Otherwise bridge two adjacent runs of the other height. There is now room for one lift. Start at any target-height run and advance clockwise. Skip already correct seats. The first unresolved seat after a correct stretch must be empty since adjacent occupied seats agree. If the seat beyond it is wrong, lift that wedge. Now fill the empty seat with the target height. This restores at least one spare vacancy. Repeat around the ring. Each wrong wedge leaves just once, including a temporary bridge if used. With an extra opening from the start omit the preliminary bridge. No appeal to simultaneous movement is necessary.

## How many states reach the referee?

For a fixed question, group two handoffs together exactly when their answers agree for every second list. Any deterministic message must distinguish different answer rows. Sending a row index is sufficient. Thus $C$ distinct rows need exactly $\lceil\log_2 C\rceil$ fixed-length bits. These are counts for prediction, with no destructive inspection, advice about the future list or random error. A [network with several junctions](../boards/memory_cuts.md) or a [mechanism allowing active probes](../words/rope_memory.md) asks a different storage question.

* **Only fill gaps, or report the exact repair price.** There are $2^{r-1}$ rows. Global height inversion preserves every cost. Each handoff has a unique bridge list completing it in $r$ strokes, namely $p$, and that list identifies the heights up to inversion.
* **Report eventual feasibility with one extra vacancy.** There is one row. Only the parity of the second list matters.
* **Report eventual feasibility with no extra vacancy.** For odd $r$ there is again one row. For even $r$ there are $2^{r-1}$. A cyclic word alternates only for even length. The frozen demand in that case is exactly $q_i=1-p_i$ at every bridge. Different first lists have different frozen demands.

The referee sees a sharp difference between reachability and price even when the physical pose space is unchanged.

## Two more strokes can restore arbitrarily many bits

Use $k\ge4$ long runs of length $M=m+1$ and $m\ge1$ singleton runs, arranged in any order. Now $r=k+m$. Allow one extra vacancy. Announce a budget of $r+2b$ strokes before the first message. Write $b=jM+c$ with $0\le c\le m$ and $0\le j<\lfloor k/2\rfloor$.

**The exact prediction cost is $k+m-1$ bits for $c<m$ and $k-1$ bits for $c=m$.** For $k=4,m=2$ the 20-seat ring has lengths $3,3,3,3,1,1$. It gives the following complete initial sequence.

| Stroke budget | 6 | 8 | 10 | 12 | 14 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| Required bits | 5 | 5 | 3 | 5 | 5 | 3 |

At the last budget before another long run becomes affordable, a referee can ignore every singleton. Two more strokes can make **all** those bits necessary again. Increasing $k$ repeats the effect. Increasing $m$ deepens each drop. Each budget is a separately agreed question. A single message required to answer all budgets would still need $r-1$ bits.

**Proof.** In relative coordinates let $F(a)$ mean that the lighter of the zero and one subsets, weighted by run length, has weight at most $b$. Two messages $x,x'$ can coincide precisely when $F(a)=F(a\oplus x\oplus x')$ for all $a$. Although one convention fixes $t_1=0$, complementary demands have the same answer, so every $a$ can be tested. Call such a translation a period. The number of distinct rows is $2^r$ divided by the number of periods.

Project the accepting words onto the $k$ long bits. A projected word occurs exactly when its weight is at most $j$ or at least $k-j$. Any period must preserve this projection. Its long part is either zero or all ones. Indeed, after complementing if necessary, a nonzero period would have weight $s$ between 1 and $j$, by testing the zero word. A disjoint word of weight $j+1-s$ is accepted in the projection, but their sum has weight $j+1$, outside it.

Global complementation is always a period, so it remains to examine periods changing only singletons. Fix a long word with exactly $j$ ones. The allowed singleton words then have at most $c$ ones. For $c<m$ this ball has no nonzero translation period. If $c<m/2$, testing zero forces the period's weight $s\le c$, and a disjoint word of weight $c+1-s$ gives the contradiction. Otherwise its complement as a set is a ball of radius $m-c-1<m/2$ centered at all ones and has the same periods. Thus only two translations survive for $c<m$. For $c=m$, every singleton choice works at every allowed long word, so there are $2^{m+1}$ periods. Dividing gives both claims.

## A free adjustment between phases

Change the rules. Reveal the second list but keep the bridge positions locked empty. Permit a free adjustment of the runs using at most $e$ extra unseated wedges. Restore the handoff inventory before unlocking the bridges. Afterward the player may only fill gaps. Ask whether any successful adjustment exists.

| Extra openings in the adjustment | What can change | Required prediction bits |
|---|---|---:|
| 0 | Nothing | $r-1$ |
| 1 | Any singleton run | $\max(0,L-1)$ |
| 2 or more | Any run | 0 |

Here $L$ counts the runs of length at least two. With one opening a lifted wedge of a longer run retains a seated neighbor fixing its return height. A singleton can change freely. With two openings lift the first two wedges of a run, replace the first inverted, then sweep the vacancy to the far end, inverting as you go. All runs can be adjusted independently. For any fixed set of frozen runs, a target must match their bits up to one common inversion. Every such prescription extends to a full target. Thus $f$ frozen runs give $2^{\max(0,f-1)}$ answer rows.

This experiment differs from a paid repair because the gaps stay locked during adjustment and the choice of adjustment can depend on the revealed request. Granting an unrecorded adjustment before an unknown request would require a different quantifier order.

## What continuity adds

Take all singleton runs and keep the alternating bridge slots empty. Prescribe a simple continuous path for changing bores. Withdraw the wedge radially by $5h$, raise it by $h$, then slide it inward on the other bore. The peg ends $4h$ beyond the inward stop, so the vertical leg is clear. The wedge sectors are nonadjacent. Different wedges can traverse these paths independently. Treat each prescribed path as an interval with the two seated poses at its endpoints.

For this experiment permit simultaneous motions and count every wedge away from an endpoint as unseated. With $e$ extra openings the adjustment space is exactly the union of the faces of dimension at most $e$ in the $r$-cube. A point in a face interior has precisely that face's dimension many coordinates in transit. Every such point is physically compatible on the specified paths. The product of simple paths gives a continuous bijection from this compact model to its image in pose space, hence a homeomorphism.

One opening already erases every prediction bit in the free adjustment game. Yet its continuous state graph has $2^r$ vertices and $r2^{r-1}$ edges, giving **$1+(r-2)2^{r-1}$ independent cycles**. Between fixed endpoints there are infinitely many path classes when winding is retained. A second opening fills every square, killing every loop. Equivalently, in an edge loop commute distinct coordinate flips using squares and cancel identical consecutive flips. Every loop can be moved to the edge graph before doing this. The additional opening has no effect on the prediction table.

This is a concrete distinction between matching frozen poses, forgetting the chosen adjustment and retaining the [actual connecting path](../boards/interface_prior.md#what-has-to-match). In the [station model](../universal/universal_interfaces.md#what-to-retain-at-a-station), take the full cube skeleton as the station and let both roads meet it at vertices. Counting the reachability classes of vertices forgets the winding of legal station paths. The paid puzzle measures discrete strokes separately from this continuous experiment.

Partial withdrawal on a keyed pin does not allow continuous passage between bores. The topology calculation assumes the specified paths, the vacancy rule and unobstructed simultaneous access. Free off-board manipulation, a different definition of vacancy or nonzero handling time may change it. The arithmetic and the topology make no claims about fatigue, print tolerances or a player's ability to keep a secret.

## Checks and nearby work

Run `python -B lab/test_assembly_memory.py`. The [tests](../../lab/test_assembly_memory.py) search actual seat heights and bridge types in reverse from a full ring. They check 7,104 handoff, demand and vacancy combinations on all 51 ordered run-length lists through ten seats with at least three gaps, the thirteen-seat challenge, four locked-gap layouts and the full prediction tables for $3\le k\le6$, $1\le m\le3$ over the stated initial budgets. These finite checks passed. The general results above are hand proofs.

[US20040046318A1](https://patents.google.com/patent/US20040046318A1/en) already describes setting a physical challenge by assembling annular components for another player. [Liu and colleagues](https://ir.amolf.nl/pub/10995/16990publishedVersion.pdf) study sequential information processing with interacting mechanical hysterons. [Watkins and colleagues](https://arxiv.org/abs/2508.20321) encode prescribed patterns through waves in bistable units. Here the record survives in separated pin bores and the allowed number of unseated parts controls access to it.

[Montanaro and Osborne, §2.1](https://arxiv.org/pdf/0909.3392#page=6) characterize deterministic one-way communication for functions of the bitwise sum of two strings. The period count above specializes that familiar framework. [Abrams and Ghrist](https://arxiv.org/abs/cs/0307004) use cubes to represent independent robot motions. In the ring even physically disjoint moves compete for a common vacancy budget. The proposed contribution is the combination of the solid contacts, exact repair prices, adjustable memory requirement and the independent measurement of path classes. No claim of historical priority is made.
