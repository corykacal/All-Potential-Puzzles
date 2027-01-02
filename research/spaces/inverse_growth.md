# Choose the number of winning routes without changing the budget counts

Pick any positive even number $T$ of switches. A single set of openings supports **every target $0\le N<2^T$**. Set the starting and ending handle positions to select the target. No opening moves. The challenge has exactly $N$ winning solution components, yet the complete set of affordable plays has **the same component count at every budget** for every target. Even the largest change to a named minimum bill is at most four. No relabeling preserves the entire named price table between distinct targets.

For $T=4$ the same kit can give one winning route, eleven, or none. In the eleven-route challenge the player selects a start and makes four switches. Under independent uniform choices among the four starts and then among the four low-cost switches, success has probability $11/1024$.

There is also a [one-ball tilt maze](#the-same-winners-on-a-three-dimensional-tilt-board) with the same number of wins and a direct translation of each winning route. For four switches it uses 19 pads. Change which four pads count as goals to select any number of solutions from zero to fifteen within 32 tilts. The maze itself stays fixed.

~~~console
python -B lab/inverse_growth.py 4 11
python -B lab/inverse_growth.py 4 11 --rank 3
python -B lab/inverse_growth.py 4 11 --show counts
python -B lab/inverse_growth.py 4 11 --show recipe
python -B lab/inverse_growth.py 4 11 --show tilt --rank 3
python -B lab/test_inverse_growth.py
~~~

[The generator](../../lab/inverse_growth.py) uses zero-based opening and handle numbers. The example has 496 openings and 1,488 handles in its direct realization. It is a sparse mathematical construction for testing theories of difficulty. No tabletop or printed trial is claimed.

## The challenge

Keep a rail and a set of handles. Start at rail zero, finish at three, and return the handles to their initial position, called home. With the rail strictly between one and two hold a listed handle pattern. Outside that strip adjust freely. Count the total variation of all controls including the rail, at unit prices. Cancel adjacent equal crossings in pairs. The resulting word has odd length and unequal neighbors. Turns, pauses and simultaneous adjustments are allowed.

Each opening has a private handle. **Marked** means this handle is raised at home. There are two banks of openings, P and Q, each with start and finish positions. For the challenge use the ordinary home defined below.

1. Start the reduced word at a marked P start.
2. Make exactly $T$ switches, giving $T+1$ crossings. Finish the word at a marked P finish.
3. Complete the reset with total travel at most $9+17T$.

Conditions on the word are extra goals. An ordinary one-crossing solution can still be affordable. The [convex passage theorem](../gates/convex_words.md#model-and-test), after subtracting home from all coordinates, identifies affordable reduced words with contractible components. Counting winning words therefore counts entire solution components, including all ways to time the motions. At $T=4,N=11$ the word $372,376,380,384,388$ wins at 77. At $N=3$ the same finish is unmarked and the bill rises to 79.

## One fixed graph of openings

Use a simple four-regular graph on $n$ vertices. Each vertex gives an opening. Raise its private handle and the four handles of its incident edges. Lower everything else. All strokes are one and the outer region is the unit cube. At home raise only the private handles of a specified set of $m$ vertices. The number of handles is $n+2n=3n$.

* A reset trip to or from a marked opening costs $m+3$. At an unmarked one it costs $m+5$.
* Switching between adjacent vertices costs eight on the handles, called a short switch. Switching between other distinct vertices costs ten, called long.
* Starting with one crossing costs three on the rail. Each additional switch adds one more rail unit.

For a word with $a$ short and $b$ long switches and $u$ unmarked ends counted with multiplicity, the exact minimum is

$$
9+2m+9a+11b+2u.
$$

In particular a one-crossing word counts its only opening twice as an end.

### Building a cell

For each bit $i=0,\ldots,T-1$ make two copies numbered 0 and 1 in each bank. These $4T$ cells have **no short edges between them**. Every distinct pair without an edge still permits a long switch.

Each cell has layers $0,\ldots,T$ of four openings each, called lanes 0 through 3. The start is lane zero of layer zero and the finish is lane zero of layer $T$. From each layer to the next, include edges continuing in the same lane. On the **first $i+1$ transitions** include a second choice exchanging lanes 0 and 1, or 2 and 3. All edges are undirected.

Inside each layer all four vertices have the same remaining degree requirement. Fill zero with no edges, one with the matching $01,23$, two with a four-cycle in numerical order and three with all six pairs. Every layer connects back to layer zero.

### Distinguishing the banks

Layer zero always uses a four-cycle. Remove its edge $23$ and replace it with the following attached graph. This change does not help a player advance to the next layer.

* Connect lane 2 to a new vertex $a$ and lane 3 to a new vertex $b$.
* Join each of $a,b$ to each of three new vertices $c_0,c_1,c_2$.
* Join $c_j$ to two new vertices $x_j,y_j$.
* In P join the three $x$ vertices in a triangle, do the same for $y$, and join corresponding $x_j,y_j$. In Q join every $x$ to every $y$.

All degrees are now four. Each cell is connected and has $4(T+1)+11$ vertices, so $n=4T(4T+15)$. For a fixed $i$ the P cell has exactly two more triangles than Q. Each has three triangles through the $c_j$ vertices, and only P has the two internal triangles.

## Programming and solving

Write $N=\sum_i b_i2^i$ with bits $b_i$. In **each bank** mark the start in copy zero for every bit. Also mark exactly one finish per bank and bit.

| Bit | P finish copy | Q finish copy |
|---|---:|---:|
| 0 | 1 | 0 |
| 1 | 0 | 1 |

There are $m=4T$ marks. At the challenge budget every switch must be short. The start and finish must lie in one cell. This requires a set bit. Reaching layer $T$ in $T$ short switches forces one forward advance at every step. On the first $i$ advances the player chooses lane zero or one arbitrarily. The next advance must reach zero. The remaining edges keep that lane. Hence there are exactly $2^i$ winning words for each set bit, giving $N$ in total.

The solver visits set bits from low to high, skipping whole groups of size $2^i$ until the requested rank is inside one. The remaining rank written in $i$ binary digits gives the successive lanes. Construction takes $O(T^2)$ vertices and edges, and describing a chosen solution takes $T+1$ opening numbers. No search through the other solutions is needed.

For a uniform marked P start followed by $T$ independent uniform selections among the four short neighbors, success has probability

$$
\frac{N}{T4^T}.
$$

Thus among solvable settings the largest to smallest probability ratio is $2^T-1$. This measures a specified search policy. Human players may recognize the layers or exploit the home settings.

## Which observations stay identical?

**All budgets and arbitrary lengths.** Allow a recorder to see every short or long switch, every visited mark status, the bit number, copy number, and the layer and lane of each core opening. It may distinguish the two attachment vertices $a,b$ and tell the three connectors from the six inner vertices. It cannot distinguish banks or name individual connectors or inner vertices. For every possible recorded sequence, the number of words producing it is independent of $N$.

To prove this, temporarily keep the banks distinct. Partition each cell into singletons on the core and $a,b$, one class of three connectors, and one of six inner vertices. Each connector has neighbors $a,b$ and two inner vertices. Each inner vertex has one connector and three inner neighbors. Thus counts of short continuations into any given class depend only on the current class. Long continuations are the remaining vertices in the destination class after excluding the current vertex and all short neighbors.

For each changed bit, pair its two banks across programs by exchanging P and Q while keeping the copy number. This matches class sizes, marks and both continuation counts. For a sequence of classes with specified switch types multiply the starting class size by successive continuation counts. Pair these products, then forget the bank. This proves the assertion by the [equitable partition argument](../puzzles/rings.md#theorem-1--all-record-counts-agree). The record determines the bill. The matching even works when rail travel and aggregate handle travel are read separately.

**Growth and typical prices.** For fixed $T$, the [exponential rate of affordable components](../travel/price_entropy.md#from-one-meter-to-exponential-counts) is the unique $h>0$ solving

$$
4e^{-9h}+(n-5)e^{-11h}=1.
$$

Every vertex offers four short switches and $n-5$ long ones. Bounded reset terms do not change the convergence threshold of the geometric sum over even switch counts. In fact all the programs have the same [long-run rate on every convergent word stream](../travel/route_rates.md#what-is-being-measured), because a named bill can change by at most four. The joint rate set across programs is the diagonal segment from 9 to 11. Alternate the endpoints of a short or long pair for the two extremes, and concatenate long runs in chosen proportions for intermediate values.

**Distinct even after renaming.** The named singletons recover all reset distances. The bills of $uvu$ then recover every switch distance. Consequently a relabeling preserving bills must identify the graph with its marked set. For each bit, exactly one cell has two marks, the others have one or zero. The number of shortest graph paths between the two marks is $2^i$, identifying the bit index without any lane or bank names. The triangle count of that component then identifies its bank and hence the bit. All $2^T$ named price tables are inequivalent even under global permutations.

## A different observer and the first visible difference

Now let a recorder see the bank and the index $i$, the exact position inside the cell including the attachment, and every mark. Hide the copy number. It can even ask which positions in the entire word repeat the same opening. It records each short or long switch. **Every such record with fewer than $T$ switches has equal multiplicity on every program.** At $T$ switches the challenge distinguishes all targets by counting successes.

Here is a proof handling arbitrary repetition patterns. Work position by position, with the hidden copy number as the variable. Treat every observed equality as a constraint. Expand every required inequality as one minus the equality indicator. For a long switch use one minus the equality and short-edge indicators. Each term now requires only equalities, short edges and single-position conditions. The sum over hidden copies factors across connected components of this constraint graph.

In one connected component every assigned position must use the same bit, bank and copy. Equalities require identical local positions. Short edges require local adjacency. Both checks are independent of the copy. If the component touches both the start and the finish of a cell, any connecting chain must use at least $T$ short edges, since their graph distance is $T$. The entire term has fewer. Otherwise all variable mark requirements within that component concern at most one of those two positions. Exchanging copies when the chosen finish changes preserves their number of assignments. This holds for every term, proving the claim. The two recorders have different privileges. Seeing **both** bank and copy would reveal a changed finish directly.

### Reading the target by one count

Put all Q home handles down and leave the P home handles as programmed. This probe changes no opening. Now $m=2T$. Write $C_N(B)$ for the anonymous number of affordable components in this mode, with no length or endpoint challenge. Against the zero program,

$$
C_N(B)-C_0(B)=
\begin{cases}
0 & B<B_* ,\\
2N & B_*\le B<B_*+2 ,
\end{cases}
\qquad B_*=9+13T .
$$

The short-record argument still holds with Q unmarked. All words with fewer than $T$ switches therefore contribute equal counts. Longer complete words require at least two additional switches and exceed this range. At exactly $T$ switches only short switches with both ends marked fit. Returns to the same mark have equal counts because the two copies of a cell are identical. Distinct marked endpoints in a single cell contribute precisely the challenge words and their reverses. This gives $2N$.

For $T=4$ the control has 284 **new** components at 61. Target eleven has 306. All earlier births agree. Reading one aggregate count here assumes access to an exact count oracle. Enumerating that many paths by hand is a different task.

### How many named trials?

Suppose the geometry and indexing are public, the program hidden, and a trial returns only the minimum bill for one named word in ordinary or probe mode. The exact worst-case number of adaptive trials to identify the program is $T$. Query one P finish in copy zero per bit for sufficiency.

Each bill depends on at most two endpoint indicators. After subtracting known terms and rescaling, each indicator is a constant, a bit, or its complement. An adversary maintains free binary variables, initially all $T$ bits, with each original bit a constant or a possibly complemented free variable. A query involving one free variable can be answered by fixing that variable. For two distinct free variables impose that the two literals sum to one. This gives a valid answer while retaining one free variable for their pair. At most one independent choice disappears per query, even though a two-endpoint bill may have three distinct outcomes. Hence fewer than $T$ trials leave different programs consistent with every answer.

## The same winners on a three-dimensional tilt board

Keep $T,N$ and the order of the solutions. Switch to a single ball moving under full axis-aligned tilts, settling before the next command. Start on pad zero. Win by settling on any goal pad within $8T$ tilts. Every one of the six signed directions is available on every move. Only the goal sheet changes with $N$.

**A pair of permutations.** Store a level $j=0,\ldots,T$ and an integer $a=0,\ldots,j$. Start at $(0,0)$. On either bit advance one level. Keep $a$ except when it is zero and the bit is one, in which case write the new level. At level $T$ the pad records where the first one appeared, or zero if it never did.

Each bit acts injectively on all levels before $T$. Bit zero omits $(j,j)$ in each destination level $j=1,\ldots,T$. Bit one omits $(j,0)$ there. Add $T$ late pads $d_1,\ldots,d_T$. For both bits send $(T,0)$ back to the start and each $(T,a)$ with $a>0$ to $d_a$. Send $d_j$ to the omitted image at level $j$ for that bit. Both maps are now permutations.

For bit index $i$ of the target, put a goal at $(T,T-i)$ if the bit is set, otherwise at $d_{T-i}$. Every sheet has exactly $T$ different goals. None is reachable in fewer than $T$ choices. Winning strings on time are precisely

$$
0^{T-i-1}1\,v,\quad b_i=1,\qquad v\in\{0,1\}^i .
$$

Read $v$ as the first $i$ lane choices of the winning gate route. This is a bijection in both directions. It identifies the winning sets on a specific challenge. The two mechanisms have different intermediate states and costs.

**Arbitrary physical commands.** Compile the two permutations with the [eight-tilt router](../tilt/tilt_router.md#every-possible-command). Each emitted bit requires at least eight tilts. Equality for a pad finish forces its unique direct sequence. Therefore the $N$ binary winners account for all $N$ physical winning command strings, with no extra wins from partial encodings or detours. If $N=0$, all goals are late. The shortest solutions then require $8(T+1)$ tilts, with $2(2^T-1)$ strings because any nonzero first $T$ bits reach a late goal after either next bit.

For $T=4,N=11$, rank three translates to $1000$. The [constructor](../../lab/tilt_router.py) gives 11,587 open grid cells. The generator's tilt output supplies both permutations, pad coordinates, starting pad and marked goal indices. With a rank it also gives the full tilt sequence. The open voxel set can be reconstructed in memory with the two permutations.

**State cost.** The number of pads is $(T+1)(T+2)/2+T$, giving $O(T^3)$ open cells under this compiler. This pad count is minimal under the stronger specification that all $T+1$ first-one classifications, including all zeros, must terminate at distinct reporting pads at step $T$, with no earlier reporting visit, and $T$ distinct late pads must remain unreachable through step $T$. Indeed at depth $j$ one needs at least $j+1$ distinct states since a common all-zero suffix gives distinct reports. Two depths cannot share a state. Finishing from the later occurrence would give an early report from the earlier one. Add the late pads. This bound concerns deterministic binary state machines with the stated reporting contract. The [geometric space question](../tilt/tilt_bound.md) concerns the cost of routing between those states.

## Realization and checks

**Handle bound for this point table.** Additionally allow calibration at the all-down home. Every opening has norm five, and each pair has total coordinatewise overlap one on an edge and zero otherwise. Any other point realization in a unit cube with unit travel prices, the same calibration and the same switch table needs at least $3n$ handles. In one coordinate the sum of readings minus their maximum is at most the sum of pairwise minima, just by pairing each other reading with a maximum. Summing over coordinates shows the sum of coordinate maxima is at least $5n-2n=3n$. Each maximum is at most one. The construction attains the bound. Changing stroke limits, omitting calibration or allowing convex openings changes the optimization question.

**Solid alternative.** Enlarge the outer box to $[0,9/4]^{3n}$. At each point $v$ with private coordinate $p$, use the convex hull of $v$ and all $v+e_p+e_j/4$ for $1\le j\le3n$. These are full-dimensional congruent simplices. The added directions are independent by inspecting the nonprivate coordinates first. Private coordinate $p$ separates this opening from all others. At a visit with total added mass $s$, the displacement is $s e_p$ plus a perturbation of norm at most $s/4$. Before the perturbation, each incident distance increases by $s$ from that visit, including at reset since home has private reading at most one. The increases add on edges between distinct openings. Restoring the perturbations cannot erase them. Thus all minima still use the original points. The component theorem applies throughout. This uses the [private-coordinate extension](../gates/orbit_gate.md#giving-every-opening-interior).

**Price margin.** If each unit price varies within $1\pm\epsilon$, a word's new minimum lies between those factors times its old minimum. All complete bills at nominal prices are odd. For either threshold $B_0=9+17T$ or $9+13T$, reading at $B_0+1$ keeps precisely the original affordable words at $B_0$ when $\epsilon<1/(B_0+2)$. This concerns price errors alone. It does not ensure identical diagrams at every perturbed budget or robustness to changing the shapes.

**Checks.** [Five tests](../../lab/test_inverse_growth.py) check bank continuation counts, graph structure, the physical contact distances, every winning word for all sixteen four-switch targets, and direct component recurrences for every target at two, four and six switches. The recurrence keeps one count at each possible ending vertex. It sends neighboring mass at incremental cost nine, and all mass except neighbors and self at eleven. It includes endpoint charges and only accepts odd lengths. The recurrence has no knowledge of the intended bit sums. For the same three sizes a breadth-first search independently slides the ball through the actual open voxel set, counting shortest strings over all six commands for every target. It also replays every ranked winner.

## Prior work

* Prescribing a number of shortest paths by binary choices has an established precedent in [Fox and Minimal Path](https://codeforces.com/problemset/problem/388/b). This construction keeps one graph throughout, with uniform short degree and a second bank balancing all ordinary prices.
* [Godsil on equitable partitions](https://www.math.uwaterloo.ca/~cgodsil/quagmire/QuantumWalks/pdfs/GrfSpc3.pdf#page=64) explains the matrix identity behind the continuation argument. [Curticapean, Dell and Marx, §1](https://arxiv.org/pdf/1705.01595#page=6) explain the general conversion between injective and unrestricted graph counts by identifying vertices. Here the two marked endpoints cannot interact in a short connected term.
* The [hidden ring](../gates/unmarked_words.md#what-one-meter-recovers-from-a-ring) relates anonymous prices to marked walk moments. The [two-opening ambiguity construction](../travel/residual_counts.md#building-independent-decisions) programs the preferred starting letter at individual lengths. The present inverse problem programs the exact number of solutions of one endpoint challenge and makes the entire binary target appear at one probe budget. No claim of historical priority or human solve-time prediction is made.
