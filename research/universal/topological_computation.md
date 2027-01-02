# Checking directed play with a reversible ball and occasional inspections

A player can cross every row in either direction. An independent referee hears one identical click for each completed row and occasionally sees the ball's current station. Can the referee certify that the player followed **every** arrow?

[Seven crossings](#seven-crossings) has 228 first-hit routes of the required length and one correct computation. Two inspections suffice with three copies of each station. If all closed routes act like commuting counters, four copies are necessary. The smaller mechanism uses the order in which the ball visited different circuits.

- [Physical contract](#physical-contract) specifies what the board stores and what the referee learns.
- [Sharp worst-case size](#sharp-worst-case-size) trades station copies for inspections, even with adaptive scheduling.
- [Why triangles can cost a sheet](#why-triangles-can-cost-a-sheet) gives the loopless lower bound.
- [Seven crossings](#seven-crossings) includes a board recipe and solution.
- [Finite search certificate](#finite-search-certificate) explains the exhaustive comparison and independent checks.
- [Searching other puzzles](#how-to-search-other-puzzles) turns false positives into constraints on the next design.

## Physical contract

Start with a finite directed multigraph, a known start and one or more goals. Remove arrows leaving goals. Label each remaining arrow separately, including both arrows of an opposite pair. On the physical board each arrow becomes a row that can be traversed **either way**. Following its arrow is positive. Following the row backward is negative, even if a different row has an arrow that way. A correct first-hit run reaches a goal within $H\ge1$ completed rows using only positive traversals. The start-goal case is immediate.

Represent any extra finite state of the input computation in this graph before construction. A deterministic machine with a prescribed input can include the input position and retain only transitions for the required symbol there. With all input choices exposed the player chooses the input. The table can be large. The construction validates computations selected by the player, with no mechanism for forcing an external choice.

**Hardware.** Replace each station $u$ by $M$ copies $(u,i)$, called sheets. Choose a fixed permutation $P_e$ on the sheet numbers for each arrow $e$ from $u$ to $v$. For each $i$ make one reversible row between

$$
(u,i) \quad\text{and}\quad (v,P_e(i)).
$$

The reverse automatically applies $P_e^{-1}$. Every incident dart at the original station has exactly one lift from each copy. Starting at sheet 0, each signed row record determines a unique lifted record by induction. This is a graph covering. The copies can lie side by side in one physical station deck. For $n$ vertices and $m$ arrows use $Mn$ stations and $Mm$ rows in the [two-deck construction](realization.md#2-a-two-deck-incidence-construction), including its twin columns if a lifted row is a loop.

[Projection and lifting](realization.md#3-projection-and-lifting-theorem) supplies the centerline paths and rules out extra darts in the ideal ball model. At a row commitment, update the station and sheet together. A same-port retreat or quiet adjustment cannot change sheets. For an inspection, quietly settle the ball in its upper station. At any goal copy halt immediately after settlement. The [trace transfer](../background/lifting.md) requires both the allowed restart and the exclusion of unrecorded changes. If a quiet manipulation can switch copies, the proof fails.

**Reader.** A trusted event source reports one unsigned pulse per commitment and whether this was the first goal. No row name, station, direction, timing information or other signal reaches the referee between inspections. At an inspection the referee sees the full lifted station. At most $q\ge1$ inspections are allowed **including** a required final one on reaching a goal. The known start costs nothing. Decisions about when to inspect can depend on all earlier reports. Inspections are passive and cannot reset or relabel the mechanism. The referee can remember reports and count pulses exactly. A missing goal by the horizon fails.

The event source is a separate resource. For a trial a second observer can report commitments and first hits, withholding everything else. Detecting them reliably through an opaque cover needs validation. A player can see more than the referee. The theorem concerns zero-error verdicts for all completed plays, without any probability model or claim that a human can conceal the other signals.

**Why count?** A positive traversal followed by its exact reverse restores both the station and the sheet for every permutation assignment. Insert such a detour away from a goal before a legal finish. If both lengths are allowed, an endpoint-only observer without a count receives identical evidence. Even an unlimited reversible history that always undoes itself along the return has this limitation. Counting complete traversals breaks the ambiguity. Compare [symmetric prices](../travel/price_limits.md), [charging physical travel](stroke_cost.md) and [passive sensor bounds](../observation/sensor_bounds.md).

## Sharp worst-case size

Set $B=\lceil(H-1)/q\rceil$. The following are the least sheet counts sufficient for **every** input of the stated class. The assignment and referee may depend on the graph.

| Base graph | Least worst-case $M$ |
|---|---|
| Arbitrary, loops allowed | Smallest odd integer strictly greater than $B$ |
| Bipartite after forgetting orientations | $B+1$ |
| Loopless, opposite arrows allowed | Smallest odd integer strictly greater than $B$, for $B\ne1$ |

For $B=1$ without loops three sheets always suffice and two can fail. With $H=3$ and $q=2$, four stations joined by arrows both ways, each with an exit, have no exact cover with two sheets. Three such stations already fail at $H=4$ and $q=3$. [A search](../../audit/evidence/cover_count.py) checks both.

These are limits for static covers with the specified observations. A mechanism that sometimes blocks an incident dart, remembers time in an extra moving piece or reports row identities has a different interface. A closed circuit may change sheets even when it returns to its starting vertex. Substituting such a circuit for a restoring lap in [the returning reader](../boards/context_models.md#5-how-a-surrounding-mechanism-can-break-the-result) requires checking the entire lifted state.

**Where the copies went.** Give S a loop and an exit to G, each of unit cost, with budget $H$. A [board using a symmetric price cap](../boards/spine_bounds.md#scope-of-the-station-count) needs $H+1$ stations because one successful sequence visits S exactly $H$ times before G. With $H\ge3$ and $q=\lceil(H-1)/2\rceil$ inspections, the three-sheet construction uses six stations for the same successful arrow records. The saving for large $H$ depends on the independent reader.

**Upper bounds.** Entry to a goal is necessarily positive because all its arrows are incoming. Split the first $H-1$ positions into at most $q$ consecutive blocks of at most $B$ positions. Inspect after each block except the last, then at the first goal. A goal at a scheduled boundary uses just one inspection and cancels later ones. For $H=1$ inspect only the goal. Each interval contains at most $B$ possible negatives.

On every positive arrow add one modulo an odd $M>B$. In an interval with $L$ pulses and $b$ negatives the change is $L-2b$. Compare it with $L$ modulo $M$. Agreement forces $b=0$ since 2 is invertible and $b<M$. Reject on any mismatch. Thus the accepted lifted records project bijectively to the directed first-hit records. The verdict alone need not identify the accepted record.

In a bipartite graph choose colors $c(v)\in\{0,1\}$. On the positive arrow $u\to v$ add $(1+c(u)-c(v))/2$, either 0 or 1, modulo $B+1$. For an interval from $x$ to $y$ the change telescopes to

$$
\frac{L+c(x)-c(y)}2-b .
$$

The referee can compute the first term from the endpoints. The discrepancy is now $b$ itself.

**Lower bounds.** Consider an accepted play of exactly $H$ pulses, and split its $H-1$ nonterminal pulses at the inspections. At least one interval has $B$ or more such pulses. On the examples below the player can always stay among nonterminals until the final exit. Once the prefix at the preceding inspection is fixed, the referee has no new information for those $B$ pulses except their count. Two continuations meeting at the same lifted station and time before the next inspection can use the same suffix. If one is wholly positive and the other has a negative, exact verification is impossible. This argument also handles adaptive schedules.

For a single positive loop followed eventually by an exit, let $d\le M$ be the length of the current sheet's cycle under the loop permutation. Taking $k$ negative loops gives the same result as $k$ positive loops when $d$ divides $2k$. The first such $k$ is $d/\gcd(d,2)$. It must exceed $B$, which gives precisely the odd bound.

For a loopless bipartite example use two stations with both opposite arrows and an exit from each to its own goal leaf. Along an alternating base walk each step can use the positive arrow or the reverse of the other arrow. At time $i$ after the last inspection at least $i$ sheets must be reachable by faulty prefixes. Indeed the wrong next traversal sends every reachable sheet, including at least one correct sheet, injectively to a faulty one. Correct and faulty sheets must be disjoint. Induction gives $M\ge B+1$.

## Why triangles can cost a sheet

It remains to exclude $M=B+1$ for odd $B\ge3$ without loops. Use four nonterminal vertices with an arrow in **each** direction between every distinct pair, and one exit per vertex to a goal. Fix the beginning of the uninspected block above and call the current vertex $s$. For any positive prefix of this block, any remaining nonterminal length is possible before exiting.

For a reachable vertex $v$ after $i\le B$ steps, let $R_i(v)$ be all reachable sheets, and $E_i(v)$ those reached with at least one negative. As in the alternating example, $|E_i(v)|\ge i$. A correct arrival must avoid $E_i(v)$. Thus at time $B$ there is exactly one correct sheet per vertex. The same holds earlier since two distinct correct sheets could follow the same positive suffix and stay distinct by injectivity. Write the unique one as $F_i(v)$.

At time $B-1$, $|R_{B-1}(v)|=B$. The lower bound follows above and a negative step injects this set into a final error set of size $B$. Denote the one **missing** sheet by $F_{B+1}(v)$. This is a definition, with no extra time assumed. For any positive arrow $u\to v$, its inverse maps $R_{B-1}(v)$ onto $E_B(u)$. Taking complements gives

$$
P_{uv}F_B(u)=F_{B+1}(v).
$$

Consequently the positive time-shift rule extends through this extra index.

**Distinctness.** For every $v\ne s$, the list $F_1(v),\ldots,F_{B+1}(v)$ has no repetition.

1. For indices $i<j\le B$ separated by at least two, there is a positive closed walk at $v$ of length $j-i$, using two- and three-step circuits. If $F_i(v)=F_j(v)$ its exact reverse would also return that sheet, producing a faulty arrival at time $j$. This argument works at $s$ too whenever the earlier time is reachable.
2. An equality with $j=B+1$ and gap at least two pulls back through one incoming permutation to the preceding case. For $i=1$ take predecessor $s$ at time zero. For $i\ge2$ take any other non-start vertex.
3. Suppose $F_i(v)=F_{i+1}(v)$ for $2\le i\le B-1$. Choose the other two non-start vertices $w,z$. Pull back through $w\to v$, then push forward through $w\to z$. This gives $F_i(z)=F_{i+1}(z)$. Pushing the original equality through $v\to z$ gives $F_{i+1}(z)=F_{i+2}(z)$, a forbidden gap of two. An equality at $i=1$ pushes to the case $i=2$ at a neighbor, and one at $i=B$ pulls back to $i=B-1$.

Number each non-start fiber by this full list of $M$ distinct sheets. Inside their triangle every positive permutation now advances one place cyclically, since the first $M-1$ images force the last one. From $s$ take one positive step into the triangle. Then take $M/2$ more steps inside it, either all positive or all negative along the same base route. They end on the same sheet because $M$ is even, and $1+M/2\le B$. This contradiction completes the lower bound.

## Seven crossings

Use the following directed table. Start at S and stop on first entering G. Require **exactly seven** completed rows. The puzzle can be played by giving a player only the lifted board and two marked inspection targets. Recovering a directed computation is the design objective.

| Arrow | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| Direction | S→A | A→S | A→B | B→C | C→S | C→A | C→G |
| Images of sheets 0, 1, 2 | 012 | 210 | 012 | 012 | 102 | 120 | 012 |

For example 210 exchanges 0 with 2. The actions on closed circuits depend on order. Starting at S0, the circuits using arrows (1,2) and (1,3,4,5) respectively swap 0 with 2 and 0 with 1. Doing both in the displayed order ends at S2. Reversing their order ends at S1.

**Build.** List S0, S1, S2, A0, …, G2 in station order S, A, B, C, G. For arrow $j$ and source sheet $i$, make row $3(j-1)+i+1$ from that source copy to its indicated target copy. This gives 15 stations and 21 reversible rows. The targets are **C0 at pulse 3** and **G1 at pulse 7**. Stop at any G copy, including early arrivals and wrong sheets.

An in-memory [Channel](../../maker/channel.js) construction with the 5 mm ball produced five plates of footprint 143.2 × 206.2 mm and combined nominal thickness 17.6 mm. The placed meshes decoded to the same table. The generator's ordinary Reach solver takes rows −14 and +20 to G1 in two moves. That route fails this puzzle. Supply the time rule, intermediate check and other two goal-stop marks separately. The exercise tested geometry generation and recovery, without printing or testing the event reader.

**Solution.** The sole positive arrow sequence is (1,3,4,6,3,4,7). The lifted rows are (1,7,10,16,8,11,20). The station copies are S0, A0, B0, C0, A1, B1, C1, G1. There is exactly one three-step route from S0 to C0 and exactly one four-step continuation from C0 to G1 under the first-hit rule. Endpoint inspection alone on this cover admits 96 routes to G1.

## Finite search certificate

For Seven crossings the minimum numbers of copies per station are as follows. The results refer to this instance and its exact-length mission.

| Allowed inspections including finish | 1 | 2 | 3 | 4 or more |
|---|---:|---:|---:|---:|
| Arbitrary reversible permutations | 5 | 3 | 3 | 2 |
| Commuting actions of closed circuits | 7 | 4 | 3 | 2 |

**Reduction.** Relabel sheets independently at each station along the spanning tree of arrows 1, 3, 4, 7. Fix the start copy at 0. Transport labels along the tree so each tree map becomes identity. This relabeling preserves every possible equality test on observations. Only arrows 2, 5, 6 need permutations, giving $(M!)^3$ normalized tables before any further symmetry reduction. These three maps are also the actions of the corresponding fundamental circuits based at S, allowing reversed tree paths. Pairwise commutation is invariant under a joint change of coordinates at S.

**Exhaustive test.** Enumerate both signed traversals of each row from S, halting on G or at seven steps. Among first hits at step seven the counts by number of negatives from zero through six are $(1,7,33,78,76,29,4)$. For each normalized table lift each of the 228 records. Try all 64 subsets of inspection times 1 through 6, always adding time 7. Count the records agreeing with the unique positive record at every selected time, including both station and sheet. Any adaptive verifier has one such schedule along the positive record. An imposter matching it forces the same schedule and verdict. Conversely a schedule with count one suffices.

The entries below are **minimum surviving records**, including the correct one. Each column optimizes the cover and the schedule jointly.

| Sheet maps | Tables | 1 read | 2 reads | 3 reads | 4 reads |
|---|---:|---:|---:|---:|---:|
| All on 1 sheet | 1 | 228 | 42 | 6 | 3 |
| All on 2 | 8 | 107 | 4 | 2 | 1 |
| All on 3 | 216 | 2 | 1 | 1 | 1 |
| All on 4 | 13,824 | 2 | 1 | 1 | 1 |
| Cyclic translations on 3 | 27 | 10 | 2 | 1 | 1 |
| Cyclic translations on 4 | 64 | 2 | 1 | 1 | 1 |
| Two independent bits under XOR | 64 | 91 | 2 | 1 | 1 |
| Cyclic translations on 5 | 125 | 2 | 1 | 1 | 1 |
| Cyclic translations on 6 | 216 | 2 | 1 | 1 | 1 |
| Cyclic translations on 7 | 343 | 1 | 1 | 1 | 1 |

One sheet fails even with every pulse inspected. The first positive arrow and the reverse of arrow 2 have identical observed endpoints. For five sheets a single final read works with images **41230, 32410, 32014** on arrows 2, 5, 6 respectively. The final counts by G sheet are $(10,4,95,1,118)$, with the positive route landing on G3.

For commuting triples, restrict to the orbit of sheet 0. The abelian group generated by the maps on this orbit acts freely as well as transitively. Any element fixing 0 fixes every image of 0 by commutation. Labeling by the orbit group therefore turns all three maps into translations. Through order seven the only noncyclic finite abelian possibility is the four-element group with two independent bits. Smaller orbits are covered by the smaller rows. This proves the completeness of the commuting comparison.

**Independent check.** For each lifted graph form the directed adjacency count matrix $D$ of all allowed physical traversals, including their reverses, with outgoing goal entries cleared. Let $p_i$ be the lifted station on the positive route after $i$ steps. For successive observation times $i,j$, including time zero as the known start, count the segment by $(D^{j-i})_{p_i,p_j}$. Multiply over consecutive intervals. Propagating these counts reproduced the minima above and the displayed witness distributions independently of signed-record enumeration.

## How to search other puzzles

For a given cover, pair a correct and faulty run of the same first-hit length that finish at the same lifted station. List the earlier pulse numbers at which their lifted stations differ. A fixed set of optional inspection times works exactly when it intersects every such list. An empty list proves impossibility even with continuous station reports at every pulse. This is a finite hitting-set problem. Exact length seven with one positive record makes the comparison particularly small.

For a proposed schedule, the [paired-play test](../observation/sensor_synthesis.md#test-an-assignment) avoids enumerating every record. Store each lifted station with a bit recording whether a negative has occurred. Advance pairs together, matching terminal signals on every pulse and matching lifted stations on inspection pulses and at the goal. A surviving terminal pair with different verdicts gives a counterexample and another list of times to hit. For an adaptive schedule and several correct records, different observations can lead to different later questions. A fixed hitting set then supplies an upper bound.

## Related work and limits

[Gross and Tucker](https://www.sciencedirect.com/science/article/pii/0012365X77901315) established the permutation construction for arbitrary graph coverings. [Zaslavsky's gain graphs](https://people.math.binghamton.edu/zaslav/Tpapers/bg1.jctb1989.pdf) use group labels inverted upon reversal. [Bennett](https://www.cs.princeton.edu/courses/archive/fall04/cos576/papers/bennett73.html) retains computational history to reverse a simulation. Here a weaker task permits a short history that only separates faulty passages from valid ones at specified inspections. The local injectivity argument is related to [ordered permutation branching programs, Definition 1.3](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/tr20-138.pdf#page=2). Reusing fixed physical permutations in both directions imposes the extra odd-cycle constraint.

The proposed results concern this interface and finite experiments. They establish neither priority nor a universal bound on material or control effort. A finite cover with a trusted referee can verify directed computation while leaving all the reverse paths physically available. Extending the result to another mechanism requires checking its [observations and allowed interventions](../background/universal.md), including what can happen between sampled states.
