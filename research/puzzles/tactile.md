# Crosscheck, a puzzle where each measurement moves the parts

Eight opaque capsules carry eight hidden settings. The first setting is known. A player can feel whether two neighboring settings agree, but taking that reading exchanges the two capsules. One reading may be wrong. Can the player identify every setting and put every capsule back?

**The layout changes the value of feedback.** On a straight row, a player who chooses the next exchange after each reading needs at most 16 exchanges. A player who commits to a complete sequence in advance needs 20. Connect the two ends to make a ring and both costs become 16. Every one of these bounds is sharp. The puzzles and proofs below are proposed research results. The mechanical reader is unbuilt.

## Rules that make the costs meaningful

- Use n distinct capsules at numbered stations. Capsule i starts at station i. Each has a fixed bit, either 0 or 1. Capsule 1 serves as an anchor with known setting 0. The strategy must handle all \(2^{n-1}\) assignments to the remaining capsules.
- A command chooses two adjacent stations, exchanges their occupants and returns one tactile signal. Smooth means equal, ridged means different. On the ring the last and first stations also count as neighbors. The station numbers remain fixed.
- A reading compares the two **capsules** that cross. Their bits never change. At most one returned signal may be inverted anywhere in a faulty run, even if the same pair is tested repeatedly. Exchanges themselves are reliable. No other clue is available.
- Each exchange costs one, including the return trip. Perform one at a time. Finish with every capsule back at its own station. Then set one two-position answer tab per capsule, with a single free final check. A wrong setting loses. Finding the right order up to rotation does not suffice.
- An **adaptive** player can branch on the signals. A **preset** player fixes the exact exchange sequence and length before receiving any signal, then uses all the readings to choose the answer. Compare worst-case costs with certainty required.

For a tabletop trial, a second person can put a concealed 0 or 1 under each numbered counter, handle the exchanges, and offer one of two tactile tiles after each command. They can deliberately invert one answer at a secret turn. The rule that every comparison costs an exchange is essential. No peeking or feeling a capsule directly.

## Exact command counts

| Layout | Perfect signals, either protocol | One possible inversion, adaptive | One possible inversion, preset |
|---|---:|---:|---:|
| Row, n ≥ 2 | 2(n−1) | 2n | \(2\lceil4(n-1)/3\rceil\) |
| Ring, n ≥ 3 | 2(n−1) | 2n | 2n |

The exchange count for a preset row grows roughly one third faster than the adaptive count. A closed ring removes that penalty even though no new type of reading is available. At five capsules the difference first appears, with 10 versus 12 commands.

## Try five capsules

Number the four gaps in a row 1 through 4. Calling gap 3 exchanges the occupants of stations 3 and 4. Test the first gap twice, then the second twice, and continue in order. On the first disagreement, immediately use that gap twice more. The two extra signals must be truthful because one error was already spent. With repeated signals that agree, at least one is true, so both are true.

| Gap | Readings, in order | Inferred relation | Capsule setting inferred from the left neighbor |
|---|---|---|---:|
| 1 | different, different | different | 1 |
| 2 | equal, equal | equal | 1 |
| 3 | different, equal, different, different | different | 0 |
| 4 | different, different | different | 1 |

Each pair of commands restores the local order. The answer is **0 1 1 0 1**. It took ten exchanges, including the two extra checks at gap 3. With no discrepancy it would take eight. To play the preset challenge instead, try gaps **1 1 2 1 1 2** followed by **3 3 4 3 3 4**. Track the identities now, since the occupants being compared change.

## Why the protocol works

### A graph of comparisons

Draw one vertex per capsule. Each command draws an edge between the identities that exchanged, keeping repeated edges. The truthful reading is the sum of the endpoint bits modulo two. Knowing one bit and all the true relations on a connected graph determines the other bits by propagation.

If the graph of a truthful run is disconnected, invert every bit in one component away from the anchor. All the answers remain identical, so even an adaptive player makes the same moves and cannot distinguish the two worlds. Every winning strategy therefore has a connected graph on every truthful run.

A connected sequence of transpositions that restores all identities takes at least \(2(n-1)\) exchanges, even without locality. Starting with n isolated identities, at least n−1 exchanges first join two previously separate components of the growing comparison graph. Each such exchange merges two different cycles of the current permutation, since no cycle can cross between those components. A transposition changes the number of permutation cycles by exactly one. Returning to n cycles requires at least as many splits as merges. Exchanging twice across every row gap attains the bound with truthful signals.

### What one false signal costs in a preset sequence

Compare the truthful transcripts of two distinct assignments. They differ exactly on the exchanges whose endpoints lie on opposite sides of the set of bits that changed. This set defines a **cut**. Conversely, every nontrivial cut can arise this way by choosing the side away from capsule 1.

Thus a preset sequence corrects one inversion exactly when every nontrivial cut has at least **three** exchanges across it, counted with repetitions. With one or two differences there is a received transcript within one inversion of both assignments. With three or more differences no such transcript exists. A decoder can take the unique anchored assignment differing from the received record in at most one place. The same reasoning gives a threshold of \(2f+1\) for f inversions, though the optimal schedules below concern one inversion.

### Why a straight row needs short cycles

On a row, only exchanging a pair reverses the order of those two identities. Restoration therefore makes every pair's count even. Replace every two exchanges of a pair by one undirected edge in a smaller multigraph H. Its edge count is half the cost. The three-exchange test now requires at least two edges of H across every cut. Equivalently H is connected and no single edge disconnects it. Two parallel edges can form a cycle of length two.

**The geometry forbids a chordless cycle of length five or more.** A chord joins two nonconsecutive members of a cycle. Ignore repeated edges for this argument. Suppose such a cycle exists and consider only its members. Let x be its initially leftmost member and let its two cycle neighbors y and z be initially in that order. Let v be the other cycle neighbor of y. Since the cycle is chordless and has length at least five, none of the pairs (x,v), (y,z), (v,z) ever exchange.

Throughout the run x therefore stays left of v, and y stays left of z. When x exchanges with z, z must be left of v immediately afterward. Since v never crosses z, v is always right of z. That leaves z permanently between y and v, preventing the required y–v exchange. This contradiction uses adjacency, even if other capsules enter or leave the gaps.

Every edge in H lies on a cycle, because an edge without an alternative path would disconnect the graph. If a cycle has a chord, split it into two smaller cycles and keep one containing the chosen edge. Repeating gives a cycle of length at most four containing that edge.

Start with one vertex. While any vertices remain unreached, choose an edge to a new vertex and add a short cycle containing it. If the cycle adds t new vertices then \(1\leq t\leq3\). It contributes at least t+1 new edges, since each consecutive run of new vertices needs an entry and an exit. Thus it contributes at least \(4t/3\) new edges. Summing over n−1 new vertices gives at least \(\lceil4(n-1)/3\rceil\) edges in H. Double that for the number of commands.

### Preset construction that meets the row bound

Grow the row from left to right. Each block starts at the last station of the preceding block and adds fresh stations. Gap numbers in the table are local to the block. Every block leaves the order restored.

| Fresh stations | Local gap sequence | Edges in H on local identities |
|---:|---|---|
| 3 | 1 2 2 1 3 2 2 3 | 12, 13, 34, 24 form a square |
| 2 | 1 1 2 1 1 2 | 12, 23, 13 form a triangle |
| 1 | 1 1 1 1 | Two copies of 12 |

Use as many three-station extensions as possible, then at most one smaller block. The cycles share vertices, so H is connected with no disconnecting edge. The cost in H is four per full extension and zero, two or three for the remainder. This is the rounded bound just proved.

For decoding by hand, group physical readings by the pairs of identities. If a pair disagrees, one reading within that group is wrong. Discard that group of two readings and use the other path around its cycle. In the four-reading block use the majority. All other groups must be truthful.

### Adaptive optimum on a row

The five-capsule protocol works for every n and costs at most \(2(n-1)+2=2n\). To improve it one would need a guarantee of at most \(2(n-1)\), since every restoring sequence has even length.

On any truthful run at that budget H must be a tree. The final command compares a pair that has exchanged exactly once before. Delete their edge of H and flip the bits on the side away from the anchor. Exactly two truthful reports change. In the original world invert the final report. In the altered world invert the earlier one instead. Both histories match the original run until its last command and now give the same changed answer there. The player has no command left to tell them apart. This proves the adaptive lower bound without assuming that the error branch follows the original plan after a discrepancy.

## What changes when the ends meet?

On the ring, exchange twice across **every** gap, including the seam. Every nontrivial cut of a cycle crosses at least two gaps, hence at least four reports. This preset plan costs 2n. The line proof cannot simply be reused because two capsules can reverse their linear order by going through the seam.

### Why adaptation cannot beat the ring plan

Suppose a guaranteed strategy used fewer than 2n commands. Every truthful branch would again have length exactly \(2(n-1)\) by connectivity and even length. Give each station unit spacing around a ring of circumference n. Track each capsule's *unwrapped* position, adding one for a clockwise step even at the seam and subtracting one for a counterclockwise step. Each capsule i finishes displaced by \(n w_i\) for an integer winding \(w_i\), with \(\sum_i w_i=0\).

Interpolate each exchange along its chosen gap. For any pair i,j, their position difference crosses a multiple of n just when they exchange with one another. The signed number of such crossings is \(w_i-w_j\), because the initial and final differences agree modulo n. The actual count is at least \(|w_i-w_j|\) and has the same parity.

If all windings vanish, every pair exchanges an even number of times and the adaptive tree argument above applies. Otherwise choose a and b with \(w_a\geq1\) and \(w_b\leq-1\). They must exchange at least twice. Every other capsule c participates in at least two exchanges with them in total, since

\[
|w_a-w_c|+|w_c-w_b|\ \geq\ |w_a-w_b|\ \geq\ 2.
\]

These bounds already consume \(2+2(n-2)=2(n-1)\) commands. Thus each such c participates exactly twice, there are no exchanges between two such capsules, and a and b exchange exactly twice.

Take the last command involving a capsule c outside the pair a,b. At most one command follows it. Otherwise both exchanges of a and b occur consecutively at the end. They traverse the same gap in opposite directions, so deleting them leaves a restoring sequence with unchanged windings. Now a and b still have different windings but never exchange, contradicting the crossing bound.

Flip only c's bit, or flip all other bits if c is the anchor. This changes exactly its two reports. As in the row proof, invert the later one in the original world and the earlier one in the alternative. There is no time to distinguish the resulting histories. If one command remains, only the transposition restoring the current permutation is possible, and that transposition compares a and b, whose relation is unchanged. Thus the worst-case adaptive cost on the ring is also 2n.

## Independent small-instance checks

These mathematical enumerations ran in memory. A **word** below is a sequence of gap numbers whose permutation is the identity. Different words count separately, including reversals. For each even length, enumerate half-words from home, grouping by their resulting permutation. Every restoring word occurs once by joining a half-word to the reverse of another in its group. For every nonzero anchored bit pattern count the unequal comparisons in the two halves together. Retain a word if the smallest count is at least three. This checks the schedules without using the short-cycle bound.

| Row size | Lengths examined | Restoring words in that order | Correct one inversion |
|---:|---|---|---|
| 2 | 2, 4 | 1, 1 | 0, 1 |
| 3 | 4, 6 | 6, 22 | 0, 8 |
| 4 | 6, 8 | 115, 849 | 0, 16 |
| 5 | 8, 10, 12 | 4,234, 53,764, 715,164 | 0, 0, 26,058 |
| 6 | 10, 12, 14 | 258,705, 5,003,581, 100,875,941 | 0, 0, 272,706 |

On rings of sizes 3, 4 and 5, the corresponding runs found zero successful preset words at \(2n-2\), followed by 150, 1,136 and 6,260 at \(2n\).

A separate search checked adaptive feasibility on rows of sizes 2–6 and rings of sizes 3–6. A node stores the current permutation, remaining budget and sets U and F of anchored assignments with the fault unused or spent. Initially all assignments are in U. For the chosen pair and received response, let C be the set of assignments predicting that response. After swapping the occupants, update

\[
U'=U\cap C,\qquad F'=(F\cap C)\cup(U\setminus C).
\]

Accept when the permutation is home and the union contains one assignment. Otherwise seek a gap for which every nonempty response branch can finish within one fewer command. This test rejected \(2n-2\) and accepted \(2n\) throughout. The [hidden-state note](../background/hidden_state.md) explains the general guarantee.

## Building and trying to break it

A possible reader uses two covered wells in a rotating carrier. A half-turn exchanges the selected capsules. A differential follower contacts a hidden height on each capsule, sending one tactile indication for equal heights and another for unequal heights. A common change in both heights must remain unobservable. Conceal the direction of any difference. The reader may have to lift the capsules clear of neighboring wells during exchange. This is a mechanism proposal, with no clearance or force proof.

For a faulty demonstration, a referee can invert a signal. A physical device could instead spend a one-use inversion flag. Neither version models an unlimited stream of accidental errors. Verify a known reference capsule, all four equal and unequal input combinations, both approach directions and repeated exchanges. Check whether a player can read a pair before committing to the swap, move a capsule to a nonadjacent station, feel an absolute height, identify the programmed false report, or test an answer tab separately. Each of those observations or actions changes the game. Check that the marked identities return to their actual stations. If the pieces also carry strings, restoring the permutation may leave a [tangle](../words/tangles.md).

For further discovery, compare other station layouts, asymmetric costs for the seam and multiple allowed faults. The preset cut criterion still applies to any legal sequence of identity exchanges. A desired comparison graph needs a physical schedule that realizes it. The adaptive bound and the short-cycle proof require their specific hypotheses.

## Related work and scope

[Butler, Mao and Graham](https://mathweb.ucsd.edu/~ronspubs/10_04_liar.pdf) study binary equality questions with lies in adaptive and preset majority games. Crosscheck asks for every bit, constrains where comparisons can occur, moves the compared objects and requires restoration. [Firman and colleagues](https://jgaa.info/index.php/jgaa/article/view/3053) study realizability of prescribed adjacent swaps. Their non-separability condition is related to the order obstruction above. [Cyclic adjacent sorting](https://www.sciencedirect.com/science/article/pii/S0020019016300904) studies seam exchanges in permutation problems. [Hebert and colleagues](https://authors.library.caltech.edu/records/t60xc-s6g82) investigate choosing tactile contacts for localization.

The proposed contribution is the combination and the cost comparison under precisely these rules. The sources establish related ideas. No historical priority claim is implied. For other types of fixed-secret questions see [Information in physical puzzles](../background/information.md).
