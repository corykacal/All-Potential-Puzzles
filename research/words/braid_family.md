# Spindle | A finite bead puzzle for an unbounded crossing record

[Play](#play) · [The bead mechanism](#the-bead-mechanism) · [Exact transfer theorem](#exact-transfer-theorem) · [A 79-step challenge](#a-79-step-challenge) · [Reproduction checks](#reproduction-checks) · [Physical limits](#physical-limits)

**Six labelled beads suffice to preserve the exact minimum of an entire family of puzzles whose records grow without bound.** The beads forget some histories. The reason they still preserve the minimum is that a successful walk can be rearranged at equal cost. A coarser display can give a genuinely wrong minimum. One instance takes 43, 63 or 79 steps depending on which display is attached. The eight-bead version makes the mathematics transparent. The [six-bead version](#six-beads-and-shorter-scripts) cuts the physical work.

This is a proposed combination of [synchronized tracks](../travel/height_bounds.md), [two-bead topology](../background/topology.md#two-beads-on-a-cross) and [order-sensitive cancellation](tangles.md). The theorem and finite examples below are project analyses. No physical prototype, formal proof assistant check or claim of historical priority is implied.

## Play

Use two rows of integer heights P and Q. Each row starts at 0, ends at $H$, changes by one per index and stays strictly between 0 and $H$ internally. Both markers begin at their first indices. On every step, advance or retreat **each** marker one index, independently, keeping their new heights equal. Finish at both last indices.

Put two gates on each row. A gate at index $i$ lies between $i$ and $i+1$. Crossing P's gates in forward index order prints **a** then **A**, and Q's print **b** then **B**. Crossing backward reverses case. No marked P edge may use the same height band as a marked Q edge. This ensures at most one emission per step.

Choose an objective.

* **Ordinary.** Reach the finish.
* **Cancellation.** Also clear the record. Opposite cases of the same letter cancel when adjacent, in either order. Repeat until nothing more cancels.
* **Bead display.** Execute the bead operation for every gate and finish with all bead labels restored. The full edition needs no written letter record.

Count one paid step per synchronized event. A separate physical score below also charges the bead strokes. The final score matters, even when an intermediate arrangement looks solved.

## The bead mechanism

Place $m$ distinct beads at tips $0,\ldots,m-1$ of a star. An extra tip $*$ and the center are empty. A transfer from an occupied tip to the empty one slides its bead first to the center and then outward. These are two strokes. To exchange tips $i,j$, move **the vacancy** along

$$
*\longrightarrow i\longrightarrow j\longrightarrow * .
$$

This sends bead $i$ to the spare, bead $j$ to $i$, then the spare bead to $j$. Six strokes exchange two labels and reset the spare.

### Why the order becomes visible

For $m=3$ the four-arm star can be a perpendicular cross. At rest three tips are occupied. The vacancy graph is a complete graph on four tips, with each edge subdivided by the intermediate stop at the center. Triangles $*01*$ and $*02*$ physically exchange labels $(0,1)$ and $(0,2)$. Their commutator restores the vacancy but cycles the three beads. This changes the two-bead example, where indistinguishable triangle routes could leave the same final labelling after a commutator.

There is a continuous check for this three-bead picture. Use unit arms, centers exactly on the cross, no lift and equal disks of diameter $1/2<d<1$. First ignore labels. Three disks cannot lie on one arm. If all three occupy distinct arms, divide all three radii by the second-largest radius and cap each result at one. Interpolate the radii linearly. No pair gets closer because arm angles are at least $90^\circ$. If two disks occupy the same arm, leave the inner one alone and move the two outer disks to their tips. Then move the inner disk to the center. It moves away from the outer disk on its own arm and stays at least one from the other tip.

At a center position the two other beads must occupy different arms. Both rules converge to the same motion there, fixing the central bead and moving the others to tips. All steps fix the skeleton where two beads are at tips and the third is on a different arm or at the center. This gives a strong deformation retraction onto the subdivided complete graph. Tracking labels along a triangle gives the exchange above. The proof concerns the cross only. The larger stars below use specified transfers.

### Program the star with two reflections

Number the occupied slots modulo $m$. On a P gate send each bead at slot $j$ to $-j$. On a Q gate send it to $1-j$. Both are involutions, so the reverse gate undoes the operation. Every reflection decomposes into disjoint exchanges. Perform these in the printed order, reversing the exchange sequence and vacancy routes for the return direction.

| Beads | P gate exchanges | Q gate exchanges | Order of **abAB** |
| ---: | --- | --- | ---: |
| 3 | 1–2 | 0–1 | 3 |
| 4 | 1–3 | 0–1, 2–3 | 2 |
| 8 | 1–7, 2–6, 3–5 | 0–1, 2–7, 3–6, 4–5 | 4 |

In chronological order a P then a Q gate sends $j$ to $j+1$. Hence **abAB** sends $j$ to $j+2$, with order $m/\gcd(m,2)$. Use the **eight-bead** row for the exact transfer. A compact equivalent display is a single marker at slot 0 of an eight-position dial, moved by the same two reflections. The equivalence for finishes follows below.

## Exact transfer theorem

For every pair of rows and gates satisfying the play rules, the eight-bead and cancellation objectives have the same reachability and minimum cost. This holds for **any nonnegative cost per undirected position edge**, including a charge for the number of exchanges. More strongly, any successful bead walk can be rearranged into a cancellation solution using exactly the same undirected edge multiplicities.

### 1. Turn the record into one winding number

Each marker has a bit equal to one precisely between its own two gates. A P emission changes the first bit and a Q emission changes the second. The bits start and finish at 00. The record therefore follows the four edges of a square. Cancelling an inverse pair erases an immediate return. A reduced walk around a square cannot change direction. Consequently every complete record reduces to $(abAB)^k$ for a signed integer $k$, with negative powers read in reverse with inverted letters.

Count $+1$ on **b** and $-1$ on **B** only while P's bit is one. This counts the signed crossings of one edge of the square, hence gives $k$. The true goal is $k=0$. The eight-bead goal is $2k=0\bmod 8$, or $k=0\bmod 4$. Each completed record induces a rotation, so checking the destination of one specified bead also suffices.

### 2. Simple routes and cycles carry at most two turns

Draw the position graph with the two indices as Cartesian coordinates, P horizontal and Q vertical. Each step is a diagonal across a unit square. Both diagonals cannot coexist in one square. That would require all four corners to have equal row heights, contradicting the unit change. Thus this straight-line drawing is planar. Only start and finish touch the rectangle boundary, by strict endpoints.

Draw two horizontal segments, each joining the two P gate half-indices at a Q gate half-index. No segment end lies on a graph edge because that would cross two gates at once. The signed crossing count of the first segment minus that of the second is exactly $k$.

A simple cycle is a Jordan curve. Along either test segment, entries and exits alternate, so the signed sum has absolute value at most one. The difference therefore has absolute value at most two. A simple start-to-finish route can be closed along the rectangle boundary without touching a test segment, giving the same bound. This is the step that uses the two-row geometry.

### 3. Reorient cycles and put the walk back together

Erase closed subwalks successively, retaining each erased simple cycle, until only a simple start-to-finish route remains. Call its winding $r$. The original walk consists, as an edge multiset, of this route and cycles of winding $0,\pm1,\pm2$. Suppose there are $u$ cycles of absolute winding one and $v$ of absolute winding two.

If the original total is zero we are done. Otherwise it is a nonzero multiple of four. Thus $u+2v\ge4-|r|\ge|r|$, since $|r|\le2$. We can orient the cycles to contribute exactly $-r$.

* When $u>0$, the possible signed sums fill the interval from $-u-2v$ to $u+2v$ in steps of two. The ones fill a parity interval of width at least two, and shifting it by four at a time for the twos leaves no gap in that parity. The original total was even, so $-r$ has the required parity.
* When $u=0$, the sums range from $-2v$ to $2v$ in steps of four. All are congruent to $2v$ modulo four. The original total being a multiple of four gives precisely $-r\equiv2v\bmod4$.

Reversing a cycle preserves the in-degree minus out-degree at every vertex and keeps all undirected support connected. The directed edge copies therefore admit an Euler trail from the original start to finish. Its signed crossings sum to zero, so its record clears. Its cost is unchanged by reversibility. Conversely any cancellation solution restores the beads. This also gives a constructive recovery method when the display accepts a nonempty word.

**Limit.** The display does not recognize every individual record correctly. For instance, take [Reprise](tangles.md#reprise-requires-returning-to-a-position) and insert three reverse laps at its junction. The 39-step walk reduces to $(abAB)^4$. It restores all eight beads. A different orientation of the same laps can clear the word. Directed latches, one-way exits used mid-route, budgets depending on order, shared gate bands or a third synchronized row need fresh proofs.

### What a common puzzle model can preserve

Let $M(w)$ count traversals of each undirected position edge in a walk $w$. The theorem proves equality of the **sets of attainable vectors** $M(w)$ for the two goals. This gives more than a single shared optimum. Any acceptance condition and score that factor through $M$ can be added to both editions, including a cap per edge or a requirement to visit an unordered set of checkpoint vertices. Visits to a given vertex follow from the incident edge counts and the fixed endpoints. If first arrival ends play, the starting witness uses the terminal's sole edge only once, so the reordered walk must also finish on first arrival.

For comparison, [trace lifting](../background/lifting.md#2-local-test-and-theorem) matches every observed event in sequence. Spindle's reconstruction can change the next move and even reverse a loop already played. It is an offline transformation of a completed solution. The 39-step counterexample rules out equality of winning gate records, and a player cannot in general repair an accepted trace without replaying it. [Behavioral comparison](../background/behavior.md) and [replacement inside another mechanism](../background/replacement.md) ask stronger questions. A selector reacting to the first letter or a checkpoint order can distinguish the editions.

The [135-beat history certificate](../observation/history_proof.md) uses a different small memory. It attaches signed prices to a parity lift on a specific three-track graph. Spindle instead uses a planar two-row drawing and reorders cycles. The two arguments have different hypotheses. The planarity proof cannot be applied to that three-track instance merely because its emissions also run around a square.

## Six beads and shorter scripts

The proof uses only the **order of the commutator** in the display's permutation group. Any two fixed permutations whose commutator has order four give precisely the same acceptance test. This allows a smaller star and fewer transfers. Label six beads 0 through 5, with a seventh tip for the spare.

| Emission | Bead destinations in cycle notation | Vacancy route | Transfers |
| --- | --- | --- | ---: |
| a | $(1\,2\,3\,4\,5)$ | * → 5 → 4 → 3 → 2 → 1 → * | 6 |
| b | $(0\,1\,2\,4)$ | * → 4 → 2 → 1 → 0 → * | 5 |

For uppercase emissions **reverse** the indicated vacancy route. Here direction matters. Applying **abAB** in chronological order exchanges 0 and 5 and cycles $1\to3\to4\to2\to1$. Its fourth power is the first positive power restoring all labels.

### How small can this display be?

Assume one fixed permutation per letter, its inverse on reversal, and acceptance by restoration of every label. To read winding modulo four on all square words, the commutator must have order four. A commutator is even. An order-four permutation needs at least one four-cycle, which is odd, and another disjoint even-length cycle to restore even sign. At least six labels are necessary. This bound does not apply to a dial with a different acceptance rule.

There is also a sharp stroke bound for fixed vacancy scripts returning the spare after each letter. A script of $k$ transfers moves at most $k-1$ distinct nonspare labels. Neither generator can move at most three labels. Otherwise its commutator is a product of two conjugate transpositions or of two three-cycles, up to inverses. These have support at most five unless the three-cycles are disjoint, in which case the product has order three. Thus each script needs at least five transfers.

If both use five transfers they must each visit four different nonspare slots exactly once, giving two four-cycles. With at least three shared slots their union has size at most five. With zero or one shared slot they commute or have a three-cycle as commutator. With exactly two shared slots, rename them 0 and 1. In each cycle they can be adjacent or opposite. Write the first cycle as $(0\,1\,2\,3)$ or $(0\,2\,1\,3)$ and the second as $(0\,1\,4\,5)$, $(1\,0\,4\,5)$ or $(0\,4\,1\,5)$. Direct multiplication gives only the following nontrivial cycle lengths.

| Shared slots in the two generators | Lengths in their commutator |
| --- | --- |
| Adjacent in both, either direction | 2 and 2 |
| Adjacent in one, opposite in the other | 5 |
| Opposite in both | 3 and 3 |

So at least one script needs six transfers. The displayed pair attains $(6,5)$, and exchanging the roles attains $(5,6)$. This bounds the design space even when extra slots are available. It assumes all transfers cost two strokes, with no sharing of partial scripts across letters.

## A 79-step challenge

Use these two rows. Spaces separate entries. Gate indices start at zero and refer to the edge immediately after that index.

    P   0 1 2 3 4 3 4 5 6 5 4 3 2 1 2 1 2 3 4 5 6 7
    Q   0 1 2 3 2 1 2 3 4 3 2 1 2 3 4 5 4 3 2 1 2 3 4 5 6 7

| Row | First gate | Second gate | Lower heights of marked bands |
| --- | ---: | ---: | --- |
| P | 5 | 13 | 3 and 1 |
| Q | 14 | 20 | 4 and 2 |

The position graph has 90 vertices and 95 undirected edges. The start component has 89 vertices. One equal-height pair is isolated. The small displays admit shortcuts on exactly the same tracks.

| Objective | Reachable states from start | Minimum shared steps | One optimal record | Minimum steps plus bead strokes |
| --- | ---: | ---: | --- | ---: |
| Ordinary | 89 | 43 | abABabAB | 43 |
| Four beads, mod 2 | 178 | 43 | abABabAB | 115 |
| Three beads, mod 3 | 267 | 63 | abABabABabAB | 135 |
| Eight beads, mod 4 | 356 | 79 | abABabBAbaBAbB | 379 |
| Six beads, mod 4 | 356 | 79 | abABabBAbaBAbB | 231 |

States here are measured between completed gate operations. The weighted minima were computed separately. The 79-step witness has six P gates and eight Q gates. The eight-bead edition takes $79+6(6\cdot3+8\cdot4)=379$ events. The six-bead edition takes $79+2(6\cdot6+8\cdot5)=231$. Exchanging its two scripts gives a weighted minimum of 235. Every fixed order-four vacancy program requires at least one of those two cost vectors componentwise, so 231 is optimal within that class.

### Witnesses

Read **f** as both indices forward, **r** as both retreat, **x** as only P forward while Q retreats, and **y** as only Q forward while P retreats. Ignore spaces.

    43   fffyyfffyy yfffxffyyr yyyfffxfff xxxxxfxfff fff
    63   fffyyfffyy yfffxffyyr yyyfffxfff xxxxxfxxxx xrrrryryyy yfffffxfff fff
    79   fffyyfffyy yfffxffyyr yyyfffxfff xxxxxrrrrx xxxfxffffy yyyyrrrrrx xxxfxffffy yyyffffff

## Reproduction checks

The finite results were obtained in memory. These instructions specify independent ways to recompute or challenge them.

1. **Count positions.** List every pair of equal-height indices, then try all four signed index updates. Reject out-of-range indices before lookup. Sum degrees and divide by two. Visit the start component before adding any record.
2. **Search with actual bead labels.** Begin with all labels in order. On each marked edge execute the slot exchanges or directed vacancy script and otherwise copy the permutation. Breadth-first search gives the shared-step counts. Dijkstra's algorithm with cost one plus twice the number of transfers gives the last column. Only inspect the target when both rows have ended and all labels are home.
3. **Use a different representation.** Lift each reachable position to four residues of the signed crossing count in step 1 of the proof. The minimum terminal distances for residues $0,1,2,3$ are respectively **79, 63, 43, 59**. Checking distances on every edge gives lower-bound potentials. A path attaining the bound completes a certificate.
4. **Remove the modulus entirely.** The independent [neutral-pair table](tangles.md#a-certificate-that-fits-in-a-finite-table) on all 90 vertices, including the isolated one, has 2,770 finite ordered entries counting the diagonal. Its start-to-finish entry is 79. Charging 19 and 25 for P and Q gate edges respectively gives 379. This calculation uses inverse enclosures and concatenation, with no limit on stack depth.
5. **Small census.** Set $H=4$. Enumerate all strict rows with at most four changes of direction, including the straight row. There are 12. Take unordered pairs with repetition, choosing a fixed order for the two gate assignments. Choose two distinct increasing edge indices per row and reject overlap of marked height bands. This retains 18,425 assignments. The mod-four minimum equals the ordinary one in 15,161 cases, exceeds it by four in 1,760, by six in 192 and by eight in 48. Another 1,264 are blocked. Smaller moduli happened to agree on this census. The height-seven example demonstrates why that observation alone was insufficient.
6. **Enumerate six-label displays.** Use every ordered pair of permutations, including repeated ones. For each label apply the first, the second, then their inverses in the same order. Exactly 92,160 of the 518,400 pairs give a commutator of order four. No symmetry reduction is used.

## Physical limits

A tabletop version can use marked paper tracks, two index markers and flat labelled disks on a star board. A slender guide pin under each disk can constrain the center. Provide enough room for the disk body and prevent lifting if physical captivity is wanted. For nine equally spaced tips at radius 18 mm, the nearest approach of a moving center on one spoke to a different parked tip is $18\sin40^\circ>11.57$ mm. A 10 mm disk leaves over 1.57 mm nominal body clearance. The bound covers the prescribed transfers with all other beads parked. It excludes pin play, walls and fingers.

The transfer script and gate order are tabletop rules. A passive free star permits unauthorized swaps. A mechanically enforced build would need a selector admitting only the commanded spoke pair, detecting completion before the track moves again, preserving the vacant spare between exchanges and reversing partially completed operations safely. Test those constraints before claiming automatic enforcement. The mathematical result concerns the stated legal movements, independent of the board material.

For background, [Ghrist's graph configuration spaces](https://arxiv.org/abs/math/9905023) distinguish the motion of several particles from the track itself. [Wilson's graph puzzles](https://www.sciencedirect.com/science/article/pii/0095895674900987) study permutation transport by moving a vacancy. The exact modulus and reorientation argument here depend on the four-edge record square and the two-track drawing.
