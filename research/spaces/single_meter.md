# One travel limit and the obstruction to finite mergers

Suppose each connected component of every **critical horizontal section** of a finite polyhedral maze in three dimensions has at most one hole. Allow all timed motions with a single bound on total vertical travel.

**If only finitely many solution components exist at a given budget, none of those components can ever merge as the budget increases.** In fact they correspond exactly to affordable reduced walks on the Reeb graph. This holds at arbitrary travel budgets, even if some solutions take large vertical detours.

So a [two-circle merger](twin_bound.md#two-circles-that-merge) with just one meter requires a more complicated section. The theorem also covers some sections with arbitrarily many holes, specified below. It leaves the general one-meter question open.

Finiteness at the earlier budget matters. A contractible housing below alternates **forever** between one component and countably infinitely many, and each infinite family merges at the next change.

## What the player can do

The space of legal centers is a compact finite polyhedron $Q\subset\mathbb R^3$. Translate from $p$ to $q$ in $Q$, staying within $V_z\le L$ for a finite cap $L\ge0$. Contact, waiting and any number of reversals are legal. A rigid rotation lets any one linear projection play the role of height. Reverse a solution to reset. The question is whether one successful play can be deformed to another through successful plays at this cap. Use the uniform topology on paths timed on $[0,1]$ with endpoints fixed.

Triangulate with the marked positions as vertices. Use all distinct vertex heights as critical levels, including the endpoint heights. Extra levels can be inserted. The sufficient condition above concerns this finite list for one such triangulation. A hole means a bounded complementary component in the plane of a connected section.

## A housing that changes its answer infinitely often

Use this union of boxes for the legal centers.

* Start at $(0,0,0)$ and finish at $(12,0,0)$ on a floor box $[-4,16]\times[-4,4]\times[-1,0]$.
* Take two local origins at $(0,0)$ and $(12,0)$. In each local frame run a shaft with footprint $[-3,-2]\times[-1,1]$ from height zero through three.
* Above each shaft allow the square ring $1\le\max(|x|,|y|)\le4$ from three through four, using local coordinates. Cap it with the full outer square from four through five.

Expand every box by the same cube of half-width $1/8$ and translate that cube at fixed orientation inside the union of expanded boxes. The [grid argument](../universal/universal_axes.md#a-sharp-cutoff-and-physical-examples) recovers exactly the specified legal centers. Both regions have connected interior and are contractible. Each capped ring retracts upward to its solid top and each joins a shaft along a rectangle. The two shafts attach separately to the floor along rectangles. This gluing argument works also for the expanded boxes, where the joins have thickness.

| Budget | Number of solution components |
|---|---:|
| $0\le L<6$ | 1 |
| $6n\le L<6n+2$, integer $n\ge1$ | Countably infinite |
| $6n+2\le L<6(n+1)$, integer $n\ge1$ | 1 |

A trip to one ring and back costs six. While there, any winding count costs nothing. Two extra units let the player reach the cap and erase that winding. The subtlety is that winding can also move between repeated visits. At budget twelve, winding twice on one side in two trips can be combined and erased. Winding once on each side in consecutive trips cannot. The proof below checks arbitrary plays and changes of itinerary.

## Exact words for every finite polyhedral housing

Make a vertex for each connected component $V$ of a critical section. For every intervening open band use one edge for each connected component $E$ of a middle section. Its length is the height gap. The [simplex lines](../universal/universal_axes.md#moving-a-point-to-a-nearby-level) identify each open band with its middle section times the open height interval. They give continuous endpoint maps $E\to V$ at both ends. Thus $Q$ is a graph of spaces formed by attaching the closed cylinders using these maps. Indeed the cylinder quotient maps continuously and bijectively to $Q$ by the line construction, hence homeomorphically by compactness. The underlying graph is a subdivided [Reeb graph](https://arxiv.org/abs/1501.04147).

Choose a basepoint in each vertex and edge space. Choose paths inside each vertex space from its basepoint to each incident endpoint image of an edge basepoint. Also fix paths for the two marked positions. Each oriented edge now has a standard crossing between vertex basepoints. Write $\phi_-,\phi_+$ for the induced endpoint homomorphisms on fundamental groups, transported by the chosen paths in traversal order.

A word consists of an edge walk from the start vertex to the end vertex and an element of $\pi_1(V)$ at **each visit**, including both ends. Its price is the sum of edge lengths with repetitions. Use only words costing at most $L$, including during the following reversible moves.

1. Write each vertex element as a loop word in a free basis. Use ordinary free reductions and insertions. These groups are free because the sections are finite planar polyhedra.
2. Transfer an edge loop $h$ by the replacement $\phi_-(h)\,e \leftrightarrow e\,\phi_+(h)$.
3. Insert or delete $e\,1\,\bar e$, a trip across an edge and straight back with trivial intervening vertex element. Split or multiply the adjacent vertex words as needed.

**Claim.** Word classes correspond naturally to solution components. The claim uses no restriction on the number of holes or the endpoint maps.

**Realization.** Use the chosen standard crossings, horizontal loops and endpoint paths. Move 2 slides a loop through the cylinder, with the crossing still monotone in height. Move 3 retracts a path followed by its reverse. These moves, ordinary horizontal homotopies and rescheduling use at most the greater price of the two words.

**Extraction.** Project a play to the graph. On each maximal open time interval away from vertices it stays inside one open edge. Call the interval a traversal if it ends at the opposite vertex from where it began. There are only finitely many traversals since each consumes its height gap. Mark an interior time of each. Between marks the projected path stays in the open star of a single vertex, including that vertex but excluding the far endpoints of all incident edges. Project the corresponding physical piece to that vertex space by sliding cylinder points to the near end. Use a path in each $E$ from its basepoint to the marked coordinate to close up the resulting vertex words with the chosen connectors. Changing this path transfers an edge loop. Moving a mark within its traversal transports the closing path along the traversal in $E$, giving the same class.

The original play lies in the component of this word. Insert waits at the marks. On each star piece interpolate heights toward its vertex level along the cylinder lines, fixing points already in the vertex space. Fill the waits with the straight segments between the displaced ends on the original marked lines. For interpolation fraction $u$ the star pieces cost $(1-u)$ times the old variation and the inserted segments cost $u$ times the walk price. This is continuous even for infinitely many small excursions. The star projection is continuous on each open star by the cylinder quotient, and the finitely many compact path pieces stay away from the excluded ends. At completion slide each crossing to its chosen basepoint in $E$ while adding the endpoint tracks in the vertex spaces. This gives the stated realization.

**Why the word is locally constant.** Keep the marks of a particular play. All sufficiently close plays still have those marks inside the prescribed edge cylinders and all intervening compact pieces inside the prescribed open stars. The same tentative word is obtained, since marked coordinates can be joined by short paths in $E$ and nearby paths in a finite polyhedron are homotopic with their short endpoint tracks. For instance interpolate in a retracting neighborhood and project back.

A nearby play might no longer visit a vertex expected between two marks. In any one open-edge interval the marks switch between the two stars. Remove consecutive marks in that interval in pairs. The intervening piece stays entirely in the cylinder, so its projected track transfers to the other end by move 2. Move 3 now cancels the spur. This gives exactly the tentative word with those marks removed, since the new star projection uses that same track at the other end. The price only decreases in each such reduction. The parity of the marks in an interval records whether its ends are opposite, since an unmarked piece cannot contain two different graph vertices. What remains is ordinary extraction. Thus the word class is locally constant. Applied to standard realizations extraction returns their own classes. This proves the claim, even for connected components rather than just path components.

This is a budgeted version of the [fundamental groupoid gluing method of Brown](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/brownvk.pdf). Ordinary homotopies in the whole housing could insert spurs of unbounded cost. The proof keeps the cap during every move.

**Return to the example.** Each visit from the floor to a ring and back uses at least six. Inside that visit every trip to the cap can be deleted after combining adjacent windings, since the cap is simply connected. Floor excursions below zero and excursions above the cap also erase. If $6n+2\le L<6(n+1)$ at most $n$ ring visits remain. Erase their windings one at a time by a two-unit spur to the cap using move 2, then cancel all trips. For $6n\le L<6n+2$, take $n$ visits alternating between the two rings with nonzero windings. No additional spur fits, the shafts carry no loop, and no adjacent inverse pair has a trivial middle label. The winding choices therefore distinguish infinitely many components. Countability follows from the word description.

## The obstruction to finite mergers

Assume free bases and connecting paths can be chosen so every generator of every $E$ maps at each end to **one positive basis letter or the identity**. Multiple generators may have the same image.

This holds whenever each critical section component has at most one hole. In each $E$ use a free basis of positively oriented simple loops with attached base paths. For example retract to an embedded graph and take the fundamental cycles of a spanning tree. The simple part at any nearby interior height is still a simple plane curve, varying through embeddings. At the endpoint its limit has winding zero or one about a point in the hole of $V$. Indeed that point is off the limiting curve, and sufficiently close approximations have the same winding. The attached base paths cancel from the winding calculation. Winding identifies the group of a one-hole section with $\mathbb Z$. There is no restriction on the number of holes in the middle sections.

Forget all loop labels and freely reduce the edge walk. This reduced walk cannot change even at unlimited budget. All unlabeled realizations with that reduction are equivalent at their original common cap by deleting spurs. We show that above each affordable reduced walk there is either one class or countably infinitely many.

Fix any word with $N>0$ vertex letter occurrences, retaining their signs. Let $W_k$ repeat each individual letter $k$ times in its own place. This leaves the price unchanged. Suppose $W_k$ and $W_m$ are equivalent for positive integers with $k>mN$. We prove that the original word is equivalent to its unlabeled version.

Expand the equivalence into individual letter moves. Trace each occurrence from one line to the next. A transfer transmits a letter with unchanged sign or starts or ends it if one image is trivial. A free cancellation joins opposite letters, as does a free insertion. A spur changes no letters. These tracks are paths or cycles. Keeping any selection of **whole tracks** gives a valid sequence between the retained subwords, since deleting an unused move leaves an identity or the same edge insertion or deletion. Tracks with both ends on the input join opposite signs. Others from the input end at a free termination or at the output.

We can retain exactly one copy at each original input position and none at the output. Make a directed graph on the $N$ input positions and an extra vertex $*$. For each input-to-input track draw an arrow from its positive to its negative position. For a track ending freely draw an arrow from the positive position to $*$ or from $*$ to the negative position. Ignore the at most $mN$ tracks to the output.

Demand net outflow $+1$ at each positive position and $-1$ at each negative one, balancing at $*$. These demands have an integral solution using the arrows. To see this, any set with no outgoing arrow must have nonpositive total demand. For a set excluding $*$, giving every arrow one unit already realizes **$k$ times** the demands except for at most $mN$ omitted ends. A positive integer total would require at least $k$ omissions. For a set containing $*$ apply the reversed inequality to its complement with no incoming arrows. This cut criterion suffices by integral max flow, connecting a source to supplies, deficits to a sink and giving each ordinary arrow capacity larger than the total supply. Since every nonstar position has only incoming or only outgoing arrows, each is used exactly once. Retaining those tracks proves the assertion.

Consequently if any word resists erasure, the choices $k=(N+1)^j$ distinguish infinitely many components at the same price. If there are only finitely many components, every word erases. Distinct components then have distinct reduced walks forever. This proves the obstruction.

**Every pair of budgets.** For $A\le B$ count just the components at $B$ containing solutions already possible at $A$. Above each reduced walk affordable at $A$, the answer is one or countably infinite. Indeed the repeated words still cost at most $A$, and their equivalences need only hold at $B$. Thus if the total image size is finite it equals precisely the number of reduced walks at $A$. This is also a rank formula for the map on ordinary degree-zero homology over any field. The capped rings illustrate the difference. At twelve units there are infinitely many components, yet the solutions from six units have just one image component there.

## How long can a possible merger take?

Keep the same positive-letter hypothesis. Let $R$ be the sum of free ranks over vertex spaces and $d$ the maximum height gap, zero if there are no edges. Take two solutions at cap $L$. **If they can ever merge, they merge by $L+2Rd$.** This bound is sharp. In particular an infinite set of expensive detours can keep producing new components, but the additional allowance needed for any particular possible merger is uniformly bounded.

For each edge list its pairs of generator images at its two ends. Use $0$ for an empty image and include $(0,0)$. At each vertex start with its generators and zero as separate classes. Whenever two pairs on one edge agree up to current equivalence at one end, identify their images at the other end. Continue until stable. There are at most $R$ effective identifications.

After step $j$, equivalent letters at a vertex can be exchanged at price overhead at most $2jd$. Indeed insert a spur to the other end of the edge, slide the first letter there, replace its image by the already equivalent image and slide back. This works also for empty images and inverses. For a chain of exchanges reuse the same allowance, since all the extra travel vanishes after each exchange.

Replace each generator by its class, dropping the class of zero. The surviving pairs on each edge now form a partial bijection. In this quotient orient the rules as follows.

* Delete adjacent inverse letters and adjacent inverse edges.
* Whenever possible slide a letter immediately following a crossing to just before it.

These rules terminate by length, then the number of ordered edge-before-letter pairs. They have a unique irreducible result. Disjoint reductions commute. Overlapping inverse cancellations agree. If a crossing precedes two inverse letters, sliding one permits sliding both and then cancelling. If two inverse crossings precede a movable letter, it can slide back through both and return unchanged. This exhausts overlaps, so induction on the decreasing measures proves uniqueness. This is the special partial-bijection case of a [graph of groups normal form](https://www.math.uni-kiel.de/algebra/de/weidmann/research/material-research/fold-pdf#page=6).

Every original move preserves the quotient normal form, so a possible merger requires equal normal forms. Conversely lift reductions one at a time using chosen representatives. Before each slide exchange for the required actual generator image and afterwards change back to the chosen representative of its class. Remove all letters identified with zero at the start. Each lift uses at most the proved overhead, and the quotient reductions never increase travel. Both words thus reach the same representative within the claimed bound.

For sharpness use a square annulus from height zero to $Rd$, filled by a disk at the top. Subdivide at gaps $d>0$ and add a full slab of depth $d$ above the disk. There are $R$ one-hole vertex sections. Different winding numbers between fixed points in the bottom annulus have price zero. Changing winding requires reaching the disk and returning, exactly $2Rd$.

## Deciding the exact count with at most one hole per critical component

For rational lengths and cap there is a terminating algorithm with no bound on winding numbers. Enumerate the finitely many affordable walks, including backtracks. Give each visit to a one-hole vertex one integer slot. A relation between two walks is represented by a partition of their input and output slots together with a special symbol $*$. In each block other than the one containing $*$ require the sum of inputs to equal the sum of outputs.

* Usually each slot is paired with its unchanged copy. Transferring any power of a generator present at both ends combines both slot pairs into one block. A generator seen at just one end releases that pair to $*$.
* Deleting a spur combines the two outer slots with the merged slot. A middle slot forms its own block, forcing zero. Insertion reverses the relation. Omit all slots of simply connected vertices.

Compose by joining blocks through identified intermediate slots and the common $*$, then discarding intermediate slots. This is the partition operation of [Coya and Fong](https://arxiv.org/abs/1601.02307) with an unconstrained block. It is exact over the integers. Regard each intermediate slot as an edge between blocks carrying a signed unknown. In each connected piece route all imbalances along a spanning tree. The remaining root equation holds by equality of totals, or is free at $*$.

From each walk start with identity and follow all moves until no new pair of walk and partition occurs. A vector of all ones on the starting slots can reach zero exactly when some reachable partition releases all starting slots to $*$. That same partition erases **every** vector. If any walk fails this test the answer is countably infinite by the obstruction. Otherwise count distinct reduced walks. The number of partitions can be large.

The same partitions test two specified decorated walks by checking their block sums. For rational data this also gives an exact minimum merger price. Start at the larger walk price and test through that price plus $2Rd$ in steps of the common unit of the rational edge lengths. Moves use only those price multiples. Failure throughout rules out merger at every budget.

Run **python -B lab/test_single_meter.py**. The [checker](../../lab/test_single_meter.py) tests the two capped rings through budget fourteen, parallel roofs, different endpoint images and the sharp price examples through four annular levels. It takes the section diagram as input. To count the image from an earlier cap it starts from just the earlier walks but computes their equivalences at the later cap. The extraction and all-budget results are proofs.

The hypothesis on generators is substantive. In one section with four holes at square corners, let two incoming annuli surround the two rows and two outgoing annuli surround the two columns. In homology the four distinct nonzero vectors satisfy a dependence, since the two row sums and the two column sums agree. They cannot all be individual basis elements. The theorem does not decide whether such interactions permit a finite merger. Compare [one meter near minimum travel](../universal/universal_axes.md#one-meter-near-minimum-travel) and [nested rooms](roof_forests.md). The present result allows arbitrary backtracking budgets and nonnested sections, and addresses components only. There is no hardware trial, Lean verification or historical priority claim.
