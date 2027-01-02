# Ring Census | What one return light can reveal

In [Ring Census](../puzzles/rings.md), the coarse record of ring and spoke movements hides which rings are actually present. Add one light that answers **“Am I back at the marked stop?”** Exact return counts now determine the entire partition. Identifying a single unknown machine with certainty is a different experiment.

Take a known even number $n≥6$ of core stops. The core is a disjoint union of simple undirected cycles of lengths at least three. Each stop has a spoke to the same hub. Let $m_{\ell}$ count cycles of length $\ell$ and $o$ count odd cycles. Each test below charges only ring-edge traversals R. Hub travel, resets and readings are free. The start and finish leaves do not enter the measurements. A test cannot see the physical layout, distance, curvature, force, or wiring beyond its declared reports.

| Experiment | Recover the partition | Recover the edge-coverage minimum |
|---|---:|---:|
| Exact return counts at each length through a horizon | $n/2$ | Largest odd integer $≤n/2$ |
| Guaranteed identification by adaptive named probes | $n−3$ | $n−3$ |
| Guaranteed identification by preset named probes | $n−1$ | $n−1$ |

All entries are sharp worst-case bounds. The top row measures the **longest trial** in an exact statistical description. The next two rows measure the **total number of probes** into one fixed unknown device. The coverage minimum in the parent experiment is $2n+2+(n+o)/2$, so learning it is equivalent to learning $o$.

## A single terminal bit and the first differing length

Enter the core uniformly from the hub. Mark the arrival stop. At each of $t$ steps take either ring edge with equal probability, independently, allowing immediate reversals. Test for return only at the end. Equivalently, count the returning histories among all $n2^t$ possible starts and direction strings. Call that integer $F_t$.

Give each cycle an arbitrary orientation for the calculation. A walk with $j$ forward steps has signed displacement $2j−t$. It returns precisely when its cycle length divides the displacement. Thus

$$
F_t=\sum_{\ell\ge3}\ell m_{\ell}\sum_{j=0}^t \binom{t}{j}\,\mathbf{1}_{\ell\mid(2j-t)}.
$$

Zero displacement contributes equally for all arrangements of the same size. Every nonzero displacement has magnitude at most $t$. If two partitions first differ at length $d$, all counts agree for $t<d$. At $t=d$ only the two straight tours on each differing $d$-cycle change the count. The signed difference is exactly $2d$ times the difference of the two multiplicities at $d$.

This gives a reconstruction rule. At step $d$, subtract the common zero-displacement contribution and all nonzero contributions from shorter known cycles. Divide the remainder by $2d$. Stop at $n/2$. At most one larger cycle remains, and the unassigned number of stops gives its length. A single $n$-cycle and two cycles of length $n/2$ show the horizon is necessary.

For the coverage mission use only **odd** lengths. At an odd time all possible displacements are odd. The same reconstruction therefore needs only the shorter odd multiplicities. Write $D$ for the largest odd integer at most $n/2$. At most one longer odd cycle can remain. Its presence follows from the requirement that the total odd count is even. The partitions $(n)$ and $(D,n−D)$ first differ at $D$, with a coverage difference of one.

Counting closed walks via the trace of an adjacency-matrix power is classical. See [van Dam and Haemers on spectral graph determination](https://doi.org/10.1016/S0024-3795(03)00483-X). Here the relevant quantities are the first differing length and the weaker information required by a particular mission.

## Why remembering every visited stop cannot beat the horizon

Allow the observer to recognize all previous stops, compare identities across trials, return to the hub at will and stop adaptively. Keep the wiring hidden. Uniform spoke selections and independent fair ring choices are still available. An even stronger experiment gives every stop a distinct public name by a uniformly random bijection fixed for the whole test. It allows the observer to choose which named spoke to enter and which of the two consistently oriented directions to take. Names carry no geometric information.

**Claim.** For two partitions first differing at $d$, every finite protocol using fewer than $d$ total ring steps has the same transcript distribution on both. This concerns a distribution over hidden namings in the stronger experiment. It supplies a lower bound for anonymous equality observations as well. Resetting the marker does not resample the naming.

Fix a candidate transcript, including the names and all queried directions. The observer can see even the directions of coin flips for this argument. Draw one vertex for each distinct queried or reported name. A forward answer imposes a directed successor edge. Reverse an edge for a backward query. The resulting constraint graph $B$ has fewer than $d$ edges. Repeated names stand for one vertex, and different names must occupy different stops.

1. With $v$ names, the probability of satisfying the constraints under random naming is the number of injective edge-preserving maps of $B$ into the oriented core, divided by $n(n−1)⋯(n−v+1)$. Any probabilities for free hub draws or direction coins supply the same additional factors on both machines. For adaptive choices, fix the protocol's private randomness first. The transcript then specifies all queries or is inconsistent on both.
2. Inclusion–exclusion on collisions of names expresses the injective count using ordinary edge-preserving maps from graphs obtained by identifying vertices. Identification adds no edges. This is the standard [homomorphism and injection relation](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf#page=72).
3. For each connected component of such a graph, choose a root and a spanning tree, ignoring directions when choosing the tree. In a target cycle of length $ℓ$, each root image forces every other image by signed unit steps on tree edges. Every remaining edge tests a cycle discrepancy modulo $ℓ$. Its absolute value is at most the total number of queried edges, including that edge. For $ℓ≥d$ the discrepancy must therefore be exactly zero. This covers loops and repeated edges too.
4. Consequently a connected component has either zero or $ℓ$ maps into each long cycle, with the same choice of case for all long lengths. Only their total number of stops matters. Shorter cycles occur with identical multiplicities. Multiply the independent counts for disconnected components, then apply step 2.

Thus every transcript probability agrees, even before discarding names or directions. The original one-bit test separates the laws at $d$. Exact knowledge of those probabilities is a mathematical oracle. Finite random sampling alone does not guarantee the right answer. An unlucky sequence may keep traversing one edge back and forth.

## A fixed machine with controllable probes

Now remove the probability assumption. Every stop has a name. Each cycle has a fixed forward direction. A probe chooses a name and asks for either its successor or its predecessor, revealing just that neighbor's name. Previously learned answers can be used for free. The operator may reposition via the hub. No operation reveals both neighbors at once. Correctness must hold for every hidden permutation whose cycles have length at least three.

### Adaptive probes cost exactly n − 3

With $L$ unclassified names, start at one and follow successors. If $L<6$, there can be just one remaining cycle when $L$ is positive. Otherwise stop on returning to the start or after $L−3$ probes. If no return occurred, the cycle has length at least $L−2$, so no second cycle fits. A completed cycle of length $ℓ$ costs $ℓ$ probes and leaves $L−ℓ$ unclassified names. Induction gives at most $n−3$ probes in total.

For a matching obstruction, answer probes while keeping all revealed edges in one directed path. The first new query reveals two names on that path. Subsequent queries for known edges repeat the answer. An unknown direction at a path endpoint extends the path by one unused name. A query at an isolated name attaches it to the appropriate end of the path. All names beyond the path remain isolated in the revealed graph.

After at most $n−4$ probes the path contains at most $n−3$ names. Complete it to a single cycle of length $n$, or to a cycle of length $n−3$ plus a separate triangle. Both completions agree with every answer. Their odd counts differ by two. Although the lower bound constructs replies in sequence, either completed wiring could have been installed from the beginning.

### Preset probes cost exactly n − 1

Querying the successors of all but one name determines the last by elimination. For the lower bound, choose any list of at most $n−2$ successor or predecessor probes. At least two names have unqueried successors and at least two have unqueried predecessors. The two set sizes sum to at least $n+2$, so one set has size at least four. Choose a pair from the smaller set and a disjoint pair from the larger.

Make two directed paths of sizes 3 and $n−3$. Their end names have unqueried successors and their start names have unqueried predecessors. Close the paths separately or join the ends crosswise. The only changed entries are unqueried. Again the two possibilities give different partitions and coverage minima.

## Independent numerical checks

For eight stops, the two readings at lengths three and four suffice. The entries are whole returning-walk counts.

| Core lengths | $F_3$ | $F_4$ | Minimum coverage |
|---|---:|---:|---:|
| 8 | 0 | 48 | 22 |
| 4 + 4 | 0 | 64 | 22 |
| 3 + 5 | 6 | 48 | 23 |

Two independent finite calculations were run in memory.

* **Walk counts.** Enumerate all nondecreasing partitions with parts at least three for each even $n$ from 6 through 24. For each possible start, place one count there and zero elsewhere. On each round replace every count by the sum at its two ring neighbors. Add the count at the start into that round's total. Across 318 partitions and 10,665 same-size pairs, every first difference and its signed size agreed with the formula. The largest first difference among pairs of unequal coverage cost always equaled $D$.
* **Adaptive probes.** Keep the sorted sizes of open paths, counting untouched names as paths of size one, and the sorted lengths of closed cycles. Before play all paths have size one. A probe at an open end either joins it to another path or closes it if its size is at least three. Recurse over all feasible replies, discarding states with no legal completion. Stop at zero further cost when all completions agree on the requested answer. Otherwise minimize over queried paths the quantity one plus the maximum remaining cost over replies. For even sizes 6, 8, 10, 12, 14, 16 and 18 the two objectives both returned 3, 5, 7, 9, 11, 13 and 15 probes respectively.

The distinction is operational. A single return light suffices for exact count comparisons. A guaranteed diagnosis of one opaque assembly needs a specified access protocol. Seeing an entire ring, feeling which direction a bend takes, or having a hub that silently changes its wiring would change the experiment.
