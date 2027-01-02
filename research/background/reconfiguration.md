# Reconfiguration, from physical fit to winding

**A second puzzle in the Ferry kit.** Put all six pieces back exactly where they started, with the domino having gone once around the straight tromino. This takes at least 14 unit slides. Of the kit's 5,120 complete packings, 128 support this challenge under the grid rules. A solver that remembers only the final arrangement would report zero.

## Try the winding challenge

Use the pieces and coordinates from [Ferry](../puzzles/ferry.md). Start with P occupying the dots, lift it, and leave it outside. D is the vertical domino and A is the vertical three-cell bar. No rotations, lifting, or stacking during play. Finish by reseating P in its original place.

```text
..BBT
..BTT
A.LLT
ADLOO
ADLOO
```

Track the vector from the center of A's top cell to the center of D's top cell. It must turn through a net full revolution in either direction. A simple referee can tally crossings of one ray, counting opposite directions with opposite signs. With x increasing rightward and y downward, use the ray from the origin along positive y. On the grid, count a relative step from x = 0 to 1 at positive y as +1 and its reverse as −1. Vertical moves and all other steps add zero. This convention is equivalent to using a ray beginning at (½,0), inside the prohibited rectangle below.

**Witness.** Numbers count individual one-cell translations.

```text
D↑3  D←  A→  D↓3  A↑2  D→  A←  A↓2
```

Only D and A move. D passes over the top of A, then the two change lanes again with D beneath A. A return along the same route would undo the winding.

### Exact cost and an infinite family

Let the two upright bars have lengths m and n, both one cell wide. Reference each by its top cell. Their relative position (x,y), first bar minus second, must avoid the open rectangle

```text
−1 < x < 1     and     −m < y < n.
```

A loop winding once around the origin must reach both x extremes of at least ±1 and y extremes at or beyond −m and n. This follows by meeting all four coordinate rays. On a closed trip the horizontal variation therefore costs at least 4 and the vertical variation at least 2(m+n). The triangle inequality bounds their sum above by the total Manhattan travel of the two pieces. The lower bound survives continuous simultaneous planar translations of ideal full-size bars, even if every other tile moves.

A two-column corridor of height m+n attains **4 + 2(m+n)**. Start both bars against the bottom, first bar on the right. Substitute n for 3 and m for 2 in the witness above. For each additional net turn the coordinate rays must again be crossed in cyclic order, giving the same lower bound per turn. At m = 2, n = 3 the unused space at departure fits P. Four more pieces fill the adjacent 3 × 5 rectangle.

There is a direct description of the ideal two-bar space at this tight fit. Horizontal separation requires the bars to occupy opposite lanes. Vertical separation requires one at the top and one at the bottom, with the two lengths exactly filling the height. Each of the four possibilities gives a closed rectangle of configurations. They meet cyclically at four corners. Retracting each rectangle onto the diagonal between its two shared corners leaves a circle. Reducing the height below m+n while retaining width 2 prevents the lane change.

The 14 counts summed unit travel. Group gestures, undersized parts, diagonal distance, lifting, and changing orientations all require separate cost or geometry checks. A slight reduction in size can shorten continuous travel. A painted grid and a written move rule provide a reproducible scoring convention.

## Which Ferry packings have a genuine loop?

The experiment starts with every exact cover of the board by the seven free pieces, keeping board positions and reflections distinct. Remove P. Enumerate each connected component seeded this way just once using the single-piece unit-slide rule. Empty cells can separate. Components with no admissible P berth are outside this population.

### First remove loops that just change the order of the moves

Use a vertex for each layout, an undirected edge for each slide, and a square whenever two legal moves are independent and can be performed in either order. A square fills the loop that performs both moves, then reverses them in the other order. This follows the state-complex construction of [Abrams and Ghrist](https://arxiv.org/abs/cs/0307004). Two interpretations matter.

- **Different pieces.** Include a square for two distinct movers when all four states are legal. A one-cell axial slide sweeps exactly the union of its initial and final grid squares. All four combinations being legal guarantees disjoint swept interiors for the two pieces.
- **Two axes.** Also include a square when one piece can move along x and y in either order, with all four corners legal. Each unit cell sweeps a 2 × 2 square over this rectangle of translations, exactly the union of the four corner footprints. A loop merely tracing this square can contract if intermediate planar translations are allowed.

For each convention, let V, E, F denote the counts of layouts, edges, and filled squares. Each column of the binary matrix B marks the four edges of one square. With c components the number of independent cycles remaining over the field of two elements is

```text
β₁ = E − V + c − rank(B).
```

To see this, a spanning forest accounts for V−c edges and each other edge generates one independent cycle. Quotient by the space spanned by the square boundaries. Higher-dimensional cubes have no further effect on this calculation. A zero value alone does not prove contractibility or exclude every possible noncommutative history. The calculation describes these stated move complexes. It makes no assumption that they model all freedoms of a loose physical tray.

### Results and reproducibility

There are **68,576 layouts, 92,352 edges and 4,248 seeded components**. The bare graph has cycle rank 28,024.

| Square convention | F | Rank of B | Components with β₁ = 0 | Components with β₁ = 1 |
|---|---:|---:|---:|---:|
| Different pieces | 29,440 | 27,712 | 3,936 | 312 |
| Two axes included | 29,728 | 27,992 | 4,216 | 32 |

No component has a larger β₁. Of the 312 initial candidates, 280 lose their only independent binary loop when same-piece translation squares are admitted. The other 32 have a visible witness that survives continuous translation. Each contains four full packings with the P key removed.

| Layouts in one surviving component | Edges | Squares including both axes | Components |
|---:|---:|---:|---:|
| 90 | 144 | 56 | 8 |
| 91 | 133 | 44 | 8 |
| 107 | 175 | 74 | 8 |
| 124 | 182 | 60 | 8 |

Two independent in-memory counts agreed on vertices, edges, square counts, ranks and component classes.

1. Starting from each previously unseen berth layout, traverse unit moves. At each layout try each pair of positive moves, right or down, and check both orders. The positive directions count each square once. Reduce its four-edge bit vector over the binary field, eliminating a chosen leading edge until the vector vanishes or creates a new pivot.
2. Alternatively, fix a tuple of orientations and enumerate all nonoverlapping placements of the six pieces. Link layouts differing by one coordinate unit, checking row boundaries explicitly. Keep components containing a P berth. Enumerate simple four-cycles by taking two neighbors of the least-numbered vertex and finding another common neighbor. In this integer-coordinate graph a simple four-cycle uses exactly two axes. Classify by moving piece identity and eliminate sparse sets of edges by symmetric difference.
3. For the 32 surviving components, test each unordered pair of pieces. Designate the first cell of each in row-major order. Mark the ray crossings above modulo two. Breadth-first search on pairs of layout and parity from a berth to the same berth at opposite parity. Only the D/A pair gives an odd winding in these tests. The 32 components also match a constructive count. Choose one of four edges for a 2 × 5 corridor, rotate the setup as needed and choose one of eight tilings of the remaining 3 × 5 by B, L, O, T. Each permits the two lane orders and both top and bottom starts. The four starts connect by moving the bars along the loop. The resulting 128 full covers are distinct and exhaust the observed berths in these components.

Why can a component with β₁ = 0 never give a once-around route? The relative point cannot pass through the origin on any legal filled square. Each square boundary therefore has winding zero. Every binary sum of square boundaries has even winding. This proves the exclusion for unit slides and the specified square fillings. The positive examples have an explicit 14-step loop.

## A useful counterexample to counting solutions

The [original Ferry transfer](../puzzles/ferry.md) has a different winning component with 61 vertices and 83 edges. All 23 independent graph cycles disappear under the 23 distinct-piece commuting squares. In fact 21 squares each have an edge belonging to no other square, then the remaining two can be removed the same way. Collapsing each square across one such edge leaves a connected 60-edge tree on 61 vertices.

The five shortest sequences also form one class under adjacent independent swaps. In the published witness, move T↑ progressively earlier across O→, A↓, A↓ and B←. Each adjacent swap is legal in both orders. This gives all five shortest sequences, connected in a chain. A designer offering hints should count this as one strategy under this equivalence. A history rule that reacts differently to those two orders would invalidate that quotient.

## Which reconfiguration model applies?

[Ito et al.](https://erikdemaine.org/papers/NPReconfiguration_TCS/) formalize the distinction between finding a feasible object and transforming one feasible object into another. For physical design, specify what must stay feasible **during** a move, which bodies remain identifiable, and what constitutes one paid action.

| Model | Move and goal | Scope of the known result |
|---|---|---|
| Labeled pebbles with vacancies | Slide one pebble to an adjacent empty vertex to attain an assignment. | [Yu](https://arxiv.org/abs/1301.2342) gives an O(n + m) feasibility test on a connected simple undirected graph with n vertices and m edges. [Kornhauser, Miller and Spirakis](https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS.pdf) give a cubic worst-case move bound for feasible problems. The decision time does not include writing a long path. |
| Token swapping | Every vertex is occupied. Exchange the two labels on an edge. | Every permutation is reachable on a connected graph by fixing one leaf at a time on a spanning tree. A path needs exactly the inversion count. Minimizing swaps or parallel matching rounds is [NP-hard even on trees](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2022.3). |
| Independent-set sliding | Move a token along an edge, preserving an independent set after every slide. | [Demaine et al.](https://martindemaine.org/papers/TokenReconfigurationTrees_TCS2015/) give linear-time decision and quadratic-time witness construction on trees. [Lokshtanov and Mouawad](https://sites.cs.ucsb.edu/~daniello/papers/independentReconSODA18.pdf) show PSPACE-completeness even on bipartite graphs. |
| Rerouting a shortest path | Change one internal vertex, keeping the path shortest and endpoints fixed. | [Bonsma](https://arxiv.org/abs/1009.3217) proves PSPACE-completeness in general. Finding one shortest path by breadth-first search is a different question. |
| Domino flips | Replace two parallel dominoes in a 2 × 2 square by the perpendicular pair. | For a simply connected tileable square-grid region, [Saldanha et al.](https://doi.org/10.1007/BF02570703) give a connected flip graph and a height formula. Holes require additional checks. |
| Translating finite bodies | Slide extended pieces in a bounded enclosure, with collision constraints. | [Hearn and Demaine, Theorem 15](https://erikdemaine.org/papers/NCL_Manuscript/paper.pdf) prove PSPACE-hardness for general sliding-block instances even with 1 × 2 pieces and a distinguished piece to move. This is a family result. |

A physical swap needs passing room or a transfer device. A vacancy slide on a one-lane path preserves token order, so a swap graph can invent solutions. With one vacancy on a bipartite graph, every slide changes the permutation parity including the vacancy and toggles the vacancy's side. Their XOR is invariant. This necessary check alone does not settle reachability on arbitrary boards.

For domino flips, direct each grid edge with black on its left. Add 1 in that direction along a tile edge and subtract 3 if the grid edge crosses a domino interior. Reverse the signs for reverse travel. On a simply connected region integrate from a common boundary root. A flip changes one height by 4. The exact distance is the sum of absolute height differences divided by 4, as in [Saldanha and Tomei, Theorem 11](https://revistas.usp.br/resenhasimeusp/en/article/download/74805/78373/100913#page=12). The [Breakwater](../puzzles/breakwater.md) tray has a central hole. A signed crossing count along a cut to the boundary can distinguish components there. A physical flip needs clearance above the tray or an explicit lift rule.

## When one move controls another

**Nondeterministic constraint logic.** In [Hearn and Demaine's model](https://arxiv.org/abs/cs/0205005), each edge has a direction and weight. Each vertex requires a minimum incoming weight. Reverse one edge if the constraints remain satisfied. With threshold 2, an AND vertex has weights 2,1,1, so its heavy edge can face out only when both light edges face in. At an OR vertex of weights 2,2,2 at least one edge must face in. From a specified legal orientation, deciding whether a designated edge can reverse is PSPACE-complete even for AND/OR graphs. Legal reversals can be undone. A local predicate does not ensure that its enabling combination can be reached from the actual start.

**Stateful passages.** In the one-agent, unbounded, reversible deterministic tunnel model, [Demaine, Hendrickson and Lynch, Theorem 2 and Corollary 7](https://erikdemaine.org/papers/Gadgets_ITCS2020/paper.pdf) distinguish gadgets where crossing one tunnel changes whether another can be crossed. For the fixed gadget types covered there, noninteracting reachability is in NL, while an interacting type gives PSPACE-completeness. The classification concerns systems of arbitrarily many wired copies. For one proposed mechanism, directly enumerate local stable states, entrances, exits, reverses and resets.

In the three-bar puzzle in [systems.py](../../systems.py), C obstructs B and B obstructs A. A must advance two cells to reach its goal. To clear A's row, B must advance two cells, which first requires C to retract two cells. The sequence C− C− B+ B+ A+ A+ attains the lower bound of six unit slides. The guarded track instead stores two switch bits and a station. Reaching the same station with another bit mask can permit a different exit. The exhaustive five-gate search in [experiments.json](../../experiments.json) requires up to 13 actions among solvable instances. Neither example alone establishes a complexity classification.

## Search budgets and transfer tests

- On an explicit reachable graph, breadth-first search costs O(V + E) time for unit moves and O(V) auxiliary space. With nonnegative weights a binary-heap implementation of Dijkstra costs O((V + E) log V). Include collision testing, state encoding and successor generation separately for an implicit graph. For k movable pieces with pᵢ local placements, the raw product can contain ∏pᵢ candidates. For e binary edge orientations the raw bound is 2ᵉ.
- A binary observer doubles the state bound. A signed winding counter can be unbounded. For a fixed integer target, a known witness of cost L and unit moves changing winding by at most one justify restricting a shorter-path check to counters between −L and L from zero. Parity suffices to disprove an odd loop when the opposite-parity copy is unreachable. A positive parity result still needs a signed witness for exactly one turn.
- For an explicit binary square-boundary matrix with E rows and F columns, ordinary dense elimination takes O(E F min(E,F)) field operations and O(E F) bits of matrix storage. Sparse elimination can fill in. The Ferry audit used component-sized matrices in memory. No claim about human difficulty follows from these bounds.
- Before manufacturing a gadget, list the allowed local transitions, exhibit their sweeps and test whether any additional contact or simultaneous motion skips a required state. For every intended lower bound, project all allowed motions to charged events. For attainability, lift at least one optimal path. [Ferry's clearance proof](../puzzles/ferry.md) handles aligned endpoints under stated bounds. Winding additionally requires tracking the path between endpoints. [Ghrist's configuration-space treatment](https://arxiv.org/abs/math/9905023) provides background on recording such histories.

The winding challenge and component counts are project calculations. They have not been physically tested or checked for historical priority.
