# Two travel limits for every graph filtration

**One fixed meter and one adjustable meter suffice**, even if stations appear late, components merge, and new loops appear at the same tick. The cap range is linear in the number of ticks. For travel error strictly less than one, the spacing of consecutive caps can be made arbitrarily close to two. The housing consists of a thick wall between two rooms. Its opening alone programs the entire diagram.

This improves the [three-axis construction](axis_births.md). The [parallel-shaft construction](dial_gap.md#fresh-circles-with-linear-dial-range) uses just one reading for disjoint circles that never merge. Here the second, fixed reading controls backtracking through the wall. Whether a single reading in a different housing suffices for all mergers remains open.

## Two circles that merge

A player translates one fixed-orientation cube from the left room to the right room. Touching, pauses, simultaneous motion and reversals are legal. Count total variations $V_x,V_z$ over the entire path. Reset by reversing the path. The question is which successful plays deform continuously into each other, and which laps of plays can be contracted. The deformations fix the endpoints, obey the same travel limits and use the uniform topology on timed paths.

Keep $V_x\le7$ throughout. The [constructor](../../lab/test_twin_bound.py) gives the following example using thirteen boxes.

| Tick | Cap on $V_z$ | Space of successful plays up to homotopy |
|---:|---:|---|
| 0 | 13 | One circle |
| 1 | 27 | Two separate circles |
| 2 | 41 | Two circles joined by a path |

On the last move the two old laps remain independent. There is now a continuous family between the two formerly separate kinds of play. The comparison below keeps the old representatives, including the way their classes map forward.

## A thick planar opening

Let $R=[0,Y]\times[0,Z]$ in the $y,z$ plane and let $F\subseteq R$ be any nonempty closed opening. Use this region of legal centers.
$$
([-3,-1]\times R)\ \cup\ ([-1,1]\times F)\ \cup\ ([1,3]\times R).
$$
Start at $(-3,0,0)$ and finish at $(3,0,0)$. For now treat the center as a point. Allow
$$
6\le L_x<8,\qquad V_x\le L_x,\qquad V_z\le2B .
$$

**Opening lemma.** For every $B\ge0$ the path space is homotopy equivalent to
$$
F_B=\{(y,z)\in F:z\le B\}.
$$
The maps and homotopies can be chosen simultaneously for all these limits and commute with inclusions.

**Proof.** First make $x$ nondecreasing. The total backward travel is $(V_x-6)/2<1$. In each of the three length-two bands separated by $-3,-1,1,3$, let $f$ stay at its lower endpoint for the first unit and then rise with slope two. Replace $x$ by $f$ of the running maximum of $x$. At each time this maximum lies between $x$ and $x+1$, so the new value agrees at every seam and otherwise belongs to the closure of the old band. Interpolate linearly in $x$ at fixed $y,z$. This preserves legality and the caps by convexity of variation. The running maximum is continuous in the uniform metric. Already nondecreasing paths stay nondecreasing during this operation. This is the [one-meter straightening](../universal/universal_axes.md#straightening-a-path-with-reversals) in the crossing direction.

On such a path choose the mean time weighted by $\max(0,1-|x|)$. The denominator is positive. The mean lies in the open wall band because its preimage is an interval. The marked reading $q=(y,z)$ depends continuously on the path. It lies in $F_B$ because going from height zero to $z$ and back costs at least $2z$.

Conversely use three straight segments of equal duration through $(-1,q)$ and $(1,q)$. Their travels are $6,2z$, and reading the mark gives back $q$. For the other composite, reschedule the original path on the first and last thirds cut at its mark, holding still in the middle third. Interpolate the clocks to do this continuously. On the first third interpolate $x$ to $\min(x,-1)$, on the last to $\max(x,1)$, and in the middle join the displaced endpoints linearly at fixed $q$. No earlier point came from the right room and no later point from the left, by monotonicity. These changes keep $x$ nondecreasing, leave vertical variation unchanged and place both outer thirds entirely in convex rooms. Interpolate each outer third to its chord. This preserves monotonicity and cannot increase the vertical budget. The result is the three-segment path. All formulas ignore the caps, including when paths stop for a while inside the opening.

The fixed meter has a purpose. If two disjoint rectangular windows both reach the same affordable height, a play with unlimited $x$ travel can alternate crossings through them at that height arbitrarily often. Collapse the rooms to two vertices and each window to a separate edge parametrized by $x$. The distinct reduced walks give infinitely many path components. Removing the fixed cap from this particular implementation would change the answer.

## Drawing the filtration in the wall

Take any filtration of finite multigraphs with $n\ge1$ eventual vertices and $m$ eventual edges, including loops and parallel links. Use ticks $0,\ldots,T$. Each edge appears no earlier than its endpoints. Keep a station for every vertex, including future ones.

Process the edges in birth order, breaking ties consistently. Start with each station on its own list. A joining edge concatenates the two endpoint lists and records the birth time on the new adjacency at their boundary. A redundant edge records a loop at its first endpoint at that time. Finally concatenate any remaining lists without putting a join at their boundaries.

The resulting ordered graph filtration is equivalent to the original one by the [forest comparison](axis_graph.md#a-forest-and-its-cycle-generators). More explicitly, retain the original joining edges as a forest. Send each new adjacency to the forest path between its two stations, which already exists when they join. Send each recorded loop to its redundant edge followed by the return path in that forest. Keep these maps thereafter. Collapsing spanning trees verifies a homotopy equivalence at each tick, including simultaneous changes.

### Integer coordinates

Write $b_i$ for station birth and $r_{it}$ for the number of loops recorded there at tick $t$. Put $c_i=\max_t r_{it}$. Take $Y_1=0$ and $Y_{i+1}=Y_i+2c_i+3$ in station order. Use $Z=7(T+1)$ and take $Y$ large enough to contain the drawing. Include the following rectangles and their boundaries in $F$.

* Station $i$ is a column $[Y_i,Y_i+1]\times[7b_i+1,Z]$.
* If adjacent columns join at $t$, add $[Y_i+1,Y_{i+1}]\times[7t+5,7t+6]$.
* For $r=r_{it}>0$, attach a rectangle of width $2r+1$ and height three with lower left corner $(Y_i+1,7t+1)$. Leave out the open unit squares at local lower left corners $(1,1),(3,1),\ldots,(2r-1,1)$.

The last piece uses $r+3$ boxes in the wall, two horizontal strips and $r+1$ vertical bars. Its right end stays at least one unit short of the next column. Bridges and loop pieces occupy separate height bands even at a shared tick. There are at most $n+4m+2$ boxes including the rooms. The assembled region has connected interior. Expand each box by a cube of half-width $1/8$ to obtain the physical housing. The [grid argument](../universal/universal_axes.md#a-sharp-cutoff-and-physical-examples) gives exactly the stated legal centers for this translating cube, since grid gaps are at least one.

Use nominal caps $7$ on $V_x$ and $14t+13$ on $V_z$. Under independent errors strictly below one, the crossing bound remains in $(6,8)$ and the opening cutoff lies in
$$
7t+6<B<7(t+1).
$$
Thus precisely the intended columns, bridges and loop pieces have appeared. Only the upper ends of columns are clipped. This statement includes a completely empty initial level, and a vacant diagram with no eventual stations can instead use one inaccessible opening. For comparisons, keep the actual fixed cap common or take any nondecreasing choices.

Map the ordered graph into this clipped opening. Use each column's lower left corner as its station, chords along columns to the bridge midlines and a fixed path around each hole with a stem back to its station. In a batch use stems along the bottom strip with one upward branch per hole, so they form a tree. All choices can be made at birth and retained. Collapse the disjoint contractible column rectangles. Each bridge now contributes an interval up to homotopy. Each attached perforated rectangle with its attaching edge collapsed contributes a bouquet with the indicated generators. For instance cut from each hole straight down to the bottom edge, turning the region into a disk. Crossing these cuts records the free generators, each detected by its corresponding loop. This proves that the fixed graph maps are homotopy equivalences at every tick. Composing with the canonical three-segment plays gives the claimed natural comparison through the ordered graph.

### Spacing arbitrarily close to two

If a strict change must survive every independent reading error of magnitude less than one, consecutive nominal caps cannot differ by less than two. Otherwise one actual cap in the overlap would require two different types.

For any rational $\epsilon>0$, replace the base height $7t$ of each tick by $(1+\epsilon/2)t$, and multiply each local vertical offset by $\epsilon/12$. Extend columns to $(1+\epsilon/2)(T+1)$. The highest event within a tick finishes at offset $\epsilon/2$. Set
$$
L_z(t)=(2+\epsilon)t+1+\epsilon.
$$
The actual half-cap lies strictly between this tick's last possible event and the next tick's base. Choose the translating cube's half-width below half the smallest new grid gap. The number of boxes stays fixed. This proves optimal **infimum** spacing for arbitrary sequences of strict changes. Fine geometry replaces extra dial spacing in this variant.

## Comparison and checks

[Adams and Carlsson](https://arxiv.org/abs/1308.3536) study paths through changing sensor fields. Here the wall and endpoints stay fixed. The extra crossing limit converts an arbitrary opening into a family of planar sublevels under a second travel budget, preserving the topology of the entire space of paths. This construction realizes graph inclusions up to natural homotopy equivalence. It does not preserve the original length or shape of each edge.

Run **python -B lab/test_twin_bound.py**. The [constructor and checks](../../lab/test_twin_bound.py) include the two-circle merger, empty early levels, simultaneous and parallel links, and fifty reproducible graph filtrations. The checks compute connected components and first Betti numbers directly from a grid decomposition of the clipped rectangles at three perturbations per tick. They also sample the straightening formula. The comparison on all timed paths and the tolerance proof are mathematical arguments. There are no physical trials or priority claims.
