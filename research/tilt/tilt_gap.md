# Four tilts at optimal volume when the starting pad is known

In three dimensions the cost of using the **same** command word at every
start can be a factor of order $\sqrt n$ in space. For a pair of
permutations, allowing a choice among four short words per input suffices
to route every distinct nonidentity move at optimal worst-case volume.
The choice can be made before the bead moves.

## Theorem

Use one bead on a finite set of open lattice cells in three dimensions.
A tilt costs one and takes the bead to the indicated end of its maximal
open interval, possibly leaving it still. Only settled cells count.
Give each vertex of a simple directed graph a distinct marked pad.
Ignore self-loops and identify parallel arcs. Suppose at most two arcs enter
and at most two leave each vertex.

There is a connected maze in a box of side $O(\sqrt n)$ with both properties
below, for every such graph on $n\ge 1$ vertices.

* From each pad the other pads reachable without an intermediate stop at
  any pad are exactly its out-neighbors, even with unlimited commands.
* Each arc has a unique shortest word, of length four. The same eight
  candidates suffice across all graphs. For $s,t\in\{+1,-1\}$ they are

$$
(sX,tY,-sX,tZ) \qquad\text{and}\qquad (sX,tZ,-sX,tY).
$$

Thus four tilts also give the exact [deadline](tilt_bound.md#the-experiment)
relation. Between any two pads the minimum cost is four times directed
distance, including infinity for an unreachable goal. Shortest words
correspond bijectively to shortest vertex paths. Indeed, split a word at
every settled pad. A shortest word has no positive-length return to the
same pad, and each segment must use its arc's unique shortest word.

For two permutations $f,g$, the construction can use $s=+1$ for $f$ and
$s=-1$ for $g$ whenever the images differ and the move is nonidentity.
A repeated image gets just one route. The theorem is about reaching
pads, with no requirement to distinguish parallel actions or execute
identity actions as four-step cycles.

## The space separation

By the [run and cut bounds](tilt_bound.md#two-choices-force-a-large-cut),
some pairs of permutations require $\Omega(n^{3/2})$ open cells under
either contract even with words chosen separately per source. Our
construction attains this order in both open cells and box volume.
The hard pair can consist of two single cycles. For those very same
pairs the [fixed-word bound](tilt_depth.md#lower-bound-from-the-signs-of-the-commands)
forces $\Omega(n^2)$ cells at four or five tilts per bit, even without
restricting mistakes. A planar layout gives the matching quadratic upper
bound. The comparison can even require distinct images throughout.
To see this, hold the first cycle fixed and choose a random second cycle.
Each of the $n$ forbidden coincidences has probability $1/(n-1)$.
For a specified set of $r<n$ coincidences, contracting prescribed paths
gives probability $(n-r-1)!/(n-1)!$. Inclusion-exclusion through $r=3$
therefore bounds the probability of no coincidence below by

$$
1-\frac n{n-1}+\frac{n}{2(n-2)}-\frac{n}{6(n-3)}
\longrightarrow \frac13 .
$$

This leaves positive probability after conditioning on two cycles, since
expansion failure before conditioning is exponentially unlikely and both
being cycles has probability $1/n^2$. Thus the improvement applies even
when every bit at every pad needs its own genuine nonidentity move.
Allowing the signs of the second and final tilts to depend on the start
evades the fixed-word displacement argument.

## Coordinates that distinguish neighboring pairs

Let $N[i]$ be the closed neighborhood of $i$ in the underlying undirected
graph. Its size is at most five. Write $k=\lceil\sqrt n\rceil$.
Give each vertex positive integer coordinates $(x_i,y_i,z_i)$ bounded
by $O(k)$ with these properties.

1. On any axis each value occurs at most $k$ times.
2. For any two different axes $U,V$, the pairs $(U_i,V_j)$ for
   $j\in N[i]$ identify the ordered pair $(i,j)$ uniquely, including
   the diagonal $i=j$.
3. Adjacent vertices compare in the same order on $Y$ and $Z$.

Here is a greedy proof. Process one axis at a time. For vertex $i$ on
the current axis, avoid saturated values (at most $k$) and values already
assigned within graph distance two (at most 16). For each earlier axis
$U$ and each $j\in N[i]$, also avoid the current values of earlier
vertices $b$ for which some $w\in N[b]$ has $U_w=U_j$. There are at most
$k$ such $w$ and five possible $b$ per $w$. This excludes at most
$50k$ more values. The distance-two test ensures the earlier axis already
distinguishes every member of $N[i]$. Thus no mixed pair collides either
within this step or with a previous step. Reversing the order of axes
uses the symmetry of closed neighborhoods.

Finally take a greedy proper coloring of the underlying graph in five
colors. Refine each of the $Y,Z$ values by prefixing its vertex color
and ranking the resulting pairs lexicographically. This increases the
range by at most a factor of five, preserves pair uniqueness and gives
property 3.

## Four straight runs

Give the outgoing arcs at each vertex distinct signs $s$ and the incoming
arcs at each vertex distinct final axes $Y$ or $Z$. The next section
specifies the one compatibility condition. For an arc $i\to j$ ending
on $Y$, draw the successive stops

$$
P_i=(x_i,y_i,z_i)
\to A=(h,y_i,z_i)
\to B=(h,y_i,z_j)
\to C=(x_j,y_i,z_j)
\to P_j=(x_j,y_j,z_j).
$$

For a final $Z$ exchange $Y$ and $Z$ in this prescription. All moves
are nonzero. The two transverse moves have the same sign by property 3.

Put $M=\max_i x_i$. For a positive launch take $h=M+r$, for a negative
launch $h=-r$, with integer $r\ge 2$. Within one sign, forbid equal
heights for two arcs if any endpoints share a $Y$ value or share a $Z$
value. At most $4\cdot k\cdot 4$ arcs meet these tests for a given arc,
since each vertex touches at most four arcs. Greedy heights take $O(k)$
values. If a sign is unused at a pad, draw a dead end on the corresponding
side at $h=M+1$ or $h=-1$, with no further leg.

## Reciprocal arcs

The third leg for a final $Y$ uses the $X$ line indexed by $(y_i,z_j)$.
For a final $Z$ it uses $(y_j,z_i)$. By property 2 these lines never
coincide with pad lines. The only possible collision between two such
legs is a reciprocal pair of arcs using different final axes.

The undirected graph of reciprocal pairs has maximum degree two.
On each path or even cycle alternate $Y,Z$ along its edges, assigning
the same final axis to both directions of an edge. On each odd cycle
omit one edge, alternate along the remaining even path and give the two
omitted directions their remaining final axes. These are different.
Assign all unpaired arcs to spare incoming axes at their destinations.

The omitted edges form a matching. On each such edge with $x_i<x_j$,
launch $i\to j$ on the positive side and $j\to i$ on the negative side.
The shared line now carries two disjoint intervals, one from above $M$
down to $x_j$, the other from below zero up to $x_i$. Complete the other
launch signs injectively at each source.

For two permutations with signs prescribed by bit, an odd reciprocal
cycle is isolated since it saturates both degrees. On it each permutation
must traverse the whole cycle. Its only other possible cycles are
transpositions, which cannot cover an odd number of vertices. The two
permutations traverse opposite ways. Omit an edge where $f$ increases $x$.
Such an edge exists since adjacent $x$ values differ and the cycle closes.
This implements the sign rule above without changing any bit.

## Why arbitrary commands work

Multiply the coordinates by four and open the cells of all drawn
segments. For each of legs two, three and four, open one more cell just
behind its starting point, opposite its travel direction. Call this cell
a cap. For connectivity also open the rectangle at $X=4M+2$ spanning
the pad ranges of $Y,Z$. Every launch line crosses this sheet, including
those with dead ends. Every drawn segment is connected to a launch.
All three side lengths are $O(k)$.

Inspect the lines through each possible stop, in the unscaled notation.

* At a pad, its $X$ line has just the two launch arms. Its transverse
  lines can be used only by its own incoming arcs, by diagonal pair
  uniqueness. There is at most one on each axis.
* At $A,B$ the outside coordinate $h$ excludes all final legs. Another
  second leg in the same plane shares neither relevant transverse
  coordinate, by the height rule. The $X$ lines at these stops are
  respectively the source line and the private or split third-leg line.
* At $C$ for a final $Y$, the $Y$ line has diagonal key $(x_j,z_j)$
  and belongs only to this arrival. The $Z$ line has mixed key
  $(x_j,y_i)$ so cannot be a final leg. No second leg is inside this
  range of $X$. The argument for a final $Z$ exchanges the two axes.

The pitch of four leaves a gap even between separated intervals on the
same line. A grid segment perpendicular to a line can touch it only at
a multiple of four along that line. In particular no such segment
creates an extra neighbor beyond a stop. Each cap is one cell off the
grid on its own axis, with no sideways exit. The connecting sheet is
at least two cells from every designated stop or cap and crosses any
affected run in its interior. Other intersections in flight give no
opportunity to turn.

From a pad a transverse move can only wait or go to a cap that returns
to this pad. Either launch reaches its first bend or a dead end.
Reversing there crosses the pad in flight to the opposite arm. Advancing
from $A$ takes the bead to $B$, directly or after a visit to the cap at
$A$. At $B,C$ a reversal on the preceding leg goes to a cap whose only
way out returns to the same stop. Each advance can again be taken
directly or via a cap. Consequently the next different pad must follow
one of the source's arcs. Four commands suffice only with the indicated
launch and all three direct advances. This proves both assertions.

## Three tilts with one bit of phase information

Suppose the underlying graph is connected and bipartite. Call the two
sides low and high. With the same degree bounds and box size, **three**
tilts per arc suffice for both contracts. Knowing just the side suffices
to choose a word for any input present at all those starts. Each
successful input flips the side.

| Start | First choice | Second choice |
|---|---|---|
| Low | $+X,+Y,+Z$ | $+Y,+X,+Z$ |
| High | $-X,-Y,-Z$ | $-Y,-X,-Z$ |

Use the pair labels above, adding the overall maximum label to every
coordinate of a high vertex. This preserves all pair distinctions.
For the first choice $i\to j$ draw

$$
P_i\to (x_j,y_i,z_i)\to(x_j,y_j,z_i)\to P_j.
$$

For the second exchange $X,Y$. Scale by four and add a cap behind the
start of the second and third legs. No connecting sheet is needed.

The first legs have diagonal keys on $X$ or $Y$, one per axis per source.
Second legs on these axes have mixed keys private to the ordered pair.
At the first bend the $Z$ key is mixed, so there is no final run. At
the second bend the unused horizontal axis has mixed key $(y_j,z_i)$
for a first choice. Only a second choice for the very same ordered pair
could put a leg there, and parallel arcs were merged. The argument for
the other choice exchanges $X,Y$.

All final $Z$ runs to a pad share one direction because both predecessors
are on the opposite side. Their union is one interval from the pad to the
outermost cap. A cap inside that interval gives no stop. Reversing on
the final run always reaches the outermost cap, whose only exit slides
to the pad past every second bend. Reversing on the second leg leads to
its cap and back. Reversing on the first leg returns to the source pad.
The same pitch argument as before excludes other exits. Thus every
different first return is an intended arc with a unique shortest word
of length three.

This subclass still requires worst-case volume $\Theta(n^{3/2})$.
Start with a hard pair $f,g$ on $m$ states, with $f$ a single cycle.
Make low and high copies. Send low $i$ to high $f(i)$ or high $g(i)$,
and high $i$ to low $i$. This is a connected bipartite graph of the
required degrees. In **any** first-return realization, unmark the high
pads. Between consecutive low stops the original pad sequence must
alternate sides after removing idle returns. Thus the resulting graph
on the low pads realizes precisely the original first-return relation,
which costs $\Omega(m^{3/2})$ cells.

For a deadline alone, choose one witnessing route per bipartite arc and
concatenate the two routes for each original permutation arrow. By the
[run lemma](tilt_bound.md#a-lane-can-serve-only-a-few-destinations) at most
six chosen routes use a given run. Each participates in at most two
concatenations. Apply the [grid cut](tilt_bound.md#a-short-cut-even-on-a-sparse-board)
to the low pads only. Linearly many original arrows cross that cut, at
most twelve per cut adjacency. The same lower bound follows without
assuming that the concatenations give a deadline simulation.

There is also a matching information obstruction for this example.
Choose $f$ an $m$-cycle with $m\ge2$. The first choice on both sides
is now a single cycle of length $2m$. The
[fixed-word sign argument](tilt_depth.md#lower-bound-from-the-signs-of-the-commands)
rules out any single common three-command word for it at any volume.
Two alternatives suffice, with just one shared phase bit updated after
each move. This statement covers word selection from a known side.

## Three tilts for every connected graph if volume can grow

For a connected input of the stated degrees, three tilts per arc always
suffice in $O(n^2)$ box volume, with both contracts and unique shortest
words. The remaining issue for this result is how much space can be
saved. Here is a more precise connection to directed coloring.

First restrict attention to three nonzero moves per arc using $Z$ only
on the last move. Such routes exist exactly when the graph can be partitioned
into two vertex classes each inducing an acyclic digraph. Necessity
follows from the final interval. Each vertex with predecessors must be
reached on a single sign of $Z$ because its pad is an endpoint of that
interval. Color it by this sign and choose either color for vertices
with no predecessors. Within the positive class all arcs strictly
increase $Z$ and within the negative class all strictly decrease it.

Conversely, take such a coloring. Let $h$ be the largest number of
vertices on a directed path within either class. Order the negative
vertices before all positive ones. Within the negative class reverse
the arcs and within the positive class retain them. A topological order
within each class gives $Z$ comparisons that realize the desired final
sign everywhere. To keep the range short, assign $Z$ first, separately
in these two orders and with disjoint consecutive ranges. At a vertex,
start one above the largest value on its predecessors in this class's
ordering digraph, or at one for no predecessors. Skip saturated values
and already assigned values within distance two as in the earlier
labeling proof. In either class this uses at most $17h+k$ values.
Indeed, trace the predecessor giving each maximum backwards. Along
that path the intervals skipped are disjoint. At most 16 distance-two
values are skipped per step and at most $k$ different values are ever
saturated. Complete the other two axes greedily, omitting the final
color refinement. The pair labels and the common arrival sign at each
pad suffice for the three-leg proof above.

Thus an acyclic two-coloring of height $h$ yields box dimensions
$O(k),O(k),O(k+h)$, and any such maze using $Z$ just once and last
provides a coloring of height at most its $Z$ span in cells. Within
this template an $O(\sqrt n)$ side bound is equivalent to the existence
of an acyclic two-coloring with $h=O(\sqrt n)$.

By the [directed Brooks theorem, Theorem 1.2](https://arxiv.org/pdf/2109.01600#page=2)
the coloring exists unless the input is a bidirected odd cycle.
Indeed if the larger of maximum indegree and maximum outdegree is two,
the only equality case at three colors in this degree range is such a
cycle. Smaller maximum degree already gives at most two colors.
Using $h\le n$ proves the quadratic box bound outside the exception.

### A different final axis at one pad

On a bidirected odd cycle numbered $0,\ldots,n-1$ retain the pair labels,
refining by a constant number of leading groups. Put $x_0$ between
$x_1$ and $x_{n-1}$, and $y_0$ above both neighboring $Y$ labels.
Put the odd vertices below $z_0$ and the nonzero even vertices above it.
The axis order on an arc into zero is $X,Z,Y$. On an arc out of zero
use $X,Y,Z$. Elsewhere use either $X,Y,Z$ or $Y,X,Z$ so that each
nonzero vertex launches on two different axes. Draw as before, with
caps behind the last two legs.

Every pad receives its arrivals on one axis from the same side.
The two launches from zero use opposite signs of $X$, so reversing
at their first bend merely switches arms. At ordinary pads a launch
reversal returns to that pad. For completeness, consider the mixed
line keys of a route in axis order $U,V,W$ from $i$ to $j$.
The middle line is indexed by $(U_j,W_i)$. The unused axis at the
first bend has key $(U_j,V_i)$ and at the second bend key $(V_j,W_i)$.
Only a reciprocal route could reuse any of these as its middle line.
It would need first and last axes respectively $(W,U)$, $(V,U)$ or
$(W,V)$. Ordinary reciprocal routes both finish on $Z$ and cannot
meet these tests. On an edge incident to zero both launch on $X$,
also ruling out all three. This proves the same stop analysis in a
box of side $O(k)$, completing the connected case.

## Evidence and limits

Run `python -B lab/test_tilt_gap.py` from the repository root.
The [constructor and tests](../../lab/test_tilt_gap.py) flood the actual
cell set and search all settled first returns using signed unit-step
slides. They check 69 loopless simple directed graphs through three
vertices, 617 ordered permutation pairs through four vertices, and
larger cycles, permutation pairs and partial graphs through 121 vertices.
The three-command tests include 18 bipartite cases through 130 vertices,
rejection of an invalid side assignment and six bidirected odd cycles
through 101 vertices. The general coloring argument is a paper proof.
The three-pad example with rows $(1,2),(2,0),(0,1)$ has 369 cells.
From pad zero its two shortest words are $(+X,+Y,-X,+Z)$ and
$(-X,+Y,+X,+Z)$. A negative test removes three caps from one route
and detects a forbidden first return through the source's other arm.

[Fekete et al., Observation 9 and Lemma 10](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=9)
give a planar four-tilt encoding with fixed words and simultaneous
normalization. The pair labels here are related to
[Edwards's harmonious coloring](https://doi.org/10.1112/S0024610797004857).
Our greedy proof includes the diagonal and bounds the sizes of color
classes for the height assignment.

This is a mathematical construction with finite checks. It does not
establish historical priority, a Lean verification, simultaneous control
of several starts, or a physical test. Reset may require placing the bead
back at a start. The [three-tilt construction](tilt_three.md) handles all graphs
of the stated degrees at optimal worst-case volume by mixing arrival axes.
