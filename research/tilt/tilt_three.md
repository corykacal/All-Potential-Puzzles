# Three tilts at optimal volume from a known pad

**Every directed graph of maximum indegree and outdegree two fits in a
connected three-dimensional tilt maze in a box of side $O(\sqrt n)$.
Each arc takes exactly three tilts on its unique shortest route.**
Three is sharp. A five-pad graph forces at least three tilts for some
arc under the first-return rule at every volume. Even the deadline
rule alone cannot realize that graph in two tilts.
The construction handles arbitrary commands, including mistakes. It
drops the fixed final-axis condition from the
[earlier coloring argument](tilt_gap.md#three-tilts-for-every-connected-graph-if-volume-can-grow).
Only a set of widely separated pads needs a different arrival axis.
This removes the need to bound the height of a two-coloring on the
whole graph.

## Statement and cost

Use one bead, one distinct marked pad per vertex and a finite set of
open cubic lattice cells. Each command chooses one signed axis and
slides the bead to the far end of its current open interval. A blocked
command leaves it still. Only settled cells count. Price each tilt at
one. As in the [run bound](tilt_bound.md#the-experiment), ignore self
loops and merge parallel arcs.

For every such graph on $n\ge 1$ vertices, the other pads reachable
before any intervening pad stop are **exactly** the out-neighbors.
This holds for arbitrarily long words. Each neighbor has exactly one
three-command word and no shorter word from that pad. Consequently
the same relation holds with deadline three. Distances between pads
are three times directed graph distance, and shortest command words
correspond bijectively to shortest vertex paths. Split at all pad stops
to see this, deleting any returns to the same pad in a shortest route.

Both the worst-case number of open cells and worst-case box volume are
$\Theta(n^{3/2})$, by the [two-permutation lower bound](tilt_bound.md#two-choices-force-a-large-cut).
The word can be selected before play given the current pad and next
arc. There is no requirement to use one word per input from every pad.
Under that stronger requirement even an individual cycle can
[rule out three commands](tilt_depth.md#lower-bound-from-the-signs-of-the-commands)
at every volume.

The time and volume obstructions can hold on the same inputs. Take
the disjoint union of the five-pad example below and a hard pair of
permutations on $n-5$ vertices. Both parts remain pairs of permutations
on their respective sets. No arc can cross parts. For a deadline,
discarding the marks of one part preserves the deadline relation on
the other. For first returns, the sequence of pad visits from either
part cannot leave that part, so the same restriction works.

## A short directed coloring after removing separated vertices

Write $G$ for the underlying simple undirected graph. Its degree is at
most four. Greedily choose a maximal set $S$ of vertices with pairwise
distance at least three in $G$. Call its members centers. Their closed
neighborhoods are disjoint. Every remaining vertex is at distance one
or two from $S$. Isolated vertices are centers.

**Lemma.** The remaining vertices admit two signs such that each sign
induces an acyclic digraph and every directed path of one sign contains
at most 15 vertices.

In each distance layer, every vertex has a neighbor closer to $S$.
The graph within that layer therefore has maximum degree at most
three, so four independent sets cover it by greedy proper coloring.
Process the four sets at distance two first, then the four sets at
distance one. These are eight ordered rounds, with no adjacency inside
a round. Each vertex still has an unprocessed neighbor in a closer
layer or in $S$. It has at most one earlier in-neighbor or at most
one earlier out-neighbor. Choose one such direction, and give the
current vertex the opposite sign from its unique earlier neighbor if present. Otherwise
choose either sign.

A monochromatic directed path cannot have a strict internal maximum
in its sequence of round numbers. That would give both an earlier
in-neighbor and an earlier out-neighbor of its own sign. Consecutive
rounds on the path differ. The sequence therefore decreases and then
increases, with at most $8+8-1=15$ vertices. A monochromatic directed
cycle would have a maximum, also impossible.

This is related to the reverse breadth-first greedy rule in
[Four proofs of the directed Brooks' Theorem, Lemma 1.3 and Section 2](https://arxiv.org/pdf/2109.01600#page=3).
The independent rounds give the path bound. The maze will accommodate
the excluded vertices directly.

## Giving each arrival a clear direction

Start with the [coordinate pair labels](tilt_gap.md#coordinates-that-distinguish-neighboring-pairs).
For two different axes $U,V$ the pair $(U_i,V_j)$ identifies the
ordered pair $(i,j)$ among diagonal pairs and ordered adjacent pairs
of $G$. This holds in both orders of the vertices. In particular
adjacent vertices differ in all coordinates. The labels use
$O(\sqrt n)$ positive integers per axis.

On each axis refine the labels by putting the following group number
first, then ranking the resulting pairs in lexicographic order. There
are constantly many groups, and the original label can still be
recovered from a refined one. Thus the range bound and all pair
distinctions survive.

* **X.** Each center gives its two successors opposite groups $-1,+1$,
  or its only successor group $-1$. All other vertices, including
  centers, get zero. Disjoint center neighborhoods make this consistent.
* **Y.** Centers have group one, all other vertices zero.
* **Z.** Centers have group zero. For another vertex $v$ take the
  number of vertices on a longest directed path of its own sign ending
  at $v$, and multiply by the sign. This gives a group from $-15$ to
  $15$.

For a positive vertex each predecessor has lower $Z$. A positive
predecessor's longest path extends by one vertex, and all other
predecessors have nonpositive groups. For a negative vertex every
predecessor has higher $Z$. All predecessors of a center have lower
$Y$. Thus all arrivals at a pad will approach from one side.

## The routes

A route in order $U,V,W$ changes one coordinate at a time from its
source value to its target value. Assign orders by this table.

| Arc | Order |
|---|---|
| Leaving a center | $X,Y,Z$ |
| Entering a center | $X,Z,Y$ |
| Between noncenters | $X,Y,Z$ or $Y,X,Z$ |

At a noncenter assign distinct first axes to the outgoing arcs.
This is possible since at most one neighbor is a center. A center
launches both ways on $X$ when it has two choices, by its successors'
$X$ groups. At every pad the incoming axis is separate from all launch
axes. For reciprocal arcs either both launch on $X$ or both finish
on $Z$.

Multiply every coordinate by 12. Open every cell of each of the
three straight runs. On the second and third runs additionally open
one cell behind their starting points, opposite travel. Call these
extra cells caps. When several final runs end at the same pad, the
outermost cap is the end of their union on the side away from the
pad. An interior cap on that line gives no stop.

## Checking every possible stop

For an arc $i\to j$ in order $U,V,W$, write coordinates in that order.
The two bends are

$$
A=(U_j,V_i,W_i),\qquad B=(U_j,V_j,W_i).
$$

Launch and arrival lines have diagonal keys, namely the two fixed
coordinates of one pad. Only their own pad can use them. Every
middle line has a mixed key. The following are the three mixed keys
at the bends. The last column gives the only possible first and
last axes for a *different* arc to use that line.

| Line | Key | Required first and last axes of reverse arc |
|---|---|---|
| Middle $V$ | $(U_j,W_i)$ | $W,U$ |
| Unused $W$ at $A$ | $(U_j,V_i)$ | $V,U$ |
| Unused $U$ at $B$ | $(V_j,W_i)$ | $W,V$ |

Indeed, mixed keys identify the two vertices. Another middle run can
only belong to the reverse arc, since parallel actions were merged.
For reciprocal arcs both launching on $X$, none of the required first
axes is $X$. For reciprocal arcs both finishing on $Z$, none of the
required last axes is $Z$. Thus the middle line is private and the
two unused lines carry no runs.

At a pad or bend, the pitch separates different parallel lines. A
perpendicular segment crossing a line does so at a multiple of 12,
which cannot create an unintended neighbor just beyond a stop.
A terminal cap lies one cell off that grid on its run axis and has
no sideways exit. These observations and the line checks give all
possibilities.

1. At a pad, a tilt along an incoming line can only wait or go to the
   outermost cap. The only exit from that cap returns to this pad.
2. At $A$, reversing the launch goes back to the source or directly to
   the other launch bend of a center. The middle run goes to $B$,
   possibly after a trip to its cap.
3. At $B$, reversing the middle run goes to its cap and back to $B$.
   The final run reaches the target, possibly via its outermost cap.
   Crossing another incoming bend in flight cannot switch routes.

Thus there is no way to reach a different pad except by one of the
source's intended arcs. Three tilts suffice only by taking all three
direct advances. This proves the first-return and shortest-word claims.

## Joining disconnected inputs

For each source with an outgoing arc, select one such arc. Its $X$
run is first or second. At three cells into that run, extend a vertical
line down to $Z=0$. Continue on that plane to $Y=0$ and then to the
origin. Every nontrivial component touches this connected set.
For an isolated vertex add a six-cell blind arm in positive $X$ and
attach its third cell the same way. Its only new stop is the blind end,
which returns to the same pad.

The vertical connections have $X$ congruent to $3$ or $-3$ modulo
12. They are at least two cells in $X$ from every original stop
and cap and three from any blind end. The zero plane is below all
original stops and caps by at least eleven cells. The blind arms
use private diagonal lines and end halfway between grid coordinates.
Thus these added cells leave every earlier stop and its exits intact.
The connections intersect runs only in flight. All coordinates remain
in a box of side $O(\sqrt n)$.

## Why two tilts cannot always suffice

Take five vertices numbered modulo five, with arrows $i\to i+1$ and
$i\to i+2$. This is a tournament, so every pair has exactly one arrow.
It is also a pair of permutations. Require the first-return rule, and
suppose each arrow's target can be reached in at most two tilts. We
even allow those short routes to have an intermediate pad stop. The
following finite obstruction applies to **all** board sizes.

1. For each pair the two pads must agree in at least one coordinate.
   If they agree in two coordinates, their arrow is realizable by
   a single tilt. Indeed a two-command trip confined to that axis
   must still end at an endpoint of the same interval. Two distinct
   axes cannot produce a net change on just one unless one tilt waits.
2. No three pads are collinear on a grid line. They would all be in
   one interval by the preceding point. At least two of them are
   targets among their three arrows, so both ends would be pads. Then
   the two ends could reach each other in a single tilt, contrary to
   the tournament.
3. For a pair differing on two axes, a shortest route uses each once
   in one of two orders. The bend is obtained by changing the first
   coordinate in that order to its target value. If it is pad $p$,
   both arrows through $p$ must exist since both legs are single
   tilts. Mark routes without such an intermediate pad as clear.
   Single-tilt routes are always clear.
4. For clear routes $i\to j$ and $j\to k$ where $i\to k$ is absent,
   their last and first axes, respectively, must differ. Otherwise
   at the stop before reaching $j$ take the first command of the
   second route. It lands at the same endpoint as it would from $j$,
   since both starts lie on the same interval. The remaining commands
   reach $k$ with no internal pad stop, a forbidden first return.

These tests depend only on equality patterns and axis orders. For
each axis list the 52 partitions of five pad indices. Represent a
partition by numbering its classes in order of first occurrence.
Take every unordered triple of partitions with repetition, since axes
can be permuted. After points 1 and 2 there are 281 coordinate patterns.
For each, enumerate the Cartesian product of allowed route orders
from point 3. After point 4 there are seven surviving combinations of
coordinate pattern and route orders.

Finally order each axis's coordinate classes in every possible way.
Two arrivals on the same axis at one pad must approach it from the
same side. Two launches from a pad on the same axis that require
different endpoint coordinates must take opposite signs. Each test
uses just that axis's ordering since a shortest route never changes
the same coordinate twice. None of the seven combinations has a
passing order on every axis.

The function `two_tilt_obstruction` in the
[checker](../../lab/test_tilt_three.py) enumerates these necessary
conditions. No bound on unmarked cells or gap sizes enters the
enumeration. This is a computer-assisted lower bound for first
returns, including the combined contract.

### The deadline rule alone

The same example rules out a deadline of two without requiring first
returns. Points 1 through 3 still apply. For point 4 a splice can use
three tilts, so apply it only if at least one route is a single tilt.
The splice then takes at most two and an intermediate pad does not
matter. This leaves 2,929 choices of coordinate pattern and routes.
The two axis-order comparisons above leave 1,882 choices admitting at
least one possible ordering on each axis.

For each axis and candidate order, make the following additional
necessary tests on the legs of the selected routes.

1. A leg from $p$ to $q$ forces its closed interval open. Reject an
   order if any forced interval on this line contains $q$ and extends
   beyond it in the direction from $p$ to $q$. The bead would slide
   past $q$.
2. On each line merge intervals sharing a point. Every pad or bend in
   a merged interval can reach every required leg endpoint in it in
   at most one tilt. Indeed they all lie on the same maximal open run,
   and each required endpoint must be a signed end of that run.
   Record these forced moves. No assumption is made that two disjoint
   intervals stay disconnected.

Only 20 choices admit an ordering on every axis after the overshoot
test. For each of them take every combination of possible forced move
sets across axes. Include zero moves at pads and check all pairs of
successive moves. Every combination forces a forbidden arrow in at
most two tilts. This is the `deadline=True` branch of the same
checker. A deadline of one would require every pair to differ in just
one coordinate, hence all five to lie on one grid line, already ruled
out by point 2.

## Compiling arbitrary finite degrees

The first-return result extends to **every finite simple directed
graph** if the number of tilts per arc may grow. For $n$ vertices
and $m$ arcs, a box of volume $O((n+m)^{3/2})$ suffices. At each
vertex build an outgoing binary tree rooted at its pad and an incoming
binary tree directed toward that same root. For positive degree $d$,
give the corresponding tree $d$ leaves and height
$\lceil\log_2 d\rceil$ by splitting the leaves as equally as possible
at each branch. A singleton tree uses the pad as its leaf. Omit trees
of degree zero. Give each original arc a distinct outgoing leaf of
its source and a distinct incoming leaf of its target. Connect the
two by a directed edge.

The expanded graph has $O(n+m)$ vertices and both degrees at most two.
Compile it and then unmark the new pads. Every walk can still be
parsed at the expanded pads, whether marked or not. Between different
original pads with no original pad stop inside, it must descend an
outgoing tree, traverse a connector and ascend the incoming tree,
apart from idle returns to expanded pads. Thus no unintended first
return appears. An original arc $i\to j$ costs at most

$$
3\left(\lceil\log_2 d^+(i)\rceil + 1 +
       \lceil\log_2 d^-(j)\rceil\right)
$$

tilts. To obtain a common deadline as well, take $r,s$ to be the
ceiling binary logarithms of the maximum outgoing and incoming
degrees, taking zero in the edgeless case. At each nonempty tree
keep the prefixes of distinct chosen leaf addresses of length $r$
or $s$ respectively, allowing unary branches. This uses at most
$n+m(r+s)$ expanded vertices. Every original arc now has minimum
length $3(r+1+s)$ and two successive different-pad advances cannot
fit that deadline. These are upper bounds for larger degrees. The
tree reduction is a mathematical corollary outside the tested code.

## Checks and limits

Run `python -B lab/test_tilt_three.py`. The
[constructor and tests](../../lab/test_tilt_three.py) use the
[cell-by-cell slide rule](../../lab/tilt_depth.py) to search first returns
from every pad under all six directions. They compare the entire
reachable relation, shortest words and their multiplicities with the
input. The suite covers all 1,768 loopless simple directed graphs of the
stated degrees on one through four labeled vertices, plus larger cycles,
permutation pairs and partial graphs through 127 vertices. It flood
checks connectivity on all inputs through three vertices and selected
disconnected examples. Removing both caps on one route exposes a
forbidden first return in a negative control.

For the five rows $(1,2),(2,3),(3,4),(4,0),(0,1)$ the constructor
selects center zero and $Z$ groups $(0,1,-1,2,-2)$. It opens 1,080
cells. The two exits from zero are $(-X,-Y,+Z)$ and $(+X,-Y,-Z)$.

For comparison, [Fekete et al., Observation 9 and Lemma 10](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=9)
use four planar tilts per letter with a common word across all starts.
The three-command result here changes the control requirement, uses
three dimensions and imposes a bound on indegree as well as outdegree.

This is a mathematical construction with a finite lower-bound proof
and regression tests. It establishes no historical priority or Lean verification. The
model assumes full settling, one bead and observations only at stops.
Reset can require placing the bead back at the starting pad. No
fabrication tolerance or physical trial is inferred.
