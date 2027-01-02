# Loops and solution classes in the sliding box

**Theorem.** Take the actual [plates, rods and fixed walls](../../proofs/PlatesOnRods.lean)
for a list $F$ of clauses of length at most three. Allow arbitrary simultaneous
translations, with contact allowed and interiors disjoint. Let $P$ be the space
of all fitting arrangements. Let $X$ be the union of exactly those faces of the
unit cube whose vertices all satisfy $F$, with one coordinate per plate,
**including helper plates**.

Reading the plates gives a homotopy equivalence $\pi:P\to X$. In particular,
for **any** two full arrangements $A,B$, projection gives a bijection

$$
\{\text{paths } A\to B\text{ in }P\}/\simeq_{\rm ends}
\quad\longrightarrow\quad
\{\text{paths } \pi A\to\pi B\text{ in }X\}/\simeq_{\rm ends}.
$$

Here a deformation is a continuous family of legal paths with both endpoints fixed.
With $A=B$ this is an isomorphism of fundamental groups, including the group
operation since projection respects concatenation. The theorem also keeps higher
homotopy groups. It covers intermediate starts and finishes and every choice of rods.

- [Lean checks the geometry, equivalence and path statements](#what-was-checked).
- [For a table of legal switch settings](#returning-to-the-visible-switches),
  the specific clause splitting used for that table also permits forgetting
  the helper plates. This keeps the full topology of the visible settings.
- [For a puzzle specified by a reversible move graph](#reading-a-reversible-puzzle-graph),
  a further choice of circuit makes the reading into the graph itself an equivalence.
  This is a written proof. Solution classes then have unique reduced move sequences.
  At [every budget on travel in the graph](#solution-families-at-each-graph-budget)
  each affordable reduced walk gives one contractible component.
- [For parts with gaps](#a-sharp-bound-for-trimming-boxes), a written proof gives a
  sharp uniform bound for one way of trimming solids. Arbitrary fine detail within
  the same error envelope can introduce [extra loops](#small-tabs-can-add-loops).

Here no part turns. The [free rotation theorem](plate_turns.md) extends the
equivalence to components reached from correctly assembled seats. Its small
gap depends on the design. Both arguments use the wall of the construction
with the exterior occupied. They make no assumptions about speed, force or
a prescribed sequence of pushes.

## The continuous configuration space

A plate translates by $(0,x_i,0)$ and a rod by $(u_r,0,v_r)$, all readings in
$[0,1]$. These ranges follow from the walls. To see this, choose floor or ceiling
once per spatial axis and round **every** part that way on that axis. A separating
inequality between two unit cells has an integer offset, so monotonicity and
commutation with integer translation preserve it. Every such rounding therefore
fits. The whole-placement theorem `fits_iff` forces both roundings of each fixed
coordinate to be zero and both roundings of each moving coordinate to lie in
$\{0,1\}$. This proves the asserted ranges without imposing guides.

For a point of a unit cube, fix the coordinates at stops and let the others
vary freely. Call this its *smallest face*. A literal is *pinned* if its plate
is exactly at the stop that makes it true. Number the slots of a nonempty clause
$0,1,2$, repeating the list cyclically if necessary. The slot selected by a rod
corner is given by the following table.

| Rod height $v$ | $u=0$ | $u=1$ |
|---|---|---|
| 1 | 2 | 2 |
| 0 | 0 | 1 |

**Exact test.** Every corner of the rod's smallest face must select a pinned
literal. A clause containing both signs of a variable imposes no test and has
a free rod. An empty clause has an oversized rod and no legal pose.

For necessity, choose the spatial roundings on the first and third axes to
obtain any desired corner of this rod. Rounding the second axis both ways
must make the *same* selected literal true by `fits_iff`. This pins that plate.

For sufficiency the test implies that *every independent choice* of roundings,
even separately for each moving part, is a legal whole placement. If two open
unit cells overlapped, their left ends in each coordinate would differ by less
than one. Their floor/ceiling sets would share an integer, for example the
larger floor. Choosing these roundings for the two cells would give a whole
collision. This proves sufficiency even for simultaneous motion. It also proves
that $P$ is the cubical complex obtained by filling all legal coordinate cubes
of the whole plate-and-rod arrangements.

Over a legal plate face every non-tautological clause has a pinned literal.
Otherwise assign each free variable in that clause the value falsifying its
occurrences. There are no opposite signs, so this gives an illegal corner.
Conversely the rod test supplies such a literal for each clause and implies
$x\in X$. A pinned slot gives a rod position over the entire face. Thus $\pi$
is onto. At a fixed reading the rod choices form a product of points, edges,
L-shaped paths and filled squares. In particular a loop made by rods alone
contracts with the plates held still.

## A continuous inverse up to homotopy

The local rod choices must work together when the plates change faces. Write
$[z]=\max(0,\min(1,z))$. Set

$$
S(x)_i=[3x_i-1],\qquad w_j(x)=[3h_j(x)-2],
$$

where $h_j$ for a clause slot is $x_i$ for a positive literal and $1-x_i$
for a negative literal. Define $s(x)$ to have plates $S(x)$ and, for each
rod, coordinates $(w_1,w_2)$ computed from the **original** $x$.

A pinned slot has weight one. A positive weight pins that slot at $S(x)$.
Consequently every possible top corner at the target is safe, as is a possible
bottom right corner. If bottom left is possible then $w_1,w_2<1$. The common
pinned slot must be 0. This proves $s(x)\in P$. A tautology needs no test.

Move from $x$ to $S(x)$ coordinatewise within the smallest face. This is a
homotopy $1_X\simeq\pi s$. For $1_P\simeq s\pi$, perform three stages, each
on a third of the time interval.

1. Move the plates as above with every rod still. Existing pins persist.
2. Move each rod vertically to $w_2$. If its old height was positive, slot 2
   was pinned and the target height is one. From height zero a rise is safe
   whenever the target height is positive, since then both top corners are safe.
   No new bottom corner is needed.
3. Move each rod horizontally to $w_1$. The heights now agree with the target.
   Every required corner already occurs at one of the two ends of this stage.

This order avoids cutting diagonally across a missing corner. All operations
are continuous, even across changes of the smallest face. Linear interpolation
works. The Lean proof uses the equally continuous interpolation
$\max(\min(a,b),\min(a,1-t),\min(b,t))$ from $a$ to $b$. Both fix equal inputs.
The proof restricts to any subcomplex of $X$ and its full inverse image, since
no plate ever leaves its original face.

### Keeping the actual endpoints

Let $K(Q,t)$ be the three-stage motion and write $K_A$ for the path
$K(A,-)$. Its plate reading depends only on $\pi A$. Write $L(x,t)$ for
that reading, including the two pauses. Thus $\pi K(Q,t)=L(\pi Q,t)$.

An inverse on solution classes sends a plate path $\alpha$ to

$$
K_A * (s\circ\alpha) * \overline{K_B}.
$$

For a physical path $\gamma$, the square $K(\gamma(t),u)$ deforms $\gamma$
to $s\pi\gamma$ with moving ends. At each $u$ prepend the initial fraction
$[0,u]$ of $K_A$ and append the reversed fraction of $K_B$. This fixes both
ends and gives the displayed inverse applied to $\pi\gamma$. The initial
pauses disappear by reparametrization. The same argument with $L$ proves the
other composite. All formulas work for continuous families of paths.

**Waiting can be necessary.** For $a\lor b$ the slots are $a,b,a$. Traverse
$01\to11\to10$ with no pause. The first open edge requires the bottom right
corner. The second excludes it, even in the closure of its allowed rod set.
There is no continuous lift with that exact clock. Pausing at $11$ lets the rod
change. The equivalence is about solution classes and does not give a continuous
right inverse with $\pi s=1_X$.

## What counts as the same solution

### Clauses on switches

Between whole settings, use legal one-bit walks. Two walks give the same class
exactly under insertion or removal of an immediate reversal and exchange of
the two routes across a legal square. Indeed, the graph has only cancellation
relations. Each attached square adds its boundary relation, and cells of higher
dimension leave the fundamental group unchanged
([Hatcher, Proposition 1.26](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=59)).
For paths with different endpoints, append the reverse of one fixed reference
path to obtain based loops. This is precisely the relation `Deform` of
[NoIdleLoops](../../proofs/NoIdleLoops.lean) on legal walks.

For example, two unconstrained plates fill a square. Its boundary contracts.
In contrast, $(a\lor b\lor c)\land(\neg a\lor\neg b\lor\neg c)$ removes
$000$ and $111$ from the cube. The six remaining vertices form a hexagon
with no filled squares. Its two three-move routes from $100$ to $011$ are

$$
100\to110\to010\to011,\qquad
100\to101\to001\to011.
$$

Joining one to the reverse of the other goes around the generator of
$\mathbb Z$. No motion of the two rods can turn either solution into the other.

### Reading a continuous play and its price

For a plate path between vertices, remember the last stop of each coordinate.
Report a flip only on reaching the opposite stop. Each coordinate travels a
full unit between consecutive reports of that coordinate. Uniform continuity
and finiteness of the plates give finitely many reports, even if the path
crosses a midpoint infinitely often.

Between reports the remembered vertex is a corner of the current smallest
face. At an event a closed face contains the old vertex and the event point,
by taking a subsequence approaching from the left among finitely many faces.
All mixed vertices for simultaneous flips lie in that face. Report the flips
in any order. Different orders differ by legal square exchanges. Insert pauses
in the original path at the events, run the reported edges during those pauses
and keep the reported path constant otherwise. Pointwise straight interpolation
stays in a common legal face and fixes both ends. The report therefore represents
the original class.

Conversely, for each legal edge pick one common pinned slot per clause, with
any corner for a tautology. At its initial vertex adjust the rods within their
connected sets, slide the plate with the rods held, and repeat. At the end
adjust to the prescribed rods. This realizes every walk exactly with waits.

For nonnegative weights $c_i$, charge $\sum_i c_i\,\mathrm{Var}(x_i)$ and
charge zero for rods. Each reported flip costs at most the variation spent
on its plate since its preceding report. The edge realization attains its walk
cost. Thus **in each class separately**, the minimum is the least weighted
walk cost in the class. It is attained, since bounded costs allow only finitely
many counts for each positive weight. Zero weights allow free helper plates.
This does not price elapsed time or the effort of moving those helpers.

### Returning to the visible switches

For any set $R$ of legal $n$-bit positions, take one clause per forbidden
position asking for at least one differing bit. The full plate complex of
these long clauses is exactly $X(R)$. The following verifies the extra
projection used in the table construction of
[`every_puzzle_keeps_loops`](../../proofs/LoopsKept.lean).

Split a non-tautological clause $A\lor B$ into
$(A\lor u)\land(\neg u\lor B)$ with a fresh helper $u$. This is the
[clause-splitting argument](compact_compiler.md#lemma-1-splitting-clauses-keeps-the-topology)
of [Schnider and Weber](https://arxiv.org/pdf/2307.03446#page=8).
Here is an explicit homotopy inverse. Seat the old readings with $S$ and
set $u$ to the largest weight of a literal of $B$, or zero for an empty $B$.
If this weight is positive, $B$ is pinned after seating. If it is less than
one, $A$ was already pinned. These are exactly the two tests when the new
coordinate can take the corner 1 or 0, respectively. To perform the homotopy
first seat the old readings, retaining all pins. Then interpolate the helper
to its target inside its allowed point or interval. On the old space just
seat the readings. This proves that forgetting this helper is an equivalence.
For an old edge, a common pinned literal selects one helper stop throughout,
and the helper can adjust at either end. This also lifts a walk with any
specified endpoint choices and no further old flips.

Repeatedly splitting, with empty blocks at both ends, gives for a clause
with literals $\ell_0,\ldots,\ell_{n-1}$ the units $u_0,\neg u_n$ and the
clauses $\neg u_i\lor\ell_i\lor u_{i+1}$. Thus each forbidden position uses
$n+1$ helper plates and $n+2$ rods. Compose the equivalences and the edge
lifts. Reading just the original $n$ plates now gives a homotopy equivalence
to $X(R)$ and preserves the least visible flip cost in each class between
whole arrangements. The lower bound follows by reporting the visible path
directly in $X(R)$. This construction can be exponentially large in $n$.

## Reading a reversible puzzle graph

For a puzzle whose intended space is a graph, filling an arbitrary four-cycle
would give the wrong answer. Here is the precise extra step for the circuit of
[`small_exact`](../../proofs/NoIdleLoops.lean). It gives a continuous map to
the graph, including during a move. The argument completes the observation
about rooms in the introduction of that file.

**Graph theorem.** Take a nonempty finite simple undirected graph $G$. Suppose
its positions have distinct $n$-bit pictures and a $g$-NAND circuit on a pair
of pictures reports validity of each and adjacency for distinct valid pictures.
There is a box with

$$
(28n+3g+37)\ \text{plates}+(66n+7g+80)\ \text{rods}
=94n+10g+117\ \text{moving solids}
$$

and a continuous reading $P\to |G|$ that is a homotopy equivalence.
Between any prescribed arrangements reading vertices, classes correspond
bijectively to graph walks reduced by cancelling immediate reversals. Every
unreduced walk can also be played in order with waits. All counts refer to
moving solids, with the housing fixed.

**Proof.** First consider the machine for an arbitrary two-picture circuit $C$.
Use the cubical complex of `UniversalPuzzle.Fits` in
[UniversalPuzzle](../../proofs/UniversalPuzzle.lean). Its vertices are exactly
the satisfying settings of the short clauses by `plain_rules`, so its filled
cubes are exactly those of $X$. Relabel its bits as plates.

1. **Rooms.** Hold the main pointer at side $b$ and the uncovered picture
   at $x$. Its twin bits are forced to agree with the picture. On any cube,
   equality of two distinct bit coordinates at all corners fixes both.
   Each room $R_{b,x}$ is contractible. Move the pointer twin to $b$, then
   `free` to one, then `alike` to zero. The first move is unrestricted
   when `free` is zero and already correct when it is one. The second
   releases the tests of the circuit. The third releases picture equality.
   Clear the covered picture, its twins and the gate triples to zero.
   The remaining gate restriction forbids only the all-one triple and is
   preserved by clearing. At each step all corners of the swept cube pass
   the tests. This gives a continuous contraction within the room.
2. **Passages.** On a cube where the main pointer varies, `free` must be
   zero, since otherwise the pointer and its twin would have to agree at
   independent corners. Both pictures and their twins are now fixed, say
   $x,y$, and the gate triples are uniquely determined by the circuit.
   Such a cube exists exactly when $x=y$ or $C(x,y)=1$. For each such
   ordered pair all these cubes with their faces form one product
   $[0,1]_{\rm pointer}\times[0,1]_{\rm twin}\times J$. The allowed
   `alike` coordinate $J$ is $\{0\}$ for distinct pictures, $\{1\}$ for
   equal pictures rejected by $C$, and $[0,1]$ for equal pictures accepted
   by $C$. Different products are disjoint. Their two end faces lie in
   $R_{0,x}$ and $R_{1,y}$.
3. **Reading.** Collapse each disjoint contractible room to its own vertex.
   These are finite CW subcomplexes, so each quotient is a homotopy
   equivalence ([Hatcher, Proposition 0.17](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=24)).
   In each product contract its last two factors to a point, keeping the
   pointer coordinate. This descends through the collapsed ends and leaves
   one edge per ordered pair. Contract the disjoint edges $x=y$. The result
   has one vertex per picture and one edge per accepted ordered pair of
   distinct pictures. The map is constant on rooms and uses the pointer
   as the parameter on each surviving edge.
4. **Choosing the circuit.** The circuit `exact_circuit` accepts between
   distinct valid pictures precisely one order of each move, using the
   lexicographic order. Every invalid picture has just one edge, from a
   chosen valid start picture, and reads as that start. Contract those leaf
   edges. The result is $|G|$. The counts follow from `small_exact` and
   one rod per short clause. Composing with $\pi$ proves the theorem.

For any graph vertex its inverse image in $X$ is a union of rooms and
passages over a contracted tree, hence is contractible by the same argument.
The full inverse image in $P$ is contractible by the subcomplex restriction.
For each edge one may move only the main pointer along a passage at fixed
twin and `alike` stops, using a common rod setting on that edge. The vertex
fibres connect successive passages and the prescribed endpoints. This proves
the walk realization assertion. A path in a graph lifts to a tree after its
starting lift is chosen, and its ending lift determines the unique reduced
walk ([Hatcher, section 1.A](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=94)).
Consequently a loop contracts exactly when its word cancels completely.
The geometric length of the graph reading, with unit edges, has minimum
equal to that reduced length in each class.

The circuit choice matters. Accepting both orders of a genuine edge leaves
two parallel passages after the equality edges contract. Traversing one and
returning by the other gives a nontrivial loop whose displayed word cancels.
This explains the failure proved discretely in `right_not_exact`. Forgetting
arbitrary helper plates can also lose loops.

### A switch rule given only by a circuit

If the intended target is the **filled** complex of a switch rule $R$, its
two-skeleton suffices for solution classes. In [the compact compiler](compact_compiler.md),
use three copies and certify just the faces of dimension at most two. They
form a subcomplex and the longest chain has three elements. The same proof of
Theorem 2 applies to this family, since it uses only inclusion, the selected
faces and the chain bound. A circuit checks that at most two bits vary and
tests at most four corners with the given validity circuit. This takes
polynomial size. Compose the resulting equivalence with $\pi$ and then
include the two-skeleton in $X(R)$. This preserves all path classes. Full
topology from a vertex circuit alone in unbounded dimension remains open.

## A sharp bound for trimming boxes

Measure length in cells. Cover each nominal solid, including the fixed wall,
by closed axis-aligned boxes with integer corners and positive side lengths.
Take their union exactly, with a locally finite cover for the exterior.
Independently retreat each face of each box by between zero and $\delta$ for
a mover or between zero and $\omega$ for the wall. Use the union of the
resulting boxes as the actual solid. To keep a connected grid part in one
piece, include each cell and also the two-cell box of each face-adjacent pair.
After the allowed trims the latter still overlaps both trimmed cells in volume.

**Trim theorem.** Let $P'$ be the new space of translations. If

$$
h=3\delta+\omega<\tfrac12,
$$

then inclusion $P\hookrightarrow P'$ is a homotopy equivalence fixing all
whole placements throughout both homotopies. In particular the bound is
$\delta<1/8$ for walls and movers trimmed equally, or $\delta<1/6$ for fixed
untrimmed walls. It is independent of the number of parts. Contact is allowed.

**Confinement.** Put $d=\delta+\omega$. A mover against the wall, considered
alone, satisfies for every nominal box pair some separating inequality of the
form $r\le k+d$ or $r\ge k-d$ with $k$ integral and $r$ a translation coordinate.
For any $\theta\in(d,1-d)$, rounding each coordinate to $\lfloor r+\theta\rfloor$
satisfies the corresponding nominal inequalities. The whole wall tests
`plate_place` and `rod_place` therefore apply, including exclusion of an
oversized rod. Letting $\theta$ approach both ends shows that every nominally
fixed coordinate lies in $[-d,d]$ and every active one in $[-d,1+d]$.

**Straightening.** Set the fixed coordinates to zero and map every active
coordinate by

$$
D(r)=\left[\frac{r-h}{1-2h}\right].
$$

Write $D$ also for this map of arrangements. For any plate box and rod box
choose an actual oriented separating axis. Exactly one of the two parts is
active on it. Removing the passive displacement costs at most $d$ and undoing
the two trims costs at most $2\delta$. Hence the active coordinate satisfies
$r\le k+h$ or $r\ge k-h$. In the first case $D(r)\le k$ and in the second
$D(r)\ge k$. Indeed the only tight cases are the stops $0,1$, since $d+h<1$.
The same reasoning applies to wall tests, with error at most $d$. For a
passive coordinate against the wall, setting it to zero works since $2d<1$.

Thus the chosen separating inequality holds for the actual boxes at both
ends of the straight segment to $D$, and for the nominal boxes at the final
end. It persists throughout by affinity. Two plates stay apart independently
of those choices. Their nominal swept layers have at least one cell between
them. Two unspoiled rods have at least two cells between their swept lanes
$[8r,8r+6]$ along the first axis. Each margin loses at most $2d<1$.

This proves $D:P'\to P$ and gives a homotopy in $P'$ from the identity to
inclusion after $D$. Starting in $P$, the same segment stays in the smallest
legal cube since $D$ fixes the stops. This proves the other homotopy. The
reading on $P'$ is $\pi D$, so the previous class results apply. The price
statement uses the variation of the calibrated plate reading $D(r)$.
For any prescribed endpoints in $P'$ one may first travel to their images
under $D$ and use the corresponding endpoint paths. These adjustments can
cost travel away from whole placements.

### Why the constant cannot be increased

Use two plates $a,b$ and the two clauses
$(a\lor b)\land(\neg a\lor\neg b)$. The nominal solutions $01,10$ are isolated.
Take uniform face retreats $\delta,\omega$ with $3\delta+\omega=1/2$ and
$0<\delta$, $0\le\omega<1/2$. Use the cell and adjacent-pair cover just described.

For these uniform trims one may check pairs of unit cells. To justify this,
suppose two trimmed larger boxes overlap in their interiors. On one axis the
differences of translated origins of their constituent cells form a progression
of step one. Its smallest term is less than $1-e$ and its largest greater than
$-(1-e)$, where $e$ is the sum of the two face retreats. Since $e<1/2$,
some term is strictly between these bounds. Choose such a pair independently
on all three axes. This gives overlapping trimmed unit cells. The converse
holds since those cells are included.

Start with rod corners $(1,0)$ for the positive clause and $(0,0)$ for the
negative clause, selecting $b$ and $\neg a$. Use the following five straight legs.

1. Shift the positive rod by $-d$ and the negative one by $+d$ along the
   second axis. Nominal wall separations can lose $d$.
2. Move both plates to $1/2$. Each selected arm is at least
   $1/2+d=1-2\delta$ from its plate layer in origin coordinates. The other
   arm clears its plate in the first or third axis.
3. Exchange the rods' first-axis readings $1,0$ to $0,1$, keeping both
   heights zero. At the midpoint plate setting **all** arms have the required
   second-axis separation from their corresponding layers.
4. Move the plates to $10$. Now the selected literals are $a$ and $\neg b$.
5. Return both rods to zero second-axis displacement.

The cores stay in the two-by-two windows. End bars and arms of other layers
are at least $2-d$ away in second-axis origin coordinates from those plates.
The two rod lanes and the plate chambers stay disjoint. Wall clearance
throughout follows by applying the permitted shift $d$ to a wall-legal
nominal pose of each part separately. Thus at equality the two components
join. This example shows sharpness for the whole family, even for reachability.

## Solution families at each graph budget

Give the graph edges unit length. Fix physical ends reading vertices and give
continuous paths the uniform topology. Use the length of the **displayed graph
path** as price. Internal work within a vertex costs zero. This is a different
meter from summing the travel of all plates. The following applies to the
exact graph box and to the controlled trims above.

**Budget theorem.** At every budget $L$ the physical path space of price at
most $L$ has one contractible component for each reduced walk of at most $L$
edges between the displayed ends. Increasing $L$ preserves these labels.
The same contraction works at all budgets for a given label.

**The geometry over an edge.** Write $f$ for the graph reading, using $\pi D$
before the graph map in the trimmed case. Each vertex fibre $V$ and each
mid-edge fibre $E$ is contractible. In the exact box the vertex claim was
proved above. The middle of a surviving passage has the main pointer fixed
at $1/2$ and the other factors form a rectangle, possibly degenerate. The
plate equivalence restricts to this slice because $S(1/2)=1/2$. In the
trimmed box the straightening homotopies restrict to both types of fibre.
Indeed, a coordinate that $D$ reads at a stop continues to read that stop
along the segment to $D$, and a coordinate it reads at $1/2$ stays at $1/2$.
Thus the calibrated plate vector stays in its original face and respects
the middle slice whenever required.

Over an open graph edge the space is a product of the edge with $E$. In the
exact box this follows from the corner test. In the trimmed box let $r$ be
the actual main pointer displacement. With other coordinates fixed, no test
changes truth for $h<r<1-h$. For a wall or rod the only tests that depend
on $r$ compare it to an integer plus an offset of absolute value at most $h$.
Other plates remain separated. The edge parameter is $D(r)$. It follows that
the product extends to a closed cylinder by including its two limiting faces,
since touching is allowed. Each end is an embedded copy of $E$ in the
corresponding vertex fibre. All the pieces are finite polyhedra. Only a
bounded part of the wall can matter by confinement. Subdividing by the finitely
many test and reading planes makes the attaching sets subcomplexes.

**A shortest displayed prefix chosen continuously.** Pull the physical space
back to the covering tree of the relevant graph component. Fix a lift of the
physical start $A$ and root the tree there. This gives a tree of vertex spaces
and cylinders. In each non-root vertex space choose a deformation retraction
onto its incoming end face. Both are contractible and the inclusion is a
subcomplex inclusion, so such a retraction exists
([Hatcher, Corollary 0.20](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=25)).
In the root space retract to the chosen lift of $A$, subdividing there.

For every lifted point $z$ choose a path $c_z$ from the chosen start to $z$
as follows. Reserve successive intervals of lengths $1/2,1/4,1/8,\ldots$
for the root space, first cylinder, next vertex space and so on. Wait after
reaching the target.

1. In the root space reverse its retraction, ending at the target point.
2. To reach $(r,e)$ in the next cylinder, first use the chosen path to its
   incoming point $(0,e)$, then move straight to $(r,e)$ at fixed $e$.
   Use the edge coordinate directed away from the root.
3. To reach a point of a new vertex space, first reach its retract on the
   incoming end face and then reverse the retraction to the point.

These prescriptions agree at both ends of every cylinder, because each
retraction fixes its target throughout. Local finiteness and pasting give
joint continuity in $z$ and time. The graph reading of $c_z$ traverses the
unique tree arc with waits. Its length is the tree distance.

**Contraction.** Lift each play starting at the chosen lift. The lift varies
continuously by [covering homotopy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=69)
applied to evaluation on the path space. Its endpoint is a discrete label,
equivalently the reduced walk. For a lifted play $\gamma$ and $0\le u\le1$,
use the first half of the time for $c_{\gamma(u)}$ and the second half for
the remaining tail $\gamma|_{[u,1]}$, reparametrized linearly. This is
continuous even for infinitely many small reversals. At $u=0$ it adds an
initial wait, which can be introduced by reparametrization. At $u=1$ it
depends only on the endpoint lift. The replacement prefix costs at most the
original prefix, since the graph cover preserves path length. Project back
to obtain the claimed contraction. The shortest displayed length is the
distance between the lifted graph ends.

This extends the prefix argument for [exact tracks](exact_rods.md) and the
[tree of rooms](../travel/return_words.md) to passages with nontrivial
contractible end faces. No continuously chosen rod setting over the displayed
graph was required.

## Small tabs can add loops

[`printed_iff_whole`](../../proofs/GridMotion.lean) permits arbitrary fine cubes
between full cells and their trimmed cores. It proves a reachability result.
Even arbitrarily small error of that kind can create new solution classes.

Take the one-plate, no-clause instance. In fine units with $n$ units per cell,
translate the origin so the chamber has side lengths $(2n,2n,6n)$ and the
nominal plate $(2n,n,6n)$, with the same lower corner. Take even $n\ge64$.
The nominal space is the segment of shifts $(0,Y,0)$ for $0\le Y\le n$.

Retreat each plate and wall face by 8 units, enlarging the chamber. Add the
following solid tabs, each specified by three closed intervals. Put $t=n/2$.

| Tab | First axis | Second axis | Third axis |
|---|---|---|---|
| Plate on the right | $[2n-8,2n-1]$ | $[n/2,n/2+1]$ | $[3n,3n+1]$ |
| Facing wall | $[2n+1,2n+8]$ | $[n/2+t,n/2+t+1]$ | $[3n+4,3n+5]$ |
| Plate on top | $[n,n+1]$ | $[n/2,n/2+1]$ | $[6n-8,6n-1]$ |
| Facing wall | $[n+4,n+5]$ | $[n/2+t,n/2+t+1]$ | $[6n+1,6n+8]$ |

All material lies inside the nominal solids and every cell contains its core
trimmed by 8. Both solids are connected. The two trims total 16 and
$2\cdot16<n$, as required by the reachability theorem for one mover.

For **every** legal translation $(X,Y,Z)$ the map

$$
(X,Y,Z)\longmapsto (Y-t,\ \min(X,Z)-4)
$$

avoids the origin. At $Y=t$, $Z=4$ and $X\ge4$ the right tabs collide or
the moving tab penetrates the exterior behind the fixed tab. At $Y=t$,
$X=4$ and $Z\ge4$ the top tabs do the same. These exhaust $\min(X,Z)=4$.

Now traverse the rectangle with $X=Z$ varying from 0 to 8 and $Y$ from
$t-2$ to $t+2$. Along the two transverse legs the tab bands miss in $Y$.
Along the longitudinal legs either there is no outward shift or both pairs
miss tangentially. The plate core moves by at most 8, the fixed tabs stop one
unit short of the nominal plate sides, and the moving tabs retain one unit of
clearance from the enlarged chamber. The loop is strictly collision-free.
Its image winds once around the missing origin, so it cannot contract. The
straight plate stroke still fits, and a path along that stroke bases the loop
at a whole arrangement. Inserting the loop into the stroke changes its solution
class without changing the endpoints.

Repeating the two wall tabs at stations spaced 8 units apart inside $[2,n-2]$
gives as many independent winding numbers as desired as $n$ grows. Each small
rectangle winds only at its own station. The maximum error in cell units is
$8/n\to0$. These tiny features lie outside the box-trimming theorem.

The same obstruction also works with an active clause $a\lor b$. Take even
$n>64$ so the three movers satisfy the reachability bound $4\cdot16<n$.
Hold $b=1$ and the rod at bottom right. Use the first chamber for $a$, now of width
$10n$ and height $7n$. Replace the right and top face coordinates $2n,6n$
in the table by $10n,7n$. Recess only the two corresponding outer walls of
that chamber by 8, leaving the tab sites as above. Use the trimmed cell and
adjacent-pair cover on $a$ with retreat 8 and attach its tabs. The other
movers may stay nominal. The full nominal stroke of $a$ already clears the
other parts. The 8 units of retreat on each constituent box absorb the two
additional shifts of at most 8. The tabs themselves are on the outer rim away
from the rod, which stays in the bottom row of the window. The same map
of the first plate's translation still avoids the origin even if the other
parts move during a proposed contraction.

One direction does survive arbitrary detail within the error envelope.
If the actual solids contain the trimmed cell cores and lie in their nominal
solids, their space lies between $P$ and the space for separately trimmed
cells. Under $3\delta+\omega<1/2$, the same $D$ still sends every such pose
into $P$. Its restriction to $P$ is homotopic to the identity there, fixing
whole poses. Thus distinct nominal classes between whole endpoints cannot
merge. The segment to $D$ may hit a tab, which is why extra classes can appear.

## What was checked

[SlidingPlates](../../proofs/SlidingPlates.lean) proves `sliding_iff` for the
actual cell sets and the common-literal lemma `Cubes.choice_on_face`.
[PlateHomotopy](../../proofs/PlateHomotopy.lean) proves `plate_equivalence`,
`stop_fixed` and `fiber_contracts`. The last theorem chooses the top row if
available and the bottom row otherwise, then moves vertically and horizontally
to a fixed allowed corner. [PlatePaths](../../proofs/PlatePaths.lean) proves
`every_class`, `path_classes` and `loop_contracts` for arbitrary legal endpoints.

Time and translations use the Dedekind real line of
[GridMotion](../../proofs/GridMotion.lean). Continuity is stated by preserving
convergence along every filter, in each coordinate jointly in the inputs.
The criterion is the ordinary product topology. In one direction take inverse
images of neighborhoods. In the other use the filter of neighborhoods at each
input. Paths and squares use ambient continuous extensions, with legality
tested on the closed unit interval or square. Clamping the parameters gives
such extensions for any continuous path or square on its closed domain.

Rebuild from the repository root with Lean 4.12.0 and the standard library.

```sh
set -e
cache="$(mktemp -d)"
export LEAN_PATH="$cache"
for unit in GridMotion PlatesOnRods SlidingPlates PlateHomotopy PlatePaths; do
  lean -R proofs -o "$cache/$unit.olean" "proofs/$unit.lean"
done
```

The main statements use only `propext`, `Classical.choice` and `Quot.sound`.
A second, separate build of SlidingPlates, PlateHomotopy and PlatePaths with
Lean 4.12.0 gave no errors and no warnings and printed the same three axioms.
The interpretation of the cubical walks, the graph construction in continuous
space, prices and trim results are written arguments. The numerical examples
can be replayed with `python3 -B lab/test_plate_paths.py -v`. The
[tests](../../lab/test_plate_paths.py) enumerate all whole plate and rod
settings for the two opposite clauses on two and three plates. They recover
6 and 20 full poses respectively. Boundary ranks over $\mathbb F_2$ give
$(b_0,b_1)=(2,0)$ and $(1,1)$, in agreement with their visible complexes.
These ranks alone cannot prove the theorem about path classes. The tests
also check an oriented separating axis throughout each straight leg at three
boundary choices of trim, blocked midpoints below the bound and the one-plate
tab example at two resolutions. The inequalities and winding obstruction
above supply the general proofs.
There is no physical trial.

## Relation to earlier results

[Alpert, Bauer, Kahle, MacPherson and Spendlove, Theorem 3.5](https://arxiv.org/pdf/2010.14480#page=11)
deform the space of equal hard squares in a rectangle onto a cubical complex.
[Wawrykow, Theorem 1.4](https://arxiv.org/pdf/2504.10406#page=3) treats
squares on specified gridded surfaces. Here the spatial axes separate the
plate and rod tests in a three-dimensional housing with differently shaped
parts. [Schnider and Weber, Lemma 2.5](https://arxiv.org/pdf/2307.03446#page=8)
give homotopy universality for the cubical solution spaces of three-literal
formulas. The theorem here transfers those spaces to sliding solids.
[Triangle selectors](triangle_selector.md) use a different contact geometry
and independent guides. [Davis, section 3](https://cs.nyu.edu/~davise/papers/path.pdf#page=17)
explains why proximity of perturbed paths need not preserve all the topology.
The tab construction exhibits extra based loops inside the reachability
hypotheses for this particular box.
