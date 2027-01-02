# Sliding through separate convex openings at every budget

A pin may pass through one of several slots. While crossing, it can slide within that slot. Can moving inside a slot or turning back repeatedly create a hidden second solution family with the **same** sequence of openings?

**No, under the conditions below.** For each reduced crossing word, every affordable play belongs to one contractible family. The exact budget test is convex. The same continuous reduction works across all budgets, including the first moment a word becomes affordable. The construction allows arbitrary pauses, reversals and simultaneous handle movements.

This extends the [fixed-setting result](../travel/return_words.md) from points to disjoint convex sets. The price of a word can now involve a trade between meters. A single choice of crossing positions need not optimize them all.

## Model and test

Take a compact convex outer region $K$ of handle positions containing the reset $0$. Take finitely many pairwise disjoint nonempty compact convex openings $C_a\subseteq K$. A play is a continuous path $(q,z)$ on $[0,1]$ from $(0,0)$ to $(3,0)$ in $[0,3]\times K$. When $1<q<2$, require $z\in\bigcup_a C_a$. At $q=1,2$ the entire outer region is allowed. Use the uniform topology. On meter $j$ charge

$$
E_j=P_j\operatorname{Var}(q)+\sum_k c_{kj}\operatorname{Var}(z_k),\qquad
P_j,c_{kj}>0.
$$

The goal is to finish without exceeding any of the finite limits $B_j$. Record the opening at each complete traversal of the strip. Delete adjacent equal pairs until none remain. The resulting word $w=a_1\ldots a_n$ has odd length. A backward crossing counts as a traversal.

For this word use one position $x_i\in C_{a_i}$ per letter, even for repeated visits to the same opening. Put $x_0=x_{n+1}=0$. Define

$$
T_j(x)=(n+2)P_j+\sum_{i=0}^n\sum_k c_{kj}|x_{i+1,k}-x_{i,k}|,
\qquad
D_w(B)=\{x\in\prod_{i=1}^n C_{a_i}:T_j(x)\le B_j\ \forall j\}.
$$

**Theorem.** A word occurs precisely when $D_w(B)$ is nonempty. The space of plays with word $w$ is homotopy equivalent to $D_w(B)$, hence contractible when nonempty. The equivalences are natural under increasing the limits. In particular projection to the discrete set of feasible words commutes with budget increases and is a homotopy equivalence at each budget. Limits can introduce new components, but never merge two different words.

For polytopes this is linear feasibility. Introduce one variable for every absolute difference and bound it below by both signed differences. Use the positive prices in the total constraints. For a vertex description use convex weights at each visit. An enumeration only needs $n+2\le\min_j B_j/P_j$.

### A price trade at the first crossing

For a segment of positions $(t,1-t)$ with $0\le t\le1$, rail prices one, and handle prices $(1,2)$ on the first meter and $(2,1)$ on the second, one crossing costs $(7-2t,5+2t)$. Limits $(6,6)$ force $t=1/2$ in the crossing table. Limits $(5,5)$ fail even though each meter separately has minimum five. A reduction that picks a shortest crossing independently for each meter loses the simultaneous constraints. There cannot be a single choice of representative play for this word that works at both $(5,7)$ and $(7,5)$.

## The tree of possible traversals

Project a play onto a graph with two vertices for the readings one and two. Join the vertices by a unit edge for each opening. At the left vertex attach a unit approach edge for the readings from zero to one. Similarly attach the exit edge on the right. In the strip use the edge of the current opening. The projection is continuous because the openings are separated and the edge endpoints meet at the rail boundaries.

Unfold the graph into a tree as in [the fixed-setting proof](../travel/return_words.md#proof-using-a-tree-of-rooms). A vertex carries a reduced word. Traversing edge $a$ appends $a$, cancelling the final letter if it was $a$. Attach the extra approach or exit edge at every vertex of the appropriate side. Lift the graph path starting at the fixed approach tip and retain its original handle path. The lifted configuration is simply

* a point on the tree, with handles in $K$ at a vertex or on an outer edge,
* or a point of the open edge labelled $a$ with handles in $C_a$.

The graph path lift varies continuously in the uniform topology by subdividing a given path into finitely many pieces in evenly covered neighborhoods. Its terminal vertex before the exit tip records the reduced word. This word is locally constant. These facts require no continuity of any first hitting time.

**Exact rail cost.** The variation of $q$ equals the length of the lifted tree path. Folding the tree to the rail is 1-Lipschitz. Conversely between any two times the lifted path must pass in order through the vertices of the unique arc joining its endpoints. Splitting at these visits gives rail variation at least the tree distance. Sum over any partition and take the supremum.

Write $e_0,e_1,\ldots,e_n,e_{n+1}$ for the consecutive edges on the unique arc from the start to the lifted goal. Even if labels repeat these lifted edges are distinct. Every path visits their interiors in order at some sequence of times. Reading the handles on these visits gives a tuple with $T_j(x)\le E_j$ by the triangle inequality on every coordinate. Conversely, follow the arc, carrying $x_i$ unchanged on $e_i$ and changing positions by straight segments at intervening vertices. Use zero on the two outer edges. This has exactly the indicated costs.

That proves feasibility. To control the topology we must perform a continuous reduction on a whole family of paths. Selecting the first visit of each edge can jump when an attempt just reaches a boundary. The next two steps give a replacement.

## Removing detours without changing the ends

We first give an operation on any subpath whose endpoints lie in a fixed finite connected subtree made of whole edges. We will only need the case of two adjacent edges. Deform the subpath into that subtree, preserving both endpoints and never exceeding its original travel on any coordinate or the rail. Times when the path already lies in the retained subtree are fixed.

A direct contraction of the tree alone can fail. Handles in a distant room might not fit through the edge leading back. We first change those handles while the rail stays still.

**Removing a leaf.** Suppose a terminal edge is to be removed. Write $h(t)$ for distance along it, zero elsewhere, with $h=1$ at the far tip. The two ends of our path have $h=0$. In the interior of the edge the allowed positions form one convex set $C$, possibly $K$.

For each level $r\in[1/3,2/3]$, replace the handle path on each open time interval of $h>r$ by the straight chord between the two endpoint positions over that interval. Both endpoints have height $r$ so their positions lie in $C$. Each chord lowers or preserves every coordinate variation. This remains true with infinitely many intervals. Perform finitely many replacements first. The remaining intervals have lengths tending to zero, so uniform continuity gives uniform convergence, and variation is lower semicontinuous by its definition as a supremum. Wherever $h>0$, the resulting positions belong to $C$, even when the original path had reached the far room.

**Continuity by averaging.** Average the replaced handle paths uniformly over $r$. The result is continuous in both the original path and the time of evaluation. To verify this take uniformly converging inputs and evaluation times tending to $t$. For the limiting height function exclude the value $h(t)$ and all interior local minimum values. There are only countably many such minima values because each occurs as the minimum over some closed interval with rational endpoints. For any remaining $r$ with $h(t)>r$, the endpoints of the excursion containing $t$ vary continuously in this limit. Compact intervals strictly inside stay above $r$, while arbitrarily close outside each endpoint there are points strictly below $r$. When $h(t)<r$ no replacement occurs there for nearby inputs. Thus the evaluated chords converge for almost every $r$. The relevant interval endpoints are measurable in $r$ by monotonicity while the evaluation time is above level. Bounded convergence proves the assertion. Compactness of the time interval gives continuity in uniform distance.

Convexity keeps the average legal. Each coordinate variation is bounded by its original value by applying the triangle inequality on each partition before averaging. Interpolate the original handles to this average, leaving the tree fixed. Then shrink the terminal edge linearly to its near endpoint. Every position along it now fits, and this tree contraction is 1-Lipschitz.

**Order of removal.** Remove the outermost edges first. To make the schedule independent of the travel limits, remove edges at distance level $d$ during deformation times $[1/(d+1),1/d]$, where the far endpoint is $d$ unit edges from the retained subtree. Within each level fix any sequential order. Each level is finite for our finite retained subtree. Near any given input only finitely many operations do anything, since nearby tree paths lie in a common bounded region of a locally finite unit tree. Absent edges need no changes. This proves the desired continuous operation.

## Getting a visit at a fixed time

Put $\tau_i=i/(n+1)$. We will deform a play until it lies in the open edge $e_i$ at each $\tau_i$ for $1\le i\le n$. The visit need not be unique. At step $i$ all times through $s=\tau_{i-1}$ are left untouched. At $s$ the path is in $e_{i-1}$, or at the initial tip for the first step. Write $\tau=\tau_i$.

Reschedule the suffix to wait at its initial point until $\tau$, then replay it on $[\tau,1]$. Interpolate the clocks to make this a homotopy of unchanged cost. Choose fixed $s<\alpha<\beta<\tau$. There are now many times $t>\tau$ at which the path visits the open edge $e_i$. We explain a partial operation using any one such witness, then arrange the operations continuously.

### One witness

**A repair is needed in this step.** As written, the rail can enter the strip of an edge while the handles are outside its opening. Before moving the rail, trim each piece to its marked rail span. Use chords at levels strictly inside the edge, then hold the rail there. At a tip use chords to the fixed tip setting. The same change is needed in the reduction to the convex table and for networks. With it the theorem holds, and [this script](../../audit/evidence/convex_words.py) shows the illegal step and tests the repair.

Use only the piece $[s,t]$, fixing its endpoints. First remove all detours outside the closed adjacent edges $e_{i-1},e_i$ by the previous construction. Give their union the signed distance coordinate $u\in[-1,1]$, with the common vertex at zero and $e_i$ on the positive side. Let $a=u(s)<0$, $b=u(t)>0$.

We maintain the following conditions for applying successive operations. On $[s,\beta]$ the path already lies on the first closed edge, and on $[s,\alpha]$ the handle position is $z(s)$. The initial wait gives both conditions. Removal of detours preserves them. Once the prescribed time $\tau$ is in the open edge $e_i$, we must also keep it there during later operations.

1. Interpolate $u$ to the following path. Use the line from $a$ to zero on $[s,\alpha]$, zero on $[\alpha,\beta]$, and $\max(0,u)$ on $[\beta,t]$. The pieces meet since $u(\beta)\le0$. On the first piece the fixed handles fit the old edge. Elsewhere a position only moves toward the common vertex or stays still. The new variation is at most the old one. Indeed $\operatorname{Var}(u)=\operatorname{Var}(\min(0,u))+\operatorname{Var}(\max(0,u))$, by splitting absolute differences and refining partitions. The negative part had variation at least $-a$, and the positive part is unchanged. Convex interpolation of this signed coordinate cannot increase the bound.
2. Keeping the rail fixed, interpolate the handles to the path constant at $z(s)$ through $\alpha$, straight from $z(s)$ to $z(t)$ over $[\alpha,\beta]$, and constant at $z(t)$ thereafter. The middle interval lies at the common vertex. The other required positions fit their respective convex openings. Each new coordinate variation is just its absolute endpoint change.
3. On $[\beta,t]$ interpolate the rail to the line from zero to $b$ by time $\tau$, then keep it at $b$. It now stays in the closed second edge with legal handles and uses minimum variation there.

This operation may be run partway by stopping its homotopy at any fraction, including during detour removal. Every intermediate result preserves the two stated conditions. If $\tau$ was already in the open second edge, the detour step fixes it, the positive part keeps its rail position, and the last interpolation stays strictly inside the edge there. A full operation puts $\tau$ in that open edge.

### Combining witnesses continuously

Enumerate rational times $t_k$ in $(\tau,1)$. Evaluate a continuous score $p_k$ on the **rescheduled path before any operations** by reading the tree position at $t_k$. Give score one on the middle third of $e_i$, zero outside the middle half and interpolate linearly between. Some score is one throughout a neighborhood of the path, since it must cross the middle of that edge.

Set $m_k=\max_{\ell<k}p_\ell$ with empty maximum zero, and let

$$
\lambda_k=\min(1,2p_k)\min(1,2-2m_k).
$$

Only locally finitely many fractions can be nonzero, since a robust score of one cuts off the rest. The first score at least $1/2$ has fraction one. Execute the nonzero operations in **increasing order of time $t_k$**, even though the weights used enumeration order. A later witness is still at its original position because every earlier operation stopped before that time.

For a continuous homotopy at parameter $v\in[0,1]$, execute each operation to fraction $v\lambda_k$. Locally this is a finite composition. An operation fading to zero is continuous because a witness with possibly positive weight stays in a closed middle portion of the open edge and the operation starts at the identity. At $v=1$ at least one full operation has taken place, and subsequent partial operations have preserved its success at $\tau$.

The step therefore places the required visit without a discontinuous choice of time. Apply the construction in order for all $i$. Each deformation stays within the original travel limits.

## Reduction to the convex table

Now every interval $[\tau_i,\tau_{i+1}]$, including the first and last, has endpoints in adjacent closed edges. Remove detours on each of these pieces. Its signed rail coordinate runs from $a<0$ to $b>0$ through the shared vertex. We can straighten it explicitly.

Reschedule the piece into its middle third with a pause on each side. Multiply the middle rail coordinate by $1-v$ at homotopy parameter $v$. During the pauses connect $a$ to $(1-v)a$ and $(1-v)b$ to $b$ by lines, holding the respective endpoint handles. The middle only moves toward the common vertex. Its new variation together with the two joins is

$$
(1-v)\operatorname{Var}(u)+v(b-a)\le\operatorname{Var}(u).
$$

At $v=1$ the middle third stays at the common vertex. Straighten the handles there between their endpoint values, which is legal in $K$. Finally slide every internal marked position along its edge to the midpoint, keeping its handles fixed and changing the adjacent linear rail segments accordingly. The total rail travel remains $n+2$ because each mandatory edge is traversed monotonically once.

This produces a canonical path $S(x)$ on a fixed schedule, using the tuple $x$ of handles at the marked visits. The map $A$ that returns this tuple after the visit construction is continuous and independent of the limits. The homotopy just built connects the identity to $SA$. In the other direction $AS$ is continuously joined to the identity by straight interpolation of tuples inside $D_w(B)$. The constraints are convex and every step respects every original meter bound. Thus all comparisons and homotopies work simultaneously at all limits. We need no claim that the intermediate homotopies fix the canonical paths pointwise.

## A network of sliding passages

The same reduction applies to a finite graph when the current edge is itself part of the physical state. Give each vertex a compact convex region of allowed handle settings and each open edge a nonempty compact convex region lying in **both** endpoint regions. In this model different edges may allow the same settings because the graph position already distinguishes the passages. Motion can reverse on any edge. Fix the start and finish at tips of distinct leaf edges, with fixed handle settings allowed along the respective edges.

Give edge $e$ a positive full-length price $p_{ej}$ on meter $j$, charging proportionally to distance on that edge. Charge the handles by total variation measured in a fixed norm $\|\cdot\|_j$ for each meter, the same norm throughout the graph. For a reduced edge path from tip to tip let $x_e$ range in the opening on each successive visit, with the two tip-edge values fixed to the endpoints. The budget test adds the full edge prices to

$$
\sum_{\text{successive visits }i,i+1}\|x_{i+1}-x_i\|_j.
$$

Reversing along the same edge immediately cancels in the reduced path. There is no odd-length restriction here. Unfold the graph to the tree of reduced edge paths, rooted at the start. Each mandatory edge is visited in order. Its straight traversal at a constant handle setting realizes the formula when joined to the next by a straight adjustment in the intervening vertex region.

For the deformation, parameterize each edge by the unit interval. Removing a leaf shortens that edge and the replaced chords lie in its own region, also legal at its far endpoint. Chord replacement and averaging cannot raise variation in any of the norms by the triangle inequality. On adjacent edges the signed-coordinate argument controls the negative and positive parts separately. In each interpolation the old and target rail values are on the same side of zero or one is zero, so the positive and negative parts each interpolate linearly. During the final midpoint adjustment each mandatory edge is still traversed once. Thus none of these operations overspends a meter even when the prices differ by edge. Changes of handles at a shared vertex are legal by its convexity. This proves the same convex description of all the word components for the network.

## What a short price list misses

A single meter with unit prices illustrates why optimizing transitions separately can fail. Take openings consisting of the point $(0,1)$, the segment from $(1,1)$ to $(3,1)$ and the point $(4,1)$. For the word $123$, independent distances for reset, the two switches and the final return are $1,1,1,5$. Adding the rail suggests 13. But the two cheapest switches require different ends of the middle segment. The handle coordinates must reach four and one respectively, then return to zero. The true minimum is 15, attained by every middle position.

The [rational solver](../../lab/convex_words.py) accepts windows given by vertex lists. Its three-letter example uses two meters. The [tests](../../lab/test_convex_words.py) include a comparison with direct sampling of reduced and unreduced words in one dimension, the two-switch obstruction above and simultaneous thresholds. Try these from the repository root.

~~~console
python -B lab/convex_words.py --word 1 2 3
python -B lab/test_convex_words.py
~~~

In the three-letter example the middle position $(1,1)$ attains totals $(11,11)$. The solver minimizes the largest nonnegative excess over the caps, defaulting to zero caps. The two-meter threshold test above and the single-meter obstruction are separate examples in the tests. The implementation assumes nonnegative handles, with the outer box large enough for all positions. For rectangular openings see the [calibration theorem](../observation/box_readings.md).

## Relation to optimization and scope

For one specified sequence, the position optimization is related to [Touring a Sequence of Polygons](https://doi.org/10.1145/780542.780612). One can make a separate vertex for each visit, with that vertex ranging over its opening, in the framework of [shortest paths in graphs of convex sets](https://arxiv.org/pdf/2101.11565#page=1). The additional question here concerns **every affordable motion**, including arbitrary partial traversals and repeated visits. The detour and timing operations give the homotopy comparison under simultaneous limits.

In the single-strip model distinct openings must stay separated, the outer room must allow straight adjustment between settings, and a gate cannot change its opening while the rail stays inside. The deformation uses total variation, continuous paths and no speed bounds. A nonconvex opening can already carry nontrivial topology at the first crossing, as in the [four-strip gate](gate_roundtrip.md#four-strips-and-a-hole). The proof of the continuous result is mathematical. The solver checks finite data. No priority claim, Lean formalization of the full deformation or physical testing is implied.
