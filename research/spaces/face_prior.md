# What is already known about making a puzzle from faces?

**The abstract topology and the factor of two in the distance have direct precedents.** Mechanical universality is also established in other models, including an exact result for the full configuration space of a cabled linkage. The narrower question here is whether a specific assembly of rigid bodies in translation guides realizes the topology **and** a prescribed record of visible binary switches.

This comparison separates the claims so each can be checked against the appropriate theorem. It is a targeted literature review. It does not establish historical priority or exclude an earlier version of the same mechanism.

## The same abstract space

Let $K$ be a finite simplicial complex with vertex set $V$. Record a nonempty face $A$ by its indicator vector in the Boolean cube. A move changes one bit and stays in that family. Fill a coordinate cube whenever all its corners are legal. Such a cube consists of the subsets between two fixed faces

$$
\varnothing\ne A\subseteq B\in K,\qquad A\subseteq S\subseteq B .
$$

This is the **cubical barycentric subdivision**. [Ehrenborg and Hachimori, p. 483](https://www.ms.uky.edu/~jrge/Papers/Knots.pdf#page=9) give precisely the nonempty-face vertices and interval cells. In coordinates the realization consists of the points $x\in[0,1]^V$ with support in $K$ and $\max_i x_i=1$. Divide by $\sum_i x_i$ to get the usual simplex realization. Divide the simplex coordinates by their maximum to go back. This checks the topology directly, including disconnected complexes.

[Schnider and Weber, SoCG 2024, Lemmas 13–16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol293-socg2024/LIPIcs.SoCG.2024.77/LIPIcs.SoCG.2024.77.pdf#page=8) use the same nonzero face indicators and the induced cubical complex. They prove homeomorphism universality of SAT and homotopy universality of 3-SAT. The visible formula here has a short description when the minimal nonfaces are known. One positive disjunction excludes the empty set and one all-negative disjunction per minimal nonface excludes every superset of that nonface. The list of minimal nonfaces may itself be large.

The [full proof of their Lemma 2.5](https://arxiv.org/pdf/2307.03446#page=9) handles the familiar chain replacing a long clause with clauses of size at most three. It analyzes the common auxiliary assignments at all corners of the smallest face containing a point. The associated fibers are products of paths, possibly points. Consequently even preserving homotopy through fresh clause witnesses has direct prior art. A continuous choice of a witness everywhere, an explicit sequence of elementary collapses and a prescribed lifting cost are additional questions.

## The same distance for singleton endpoints

Take a finite simple undirected graph $G$. A token addition or removal, abbreviated TAR, changes one vertex of a clique while maintaining a lower size bound. At bound 1 the states are exactly the nonempty faces of the clique complex. [Ito, Ono and Otachi, Theorem 1(a) and Lemma 1](https://arxiv.org/pdf/1412.3976#page=6) show that for endpoints of size $k$, clique TAR at bound $k$ has twice the distance of token sliding. For $k=1$ a slide is an ordinary edge of $G$. This gives the singleton distance directly.

The same distance follows for **any** complex with 1-skeleton $G$. Its nonempty faces include all singleton and edge states and lie inside the clique family. The incidence route $\{a\},\{a,b\},\{b\}$ realizes a graph edge in two flips. Passing to the clique family cannot increase the minimum.

There is a short extra check for **all** shortest visible sequences. The [clique paper's appendix](https://arxiv.org/pdf/1412.3976#page=14) selects a shortest sequence minimizing a secondary sum. For singletons we can avoid a selection. Assign each active vertex its graph distance from the source. The levels in one face differ by at most one. A shortest route to level $d$ has $d$ additions and $d$ removals. Every addition must increase the highest active level by one, and no removal may lower it. The previous level has to disappear before the next addition. Thus the sequence alternates singletons with their joining pairs. Each graph geodesic supplies exactly one shortest visible sequence and conversely. Uniqueness holds when the graph geodesic is unique. Disconnected endpoints remain disconnected.

Two choices of input matter. Taking $K$ to contain only vertices and edges gives the ordinary once-subdivided graph, since every edge state has exactly its two endpoints as neighbors. Taking **all** cliques can fill cycles. For a triangle the first space is a circle and the second is a disk, yet their three singleton distances agree. Repeated edges and loops require extra encoding if row identity matters.

The [face census](face_census.md) further distinguishes shortest-route counts for larger endpoints. On its two six-switch boards the same transfer takes six flips with 684 or 36 shortest visible sequences. The singleton theorem does not predict that multiplicity.

## What the witnesses must preserve

[Gopalan, Kolaitis, Maneva and Papadimitriou, Definition 3.1 and Lemma 3.2](https://arxiv.org/pdf/cs/0609072#page=6) require connected witnesses at each visible assignment and a common witness at adjacent assignments. These conditions let one change witnesses quietly, move the visible bit, then prepare for the next edge. With auxiliary changes free, the resulting projection and lift preserve visible flip distance. [Schwerdtfeger, §3.1](https://arxiv.org/pdf/1312.4524#page=8) explains why repeated variables within a constraint complicate the general substitution argument. Here the clauses use distinct inputs and fresh witnesses. A static existential encoding alone provides no motion guarantee.

There are other notions of a cubical state space. [Ghrist and Peterson](https://www.sciencedirect.com/science/article/pii/S0196885806001175) use commuting local moves. [Ardila, Owen and Sullivant, Theorem 3.6](https://arxiv.org/pdf/1101.2428#page=12) give a constructive realization of every finite CAT(0) cubical complex as such a state complex. Filling **all** legal coordinate cubes can behave differently. In a filled triangle start with all three bits on. Every pair of removals is allowed together, but removing all three reaches the forbidden empty face. Pairwise tests alone would miss this obstruction.

## Full configuration spaces in other physical models

**Cabled linkages already realize every finite complex.** [King, Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3) realizes a compact quasialgebraic set as the full configuration space of a cabled linkage up to analytic isomorphism. Set the theorem's free Euclidean factor to zero. To see the direct application, take coordinates $x_i\ge0$, require $\sum_i x_i=1$ and impose $\prod_{i\in F}x_i=0$ for each minimal nonface $F$. This is a compact set described by polynomial equations and weak inequalities, exactly the simplex realization of $K$. Extra zero coordinates can group variables into planar points. Even the cubical model can be specified directly by replacing the sum equation with $\prod_i(1-x_i)=0$ and imposing $x_i\le1$.

The linkage constraints prescribe fixed joint positions and distances or upper bounds on distances. A flexible edge records the permitted endpoint separation. Cable shapes, collisions of thick bars, guides and operator controls are outside that definition. [King, Theorems 1.1 and 1.3](https://arxiv.org/pdf/math/9811138#page=3) distinguish multiple copies and projections to selected joints. [Kapovich and Millson, Theorem B](https://www.math.ucdavis.edu/~kapovich/EPR/KM_2002.pdf#page=2) obtain a finite disjoint union of copies of a compact real-algebraic set in the moduli space of a planar linkage. Dropping the multiple copies or replacing a projected set by the full mechanism would change the assertion.

**Other geometric universality theorems use different constraints.** [Richter-Gebert and Ziegler](https://arxiv.org/abs/math/9510217) establish arbitrary finite homotopy types for realization spaces of 4-polytopes. The vertex coordinates vary subject to fixed combinatorics, modulo affine transformations. [Stade and Tucker-Foltz, Theorem 1.1](https://www.jamie.tuckerfoltz.com/Papers/2023-02-ArtGallery/main.pdf#page=2) obtain a homeomorphism to the space of minimum guard placements in a polygon. Their use of guard segments and Boolean conditions is particularly close in spirit. Visibility supplies the constraints. Neither theorem supplies a clearance or contact proof for rigid translating pieces.

**Physical logic gates have precedents.** [Hearn and Demaine, Figures 12 and 14 and Lemmas 13–14, 17–18](https://erikdemaine.org/papers/NCL_Manuscript/paper.pdf#page=12) use sliding pieces to implement constraint-logic AND and protected OR behavior. Their protection promise excludes a simultaneous input case. The construction addresses legal moves and reachability. It supplies no general homotopy equivalence for all hidden poses. Similarly, [Abrahamsen, Miltzow and Seiferth](https://arxiv.org/abs/2004.07558) establish decision complexity for several packing models. Deciding whether a packing exists leaves the topology of the entire set of placements undetermined.

## Scope of the proposed assembly

The distinctive claim to check in [Triangle Selector](../universal/triangle_selector.md) is the conjunction of four properties.

1. Each test reads up to three distinct signed bar inputs by positive-thickness contacts. Each rigid body undergoes a bounded translation in a fixed orientation.
2. At fixed bars, each permitted plate region is convex. The two explicit homotopies compare the **whole ideal configuration space** with the filled Boolean cube complex.
3. Legal binary flips lift to continuous strokes. The reporting bands permit simultaneous changes to be serialized and preserve the specified visible flip count when hidden changes are free.
4. With fresh clause witnesses this gives the face construction described above, with separate arguments for the visible coordinates, the auxiliary bits and the physical selectors.

The difference between these tests is observable in the project. [Cam Bank](../puzzles/cam_bank.md) can preserve visible moves while a free shaft contributes an additional noncontractible loop. [Crossed arms](face_selector.md) also separates switch behavior from topology. A loop lost under projection defeats an inference from reachability alone.

I found no statement combining all four properties for this translating contact model in the sources checked. The general topology, the clause reduction, the distance identity and broad mechanical universality should all be credited independently. The assembly statement assumes exact guides with no additional degrees of freedom. It does not establish equivalence of travel lengths, uniqueness of hidden motions, a continuous section through every projection, or successful manufacture.
