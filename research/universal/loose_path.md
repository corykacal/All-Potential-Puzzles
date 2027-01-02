# Removing the extra paths of a loose mechanism

**Two loose rigid bodies in a connected enclosure suffice for every finite reversible command graph.** Both can turn as well as translate. Each registered solution has positive clearance. At every budget, each affordable reduced walk gives exactly one contractible component of the space of plays between registered seats. The meters use ordinary high and low tests on exposed posts. No reconstruction of the hidden poses is needed to score a play.

There is a more general result with a variable number of movers. Every nonempty finite simplicial complex can be the **strong deformation retract** of the entire captive configuration space, with polyhedral parts and with independent positive tolerances on a finite list of dimensions. Every play and every family of plays between registered poses deforms continuously to the registered model. The deformation can obey any specified finite list of closed semialgebraic tests. This strengthens the [loose circuit retraction](free_circuit.md) for a more restricted model of errors.

The enclosure sets the frame. Moves are continuous simultaneous rigid motions, including waits and reversals, starting assembled. Captive means the region specified below, separated from any unrelated placements outside the enclosure. Both conventions work, allowing touches without interior overlap or forbidding even touches. The [two-mover shared controller](free_plate.md) gives stronger control over *which* post to move. This construction does not promise a common hand trajectory from different seats. Its budget is a count of completed excursions, distinct from the distance meter of [exact rods](exact_rods.md).

## First lock the orientations at zero gap

Start with a [profile circuit](profile_gate.md) having continuous semialgebraic gates and semialgebraic moduli of continuity. For the polyhedral case take continuous piecewise affine gates with piecewise affine moduli. Let $T$ be the nonempty compact set of feasible primary inputs. Write $A$ for its graph of registered configurations with all intermediate values, using identity rotations. The input projection identifies $A$ homeomorphically with $T$. The circuit for a finite polyhedral union in a box gives the asserted application to complexes. Zero-length bar strokes are allowed even for bars that will later be loose.

Use the [post and bridge layout](free_circuit.md#opening-the-contacts-and-bringing-the-posts-out) and the [ring and tray dimensions](free_plate.md#one-ring-on-each-body), initially with **zero** trims and **zero** tray margin. Allow a plate the translation box $[0,1]^2\times\{0\}$ and a bar only the vertical stroke $(0,0,-z)$ prescribed by its wire interval in $[0,1]$. These allowances determine the holes in the enclosure. There are no imposed guides. Choose the outer ring half-width $R>100C$, where $C\ge10$ bounds the sup distance from each ring center to its core and post before adding the bridges and rings. The rings have half-thickness one. Denote the eight outer corners relative to a ring center by $(\pm R,\pm R,\pm1)$.

Use one detail of the field assignments. For each plate, the two fields comparing its first coordinate to a bar must have the **positive** sign at the larger first-coordinate offset. Use the unclipped affine profile $f(s)=s_x$ on the whole bar field $[-3,3]^2$, with $\omega(r)=r$ on the plate. The opposite rod at height of magnitude seven is still clear since the bar face reaches at most four units toward it after translation. The fields are spaced as in the circuit, with equal second coordinate on each row.

Take the compact semialgebraic chart $D$ given for every mover by

* rotation $U$ with $\|U-I\|_\infty\le1/8$ in induced matrix norm,
* ring-center displacement $\|t\|_\infty\le R/8$,
* all eight transformed corners in the closed assigned tray enlarged by $1/4$ in sup norm.

The last test uses reference points even after trimming. At zero gap, if interiors do not overlap, each corner lies in its **unenlarged** tray. Otherwise it is in the interior of shell material, since the corners remain beyond the central shaft, the other trays are far away and wall thickness exceeds $1/4$. Each corner is in the closure of moving material with interior. This would give interior overlap.

Write $u_{ij}$ for rotation entries. The half extents of the corners are
$$E_i=R(|u_{i1}|+|u_{i2}|)+|u_{i3}|.$$
For a bar, $E_1,E_2\le R$ and $E_3\le3/2$. Orthogonality gives $R|u_{13}|,R|u_{23}|\le3/2$. Therefore
$$
0\ge E_1-R
=R|u_{12}|+|u_{13}|-
 R\frac{u_{12}^2+u_{13}^2}{1+u_{11}} .
$$
Since $1+u_{11}\ge15/8$ and $|u_{12}|\le1/8$, both off-diagonal entries vanish. Row two works the same way. The bar is upright with orientation fixed and its displacement is in the wire interval.

For a plate, $E_3\le1$ implies $u_{31}=u_{32}=0$ since $R>1$ and a unit row has one-norm at least one. Only a yaw $\theta$ remains. Then $R\le E_1=E_2=R(\cos\theta+|\sin\theta|)\le R+1/2$. The center stays in its design box. As $1-\cos\theta=\sin^2\theta/(1+\cos\theta)$ and $|\sin\theta|\le1/8$, we have $R|\sin\theta|<1$. The displacement of each field apex differs from the center displacement by less than $2C/R$. It is well inside the horizontal extent of its opposing bar face.

Let $d_+,d_-$ be the actual first-coordinate displacements of the two first-input apices. At each apex a strict violation gives interior overlap by moving slightly into the plate along the vertical. Thus $d_-\le z\le d_+$. If the horizontal offset difference is $b>0$, the equal second coordinates give
$$0\le d_+-d_-=(\cos\theta-1)b.$$
This kills yaw. All remaining comparisons now work exactly as in the guided circuit. Conversely every registered pose is legal at zero gap with contact, by the original field and beam construction. Hence the zero-gap legal set in $D$ is exactly $A$, strictly inside the chart.

## How to open the mechanism

Use a finite union of closed pieces for each solid, with inequalities $g_\ell\ge0$ for each piece. Use the actual rectangular footprint and two height inequalities for each profile core, using continuous semialgebraic extensions outside each footprint, for instance by clipping the arguments to the rectangle. All other moving pieces are boxes. The shell can use four full-height outer wall bars outside the largest tray footprint and layers of rectangular bars. For precision, in each tray layer use the four sides of the region outside that tray's own horizontal footprint, up to the outer wall surfaces. In the intervening layers and end caps use the four sides outside the shaft. This is the original shell. The full-height bars overlap every layer in positive volume. Use overlapping ends on the sides of each square ring. All joins needed for connectivity have positive volume.

For each occurrence of an inequality choose an independent positive rate $\lambda_\ell$. Replace it by $g_\ell\ge e\lambda_\ell$ for small $e>0$. Thus a box can lose different amounts on its six sides. Each field remains the region between two graphs over a rectangle, with a common thick backing strip. The joins survive and interiors stay connected. All registered poses now have positive clearance since every trimmed piece is compactly inside its original piece. In the piecewise affine case rational data, rates and scale give rational polyhedra.

For fixed rates there is a single continuous semialgebraic function $F$ on $D$ measuring the required trim. For each pair of pieces on different bodies, including the enclosure, take
$$
\max_{p\in B}\ \min_{\ell\text{ in either piece}}
\frac{g_\ell(p\text{ in that body's local coordinates})}{\lambda_\ell}.
$$
Here $B$ is a fixed closed world box containing all untrimmed pieces throughout $D$. Take the maximum over pairs and zero. Compact maximization gives continuity, and real quantification gives semialgebraicity. A strict solution for one pair is precisely an interior collision of the pieces. For finite unions, overlap of interiors also gives a strict solution because the finite collection of piece boundaries has empty interior. An ordinary intersection is exactly a weak solution. Consequently

* $F^{-1}(0)=A$,
* inside $D$ the legal poses are $F\le e$ with contact and $F<e$ without contact, for $e>0$.

Since $F$ has a positive lower bound on the chart boundary, sufficiently small trims leave the legal part of $D$ both open and closed in the full legal space. There is no need to assume that a player stays inside an auxiliary constraint. Compactness also shows that every captive pose approaches the registered set uniformly as $e$ decreases. In particular the marked post ends remain exposed.

## A single collapse at all small clearances

Small sublevel deformation retractions are classical. See [Ji and Meng, Theorem 4.1 and Lemma 4.3](https://arxiv.org/pdf/2309.03142#page=13). Here we need one deformation compatible with all the chosen observations.

Choose any finite list of closed semialgebraic subsets of $D$, called tests. By [triangulation of a continuous semialgebraic function, Theorem 1.11](https://perso.univ-rennes1.fr/goulwen.fichou/RAG5.pdf#page=4), triangulate $D$ making $F$ affine on each simplex and all these sets subcomplexes. Take $e$ below every positive vertex value. In a simplex containing a legal pose, the total barycentric weight on vertices with value zero is positive. Normalize just those weights, setting the others to zero. Call this map $r$. Straight interpolation in the triangulation from the identity to $r$ gives $H_s$, $0\le s\le1$. The formulas agree on faces and satisfy
$$F(H_s p)=(1-s)F(p),\qquad rH_s=r,\qquad H_s|_A=\mathrm{id}.$$
They preserve every listed closed test whenever it holds. In particular, **an open event whose complement was listed cannot be created at any time**. Exact membership in a closed test can be gained.

This is a strong deformation retraction for both contact conventions. It works pointwise on continuous paths in the uniform topology, fixing registered endpoints and commuting with restriction, reversal, waits and concatenation. It preserves all budgets on the corrected history $r\gamma$ and all restrictions expressed by requiring listed closed tests at specified times. It also preserves upper bounds on scores witnessed by ordered samples of open events, since every witness after deformation already worked at those same times. One deformation works at all these budgets, including equality. The same formulas work on families with any parameter space. For fixed rates the maximum pose displacement during deformation tends to zero with $e$, by continuity and compactness.

**Independent dimensions.** The proof so far fixes arbitrary positive rates and gives all sufficiently small scales along that ray. In fact one can choose an open box of rates in $(1,2)^N$ and a common positive upper scale, with $N$ the number of inequality occurrences. Apply [Hardt's theorem](https://doi.org/10.2307/2374240) in its [compatible form](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=63) to the projection of $D$ times the rate and scale domain onto the parameters. Include both legal sets, $A$, the tests and the chart boundary in the compatibility list. Decompose parameter space into cylindrical cells refining the trivializing pieces, rates first and scale last. Over an open rate cell the bottom positive band $0<e<b(\lambda)$ lies in one trivializing piece. Restrict to a smaller open rate box with compact closure there, so the continuous positive upper bound has a positive minimum. In this band transport the collapse from one sufficiently small sample along one ray by the homeomorphisms of the marked spaces. Conjugation preserves all the required identities for $r,H_s$ and both legal sets, except the numerical formula for $F$. Thus at a fixed small scale each listed offset can vary independently in a nonempty open interval. This assertion concerns the existence of a collapse at each calibration. Arbitrary small scratches or added features are outside this parameter family.

## Two movers for a command graph

Represent every command transition by its own unoriented edge, keeping its preferred direction and label. Traversal backwards is its inverse. Allow parallel edges and self-loops. Subdivide each edge with three private vertices, arranging heights along it as
$$0,\quad 1/2,\quad 1,\quad 1/2,\quad 0.$$
The old vertices at zero are the seats. Choose a separate open rational first-coordinate band inside $(0,1)$ for each command, with disjoint closures. Put the three private vertices inside that band. Choose all first and second coordinates generically in $(0,1)$ respecting these conditions. Join consecutive vertices by straight segments. This embeds the graph. In detail, nonincident segments have four independent endpoint positions and can be made skew, since their heights are not all equal. At shared vertices avoid collinearity. All conditions below and these ones exclude only finitely many proper polynomial zero sets, so rational choices exist.

Use a horizontal plate moving by $(x,y,0)$ and a vertical bar moving by $(0,0,-z)$ in the registered model. Thus the relative displacement is $(x,y,z)$. Enforce the graph $G$ with a [zero-thickness track](track_dimension.md#a-finite-plan-independent-of-thickness) on the enlarged displacement box $D_0=[-1,2]^3$. Include isolated vertices as point segments. A *bank* will mean this finite collection of paired contact fields before adding the common backings. A copy of the bank limits relative translation at its own location. Repeating it at distant locations also detects rotation.

### An error estimate before choosing the lever arms

Use the full-dimensional closed patches $Q$ of that construction at thickness zero. For each, the lower rod contains $-Q/2$ and the upper rod contains $Q/2$, measured from their common field origin. Write $Q$ by inequalities $a\cdot q\le b$ normalized by $\|a\|_1=1$. Set
$$
f(q)=\max\left(0,\max_Q\min_{(a,b)\text{ of }Q}(b-a\cdot q)\right).
$$
In $D_0$ this continuous piecewise affine function vanishes exactly on $G$. Patch interiors cover the complement and miss the target. There is a constant $K$ with
$$\operatorname{dist}_\infty(q,G)\le Kf(q)\qquad(q\in D_0).$$
Indeed triangulate the affine regions, let $m$ be the smallest strictly positive vertex value and take $K=3/m$. In any simplex the total weight on positive vertices is at most $f(q)/m$. If this weight is less than one, normalizing the other weights gives a point of $G$ within three times the discarded weight. Otherwise the box diameter suffices.

Place the bank on each mover at horizontal offset $v$ from the common ring axis. The only rotation still possible at zero trim is plate yaw, by the ring argument above without its last pair of comparisons. Write $U$ for that yaw and $\alpha=\|U-I\|_\infty$. Define
$$q_v=(x,y,z)+(U-I)(v,0).$$
This is the relative displacement of the bank origin. Take $R$ large enough after placing the banks that $q_v\in D_0$, using $\alpha<2/R$. Let $C_0$ bound the sup norms of all lower rod points relative to their **own bank** origin, independently of $v$.

An interior collision occurs if $f(q_v)>2C_0\alpha$. Indeed at the maximizing patch take local points $-q_v/2$ and $q_v/2$ relative to the paired field origins. At the translation $q_v$ they coincide, and the latter is inside $Q/2$ with sup margin $f(q_v)/2$. Actually rotating the former within its bank changes the point by at most $C_0\alpha$. It stays interior to its own rotated rod and is still interior to the opposing rod. Hence at a legal pose
$$\operatorname{dist}_\infty(q_v,G)\le 2KC_0\alpha.$$

For each of the $M$ small segments, express its horizontal pair of coordinates as $p_i(z)$ and extend constantly beyond its height interval. These functions are 2-Lipschitz since every nonconstant segment spans half a height unit. Include a constant function per isolated vertex in $M$. Taking a nearest graph point and adjusting its height argument gives, for some $i$,
$$
\|(q_v)_{xy}-p_i(z)\|_\infty\le6KC_0\alpha .
$$
All copies use the same $z$. Put $M+1$ copies in a row with horizontal spacing $L>24KC_0$, increasing it as needed to separate the fields of different banks. If $\alpha>0$ then even adjacent relative shifts differ in sup norm by $L\max(|\sin\theta|,1-\cos\theta)\ge L\alpha/2$. Two banks assigned to the same $i$ contradict the last estimate. Thus there is no yaw.

### Realizing the banks

Use the [attachments and backings of the rod proof](exact_rods.md#joining-the-contacts), placing all fields in a row, with at least the stated separation also between banks. Give each of the two movers one continuous rectangular backing spanning all its fields. The opposing backing is on the other side of the rods by height. From the center of the first field on each backing run a post vertically away from the rods, downward on the plate and upward on the bar. Use one ring below the lower backing and one above the upper backing, far enough away that the entire core and its translations are between them. For instance use ring levels $\pm(H+30B)$ in the notation of that proof, extend the posts another $8B$ out, and end the shell $4B$ past the rings. Use $B>10$. Center the first field on the ring axis, with bridges and posts as in the [free plate](free_plate.md#one-ring-on-each-body). Choose $R>100C$ last, including all bank offsets in $C$. These additions clear at registration, with the same shaft, wall and chart argument as above.

The zero-trim legal set in the chart is precisely the identity-orientation copy of $G$. Each rod and each convex attachment is a full-dimensional polytope, so use its ordinary facet inequalities in the trim proof. The terminal attachment overlaps the rod in volume and the backing around its terminal projection in volume. Consequently the same connectedness, calibration, collapse and test conclusions hold with two movers.

### Two copies actually suffice

The row argument avoids selecting a special direction. To save fields instead form the finite union of planar segments and points
$$S=\bigcup_{i,j}\{p_j(z)-p_i(z):0\le z\le1\}.$$
In a small neighborhood of zero it lies in a finite union $V$ of lines through zero. Choose a rational horizontal vector $v$ with nonzero first coordinate such that its quarter-turn $Jv$ misses those lines. Put $d=\operatorname{dist}_\infty(Jv,V)>0$. For sufficiently small nonzero yaw, $(U-I)v/\alpha$ is arbitrarily close to $Jv$ or $-Jv$. Hence its distance to $V$ exceeds $d/2$.

Place just two banks at $0,Lv$ with $Ld>24KC_0$ and enough first-coordinate separation for the entire banks. Widen the two backings to span both rows. Increase $R$ last so the yaw is sufficiently small and $L(U-I)v$ lies in the neighborhood where $S$ is contained in $V$, with margin greater than $12KC_0\alpha$ to the outside of that neighborhood. A legal pose requires $L(U-I)v$ within $12KC_0\alpha$ of $S$ by subtraction of the two approximation bounds. For nonzero yaw its distance to $V$ is greater than $Ld\alpha/2$, a contradiction. This improvement does not bound the necessary lever length.

## An alternative with nine movers and four planar tests

For a version using just profile comparisons, give all vertices distinct $x$ and distinct $y$. Test membership in the three projections on $xy,yz,xz$. A point passing the tests satisfies three lifted line equations from some segments $i,j,k$ respectively. If one projection is an isolated vertex, the remaining coordinate has only finitely many possibilities since $x$ and $y$ each have finite fibers on $G$. For ordinary segments, unless all are the same, arrange that
$$
\frac{\Delta y_i}{\Delta x_i}\frac{\Delta z_j}{\Delta y_j}
\ne \frac{\Delta z_k}{\Delta x_k}.
$$
For $i\ne j$ the two $y$ differences are nonproportional linear forms since the subdivided graph is simple. For $i=j\ne k$ use the same fact for the $x$ differences. The $z$ differences never vanish. Thus the lifted line equations either put the point on the same original segment, including its endpoint bounds, or determine a single candidate. Only finitely many stray points remain.

Take $w=(1-a)x+az$ for rational $0<a<1$. At the $y$ coordinate of each stray point there are finitely many points of $G$. Equality of $w$ with any of those points excludes at most one $a$. Choose $a$ avoiding all the exceptions. Testing the projection on $wy$ removes every stray point.

Use four plates for $xy,yz,xz,wy$. Each compares its two coordinates to their bars. Each planar test compares the distance to the projected graph, clipped at one, with a **shared** zero-stroke bar. Use sup distance, a piecewise affine function for this finite union of segments, as one also sees by eliminating the segment parameter in linear inequalities. The $xz$ plate additionally computes $w$ by comparing against its own output bar. This extra comparison goes in a different column. Every plate has the ordered first-input pair used in the yaw proof. There are five bars $x,y,z,w,0$ and four plates. The zero-stroke bar is counted as a loose mover. The graph's complexity goes into the faces.

## Counting solutions with the exposed posts

Read $x$ from the plate marker's first displacement and $z$ from the bar marker's negative vertical displacement. In the alternative read both from their respective bars. Use the open events
$$
L:\ z<1/3,\qquad
P_c:\ z>2/3\ \text{and }x\text{ inside band }c .
$$
Include the complements in the test list. A score of at least $j$ for command $c$ requires an ordered subsequence $P_c,L,P_c,\ldots,L,P_c$ with $j$ peaks. For a total score replace $P_c$ by the union of all peaks. Take the largest such count, zero if none. Continuous paths on a compact interval have finitely many such alternations by uniform continuity. Any combination of upper caps on these scores is allowed.

The collapse reduces the entire affordable path space to the same test on $G$. Here is the remaining path-space argument, including paths with infinitely many reversals. Lift from the starting seat to the universal covering tree, giving each small segment unit length. The lift depends continuously on the path, as seen by subdividing a fixed path into finitely many intervals in evenly covered neighborhoods and lifting nearby paths in the same sheets. The lifted endpoint is locally constant. Fix it and let $J$ be the unique geodesic between the two lifted seats, possibly a point. It spells the reduced walk. Each traversed graph edge contributes one peak of its label separated by lows at seats. Every play visits the points of $J$ in order at least once, so these counts are necessary.

Retract the tree onto $J$ by cutting off branches at distance $d$ from $J$, moving every point beyond that distance to the cut along its unique approach. Decrease $d$ continuously from infinity to zero, for instance $d=(1-s)/s$. This is continuous on paths even at $s=0$ since any fixed path and sufficiently close paths have bounded distance from $J$.

No score increases. For any one path start at an integer depth bounding its image. In each unit step the operation shortens terminal edges hanging from their parent vertices. On a small edge each event is empty, full or an interval next to an endpoint, containing that endpoint. This follows from the heights and the private bands. For a fixed score, consider an excursion along a terminal edge, including its two visits to the parent. If shortening creates a new event at a sample, the entire shortened excursion has that same event because the cut is in the parent-side interval. Its sample can be replaced by the original parent visit. The opposite event cannot be sampled on that excursion. All other samples still work, and the replacements preserve order. This proves the claim even for infinitely many excursions because a witness uses only finitely many samples.

On $J=[0,b]$ write a path as $h$ from zero to $b$. Deform it to its running maximum via
$$h_s(t)=\max_{\max(0,t-s)\le u\le t}h(u).$$
This is continuous in the path, time and parameter. The rightmost maximizing times are nondecreasing in $t$ because both window endpoints are nondecreasing. Every alternating sample still comes from an ordered sample on the old path. Finally interpolate the resulting nondecreasing path to $t\mapsto bt$. All nondecreasing traversals have the same scores. These steps contract the affordable paths for this lifted endpoint to one traversal. For $b=0$ the branch collapse suffices.

Thus the solution components at every budget are precisely the reduced walks with their actual command counts. Increasing any caps keeps their identities. For one command exchanging two seats there are two parallel transitions. Between distinct seats two new components enter at each positive odd total cap. None enter at even caps. Earlier components persist. The theorem makes no assertion for sets of paths of exactly equal score. Both first components have positive-clearance representatives. This is a count of complete excursions, so waiting longer or shaking a post within a band need not cost anything.

## What Lean checks about peak counts

[PeakBudget.lean](../../proofs/PeakBudget.lean) verifies the order and graph arguments separately from the continuous geometry. Run **python -B lab/check_station.py**.

* `terminal`, `sliding` and `collapse` prove nonincrease of alternating high and low sample counts under their pruning and sweep hypotheses on ordered time, including tied maxima. `class_budget` yields exact counts across the tested meters given the ordered visits and a monotone representative.
* For arbitrary finite signed walks, `Graph.connected_iff`, `Graph.canonical`, `Graph.persistent` and `discrete_class` classify the components under affordable adjacent inverse insertions and cancellations. They give the reduced representative and its persistence when caps increase.
* For the two-state exchange, `Exchange.distinct` and `Exchange.odd_classes` give exactly two new reduced representatives at each positive odd total and none at even totals.

The existence and continuity of the tree lift, its geometric pruning data, the homotopies of paths and the mechanical construction remain external. A classification of discrete walks alone would not prove the continuous theorem.

## Limits

The theorem gives neither a bound on the useful trim scale nor a guarantee for a first fabrication. Free positive-clearance poses have open neighborhoods of legal motions, so literal unique lifting of the [exact dial](smooth_dial.md) already fails when an unobserved body can wiggle. The collapse preserves the indicated tests, without controlling total variation on raw posts. Small oscillations repeated often can have arbitrarily large variation. No claim is made about packing size, assembly, force, friction, physical trials or historical priority.
