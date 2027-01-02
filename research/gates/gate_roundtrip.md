# From a physical gate to rules and back

Two sliders fit through a rectangular opening with a square island in its middle. Can a row of handles with only pairwise exclusions reproduce every way of solving the puzzle, at the same travel prices? **Yes**, with a qualification on how far the carriage can backtrack. The replacement even preserves the way a loop of solutions first appears as the two travel limits increase.

There are two parts to the result.

* A finite union of polytopes has an exact replacement working at a continuum of budgets. Neither the number of meters nor their units change.
* For boxes, each nonempty intersection needs only one handle. A direct conversion works both ways at gate settings. Converting a full play back requires choosing a crossing continuously, since a pointwise conversion can overcharge travel.

The [forward theorem](../spaces/filtration.md#the-finite-diagram-theorem) starts from abstract rules. This argument starts with the geometry of a mechanism. Equivalence means the spaces of affordable timed plays are related by maps commuting with budget increases that are homotopy equivalences at each budget. It makes no claim of identical tactile feedback, shortest path shapes or equal difficulty.

## Four strips and a hole

Slide two controls $x,y$ in $[0,4]^2$. While the carriage passes through the gate, require $1\le x,y\le4$ and stay outside the open square $(2,3)^2$. The four closed strips at the sides cover this region. Both meters charge 7 per unit of rail travel. They charge the handles at rates $(2,1)$ and $(1,2)$ respectively.

~~~console
python -B lab/box_gate.py --budget 77/2 39 --budget 39 39
python -B lab/box_gate.py --show input
python -B lab/box_gate.py --show model
python -B lab/box_gate.py --setting 7/3 3/2
python -B lab/test_box_gate.py
~~~

At total limits $(38.5,39)$ the reduced diagram has seven nodes joined in a path. At $(39,39)$ the eighth node closes a loop. The missing corner is $(3,3)$, where each one-way handle price is 9. With rail charge 21 and a return trip on the handles, both meters must allow $21+2\cdot9=39$. The cheaper adjacent corners are already available. The full solution space changes from contractible to a circle up to homotopy. Both claims include pauses and repeated attempts.

## Which mechanisms the theorem covers

Use the [reversible gate model and continuous cut](../spaces/filtration.md#how-to-cut-a-path-with-multiple-attempts). The carriage $q$ goes from 0 to 3. Controls $z$ start and finish at zero in a compact convex outer region of the nonnegative orthant. While $1<q<2$ require $z\in Z$, where $Z$ is a nonempty finite union of compact convex polytopes $C_i$ excluding zero. Permit boundary contacts. In resource $j$ the rail price is $P_j>0$ and the control prices $c_{ij}$ are positive. Write $L_j(z)=\sum_i c_{ij}z_i$, $m_j=\min_Z L_j$ and $A_j=(B_j-3P_j)/2$ for total limit $B_j$.

At a gate setting require $L_j(z)\le A_j$ for every $j$. This defines $Y_A$. A simple crossing through $z$ costs exactly $3P_j+2L_j(z)$ on meter $j$. The setting theorem below holds at every limit. Its conclusion about **all timed plays** holds whenever

$$
A_j-m_j<P_j\qquad\text{for at least one meter }j.
$$

This is the condition ensuring a continuous choice of crossing despite reversals. At the four-strip gate $m=(3,3)$, so it suffices that either total limit be strictly below 41. If a limit is too low to permit any gate setting, both play spaces are empty.

## The exact replacement

The [complete return analysis](gate_boundary.md) extends the timed comparison through equality in a joint test. It gives a pair of gates with identical setting prices that separate at nine travel units. It also shows how to keep all output prices positive when a source cell contains zero.

For every nonempty index set $S$ with nonempty intersection $C_S=\bigcap_{i\in S}C_i$, introduce one handle $(S,v)$ per extreme point $v$ of $C_S$. Its price on meter $j$ is $L_j(v)$. These prices are strictly positive. Keep the original rail and rail prices. Outside the gate allow nonnegative handle weights of total mass at most one. In the gate require mass one and forbid simultaneous use of handles with incomparable index sets. Handles with the same index set can mix freely.

Let $W_A$ be the new gate settings satisfying the same caps $A$. The projection

$$
F(y)=\sum_{S,v} y_{S,v}v
$$

has **exactly** the handle price of $y$ on every meter. The positive index sets form a chain. If the smallest is $S_0$, all summands lie in $C_{S_0}$, so $F(y)$ is legal. Conversely any affordable $z$ in a cell is a convex combination of that cell's vertices and thus has an affordable lift. In particular all single-meter minima $m_j$ are unchanged.

**A continuous section.** Subdivide the original union by the hyperplanes bounding the polytopes, including their affine constraints. This gives a finite polyhedral complex. At the barycenter $p$ of each face let $S(p)$ list the cells containing that face. Once and for all express $p$ as a convex combination of the extreme points of $C_{S(p)}$. Use those weights on the corresponding handles. Extend linearly on the barycentric subdivision. Along each flag of faces the cell lists are nested in reverse order. This defines a continuous lift $G$, independent of budgets, with $FG(z)=z$. It preserves prices exactly.

**Why the extra handles introduce no hidden solutions.** Fix $A$. For nonempty $S$ let $D_S$ be the part of $W_A$ supported on handles whose index sets contain $S$. If nonempty, this space contracts. Replace each active vertex by a fixed convex expression for that same point using vertices of $C_S$, keeping the handles of index set $S$ unchanged. Move weights linearly from each old handle to its expression. All added handles have index set $S$, so no forbidden pair arises. Every price is constant. The final set uses only handles at $S$ and is convex, even with the caps.

For $z\in C_S$ the section $G(z)$ lies in $D_S$ whenever $z$ is affordable, because the arrangement respects every original cell. Triangulate $W_A$ by subdividing its finitely many allowed simplices clipped by the price inequalities. For each small simplex take the smallest active index set $S$ at a relative interior point. Both the identity and $GF$ send the whole simplex into $D_S$. On faces this assigned space only shrinks, since fewer handles may occur. Build a homotopy from the identity to $GF$ inductively. On each simplex times the time interval the maps at both ends and on the side faces are already fixed. They extend across the prism by coning its boundary in the contractible $D_S$. This covers also the first step of joining two images of a vertex. Thus $F$ and $G$ are homotopy inverses at every cap.

The maps themselves commute with budget increases. The proof needs no common triangulation of infinitely many clipped spaces. Compare the [functorial nerve theorem of Bauer, Kerber, Roll and Rolle](https://arxiv.org/pdf/2203.03571#page=9) for a general treatment of compatible covers. Here the extra work is giving the replacement positive physical prices, explicit conversion maps and a proof on plays.

## Why some gates need mixed settings

The [polytope compiler](../../lab/poly_gate.py) takes closed cells in a nonnegative box. In each inequality the final entry is the upper bound on the dot product. It solves exact linear systems for small rational inputs. Enumerating cell intersections and active constraints can be exponential.

~~~console
python -B lab/poly_gate.py --budget 16 16 --setting 1/2 1/2
python -B lab/poly_gate.py --show input
python -B lab/poly_gate.py --show model
python -B lab/test_poly_gate.py
~~~

The example is $x+y=1$ in a unit square. The endpoints have prices $(1,3)$ and $(3,1)$. The rail costs 4 on each meter. With both limits at 16 the caps are $(2,2)$. Neither endpoint is affordable, yet the midpoint is. A compiler dropping expensive vertices would incorrectly report no solution. Here the two handles have the same index set, so mixing them equally is legal. The [tests](../../lab/test_poly_gate.py) cover this tradeoff, triple contact, lower-dimensional cells, empty intersections and malformed data.

## One handle per box intersection

For a union of closed coordinate boxes use only the lower corner $u_S$ of each nonempty intersection $C_S$. Its coordinates are the maxima of the participating lower bounds. It minimizes every positive price simultaneously. Price the handle by $L_j(u_S)$. Use the same chain rule and the same weighted projection $F$ with these corners.

For $G$ subdivide the box endpoint grid. At a face barycenter put all weight on the handle whose index set consists of all boxes containing this face. Interpolate as before. On each subdivision vertex the projected corner is coordinatewise no greater than the vertex. The same holds on every simplex by interpolation. Thus $FG(z)\le z$ coordinatewise. Both belong to each original box containing $z$. Straight interpolation between them preserves affordability. For the other composition, each nonempty $D_S$ now contracts straight to the handle at $S$, since it costs no more than any handle whose label contains $S$. The same prism proof applies.

Here one can recover a finite complex at any limit simply by retaining the individually affordable labels. On a chain the prices increase coordinatewise. The first label in any affordable mixture is affordable. Remove the unaffordable tail and renormalize, decreasing every price. Straight interpolation to that result gives the required retraction at each budget. The [box compiler](../../lab/box_gate.py) reports these labels and the edges between them. Its [tests](../../lab/test_box_gate.py) compare exact intersections against an independent endpoint search and test the conversion on rational settings.

## From settings to all plays

Projecting a handle trajectory pointwise by $F$ is legal in the outer region by convexity and inclusion of zero. It cannot raise travel cost. The variation of a sum is bounded by the sum of variations, and the prices were chosen by applying the original price matrix to each projected handle.

**Do not lift an entire trajectory pointwise by $G$.** In the four-strip gate the segment from $(3,2)$ to $(3,5/2)$ at fixed rail costs $(1/2,1)$ in handle travel. Its image under the box lift costs $(14,10)$. Affordable positions alone do not control travel between them.

Instead use the [continuous cut](../spaces/filtration.md#how-to-cut-a-path-with-multiple-attempts) to obtain a gate setting, lift that one setting and play its simple crossing. This returns an affordable play. Applying the two directions successively is homotopic to the identity within the same limits. Indeed the projection sends a simple crossing exactly to the corresponding simple crossing. The cut depends only on the rail motion and therefore commutes with projection. Now use the setting homotopies above and the deformation to simple crossings. All conversion maps are independent of the budget.

This is an exact two-way theorem for one class of ideal reversible mechanisms. It does not cover arbitrary collisions along the rail, multiple gates, friction or deformable materials. The proofs here are mathematical. The code checks examples with rational arithmetic. Physical trials and a Lean proof of the continuous result remain open.
