# One slider with overlapping solution families

Can a puzzle support a circle of solutions at minimum price, gain a second independent circle and a sphere with a little more travel, then lose the first circle while the other two survive? **Yes, as a guaranteed part of the full space of plays.** A single slider can carry any finite collection of these requests, including identical, overlapping and nested allowance intervals.

A player can pause, reverse, change the exit label or make repeated attempts. The proof recovers a designated family continuously from every affordable play, without choosing a preferred crossing time. It also leaves room for additional features of the full path space.

The [follow-up proof](../departure/slider_escape.md) now rules out additional families up to homotopy for the one-exit construction at every extra allowance strictly below three. At three it proves path connectedness. Higher homotopy at that threshold remains open.

## Try the four-family example

Give the player a unit approach, one common sliding interval and one exit. The minimum summed travel is five. For each additional allowance the table gives the factors guaranteed by the construction. A circle means a loop of solutions that cannot be continuously contracted under that allowance. Two points give solutions that cannot be deformed into each other. The selected families share one reference solution.

| Extra travel | Two points | First circle | Second circle | Sphere |
|---|---|---|---|---|
| $[0,1/4)$ | | yes | | |
| $[1/4,1/2)$ | yes | yes | | |
| $[1/2,3/4)$ | yes | yes | yes | yes |
| $[3/4,1)$ | | yes | yes | yes |
| $[1,5/4)$ | | | yes | yes |
| $[5/4,\infty)$ | | | | |

Run `python -B lab/slider_stack.py --at 1/2` to get the [coordinate model](../../lab/slider_stack.py). It uses 16 label coordinates, including eight spine vertices, and 36 generating simplices. These include redundant spine edges for ease of inspection. For another table, give `--requests` a JSON list of rows of the form `["loop","0","1",[[0,1],[1,2],[0,2]]]`. Each row supplies the name, inclusive starting allowance, exclusive ending allowance and generating simplices on consecutive labels from zero. Label zero is attached to the slider. Use fractions for exact readings. The default preset is $3/4$, so the largest allowed death price in extra travel is $3/2$.

**A physical challenge in the model.** At total budget $11/2$, set the slider to $1/2$ after completing the approach. In the second loop move the constant exit label once around its three boundary edges, starting and ending at its attached vertex. Each label specifies a complete play, so this describes a closed family of plays. The player can experiment with any other permitted paths while trying to shrink this family to a single play. The exact minimum total budget for that contraction is $25/4$. The first loop, which can be drawn at the same reading, already contracts at six. To contract a loop, slide its label family down its cone towards the apex and for each new label use the corresponding initial slider setting and straight exit. The proof below rules out a cheaper way, including one that leaves the selected cone.

## General construction

Choose any finite list of pointed nonempty finite simplicial complexes $L_i$ with a vertex as basepoint. Assign a bounded allowance interval $[s_i,t_i)$ to each, with $0\le s_i<t_i$. Choose a common price scale so $t_i\le 2\theta$ for a preset $0<\theta\le1$. Use the [paid slider mechanism](slider_persistence.md#model-and-score) with one unit entrance at $\theta$ and one exit. For its label complex $F$ attach the cone on $L_i$ by its chosen radial edge to a common spine at

$$
b_i=\theta-t_i/2,\qquad a_i=\theta-s_i/2 .
$$

Map the apex to reading $b_i$, the entire base to $a_i$ and use the identity on the spine. Extend the reading $f$ affinely. Take the union of all marks as one subdivision of the spine. Subdivide each cone's chosen radial edge at **every** intervening mark before gluing. A simplex containing that edge becomes the join of the subdivided edge with its opposite face. Keep every off-spine vertex private. The resulting radial chains are induced subcomplexes, so even coincident intervals identify only the intended parts of the spine. The label space is contractible by collapsing each cone to its attached edge.

Use the **new** barycentric coordinates to compute variation. In particular the old straight ray of the cone becomes a piecewise linear path. For a base point $v$ at fraction $\lambda$ up the ray, put private weights $\lambda v_c$ on every $c\ne0$. The remaining mass $m=1-\lambda+\lambda v_0$, if positive, lies on the spine edge bracketing reading

$$
b_i+(a_i-b_i)\lambda v_0/m.
$$

Interpolate $m$ on that edge. This respects the new simplices and every resulting label has reading $b_i+(a_i-b_i)\lambda$. Simply assigning weights to the two ends of a subdivided edge can produce an illegal label.

## A simultaneous retraction

Write $P_e$ for the full space of plays of cost at most $5+e$ with the uniform topology. Put $\ell=\theta-e/2$. Call $i$ active if $b_i<\ell\le a_i$, equivalently $s_i\le e<t_i$. Let $W_e$ be the wedge of the active $|L_i|$, with the empty wedge a point.

**Theorem.** There is a continuous map from $P_e$ to $W_e$ with a continuous right inverse. As the allowance increases these maps commute with keeping the surviving factors, collapsing the expired factors and including the result into the new wedge. The sections commute up to homotopy. Thus over any fixed coefficients the indicated reduced homology intervals occur together as a direct summand. At each allowance the cohomology ring of $W_e$ embeds as a split subring of that of $P_e$.

**Proof.** For each active cone define a linear map $B_i$ on the new label coordinates. Keep each private base vector of that cone as its own base label. A remaining vertex of height $h$ goes to the basepoint vector multiplied by

$$
\max\big(0,\min(1,(h-b_i)/(a_i-b_i))\big).
$$

The map has column sums at most one. On its own cone it agrees with the old affine projection dropping the apex, including along the new radial subdivision. Elsewhere it lands on the basepoint ray. On every simplex the image has support in a single base face. At **every** vertex the output mass is at least $h-b_i$. Affineness therefore gives $\|B_i u\|_1\ge f(u)-b_i$ on all of $F$. Exact proportionality outside the chosen cone is unnecessary.

Use the exit progress $q$ and label coordinates $z$ of the paid model. At every midpoint $q=1/2$ the value $u=z$ satisfies

$$
r+|f(u)-\theta|\le e/2,\qquad
r=\tfrac12\sum_c\operatorname{Var}(z_c)-1.
$$

Thus $\|B_i u\|_1\ge f(u)-b_i>r$. Between the first and last midpoint the total variation of $B_i z$ is at most $2r$. The [minimum argument](slider_persistence.md#a-retraction-without-choosing-a-crossing-time) gives a continuous $R_i$ by normalizing the vector with entries

$$
\min_t\left((B_i z(t))_c+|1-2q(t)|\right).
$$

Its support is contained in that of $B_i u$ at every midpoint. Take any one midpoint. A label off the spine belongs to just one cone. Hence at most one $R_i$ can differ from its basepoint. The tuple $R_e$ lands in the actual wedge inside the finite product, with no choice of midpoint in its definition.

**A section at one common reading.** Place every active base at level $\ell$ on its own cone rays. All chosen basepoints coincide literally on the spine at $\ell$. Take the unit approach, slide to that reading and run the exit with the chosen label constant, using common time slots. These canonical plays cost $5+e$. The normalized projection on the chosen factor returns the original point, and all other projections give their basepoints. If nothing is active take a single canonical spine play at $\max(0,\ell)$. This proves the retraction.

**Across allowances.** A newly active cone had all old midpoint readings above its base. Its projection on old plays is constant at the basepoint. For surviving cones the minimum formula has not changed. This proves strict compatibility of $R_e$ with inclusions. For sections, move their common level down continuously from $\max(0,\ell)$ to the later level clipped at zero. A surviving family travels down its rays. At an apex the entire family merges and then follows the spine. Common basepoints remain glued, and every intermediate canonical path fits the later allowance. This supplies the claimed homotopy and proves the splitting on reduced homology. In particular for a noncontractible active factor its inclusion cannot become nullhomotopic before the death price, and the apex construction contracts it exactly then.

## Evidence and precedents

[Four reproducible checks](../../lab/test_slider_stack.py) test the active sets, touching and coincident endpoints, the contractible label space's Betti numbers, the linear maps on every quarter-grid simplex label and the common-level sections at 21 tested allowances. Use `python -B lab/test_slider_stack.py`. The [repeated-crossing tests](../../lab/test_slider_persistence.py) exercise the timed extraction separately.

[SliderRecovery.lean](../../proofs/SliderRecovery.lean) proves the finite minimum estimate, penalized recovery and an equality counterexample for natural-number samples. Common scaling covers nonnegative rational lists. Here is the mathematical bridge. If no coordinate stayed positive on the compact midpoint set, select one zero hit for each coordinate and add the first and last hits. Sort those finitely many hits. The resulting coordinate lists have strict endpoint-mass sum greater than their total variation. Round all nonnegative values to sufficiently fine rational precision, keeping zeros zero. This strict gap persists by continuity on a finite list. Apply the finite inequality after scaling, contradicting those zeros. Compactness and continuity then supply a positive penalized minimum for the surviving coordinate. The real-valued reduction, topology, subdivision and physical constraints remain outside Lean.

[Lesnick, Proposition 5.8](https://arxiv.org/pdf/1106.5305#page=21) gives geometric lifts for interleavings of persistence modules. [Carlsson, de Silva, Kališnik and Morozov](https://arxiv.org/abs/1604.03596) study persistence from intervals of levels of a real-valued function. The extra task here is extracting simultaneous topological factors from **all timed plays under a travel budget** using a single paid adjustment. This is a realization of specified summands, with no exhaustive claim about other path families, originality worldwide or physical performance. Independent slider motion, exact coordinates and the stated variation prices matter. The compiler emits a mathematical mechanism description. A build with friction or extra mechanical stops needs separate validation.
