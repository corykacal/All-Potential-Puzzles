# A translating plate that remembers no extra loops

Three sliders are either high or low. Require at least one high. A freely turning [cam shaft](../puzzles/cam_bank.md) checks this rule, but when all three sliders are high the shaft can turn through a full circle without changing a slider. That circle is a genuine loop of the machine. Can we build the same rule without adding this motion?

**Yes, in an ideal translation-only guide model.** A triangular range of movement gives the selector room to transfer a choice while keeping every fiber convex. For an arbitrary finite bank of these tests, we give explicit homotopy inverse maps between the full physical configuration space and the cubical space of legal binary positions. This is stronger than preserving existence of a route. It does not assert that paths preserve travel length.

## Geometry of one test

Each bar has one vertical displacement $q_i\in[0,24]$ mm. A positive condition on it has truth height $h=q_i$ and a negative condition has $h=24-q_i$. The high and low endpoints encode bits. Each test uses one, two or three **distinct** bars and asks for at least one of its signed conditions to hold. All tests must pass simultaneously.

Give a test a plate constrained to translate with no rotation. Its displacement $(x,y)$ lies in the convex hull of the first $d$ points in the following list, where $d$ is the number of conditions.

| Corner | Displacement in mm | Barycentric coordinate |
|---|---|---|
| 1 | $(0,0)$ | $\lambda_1=1-(x+y)/8$ |
| 2 | $(8,0)$ | $\lambda_2=x/8$ |
| 3 | $(0,8)$ | $\lambda_3=y/8$ |

Unused coordinates vanish. Thus a pair uses a straight slot and a single condition a fixed plate. The desired interference for condition $k$ is exactly

$$\lambda_k>1/4\quad\text{and}\quad h_k<14.$$

Touching without penetration is legal. Because the coordinates are nonnegative and sum to one, at least one exceeds $1/4$. At a binary position the test has a placement precisely when at least one condition is true. A true condition supplies its corresponding corner.

### Making the inequalities out of solids

The [layout compiler](../../lab/triangle_selector.py) uses the following millimeter dimensions. Set the origin of each field at $(16c,16r)$ for zero-based plate column $c$ and bar row $r$. Each plate has a spine 2 wide at $z\in[-0.5,0.5]$ extending along the rows. At each participating field put a square tip of side 1 centered on the moving spine at the field's nominal origin plus $(x,y)$. A positive condition uses a tip from $z=0.5$ to $15$. A negative condition uses one from $-15$ to $-0.5$.

Cut a pad on the bar in local coordinates $(a,b)\in[-1,9]^2$ using one of these half-planes.

| Assigned corner | Keep material where | The interiors overlap laterally when |
|---|---|---|
| 1 | $a+b\le5$ | $x+y<6$ |
| 2 | $a\ge2.5$ | $x>2$ |
| 3 | $b\ge2.5$ | $y>2$ |

For instance the minimum coordinate sum over the moving square tip is $x+y-1$. No truncation edge can remove a contact since the tip is entirely inside the field's square. For a positive condition the pad extends between $1+q_i$ and $20+q_i$ in z. For a negative condition it extends between $-44+q_i$ and $-25+q_i$. These are precisely the required two tests in height. The pair of horizontal carriers spans the columns above and below the interaction region at z intervals $[20,21]+q_i$ and $[-45,-44]+q_i$. Join them beyond one end of the plate array by a rigid web clear of all moving spines.

Rows occupy disjoint y bands. The entire swept envelope of a plate spine in x lies in $[-1,9]$ relative to its column. Tips remain in their own fields. Different columns have a gap of at least 6. A pad is always at least 0.5 above or below the spine and every carrier clears every tip. At the other end of each row the bar may continue out to a handle. The plates can extend beyond the rows to a region reserved for guides. A round post with its center constrained to the triangle can supply the stop if each bounding wall is offset outward by the post radius. The post alone would allow rotation, so the plate still needs an orientation guide.

**Model boundary.** Each bar and plate is one rigid body in an ideal guide imposing exactly the indicated range and orientation. The guide has no unobserved degree of freedom in this theorem. The moving contacts have positive thickness. Guide engineering, assembly procedure, mass, friction, elastic bypass and the precise layout of bearings and handles are open. The output is coordinates for a kinematic prototype. It is not a tested print file.

## Full-space theorem

Let $Q$ be the joint space of all bar displacements and plate translations satisfying the collision inequalities. Let $X\subseteq[0,1]^n$ be the union of the closed axis-aligned cube faces **all of whose binary corners satisfy all the tests**. Include lower-dimensional faces. In a cube face a test passes at every corner exactly when at least one of its signed inputs is pinned true throughout the face. Indeed, if none is pinned true, assign each free input its false endpoint. Distinct inputs make that simultaneous assignment possible.

**Theorem.** The spaces $Q$ and $X$ are homotopy equivalent. The maps below preserve the endpoint values of every registered bar. Plate positions can change even when all bars remain fixed.

Define $r:Q\to X$ coordinatewise by $r_i=\operatorname{clamp}(q_i-11.5,0,1)$ with all lengths measured in millimeters. Some plate coordinate in each test is at least $1/3$. Its signed height must be at least 14. This pins the corresponding signed bit at one under $r$, so the minimal cube face containing the output belongs to $X$.

To define $s:X\to Q$, set $q_i=24x_i$. For each plate let $v_k$ be the signed truth value at $x$, either $x_i$ or $1-x_i$. Set

$$w_k=\max(0,v_k-2/3),\qquad \lambda_k=w_k/\sum_j w_j.$$

At least one $v_k$ is one, so the denominator is positive. Each positive weight has $h_k>16$ and is safe. Zero weights cannot collide. These continuous formulas give the desired plate positions even across cube boundaries.

* On $X$, interpolate linearly between the identity and $rs$. Pinned values agree. Every segment stays in the same legal cube face.
* On $Q$, first keep the plates fixed while moving each bar linearly from $q_i$ to $24r_i$. Any tip with $\lambda_k>1/4$ started with $h_k\ge14$ and ends at 24, so its height stays safe. The other tips cannot obstruct that segment. Next keep the bars fixed and move each plate linearly to its value under $sr$. At fixed bars the allowed region is an intersection of the translation simplex with half-spaces $\lambda_k\le1/4$ for the low conditions. This region is convex. Every interpolation is therefore feasible.

Both composites are homotopic to the identity, as claimed. In particular the construction does not introduce the free rotor loop. This is a handwritten proof of homotopy equivalence, not a claim of a homeomorphism, isometry or deformation retract onto the literal set of registered poses.

## Movement and exact scoring

At registered endpoints all true selector corners lie in one convex region. Before changing a bar between two allowed binary positions, place each plate at a condition true at both ends. A changed bar appears at most once on any one plate. If it is true at just one end, some other input must witness the other end and is unchanged. This permits the straight bar stroke with all plates fixed. It proves a physical lift of every legal single-bit walk from any legal registered start pose.

Conversely use a two-threshold report. A low bit changes to high when its bar reaches 12.5 on the way up, and a high bit changes to low at 11.5 on the way down. The condition with $\lambda_k\ge1/3$ is pinned true even during a tie. Any order of simultaneous reports therefore gives a legal sequence. Plate movements cost zero in this score. One can count a subset of bars and make the others free, provided the free motions used in a proposed lift are actually available.

The thresholds also illustrate a limited robustness result. The reachability proof still works if actual interference implies that true corners remain available, every nonselected tip with $\lambda_k=0$ stays clear along the registered lift, and every tip at $\lambda_k\ge1/3$ forces a height above 12.5. For example with independent thresholds replacing $1/4$ by $b_k$ and 14 by $c_k$, the same homotopies work for $0\le b_k<1/3$ and $12.5<c_k\le16$. The construction uses worst-case bounds, not a probability distribution. This statement concerns these scalar threshold changes only. General deformations of a contact can violate convexity.

### Sharp limit for shifted tips

Allow each square tip to shift independently by at most $e$ mm in each lateral coordinate relative to its own pad. All guides, pad shapes and z dimensions remain exact. The effective cutoffs for a triple become

$$ b_1=1/4+(\Delta x_1+\Delta y_1)/8,\quad b_2=1/4-\Delta x_2/8,\quad b_3=1/4-\Delta y_3/8.$$

For $e<0.5$ the tips stay inside their fields, each cutoff is nonnegative and $\sum b_i\le3/4+e/2<1$. Consequently some coefficient exceeds its own cutoff. The homotopy proof needs only this fact, even if an individual cutoff passes $1/3$. The same conclusion holds for a pair or a single tip.

At $e=0.5$ use shifts $(0.5,0.5),(-0.5,0),(0,-0.5)$ on one positive triple. At translation $(2.5,2.5)$ all three footprints are tangent. Impose all three negative pair tests on the same three bars, with no shifts on those plates. The nominal mechanism requires exactly one high bit and has three separate components. Now hold the shifted positive plate at that common tangency, lower any one high bit, adjust the negative plates and raise another. The three components merge. This equality case uses the stated convention permitting contact.

The [independent geometry tests](../../lab/test_triangle_selector.py) check the footprints, swept bodies, attachments, tie reports at 2,401 sampled settings, and the continuous component-merging witness. A tip offset budget is not a budget for every possible printing or guide error.

## Reproduce

~~~console
python -B lab/triangle_selector.py --mode input
python -B lab/triangle_selector.py --mode layout
python -B lab/triangle_selector.py --mode moves
~~~

The default is the four-condition bank of [Cam Bank](../puzzles/cam_bank.md). It uses the same six bar flips and replaces turning shafts with plate translations. A JSON file may specify bars, signed conditions grouped into plates, and a route of binary words written as integers with the first bar in the lowest bit. The command lifts a supplied route. It does not certify optimality of arbitrary input.

## What remains distinctive to test

The underlying cubical model already appears in [*A Topological Version of Schaefer's Dichotomy Theorem*](https://doi.org/10.4230/LIPIcs.SoCG.2024.77). General universality by linkages has a much longer history, including [King's full-space result for cabled linkages](https://arxiv.org/pdf/math/9811138#page=3). The question here is narrower. Can bounded-degree tests made of translating plates and perpendicular rigid bars simultaneously preserve physical topology and a specified record of slider actions? The ideal contact construction above answers that mathematical question for this family. Historical priority and physical validation remain open.

A part with two coordinates is necessary here. Parts with one coordinate each always leave [a loop that changes nothing](../bars/idle_loop.md) when exactly one of the eight settings of three switches is forbidden.
