# A solid moving piece with exactly the prescribed motion space

The [three-dimensional construction](solid_surface.md) asks a point to move inside a particular region $S$. Here is a way to replace it with a rigid object of **positive volume**. The allowable positions of the reference point are **exactly** $S$. This preserves every continuous trajectory, every budget and even every failed attempt observed at the reference point.

For example, in ordinary axis coordinates take the convex hull of
$$
\pm(6,0,6),\quad \pm(0,1,0),\quad \pm(0,0,3).
$$
Keep this piece in a fixed orientation. Translate the origin from $(0,0,0)$ to $(30,0,-60)$ in the forty-part housing below. Its affordable timed solutions have the homotopy type of a three-sphere at limits $(106,2,84)$ and become contractible at $(106,2,86)$. The forty parts describe the free region as a union of convex sets. They are not forty separate moving components.

## Six tips

Use the original coordinates of the solid before changing the meters to ordinary axes. Assume the permitted point set $S$ has nested bounds
$$
0\le z\le Z,\quad l_y(z)\le y\le h_y(z),\quad
l_x(y,z)\le x\le h_x(y,z).
$$
Assume the two middle functions are 1-Lipschitz, and the last two are $A$-Lipschitz in the sum distance on $(y,z)$, with $A>0$. In comparisons we need the last two functions only at points satisfying the earlier bounds.

Choose **any** scale $r>0$. Let $P$ be the octahedron
$$
|x|+A(|y|+|z|)\le Ar,
$$
with vertex set $T$. Form the closed free region $H=S+P$ by vector addition. Boundary contact is legal. The following three tests on a reference point $q$ are equivalent:
$$
q\in S,\qquad q+P\subseteq H,\qquad q+T\subseteq H .
$$
In particular every shape between $T$ and $P$ works in the same housing. It can be a full octahedron or a rigid framework with these extremities.

**Proof.** The first two implications are immediate. Conversely suppose the tips fit. For any tip $v$ write $q+v=s+p$ with $s\in S$ and $p\in P$. Thus $s=q+(v-p)$.

* If $q$ violates the upper $z$ bound, the top tip gives $s_z\ge q_z$, impossible. Likewise at the bottom.
* If $q_y>h_y(q_z)$, use the positive $y$ tip. Then $s_y-q_y=r-p_y\ge|p_z|=|s_z-q_z|$. The upper bound can have increased by at most this amount. The violation persists. Use the negative tip for a lower violation.
* If $q_x>h_x(q_y,q_z)$, use the positive $x$ tip. Then $s_x-q_x=Ar-p_x\ge A(|p_y|+|p_z|)$. Again the increase dominates any possible change of the upper bound. The lower test is symmetric.

So every failed point position has a specific failed tip. The result gives equality of center spaces, stronger than the earlier [comparison via motion deformation](round_compiler.md#a-stronger-comparison-by-inclusion).

## How to build the housing

Take the [solid](solid_surface.md#the-solid) with $n$ stages, $p$ slots and peak parameter $M=1+3p$. Use $A=\max(n+1,M+2)$. The $y$ interval endpoints have slopes at most one. In every ramp the $x$ endpoints have absolute slopes at most one in $y$ and $M+2$ in $z$. In every slot the respective bounds are $n+1$ and $3p+2$. For a global check, extend all formulas over $-1\le y\le1$, clipping the slot saturation below at zero. The $x$ functions agree on all seams even with this extension. Each continuous piecewise affine function then has the claimed Lipschitz bound by subdividing a line segment. This verifies every hypothesis.

For each convex cell $C$ use the hull of all sums $v+t$ with $v$ a vertex of $C$ and $t$ a tip. Indeed the Minkowski sum of convex hulls is the convex hull of the pairwise sums, by taking products of the two lists of convex coefficients. Take the union of these expanded cells. This construction does not require the expanded cells to have the same intersections as the original ones. The six-tip test applies to the **whole union**. It is the center space $S$ that is proved homeomorphic to a closed ball.

For one group of all stages apply $(x,y,z)\mapsto(x,y,x-3z)$ to the expanded hulls, the piece and the endpoints. This invertible change commutes with addition and turns the three cost readings into ordinary axis travel. The displayed example uses five stages and $r=1$. Alternatively scaling the original $x$ by $1/A$ gives a regular octahedron with adjusted projection directions.

All statements apply simultaneously to every choice of travel limits. Thus every sphere dimension transfers with three axis readings. With more directions, [arbitrary finite diagrams](projection_surface.md#one-surface-for-many-complexes) transfer as well.

### What if we want clearance?

For $0<\alpha<1$ use the smaller piece $\alpha P$ and require every shift by $(1-\alpha)P$ to fit at the current position. This robust fit test is exactly equivalent because $\alpha P+(1-\alpha)P=P$. Every admitted position has a positive Euclidean ball of allowed perturbations. **Simply shrinking the piece without imposing this clearance test can admit extra motions.** The original theorem uses exact contact.

## What Lean certifies

[ProbeTips](../../proofs/ProbeTips.lean) proves the six-tip test under ordered-coordinate and Lipschitz assumptions, including an integer instance. The set of legal translations and the predicates on trajectories agree. For the robust fit rule, **testing just the six extreme clearance shifts suffices**. The same conclusion applies when both the body and the set of error shifts are intermediate shapes that contain their respective tips and stay inside their respective octahedra.

The cube example in the proof shows that dropping any one of these six axial tests can give a false positive for this expansion. By [changing the expansion shape](../departure/opposite_tips.md), two tests can suffice. Checking the real geometry's Lipschitz bounds, continuity, orientation lock and the earlier topological classification remains separate.

## Related work and checks

In [translational motion planning](https://lavalle.pl/planning/node161.html), the whole piece must fit for a placement to be free. In the language of [mathematical morphology](https://robotics.ntua.gr/wp-content/uploads/publications/1987_MaragosSchafer_MorphologicFilters-part1_ieeetASSP_%2Bcorrections1989.pdf#page=6), expanding by a symmetric element and then eroding by it is a closing. It can fill gaps, so returning exactly the original set needs proof. Here a failed inequality identifies a particular extremity that still fails after expansion.

~~~console
python -B lab/probe_tips.py --stages 5
python -B lab/test_probe_tips.py
~~~

The [housing constructor](../../lab/probe_tips.py) obtains the original vertices by intersecting triples of affine constraint planes. It emits rational convex hulls in the original coordinates. Apply its `ordinary` map to each output point for the three-axis version.

The [tests](../../lab/test_probe_tips.py) obtain expanded facet inequalities from exposed faces of the two summands. A facet normal either comes from an original facet, or is perpendicular to an edge direction of each summand. Candidate normals come from both sets of faces and all pairs of possible edge directions. A candidate is retained when the two exposed faces together span two independent directions parallel to the supporting plane. The tests compare these inequalities with the generated hulls and evaluate all six tip placements at sampled interior, boundary and exterior positions. They check the two readings in the sphere example by transforming the trajectories themselves.

These are geometric proofs and finite checks. The model assumes fixed orientation, access to arbitrary translations satisfying the bounds, and no force or friction constraints. It does not provide a mechanical orientation lock or a manufactured kit.
