# How many dimensions do exact displacement tracks need?

Every finite drawing of straight tracks works in three dimensions. A square loop already poses an obstruction in two. The decisive dimension in this statement is that of the **relative translation**, with fixed orientations, two connected solid bodies and no extra moving parts.

## A sharp threshold

Take $d\ge2$. Use a closed bounded rational working box in $\mathbb R^d$, impose no rotation and let the two solids be the closures of their connected interiors. Observe the feasible relative displacements inside the box. For a nonempty finite union $T$ of rational convex polytopes of dimension at most $k$, prescribe
$$P_\epsilon=T+[-\epsilon,\epsilon]^d.$$

* If $k\le d-2$, **every** such specification is realizable for all sufficiently small nonnegative rational $\epsilon$. A single bound on the number of polyhedral contact fields suffices as $\epsilon$ goes to zero. Bodies can depend on $\epsilon$. With touching allowed the answer is the closed set $P_\epsilon$ restricted to the box. For $\epsilon>0$ prohibiting contact gives the interior, taken before restriction.
* For $k\ge d-1$, even allowing any number of features on the two bodies, some drawings fail at every sufficiently small thickness. This includes a planar polygonal loop in the plane and a box surface in space.

**Obstruction.** Put $T=\partial[-1,1]^d$ inside $[-3,3]^d$, a union of facets. For $0\le\epsilon<1$ the origin and $(2,0,\ldots,0)$ must be forbidden, yet the whole shell $T$ must be allowed when touching is permitted. The forbidden displacement set in the full space is the difference of the two interiors. It is path connected, as the continuous image of their path-connected product. A path of forbidden points joining those two displacements has to hit $T$, even if permitted to leave the working box. This is impossible. With contact forbidden use the difference of the two closed bodies, also path connected for connected polyhedral solids, and take $\epsilon>0$. This argument uses just the two bodies. A third independently constrained part, a nonrectangular guide excluding additional displacements or a different observable can evade it.

## A finite plan independent of thickness

Use the [exact displacement construction](exact_rods.md) with the last coordinate as vertical. Here are the changes that both prove the higher-dimensional assertion and avoid a new mesh at every smaller clearance. Write $C=[-1,1]^d$ and $T=\bigcup_i T_i$.

For each $T_i$ list the outward facet normals $w$ of $T_i+C$, normalized by $\|w\|_1=1$. This list describes $T_i+\epsilon C$ by
$$w\cdot q\le h_i(w)+\epsilon,\qquad h_i(w)=\max_{s\in T_i} w\cdot s.$$
Indeed the maximizing face of a sum is the sum of the maximizing faces, whose direction spaces span the same space for all $\epsilon>0$. The facet directions are therefore unchanged. Intersect over positive $\epsilon$ decreasing to zero to get the same description for $T_i$. This uses compactness of each $T_i$.

Enlarge the working box slightly in every direction to include a neighborhood of each original boundary point. Take a point $c$ of this enlarged closed box and call a polytope incident if it contains $c$. For every choice of one listed normal per incident polytope with nonempty open cone
$$w_i\cdot e>0 \quad\text{for all incident }i,$$
choose a rational vector $e$ in the cone with nonzero horizontal projection. Also require the ray from $c$ to miss every nonincident polytope. This is possible since the vectors from $c$ to any one of them span a space of dimension at most $k+1<d$. Avoid finitely many such proper subspaces, even when the incident set is empty. Each chosen ray has positive distance from each nonincident polytope.

There are only finitely many directions chosen at $c$. Pick an open rational cube $U_c$ about $c$ and $\epsilon_c>0$ small enough that for every one of those choices
$$\big(\overline U_c+[0,\infty)e\big)\cap(T_i+\epsilon_c C)=\varnothing$$
for all nonincident $i$. For example, keep both the distance of cube points to $c$ and the thickness below one third of the smallest positive ray clearance. If all polytopes are incident no clearance test is needed.

Compactness gives finitely many of the $U_c$ covering the box. Keep these cubes, directions and a single positive rational lower bound $\epsilon_*$ on their $\epsilon_c$. For any $0\le\epsilon\le\epsilon_*$, in each cube form the patches
$$Q=\overline{\{q\in U_c : w_i\cdot q>h_i(w_i)+\epsilon \text{ for every incident } i\}}.$$
Use each choice with a nonempty strict region. The vector $q-c$ at any strict solution satisfies the cone inequalities. Thus a direction has already been chosen for this patch. For a cube with no incident polytope take the entire closed cube as its single patch. Every exterior point belongs to the interior of a patch, by choosing a violated inequality for each incident polytope.

Sweeping a patch along its chosen ray stays strictly away from the thickened nonincident polytopes. For each incident polytope the entire sweep satisfies the corresponding weak reverse inequality. **Every interior point of the sweep satisfies the strict inequality**, even at thickness zero, since a point of equality lies on a supporting plane. This is the step needed when $T$ itself has empty interior.

In separate fields take the opposed solids $-(Q/2+[0,10B]e)$ and $Q/2+[0,10B]e$ with horizontal sup norm of $e$ rescaled to one. Choose $B$ larger than one and all cube and working box radii measured from the origin. The [attachments and backings](exact_rods.md#joining-the-contacts) work unchanged in dimension $d$. They use only one signed horizontal displacement for each terminal attachment and a common vertical direction for connection. Clearance uses relative positions, so one may take the second body's translation to be zero for this check. Each body has connected interior because of the positive-volume joins.

The forbidden interiors cover the exterior and miss the target. At positive thickness, closed obstacles also cover every boundary point and miss the interior. The original working box lies inside the enlarged one, so the boundary argument applies throughout. At zero thickness all prescribed positions may require touching.

## An exception in every dimension

If all $T_i$ contain one point $c$, there is **no dimension restriction on the target** and the construction works for every nonnegative rational thickness, still with $d\ge2$. Take a single open cube containing the working box and $c$. All polytopes are incident. Each nonempty strict patch has a safe direction by the cone argument, with no other polytope to avoid. A bound is the product of the numbers of listed facet normals. This includes unions of overlapping solid convex regions with a common point. The obstruction for the shell comes from trapping a forbidden displacement inside an allowed surface.

## What is actually uniform?

The number of patches is at most the sum over chosen cubes of the products of the incident facet counts. No factor grows as $1/\epsilon$. The choice of cover, its directions, all backings and field spacing can stay fixed. Each patch uses a fixed list of possible supporting planes with offsets affine in $\epsilon$. Every candidate vertex is an intersection of $d$ independent such planes. Its coordinates are affine in $\epsilon$, and all feasibility tests for these candidates are linear in $\epsilon$. Thus a finite list of rational breakpoints suffices to update the vertex lists, with degenerate patches discarded if the strict system is empty.

The plan is effective for rational data. One can restrict the anchors $c$ to rational points. Near a real anchor, rational points in the intersection of its incident polytopes are dense, by rational triangulation. Moving the anchor a sufficiently small amount in this intersection preserves the list of incident polytopes, keeps the same directions safe on the same cube and leaves the original point in that cube. For the empty incident list use any sufficiently nearby rational point. Enumerate candidate finite covers and certify them by rational linear inequalities. Checking the complement of the open cubes in a closed box uses a finite disjunction of weak inequalities. Cone feasibility, ray clearance and the patch tests are linear once the proposed directions are fixed.

This controls the number of fields as thickness varies **for a fixed drawing**. It gives no small bound as the drawing grows and no minimum wall thickness. The dimension obstruction concerns the full relative displacement set. It does not rule out a planar mechanism realizing the same discrete puzzle by other means.

The forward geometric operation is classical [configuration space obstacle formation](https://lis.csail.mit.edu/pubs/tlp/spatial-planning.pdf). This proof addresses the inverse problem with both bodies connected, a prescribed working box and one construction for a whole range of clearances. It is a written mathematical result, with no Lean or hardware verification.
