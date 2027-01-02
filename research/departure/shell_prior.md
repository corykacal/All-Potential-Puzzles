# Joining shells along a disk

A hole can be added by cutting out a small cap of readings and joining a new shell there. The pose dimension stays fixed. This gives a second construction for [arbitrarily many cavities](many_shells.md), using a boundary connected sum. The inverse image of each individual wall is path connected, as is the inverse image of the interior. These properties allow the [extension to prescribed endpoints](cone_endpoints.md) after adding controls.

Write $P_k$ for the three-sphere with the interiors of $k$ disjoint closed PL balls removed. In the [exit model](exit_links.md#rules-and-classification), **for every $k\ge2$ there is a continuous semialgebraic reading $S^4\to P_k$ with departure from every pose**. The player requests any continuous path with its original clock. Reversing a motion resets it. The final pose is free, and there is no cost on hidden travel. Suspending as in [the single shell](shell_lift.md#returning-to-the-cone) gives departure from $S^5$ onto the closed cone of $P_k$. The [equal-dimension obstruction](cone_fold.md#complete-four-dimensional-cone-test-without-a-section) makes five sharp for that cone.

The local model used for the join cannot hold everywhere on even one of the walls. We give a homology obstruction at the end.

## A local rule for joining two readings

Suppose that each of two continuous surjections from compact boundaryless $m$-manifolds onto compact $d$-manifolds with boundary has departure. Assume the **whole inverse image** over a small boundary chart has the form
$$
 (u,v)\longmapsto (u,s)=(u,|v|^2),\qquad
 u\in\mathbb R^{d-1},\quad v\in\mathbb R^{m-d+1},\quad s\ge0.
$$
This is the definite fold model. We only need a homeomorphism to this model on the chart. Use semialgebraic maps and charts for the semialgebraic conclusion.

Remove $|u|^2+s<\epsilon^2$ from each target. Remove its entire inverse image, an open coordinate ball, from each source. Identify the two exposed disks $|u|^2+s=\epsilon^2$ by equal coordinates and identify the two exposed spheres $|u|^2+|v|^2=\epsilon^2$ the same way. The resulting source is a connected sum and the target a boundary connected sum. Indeed the cut replaces a boundary patch by a graph over that patch, and the identification joins two copies along a boundary disk.

**Departure survives.** Off the seam, a path in one piece lifts there by the original property because all poses over those readings were kept. Near the seam choose the same small chart on both sides. Given an initial pose, fix a unit vector $e$ in the direction of its $v$, or any direction when $v=0$. Use $v=e\sqrt s$ throughout that portion of the path, in the piece containing the reading. These choices agree on the seam and define a continuous lift by pasting on two closed pieces. This includes infinitely many switches and the rim $s=0$. A finite partition by this open cover of the target completes the lift. There is no assumption of smooth input or a bound on seam crossings.

For semialgebraic data the gluing can be made in semialgebraic coordinates. For example, realize the two pieces in a common Euclidean space with the seam at height zero. Extend the seam coordinates separately to each piece by a cutoff in the charts. Append the signed distance to the seam and the original coordinates multiplied by the absolute distance. This identifies precisely the matched seam and embeds the quotient by compactness. The maps descend semialgebraically by projection of their graphs. The same argument works on the source.

## Making a disk where the height has a unique maximum

Use the [one-phase shell reading](many_shells.md#a-shell-reading-with-one-phase-turn), including its permutation of the inner Hopf coordinates. Recall that over a base point $p=H(a,b)\in S^2$ the first phase parametrizes $(z,w)=(a,b)e^{it}$. With $R=\sqrt{1-(\operatorname{Re}z)^2}$ we have
$$
 Q=X_1/\sqrt R,\qquad A=|Q|^2=(R+\operatorname{Re}w)/2,
 \qquad h=\frac{\operatorname{Re}Q}{\max(c,|Q|)},
$$
where $Q=0$ at $R=0$. When $A>0$ the other phase is $\phi=\arg Q$. Together $p,t,\phi$ determine the pose.

Change only the threshold $c$. Around $p_*=H(0,1)$ take the smooth representative with $b>0$ real. At $p_*$ the function $A(t)=(1+\cos t)/2$ has one nondegenerate maximum and one nondegenerate minimum. This persists throughout a small disk $U$. Indeed $R$ is bounded away from zero here, the critical points continue by the implicit function theorem, and the derivative on the complement of small neighborhoods of those points stays away from zero. Shrink $U$ so
$$
 \min_t A(p,t)<c_0^2<\max_t A(p,t)=m(p)^2,\qquad c_0=1/4 .
$$
The positive function $m$ is smooth and semialgebraic, using coordinates on the phase circle. Let $c(p)=c_0+\rho(p)(m(p)-c_0)$ on $U$ and $c=c_0$ elsewhere. Choose a continuous semialgebraic $\rho$ between zero and one, one on a smaller disk and zero outside a compact subdisk of $U$. Linear interpolation in squared chart radius suffices. All heights are still attained.

**Check the clock again.** Outside the support of $\rho$ use [the original lift](many_shells.md#lifting-the-clock). In $U$, with positive starting amplitude $A_0$, select one of the two monotone arcs of $A(p,t)$ containing the starting phase. Along that same continuously varying arc choose the level
$$
 \max\{\min_t A(p,t),\ c(p)^2h^2,\ \min(A_0,m(p)^2)\}.
$$
It is positive, starts at $A_0$ and never exceeds the maximum. The phase depends continuously on these data by strict monotonicity along the chosen closed arc, including at its ends. Take the sign matching the initial pose in
$$
 \phi=\pm\arccos\big(h\max(c(p),\sqrt A)/\sqrt A\big).
$$
At a zero-amplitude start use the original local departure with requested height $h'=hc(p)/c_0$. On a short interval $|h'|<1$ and its lift stays at $A<c_0^2$, so the resulting height under the modified rule is exactly $h$. The original departure reaches positive amplitude on an arbitrarily short interval, including when the height initially stays zero. Continue by the positive case. Subdivide a general path using $U$ and the complement of the support.

**Check the whole inverse image.** Where $\rho=1$, the height is $h=g\cos\phi$ with $g=\sqrt A/m(p)$ near its unique maximum, attained at the maximizing $t$ and $\phi=0$. Choose a smooth semialgebraic coordinate $x$ on the phase circle centered at the maximizing point, varying with $p$. Then
$$
 v_1=\operatorname{sign}(x)\sqrt{1-g},\qquad
 v_2=\sqrt g\,\operatorname{sign}(\sin\phi)\sqrt{1-\cos\phi}
$$
are smooth semialgebraic local coordinates near the maximum. Each signed square root removes a nondegenerate quadratic zero in the indicated variable, with nonzero derivative there. Thus $1-h=v_1^2+v_2^2$. Compactness and uniqueness exclude all other preimages over a sufficiently small boundary chart. We can use two disjoint such charts on the top wall of each shell.

## Counting the holes and checking connectivity

Join $k-1$ shells in a chain, always using their top walls. Each shell is a ball with one internal ball removed. Gluing the outer balls in a chain along boundary disks gives a ball, retaining all $k-1$ inner holes. These identifications can be made semialgebraically by flattening the cut graphs vertically and matching the disks to hemispheres of ball boundaries by radial coordinates. The inner balls have disjoint collars, so the [argument for moving the holes](many_shells.md#branching-the-target-and-pulling-back) identifies the result with $P_k$.

The source is a standard four-sphere. Here is an explicit safeguard in dimension four. In a stereographic chart the removed balls are small sublevels of $|u|^2+1-h$ with positive definite Hessian at the unique minimum. Take them inside disjoint convex neighborhoods where this remains true. Straighten each to a round ball by linear interpolation along rays from the minimum, fixing a larger surrounding round sphere. All ray intersections vary continuously and semialgebraically. A sphere with one round ball removed is a closed ball and with two removed is a cylinder, as seen by inversion and radial coordinates. The chain therefore consists of cylinders capped by two balls. Any boundary identifications can be absorbed into the cylinders and extended radially into the last ball. For one shell the original sphere already suffices. This uses no four-dimensional recognition conjecture.

**Walls.** In one shell either wall preimage is identified, by the unique phase $\phi=0$ or $\pi$, with
$$
 \Omega=\{(z,w)\in S^3:A\ge c(p)^2\}.
$$
At constant $c_0$, projection to $(r,B)=(\operatorname{Re}z,\operatorname{Re}w)$ gives the convex region
$$
 r^2+B^2\le1,\qquad B\ge 2c_0^2-\sqrt{1-r^2}.
$$
Each fiber is a circle or point, with the continuous choice $(\operatorname{Im}z,\operatorname{Im}w)=(\sqrt{1-r^2-B^2},0)$. This proves path connectivity. Raising $c$ retracts this set onto $\Omega$. On each of the two arcs over $U$ clip the level from below to $c(p)^2$. The minimum was already excluded, the choices agree at the maximum, and nothing changes outside the support. On top, each cap deletes an ordinary open disk in a manifold patch of that preimage. Paths can be rerouted along its circle between first entry and last exit. Matching the resulting rims connects the entire outer wall preimage. Each bottom wall retains its own connected preimage.

**Interior.** Within each cut shell a pose away from walls and seams can reduce $|h|$ monotonically to zero by rotating the common phase of $X$. This avoids all top cuts, taken at positive heights. At zero height with $A>0$ the two imaginary choices of $\phi$ each run over the path connected open set $A>0$ in $S^3$. Indeed its complement is the semicircle $\operatorname{Im}z=\operatorname{Im}w=0$, $\operatorname{Re}w\le0$, which paths can avoid by general position. The two signs communicate by phase rotation at $0<A<c_0^2/4$, where $|h|<1/2$ throughout. Take every cut above $1/2$. A zero-amplitude pose can first move slightly to $X_1\ne0$ with height close to zero. Finally each seam away from its rim joins the two interiors by lifting a short transverse segment in its chart. These are exactly the extra poses over interior readings. This proves the claimed connectivity.

## What every wall forces

Let $k\ge2$. For a continuous surjection $f:X\to P_k$ from a compact manifold, call a boundary reading exceptional if restriction to the preimage of its wall fails to be a local homeomorphism at some pose over that reading. If $r$ walls have no exceptions, then
$$
 b_2(X)\ge\min(r,k-1).
$$
Indeed these are proper local homeomorphisms, hence finite coverings. Each admits a section because a sphere is simply connected. The classes of the corresponding spheres in $H_2(P_k;\mathbb Q)$ therefore lie in the image from $X$. The sole relation on all $k$ oriented boundary classes is their sum, by the boundary map on the relative fundamental class and exactness of the pair sequence.

In particular **every wall has an exceptional reading** for $X=S^m$, $m\ge3$. A definite fold everywhere over that wall would make the boundary restriction a local homeomorphism. No smooth map from this sphere into $\mathbb R^3$ with image the round punctured ball and only ordinary fold singularities can work, even permitting indefinite interior folds. Both regular points and indefinite folds have locally open image in $\mathbb R^3$, so all poses above the boundary would have to be definite folds.

There is a stronger test for semialgebraic maps from compact semialgebraic sources. If the boundary restriction is a local homeomorphism except over finitely many readings on one wall, and each of those exceptional fibers has vanishing rational first homology, that wall's class still comes from $X$.

To see this, take mutually disjoint small disks about the exceptions in the wall. In the wall preimage each exceptional fiber has a neighborhood retracting by deformation to it and mapping inside the corresponding disk. Indeed triangulate compatibly and use small open stars after subdivision. By compactness the inverse image of a sufficiently small concentric closed disk lies in this neighborhood. Over the sphere with the interiors of the **smaller** disks removed take a connected sheet of the covering, meaning one whole connected component, possibly of degree greater than one. Orient it by projection. Each boundary circle now bounds a rational two-chain in the indicated neighborhood. Cap them to obtain a cycle mapping to a positive multiple of the wall class, as seen by local degree at a point outside the larger disks. Consequently for a sphere source each wall either has infinitely many exceptional readings or has an exceptional fiber with nonzero rational first homology.

## Relation to earlier results

[Saeki, Lemma 5.4, pp. 278–279](https://www.sciencedirect.com/science/article/pii/016686419390116U/pdf#page=15) already glues inverse image balls over disks in the Stein spaces of special generic maps. These smooth maps have only definite fold singularities. His Proposition 4.1 and Remark 4.4 give strong restrictions for sphere sources. Here one local definite fold chart suffices for each join. Elsewhere we use the two phase controls, and the seam argument preserves lifts even for arbitrarily many instantaneous reversals. The wall obstruction explains why the stronger global smooth hypothesis cannot cover this construction.

[Walsh’s thesis abstract](https://orb.binghamton.edu/dissertation_and_theses/214/) gives homotopies to open maps for broad classes of manifolds and to light open maps under a target dimension hypothesis. For example, the fundamental group test for an open map allows a simply connected punctured three-sphere as the target. The construction here needs semialgebraic coordinates and path lifts from every starting point despite positive-dimensional fibers. The [finite-fiber path argument](cone_fold.md#building-the-cone-device) does not cover those fibers.

These are mathematical constructions and obstructions. They have no independent Lean verification, physical test or claim of historical priority here.
