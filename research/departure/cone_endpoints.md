# Prescribing both ends on a cone without a section

Consider a decoder from a sphere onto a compact connected PL manifold $M$, possibly with boundary. Every requested continuous path must lift on the same clock from **any** initial pose. Assume this first property, and continuous semialgebraic readings. Call the interior and the individual connected components of the boundary the strata.

**Endpoint theorem.** If every stratum is simply connected and its full preimage is path connected, then the cone $CM$ admits exact lifts with **both** endpoint poses prescribed. A boundaryless finite-dimensional pose manifold suffices. No continuous section or uniform rule for choosing lifts is required. Reversal resets each motion. The cost of hidden movement is unrestricted. We assume compact finite triangulations.

For the [spherical shell](shell_lift.md) there is a shorter construction with just **eight** pose dimensions. The [link obstruction](section_links.md) forbids a section at any dimension, and four dimensions fail even for initial poses alone. This leaves the exact minimum for both ends between five and eight.

**Application to arbitrary cavity count.** Write $P_k$ for a three-sphere with the interiors of $k$ disjoint balls removed. For every $k\ge2$ the [cap gluing construction](shell_prior.md#counting-the-holes-and-checking-connectivity) meets both connectivity requirements. Each wall is a two-sphere, and the interior is simply connected by pushing a nullhomotopy in the three-sphere off the ball centers by general position and then out of slightly enlarged balls. Thus the cones on **all** $P_k$ allow arbitrary pairs of endpoint poses. There is no standard setup in the sense of a continuous section with departure for $k\ge2$, since the link has nonzero second homology.

## A suspension with adjustable directions

Here is the main device. Suppose $F:S^a\to M$ lifts every path from any prescribed start. Suppose $C$ is a path connected boundaryless parameter manifold acting by a jointly continuous semialgebraic family of homeomorphisms $P_c$ of $M$, with continuous inverses depending on $c$. It need not be a group. Require that
$$ (x,c)\longmapsto P_c F(x) $$
has lifting with both endpoints prescribed.

Use the suspension $S^{a+1}$ of $S^a$ together with $C$ and an extra circle. Take the free quotient
$$ (u,x,c,z)\sim(-u,x,c,-z),\quad -1\le u\le1, $$
where $x$ is forgotten at each pole and $z$ is on the extra circle. This is a manifold without boundary. Local charts on circle arcs missing their antipodes give semialgebraic decoder charts there. Read cone radius $1-|u|$ and direction $P_c F(x)$, forgetting direction at radius zero.

Choose representatives of both endpoint poses in the upper hemisphere. Join the extra circle coordinates freely. If the radius is everywhere positive, lift the direction by the assumed two-end property. Otherwise first choose an arbitrary path $c(t)$ joining the prescribed controls. On each positive-radius interval lift the inverse-adjusted direction by $F$ alone. Such an interval contains at most one clock endpoint, so one-ended lifting and reversal suffice. Without an endpoint choose a lift over one interior time and proceed both ways on a compact exhaustion. The suspension coordinate controls convergence to the upper pole even at accumulated zero times. The other coordinates already vary continuously. This gives the prescribed endpoints, including at the tip.

When $C$ already has a free semialgebraic involution by homeomorphisms preserving its action, use that involution in place of the extra circle with its antipodal map. The identical proof applies.

## Eight dimensions for a shell

Use the [one-turn shell map](many_shells.md#a-shell-reading-with-one-phase-turn) with $c=1/4$ as the height cutoff. Write its sphere coordinates as $(r,X_1,X_2)$, $R=|X|$ and $Q=X_1/\sqrt R$ at $R>0$, zero at the poles. Its height is
$$ h=\operatorname{Re}Q/\max(c,|Q|). $$
Ignore the vector reading momentarily. **The height alone admits lifts between any two compatible poses.**

First choose an auxiliary real $v\in[-1,1]$ and put
$$ Q=h\max(c,|v|)+ i v\sqrt{1-h^2}. $$
This has modulus at most one and gives height $h$. It covers every compatible $Q$. Outside radius $c$ take $|v|=|Q|$ and the sign of the imaginary part. Inside take $v=\operatorname{Im}Q/\sqrt{1-h^2}$, with zero if the denominator vanishes. Choose representatives of the two endpoint values and interpolate $v$.

Choose $w\in[-1,1]$ and a unit complex $\zeta$ and set
$$
 r=w\sqrt{1-|Q|^4},\quad R=\sqrt{1-r^2},\quad
 X_1=\sqrt R\,Q,\quad X_2=\zeta\sqrt{R(R-|Q|^2)}.
$$
The radicands are nonnegative, and all poses over $Q$ occur, including the poles. Interpolate the endpoint choices of $w$ and join the choices of $\zeta$ along the circle. No continuous choice of representatives across different experiments is required.

Use unit quaternion controls $g\in S^3$ rotating only the vector reading by $p\mapsto g p g^{-1}$ on imaginary unit quaternions. For the raw vector path $p$ just obtained and desired vector path $b$, choose $g$ along time taking $p$ to $b$ with its prescribed ends. Indeed lift both paths through the Hopf map $u\mapsto u i u^{-1}$ to paths $u_p,u_b$ and take $g=u_b z u_p^{-1}$. The required endpoint values of $z$ lie on the circle commuting with $i$, so can be joined. This proves the two-end property of the adjusted direction. The free involution $g\mapsto-g$ preserves the action. The suspension therefore uses $5+3=8$ dimensions.

## Constructing the controls for a general link

We prove the general endpoint theorem. Use a finite string of copies of the [chart controls](collar_lift.md#local-controls-on-an-existing-retraction) on $M$, and one collar adjustment below if needed. All control spaces are open boxes with identity at zero. All their homeomorphisms preserve the strata. We choose the number of copies once for the decoder. A string is applied in order, holding its sphere pose fixed. At any control value there is an additional **local correction** within the stratum. The last block of chart controls permits it by the first active chart argument, including at nonzero values.

Choose one marked point $b$ per stratum. First provide a transport block $V$ reaching any point $p$ of that stratum from $b$. For a compact boundary component finitely many chart moves suffice. Each point can be reached along a path by taking small steps in chart neighborhoods, and a neighborhood of the endpoint can be reached with one extra block. Compactness gives a uniform finite bound. For the interior the same argument reaches a compact core, including a middle slice of each boundary collar. Use a final collar map in PL product coordinates with normal coordinate $t\in[0,1]$ from the boundary. The family
$$ t\mapsto \frac{a t}{a t+(1-a)(1-t)},\qquad 0<a<1 $$
fixes both ends and sends $1/2$ to $a$. It extends by identity beyond the collar. Recenter the parameter at $1/2$. This reaches the entire remaining open collar at bounded block count.

Before $V$, include a string $U$ for connecting poses over $b$. The fiber $F^{-1}(b)$ has finitely many path components by semialgebraicity. Choose a point in each. Join each to one common representative by a path in the preimage of the stratum, which is path connected by hypothesis. Its projection $\lambda(s)$ is a loop at $b$. Contract this loop inside the stratum to $b$, keeping both endpoints based. The contraction $H(s,t)$ can be performed on $\lambda(s)$ by a path $U(s)$ of chart controls with $U(0)=U(1)=0$ and $P_{U(s)}\lambda(s)=b$.

Here are details of the last assertion. For close pairs in the compact image of $H$ there is a continuous choice of a fresh chart block sending one to the other, zero on the diagonal. Use the [continuous correction](section_extension.md#one-continuous-choice-for-a-closed-pl-target) starting with zero parameters. In half charts on the boundary use only tangential coordinates. On the interior the extra normal factor in the displacement is positive, so the very same correction divides the last coordinate by this factor too. Finitely many local neighborhoods of the diagonal suffice because the formula is a single rule, splitting a short path into lengths determined by chart depths. For the straight segments through the normalized coordinatewise minimum there, triangulate the boundary as a full subcomplex. In the interior take the segments short enough to avoid the boundary throughout, possible by compactness of the image inside the stratum. Uniformly subdivide the second argument of $H$ until every successive pair admits this correction for all $s$. Concatenate the blocks. At $s=0,1$ every correction is zero. Take the largest required number over the finitely many chosen connections and pad shorter strings by identities.

**Every adjusted fiber is path connected.** Include one last spare chart block for local corrections. Given any pose above $p$, shrink its controls to zero while lifting the inverse-adjusted path from the given sphere pose by $F$. Next change $V$ from identity to a fixed choice taking $b$ to $p$, again lifting the inverse-adjusted path. All other controls are now zero. We end at a sphere pose above $b$. Move within its component to its representative. The preceding $U$ path and corresponding change of sphere pose then connect it to the common representative, with output still $p$ since the transport acts last. This same destination works from every initial pose in the fiber.

## Keeping the clock while joining two lifts

For any direction path there is a nondegenerate closed interval inside one stratum. Use a small interval about an interior visit, or the fact that a path entirely in the boundary lies in one component. Pick an interior time of this interval. Lift from both ends up to this time, simply keeping the controls of each initial pose fixed and using one-ended lifting for the inverse-adjusted path. Join the two limits by a path in the adjusted fiber.

A local correction is continuous in the pose as well as the nearby desired point of that stratum, and returns the original pose when the reading agrees. This follows from the [chart formula](collar_lift.md#local-controls-on-an-existing-retraction) with any one active chart fixed locally. A single such rule near the full joining path follows by the continuous correction argument above, now starting from the current parameters of the final block. Only that block changes. In boundary half charts leave the last parameter unchanged and solve only the tangential equations. Thus we have a correction on a neighborhood of the graph over this compact joining path.

On a sufficiently short time window around the chosen time, traverse first the remaining portion of the left lift, then the fiber join, then the initial portion of the right lift, reparametrized onto consecutive thirds. This preliminary path has the right endpoint poses on the window. Correct its reading at each instant to the original direction path. The correction is defined throughout for sufficiently small windows by compactness of the join and continuity at either end. It does nothing at the two window endpoints. Glue back the unchanged paths outside. This proves the required two-end property of the adjusted link decoder and completes the proof by suspension.

The number of added chart blocks here is existential. The theorem makes no uniform size claim over different links and no claim of a continuous policy as a function of both endpoints. The mathematical motion model has not been physically tested.

## Quotients when the universal link cover has at most one cavity

If a finite group $G$ acts on a compact link $M$ with arbitrary-start lifting to $M$ from its orbit space, and if $S^a\to M$ already has both-end lifting and a compatible semialgebraic $G$-action, then $C(M/G)$ permits both-end lifting. Assume all actions are by semialgebraic homeomorphisms.

Use the suspension and circle quotient above with trivial controls, times a unitary group $U(|G|)$, then quotient diagonally by $G$ acting on the sphere directions and on the unitary group by left multiplication by permutation matrices. It acts trivially on the circle. The unitary group is connected, and the combined action with the sign involution is free, giving local decoder charts. On any interval of positive radius lift orbit directions to $M$. At a specified initial point use the chosen representative. If both ends are present change the final representative by a group element putting its direction over exactly the reached point of $M$. The two prescribed sphere directions can now be used. If just the finish is prescribed work in reverse, and without endpoints use an interior time. Join unitary coordinates freely with the chosen ends. As before the tip forgets the sphere coordinate.

This covers the [classification](many_shells.md#classification-and-sharpness) when $k\le1$. Use the universal cover of the regular part with sphere ends filled. The universal cover agrees there with the cover before filling since puncturing at points in dimension three leaves the fundamental group unchanged. Its finite deck group acts on the completed $P_k$ by extending the lifted triangulated end maps to cone points. Projecting down has path lifting as in that classification. For $k=0$ take the identity sphere as direction map. For $k=1$ represent the ball as the unit ball in $\mathbb R^3$ and use $S^4\subset\mathbb R^3\times\mathbb R^2$ projecting to the first three coordinates. The circle factor shrinks to zero at the boundary. Interpolate circle directions for both ends, choosing either freely at a collapsed endpoint. Each deck transformation lifts by preserving this direction and rescaling the last two coordinates to fit the transformed base. These formulas extend continuously where the circle collapses and respect multiplication.

This quotient argument alone does not handle general deck groups permuting two or more cavities. Equivariance of the sphere construction is an additional hypothesis.
