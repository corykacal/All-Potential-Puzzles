# How many continuous families can one mechanism follow?

Prescribing both ends of a hand motion is stronger when the whole experiment varies. Can one lift all the motions together, continuously in a parameter, keeping the same clock and both hidden endpoint poses?

**A boundary costs one extra source dimension for each additional parameter dimension.** In the [section theorem](section_links.md) let the target have dimension $d$ and a boundary ridge. For simultaneous lifting over every compact metric parameter space of covering dimension at most $q$, the least dimension of a boundaryless pose manifold is
$$d+q+1,\qquad q=0,1,2,\ldots.$$
The upper bound permits both hidden endpoint families and an existing choice of lifts on any closed subset of the parameters. The lower bound already applies when only the initial poses are prescribed. No finite-dimensional device serves all parameter dimensions at a boundary.

**Without a boundary ridge the answer is different.** Dimension $d$ suffices in the abstract model. A single loose polyhedral device even admits a continuous choice of lifts as a function of the two poses and the whole visible path. Every lift deforms continuously to that choice at unchanged visible history and unchanged endpoints. This gives a homotopy equivalence of solution spaces under arbitrary restrictions on the prescribed histories and endpoints.

## Scope

Let $K$ satisfy the [section theorem's link conditions](section_links.md#the-section-theorem). Use its PL four-sphere assumption for the positive constructions. In particular the conclusions are unconditional through dimension four. A boundary ridge is a nonempty codimension-one face in just one facet. Use a second-countable pose manifold without boundary and a continuous surjective decoder semialgebraic in open Euclidean charts. A continuous section is required for the classification. The dimension lower bound at a boundary does not need one.

Take a compact metric space $A$, a continuous family $\gamma:A\times[0,1]\to |K|$, and continuous initial and final pose maps with the prescribed readings. A lift must be continuous on that same product. In the relative version, agree with a given lift on $A_0\times[0,1]$ for closed $A_0\subset A$. All data must agree where they meet. No semialgebraicity of the requested family is assumed. Covering dimension counts a convergent sequence with its limit as zero-dimensional. This quantifier matters to the lower bound.

Physically use a connected enclosure and the strictly collision-free component of setup for finitely many loose rigid bodies. The decoder may depend on the complete pose. All simultaneous continuous motions are permitted. There are no waits added to the history and no hidden travel limit. Reversal resets the mechanism. These are upper bounds for mathematical mechanisms, without a claim of fabrication, force control, or a visible mechanical display.

## The obstruction at a boundary ridge

Let the source have dimension $n$. A small neighborhood in the relative interior of a boundary ridge is the flat side of a half-space chart of the target. In a source ball over that chart write $F$ for the inverse image of the flat side. Departure from every pose implies $F$ has empty interior. We can find such a ball with $\dim F\ge d-1$. Otherwise the images of its analogues in a countable chart cover of the preimage could not cover the open ridge patch, by [semialgebraic dimension](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=57) and the Baire theorem. Indeed the lower-dimensional images have nowhere dense closures there.

Choose a regular point on a top-dimensional smooth piece of this relatively closed semialgebraic set, avoiding the frontiers of other pieces. In a smaller coordinate chart about it we have
$$ F=\{(x,y):y=0\},\qquad y\in\mathbb R^c,\qquad 1\le c\le n-d+1.$$
Use zero for the chosen point and make the visible chart a convex half-ball. The following family needs at most $c-1$ parameter dimensions.

Take a sequence of disjoint copies of $S^{c-1}$ converging to a single added point, for instance spheres of radii $2^{-j}$ around the origin in $\mathbb R^c$ together with zero. Start the $j$th sphere at poses $(0,\delta_j u)$, $u\in S^{c-1}$, with positive $\delta_j\to0$ small enough for the chart. Start the limit parameter at the chosen point. This compact space has dimension at most $c-1$ because one member of any open cover contains the tail, and the remaining finitely many spheres are open and closed pieces. From each initial reading take the straight visible path to a common interior point. All times after zero are off the flat side.

Suppose a simultaneous lift exists. On some short interval $[0,t_*]$, $t_*>0$, the whole tail stays inside the chosen source chart by continuity at the limit parameter and time zero. For each sphere in this tail, the normal vector $y$ is never zero throughout the interval. Its normalization gives a homotopy starting at the identity of $S^{c-1}$. Yet at time $t_*$ the tail converges uniformly to the lift at the limit parameter, which has nonzero normal vector. Hence the normalized image of each sufficiently late sphere lies in one open hemisphere. This contradicts the noncontractibility of the identity, also for $S^0$.

If the device works on every parameter space of dimension at most $q$, necessarily $q<c-1\le n-d$. This proves the bound. It explains why even the requirement for zero-dimensional families can cost more than lifting isolated paths from their initial poses. We make no such inference here for a test restricted to finite parameter complexes.

## Sphere directions give the matching extension

Put $k=q+1$ and use the [collapsing sphere construction](section_links.md#a-sphere-over-every-point-except-the-boundary)
$$ E_k(K)=\{(x,z):x\in |K|,\ \|z\|_\infty=g_K(x)\}. $$
The profile $g_K$ vanishes exactly on the boundary subcomplex $D$. Projection has a section given by a fixed direction.

The argument there for the small circle works for **every** $k\ge1$. For a boundary link $L$ of dimension $l>0$ the large-sphere calculation gives the integral homology of $S^l$ for $L/D_L$. Collapsing the contractible section gives $E_k(L)\simeq\Sigma^k(L/D_L)$. It is simply connected and has the homology of $S^{l+k}$. Induct on $l$ using the local cone model, starting with the point link giving $S^k$. This makes the lifted link a closed PL manifold. When $l+k=4$ we have $l\le3$, so $L$ is a PL ball by the low-dimensional argument there. The replacement of the profile by the cube height and the resulting convex polytope proof work for these $k$ as well. In all other dimensions PL sphere recognition applies. This proves that $E_k(K)$ is a closed PL manifold of dimension $d+k$. The separate hypothesis on **interior** four-dimensional links remains in force.

For the given family take the open set
$$ U=\{(a,t):\gamma(a,t)\notin D\}\subseteq A\times[0,1]. $$
On the relatively closed part of $U$ where lifts are prescribed, divide their last coordinates by $g_K(\gamma(a,t))$. This gives a continuous map into the cubical $k$-sphere. It extends over $U$. Multiply by $g_K(\gamma)$ to obtain the lift coordinate there, and set it to zero elsewhere. Its norm tends to zero at every missing point. Thus the final lift is continuous, including at any accumulation of boundary visits.

Here are details of the extension step. The standard results are [the product dimension formula for an interval](https://projecteuclid.org/journals/proceedings-of-the-japan-academy/volume-45/issue-8/On-the-dimension-of-the-product-of-a-countably-paracompact/10.3792/pja/1195520627.pdf#page=1) and [the sphere characterization of covering dimension](https://msp.org/agt/2005/5-4/agt-v5-n4-p20-s.pdf#page=1). The compact product has dimension at most $k$. Exhaust its open subset $U$ by compact sets at distance at least $1/j$ from the complement, using the whole space if the complement is empty. Each has dimension at most $k$. Extend over one such compact set at a time, prescribing both the original data there and the extension on the preceding compact set. These are compatible closed requirements. Their union gives a continuous map since every point eventually lies in the relative interior of an exhaustion set.

For example an interval target needs an abstract source of dimension $q+2$. Take two cones on a cubical $(q+1)$-sphere joined along that sphere, with the axial coordinate as reading. For $q=0$ it is a two-sphere. At $q=1$ it is a three-sphere. This dimension counts a source manifold, distinct from the number of moving parts.

## One continuous choice for a closed PL target

Let $M$ be any closed connected PL manifold. This covers $K$ without boundary ridges under the stated hypotheses. It also covers the intermediate manifold $E_k(K)$ in the preceding construction. In the abstract problem the identity on $M$ suffices, and semialgebraic dimension gives the obvious lower bound $\dim M$. For physical poses we need a more careful argument.

Use the [colored chart controls](collar_lift.md#local-controls-on-an-existing-retraction) for the closed case. Write $Z$ for the physical pose component and $D:Z\to M$ for its decoder, with section $i$ and deformation $G_s$ to the section satisfying $DG_s=D$. The same letter $D$ previously denoted the boundary subcomplex, which plays no role in the next three sections. We first construct a continuous correction
$$ S(z,w)\in Z,\qquad DS(z,w)=w,\qquad S(z,Dz)=z $$
on an open neighborhood of the graph $w=Dz$. A choice of the first active chart for each separate lift need not vary continuously. Instead split a short visible path into successive lengths depending continuously on how far inside each chart its starting data sit.

Write $z=(x,A)$, ignoring unused cube coordinates and keeping them unchanged. The visible point is $y=P_A(p)$, where $p=r(x)$ is the original reading and $P_A$ applies the colors successively. A color in a chart acts by $\xi\mapsto \xi+\rho(\xi)a$ with $\rho(\xi)=1-\|\xi\|_\infty$ on its closed cube and $a$ the parameter of the color in its open box. Outside those open stars it acts as the identity. All maps have continuously varying inverses.

For each color $j$ evaluate the original transformations up to **just before** $j$ at $p$. Call the value of $\rho$ there $b_j$, using zero off its open stars. These numbers are continuous. Their maximum $b$ is positive, since the first color whose open stars contain $p$ meets it unchanged. Set the lengths of consecutive time intervals to
$$
\ell_j=\frac{\max(0,b_j-b/2)}{\sum_h\max(0,b_h-b/2)}.
$$
Take a continuous short path from $y$ to a nearby $w$ which is constant if $w=y$. For example in simplex coordinates join each endpoint by a straight segment to the normalized coordinatewise minimum. For sufficiently close pairs the minimum has positive sum and each segment stays in the simplex of its endpoint.

Visit the colors in order. When $\ell_j=0$ make no change. Otherwise compute the current chart input using the already corrected earlier colors. Undo the unchanged later colors at the desired visible point at the end of interval $j$. In chart coordinates let these two points be $\xi,\xi'$. Replace the parameter of color $j$ by
$$a'_j=(\xi'-\xi)/\rho(\xi).$$
This gives the desired visible point after the entire composition. At the start of this interval the old parameter already gave the previous visible point. After the last interval the result is $w$.

These operations are continuous near every pair $(z,Dz)$. At such a pair no parameter changes. A color with $b_j<b/2$ stays inactive locally. For all remaining colors the original input and output lie strictly inside the same chart and the parameter lies in its open box. By induction and shrinking the neighborhood, the corrected inputs and the inverse images used in the formula stay in that chart, with positive denominator and allowable parameter. When an interval shrinks to zero its endpoints coincide in the limit, so the formula returns the unchanged parameter there. This proves continuity also at changing active sets. Only finitely many colors occur. The construction is a single rule on the union of these neighborhoods and proves the assertion about $S$.

## Lifting with a prescribed clock, continuously in all data

The next argument uses only the correction $S$ on an open domain $O$, the deformation $G_s$ and the section. Give paths the uniform topology. Write
$$
\mathcal B=\{(z_0,\gamma,z_1):Dz_j=\gamma(j),\ j=0,1\},\qquad
P(\eta)=(\eta(0),D\eta,\eta(1)).
$$
There is a continuous right inverse $\Phi$ of $P$, and $\Phi P$ is homotopic to the identity **over $\mathcal B$**. In the usual [continuous path lifting terminology](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf#page=144), taking the final pose on the section already gives the homotopy lifting property. We also control both endpoints and every intermediate reading throughout the deformation.

Choose $0<\delta\le1/8$ continuously from the data in $\mathcal B$, small enough for the following formulas. Starting at the left endpoint, put
$$
\Phi_\delta(t)=
\begin{cases}
 S(G_{t/\delta}(z_0),\gamma(t)), &0\le t\le\delta,\\
 S(i(\gamma(2(t-\delta))),\gamma(t)), &\delta\le t\le2\delta.
\end{cases}
$$
Use the reversed formula at the right endpoint. Elsewhere take $i(\gamma(t))$. At the two joins use $G_1=iD$ and $S(z,Dz)=z$. In particular the visible clock has never been changed.

For the continuous width choice, require $(G_s z_0,\gamma(t))$ and $(i(\gamma(u)),\gamma(t))$ in $O$ for all $s\in[0,1]$ and $0\le u,t\le2\delta$, with the mirrored requirements at the right end. These hold at width zero. The feasible data-width pairs form a relatively open set by compactness, using $u,t$ rescaled from a fixed square. In any product metric using the maximum of the data distance and the width difference, take half the distance from the data at width zero to the closed failure set and cap at $1/8$. Use $1/8$ if there are no failures. This is positive and continuous, and every smaller positive width works. Call the resulting lift $\Phi$.

**Deforming an existing lift.** For each $\eta$ with data $P\eta$ choose a possibly smaller continuous width $\delta'$ by the same argument, also requiring $(G_s\eta(u),\gamma(t))\in O$ on the two end squares. On $[0,2\delta']$ put
$$
h_s(t)=(1-s)t+2s\max(0,t-\delta'),\qquad
\lambda_s(t)=s\min(1,t/\delta').
$$
At the right end reflect the time argument and resulting time, using the same contraction amount at equal distance from the end. In the middle use $h_s(t)=t$ and $\lambda_s(t)=s$. The required homotopy is
$$
\eta_s(t)=S\big(G_{\lambda_s(t)}\eta(h_s(t)),\gamma(t)\big).
$$
At $s=0$ it returns $\eta$. At $s=1$ it is $\Phi_{\delta'}$ since the hidden time argument is zero on the initial interval and $2(t-\delta')$ on the transition interval, where $G_1=iD$. Finally interpolate the width from $\delta'$ to $\delta$ in $\Phi$. The formulas are jointly continuous with positive widths and agree on the seams. Compactness of the time interval gives continuity into path space.

Thus even an arbitrary subspace of allowed endpoint and visible path triples has the homotopy type of its full space of physical solutions. Each individual lift space is contractible. In particular this statement does not require stability under pauses, rounding or finite sampling of the visible clock.

## Extending a known physical solution and counting bodies

For a closed PL target the same device extends specified physical lifts over any closed parameter subset $A_0$. Indeed the data on $A_0\times[0,1]$ together with the two endpoint families give a pose map on a closed subset of $A\times[0,1]$. It extends to a neighborhood since the physical component is a manifold. Concretely extend its translation coordinates and rotation matrix entries by Tietze's theorem, then orthonormalize near the original rotations and restrict to the open set still in the component. Use the fixed small coordinate chart on each auxiliary cube. Where the resulting pose map $z(a,t)$ is sufficiently close to the required reading, replace it by
$$ S(z(a,t),\gamma(a,t)). $$
This works on an open neighborhood of the prescribed data and leaves them fixed. Compactness in time gives a lift on $V\times[0,1]$ for some open $V$ around $A_0$. On $V$ deform this lift toward $\Phi$ by the preceding homotopy, using a continuous parameter equal to zero on $A_0$ and one outside a smaller open neighborhood whose closure lies in $V$. Elsewhere use $\Phi$ itself. The definitions glue and respect all specified values.

For a target with boundary ridges first compose the prescribed physical data with the decoder to $E_{q+1}(K)$. Extend the resulting sphere directions by the earlier argument. Now the family into that closed manifold has exactly the prescribed intermediate readings. Apply the relative physical lift just proved. Sections compose as well. The intermediate sphere can retain hidden winding, so the assertion of contractible lift spaces for closed PL targets is not being made for this composite.

Let $m=d$ in the closed case and $m=d+q+1$ with a boundary ridge. For $m\ge2$ the [loose base and six controls per cube](collar_lift.md#six-real-controls-from-a-loose-cube) use at most
$$3m-1+\left\lceil m(m+1)/6\right\rceil$$
moving polyhedra in one connected enclosure on the strict setup component. For $m=2$ the bound improves to five with the four-mover base. To see why the required identity $DG_s=D$ still holds, first collapse to the zero-trim tests at constant corrected pose, then shrink the attached intervals to their roots. The final interval-collapse reading is fixed during both steps. Apply the chart controls to this retraction. For a circle use the [two-mover graph base](../universal/loose_path.md#two-movers-for-a-command-graph) with a single loop and one cube for two chart coordinates. Its two star colors have interval charts. A simpler nonpolyhedral alternative is the [annular chamber](departure.md#one-ball-for-each-positive-case) with open interval factors and ordinary linear interpolation of hidden coordinates. For a point take the identity on a point.

As a lower bound for calibrated rigid parts with an open pose component, $N$ movers give at most $6N$ dimensions. Thus a boundary ridge and the compact family requirement imply $6N\ge d+q+1$. Sharpness was proved for abstract source dimension. The minimum number of loose bodies remains open. The arguments supply neither an online rule using only visible history nor a measured tolerance or physical trial.

## Which hidden motions survive when the path is fixed?

The homotopy over the data space also gives an exact computation for this boundary construction. Fix one visible path $\gamma$ and any two compatible physical poses. The physical lift space is homotopy equivalent to the lift space in $E_k(K)$ with the corresponding two intermediate endpoints. Indeed apply the closed-target result to the subspace of triples having those physical endpoints and any intermediate path projecting to $\gamma$.

Let $U$ be the times outside the boundary subcomplex. If $U=[0,1]$ the answer is the based loop space $\Omega S^k$ up to homotopy. The two directions may differ, but concatenating a fixed return arc and using its reverse gives homotopy inverses by cancellation. Otherwise the answer is
$$ \prod_{J} S^k ,$$
where $J$ runs over components of $U$ that contain neither clock endpoint. This includes the empty product and countably infinite products with the product topology.

To check the topology, the intermediate lifts are exactly continuous choices of unit direction on $U$, fixed where endpoint values are supplied. Give directions the compact-open topology. Division by the profile is continuous on each compact subset of $U$ where the profile has a positive minimum. Conversely, uniform control of directions where the profile is at least $\epsilon$ controls the lift there, with error at most $2\epsilon$ everywhere else. This proves a homeomorphism even for infinitely many visits to the boundary. The open subspace $U$ is a disjoint union of intervals, and each compact subset meets just finitely many of them. Thus the mapping space is a product. On an interval contract the time argument to a chosen point, using the fixed endpoint if there is one. This leaves a sphere for no endpoint condition and a point for one endpoint condition.

For example, a motion in an interval starting and finishing at its left end with infinitely many successively smaller positive excursions can have a lift space of type $\prod_{j\ge1} S^{q+1}$. A constant interior reading instead has lift space of type $\Omega S^{q+1}$. At $q=0$ its components are indexed by an integer. For $q\ge1$ its first nonzero homotopy group is $\mathbb Z$ in degree $q$. The clock and the endpoint poses in each example are fixed throughout.
