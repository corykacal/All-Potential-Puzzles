# One planar parameter tests all four-dimensional links

Attach a circle at each point $s_n=2^{-n}$, $n\ge1$, of a horizontal unit interval. Give it radius $s_n/8$ and put it above the interval, tangent at $s_n$. Call this fixed space $A$. It is compact, path connected and locally connected. Its covering dimension is one. Indeed the interval gives the lower bound. In any open cover one set contains a neighborhood of zero including the whole tail. Collapse a sufficiently short initial stem segment and its attached circles to one point. The remaining finite graph admits a refinement of order at most two that pulls back to refine the original cover, using the given set near the collapsed point.

Let $K$ be a finite connected four-dimensional simplicial complex. Use the [exit model](exit_links.md) with a continuous surjection $D:X\to |K|$ semialgebraic in Euclidean charts of a second-countable manifold without boundary. Request continuous readings on $A\times[0,1]$ and any compatible continuous starting poses on $A$. A solution lifts the entire family continuously with the original clock. Final poses are free. Reversal resets any chosen motion. Hidden travel is unpriced.

**The following are equivalent as existence tests.**

1. Some device solves every such request on this single $A$.
2. $K$ satisfies the [section link test](section_links.md#the-section-theorem), equivalently here it is a PL manifold, allowing boundary.
3. Some device has a continuous section and solves all compact metric parameter families of dimension at most one, even with both hidden endpoint maps prescribed and a given compatible lift on any closed subset of the parameters.

The winning device in 1 need not be the one in 3. These statements also agree with existence under the loose polyhedral rules of [the individual path theorem](bridge_atlas.md). The minimum **abstract** dimension for either request is four without boundary and six with boundary. This gives a distinction between individual plays and continuous sweeps even when both requests are allowed six dimensions.

## Why the circles must shrink

Condition 1 gives individual departure by constant parameter data. Apply the [exit bounds](exit_links.md#the-dimension-of-an-exit-fiber). Thus purity, the ridge condition and connectivity of higher links hold. Fix a point in the relative interior of a face of codimension $c\ge3$. In a source coordinate ball $B$ above its local product chart write $F$ for the inverse image in $B$ of the open face. Take the ball around a pose $x$ reading the chosen point. The complement $B\setminus F$ is $(c-2)$-connected and has the continuous direction map to the link $L$ given by normalizing the transverse barycentric coordinates. Hold tangential coordinates fixed throughout the requests and scale the radial coordinate $[0,1]$ into the chart.

Every loop of directions contracts. Indeed $A$ retracts to any one attached circle, by sending everything else to its attachment point. From the constant pose $x$ depart radially in the given loop of directions. At any sufficiently small positive time the lifted circle lies in $B\setminus F$ by compactness. Contract there and project. One can also return radially to the face to prescribe the final pose $x$.

For $c=4$ we need the second homotopy group too. Represent any class by
$$
 \alpha:S^1\times[0,1]\longrightarrow L
$$
equal to a single direction $p$ on both end circles and on the meridian $\{*\}\times[0,1]$. This is the usual square with its entire boundary collapsed. Capping the cylinder at both ends by constants gives the same class up to orientation, since collapsing the caps and their connecting arc has degree one up to sign.

Choose a continuous lift of the radial $p$-segment from $x$. At stem point $s$ prescribe its pose at radius $s$, and prescribe that same pose throughout the circle attached there. The stem requests direction $p$ and radius $\max(s,t)$ at time $t$. On the circle at $s=s_n$ request
$$
 \begin{cases}
 (s,\alpha(u,t/s)),&0\le t\le s,\\
 (t,p),&s\le t\le1 .
 \end{cases}
$$
Here $u=*$ is the attachment. Both formulas agree there with the stem and agree with each other at $t=s$. At the limiting stem point zero, the paths agree exactly for $t\ge s$ and their remaining parts lie within radius $s$ of the vertex of the transverse cone. Thus all data are continuous. Every final reading also agrees, so a test requiring both endpoints can prescribe a common final pose.

In any lifted family, by continuity at $(0,0)$ some fixed short time interval $[0,\tau]$ and the whole sufficiently late tail lie in $B$. At time $\tau>0$ the limit pose lies off $F$. Take a tiny convex coordinate ball about it in $B\setminus F$ whose directions lie in a contractible neighborhood of $p$ in the finite link. All sufficiently late circles at time $\tau$ lie in this ball. Choose one with $s<\tau$. Its lifted cylinder up to $\tau$ avoids $F$. Cap its initial circle by the prescribed constant and its final circle inside the tiny ball. The projected final cap is homotopic rel boundary to the constant cap since its boundary direction is $p$. Thus the resulting sphere projects to the class of $\alpha$. But the sphere contracts in $B\setminus F$. This proves the claim. In particular no assumption on simple connectivity of $L$, or on the topology of a direction fiber, entered the cap argument.

This proves $1\Rightarrow2$. In dimension four the links of codimensions two and three are circles or intervals and spheres or disks respectively. A vertex link is consequently a compact PL three-manifold, and it is 2-connected. If closed it is a three-sphere. Otherwise duality gives one spherical boundary and capping it gives a simply connected closed three-manifold. The three-dimensional Poincaré and PL Schoenflies theorems give a ball after uncapping, as in the [shell classification](many_shells.md#classification-and-sharpness). Conversely manifold links pass the test. There is no PL four-sphere assumption in this dimension.

## Sharp dimension and the general obstruction

The [compact family construction](section_extension.md#sphere-directions-give-the-matching-extension) gives $2\Rightarrow3$. Restriction to $A$ with final poses chosen by the section gives $3\Rightarrow1$. The intermediate closed PL manifold has dimension four without boundary or six with boundary. Its [physical lift](surface_min.md#higher-dimensions-and-limits) uses at most eleven or seventeen loose movers respectively. These are upper bounds under calibrated semialgebraic observation on the open component of setup. Contact is forbidden. There is no minimum clearance guarantee or physical trial.

Four source dimensions are necessary by semialgebraic dimension and a countable chart cover. At a boundary ridge, if the dimension were at most five, the [regular point argument](section_extension.md#the-obstruction-at-a-boundary-ridge) gives a pose chart with inverse image of the flat side given by $y=0$, where $y$ has one or two coordinates. Center at zero. In two coordinates prescribe initial normal vectors $\delta s_n u$ on the attached circles, $u\in S^1$, using the same unit vector at each attachment. Interpolate on the stem to zero at its limit. In one coordinate alternate signs at the attachments with magnitudes $\delta s_n$, extend constantly on each circle and linearly on each intervening stem segment. Keep all other pose coordinates zero, choose $\delta$ small and extend constantly on the last stem segment toward one. Interpolate every initial reading to a common interior point of the convex half-chart. At positive times the normal vector cannot vanish while in the chart. For a fixed small positive time, the normalized tail is near one direction by continuity, contradicting preservation of the circle degree or of the two signs. This lower bound also needs only prescribed starts.

More generally compact metric parameters of dimension at most $q$ force every codimension $c\ge2$ link to be $\min(q+1,c-2)$-connected. For each $0\le i\le q$ with $i+1\le c-2$ use disjoint copies of $S^i$ tending to one added point. Omit the stem, keep its limit request and use the cylinder formula for an arbitrary map from the suspension of $S^i$. The two poles can have distinct directions. Start along the first and continue along the second. The same cap proof applies, including two points for $i=0$. This compact space has dimension at most $i$ by putting the entire tail in one cover element. Thus $q\ge d-3$ recovers the necessary section conditions in dimension $d$. Sufficiency in higher dimensions retains the stated PL hypotheses of the section theorem.

This is a covering homotopy requirement with prescribed starts. [Dranishnikov's survey, p. 72](https://doi.org/10.1070/RM1984v039n05ABEH004088) discusses its relation to dimension-restricted extension of partial lifts. The argument here uses only cylinders and the local complement bound. It does not settle the corresponding test with only finite graphs as parameters.

## A shell that passes individual play and fails this test

Take the cone on $S^2\times[0,1]$. The [both-end cone theorem](bridge_tip.md) covers individual paths. Use the middle sphere for $\alpha$. Its degree of absolute value one after projection to $S^2$ contradicts the required nullhomotopy. [The exact checks](../../lab/test_compact_probe.py) compute degree $-1$ in one orientation using an octahedron and check a finite sample of the timing identities. Run `python -B lab/test_compact_probe.py`. They do not verify the compactness argument or the physical construction.
