# Can a player take every exit immediately?

Suppose a mechanism reads as a point on a graph. Stop it at a three-way fork. Can the player always choose any of the three branches and move the reading immediately, however the hidden parts happen to sit?

**The answer depends on whether a pause is allowed.** Under the assumptions below, a fork rules out immediate departure from every pose. Yet every finite connected graph, even one with many forks, admits every continuation from every pose after a stationary interval in the reading. The paused result also works for finite two-dimensional complexes, with four loose moving polyhedra. The size of the pause can be arbitrarily small when speed is unpriced.

## Exact time on a finite graph

Take a finite connected graph as a topological space, counting both ends of a loop toward valence. A physical state is a pose in an open region of a finite-dimensional manifold. For example take one connected component of strictly collision-free placements of rigid parts in a stationary enclosure. Use continuous motions, arbitrary simultaneous moves, no speed or acceleration limit, and reversal for reset.

A continuous surjection $r$ reads the visible state. Assume its fibers over branch vertices are semialgebraic in local pose charts. This includes semialgebraic decoders. An exact lift of a continuous target path $\gamma$ on $[0,1]$ is a physical path $\eta$ with $r\eta(t)=\gamma(t)$ at every time. We ask for existence separately for each input, allowing the player to know the full starting pose.

**Theorem.** The following three properties of a finite connected graph are equivalent.

1. Some such mechanism permits every visible path from every prescribed physical start over its first point, in exact time.
2. Some such mechanism permits the same with **both** physical endpoints freely prescribed over the corresponding visible endpoints.
3. The maximum valence is at most two.

A single loose unmarked ball suffices for the positive cases. A prescribed score or goal depending on the timed reading is unchanged. The theorem asks for no continuous choice of lifts as hidden endpoints vary. It says nothing about motor effort or whether a player can find the lift from the reading alone.

## The local obstruction

Suppose the reading is a vertex with at least three incident arms. Take a small open pose ball mapping into an open star of the vertex. Write $F$ for the nonempty vertex fiber in this ball. Starting at **any** point of $F$, lift a path going immediately out on each arm. Every neighborhood of that point must therefore meet the inverse image of every arm.

There is a point of $F$ where, in local coordinates, $F$ is a coordinate plane. This standard regular-point fact only needs a local Boolean combination of finitely many real analytic sign tests. Here is a short proof. On a connected analytic chart, if $F$ has interior, take an interior point. Otherwise the product of all test functions that are not identically zero vanishes on $F$, since off their zero sets the signs are locally constant. The product is analytic and not identically zero. Choose the least derivative order giving a nonzero value anywhere on $F$. It is positive and finite by analyticity. An appropriate derivative one order lower vanishes on $F$ and has nonzero differential at the chosen point. Its zero set locally gives an analytic hypersurface containing $F$. Restrict the original signs to this hypersurface and repeat in smaller dimension, ending at a relative interior point.

In a sufficiently small flattened ball the complement of the plane has at most two connected components. Each component maps into just one arm by continuity. This contradicts the required departures. In particular this proof needs only **one** open ball over the vertex and the departure requirement at all its vertex poses. Contact-supported forks outside an open pose chart need separate analysis.

### In a two-dimensional pose chart no regularity is needed

Here even a wild closed fiber fails. In the open disk, every vertex pose has an access arc into each of three differently colored complementary components, one per arm. Lift a short injective radial segment to obtain such an arc. The lift is itself injective because its projection is. There are at most countably many components since each is open and contains a rational point.

By [Eremenko’s planar accessibility argument](https://mathoverflow.net/questions/499435/reference-request-accessible-points-of-wada-domain-boundaries-in-mathbb-rd), three distinct vertex poses cannot use the same triple of components. Otherwise connect the three poses to a single interior node in each of those components by a tripod. To see this, shorten the three access arcs for one component into disjoint neighborhoods of their three starts. Join their interior ends by finitely many polygonal paths in the component. Truncate each access arc at its first contact with this connected polygonal network. The three truncated arcs are disjoint except for any contacts in the network. Retain a tree in the network joining those contacts and prune to the three starts. The resulting tree with three leaves is a tripod. Doing this in all three components embeds the nonplanar graph $K_{3,3}$ in the disk, a contradiction.

Thus the fiber in the disk is countable. Its complement is path connected, since two remaining points can be joined through a third point avoiding all lines from either endpoint through the countably many excluded points. It cannot map into three different components of the punctured star. This argument uses actual access arcs, a stronger requirement than three regions sharing a boundary.

## One ball for each positive case

The connected possibilities are a point, a circle and an interval, up to subdivision. A constant reading handles the point. For a circle let the ball roll or slide freely inside a sealed cylindrical annulus. Choose the height and radial gap larger than the diameter. Its center ranges over a circle times two open intervals, one for radius and one for height. Read the planar unit direction, interpolate the two other coordinates linearly and follow the prescribed direction. This also gives a deformation to fixed intermediate radius and height preserving the reading.

The interval needs an endpoint construction. A ball loose in a sealed box has an open box of center positions. Normalize the first two coordinates to $(-1,1)$ and send each to the line by $z\mapsto z/(1-|z|)$. Ignore the remaining height. In the resulting plane define
$$
B(u,d)=(u+(2u-1)|d|,\ d\,u(1-u)),\qquad 0\le u\le1,\quad d\in\mathbb R .
$$
Read $u$. This is an algebraic version of folding the two boundary lines of a strip, as in [elliptic coordinates](https://mathworld.wolfram.com/EllipticCylindricalCoordinates.html).

* For $y\ne0$ substitute $d=y/[u(1-u)]$. Then $x=u+|y|(1/(1-u)-1/u)$ increases strictly from minus infinity to plus infinity. Thus $(x,y)$ determines $u,d$ uniquely.
* On the horizontal axis use $u=x,d=0$ between zero and one. For $x<0$ take $u=0, |d|=-x$. For $x>1$ take $u=1, |d|=x-1$. Only the sign of $d$ can be ambiguous.
* The map is proper because $|x|+|y|\ge |d|/4-1$. Consequently its surjection is closed and a quotient map. The reading is continuous and semialgebraic. The section has $d=0$.

Choose representatives $d_0,d_1$ for the two specified endpoints. For any prescribed timed function $u(t)$ the path $B(u(t),(1-t)d_0+td_1)$ is a lift. Undo the coordinate changes and linearly interpolate height. This proves the remaining implication. The rule $d\mapsto(1-s)d$ descends continuously through the fold since it respects the endpoint identifications and the map times a compact interval is still proper. Along with height interpolation it gives a deformation onto the section fixing each reading. For a marked sphere one can interpolate orientations separately for the path result. The deformation here concerns unmarked ball positions.

**Exact lifts can split into distinct families.** Fix the start $(-1,0)$ and finish $(1/2,0)$ in the displayed plane. Require $u(t)=t/2$. The choices $d(t)=\pm(1-t)$ give two lifts. For any lift $d$ is continuous on $(0,1]$ and $|d|\to1$ at zero. In a continuous family of lifts the sign near zero cannot change. Indeed compactness of the family parameter and the common starting point force $x<0$ throughout some initial strip, where $d$ cannot vanish. The two lifts cannot deform into one another with that exact clock and those endpoints.

## What a stationary interval buys

Take a space of allowed poses $P$, a target $K$, a continuous decoder $r:P\to K$, a section $j$ and a continuous deformation $H_s$ satisfying
$$
rj=1_K,\quad H_0=1_P,\quad H_1=jr,\quad rH_s=r,\quad H_s j=j.
$$
The last two identities matter. An arbitrary homotopy equivalence does not provide them. Lifting after a stationary interval is related to the classical [weak covering homotopy property of Dold](https://doi.org/10.2307/1970341). Here we track both endpoints, budgets and constrained families of plays.

Fix arbitrary physical endpoints $p,q$. Let $A$ be **any** set of continuous target paths from $r(p)$ to $r(q)$ closed under adding initial and final waits with linear rescaling of the active interval to any positive duration within the unit interval. Examples include an upper length budget, ordered event restrictions, and any combination of those two. Give path spaces the uniform topology. Restrict physical paths to those from $p$ to $q$ with decoded path in $A$.

**Path theorem.** Decoding on these path spaces is a homotopy equivalence, with the same maps and homotopies for every such restriction $A$. In particular an arbitrary hidden pose can resume any continuation after a visible wait. If only the start is prescribed, the final wait can be omitted.

To lift a path $\gamma$ spend the first third moving along $H_s(p)$, the middle third on $j\gamma$, and the last third along $H_s(q)$ in reverse. Decoding inserts only the two waits. Varying their durations to zero gives one composite homotopic to the identity in $A$.

For the other composite begin with any physical path $\eta$. At stage $s$ give the outside strips duration $s/3$ each. Traverse the deformation from $p$ to $H_s(p)$ on the first strip, use $H_s\eta$ on the middle, then return from $H_s(q)$ to $q$ on the last. The formulas agree at both joins. Continuity at $s=0$ follows from continuity of $H$ and uniform convergence on the compact path image, as the two outside pieces shrink to the endpoints. The decoding is the original path with just the indicated waits. At $s=1$ this is the chosen lift of $r\eta$. This proves the claim. The formulas work for several devices sharing a clock if all restrictions tolerate the same two waits.

## Formal scope

[Departure.lean](../../proofs/Departure.lean) proves the local obstruction given a cover of the punctured chart by connected pieces. The real analytic regular-point step and the planar accessibility argument remain external. The finite example in `Fork.same_reading` gives two hidden starts with different exit permissions.

The theorem `paused` establishes a homotopy equivalence in the compact-open topology for fixed endpoints and arbitrary wait-stable restrictions. In fact the deformation need not fix the section throughout. Its endpoints and $rH_s=r$ suffice. One joint formula uses the visible progress clamped from $(3t-s)/(3-2s)$ into the unit interval and the deformation parameter $\min(s,3t,3(1-t))$. Lean assumes the clock axioms including the continuity and strip identities. It proves the path-space continuity and homotopy conclusions, with composition and ordered-sample variants. The theorem `factor` gives exact endpoint lifts through a continuous parameterization with freely joinable hidden parameters. The real fold calculations and solid geometry remain external. Run **python -B lab/check_station.py**.

## Applying it to loose solids

Use the [four-mover construction](../universal/four_bodies.md) for any finite complex of dimension at most two with at least one vertex. Restrict to poses reachable from the registered copy. Use the hardware retraction $r_0$ followed by the spur retraction $r_1$. During the [first deformation](../universal/loose_path.md#a-single-collapse-at-all-small-clearances) the value of $r_0$ is fixed. During the second, each point moves along a spur toward its anchor and $r_1$ is fixed. Thus the combined decoder satisfies all five identities. A semialgebraic decoder can be used at each calibration by the triangulation and semialgebraic trivializations there. The [three-per-dimension construction](../universal/ray_hardware.md) also applies directly on its entire captive region.

A graph with a three-way fork therefore separates **precise timing** from **arbitrarily short visible waits** even for positive-clearance mechanisms with finitely many polyhedra. On the strict collision-free component the paused guarantee holds. For any semialgebraic decoder onto that graph some hidden pose cannot start some requested departure at once. The assembly may still start any path immediately from the registered section.

The clock assumption is material. We do not meter effort inside a fiber, assert a bound on speed, implement the decoder mechanically or give a strategy based on a partially hidden state. A timed pursuit objective can fail the wait condition. The [exact numerical checks](../../lab/test_departure.py) exercise the fold, lift and endpoint example only. Run **python -B lab/test_departure.py**. The full geometric classification is a written proof pending review. No historical priority or physical validation is claimed.
