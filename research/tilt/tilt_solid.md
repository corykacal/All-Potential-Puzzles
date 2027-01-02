# From a directed graph to a solid tilt maze

A bead that just reached the right wall starts the next tilt off center. A voxel solver that simply forgets that offset needs a geometric justification. Here is one using **rhombic dodecahedral chambers joined by square passages**. Every settled position lies at a known chamber tip. Turning through a right angle sends the bead along a sloped wall, around a passage lip and through the next run.

**Transfer theorem.** Take any finite set of open lattice cells in three dimensions. An edge joins every face-adjacent pair. Give each cell the chamber below and each edge a straight square passage. In the overdamped model below, every sequence of signed axis commands from the center of a cell gives exactly the settled-cell sequence of the discrete maze. This includes blocked commands, reversals, turns and arbitrary mistakes. A finite maze has a positive tolerance to errors in the direction of each constant command if one waits for settling. The tolerance concerns force direction under the stated contact law.

Combining this result with [the three-tilt compiler](tilt_three.md) gives a deterministic solid for every directed graph with at most two incoming and two outgoing arcs per pad, ignoring loops and parallel copies. If the player can choose commands by starting pad, the possible first arrivals at other marked pads are exactly the out-neighbors. Each has one shortest word of length three. With fixed dimensions below, worst-case bounding volume is of order $n^{3/2}$. The matching lower bound is for the lattice model. Reading a pad as a whole forgets the direction of arrival, which affects travel time but never the future command language.

## Geometry and motion

Choose a bead radius $r$, passage half-width $a$, chamber parameter $B$ and pitch $P$ satisfying
$$ 0<r<a,\qquad B>2a+2r,\qquad P>2B+2r. $$

Put the chamber center at the lattice point times $P$. In its own coordinates a chamber obeys
$$
 |x|+|y|\le B,\qquad |y|+|z|\le B,\qquad |z|+|x|\le B.
$$
Take the union with all centered axis passages between adjacent chamber centers, square cross sections $[-a,a]^2$. Fit a sphere of radius $r$ inside this closed void, allowing touching. Erode the **union**, since eroding each piece before joining can discard legitimate center positions. The only moving state needed is the center.

Let $F$ be the feasible set of centers. Each command sets a constant drive vector $e$ to one signed unit axis. At almost every instant the center velocity is the Euclidean projection of $e$ onto the feasible tangent cone at the center. Use absolutely continuous motion, unit free speed, no inertia and no dry friction. This is a projected dynamical system. Compare the [literature on sweeping processes](https://www.sciencedirect.com/science/article/pii/S0022039602000219). We give the local argument below since the entire maze need not be convex. Wait until the bead stops, then change drive instantaneously. A reader observes the chamber at each stop. Each command costs one. Setup can require access to the maze, and reset can require placing the bead back. The theorem concerns one run.

## Solving a turn in three dimensions

Write $d=B-\sqrt2 r$. A settled tip is at distance $d$ along an axis with no outgoing passage on that side. From a centered start the first command simply follows its line and reaches the tip of the last chamber. A repeated direction is blocked. An opposite direction first returns along the line and then follows it. We solve the remaining case, a perpendicular command, by symmetry.

Start at $(0,d,0)$ with no positive $y$ passage. Drive along positive $x$. If that exit is absent too, follow $x+y=d$ to $(d,0,0)$ at velocity $(1/2,-1/2,0)$. In fact eroding the chamber alone replaces $B$ by $d$ in all three inequalities. On the open segment the unique chamber contact is on $x+y=B$ with unit normal $(1,1,0)/\sqrt2$. That contact remains exposed in the union since neither forward port is present. At the tip the two normals $(1,\pm1,0)/\sqrt2$ already block the drive.

With a positive $x$ passage use the same diagonal only until
$$ (x,y)=(B-a-r/\sqrt2,\ a-r/\sqrt2). $$
Up to that point the contact has second coordinate at least $a$ and survives. Continue on the arc
$$ x=B-a-r\sin\theta,\qquad y=a-r\cos\theta,\qquad z=0,\qquad
 \theta:\pi/4\longrightarrow0. $$
The contact stays at $(B-a,a,0)$. Indeed every bead point has first coordinate greater than $a$, second coordinate greater than $-a$ and third coordinate of magnitude less than $a$. Thus other axial passages cannot touch it. The chamber and passage exclude exactly the exterior wedge $y'\ge a,\ x'+y'\ge B$ in the portion reached by the bead, taking closure. To check this, for $y'\ge a$ use $x'>a>|z'|$ and $y'>|z'|$ so the binding chamber inequality is $x'+y'\le B$. For $|y'|<a$ the passage is open.

The normal $(\sin\theta,\cos\theta,0)$ is a nonnegative combination of the two wedge normals pointing from the feasible side into the wedge. This proves the nearest-point assertion. Projecting the drive gives $\theta'=-\cos\theta/r$. The center reaches $(B-a,a-r,0)$, then travels at unit speed in the axial direction with this same transverse offset.

Each intermediate passage contains the entire bead for this straight run. At a room center the passages meet, and the chamber adds space. A possible straight-run contact on the positive side has normal $(0,1,0)$ and leaves the drive unchanged. On entry to the last chamber the passage contains the bead up to its junction with the room. In particular the incoming passage suffices while the center is at least $r$ before the chamber center, and the eroded chamber contains the remaining segment up to local $x=d-(a-r)$. The squared-off end of a passage does not obstruct the segment in the overlap.

At $x=d-(a-r)$ in the final chamber the bead meets $x+y=B$. Here and on the last diagonal $x-r>a$, so even a positive $y$ passage cannot remove this contact. Follow $x+y=d$ to the positive $x$ tip as before. Side passages can have no effect on the settled point. The pitch inequality keeps other chambers out of reach at every local contact. Nonincident axis segments of the grid are at least one pitch away from each other. The proof by induction restarts at the next command.

**Timing check.** With $n\ge1$ edges traveled, a perpendicular turn takes
$$ nP+2d+r\big(\log(1+\sqrt2)-1\big). $$
The arc contributes $r\int_0^{\pi/4}\sec\theta\,d\theta$. Add twice each diagonal's axial length and the straight distance. A perpendicular turn with no edge takes $2d$. Centered starts take $nP+d$ and reversals take $nP+2d$. Thus all commands settle within $nP+2d$.

## Why this is the unique motion

Solving in a plane alone would leave the possibility of a second trajectory escaping out of that plane. Write $D$ for the closed exterior of the void, so $F=\{p:\operatorname{dist}(p,D)\ge r\}$. The active normals at $p$ are $n=(b-p)/r$ for $b\in D$ at distance $r$. At each constructed point they lie strictly in one hemisphere, with a common unit vector $u$ satisfying $n\cdot u\ge1/\sqrt2$ whenever present. In particular the normals at a tip are the four incident chamber normals with positive component along the tip axis. Compactness of nearby contacts gives a neighborhood with $n\cdot u\ge1/3$ for every active normal at every feasible point there.

Locally the tangent cone is precisely $n\cdot v\le0$ for all active normals. Necessity follows by differentiating the squared distances along feasible sequences. Strict inequalities allow a small straight displacement, by compactness of nearby exterior points. Approximate a weak direction by $v-\epsilon u$. The polar cone is the cone of nonnegative combinations of the normals, closed by the common hemisphere bound. For any feasible $q$ and active normal at $p$,
$$ n\cdot(q-p)\le |q-p|^2/(2r) $$
by expanding $|q-b|^2\ge r^2$. The projected flow residual $e-\dot p$ belongs to the polar cone and has norm at most one. Its coefficients therefore have sum at most three. For two solutions in that neighborhood with unit drives $e,f$, this yields
$$ \frac{d}{dt}|p-q|\le |e-f|+3|p-q|/r $$
at positive separation and almost everywhere. Grönwall gives local uniqueness and continuous dependence. Continue along the full finite trajectory using finitely many such neighborhoods.

For completeness, local existence under small drive changes follows by nearest-point steps. Starting at $p_i$ choose a nearest feasible point $p_{i+1}$ to $p_i+\Delta f$. The steps have length at most $2\Delta$, and the residual $f-(p_{i+1}-p_i)/\Delta$ has norm at most one and is polar at $p_{i+1}$ by minimality. Work on a short interval staying in the neighborhood. A subsequence of polygonal interpolants converges uniformly, with derivatives converging weakly in $L^2$. The limit is feasible since the steps vanish. The quadratic normal inequality for the residual, with factor $3/(2r)$, passes to the limit by integrating over intervals against any fixed feasible point $q$. Use a countable dense set of such points and then continuity in $q$. Testing nearby feasible sequences makes $f-\dot p$ polar almost everywhere. At differentiability times both $\dot p$ and $-\dot p$ are tangent by feasibility in both time directions. Thus the residual is orthogonal to velocity, exactly the projection law. The comparison estimate keeps sufficiently close drives in the successive neighborhoods of the nominal path throughout its settling interval.

## Direction errors stop accumulating

Near a settled positive $x$ tip $p_*$ the feasible set equals the eroded chamber. The four contact faces are unchanged locally because the forward port is absent and each contact is clear of all other openings. Thus for any nearby feasible $q$ the vector $v=p_*-q$ is tangent at $q$ and $v_x\ge |v|/\sqrt3$. With $|f-e_x|\le\epsilon<1/\sqrt3$ we have
$$ \dot q\cdot v\ \ge f\cdot v\ \ge (1/\sqrt3-\epsilon)|v|. $$
Distance to the tip decreases at least at this rate until it vanishes. The same inequalities on directions out of the tip show that the tip stays put.

Choose a small capture ball at each tip. By the comparison argument, a sufficiently small constant drive-direction error brings each nominal launch into its capture ball by the nominal settling time. Wait the additional capture time. Finitely many launch states and commands give one positive error allowance and one finite dwell bound for the maze. Exact capture reinitializes the estimate on every step. This existence argument does not give a practical angle specification. Rotating slowly between directions while the bead is free is a different command model.

## Reproduce a dimensioned example

[The solid generator](../../lab/tilt_solid.py) takes the open cells and dimensions. It subtracts a twelve-face polyhedron per room and a box per edge from the stock. It trims the first and last $B/2$ of each passage, which already lie entirely inside the chambers because $B/2+a<B$. Its optional slabs cut the stock on chamber-center planes for access. Their exact union gives the same nominal stock. This is a research CAD source. A whole opaque block would conceal the observations and trap the bead before loading.

From the repository root, run

~~~sh
python -B -m unittest lab.test_tilt_solid lab.test_tilt_three
python -B -c "from lab.tilt_solid import example; print(example())"
~~~

The second command writes the OpenSCAD text to standard output. Choose `example(slab=0)` to inspect one section. The five-pad stress case has **1,080 chambers, 1,092 passages and 620 mm cubic stock**. This example tests the directed construction. It is far too bulky to recommend as a desktop print. The [checks](../../lab/test_tilt_solid.py) inspect emitted chamber faces, adjacency, slab unions at the level of the solid description and rejected dimensions. The algorithm works directly on much smaller mazes too.

## What could invalidate the transfer

[Full-tilt automata](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=4) provide context for discrete global control. Here the additional claim is a particular finite-radius contact model for one bead. It is a written proof with digital checks. No novelty, CAD render, fabricated fit, gravity or player trial is claimed.

Exact alignment between slabs, smooth contact without stiction, the stated overdamped law, instant command changes and a way of observing the required pads are physical assumptions. The [continuous-turn theorem](tilt_turn.md) replaces the instantaneous switch by a bounded turn and gives a slow reversal that fails. Manufacturing variation can round the capture tips. Shape error does not follow from the force-error estimate. A useful first test would be a single right turn between blocked tips with the same passage profile. Record where the bead stalls after each drive, then test successive turns with changing drive direction. A jam at the lip or drift under a blocked command falsifies the hardware assumptions before the larger maze is needed.
