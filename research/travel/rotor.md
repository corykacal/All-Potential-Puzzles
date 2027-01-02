# Turning a key inside the three-meter maze

Can a designer swap one moving piece for another if a caliper gives exactly the same widths? The answer changes when the edges can shift relative to the tracked point. This note gives a preservation theorem and an exact counterexample with a curved tradeoff between two costs.

## When orientation separates from travel

Use the [translation theorem](../universal/round_compiler.md) with any admitted budgets and its convention for contact. Let $O$ be a compact space of possible orientations. At each orientation take a compact rigid shape relative to **one tracked reference point**. Require continuous dependence in Hausdorff distance and exactly the same tight box $[-r_x,r_x]\times[-r_y,r_y]\times[-r_z,r_z]$ at every orientation. All continuous orientation paths are allowed, subject to the specified endpoint conditions, housing and optional separate angular length budget. Timing is free.

For each accepted route, forgetting translation is a homotopy equivalence from timed plays to the permitted orientation paths. A continuous inverse up to homotopy pairs each orientation path with the route's canonical minimum translation. The equivalence works simultaneously at all the stated limits.

Indeed the box fits along that translation. Conversely the graph projection still varies continuously with a play. An extremal point strictly through a mouth has nearby body points still through that mouth at nearby poses. Separated shafts rule out any other choice. The [contraction](../universal/round_compiler.md#contracting-all-the-detours) needs nesting toward a room only at the **current** orientation. Keep each orientation during vertical flattening and radial shrinkage. Carry the orientation path through all clock changes and hold its endpoint poses during the inserted pauses and radial joins. By the time any horizontal chord is straightened or any mark is slid, the necessary room and core insets are common to all orientations. Now restore the original orientation clock by interpolating clocks on the canonical translation, which fits every pose. These nondecreasing changes preserve angular length. The same proof works with a combined translation and angular cost, since translation never exceeds the original charge and the representative takes the minimum. For a combined limit, apply the angular test to the allowance left after the canonical translation.

For example take the convex hull of a disk of radius $r$ in the plane $z=-h$ and an eccentric apex $(d,0,h)$ with $0<d<r$. Allow rotations about the vertical axis. With a fixed initial angle and free final angle, orientation paths contract by trimming their ends. With both fixed and an angular travel price $\lambda>0$, let $\alpha$ be a chosen final angle minus the initial angle. The component indexed by winding $k\in\mathbb Z$ has extra minimum cost
$$
\lambda|\alpha+2\pi k|.
$$
This follows by lifting paths on the circle to real angles with fixed starting value. Each affordable winding class is contractible by straight interpolation of the lift to constant angular speed. Thus an unaltered housing can support either a single component per directed route or an explicit tower of angular thresholds.

## A constant-width counterexample

Take a right prism with vertical half-height $h<a/2$. Its horizontal section has support function about the tracked axis
$$
H(\phi)=r+\epsilon\cos(3\phi),\qquad 0<8\epsilon<r,\qquad r+\epsilon<a/2.
$$
The function describes a smooth strictly convex curve. For outward normal $u=(\cos\phi,\sin\phi)$ and positive tangent $v=(-\sin\phi,\cos\phi)$, differentiate $H u+H'v$. The derivative is $(H+H'')v$, with coefficient $r-8\epsilon\cos(3\phi)>0$. Projection onto any given normal therefore has its maximum at the point with that normal. Opposite support values sum to $2r$. See [Hynd on support functions and constant width](https://arxiv.org/abs/2303.04359) for background.

Permit arbitrary vertical rotations, free of charge. At angle $\theta$ the two horizontal intervals both have width $2r$, but their midpoint relative to the axis is
$$
\mu(\theta)=\epsilon(\cos 3\theta,-\sin 3\theta).
$$
In particular the piece can move the center of its box around a circle **without moving the tracked point**. This is an intrinsic effect of the threefold symmetric shape about its symmetry axis. It is present even if the tracked point is the centroid. Tip positions are unchanged and every orientation fits there.

## The exact quarter ellipse

Choose a directed record of $j$ transitions in the maze. Require its shaft cores in order, allowing pauses and extra motion. Let $(X,Y,Z)$ be its simultaneous minima for a centered circular prism of the same widths on the same board. These follow from [the calibrated or uncalibrated formula](../universal/round_compiler.md#translation-theorem). Put $n=4j$. For the rotating prism the feasible budgets $(b_x,b_y,b_z)$ are **exactly** those satisfying
$$
b_z\ge Z,\qquad
\left(\frac{(X-b_x)_+}{2(n-1)}\right)^2+
\left(\frac{(Y-b_y)_+}{2n}\right)^2\le\epsilon^2,
\qquad v_+=\max(0,v).
$$
This holds with initial and final angles fixed arbitrarily and no prescribed winding. Reversals cannot improve the bound. The formula describes achievable costs for the record. It makes no claim that each resulting solution space is contractible.

**Necessity.** Sample the axis and pose once in each required shaft core, in order. From the source column to the terminal column the $n$ row visits alternate high, low, high, low in $y$. The $n-1$ intermediate column visits alternate high, low, high in $x$, counting intermediate stations as low. For each visit use the larger of its two sampled coordinates at a high visit, the smaller at a low visit. The chosen samples alternate in the same order as the separated bands. For each axis, including the fixed endpoints, the variation is at least the sum of distances along these extrema.

For each intermediate column let $s_i$ be the positive part of how far this extremum moves inward relative to the optimal centered-prism coordinate. For each row define $t_i$ similarly. A high visit saves only if **both** samples are lower than the centered optimum. In that case each sampled box midpoint must shift positively by at least the saving on the corresponding axis. A low visit requires the opposite sign. Thus
$$
X-b_x\le 2\sum_{i=1}^{n-1}s_i,\qquad
Y-b_y\le 2\sum_{i=1}^{n}t_i.
$$
Column $i$ shares its two shafts with rows $i$ and $i+1$. At each sample the midpoint shift has length $\epsilon$, so
$$
s_i^2+t_i^2\le\epsilon^2,\qquad s_i^2+t_{i+1}^2\le\epsilon^2.
$$
Give the first pair weight $(n-i)/n$ and the second $i/n$. Each column receives total weight one and each row receives $(n-1)/n$. Divide by $n-1$ and use convexity of the disk. The pair of **separate means** of $s$ and $t$ lies in that same disk, proving the advertised bound. Vertical travel still has the old lower bound because the prism keeps its height.

**Attainment.** Pick any $s,t\ge0$ with $s^2+t^2=\epsilon^2$. Move every centered-prism column extremum inward by $s$ and every row extremum inward by $t$, except for the fixed endpoint columns. At each shared shaft choose $\mu_x=+s$ for a high column, $-s$ for a low one, and similarly $\mu_y=\pm t$ for the row. Use either horizontal sign at the outer columns, whose reference position is centered. The pose then fits for the full vertical stroke.

Travel between shafts in the appropriate room without changing the narrow coordinate. In a row join the two shifts by the arc with the required signed $y$ shift at least $t$. Throughout that arc the height of the axis within the lane remains legal because $2r+2\epsilon<a$. Make this turn midway along the broad direction, which clears both ends, using straight travel before and after it. In a column use the corresponding arc with signed $x$ shift at least $s$. The exterior columns allow either sign. The angle map onto the shift circle allows a continuous lift of each arc starting at the preceding pose. Spin freely at the two tips to match any endpoint angles.

These motions attain $(X-2(n-1)s,Y-2nt,Z)$ together. Every point in the nonnegative quarter disk is dominated coordinatewise by one on its circular arc. This proves sufficiency for all budget pairs.

For one transition either axis can separately save $6\epsilon$ or $8\epsilon$, but those two savings cannot coexist. The best possible saving in their **sum** is $10\epsilon$, attained at $s=3\epsilon/5,t=4\epsilon/5$. Even a housing made only from rectangular boxes now has a curved boundary of achievable costs.

## A two-meter puzzle with no exact flat gate model

Take just one transition and set the vertical cap to $Z$. There is no competing record. Crossing a shaft from one room to the other requires the axis to reach their levels or beyond because the prism has the same horizontal footprint at every height. In particular the full footprint must fit the shaft while any part is through its mouth. A change of shafts in a room requires the prism to clear the previous mouth. Vertical motion between the two fixed tips therefore costs at least $Z$ and any extra complete crossing is unaffordable.

The resulting two-meter test has the curved boundary just proved. Apply the [finite polyhedral obstruction](../gates/curved_gate.md#a-track-with-no-exact-flat-substitute). A finite union of polytopes of gate settings, with the same linear variation prices, projects to finitely many polyhedra of affordable readings. No finite set of line segments covers the interior of this ellipse arc. The impossibility statement concerns that gate model. The rectangular housing itself already shows why a restriction on the moving degrees of freedom matters.

## Verification and limits

Run `python -B lab/test_rotor.py`. The [checks](../../lab/test_rotor.py) use rational points on the shift circle. They read the generated boxes for chains of one, two and four transitions, before and after calibration. They check every shaft pose, each room's endpoints, intermediate turning poses and all three total variations. A separate discrete optimization allows independently chosen column shifts and recovers the $10\epsilon$ sum saving for one transition.

The tests sample angles. The proof of the continuous arc and the upper bound on all possible plays are mathematical. There is no Lean verification of this note, manufacturing trial or claim about friction, rotation speed or player performance.

[Different keys that tie on every weighted trip](rotor_prior.md) extends the profile construction to nonconvex tradeoffs and gives a tight estimate as route length grows.
