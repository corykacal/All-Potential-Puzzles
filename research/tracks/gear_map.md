# The peg that makes a dial turn twice

A peg slides across a diameter. A marked gear turns twice as fast as the diameter. Latch the setting, lift the peg toward a rounded stop and come back down. Each successful lift is one play.

**The challenge is to make a loop of successful plays.** Start with the peg 8 mm east of center and the dial pointing east. Vary the whole play continuously until the dial makes exactly one positive revolution and everything, including the peg, is back where it started. Minimize the largest travel charge of any play in the loop.

With exact fit, **one dial revolution takes an 18 mm allowance. Two revolutions need only 10 mm.** At every allowance from 10 mm upward the space of plays has the homotopy type of a circle. At 18 mm the old circle wraps twice around the new one.

Give the guide 6 mm of sideways freedom. Now one revolution needs only **14 mm**. The space of plays gains a second independent loop at 14 mm and loses it at 18 mm. The original doubling still occurs.

## Build a table model

Use a circular field of radius 8 mm, a peg at position $p$ in that field, and a marked dial at angle $\theta$ in radians. The center is the origin. Positive angles run counterclockwise from east. Let $r=|p|$. Pick one of the following ways to set the peg.

### A gear and a straight slot

Turn a circular plate with a symmetric through-slot along a diameter. The plate drives a marked output dial through an idler. For example, use 40, 20 and 20 teeth in order. Give the peg a round shank. The **center** of the shank must stay within $\eta$ mm of the slot's center line. Account for shank radius in cutting the slot and extend the ends past the working region. A separate circular stop imposes $r\le8$.

Support the plate at its rim so that the center is open. In an ideal dimension sketch a 1 mm radius shank runs through a fixed 9 mm radius aperture and a rotating rectangular slot with half-length 9 mm and half-width $1+\eta$ mm. The aperture and slot sit in different layers. Their allowed center sets are exactly the required disk and strip. The lower end of the peg rides on a translation stage so its own spin carries no setting. Keep the plate teeth, supports and indexing marks outside the opening. Zero side clearance is a mathematical limiting case.

The plate must look and function exactly the same after half a turn. A half turn of the plate gives the idler and output one full turn each. The line of the slot therefore has angle $\theta/2$ modulo $\pi$. For a quick paper version use a transparent strip and a protractor, doubling the strip angle to read the dial.

This version counts the plate by its occupied shape and engagement, identifying a half turn. **Marking one end of the plate changes the answer.** A retained plate index would force the dial to wind evenly at every allowance. The next version gives the same puzzle without identifying any two settings of a marked part.

### Four named rulers and a marked dial

Place two fixed pivots A and B at radius 20 mm, at angles 0 and $\pi/2$. Put two more pivots C and D on the marked dial at radius 20 mm, at angles $\theta$ and $\theta-\pi/2$. A slotted ruler from each pivot reaches the same vertical peg, in four different layers. A one-sided 12 to 28 mm range suffices. No pivot ever coincides with the peg. Its ruler direction and extension are unique. The fixed and moving pivots can coincide in the plan view because they occupy different layers.

For exact fit require **PA = PC and PB = PD**, where P denotes the peg. This can be checked with two dividers. For adjustable tolerance read the rulers on a squared-distance scale in square millimeters. Accept the two differences

$$
d_1=PA^2-PC^2,\qquad d_2=PB^2-PD^2
$$

when $\sqrt{d_1^2+d_2^2}\le 80\eta$ in the stated units. This is one circular acceptance region. Two independent bounds on the differences give a different rule.

**Why this works.** Write $n=(-\sin(\theta/2),\cos(\theta/2))$. Expanding the four squared distances gives

$$
(d_1,d_2)=80(p\cdot n)(\sin(\theta/2),-\cos(\theta/2)).
$$

Thus the ruler test is exactly $|p\cdot n|\le\eta$. It still works when either pair of pivots lines up. The other pair then determines the line. At the center the dial remains free and the four rulers retain no extra choice. In this version matching lengths is a rule for a valid setup, checked before latching. No mechanical comparator is assumed.

## The lift and its charge

Latch the peg position and dial for each play. Carry the whole setting vertically on a platform. The peg has a spherical head with radius 3 mm. The upper stop has a spherical tip with radius 7 mm directly over the field center. Arrange the remaining supports outside the swept regions. Initially the ball centers are 11 mm apart vertically. The platform lift $s$ may range from 0 to 5 mm. The stop can retreat upward by $h$ from 0 to 4 mm.

One way to isolate the intended contact is to keep the lower mechanism at least 4 mm below the head center, apart from the short neck entering the lower hemisphere. The upper tip never reaches more than 1 mm below that center. An upper stem leaving vertically from the top of the tip stays above the whole lower assembly. The dimensions specify the contact model only. Bearing clearances and friction would need separate checks.

1. Start with $s=h=0$.
2. Reach $s=5$ at least once and return to $s=h=0$.
3. Keep the two spheres from overlapping. Tangency is legal. Pauses, simultaneous moves, repeated attempts and reversals are allowed.

Charge the sum of the total variations of $s$ and $h$. No setup travel between plays is charged. A solution includes the setting and both continuous motion histories on $[0,1]$, in the uniform topology. There is no preferred time of contact. For a paper trial use a ruler to measure $r$ and the next table to score a simple out-and-back stroke.

| Peg radius | Minimum retreat at full lift | Minimum total travel |
|---:|---:|---:|
| 8 mm | 0 mm | 10 mm |
| 6 mm | 2 mm | 14 mm |
| 0 mm | 4 mm | 18 mm |

The clearance inequality is $r^2+(11-s+h)^2\ge100$. The vertical separation is positive, so this is the half-plane

$$
h\ge s-5+q(r),\qquad q(r)=\sqrt{100-r^2}-6 .
$$

Every play costs at least $10+2q(r)$ by the two required excursions. Put $\tau(t)=1-|2t-1|$. The canonical stroke $s=5\tau,\ h=q(r)\tau$ attains that charge. A budget $B<10$ admits no play. Otherwise the affordable settings have $r\in[\rho,8]$ where

$$
\rho=\begin{cases}
\sqrt{100-(6+(B-10)/2)^2},&10\le B<18,\\
0,&B\ge18 .
\end{cases}
$$

### Why every timed play counts

For any continuous trace $f$ of either handle define

$$
Df(t)=\max\{f(u):\max(0,2t-1)\le u\le\min(1,2t)\}.
$$

The interval contains $t$. It expands from the start until halfway, then shrinks toward the end. Thus $Df$ dominates $f$, is nondecreasing then nonincreasing, has the same endpoints and reaches the old maximum at halfway. Its variation is twice that maximum, no larger than the old variation. Sliding the interval changes its maximum continuously by uniform continuity of $f$. Changing the trace by at most $\epsilon$ changes all these maxima by at most $\epsilon$.

Apply this operation to both handles. The same window on each preserves $Dh\ge Ds-5+q(r)$. Interpolate the original pair linearly to $(Ds,Dh)$. This retains every old full lift, since $Ds\ge s$ and both are bounded by 5. Now interpolate the new pair linearly to the canonical stroke. Both endpoints of this second interpolation reach full lift at halfway. The clearance region is convex and variation is convex, so neither deformation exceeds the original charge.

Consequently the space of **all timed plays** at every budget is homotopy equivalent to its affordable settings. Projection and the canonical stroke work simultaneously at all budgets. The same two deformations restrict to every lower budget. This proves the inclusion claims below for timed plays, including those with infinitely many reversals of finite total variation.

## Two turns can be cheaper than one

With $\eta=0$, every noncentral position has a bearing $\phi$ and forces $\theta=2\phi$ modulo $2\pi$. Therefore each budget from 10 up to but excluding 18 gives a circle times the radius interval $[\rho,8]$. Move the radius outward to 8 to see its generating circle. At $B=18$ the center becomes legal. Shrink $p$ linearly to zero while retaining $\theta$. This retracts the entire setting space onto the dial circle.

Take the old generator once around. Its image on that last circle is $\theta=2\phi$, a map of degree **two**. In familiar terms the whole setting surface is a Möbius strip and the cheapest circle is its boundary. During a closed loop with a positive minimum peg radius the dial must make an even number of turns. At 10 mm send the peg once around the rim and the dial twice around. At 18 mm move the peg into the center, turn the dial once, then return the peg to its original place. Use the canonical stroke at each setting. These are explicit continuous families with matching initial and final plays.

## Clearance opens a second way around

For $0<\eta<8$ define

$$
B_\eta=10+2(\sqrt{100-\eta^2}-6).
$$

For $r>0$ the condition is $r|\sin((\theta-2\phi)/2)|\le\eta$. First shrink the peg radially to the smallest affordable radius $\rho$, keeping both angles when $\rho>0$. This can only improve the slot condition.

| Budget | Affordable plays up to homotopy | Coordinates of the generating loops |
|---|---|---|
| $10\le B<B_\eta$ | Circle | Peg bearing |
| $B_\eta\le B<18$ | Torus | Peg bearing and dial angle independently |
| $18\le B$ | Circle | Dial angle |

In the first row $\rho>\eta$. The mismatch $\theta-2\phi$ has a unique representative strictly between $-\pi$ and $\pi$. Contract it to zero along that interval. In the middle row $\rho\le\eta$ and all angular pairs work at radius $\rho$. In the last row shrink to the center as before. Thus, on integer winding numbers, the inclusions are exactly

$$
\mathbb Z\longrightarrow\mathbb Z^2\longrightarrow\mathbb Z,
\qquad n\longmapsto(n,2n),\quad (a,b)\longmapsto b.
$$

The extra loop changes what the player can do before the original map finishes doubling. At $\eta=6$, move to 6 mm east of center and turn the dial once with the peg still. Return to the rim. The worst charge is **14 mm**, and the first row proves this is optimal. At the same cost, keep the dial fixed and carry the peg around the circle at radius 6. This second loop cannot shrink to a point below 18 mm because its peg bearing winds once. At 18 mm it contracts by radial shrinkage. For loops required to start at the original rim setting, precede and follow the shrinking circle by the outwardly based radial trip and its reverse. The final out-and-back trip itself contracts.

The middle interval has width

$$
18-B_\eta=\frac{2\eta^2}{10+\sqrt{100-\eta^2}} .
$$

Small side play can make the extra loop easy to miss in coarse travel samples. The thresholds concern the declared geometric clearance and closed contacts, with perfect indexing. They are not estimates of printing error.

## Two independent ruler windows give five loops

A tempting shortcut is to put one limit on each squared-length error. Let **both** $|d_1|$ and $|d_2|$ be at most $80\eta$, with $\eta=4$ mm. The ruler scales now each allow a difference of 320 square millimeters. This changes the topology twice before the center opens.

| Travel allowance in mm | Affordable plays up to homotopy | Independent loops |
|---|---|---:|
| $[10,2\sqrt{68}-2)$ | Circle | 1 |
| $[2\sqrt{68}-2,2\sqrt{84}-2)$ | Five circles joined at a point | 5 |
| $[2\sqrt{84}-2,18)$ | Torus | 2 |
| $[18,\infty)$ | Circle | 1 |

**Hand challenge.** Make the dial turn once for less than 15 mm. Follow the slot center line with the peg on the rim as the dial turns to 90 degrees. Bring the peg to radius $4\sqrt2$ and hold the dial there. Swing the peg through half a circle to the other side, move back to the rim, and finish the remaining 270 degrees of dial travel along that side. The peg ends due east. At the side switch, both ruler errors stay within their limits. The maximum charge is $2\sqrt{68}-2\approx14.49$ mm. With the round error test and the same $\eta=4$ the best charge would be $2\sqrt{84}-2\approx16.33$ mm.

**Proof.** At positive minimum radius restrict to $r=\rho$ as before. Now the angular torus is cut by

$$
\rho\,|\sin(\phi-\theta/2)|\,M(\theta)\le4,\qquad
M(\theta)=\max(|\sin(\theta/2)|,|\cos(\theta/2)|).
$$

For $\rho>4\sqrt2$ the mismatch again avoids the antipode and contracts to zero, proving the lower bound on a single dial revolution. For $\rho\le4$ all angles work. At $\rho=0$ only the dial survives the radial collapse.

In the remaining range $4<\rho\le4\sqrt2$, the dial angles with $M(\theta)>4/\rho$ form two open intervals on its circle, one around 0 and one around $\pi$. Over each interval the **forbidden** peg angles form two disjoint arcs centered at $\theta/2+\pi/2$ and its opposite. Each has half-width $\arccos(4/(\rho M(\theta)))$ tending to zero at the interval ends. Thus exactly four open disks are missing from the torus. Each has a closed disk for its closure, since an interval of arcs narrows to one point at each end. When $\rho=4\sqrt2$ some boundary points coincide, but the four interiors and all their separate radial deformations still fit together.

Choose one puncture inside each missing disk at the middle of its angular interval and arc. In the torus minus these four points push each punctured disk to its boundary, fixing the boundary. The deformations agree at every shared point. Hence the allowed region is equivalent to a torus with four punctures. Cutting a torus along two generating circles through a common point gives a square. Join the four little puncture boundaries to the square boundary by disjoint cuts. The remaining disk can collapse across one puncture boundary, leaving the two torus generators and three independent puncture loops connected by a tree. This is the five-loop row.

At the next threshold all four holes fill. The inclusion to the torus keeps the two angular winding numbers and kills the puncture loops. The original rim generator still arrives there as $(1,2)$ and ultimately winds twice around the dial. The five-loop interval depends on checking the two windows separately. No actuator or input movement has changed.

### More rulers can hide arbitrarily many loops

Use $l\ge2$ independent comparisons. Place their fixed pivots at angles $\alpha_j=j\pi/l$ for $0\le j<l$ and their moving partners at $\theta-\alpha_j$. Each pair receives the same 320 square millimeter window. Use different layers or measure them successively with a removable tool. No extra dial needs to remain in the setup.

The same expansion replaces $M(\theta)$ by

$$
M_l(\theta)=\max_j|\sin(\theta/2-\alpha_j)|.
$$

On the half-angle circle modulo $\pi$, this is the cosine of the distance to the nearest of $l$ equally spaced maxima. Its minimum is $c_l=\cos(\pi/(2l))$. Thus the first opportunity to change peg sides occurs at $\rho=4/c_l$. For

$$
2\sqrt{100-16/c_l^2}-2\ \le B<2\sqrt{84}-2,
$$

there are $l$ open intervals of restricted dial angles, each cutting out two disks as before. A torus with $2l$ punctures has **$2l+1$ independent loops**. Outside this interval the same circle, torus and final circle descriptions apply. For example, at $\rho=4.2$ interleaving two more comparisons between the original two retains both old tests. It removes some legal plays and increases the number of independent loops from five to nine.

The whole interval has width

$$
\frac{32\tan^2(\pi/(2l))}{\sqrt{84}+\sqrt{100-16/c_l^2}}\ \text{mm}.
$$

It shrinks in proportion to $1/l^2$. Ten comparisons give **21 loops in less than 0.044 mm** of allowance. This is an exact model prediction. Resolving such a narrow interval on hardware would require measuring play, deflection and repeatability first.

## All signed integer maps with sliding points

There is a separate tabletop extension for any prescribed integer $m$. It uses removable measuring tools and labeled points on parallel transparent layers. Keep the same marked dial and spherical lift. The peg is the first movable point, not a pin attached to a rotating arm. No measuring tool remains in the recorded setting.

For $k=|m|\ge1$ place points $P_0,\ldots,P_k$ at the same radius $r\le8$ on separate layers, with $P_0$ due east and $P_1$ the lifting peg. Mark $P_k$ on the ray of the dial for $m>0$ and on its reflection across the east-west axis for $m<0$. A ray includes its origin. Require the following two checks on the projected points.

* All consecutive chords have the same length, checkable with a single pair of dividers.
* All consecutive turns about the center have the same handedness. Equivalently the signed cross products of consecutive radius vectors are all nonnegative or all nonpositive. No separate choice of sign is stored.

When $r>0$, equal chords determine the same cosine of the angular step. Handedness fixes its sine, including the zero and half-turn cases. Thus if $P_1$ has bearing $\phi$, point $P_j$ has bearing $j\phi$. Coincident projections on different layers are allowed. The dial must read $m\phi$. At zero radius every point is at the center and the dial is arbitrary. Points can be carried on nonrotating two-axis sliders to avoid any hidden angle at zero.

For **$m=0$** put an auxiliary point at radius $r$ due east, ask that point to be on the marked dial ray, and leave the peg bearing independent. At positive radius the dial is fixed pointing east. At zero the dial is free.

The setting space is the mapping cylinder of the circle map $\phi\mapsto m\phi$. To see this, parametrize the noncentral settings by bearing and radius. Glue the zero-radius end to a separate dial circle by that map. The resulting continuous bijection onto settings is a homeomorphism by compactness and the Hausdorff property. The cheaper budgets keep a collar of the outer rim and the 18 mm budget admits the whole cylinder. Hence the inclusion has degree $m$ with respect to the chosen positive bearings. A negative sign requires a specified orientation convention for each generator.

The **least allowance for a prescribed dial winding $b$** is 10 mm if $b$ is an integer multiple of $m$, and 18 mm otherwise. For $m=0$ only zero counts as a multiple. The lower bound is the winding calculation. For the upper bound use a rim loop when divisible and otherwise travel through the center. The scored strokes realize each case without extra cost.

To allow positive clearance, compare the last point to a point of the same radius on its required ray. Permit Euclidean separation up to $2\eta$. For $m=0$ use the auxiliary point instead. The chord distance is $2r|\sin((\theta-m\phi)/2)|$. The earlier three-tier argument now gives the maps $n\mapsto(n,mn)$ and $(a,b)\mapsto b$ for every signed integer. This version uses only a length check at the last point.

## Evidence and relation to the other puzzles

The algebraic effect has a direct precedent. [Obayashi and Yoshiwaki, Example 1](https://arxiv.org/pdf/1911.11350#page=4) give the Möbius boundary example in persistent homology. Over the integers the map multiplies by two. Modulo two it vanishes, so tracking only the number of independent loops at each budget misses what happened. In the signed family reduction modulo a prime kills the map exactly when that prime divides $m$. [Kapovich and Millson](https://arxiv.org/abs/math/9803150) prove broad realization results for planar linkages. The simple rulers and chord games here specify their own setup checks and do not rely on an abstract linkage simulation.

The [seven-switch winding example](../spaces/atlas_cover.md) hides a degree in a restriction between slices. The [diagram theorem](../spaces/filtration.md) programs inclusions with reversible gates and the [chamber theorem](../universal/universal_sublevels.md) handles changing labels during play. Here a setup stays latched through each individual play, as in [Seven or Nine](../boards/interface_play.md). The permitted changes between plays, the rounded clearance stop and the clock-independent stroke reduction produce the winding map directly. As in the [rotor interface](../travel/rotor_interface.md), retaining or discarding an actual shaft angle matters.

**Reproduction.** Run `py -3 -B lab/test_gear_map.py -v` from the project root. The [seven tests](../../lab/test_gear_map.py) compare the squared ruler readings with the slot equation using integer arithmetic, check the 14 mm loop, and enumerate short motion histories with pauses and reversals on integer grids. They recover chord steps on odd and even circular grids. For each degree −7 through 7 they triangulate the ruled cylinder from chord readings, compute the first Betti number and check whether adding the rim cycle increases boundary rank over fields of orders 2, 3, 5 and 7. The independent-window check samples six radii on periodic angular grids of sizes 16 by 32, 32 by 64 and 64 by 128. At radius 5 the middle grid gives 1,500 vertices, 2,872 edges and 1,368 faces. This connected proper subcomplex of the torus has Euler characteristic −4 and five independent loops. At the side-change threshold the sampled ranks for 2 through 10 comparisons were 5, 7, 9, 11, 13, 15, 17, 19 and 21. All tests passed. The continuous proofs carry the claims beyond the sampled motions. No physical prototype or human playtest has been completed.
