# Two permutations on the same captive counters

A handle turns a drum and slides it axially to choose one of two programs. A row of labelled counters has little side branches for passing. Stop the drum to move a counter by hand. A half-completed exchange can be backed out. Turning the drum past it requires finishing the exchange.

**Claim.** Given any two permutations $X,Y$ on $n\ge1$ slots there is a rigid-body mechanism with $n$ counters, one drum and $12n+3$ sliding plates. Start with one counter at each home slot. Observe labels at home, disregarding spin. Each complete positive sweep of a selected program performs its permutation. A negative sweep performs the inverse. Under arbitrary continuous collision-free play, the labels at every return home are exactly those obtained from the completed sweeps, in order. Every finite word in these moves lifts to play. Both programs use the same physical row and the same counters.

At a registered arrangement use the centered home poses and the selector and drum at zero with their followers centered. Count one per completed sweep in either direction. Thus the minimum number between registered arrangements is their word distance under the two permutations and their inverses, infinite between distinct orbits. The cost omits hand transfers and partial sweeps. The construction implements, for example, the two permutations in [the table compiler](../words/power_tape.md), even when the intended group is much smaller than the symmetric group.

The model assumes a fixed frame, a cylindrical joint with axial stops for the drum and a vertical prismatic joint with stops for each plate. The joint constraints are ideal. All program selection and sequencing below follow from rigid contacts. We first take the counters to translate horizontally. The last geometric argument removes even this assumption on the counters. Use closed solids with touching allowed and no interpenetration. Neither gravity nor automatic actuation of the counters is required.

## Compiling a sweep

Use local horizontal coordinates. The home slots are $(40j,0)$ for $0\le j<n$. Put a spare at $(40j+20,20)$ between each two successive slots. The track $G$ is the horizontal segment through the home row, with vertical branches from it to the spares. For $n=1$ take a single point. The whole board has footprint $[-20,40(n-1)+20]\times[-20,40]$.

Write the destinations of the slots in their current left-to-right order and use $n$ alternating odd and even layers of adjacent comparisons to sort them. Swap inverted pairs. This is the path routing bound in [Alon, Chung and Graham, p. 518](https://fanchung.ucsd.edu/ron/papers/94_04_routing.pdf#page=6). Compute the swaps once for the permutation of **positions**. Never compare the labels on the actual counters. Pad with empty layers if needed.

Each layer takes three transfers. For each selected pair with left slot $A$, right slot $B$ and spare $S$, perform these displacements along the unique paths of $G$.

| Transfer | Displacement | Occupied afterwards in this pair |
|---|---|---|
| 1 | $A\to S$ | $S,B$ |
| 2 | $B\to A$ | $S,A$ |
| 3 | $S\to B$ | $A,B$ |

Pairs in a layer are disjoint. Their transfers can happen simultaneously or in any order within each row of the table. A counter outside the selected pairs stays in its slot. For a transfer, the $n$ prescribed sets are the moving paths and the singleton locations of the stationary counters. Distinct sets are separated by at least 20. At a waypoint between transfers the prescribed sets are just the $n$ occupied points. Each transfer set contains its corresponding point in both neighboring waypoints and stays at least 20 from every noncorresponding point there.

Alternate waypoint and transfer plates, beginning and ending with a home waypoint. This uses $N=6n+1$ plates per program. Place one additional common home plate above the two banks. Thus $L=2N+1=12n+3$. For instance, to implement $(0\,1\,2)$ by sending the counters to destinations $1,2,0$, first compare slots 0 and 1, then 1 and 2, then 0 and 1. The first comparison does nothing. The last two exchanges leave the original labels in order $2,0,1$.

## One plate can hold a whole parallel transfer

Number the plates $i=1,\ldots,L$ with nominal elevations $z_i=40i$. Each is a horizontal slab of thickness $0.2$ cut through its full thickness. Remove the union of the following open planar neighborhoods in the board.

* The radius $0.08$ neighborhood of the whole tree $G$.
* The radius $1.25$ neighborhoods of all prescribed sets for this plate.

The thin cuts give every stem passage at every height. The wider cuts accept thick collars. The plate stays connected. Indeed these cuts thicken a tree made of grid edges of length 20, with radii below 2 and changes of radius only at vertices. Nonincident edges stay disjoint after thickening. Equivalently one can build the cut from vertex disks and edge strips, with the larger incident radius at each vertex. Attaching along successive tree edges makes no enclosed island. Leave the outer border intact.

A counter has a vertical stem of radius $0.02$ and a coaxial cylindrical collar of radius 1 at each layer. The ordinary collars have vertical extent $[z_i-0.4,z_i+0.4]$. The top collar spans $[z_L-1,z_L+4]$. Exact path following clears the thin cuts with the stem and the wide cuts with the corresponding collars.

An ordinary plate is guaranteed to constrain its counter collars when its midplane is within $0.10$ of nominal. It is completely clear of them at offsets of magnitude at least $0.95$ within the stops specified below. The common plate constrains its collars throughout offsets $[-0.05,3.05]$ and clears at offsets above 7. We use only guaranteed constraints to rule out shortcuts. Additional contacts during ramps can only restrict motion.

**Separation test.** Suppose the midplane cuts a collar in a region containing a horizontal disk of radius $0.20$ centered within $0.01$ of the counter's reference point in plan. Then the reference point is within 3 of some prescribed set, as long as it is at least 1 inside the board border. Otherwise this disk misses every wide cut. The thin cut alone cannot contain the disk. In each coordinate one can change its center by at most $0.10$ to lie strictly more than $0.08$ from the nearest multiple of 20. The resulting point lies inside the disk and off every thin strip. The regions of radius 3 about different prescribed sets are disjoint. Starting from home, escape past the board border is impossible by a first-exit argument since a guaranteed constraint is always on and every prescribed set lies at least 20 inside.

## Drum and follower dimensions

Let $C=20(N+3)$ and $R=C/(2\pi)$. Put the drum on the global vertical axis. Local board coordinates $(x,y)$ are at world coordinates $(R+30+x,y)$. Use the unrolled rotation coordinate $u=R\theta$ modulo $C$, and let $s\in[0,3]$ be the upward translation of the drum. The plate joints permit midplane offsets in $[-6,13]$ and no other motion. The separation of 40 prevents collisions with neighboring layers, including all collars. The parts of each joint outside the stated motion constraints are left ideal.

Give each plate its own radial follower along the positive world $x$ axis at its midplane. This is a rigid rod of radius $0.01$ extending from $x=R-1$ to the left border at $R+10$, joined to the plate there. Fix another such follower to the frame at height 0. The drum has outer radius $R$, extending in its own height coordinates from $-10$ to $40L+20$. All grooves below extend radially from radius $R-2$ to the surface. Use local drum azimuth $\phi$ and height $Z$, and set $v=-R\phi$ modulo $C$. At the world follower centerline $v=u$ and $Z$ is world elevation minus $s$.

For a plate with profile $p_i$, cut the band

$$
|Z-z_i-p_i(v)|<0.05.
$$

All profiles are between $-4$ and 8 and are 1-Lipschitz in unrolled distance. For the fixed pin cut the open $0.05$ neighborhood, in the maximum metric on the unrolled cylinder, of the following figure in $(v,Z)$ coordinates.

* The full circles $Z=0$ and $Z=-3$.
* The connecting segment $v=0$ between these heights.

The stops and layer spacings prevent a follower from entering any other band's height range. Looking at the point at $x=R-0.5$ inside each pin gives necessary inequalities for **any** legal configuration. If $b_i$ is the offset of plate $i$ and $d$ is the circular distance from $u$ to 0 then

$$
|b_i-s-p_i(u)|\le0.05,\qquad
s\le0.05\ \text{or}\ s\ge2.95\ \text{or}\ d\le0.05.
$$

Conversely, the exact centerline motions $b_i=s+p_i(u)$ with $(u,-s)$ on the figure fit. The portions of the rods inside radius $R$ have radius coordinate at least $R-1$, unrolled angular offset below $0.02$ and height deviation at most $0.01$. Lipschitz continuity keeps each rod within its groove, even at corners. This bounds physical backlash without assuming exact equality of follower and cam displacement.

## Scheduling without an unlocked instant

Index the plates within each program by $0\le j<N$ in sweep order. Give phase $j$ the interval

$$
I_j=[30+20j,50+20j].
$$

The phases tile $[30,C-30]$. Put $f_j(u)=\min(1,\operatorname{dist}(u,I_j)/4)$ using circular distance. Use these profiles on the two banks.

| Bank | Profile | Selected near |
|---|---|---|
| $X$ | $f_j$ | $s=0$ |
| $Y$ | $-3-f_j$ | $s=3$ |

On the common home plate use $p_L(u)=\min(8,\max(0,d-34))$. This gives the claimed slopes and ranges.

For $d\le30$ the common home plate is engaged. For $d\ge30$ the drum must be near exactly one of its two axial stops. On every $I_j$ its selected plate has offset of magnitude at most $0.10$. At a junction both consecutive plates constrain the collars. The unselected bank is clear. Changing banks requires going through the common home region. The common plate ramps only inside the first and last waypoint phases.

There is also room to move the counters. In the middle 8 units of a transfer phase, every other selected profile has $f=1$, the unselected bank is clear, and the common plate is clear. Hold the drum there while performing the transfer along its prescribed paths. At other times leave all counters at their waypoint positions. During each transition the outgoing and incoming cuts both accommodate these positions, and no third plate can obstruct them except the common plate at home. Rotating backwards traces the same legal motion in reverse. Move the selector at $u=0$ with all counters at home. The exact centerline motions above give a lift of every desired word from any centered labelling.

## Why all continuous play decodes

Collapse $d\le30$ to a single vertex. Map $30<u<C-30$ to the corresponding open arc of one of two loops, according to the axial stop selected, using $(u-30)/(C-60)$ as the arc coordinate. This projection is continuous. We read home when the controller is in this collapsed region. At every such time each label is within 3 of a uniquely determined slot. At a junction of phases it is within 3 of one set of each plate, which can only be a corresponding pair.

For one selected bank, index every prescribed set by the starting slot whose scripted counter uses it. At a phase interior the index followed by each actual counter is locally constant by separation. At boundaries it is still locally constant by the matching of the two guaranteed constraints, also for a turnaround there. Hence on any excursion in the open arc each counter keeps its index, irrespective of pauses, simultaneous motion or infinitely many local reversals. The two ends read that index respectively as its starting and destination slot. This argument starts with one label per slot and propagates that bijection. It does not require a long corridor to have room for only one counter.

For a finite interval of play starting and ending at home, the complement of the closed home times is a countable union of open excursions. A crossing from one end to the other costs a completed sweep. Only finitely many can occur by uniform continuity of the drum coordinate, since those ends are separated by 60 on the unrolled circle. A return to the same end leaves all slot readings unchanged. This holds even across accumulations of such returns. Between completed sweeps the readings on the closed home times are continuous into a finite set and agree on both ends of each complementary interval. Extending constantly across those intervals is continuous, hence constant. This proves the claim and the distance statement.

For example, on four slots choose $X=(0\,1)(2\,3)$ and $Y=(0\,2)(1\,3)$. Their group consists of the identity and the three double transpositions. A lone exchange $(0\,1)$ is impossible at home even if the first pair has physically completed its swap while the second is still waiting.

## Allowing the counters to tilt

Here is an alternative to ideal horizontal counter joints. It leaves the plate and drum joints as specified. It also explains where a tight geometric tolerance enters the model.

Take $B=20$, $H=40L+20$, $\alpha=1/(1000H)$ and $\epsilon=\alpha/10$. Place a solid floor slab between heights $B-1,B$ and a roof slab between $T=B+H+\epsilon$ and $T+1$, both over the whole board. The only roof opening is the radius $0.08$ cut along $G$. Add coaxial radius-2 end caps of thickness 1 to each stem with outward faces separated by $H$. Begin with the lower outward face at $B+\epsilon/2$, the upper one at $T-\epsilon/2$, and collars at their specified world heights. A radius-$0.02$ stem extension through the roof can carry a label and grip above it, for example a radius-1 ball centered 4 above the upper face. Upright scripted movements fit with clearance.

Measure the counter's planar position by the projection of the center of its lower outward face. Consider the first time any of these conditions fails on any counter.

* The reference point lies more than 5 inside the board border.
* Tilt $\beta$ of its axis from upward vertical is less than $\alpha$.
* The lower and upper face centers lie respectively within $0.25$ of $B$ and $T$ in height.

At and before such a time all cap projections are inside the board. The lower face center height $b$ satisfies $b\ge B+2\sin\beta$ since its lowest point cannot pass through the floor. The upper face center height $a$ satisfies $a\le T$. Indeed the projection of that face contains a disk of radius $2\cos\beta$. In it take a radius-$0.2$ disk centered one unit uphill from the projected center, or in any direction for zero tilt. Some point of this disk avoids the roof slit by the thin-strip argument. Its height is at least $a$ and less than $T+1$. A center above $T$ would therefore penetrate the roof.

It follows that

$$
H\cos\beta+2\sin\beta\le H+\epsilon.
$$

At $\beta=\alpha$ this fails, using $1-\cos\alpha\le\alpha^2/2$ and $2\sin\alpha\ge\alpha$. Also $b-B$ and $T-a$ are nonnegative and sum to at most $\epsilon+H\alpha^2/2<0.01$, excluding a height exit. Every axial point between the caps drifts horizontally by at most $H\sin\alpha\le0.001$ from the reference point and vertically by less than $0.01$ from its intended height.

An ordinary collar contains a radius-$0.30$ ball on its axis at the nominal center. For the common collar use such a ball at the axial point with intended height $z_L+s$. Every guaranteed active plate cuts its ball within $0.11$ of the ball center in height, so the cut contains the radius-$0.20$ disk needed by the separation test. Thus the counter stays within 3 of a prescribed set, excluding the border exit too. This proves the decoding argument for arbitrary independent rigid counter motions. It gives a positive clearance for each finite size, shrinking with stack height.

## Context and limits

[Wilson's graph puzzle](https://www.sciencedirect.com/science/article/pii/0095895674900987) studies the group generated by free single-vacancy moves. [Ghrist](https://arxiv.org/abs/math/9905023) studies configurations of independent agents on graphs. Our [star display](../words/braid_family.md) prescribes transfers by a script. Here a shared drum and masks enforce the script geometrically even though the counters themselves are hand moved.

[Van Deventer's Topsy Turvy](https://www.youtube.com/watch?v=H8ZcYvU0sLY) demonstrates a physical Mathieu group puzzle. [Sun and Zheng](https://www.cs.columbia.edu/cg/twisty/) design interlocking rotational mechanisms. [Cheng and coauthors](https://sutd-cgl.github.io/supp/Publication/projects/2021-SIGAsia-3DCamMech/index.html) synthesize composite cam-follower motion. The specific claim here is the two arbitrary slot permutations with a proof covering all continuous returns. Priority is unestablished.

The linear number of masks hides quadratic total collar count. No assembly sequence, fabrication, friction analysis, jam-free operation from every partial pose, hands-on validation or Lean verification is claimed. Preserving endpoint permutations does not classify the full configuration space up to homotopy. An extra admissibility rule on the words, for example a requirement to use only three prescribed scans, would need its own enforcement.
