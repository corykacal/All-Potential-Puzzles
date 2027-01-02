# Cam Bank · four sliders and four rotating shafts

**Move sliders 1 and 2 to the right. Leave 3 and 4 on the left when you finish.** Start with all four on the left. It looks like a two-move task. The four shafts force a unique shortest sequence of **six** slider flips. Turning two shafts together or pausing a slider halfway cannot bypass the obstruction.

Each shaft checks three conditions. Turn it to point at one condition that is currently true. Before moving a slider, find a condition on each shaft that will stay true throughout the move. The lobes and pads enforce the rule through contact.

This is an ideal rigid-body design. The dimensions specify the moving contacts. Bearings, guides, handles, assembly, material strength and print trials need separate validation. The [layout and verification program](../../lab/cam_bank.py) concerns the mathematical mechanism. The [crossbar](../universal/crossbar.md) uses pairs of translating coordinates. Here one rotating coordinate can check three different sliders.

## Try the four-slider puzzle

Each slider travels 24 mm. Left means zero and right means one. A positive number on a shaft asks for the named slider to be on the right. A negative number asks for the left. At least one entry on **each** shaft must be true.

| Shaft | 0° | 120° | 240° |
|---|---:|---:|---:|
| A | 1 | 2 | −3 |
| B | 1 | −2 | 3 |
| C | −1 | 2 | 4 |
| D | −2 | 3 | −4 |

For a paper version, use four counters on left/right tracks and mark one true entry per shaft. A shaft can turn between two true entries along the shorter arc. Move just one slider per flip, keeping the chosen entries true. Start at angles $(240°,120°,0°,0°)$. The following section explains why allowing genuinely continuous motion preserves this challenge.

### Route and independent check

Number a setting by adding the weights $1,2,4,8$ of the sliders on the right, in slider order. Thus 0 is all left, 3 has sliders 1 and 2 right, and 8 has only slider 4 right. The table gives shaft angles to set **before** each flip. Use the short turn when changing an angle. At the finish the shafts may remain on any true entries.

| From | Move | A | B | C | D | To |
|---:|---|---:|---:|---:|---:|---:|
| 0 | 4 right | 240° | 120° | 0° | 0° | 8 |
| 8 | 1 right | 240° | 120° | 240° | 0° | 9 |
| 9 | 3 right | 0° | 120° | 240° | 0° | 13 |
| 13 | 2 right | 0° | 0° | 240° | 120° | 15 |
| 15 | 4 left | 0° | 0° | 120° | 120° | 7 |
| 7 | 3 left | 0° | 0° | 120° | 240° | 3 |

Run `python -B lab/cam_bank.py --moves` from the project root to print the turns and full strokes. Shafts 1 through 4 correspond to A through D. With no option the program prints the nominal layout. Use `--example` for its input triples and route.

There are nine legal settings. The following sets give all distances from the start in the graph of single flips.

| Flips | Settings |
|---:|---|
| 0 | 0 |
| 1 | 8 |
| 2 | 9 |
| 3 | 13 |
| 4 | 15 |
| 5 | 7, 14 |
| 6 | 3, 6 |

Only 7 in the preceding layer can reach 3. All earlier layers are singletons, proving uniqueness of the shortest **slider sequence**. The turns and their timing need not be unique.

| Shaft removed | Minimum flips | A shortest route |
|---|---:|---|
| A | 4 | 0, 4, 6, 7, 3 |
| B | 2 | 0, 2, 3 |
| C | 2 | 0, 1, 3 |
| D | 4 | 0, 8, 9, 11, 3 |

The counts were checked independently by enumerating the 16 bit masks, testing the signed triples directly and joining masks differing by one weight bit. Starting with one empty route at 0, add the counts of all predecessors one layer earlier. Repeating with each triple omitted gives one shortest route in each of the four modified puzzles. Removing any shaft weakens this particular challenge.

## The moving geometry

The same construction works for any finite list of triples with **three distinct sliders per triple**. Each entry is a *literal*, meaning a request for one slider to be at one specified end. A triple is also called a clause. Any one of its literals suffices.

Use millimeters. With numbering starting at 1, set $X_j=64(j-1)$ and $Y_i=8(i-1)$. Let $q_i\in[0,24]$ be the horizontal displacement of slider $i$. The shaft angles are independent and can turn freely around a full circle. Detents are angle references. They impose no forbidden intermediate angles. The ideal mechanism allows boundary contact and forbids overlapping interiors.

| Part | Placement |
|---|---|
| Slider $i$ | One horizontal row along $x$, centered at $Y_i$ with successive rows 8 apart. Keep the supporting bar at or below $z=-6$ and its width inside its own row. |
| Shaft $j$ | Axis parallel to $y$, at $(x,z)=(X_j,0)$, successive shafts 64 apart in $x$. Radius 0.5. |
| Raised pad for an occurrence | Rectangular solid with $x$ half-width 17, $y$ half-width 2 about $Y_i$, and $-6\le z\le-1.5$. Its center in $x$ is $X_j+q_i$ for a positive literal or $X_j+q_i-24$ for a negative literal. |
| Lobe for that occurrence | A rounded tube of radius 0.5 around a radial segment of length 4 at $y=Y_i$. Assign the literal an angle $\theta$ from $0°,120°,240°$ in the listed order. |

At shaft angle $\phi$, the lobe centerline is

$$
(X_j+t\sin(\phi-\theta),\ Y_i,\ -t\cos(\phi-\theta)),\qquad 0\le t\le4 .
$$

Take the solid within distance 0.5 of this segment, including rounded ends. At its selected angle the lobe points straight down. The pad is centered directly below the shaft when the literal is false and shifted by 24 in one direction when it is true.

The spacing matters. Two pads on the same slider have a common displacement. Even opposite signs on neighboring shafts leave at least $64-24-34=6$ between their facing edges. Separate rows leave 4 between pads. A lobe reaches at most 4.5 horizontally from its shaft, while a pad belonging to another shaft cannot come closer than $64-24-17=23$. The bar below the pads clears the lowest lobe by 1.5. The bare shaft clears each pad top by 1. A real support structure has to respect these swept volumes and prevent lift, roll and lateral slip.

## Reachability theorem

A registered configuration has every slider at an endpoint and every shaft on an entry that is true there. Form the graph of legal bit settings, with edges between settings differing in exactly one bit.

**Two registered configurations can be joined by continuous collision-free motion if and only if their settings are connected in the single-flip graph.** The continuous side allows simultaneous motion, reversals and pauses. The theorem places no restriction on which true entries are used at either endpoint.

### Why simultaneous motion cannot skip a forbidden setting

Round each slider to its nearer endpoint. Permit both choices at 12. At any shaft angle some entry is at angular distance at most 60°. Consider its lobe. If that literal were false under the rounding, the pad center would be at most 12 horizontally from the shaft.

The tip center is then within $12+4\sin60°=12+2\sqrt3<17$ of the pad center in $x$. It is centered in the row and lies between $z=-4$ and $z=-2$. This is strictly inside the pad. Such a configuration is impossible. **Every nearest entry on every shaft must be true under every nearest rounding**, including simultaneous ties.

For each bit setting take its closed product of nearest half-intervals. On a continuous path the nonempty preimages of these cells form a finite closed cover of the time interval. Their intersection graph is connected. Otherwise two disjoint finite unions of closed sets would separate the interval. At a shared time, all bits on which the two settings differ are tied. Flipping these bits in any order gives only other nearest roundings at that same time, hence only legal settings. Replacing the cell changes by these single flips gives a graph path. This proof does not require counting how often a slider crosses its midpoint.

### Why every legal flip can be made

Consider adjacent legal settings differing on slider $i$. Each shaft has at least one literal true at both settings. For a shaft using $i$, its one occurrence of $i$ is false at one endpoint, where some other literal must be true. That other literal is unchanged. This is where distinct slider identities within the triple matter.

At an endpoint a true pad clears the entire rotating lobe by at least $24-17-4.5=2.5$ horizontally. Turn each shaft from its current true entry to a common true entry along the shorter arc. If the entries differ, the third is at least 120° away throughout. Its lobe points horizontally or upward enough that the entire tube stays at or above $z=-0.5$, clearing the pad. If no turn is needed the other two lobes are both 120° away.

Hold all shafts at their common entries and slide $i$ through the full 24 mm. The selected pads do not move. The unselected lobes remain clear. Iterate and finally turn to the requested true entries. This supplies actual motions for the graph path.

### No stranded intermediate configurations

In the nominal geometry every feasible pose can first move all sliders to any nearest endpoints with the angles held fixed. Moving a pad toward its false position leaves the entire lobe's horizontal projection inside the pad's width because $12+4.5<17$. Any existing clearance therefore comes from the vertical or transverse geometry, which does not change. A pad moving toward true starts at least 12 away in center displacement and moves farther from every lobe point. Neither operation creates an overlap.

For a false pad at an endpoint the lobe is forbidden precisely when the angular distance from its entry is less than

$$
\theta_*=\arccos(1/4)\approx75.5225°.
$$

Indeed the downward reach is $0.5+\max(0,4\cos(\phi-\theta))$ and the pad top is 1.5 below the axis. Two false entries have overlapping forbidden arcs since $2\theta_*>120°$. With one or two false entries the remaining angular set is one closed arc containing the true detents. With none false the full circle is available. Every shaft can consequently turn to a true entry. Together with the theorem this identifies the path components even when the initial pose is between marks.

## What six flips mean in a continuous mechanism

A clock counting every raw crossing of 12 could chatter if a player shakes a slider near the midpoint. A precise alternative is a two-threshold counter. Initialize at the registered start. Switch a reported zero to one on reaching 12.5, and a reported one to zero on reaching 11.5. Hold the previous report between those thresholds. Charge one flip per changed slider, including each member of a simultaneous change.

This counter gives **exactly the graph minimum** between registered endpoints. Anywhere in the band $[11.5,12.5]$ either bit may be reported. The collision argument still works because $12.5+2\sqrt3<17$. Thus every reported state is legal. At a simultaneous change every intermediate ordering also gives legal states. Each successive change of the same slider requires at least 1 mm of travel between threshold events. Uniform continuity on a compact time interval rules out infinitely many such changes per slider. Conversely each lifted graph flip changes the counter once. The six-flip result uses this score or the paper rules. It does not assert a minimum travel distance, force, duration or number of hand gestures.

## Tolerances and a sharp failure

### A conservative geometric certificate

Keep the prescribed degrees of freedom and registration. Suppose each actual moving solid contains the nominal solid eroded by $e$ mm and is contained in its dilation by $e$ mm, at every pose. This requires material in the interior as well as a bound on protrusions. Apply the bounds to complete rigid parts, with pads bonded to their bars and lobes to their shafts. Assume supports and all nonworking features retain their separate clearances.

For $e<0.5$ the two directions of the registered reachability theorem and the two-threshold score still hold. At a forbidden nearest choice, the open ball of radius 0.5 about the tip center lies in both nominal bodies. Even at 12.5 the horizontal margin exceeds 1, the vertical margin is at least 0.5, and the transverse margin is 2. A positive common interior survives erosion. Every prescribed lift keeps distinct working parts at least 1 apart, so their dilations remain disjoint. The certificate does not cover additional degrees of freedom, internal voids violating the erosion requirement, bending shafts, loose guides or friction.

### Independent angular indexing error

Now keep the exact solid dimensions but allow each lobe's downward angle to have its own error of magnitude at most $\gamma$. Nominal detents are unchanged. The exact universal threshold for the registered result is

$$
\gamma<\theta_*-60°\approx15.5225° .
$$

Below this threshold a nearest nominal entry is within $60°+\gamma$ of the actual downward direction. The tube still reaches strictly into a false pad. Throughout the transition band the pad spans its lateral projection. During the prescribed lifts every inactive lobe that could obstruct the motion stays at distance at least $120°-\gamma>90°$ from downward. Thus the same proof applies.

With both sources of error a sufficient condition is $0\le e<0.5$ and

$$
2e<4\cos(60°+\gamma)-1,
$$

where $0\le\gamma<30°$ and $e$ is in millimeters. Apply the erosion and dilation bounds around the phase-shifted shapes. The vertical overlap at a forbidden tip exceeds $2e$, so a point in the interior of the eroded tip ball still lies inside the eroded pad. Horizontal and transverse margins at the tip center exceed $e$. The lifts still have the nominal 1 mm working gap.

### A counterexample at equality

Use four triples on three sliders $x,y,z$.

| Shaft | 0° | 120° | 240° |
|---|---|---|---|
| 1 | −x | y | z |
| 2 | −x | y | −z |
| 3 | x | −y | z |
| 4 | x | −y | −z |

Together they force $x=y$. Thus $(0,0,0)$ and $(1,1,0)$ are legal but no sequence of legal single flips joins them.

On shaft 1 alone put the actual downward angles at $-\gamma$, $120°+\gamma$ and $240°$. Take $\gamma=\theta_*-60°$. At the nominal angle 60° the first two lobes just touch the tops of centered false pads. The third points upward. All three pads can now move past.

1. Keep shafts 2 and 4 at their true $-z$ entries. Set shaft 3 to $-y$.
2. While $-x$ is true, turn shaft 1 from 0° to 60°. Hold it there.
3. Move $x$ right. Both $x$ and $-y$ are now true, so turn shaft 3 from $-y$ to $x$.
4. Move $y$ right. Turn shaft 1 to the nominal 120° entry for $y$.

The physical path joins the two settings. At equality it relies on tangency, which the stated contact convention permits. Increasing these errors slightly gives strict clearance. Common rotation of an entire shaft's three lobes is a different perturbation from changing their separation.

## Separate result · what happens to loops?

The preceding reachability proof is elementary and independent of this section. **In the nominal model, forgetting the shafts can lose whole loops of motion even though it preserves components.** Here the angle coordinate is a circle and a full turn stores no hidden winding. Contact is allowed. The following statement concerns homotopy of the ideal configuration space, without any tolerance claim.

Let $K$ be the union of faces of the unit Boolean cube for which all corner settings satisfy the clauses, including single vertices. In any such face each clause has a literal fixed true throughout. Otherwise set all its unfixed literals false at once, possible because its three variables are distinct. This would produce a forbidden corner. Define a continuous map $g$ from physical poses into $K$ by applying to each slider, in millimeters,

$$
g_i(q)=\min(1,\max(0,q_i-11.5)).
$$

The two-threshold argument guarantees that all corners selected by the coordinates strictly between 0 and 1 are legal. More precisely, the nearest entry on each shaft must be true outside the transition band. Thus the map lands in $K$.

**Claim.** This map is a homotopy equivalence exactly when no legal setting makes all three literals of any single clause true.

If such a setting exists, keep it fixed and rotate that shaft once. Projection onto its angle circle gives a loop of winding one, so the loop cannot contract in the full physical space. Its image under $g$ is constant. In the four-slider example, setting 3 makes all three entries of A true. A full turn there exhibits this loss directly.

For the converse, cover $K$ by the closed nearest-half cells of its legal vertices. Any nonempty intersection has a common center obtained by setting the coordinates on which the vertices differ to $1/2$ and fixing the others to the shared endpoints. It contracts to that point by straight interpolation. Indeed every point in the intersection belongs to a cube of $K$ containing that center. The same intersections occur in the physical cover by the inverse images of these cells. Necessity follows from $g$. Conversely realize the center with its varying sliders at 12 and all others at the prescribed endpoints. Select one fixed true literal per clause.

Each nonempty intersection of the physical cover contracts as well. Move every slider on which the vertices agree to the shared endpoint and keep all tied sliders at 12. The no-stranding argument preserves feasibility throughout. At the result, a tied slider blocks both signs as a centered false pad would. Each clause has at least one fixed true entry. Under the hypothesis it also has at least one false or tied entry. The allowed shaft coordinates therefore form a product of closed arcs. Contract them to chosen true detents.

Both covers are finite good closed semialgebraic covers of compact semialgebraic spaces. To see this, use unit-circle coordinates for angles. The lobe centerline then has polynomial coordinates in the shaft coordinates and the segment parameter. Excluding interior intersections is a closed semialgebraic condition by real quantifier elimination. The domains are compact. The covers have the same nerve and $g$ respects the indexing. The natural homotopy equivalences of [Bauer, Kerber, Roll and Rolle, Theorem 4.10](https://arxiv.org/pdf/2203.03571#page=29) therefore imply the claim.

**A finite description even when loops survive.** Refine the physical cover by specifying one nearest detent on each shaft as well as the nearest bits. Label a set by a legal setting and one selected true literal per clause. A collection of labels has nonempty intersection precisely when at most two different detents per shaft occur and every selected literal is true at every listed setting. For necessity use simultaneous nearest rounding. For sufficiency take the same center sliders as before, choosing the selected detent where it is fixed and the midpoint of the shorter arc where two detents occur. The remaining third lobe then points upward.

These intersections are contractible. After the slider contraction a shaft with two prescribed nearest entries is fixed at their midpoint. With one prescribed entry, the allowed part of its closed 120° sector is an interval. The false lobes can only trim its two ends, leaving the selected detent. Contract each interval. The same nerve theorem now gives the full homotopy type from a finite complex of compatible labels. Compare the [crossbar retraction](../universal/crossbar_retract.md), where a different contact geometry allows the slider cubes alone to describe the motion.

The same nine settings need no cam. [Four straight bars](../bars/idle_loop.md#the-cam-bank-without-cams) with eleven positions have a unique nine-step play. The idle turn of a shaft with three conditions cannot be avoided by any other exact mechanism whose parts have one coordinate each, see [the loop that changes nothing](../bars/idle_loop.md).
