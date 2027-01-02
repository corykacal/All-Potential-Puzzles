# Constructing open slots directly on discs and sliding plates

**Purpose.** Turn one [height score](../travel/height_bounds.md) into two different flat mechanisms. The slot boundary consists only of lines and circular arcs. Its open end belongs to the outer perimeter. The construction needs neither a mesh Boolean operation nor a general-purpose buffer library. This note gives design equations and proposed acceptance tests. It is not a print report.

Use the three [reference profiles](../tracks/dial_transfer.md) and their [Crescent window sets](../tracks/crescent.md). The proofs of the crossing counts concern stations, gates and observations. The dimensions below enter only when choosing a realization.

## Geometric assumptions

All dimensions are in millimeters. The main track is the sweep of a radius-$w=2.2$ circle along one centerline. A round pin of radius $p=1.8$ has 0.4 nominal clearance on each side in a straight section. Choose a flat plate of uniform thickness, provisionally 2.4. Extruding its complete planar outline vertically creates no roofs over the cutouts. Print plates separately, all with the same marked side up.

| Feature | Rotating disc | Translating plate |
|---|---|---|
| Level $h$ | $R_h=20+7.2h$ | $Y_h=18+7.2h$ |
| Run at tick $j$ | Radial spoke at $j\cdot15^\circ$ clockwise from up | Vertical line $x=4j$ |
| Turn | Increasing-angle circular arc | Rightward horizontal segment |
| Release | Rim radius $D=55$ | Top edge $y=53$ |
| Windows | Radius 1.05 on radius 13.6 | Radius 1.05 at $y=10.5$ |

The reference headings increase strictly from tick 0 to at most 19. Every turn reverses the radial or vertical direction. Merge consecutive runs in the same direction before construction. These formulas assume no internal branches, self-crossings or changes in the sense of a turn. For another score, reject any embedding that fails the checks below. Change the embedding scale or routing without discarding the score.

## Two exact walls for the polar slot

Take physical $+y$ up in the finished top view. Define the outward and clockwise tangent directions

$$
e(a)=(\sin a,\cos a), \qquad f(a)=(\cos a,-\sin a).
$$

Use radians in the formulas. Unwrap headings in order before taking differences. Name the two walls by $\sigma\in\{-1,+1\}$, each traced from the closed start to the exit. On a spoke at angle $a$ traversed with radial sign $s\in\{-1,+1\}$, its wall is

$$
P_\sigma(z)=z e(a)+\sigma s w f(a).
$$

Here $z$ is the projection along the spoke. It is **not** the distance from the disc center. The next junction specifies exactly where to stop the straight segment. At a turn of radius $R$ from $a$ to $b>a$, denote the incoming direction by $s$ and the outgoing one by $-s$. Write $A=Re(a)$ and $B=Re(b)$.

### Inside corner on wall $\sigma=s$

At the incoming end the line is $z e(a)+w f(a)$. Its intersection with the offset circle of radius $R-sw$ gives

$$
z_*=\sqrt{R^2-2sRw},\qquad
\delta=\arcsin\left(\frac{w}{R-sw}\right).
$$

End the incoming line at $z_*$. Follow $(R-sw)e(t)$ for $a+\delta\le t\le b-\delta$. Begin the outgoing line at $z_*e(b)-w f(b)$. The joins are sharp intersections of the offset primitives. Rounding this corner again changes the swept region. On an inward approach $s=-1$, the inside corner uses the **larger** radius $R+w$.

### Outside corner on wall $\sigma=-s$

End the incoming line at $A-w f(a)$. Follow the three arcs in order.

1. $A+w[-f(a)\cos u+s e(a)\sin u]$ for $0\le u\le \pi/2$.
2. $(R+sw)e(t)$ for $a\le t\le b$.
3. $B+w[s e(b)\cos u+f(b)\sin u]$ for $0\le u\le\pi/2$.

The outgoing line starts at $B+w f(b)$. The two quarter-circles are centered at the original path corners and are tangent to the adjoining walls. At a peak the smaller circular wall is trimmed. At a valley the larger one is trimmed. This is the boundary of the swept disk because the inside offsets meet before either reaches the centerline corner and the uncovered outside quadrant is exactly part of its radius-$w$ disk. This local argument requires the nonincident separations below.

### Close the start and open the exit

The first and final runs point outward. For $S=R_0e(a_0)$ connect the start of the minus wall to the start of the plus wall by the semicircle

$$
S+w[-f(a_0)\cos u-e(a_0)\sin u],\quad 0\le u\le\pi.
$$

At final heading $a_f$ continue each parallel wall to $z_D=\sqrt{D^2-w^2}$. Its rim angle is $a_f+\sigma\arcsin(w/D)$. For the reference disc $z_D\approx54.956$ and the angular half-opening is about 2.292°. Leave the short arc between the two exit points **absent**.

One continuous perimeter starts at the plus exit, travels the long rim clockwise to the minus exit, follows the minus wall backward, traverses the start cap and follows the plus wall forward. Use signed area to orient the final polygon consistently. No separate hole or wall closes the slit. The pin needs center radius greater than $D+p$ for complete physical release.

## Dimensional tests before meshing

| Test | Reference result |
|---|---|
| $R>2w$ and $b-a>2\delta$ at each turn | Smallest turn radius 27.2. Even using the worst sign there, $\delta<5.05^\circ$ versus a minimum 30° turn. |
| Positive straight lengths after both trims | Each absolute trim $\lvert R-z_*\rvert$ is below 2.30. Two such trims consume less than 4.60 of a 7.2 pitch. Check the first and final strokes against the cap and lip separately. |
| Nonincident centerlines more than $2w$ apart | Distinct radii at least a pitch apart leave 2.8 of material. An angular separation of 30° at radii at least 20 gives centerline distance at least $40\sin 15^\circ>10.35$. |
| Optical isolation | Start radius minus slot radius is 17.8. Window outer radius is 14.65. Adjacent window centers are $27.2\sin 7.5^\circ$ apart, leaving more than 1.45 between holes. |
| Solid rim before exit | Last turn outer extent 51.0. Outer gate strip ends at 52.9. Keep even the bottoms of identification notches past this strip, with room for error. |

The angular bound follows by writing the squared distance as $(r_1-r_2)^2+4r_1r_2\sin^2(\Delta/2)$ with the shortest circular separation $\Delta$. For the listed scores, nonincident pairs either have disjoint angular ranges separated by a heading gap, or are separated radially. Check the wraparound interval as well. Include cap disks in these tests. For more general routings minimize over each pair of closed centerline primitives instead of checking endpoints alone.

For the signed tally, a shallow V at A tick 0 and C tick 9 provides a visible edge cue. Replace the rim arc at mark angle $c$ by the two segments through $De(c-\eta),(D-d)e(c),De(c+\eta)$. With $\eta=1.5^\circ$, $d=0.5$, the width is about 2.88. Since $D\cos\eta\ge D-d$, the minimum flank radius is the tip radius 54.5. Confirm the mark interval misses the mouth and any face partition seams. Color or label the upper faces to prevent accidental reversal.

## A second physical medium with the same station graph

Use rectangular cards with local $-34\le x\le110$ and $0\le y\le53$. The footprint is 144 by 53 per card. Keep their bottom edges parallel and registered, allow independent horizontal translation, and move the main pin vertically along world $x=0$. At local tick $u$ slide that card left by $4u$. Full travel of 19 ticks is 76. Leave working space from $x=-110$ to $110$.

Use constant $e=(0,1)$ and $f=(1,0)$. A vertical run at $X=4j$ has walls $x=X+\sigma sw$. At a turn from $X_a$ to $X_b$ at height $Y$ use the following replacement for the circular formulas.

- The inside wall goes from $(X_a+w,Y-sw)$ to $(X_b-w,Y-sw)$.
- The outside wall uses the same two quarter-circle formulas with $A=(X_a,Y)$, $B=(X_b,Y)$ and the constant basis. Join them by a horizontal line at $Y+sw$.
- Use the same lower semicircle at $(0,18)$. Terminate the final walls on $y=53$ at $X_f\pm w$. Follow the rest of the rectangle around the long way.

Here the shortest horizontal run is 8, leaving 3.6 after trimming. The vertical pitch again leaves 2.8. Apply the [finite-strip proof](../tracks/dial_transfer.md) with $y$ in place of radius. In each slab distinct station intervals are at least 8 apart. A full strip crossing changes all three heights together. At a turn, horizontal translation to the next vertical run is free in the crossing metric. This proves transfer under the stated guidance, including a fixed direction for the pin and no axial withdrawal.

**Optional alignment hardware.** A horizontal stadium-shaped through-slot of radius 2.2 about the segment from $(-25,4.5)$ to $(101,4.5)$ accepts a pair of fixed radius-1.8 posts at $(\pm24,4.5)$. Across the intended stroke their local center coordinates lie between $-24$ and $100$. This gives 1 mm of longitudinal reserve at each end. The lower wall is 2.3 thick, and the gap from the guide to the lowest window edge is 2.75. Mount both posts below the viewing band, leaving that band unobstructed.

Two separated posts reduce yaw. Clearance still permits drift, so test the actual rotation and vertical registration. A straight fence and a center reference line may suffice for a player-guided version. These are proposals, not a claim that the two posts alone enforce the ideal constraints.

### Repeat the optical pattern along a line

Write $M_i$ for the original plate's tick mask. Cut a radius-1.05 hole at $(4j,10.5)$ for each integer $-7\le j\le26$ satisfying $(j+12)\bmod24\in M_i$. Use a reader at horizontal offsets $4\{-7,-4,0,4,7\}$ from the common pin line. These are the five target ticks shifted by $-12$ and rescaled. The occupied local ticks on the reference cards are

| Card | Window ticks |
|---|---|
| A | −3, 2, 5, 9, 13, 16, 21, 26 |
| B | −6, −4, −1, 9, 12, 14, 16, 18, 20, 23 |
| C | −5, −2, 0, 2, 4, 6, 9, 14, 19, 22, 24, 26 |

At integer heading $u$ the local hole for target tick $d$ must have $j=u+d-12$. The clipped range contains all such positions for $0\le u\le19$. The test is exactly $u+d\bmod24\in M_i$, retaining the unique oriented checkpoint $(9,16,2)$. Use only the specified reader positions. Counting any five flashes anywhere on a sliding card is a different objective.

For finite widths, a same-height horizontal slice of the pin extends $p$ to either side. The nominal center deviation from its assigned interval is at most $w-p=0.4$. Adding 1.05 of aperture uncertainty gives 1.45, less than half the 4 mm tick spacing. Each of the five rays therefore identifies the same integer shift within a layer, and the shift belongs to its station interval. Include guide and reader error before applying this argument to loose hardware. For the signed tally use edge marks at local $x=0$ on A and $x=36$ on C. On the 3–4 strip the possible C minus A headings never reach $-15$, so equality of those marks realizes the same two events as the circular comparison modulo 24.

## Triangulation by simple face partitions

The following partitions use only true cuts and auxiliary seams. The seams disappear when the caps are joined. Keep one coordinate and vertex index for each shared point.

**Disc.** Place an auxiliary polygonal circle at radius 16.2, clear of the window annulus and the start cap. Split the annulus between the hub bore and this seam along all 24 tick rays. A window centered on a ray then contributes one semicircular notch to each adjoining wedge. Every wedge is a simple polygon with at most two such notches. Split the outer band along tick rays 20 and 22. Both pass through uninterrupted material on these scores. The large sector has the open track as part of its boundary and the smaller one is plain. Synchronize the arc subdivisions where the wedges meet the outer band. This gives 26 simple polygons without a bridge across a hole.

**Sliding plate.** Split into horizontal bands at $y=8$ and $y=13.5$. Split the lower band again through the guide centerline at $y=4.5$, and the window band at $y=10.5$. Each auxiliary cut divides the corresponding apertures into boundary notches. The upper band contains the open main track. With a guide there are five simple polygons.

Triangulate each face with an orientation-aware method such as [Eberly's ear clipping](https://www.geometrictools.com/Documentation/TriangulationByEarClipping.pdf). Reject a diagonal crossing the boundary or passing through an unaccounted vertex. Preserve every subdivision of a shared edge on both sides. For near-collinear cases use consistent quantized inputs with exact orientation signs or [adaptive predicates](https://www.cs.cmu.edu/~quake/robust.html). Report any collapsed wall, self-intersection or triangulation failure. Never fill an unresolved region with a fan through a concavity.

Extrude the planar triangulation. Orient top faces counterclockwise in physical coordinates and reverse them at the bottom. Build vertical walls **only** along the edges having one incident planar triangle. Every artificial seam must already have two opposite incidences. [Clipper's offset documentation](https://angusj.com/clipper2/Docs/Units/Clipper.Offset/Classes/ClipperOffset/_Body.htm) provides background on open-path ends and joins. The direct formulas above use the special orthogonal structure of this family.

## Checks for a future exporter

1. For an arc of radius $r$ limit its chord angle $\Delta$ by $r(1-\cos(\Delta/2))\le\epsilon$. At 55 mm, steps no larger than 2° keep the sag below 0.0084 mm. Use bounded error for the slots, rounded corners, rim, bore and windows. Keep all analytic endpoints, including junctions and seams, in the sampled loops.
2. Check positive wall lengths, nonincident separations and nonintersecting loops after quantization. Recheck the actual polygonal void against the full swept pin, including inside corners, caps and the exit. Track inward and outward approximation errors separately.
3. For an independent area check, an oriented line $P\to Q$ contributes $(P\times Q)/2$ and an arc centered at $C$ with signed counterclockwise sweep $\omega$ contributes $[C\times(Q-P)+r^2\omega]/2$. Here $\times$ is the scalar planar determinant. A chord replacement changes the signed area by $r^2(\Delta-\sin\Delta)/2$ per segment. Compare with the summed triangle area and with signed mesh volume divided by thickness.
4. Require a single connected, closed, oriented, non-self-intersecting surface with a circular link at each vertex and two opposite uses of every edge. With $k$ isolated through-holes the expected Euler characteristic is $2-2k$. For A, B, C the hub and disc windows give $-12,-14,-16$. The sliding plates with their guide slots give $-16,-20,-24$. The open track and edge notches add no handles.
5. Test actual plate skew, pin engagement, optical alignment, travel to full release and reset. The ideal proof relies on guidance and aperture isolation. Slicer acceptance alone cannot validate them.
