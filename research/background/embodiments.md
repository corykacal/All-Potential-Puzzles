# One track problem in several physical forms

**Research designs, unbuilt.** The mathematical link is one shared scalar. A moving strip can encode it as displacement, a disc as radius, a set of eyes as altitude and a balance as a pair of zero moments. The first question for any version is whether it realizes the same legal walks. A second question is whether the player can observe the same clues.

The checkpoint sections give away a solution. See [precedents](precedents.md) for historical mechanisms, [the contract](model_contract.md) for the evidence required to transfer a claim and [the dial analysis](../tracks/dial_transfer.md) for the full gate and winding rules.

## A common rule and a tolerance bound

Each track is a path of integer heights in steps of +1 or −1. A position is an **index** along the path. Several indices may have the same height. A beat moves one edge along every track, all gaining or all losing one height unit. Local travel within a connected, constant-height turn costs zero. The plain mission starts at the first indices and stops at the common exit.

Realize each edge by a continuous monotone segment. Assume there is no way to jump between nonadjacent segments. Normalize one height unit to 1 and call the continuous readings \(s_i\). Exact synchronization means all readings agree. The following weaker condition is enough to project a traversal onto a walk.

\[
\max_i s_i-\min_i s_i < 1
\quad\text{throughout the motion.}
\]

Let \(m=(\max s_i+\min s_i)/2\). Count changes between adjacent open bands centered on integers, using half-integer thresholds. A touch followed by retreat costs zero. If a traversal dwells on a threshold, compare the bands before and after. Assume finitely many changes and start and finish in their intended bands.

- In band \(k-1/2 < m < k+1/2\), every reading lies strictly between \(k-1\) and \(k+1\). Each track stays in a connected portion containing exactly one vertex at height \(k\), with a flat turn counted as one vertex. Two distinct such vertices on that path are separated by a visit to a neighboring level.
- At \(m=k+1/2\), every reading is strictly inside an edge from level \(k\) to \(k+1\). Its identity cannot change while dwelling there. A band change therefore moves all projected indices by one along legal edges in the same height direction.
- Conversely, if exact co-height travel and the necessary turns are physically available, follow each selected edge at the same fractional progress. This lifts the walk with the same beat count.

The bound is strict. At spread 1 a follower can reach a turn while another is still at the previous level. The argument transfers the beat count only. Additional guards, observations, effort and motion-dependent costs require separate checks.

## Straight strips and turning discs

A straight realization uses independently sliding cards in parallel guides. Each card has a continuous cut path. Draw changing heights vertically and turns horizontally. A horizontal crossbar carries a separate pin for each card and moves vertically. Moving the bar advances the common height. Sliding a card at a turn selects the next branch. Exchanging moving guides and followers can preserve their relative motion. Travel stops, friction and possible collisions still need checking.

For the rotary realization, map vertical travel to radius and horizontal travel to heading. Thread one upright pin through independently rotating, concentric discs. Each vertical leg becomes a spoke. Each turn becomes a circular arc between successive headings. A common rotation changes no relative heading. The following candidate uses 24 sectors per turn, counted clockwise in local disc coordinates.

| Disc | Heights from start through turns to exit | Spoke headings in sectors |
|---|---|---|
| A | 0, 4, 1, 4, 1, 4, 3, 5 | 0, 3, 6, 9, 13, 15, 19 |
| B | 0, 3, 2, 3, 2, 3, 2, 5 | 0, 4, 6, 9, 11, 13, 16 |
| C | 0, 3, 1, 4, 1, 3, 1, 5 | 0, 3, 6, 9, 12, 15, 18 |

**Example of a dimensional check.** Assume exact concentricity, no tilt and a rounded slot cut within 2.2 mm of its centerline. Put level \(k\) at radius \(20+7.2k\) mm. A 3.6 mm pin has 0.4 mm nominal radial play per side in a 4.4 mm through-slot. Along an exact centerline the full pin footprint fits if the whole specified slot was cut. For excluding shortcuts use the entire slot half-width as a conservative bound on the pin center.

Since \(2.2<7.2/2\), a midpoint circle meets only spokes crossing that level gap. Within a level band, the center can only be near a spoke or turn incident to that level. For a center at radius \(r\), its deviation from some such feature in angle is at most \(\arcsin(2.2/r)\). The innermost radius is at least 17.8 mm, giving under 7.2°, less than half a sector. Distinct heading intervals at a given level are separated by at least one whole sector in this layout. The widened intervals remain disjoint. This supplies a band projection even without knowing the nearest centerline point uniquely.

The last midpoint is at 52.4 mm. A 55 mm rim can truncate the nominal final spoke at 56 mm if its cut opens cleanly outwards. Keep the outer gate strip intact except at the intended mouth. Stop scoring at the first completed outer gate and check the full extraction separately. For windows centered at 13.6 mm with 2.1 mm diameter, the outermost window radius is 14.65 mm, leaving 3.15 mm to the innermost slot. Keep the axle and both heads clear of the view. These ideal dimensions exclude errors from mesh approximations, axle play, warping and grip cuts.

## The five-light test

Use the pin direction as angular zero. If the pin lies at local heading \(a_i\) on disc \(i\), each window at local sector \(j\) appears at \(j-a_i\) modulo 24. [Crescent](../tracks/crescent.md) requires \(D=\{5,8,12,16,19\}\) in that fixed orientation. To test a more permissive reader, also consider a freely rotated copy of D. Count coincident centers in a view perpendicular to the discs.

| Disc | Window sectors | Windows after subtracting the candidate heading |
|---|---|---|
| A | 1, 4, 9, 14, 17, 21 | 0, 5, 8, 12, 16, 19 |
| B | 0, 2, 4, 6, 8, 11, 21 | 5, 8, 10, 12, 14, 16, 19 |
| C | 2, 7, 10, 12, 14, 16, 18, 21 | 0, 5, 8, 10, 12, 14, 16, 19 |

In the last column each row contains exactly one translate of D. To check, start a candidate at any hole and test successive offsets 3, 7, 11 and 14. Only sector 5 works. The intersection is exactly D. Consequently the relative headings must be \((a_B-a_A,a_C-a_A)=(7,17)\) modulo 24. A and B already show D here, so keep all three discs installed and the pin engaged. Seeing the target alone does not prove the third disc was present.

**There are two relative registrations, only one reachable from the start.** Set \(a_A=x\). Intersecting the three allowed heading ranges with the relative offsets leaves the following cases.

| Candidate x | Height test |
|---|---|
| 0 to 1 | B stays at 3. C stays at 1 until x reaches 1, when A is at 4. |
| 7 to 9 | A stays at 4 and B at 2 until x reaches 9. At 9 all three can be at 3. |
| 17 to 19 | A stays at 3 and C at 1 until x reaches 19. At 19 all three can be at 3. |

At \((9,16,2)\) the zero-based indices are \((11,9,3)\) and the pattern is D. The corresponding [walk distances](../tracks/interaction_search.md) are 49 from the start and 42 to the exit. Turning C within its first plateau includes heading 2. At \((19,2,12)\) the indices are \((17,3,13)\) and the pattern is D shifted by −10 sectors. A is at a local minimum and B and C at local maxima. No shared rise or fall is possible, so this second state is isolated. Both readers therefore give the same 91-beat minimum from the specified start.

### A five-point gauge with finite windows

For the dimensions above, replace the center test by a rotatable template with five ideal points at radius 13.6 mm in pattern D. Require an unobstructed line through **every point simultaneously**, parallel to the common axle. Use the template while all three discs and the straight cylindrical pin are fully engaged, before the last midpoint. The template fixes the five angular separations. Counting five unregistered flashes would give a different rule.

1. Each window center lies within \(\tau=\arcsin(1.05/13.6)<4.43°\) of any radial line meeting that window. Differences of angular separations in one row are integer multiples of 15°. The discrepancy between two matched points is at most \(2\tau<15°\). Thus each row must contain the exact translated pattern in sector indices. Its heading can deviate from the template's common registration by at most \(\tau\).
2. The pin itself restricts angular play. On the circle through its center at radius \(r\), its footprint occupies a continuous interval of half-angle \(2\arcsin(1.8/(2r))\). All of that interval must fit in the same connected opening. Subtract it from the conservative slot bound to get a center deviation of at most

\[
\arcsin(2.2/r) - 2\arcsin(1.8/(2r))
\le \arcsin(2.2/r)-1.8/r < 1.31° .
\]

The subtraction uses radians. The upper bound increases with \(1/r\), so evaluating at 17.8 mm suffices.

3. The total allowance is below 5.74°, less than half a sector. Shift each projected heading interval by the required offset and unwrap the seam by adding multiples of 24. If the intervals overlap after widening by less than half a sector on each side, the original largest lower endpoint exceeds the smallest upper endpoint by less than one sector at worst. Both endpoints are integers, so the unwidened intervals already overlap.

Consequently a passing gauge cannot add a projected vertex. The exact witness also passes the gauge. This argument assumes the pin blocks the full footprint, the bores remain coaxial and the test lines are parallel. The conservative gap to the half-sector limit is 1.76° per side. A thinner stem, larger pocket, tilted pin or eccentric disc needs a new bound. See [Crescent](../tracks/crescent.md) for the larger margin available with the fixed pin-facing test.

## Making the detour compulsory

A sighting is a player rule. A **stepped captive pin** could encode it as a mechanical mode change. In axial order, use a keeper, a thin stem, a large cylindrical collar, a normal stem and a second keeper. Either stem alone must span the stack. The normal stem moves in the tracks but cannot pass a narrow exit throat. The thin stem can pass. A larger pocket in each track accepts the collar at that disc's intended checkpoint.

Make the constant-diameter part of the collar longer than the greatest permitted stack thickness including gaps. With an upright pin, a complete shift between stems then puts the collar across every disc simultaneously. A shallow flange could pass one layer at a time at unrelated settings. The abstract model has two copies of the track graph with transitions at qualifying pockets and escape available only in thin mode.

This proposal still needs a separate fit proof. Test every elbow and mouth for unintended collar clearance. Keep even the thin stem captive until the last crossing. Test partial shifts, diagonal pulls, ability to separate the stack, and whether enlarged pockets join lanes. Check both assembly and reset. Reuse the 91-beat count only if the enlarged geometry preserves the projection, permits the witness and charges zero beats for the shift.

## A cord instead of a common bar

Place point eyes at fixed horizontal positions \(x_1<\dots<x_n\), with vertical positions \(y_i\) set by separate track followers. Anchor a freely sliding cord at the two outer eyes and route it through the intermediate eyes in order. Let \(D=x_n-x_1\). A length of D forces equality in the triangle inequality, hence a horizontal straight line through every eye. All can rise and fall together.

With extra length \(\varepsilon\), any two eyes separated horizontally by \(d\) have a connecting subpath of length at most \(d+\varepsilon\), since the rest spans at least \(D-d\). It follows that

\[
|y_i-y_j| \le \sqrt{2d\varepsilon+\varepsilon^2}
\le \sqrt{2D\varepsilon+\varepsilon^2}.
\]

Keeping this last bound strictly below the physical level pitch suffices for the band argument. Include stretch, attachment travel and eye radii when bounding effective slack. Verify that friction, sag and the available player inputs permit a common rise. Separate optical or marked scales would be needed to reproduce the checkpoint.

## A two-axis balance instead of a shared follower

Use \(n-1\) equal point masses and one reference mass weighing \(n-1\) times as much. After subtracting fixed offsets and scaling the two horizontal axes independently, give each light mass coordinates \((s_i,s_i^2)\) and the reference coordinates \((-s_n,-s_n^2)\). Let vertical depth advance with the path index so repeated horizontal positions remain distinct. Separate the tracks by fixed offsets and tare their moments.

In a uniform vertical field a level tray with no external torques reads two normalized [first moments](https://openstax.org/books/calculus-volume-2/pages/2-6-moments-and-centers-of-mass). Up to the choice of axis signs these are

\[
r=\sum_{i<n}(s_i-s_n),\qquad
q=\sum_{i<n}(s_i^2-s_n^2).
\]

The identity \(\sum_{i<n}(s_i-s_n)^2=q-2s_n r\) proves that both readings vanish exactly when every score agrees. For \(|s_n|\le H\), the squared spread is at most \(2(|q|+2H|r|)\), using \((a-b)^2\le2(a^2+b^2)\) on the two extremes relative to the reference. Keep that bound below 1 for unit levels. A [strictly convex function](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=92) can replace the square for the exact result via equality in Jensen's inequality. Each new curve needs a fresh error bound.

This is a quasistatic balancing challenge. An endpoint-only reading allows arbitrary moves while out of balance. Continuous enforcement would need to account for the player's forces, acceleration, friction, tray tilt and mass distribution. A sensor or cooperative rule may change what the player can observe.

## First tests for the other families

| Candidate | Physical distinction to test before accepting the model |
|---|---|
| [Relay and Switchback](../puzzles/wire_projection.md) | Check separation with the ring allowed to tumble. Compare the prescribed clearance path against possible contacts outside that path. |
| [False Twin](../puzzles/false_twin.md) | Test coordinated group extraction and rotations with actual clearance. A completely immobile mathematical packing may require assembly during manufacture. |
| [Ferry](../puzzles/ferry.md) | Keep six tiles flat and oriented while allowing only the key to lift. Verify that a tile cannot wiggle into a rotated position under the cover. |
| [Ferry Relay](../puzzles/ferry_relay.md) and [Two Cells](../puzzles/two_cells.md) | Provide a legal lift and return at every required location. Verify both faces fit and that markers remain visible after a flip. |
| [Breakwater](../puzzles/breakwater.md) | Hold the remaining posts fixed when deleting a post. Provide a flush exterior for the escaping puck and exclude hopping or tilting over a post. |
| [Crossfeed and Passing Bay](rotations.md) | Check for an unmodeled neutral gear and for disc exchanges outside the open bay. Test whether opening and reseating a selector moves a shaft. |
| [Night Crossing](hidden_state.md) | Confirm clamped unit moves without audible or tactile end feedback. A hand-operated hard stop can reveal the hidden state. |
| [Split Incline](hidden_state.md) | Measure breakaway thresholds across repeated resets. Confirm the first block reaches its catch before the other releases. |

Keep these tests independent of material choice. A design can be worth studying before a practical build exists.
