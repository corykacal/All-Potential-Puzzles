# Transferring a synchronized walk to rotating discs

**Scope.** A shared pin makes several simple tracks follow the same radial motion. The construction below preserves the minimum number of complete radial gate crossings under stated assumptions. It does not measure hand movements or human difficulty. The optical challenge and the signed tally are two optional goals on the same tracks. These are research dimensions for an untested prototype.

## Reference system and candidate

View all three faces from above, A on top, B in the middle and C underneath. Count 24 ticks clockwise, each 15°. For a pin ray at world angle $\theta$ and a plate whose zero mark is at $\alpha_i$, the local heading is $u_i=(\theta-\alpha_i)/15^\circ$ modulo 24. Positive local headings call for turning the plate counterclockwise under a fixed pin. Turning a plate over reverses the convention.

Each row starts at height 0, runs between the listed heights, then ends at height 5. Expand each run in unit steps and number the resulting positions from 0. Each run has a radial spoke at the given heading. Join successive spokes with the clockwise arc at their turning height. At an intermediate position on a straight spoke the allowed heading is a singleton. At a turn the entire closed arc is available. Denote this interval by $I_i(k)$ for position $k$ on plate $i$.

| Plate | Heights including endpoints | Spoke headings |
|---|---|---|
| A | 0, 4, 1, 4, 1, 4, 3, 5 | 0, 3, 6, 9, 13, 15, 19 |
| B | 0, 3, 2, 3, 2, 3, 2, 5 | 0, 4, 6, 9, 11, 13, 16 |
| C | 0, 3, 1, 4, 1, 3, 1, 5 | 0, 3, 6, 9, 12, 15, 18 |

An abstract state is a triple of positions at one height. A move changes each position by one index, forward or backward independently, with the **same height change** on every plate. The initial triple is $(0,0,0)$ and the terminal triple is $(19,11,19)$. The finite search gives 57 crossings for escape and 91 for escape via the [Crescent checkpoint](crescent.md). The job of the geometric argument is to transfer such results.

## Physical contract

Use millimeters. A level lies at radius $R_h=20+7.2h$. Cut a round-ended slot of half-width $\rho=2.2$ around the spokes and arcs. The pin has radius 1.8. Each disc has outer radius 55. The last spoke continues past the rim to $R_5=56$. End the scored walk on its first completed outer gate, then slide the pin fully out, beyond $55+1.8=56.8$ nominally. A checkpoint after the exit is invalid.

Keep all plates parallel, centered, independently rotatable, and in the specified order and orientation. Keep the pin perpendicular and fully through all three. A loose single-headed pin implements a rule against lifting. A physical interlock needs retention tested separately. No plate may bend through a wall or come off the axle. Provide clearance for heads, post, base and any reader throughout each movement.

For a **lower bound**, suppose that in the common reference plane every accessible slot lies within distance $q$ of its nominal centerline, with all errors included. A displaced layer may be brought back to this plane by enlarging its allowed tube by the displacement bound. Require the hub, any windows and any lightening cutouts to be isolated from the track. For example, the nominal window annulus ends at $13.6+1.05=14.65$, below the first slot at 17.8. Keep every rim indentation except the exit outside the full outer gate strip.

## No shortcuts through the corners

1. Put a strip of half-width $s>0$ around each midcircle at 23.6, 30.8, 38, 45.2 and 52.4. Take $s=0.5$ for nominal geometry. Require $q+s<3.6$. Every point of each strip is then too far from all turning arcs. Only separate radial spokes cross it.
2. In the slab between adjacent midcircles only the local level's arc and its incident spokes can contribute to a station. A projected slot at radius $r$ can enlarge its heading interval on each side by at most $\arcsin(q/r)$. This follows from the tangent to a radius-$q$ disk around the tested point. The candidate's distinct stations at the same height are separated by at least two ticks, including across the angular seam. The same holds for the distinct spokes in each strip. For $q=2.2$ and $r\ge17.8$ the expansion is at most 7.10° on each side, less than the available 30° combined gap. The intervals stay disjoint even for a point tracing the pin axis.
3. Count a crossing only when the radius traverses a strip from one flank to the other. Returning through the entry flank counts zero. Until a complete traverse, the pin cannot switch stations on any one plate. In the strip it cannot switch spokes. Completing a traverse therefore advances all three indices to adjacent positions in a common radial direction. Tangencies and small oscillations have no effect. Uniform continuity on a finite time interval bounds the number of disjoint traversals of positive width $2s$.
4. Starting at the designated triple, the recorded traversals form an abstract walk. A physical exit has to traverse the last strip because the remaining outer boundary is solid. This proves the lower bound without assuming that players move only one plate at a time.

For a different design, recheck every same-level interval pair and every interlevel spoke pair around the circle. A long arc crossing zero needs an unwrapped interval. If two expanded intervals touch, this proof fails even if the intended centerline route still works. A branch at the rim before the last strip can bypass the entire argument.

## Lifting a route back into the mechanism

At the exact shared radius, rotate each plate along its station interval to the outgoing spoke. Any incoming spoke meets that same interval. Then move radially by one level. Repeating these two operations realizes the whole walk. All intermediate pin centers follow the centerlines. A circular peg fits into the swept slot at every point, including the changes of direction. The final outward continuation uses only the open end of the slit.

The nominal spare radius is 0.4. For a robust **upper bound**, the peg oversize, axis error, inward slot error and tessellation error together must consume less than this spare radius on the witness. A 2° chord at the largest turning radius 48.8 sags by $48.8(1-\cos 1^\circ)<0.0075$. Account separately for the polygonal buffer around that chord. An outer cover of the slot by itself proves no positive fit. These two directions suffice for equality of optima. They need not classify every off-center jammed pose.

## Continuous angle, exact indexing and the optical goal

The local window sets are $M_A=\{1,4,9,14,17,21\}$, $M_B=\{0,2,4,6,8,11,21\}$ and $M_C=\{2,7,10,12,14,16,18,21\}$. A window appears at tick $m-u_i$ relative to the pin. The desired five rays are $D=\{5,8,12,16,19\}$.

For an oriented motif, the only integer shifts with $D+u_i\subseteq M_i$ are respectively $(9,16,2)$. If the same motif may rotate as a whole, the relative phase is $(u_B-u_A,u_C-u_A)=(7,17)$ modulo 24. Scan each height by intersecting the A station intervals with B shifted by $-7$ and C shifted by $-17$. All endpoints are integral. On unwrapping the circle any nonempty intersection contains an integer. There is no extra solution hidden between ticks.

| Height | Possible A headings for that relative phase | Station triple |
|---|---|---|
| 0, 1, 2, 4, 5 | None | None |
| 3 | 9 | $(11,9,3)$ |
| 3 | 19 | $(17,3,13)$ |

The second triple is **isolated**. A is at a minimum, B and C at maxima, so there is no common incoming or outgoing direction. Its motif also has a different rotation relative to the pin. Only the first triple is reachable from the start. At it, C can turn freely on $[0,3]$ to tick 2 at $r=41.6$. A reading in the middle of a gate strip would also fit both of the adjacent stations on every plate, which the table excludes. Accept the checkpoint only before the outer strip, while the pin remains fully engaged.

The enlarged openings used to exclude false positives give a one-sided bound. Also check that each intended ray passes through every actual opening at the witness pose. Allow for centering error, reader width and anything that might block the light, including the hub flange. Mechanical passage alone does not guarantee a visible signal.

### Finite pin and window widths

Assume each engaged pin section contains a radius-$b$ disk centered at the common reference point, after translating each layer's errors into the allowed tube $q$. On the circle through that point, the disk occupies a connected angular interval extending $2\arcsin(b/(2r))$ on either side. This interval must fit in the same enlarged station. The pin heading therefore lies within

$$
\delta(r)=\arcsin(q/r)-2\arcsin(b/(2r))
$$

of the ideal interval. Use this only where the circle cannot reach another cutout or the exterior. For exact relative indexing, $2\delta<15^\circ$ suffices. Indeed, after shifting the intervals by the prescribed integer offsets, a common approximate witness implies their largest lower endpoint exceeds their smallest upper endpoint by less than one tick. Integral endpoints then give an exact intersection. Choose the copies of the intervals near the common witness when unwrapping.

For a less restrictive reader, require five simultaneous **axial rays in the prescribed angular pattern** through the isolated window annulus. A window of effective radius $w$ at $R_w$ admits an angular error $\beta\le\arcsin(w/R_w)$. If $2\beta<15^\circ$, the five ray-to-hole differences in a layer all use one integer shift because they differ by integral ticks. A sufficient transfer condition is $2(\beta+\delta)<15^\circ$, including any registration and sensing error in those budgets. For $q=2.2$, $b=1.8$, $R_w=13.6$, $w=1.05$, the worst total is below 11.47° for $r\ge17.8$. An illustrative enlarged case $q=2.4$, $b=1.7$, $w=1.25$ stays below 14.04° for $r\ge23.1$. The first slab is excluded separately because all headings there are near zero and cannot achieve the required seven-tick A/B offset. These numbers are geometric conditions. Five arbitrary glints, a slanted view or light leakage through the main slot do not establish the goal.

## Replacing a word test by one marked crossing

For the independent word challenge, let $x=1$ when C's index is in $[7,9]$ and $y=1$ when A's index is in $[5,7]\cup[10,13]$. A rising bit writes its letter, a falling bit writes its inverse. Drop unchanged bits. Changes in $x$ use heights 2–3, changes in $y$ use 1–2 or 3–4. The two never change together. Both bits begin and end at zero.

The observed walk thus goes around the edges of a square. Cancelling consecutive inverse letters removes backtracks. A reduced closed walk on a square consists of complete circuits in one direction, so neutrality is equivalent to

$$
W=\sum(1-y)\Delta x=\sum x\Delta y=0.
$$

The equality follows by telescoping $xy$ and using disjoint changes. The result depends on this particular square. It does not reduce arbitrary free words to an integer.

Let $n_{a,c}$ be outward minus inward traversals of the 3–4 strip on spokes $a,c$ of A and C. At heights 1–2, $x=0$. At heights 3–4, $x=1$ exactly on C6 or C9. Write $s_a=n_{a,6}+n_{a,9}$. Then $W=-s_3+s_6$. At height 4 the station pairs (A4,C8) and (A10,C8) have no upward exit, so flow conservation gives $s_0+s_3=s_6+s_9=0$. The net outward traversal along A9 is $-1$, hence $s_9+n_{9,18}=-1$. Finally the region with A indices 0–3 and C indices 0–7 contains the start but excludes the finish. Its only outgoing boundary is A0/C6 since A cannot reach height 4 inside that index range. Thus $n_{0,6}=1$, giving

$$
W=s_0-s_9=2+n_{0,9}+n_{9,18}=2-T.
$$

Mark A at tick 0 and C at tick 9. Their marks align when $c-a=9$ modulo 24. Among available 3–4 spokes this selects exactly $(0,9)$ and $(9,18)$. **Count inward as +1 and outward as −1 only when aligned. Finish with $T=2$.** A printed mark makes the tally observable. The loose stack cannot force the player to keep it.

## Printable cues and physical stress tests

- Use one shallow, inkable edge notch on each of A and C, visible from the side. For a 55 mm radius disc a 0.5 mm deep mark leaves the rim outside the last strip even with a modest inward error. Label the intended upper faces asymmetrically before assembly. Mark both scoring boundaries at 44.7 and 45.7 mm on A without cutting through it. Count only complete traversals. In this strip the nominal per-layer heading error is below 0.514°. Require total relative error plus reading error below half a tick to classify alignment by nearest tick.
- A second pair of through-windows for the tally would be blocked by B unless B also passed light at local ticks 16 and 7. B always uses its final spoke, tick 16, here. Its current mask has neither hole. Any such redesign must repeat the optical census and ensure the new holes remain isolated.
- An optional verification gauge can use a flat ring with a hub bore and five parallel prongs at $D$ on the window circle. For the oriented rule, register the gauge zero to the pin. Try a fit coupon first. Check for full penetration, flange clearance and post interference. Slender printed prongs can bend. Exact indexed center coincidence remains the clean mathematical rule.
- If the stack thickness is $L$ and the peg tilts by $\gamma$ about its midplane, the lateral displacement at either surface can reach $(L/2)\tan\gamma$. Its elliptical section can extend to $b\sec\gamma$. For $L=7.2$ and 6° the displacement alone is about 0.378 mm. A short pin that withdraws from one layer invalidates the common-section premise altogether. A loose bore, warped disc, thin flexible wall or deliberately tilted reader also needs its own error bound.
- Before calling a print validated, measure the smallest passing slot, peg, window and hub fits, then test for release before the last gate. Check simultaneous rotations, reversed travel and accidental access to adjacent spokes. Re-run the angle and radial separation inequalities after changing the number of ticks, adding openings or thinning the rim.

## Related mechanisms and methods

[Oskar van Deventer's 4D Maze](https://clickmazes.com/osk34d/new-osk34d.htm) demonstrates constrained simultaneous motion in physical and digital versions. [Cast Medallion](https://www.huzzle.eu/product/huzzle-cast-medallion/) couples rotating discs and outward displacement. [Jean-Claude Constantin's N3-Box, entry CR232](https://puzzles.schwandtner.info/compendium/printview.html) uses three maze layers with three rivets. These are precedents for the hardware. The proofs above concern the particular shared-pin geometry and observations specified here.

[Berkeley's motion planning notes](https://people.eecs.berkeley.edu/~anca/AHRI-F2016-dir/notes2.pdf) introduce collision-free configuration spaces. [Prusa's design guidance](https://help.prusa3d.com/article/modeling-with-3d-printing-in-mind_164135) discusses movable clearances and printer-specific tolerances. Neither source substitutes for a physical test of these parts.
