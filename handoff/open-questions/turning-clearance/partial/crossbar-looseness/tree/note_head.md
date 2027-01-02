# How far can a loose crossed bar tilt, turn and bend?

**Short answer.** Tilt in space is now bounded by a proof instead of samples, and the cheat margins of [the earlier note](crossbar_tolerance.md) stand almost unchanged. Turning a bar in its channel does not help a cheat at all in Flush, so there the exact limit is the one for side play alone. Turning the lid does help a little. Bending is the real danger. The pins are stiff enough, but a long curled wall inside a maze can give way by a millimetre under a push of 50 to 100 N. So keep every dead-end wall short, at most two places long.

*Example.* A lower bar of Flush is 51 mm wide and 7 mm thick. With sides 0.1 mm off it has 1.95 mm of air above it. It can roll by 2.2 degrees, no more, and then its pin stands 0.16 mm further aside where it meets the maze. Of a cheat margin of 1.16 mm this leaves 0.99 mm.

| Question | Answer | Status |
| --- | --- | --- |
| How far can a bar tilt? | [Theorem 1](#1-a-flat-box-between-two-planes) | lean, `flat_box` in [BarTilt.lean](../../proofs/BarTilt.lean) |
| How far does a pin drift in space? | [Theorem 2](#2-the-drift-of-a-pin-in-space) | the inequalities are lean (`pin_along`, `pin_across`), the step from the bars to them is written |
| Does the earlier no-cheat theorem hold in space? | Yes, with the new drift | written, its last step is lean for motions in small steps (`no_passing`) |
| Is the earlier bound exact when bars turn? | No. It gives 2.09 mm where the truth is 2.382 mm, in Flush without a home place and with a lid that stays straight | written, one step lean (`turning_idle`) |
| Is it exact when the lid turns or the bars tilt? | The exact limit is smaller than 2.382 mm. It lies between 2.25 and 2.34 mm for the example below | lower end written, upper end computed |
| How far do parts bend? | See [Bending](#5-bending) | engineering arithmetic, no test of a real part |

[crossbar_tilt.py](../../lab/crossbar_tilt.py) computes every number here. Words and letters are those of [the earlier note](crossbar_tolerance.md#the-model): upper bars slide along $x$ and carry mazes, lower bars slide along $y$ and carry one round pin for each maze. A *cheat* is a motion of several loose bars at once that reaches a position no legal pushes reach. $P$ is the distance between stops, $\lambda$ half a lane, $r$ the radius of a pin, $\rho$ the radius of the wall corners, $c$ the air on each side of a bar, $e$ the error of a printed side, $p=c+2e$.

## 1. A flat box between two planes

**Theorem 1. Lean.** A box of length $L$, width $B$ and thickness $t$ lies between two parallel planes at distance $t+\sigma$. Let $u$ and $v$ be the sizes of the sines of its *nod* (its long edge against the planes) and its *roll* (its cross edge against the planes). Then

$$(L-t)\,u+(B-t)\,v\le\sigma .$$

If $t<B\le L$, this gives $v\le v_1=\sigma/(B-t)$ and $u\le u_1=\sigma/(L-t)$, and then the sharper $(L-tu_1)\,u+(B-tv_1)\,v\le\sigma$.

*Proof.* Let $w$ be the size of the cosine between the short edge and the normal of the planes. The extent of the box along the normal is exactly $Lu+Bv+tw$. So $Lu+Bv+tw\le t+\sigma$. The three numbers form a row of a rotation matrix, so $u^2+v^2+w^2=1$. All are at most 1, hence $w\ge w^2=1-u^2-v^2\ge1-u-v$. Put this in. For the second form use $w\ge1-u_1u-v_1v$. ∎

No small angle is assumed. Turning about the normal changes nothing. The same estimate $1-w\le u^2+v^2$ serves for the corners of a box in [plate_turn_bounds.md](plate_turn_bounds.md#plate-tests), where the slots are tight. Here the room is given and a whole bar is flat between its planes.

Turning in the channel is as in the plane. If the middle line of a bar stays within $p$ of the middle of its channel at two places $G$ apart, the slope of its turn is $T\le2p/G$.

## 2. The drift of a pin in space

**What is assumed.** Every bar contains its drawn box, shrunk by the error. Vertical walls hold it on both sides along its guide. The stop springs of Flush count as walls. The lower bars stand on a flat floor, the upper bars lie above them, and above those is the flat underside of the lid. The upper bars are guided by the lid in Flush and by the cabinet in Drawers.

Directions are unit vectors. $e_1,e_2,e_3$ belong to the tray (right, back, up) and $f_1,f_2,f_3$ to the part that guides the upper bars. An upper bar has $u$ (along), $v$ (across), $w$ (up). A lower bar has $k$ (across, near $e_1$), $l$ (along, near $e_2$), $n$ (up). A pin is a round shaft along $n$. $X_j$ and $Y_i$ are the drawn places of the crossings, at most $C_x$ and $C_y$ from the middle. $R$ is the farthest a pin can be from the middle of its maze.

**Which level to look at.** Choose a plane of the upper bar at height $\beta$ above its lower face, above the broken edges. Pin and wall are compared only in this plane. A tilted shaft cuts it in an ellipse that contains a full disc of its radius, and the walls of the maze stand straight up through it. So what is a collision in this plane is a real one. A low plane is better than a middle one, because a leaning pin is further aside higher up.

**Theorem 2. Written, the two inequalities are lean.** There are numbers $x_i$ for the upper and $y_j$ for the lower bars that change continuously, such that the pin of lower bar $j$ is at $(x_i+\delta,\ y_j+\varepsilon)$ in the maze of upper bar $i$, with

$$|\delta|\le\frac{p+A\,|n\cdot e_1|+C_x(1-u\cdot e_1)+R\,|v\cdot e_1|}{u\cdot e_1},$$

$$|\varepsilon|\le o+C_y(1-f_2\cdot l)+H\,|f_2\cdot n|+R\,\Bigl|1-\frac{w\cdot f_3}{u\cdot f_1}\Bigr| .$$

- $A=\bigl(\sigma+\beta+s+\text{rest}\bigr)/(n\cdot e_3)$ is the longest lever from a wall of the lower bar to the plane. $\sigma$ is all the air in the stack. $s$ is the height lost at the broken upper edges of bar and wall, 0.4 mm in Flush and at most 0.1 mm in Drawers. The rest is of second order in the tilts and below 0.05 mm here.
- $o$ is how far the middle line of the upper bar is from the middle of its channel beside the pin. It is at most $p$, and less when the bar is turned. See section 3.
- $2H$ is the range of the height at which the pin meets the plane, $\sigma$ plus second order.

Without tilt, with $f=e$ turned by $\psi$, these are the bounds of the planar lemma, slightly improved.

*Proof.* Let $Q$ be the point where the axis of the pin meets the plane, and $O$ the point of the plane on the middle line of the upper bar. Then $Q-O=\xi u+\eta v$, where $(\xi,\eta)$ is the place of the pin in the maze, with $\xi$ counted from the middle of the bar.

*The pin is at $X_j+d$ along $x$ with $|d|\le p+A|n\cdot e_1|$.* Cut across the lower bar at the foot of the pin. Take a point $M$ on the line through the middle of the bar along $n$. The level segment of half-length $B/2-e$ through $M$ in direction $e_1$ stays inside the bar as long as $M$ is at least $s+(B/2)|n\cdot e_1|$ below its upper face, measured along $n$. If it is also below the edge of the walls, both its ends lie between the walls and $M$ is at most $p$ off. Take the highest such $M$. The middle of the bar is at least $\tfrac t2\,n\cdot e_3+\tfrac B2|k\cdot e_3|$ above the floor, because the whole cross-section is. The pin meets the plane at most $\sigma+\beta$ above the upper face of a flat bar on the floor, because the rest of the upper bar still has to fit under the lid. The roll lowers $M$ by $\tfrac B2|n\cdot e_1|$ and raises the middle of the bar by $\tfrac B2|k\cdot e_3|$. These cancel up to second order. What is left is the lever $A$. If $M$ is limited by the edge of the wall instead, the lever is shorter by the air above the bar.

*Along $x$.* The first coordinates give $X_j+d-O_1=\xi\,u\cdot e_1+\eta\,v\cdot e_1$. Therefore

$$u\cdot e_1\,(\xi-X_j)+O_1=X_j(1-u\cdot e_1)+d-\eta\,v\cdot e_1 .$$

Put $x_i=-O_1/(u\cdot e_1)$, which is the same for all pins in this maze bar. This is the first bound (`pin_along`).

*Along $y$.* Look from the guide of the upper bars. Its middle line passes $Q$ at $Y_i+o$. Take the coordinates of $Q-O$ along $f_1$ and $f_2$, remove $\xi$ and use that $(u\cdot f_1)(v\cdot f_2)-(u\cdot f_2)(v\cdot f_1)=w\cdot f_3$. This gives

$$(u\cdot f_1)\,(Q\cdot f_2-Y_i-o)=\eta\,(w\cdot f_3).$$

The pin is at $Q\cdot f_2=K_j+Y_i(f_2\cdot l)+h\,(f_2\cdot n)$, where $h$ is its height along the shaft and $K_j$ belongs to the lower bar. Put $y_j=K_j+h_0(f_2\cdot n)$ with $h_0$ in the middle of the range of $h$. The second bound follows (`pin_across`). Both numbers change continuously, because $u\cdot e_1$ stays positive. ∎

**Numbers for the cosines.** Theorem 1 bounds $|l\cdot e_3|$, $|k\cdot e_3|$, $|u\cdot e_3|$, $|v\cdot e_3|$. The turns bound $|l\cdot e_1|$ and $|u\cdot f_2|$. The rest follows from rows and columns of length one that stand at right angles, for instance $|n\cdot e_1|\le(|k\cdot e_3|+|k\cdot e_2||n\cdot e_2|)/(k\cdot e_1)$. `space` in the program does this step by step.

**No cheat in space. Written.** The [no-cheat theorem](crossbar_tolerance.md#when-no-cheat-is-possible) uses only the numbers $x_i$, $y_j$, the two bounds and the walls in one plane. So it holds in space with the bounds above. `no_passing` is its last step in Lean: if no bar moves further than a small length from one moment to the next, all nearest stops are legal at every moment, and legal pushes of single bars lead from the first to the last. It includes that length in its condition. A continuous motion over a finite time splits into such steps, as small as one likes, because it is uniformly continuous. The Lean file covers mazes without a round home place.

**How much air there really is.** Three facts about the real parts enter that the earlier program did not have.

1. The lid climbs its sloped hooks. Slices of the solids show a rise of 0.55 mm in Flush and 0.35 mm in Drawers, where the earlier program has 0.2 mm for Drawers.
2. When the sides of these slopes are off by $e$ each, the lid rises by another $2e$. Two more surfaces can be off in height.
3. In Drawers an open upper drawer ends above the first lower drawer. It covers only 26 mm of the 38 mm, so that drawer can roll by up to 4 or 5 degrees.

So there is more air than was assumed. The lower plane and section 3 make up for it. The margins below are proven for the larger air.

## 3. Turning a bar does not help

**Why.** Turning an upper bar by a slope $T$ moves a pin that is $\eta$ from its middle line by $\eta T$ along $x$. That helps the cheat. But a bar can only turn if it leaves the walls. A line that stays within $p$ at both ends of the guide is within $p-Td$ at depth $d$ inside it (`leaves_wall`). So the cheat loses $Td$ along $y$. In Flush a crossing is always at least 29 mm inside the guide, and a pin is never more than 20 mm from the middle line. The loss is larger than the gain.

**Theorem 3. Written, the main inequality is lean.** Take bars in the plane, in guides that do not turn, and mazes without a round home place. Put $A=\tfrac P2+p-(P-\lambda-\rho)$. Let $T_1$ and $S_1$ be the largest slopes of an upper and a lower bar. Suppose that every crossing is always at least $d_x$ inside the guide of its upper bar and $d_y$ inside the guide of its lower bar. Put

$$g=R+\tfrac12(C_x+p)T_1,\quad \ell=d_x-\tfrac12RT_1,\quad m=d_y,\quad n=\tfrac12C_yS_1 .$$

If $\ell,m\ge0$ and $(g^2+\ell^2)T_1\le2A(\ell-g)$ and $(m^2+n^2)S_1\le2A(m-n)$ at the side play

$$p^*=\tfrac P2-\lambda-\rho+\frac{\rho+r-2e}{\sqrt2},$$

and $\lambda-r+2e+p^*+gT_1+nS_1<\tfrac P2$, then no cheat is possible for $p<p^*$, and for $p=p^*$ some puzzle has one. So turning changes nothing.

*Proof.* A smaller play allows fewer poses, so let $p$ be just below $p^*$. For $\theta$ with slope $T$ we have $1/\cos\theta-1\le T^2/2$. The proof of the planar lemma gives $|\delta|\le p+gT-mS$ and $|\varepsilon|\le p-\ell T+nS$ for one and the same pin. Near a closed place a pin that rounding would put into it is at most $A+gT-mS$ and $A-\ell T+nS$ from the core of the wall, along $x$ and $y$. Their squares add up to

$$2A^2+2A\bigl((g-\ell)T+(n-m)S\bigr)+(gT-mS)^2+(\ell T-nS)^2 .$$

The last two squares are at most $(g^2+\ell^2)T_1T+(m^2+n^2)S_1S$. By the two conditions the sum is at most $2A^2$ (`turning_idle`). For $p<p^*$ this is less than $(\rho+r-2e)^2$, and the earlier proof goes through. At $p^*$ the [cheat by shifting](crossbar_tolerance.md#both-ends-are-real) works. It uses no turn. ∎

The conditions hold for Flush with 2, 3 or 4 bars each way and 3, 5 or 7 stops as far as tested (the sizes in `test_turns_do_not_help` and the table of the program). With the drawn sizes $p^*=2.382$ mm. The planar formula of the earlier note promises safety only up to 2.09 mm in this setting, because it adds the largest turn to the largest shift although no bar can have both.

**In the margins.** The same trade holds in space. For a fixed turn the allowed pairs $(\delta,\varepsilon)$ move along a straight line, and the set of harmless pairs is convex. So it is enough to check the two ends, no turn and the largest turn. In Drawers the first crossing lies outside its guide. There a turn adds to both, and nothing is gained.

## 4. What does help a cheat

**Turning the lid. Computed.** The guides of the upper bars then turn without leaving anything. Take the [ring of four mazes](crossbar_tolerance.md#both-ends-are-real), with the closed places near the top of one pair of mazes and near the bottom of the other. All four pins are then far from the middle line and on the side where the turn helps. With the play of the lid of Flush the cheat works from 2.356 mm of side play, below $p^*$. So the limit for side play alone is not the truth for the whole puzzle.

**Rolling the lower bars. Computed.** The upper bars press against the lid, and each lower bar rolls towards the side on which its pin has to pass. This adds 0.047 mm at the lowest level of the wall. With both tricks the cheat works from 2.333 mm.

**What is proven for the same bars.** No cheat up to 2.25 mm. So for a Flush 2 by 2 with exact sizes, no home place, 0.4 mm of air above each bar and the usual lid, the exact limit lies between 2.25 and 2.34 mm. The gap of 0.09 mm is the distance between what is proven and what is known to fail. In Drawers, and beside a round home place, no cheat near the bound was looked for.

## 5. Bending

**This is arithmetic with textbook formulas and published values. No part was printed or pushed.** It assumes solid plastic, slow pushes and small bending.

**The push.** One index finger poking straight ahead gives 53 N on average for men and 39 N for women, with a spread of 18 and 15 N ([DiDomenico Astin 1999](https://vtechworks.lib.vt.edu/server/api/core/bitstreams/96fae86a-99ae-4a5a-8407-585c5d269781/content)). Pushing with the thumb on the side of the finger, as with a key, gives 96 N with a spread of 36 N ([Seo 2009](https://pmc.ncbi.nlm.nih.gov/articles/PMC8853688)). So 50 N is a normal hard push and 100 N a determined one. The worst case is assumed: one pin and one wall take all of it, and friction takes nothing.

**The plastic.** Smallest bending modulus over three print directions, and the stress that tears upright bars apart between their layers: PLA 2740 MPa and 33.1 MPa ([data sheet](https://www.alloys.com.au/Documents/Ultimaker-PLA-TDS-v5.00.pdf)), PETG 1489 MPa and 19.0 MPa ([data sheet](https://um-support-files.ultimaker.com/materials/2.85mm/tds/PETG/Ultimaker-PETG-TDS-v1.00.pdf)). Another PETG is given with a bending modulus of only 1.0 GPa ([data sheet](https://cdn.shopify.com/s/files/1/1745/6181/files/prusament-petg-v0-technical-data-sheet.pdf)). With it everything gives half as much again. Poisson numbers of 0.35 and 0.38 are assumed. Less than full infill makes all parts softer.

**The pin.** It is thicker than long, so shear counts. With lever $a$ to the middle of the maze, $\delta=\dfrac{Fa^3}{3EI}+\dfrac{Fa}{\kappa GA}$ and $\kappa=\dfrac{6(1+\nu)}{7+6\nu}$ for a round section (Cowper 1966).

*Example.* Flush in PLA at 100 N: $a=3.4$ mm, $I=41.7$ mm⁴, $A=22.9$ mm². Bending gives 0.011 mm and shear 0.016 mm.

**Its foot.** In Flush a pin stands on four struts, 2.4 mm wide, 7 mm high and 27.7 mm long, at 45 degrees. They stretch, bend and twist, and the pin rocks on them. That gives 0.09 mm more at the maze, three times the pin itself. In Drawers the pin stands on a thick deck, which gives 0.02 mm (formulas for a stiff round foot on a deep body).

**The wall.** A closed place is an island of wall 11 mm wide, held only through other closed places. Long rows of them are soft. A straight row of three from the rim is a beam 21.5 mm long and 11 mm wide. At 100 N in PLA it gives 0.22 mm. Real kits have longer and curled rows. Here a flat stress calculation ([crossbar_walls.py](../../lab/crossbar_walls.py)) replaces the beam. The worst wall in the four kits of Flush gives 1.0 mm at 100 N when the long rims of the bar are held, and 2.0 mm when they are free. In the puzzle the rims are free only until they touch their channel, about half a millimetre. So the truth lies between the two.

**What follows.**

- A hard push adds its give to the drift. In Flush a determined push in the worst place uses up the whole margin. Then nothing is promised any more.
- The pins are not the soft part. In PETG a pin of Flush can tear at about 86 N, before its own bending matters.
- A dead-end wall of two places gives at most 0.09 mm at 100 N in PLA with held rims and 0.49 mm with free ones. So let no wall end freely more than two places from where it is held at both sides, or join its tip to another wall.
- Drawers has shorter walls. In PLA its margin survives 100 N.

## 6. Tables

*Now* and *better* are the dimensions of the [earlier table](crossbar_tolerance.md). Error is how far a printed side may be off, heights may be off by 0.05 mm. All lengths are in mm. *Margin left* is how much further every pin could still drift before the guarantee ends. *Tilt takes* compares with the same puzzle without any air above the bars. Two lines need more care than before: for Drawers with the better sizes and an error of 0.2 mm the margin is 0.02 to 0.07 mm smaller than the earlier note says.

