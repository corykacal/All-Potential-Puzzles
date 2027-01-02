# Second reading of the exact price of quaternionic frames

Reviewed: [The average over polar frames is the exact price](polar_average.md), with its programs, [HalfTurnLoop.lean](../../proofs/HalfTurnLoop.lean) and the part of [Frame travel from intersecting return tests](frame_price.md) that it uses. The question was whether $15\pi/32$ really is the exact worst factor. The main doubt was the claim that every circle of any size forces half a turn of each hidden quaternion, even when the frames are chosen in a discontinuous way.

Verdict: the proof is correct. The value $15\pi/32$ for the quaternionic frame, the value $\pi/2$ for the $\mathrm{SU}(2)$ frame and the statement that no single route attains them all stand. The repairs concern explanations and the description of the Lean file, not the proof.

Status: exact price reviewed. $\mathrm{SU}(2)$ price reviewed. No single route attains the price, reviewed, with a second independent proof in [No fixed number of arcs forces the full price of a frame](arc_number.md), itself written. Algebra of the reversed label and of Lemma 3 Lean-accepted in [PlaneLabels.lean](../../proofs/PlaneLabels.lean).

## The half-turn claim

**What is true.** Let a circle on the sphere have any radius. By Lemma 2 there is a real plane $U$ in $\mathbb H^2$ whose unit vector $e(x)$ over the points of the circle comes back as $-e$ after one lap. If $s(x)$ is any function of the point with values in $\ell_x$, then $s=ek$ defines labels $k$, and after a lap $ek=(-e)k'$, so $k'=-k$. The triangle inequality on the three-sphere gives a total of at least $\pi$ for the steps along any finite list of points.

**Small circles.** There is no contradiction with the fact that a smooth frame is nearly parallel along a tiny circle. The vector $e$ is not parallel. On a circle of Euclidean radius $\sin r$ it moves at speed $1/(2\sin r)$, which is large, while the horizontal part is only $1/2$. A nearly constant $s$ therefore has a label that makes half a turn against $e$. The half-turn is measured against the reference of the circle, not against parallel transport. The introduction of the note did not say this and now does.

**Continuity or measurability.** Inequality (3) needs neither. It holds for every function $s$ of the point. Joint measurability is used only to take expectations over the random circle. The hypothesis $\mathbb E\angle(s(x),s(y))\le C\,d(x,y)$ is used in one more place, for the last step of a lap that is shorter than the others. Some hypothesis is needed there, since a lap is not a whole number of equal steps.

**The limit.** The step $h$ tends to zero with the centre $z$ fixed. Inequality (6) holds for every $h$, its right side is nonnegative, and Fatou's lemma needs no domination. The constant $K$ depends on $C$ only. So the lower limit is legitimate, and $C$ may be any number above the infimum.

## Verdict per step

| Step | Verdict |
|---|---|
| Second column lies over the antipode. Squared norm is $2(\alpha^2+\beta^2)$ for column speeds $\alpha,\beta$ | holds |
| Crossing lemma in the earlier note, used for shortest arcs: minimax, compactness, joint measurability with every pair law kept | holds |
| Inequality (2), reduction to one column, use of $s'(-x)$ | holds |
| Lemma 1, angle as the mean over centres | holds |
| Lemma 2, one real plane for a circle, unique up to a right factor | holds. Three distinct points of a sphere are not on a line, so the ellipse is not flat |
| Inequality (3) | holds without continuity |
| Lemma 3, the same labels serve all centres | holds |
| Inequality (4), $f\ge h/(2\pi\sin r)$ | holds, since the arc is at least as long as the distance |
| Inequality (5), one circle under random rotation | holds. All $m$ equal steps are rotated copies inside the circle and run in the same direction |
| Inequality (6), averaging over shapes | holds |
| Limit (7) by Fatou | holds |
| Law of the radius, density $\frac{15}{8\pi}(1+\lvert\eta\rvert^2)^{-7/2}$, mean $15\pi/32$ | holds, recomputed by hand |
| Identity for $\sqrt{1+\lvert a\rvert^2}$ and its reading | holds after a repair. $\lvert a+\eta\rvert$ is twice the label speed, and $a$ is twice the hidden velocity of one column |
| Polar labels run along one great circle on every circle | holds after a repair. On a circle through the singular point the label is constant and jumps |
| Great circles with the antipodal law are not enough | holds, recomputed |
| No single route: choice of the point $x_0$ | holds |
| No single route: the preimage of a small ball is exactly $I_1\cup\dots\cup I_m$ | holds after a repair. A further component could share both its ends with two of the $I_i$. This is impossible for small radius, because the stretch of route between two visits does not stay in small balls |
| Formula (8), label formula near the singular point, inequality (9) | holds |
| Cheaper play: rotation by $\psi$, saving $2\eta\varepsilon$, shortened turn, sliding and joining | holds. The choices are made in the right order: $R$ and $h$, then $\varepsilon$, then $\rho$ |
| $\mathrm{SU}(2)$: density, lower bound, polar average $\pi/2$ | holds, recomputed |
| The price is approached only by more and more arcs | was stated in the introduction without proof. Proved in [the note on the number of arcs](arc_number.md) |

Two small remarks on the last proofs. With the convention of the note the label speed near the singular point counts twice in the group speed, which gives $2\pi$ for each visit. For $\mathrm{SU}(2)$ one label with group distance twice the angle gives the same $2\pi$.

## What the Lean files say

HalfTurnLoop.lean compiles without axioms beyond propext and Quot.sound. Its theorem `loop` is the triangle inequality for a list whose last label is the opposite of the first. Its theorem `average` adds this over finitely many copies of a loop and exchanges the two sums. That the last label is the opposite of the first is an assumption (`turn`). So the file does not prove the half-turn claim. The note said that it checks inequality (3), which was too strong.

PlaneLabels.lean closes this part. It works over any ring without zero divisors, with lengths in any ordered type that satisfies the two laws of addition needed. The theorem `turn` derives the reversed label from a reversed plane vector and an unchanged frame vector. The theorem `lap` is inequality (3) for an arbitrary function of the point. The theorem `one_label` is the algebra of Lemma 3: a row that kills $ua+wb$ takes the value $(gu)(cb-ad)$ on $uc+wd$ after multiplication by $b$, a central multiple of one fixed element. For $b=0$ the formula is empty and one exchanges the two vectors. It uses propext, Classical.choice and Quot.sound. That a circle has such a plane, that $e$ reverses after a lap, and all averages remain on paper.

## Numerical tests made for this reading

The programs of the note were run and pass. The following separate tests used only the points and the columns, without the labels.

* For 4,000 random circles with radii from $10^{-4}$ to $1$ and three to eight points in irregular position, the sum of $\vartheta_z(s(x_i),s(x_{i+1}))$ with a random centre $z$ on the circle for each step was never below $\pi$ up to rounding. The choices of $s$ were polar sections, two polar sections glued with jumps, and a function that is wildly discontinuous at every scale.
* The mean column speed at small distance has the lower bound $15\pi/64=0.73631$. A polar section gave $0.7371\pm0.0005$. Among 25 random smooth sections of degree up to two the least value was $0.848$. Among 25 sections glued from two to four polar sections along jumps the least value was $0.800$.
* For a closed smooth route the extra travel of a polar frame whose singular point lies at distance about $2\cdot10^{-6}$ from the route was $6.2775$, against $2\pi=6.2832$ in the limit.

## Not checked

* The sources on related quantities (Lipschitz maps, areas and volumes of unit fields, weighted energy of $x/|x|$) were not opened. They support no step of the proof.
* The cited section numbers in Federer's book were not compared with the book. The facts themselves are standard.
* Whether the constant is known elsewhere. Three searches found only results on other functionals, among them [Volumes of vector fields on spheres](https://www.ams.org/journals/tran/1993-336-01/S0002-9947-1993-1079056-2) by Pedersen, where a unit field with one singular point has exceptionally small volume.
* The globe bounds in the earlier note.

## Open steps

The reading is complete. What is missing is a Lean proof that a circle has a real plane with the stated turning, which needs real numbers and is out of reach of plain Lean without a library, and a second reading of [the note on the number of arcs](arc_number.md).
