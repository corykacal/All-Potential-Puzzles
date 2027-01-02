> A second written check of the proof, not in Lean. The [index](../../index/theorems.md) gives the current status.

# Review R7 of [loose_distance](loose_distance.md) and [loose_recipe](loose_recipe.md)

**Verdict.**

* **E1: SOUND.** I found no gap in Theorems 1 to 3, Proposition 4 or the paragraph on shape errors. They are existence statements. No trim, slit level or size is computed.
* **E2: SOUND AFTER REPAIR.** Theorems 1 to 4 stand as written, and so does Theorem 5 for the overlap 0.01. The extension of Theorem 5 to overlaps up to 0.0279 needs a changed step for 0.0264 < g < 0.0279 (section 6.2). Four entries of its summary need narrower wording (section 6.3).
* **The two notes are consistent.** Where one says yes and the other says no, they read a different quantity or treat a different device (section 2).

**Short answer on meters.** The slit reading of E1 on the two-body device of `loose_path.md` is safe at every budget, exactly critical budgets included, with touching allowed or forbidden. Raw travel at the registered price is not safe. If there are arbitrarily long words with bounded gaps in length, it is wrong at every budget from some point on. Raw travel at the true price gives the right list of words, except exactly at the thresholds when touching is forbidden. How many components each word then has is open. Section 3 has the full table.

Everything here is about ideal rigid bodies and an ideal reading. Force, assembly, size and sampling are not covered. I did not change either note. My checks are in `E1/review_R7_checks.py`.

## Answers to the points I was asked to press

1. **The zero-clearance theorem for two bodies.** I rederived it (section 4.1) and tested it on the smallest graph. I found no gap.
2. **Hardt's theorem over the slits.** The use is correct. For generic rates the bad parameters approach trim zero at only finitely many levels. So a fixed slit avoiding those levels stays inside one product piece for all small trims.
3. **The glued deformation.** It is correct. The reading is unchanged as a function of time, not only in total.
4. **The uncomputed levels.** Avoiding them is necessary for the claim "one contractible component" (example in section 4.2). It is not necessary for the prices, which are right for every slit system inside (0,1) (section 6.4).
5. **Attainment and critical budgets.** Both are right. Semicontinuity of the variation is never used, because no limit is taken (section 4.3).
6. **Infinitely many components in E2.** Correct for rod directions permitted by the recipe. A direction that passes the acceptance test in the code also threads each loop I tested. Whether the code's selection order ever picks one is undecided, as E2 says.
7. **Width of the bad intervals in E2.** Correct. For `free_plate.md` the width is between 2η(2d-1) and 2ρ(2d-1), with ρ the raw clipping level there. The stated point after which all budgets are bad is also correct.

## 1. The claims in my own words, and the cases I tried first

**E1.** A finite graph G of transitions is drawn in space with seats at height 0 and peaks at height 1. Two loose bodies in a shell follow it. At zero clearance the only legal poses near assembly are the registered ones, a copy A of G. Then every facet plane is shaved by its own small amount. The height ζ of one marked point is read only through slits of total length w, as h = Σ(clip(ζ) - a_i). Claim: for slits filling as much of (0,1) as desired, and an open set of shapes, the plays from p to q with Var(h) <= B form one contractible component for each reduced word with 2wm <= B, and nothing else. Here m is the number of letters.

**E2.** The raw travel V of one coordinate x behaves worse.

1. The recipe of `free_plate.md` permits rods that leave a free loop at x = 0. Then every nonempty budget has infinitely many components for one word.
2. With touching forbidden, a cheapest play that has to turn does not exist. So no price list is right at all closed budgets.
3. The registered price exceeds the infimum by at least 2r per turn.
4. With the true price, two explicit devices work at every budget.
5. A small burr can make a range of small budgets bad.

**Cases tried before reading the proofs.** One command exchanging two seats. A command fixing a seat. Two commands with the same effect. Isolated seats. p = q. B = 0. B exactly critical, with touching allowed and forbidden. The strict budget Var(h) < B. Plays with infinitely many reversals. Plays resting exactly at a slit end. A turn between two letters that stays just above height 0. A slit containing a level at which the cross-section changes. Only the last case breaks the conclusion of E1, and E1 excludes it.

## 2. Consistency

| Apparent conflict | Resolution |
|---|---|
| E2 Theorem 2: with touching forbidden no price is right at every closed budget. E1: 2wm is right at every budget in that convention too. | E2 treats a coordinate of a freely moving marker and saves travel by cutting off a turning point. E1's reading is constant near every turn, since the turns are at heights 0 and 1, outside the slits. Cutting saves nothing and the registered play attains 2wm. E2 says the same about the clipped meter. |
| E2 Theorem 1: `free_plate.md` can fail even with clipped x. E1 Theorems 1 and 3 succeed. | E1 assumes that at zero clearance only the registered poses are legal. The recipe of `free_plate.md` does not have that property. The bad loop has constant x, so no slit reading of x repairs such a device. |
| Raw travel on E1's device. E1: c(w) lies in [2wm, 2m). E2 Theorem 3: c(w) <= 2m - 2r(2m-1), with r the free vertical play of the bar. | Both hold if r <= a_1 and r <= 1 - b_k. E1's Theorem 1 forces this as soon as two-letter words exist, and its order of choices (slits first, trims afterwards) delivers it. E2 therefore sharpens Proposition 4. |
| Contractible components for raw travel at true prices on a loose spatial device | Both notes call this open. Neither uses it. |
| The word "window" | It means slit levels in E1 and a bad range of budgets in E2. A joint text should say "slit" and "bad interval". |

I also compared with other notes. A2's limit on a single reading concerns filled relations. The universal cover of a graph is a tree, so Theorem 1 of E1 is not excluded. Theorem 3 of E1 promises no word length, so it is not touched either. E1 supplies the lemma that [shared_steps](shared_steps.md) lists as missing for target E.

## 3. Which meters and budgets are safe

**Words right at B** means: the reduced words having a play within B are exactly the words whose price is at most B. **Complete at B** means: in addition each of them has exactly one path component, that component is contractible, and there are no others. "Weakly complete" means weakly contractible components. The true price c(w) is the infimum of the travel over plays of w.

| | Device and meter | Price | Words right | Complete |
|---|---|---|---|---|
| A | Two loose bodies of `loose_path.md`, E1's open set of shapes, slits avoiding the exceptional levels | 2w per letter | every B >= 0, touching allowed or forbidden | every B >= 0, critical budgets included; also for Var(h) < B |
| B | Same, one meter per command, slits in (1/2,1) | 2w per letter on that command's meter | every list of caps, every cap on a positive weighted sum | same |
| C | Same, **any** slits inside (0,1), also with arbitrary shape errors between two admissible trims | 2w per letter | every B >= 0 (section 6.4) | not claimed; can fail in an example (section 4.2) |
| D | Same device, raw height | registered, 2m | wrong exactly on [c(w),2m) with touching allowed, (c(w),2m) with touching forbidden, for the words w between the two seats. Here 2wm <= c(w) <= 2m-2r(2m-1). Right for example on [2m, 2wm') for consecutive lengths m < m' | not certified where a word is affordable, except B = 0 |
| E | Same device, raw height | true, c(w) | touching allowed: every B. Touching forbidden: every B except B = c(w) with m >= 1 | open |
| F | `free_plate.md`, permitted but adverse rods, x clipped to [1,L-1] | 2(L-2)d | every B | at no budget that has a play. The same failure holds for raw x |
| G | `free_plate.md`, rods chosen by the code, clipped x | 2(L-2)d | every B | undecided |
| H | Same, raw x | registered, 2Ld | wrong on [c(w),2Ld), respectively (c(w),2Ld). If word lengths are unbounded with gaps at most q, wrong at every B >= 2Ld_J, J least with 2d_J - 1 > qL/η | undecided |
| I | `exact_rods.md` (ideal guides), clipped x | 2(L-2)d | every B | every B (theorem of that note, read but not refereed here) |
| J | Same, raw x | true, c_d = 2d(L-2ε)+2ε, c_0 = 0 | touching allowed: every B. Forbidden: every B except B = c_d, d >= 1 | touching allowed: same. Forbidden: weakly complete at the same budgets |
| K | Same, raw x | registered, 2dL | wrong exactly on the union of [c_d,2dL), respectively (c_d,2dL), over the lengths d >= 1 that occur | complete elsewhere (weakly if touching is forbidden) |
| L | Rotating puck of E2, raw x | true, 0 and 4j+1 | touching allowed: every B. Forbidden: every B except 4j+1 with j >= 2 | touching allowed: same. Forbidden: weakly complete at the same budgets |
| M | Same puck, left seat to right seat | registered, 5j | allowed: exactly [0,13), [15,21), [25,29), [35,37). Forbidden: exactly [0,13], [15,21], [25,29], [35,37] and the single value 45 | same budgets (weakly if touching is forbidden) |
| N | Same puck, a seat to itself | registered, 5j | allowed: exactly [0,9), [10,17), [20,25), [30,33), [40,41). Forbidden: exactly [0,9], [10,17], [20,25], [30,33], [40,41] | same budgets (weakly if touching is forbidden) |
| O | Any other loose device, raw travel | any | nothing certified without checking every cross-section at fixed x (E2 Theorem 5) | nothing |

Remarks.

* In row D, if the word lengths between the two seats are unbounded with gaps at most q, every budget B >= 2m_J is wrong, where J is least with r(2m_J - 1) > q. The exception B = 0 holds because {ζ = 0} can be added to the tests of the collapse, so the plays of constant height retract to the seat.
* Rows F to H use the word prices proved in `free_plate.md`. I rederived its error bounds but did not referee its decoder. Rows I to K use the cap and edge analysis of `exact_rods.md`.
* Row E is not an exact distance meter. I see no reason why c(w) should depend only on the number of letters.
* In row E with touching forbidden and p ≠ q, no other price list does better at all closed budgets (E2 Theorem 2). With strict budgets V < B and the rule c(w) < B the words are right in both conventions, by definition of the infimum.
* `loose_path.md` also claims completeness for its count of high and low excursions. I did not referee that section.

Rows A to C cover every finite family of partial injections, since E1's graph has one vertex per state. So target E of the brief is met with the slit reading. It is not met for raw travel.

## 4. E1, step by step

| Step | Result | My reason |
|---|---|---|
| Legal reduced words are reduced walks | OK | For a partial injection, a seat and a signed letter determine at most one edge and its direction. A letter followed by its inverse returns along the same edge, and an immediate return at a seat is such a pair. Loops at a seat and parallel edges make no exception. The remark that the source gives every transition its own band is inaccurate: the source has one band per command, which is what E1 uses. This is harmless. |
| The meter total is Var(h) | OK | By Banach's formula the variation of ζ clipped to the range from a to b is the integral over c in [a,b] of the number of times ζ takes the value c. That is the travel seen between a and b. Add over the slits. |
| (I1) zero-clearance legal set is A | OK | Section 4.1. |
| (I2) pieces and the two conventions | OK | The interior of a finite union of polytopes differs from the union of the interiors inside finitely many boundaries, which have empty interior. So an open overlap contains an overlap of two pieces. For two pieces the largest value of the minimum of g_l/(rate) is >= e exactly when the closed trimmed pieces meet, and > e exactly when their interiors meet. |
| Independent slopes | OK | The denominators stay in (1/2,3), so F_ρ vanishes exactly on A for every ρ, and F_ρ is at least a third of the unweighted function. For fixed e > 0 the map (λ,ν) -> (b-eλ, u+eν) is an affine isomorphism, so an open set of rates is an open set of facet planes. |
| The captive part is open and closed | OK | A lies strictly inside the chart, so F_ρ has a positive minimum on the chart boundary, uniformly in ρ. |
| (I3) collapse preserving closed tests | OK | Take e below all positive vertex values. In a simplex containing a point with F <= e, the vertices with value zero carry positive weight. Normalising those weights and interpolating lowers F linearly and stays in the same simplices, so every test that is a subcomplex is preserved. |
| Step 1, levels to avoid | OK | The complement Z of the interiors of Hardt's pieces is closed of dimension at most N+1 in the (N+2)-dimensional space of (ρ,e,c). Its closure meets e = 0 in dimension at most N, since a frontier has smaller dimension. Hence the set of ρ with an infinite fibre has dimension below N, and some ρ_0 has finitely many levels. For a compact W avoiding them there are a box R_1 around ρ_0 and e_0 > 0 with R_1 x [0,e_0) x W free of the closure of Z. Each set R_1 x (0,e_0) x [a_i,b_i] is connected, hence inside one piece. This gives the product (1), compatible with A and with F < e. |
| Step 1, property (2), uniform in the trim | OK | For one ρ and small e it follows from (I3) with the flat parts and slit ends as tests. The second use of Hardt over (ρ,e) gives one piece R_2 x (0,e_1), and homeomorphisms of marked spaces carry (2) over the whole piece. |
| Lemma, cofibrations | OK | With touching forbidden the sets are open in compact semialgebraic sets, so they are locally compact, finite-dimensional and locally contractible, hence ANRs. A closed ANR in an ANR is a cofibration, and Hatcher's Corollary 0.20 then gives a deformation retraction fixing the subset at all times. |
| Lemma (a), slits | OK | The product moves only the second factor, so ζ is unchanged and both ends are retracted. |
| Lemma (b), flats | OK | The maps on the slit ends and the constant map on A agree where they meet, because the retraction of a slit end fixes its part in A. Two-out-of-three for homotopy equivalences applies. The resulting retraction fixes the slit ends at all times. |
| Lemma (c), gluing | OK | There are finitely many closed pieces and the formulas agree on overlaps. In the first half the slit ends do not move. In the second half both sides use the same maps on them. Each flat part is mapped into itself and h is constant on it. |
| Deforming plays | OK | Composition with a continuous family of maps is continuous in the uniform topology on a compact time interval. The function h(play(t)) does not change at all. |
| Step 3, tree contraction | OK | Lifts depend continuously on the path and their endpoints are locally constant. The geodesic from the start to g(s) varies continuously, also at s = 0. A path in a tree meets any ordered finite set of points of its geodesic in order, so the geodesic prefix never has larger variation. |
| Critical budgets and attainment | OK | Section 4.3. |
| Step 4, separate prices | OK | In A the part above a_1 > 1/2 lies over the open bands. The closed set of poses above a_1 with the plate marker outside all bands misses A, so it is illegal for small trims. The label is locally constant above a_1, each part is preserved by the deformation, and h = 0 where the label may change. |
| Step 5, Proposition 4 | OK | A ball around the peak pose is legal. Cutting the peak at height 1-t saves 2t. Section 2 gives the sharper bound. |
| Arbitrary small shape errors | OK | The composite of the two inclusions is a homotopy equivalence. So every affordable word survives, labels stay distinct and no play is cheaper. E1 correctly does not claim that extra components are absent. |
| Theorem 3, general complexes | OK for one reading | Steps 1 and 2 never use that A is a graph. In the circuit device, yaw is excluded because d_- <= z <= d_+ while d_+ - d_- = (cos θ - 1)b with b > 0. The argument does **not** extend to two independent slit readings. There the bad set over ρ_0 can be a curve in the plane of level pairs, and a product of slits need not avoid a curve. |

### 4.1 The zero-clearance theorem, rederived

**Rings.** Inside the chart a ring corner stays at least 0.74R from the axis in each horizontal coordinate and within 1/4 of its own tray. Shell material around a tray is thicker than 1/4. So a corner outside its closed tray would be an interior point of the shell. A corner is a limit of interior points of its ring, so the interiors would overlap. Hence the half extents E_i = R(|u_i1|+|u_i2|)+|u_i3| fit the trays: E_1, E_2 <= R and E_3 <= 3/2 for the bar; E_1, E_2 <= R+1/2 and E_3 <= 1 for the plate.

*Bar.* E_3 gives R(|u_31|+|u_32|) <= 3/2. Since u_13² + u_23² = u_31² + u_32², also R|u_13| and R|u_23| are at most 3/2. Now 1-u_11 = (u_12²+u_13²)/(1+u_11), 1+u_11 >= 15/8 and |u_12| <= 1/8 give

    0 >= E_1 - R >= (14/15) R |u_12| + (1/5) |u_13| .

So u_12 = u_13 = 0. Row two is the same. The bar cannot turn and moves only along its stroke.

*Plate.* R(|u_31|+|u_32|)+|u_33| <= 1 <= |u_31|+|u_32|+|u_33| and R > 1 give u_31 = u_32 = 0. Only a yaw θ remains, with R|sin θ| < 0.54, so α = ||U-I|| < 2/R.

**Bank.** Let q be off G. In a cube of the cover containing q, choose for each incident segment a facet inequality violated by q. The corresponding patch has q in its interior. Every interior point of the swept patch violates one facet inequality of each incident segment strictly, and the sweep misses the other segments, so its interior misses G. A sharper estimate than the source's holds near G. For normals of 1-norm one, the largest value of w.q - h_i(w) is the sup distance from q to segment i. So f(q) = dist(q,G) once this distance is below a fixed margin of the cover, and f(q) <= dist(q,G) always.

**No yaw.** Let q_v = (x,y,z) + (U-I)(v,0) be the displacement seen by the bank at offset v, and suppose f(q_v) > 2C_0α. In the best patch Q, the point -q_v/2 of the lower rod and the point q_v/2 of the upper rod coincide after the translation q_v. Turning the lower rod about its bank origin moves its point by at most C_0α. That is less than the margin f(q_v)/2 of q_v/2 in Q/2, so the interiors overlap. Hence at a legal pose both banks have dist(q_v,G) <= 2KC_0α, at the same height z. Subtracting, L(U-I)v lies within 12KC_0α of the planar set S of horizontal differences of G at equal heights. Near zero, S lies in finitely many lines, and R is chosen so large that L(U-I)v stays in that neighbourhood. The vector (U-I)v/α is close to ±Jv, so its distance from those lines exceeds d/2, and L(U-I)v is more than Ldα/2 away from them. Since Ld > 24KC_0, this is impossible for α > 0. So U = I, f(q) = 0 and q lies on G.

**Layout.** I rechecked joints, backings, posts, bridges, rings and shell by hand. For the smallest graph I also built all of them in the computer (test 9).

**Scale.** With my unoptimised constants the smallest graph already has 788 contact fields per bank and ring half-width about 2·10^9 strokes. The bar can tilt by 0.5/R as soon as the walls give way by about 0.4/R. So the rings hold the bar upright in the sense of the proof only for trims small against 1/R, here well below 10^-9 strokes. This is a theorem about ideal geometry, not a tolerance for manufacture.

### 4.2 Why the exceptional levels must be avoided

**Example.** A point translates in a box-shaped region X with coordinates (x_1,x_2,ζ). (A small cube works too if walls and posts are moved back by its half-width.) X is the union of

* the lower room [-3,-1] x [-1,1] x [-3,0],
* the corridor [-3,3] x [-1,1] x [0,1],
* the upper room [1,3] x [-1,1] x [1,4],

without two open posts. Post a = (-2.1,-1.9) x (-0.1,0.1) hangs from the corridor ceiling at ζ = 1 down to ζ = -1. Post b = (1.9,2.1) x (-0.1,0.1) stands on the corridor floor at ζ = 0 and ends at ζ = 2. The registered play A runs through (-2.5,0.5,-3), (-2.5,0.5,0), (2.5,0.5,1), (2.5,0.5,4), with ζ increasing. The slit is [-2,3], so w = 5 and the single word has price 5.

X is a ball and so is its slit part. The parts below and above the slit are boxes and the slit ends are rectangles. Each of these parts is contractible and meets A in an arc or a point. So one can first shrink the slit ends to their points of A and then extend over each part, as in E1's Lemma (b). Hence X deformation retracts onto A through maps that preserve the slit part, both flat parts and both slit ends. Property (2) of E1 holds. Property (1) fails, because the cross-section gains or loses a hole at ζ = -1, 0, 1 and 2.

**Claim.** For 5 <= B < 7 the word has infinitely many components, not one.

*Proof.* A play with Var(h) = 5+2D has total descent D < 1 in the slit. Let s be its first time at ζ = 0 and u its last time at ζ = 1, so s < u. After s it stays above -1, and before u it stays below 2, since either would cost a descent of 1. So on [s,u] it lies in Y = X ∩ {-1 < ζ < 2}, whose fundamental group is free on the loops a and b around the posts. At time s it is in the lower part of Y, an annulus around post a up to homotopy. At time u it is in the upper part, an annulus around post b. Its class in the double cosets <a>\F_2/<b> is therefore defined. The class is locally constant. For two nearby plays, the piece between their two first times stays near the lower annulus, which changes the class only by a power of a on the left. The other end is the same. Finally, all classes occur at cost exactly 5: rise to ζ = 1/2, make any loops at that height, then rise to the end. The classes of b^k a, k = 1, 2, 3, ..., are different. ∎

If the posts end only κ <= 1 below 0 and κ above 1, the same proof makes the budgets w <= B < w+2κ bad. So a collapse that respects finitely many closed tests is not enough, and E1's product over the slit is the needed extra. The capped rings in `single_meter.md` are a similar case.

**Exceptional levels occur in the real bank.** In the smallest bank, with orientation held fixed and random rates, the level 0.87661 + 4e has a second component of area about 1.98e² for e = 0.002, 0.001 and 0.0005. At 0.87661 + 3.5e and + 4.5e there is only one component. This is a slice of the device. In the full device the plate also has vertical play of order e, so I do not claim that the same level is exceptional there.

**Practical reading.** The excluded set is finite but unknown. A single slit of width τ at a uniformly random height meets it with probability at most Mτ/(1-τ), where M is the unknown number of levels. So a narrow slit at a random height is a good guess, not a guarantee.

### 4.3 Exactly critical budgets

Variation is only lower semicontinuous, so {Var(h) <= B} is closed but the variation can drop in a limit. This does no harm, because the proof takes no limit. In the first stage h(play(t)) is the same function at every stage of the deformation. In the second stage the inequality Var(h of stage s) <= Var(h of the start) holds separately for each s. So a play inside a closed budget stays inside it, also when the budget is exactly 2wm.

The minimum 2wm is attained by the registered play, which is legal with positive clearance in both conventions. At B = 2wm the new component consists exactly of the plays of the word whose reading is monotone on each of the 2m strokes. It is nonempty, contractible, and open and closed in the budget space. With the strict budget Var(h) < B the same proof gives the words with 2wm < B. At B = 0 the plays with constant reading form one contractible component when p = q, and none when p ≠ q.

For raw height this is the point that fails when touching is forbidden. The play can always be cut a little at a turn, so the infimum is not attained.

## 5. E2, step by step

| Step | Result | My reason |
|---|---|---|
| T1: the special centre is retained and its ray misses tracks and loops by 8mh | OK | Recomputed in exact rationals for five rule tables with up to five readings. The distance to the spine is exactly δ/2. |
| T1: all other rods can avoid the loops | OK | If both horizontal coefficients of w are at most 1/4, then |w.e| >= 1/2. Otherwise one coordinate of e lies in an interval of length below 8β out of 2. The excluded fractions are at most 1/2, 3/10 and 3/64, in total below 1. The three distance estimates check: at least 6.4h, more than 0.9, and 4h. |
| T1: the loop is playable with clearance and costs no x | OK | It uses only the controller's y and a follower's z, inside the nominal boxes, with x = 0. |
| T1: the loop cannot be undone | OK | On the ray, the two rod axes have points within 6√3η of each other, which is below 2(h-σ), so the interiors overlap. Behind the ray x would be below -84mh, while every projected pose has x >= -4η. So the plane vector W never vanishes, and its total angle is constant on components of every budget space. |
| T1: conclusion | OK | For any play within the budget, adding k loops at the start changes neither cost nor word and gives infinitely many angles. This holds for raw and clipped x. |
| T1: scope | OK | The direction (1/2,0) is not on the code's grid of tested directions. But it passes the code's acceptance test, and a direction on that grid also threads each loop I tried with clearance at least 4h. So the acceptance test does not protect against such loops. The selection order remains unexamined. |
| T2: shortening lemma | OK | Only the marked body is moved. The new coordinate is min(x, m-d) on [s,u], and variation splits into the parts below and above a level. The saving is at least 2d. |
| T2: theorem | OK | Correct for the raw coordinate of a freely translating body. The place of the failure is described too narrowly in the table (section 6.3). |
| T3: c(w) <= V(g) - 2rN | OK | Only inward shifts at the turns are needed. The clips agree at the turns. |
| T3: bounds for `free_plate.md` and the merging point | OK | The width is at least 2η(2d-1) from the upper bound and at most 2ρ(2d-1) from the lower bound. The bad interval of length d_(j+1) reaches below 2Ld_j as soon as 2d_(j+1)-1 > qL/η. This works for closed and open left ends. |
| T4: comb principle | OK | The replaced prefix is cheapest among all paths to its end, so the variation never increases. Continuity at stage 0 comes from C(p) being constant. No continuity of V is used. |
| T4a: puck | OK | Any path to a point of the cover alternates between x <= -2 and x >= 2, so the comb is cheapest. Costs 5, 9, 13, ... recomputed. With touching forbidden, a compact family has a margin and the same comb works inside it. |
| T4b: `exact_rods.md` with raw x | OK | 500 sampled combing paths were legal and monotone in x, including near the seam x = 1, where the two formulas agree. The same comb is cheapest for every nondecreasing function of x, so clipped and slit readings of x follow too. |
| T5 at g = 0.01 | OK | At x < 0.01 the vector (θ, y - 5 sin θ) cannot vanish. |
| T5 for other g | **GAP, repaired** | Infinitely many components below 2g holds for all g < 0.02795. The merging at 2g, as written, needs g <= 0.02641. Section 6.2 repairs the rest. |
| Summary table and status line | **GAP, repaired** | The wording is too wide in four places. Section 6.3. |

## 6. Repairs and additions in full

### 6.1 When touching is allowed the least raw travel is attained

E2 writes its bad interval as "[c(w), N(w)) when the infimum is attained, (c(w), N(w)) otherwise". The following lemma decides which case holds.

**Lemma.** Let X be a compact semialgebraic pose space, x a continuous semialgebraic function on X, and K a nonempty class of paths from p to q up to homotopy with fixed ends. Then some path in K has the least variation of x in K. The least values of all classes together have only finitely many members below any bound.

*Proof.* Triangulate X so that x is affine on each simplex and p, q are vertices. This is possible for one real function (Coste, Theorem 4.5). Let v_0 < ... < v_N be the values at vertices and δ_0 the smallest gap. Each class contains a path that is piecewise linear in the triangulation, so it contains a path of finite variation.

*Sliding.* Let v_(j-1) < x(z) < v_j. The vertices of the simplex carrying z have value at most v_(j-1) (low) or at least v_j (high), and both kinds occur. So z lies on a unique segment from a point of the low face to a point of the high face, and x increases linearly along it. For c in [v_(j-1), v_j] let D(z,c) be the point of this segment at height c. Then D is continuous, D(z,x(z)) = z, and |D(z,c) - z| <= C|c - x(z)| with C = diameter/δ_0, in the linear metric of the complex.

*Splitting time.* Let g in K have finite variation and f = x∘g. The times with f in {v_0,...,v_N} form a closed set containing 0 and 1. On each interval of the complement f stays strictly between two consecutive values and its two end limits are among these two. Call the interval a crossing if they differ and an excursion if they agree. A crossing costs at least δ_0, so there are finitely many. By Banach's formula the variation of f is the sum of the variations on all these intervals, since finitely many values have measure zero.

*Removing excursions.* On an excursion with end value v replace g(t) by D(g(t), (1-τ)f(t)+τv), and keep g at all other times. The displacement is at most C|f(t)-v|. It tends to zero at the ends of an excursion. It also tends to zero along any infinite sequence of excursions, because their lengths tend to zero and f is uniformly continuous. So this is a homotopy with fixed ends. It multiplies the variation of each excursion by 1-τ. At τ = 1 no excursion is left.

*Straightening crossings.* On each of the finitely many crossings replace f by (1-τ)f+τl, with l linear between the same end values, and move g by D. The same bound gives continuity, and the variation does not increase.

The final path is in K and costs no more than g. Its cost is a sum of at most Var(f)/δ_0 gaps between consecutive values, with repetition. Only finitely many such sums lie below a given bound. So the infimum is one of them and is attained. ∎

**Consequence.** Let all solids be closed and semialgebraic.

* *Touching allowed.* A word has a play exactly when B >= c(w). The bad interval of a registered price N(w) is [c(w), N(w)). This also holds if a word has infinitely many homotopy classes, by the finiteness statement.
* *Touching forbidden, marker on a freely translating body.* By E2's shortening lemma a word with no monotone play is present exactly when B > c(w), and the bad interval is (c(w), N(w)). A word with a monotone play is present exactly when B >= c(w).

### 6.2 Theorem 5 for 0.0264 < g < 0.0279

With overlap g the fin is {X <= -5.1+g, |Y| <= 0.1}. At x = 0 the loop uses the rectangle |θ| <= θ*, |y| <= 1 with cos θ* = 1 - g/5. The tray allows it when 10(cos θ* + sin θ*) <= 11, that is g <= 0.02795. E2 then raises x to g with the loop unchanged. This needs 10(cos θ* + sin θ*) + g <= 11, which holds only for g <= 0.02641.

*Repair.* Shrink the rectangle while x rises. For 0 <= x <= g let cos θ*(x) = 1 - (g-x)/5 and use |θ| <= θ*(x), |y| <= 1.

* On the sides |θ| = θ*(x) the disc centre has X = x - 5cos θ*(x) = g-5, so the disc just clears the fin.
* On the sides y = ±1 the disc centre has |Y| >= 1 - 5 sin θ*(0) > 0.46, which clears the fin.
* The tray value T(x) = 10(cos θ*(x) + sin θ*(x)) + x has derivative 3 - 2cot θ*(x). This is negative because θ* < 0.11. So T(x) <= T(0) <= 11.

At x = g the rectangle has shrunk to the segment θ = 0, |y| <= 1, and all loops have become trivial. Every stage costs 2x <= 2g. So all the cost-zero representatives lie in one component of P_(2g), for every 0 < g < 0.02795. ∎

### 6.3 Narrower wording for the summary of E2

1. *"Any device, contact forbidden, any price: fails at the first threshold."* The proof gives the following. Let b* be the infimum over all plays between the two seats. Either the list is wrong at b* itself, or some b > b* has no listed word, and then the list is wrong on all of (b*,b]. For the true price the failure is exactly at b*.
2. *"Windows widen with the number of turns and finally cover everything."* This needs infinitely many reduced words between the two seats with bounded gaps in length, as the text of Theorem 3 says. With finitely many words there are finitely many bad intervals.
3. *"Any device"* and the status line must be read for the raw coordinate of a marker on a freely translating body. They do not apply to a slit or clipped reading.
4. *The safe set of the puck at registered prices* is stated for touching allowed. Rows M and N above give both conventions and both pairs of seats.

### 6.4 Prices are right for every slit system

**Statement.** Let W be any finite union of disjoint compact intervals in (0,1), of total length w > 0. There is a nonempty open set of shapes, in the sense of E1, such that for every B >= 0 and both touching conventions the reduced words having a play with slit total at most B are exactly those with 2wm <= B. The same holds for arbitrary solids lying between two admissible trims e' < e. With slits in (1/2,1) it holds for separate command meters.

*Proof.* Use the collapse H of `loose_path.md` with the closed tests {ζ <= b_k} and {ζ >= a_1}. It exists for an open box of rates and all small trims. The word of a play is the reduced walk of its collapsed play. If the word has m letters, the collapsed play is at heights 0,1,0,1,...,0 at some times t_0 < ... < t_(2m). At a time of height 1 the play itself had ζ > b_k, since otherwise the test ζ <= b_k would have been kept. In the same way it had ζ < a_1 at a time of height 0. So every slit is crossed completely at least 2m times and the total is at least 2wm. The registered play attains this. For solids between two trims, the lower bound holds in the larger pose space and the registered play lies in the smaller one. For command meters, the closed set of poses with ζ >= a_1 and the plate marker outside all bands misses A, so it is illegal for small trims. Hence the band cannot change while ζ >= a_1. The collapse keeps the region ζ >= a_1, so each crossing is charged to the command that the collapsed play shows. ∎

So the exact distance can be prescribed with the slits chosen first. Only the statement about single contractible components needs the levels to be avoided.

## 7. What I certify

For ideal rigid bodies and ideal readings, and relying on the standard theorems listed in section 8:

1. **E1 Theorem 1, as written.** For the two loose bodies of `loose_path.md` and any finite family of partial injections, there are slits with total length w as close to 1 as desired and a nonempty open set of shapes, with every facet plane free in offset and slope, for which the following holds. For every two seats, every B >= 0, and touching allowed or forbidden, the plays with slit total at most B are homotopy equivalent to the discrete set of reduced words with 2wm <= B. The least total 2wm is attained. The same holds for Var(h) < B with 2wm < B.
2. **E1 Theorem 2, Theorem 3 (one scalar reading), Proposition 4 and the shape-error statement, as written**, and the statement of section 6.4.
3. **E2 Theorems 1 to 4, as written**, with the wording of section 6.3 for the summary, and the lemma of section 6.1.
4. **E2 Theorem 5 for 0 < g < 0.02795**, with the repair of section 6.2.
5. **The table in section 3.** Row I and the word prices in rows F to H are theorems of other notes, which I read but did not fully referee.

## 8. Machine checks and sources

`python3 -B lab/unified/E1_review_R7_checks.py` takes about two minutes and passes. These are tests, not proofs. They use floating point except where stated.

1. Ring argument for R = 1000: with walls relaxed by 1e-4, 1e-5, 1e-6 the bar can turn by at most 0.14/R, 0.014/R, 0.0014/R. The plate's tilt tends to zero and its yaw stays within 0.5/R.
2. Bank for the smallest graph (two seats, one transition): 17 cubes, 788 fields. All 3966 sampled points off the graph lie inside a patch. f equals the distance below 0.0128.
3. Two banks with their real offsets: registered poses have no overlap. All 200 yawed poses hugging the graph have a real overlap of two rods.
4. Cross-sections of the trimmed bank: the extra piece at 0.87661 + 4e.
5. E2 Theorem 1 in exact rationals, including the code's acceptance test. 100 ordinary centres were rerouted with accepted grid directions.
6. 500 combing paths for E2 Theorem 4b.
7. The range of g in E2 Theorem 5.
8. Safe budgets of the puck at registered prices, in exact rationals.
9. The whole device for the smallest graph, 3159 pieces per mover and 20 shell blocks: at 12 registered poses no two bodies overlap, and 12 small moves out of the allowed boxes all hit the shell. Joints, backings, posts, bridges and rings are connected in volume.

`E2/check.py` also passes. In a separate short computation the boundary of the region in section 4.2, and of its slit part, is one closed surface with Euler number 2, so both are balls.

**Sources opened.** [Hatcher, Chapter 0](https://pi.math.cornell.edu/%7Ehatcher/AT/ATch0.pdf): Corollary 0.20, where deformation retractions fix the subset at all times, and Proposition 0.16. [Coste, An introduction to o-minimal geometry](https://perso.univ-rennes1.fr/michel.coste/polyens/OMIN.pdf): Theorem 4.5 (triangulation of one continuous real function on a closed bounded set, compatible with finitely many subsets) and Theorem 5.22 (Hardt, compatible with finitely many subsets, no properness needed). Semialgebraic sets are a special case. ANR facts: [Proc. AMS 40 (1973)](https://www.ams.org/proc/1973-040-01/S0002-9939-1973-0331311-X/) and [nLab](https://ncatlab.org/nlab/show/ANR).

**Not opened.** Hardt's paper itself, and the page by Fichou cited in `loose_path.md`. In the text I could get of Coste's semialgebraic notes, cited there for the compatible form, the chapter with Hardt's theorem was missing. The o-minimal version above covers the use.

## 9. What remains doubtful or unchecked

* **Most doubtful:** everything in E1 rests on the zero-clearance theorem of `loose_path.md`. I rederived it and tested one small graph. I did not test larger graphs by computer. Nothing here is checked in Lean.
* No admissible trim or exceptional level of a full device has been computed. By section 4.1 the trims are extremely small.
* Whether the rod selection in `lab/lane_plate.py` leaves loops of the kind in E2 Theorem 1.
* Whether raw travel at true prices gives one contractible component per word on any loose spatial device.
* Sections 6.1, 6.4 and the example in 4.2 are new here and have not been refereed.
* `PeakBudget.lean` was not rerun. The excursion-count theorem of `loose_path.md`, the decoder of `free_plate.md` and the clipped theorem of `exact_rods.md` were read but not refereed.
