> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

# Loose parts and every budget on raw travel

**Status: REFUTED as stated, for `free_plate.md` and for every loose device priced nominally or with contact forbidden. PROVED positive under hypotheses: with true (loose) prices and contact allowed, an explicit planar rotating device works at every budget. OPEN: a full SO(3) device with the two movers of `free_plate.md`.**

## Setting

Plays are continuous paths on [0,1] in the legal space M between fixed seats, with the uniform topology. V is the total variation of one marker coordinate x. P_b = {plays with V <= b}. For a set of words W and a price c, W_b = {w : c(w) <= b}, a discrete set, finite at each b. "Nominal price" N(w) is the raw cost of the registered play of w. "True price" c(w) is the infimum of V over plays decoding to w (for a single path-homotopy class K, c(K)).

Summary of safe budgets.

| Device and price | Safe budgets |
|---|---|
| `free_plate.md`, allowed but adverse rod directions | none at which a play exists, for raw or clipped x (Theorem 1) |
| Any device, turning plays, nominal price | nothing in [c(w), N(w)) when the infimum is attained, (c(w), N(w)) otherwise. Windows widen with the number of turns and finally cover everything (Theorem 3) |
| Any device, contact forbidden, any price | fails at the first threshold of a turning class. Using V < b removes this particular obstruction (Theorem 2) |
| `exact_rods.md` or the loose puck below, contact allowed, true price | all budgets (Theorem 4) |
| Same, contact forbidden, true price | all except b = c(w) for turning w (Theorem 4) |
| Puck-like device with a burr of overlap g | raw budgets [0,2g) fail (Theorem 5) |

## Theorem 1. The `free_plate.md` recipe permits devices that fail at every budget

**Statement.** Take any rule system in which some follower has a nonempty command table, so its drawing has m >= 8 segments. The instructions of `relative_rods.md`, used in `free_plate.md`, permit a choice of rod directions for which the following holds. For all seats a, b and every budget b0, raw or clipped, the space P_{b0} is either empty or has infinitely many path components decoding to one and the same word. Hence it is never homotopy equivalent to a finite set of words. This holds for both contact conventions and for the shape tolerance sigma stated there.

The recipe only asks that for each retained centre c the ray c+te, e=(u,v,1), |u|,|v|<=1, miss the drawing T by 4h. The freedom is used as follows. The code `lab/lane_plate.py` uses one particular (lexicographic) selection. **I have not decided whether that selection has such loops.**

**Construction.** Let h = delta/(384m), delta = 1/8, y0 = 6(n+1), a = 24mh. All grid centres are multiples of h, as in the compiler. For every reading i of the chosen follower use relative coordinates (x, y-p, z) and let

* Lambda_i = {x=0} times the boundary of [y0-a, y0+a] x [4i-2a, 4i]. Its top side lies on the spine.
* c_i = (-84mh, y0, 4i-192mh) with direction e=(1/2, 0, 1).

*c_i is retained.* Its distance to spine i is 192mh = delta/2. Everything else in T is farther, because y0 is at distance at least 2n+6 from all strand points and other heights differ by at least 4.

*The special ray misses T and all Lambda_j by 8mh >= 4h.* With s the height above the centre of the square, the ray is (s/2, y0, 4i-a+s). The distance to the spine and to the top side is min_s max(|s|/2, |s-a|) = 8mh. The bottom side is symmetric. The vertical sides are a away in y. At another height 4i' the ray has |x| at least about 2, and at x = L it is above every track.

*All other rods can be made to miss T and all Lambda_j by 4h.* Take a retained c and choose e uniformly in [-1,1]^2. For a plane through c with normal ||w||_inf = 1, the directions with |w.e| < beta <= 1/2 form a fraction at most 4 beta. Indeed if both horizontal coefficients are at most 1/4 there are none, and otherwise one coordinate is confined to an interval of length less than 8 beta out of 2.

* Segments of T: as in the direction lemma exclude |w.e| < 1/(8m) for each of m planes. The fraction is at most 1/2, and T is missed by 4h.
* At most one reading j has |c_z-4j| < 2. For its loop take planes through c and the three sides off the spine, with beta = 1/40. The fraction is at most 3/10. For t <= delta/4 the ray is at least delta/2 - delta/4 - delta/8 from Lambda_j, which lies within 2a = delta/8 of T. For t >= delta/4 its distance to each plane is at least (delta/4)(1/40)/3 = 0.8mh >= 6.4h.
* For every other loop take beta = 12h = 1/(256m). There are at most 3n <= 3m such planes, so the fraction is at most 3/64. For t <= 1 the ray is more than 0.9 away in height. For t >= 1 its distance to each plane is at least beta/3 = 4h.

The total is at most 0.5 + 0.3 + 0.047 < 1. The surviving set has positive measure, and contains a rational direction because it contains the complement of finitely many open strips, whose boundaries have measure zero.

Thus T and the Lambda_i have clearance at least 2h from all rods. Inside the relative box the exclusion guarantee is unchanged, since every retained centre still has its rod pair.

**The loop is playable.** From the seat with reading i slide the controller along the spine to y = y0-a. Then move the controller's y and the follower's z around the square with x = 0 and p = 0. The translations stay in the nominal boxes I_0, I_i (z goes **down** from 4i, so also i = n is fine). Other followers see only their own spines. All the ring, shaft and bridge clearances in `free_plate.md` are asserted for the whole nominal boxes. Hence the loop has positive clearance, and its x-variation is zero.

**The loop cannot be undone.** Project a captive pose to relative displacement q as in `free_plate.md`, "What the exposed posts report". I claim q never lies on the full line through c_i in direction e.

* For t >= 0, at q = c_i+te the nominal centrelines of the two special rods have a common point. That note bounds the error of every core point by 3 eta, so the actual points are within Euclidean distance 6 sqrt(3) eta < 2(h-sigma). Each is the centre of a ball of radius h-sigma in its rod. The interiors overlap, which is illegal even if touching is allowed. The ray leaves the box while both rods are still present, because they extend to height 20B.
* For t < 0, x < -84mh. Every projected pose has x >= -4 eta and eta = h/100.

So W(q) = (q_x - (q_z-4i+a)/2, (q_y-y0)) is a continuous nonvanishing plane vector along any play. Its total angle is an invariant of plays with fixed endpoints, constant on path components of P_{b0}. Going k times round Lambda_i adds 2 pi k.

**Conclusion.** Given a play in P_{b0}, precede it by: spine to y0-a, k loops, and back. This adds no x-variation and no stroke, so the word is the same. Different k give different angles. QED

If instead the full planar length of the controller marker is charged, each loop costs 4a = 96mh = delta/4 = 1/32 in y. Then there are extra components at all budgets at least c + 1/32 for starting words whose play passes y0, but only finitely many per budget from this source.

This does not contradict the repository. `free_plate.md` says slack and rotations may introduce extra play components. The theorem shows that the disclaimer cannot be removed from the recipe, even for its clipped meter.

## Theorem 2. With contact forbidden no price works at every closed budget

**Statement.** Let M be open in the pose space of finitely many rigid bodies, in any dimension and with rotations allowed. Let x be one coordinate of a marker on a freely translating body. Suppose seats a, b are joined by a play of finite V, but by no play monotone in x. Then for every set W and price c with W_b finite at every b, there is a budget with P_b not homotopy equivalent to W_b.

**Shortening lemma.** A nonmonotone play g in M can be deformed, fixing endpoints and without raising V, to a play with strictly smaller V.
*Proof.* Up to sign there are s<t<u with x(g(t)) > max(x(g(s)), x(g(u))). Let m be the maximum on [s,u]. Translate the marked body by -r in the x direction, for 0 <= r <= r0. By compactness of g([s,u]) and openness this stays legal for small r0. Apply on [s,u] the time-dependent translation (x(g)-(m-d))^+, with d < min(r0, m - max of the end values). The new coordinate is min(x(g), m-d). This vanishes near s and u. The variation of a function f is that of min(f,k) plus that of max(f,k), so V falls by at least 2d. Varying d from 0 gives the deformation. QED

*Proof of the theorem.* Let b* be the infimum of V. By the lemma it is not attained, so P_{b*} is empty while P_b is nonempty for b > b*. If the equivalences held, W_b would be nonempty for all b > b*. These are decreasing finite sets, so their intersection W_{b*} is nonempty. Contradiction. QED

The same lemma applies in each homotopy class. Every class without a monotone play appears on an open half-line (c(K), infinity). It applies to Euclidean marker length with "straight" in place of "monotone": if a play is not a straight monotone traversal, some arbitrarily short marker subpath is not one. Replace it by its chord, moving the marked body by the small difference. The clipped meter escapes because it is constant near its turning places, so it cannot be shortened by this translation. Lower semicontinuity of V alone does not give attainment here, since M is not closed.

## Theorem 3. Nominal prices fail on windows, and the windows merge

**Statement.** Let g be a registered play of w whose x-history has N strict turns between monotone strokes, each of length at least 2r. Suppose at every time the marked body can be translated by any |s| <= r in the x direction. Then
$$c(w)\le V(g)-2rN .$$
So every budget in [V(g)-2rN, V(g)) has an affordable play of a word which the nominal price declares unaffordable. In particular |pi_0(P_b)| > |W_b| there, when distinct words lie in distinct components and the nominal budget set is finite, provided that each nominally affordable word is realized at its price.

*Proof.* On a stroke between a minimum and a maximum clip x to [min+r, max-r], clipping only at ends that are turns. The clips agree at each turn and change x by at most r. Translate the body by the change. Each turn saves 2r. QED

**For `free_plate.md`.** A word of d letters has 2d strokes of length L and 2d-1 turns. The controller has clearance at least eta along the track motions. Combining with that note's lower bound (raw clipping level rho, plus the unavoidable travel rho at the two seats),
$$2d(L-2\rho)+2\rho\ \le\ c(w)\ \le\ 2d(L-2\eta)+2\eta\ <\ 2dL .$$
Use eta minus the small shape-error loss for imperfect specimens. The width of the window is at least 2 eta(2d-1). It is **not** of size O(clearance) uniformly in d. If reduced words between the two seats have lengths d_1<d_2<... with gaps at most q, every budget above 2L d_J is unsafe, where J is least with 2d_J - 1 > qL/eta. Indeed then each window reaches below the preceding nominal price. When the set of lengths is finite there are only finitely many windows.

So "fails near critical values, fine outside all windows" is true only for a bounded range of budgets. The remedy is to use c(w) as the price rather than N(w).

## Theorem 4. True prices work in explicit loose devices

**Comb principle.** Let K be a path-homotopy class, viewed in the universal cover of M with start p. Suppose there is a continuous choice C(m) of a path from p to each point m of the cover, with C(p) constant and V(C(m)) equal to the least V of any path from p to m. Then for every b, the plays of K in P_b form an empty or contractible space, nonempty exactly for b >= c(K).
*Proof.* At stage t replace g|[0,t] by C(g(t)) run on [0,t], keep the rest. At t=0 this is continuous because C(p) is constant. V never increases, since C(g(t)) is cheapest. At t=1 all plays have become C(endpoint). Although V is only lower semicontinuous, no continuity of V is used. Classes are open and closed in P_b. QED

**4a. A puck that rotates.** One body moves rigidly in the plane (x,y,theta). It has two rigidly joined layers.

* Lower layer: disc of radius 1, centre v, and marker at v. The fixed island there is a disc of radius 1 at the origin.
* Upper layer: a centred square of half-side 10. It stays in the fixed square tray of half-side 13.

With contact allowed the legal set is |v|_2 >= 2 and 10(|cos theta|+|sin theta|)+|v|_inf <= 13. As |v|_inf >= sqrt 2, the component with theta near zero has |theta| < 0.18. It rotates: at |v|_inf = 2.5 there is strict clearance on both sides. Seats are (-2.5,0,0) and (2.5,0,0). Reduced words are the windings round the island, described by the number j of half-turns and a sense. j is odd between the two seats and even from a seat to itself.

**Result.** For every b >= 0, P_b is homotopy equivalent to the discrete set of words with c_j <= b, where c_0 = 0 and c_j = 4j+1 for j >= 1. Every component is contractible. With contact forbidden the same holds (weakly contractible components) for every b except b = c_j with j >= 2, where the words of that j are missing.

*Proof.* The constraint is monotone in |theta|, so theta can be shrunk to zero with v fixed. It remains to comb A = {|v|_inf <= 3, |v|_2 >= 2}. Its caps x <= -2 and x >= 2 are convex rectangles. Above and below the island are strips, with interval levels sqrt(4-x^2) <= y <= 3 in the top one. In the cover caps and strips form a line. From p go straight to any point of its cap. For a point (x,y) of the top strip leaving a left cap put f = min(1,x+2), y' = y+f(3-y), and use the polygon

p, (-2,y'), (x,y'), (x,y).

It is legal. For x >= -1 we have y' = 3. For x < -1 the lower boundary decreases toward x = -2. At x = -2 it is the straight cap path, and at x=2 it ends with a vertical segment from (2,3). Continue in the right cap by the straight segment from (2,3). Repeat with (2,3) in place of p, using reflections. Constant speed parametrization of these continuously varying polygons is continuous. The x-variation is least because any path to that point of the cover must alternate between x <= -2 and x >= 2. Between the seats or from a seat to itself this gives 0.5+4j+0.5. Apply the comb principle, prepending theta-shrinking at the end m of each path.

If contact is forbidden, a compact family lies in the closed device with |v|_2 >= 2+e and the tray bound 13-e for some e>0. Its comb has the same form and contracts the family inside P_b. Nonemptiness needs b > 4j+1 for j >= 2, by Theorem 2. For j = 1 the cost 5 is attained by a monotone play. QED

**The same device with nominal prices.** The centred track |v|_inf = 2.5 costs 5j. From left to right the unsafe windows are [4j+1,5j) for odd j >= 3. The safe set is exactly
[0,13) u [15,21) u [25,29) u [35,37), and **every b >= 37 is unsafe**. The window for j=9 is [37,45), for j=11 it is [45,55), and later ones overlap.

**4b. `exact_rods.md` with raw x.** That device has positive clearance but fixed orientations and ideal guides. With contact allowed and its epsilon < 1/8, every component of every raw P_b is contractible. There is one for each reduced word of d letters with c_d <= b, where
$$c_0=0,\qquad c_d=2d(L-2\epsilon)+2\epsilon\quad(d\ge1).$$
This extends its clipped theorem to raw x.
*Proof.* Use its caps x <= epsilon and x >= L-epsilon (convex for a fixed vertex label) and its edge regions. At fixed x in an edge region, the straight segment to the canonical strand point s(x) is legal, since every witnessing thickened segment contains both. For epsilon <= x <= 1 the witness for each follower is the first straight piece of its strand, and that remains so on moving x alone down to epsilon. Comb: in the first cap go straight. On an edge leaving a cap with arrival point p, put f = clip((x-epsilon)/(1-epsilon)) and m' = m+f(s(x)-m). Go from p straight to m' shifted to x=epsilon, then shift x up to m' when x <= 1, and straight to m. For x >= 1 go from p to s(epsilon), follow s to s(x), and then straight to m. Both agree at x=1 because the strand is straight up to there. On reaching the next cap go to s(L-epsilon) and then straight. Right-to-left edges are symmetric. Least cost follows as paths alternate between the caps; the first and last strokes start and end at x=0. Two edges join each right vertex, so reduced graph walks between seats are reduced words. QED

If contact is forbidden, take the open set of displacements at distance < epsilon from the drawings. For small epsilon this is the interior used in that note, since near a vertex the distance to a cone has no positive local maximum. Compact families lie in a smaller closed thickening. The conclusion is weakly contractible components, with b > c_d for d >= 1. Nominal prices 2dL fail on [c_d, 2dL), of width 2 epsilon(2d-1).

Thus a proof that looseness or rotation *by itself* forbids exact raw budgets is impossible. What matters is that fixed-x sections are simple and that the true price is used.

## Theorem 5. A small burr creates a pass level between plays of one word

One planar rigid body has a centred square of half-sides 10 and, in another layer, a thin arm ending in a disc of radius 0.1 centred at body point (-5,0). The square's tray has half-width 11 and half-height 13. In the arm's layer there is a fixed fin {X <= -5.09, |Y| <= 0.1}. (Carry the arm in its own free layer.) Seats are v = (0,2) and (0,-2) with theta = 0. Without the fin all P_b are contractible: shrink theta, then use straight combing in the rectangle.

**Statement.** With the fin and contact allowed, P_b has infinitely many components for all 0 <= b < 0.02. Representatives of all of them with V=0 lie in one component of P_0.02.

*Proof.* The disc centre is (x-5cos theta, y-5 sin theta). At x=0 it clears the fin whenever cos theta <= 0.998, for instance at |theta| = 0.08, while the tray permits |theta| <= 0.105. The rectangle |theta| <= 0.08, |y| <= 1 has legal boundary at x=0. A play with V<0.02 starts and ends at x=0, so always x<0.01. Then theta=0 and y-5 sin theta=0 cannot both hold, since the disc centre would be (x-5,0), at distance below 0.1 from the fin. So the angle of (theta, y-5 sin theta) is an invariant, and winding around the rectangle changes it at V=0. At x=0.01 all |theta| <= 0.08, |y| <= 2 are legal, a convex set. Raise x to 0.01 first, perform the play, and lower x. Raising x gradually only increases the distance to the fin. This costs at most 0.02 and joins all such plays. QED

Replacing 0.01 by any overlap 0<g<0.0279 gives the window [0,2g), by the same proof with a suitable angle below the tray limit. At overlap zero the threshold is zero. Hence an arbitrarily small change of the fin length can change P_0 from connected representatives to infinitely many components. Raw-budget exactness is not stable under arbitrary small shape errors. This example concerns small budgets and is not a modification of `free_plate.md`.

## What was checked

`python3 /home/user/unified/E2/check.py` (about one second).

1. Exact rationals: c_i retained, special rays at least 8mh from T and every loop, for four rule tables with n <= 3. Also 160 random ordinary centres near loops were rerouted with clearance 4h. The full field was not enumerated.
2. A grid search including theta and winding gives puck costs 0,5,9,...,29 for j=0..7. The safe set was recomputed on a 0.1 grid to b=150. 20,000 sampled combing polygons were legal and monotone.
3. The fin level has one hole for x = 0, .004, .008, .0099 and none at .01, .02.

These are sanity checks. The proofs are by hand, not in Lean.

## Dependencies and what remains

* Theorem 1 relies on the confinement and error bounds in `free_plate.md` and the contact estimate in `relative_rods.md`. The weakest point is scope: it shows that the recipe allows bad devices, not that the compiler's own direction choice is bad. Theorem 3 applies to that compiler choice too.
* Theorem 4b relies on the cap and edge analysis in `exact_rods.md`.
* Not proved: a spatial device with full SO(3) freedom, nontrivial commands, and contractible components at every true-price raw budget. Theorem 4a has planar rotations only. Theorem 5 and Theorem 1 show that this needs control of each fixed-x section, which the collapse in `loose_path.md` does not provide.
* No claim of historical priority. The comb argument is an elementary prefix-replacement argument, already used in `exact_rods.md` on trees.
