> The [index](../../index/theorems.md) gives the current status of each statement.

**Status: written. Complete proof, no second reading. The finite part is in Lean ([MeterCount](../../proofs/MeterCount.lean)). [A program](../../lab/meter_count.py) tests the rest on small complexes.**

# 2n + 5 travel meters are enough in dimension n

A point moves in a closed solid in three-space from a fixed start to a fixed finish. Each meter adds up how far one linear projection of the point travels, forward and back, and each meter has a cap. **For every nonempty finite simplicial complex K of dimension n there is such a solid with 2n + 5 capped meters whose space of affordable plays is homotopy equivalent to K.** Every cap can move on its own inside an open interval without changing the answer.

The earlier count was 2(n + 1)(n − 1) + 5 from [full flags](universal_layers.md), which is quadratic. In dimension two the count falls from eleven to nine, in dimension three from 21 to 11. Some complexes of dimension n need at least [(n − 7)/2 meters](travel_meters.md), so the true number grows linearly.

## Why the old count was quadratic, and the idea

The old design lets the player pick a chain of faces and compares every pair of ranks. That needs about 2h rows for each of h − 1 lower ranks, with h = n + 1.

Here the faces are never compared with each other. Each is compared with a common witness, a position p(v) in [0, h] for each vertex v of K. Level k reads from the witness the set {v : p(v) ≥ k}. The player may claim "at level k the set is F" for a nonempty face F. Two rows check a claim, since a set is determined by its binary code and an equality of codes is two inequalities. There are h levels, so 2h rows. One more row asks for at least one claim. Two meters keep the motion in order. The total is 2h + 1 + 2 = 2n + 5.

A level is unreadable while some p(v) lies strictly between k − 1 and k. A point of K has at most h positive coordinates and one of them can be held at h, so at most h − 1 levels are unreadable at once. This is why h levels are enough.

## Part 1. A system of 2n + 3 inequalities with solution set K

Let K be nonempty with vertices 0, …, N − 1. Write code(F) = Σ_{v∈F} 2^v and W = 2^N − 1. A *label* is a pair (k, F) with 1 ≤ k ≤ h and F a nonempty face. Let L be the number of labels. For each level define two functions of a real number p.

* up_k is 0 for p ≤ k − 1, rises linearly to 1 on [k − 1, k − 2/3] and stays 1.
* down_k is 1 for p ≤ k − 1/3, falls linearly to 0 on [k − 1/3, k] and stays 0.

At every p at least one of them is 1. The variables are p(v) ∈ [0, h] for each vertex and y(k, F) ∈ [0, 1] for each label. The conditions are, for every level k,

* (vote) Σ_{labels} down_1(y) ≤ L − 1 + e,
* (k+) Σ_v 2^v up_k(p(v)) + Σ_F up_1(y(k, F)) (W − code F) ≤ W + e,
* (k−) Σ_v 2^v down_k(p(v)) + Σ_F up_1(y(k, F)) code F ≤ W + e.

The allowance e may be a different number in [0, 1/4) in each condition. Let Z be the set of solutions.

**Theorem 1.** Z is homotopy equivalent to K.

**Claims are exact.** For a label let C(k, F) be the set of p with Σ_{v∉F} 2^v up_k(p(v)) ≤ e and Σ_{v∈F} 2^v down_k(p(v)) ≤ e, with the e of (k+) and (k−). In C(k, F) each v outside F has p(v) ≤ k − 1 + 1/12 and each v in F has p(v) ≥ k − 1/12.

*Lemma 1.* Suppose y(k, F) ≥ 1/3. Then a solution has p ∈ C(k, F). Conversely, if p ∈ C(k, F), and F is the only label of level k with y > 0, then (k+) and (k−) hold. They also hold when no label of level k has y > 0.

*Proof.* If y(k, F) ≥ 1/3 then up_1(y) = 1. So Σ 2^v up_k ≤ code F + e and Σ 2^v down_k ≤ W − code F + e. Let G be the set of v with down_k(p(v)) < 1. There up_k = 1. So code G ≤ code F + e, and W − code G ≤ W − code F + e. The codes are integers and e < 1, so they agree and G = F. Subtract the full terms from both sums. For the converse, in (k+) the members of F pay at most code F, the others at most e and the claim at most W − code F. The same count works for (k−). Without claims both sums are at most W. ∎

**Which labels can hold together.** Call a nonempty set of labels *descending* if its levels are distinct and k < k' implies F ⊇ F'.

*Lemma 2.* For a set σ of labels the intersection C(σ) of its C(k, F) is nonempty exactly when σ is descending, and then it is contractible.

*Proof.* A point p of C(k, F) determines F, as the v with p(v) ≥ k − 1/12. For k < k' every v in F' has p(v) ≥ k' − 1/12 > k − 1 + 1/12, so it lies in F. Conversely let the levels be k_1 < … < k_s. Put k_0 = 0, F_0 = all vertices and F_{s+1} = ∅. Let B(σ) be the box where p(v) ∈ [k_j, k_{j+1} − 1] for v ∈ F_j ∖ F_{j+1}, with upper end h when j = s. It is nonempty and lies in C(σ). Move each p(v) in a straight line to the nearest point of its interval. Raising p(v) to k_j lowers the functions down_k with k = k_1, …, k_j, which are those checked for v ∈ F_1, …, F_j, and up_k stays 0 for k = k_{j+1}, …. Lowering p(v) to k_{j+1} − 1 lowers up_k for those later levels and keeps the earlier down_k at 0. So the motion stays in C(σ) and ends in a convex box. ∎

Let Δ be the simplicial complex whose simplices are the descending sets.

*Lemma 3.* Z is homotopy equivalent to Δ.

*Proof.* Let Z_0 be the set of pairs (p, w) with w a point of Δ in barycentric coordinates and p ∈ C(supp w). Its projection to Δ is a homotopy equivalence, because Z_0 is glued from the products C(σ) × σ and every C(σ) is contractible (Hatcher, Section 4.G). It remains to compare Z and Z_0. Put g = 1 − down_1, which is positive exactly for y > 2/3.

From Z to Z_0 send (p, y) to (p, g(y)/Σ g(y)). The vote gives Σ g ≥ 1 − e > 0. A label with g > 0 has y > 2/3, so it holds at p by Lemma 1, and the support is descending.

From Z_0 to Z send (p, w) to (p, y'') with y'' = min(1, L w). Some w is at least 1/L, so some y'' is 1 and the vote holds. Labels with y'' > 0 hold at p, so at most one per level occurs and Lemma 1 gives the other rows.

Starting in Z, go from y to max(y, y'') and then down to y'', linearly. In the first step only labels with y > 2/3 change, so up_1 stays 1 and g grows. In the second step all terms up_1 fall, and a label with y'' = 1 stays at 1. So all conditions hold throughout. Starting in Z_0, the new weights have their support in supp w, and linear interpolation stays in Z_0. ∎

*Lemma 4.* Δ is homotopy equivalent to K.

*Proof.* Let A be the set of p ∈ [0, h]^N whose positive coordinates form a face of K and whose largest coordinate is h. Dividing by the sum of the coordinates is a homeomorphism from A to K. Let A(k, F) be the part of A where p(v) ≥ k on F and p(v) ≤ k − 1 off F. These sets cover A. Indeed p has at most h positive coordinates, one of them h. The others number at most h − 1, so one of the h open intervals (k − 1, k) contains no coordinate. Then F = {v : p(v) ≥ k} is nonempty and lies in a face.

An intersection of these sets over σ is empty unless σ is descending, as before. If σ is descending it is contractible. First shrink the coordinates outside F_1 to zero. They are at most h − 1, so the maximum is untouched, and the support only shrinks. What remains is a product of intervals and of {q ∈ [k_s, h]^{F_s} : max q = h}. The last factor contracts to (h, …, h) along straight lines. By the nerve theorem A is equivalent to Δ. ∎

This proves Theorem 1. With fewer than h levels the sets in Lemma 4 miss points of A.

## Part 2. The solid

Each variable becomes a *stage*. A vertex stage has the interval J = [0, h] and pays 2^v up_k/2^N on row k+ and 2^v down_k/2^N on row k−. A claim stage has J = [0, 1] and pays down_1 on the vote, up_1 (W − code F)/2^N on k+ and up_1 code F/2^N on k−. All other charges are 0, so all charges lie in [0, 1]. Let b_j be the right sides, divided by 2^N except for the vote.

Order the rows as vote, 1−, …, h−, 1+, …, h+. In a claim stage the vote charge never increases with y and all later charges never decrease. In a vertex stage the charges up to h− never increase with p and the later ones never decrease. So **in each stage the rows that prefer a large value come before the rows that prefer a small one.** This order lets one meter protect the value.

**Shape.** A stage is a stack of pieces of height two: an entrance, a run of *slots*, an exit. The run is: the vote slot, a blank slot, the slots of 1−, …, h−, a second blank slot, the slots of 1+, …, h+. Blank slots charge nothing. There are q = 2h + 3 slots, and the l-th has slope s_l = 3l. The entrance has slope 1 and the exit slope S = 3q + 3. Stack all stages, M in number, in height z from 0 to H = 2M(q + 2). Let B(z) be the continuous function with B(0) = 0 and these slopes, and write y' = y − B(z).

Give stage i the range x ∈ o_i + J, called its *strip*, with gaps at least one between consecutive ranges, increasing in i. Let x run over [0, X] in all, with room at both ends. At distance t from the bottom of a piece put d = min(t, 2 − t) and allow

* entrance: 0 ≤ x ≤ X and κ − 1 ≤ y' ≤ κ with κ = 1 − t/2,
* slot with charge c: x ∈ o_i + J and max(−1, c(x − o_i) − 2(1 − d)) ≤ y' ≤ 2d,
* exit: as the entrance with κ = t/2, and with κ = 0 throughout the last exit.

At a shared height both descriptions are allowed. They agree in y' there. This is a compact polyhedron with connected interior. The y' range always has length at least one. The start is (0, 0, 0) and the finish (X, B(H), H).

**Meters.** x, z, and y − s_l z for the 2h + 1 slots that are not blank. For row j in slot l put C_j = 2M(S − 1 + Σ_m |s_m − s_l|). The caps are

 V_x ≤ X + 2ξ, V_z ≤ H + 2ζ, V_j ≤ C_j + 2b_j, with 0 ≤ ξ ≤ 1/12 and 0 ≤ ζ < 1.

**Theorem 2.** The space of all continuous timed plays within these caps, with waiting, contact and reversal allowed, is homotopy equivalent to Z and therefore to K.

*Canonical plays.* For a solution u = (u_i) of Part 1 let z rise at constant speed, hold x = o_i + u_i through the strip of stage i, move x linearly between strips, and put y' = d · c(u_i) in slots and y' = 0 elsewhere. This is legal, because d c − c + 2(1 − d) = (1 − d)(2 − c) ≥ 0. The functional y − s_l z falls before slot l, rises by c and falls by c inside it, and rises after it, since other slopes differ from s_l by at least three. So V_j = C_j + 2 Σ_i c_j(u_i), which is within the cap. Call this play S(u).

*Reading a value.* Let R(t) be the largest height up to time t. Downward travel in z is at most ζ, so z ≥ R − ζ. In stage i use the blank slot that separates its two kinds of rows, the first one for claims and the second for vertices. Say it starts at height m. Let t_i be the mean time, weighted by a fixed bump function of R supported in (m + 1, m + 2). It depends continuously on the play, and R(t_i) lies in (m + 1, m + 2). So z(t_i) is in the blank slot and x(t_i) − o_i ∈ J. Before t_i the height is below m + 2 and after t_i it is above m. So **no later row is met before t_i and no earlier row after t_i.**

Downward travel in x is at most ξ. So the value p = x(t_i) − o_i and the value p' at a visit to another slot of the stage satisfy p' ≤ p + ξ before t_i and p' ≥ p − ξ after. To absorb ξ use the map η of J to itself given on each [k − 1, k] by

* η(p) = max(k − 1, p − ξ) for p ≤ k − 2/3 + ξ,
* η(p) = min(k, p + ξ) for p ≥ k − 1/3 − ξ, and linear between.

It is continuous and nondecreasing. It satisfies up_k(η(p)) ≤ up_k(p − ξ) and down_k(η(p)) ≤ down_k(p + ξ) for every k. Put E(γ)_i = η(x(t_i) − o_i).

*E(γ) is a solution.* Take the first visits to the bottom of each stage, to the bottom, middle and top of slot l in each stage, and to the finish. First visits are ordered by height. Alternate signs in the differences of y − s_l z. Stage bottoms have y' ≥ 0 and positive sign, slot bottoms and tops have y' ≤ 0 and negative sign, and slot middles have y' ≥ c(x − o_i) and positive sign. So V_j ≥ C_j + 2 Σ_i c_j(p'_i), where p'_i is the value at the middle. By the choice of η this is at least C_j + 2 Σ_i c_j(u_i) for u = E(γ).

*E S is homotopic to the identity.* E(S(u)) = η(u). On the segment from u to η(u) every charge is at most its value at u, since each charge is monotone and is no larger at η(u). So the segment stays in Z.

*S E is homotopic to the identity.* Let γ be a play and u = E(γ). Each step is continuous in γ and stays within the caps.

1. Let x̂(z) be the function that equals o_i + u_i from the bottom of the slots of stage i to one unit above their top, is linear between, and goes from 0 to X. Move x(t) linearly to x̂(R(t)). Both ends cost at most the cap in x and variation is convex. While z is in strip i, R exceeds z by less than one, so the target is o_i + u_i. In a slot before t_i the charge at any value between p' and u_i is at most the charge at p', again by monotonicity and the choice of η. The same holds after t_i. So the lower bound on y' only relaxes. No other meter sees x.
2. Now x depends on R alone. Write the remaining bounds as lower(z) ≤ y ≤ upper(z), with u fixed. Both are continuous and nondecreasing in z, because slot slopes are at least three and the added terms have slope at most two. For 0 ≤ a ≤ 1 replace y and z at time t by their maxima over [t − a, t]. The bounds survive, by taking maxima. The height stays between z(t) and R(t), so x still fits. The [sliding maximum lemma](../spaces/stable_diagrams.md#a-sliding-maximum-lemma) says that no V_j and not V_z increases. It applies since y and z are largest at the finish. At a = 1 the height is nondecreasing.
3. Move y' linearly to its canonical value at the present height. Sections in y are intervals, V_j is convex, and its final value C_j + 2 Σ c_j(u_i) is within the cap.
4. Change the clock linearly to constant speed in z. This gives S(u).

So S and E are inverse up to homotopy. ∎

The number of meters is 2 + (2h + 1) = 2n + 5. The number of convex pieces is polynomial in the number of faces of K. The numbers in the charges have about N binary digits, so caps on the code rows need relative precision about 2^{−N}.

## What is checked by machine

MeterCount.lean has Part 1 in integers, with charges in units of 1/R. A full claim passes its rows only if it is true up to the allowance, and true claims pass. The sets of full claims that solve the system are exactly the descending ones. A point of K with its largest coordinate at the top has a true claim. The map η does what is stated. The count is 2n + 5, below the old one from n = 2 on. Homotopy, continuous plays and the solid are not in Lean.

The program works in exact fractions. It tests both rows of a level against all claims at random witnesses. It finds that Δ has the homology of K for two points, a circle, a two-sphere, the projective plane, a torus and a mixed complex, and that one level fewer gives other homology in each case of dimension one or two. It builds the solid for the first two and the mixed complex and measures canonical plays. It also measures plays disturbed by reversals in x and z and follows their deformation at sampled moments. All were legal and within the caps.

## What remains

1. **The factor two.** It is open whether n plus a constant is enough. An argument in the [second reading](travel_meters_review.md) would raise the lower bound to n − 2. In the present pattern rows cannot be saved by putting tests of several levels in one row at different scales. A level without a claim must be free, and its freedom swamps every test at a smaller scale in that row. Up to h − 1 levels can be unreadable, so any level may be the only one with a claim, and both its tests must come first in some row. That gives 2h rows. Other patterns are not excluded.
2. **Precision.** The older designs in dimension two have thirteen or fifteen meters with quadratic or linear denominators, where this one needs about N digits.
3. **Filtrations.** The older designs also realize prescribed filtrations with one extra meter per grade. That has not been carried over.

## Prior work

The pattern of several readings, each blind in a few places but never all at once, is that of the superposition theorems of Kolmogorov and Ostrand. There 2n + 1 readings recover every continuous function on a compact metric space of dimension n, and Sternfeld showed that fewer do not suffice (see [Basic embeddings and Hilbert's 13th problem](https://arxiv.org/pdf/1003.1586) and [Spaces with a finite family of basic functions](https://arxiv.org/pdf/0809.4733)). These theorems are not used here, and the lower bound does not transfer, since only the homotopy type is prescribed. [Minkowski complexes](https://arxiv.org/pdf/1607.07814) extend threshold complexes and represent every complex in a dimension equal to the number of its facets. Searches found no earlier bound, linear in the dimension, for the number of additive tests or capped variations.
