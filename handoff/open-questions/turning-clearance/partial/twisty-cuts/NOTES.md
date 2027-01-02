# When does a ball with two turning caps need endless cuts?

Caps of angle t < 90° sit about unit axes x, y at angle α. Turn A moves only cap x by 1/n of a circle, B only cap y by 1/m. c = cos t is the depth of the cut plane. Which t first gives a point an infinite orbit? For two third turns on perpendicular axes: **exactly t = arctan 2 = 63.435°, c = 1/√5** (written, no second reading).

## Method (written)

A cap centre is gx or gy, g in the group G = ⟨A,B⟩ of whole turns. Neighbouring centres form a graph, a tree for a free product. A word is playable from p exactly when the centres it passes all lie within t of p. So a path is impossible exactly when some weighted average of its centres has length below c.

## Equal orders n = m ≥ 3 (written)

Let R = arctan(tan(α/2)/cos(π/n)).

*Lower bound, n ≥ 4 or cos α ≤ 1/3.* Let p see x, y and A^k y, half turn a = πk/n. Put u = p·x, w = p·f, f the bisector direction perpendicular to x; reflect so w ≥ 0, which also lets a shrink to π/n. Then u ≥ c and u cos α + w sin α cos a ≥ c. Add them with weights 1 − 2cos²(α/2)sin²a and 1. The first is nonnegative exactly when cos²(α/2)sin²a ≤ 1/2, which is the hypothesis at a = π/n. This gives tan t ≥ tan R. So for t < R no three centres in a row fit, and every orbit has at most 2n − 1 points (5 for thirds).

*n = 3, cos α > 1/3.* Use four centres. Turning the same way, they surround the middle of a circle of radius R. Zigzag, the outer two are 2ρ apart with cos ρ = cos(α/2)(1 − 2s)/(1 + s), s = tan²(α/2) < 1/2, and cos ρ ≤ cos R because 3s + 15s² − 15s³ ≥ 0. Orbits are finite for t < R.

*Above R.* Let p be the axis of h = BA. The centres met by repeating h are all at distance R from p. If h has infinite order, every q ≠ p within t − R of p stays playable forever and has an infinite orbit. So R is the limit.

*Thirds, α = 90°.* p = (1, 1, −√3)/√5 (or its mirror image), h turns by w with cos w = −7/8. 2cos w = −7/4 is not an algebraic integer, so the order is infinite. Any point other than p in the disc of radius t − arctan 2 about p has an infinite orbit. p itself has 4 points, and at t = arctan 2 exactly all orbits have at most 5. That disc is one uncut round piece. Infinitely many necessary cuts h^-k(edge of cap x or y) touch its rim. For 45° < t < 63.43° there are 7 moving pieces and 540 states (A5 × Z3 × Z3).

*Perpendicular, half turns a, b.* 2cos(w/2) = (2cos a)(2cos b)/2 is an algebraic integer only for a = b = 45° (2-adic valuation), so h is infinite otherwise. Third with quarter: limit arctan √6 = 67.79° (written: three y centres, squared chords 3, 3, 3/2). If n divides m, n ≥ 3, n ≠ 4: same limit as n, n.

A half turn with α ≥ 90° never needs endless cuts for t < 90° (written).

## Discs in the plane (written)

Finitely many closed discs, turns 1/n_i: an infinite move group forces a point with an infinite orbit, and the infinite radii form a closed set. Proof: unbounded orbits give arbitrarily long simple paths of isometries. König's lemma and nested compact discs give one point playing an infinite path. Its stabilizer is finite, since turns are multiples of 1/lcm. Both are left open by Hearn, Kretschmer, Rokicki, Streeter, Vergo, *Two-disk compound symmetry groups*, https://arxiv.org/abs/2302.12950 (read through extracts). On the sphere the limit itself can stay finite, as above. Thirds never jumble in the plane but do on a ball. For fifths t/(α/2) tends to 1.236 on a flattening ball, against 2.149 in the plane.

## Limits in degrees (computed)

Axes | 1/3,1/3 | 1/3,1/4 | 1/3,1/5 | 1/4,1/4 | 1/4,1/5 | 1/4,1/6 | 1/5,1/5
---|---|---|---|---|---|---|---
70.53 | finite | 55.67 | 57.14 | 45.00 | 47.71 | 50.09 | 41.15
90 | 63.43 | 67.79 | 71.25 | finite | 59.55 | 63.43 | 51.03
109.47 | finite | 79.63 | 83.06 | 63.43 | 71.36 | 77.14 | 60.23
116.57 | 72.83 | 84.13 | 86.30 | 66.39 | 75.82 | 78.40 | finite

Each is bracketed: an endless word above, a finite search 10⁻⁶° below, witnesses checked with 50 digits; infinite order is a floating-point test. Run the script for 11 angles and 12 pairs.

Counterexample to "two letters suffice": 1/4, 1/6 at 109.47° needs a four-turn word (77.14°, not 77.37°). When BA has finite order the limit jumps: thirds at 50.948° go from 43.62° to 77.63° (double precision only).

## Gaps and files

No sphere result was found in the literature. Lean: not started; `FourSelectors.lean` has a reusable `ring`. No general formula for n ≠ m. No test file.

- `ball_cuts.py` (also `../../lab/`): table, one case, orbits.
- `bb2.cpp`: fast uncertified search; `bb.cpp`: same without repeat pruning.
- `explore.py`: random orbit sampling. `tab.sh`: table by `bb2`. `c.py`: obsolete, calls an older interface.

**Next step:** a second reading of the equal-orders proof, then Lean for thirds. In coordinates (x, y, z/√3) both turns are rational.
