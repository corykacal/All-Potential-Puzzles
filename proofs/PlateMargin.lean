import PlateTurns

/-!
# Quantitative separation for the plate and rod housing

The estimates used in research/universal/plate_turn_bounds.md. The chart
argument, grid-seam volume bound and path consequences are written proofs.
The transverse coordinates used below are in hundredths of a cell.
-/

namespace PlateMargin
open OneBody PlateTurns
variable {R : Type} [OneBody.Num R]

/-- The nearly tight projection satisfies m ≤ error + k m². Only the
small branch containing alignment matters. This also applies to the patch
on a rod end with k = 4. -/
theorem near_row {m k e : R} (mag : 0 ≤ m)
    (proj : m ≤ e+k*m*m) (branch : 2*k*m ≤ 1) : m ≤ 2*e := by
  lin only [proj, mul_le_left mag branch]

/-- At the corner tabs, control both rows despite erosion of 8 fine units
on each side of the moving and fixed solids. Here m denotes n-16. -/
theorem tab_row {u m : R} (size : 65520 ≤ m)
    (mag : 0 ≤ u) (branch : 14*u ≤ 1) (proj : m*u ≤ 32+7*m*u*u) :
    512*u < 1 := by
  have large : 0 ≤ m := by lin only [size, zero_lt_one (R := R)]
  have small := mul_le_left (mul_nonneg large mag) branch
  lin only [small, proj, mul_le_left mag size, zero_lt_one (R := R)]

/-- The bar and window tests with an extra hundredth of a cell on
each transverse face. -/
structure Frame (c q : R) : Prop where
  unit : c*c+q*q = 1
  branch : 4 ≤ 5*c
  mag : 0 ≤ q
  room : 100*c+300*q ≤ 202

variable {c q s X Z : R}

theorem Frame.cosine (h : Frame c q) : c ≤ 1 := by
  lin only [h.unit, sq_nonneg (1-c), sq_nonneg q]

theorem Frame.sine (h : Frame c q) : 100*q < 41 := by
  lin only [h.branch, h.room, zero_lt_one (R := R)]

theorem Frame.interior (h : Frame c q) : 9 < 10*c := by
  apply Classical.byContradiction
  intro out
  have c0 : 0 ≤ 10*c+9 := by lin only [h.branch, zero_lt_one (R := R)]
  have q0 : 0 ≤ 100*q+41 := by lin only [h.mag, zero_lt_one (R := R)]
  have a := mul_nonneg c0 (sub_nonneg (OneBody.not_lt out))
  have b := mul_nonneg q0 (sub_nonneg (le_of_lt h.sine))
  lin only [h.unit, a, b, zero_lt_one (R := R)]

/-- Use the nearer side, reflected in x = 3 if needed. At offset 2.4
the whole short segment stays safely inside the side column of stops. -/
theorem side_column (h : Frame c q) (near : X ≤ 300)
    (window : 199+50*(c+q) ≤ X) {b : R} (swing : Within b (10*q)) :
    9 ≤ X-240*c+b ∧ X-240*c+b < 89 := by
  constructor
  · lin only [window, h.cosine, h.mag, swing.1]
  · lin only [near, h.interior, h.sine, swing.2, zero_lt_one (R := R)]

/-- Z is the core height. The short probe has endpoints at mid ± 10*c
after rolling, where mid = Z+off. They remain in the four rows of
material to be tested, including the two bands outside the aperture. -/
theorem vertical_band (h : Frame c q) (lo : -1+50*(c+q) ≤ Z)
    (hi : Z ≤ 201-50*(c+q)) {off : R} (swing : Within off (240*q)) :
    -50 < Z+off-10*c ∧ Z+off+10*c < 250 := by
  constructor
  · lin only [lo, h.interior, h.sine, swing.1, zero_lt_one (R := R)]
  · lin only [hi, h.interior, h.sine, swing.2, zero_lt_one (R := R)]

/-- The two endpoints cannot both lie close to grid seams. -/
theorem separated_probes (h : Frame c q) {mid i j : R}
    (seams : i = j ∨ i+100 ≤ j ∨ j+100 ≤ i)
    (lower : Within (mid-10*c-i) 8) (upper : Within (mid+10*c-j) 8) : False := by
  rcases seams with same | increasing | decreasing
  · lin only [same, lower.1, upper.2, h.interior, zero_lt_one (R := R)]
  · lin only [increasing, lower.2, upper.1, h.cosine, zero_lt_one (R := R)]
  · lin only [decreasing, lower.1, upper.2, h.interior, zero_lt_one (R := R)]

end PlateMargin

#print axioms PlateMargin.near_row
#print axioms PlateMargin.tab_row
#print axioms PlateMargin.Frame.interior
#print axioms PlateMargin.side_column
#print axioms PlateMargin.vertical_band
#print axioms PlateMargin.separated_probes
