import PlateTurns

/-!
# A small tilt that releases both ends of a long plate

The plate has width W and thickness 1. Its chamber has depth 2.
All positions X,Y below are doubled, measured from the lower left
of the chamber. A point in a box trimmed by d starts at (X,Y) before
adding the plate displacement r. The rotation has sine -s and cosine c.
At s*W = 1 the pose is independent of r. No division or rounding is used.

See research/universal/plate_turns.md for the family of boxes, the legal
homotopy and the loop it kills. This file checks the swept inequalities.
-/

namespace PlateTilt
open OneBody PlateTurns

variable {R : Type} [OneBody.Num R]

/-- Each moving box loses d on every face. A tilted plate has no more
than one unit of height change over its width. -/
structure Tilt (W d c s : R) : Prop where
  width : 0 ≤ W
  circle : c*c+s*s = 1
  cos : 0 ≤ c
  sin : 0 ≤ s
  sweep : s*W ≤ 1
  gap : 9*s < 2*d

variable {W d c s X Y r : R}

/-- The plate rotates about its center. The center translates in depth
by (1-sW)r + sW/2. -/
def across (W c s X Y : R) := W+c*(X-W)+s*(Y-1)
def depth (W c s X Y r : R) := 1+c*(Y-1)+2*(1-s*W)*r+s*(2*W-X)

theorem start :
    across W 1 0 X Y = X ∧ depth W 1 0 X Y r = Y+2*r :=
  ⟨by unfold across; ring, by unfold depth; ring⟩

theorem finish (full : s*W = 1) (a b : R) :
    depth W c s X Y a = depth W c s X Y b := by
  unfold depth
  rw [full]
  ring

theorem Tilt.cosine (h : Tilt W d c s) : c ≤ 1 := by
  lin only [h.circle, sq_nonneg (1-c), sq_nonneg s]

theorem Tilt.contraction (h : Tilt W d c s) : (1-c)*W ≤ s := by
  have first : 1-c ≤ s*s := by
    lin only [h.circle, mul_nonneg h.cos (sub_nonneg h.cosine)]
  lin only [mul_le_left h.width first, mul_le_left h.sin h.sweep]

/-- The sideways drift is strictly less than the trim. Every point stays
above an interior point of the very same box's original transverse footprint. -/
theorem sideways (h : Tilt W d c s) (x : 0 ≤ X) (xw : X ≤ 2*W)
    (y : 0 ≤ Y) (yt : Y ≤ 2) :
    Inside (across W c s X Y-X) (2*d) := by
  have a : Within (X-W) W := ⟨by lin only [x], by lin only [xw]⟩
  have b : Within (Y-1) 1 := ⟨by lin only [y], by lin only [yt]⟩
  have e := ((a.mul (sub_nonneg h.cosine)).neg.add (b.mul h.sin))
  unfold across
  refine ⟨?_, ?_⟩
  · lin only [e.1, h.contraction, h.sin, h.gap]
  · lin only [e.2, h.contraction, h.sin, h.gap]

theorem footprint (h : Tilt W d c s) {l u : R}
    (lo : 0 ≤ l) (hi : u ≤ 2*W) (x : l+2*d ≤ X) (xw : X ≤ u-2*d)
    (y : 0 ≤ Y) (yt : Y ≤ 2) :
    l < across W c s X Y ∧ across W c s X Y < u := by
  have e := sideways h (by lin only [lo, x, h.gap, h.sin] : 0 ≤ X)
    (by lin only [hi, xw, h.gap, h.sin]) y yt
  exact ⟨by lin only [x, e.1], by lin only [xw, e.2]⟩

/-- The thickness term never leaves the trimmed interval. -/
theorem thickness (h : Tilt W d c s) (y : 2*d ≤ Y) (yt : Y ≤ 2-2*d) :
    2*d ≤ 1+c*(Y-1) ∧ 1+c*(Y-1) ≤ 2-2*d := by
  have a : Within (Y-1) (1-2*d) := ⟨by lin only [y], by lin only [yt]⟩
  have u := a.mul h.cos
  have left : 0 ≤ 1-2*d := by lin only [y, yt]
  have e := mul_le_left left h.cosine
  exact ⟨by lin only [u.1, e], by lin only [u.2, e]⟩

theorem chamber (h : Tilt W d c s) (x : 0 ≤ X) (xw : X ≤ 2*W)
    (y : 2*d ≤ Y) (yt : Y ≤ 2-2*d) (low : 0 ≤ r) (high : r ≤ 1) :
    0 < depth W c s X Y r ∧ depth W c s X Y r < 4 := by
  have u := thickness h y yt
  unfold depth
  constructor
  · lin only [u.1, h.gap, h.sin, mul_nonneg (sub_nonneg h.sweep) low,
      mul_nonneg h.sin (sub_nonneg xw)]
  · lin only [u.2, h.gap, h.sin, mul_le_left (sub_nonneg h.sweep) high,
      mul_nonneg h.sin x]

/-- In the first lane a plate previously on its upper stop stays strictly
above the lower arm. At full tilt that holds for every initial reading. -/
theorem left_arm (h : Tilt W d c s) (x : 0 ≤ X) (xw : X ≤ 2*W)
    (y : 2*d ≤ Y) (yt : Y ≤ 2-2*d)
    (lane : across W c s X Y ≤ 18-2*d) (clear : r = 1 ∨ s*W = 1) :
    2-2*d < depth W c s X Y r := by
  have drift := sideways h x xw (by lin only [y, h.sin, h.gap] : 0 ≤ Y)
    (by lin only [yt, h.sin, h.gap])
  have near : X ≤ 18 := by lin only [lane, drift.1]
  have e : (1-s*W)*r = 1-s*W := by
    rcases clear with h1 | h1 <;> rw [h1] <;> ring
  unfold depth
  lin only [e, (thickness h y yt).1, mul_le_left h.sin near, h.gap]

/-- In the last lane the corresponding inequality clears the upper arm. -/
theorem right_arm (h : Tilt W d c s) (x : 0 ≤ X) (xw : X ≤ 2*W)
    (y : 2*d ≤ Y) (yt : Y ≤ 2-2*d)
    (lane : 2*W-across W c s X Y ≤ 18-2*d) (clear : r = 0 ∨ s*W = 1) :
    depth W c s X Y r < 2+2*d := by
  have drift := sideways h x xw (by lin only [y, h.sin, h.gap] : 0 ≤ Y)
    (by lin only [yt, h.sin, h.gap])
  have near : 2*W-X ≤ 18 := by lin only [lane, drift.2]
  have e : (1-s*W)*r = 0 := by
    rcases clear with h1 | h1 <;> rw [h1] <;> ring
  unfold depth
  lin only [e, (thickness h y yt).2, mul_le_left h.sin near, h.gap]

/-- Choosing d = 5 / w for the smallest width w works simultaneously for
every plate. The strict margin also works with a slightly smaller trim. -/
theorem common_gap {w : R} (positive : 0 < w) (width : w ≤ W)
    (circle : c*c+s*s = 1) (cos : 0 ≤ c) (sin : 0 ≤ s) (sweep : s*W ≤ 1)
    (gap : 9 < 2*d*w) : Tilt W d c s := by
  refine ⟨by lin only [positive, width], circle, cos, sin, sweep, ?_⟩
  apply Classical.byContradiction
  intro bad
  have e := mul_le_left (le_of_lt positive) (OneBody.not_lt bad)
  lin only [mul_le_left sin width, sweep, gap, e]

end PlateTilt

#print axioms PlateTilt.start
#print axioms PlateTilt.finish
#print axioms PlateTilt.footprint
#print axioms PlateTilt.chamber
#print axioms PlateTilt.left_arm
#print axioms PlateTilt.right_arm
#print axioms PlateTilt.common_gap
