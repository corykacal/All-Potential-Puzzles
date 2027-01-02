import OneBody

/-!
# The orientation tests in a plate-and-rod box

The proofs work in every ordered commutative ring, in particular the reals.
We use the checked polynomial tactics from OneBody.

* A rectangular patch which just spans a slot cannot begin tilting through it.
* The end bar leaves a patch outside the shaft window at every permitted roll.
* A rolled arm inside a plate opening contains both points where stops meet.
* Keeping the low coordinates of the core and end bar fixed, the permitted
  intervals expand during unrolling.

The passage from the actual solids to these inequalities, the continuity and
the clearance argument are in research/universal/plate_turns.md.
-/

namespace PlateTurns
open OneBody
variable {R : Type} [OneBody.Num R]

/-! ## Local locking by a flat pair of walls -/

/-- The row of the rotation matrix normal to a pair of walls has entries
of absolute values c, u, v. The patch spans the nominal depth. Its two
other widths are at least the depth divided by k. The last inequality
only needs to hold in a neighborhood of the aligned pose. -/
theorem slot_lock {c u v k : R}
    (unit : c*c + u*u + v*v = 1) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : 0 ≤ k) (fit : u+v ≤ k*(1-c)) (near : k*(u+v) < 1) :
    c = 1 ∧ u = 0 ∧ v = 0 := by
  have c1 : c ≤ 1 := by
    lin only [unit, sq_nonneg (1-c), sq_nonneg u, sq_nonneg v]
  have d : 1-c ≤ (u+v)*(u+v) := by
    lin only [unit, mul_nonneg hu hv, mul_nonneg hc (sub_nonneg c1)]
  have zero : u+v ≤ 0 := by
    apply Classical.byContradiction
    intro out
    have bound := mul_le_left hk d
    have strict := mul_lt_left (not_le out) near
    lin only [strict, bound, fit]
  have a : u = 0 := by lin only [zero, hu, hv]
  have b : v = 0 := by lin only [zero, hu, hv]
  rw [a, b, add_zero, mul_zero] at d
  exact ⟨by lin only [d, c1], a, b⟩

/-! ## A rolled rod, relative to its own lane

c is the cosine and q the absolute value of the sine. The bar is three by
one in a four by two end room. We consider the branch containing c = 1.
-/

structure Roll (c q : R) : Prop where
  unit : c*c + q*q = 1
  branch : 4 ≤ 5*c
  mag : 0 ≤ q
  bar : c + 3*q ≤ 2

variable {c q s : R}

theorem Roll.cosine (h : Roll c q) : c ≤ 1 := by
  lin only [h.unit, sq_nonneg (1-c), sq_nonneg q]

theorem Roll.nonneg (h : Roll c q) : 0 ≤ c := by
  lin only [h.branch, zero_lt_one (R := R)]

/-- The edge of the chosen orientation chart is strictly infeasible. -/
theorem Roll.interior (h : Roll c q) : 4 < 5*c := by
  have sm : 5*q ≤ 2 := by lin only [h.branch, h.bar]
  have b : 0 ≤ 5*q+2 := by lin only [h.mag, zero_lt_one (R := R)]
  have d := mul_nonneg b (sub_nonneg sm)
  apply Classical.byContradiction
  intro out
  have e : 5*c = 4 := by lin only [h.branch, OneBody.not_lt out]
  lin only [h.unit, d, mulEQ e (5*c), e, zero_lt_one (R := R)]

theorem Roll.cos_lt_one (h : Roll c q) (turn : 0 < q) : c < 1 := by
  lin only [h.unit, sq_nonneg (1-c), mul_pos turn turn]

theorem Roll.upright (h : Roll c q) (zero : q = 0) : c = 1 := by
  have f := h.unit
  rw [zero, mul_zero, add_zero] at f
  lin only [h.cosine, f, mul_nonneg h.nonneg (sub_nonneg h.cosine)]

def Within (x bound : R) : Prop := -bound ≤ x ∧ x ≤ bound
def Inside (x bound : R) : Prop := -bound < x ∧ x < bound

theorem Within.add {x y a b : R} (h : Within x a) (k : Within y b) :
    Within (x+y) (a+b) :=
  ⟨by lin only [h.1, k.1], by lin only [h.2, k.2]⟩

theorem Within.neg {x a : R} (h : Within x a) : Within (-x) a :=
  ⟨by lin only [h.2], by lin only [h.1]⟩

theorem Within.mul {x a : R} (h : Within x a) (hc : 0 ≤ c) :
    Within (c*x) (c*a) :=
  ⟨by lin only [mul_le_left hc h.1], mul_le_left hc h.2⟩

theorem Within.signed {x a : R} (h : Within x a) (hq : 0 ≤ q) (hs : s = q ∨ s = -q) :
    Within (s*x) (q*a) := by
  have w := h.mul hq
  rcases hs with rfl | rfl
  · exact w
  · rw [neg_mul]; exact w.neg

theorem Within.stricter {x a b : R} (h : Within x a) (e : a < b) : Inside x b :=
  ⟨by lin only [h.1, e], by lin only [h.2, e]⟩

/-- A patch in the end bar is outside the opening of the shaft. X is twice
the horizontal displacement of the center of the core from x = 3. The local
coordinates a,b of the patch are multiplied by eight. The expression bounded
here is 8 times the world coordinate minus 24. -/
theorem end_patch (h : Roll c q) (sign : s = q ∨ s = -q)
    {X a b : R} (core : Within X (2-c-q))
    (left : 16 ≤ a) (right : a ≤ 18) (sides : Within b 1) :
    8 < 4*X+c*a-s*b ∧ 4*X+c*a-s*b < 24 := by
  have w := sides.signed h.mag sign
  constructor
  · lin only [core.1, mul_le_left h.nonneg left, w.2, h.interior, h.mag]
  · lin only [core.2, mul_le_left h.nonneg right, w.1, h.cosine, h.mag,
      zero_lt_one (R := R)]

/-! ## The two points that meet all four possible stops -/

/-- Upper bounds on the two arm coordinates of either point. The strict
inequalities, including the one for the thin direction, use a nonzero roll.
The opening is only two units tall. -/
theorem arm_bounds (h : Roll c q) (turn : 0 < q) (fits : c+5*q ≤ 2) :
    c*(6-c-q) + q*(2-c-5*q) < 5 ∧
    q*(6-c-q) + c*(2-c-5*q) < 1 := by
  have a : 3*q < 1 := by lin only [h.branch, fits, zero_lt_one (R := R)]
  have b : q < 3 := by lin only [a, zero_lt_one (R := R)]
  have u := h.cos_lt_one turn
  exact ⟨by lin only [h.unit, mulLT b u, mul_pos turn turn],
         by lin only [h.unit, mulLT a u]⟩

def InArm (c s dx dz : R) : Prop :=
  Inside (c*dx+s*dz) 5 ∧ Inside (-(s*dx)+c*dz) 1

/-- With distances doubled, the points are at transverse offsets (-4,0)
and (4,0) from the center of the six by two aperture. -/
theorem stop_inside (h : Roll c q) (turn : 0 < q) (sign : s = q ∨ s = -q)
    {X Z point : R} (core : Within X (2-c-q)) (fits : Within Z (2-c-5*q))
    (side : Within point 4) : InArm c s (point-X) (-Z) := by
  have height : c+5*q ≤ 2 := by lin only [fits.1, fits.2]
  have bound := arm_bounds h turn height
  have dx : Within (point-X) (6-c-q) :=
    ⟨by lin only [side.1, core.2], by lin only [side.2, core.1]⟩
  refine ⟨?_, ?_⟩
  · exact ((dx.mul h.nonneg).add (fits.neg.signed h.mag sign)).stricter bound.1
  · exact ((dx.signed h.mag sign).neg.add (fits.neg.mul h.nonneg)).stricter bound.2

/-- A stop at either end, in either row, excludes every nonzero roll.
A point in the interior of the arm cannot be on the closed stop square
when the two interiors are disjoint. -/
theorem stop_blocks_roll (h : Roll c q) (sign : s = q ∨ s = -q)
    {X Z : R} (core : Within X (2-c-q)) (fits : Within Z (2-c-5*q))
    (clear : ¬ InArm c s (-4-X) (-Z) ∨ ¬ InArm c s (4-X) (-Z)) :
    c = 1 ∧ s = 0 := by
  have r : Within (4 : R) 4 :=
    ⟨by lin only [zero_lt_one (R := R)], le_refl _⟩
  have zero : q = 0 := by
    have nq : q ≤ 0 := by
      apply Classical.byContradiction
      intro turn
      have meet := stop_inside h (not_le turn) sign core fits (point := 4) r
      exact clear.elim (fun bad => bad (stop_inside h (not_le turn) sign core fits r.neg))
        (fun bad => bad meet)
    exact Num.le_antisymm' _ _ nq h.mag
  exact ⟨h.upright zero, by rw [zero, neg_zero] at sign; exact sign.elim id id⟩

/-! ## Clearance when the plate does not meet the arm -/

/-- X and Z are twice the displacement from the center of the opening.
The shaft alone bounds them. In world units every point of the five by
one arm belongs to [0,6] by (-1,3), so it cannot hit an adjacent lane
or the top or bottom of its chamber. -/
theorem arm_lane (h : Roll c q) (sign : s = q ∨ s = -q)
    {X Z a b : R} (coreX : Within X (2-c-q)) (coreZ : Within Z (2-c-q))
    (len : Within a 5) (width : Within b 1) :
    Within (X+c*a-s*b) 6 ∧ Inside (Z+s*a+c*b) 4 := by
  have x := len.mul h.nonneg
  have y := width.signed h.mag sign
  have t := (coreZ.add (len.signed h.mag sign)).add (width.mul h.nonneg)
  refine ⟨⟨?_, ?_⟩, t.stricter ?_⟩
  · lin only [x.1, coreX.1, y.2, h.cosine]
  · lin only [x.2, coreX.2, y.1, h.cosine]
  · lin only [h.bar, h.branch, zero_lt_one (R := R)]

/-- Decreasing the magnitude of the roll increases c but decreases c+q. -/
theorem roll_width {b p : R} (h : Roll c q) (arc : b*b+p*p = 1)
    (branch : 4 ≤ 5*b) (less : p ≤ q) : b+p ≤ c+q := by
  have gap : p+q < b+c := by
    lin only [h.bar, h.branch, branch, less, zero_lt_one (R := R)]
  have sum : 0 < b+c := by lin only [h.branch, branch, zero_lt_one (R := R)]
  have le := mul_le_left (sub_nonneg less) (le_of_lt gap)
  apply Classical.byContradiction
  intro bad
  have strict := mul_lt_left sum (not_le bad)
  lin only [le, h.unit, arc, strict]

/-- u is the left side of the core minus 2 and v is the bottom of the
end bar. The intervals encode containment in the shaft window and end
room for the stated branch of the orientation. -/
structure InRoom (c q u v : R) extends Roll c q : Prop where
  left : 0 ≤ u
  right : u+c+q ≤ 2
  low : 0 ≤ v
  high : v+c+3*q ≤ 2

theorem unroll {b p u v : R} (h : InRoom c q u v) (arc : b*b+p*p = 1)
    (branch : 4 ≤ 5*b) (mag : 0 ≤ p) (less : p ≤ q) : InRoom b p u v := by
  have e := roll_width h.toRoll arc branch less
  exact ⟨⟨arc, branch, mag, by lin only [h.bar, e, less]⟩, h.left,
    by lin only [h.right, e], h.low, by lin only [h.high, e, less]⟩

theorem unrolled {u v : R} (h : InRoom c q u v) :
    0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 := by
  have e : InRoom 1 0 u v :=
    unroll h (by ring) (by lin only [zero_lt_one (R := R)]) (le_refl _) h.mag
  exact ⟨e.left, by lin only [e.right], e.low, by lin only [e.high]⟩

end PlateTurns

#print axioms PlateTurns.slot_lock
#print axioms PlateTurns.end_patch
#print axioms PlateTurns.stop_blocks_roll
#print axioms PlateTurns.arm_lane
#print axioms PlateTurns.unroll
#print axioms PlateTurns.unrolled
