-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Finite cores of research/universal/ball_cage.md. Coordinates are integers in an
arbitrary common unit, so the statements cover rational data of any denominator.

`centre_height` and `centre_width` are the two collision checks of the note: a
ball that fits still fits after it moves toward the middle of its tunnel.
`raw_price` is the lower bound for raw travel, and `raw_price_sharp` attains it.
Geometry, continuity and the contraction of path spaces are not stated here.
-/
namespace BallCage

/-! ### Moving a ball inside a hollow -/

abbrev Solid := Int → Int → Int → Prop

/-- Only the symmetry and shrinking properties of a ball are used. -/
def Round (B : Solid) : Prop :=
  ∀ a b c a' b' c', B a b c → a'.natAbs ≤ a.natAbs → b'.natAbs ≤ b.natAbs →
    c'.natAbs ≤ c.natAbs → B a' b' c'

/-- Every point of the ball about `(x,y,z)` lies in the hollow. -/
def Fits (B H : Solid) (x y z : Int) : Prop := ∀ a b c, B a b c → H (x+a) (y+b) (z+c)

/-- The hollow has one plan for all heights in `[-h,h]`, one plan for all heights
in `(h,top]` and one for all heights in `[-top,-h)`. A ball centre within `h` of
height zero may move straight toward height zero. -/
theorem centre_height {B H : Solid} (round : Round B) {h top r : Int}
    (size : ∀ a b c, B a b c → c.natAbs ≤ r.natAbs) (r0 : 0 ≤ r)
    (slab : ∀ x y z z', -h ≤ z → z ≤ h → -h ≤ z' → z' ≤ h → H x y z → H x y z')
    (above : ∀ x y z z', h < z → z ≤ top → h < z' → z' ≤ top → H x y z → H x y z')
    (below : ∀ x y z z', -top ≤ z → z < -h → -top ≤ z' → z' < -h → H x y z → H x y z')
    {x y z z' : Int} (fit : Fits B H x y z) (near : z.natAbs ≤ h) (room : z.natAbs + r ≤ top)
    (toward : 0 ≤ z ∧ 0 ≤ z' ∧ z' ≤ z ∨ z ≤ 0 ∧ z' ≤ 0 ∧ z ≤ z') (short : r ≤ h) :
    Fits B H x y z' := by
  intro a b c ball
  have cr := size a b c ball
  by_cases mid : -h ≤ z'+c ∧ z'+c ≤ h
  · have flat := fit a b 0 (round _ _ _ a b 0 ball (Nat.le_refl _) (Nat.le_refl _) (by omega))
    exact slab _ _ (z+0) _ (by omega) (by omega) mid.1 mid.2 flat
  · have old := fit a b c ball
    by_cases up : h < z'+c
    · exact above _ _ (z+c) _ (by omega) (by omega) up (by omega) old
    · exact below _ _ (z+c) _ (by omega) (by omega) (by omega) (by omega) old

/-- Each line of the hollow in the second direction is a symmetric interval. Then
a ball may move straight toward the middle plane. -/
theorem centre_width {B H : Solid} (round : Round B)
    (sym : ∀ x y y' z, y'.natAbs ≤ y.natAbs → H x y z → H x y' z)
    {x y y' z : Int} (fit : Fits B H x y z)
    (toward : 0 ≤ y ∧ 0 ≤ y' ∧ y' ≤ y ∨ y ≤ 0 ∧ y' ≤ 0 ∧ y ≤ y') : Fits B H x y' z := by
  intro a b c ball
  by_cases s : 0 ≤ y
  · exact sym _ (y + b.natAbs) _ _ (by omega)
      (fit a b.natAbs c (round _ _ _ _ _ _ ball (Nat.le_refl _) (by omega) (Nat.le_refl _)))
  · exact sym _ (y + -(b.natAbs : Int)) _ _ (by omega)
      (fit a (-(b.natAbs : Int)) c (round _ _ _ _ _ _ ball (Nat.le_refl _) (by omega) (Nat.le_refl _)))

/-- If cross-sections only grow in the direction of travel, every move that way is free. -/
theorem slide {B H : Solid} (grow : ∀ x x' y z, x ≤ x' → H x y z → H x' y z)
    {x x' y z : Int} (fit : Fits B H x y z) (le : x ≤ x') : Fits B H x' y z :=
  fun a b c ball => grow _ _ _ _ (by omega) (fit a b c ball)

/-! ### The least raw travel -/

/-- Total travel of a marker that starts at `x` and then reads the listed values. -/
def travel (x : Int) : List Int → Nat
  | [] => 0
  | y :: l => (y-x).natAbs + travel y l

theorem travel_cons (x y : Int) (l : List Int) : travel x l ≤ (y-x).natAbs + travel y l := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons z l => simp only [travel]; omega

/-- Leaving out readings never raises the travel. -/
theorem travel_sublist {t l : List Int} (s : t.Sublist l) : ∀ x, travel x t ≤ travel x l := by
  induction s with
  | slnil => intro x; exact Nat.le_refl _
  | cons y _ ih => intro x; exact Nat.le_trans (ih x) (travel_cons x y _)
  | cons₂ y _ ih => intro x; simp only [travel]; have := ih y; omega

/-- `d+1` visits at or above `hi` with visits at or below `lo` between them, then `e`. -/
inductive Strokes (lo hi e : Int) : Nat → List Int → Prop
  | last {p} : hi ≤ p → Strokes lo hi e 0 [p, e]
  | more {p q d l} : hi ≤ p → q ≤ lo → Strokes lo hi e d l → Strokes lo hi e (d+1) (p :: q :: l)

theorem strokes_cost {lo hi e : Int} {d : Nat} {t : List Int} (s : Strokes lo hi e d t) :
    ∀ x, (hi-x) + 2*(d*(hi-lo)) + (hi-e) ≤ travel x t := by
  induction s with
  | last h => intro x; simp only [travel]; omega
  | @more p q d l h k _ ih =>
    intro x
    have := ih q
    have e1 : ((d+1 : Nat) : Int)*(hi-lo) = d*(hi-lo) + (hi-lo) := by
      rw [Int.ofNat_add, Int.add_mul]; simp
    simp only [travel, e1]; omega

/-- A play from reading 0 to reading 0 with `d+1` strokes costs at least
`2(d+1)(hi-lo)+2lo`, whatever else the marker does. -/
theorem raw_price {lo hi : Int} {d : Nat} {t l : List Int}
    (s : Strokes lo hi 0 d t) (sub : t.Sublist l) :
    2*((d+1 : Nat)*(hi-lo)) + 2*lo ≤ travel 0 l := by
  have a := strokes_cost s 0
  have b := travel_sublist sub 0
  have e1 : ((d+1 : Nat) : Int)*(hi-lo) = d*(hi-lo) + (hi-lo) := by
    rw [Int.ofNat_add, Int.add_mul]; simp
  rw [e1]; omega

def best (lo hi : Int) : Nat → List Int
  | 0 => [hi, 0]
  | d+1 => hi :: lo :: best lo hi d

theorem best_strokes (lo hi : Int) : ∀ d, Strokes lo hi 0 d (best lo hi d)
  | 0 => .last (Int.le_refl _)
  | d+1 => .more (Int.le_refl _) (Int.le_refl _) (best_strokes lo hi d)

theorem best_cost {lo hi : Int} (h0 : 0 ≤ lo) (h : lo ≤ hi) : ∀ d x, x ≤ hi →
    (travel x (best lo hi d) : Int) = (hi-x) + 2*(d*(hi-lo)) + hi
  | 0, x, hx => by simp only [best, travel]; omega
  | d+1, x, hx => by
    have := best_cost h0 h d lo h
    have e1 : ((d+1 : Nat) : Int)*(hi-lo) = d*(hi-lo) + (hi-lo) := by
      rw [Int.ofNat_add, Int.add_mul]; simp
    simp only [best, travel, e1]; omega

/-- The bound is attained. -/
theorem raw_price_sharp {lo hi : Int} (h0 : 0 ≤ lo) (h : lo ≤ hi) (d : Nat) :
    (travel 0 (best lo hi d) : Int) = 2*((d+1 : Nat)*(hi-lo)) + 2*lo := by
  have a := best_cost h0 h d 0 (by omega)
  have e1 : ((d+1 : Nat) : Int)*(hi-lo) = d*(hi-lo) + (hi-lo) := by
    rw [Int.ofNat_add, Int.add_mul]; simp
  rw [e1]; omega

end BallCage

#print axioms BallCage.centre_height
#print axioms BallCage.centre_width
#print axioms BallCage.slide
#print axioms BallCage.raw_price
#print axioms BallCage.raw_price_sharp
