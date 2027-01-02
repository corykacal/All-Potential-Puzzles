-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-
One turning link under a low bridge. Poses are integers, a half turn is `P`, and the pose `2 * P * k`
points straight up after `k` full turns. A pose clears the bridge when it is at least `s` away from every
upright pose. Passes through the tunnel alternate in direction, so a play is an odd list of clear poses.
Two consecutive passes with the same gap between upright poses can be pulled back, hence `Reduced`.
`price` is twice the excess half budget: all turning plus `4 * C` for every return trip.

`first_extra_price`: apart from a single pass that never turns over, every reduced play costs at least
the smaller of `2 * P` (one full turn) and `4 * C + 6 * s` (one return trip with two reversals).
`full_turn_price` and `return_price` show that both values occur.
-/

namespace FoldReturnPrice

def dist (a b : Int) : Int := if a ≤ b then b - a else a - b

/-- Total turning from `a` through the listed poses to `b`. -/
def turning : Int → List Int → Int → Int
  | a, [], b => dist a b
  | a, c :: l, b => dist a c + turning c l b

/-- The pose stays `s` away from every upright pose. -/
def Clear (P s t : Int) : Prop := ∀ k : Int, s ≤ dist t (2 * P * k)

/-- Number of the gap between consecutive upright poses that contains `t`. -/
def gap (P t : Int) : Int := t / (2 * P)

def Reduced (P : Int) : List Int → Prop
  | a :: b :: l => gap P a ≠ gap P b ∧ Reduced P (b :: l)
  | _ => True

/-- Return trips made by a list of passes: one for every two passes after the first. -/
def returns (l : List Int) : Int := ((l.length - 1) / 2 : Nat)

def price (C : Int) (l : List Int) (e : Int) : Int := turning 0 l e + 4 * C * returns l

theorem dist_triangle (a b c : Int) : dist a c ≤ dist a b + dist b c := by
  unfold dist; split <;> split <;> split <;> omega

theorem dist_bounds (a b : Int) : a - b ≤ dist a b ∧ b - a ≤ dist a b := by
  unfold dist; split <;> omega

theorem dist_nonneg (a b : Int) : 0 ≤ dist a b := by
  unfold dist; split <;> omega

theorem turning_ge (a b : Int) (l : List Int) : dist a b ≤ turning a l b := by
  induction l generalizing a with
  | nil => exact Int.le_refl _
  | cons c l ih =>
    have h1 := dist_triangle a c b
    have h2 := ih c
    simp only [turning]; omega

/-- A clear pose in one of the two gaps next to upright, or farther than a full turn. -/
theorem clear_cases {P s t : Int} (hP : 0 < P) (h : Clear P s t) :
    (gap P t = 0 ∧ s ≤ t) ∨ (gap P t = -1 ∧ t ≤ -s) ∨ 2 * P ≤ t ∨ t ≤ -(2 * P) := by
  have h0 := h 0
  have e0 : 2 * P * 0 = 0 := by omega
  rw [e0] at h0
  by_cases a : 2 * P ≤ t
  · exact Or.inr (Or.inr (Or.inl a))
  by_cases b : t ≤ -(2 * P)
  · exact Or.inr (Or.inr (Or.inr b))
  by_cases c : 0 ≤ t
  · left
    refine ⟨Int.ediv_eq_zero_of_lt c (by omega), ?_⟩
    unfold dist at h0; split at h0 <;> omega
  · right; left
    constructor
    · have e : t = (t + 2 * P) + (-1) * (2 * P) := by omega
      unfold gap
      rw [e, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      rfl
    · unfold dist at h0; split at h0 <;> omega

theorem far_price {P : Int} {t n : Int}
    (ht : 2 * P ≤ t ∨ t ≤ -(2 * P)) (hn : dist 0 t ≤ n) : 2 * P ≤ n := by
  unfold dist at hn; split at hn <;> omega

theorem first_extra_price {P s C : Int} (hP : 0 < P) (hC : 0 ≤ C)
    (l : List Int) (m : Int) (odd : l.length % 2 = 1)
    (hc : ∀ t ∈ l, Clear P s t) (hr : Reduced P l)
    (extra : ¬ (m = 0 ∧ ∃ t, l = [t] ∧ (gap P t = 0 ∨ gap P t = -1))) :
    2 * P ≤ price C l (2 * P * m) ∨ 4 * C + 6 * s ≤ price C l (2 * P * m) := by
  have hret : 0 ≤ 4 * C * returns l :=
    Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)
  by_cases hm : m = 0
  · subst hm
    have e0 : 2 * P * 0 = 0 := by omega
    rw [e0]
    match l, odd, hc, hr, extra, hret with
    | [t], _, hc, _, extra, hret =>
      left
      have ht := clear_cases hP (hc t (by simp))
      have far : 2 * P ≤ t ∨ t ≤ -(2 * P) := by
        rcases ht with h | h | h | h
        · exact absurd ⟨rfl, t, rfl, Or.inl h.1⟩ extra
        · exact absurd ⟨rfl, t, rfl, Or.inr h.1⟩ extra
        · exact Or.inl h
        · exact Or.inr h
      have h1 : dist 0 t ≤ turning 0 [t] 0 := by
        have := dist_nonneg t 0
        simp only [turning]; omega
      have := far_price far h1
      unfold price; omega
    | a :: b :: c :: r, _, hc, hr, _, hret =>
      have ha := clear_cases hP (hc a (by simp))
      have hb := clear_cases hP (hc b (by simp))
      have hd := clear_cases hP (hc c (by simp))
      have hab : gap P a ≠ gap P b := hr.1
      have hbc : gap P b ≠ gap P c := hr.2.1
      have t1 : turning 0 (a :: b :: c :: r) 0
          = dist 0 a + (dist a b + (dist b c + turning c r 0)) := rfl
      have t2 := turning_ge c 0 r
      have one : (1 : Int) ≤ returns (a :: b :: c :: r) := by
        unfold returns; simp only [List.length_cons]; omega
      have t3 : 4 * C * 1 ≤ 4 * C * returns (a :: b :: c :: r) :=
        Int.mul_le_mul_of_nonneg_left one (by omega)
      have d1 := dist_bounds 0 a
      have d2 := dist_bounds a b
      have d3 := dist_bounds b c
      have d4 := dist_bounds c 0
      unfold price
      rw [t1]
      rcases ha with ha | ha | ha | ha
      · rcases hb with hb | hb | hb | hb
        · exact absurd (ha.1.trans hb.1.symm) hab
        · rcases hd with hd | hd | hd | hd
          · right; omega
          · exact absurd (hb.1.trans hd.1.symm) hbc
          · left; omega
          · left; omega
        · left; omega
        · left; omega
      · rcases hb with hb | hb | hb | hb
        · rcases hd with hd | hd | hd | hd
          · exact absurd (hb.1.trans hd.1.symm) hbc
          · right; omega
          · left; omega
          · left; omega
        · exact absurd (ha.1.trans hb.1.symm) hab
        · left; omega
        · left; omega
      · left; omega
      · left; omega
    | [_, _], odd, _, _, _, _ => simp at odd
  · left
    have h1 := turning_ge 0 (2 * P * m) l
    have h2 : 2 * P ≤ 2 * P * m ∨ 2 * P * m ≤ -(2 * P) := by
      by_cases hp : 0 < m
      · left
        have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (show 0 ≤ 2 * P by omega)
        omega
      · right
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show 0 ≤ 2 * P by omega)
        omega
    have := far_price h2 h1
    unfold price; omega

/-- Turning over once, in one pass at the pose pointing straight down. -/
theorem full_turn_price {P C : Int} (hP : 0 < P) : price C [P] (2 * P * 1) = 2 * P := by
  simp only [price, turning, returns, dist, List.length_cons, List.length_nil]
  repeat' split
  all_goals simp <;> omega

/-- One return trip with the poses `s`, `-s`, `s`. -/
theorem return_price {P s C : Int} (hs : 0 < s) :
    price C [s, -s, s] (2 * P * 0) = 4 * C + 6 * s := by
  simp only [price, turning, returns, dist, List.length_cons, List.length_nil, Int.mul_zero]
  repeat' split
  all_goals simp <;> omega

end FoldReturnPrice
#print axioms FoldReturnPrice.first_extra_price
