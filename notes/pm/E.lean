
/-! ### Half circles separate two corners as often as their distance -/

/-- One on the k places after place i, otherwise zero. -/
def half (k i x : Nat) : Int := if i < x ∧ x ≤ i + k then 1 else 0

/-- One for the numbers from a to b - 1, otherwise zero. -/
def between (a b i : Nat) : Nat := if a ≤ i ∧ i < b then 1 else 0

theorem total_between (m a b : Nat) : total m (between a b) = min b m - a := by
  induction m with
  | zero => simp only [total]; omega
  | succ m ih =>
    simp only [total, ih]; unfold between
    by_cases h : a ≤ m ∧ m < b
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

theorem half_cut {k x y : Nat} (xy : x ≤ y) (i : Nat) :
    (half k i x - half k i y).natAbs =
      between (x - k) (min x (y - k)) i + between (max x (y - k)) y i := by
  unfold half between
  by_cases a : i < x ∧ x ≤ i + k
  · have n : ¬ (max x (y - k) ≤ i ∧ i < y) := by omega
    by_cases b : i < y ∧ y ≤ i + k
    · have n' : ¬ (x - k ≤ i ∧ i < min x (y - k)) := by omega
      rw [if_pos a, if_pos b, if_neg n, if_neg n']; rfl
    · have n' : x - k ≤ i ∧ i < min x (y - k) := by omega
      rw [if_pos a, if_neg b, if_neg n, if_pos n']; rfl
  · have n' : ¬ (x - k ≤ i ∧ i < min x (y - k)) := by omega
    by_cases b : i < y ∧ y ≤ i + k
    · have n : max x (y - k) ≤ i ∧ i < y := by omega
      rw [if_neg a, if_pos b, if_pos n, if_neg n']; rfl
    · have n : ¬ (max x (y - k) ≤ i ∧ i < y) := by omega
      rw [if_neg a, if_neg b, if_neg n, if_neg n']; rfl

theorem natAbs_swap (a b : Int) : (a - b).natAbs = (b - a).natAbs := by omega

theorem around_swap (m x y : Nat) : around m x y = around m y x := by unfold around; omega

/-- In a ring of 2 k places, k dials with the values zero and one, one for each pair of
opposite half circles, show the distance by their positions. -/
theorem even_ring {k x y : Nat} (hx : x < 2 * k) (hy : y < 2 * k) :
    total k (fun i => (half k i x - half k i y).natAbs) = around (2 * k) x y := by
  have main : ∀ x y, x ≤ y → y < 2 * k →
      total k (fun i => (half k i x - half k i y).natAbs) = around (2 * k) x y := by
    intro x y xy hy
    rw [total_congr (fun i _ => half_cut xy i), total_add, total_between, total_between]
    have e : around (2 * k) x y = min (y - x) (2 * k - (y - x)) := by unfold around; omega
    rw [e]; omega
  by_cases xy : x ≤ y
  · exact main x y xy hy
  · rw [total_congr (fun i _ => natAbs_swap (half k i x) (half k i y)), around_swap]
    exact main y x (by omega) hx

theorem around_double (m x y : Nat) : around (2 * m) (2 * x) (2 * y) = 2 * around m x y := by
  unfold around; omega

/-- The dials for a ring of m corners, m odd. Dial j joins two neighbouring half circles of the
ring of 2 m places that has the corners at its even places. -/
def pair (m j x : Nat) : Int :=
  if j = 0 then half m 0 (2 * x)
  else if 2 * j < m then half m (2 * j - 1) (2 * x) + half m (2 * j) (2 * x) - 1 else 0

theorem pair_small (m j x : Nat) : (pair m j x).natAbs ≤ 1 := by
  unfold pair half
  by_cases a : j = 0
  · rw [if_pos a]; split <;> decide
  · rw [if_neg a]; split
    · split <;> split <;> decide
    · decide

theorem half_nested {m i x y : Nat} :
    (half m i (2 * x) + half m (i + 1) (2 * x) - 1 -
      (half m i (2 * y) + half m (i + 1) (2 * y) - 1)).natAbs =
    (half m i (2 * x) - half m i (2 * y)).natAbs +
      (half m (i + 1) (2 * x) - half m (i + 1) (2 * y)).natAbs := by
  sorry
