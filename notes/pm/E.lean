-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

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

theorem half_cases (k i x : Nat) : half k i x = 0 ∨ half k i x = 1 := by
  unfold half
  by_cases a : i < x ∧ x ≤ i + k
  · exact Or.inr (if_pos a)
  · exact Or.inl (if_neg a)

/-- The two half circles joined by a dial are nested. -/
theorem half_chain {k j x : Nat} (h : half (2 * k + 1) (2 * j) (2 * x) = 1) :
    half (2 * k + 1) (2 * j - 1) (2 * x) = 1 := by
  unfold half at *
  by_cases a : 2 * j < 2 * x ∧ 2 * x ≤ 2 * j + (2 * k + 1)
  · exact if_pos (by omega)
  · rw [if_neg a] at h; omega

theorem pair_gap {k j : Nat} (x y : Nat) (hj : 0 < j) (h : j ≤ k) :
    (pair (2 * k + 1) j x - pair (2 * k + 1) j y).natAbs =
      (half (2 * k + 1) (2 * j - 1) (2 * x) - half (2 * k + 1) (2 * j - 1) (2 * y)).natAbs +
      (half (2 * k + 1) (2 * j) (2 * x) - half (2 * k + 1) (2 * j) (2 * y)).natAbs := by
  have e : ∀ x, pair (2 * k + 1) j x = half (2 * k + 1) (2 * j - 1) (2 * x) +
      half (2 * k + 1) (2 * j) (2 * x) - 1 := by
    intro x; unfold pair; rw [if_neg (by omega), if_pos (by omega)]
  rw [e x, e y]
  have a := half_chain (k := k) (j := j) (x := x)
  have b := half_chain (k := k) (j := j) (x := y)
  have a₁ := half_cases (2 * k + 1) (2 * j) (2 * x)
  have a₂ := half_cases (2 * k + 1) (2 * j - 1) (2 * x)
  have b₁ := half_cases (2 * k + 1) (2 * j) (2 * y)
  have b₂ := half_cases (2 * k + 1) (2 * j - 1) (2 * y)
  generalize half (2 * k + 1) (2 * j) (2 * x) = p at *
  generalize half (2 * k + 1) (2 * j - 1) (2 * x) = p' at *
  generalize half (2 * k + 1) (2 * j) (2 * y) = q at *
  generalize half (2 * k + 1) (2 * j - 1) (2 * y) = q' at *
  rcases a₁ with rfl | rfl <;> rcases b₁ with rfl | rfl <;> rcases a₂ with rfl | rfl <;>
    rcases b₂ with rfl | rfl <;> first | rfl | (exfalso; revert a b; decide)

theorem total_tail {n : Nat} {u : Nat → Nat} (h : ∀ i, n ≤ i → u i = 0) (r : Nat) :
    total (n + r) u = total n u := by
  rw [total_split, total_congr (fun i _ => h (n + i) (by omega)), total_zero]; rfl

theorem total_pairs {u v : Nat → Nat} (first : v 0 = u 0) (k : Nat)
    (h : ∀ j, 0 < j → j ≤ k → v j = u (2 * j - 1) + u (2 * j)) :
    total (k + 1) v = total (2 * k + 1) u := by
  induction k with
  | zero => simp only [total, first, Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
    have a := ih (fun j j0 jk => h j j0 (by omega))
    have b := h (k + 1) (by omega) (Nat.le_refl _)
    have e : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by omega
    have e₁ : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have e₂ : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [e₁, e₂] at b
    rw [e]
    show total (k + 1) v + v (k + 1) = total (2 * k + 1) u + u (2 * k + 1) + u (2 * k + 1 + 1)
    rw [a, b]; omega

/-- In a ring of 2 k + 1 corners, k + 1 dials with values in -1, 0, 1 show twice the distance
by their positions. -/
theorem odd_ring {k x y : Nat} (hx : x < 2 * k + 1) (hy : y < 2 * k + 1) (r : Nat) :
    total (k + 1 + r) (fun j => (pair (2 * k + 1) j x - pair (2 * k + 1) j y).natAbs) =
      2 * around (2 * k + 1) x y := by
  rw [total_tail (n := k + 1), total_pairs (k := k)
    (u := fun i => (half (2 * k + 1) i (2 * x) - half (2 * k + 1) i (2 * y)).natAbs),
    even_ring (by omega) (by omega), around_double]
  · rfl
  · intro j j0 jk; exact pair_gap x y j0 jk
  · intro j hj
    have e : ∀ x, pair (2 * k + 1) j x = 0 := by
      intro x; unfold pair; rw [if_neg (by omega), if_neg (by omega)]
    rw [e, e]; rfl
