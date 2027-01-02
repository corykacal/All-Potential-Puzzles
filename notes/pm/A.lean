-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
namespace PolygonMeters

/-! ### Adding up several readings -/

/-- The sum t 0 + ... + t (K - 1). -/
def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | K + 1, t => total K t + t K

theorem total_add (K : Nat) (u v : Nat → Nat) :
    total K (fun i => u i + v i) = total K u + total K v := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [total]; omega

theorem total_congr {K : Nat} {u v : Nat → Nat} (h : ∀ i, i < K → u i = v i) :
    total K u = total K v := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h K (by omega)]

theorem total_mono {K : Nat} {u v : Nat → Nat} (h : ∀ i, i < K → u i ≤ v i) :
    total K u ≤ total K v := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h K (by omega)
    simp only [total]; omega

/-- If nothing is larger and the sums agree, every summand agrees. -/
theorem total_tight {K : Nat} {u v : Nat → Nat} (h : ∀ i, i < K → u i ≤ v i)
    (e : total K u = total K v) : ∀ i, i < K → u i = v i := by
  induction K with
  | zero => intro i hi; omega
  | succ K ih =>
    have a := total_mono (fun i (hi : i < K) => h i (by omega))
    have b := h K (by omega)
    simp only [total] at e
    intro i hi
    by_cases c : i = K
    · subst c; omega
    · exact ih (fun i hi => h i (by omega)) (by omega) i (by omega)

/-- A larger sum has a larger summand. -/
theorem total_larger {K : Nat} {u v : Nat → Nat} (e : total K u < total K v) :
    ∃ i, i < K ∧ u i < v i := by
  apply Classical.byContradiction
  intro no
  have := total_mono (K := K) (u := v) (v := u) (fun i hi => by
    apply Classical.byContradiction
    intro bad
    exact no ⟨i, hi, by omega⟩)
  omega

theorem total_zero (K : Nat) : total K (fun _ => 0) = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [total, ih]

theorem total_split (a b : Nat) (u : Nat → Nat) :
    total (a + b) u = total a u + total b (fun i => u (a + i)) := by
  induction b with
  | zero => simp only [total, Nat.add_zero]
  | succ b ih =>
    show total (a + b) u + u (a + b) = total a u + (total b (fun i => u (a + i)) + u (a + b))
    rw [ih]; omega

/-! ### Counting -/

/-- How many of the numbers below m have the property. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => count p m + (if p m then 1 else 0)

theorem count_one {p : Nat → Bool} {m : Nat} (h : 1 ≤ count p m) :
    ∃ a, a < m ∧ p a = true := by
  induction m with
  | zero => simp only [count] at h; omega
  | succ m ih =>
    by_cases c : p m = true
    · exact ⟨m, by omega, c⟩
    · simp only [count, c] at h
      obtain ⟨a, ha, pa⟩ := ih (by simpa using h)
      exact ⟨a, by omega, pa⟩

theorem count_two {p : Nat → Bool} {m : Nat} (h : 2 ≤ count p m) :
    ∃ a b, a < b ∧ b < m ∧ p a = true ∧ p b = true := by
  induction m with
  | zero => simp only [count] at h; omega
  | succ m ih =>
    by_cases c : p m = true
    · simp only [count, c, if_true] at h
      obtain ⟨a, ha, pa⟩ := count_one (p := p) (m := m) (by omega)
      exact ⟨a, m, ha, by omega, pa, c⟩
    · simp only [count, c] at h
      obtain ⟨a, b, ab, hb, pa, pb⟩ := ih (by simpa using h)
      exact ⟨a, b, ab, by omega, pa, pb⟩

theorem count_three {p : Nat → Bool} {m : Nat} (h : 3 ≤ count p m) :
    ∃ a b c, a < b ∧ b < c ∧ c < m ∧ p a = true ∧ p b = true ∧ p c = true := by
  induction m with
  | zero => simp only [count] at h; omega
  | succ m ih =>
    by_cases c : p m = true
    · simp only [count, c, if_true] at h
      obtain ⟨a, b, ab, hb, pa, pb⟩ := count_two (p := p) (m := m) (by omega)
      exact ⟨a, b, m, ab, hb, by omega, pa, pb, c⟩
    · simp only [count, c] at h
      obtain ⟨a, b, d, ab, bd, hd, pa, pb, pd⟩ := ih (by simpa using h)
      exact ⟨a, b, d, ab, bd, by omega, pa, pb, pd⟩

theorem total_unit {K c : Nat} (hc : c < K) :
    total K (fun i => if (c == i) = true then 1 else 0) = 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases e : c = K
    · subst e
      have z : total c (fun i => if (c == i) = true then 1 else 0) = 0 := by
        rw [total_congr (v := fun _ => 0), total_zero]
        intro i hi
        have : (c == i) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
        simp [this]
      simp only [total, z]
      simp
    · have : (c == K) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact e
      simp only [total, ih (by omega), this]
      simp

/-- Everything has one colour, so the colour classes add up to everything. -/
theorem classes {K m : Nat} (colour : Nat → Nat) (h : ∀ j, j < m → colour j < K) :
    total K (fun i => count (fun j => colour j == i) m) = m := by
  induction m with
  | zero => simp only [count]; exact total_zero K
  | succ m ih =>
    simp only [count]
    rw [total_add, ih (fun j hj => h j (by omega)), total_unit (h m (by omega))]

/-- If no colour is used three times, there are at least half as many colours as things. -/
theorem pigeon {K m : Nat} (colour : Nat → Nat) (h : ∀ j, j < m → colour j < K)
    (no : ∀ a b c, a < b → b < c → c < m → colour a = colour b → colour b = colour c → False) :
    m ≤ 2 * K := by
  have all := classes colour h
  have le : total K (fun i => count (fun j => colour j == i) m) ≤ total K (fun _ => 2) := by
    apply total_mono
    intro i _
    apply Classical.byContradiction
    intro big
    obtain ⟨a, b, c, ab, bc, hc, pa, pb, pc⟩ :=
      count_three (p := fun j => colour j == i) (m := m) (by omega)
    have ea : colour a = i := by simpa using pa
    have eb : colour b = i := by simpa using pb
    have ec : colour c = i := by simpa using pc
    exact no a b c ab bc hc (by omega) (by omega)
  have two : total K (fun _ => 2) = 2 * K := by
    clear all le h no
    induction K with
    | zero => rfl
    | succ K ih => simp only [total, ih]; omega
  omega
