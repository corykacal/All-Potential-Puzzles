/-!
Geometric charges for the extremal slot bound. No assumptions about
the mechanism enter these finite arithmetic inequalities.
-/

namespace PeakCharge

def B (k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => B k d + k^d

def peak (k h t : Nat) := B k t + k^(h-t-1)

variable {k d h t : Nat}

theorem power_linear (base : 2 ≤ k) (n : Nat) : 2*n ≤ k^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ]
    have twice := Nat.mul_le_mul_left (k^n) base
    rw [Nat.mul_two] at twice
    by_cases zero : n = 0
    · subst n; simp only [Nat.pow_zero] at *; omega
    · omega

theorem sum_linear (base : 2 ≤ k) (d : Nat) : 2*d ≤ B k d + 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [B]
    by_cases zero : d = 0
    · subst d; simp [B]
    · have := power_linear base d
      omega

theorem full (base : 2 ≤ k) (high : 3 ≤ h) : h + 1 < B k h := by
  have := sum_linear base h
  omega

/-- The linear estimate also covers the short cases at heights three
    and four. -/
theorem peak_linear (base : 2 ≤ k) (h t : Nat) : 2*h ≤ peak k h t + 3 := by
  have := sum_linear base t
  have := power_linear base (h-t-1)
  unfold peak
  omega

theorem strict (base : 2 ≤ k) (high : 5 ≤ h) (t : Nat) : h + 1 < peak k h t := by
  have := peak_linear base h t
  omega

theorem short (base : 2 ≤ k) (ht : 2 ≤ h) (lo : 1 ≤ t) (hi : t < h) :
    h ≤ peak k h t ∧
      (peak k h t = h ↔ h = 2 ∨ (h = 3 ∧ k = 2 ∧ t = 1)) := by
  have := peak_linear base h t
  by_cases tall : 4 ≤ h
  · omega
  have casesH : (h = 2 ∧ t = 1) ∨ (h = 3 ∧ t = 1) ∨ (h = 3 ∧ t = 2) := by omega
  rcases casesH with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [peak,B] <;> omega

def total : List Nat → Nat
  | [] => 0
  | n :: ns => n + total ns

def charge (k : Nat) (ds : List Nat) := total (ds.map (B k))

theorem unit_iff (base : 2 ≤ k) (pos : 1 ≤ d) :
    d ≤ B k d ∧ (B k d = d ↔ d = 1) := by
  have := sum_linear base d
  by_cases one : d = 1
  · subst d; simp [B]
  · omega

theorem rigidity (base : 2 ≤ k) (ds : List Nat) (positive : ∀ d ∈ ds, 1 ≤ d) :
    total ds ≤ charge k ds ∧ (charge k ds = total ds ↔ ∀ d ∈ ds, d = 1) := by
  unfold charge
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp positive
    obtain ⟨lower,eq⟩ := ih tail
    obtain ⟨bound,one⟩ := unit_iff base pos
    rw [List.map_cons,total,total,List.forall_mem_cons,← eq,← one]
    omega

theorem distances (base : 2 ≤ k) (ds : List Nat) (positive : ∀ d ∈ ds, 1 ≤ d)
    (sum : total ds = h + 1) :
    h + 1 ≤ charge k ds ∧ (charge k ds = h + 1 ↔ ∀ d ∈ ds, d = 1) := by
  rw [← sum]
  exact rigidity base ds positive

/-! Exact location of the minimum. Advancing the split adds k^t to
    the geometric sum and replaces k^(n+1) by k^n. -/

theorem down (base : 2 ≤ k) (before : t < h/2) :
    peak k h (t+1) ≤ peak k h t ∧
    (peak k h (t+1) = peak k h t ↔ k = 2 ∧ h = 2*t+2) := by
  let n := h-(t+1)-1
  have le : t ≤ n := by omega
  have pk : 0 < k := by omega
  have mono := Nat.pow_le_pow_right pk le
  have pn : 0 < k^n := Nat.pow_pos pk
  have twice := Nat.mul_le_mul_left (k^n) base
  rw [Nat.mul_two] at twice
  unfold peak
  rw [B,show h-t-1 = n+1 by omega,Nat.pow_succ]
  change B k t + k^t + k^n ≤ _ ∧ (B k t + k^t + k^n = _ ↔ _)
  by_cases more : 2 < k
  · have strictMul := Nat.mul_lt_mul_of_pos_left more pn
    rw [Nat.mul_two] at strictMul
    omega
  have two : k = 2 := by omega
  by_cases atN : t = n
  · rw [← atN,two,Nat.mul_two]
    omega
  · have gt := Nat.pow_le_pow_right pk (show t+1 ≤ n by omega)
    have pt : 0 < k^t := Nat.pow_pos pk
    rw [Nat.pow_succ,two,Nat.mul_two] at gt
    rw [two] at pt ⊢
    omega

theorem up (base : 2 ≤ k) (after : h/2 ≤ t) (hi : t+1 < h) :
    peak k h t < peak k h (t+1) := by
  let n := h-(t+1)-1
  have mono := Nat.pow_le_pow_right (show 0 < k by omega) (show n+1 ≤ t by omega)
  have pn : 0 < k^n := Nat.pow_pos (by omega)
  unfold peak
  rw [B,show h-t-1 = n+1 by omega]
  change _ < B k t + k^t + k^n
  omega

theorem optimum (base : 2 ≤ k) (hi : t < h) :
    peak k h (h/2) ≤ peak k h t ∧
    (peak k h (h/2) = peak k h t ↔ t = h/2 ∨ (k = 2 ∧ h = 2*t+2)) := by
  by_cases before : t ≤ h/2
  · have go (d : Nat) (a : Nat) (dist : h/2 = a+d) :
        peak k h (h/2) ≤ peak k h a ∧
        (peak k h (h/2) = peak k h a ↔ a = h/2 ∨ (k = 2 ∧ h = 2*a+2)) := by
      induction d generalizing a with
      | zero => simp [dist]
      | succ d ih =>
        have := ih (a+1) (by omega)
        have := down base (show a < h/2 by omega)
        omega
    exact go (h/2-t) t (by omega)
  · have go (d : Nat) (bound : h/2 + d < h) :
        peak k h (h/2) ≤ peak k h (h/2+d) := by
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        exact Nat.le_trans (ih (by omega))
          (Nat.le_of_lt (up base (show h/2 ≤ h/2+d by omega) bound))
    have prev : peak k h (h/2) ≤ peak k h (t-1) := by
      have eq : t-1 = h/2 + (t-1-h/2) := by omega
      rw [eq]
      exact go _ (by omega)
    have step := up base (show h/2 ≤ t-1 by omega) (by omega)
    rw [show t-1+1=t by omega] at step
    omega

theorem even_value (k m : Nat) :
    peak k (2*m+2) ((2*m+2)/2) = B k m + 2*k^m := by
  unfold peak
  rw [show (2*m+2)/2 = m+1 by omega,show 2*m+2-(m+1)-1 = m by omega,B]
  omega

theorem odd_value (k m : Nat) :
    peak k (2*m+1) ((2*m+1)/2) = B k (m+1) := by
  unfold peak
  rw [show (2*m+1)/2 = m by omega,show 2*m+1-m-1 = m by omega,B]

/-- All short-height ties with the charge of h+1 unit distances. -/
theorem ties (base : 2 ≤ k) (ht : 2 ≤ h) (lo : 1 ≤ t) (hi : t < h) :
    peak k h t = h+1 ↔
      (h = 3 ∧ ((k = 3 ∧ t = 1) ∨ (k = 2 ∧ t = 2))) ∨
      (h = 4 ∧ k = 2 ∧ (t = 1 ∨ t = 2)) := by
  by_cases tall : 5 ≤ h
  · have := strict base tall t
    omega
  have kk : k^2 = 4 ↔ k = 2 := by
    by_cases small : k = 2
    · subst k; decide
    have b : 3 ≤ k := by omega
    have := Nat.mul_le_mul b b
    rw [Nat.pow_two]
    omega
  have large := power_linear base 2
  have casesH : (h = 2 ∧ t = 1) ∨ (h = 3 ∧ t = 1) ∨ (h = 3 ∧ t = 2) ∨
      (h = 4 ∧ t = 1) ∨ (h = 4 ∧ t = 2) ∨ (h = 4 ∧ t = 3) := by omega
  rcases casesH with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [peak,B] <;> omega

end PeakCharge
