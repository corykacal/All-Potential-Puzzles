-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
prelude
import Init

/-!
Two price inequalities from research/departure/second_try.md.
All quantities are natural numbers in common units. An entry of a list is one
label vertex: `gap` is its distance in reading from the preset (at most the full
interval `G`), `need` is its coordinate in the pose to be reached and `have_` its
coordinate at the last midpoint before that pose. Truncated subtraction
`need - have_` is the mass missing at the midpoint. Nothing about paths,
continuity or homotopy is claimed here.
-/

namespace SecondTry

structure Entry where
  gap : Nat
  need : Nat
  have_ : Nat

def reach : List Entry → Nat
  | [] => 0
  | e :: rest => e.gap * e.need + reach rest

def start : List Entry → Nat
  | [] => 0
  | e :: rest => e.gap * e.have_ + start rest

def missing : List Entry → Nat
  | [] => 0
  | e :: rest => (e.need - e.have_) + missing rest

/-- One vertex: what the pose needs is present at the midpoint or is missing. -/
theorem entry_price {G g a b : Nat} (h : g ≤ G) : g * a ≤ g * b + G * (a - b) := by
  have split : a ≤ b + (a - b) := by omega
  calc g * a ≤ g * (b + (a - b)) := Nat.mul_le_mul_left g split
    _ = g * b + g * (a - b) := Nat.mul_add _ _ _
    _ ≤ g * b + G * (a - b) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- **The midpoint pays for the reading.** The reading gap of the pose, weighted
by its mass, is at most the reading gap of the midpoint plus the missing mass. -/
theorem gap_price (G : Nat) (l : List Entry) (h : ∀ e ∈ l, e.gap ≤ G) :
    reach l ≤ start l + G * missing l := by
  induction l with
  | nil => simp [reach]
  | cons e rest ih =>
    have head := entry_price (a := e.need) (b := e.have_) (h e (by simp))
    have tail := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [reach, start, missing, Nat.mul_add]
    omega

/-- A midpoint on the other side of the preset has none of the vertices with a
positive gap. Then the missing mass alone pays. -/
theorem far_price (G : Nat) (l : List Entry) (h : ∀ e ∈ l, e.gap ≤ G)
    (other : ∀ e ∈ l, e.gap = 0 ∨ e.have_ = 0) : reach l ≤ G * missing l := by
  have zero : start l = 0 := by
    clear h
    induction l with
    | nil => rfl
    | cons e rest ih =>
      have tail := ih (fun k hk => other k (List.mem_cons_of_mem _ hk))
      cases other e (by simp) with
      | inl z => simp [start, z, tail]
      | inr z => simp [start, z, tail]
  have all := gap_price G l h
  omega

/-- **Turning early does not pay.** With the second inner mark `X / D` below one
half, a turn that stops `d` short of the end saves `2 d` and adds at least
`2 w (1 - X / D)`, where the mass `w` at that mark is at least `2 d`. -/
theorem early_turn {D X d w : Nat} (low : 2 * X < D) (pos : 0 < d) (mass : 2 * d ≤ w) :
    2 * d * D < 2 * w * (D - X) := by
  have wide : D < 2 * (D - X) := by omega
  calc 2 * d * D < 2 * d * (2 * (D - X)) := Nat.mul_lt_mul_of_pos_left wide (by omega)
    _ = 2 * (2 * d) * (D - X) := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm 2 d 2, Nat.mul_assoc 2 2 d]
    _ ≤ 2 * w * (D - X) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mass)

/-- A sharp case of `gap_price`: nothing is missing and both sides agree. -/
theorem exact_case : reach [⟨3, 2, 2⟩, ⟨0, 1, 4⟩] = start [⟨3, 2, 2⟩, ⟨0, 1, 4⟩]
    + 4 * missing [⟨3, 2, 2⟩, ⟨0, 1, 4⟩] := by decide

end SecondTry
#print axioms SecondTry.gap_price
#print axioms SecondTry.far_price
#print axioms SecondTry.early_turn
#print axioms SecondTry.exact_case
