-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import B
namespace Magnets
open Motion
variable {n k : Nat}

/-- One plate is pressed: it goes in, the magnets settle, it comes out, and they settle again. -/
def Board.Press (B : Board 1 k) (a b : Fin k → Bool) : Prop :=
  ∃ m c d, B.Settle (all true) a c m ∧ B.Rest (all true) m ∧ B.Settle (all false) m d b ∧
    B.Rest (all false) b

/-- **Magnets that attract can't count.** With one plate that pushes all magnets on, every press
after the first one changes nothing. -/
theorem no_count {B : Board 1 k} (h : B.Attracts) (h' : B.Helps) {a b c : Fin k → Bool}
    (p : B.Press a b) (q : B.Press b c) : c = b := by
  obtain ⟨top, _, _, _, rt, down, rb⟩ := p
  obtain ⟨mid, _, _, up', rm, down', rc⟩ := q
  have fall : B.Falling (all false) top := fun i e => by
    have := h.mono (i := i) (h'.mono (x := all false) (y := all true) (fun _ _ => rfl) i)
      (.refl top)
    have := Int.not_le.1 fun w => rt i (.inl ⟨e, w⟩)
    omega
  have rise : B.Rising (all true) b := fun i e => by
    have := h.mono (i := i) (h'.mono (x := all false) (y := all true) (fun _ _ => rfl) i)
      (.refl b)
    have := Int.not_lt.1 fun w => rb i (.inr ⟨e, w⟩)
    omega
  have le := h.settle_below rt (h.falling fall down).2 up'
  have ge := h.settle_above rb (h.rising rise up').2 down'
  have fall' : B.Falling (all false) mid := fun i e => by
    have := h.mono (i := i) (h'.mono (x := all false) (y := all true) (fun _ _ => rfl) i)
      (.refl mid)
    have := Int.not_le.1 fun w => rm i (.inl ⟨e, w⟩)
    omega
  exact (h.settle_above rc ((h.falling fall' down').2.trans le) down).both ge

/-! ### A clicker with magnets that also repel -/

/-- Six numbers in a row. -/
def six (a b c d e f : Int) (i : Fin 6) : Int :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

/-- One plate and six magnets. Magnets 0 and 1 remember. The other four are on only for one state
of the plate and one state of a memory magnet. -/
def clicker : Board 1 6 where
  pull i _ := six 0 0 4 4 (-4) (-4) i
  pair i := match i.val with
    | 0 => six 0 0 2 (-2) 4 (-4)
    | 1 => six 0 0 (-4) 4 2 (-2)
    | 2 => six 2 (-4) 0 0 0 0
    | 3 => six (-2) 4 0 0 0 0
    | 4 => six 4 2 0 0 0 0
    | _ => six (-4) (-2) 0 0 0 0
  up := six 1 1 3 5 3 (-3)
  down := six 0 0 3 5 3 (-3)
  equal := by decide
  own := by decide
  gap := by decide

instance (B : Board n k) (x : Fin n → Bool) (m : Fin k → Bool) (i : Fin k) :
    Decidable (B.Wants x m i) := by unfold Board.Wants; infer_instance

/-- The number of a state, with one binary digit for each magnet. -/
def code (m : Fin 6 → Bool) : Nat :=
  (m 0).toNat + 2 * (m 1).toNat + 4 * (m 2).toNat + 8 * (m 3).toNat + 16 * (m 4).toNat +
    32 * (m 5).toNat

/-- The state with this number. -/
def stand (c : Nat) (i : Fin 6) : Bool := c.testBit i.val

/-- One phase. From the state `a` only states in `l` are met, and only `b` among them rests. -/
theorem phase {x : Fin 1 → Bool} {a b : Nat} (l : List Nat) (start : code (stand a) ∈ l)
    (closed : ∀ m ∈ settings 6, code m ∈ l → ∀ i, clicker.Wants x m i → code (flip m i) ∈ l)
    (last : ∀ m ∈ settings 6, code m ∈ l → (∀ i, ¬ clicker.Wants x m i) → ∀ i, m i = stand b i)
    {c : Nat} {m : Fin 6 → Bool} (p : clicker.Settle x (stand a) c m) (r : clicker.Rest x m) :
    m = stand b := by
  have inside : code m ∈ l := by
    clear r
    induction p with
    | stay => exact start
    | flip _ w ih => exact closed _ (mem_settings _) ih _ w
  exact funext (last m (mem_settings m) inside r)

set_option maxRecDepth 20000 in
theorem phase_one {c m} (p : clicker.Settle (all true) (stand 32) c m)
    (r : clicker.Rest (all true) m) : m = stand 5 :=
  phase [0, 32, 4, 36, 5] (by decide) (by decide) (by decide) p r

set_option maxRecDepth 20000 in
theorem phase_two {c m} (p : clicker.Settle (all false) (stand 5) c m)
    (r : clicker.Rest (all false) m) : m = stand 19 :=
  phase [1, 17, 5, 21, 19] (by decide) (by decide) (by decide) p r

set_option maxRecDepth 20000 in
theorem phase_three {c m} (p : clicker.Settle (all true) (stand 19) c m)
    (r : clicker.Rest (all true) m) : m = stand 10 :=
  phase [10, 3, 19, 11, 27] (by decide) (by decide) (by decide) p r

set_option maxRecDepth 20000 in
theorem phase_four {c m} (p : clicker.Settle (all false) (stand 10) c m)
    (r : clicker.Rest (all false) m) : m = stand 32 :=
  phase [32, 2, 34, 10, 42] (by decide) (by decide) (by decide) p r

/-- **Magnets that also repel can count.** One plate and six magnets work like the button of a
ballpoint pen. Each press leads from one state to the other one and the next press leads back, in
whatever order the magnets flip. Magnet 1 shows which state it is. -/
theorem clicks : (∀ b, clicker.Press (stand 32) b ↔ b = stand 19) ∧
    (∀ b, clicker.Press (stand 19) b ↔ b = stand 32) ∧
    stand 32 1 = false ∧ stand 19 1 = true := by
  have one : ∀ b, clicker.Press (stand 32) b → b = stand 19 := fun b ⟨m, _, _, p, r, q, r'⟩ => by
    rw [phase_one p r] at q
    exact phase_two q r'
  have two : ∀ b, clicker.Press (stand 19) b → b = stand 32 := fun b ⟨m, _, _, p, r, q, r'⟩ => by
    rw [phase_three p r] at q
    exact phase_four q r'
  have some : ∀ a, ∃ b, clicker.Press a b := fun a => by
    obtain ⟨_, m, p, r⟩ := comes_to_rest clicker (all true) a
    obtain ⟨_, b, q, r'⟩ := comes_to_rest clicker (all false) m
    exact ⟨b, m, _, _, p, r, q, r'⟩
  refine ⟨fun b => ⟨one b, fun e => ?_⟩, fun b => ⟨two b, fun e => ?_⟩, by decide, by decide⟩
  · obtain ⟨c, h⟩ := some (stand 32)
    rw [e, ← one c h]; exact h
  · obtain ⟨c, h⟩ := some (stand 19)
    rw [e, ← two c h]; exact h

/-! ### One magnet and two plates are a latch -/

/-- Plate 0 pushes the magnet on with strength 2 and plate 1, the button, pushes it off with
strength 1. -/
def latch : Board 2 1 where
  pull _ j := if j = 0 then 2 else -1
  pair _ _ := 0
  up _ := 1
  down _ := 0
  equal _ _ := rfl
  own _ := rfl
  gap _ := by show (0 : Int) ≤ 1; decide

/-- **The latch.** The magnet goes on exactly when the first plate is in. It goes off exactly when
the first plate is out and the button is in. -/
theorem latch_iff (x : Fin 2 → Bool) (m : Fin 1 → Bool) :
    latch.Wants x m 0 ↔ (m 0 = false ∧ x 0 = true) ∨
      (m 0 = true ∧ x 0 = false ∧ x 1 = true) := by
  have e : latch.push x m 0 = 2 * bit (x 0) - bit (x 1) := by
    simp only [Board.push, latch, sum, Fin.isValue]
    cases x 0 <;> cases h : x 1 <;> simp [bit, h]
  unfold Board.Wants
  rw [e]
  cases m 0 <;> cases x 0 <;> cases x 1 <;> simp [latch, bit]

end Magnets
#print axioms Magnets.no_loop
#print axioms Magnets.comes_to_rest
#print axioms Magnets.attract_iff
#print axioms Magnets.forgets
#print axioms Magnets.forgets_in
#print axioms Magnets.no_count
#print axioms Magnets.clicks
#print axioms Magnets.latch_iff
#print axioms Magnets.Board.small
