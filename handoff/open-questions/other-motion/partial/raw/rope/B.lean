-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A

namespace ThickRope
open Motion

variable {P V K : Type}

/-- Corridor number `n` has the places 0 to 2 n + 2. -/
def corridors : Mech (Fin 3) where
  State := {s : Nat × Nat // s.2 ≤ 2 * s.1 + 2}
  step s t := s.1.1 = t.1.1 ∧ (t.1.2 = s.1.2 + 1 ∨ s.1.2 = t.1.2 + 1)
  look s := if s.1.2 = 2 * s.1.1 + 2 then 2 else if s.1.2 % 2 = 0 then 0 else 1

/-- The same corridors where one may also step through the walls to a place that looks the same. -/
def leaky : Mech (Fin 3) where
  State := corridors.State
  step s t := corridors.step s t ∨ corridors.look s = corridors.look t
  look := corridors.look

theorem corridors_near {s t : corridors.State} {k : Nat} (p : corridors.Play s k t) :
    t.1.1 = s.1.1 ∧ t.1.2 ≤ s.1.2 + k := by
  induction p with
  | stay => exact ⟨rfl, by omega⟩
  | @still k b c _ h look ih =>
    have e := look
    clear look
    obtain ⟨b, hb⟩ := b
    obtain ⟨c, hc⟩ := c
    obtain ⟨same, h⟩ := h
    simp only [corridors] at *
    refine ⟨by omega, ?_⟩
    rcases h with h | h
    · exfalso
      revert e
      split <;> split <;> (try split) <;> (try split) <;> first | omega | decide
    · omega
  | @turn k b c _ h _ ih =>
    obtain ⟨same, h⟩ := h
    exact ⟨by omega, by omega⟩

theorem corridors_far (n : Nat) : ∀ i (h : i ≤ 2 * n + 2),
    corridors.Play ⟨(n, 0), by simp⟩ i ⟨(n, i), h⟩
  | 0, _ => .stay
  | i + 1, h => by
    refine .turn (corridors_far n i (by omega)) ⟨rfl, .inl rfl⟩ ?_
    simp only [corridors]
    split <;> split <;> (try split) <;> (try split) <;> first | omega | decide

instance : Listed (Fin 3) := ⟨[0, 1, 2], by decide⟩

/-- **Without slack it can be infinite.** -/
theorem slack_needed : ∃ (M N : Mech (Fin 3)) (i : Inside M N), M.Fair ∧ N.Fair ∧
    Cells i M.look ∧ ¬ M.Small := by
  refine ⟨corridors, leaky, ⟨id, fun _ => rfl, fun _ _ h => .inl h⟩, ?_, ?_, ?_, ?_⟩
  · intro s t ⟨a, b⟩
    exact ⟨a.symm, b.symm⟩
  · intro s t h
    rcases h with ⟨a, b⟩ | h
    · exact .inl ⟨a.symm, b.symm⟩
    · exact .inr h.symm
  · intro s t e
    exact .still .stay (.inr e) e.symm
  · intro small
    obtain ⟨i, j, lt, rel, m, r⟩ := small.twins fun n => ⟨(n, 0), by simp⟩
    obtain ⟨t, p, r'⟩ := m.forth r (corridors_far i (2 * i + 2) (Nat.le_refl _))
    have near := corridors_near p
    have look := m.look r'
    obtain ⟨⟨t1, t2⟩, ht⟩ := t
    simp only [corridors] at near look
    rw [if_neg (by omega)] at look
    revert look
    split <;> simp
  
end ThickRope
#print axioms ThickRope.slack_needed
