-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PlaneBase
namespace PlanePrecision
open PlaneRows (Label Legal Within score sum labels copies fin3 mem_copies copies_nodup mem_labels
  labels_nodup score_le le_score)

/-- There are r rows with natural prices of at most W. A set of labels that is allowed
costs at most the cap in every row. A set that is not allowed costs at least g more than
the cap in some row. Divide a row by W and put its cap in the middle of the gap, and the
prices are at most one and the margin on both sides is g/(2W). -/
structure Sharp (p r W g : Nat) (w : Fin r → Label p → Nat) (cap : Fin r → Nat) : Prop where
  small : ∀ j x, w j x ≤ W
  pass : ∀ S, Legal S → ∀ j, score (w j) S (labels p) ≤ cap j
  fail : ∀ S, ¬ Legal S → ∃ j, cap j + g ≤ score (w j) S (labels p)

/-! ## Few planes at a given margin -/

def has {p : Nat} (F : List (Label p)) : Label p → Bool := fun x => decide (x ∈ F)

section Upper
variable {p r W g : Nat} {w : Fin r → Label p → Nat} {cap : Fin r → Nat}

section Facts
variable (h : Sharp p r W g w cap)
include h

theorem pass_sum (F : List (Label p)) (nd : F.Nodup) (ok : Legal (has F)) (j : Fin r) :
    sum (w j) F ≤ cap j :=
  Nat.le_trans (le_score _ (has F) _ F nd fun x hx => ⟨decide_eq_true hx,mem_labels x⟩)
    (h.pass _ ok j)

theorem fail_sum (F : List (Label p)) (no : ¬ Legal (has F)) : ∃ j, cap j + g ≤ sum (w j) F := by
  obtain ⟨j,hj⟩ := h.fail _ no
  exact ⟨j,Nat.le_trans hj (score_le _ _ _ F labels_nodup fun x _ hx => of_decide_eq_true hx)⟩

theorem within_has (F : List (Label p)) : Within (has F) F := fun _ hx => of_decide_eq_true hx

/-- The ten triangles of one copy, in every row. -/
theorem facts (j : Fin r) (c : Fin p) :
    w j (.s 0) + w j (.s 1) + w j (.s 2) ≤ cap j ∧
    (w j (.s 0) + w j (.s 1) + w j (.u c 2) ≤ cap j ∧
     w j (.s 1) + w j (.s 2) + w j (.u c 0) ≤ cap j ∧
     w j (.s 2) + w j (.s 0) + w j (.u c 1) ≤ cap j) ∧
    (w j (.s 0) + w j (.u c 0) + w j (.u c 1) ≤ cap j ∧
     w j (.s 1) + w j (.u c 1) + w j (.u c 2) ≤ cap j ∧
     w j (.s 2) + w j (.u c 2) + w j (.u c 0) ≤ cap j) ∧
    (w j (.s 0) + w j (.u c 0) + w j (.u c 2) ≤ cap j ∧
     w j (.s 1) + w j (.u c 1) + w j (.u c 0) ≤ cap j ∧
     w j (.s 2) + w j (.u c 2) + w j (.u c 1) ≤ cap j) := by
  have z := pass_sum h [.s 0,.s 1,.s 2] (by simp) (.inl (within_has h _)) j
  have a := fun i : Fin 3 => pass_sum h [.s i,.s (i+1),.u c (i+2)]
    (by rcases fin3 i with rfl|rfl|rfl <;> simp) (.inr ⟨c,i,.inl (within_has h _)⟩) j
  have b := fun i : Fin 3 => pass_sum h [.s i,.u c i,.u c (i+1)]
    (by rcases fin3 i with rfl|rfl|rfl <;> simp) (.inr ⟨c,i,.inr (.inl (within_has h _))⟩) j
  have d := fun i : Fin 3 => pass_sum h [.s i,.u c i,.u c (i+2)]
    (by rcases fin3 i with rfl|rfl|rfl <;> simp) (.inr ⟨c,i,.inr (.inr (within_has h _))⟩) j
  have a0 := a 0; have a1 := a 1; have a2 := a 2
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  have d0 := d 0; have d1 := d 1; have d2 := d 2
  simp only [sum,Nat.add_zero,← Nat.add_assoc] at z a0 a1 a2 b0 b1 b2 d0 d1 d2
  exact ⟨z,⟨a0,a1,a2⟩,⟨b0,b1,b2⟩,d0,d1,d2⟩

/-- Labels of different copies are rejected together, with the gap. -/
theorem cross {c d : Fin p} (ne : c ≠ d) (i k : Fin 3) :
    ∃ j, cap j + g ≤ w j (.u c i) + w j (.u d k) := by
  obtain ⟨j,hj⟩ := fail_sum h [.u c i,.u d k] (by
    have on : ∀ x ∈ [Label.u c i,.u d k], has [Label.u c i,.u d k] x = true :=
      fun x hx => decide_eq_true hx
    have one := on (.u c i) (by simp)
    have two := on (.u d k) (by simp)
    rintro (z|⟨e,l,z|z|z⟩) <;>
      · have a := z _ one
        have b := z _ two
        simp at a b
        try (have := a; have := b; rcases a with ⟨a,_⟩|⟨a,_⟩ <;> rcases b with ⟨b,_⟩|⟨b,_⟩ <;>
          exact ne (a.trans b.symm))
        try exact ne (a.1.trans b.1.symm))
  refine ⟨j,?_⟩
  simpa only [sum,Nat.add_zero] using hj

/-- A shared edge together with a private label on the wrong side is rejected. -/
theorem anchor (c : Fin p) (i k : Fin 3) (ne : k ≠ i) :
    ∃ j, cap j + g ≤ w j (.s i) + w j (.s k) + w j (.u c i) := by
  obtain ⟨j,hj⟩ := fail_sum h [.s i,.s k,.u c i] (by
    have on : ∀ x ∈ [Label.s i,.s k,.u c i], has [Label.s i,.s k,.u c i] x = true :=
      fun x hx => decide_eq_true hx
    have one := on (.s i) (by simp)
    have two := on (.s k) (by simp)
    have three := on (.u c i) (by simp)
    rintro (z|⟨e,l,z|z|z⟩) <;>
      · have a := z _ one
        have b := z _ two
        have d := z _ three
        rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 k with rfl|rfl|rfl <;>
          first
          | exact ne rfl
          | (simp at d; done)
          | (rcases fin3 l with rfl|rfl|rfl <;> simp at a b d))
  refine ⟨j,?_⟩
  simpa only [sum,Nat.add_zero,← Nat.add_assoc] using hj

end Facts
end Upper
end PlanePrecision
