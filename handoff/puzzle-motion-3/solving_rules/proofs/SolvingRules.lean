-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-
Solving rules (checked with Lean 4.12, core only, after Unwind.lean).

A solving rule answers every question "from s to g" by a play. It is steady when a question that
differs by one step gets the old answer with this step added. For any machine whose rules concern
one or two parts at a time, one steady rule for all goals exists exactly when no closed play
resists. So a machine with a play that cannot be shrunk needs several rules, even for one start.
-/

namespace SolvingRules

open Unwind

variable {I V E : Type} {M : Machine I V E} {p q s g : I → V}

/-- `g` can be reached from `p`. -/
def Reach (M : Machine I V E) (p g : I → V) : Prop := ∃ w, M.Play p w g

/-- A steady rule for the one start `p`: it answers every goal that can be reached, and a goal one
step further gets the old answer followed by this step, up to deformation. -/
structure FromOne (M : Machine I V E) (p : I → V) (r : (I → V) → List (Letter I E)) : Prop where
  solves : ∀ g, Reach M p g → M.Play p (r g) g
  steady : ∀ g a g', Reach M p g → Reach M p g' → M.Step g a g' → M.Deform p (r g ++ [a]) (r g')

/-- A steady rule for all starts and all goals in the piece of `p`. -/
structure ForAll (M : Machine I V E) (p : I → V) (r : (I → V) → (I → V) → List (Letter I E)) :
    Prop where
  solves : ∀ s g, Reach M p s → Reach M p g → M.Play s (r s g) g
  goal : ∀ s g a g', Reach M p s → Reach M p g → Reach M p g' → M.Step g a g' →
    M.Deform s (r s g ++ [a]) (r s g')
  start : ∀ s a s' g, Reach M p s → Reach M p s' → Reach M p g → M.Step s a s' →
    M.Deform s (a :: r s' g) (r s g)

theorem Reach.go {w : List (Letter I E)} (h : Reach M p s) (k : M.Play s w g) : Reach M p g := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u ++ w, hu.append k⟩

variable [DecidableEq I] [DecidableEq E] [DecidableRel M.com]

/-- Along a whole play the answers of a steady rule only change by the steps of the play. -/
theorem FromOne.along {r : (I → V) → List (Letter I E)} (h : FromOne M p r)
    {w : List (Letter I E)} (k : M.Play s w g) (hs : Reach M p s) : Same M.com (r s ++ w) (r g) := by
  induction k with
  | stop _ => rw [List.append_nil]; exact .refl _
  | @move s' q' g' a w hp st k ih =>
    have one : M.Play s' [a] q' := .move hp st (.stop k.first)
    have hq : Reach M p q' := hs.go one
    have d := (deform_iff_same ((h.solves _ hs).append one) (h.solves _ hq)).1 (h.steady _ _ _ hs hq st)
    have e : r s' ++ a :: w = (r s' ++ [a]) ++ w := by simp
    rw [e]
    exact (d.append_right w).trans (ih hq)

/-- **One start is enough to see it.** If one steady rule answers all goals from `p`, every closed
play from `p` can be shrunk to nothing. -/
theorem one_rule_shrinks {r : (I → V) → List (Letter I E)} (h : FromOne M p r)
    {w : List (Letter I E)} (k : M.Play p w p) : M.Deform p w [] := by
  have hp : Reach M p p := ⟨[], .stop k.first⟩
  have e : Same M.com (r p ++ w) (r p) := h.along k hp
  have f := e.append_left (back (r p))
  rw [← List.append_assoc] at f
  have g := ((back_same (com := M.com) (r p)).append_right w).symm.trans (f.trans (back_same (r p)))
  exact (deform_iff_same k (.stop k.first)).2 (by simpa using g)

/-- If closed plays from `p` shrink, two plays with the same ends are of the same kind. -/
theorem same_of_shrink (h : ∀ w, M.Play p w p → M.Deform p w []) (hs : Reach M p s)
    {u v : List (Letter I E)} (hu : M.Play s u g) (hv : M.Play s v g) : Same M.com u v := by
  obtain ⟨c, hc⟩ := hs
  have loop : M.Play p (c ++ (u ++ back v) ++ back c) p :=
    (hc.append (hu.append hv.back)).append hc.back
  have e : Same M.com (c ++ (u ++ back v) ++ back c) [] :=
    (deform_iff_same loop (.stop loop.first)).1 (h _ loop)
  -- remove c on both sides
  have e1 := (e.append_left (back c)).append_right c
  have l : Same M.com (back c ++ (c ++ (u ++ back v) ++ back c) ++ c) (u ++ back v) := by
    have a : back c ++ (c ++ (u ++ back v) ++ back c) ++ c
        = (back c ++ c) ++ ((u ++ back v) ++ (back c ++ c)) := by simp [List.append_assoc]
    rw [a]
    have b := ((back_same (com := M.com) c).append_left (u ++ back v))
    rw [List.append_nil] at b
    exact ((back_same c).append_right _).trans b
  have z : Same M.com (u ++ back v) [] := by
    refine l.symm.trans (e1.trans ?_)
    simpa using back_same (com := M.com) c
  have z1 := z.append_right v
  rw [List.append_assoc] at z1
  have z2 := (back_same (com := M.com) v).append_left u
  rw [List.append_nil] at z2
  exact z2.symm.trans z1

/-- **When one rule is enough.** One steady rule answers all questions in the piece of `p` exactly
when every closed play from `p` can be shrunk to nothing. -/
theorem one_rule_iff (hp : M.Legal p) :
    (∃ r, ForAll M p r) ↔ ∀ w, M.Play p w p → M.Deform p w [] := by
  constructor
  · rintro ⟨r, h⟩ w k
    have pp : Reach M p p := ⟨[], .stop hp⟩
    exact one_rule_shrinks (r := r p)
      ⟨fun g hg => h.solves p g pp hg, fun g a g' hg hg' st => h.goal p g a g' pp hg hg' st⟩ k
  · intro h
    have ex : ∀ s g, ∃ w, Reach M p s → Reach M p g → M.Play s w g := by
      intro s g
      by_cases hs : Reach M p s
      · by_cases hg : Reach M p g
        · obtain ⟨u, hu⟩ := hs
          obtain ⟨v, hv⟩ := hg
          exact ⟨back u ++ v, fun _ _ => hu.back.append hv⟩
        · exact ⟨[], fun _ k => absurd k hg⟩
      · exact ⟨[], fun k => absurd k hs⟩
    refine ⟨fun s g => Classical.choose (ex s g), ?_, ?_, ?_⟩
    · exact fun s g hs hg => Classical.choose_spec (ex s g) hs hg
    · intro s g a g' hs hg hg' st
      have k1 := Classical.choose_spec (ex s g) hs hg
      have k2 := Classical.choose_spec (ex s g') hs hg'
      have k3 := k1.append (.move k1.last st (.stop k2.last))
      exact (deform_iff_same k3 k2).2 (same_of_shrink h hs k3 k2)
    · intro s a s' g hs hs' hg st
      have k1 := Classical.choose_spec (ex s' g) hs' hg
      have k2 := Classical.choose_spec (ex s g) hs hg
      have k3 : M.Play s (a :: _) g := .move k2.first st k1
      exact (deform_iff_same k3 k2).2 (same_of_shrink h hs k3 k2)

end SolvingRules
