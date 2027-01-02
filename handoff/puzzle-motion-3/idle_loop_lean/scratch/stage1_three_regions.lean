-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `Unwind.lean`.
-/

namespace IdleLoop

open Unwind

section Words

variable {α : Type} {ind : α → α → Prop} [DecidableRel ind] [DecidableEq α]

/-- A letter that is found in `x ++ y` but not in `x` passes all of `x` and is found in `y`. -/
theorem pull_beyond {a : α} : ∀ {x y v : List α}, pull ind a (x ++ y) = some v →
    pull ind a x = none → (∀ b, b ∈ x → ind a b) ∧ ∃ y', pull ind a y = some y' ∧ v = x ++ y'
  | [], _, v, h, _ => ⟨fun _ k => (List.not_mem_nil _ k).elim, v, h, rfl⟩
  | b :: x, y, v, h, n => by
    by_cases e : b = a
    · subst e; rw [pull_same] at n; cases n
    · by_cases k : ind a b
      · rw [List.cons_append, pull_pass _ e k] at h
        rw [pull_pass _ e k] at n
        cases t : pull ind a (x ++ y) with
        | none => rw [t] at h; cases h
        | some u =>
          rw [t] at h
          have n' : pull ind a x = none := by
            cases s : pull ind a x with
            | none => rfl
            | some _ => rw [s] at n; cases n
          obtain ⟨h1, y', h2, h3⟩ := pull_beyond t n'
          refine ⟨?_, y', h2, ?_⟩
          · intro c hc
            cases hc with
            | head => exact k
            | tail _ hc => exact h1 c hc
          · cases h; rw [h3]; rfl
      · rw [List.cons_append, pull_stop _ e k] at h; cases h

end Words

section Meet

variable {G : Type} {com : G → G → Prop} [DecidableRel com] [DecidableEq G]

omit [DecidableRel com] [DecidableEq G] in
theorem back_append (u v : List (G × Bool)) : back (u ++ v) = back v ++ back u := by
  simp [back]

omit [DecidableRel com] [DecidableEq G] in
theorem back_back (w : List (G × Bool)) : back (back w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [back_cons, back_append, ih]
    show [inv (inv a)] ++ w = a :: w
    rw [inv_inv]; rfl

/-- **The meeting point.** Let two tight plays be made one after the other. Up to exchanges the
first one is `a` and then `c`, the second one is `c` backwards and then `b`, and nothing in `a`
and then `b` cancels. -/
theorem meet (I : Indep com) {v : List (G × Bool)} (hv : Tight com v) :
    ∀ {u : List (G × Bool)}, Tight com u → ∃ a b c : List (G × Bool),
      Swap (free com) u (a ++ c) ∧ Swap (free com) v (back c ++ b) ∧ Tight com (a ++ b)
  | [], _ => ⟨[], v, [], .refl _, .refl _, hv⟩
  | x :: u, hu => by
    have J := free_indep I
    obtain ⟨a, b, c, h1, h2, h3⟩ := meet I hv hu.2
    cases t : pull (free com) (inv x) (a ++ b) with
    | none => exact ⟨x :: a, b, c, .head x h1, h2, t, h3⟩
    | some w =>
      have n : pull (free com) (inv x) a = none :=
        pull_append_none (y := c) (hu.swap I (.head x h1)).1
      obtain ⟨k1, b', k2, k3⟩ := pull_beyond t n
      refine ⟨a, b', x :: c, ?_, ?_, ?_⟩
      · exact (Swap.head x h1).trans (.through a c k1)
      · have := (pull_swap J k2).append_left (back c)
        rw [back_cons, List.append_assoc]
        exact h2.trans this
      · have := (h3.swap I (pull_swap J t)).2
        rwa [k3] at this

end Meet

section Regions

variable {I V E : Type}

/-- The machine `M` in which part `i` may only be at the places `R i`. A play of this machine is a
play of `M` that stays in the region `R`. -/
def within (M : Machine I V E) (R : I → V → Prop) : Machine I V E :=
  { M with own := fun i x => M.own i x ∧ R i x }

variable {M : Machine I V E} {R R1 R2 R3 : I → V → Prop} {p q r : I → V}
variable {u v w : List (Letter I E)}

theorem within_legal : (within M R).Legal p ↔ M.Legal p ∧ ∀ i, R i (p i) :=
  ⟨fun h => ⟨⟨fun i => (h.one i).1, h.two⟩, fun i => (h.one i).2⟩,
    fun h => ⟨fun i => ⟨h.1.one i, h.2 i⟩, h.1.two⟩⟩

theorem within_com : (within M R).com = M.com := rfl

theorem step_within {a : Letter I E} : (within M R).Step p a q ↔ M.Step p a q :=
  ⟨fun h => ⟨h.start, h.stop, h.rest⟩, fun h => ⟨h.start, h.stop, h.rest⟩⟩

theorem play_of_within (h : (within M R).Play p w q) : M.Play p w q := by
  induction h with
  | stop h => exact .stop (within_legal.1 h).1
  | move h k _ ih => exact .move (within_legal.1 h).1 (step_within.1 k) ih

/-- Exchanges keep a play in its region. -/
theorem swap_within (h : Swap (free M.com) u v) (k : (within M R).Play p u q) :
    (within M R).Play p v q := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  exact (Machine.Play.swap (M := within M R) h k).1

/-- Unwinding keeps a play in its region. -/
theorem unwind_within [DecidableEq I] [DecidableEq E] [D : DecidableRel M.com]
    (k : (within M R).Play p u q) : (within M R).Play p (unwind M.com u) q :=
  haveI : DecidableRel (within M R).com := D
  (Machine.Play.unwind k).1

/-- **Three regions.** A region prescribes a set of places for each part. Let a closed play consist
of three pieces, the first inside the first region, the second inside the second and the third
inside the third. If the play can be shrunk to waiting, then some legal pose lies in all three
regions. -/
theorem three_regions (hu : (within M R1).Play p u q) (hv : (within M R2).Play q v r)
    (hw : (within M R3).Play r w p) (h : M.Deform p (u ++ v ++ w) []) :
    ∃ m, M.Legal m ∧ (∀ i, R1 i (m i)) ∧ (∀ i, R2 i (m i)) ∧ ∀ i, R3 i (m i) := by
  haveI : DecidableEq I := fun _ _ => Classical.propDecidable _
  haveI : DecidableEq E := fun _ _ => Classical.propDecidable _
  haveI : DecidableRel M.com := fun _ _ => Classical.propDecidable _
  have J := com_indep M
  have hu' : (within M R1).Play p (unwind M.com u) q := unwind_within hu
  have hv' : (within M R2).Play q (unwind M.com v) r := unwind_within hv
  have hw' : (within M R3).Play p (unwind M.com (back w)) r := unwind_within hw.back
  obtain ⟨a, b, c, h1, h2, h3⟩ := meet J (unwind_tight J v) (unwind_tight J u)
  have k1 : (within M R1).Play p (a ++ c) q := swap_within h1 hu'
  have k2 : (within M R2).Play q (back c ++ b) r := swap_within h2 hv'
  have s0 : Same M.com (u ++ v ++ w) [] := h.same (within_legal.1 hu.first).1
  have s1 : Same M.com (u ++ v) (back w) := by
    have t1 : Same M.com ((u ++ v ++ w) ++ back w) (u ++ v) := by
      have := (same_back (com := M.com) w).append_left (u ++ v)
      rwa [← List.append_assoc, List.append_nil] at this
    exact t1.symm.trans (s0.append_right (back w))
  have s2 : Same M.com (u ++ v) (a ++ b) := by
    have t1 : Same M.com (u ++ v) (a ++ c ++ v) :=
      ((unwind_same J u).trans h1.same).append_right v
    have t2 : Same M.com (a ++ c ++ v) (a ++ c ++ (back c ++ b)) :=
      ((unwind_same J v).trans h2.same).append_left (a ++ c)
    have t3 : Same M.com (a ++ c ++ (back c ++ b)) (a ++ b) := by
      have := ((same_back (com := M.com) c).append_right b).append_left a
      simpa [List.append_assoc] using this
    exact t1.trans (t2.trans t3)
  have s3 : Swap (free M.com) (unwind M.com (back w)) (a ++ b) := by
    have := unwind_congr J (s1.symm.trans s2)
    rwa [Tight.unwind h3] at this
  have k3 : (within M R3).Play p (a ++ b) r := swap_within s3 hw'
  obtain ⟨m1, a1, c1⟩ := k1.split
  obtain ⟨m2, c2, b2⟩ := k2.split
  obtain ⟨m3, a3, b3⟩ := k3.split
  have e3 : m1 = m3 := (play_of_within a1).unique (play_of_within a3)
  have e2 : m1 = m2 := (play_of_within c1).back.unique (play_of_within c2)
  subst e3
  subst e2
  exact ⟨m1, (within_legal.1 a1.last).1, (within_legal.1 a1.last).2, (within_legal.1 c2.last).2,
    (within_legal.1 a3.last).2⟩

end Regions

end IdleLoop
