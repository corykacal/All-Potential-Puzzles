-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### The general step: a list of short rules that keeps the loops gives a box that keeps them -/

open Classical in
/-- The rules that do not name one piece in both positions. The others always hold, so they can be
left out. -/
noncomputable def trim (F : List (Rule I)) : List (Rule I) := F.filter fun c => decide (Sharp c)

theorem trim_mem {F : List (Rule I)} {c : Rule I} : c ∈ trim F ↔ c ∈ F ∧ Sharp c := by
  unfold trim
  rw [List.mem_filter, decide_eq_true_iff]

theorem trim_length (F : List (Rule I)) : (trim F).length ≤ F.length := List.length_filter_le _ _

theorem trim_meets (F : List (Rule I)) : Meets (trim F) = Meets F := by
  funext s
  apply propext
  constructor
  · intro h c hc
    by_cases sharp : Sharp c
    · exact h c (trim_mem.2 ⟨hc, sharp⟩)
    · have : ∃ i, (i, true) ∈ c ∧ (i, false) ∈ c := Classical.byContradiction fun no =>
        sharp fun i a b => no ⟨i, a, b⟩
      obtain ⟨i, a, b⟩ := this
      cases e : s i
      · exact ⟨_, b, e⟩
      · exact ⟨_, a, e⟩
  · exact fun h c hc => h c (trim_mem.1 hc).1

theorem shown_enc [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] {F : List (Rule (V ⊕ H))} :
    ∀ (l : List ((PlatesOnRods.box F).Part → Place)) (a : (PlatesOnRods.box F).Part → Place),
      LoopsKept.seen (fun v => Sum.inl (Sum.inl v)) (enc (F := F) a) (l.map enc) =
        shown (PlatesOnRods.box F) a l
  | [], _ => rfl
  | b :: l, a => by
    have ih := shown_enc l b
    have ea := look_enc (F := F) a
    have eb := look_enc (F := F) b
    show LoopsKept.seen _ (enc a) (enc b :: l.map enc) = _
    unfold shown
    by_cases h : (PlatesOnRods.box F).look b = (PlatesOnRods.box F).look a
    · rw [if_pos h, LoopsKept.seen_same (by rw [ea, eb]; exact h), ih]
    · rw [if_neg h, LoopsKept.seen_new (by rw [ea, eb]; exact h), ih, eb]

/-- **Solid blocks keep the loops.** Let the rules `F` name at most three pieces each, some of them
hidden, and let the machine with these rules have the same solutions and the same loops as the
puzzle `R`. Then the box of plates and rods for these rules is the puzzle `R` with its exact rules,
solutions and loops. -/
theorem rules_keep [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] {F : List (Rule (V ⊕ H))}
    (small : ∀ c, c ∈ F → c.length ≤ 3) {R : (V → Bool) → Prop}
    (A : LoopsKept.SameLoops Sum.inl R (Meets F)) : Keeps (PlatesOnRods.box (trim F)) R := by
  have small' : ∀ c, c ∈ trim F → c.length ≤ 3 := fun c hc => small c (trim_mem.1 hc).1
  have sharp : ∀ c, c ∈ trim F → Sharp c := fun c hc => (trim_mem.1 hc).2
  rw [← trim_meets F] at A
  revert A small' sharp
  generalize trim F = E
  intro A small' sharp
  by_cases ne : ∀ r : Fin E.length, E.get r ≠ []
  · -- every rule has a choice
    have rods := LoopsKept.rods_keep_loops (lits E ne) fun r k k' e => by
      have a := lit_mem (E.get r) (ne r) k
      have b := lit_mem (E.get r) (ne r) k'
      have s := sharp _ (List.get_mem E r.val r.isLt)
      have e : (lit (E.get r) (ne r) k).1 = (lit (E.get r) (ne r) k').1 := e
      show (lit (E.get r) (ne r) k).2 = (lit (E.get r) (ne r) k').2
      revert a b e
      generalize lit (E.get r) (ne r) k = x
      generalize lit (E.get r) (ne r) k' = y
      obtain ⟨i, p⟩ := x
      obtain ⟨j, q⟩ := y
      intro a b e
      have e : i = j := e
      subst e
      cases p <;> cases q
      · rfl
      · exact (s i b a).elim
      · exact (s i a b).elim
      · rfl
    have puzzle : (fun x => ∀ r, ∃ k, x (lits E ne r k).1 = (lits E ne r k).2) = Meets E := by
      funext x
      apply propext
      constructor
      · intro h c hc
        obtain ⟨r, hr⟩ := List.get_of_mem hc
        rw [← hr]
        exact (holds_lit (ne r) (small' _ (List.get_mem E r.val r.isLt)) x).1 (h r)
      · exact fun h r => (holds_lit (ne r) (small' _ (List.get_mem E r.val r.isLt)) x).2
          (h _ (List.get_mem E r.val r.isLt))
    rw [puzzle] at rods
    have B := A.comp rods
    have good := fun {a} => @fits_enc V H _ _ E small' sharp ne a
    refine ⟨fun a h => B.fit _ (good h), fun x h => ?_, fun w => ?_, fun {a b w} ha hb h => ?_,
      fun {a b l m} h k => ?_⟩
    · obtain ⟨s, hs, e⟩ := B.fill x h
      refine ⟨dec s, (fits_dec small' sharp ne s).2 hs, ?_⟩
      rw [← look_enc, enc_dec]
      exact e
    · rw [← shown_enc]
      exact B.play (walk_enc small' sharp ne w)
    · obtain ⟨l, hl, e⟩ := B.lift (good ha) (good hb) h
      have k := walk_dec small' sharp ne hl
      rw [dec_enc small' ha, dec_enc small' hb] at k
      refine ⟨_, k, ?_⟩
      rw [← shown_enc, forth_map]
      exact e
    · rw [← shown_enc, ← shown_enc]
      refine Iff.trans ?_ (B.loops (walk_enc small' sharp ne h) (walk_enc small' sharp ne k))
      refine ⟨deform_enc small' sharp ne, fun d => ?_⟩
      have d := deform_dec small' sharp ne d (good h.first)
      rw [dec_enc small' h.first, back_map small' h, back_map small' k] at d
      exact d
  · -- a rule without a choice can never be met, so there is nothing to show
    have empty : ∀ s, ¬ Meets E s := by
      intro s h
      refine ne fun r e => ?_
      obtain ⟨l, hl, -⟩ := h _ (List.get_mem E r.val r.isLt)
      have e : E.get ⟨r.val, r.isLt⟩ = [] := e
      rw [e] at hl
      exact absurd hl (List.not_mem_nil _)
    have none : ∀ a, ¬ (PlatesOnRods.box E).Fits a := by
      intro a h
      obtain ⟨s, w, -, ok⟩ :=
        (PlatesOnRods.fits_iff PlatesOnRods.number_inj PlatesOnRods.number_lt small' a).1 h
      exact empty s (PlatesOnRods.seated_meets ok)
    refine ⟨fun a h => (none a h).elim, fun x h => ?_, fun w => (none _ w.first).elim,
      fun ha _ _ => (none _ ha).elim, fun h _ => (none _ h.first).elim⟩
    obtain ⟨s, hs, -⟩ := A.fill x h
    exact (empty s hs).elim
