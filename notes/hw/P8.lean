-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-- Every run of the box is a tour of the pieces. -/
theorem run_tour {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))}
    (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {a b : (V ⊕ H) ⊕ Fin F.length → Place}
    {L : List ((V ⊕ H) ⊕ Fin F.length)} (run : Run (build code N F) a L b) :
    ∀ s w, a = place s w → ∃ t v, b = place t v ∧ Seated F t v ∧ Tour F s (moves L) t := by
  induction run with
  | @stay a fits =>
    intro s w e
    obtain ⟨t, v, e', ok⟩ := (fits_iff inj lt small a).1 fits
    have same := place_pieces (e.symm.trans e')
    rw [same]
    exact ⟨t, v, e', ok, .stay (seated_meets ok)⟩
  | @push a b c p L fits slide run ih =>
    intro s w e
    obtain ⟨s', w', e0, ok⟩ := (fits_iff inj lt small a).1 fits
    have same := place_pieces (e.symm.trans e0)
    have legal : Meets F s := same ▸ seated_meets ok
    obtain ⟨t, v, e', _⟩ := (fits_iff inj lt small b).1 run.start
    obtain ⟨u, x, e'', ok', tour⟩ := ih t v e'
    rw [e, e'] at slide
    refine ⟨u, x, e'', ok', ?_⟩
    rcases one_push slide with ⟨i, rfl, change, rest, _⟩ | ⟨q, rfl, same, _, _⟩
    · exact .move legal change rest tour
    · rw [same] at tour
      exact tour

/-- **Two pushes for a rule are needed.** The same pieces and rules. The goal is one move away, and
every piece is in `d` rules. Every solution takes at least `2 * d + 1` pushes, whatever its moves
are. This is the bound of `few_pushes_each`. -/
theorem two_needed (d : Nat) {L : List ((Fin 3 ⊕ Empty) ⊕ Fin (copies d).length)}
    {v : Fin (copies d).length → Bool × Bool}
    (run : Run (build code3 3 (copies d)) (place (posn 0) fun _ => (false, true)) L
      (place (posn 1) v)) : 2 * d + 1 ≤ L.length := by
  have moved : 1 ≤ (moves L).length := by
    obtain ⟨t, x, e, _, tour⟩ := run_tour code3_inj code3_lt copies_small run _ _ rfl
    have same := place_pieces e
    rw [← same] at tour
    cases m : moves L with
    | nil =>
      rw [m] at tour
      generalize hs : posn 0 = s at tour
      generalize ht : posn 1 = t' at tour
      cases tour with
      | stay _ =>
        have := congrFun (hs.trans ht.symm) (.inl 2)
        exact absurd this (by decide)
    | cons i l => exact Nat.succ_le_succ (Nat.zero_le _)
  have e : d * 2 = sum (copies d).length fun _ => 2 := by rw [sum_same, copies_length]
  have hidden : d * 2 ≤ rods L := by
    rw [e, rods_sum]
    refine sum_le fun r => ?_
    let far : Bool × Bool → Nat := fun w => (if w.1 then 0 else 1) + if w.2 then 1 else 0
    have one : ∀ w v, Hop w v → far w ≤ far v + 1 := by
      have all : ∀ a b c d : Bool, ((c ≠ a ∧ d = b) ∨ (c = a ∧ d ≠ b)) →
          ((if a then 0 else 1) + if b then 1 else 0) ≤
            ((if c then 0 else 1) + if d then 1 else 0) + 1 := by decide
      exact fun w v h => all w.1 w.2 v.1 v.2 h
    obtain ⟨t, x, e, ok, h⟩ := far_rod code3_inj code3_lt copies_small one run r _ _ rfl
    have at_goal : far (x r) = 0 := by
      have g := ok r
      rw [← place_pieces e] at g
      have g : Allowed ((copies d).get r) (posn 1) (x r) := g
      rw [copies_get, posn_allowed] at g
      have all : ∀ a b : Bool, open3 1 (a, b) = true →
          ((if a then 0 else 1) + if b then 1 else 0) = 0 := by decide
      exact all (x r).1 (x r).2 g
    have z : far (false, true) = 2 := rfl
    rw [at_goal, z] at h
    omega
  rw [length_moves]
  omega
