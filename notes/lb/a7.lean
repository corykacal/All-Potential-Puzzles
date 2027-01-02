-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-- A plate fits into the old hollow in both places. -/
theorem plate_in {D : Plan} {k : Int} (hk : 0 ≤ k ∧ k < D.plates) {d : Place}
    (hd : d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0) {x y z : Int}
    (h : Covers (D.plate k) d x y z) : D.hollow x y z := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  refine .inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A cell of a part that is moved up by `t`. -/
theorem covers_up {s : Solid} {x y z t : Int} (h : s x y (z - t)) : Covers s (0, 0, t) x y z := by
  unfold Covers
  simp only [Int.sub_zero]
  exact h

section works

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))} {l b : V ⊕ H}

/-- **The chamber works, for every box of plates and rods.** Take any list of rules with at most three
pieces each, and any two different plates `l` and `b`. In the box with the chamber every arrangement
that fits has the pawl and the lifter in one of two places each. Without them it is an arrangement of
the old box. The pawl is down only while `l` is in and the lifter is down, and the lifter is up only
while `b` is in. There are no other conditions. -/
theorem chamber_works (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) (ne : l ≠ b) : ChamberWorks code N F l b := by
  have plate : ∀ k, 0 ≤ (code k : Int) ∧ (code k : Int) < (plan code N F).plates := fun k =>
    ⟨Int.ofNat_nonneg _, Int.ofNat_lt.2 (lt k)⟩
  have rod : ∀ r : Fin F.length, 0 ≤ (r.val : Int) ∧ (r.val : Int) < (plan code N F).rods := fun r =>
    ⟨Int.ofNat_nonneg _, Int.ofNat_lt.2 r.isLt⟩
  have ne' : (code l : Int) ≠ code b := fun h => ne (inj _ _ (Int.ofNat.inj h))
  constructor
  · intro a ok
    have hp := pawl_place (plate l) ne' (a (.inr .pawl)) fun x y z c =>
      ok.inside (.inr .pawl) x y z c
    have he := lifter_place (plate l).2 (a (.inr .lifter)) fun x y z c =>
      ok.inside (.inr .lifter) x y z c
    refine ⟨decide ((a (.inr .pawl)).2.2 = 1), decide ((a (.inr .lifter)).2.2 = 1), ?_⟩
    funext r
    rcases r with q | _ | _
    · rfl
    · exact Prod.ext hp.1 (Prod.ext hp.2.1 (bit_of hp.2.2))
    · exact Prod.ext he.1 (Prod.ext he.2.1 (bit_of he.2.2))
  · intro a p e
    constructor
    · intro ok
      have o : (build code N F).Fits a := by
        refine ⟨fun q x y z c => ?_, fun q r ne x y z c c' =>
          ok.apart (.inl q) (.inl r) (fun h => ne (Sum.inl.inj h)) x y z c c'⟩
        cases q with
        | inl k =>
          exact plate_in (plate k) (plate_new (plate k) (a (.inl k)) fun x y z c =>
            ok.inside (.inl (.inl k)) x y z c) c
        | inr r =>
          exact rod_new (plate l) (plate b) (rod r) (a (.inr r)) (fun x y z c =>
            ok.inside (.inl (.inr r)) x y z c) x y z c
      obtain ⟨s, w, ea, -⟩ := (fits_iff inj lt small a).1 o
      have at_plate : ∀ k, a (.inl k) = (0, bit (s k), 0) := fun k => by rw [ea]; rfl
      have out : ∀ k, ¬ In a (.inl k) → a (.inl k) = (0, 0, 0) := by
        intro k no
        rw [at_plate]
        cases hs : s k with
        | false => rfl
        | true =>
          refine absurd ?_ no
          show (a (.inl k)).2.1 = 1
          rw [at_plate, hs]
          rfl
      have full : ∀ k (z : Int), -1 ≤ z → z ≤ 3 + (plan code N F).plates - code k →
          ¬ In a (.inl k) → Covers ((build code N F).shape (.inl k)) (a (.inl k))
            (8 * (plan code N F).rods) (3 * code k + 1) z := by
        intro k z z0 z1 no
        rw [out k no]
        refine covers_up ?_
        rw [Int.sub_zero]
        exact plate_edge (D := plan code N F) (plate k).1 (.inr (.inr rfl)) z0 z1
      have pk := plate l
      have pb := plate b
      refine ⟨o, fun hp => ⟨Classical.byContradiction fun no => ?_, ?_⟩, fun he =>
        Classical.byContradiction fun no => ?_⟩
      · refine ok.apart (.inr .pawl) (.inl (.inl l)) (by simp) _ _ _ ?_
          (full l (3 + (plan code N F).plates - code l) (by omega) (Int.le_refl _) no)
        subst hp
        refine covers_up ?_
        rw [show bit false = 0 from rfl, Int.sub_zero]
        exact .inl ⟨rfl, rfl, by omega, by omega⟩
      · cases e with
        | false => rfl
        | true =>
          exfalso
          refine ok.apart (.inr .pawl) (.inr .lifter) (fun h => by cases h) (8 * (plan code N F).rods + 2)
            (3 * code b + 1) ((plan code N F).plates + 6) ?_ ?_
          · subst hp
            refine covers_up ?_
            rw [show bit false = 0 from rfl, Int.sub_zero]
            refine .inr (.inr ⟨rfl, ?_, rfl⟩)
            unfold Between
            omega
          · refine covers_up ?_
            rw [show bit true = 1 from rfl]
            exact .inr (.inr ⟨rfl, rfl, by omega, by omega⟩)
      · subst he
        refine ok.apart (.inr .lifter) (.inl (.inl b)) (by simp) _ _ _ ?_
          (full b (-1) (Int.le_refl _) (by omega) no)
        refine covers_up ?_
        rw [show bit true = 1 from rfl]
        exact .inl ⟨rfl, rfl, by omega, by omega⟩
    · rintro ⟨o, hp, he⟩
      obtain ⟨s, w, ea, -⟩ := (fits_iff inj lt small a).1 o
      have sl : ∀ k, In a (.inl k) → s k = false → False := by
        intro k h hs
        have : (a (.inl k)).2.1 = 1 := h
        rw [ea] at this
        have : bit (s k) = 1 := this
        rw [hs] at this
        exact absurd this (by decide)
      have pawl_old : ∀ q x y z, Covers (pawlShape (plan code N F) (code l) (code b)) (0, 0, bit p)
          x y z → Covers ((build code N F).shape q) (a q) x y z → False := by
        intro q x y z c c'
        rw [ea] at c'
        cases q with
        | inl k =>
          obtain ⟨e1, e2, e3⟩ := pawl_plate (plate k).1 p (s k) c c'
          have : k = l := inj _ _ (Int.ofNat.inj e1)
          exact sl l (hp e2).1 (this ▸ e3)
        | inr r => exact pawl_rod (rod r).2 p (w r).1 (w r).2 c c'
      have lifter_old : ∀ q x y z, Covers (lifterShape (plan code N F) (code b)) (0, 0, bit e)
          x y z → Covers ((build code N F).shape q) (a q) x y z → False := by
        intro q x y z c c'
        rw [ea] at c'
        cases q with
        | inl k =>
          obtain ⟨e1, e2, e3⟩ := lifter_plate e (s k) c c'
          have : k = b := inj _ _ (Int.ofNat.inj e1)
          exact sl b (he e2) (this ▸ e3)
        | inr r => exact lifter_rod (rod r).2 e (w r).1 (w r).2 c c'
      have both : ∀ x y z, Covers (pawlShape (plan code N F) (code l) (code b)) (0, 0, bit p) x y z →
          Covers (lifterShape (plan code N F) (code b)) (0, 0, bit e) x y z → False := by
        intro x y z c c'
        obtain ⟨e1, e2⟩ := pawl_lifter ne' (plate l).2 p e c c'
        exact Bool.noConfusion ((hp e1).2.symm.trans e2)
      constructor
      · intro r x y z c
        rcases r with q | _ | _
        · exact .inl (o.inside q x y z c)
        · exact pawl_in (plate l) p c
        · exact lifter_in (plate b) e c
      · intro r r' ne x y z c c'
        rcases r with q | _ | _ <;> rcases r' with q' | _ | _
        · exact o.apart q q' (fun h => ne (congrArg _ h)) x y z c c'
        · exact pawl_old q x y z c' c
        · exact lifter_old q x y z c' c
        · exact pawl_old q' x y z c c'
        · exact absurd rfl ne
        · exact both x y z c c'
        · exact lifter_old q' x y z c c'
        · exact both x y z c' c
        · exact absurd rfl ne

end works
