-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## The numbers are reached -/

/-- Two places of a rod that are one cube apart differ in one of the two bits. -/
theorem near_hop {w v : Bool × Bool} (h : PlatesOnRods.Near (bit w.1, 0, bit w.2)
    (bit v.1, 0, bit v.2)) : Hop w v := by
  obtain ⟨a, b⟩ := w
  obtain ⟨c, d⟩ := v
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> simp [PlatesOnRods.Near, bit, Hop]

section Box

variable {code : V ⊕ H → Nat} {N : Nat} {F : List (Rule (V ⊕ H))}

/-- One push of the box is a move of one piece, or a hop of one rod. -/
theorem one_push {p : (V ⊕ H) ⊕ Fin F.length} {s t : V ⊕ H → Bool} {w v : Fin F.length → Bool × Bool}
    (h : Slide p (place s w) (place t v)) :
    (∃ i, p = .inl i ∧ t i ≠ s i ∧ (∀ j, j ≠ i → t j = s j) ∧ v = w) ∨
      ∃ q, p = .inr q ∧ t = s ∧ Hop (w q) (v q) ∧ ∀ r, r ≠ q → v r = w r := by
  have same : ∀ r, place t v (.inr r) = place s w (.inr r) → v r = w r := by
    intro r e
    have a := congrArg Prod.fst e
    have b := congrArg (fun d : Place => d.2.2) e
    exact Prod.ext (bit_inj a) (bit_inj b)
  cases p with
  | inl i =>
    obtain ⟨change, rest⟩ := slide_plate h
    exact .inl ⟨i, rfl, change, rest, funext fun r => same r (h.2 _ (fun e => by cases e))⟩
  | inr q =>
    exact .inr ⟨q, rfl, slide_rod h, near_hop h.1, fun r ne =>
      same r (h.2 _ fun e => ne (Sum.inr.inj e))⟩

/-- Whatever a person does, a rod is pushed at least as often as it has to go. `far` measures how far
a place is from the goal, and no hop brings the rod nearer by more than one. -/
theorem far_rod (inj : ∀ i j, code i = code j → i = j) (lt : ∀ i, code i < N)
    (small : ∀ c, c ∈ F → c.length ≤ 3) {far : Bool × Bool → Nat}
    (one : ∀ w v, Hop w v → far w ≤ far v + 1) {a b : (V ⊕ H) ⊕ Fin F.length → Place}
    {L : List ((V ⊕ H) ⊕ Fin F.length)} (run : Run (build code N F) a L b) (r : Fin F.length) :
    ∀ s w, a = place s w → ∃ t v, b = place t v ∧ Seated F t v ∧ far (w r) ≤ far (v r) + pushed r L := by
  induction run with
  | @stay a fits =>
    intro s w e
    obtain ⟨t, v, e', ok⟩ := (fits_iff inj lt small a).1 fits
    have same : v = w := by
      funext q
      have h := congrFun (e'.symm.trans e) (.inr q)
      exact Prod.ext (bit_inj (congrArg Prod.fst h)) (bit_inj (congrArg (fun d : Place => d.2.2) h))
    exact ⟨t, v, e', ok, by rw [same]; exact Nat.le_add_right _ _⟩
  | @push a b c p L _ slide run ih =>
    intro s w e
    obtain ⟨t, v, e', _⟩ := (fits_iff inj lt small b).1 run.start
    obtain ⟨u, x, e'', ok, h⟩ := ih t v e'
    refine ⟨u, x, e'', ok, ?_⟩
    rw [e, e'] at slide
    rcases one_push slide with ⟨i, rfl, _, _, same⟩ | ⟨q, rfl, _, hop, rest⟩
    · rw [← same]
      exact h
    · show far (w r) ≤ far (x r) + ((if q = r then 1 else 0) + pushed r L)
      by_cases g : q = r
      · have := one _ _ hop
        rw [if_pos g, ← g]
        rw [← g] at h
        omega
      · rw [if_neg g, ← rest r fun e => g e.symm]
        omega

end Box
