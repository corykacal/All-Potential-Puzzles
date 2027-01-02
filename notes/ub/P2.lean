-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ## Whole steps are plays -/

theorem closed_inj {b : Part n → Place}
    (h : grid (closed a) = grid (closed b)) : a = b := by
  have := congrArg back h
  exact funext fun p => congrFun this (.part p)

/-- One whole step of the loose pieces is a slide of the parts. -/
theorem step_slide {h : Piece n → Axis → Int} (s : Step Loose (grid (closed a)) h) :
    ∃ b, h = grid (closed b) ∧ Slide a b := by
  obtain ⟨S, axis, e, unit, _, only, go, rest⟩ := s
  refine ⟨fun p => back h (.part p), ?_, ?_⟩
  · funext q i
    have held : ¬ Loose q → h q i = grid (closed a) q i := fun no =>
      rest q i fun s => (no (only q s)).elim
    cases q with
    | part p => cases i <;> rfl
    | _ =>
      rw [held fun l => l]
      cases i <;> rfl
  · have stay : ∀ p, ¬ S (.part p) → back h (.part p) = a p := by
      intro p no
      simp only [back, rest (.part p) _ fun s => (no s).elim, grid, closed]
    cases axis with
    | x =>
      refine ⟨e, 0, 0, by omega, fun p => ?_⟩
      by_cases s : S (.part p)
      · refine .inr ?_
        simp only [back, go _ s, rest (.part p) .y fun _ => nofun, rest (.part p) .z fun _ => nofun,
          grid, closed, Int.add_zero]
      · exact .inl (stay p s)
    | y =>
      refine ⟨0, e, 0, by omega, fun p => ?_⟩
      by_cases s : S (.part p)
      · refine .inr ?_
        simp only [back, go _ s, rest (.part p) .x fun _ => nofun, rest (.part p) .z fun _ => nofun,
          grid, closed, Int.add_zero]
      · exact .inl (stay p s)
    | z =>
      refine ⟨0, 0, e, by omega, fun p => ?_⟩
      by_cases s : S (.part p)
      · refine .inr ?_
        simp only [back, go _ s, rest (.part p) .x fun _ => nofun, rest (.part p) .y fun _ => nofun,
          grid, closed, Int.add_zero]
      · exact .inl (stay p s)

/-- A slide of the parts is one whole step of the loose pieces, if anything moves. -/
theorem slide_step {b : Part n → Place} (s : Slide a b) :
    b = a ∨ Step Loose (grid (closed a)) (grid (closed b)) := by
  obtain ⟨dx, dy, dz, unit, move⟩ := s
  by_cases same : ∀ p, b p = a p
  · exact .inl (funext same)
  obtain ⟨p₀, moved⟩ := Classical.not_forall.1 same
  let S : Piece n → Prop := fun q => match q with
    | .part p => b p ≠ a p
    | _ => False
  have only : ∀ q, S q → Loose q := by
    intro q s
    cases q with
    | part p => exact trivial
    | _ => exact s.elim
  have go : ∀ p, b p ≠ a p → b p = ⟨(a p).x + dx, (a p).y + dy, (a p).z + dz⟩ := fun p no =>
    (move p).resolve_left no
  have still : ∀ q i, ¬ S q → grid (closed b) q i = grid (closed a) q i := by
    intro q i no
    cases q with
    | part p =>
      have e : b p = a p := Classical.byContradiction no
      cases i <;> simp only [grid, closed, e]
    | _ => cases i <;> rfl
  right
  by_cases hx : dx = 0
  · by_cases hy : dy = 0
    · refine ⟨S, .z, dz, by omega, ⟨.part p₀, moved⟩, only, ?_, ?_⟩
      · intro q s
        cases q with
        | part p => simp only [grid, closed, go p s]
        | _ => exact s.elim
      · intro q i h
        by_cases s : S q
        · cases q with
          | part p =>
            cases i with
            | z => exact (h s rfl).elim
            | _ => simp only [grid, closed, go p s, hx, hy, Int.add_zero]
          | _ => exact s.elim
        · exact still q i s
    · refine ⟨S, .y, dy, by omega, ⟨.part p₀, moved⟩, only, ?_, ?_⟩
      · intro q s
        cases q with
        | part p => simp only [grid, closed, go p s]
        | _ => exact s.elim
      · intro q i h
        have hz : dz = 0 := by omega
        by_cases s : S q
        · cases q with
          | part p =>
            cases i with
            | y => exact (h s rfl).elim
            | _ => simp only [grid, closed, go p s, hx, hz, Int.add_zero]
          | _ => exact s.elim
        · exact still q i s
  · refine ⟨S, .x, dx, by omega, ⟨.part p₀, moved⟩, only, ?_, ?_⟩
    · intro q s
      cases q with
      | part p => simp only [grid, closed, go p s]
      | _ => exact s.elim
    · intro q i h
      have hy : dy = 0 := by omega
      have hz : dz = 0 := by omega
      by_cases s : S q
      · cases q with
        | part p =>
          cases i with
          | x => exact (h s rfl).elim
          | _ => simp only [grid, closed, go p s, hy, hz, Int.add_zero]
        | _ => exact s.elim
      · exact still q i s

/-- The whole walks of the loose pieces in the closed box are exactly the plays. -/
theorem walk_iff_play
    (inner : ∀ x y z, room x y z → x.natAbs < N ∧ y.natAbs < N ∧ z.natAbs < N)
    (l : Legal room shape a) {b : Part n → Place} :
    (∃ k, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k
      (grid (closed b))) ↔ ∃ k, Play room shape a k b := by
  constructor
  · rintro ⟨k, w⟩
    have all : ∀ k h, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k h →
        ∃ c, h = grid (closed c) ∧ ∃ j, Play room shape a j c := by
      intro k h w
      induction w with
      | stay _ => exact ⟨a, rfl, 0, .stay l⟩
      | step _ s ok ih =>
        obtain ⟨c, rfl, j, play⟩ := ih
        obtain ⟨d, rfl, slide⟩ := step_slide s
        have lc : Legal room shape c := by cases play <;> assumption
        have ld : Legal room shape d := by
          refine legal_of_clear (legal_grid.1 ok) fun p x y z hp => ?_
          have b := inner _ _ _ (lc.1 p x y z hp)
          obtain ⟨dx, dy, dz, unit, move⟩ := slide
          rcases move p with e | e <;> rw [e]
          · omega
          · show (x + ((c p).x + dx)).natAbs ≤ N ∧ (y + ((c p).y + dy)).natAbs ≤ N ∧
              (z + ((c p).z + dz)).natAbs ≤ N
            omega
        refine ⟨d, rfl, ?_⟩
        by_cases see : ∃ i, d (.plate i) ≠ c (.plate i)
        · exact ⟨j + 1, .visible play slide ld see⟩
        · exact ⟨j, .hidden play slide ld fun i =>
            Classical.byContradiction fun no => see ⟨i, no⟩⟩
    obtain ⟨c, e, j, play⟩ := all k _ w
    rw [closed_inj e]
    exact ⟨j, play⟩
  · rintro ⟨k, play⟩
    have next : ∀ {c d : Part n → Place}, (∃ k, Walk (solids (solid (kit N room shape)))
        (Step Loose) (grid (closed a)) k (grid (closed c))) → Slide c d → Legal room shape d →
        ∃ k, Walk (solids (solid (kit N room shape))) (Step Loose) (grid (closed a)) k
          (grid (closed d)) := by
      rintro c d ⟨k, w⟩ slide ok
      rcases slide_step slide with rfl | s
      · exact ⟨k, w⟩
      · exact ⟨k + 1, .step w s (legal_grid.2 (clear_closed ok))⟩
    induction play with
    | stay _ => exact ⟨0, .stay (legal_grid.2 (clear_closed l))⟩
    | hidden _ slide ok _ ih => exact next ih slide ok
    | visible _ slide ok _ ih => exact next ih slide ok
