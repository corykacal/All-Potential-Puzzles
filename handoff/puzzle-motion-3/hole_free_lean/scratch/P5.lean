-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-- The poses of a row can be pushed to its left end: first back from `x = 1`, then down to the
line `z = 3j`, then along this line. -/
theorem row_simple {j : Nat} (hj : j < n) :
    Simple (table (card n mark)) (Over (table (card n mark)) place (false, j)) := by
  have read : ∀ {p}, Over (table (card n mark)) place (false, j) p →
      Good n mark p ∧ p .x ≠ 2 ∧ p .z / 3 = j := by
    rintro p ⟨o, e⟩
    have g := card_legal.1 o
    by_cases c : p .x = 2
    · rw [place_column c] at e; exact Bool.noConfusion (congrArg Prod.fst e)
    · rw [place_row c] at e; exact ⟨g, c, congrArg Prod.snd e⟩
  have back : ∀ {p}, Good n mark p → p .x ≠ 2 → p .z / 3 = j →
      Over (table (card n mark)) place (false, j) p := fun {p} g c e =>
    ⟨card_legal.2 g, by rw [place_row c, e]⟩
  let rank : (Bar → Nat) → Nat := fun p =>
    if p .x = 1 then 3 * n + 2 else if p .z % 3 = 1 then 3 * n + 1 else p .y
  let f : (Bar → Nat) → Bar → Nat := fun p =>
    if p .x = 1 then put .x (p .x - 1) p else if p .z % 3 = 1 then put .z (p .z - 1) p
    else put .y (p .y - 1) p
  have r1 : ∀ {p}, p .x = 1 → rank p = 3 * n + 2 ∧ f p = put .x (p .x - 1) p := fun h =>
    ⟨if_pos h, if_pos h⟩
  have r2 : ∀ {p}, p .x ≠ 1 → p .z % 3 = 1 → rank p = 3 * n + 1 ∧ f p = put .z (p .z - 1) p :=
    fun h h' => ⟨(if_neg h).trans (if_pos h'), (if_neg h).trans (if_pos h')⟩
  have r3 : ∀ {p}, p .x ≠ 1 → p .z % 3 ≠ 1 → rank p = p .y ∧ f p = put .y (p .y - 1) p :=
    fun h h' => ⟨(if_neg h).trans (if_neg h'), (if_neg h).trans (if_neg h')⟩
  refine simple_of_rank (t := at3 0 0 (3 * j)) rank f (3 * n + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p o
    have g := (read o).1.low
    by_cases h : p .x = 1
    · rw [(r1 h).1]; exact Nat.le_refl _
    · by_cases h' : p .z % 3 = 1
      · rw [(r2 h h').1]; omega
      · rw [(r3 h h').1]; omega
  · refine back ⟨⟨by show 0 ≤ 2; omega, by show 0 ≤ 3 * n - 2; omega,
      by show 3 * j ≤ 3 * n - 2; omega⟩, .inl rfl, .inr (.inr ⟨rfl, by show 3 * j % 3 = 0; omega⟩),
      fun h _ => absurd h (by show ¬ 0 % 3 = 1; decide)⟩ (by show ¬ (0 : Nat) = 2; decide)
      (by show 3 * j / 3 = j; omega)
  · exact (r3 (p := at3 0 0 (3 * j)) (by show ¬ (0 : Nat) = 1; decide)
      (by show ¬ 3 * j % 3 = 1; omega)).1
  · intro p o e
    obtain ⟨g, c, z⟩ := read o
    have l := g.low.1
    have w := g.row c
    by_cases h : p .x = 1
    · rw [(r1 h).1] at e; omega
    · by_cases h' : p .z % 3 = 1
      · rw [(r2 h h').1] at e; omega
      · rw [(r3 h h').1] at e
        exact bar_ext (by show p .x = 0; omega) e (by show p .z = 3 * j; omega)
  · intro p o e
    obtain ⟨g, c, z⟩ := read o
    have l := g.low
    have w := g.row c
    by_cases h : p .x = 1
    · obtain ⟨y1, z1⟩ := g.middle h
      have m := lower .x p (by omega)
      obtain ⟨-, a1, a2, a3⟩ | ⟨e, _⟩ | ⟨e, _⟩ := slide_cases m
      · rw [(r1 h).1, (r1 h).2]
        have x0 : put .x (p .x - 1) p .x = 0 := by rw [put_same]; omega
        have o' := back (p := put .x (p .x - 1) p)
          ⟨by rw [a2, a3, x0]; omega, .inl x0, .inr (.inl (by rw [a3]; exact z1)),
            by rw [a2, a3]; exact g.yz⟩ (by omega) (by rw [a3]; exact z)
        refine ⟨o', ?_, _, m⟩
        rw [(r2 (by omega) (by rw [a3]; exact z1)).1]; omega
      · cases e
      · cases e
    · by_cases h' : p .z % 3 = 1
      · have m := lower .z p (by omega)
        obtain ⟨e, _⟩ | ⟨e, _⟩ | ⟨-, a1, a2, a3⟩ := slide_cases m
        · cases e
        · cases e
        · rw [(r2 h h').1, (r2 h h').2]
          have z0 : put .z (p .z - 1) p .z = p .z - 1 := put_same _ _ _
          have o' := back (p := put .z (p .z - 1) p)
            ⟨by rw [a1, a2, z0]; omega, .inl (by omega), .inr (.inr ⟨by omega, by omega⟩),
              fun _ k => by omega⟩ (by omega) (by omega)
          refine ⟨o', ?_, _, m⟩
          rw [(r3 (by omega) (by omega)).1, a2]; omega
      · rw [(r3 h h').1] at e
        have m := lower .y p e
        obtain ⟨e, _⟩ | ⟨-, a1, a2, a3⟩ | ⟨e, _⟩ := slide_cases m
        · cases e
        · rw [(r3 h h').1, (r3 h h').2]
          have y0 : put .y (p .y - 1) p .y = p .y - 1 := put_same _ _ _
          have o' := back (p := put .y (p .y - 1) p)
            ⟨by rw [a1, a3, y0]; omega, .inl (by omega), .inr (.inr ⟨by omega, by omega⟩),
              fun _ k => by omega⟩ (by omega) (by omega)
          refine ⟨o', ?_, _, m⟩
          rw [(r3 (by omega) (by omega)).1, y0]; omega
        · cases e
  · rintro p q o o' ⟨b, m⟩ lt
    obtain ⟨g, c, z⟩ := read o
    obtain ⟨g', c', z'⟩ := read o'
    have l := g.low; have l' := g'.low
    have w := g.row c; have w' := g'.row c'
    by_cases h : p .x = 1
    · by_cases hb : b = .x
      · subst hb
        rw [(r1 h).2]
        have : q .x = 0 := by have := m.one; omega
        exact bar_ext (by rw [put_same]; omega) (by rw [put_other (by decide)]; exact (m.rest .y (by decide)).symm)
          (by rw [put_other (by decide)]; exact (m.rest .z (by decide)).symm)
      · exact (alone g g' m hb h).elim
    · by_cases h' : p .z % 3 = 1
      · rw [(r2 h h').1] at lt
        rw [(r2 h h').2]
        have q1 : q .x ≠ 1 := fun k => by rw [(r1 k).1] at lt; omega
        have q2 : q .z % 3 ≠ 1 := fun k => by rw [(r2 q1 k).1] at lt; omega
        obtain ⟨-, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ := slide_cases m
        · omega
        · omega
        · exact bar_ext (by rw [put_other (by decide)]; exact a1.symm)
            (by rw [put_other (by decide)]; exact a2.symm) (by rw [put_same]; omega)
      · rw [(r3 h h').1] at lt
        rw [(r3 h h').2]
        have q1 : q .x ≠ 1 := fun k => by rw [(r1 k).1] at lt; omega
        have q2 : q .z % 3 ≠ 1 := fun k => by rw [(r2 q1 k).1] at lt; omega
        rw [(r3 q1 q2).1] at lt
        obtain ⟨-, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩ := slide_cases m
        · omega
        · exact bar_ext (by rw [put_other (by decide)]; exact a1.symm) (by rw [put_same]; omega)
            (by rw [put_other (by decide)]; exact a3.symm)
        · omega
  · rintro p q o o' ⟨b, m⟩ eq
    obtain ⟨g, c, z⟩ := read o
    obtain ⟨g', c', z'⟩ := read o'
    have l := g.low; have l' := g'.low
    have w := g.row c; have w' := g'.row c'
    by_cases h : p .x = 1
    · rw [(r1 h).1] at eq
      have q1 : q .x = 1 := Classical.byContradiction fun k => by
        by_cases k' : q .z % 3 = 1
        · rw [(r2 k k').1] at eq; omega
        · rw [(r3 k k').1] at eq; omega
      by_cases hb : b = .x
      · subst hb; have := m.one; omega
      · exact (alone g g' m hb h).elim
    · by_cases h' : p .z % 3 = 1
      · rw [(r2 h h').1] at eq
        have q1 : q .x ≠ 1 := fun k => by rw [(r1 k).1] at eq; omega
        have q2 : q .z % 3 = 1 := Classical.byContradiction fun k => by
          rw [(r3 q1 k).1] at eq; omega
        rw [(r2 h h').2, (r2 q1 q2).2]
        obtain ⟨-, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩ := slide_cases m
        · omega
        · refine ⟨.y, .z, by decide, m, lower .z q (by omega), lower .z p (by omega), ?_⟩
          rw [a3]
          exact slide_put _ m (by decide)
        · omega
      · rw [(r3 h h').1] at eq
        have q1 : q .x ≠ 1 := fun k => by rw [(r1 k).1] at eq; omega
        have q2 : q .z % 3 ≠ 1 := fun k => by rw [(r2 q1 k).1] at eq; omega
        rw [(r3 q1 q2).1] at eq
        obtain ⟨-, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩ := slide_cases m
        · omega
        · omega
        · omega
