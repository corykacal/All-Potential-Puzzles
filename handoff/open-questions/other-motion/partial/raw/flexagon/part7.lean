-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-- A loop of `k` different positions. The walk `c` goes around it again and again. -/
structure Loop {P : Type} (Z : Puzzle P) (k : Nat) (c : Nat → P) : Prop where
  again : ∀ i, c (i + k) = c i
  different : ∀ i d, 0 < d → d < k → c (i + d) ≠ c i
  next : ∀ i, Z.move (c i) (c (i + 1))

theorem third {P : Type} {e x y p q r : P} (hp : p = x ∨ p = y) (hq : q = x ∨ q = y)
    (hr : r = e ∨ r = x ∨ r = y) (qp : q ≠ p) (rp : r ≠ p) (rq : r ≠ q) : r = e := by
  rcases hr with h | h | h
  · exact h
  · rcases hp with hp | hp
    · exact absurd (h.trans hp.symm) rp
    · rcases hq with hq | hq
      · exact absurd (h.trans hq.symm) rq
      · exact absurd (hq.trans hp.symm) qp
  · rcases hp with hp | hp
    · rcases hq with hq | hq
      · exact absurd (hq.trans hp.symm) qp
      · exact absurd (h.trans hq.symm) rq
    · exact absurd (h.trans hp.symm) rp

theorem loop_three {P : Type} {a : P} {l : List (Tri P)} (h : Grown a l) {k : Nat} {c : Nat → P}
    (big : 2 < k) (again : ∀ i, c (i + k) = c i)
    (different : ∀ i d, 0 < d → d < k → c (i + d) ≠ c i) :
    (∀ i, Joined l (c i) (c (i + 1))) → k = 3 := by
  induction h with
  | start =>
    intro next
    obtain ⟨_, _, m, _⟩ := next 0
    exact absurd m (List.not_mem_nil _)
  | @grow l e x y _ _ _ nx ny _ ih =>
    intro next
    -- the neighbors of a new corner are the other two corners
    have near : ∀ {p q}, p = x ∨ p = y → Joined ((e, x, y) :: l) p q ∨
        Joined ((e, x, y) :: l) q p → q = e ∨ q = x ∨ q = y := by
      intro p q hp h
      have h : ∃ T, T ∈ (e, x, y) :: l ∧ On p T ∧ On q T := by
        rcases h with ⟨_, T, m, o, o'⟩ | ⟨_, T, m, o, o'⟩
        · exact ⟨T, m, o, o'⟩
        · exact ⟨T, m, o', o⟩
      obtain ⟨T, m, o, o'⟩ := h
      rcases List.mem_cons.1 m with r | i
      · rw [r] at o'; exact o'
      · rcases hp with hp | hp
        · exact absurd (.inr ⟨T, i, hp ▸ o⟩) nx
        · exact absurd (.inr ⟨T, i, hp ▸ o⟩) ny
    by_cases new : ∃ i, c i = x ∨ c i = y
    · obtain ⟨i, w⟩ := new
      -- the two places before `i`, one round later, and the two places after it
      have b1 := next (i + (k - 1))
      have b2 := next (i + (k - 2))
      rw [show i + (k - 1) + 1 = i + k by omega, again] at b1
      rw [show i + (k - 2) + 1 = i + (k - 1) by omega] at b2
      have h1 := near w (.inl (next i))
      have h2 := near w (.inr b1)
      have d1 := different i 1 (by omega) (by omega)
      have d2 := different i (k - 1) (by omega) (by omega)
      have d3 := different i 2 (by omega) (by omega)
      have d4 := different i (k - 2) (by omega) (by omega)
      have d5 : c (i + (k - 1)) ≠ c (i + 1) := by
        have := different (i + 1) (k - 2) (by omega) (by omega)
        rwa [show i + 1 + (k - 2) = i + (k - 1) by omega] at this
      by_cases three : k = 3
      · exact three
      · exfalso
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact d5 (h2.trans h1.symm)
          · have h3 := near h2 (.inr b2)
            have d6 : c (i + (k - 1)) ≠ c (i + (k - 2)) := by
              have := different (i + (k - 2)) 1 (by omega) (by omega)
              rwa [show i + (k - 2) + 1 = i + (k - 1) by omega] at this
            have h4 := third w h2 h3 d2 d4 d6.symm
            have := different (i + 1) (k - 3) (by omega) (by omega)
            rw [show i + 1 + (k - 3) = i + (k - 2) by omega] at this
            exact this (h4.trans h1.symm)
        · have h3 := near h1 (.inl (next (i + 1)))
          have d6 := different (i + 1) 1 (by omega) (by omega)
          have h4 := third w h1 h3 d1 d3 d6
          have h5 := third w h1 h2 d1 d2 d5
          have := different (i + 2) (k - 3) (by omega) (by omega)
          rw [show i + 2 + (k - 3) = i + (k - 1) by omega] at this
          exact this (h5.trans h4.symm)
    · refine ih fun i => ?_
      obtain ⟨n, T, m, o, o'⟩ := next i
      rcases List.mem_cons.1 m with r | m
      · rw [r] at o o'
        rcases o with o | o
        · rcases o' with o' | o'
          · exact absurd (o.trans o'.symm) n
          · exact absurd ⟨_, o'⟩ new
        · exact absurd ⟨_, o⟩ new
      · exact ⟨n, T, m, o, o'⟩

/-- **No loop but a triangle.** A puzzle with a loop of four or more different positions is not
played by any hexaflexagon. -/
theorem no_long_loop {P : Type} {t : Nat} {Z : Puzzle P} (h : TriangleTree t Z) {k : Nat}
    {c : Nat → P} (big : 2 < k) (loop : Loop Z k c) : k = 3 := by
  obtain ⟨_, l, h, _, _, moves⟩ := h
  exact loop_three h big loop.again loop.different fun i => (moves _ _).1 (loop.next i)

/-- **The tour of all faces** (Tuckerman traverse). Some round trip with `3 t` moves shows
every position. -/
theorem tour {P : Type} {t : Nat} {Z : Puzzle P} (h : TriangleTree t Z) :
    ∃ c : Nat → P, c (3 * t) = c 0 ∧ (∀ i, i < 3 * t → Z.move (c i) (c (i + 1))) ∧
      ∀ p, ∃ i, i ≤ 3 * t ∧ c i = p := by
  obtain ⟨a, l, h, len, all, moves⟩ := h
  have walk : ∃ c : Nat → P, c (3 * l.length) = c 0 ∧
      (∀ i, i < 3 * l.length → Joined l (c i) (c (i + 1))) ∧
      ∀ p, Place a l p → ∃ i, i ≤ 3 * l.length ∧ c i = p := by
    clear all moves len
    induction h with
    | start =>
      refine ⟨fun _ => a, rfl, fun i h => absurd h (by simp), ?_⟩
      rintro p (h | ⟨_, m, _⟩)
      · exact ⟨0, Nat.le_refl _, h.symm⟩
      · exact absurd m (List.not_mem_nil _)
    | @grow l e x y _ at' _ nx ny ne ih =>
      obtain ⟨c, close, next, all⟩ := ih
      obtain ⟨m, hm, rfl⟩ := all e at'
      have ex : c m ≠ x := fun h => nx (h ▸ at')
      have ey : c m ≠ y := fun h => ny (h ▸ at')
      have mem := List.mem_cons_self (c m, x, y) l
      rw [show 3 * ((c m, x, y) :: l).length = 3 * l.length + 3 by
        simp only [List.length_cons]; omega]
      refine ⟨fun i => if i ≤ m then c i else if i = m + 1 then x else if i = m + 2 then y else
        c (i - 3), ?_, fun i hi => ?_, fun p hp => ?_⟩
      · have h1 : ¬ 3 * l.length + 3 ≤ m := by omega
        have h2 : ¬ 3 * l.length + 3 = m + 1 := by omega
        have h3 : ¬ 3 * l.length + 3 = m + 2 := by omega
        simp only [h1, h2, h3, if_false, Nat.zero_le, if_true, Nat.add_sub_cancel, close]
      · by_cases h1 : i + 1 ≤ m
        · have h2 : i ≤ m := by omega
          simp only [h1, h2, if_true]
          obtain ⟨n, T, k, o⟩ := next i (by omega)
          exact ⟨n, T, List.mem_cons_of_mem _ k, o⟩
        · by_cases h2 : i = m
          · subst h2
            simp only [Nat.le_refl, if_true, h1, if_false]
            exact ⟨ex, _, mem, .inl rfl, .inr (.inl rfl)⟩
          · have h3 : ¬ i ≤ m := by omega
            by_cases h4 : i = m + 1
            · subst h4
              simp only [h1, h3, if_true, if_false, show ¬ m + 1 + 1 = m + 1 by omega]
              exact ⟨ne, _, mem, .inr (.inl rfl), .inr (.inr rfl)⟩
            · by_cases h5 : i = m + 2
              · subst h5
                simp only [h1, h3, h4, if_true, if_false, show ¬ m + 2 + 1 = m + 1 by omega,
                  show ¬ m + 2 + 1 = m + 2 by omega, show m + 2 + 1 - 3 = m by omega]
                exact ⟨ey.symm, _, mem, .inr (.inr rfl), .inl rfl⟩
              · simp only [h1, h3, h4, h5, if_false, show ¬ i + 1 = m + 1 by omega,
                  show ¬ i + 1 = m + 2 by omega]
                obtain ⟨n, T, k, o⟩ := next (i - 3) (by omega)
                rw [show i - 3 + 1 = i + 1 - 3 by omega] at n o
                exact ⟨n, T, List.mem_cons_of_mem _ k, o⟩
      · have old : Place a l p → ∃ i, i ≤ 3 * l.length + 3 ∧ (if i ≤ m then c i else
            if i = m + 1 then x else if i = m + 2 then y else c (i - 3)) = p := by
          intro hp
          obtain ⟨i, hi, e⟩ := all p hp
          by_cases h : i ≤ m
          · exact ⟨i, by omega, by simp only [h, if_true, e]⟩
          · refine ⟨i + 3, by omega, ?_⟩
            simp only [show ¬ i + 3 ≤ m by omega, show ¬ i + 3 = m + 1 by omega,
              show ¬ i + 3 = m + 2 by omega, if_false, Nat.add_sub_cancel, e]
        rcases place_cons hp with h | h | h | h
        · exact old h
        · exact old (h ▸ at')
        · exact ⟨m + 1, by omega, by simp [show ¬ m + 1 ≤ m by omega]; exact h.symm⟩
        · exact ⟨m + 2, by omega, by simp [show ¬ m + 2 ≤ m by omega]; exact h.symm⟩
  obtain ⟨c, close, next, full⟩ := walk
  rw [len] at close next full
  exact ⟨c, close, fun i h => (moves _ _).2 (next i h), fun p => full p (all p)⟩
