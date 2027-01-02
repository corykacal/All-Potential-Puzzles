-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## Where the parts fit -/

section Fit

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

theorem room_floor {x y z : Int} (h : T.room x y z) : 0 ≤ z ∧ z ≤ 3 := by
  rcases h with h | h | h
  · have := h.1; omega
  · have := h.1; omega
  · omega

/-- Above the floor there is only the chamber. -/
theorem room_up {x y z : Int} (h : T.room x y z) (hz : z ≠ 0) :
    1 ≤ z ∧ z ≤ 3 ∧ 0 ≤ x ∧ x ≤ 3 * (T.E : Int) + 1 ∧ -1 ≤ y ∧ y ≤ T.top := by
  rcases h with h | h | h
  · exact absurd h.1 hz
  · exact absurd h.1 hz
  · exact h

/-- On the floor there are the slot of the card and the slots of the sliders. -/
theorem room_slot {x y : Int} (h : T.room x y 0) :
    (-1 - (n : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 2 + n ∧ (y = -2 ∨ y = -1)) ∨
      (1 ≤ y ∧ ∃ i : Fin n, -1 - (i.val : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 1 + n - i.val ∧
        T.row i - 2 * (T.m i : Int) < y ∧ y < T.row i + 2 * (T.m i : Int)) := by
  rcases h with h | h | h
  · exact .inl h.2
  · obtain ⟨_, i, h⟩ := h
    have := T.low i
    exact .inr ⟨by omega, i, h⟩
  · omega

theorem room_row {x y : Int} (h : T.room x y 0) : y = -2 ∨ y = -1 ∨ 1 ≤ y := by
  rcases room_slot h with h | ⟨h, _⟩ <;> omega

/-- The slots of two sliders share no row. -/
theorem same_row {i j : Fin n} {y : Int} (h0 : T.row i - 2 * (T.m i : Int) < y)
    (h1 : y < T.row i + 2 * (T.m i : Int)) (g0 : T.row j - 2 * (T.m j : Int) < y)
    (g1 : y < T.row j + 2 * (T.m j : Int)) : i = j := by
  rcases Nat.lt_trichotomy i.val j.val with c | c | c
  · have := T.apart i j c; omega
  · exact Fin.ext c
  · have := T.apart j i c; omega

/-- Only slot `i` is long enough at both ends for slider `i`. -/
theorem own_slot {i : Fin n} {y : Int} (hy : 0 ≤ y) (l : T.room (-1 - (i.val : Int)) y 0)
    (r : T.room (3 * (T.E : Int) + 1 + n - i.val) y 0) :
    T.row i - 2 * (T.m i : Int) < y ∧ y < T.row i + 2 * (T.m i : Int) := by
  rcases room_slot l with l | ⟨_, j, l0, l1, l2, l3⟩
  · omega
  rcases room_slot r with r | ⟨_, k, r0, r1, r2, r3⟩
  · omega
  have e := same_row l2 l3 r2 r3
  subst e
  have e : i = j := Fin.ext (by omega)
  subst e
  exact ⟨l2, l3⟩

theorem slider_fits (i : Fin n) (p : Place) :
    Fits T.room (T.slider i) p ↔
      p.x = 0 ∧ p.z = 0 ∧ 0 ≤ p.y ∧ p.y ≤ 2 * (T.m i : Int) - 2 := by
  obtain ⟨a, b, c⟩ := p
  have m0 := T.pos i
  have hi := i.isLt
  have lo := T.low i
  have hh := T.high i
  constructor
  · intro fit
    have left : ∀ d : Int, -1 ≤ d → d ≤ 2 * (T.m i : Int) - 1 →
        T.room (-1 - (i.val : Int) + a) (T.row i - d + b) (0 + c) := fun d d0 d1 =>
      fit _ _ _ ⟨by omega, by omega, .inl ⟨rfl, by omega, by omega, fun j hj => by omega⟩⟩
    have right : ∀ d : Int, -1 ≤ d → d ≤ 2 * (T.m i : Int) - 1 →
        T.room (3 * (T.E : Int) + 1 + n - i.val + a) (T.row i - d + b) (0 + c) := fun d d0 d1 =>
      fit _ _ _ ⟨by omega, by omega, .inl ⟨rfl, by omega, by omega, fun j hj => by
        have := j.isLt; omega⟩⟩
    have c0 : c = 0 := by
      have l := left (-1) (by omega) (by omega)
      have r := right (-1) (by omega) (by omega)
      by_cases h : (0 : Int) + c = 0
      · omega
      · have := room_up l h
        have := room_up r h
        omega
    have a0 : a = 0 := by
      have l := fit 0 (T.row i + 1) 1 ⟨by omega, by omega, .inr ⟨rfl, by omega, by omega, by omega,
        fun j _ _ => by omega⟩⟩
      have r := fit (3 * (T.E : Int) + 1) (T.row i + 1) 1 ⟨by omega, by omega, .inr ⟨rfl, by omega,
        by omega, by omega, fun j _ _ => by omega⟩⟩
      simp only at l r
      have := room_up l (by omega)
      have := room_up r (by omega)
      omega
    subst c0 a0
    simp only [Int.add_zero] at left right
    have y1 : 0 ≤ T.row i - 1 + b := by
      have h1 := room_row (left 1 (by omega) (by omega))
      have h0 := room_row (left 0 (by omega) (by omega))
      have h2 := room_row (left (-1) (by omega) (by omega))
      omega
    have own : ∀ d : Int, -1 ≤ d → d ≤ 2 * (T.m i : Int) - 1 → 0 ≤ T.row i - d + b →
        T.row i - 2 * (T.m i : Int) < T.row i - d + b ∧
          T.row i - d + b < T.row i + 2 * (T.m i : Int) :=
      fun d d0 d1 h => own_slot h (left d d0 d1) (right d d0 d1)
    have o1 := own (-1) (by omega) (by omega) (by omega)
    refine ⟨rfl, rfl, ?_, by simp only; omega⟩
    simp only
    by_cases b0 : 0 ≤ b
    · exact b0
    · have := own (2 * (T.m i : Int) + b) (by omega) (by omega) (by omega)
      omega
  · rintro ⟨a0, c0, b0, b1⟩
    simp only at a0 c0 b0 b1
    subst a0 c0
    intro x y z h
    obtain ⟨d0, d1, h | h⟩ := h
    · obtain ⟨rfl, x0, x1, _⟩ := h
      exact .inr (.inl ⟨rfl, i, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega⟩)
    · obtain ⟨rfl, x0, x1, _⟩ := h
      exact .inr (.inr ⟨by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, by simp only; omega, by simp only; omega⟩)

theorem bar_fits (p : Place) :
    Fits T.room T.bar p ↔ p.y = 0 ∧ (p.z = 0 ∨ p.z = 1) ∧ 0 ≤ p.x ∧ p.x ≤ 3 * (T.E : Int) + 1 ∧
      (p.z = 1 → ∀ _ : Fin n, p.x ≤ 3 * (T.E : Int)) := by
  obtain ⟨a, b, c⟩ := p
  have t0 := T.top0
  constructor
  · intro fit
    have foot := room_floor (fit 0 (-1) 0 (.inr (.inl ⟨rfl, rfl, .inl rfl⟩)))
    have beam := room_up (fit 0 (-1) 2 (.inl ⟨rfl, rfl, by omega, by omega⟩))
      (by simp only at foot ⊢; omega)
    have beam' := room_up (fit 0 T.top 2 (.inl ⟨rfl, rfl, by omega, by omega⟩))
      (by simp only at foot ⊢; omega)
    simp only at foot beam beam' ⊢
    refine ⟨by omega, by omega, by omega, by omega, fun c1 i => ?_⟩
    have toe := room_up (fit 1 (T.row i) 0 (.inr (.inr ⟨i, rfl, .inr ⟨rfl, rfl⟩⟩)))
      (by simp only; omega)
    simp only at toe
    omega
  · rintro ⟨b0, hc, a0, a1, far⟩
    simp only at b0 hc a0 a1 far
    subst b0
    intro x y z h
    simp only
    rcases h with ⟨rfl, rfl, y0, y1⟩ | ⟨rfl, rfl, hz⟩ | ⟨i, rfl, h⟩
    · exact .inr (.inr (by omega))
    · by_cases z0 : z + c = 0
      · exact .inl (by omega)
      · exact .inr (.inr (by omega))
    · have := T.low i
      have := T.high i
      have := T.pos i
      have := i.isLt
      by_cases z0 : z + c = 0
      · exact .inr (.inl ⟨z0, i, by omega, by omega, by omega, by omega⟩)
      · rcases hc with c0 | c1
        · exact .inr (.inr (by omega))
        · have := far c1 i
          exact .inr (.inr (by omega))

theorem card_fits (p : Place) : Fits T.room (T.card on) p ↔ p = ⟨0, 0, 0⟩ := by
  obtain ⟨a, b, c⟩ := p
  constructor
  · intro fit
    have l := fit (-1 - (n : Int)) (-2) 0 ⟨rfl, by omega, by omega, .inl rfl⟩
    have r := fit (3 * (T.E : Int) + 2 + n) (-2) 0 ⟨rfl, by omega, by omega, .inl rfl⟩
    have s := fit (-1 - (n : Int)) (-1) 0 ⟨rfl, by omega, by omega, .inr ⟨rfl, fun j _ => by omega⟩⟩
    simp only at l r s
    have c0 : c = 0 := by
      by_cases h : (0 : Int) + c = 0
      · omega
      · have := room_up l h
        have := room_up r h
        omega
    subst c0
    have l := room_slot l
    have r := room_slot r
    have s := room_slot s
    have l' : -1 - (n : Int) ≤ -1 - (n : Int) + a ∧ (-2 + b = -2 ∨ -2 + b = -1) ∧
        3 * (T.E : Int) + 2 + n + a ≤ 3 * (T.E : Int) + 2 + n := by
      rcases l with l | ⟨_, i, l0, _, l2, l3⟩
      · rcases r with r | ⟨_, i, _, r1, _⟩
        · omega
        · omega
      · rcases r with r | ⟨_, j, _, r1, r2, r3⟩
        · omega
        · have e := same_row l2 l3 r2 r3
          subst e
          have := i.isLt
          omega
    have b0 : b = 0 := by
      rcases s with s | ⟨_, _⟩ <;> omega
    have a0 : a = 0 := by omega
    subst a0 b0
    rfl
  · intro e
    cases e
    intro x y z h
    obtain ⟨rfl, x0, x1, h⟩ := h
    simp only
    exact .inl (by omega)

end Fit

