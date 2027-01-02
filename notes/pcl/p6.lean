-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ## Every part is one piece -/

section Pieces

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

/-- The back row of a slider has no pockets. -/
theorem back_row (i : Fin n) {x : Int} (x0 : -1 - (i.val : Int) ≤ x)
    (x1 : x ≤ 3 * (T.E : Int) + 1 + n - i.val) : T.slider i x (T.row i + 1) 0 := by
  have := T.pos i
  refine ⟨by omega, by omega, .inl ⟨rfl, x0, x1, fun j _ p => ?_⟩⟩
  have := (p.odd (by omega)).2
  omega

/-- A slider is one piece, whatever pockets it has. -/
theorem slider_piece (i : Fin n) : OnePiece (T.slider i) := by
  have back : ∀ x, -1 - (i.val : Int) ≤ x → x ≤ 3 * (T.E : Int) + 1 + n - i.val →
      Path (T.slider i) ⟨x, T.row i + 1, 0⟩ ⟨0, T.row i + 1, 0⟩ :=
    fun x x0 x1 => .alongX fun m hm => back_row i (by omega) (by omega)
  have free : ∀ x y, -1 - (i.val : Int) ≤ x → x ≤ 3 * (T.E : Int) + 1 + n - i.val →
      (∀ j : Fin T.E, x ≠ 3 * (j.val : Int) ∧ x ≠ 3 * (j.val : Int) + 1) → -1 ≤ T.row i - y →
      T.row i - y ≤ 2 * (T.m i : Int) - 1 →
      Path (T.slider i) ⟨x, y, 0⟩ ⟨0, T.row i + 1, 0⟩ := fun x y x0 x1 c d0 d1 =>
    (Path.alongY (b := T.row i + 1) fun m hm => ⟨by omega, by omega, .inl ⟨rfl, x0, x1,
      fun j hj => by have := c j; omega⟩⟩).trans (back x x0 x1)
  have lower : ∀ x y, T.slider i x y 0 →
      Path (T.slider i) ⟨x, y, 0⟩ ⟨0, T.row i + 1, 0⟩ := by
    intro x y h
    obtain ⟨d0, d1, h | h⟩ := h
    · by_cases c : ∃ j : Fin T.E, x = 3 * (j.val : Int) ∨ x = 3 * (j.val : Int) + 1
      · obtain ⟨j, hj⟩ := c
        have := j.isLt
        refine (Path.alongX (b := 3 * (j.val : Int) + 2) fun m hm => ?_).trans
          (free _ _ (by omega) (by omega) (fun k => by omega) d0 d1)
        refine ⟨d0, d1, .inl ⟨rfl, by omega, by omega, fun k hk p => ?_⟩⟩
        have e : k = j := Fin.ext (by omega)
        rw [e] at p
        exact h.2.2.2 j hj p
      · exact free x y h.2.1 h.2.2.1 (fun j => ⟨fun e => c ⟨j, .inl e⟩, fun e => c ⟨j, .inr e⟩⟩)
          d0 d1
    · exact absurd h.1 (by omega)
  have down : ∀ x y, T.slider i x y 1 → T.slider i x y 0 →
      Path (T.slider i) ⟨x, y, 1⟩ ⟨0, T.row i + 1, 0⟩ := fun x y up lo =>
    (Path.step (.start up) (by simp only [Face]; omega) lo).trans (lower x y lo)
  refine one_piece ⟨0, T.row i + 1, 0⟩ (back_row i (x := 0) (by omega) (by omega)) fun x y z h => ?_
  obtain ⟨d0, d1, ⟨rfl, x0, x1, hh⟩ | ⟨rfl, x0, x1, odd, hh⟩⟩ := h
  · exact lower x y ⟨d0, d1, .inl ⟨rfl, x0, x1, hh⟩⟩
  · by_cases c : ∃ j : Fin T.E, x = 3 * (j.val : Int) + 1
    · obtain ⟨j, rfl⟩ := c
      have := j.isLt
      have up : T.slider i (3 * (j.val : Int) + 2) y 1 :=
        ⟨d0, d1, .inr ⟨rfl, by omega, by omega, odd, fun k hk => by omega⟩⟩
      exact (Path.step (.start ⟨d0, d1, .inr ⟨rfl, x0, x1, odd, hh⟩⟩)
        (by simp only [Face]; omega) up).trans
        (down _ _ up ⟨d0, d1, .inl ⟨rfl, by omega, by omega, fun k hk => by omega⟩⟩)
    · refine down x y ⟨d0, d1, .inr ⟨rfl, x0, x1, odd, hh⟩⟩
        ⟨d0, d1, .inl ⟨rfl, by omega, by omega, fun j hj p => ?_⟩⟩
      obtain ⟨w, e⟩ := p.odd odd
      exact hh j (hj.resolve_right fun e => c ⟨j, e⟩) w e

/-- The bar is one piece. -/
theorem bar_piece : OnePiece T.bar := by
  have ht := T.top0
  have beam : ∀ y, -1 ≤ y → y ≤ T.top → T.bar 0 y 2 := fun y y0 y1 => .inl ⟨rfl, rfl, y0, y1⟩
  have way : ∀ y, -1 ≤ y → y ≤ T.top → Path T.bar ⟨0, y, 2⟩ ⟨0, -1, 2⟩ := fun y y0 y1 =>
    .alongY fun m hm => beam m (by omega) (by omega)
  refine one_piece ⟨0, -1, 2⟩ (beam (-1) (by omega) (by omega)) fun x y z h => ?_
  rcases h with ⟨rfl, rfl, y0, y1⟩ | ⟨rfl, rfl, hz⟩ | ⟨i, rfl, h⟩
  · exact way y y0 y1
  · refine .alongZ fun m hm => ?_
    by_cases e : m = 2
    · rw [e]; exact beam _ (by omega) (by omega)
    · exact .inr (.inl ⟨rfl, rfl, by omega⟩)
  · have := T.pos i
    have := T.low i
    have := T.high i
    have neck : ∀ z, (z = 0 ∨ z = 1) → Path T.bar ⟨0, T.row i, z⟩ ⟨0, -1, 2⟩ := by
      intro z hz
      refine (Path.alongZ (b := 2) fun m hm => ?_).trans (way _ (by omega) (by omega))
      by_cases e : m = 2
      · rw [e]; exact beam _ (by omega) (by omega)
      · exact .inr (.inr ⟨i, rfl, .inl ⟨rfl, by omega⟩⟩)
    rcases h with ⟨rfl, hz⟩ | ⟨rfl, rfl⟩
    · exact neck z hz
    · exact (Path.step (.start (.inr (.inr ⟨i, rfl, .inr ⟨rfl, rfl⟩⟩)))
        (by simp only [Face]; omega) (.inr (.inr ⟨i, rfl, .inl ⟨rfl, .inl rfl⟩⟩))).trans
        (neck 0 (.inl rfl))

/-- The card is one piece, whatever holes it has. -/
theorem card_piece : OnePiece (T.card on) := by
  have line : ∀ x, -1 - (n : Int) ≤ x → x ≤ 3 * (T.E : Int) + 2 + n → T.card on x (-2) 0 :=
    fun x x0 x1 => ⟨rfl, x0, x1, .inl rfl⟩
  have way : ∀ x, -1 - (n : Int) ≤ x → x ≤ 3 * (T.E : Int) + 2 + n →
      Path (T.card on) ⟨x, -2, 0⟩ ⟨0, -2, 0⟩ := fun x x0 x1 =>
    .alongX fun m hm => line m (by omega) (by omega)
  refine one_piece ⟨0, -2, 0⟩ (line 0 (by omega) (by omega)) fun x y z h => ?_
  obtain ⟨rfl, x0, x1, rfl | ⟨rfl, free⟩⟩ := h
  · exact way x x0 x1
  · exact (Path.step (.start ⟨rfl, x0, x1, .inr ⟨rfl, free⟩⟩) (by simp only [Face]; omega)
      (line x x0 x1)).trans (way x x0 x1)

/-! ## The walls in two halves -/

theorem room_bound {x y z : Int} (h : T.room x y z) :
    -1 - (n : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 2 + n ∧ -2 ≤ y ∧ y ≤ T.top ∧ 0 ≤ z ∧ z ≤ 3 := by
  have := T.top0
  rcases h with h | ⟨rfl, i, h⟩ | h
  · omega
  · have := T.low i
    have := T.high i
    omega
  · omega

theorem path_mono {C D : Cells} (sub : ∀ x y z, C x y z → D x y z) {a b : Place}
    (h : Path C a b) : Path D a b := by
  induction h with
  | start ok => exact .start (sub _ _ _ ok)
  | step _ f ok ih => exact .step ih f (sub _ _ _ ok)

variable {N : Nat}

/-- The lower half of the walls is one piece. -/
theorem base_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) :
    OnePiece (Layer N T.room (-N) 0) := by
  have ht := T.top0
  have bottom : ∀ x y : Int, x.natAbs ≤ N → y.natAbs ≤ N → Layer N T.room (-N) 0 x y (-N) :=
    fun x y hx hy => ⟨⟨⟨hx, hy, by omega⟩, fun h => by have := room_floor h; omega⟩,
      by omega, by omega⟩
  refine one_piece ⟨0, 0, -N⟩ (bottom 0 0 (by omega) (by omega)) fun x y z cell => ?_
  obtain ⟨⟨⟨hx, hy, _⟩, no⟩, z0, z1⟩ := cell
  refine ((Path.alongZ (b := -N) fun m hm => ⟨⟨⟨hx, hy, by omega⟩, fun h => ?_⟩, by omega,
    by omega⟩).trans (.alongX (b := 0) fun m hm => bottom _ _ (by omega) hy)).trans
    (.alongY (b := 0) fun m hm => bottom _ _ (by omega) (by omega))
  have := room_floor h
  rw [show m = z by omega] at h
  exact no h

/-- The upper half of the walls is one piece. -/
theorem cover_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) : OnePiece (Layer N T.room 1 N) := by
  have ht := T.top0
  have lid : ∀ x y : Int, x.natAbs ≤ N → y.natAbs ≤ N → Layer N T.room 1 N x y N :=
    fun x y hx hy => ⟨⟨⟨hx, hy, by omega⟩, fun h => by have := room_floor h; omega⟩,
      by omega, by omega⟩
  refine one_piece ⟨0, 0, N⟩ (lid 0 0 (by omega) (by omega)) fun x y z cell => ?_
  obtain ⟨⟨⟨hx, hy, _⟩, no⟩, z0, z1⟩ := cell
  refine ((Path.alongZ (b := N) fun m hm => ⟨⟨⟨hx, hy, by omega⟩, fun h => ?_⟩, by omega,
    by omega⟩).trans (.alongX (b := 0) fun m hm => lid _ _ (by omega) hy)).trans
    (.alongY (b := 0) fun m hm => lid _ _ (by omega) (by omega))
  have := room_up h (by omega)
  exact no (.inr (.inr ⟨z0, by omega, this.2.2⟩))

/-- All walls together are one piece. -/
theorem walls_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) : OnePiece (Walls N T.room) := by
  have ht := T.top0
  have out : ∀ y z : Int, y.natAbs ≤ N → z.natAbs ≤ N → Walls N T.room N y z := fun y z hy hz =>
    ⟨⟨by omega, hy, hz⟩, fun h => by have := room_bound h; omega⟩
  have bottom : ∀ x : Int, x.natAbs ≤ N → Walls N T.room x 0 (-N) := fun x hx =>
    ⟨⟨hx, by omega, by omega⟩, fun h => by have := room_floor h; omega⟩
  have lid : ∀ x : Int, x.natAbs ≤ N → Walls N T.room x 0 N := fun x hx =>
    ⟨⟨hx, by omega, by omega⟩, fun h => by have := room_floor h; omega⟩
  refine one_piece ⟨0, 0, N⟩ (lid 0 (by omega)) fun x y z cell => ?_
  have hz := cell.1.2.2
  by_cases c : 1 ≤ z
  · have here : Layer N T.room 1 N x y z := ⟨cell, c, by omega⟩
    have there : Layer N T.room 1 N 0 0 N := ⟨lid 0 (by omega), by omega, by omega⟩
    exact path_mono (fun _ _ _ h => h.1) ((cover_piece hN).2 ⟨x, y, z⟩ ⟨0, 0, N⟩ here there)
  · have here : Layer N T.room (-N) 0 x y z := ⟨cell, by omega, by omega⟩
    have there : Layer N T.room (-N) 0 0 0 (-N) := ⟨bottom 0 (by omega), by omega, by omega⟩
    refine (path_mono (fun _ _ _ h => h.1)
      ((base_piece hN).2 ⟨x, y, z⟩ ⟨0, 0, -N⟩ here there)).trans ?_
    exact ((Path.alongX (b := N) fun m hm => bottom m (by omega)).trans
      (.alongZ (b := N) fun m hm => out 0 m (by omega) (by omega))).trans
      (.alongX (b := 0) fun m hm => lid m (by omega))

end Pieces
