-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ### Where the parts can be -/

/-- A solid that lies in a hollow lies there with every one of its cubes. -/
theorem at_cell {s t : Solid} {d : Place} (h : ∀ x y z, Covers s d x y z → t x y z) {x y z : Int}
    (hs : s x y z) : t (x + d.1) (y + d.2.1) (z + d.2.2) := by
  refine h _ _ _ ?_
  unfold Covers
  rw [Int.add_sub_cancel, Int.add_sub_cancel, Int.add_sub_cancel]
  exact hs

/-- The old hollow ends at the right side, and it is not very high. -/
theorem old_bounds {D : Plan} {x y z : Int} (h : D.hollow x y z) :
    x ≤ 8 * D.rods ∧ -1 ≤ z ∧ z ≤ D.plates + 3 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Between two plates the old hollow has windows only. -/
theorem old_row {D : Plan} {x y z : Int} (h : D.hollow x y z) (hy : y % 3 = 0) :
    0 ≤ x ∧ x < 8 * D.rods ∧ 0 ≤ z ∧ z ≤ 1 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- To the left of the windows the old hollow consists of the chambers of the plates. -/
theorem old_left {D : Plan} {x y z : Int} (h : D.hollow x y z) (hx : x < 0) :
    0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0 ∧ -1 - y / 3 ≤ x ∧ -1 ≤ z ∧ z ≤ 3 + D.plates - y / 3 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  all_goals exfalso; omega

/-- At the ends of the box and between the plates the old hollow has windows only. -/
theorem old_window {D : Plan} {x y z : Int} (h : D.hollow x y z)
    (hy : y = 0 ∨ y ≤ -2 ∨ 3 * D.plates + 2 ≤ y) : D.window x z := by
  unfold Plan.hollow at h
  rcases h with h | h | h | h | h
  · exfalso; omega
  · exact h.2.2.2
  · exfalso; omega
  · exact h.2.2
  · exact h.2.2

section room

variable {D : Plan} {i j : Int}

/-- The new room lies behind the right side. -/
theorem room_bounds {x y z : Int} (h : chamberRoom D i j x y z) :
    8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- The new room does not reach the ends of the box. -/
theorem room_deep (hi : 0 ≤ i ∧ i < D.plates) (hj : 0 ≤ j ∧ j < D.plates) {x y z : Int}
    (h : chamberRoom D i j x y z) : 1 ≤ y ∧ y ≤ 3 * D.plates - 2 := by
  unfold chamberRoom Between at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- Only the room for the bar leads across the layers between the plates. -/
theorem room_row {x y z : Int} (h : chamberRoom D i j x y z) (hy : y % 3 = 0) :
    x = 8 * D.rods + 2 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7 := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Above the plates the new room is the room for the pawl, and the long end of the lifter stands in
it. -/
theorem room_top {x y z : Int} (h : chamberRoom D i j x y z) (hz : D.plates + 6 ≤ z) :
    z ≤ D.plates + 7 ∧ (x ≠ 8 * D.rods + 2 → y = 3 * i + 1) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_⟩ <;> omega

/-- Below the plates the new room is the room for the lifter. -/
theorem room_low (hi : i < D.plates) {x y z : Int} (h : chamberRoom D i j x y z) (hz : z ≤ -2) :
    -4 ≤ z ∧ y = 3 * j + 1 ∧ (x = 8 * D.rods + 1 → z ≤ -3) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- In the middle column of the new room there is no high place. -/
theorem room_middle {x y z : Int} (h : chamberRoom D i j x y z) (hx : x = 8 * D.rods + 1) :
    (y = 3 * i + 1 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨ (y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -3) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h
  · exfalso; omega
  · exact .inl ⟨h.2.2.1, h.2.2.2⟩
  · exfalso; omega
  · exfalso; omega
  · exact .inr ⟨h.2.2.1, h.2.2.2⟩
  · exfalso; omega

/-- In the last column of the new room there is a high place only in the layer of the button. -/
theorem room_last {x y z : Int} (h : chamberRoom D i j x y z) (hx : x = 8 * D.rods + 2) :
    y = 3 * j + 1 ∨ (D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) := by
  unfold chamberRoom at h
  rcases h with h | h | h | h | h | h
  · exfalso; omega
  · exact .inr h.2.2.2
  · exact .inr h.2.2
  · exact .inl h.2.1
  · exact .inl h.2.2.1
  · exfalso; omega

/-- **The pawl has two places.** -/
theorem pawl_place (hi : 0 ≤ i ∧ i < D.plates) (ne : i ≠ j) (d : Place)
    (h : ∀ x y z, Covers (pawlShape D i j) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) := by
  obtain ⟨dx, dy, dz⟩ := d
  have go := fun {x y z} => at_cell (x := x) (y := y) (z := z) h
  simp only at go ⊢
  have bar : ∃ y, Between i j y ∧ (y + dy) % 3 = 0 := by
    unfold Between
    by_cases lt : i < j
    · exact ⟨3 * i + 1 + (2 - dy) % 3, by omega, by omega⟩
    · exact ⟨3 * i + 1 - (1 + dy) % 3, by omega, by omega⟩
  obtain ⟨y, hy, hm⟩ := bar
  rcases go (.inr (.inr ⟨rfl, hy, rfl⟩)) with old | new
  · have a := old_row old hm
    have low : chamberRoom D i j (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz) := by
      refine (go (.inl ⟨rfl, rfl, by omega, by omega⟩)).resolve_left fun old' => ?_
      have := old_bounds old'
      omega
    have := room_bounds low
    exfalso
    omega
  · have a := room_row new hm
    have mid : chamberRoom D i j (8 * D.rods + dx) (3 * i + 1 + dy) (D.plates + 6 + dz) := by
      refine (go (.inl ⟨rfl, rfl, by omega, by omega⟩)).resolve_left fun old' => ?_
      have := old_bounds old'
      omega
    have b := room_top mid (by omega)
    have c := b.2 (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **The lifter has two places.** -/
theorem lifter_place (hi : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (lifterShape D j) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) := by
  obtain ⟨dx, dy, dz⟩ := d
  have go := fun {x y z} => at_cell (x := x) (y := y) (z := z) h
  simp only at go ⊢
  have foot := go (x := 8 * D.rods) (y := 3 * j + 1) (z := -4) (.inl ⟨rfl, rfl, by omega, by omega⟩)
  have dz0 : 0 ≤ dz := by
    rcases foot with old | new
    · have := old_bounds old
      omega
    · by_cases low : -4 + dz ≤ -2
      · have := room_low hi new low
        omega
      · omega
  have head : chamberRoom D i j (8 * D.rods + 2 + dx) (3 * j + 1 + dy) (D.plates + 5 + dz) := by
    refine (go (.inr (.inr ⟨rfl, rfl, by omega, by omega⟩))).resolve_left fun old => ?_
    have := old_bounds old
    omega
  have dz2 : dz ≤ 2 := by
    by_cases high : D.plates + 6 ≤ D.plates + 5 + dz
    · have := (room_top head high).1
      omega
    · omega
  have foot : chamberRoom D i j (8 * D.rods + dx) (3 * j + 1 + dy) (-4 + dz) := by
    refine foot.resolve_left fun old => ?_
    have := old_bounds old
    omega
  have dy0 := (room_low hi foot (by omega)).2.1
  have dx0 : dx = 0 := by
    have a := room_bounds head
    have b := room_bounds foot
    omega
  have mid : chamberRoom D i j (8 * D.rods + 1 + dx) (3 * j + 1 + dy) (-4 + dz) := by
    refine (go (.inr (.inl ⟨by omega, by omega, rfl, rfl⟩))).resolve_left fun old => ?_
    have := old_bounds old
    omega
  have c := (room_low hi mid (by omega)).2.2 (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> omega


