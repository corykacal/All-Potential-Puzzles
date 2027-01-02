-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-- `y` lies between the layers of the two plates. -/
def Between (i j y : Int) : Prop :=
  (3 * i + 1 ≤ y ∧ y ≤ 3 * j + 1) ∨ (3 * j + 1 ≤ y ∧ y ≤ 3 * i + 1)

/-- The pawl in its lower place. A finger points down into the layer of the latch. Above the plates a
bar leads from the finger to the layer of the button. -/
def pawlShape (D : Plan) (i j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * i + 1 ∧ 3 + D.plates - i ≤ z ∧ z ≤ D.plates + 6) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * i + 1 ∧ z = D.plates + 6) ∨
  (x = 8 * D.rods + 2 ∧ Between i j y ∧ z = D.plates + 6)

/-- The lifter in its lower place. It is a hook in the layer of the button. The short end stands under
the plate of the button, and the long end stands under the bar of the pawl. -/
def lifterShape (D : Plan) (j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -2) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ z = -4) ∨
  (x = 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ D.plates + 5)

/-- The hollow of the chamber. It is the room that the two parts need for their two places. -/
def chamberRoom (D : Plan) (i j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * i + 1 ∧ 4 + D.plates - i ≤ z ∧ z ≤ D.plates + 7) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * i + 1 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨
  (x = 8 * D.rods + 2 ∧ Between i j y ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨
  (x = 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ D.plates + 6) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -3) ∨
  (x = 8 * D.rods ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -2)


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

