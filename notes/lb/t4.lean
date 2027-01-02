-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import OneLatch

namespace LatchBox

open PlatesOnRods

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

set_option profiler true
set_option profiler.threshold 1000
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


/-- A plate has a full left end, a full right end and full columns near them. -/
theorem plate_edge {k : Int} (k0 : 0 ≤ k) {x z : Int}
    (hx : x = -1 - k ∨ x = 8 * D.rods - 1 ∨ x = 8 * D.rods) (z0 : -1 ≤ z)
    (z1 : z ≤ 3 + D.plates - k) : D.plate k x (3 * k + 1) z := by
  refine ⟨rfl, ?_, ?_, z0, z1, ?_⟩
  · omega
  · omega
  · rcases hx with h | h | h
    · exact .inl (by omega)
    · by_cases m : x < 0
      · exact .inl m
      · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
    · exact .inr (.inl h)

/-- **A plate can't use the new room.** It has the two places that it had before. -/
theorem plate_new {k : Int} (hk : 0 ≤ k ∧ k < D.plates) (d : Place)
    (h : ∀ x y z, Covers (D.plate k) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have go := fun {x y z} => at_cell (x := x) (y := y) (z := z) h
  simp only at go ⊢
  have high : -1 ≤ 3 + (D.plates : Int) - k := by omega
  have middle : ¬ ∃ x, (x = 8 * (D.rods : Int) - 1 ∨ x = 8 * D.rods) ∧ x + dx = 8 * D.rods + 1 := by
    rintro ⟨x, hx, e⟩
    have hx' : x = -1 - k ∨ x = 8 * (D.rods : Int) - 1 ∨ x = 8 * D.rods := .inr hx
    have low := go (plate_edge hk.1 hx' (Int.le_refl (-1)) high)
    have top := go (plate_edge hk.1 hx' high (Int.le_refl _))
    have low := low.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have top := top.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have a := room_middle low e
    have b := room_middle top e
    omega
  by_cases pos : 1 ≤ dx
  · exfalso
    have low := go (plate_edge hk.1 (.inr (.inr rfl)) (Int.le_refl (-1)) high)
    have low := low.resolve_left fun old => by
      have := (old_bounds old).1
      omega
    have a := room_bounds low
    by_cases one : dx = 1
    · exact middle ⟨8 * D.rods, .inr rfl, by omega⟩
    · exact middle ⟨8 * D.rods - 1, .inl rfl, by omega⟩
  · have low := go (plate_edge hk.1 (.inl rfl) (Int.le_refl (-1)) high)
    have top := go (plate_edge hk.1 (.inl rfl) high (Int.le_refl _))
    have low := low.resolve_right fun new => by
      have := (room_bounds new).1
      omega
    have top := top.resolve_right fun new => by
      have := (room_bounds new).1
      omega
    have a := old_left low (by omega)
    have b := old_left top (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- A rod is seven cubes wide at most. -/
theorem rod_span {r x y z : Int} (h : D.rod r x y z) : 8 * r ≤ x ∧ x ≤ 8 * r + 6 := by
  obtain ⟨-, h | h | h | h⟩ := h
  · have := h.1
    omega
  · have := h.2
    omega
  · have := h.2
    omega
  · have := h.2.2
    omega

/-- **A rod can't use the new room.** Its long core always passes a window or ends in a well, so the
rod stays to the left of the new room. -/
theorem rod_new (hi : 0 ≤ i ∧ i < D.plates) (hj : 0 ≤ j ∧ j < D.plates) {r : Int}
    (hr : 0 ≤ r ∧ r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z ∨ chamberRoom D i j x y z) :
    ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z := by
  have core : ∃ y, -1 - r ≤ y ∧ y ≤ 3 * D.plates + D.rods - r ∧
      (y + d.2.1 = 0 ∨ y + d.2.1 ≤ -2 ∨ 3 * (D.plates : Int) + 2 ≤ y + d.2.1) := by
    by_cases a : -1 - r + d.2.1 ≤ -2
    · exact ⟨-1 - r, by omega, by omega, .inr (.inl a)⟩
    · by_cases b : -1 - r + d.2.1 ≤ 0
      · exact ⟨-d.2.1, by omega, by omega, .inl (by omega)⟩
      · exact ⟨3 * D.plates + D.rods - r, by omega, by omega, .inr (.inr (by omega))⟩
  obtain ⟨y, y0, y1, hy⟩ := core
  have cell : D.rod r (8 * r + 2) y 0 := ⟨rfl, .inl ⟨rfl, y0, y1⟩⟩
  have win := (at_cell h cell).resolve_right fun new => by
    have := room_deep hi hj new
    omega
  have win := old_window win hy
  unfold Plan.window at win
  intro u v w c
  refine (h u v w c).resolve_right fun new => ?_
  have a := rod_span c
  have b := (room_bounds new).1
  omega

/-! ### Which places go together -/

/-- The pawl fits into the hollow in both places. -/
theorem pawl_in (hi : 0 ≤ i ∧ i < D.plates) (p : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z) :
    D.hollow x y z ∨ chamberRoom D i j x y z := by
  have hp := bit_or p
  unfold Covers pawlShape at h
  simp only [Int.sub_zero] at h
  rcases h with h | h | h
  · by_cases low : z = 3 + D.plates - i
    · refine .inl (.inl ?_)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl ⟨h.1, h.2.1, by omega, by omega⟩)))

/-- The lifter fits into the hollow in both places. -/
theorem lifter_in (hj : 0 ≤ j ∧ j < D.plates) (e : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z) :
    D.hollow x y z ∨ chamberRoom D i j x y z := by
  have he := bit_or e
  unfold Covers lifterShape at h
  simp only [Int.sub_zero] at h
  rcases h with h | h | h
  · by_cases low : z = -1
    · refine .inl (.inl ?_)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · exact .inr (.inr (.inr (.inr (.inr (.inr (by omega))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
  · exact .inr (.inr (.inr (.inr (.inl (by omega)))))

/-- The pawl and a plate touch only in the layer of the latch, when the pawl is down and the latch is
out. -/
theorem pawl_plate {k : Int} (k0 : 0 ≤ k) (p s : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z) (h' : Covers (D.plate k) (0, bit s, 0) x y z) :
    k = i ∧ p = false ∧ s = false := by
  have hp := bit_or p
  have hs := bit_or s
  have e : ∀ c : Bool, bit c = 0 → c = false := by
    intro c
    cases c <;> simp [bit]
  unfold Covers pawlShape at h
  obtain ⟨a1, -, a3, -, a5, -⟩ := h'
  simp only [Int.sub_zero] at h a1 a3 a5
  rcases h with h | h | h
  · exact ⟨by omega, e p (by omega), e s (by omega)⟩
  · exfalso; omega
  · exfalso; omega

/-- The lifter and a plate touch only in the layer of the button, when the lifter is up and the button
is out. -/
theorem lifter_plate {k : Int} (e s : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z)
    (h' : Covers (D.plate k) (0, bit s, 0) x y z) : k = j ∧ e = true ∧ s = false := by
  have he := bit_or e
  have hs := bit_or s
  have f : ∀ c : Bool, bit c = 0 → c = false := by
    intro c
    cases c <;> simp [bit]
  have t : ∀ c : Bool, bit c = 1 → c = true := by
    intro c
    cases c <;> simp [bit]
  unfold Covers lifterShape at h
  obtain ⟨a1, -, a3, a4, -, -⟩ := h'
  simp only [Int.sub_zero] at h a1 a3 a4
  rcases h with h | h | h
  · exact ⟨by omega, t e (by omega), f s (by omega)⟩
  · exfalso; omega
  · exfalso; omega

/-- The pawl and the lifter touch only when the pawl is down and the lifter is up. -/
theorem pawl_lifter (ne : i ≠ j) (hi : i < D.plates) (p e : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z)
    (h' : Covers (lifterShape D j) (0, 0, bit e) x y z) : p = false ∧ e = true := by
  have hp := bit_or p
  have he := bit_or e
  have f : ∀ c : Bool, bit c = 0 → c = false := by
    intro c
    cases c <;> simp [bit]
  have t : ∀ c : Bool, bit c = 1 → c = true := by
    intro c
    cases c <;> simp [bit]
  unfold Covers pawlShape at h
  unfold Covers lifterShape at h'
  simp only [Int.sub_zero] at h h'
  rcases h with h | h | h
  · exfalso
    rcases h' with h' | h' | h' <;> omega
  · exfalso
    rcases h' with h' | h' | h' <;> omega
  · rcases h' with h' | h' | h'
    · exfalso; omega
    · exfalso; omega
    · exact ⟨f p (by omega), t e (by omega)⟩

/-- The two new parts are to the right of every rod. -/
theorem pawl_rod {r : Int} (hr : r < D.rods) (p : Bool) (u v : Bool) {x y z : Int}
    (h : Covers (pawlShape D i j) (0, 0, bit p) x y z)
    (h' : Covers (D.rod r) (bit u, 0, bit v) x y z) : False := by
  have hu := bit_or u
  have a := rod_span h'
  unfold Covers pawlShape at h
  simp only [Int.sub_zero] at h a
  rcases h with h | h | h <;> omega

theorem lifter_rod {r : Int} (hr : r < D.rods) (e : Bool) (u v : Bool) {x y z : Int}
    (h : Covers (lifterShape D j) (0, 0, bit e) x y z)
    (h' : Covers (D.rod r) (bit u, 0, bit v) x y z) : False := by
  have hu := bit_or u
  have a := rod_span h'
  unfold Covers lifterShape at h
  simp only [Int.sub_zero] at h a
  rcases h with h | h | h <;> omega

end room

end LatchBox
