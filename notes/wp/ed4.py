# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
s=open("W2.lean",encoding="utf-8").read()
a=s.index("/-- A plate fits only into its own chamber"); b=s.index("  -- a rod without arms is enough")
new='''theorem room_height {D : Plan} {x y z : Int} (h : room D x y z) : -1 ≤ z ∧ z ≤ 1 := by
  rcases h with ⟨h1, h⟩ | h
  · refine ⟨?_, h1⟩
    rcases h with h | ⟨-, -, -, h⟩ | h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact h.2.2.2.2.2.1
    · exact Int.le_trans (by decide) h.2.2.2.2.1
    · exact Int.le_trans (by decide) h.2.2.2.2.2.1
    · exact Int.le_trans (by decide) h.2.2.2.2.1
    · exact Int.le_trans (by decide) h.2.2.2.2.1
  · omega

/-- The lowest row of a chamber. -/
theorem room_floor {D : Plan} {x y : Int} (h : room D x y (-1)) :
    0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0 ∧ -1 - y / 3 ≤ x ∧ x ≤ 8 * D.rods := by
  rcases h with ⟨-, h⟩ | h
  · rcases h with h | ⟨-, -, -, h⟩ | h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · exact absurd h.2.2.2.2.1 (by decide)
    · exact absurd h.2.2.2.2.2.1 (by decide)
    · exact absurd h.2.2.2.2.1 (by decide)
    · exact absurd h.2.2.2.2.1 (by decide)
  · exact absurd h.2.2.2.1 (by decide)

/-- The left end of a chamber. -/
theorem room_left {D : Plan} {x y z : Int} (h : room D x y z) (y0 : 0 ≤ y)
    (y1 : y < 3 * D.plates) (y3 : y % 3 ≠ 0) : y / 3 - 2 * D.plates ≤ x := by
  rcases h with ⟨-, h⟩ | h
  · rcases h with h | h | h | h | h
    · have := h.2.2.2.1
      omega
    · exact absurd h.2.2.1 y3
    · have := h.1
      omega
    · have := h.1
      omega
    · have := h.1
      omega
  · exact h.2.2.2.2.1

/-- Outside the chambers the hollow lies to the right. -/
theorem room_right {D : Plan} {x y z : Int} (h : room D x y z)
    (out : y % 3 = 0 ∨ D.plates = 0) : 0 ≤ x := by
  rcases h with ⟨-, h⟩ | h
  · rcases h with h | ⟨-, -, -, h⟩ | h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · have := h.2.1
      have := h.2.2.1
      have := h.1
      omega
    · exact h.1
    · exact h.2.1
    · exact h.1
    · exact h.1
  · omega

/-- A plate fits only into its own chamber, and there it has its two old places. -/
theorem comb_place (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (comb D i) d x y z → room D x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega, by simp only; omega⟩)
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (-1 + dz)
    (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega, by simp only; omega⟩)
  have c := h (i - 2 * D.plates + dx) (3 * i + 1 + dy) (1 + dz)
    (.inr ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩)
  have flat : dz = 0 := by
    have := (room_height a).1
    have := (room_height c).2
    omega
  subst flat
  have a := room_floor a
  have b := (room_floor b).2.2.2.2
  have c := room_left c a.1 a.2.1 a.2.2.1
  simp only
  omega

/-- A rod has its four old places. -/
theorem rod_seat (D : Plan) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z → room D x y z) :
    (d.1 = 0 ∨ d.1 = 1) ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) ∧ ¬ D.spoiled r := by
  -- the core of the rod stands in a window, so no part of it is in a groove
  have right : 0 ≤ 8 * r + 2 + d.1 := by
    have core : ∀ t, -1 ≤ t → t ≤ 3 * D.plates → (t + d.2.1) % 3 = 0 ∨ D.plates = 0 →
        0 ≤ 8 * r + 2 + d.1 := fun t t0 t1 out =>
      room_right (h (8 * r + 2 + d.1) (t + d.2.1) (0 + d.2.2)
        ⟨by omega, .inl ⟨by omega, by omega, by omega⟩⟩) out
    by_cases N : D.plates = 0
    · exact core (-1) (by omega) (by omega) (.inr N)
    · exact core ((-d.2.1) % 3) (by omega) (by omega) (.inl (by omega))
'''
s=s[:a]+new+s[b:]
open("W2.lean","w",encoding="utf-8",newline="\n").write(s)
