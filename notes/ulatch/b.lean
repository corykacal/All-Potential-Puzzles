-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### The small parts stay in the pocket -/

section Pocket

variable {Q : Type} {room : Cells} {shape : Q → Cells} {latch button : Q} {X Y Z : Int}

theorem bit_range (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

theorem bit_of {v : Int} (h : v = 0 ∨ v = 1) : ∃ b, v = bit b :=
  h.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩

/-- The free cells near the pocket. -/
theorem pocket (h : Port room shape latch button X Y Z) {x y z : Int}
    (r : space room X Y Z x y z)
    (near : X - 1 ≤ x ∧ x ≤ X + 4 ∧ Y - 1 ≤ y ∧ y ≤ Y + 7 ∧ Z - 1 ≤ z ∧ z ≤ Z + 1) :
    (y = Y + 5 ∧ x ≤ X + 2) ∨ (y = Y + 1 ∧ x ≤ X) ∨
      (z = Z ∧ x ≤ X + 3 ∧ Y ≤ y ∧ y ≤ Y + 1) ∨ (z = Z ∧ x = X + 3 ∧ Y ≤ y ∧ y ≤ Y + 6) ∨
      (z = Z ∧ x = X + 2 ∧ Y + 5 ≤ y ∧ y ≤ Y + 6) := by
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := near
  rcases r with r | ⟨e, r | r | r⟩
  · rcases h.wall x y z r x0 x1 y0 y1 z0 z1 with w | w
    · exact Or.inl w
    · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl ⟨e, r.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, r⟩)))

theorem six {dx dy dz : Int} (one : dx.natAbs + dy.natAbs + dz.natAbs = 1) :
    (dx = 1 ∧ dy = 0 ∧ dz = 0) ∨ (dx = -1 ∧ dy = 0 ∧ dz = 0) ∨ (dx = 0 ∧ dy = 1 ∧ dz = 0) ∨
      (dx = 0 ∧ dy = -1 ∧ dz = 0) ∨ (dx = 0 ∧ dy = 0 ∧ dz = 1) ∨ (dx = 0 ∧ dy = 0 ∧ dz = -1) := by
  have hx : dx = 0 ∨ dx = 1 ∨ dx = -1 := by omega
  have hy : dy = 0 ∨ dy = 1 ∨ dy = -1 := by omega
  have hz : dz = 0 ∨ dz = 1 ∨ dz = -1 := by omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> revert one <;> decide

/-- Where a single push can take the pawl, and where it cannot. -/
theorem pawl_push (h : Port room shape latch button X Y Z) {q dx dy dz : Int}
    (hq : q = 0 ∨ q = 1) (one : dx.natAbs + dy.natAbs + dz.natAbs = 1)
    (f : Fits (space room X Y Z) (pawl X Y Z) ⟨dx, q + dy, dz⟩) :
    (dx = 0 ∧ dz = 0 ∧ (q + dy = 0 ∨ q + dy = 1)) ∨ (dx = -1 ∧ dz = 0 ∧ q + dy = 0) := by
  have c1 : space room X Y Z (X + 2 + dx) (Y + 5 + (q + dy)) (Z + dz) :=
    f (X + 2) (Y + 5) Z ⟨rfl, rfl, by omega, by omega⟩
  have c2 : space room X Y Z (X + 3 + dx) (Y + 5 + (q + dy)) (Z + dz) :=
    f (X + 3) (Y + 5) Z ⟨rfl, rfl, by omega, by omega⟩
  rcases six one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · rcases hq with rfl | rfl
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exfalso
      rcases pocket h c1 (by omega) with w | w | w | w | w <;> omega
  · rcases hq with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, Or.inr rfl⟩
    · exfalso
      rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · rcases hq with rfl | rfl
    · exfalso
      rcases pocket h c1 (by omega) with w | w | w | w | w <;> omega
    · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega

/-- A single push can only raise or lower the lifter. -/
theorem lifter_push (h : Port room shape latch button X Y Z) {l dx dy dz : Int}
    (hl : l = 0 ∨ l = 1) (one : dx.natAbs + dy.natAbs + dz.natAbs = 1)
    (f : Fits (space room X Y Z) (lifter X Y Z) ⟨dx, l + dy, dz⟩) :
    dx = 0 ∧ dz = 0 ∧ (l + dy = 0 ∨ l + dy = 1) := by
  have c1 : space room X Y Z (X + dx) (Y + (l + dy)) (Z + dz) :=
    f X Y Z ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩
  have c2 : space room X Y Z (X + 3 + dx) (Y + (l + dy)) (Z + dz) :=
    f (X + 3) Y Z ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩
  have c3 : space room X Y Z (X + 3 + dx) (Y + 2 + (l + dy)) (Z + dz) :=
    f (X + 3) (Y + 2) Z ⟨rfl, Or.inr ⟨rfl, by omega, by omega⟩⟩
  rcases six one with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · exfalso
    rcases pocket h c3 (by omega) with w | w | w | w | w <;> omega
  · rcases hl with rfl | rfl
    · exact ⟨rfl, rfl, Or.inr rfl⟩
    · exfalso
      rcases pocket h c1 (by omega) with w | w | w | w | w <;> omega
  · rcases hl with rfl | rfl
    · exfalso
      rcases pocket h c1 (by omega) with w | w | w | w | w <;> omega
    · exact ⟨rfl, rfl, Or.inl rfl⟩
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega
  · exfalso
    rcases pocket h c2 (by omega) with w | w | w | w | w <;> omega

/-- No push takes a small part out of the pocket. -/
theorem stowed_slide (h : Port room shape latch button X Y Z) {a b : Added Q → Place}
    (sa : Stowed a) (lb : Legal (space room X Y Z) (solid shape X Y Z) b) (s : Slide a b) :
    Stowed b := by
  obtain ⟨⟨q, hq⟩, l, hl⟩ := sa
  obtain ⟨dx, dy, dz, one, move⟩ := s
  constructor
  · rcases move .pawl with e | e
    · exact ⟨q, e.trans hq⟩
    · rw [hq] at e
      have e' : b .pawl = ⟨dx, bit q + dy, dz⟩ := by
        rw [e]
        show (⟨0 + dx, bit q + dy, 0 + dz⟩ : Place) = _
        rw [Int.zero_add, Int.zero_add]
      have f := lb.1 .pawl
      rw [e'] at f
      rcases pawl_push h (bit_range q) one f with ⟨x0, z0, r⟩ | ⟨x0, z0, y0⟩
      · obtain ⟨q', r'⟩ := bit_of r
        exact ⟨q', by rw [e', x0, z0, r']⟩
      · exfalso
        have lo := legal_old h lb
        obtain ⟨bl, el⟩ := h.latch_at _ lo
        have el' : b (.old latch) = ⟨bit bl, 0, 0⟩ := el
        refine lb.2 (.old latch) .pawl (fun e => nomatch e) (X + 1) (Y + 5) Z ?_ ?_
        · rw [el']
          show shape latch (X + 1 - bit bl) (Y + 5 - 0) (Z - 0)
          rw [Int.sub_zero, Int.sub_zero]
          cases bl with
          | false =>
            rw [bit_false, Int.sub_zero]
            exact h.latch_end.2.1
          | true =>
            rw [bit_true, show X + 1 - 1 = X by omega]
            exact h.latch_end.1
        · rw [e', x0, z0, y0]
          show Z - 0 = Z ∧ Y + 5 - 0 = Y + 5 ∧ X + 2 ≤ X + 1 - -1 ∧ X + 1 - -1 ≤ X + 3
          omega
  · rcases move .lifter with e | e
    · exact ⟨l, e.trans hl⟩
    · rw [hl] at e
      have e' : b .lifter = ⟨dx, bit l + dy, dz⟩ := by
        rw [e]
        show (⟨0 + dx, bit l + dy, 0 + dz⟩ : Place) = _
        rw [Int.zero_add, Int.zero_add]
      have f := lb.1 .lifter
      rw [e'] at f
      obtain ⟨x0, z0, r⟩ := lifter_push h (bit_range l) one f
      obtain ⟨l', r'⟩ := bit_of r
      exact ⟨l', by rw [e', x0, z0, r']⟩

end Pocket
