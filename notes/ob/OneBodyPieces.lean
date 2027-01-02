-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import OneBodyLoops

/-!
# Carrying one loose part to the floor of a page

WORK IN PROGRESS. This file continues `OneBodyLoops.lean`. It works towards the second half of
the theorem about one loose part: every closed play deforms into a product of loops around rooms,
and the product over the open rooms of a page deforms into nothing.

What is proved here:

* `piece_free`. The list `Piece` names flat convex pieces on each page: the bottom, the two ends,
  the pieces of the ceiling, the sides of the open rooms, and the filled floor of the page. Around
  a window a wall has five pieces. Every piece listed by `Has` is free.
* `low_pick` and `cut_or_hole`. The five pieces around a window cover the free part of the wall
  there.
* `sweep`. Fix a label that is good on the free positions. Carry a point of a piece to the floor
  of its page and home along the bottom. This gives the point a value. Along every step inside
  one piece the value changes by the label of the step.

What is still missing:

* The pieces cover all free positions.
* The values of one point on two pages differ by a product of room loops.
* The product of the room loops over the open rooms of a page is `1`.
* The combination with `cells_seg`, `total_closed` and `count_label`.
-/

namespace OneBodyLoops

/-! ## Pieces that carry a play up to the floor of a page or down to height zero -/

section Pieces2

variable {R : Type} [Fld R] {n m : Nat} {S : Nat → Nat → Bool}

/-- Column `c` carries a window of page `j`. -/
def Win (n m : Nat) (S : Nat → Nat → Bool) (j c : Nat) : Prop := ∃ p, p < n ∧ S j p = true ∧ c = col m j p

theorem mk_page {j c : Nat} {x y : R} (b : bottom m ≤ y) (hc : c ≤ n*(m+2)) (h1 : nat c ≤ x) (h2 : x ≤ nat c + 1)
    (h : y ≤ ceil m c x ∨ (isOpen m S j c = true ∧ y ≤ 1)) : InPage n m S j 1 x y :=
  ⟨by rw [mul_one]; exact b, c, hc, by rw [mul_one]; exact h1, by rw [mul_one]; exact h2, h⟩

theorem mk_top {c : Nat} {x y : R} (hc : c ≤ n*(m+2)) (h1 : nat c ≤ x) (h2 : x ≤ nat c + 1)
    (h : y = bottom m ∨ y = ceil m c x ∨ (isRoom m c = true ∧ y = 1)) : OnWall n m 1 x y :=
  .inl ⟨c, hc, by rw [mul_one]; exact h1, by rw [mul_one]; exact h2, by rw [mul_one]; exact h⟩

theorem mk_end {x y : R} (h : x = 0 ∨ x = nat (n*(m+2)) + 1) (h1 : bottom m ≤ y) (h2 : y ≤ 0) : OnWall n m 1 x y :=
  .inr (.inl ⟨by rw [mul_one]; exact h, by rw [mul_one]; exact h1, h2⟩)

theorem mk_side {c : Nat} {x y : R} (hc : c < n*(m+2)) (r : isRoom m c ≠ isRoom m (c+1)) (h : x = nat (c+1))
    (h1 : top m (c+1) ≤ y) (h2 : y ≤ 1) : OnWall n m 1 x y :=
  .inr (.inr ⟨c, hc, r, by rw [mul_one, h, nat_succ], by rw [mul_one]; exact h1, h2⟩)

/-- What a window says about a point, in terms of the two readings. -/
theorem hole_reads {j p : Nat} (hj : j ≤ m) {x y d : R} (h : Hole m j p 1 (pose (pt j x y d))) :
    nat (col m j p) ≤ x ∧ x ≤ nat (col m j p) + 1 ∧ y = ceil m (col m j p) x ∧ ∀ i, ¬ 0 ≤ cut i m j (col m j p) x d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h1 : nat (col m j p) * 1 ≤ x := h1
  have h2 : x ≤ (nat (col m j p) + 1) * 1 := h2
  have h3 : y = ceil m (col m j p) x := h3
  have s : ceil m (col m j p) x = _ := step_height hj 1 x
  have e1 : 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) = read1 m j (col m j p) x d := by unfold read1 big; ring
  have e2 : 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) =
      read2 m j (col m j p) x d := by rw [h3, s]; unfold read2 big; ring
  have h4 : 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) < 2 * 1 := h4
  have h5 : -(2 * 1) < 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) := h5
  have h6 : 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) < 2 * 1 := h6
  have h7 : -(2 * 1) < 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) := h7
  have h8 : 2 * (8 * ((nat m + 1) * (nat m + 1))) * (4 * (nat m + 1)) * d <
      (8 * ((nat m + 1) * (nat m + 1)) * (4 * (nat m + 1)) + 2) * 1 := h8
  rw [e1] at h4 h5
  rw [e2] at h6 h7
  refine ⟨by lin only [h1], by lin only [h2], h3, fun i => ?_⟩
  unfold cut big
  split <;> intro g
  · lin only [h4, g]
  · lin only [h5, g]
  · lin only [h6, g]
  · lin only [h7, g]
  · lin only [h8, g]

theorem hole_inside {j p : Nat} (hj : j ≤ m) {x y d : R} (d0 : 0 ≤ d) (d1 : d ≤ 1) (h : Hole m j p 1 (pose (pt j x y d))) :
    nat (col m j p) < x ∧ x < nat (col m j p) + 1 := by
  obtain ⟨h1, h2, _, h⟩ := hole_reads hj h
  constructor
  · intro g
    have e := Num.le_antisymm' _ _ h1 g
    refine h 1 ?_
    rw [← e]
    exact sub_nonneg (read1_left hj d0)
  · intro g
    have e := Num.le_antisymm' _ _ g h2
    refine h 0 ?_
    rw [← e]
    exact sub_nonneg (read1_right hj d1)

/-- A point that is in no window piece of its page lies in the window or on one of the five pieces. -/
theorem cut_or_hole {j p : Nat} (hj : j ≤ m) {x y d : R} (h1 : nat (col m j p) ≤ x) (h2 : x ≤ nat (col m j p) + 1)
    (h3 : y = ceil m (col m j p) x) (h : ¬ Hole m j p 1 (pose (pt j x y d))) : ∃ i, i ≤ 4 ∧ 0 ≤ cut i m j (col m j p) x d := by
  apply Classical.byContradiction
  intro g
  have c (i : Nat) (hi : i ≤ 4) : ¬ 0 ≤ cut i m j (col m j p) x d := fun k => g ⟨i, hi, k⟩
  have c0 : ¬ 0 ≤ read1 m j (col m j p) x d - 2 := c 0 (by omega)
  have c1 : ¬ 0 ≤ -2 - read1 m j (col m j p) x d := c 1 (by omega)
  have c2 : ¬ 0 ≤ read2 m j (col m j p) x d - 2 := c 2 (by omega)
  have c3 : ¬ 0 ≤ -2 - read2 m j (col m j p) x d := c 3 (by omega)
  have c4 : ¬ 0 ≤ 2 * big m * (4 * (nat m + 1)) * d - (big m * (4 * (nat m + 1)) + 2) := c 4 (by omega)
  have s : ceil m (col m j p) x = _ := step_height hj 1 x
  have e1 : 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) = read1 m j (col m j p) x d := by unfold read1 big; ring
  have e2 : 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) =
      read2 m j (col m j p) x d := by rw [h3, s]; unfold read2 big; ring
  unfold big at c4
  refine h ⟨show nat (col m j p) * 1 ≤ x by lin only [h1], show x ≤ (nat (col m j p) + 1) * 1 by lin only [h2], h3, ?_, ?_, ?_, ?_, ?_⟩
  · show 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) < 2 * 1
    rw [e1]; lin only [c0]
  · show -(2 * 1) < 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d))
    rw [e1]; lin only [c1]
  · show 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) < 2 * 1
    rw [e2]; lin only [c2]
  · show -(2 * 1) < 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d)
    rw [e2]; lin only [c3]
  · show 2 * (8 * ((nat m + 1) * (nat m + 1))) * (4 * (nat m + 1)) * d <
      (8 * ((nat m + 1) * (nat m + 1)) * (4 * (nat m + 1)) + 2) * 1
    lin only [c4]

end Pieces2


/-! ## The free positions as a list of convex pieces -/

section AllPieces

variable {R : Type} [Fld R] {n m : Nat} {S : Nat → Nat → Bool}

/-- A strip along the ceiling of column `c`, cut by one more half plane. -/
def line (m j c : Nat) (e1 e2 e3 : R) : Cell R :=
  ⟨j, nat c, nat c + 1, top m (c+1) - top m c, top m c - (top m (c+1) - top m c) * nat c,
    top m (c+1) - top m c, top m c - (top m (c+1) - top m c) * nat c, 0, 1, e1, e2, e3⟩

theorem in_line {j c : Nat} {e1 e2 e3 : R} {P : Co → R} : In (line m j c e1 e2 e3).list P ↔
    OfPage j P ∧ nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ P .y = ceil m c (P .x) ∧ 0 ≤ P .d ∧ P .d ≤ 1 ∧
      0 ≤ e1 * P .x + e2 * P .d + e3 := by
  rw [in_cell, ceil_eq]
  constructor
  · rintro ⟨h, a, b, c, d, e, f, g⟩
    exact ⟨h, a, b, Num.le_antisymm' _ _ d c, e, f, g⟩
  · rintro ⟨h, a, b, c, e, f, g⟩
    exact ⟨h, a, b, le_of_eq c.symm, le_of_eq c, e, f, g⟩

inductive Piece
  | bot | lend | rend
  | wall (c : Nat) | hole (i c : Nat)
  | sideL (p : Nat) | sideT (p : Nat) | sideR (p : Nat)
  | hall (c : Nat) | room (p : Nat)

/-- The pieces of page `j`. The first eight kinds are upright sheets over the walls and the
last two kinds lie on the floor of the page, at height one. -/
def piece (n m j : Nat) : Piece → Cell R
  | .bot => box j 0 (nat (n*(m+2)) + 1) (bottom m) (bottom m) 0 1
  | .lend => box j 0 0 (bottom m) 0 0 1
  | .rend => box j (nat (n*(m+2)) + 1) (nat (n*(m+2)) + 1) (bottom m) 0 0 1
  | .wall c => line m j c 0 0 0
  | .hole i c => line m j c (cut i m j c 1 0 - cut i m j c 0 0) (cut i m j c 0 1 - cut i m j c 0 0) (cut i m j c 0 0)
  | .sideL p => box j (nat (col m 0 p)) (nat (col m 0 p)) 0 1 0 1
  | .sideT p => box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 1
  | .sideR p => box j (nat (col m (m+1) p)) (nat (col m (m+1) p)) (top m (col m (m+1) p)) 1 0 1
  | .hall c => ⟨j, nat c, nat c + 1, 0, bottom m, top m (c+1) - top m c,
      top m c - (top m (c+1) - top m c) * nat c, 1, 1, 0, 0, 0⟩
  | .room p => box j (nat (col m 0 p)) (nat (col m (m+1) p)) (bottom m) 1 1 1

/-- The pieces that occur on page `j`. -/
def Has (n m : Nat) (S : Nat → Nat → Bool) (j : Nat) : Piece → Prop
  | .wall c => j ≤ m ∧ c ≤ n*(m+2) ∧ ¬ Win n m S j c
  | .hole i c => j ≤ m ∧ i ≤ 4 ∧ Win n m S j c
  | .sideL p => j ≤ m ∧ p < n ∧ S j p = true
  | .sideT p => j ≤ m ∧ p < n ∧ S j p = true
  | .sideR p => j ≤ m ∧ p < n ∧ S j p = true
  | .hall c => j ≤ m ∧ c ≤ n*(m+2)
  | .room p => j ≤ m ∧ p < n ∧ S j p = true
  | _ => j ≤ m

theorem in_wall {j c : Nat} {P : Co → R} : In (piece n m j (.wall c)).list P ↔
    OfPage j P ∧ nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ P .y = ceil m c (P .x) ∧ 0 ≤ P .d ∧ P .d ≤ 1 := by
  show In (line m j c 0 0 0).list P ↔ _
  rw [in_line]
  constructor
  · rintro ⟨h, a, b, c, d, e, _⟩; exact ⟨h, a, b, c, d, e⟩
  · rintro ⟨h, a, b, c, d, e⟩; exact ⟨h, a, b, c, d, e, by lin only []⟩

theorem in_hole {j i c : Nat} {P : Co → R} : In (piece n m j (.hole i c)).list P ↔
    OfPage j P ∧ nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ P .y = ceil m c (P .x) ∧ 0 ≤ P .d ∧ P .d ≤ 1 ∧
      0 ≤ cut i m j c (P .x) (P .d) := by
  show In (line m j c _ _ _).list P ↔ _
  rw [in_line, cut_affine i m j c (P .x) (P .d)]

theorem in_hall {j c : Nat} {P : Co → R} : In (piece n m j (.hall c)).list P ↔
    OfPage j P ∧ nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ bottom m ≤ P .y ∧ P .y ≤ ceil m c (P .x) ∧ P .d = 1 := by
  rw [in_cell, ceil_eq]
  show OfPage j P ∧ (nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ 0 * P .x + bottom m ≤ P .y ∧
    P .y ≤ (top m (c+1) - top m c) * P .x + (top m c - (top m (c+1) - top m c) * nat c) ∧ 1 ≤ P .d ∧ P .d ≤ 1 ∧
    (0 : R) ≤ 0 * P .x + 0 * P .d + 0) ↔ _
  constructor
  · rintro ⟨h, a, b, c, d, e, f, _⟩
    exact ⟨h, a, b, by lin only [c], d, Num.le_antisymm' _ _ f e⟩
  · rintro ⟨h, a, b, c, d, e⟩
    exact ⟨h, a, b, by lin only [c], d, le_of_eq e.symm, le_of_eq e, by lin only []⟩

/-- A whole number in the range of the plan lies in no window. -/
theorem whole_hole {j a : Nat} (hj : j ≤ m) {y d : R} (d0 : 0 ≤ d) (d1 : d ≤ 1) (p : Nat) :
    ¬ Hole m j p 1 (pose (pt j (nat a) y d)) := fun h => by
  obtain ⟨g1, g2⟩ := hole_inside hj d0 d1 h
  rw [← nat_succ] at g2
  have a1 := cast_lt g1
  have a2 := cast_lt g2
  omega

theorem room_col {j p c : Nat} (h1 : col m 0 p ≤ c) (h2 : c < col m (m+1) p) (s : S j p = true) :
    isRoom m c = true ∧ isOpen m S j c = true := by
  have e : c = col m (c - col m 0 p) p := by unfold col at *; omega
  have f := col_room (m := m) (i := c - col m 0 p) p (by unfold col at *; omega)
  rw [← e] at f
  refine ⟨f.1, ?_⟩
  unfold isOpen; rw [f.1, f.2, s]; rfl

theorem left_wall (m p : Nat) : isRoom m (p*(m+2)) = false ∧ p*(m+2) + 1 = col m 0 p := ⟨isRoom_last p m, rfl⟩

theorem right_wall (m p : Nat) : isRoom m (col m (m+1) p) = false ∧ col m m p + 1 = col m (m+1) p := by
  have e : col m (m+1) p = (p+1)*(m+2) := by rw [Nat.succ_mul]; unfold col; omega
  exact ⟨by rw [e]; exact isRoom_last (p+1) m, by unfold col; omega⟩

/-- Inside a room, a point of the plan lies in one of the columns of that room. -/
theorem room_find {p : Nat} {x : R} (h1 : nat (col m 0 p) ≤ x) (h2 : x ≤ nat (col m (m+1) p)) :
    ∃ c, col m 0 p ≤ c ∧ c < col m (m+1) p ∧ nat c ≤ x ∧ x ≤ nat c + 1 := by
  obtain ⟨i, hi, a, b⟩ := find_column (col m 0 p) x m h1 (by
    rw [← nat_succ]
    have e : col m 0 p + m + 1 = col m (m+1) p := by unfold col; omega
    exact e ▸ h2)
  exact ⟨col m 0 p + i, by omega, by unfold col; omega, a, b⟩

/-- Every position in a piece is free. -/
theorem piece_free {j : Nat} {k : Piece} (v : Has n m S j k) {P : Co → R} (h : In (piece n m j k).list P) : Free n m S P := by
  have z := zero_lt_one (R := R)
  have bl := bottom_low (R := R) m
  cases k with
  | bot =>
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have y := Num.le_antisymm' _ _ d c
    obtain ⟨i, hi, g1, g2⟩ := find_column 0 (P .x) (n*(m+2)) (by rw [nat_zero]; exact a) (by rw [Nat.zero_add]; exact b)
    rw [Nat.zero_add] at g1 g2
    have u := (ceil_bounds m i g1 g2).1
    rw [e, y]
    refine free_sheet v (mk_page (le_refl _) hi g1 g2 (.inl (by lin only [u, z]))) (mk_top hi g1 g2 (.inl rfl)) d0 d1 fun p _ _ k => ?_
    obtain ⟨t1, t2, t3, _⟩ := hole_reads v k
    have t := (ceil_bounds m _ t1 t2).1
    lin only [t, t3, z]
  | lend =>
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have x : P .x = nat 0 := by rw [nat_zero]; exact Num.le_antisymm' _ _ b a
    have g : (nat 0 : R) ≤ nat 0 + 1 := by lin only [z]
    rw [e, x]
    refine free_sheet v (mk_page c (Nat.zero_le _) (le_refl _) g (.inl ?_)) (mk_end (.inl nat_zero) c d) d0 d1 fun p _ _ => whole_hole v d0 d1 p
    rw [ceil_left, top_zero]; exact d
  | rend =>
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have x : P .x = nat (n*(m+2)+1) := by rw [nat_succ]; exact Num.le_antisymm' _ _ b a
    have g : (nat (n*(m+2)) : R) ≤ nat (n*(m+2)+1) := nat_le (Nat.le_succ _)
    rw [e, x]
    refine free_sheet v (mk_page c (Nat.le_refl _) g (le_of_eq (nat_succ _)) (.inl ?_)) (mk_end (.inr (nat_succ _)) c d) d0 d1 fun p _ _ => whole_hole v d0 d1 p
    rw [nat_succ, ceil_right, top_end]; exact d
  | wall c =>
    obtain ⟨hj, hc, nw⟩ := v
    obtain ⟨e, a, b, y, d0, d1⟩ := in_wall.mp h
    have u := (ceil_bounds m c a b).1
    rw [e]
    refine free_sheet hj (mk_page (by lin only [u, y, z]) hc a b (.inl (le_of_eq y))) (mk_top hc a b (.inr (.inl y))) d0 d1 fun p hp s k => ?_
    obtain ⟨t1, t2⟩ := hole_inside hj d0 d1 k
    exact nw ⟨p, hp, s, one_column a b t1 t2⟩
  | hole i c =>
    obtain ⟨hj, _, q, hq, _, cq⟩ := v
    obtain ⟨e, a, b, y, d0, d1, g⟩ := in_hole.mp h
    have u := (ceil_bounds m c a b).1
    have hc : c ≤ n*(m+2) := by rw [cq]; exact Nat.le_of_lt (col_lt hj hq)
    rw [e]
    refine free_sheet hj (mk_page (by lin only [u, y, z]) hc a b (.inl (le_of_eq y))) (mk_top hc a b (.inr (.inl y))) d0 d1 fun p hp s k => ?_
    obtain ⟨t1, t2⟩ := hole_inside hj d0 d1 k
    have f := one_column a b t1 t2
    rw [f] at g
    exact (hole_reads hj k).2.2.2 i g
  | sideL p =>
    obtain ⟨hj, hp, s⟩ := v
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have x := Num.le_antisymm' _ _ b a
    have w := left_wall m p
    have r := room_col (S := S) (j := j) (p := p) (c := col m 0 p) (Nat.le_refl _) (by unfold col; omega) s
    have g : (nat (col m 0 p) : R) ≤ nat (col m 0 p) + 1 := by lin only [z]
    have l := col_lt (n := n) (Nat.zero_le m) hp
    rw [e, x]
    refine free_sheet hj (mk_page (by lin only [bl, c, z]) (Nat.le_of_lt l) (le_refl _) g (.inr ⟨r.2, d⟩))
      (mk_side (c := p*(m+2)) (by rw [← w.2] at l; omega) (by rw [w.1, w.2, r.1]; decide) (by rw [w.2]) ?_ d) d0 d1 fun p _ _ => whole_hole hj d0 d1 p
    rw [w.2, top_col p (Nat.zero_le _), nat_zero]; lin only [c]
  | sideT p =>
    obtain ⟨hj, hp, s⟩ := v
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have y := Num.le_antisymm' _ _ d c
    obtain ⟨i, i1, i2, g1, g2⟩ := room_find a b
    have r := room_col (S := S) (j := j) i1 i2 s
    have hi : i ≤ n*(m+2) := Nat.le_trans (Nat.le_of_lt i2) (col_last hp)
    rw [e, y]
    refine free_sheet hj (mk_page (by lin only [bl, z]) hi g1 g2 (.inr ⟨r.2, le_refl _⟩)) (mk_top hi g1 g2 (.inr (.inr ⟨r.1, rfl⟩))) d0 d1 fun p _ _ k => ?_
    obtain ⟨t1, t2, t3, _⟩ := hole_reads hj k
    have t := (ceil_bounds m _ t1 t2).2
    rw [← t3] at t
    exact zero_lt_one (R := R) t
  | sideR p =>
    obtain ⟨hj, hp, s⟩ := v
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have x := Num.le_antisymm' _ _ b a
    have w := right_wall m p
    have r := room_col (S := S) (j := j) (p := p) (c := col m m p) (Nat.add_le_add_left (Nat.zero_le m) _) (Nat.lt_succ_self _) s
    have g : (nat (col m m p) : R) ≤ nat (col m (m+1) p) := nat_le (by rw [← w.2]; exact Nat.le_succ _)
    have l := col_lt (n := n) (Nat.le_refl m) hp
    have u := (top_bounds (R := R) m (col m (m+1) p)).1
    rw [e, x]
    exact free_sheet hj (mk_page (by lin only [u, c, z]) (Nat.le_of_lt l) g (by rw [← nat_succ, w.2]; exact le_refl _) (.inr ⟨r.2, d⟩))
      (mk_side l (by rw [w.2, w.1, r.1]; decide) (by rw [w.2]) (by rw [w.2]; exact c) d) d0 d1 fun p _ _ => whole_hole hj d0 d1 p
  | hall c =>
    obtain ⟨e, a, b, c, d, f⟩ := in_hall.mp h
    rw [e, f]
    exact free_full v.1 (mk_page c v.2 a b (.inl d))
  | room p =>
    obtain ⟨hj, hp, s⟩ := v
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    obtain ⟨i, i1, i2, g1, g2⟩ := room_find a b
    have r := room_col (S := S) (j := j) i1 i2 s
    rw [e, Num.le_antisymm' _ _ d1 d0]
    exact free_full hj (mk_page c (Nat.le_trans (Nat.le_of_lt i2) (col_last hp)) g1 g2 (.inr ⟨r.2, d⟩))

end AllPieces


/-! ## Carrying the home position to a point over the floor of a page -/

section Carry

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}
  {L : (Co → R) → (Co → R) → G}

/-- The home position. It lies on the lower edge of the plan at height zero. -/
def start (m : Nat) : Co → R := pt 0 0 (bottom m) 0
/-- The point of the floor of page `j` under `P`, moved to the lower edge of the plan. -/
def base (m j : Nat) (P : Co → R) : Co → R := pt j (P .x) (bottom m) 1
/-- The point of the floor of page `j` over `P`. -/
def over (j : Nat) (P : Co → R) : Co → R := pt j (P .x) (P .y) 1
/-- The point at height zero under `P`. -/
def drop (P : Co → R) : Co → R := pt 0 (P .x) (P .y) 0

theorem piece_add (g : Good (Free n m S) L) {j : Nat} {k : Piece} (v : Has n m S j k) {P Q T : Co → R}
    (hP : In (piece n m j k).list P) (hQ : In (piece n m j k).list Q) (hT : In (piece n m j k).list T) :
    L P Q * L Q T = L P T :=
  g P Q T (tri_mono (fun _ h => piece_free v h) (in_tri (cell_affine _) hP hQ hT))

theorem piece_self (g : Good (Free n m S) L) {j : Nat} {k : Piece} (v : Has n m S j k) {P : Co → R}
    (hP : In (piece n m j k).list P) : L P P = 1 := good_self g (piece_free v hP)

/-- The piece of the floor over a piece. -/
def flr (n m : Nat) : Piece → Piece
  | .bot => .bot
  | .lend => .hall 0
  | .rend => .hall (n*(m+2))
  | .wall c => .hall c
  | .hole _ c => .hall c
  | .hall c => .hall c
  | .sideL p => .room p
  | .sideT p => .room p
  | .sideR p => .room p
  | .room p => .room p

theorem win_le {j c : Nat} (hj : j ≤ m) (w : Win n m S j c) : c ≤ n*(m+2) := by
  obtain ⟨p, hp, _, e⟩ := w
  rw [e]; exact Nat.le_of_lt (col_lt hj hp)

theorem flr_has {j : Nat} {k : Piece} (v : Has n m S j k) : Has n m S j (flr n m k) := by
  cases k with
  | bot => exact v
  | lend => exact ⟨v, Nat.zero_le _⟩
  | rend => exact ⟨v, Nat.le_refl _⟩
  | wall c => exact ⟨v.1, v.2.1⟩
  | hole i c => exact ⟨v.1, win_le v.1 v.2.2⟩
  | hall c => exact v
  | sideL p => exact v
  | sideT p => exact v
  | sideR p => exact v
  | room p => exact v

theorem flr_in {j : Nat} {k : Piece} {P : Co → R} (h : In (piece n m j k).list P) :
    In (piece n m j (flr n m k)).list (base m j P) ∧ In (piece n m j (flr n m k)).list (over j P) := by
  have z := zero_lt_one (R := R)
  have bl := bottom_low (R := R) m
  have one : (0 : R) ≤ 1 := le_of_lt z
  cases k with
  | bot =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    exact ⟨in_box.mpr ⟨rfl, a, b, le_refl _, le_refl _, one, le_refl _⟩, in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩⟩
  | lend =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    have x : P .x = nat 0 := by rw [nat_zero]; exact Num.le_antisymm' _ _ b a
    have g : (nat 0 : R) ≤ nat 0 + 1 := by lin only [z]
    have e : ceil m 0 (nat 0 : R) = 0 := by rw [ceil_left, top_zero]
    unfold base over
    rw [x]
    exact ⟨in_hall.mpr ⟨rfl, le_refl _, g, le_refl _, by show bottom m ≤ ceil m 0 (nat 0); rw [e]; lin only [bl, z], rfl⟩,
      in_hall.mpr ⟨rfl, le_refl _, g, c, by show P .y ≤ ceil m 0 (nat 0); rw [e]; exact d, rfl⟩⟩
  | rend =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    have x : P .x = nat (n*(m+2)) + 1 := Num.le_antisymm' _ _ b a
    have g : (nat (n*(m+2)) : R) ≤ nat (n*(m+2)) + 1 := by lin only [z]
    have e : ceil m (n*(m+2)) (nat (n*(m+2)) + 1 : R) = 0 := by rw [ceil_right, top_end]
    unfold base over
    rw [x]
    exact ⟨in_hall.mpr ⟨rfl, g, le_refl _, le_refl _, by show bottom m ≤ ceil m _ (nat _ + 1); rw [e]; lin only [bl, z], rfl⟩,
      in_hall.mpr ⟨rfl, g, le_refl _, c, by show P .y ≤ ceil m _ (nat _ + 1); rw [e]; exact d, rfl⟩⟩
  | wall c =>
    obtain ⟨_, a, b, y, _, _⟩ := in_wall.mp h
    have u := (ceil_bounds m c a b).1
    exact ⟨in_hall.mpr ⟨rfl, a, b, le_refl _, by show bottom m ≤ ceil m c (P .x); lin only [u, z], rfl⟩,
      in_hall.mpr ⟨rfl, a, b, by show bottom m ≤ P .y; lin only [u, y, z], le_of_eq y, rfl⟩⟩
  | hole i c =>
    obtain ⟨_, a, b, y, _, _, _⟩ := in_hole.mp h
    have u := (ceil_bounds m c a b).1
    exact ⟨in_hall.mpr ⟨rfl, a, b, le_refl _, by show bottom m ≤ ceil m c (P .x); lin only [u, z], rfl⟩,
      in_hall.mpr ⟨rfl, a, b, by show bottom m ≤ P .y; lin only [u, y, z], le_of_eq y, rfl⟩⟩
  | hall c =>
    obtain ⟨_, a, b, y, y', _⟩ := in_hall.mp h
    exact ⟨in_hall.mpr ⟨rfl, a, b, le_refl _, le_trans y y', rfl⟩, in_hall.mpr ⟨rfl, a, b, y, y', rfl⟩⟩
  | sideL p =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    have w : (nat (col m 0 p) : R) ≤ nat (col m (m+1) p) := nat_le (by unfold col; omega)
    exact ⟨in_box.mpr ⟨rfl, a, le_trans b w, le_refl _, by show bottom m ≤ 1; lin only [bl, z], le_refl _, le_refl _⟩,
      in_box.mpr ⟨rfl, a, le_trans b w, by show bottom m ≤ P .y; lin only [bl, c, z], d, le_refl _, le_refl _⟩⟩
  | sideT p =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    exact ⟨in_box.mpr ⟨rfl, a, b, le_refl _, by show bottom m ≤ 1; lin only [bl, z], le_refl _, le_refl _⟩,
      in_box.mpr ⟨rfl, a, b, by show bottom m ≤ P .y; lin only [bl, c, z], d, le_refl _, le_refl _⟩⟩
  | sideR p =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    have w : (nat (col m 0 p) : R) ≤ nat (col m (m+1) p) := nat_le (by unfold col; omega)
    have u := (top_bounds (R := R) m (col m (m+1) p)).1
    exact ⟨in_box.mpr ⟨rfl, le_trans w a, b, le_refl _, by show bottom m ≤ 1; lin only [bl, z], le_refl _, le_refl _⟩,
      in_box.mpr ⟨rfl, le_trans w a, b, by show bottom m ≤ P .y; lin only [u, c, z], d, le_refl _, le_refl _⟩⟩
  | room p =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    exact ⟨in_box.mpr ⟨rfl, a, b, le_refl _, le_trans c d, le_refl _, le_refl _⟩,
      in_box.mpr ⟨rfl, a, b, c, d, le_refl _, le_refl _⟩⟩

/-- A piece that contains with each point the points over it. -/
def Up : Piece → Prop
  | .hole i _ => i = 1 ∨ i = 3 ∨ i = 4
  | _ => True

theorem over_in {j : Nat} {k : Piece} (u : Up k) {P : Co → R} (h : In (piece n m j k).list P) :
    In (piece n m j k).list (over j P) := by
  have one : (0 : R) ≤ 1 := le_of_lt zero_lt_one
  cases k with
  | bot => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | lend => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | rend => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | wall c => obtain ⟨_, a, b, c, _, _⟩ := in_wall.mp h; exact in_wall.mpr ⟨rfl, a, b, c, one, le_refl _⟩
  | hole i c =>
    obtain ⟨_, a, b, y, _, d1, g⟩ := in_hole.mp h
    refine in_hole.mpr ⟨rfl, a, b, y, one, le_refl _, ?_⟩
    show 0 ≤ cut i m j c (P .x) 1
    rcases u with e | e | e <;> subst e
    · have g' : 0 ≤ -2 - read1 m j c (P .x) (P .d) := g
      have r := read1_mono (m := m) (j := j) (c := c) (x := P .x) d1
      show 0 ≤ -2 - read1 m j c (P .x) 1
      lin only [g', r]
    · have g' : 0 ≤ -2 - read2 m j c (P .x) (P .d) := g
      have r := read2_mono (m := m) (j := j) (c := c) (x := P .x) d1
      show 0 ≤ -2 - read2 m j c (P .x) 1
      lin only [g', r]
    · exact cut4_one rfl
  | sideL p => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | sideT p => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | sideR p => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | hall c => obtain ⟨_, a, b, c, d, _⟩ := in_hall.mp h; exact in_hall.mpr ⟨rfl, a, b, c, d, rfl⟩
  | room p => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, le_refl _, le_refl _⟩

theorem piece_range {j : Nat} {k : Piece} (v : Has n m S j k) {P : Co → R} (h : In (piece n m j k).list P) :
    0 ≤ P .x ∧ P .x ≤ nat (n*(m+2)) + 1 := by
  have z := zero_lt_one (R := R)
  have cl (c : Nat) (hc : c ≤ n*(m+2)) (a : nat c ≤ P .x) (b : P .x ≤ nat c + 1) : 0 ≤ P .x ∧ P .x ≤ nat (n*(m+2)) + 1 := by
    have t := nat_le (R := R) hc
    exact ⟨le_trans (nat_nonneg c) a, by lin only [b, t]⟩
  have rm (p : Nat) (hp : p < n) (a : nat (col m 0 p) ≤ P .x) (b : P .x ≤ nat (col m (m+1) p)) :
      0 ≤ P .x ∧ P .x ≤ nat (n*(m+2)) + 1 := by
    have t := nat_le (R := R) (col_last (m := m) hp)
    exact ⟨le_trans (nat_nonneg _) a, by lin only [b, t, z]⟩
  have w (p : Nat) : (nat (col m 0 p) : R) ≤ nat (col m (m+1) p) := nat_le (by unfold col; omega)
  have t := nat_nonneg (R := R) (n*(m+2))
  cases k with
  | bot => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact ⟨a, b⟩
  | lend => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact ⟨a, by lin only [b, t, z]⟩
  | rend => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact ⟨by lin only [a, t, z], b⟩
  | wall c => obtain ⟨_, a, b, _⟩ := in_wall.mp h; exact cl c v.2.1 a b
  | hole i c => obtain ⟨_, a, b, _⟩ := in_hole.mp h; exact cl c (win_le v.1 v.2.2) a b
  | sideL p => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact rm p v.2.1 a (le_trans b (w p))
  | sideT p => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact rm p v.2.1 a b
  | sideR p => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact rm p v.2.1 (le_trans (w p) a) b
  | hall c => obtain ⟨_, a, b, _⟩ := in_hall.mp h; exact cl c v.2 a b
  | room p => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact rm p v.2.1 a b

/-- The product of labels along home, lower edge of the floor, floor over `P`, `P`. -/
def vu (m : Nat) (L : (Co → R) → (Co → R) → G) (j : Nat) (P : Co → R) : G :=
  L (start m) (base m j P) * L (base m j P) (over j P) * L (over j P) P

theorem start_bot (n j : Nat) : In (piece n m j .bot).list (start (R := R) m) := by
  have t := nat_nonneg (R := R) (n*(m+2))
  have z := zero_lt_one (R := R)
  exact in_box.mpr ⟨pt_low 0 j _ _, le_refl _, by show (0 : R) ≤ _; lin only [t, z], le_refl _, le_refl _, le_refl _, le_of_lt z⟩

theorem base_bot {j : Nat} {k : Piece} (v : Has n m S j k) {P : Co → R} (h : In (piece n m j k).list P) :
    In (piece n m j .bot).list (base m j P) := by
  obtain ⟨a, b⟩ := piece_range v h
  exact in_box.mpr ⟨rfl, a, b, le_refl _, le_refl _, le_of_lt zero_lt_one, le_refl _⟩

theorem has_page {j : Nat} {k : Piece} (v : Has n m S j k) : j ≤ m := by
  cases k <;> first | exact v | exact v.1

/-- Within one piece that contains the points over its points, the carried product grows
exactly by the label of the step. -/
theorem sweep (g : Good (Free n m S) L) {j : Nat} {k : Piece} (v : Has n m S j k) (u : Up k) {P Q : Co → R}
    (hP : In (piece n m j k).list P) (hQ : In (piece n m j k).list Q) : vu m L j P * L P Q = vu m L j Q := by
  have b : Has n m S j .bot := has_page v
  have f := flr_has v
  have a1 := piece_add g v (over_in u hP) hP hQ
  have a2 := piece_add g v (over_in u hP) (over_in u hQ) hQ
  have a3 := piece_add g f (flr_in hP).1 (flr_in hP).2 (flr_in hQ).2
  have a4 := piece_add g f (flr_in hP).1 (flr_in hQ).1 (flr_in hQ).2
  have a5 := piece_add g b (start_bot n j) (base_bot v hP) (base_bot v hQ)
  unfold vu
  rw [Grp.mul_assoc, a1, ← a2, ← Grp.mul_assoc, Grp.mul_assoc (L (start m) (base m j P)), a3, ← a4, ← Grp.mul_assoc, a5]

end Carry

end OneBodyLoops
