-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import P2

namespace OneBodyPrices
open OneBodyLoops

/-! ## The two readings -/

section Readings

variable {R : Type} [Fld R] {n m : Nat}

open Classical in
noncomputable def mn (a b : R) : R := if a ≤ b then a else b
open Classical in
noncomputable def mx (a b : R) : R := if a ≤ b then b else a

theorem mn_left {a b : R} (h : a ≤ b) : mn a b = a := if_pos h
theorem mn_right {a b : R} (h : b ≤ a) : mn a b = b := by
  unfold mn
  by_cases k : a ≤ b
  · rw [if_pos k]; exact Num.le_antisymm' _ _ k h
  · rw [if_neg k]
theorem mx_right {a b : R} (h : a ≤ b) : mx a b = b := if_pos h
theorem mx_left {a b : R} (h : b ≤ a) : mx a b = a := by
  unfold mx
  by_cases k : a ≤ b
  · rw [if_pos k]; exact Num.le_antisymm' _ _ h k
  · rw [if_neg k]

/-- The line `x = t` meets room `p`. -/
def InRoom (m p : Nat) (t : R) : Prop := nat (col m 0 p) ≤ t ∧ t ≤ nat (col m (m+1) p)

open Classical in
/-- The room that the line `x = t` meets, or `n` if it meets none. -/
noncomputable def roomAt (n m : Nat) (t : R) : Nat :=
  if h : ∃ p, p < n ∧ InRoom m p t then Classical.choose h else n

theorem roomAt_eq {p : Nat} {t : R} (hp : p < n) (h : InRoom m p t) : roomAt n m t = p := by
  have e : ∃ p, p < n ∧ InRoom m p t := ⟨p, hp, h⟩
  unfold roomAt
  rw [dif_pos e]
  have c := (Classical.choose_spec e).2
  exact same_room c.1 c.2 h.1 h.2

theorem roomAt_none {t : R} (h : ∀ p, p < n → ¬ InRoom m p t) : roomAt n m t = n :=
  dif_neg fun ⟨p, hp, k⟩ => h p hp k

/-- How far the line `x = t` has come through its room, from `0` to `1`. -/
noncomputable def part (n m : Nat) (t : R) : R := (t - nat (col m 0 (roomAt n m t))) * Fld.inv (nat (m+1))

open Classical in
/-- The distance to the nearer end of the room, where the room has width one. It is `0` between the rooms. -/
noncomputable def tent (n m : Nat) (t : R) : R := if roomAt n m t < n then mn (part n m t) (1 - part n m t) else 0

/-- The first reading. It only uses the point `(x, y)` on the floor plan. -/
noncomputable def side (n m : Nat) (P : Co → R) : R := mn (tent n m (P .x)) (mx 0 (P .y))

/-- The share of the switch: `0` while `d` is clearly below one half and `1` from one half on. -/
noncomputable def share (m : Nat) (d : R) : R := mx 0 (mn 1 (1 - 4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d)))

/-- The second reading. It only uses the height. -/
noncomputable def lift' (m : Nat) (N : R) (P : Co → R) : R := N * share m (P .d)

theorem share_bounds (d : R) : 0 ≤ share m d ∧ share m d ≤ 1 := by
  have z := zero_le_one (R := R)
  unfold share
  rcases Num.le_total' (1 : R) (1 - 4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d)) with h | h
  · rw [mn_left h, mx_right z]; exact ⟨z, le_refl _⟩
  · rw [mn_right h]
    rcases Num.le_total' (0 : R) (1 - 4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d)) with k | k
    · rw [mx_right k]; exact ⟨k, h⟩
    · rw [mx_left k]; exact ⟨le_refl _, z⟩

theorem share_high {d : R} (h : half 1 ≤ d) : share m d = 1 := by
  have z := zero_le_one (R := R)
  have t := two_half (1 : R)
  have w := mul_nonneg (mul_nonneg (add_le' (nat_nonneg (R := R) m) z) (add_le' (nat_nonneg (R := R) m) z)) (show 0 ≤ 2 * d - 1 by lin only [t, h])
  unfold share
  rw [mn_left (by lin only [w]), mx_right z]
where
  add_le' {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by lin only [ha, hb]

theorem share_pos {d : R} (h : 0 < share m d) : 4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d) < 1 := by
  rcases lt_or_ge (4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d)) 1 with k | k
  · exact k
  · have z := zero_le_one (R := R)
    have e : share m d = 0 := by
      unfold share
      rw [mn_right (by lin only [k, z]), mx_left (by lin only [k])]
    rw [e] at h; exact (lt_irrefl _ h).elim

theorem pos_of_share {d : R} (h : 0 < share m d) : 0 < d := by
  have a := share_pos h
  have b := nat_nonneg (R := R) m
  have z := zero_lt_one (R := R)
  have bb := mul_nonneg b b
  rcases lt_or_ge 0 d with k | k
  · exact k
  · have c1 := mul_nonneg b (show 0 ≤ -d by lin only [k])
    have c2 := mul_nonneg bb (show 0 ≤ -d by lin only [k])
    exact (show False by lin only [a, b, bb, c1, c2, k, z]).elim

end Readings


/-! ## The potential

Fix a slow number `ν` on the group. The potential of a position and a group element is a number
that changes along a step by at most the travel of the two readings. -/

section Potential

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

open Classical in
/-- The potential in the lower half without the share of the switch. Along the roof of a room
it goes straight from one end to the other. -/
noncomputable def base (n m : Nat) (x : Nat → G) (ν : G → R) (P : Co → R) (g : G) : R :=
  if P .y = 1 ∧ roomAt n m (P .x) < n then
    (1 - part n m (P .x)) * ν (g * (if nat (col m 0 (roomAt n m (P .x))) < P .x then x (roomAt n m (P .x)) else 1)⁻¹) +
      part n m (P .x) * ν (g * (if nat (col m 0 (roomAt n m (P .x))) < P .x then x (roomAt n m (P .x)) else 1)⁻¹ * x (roomAt n m (P .x)))
  else ν g

open Classical in
/-- The potential. -/
noncomputable def pot (n m : Nat) (S : Nat → Nat → Bool) (x : Nat → G) (ν : G → R) (P : Co → R) (g : G) : R :=
  if Low P then (1 - share m (P .d)) * base n m x ν P g + share m (P .d) * ν (g * (count n m S x P P)⁻¹) else ν g

open Classical in
/-- What one convex piece has to satisfy. -/
theorem piece_step {x : Nat → G} {ν : G → R} {N : R} (hN : nat n ≤ N) {A : (Co → R) → Prop} (f : (Co → R) → G) (B : (Co → R) → G → R)
    (one : ∀ P Q, A P → A Q → Low P → Low Q →
      (f P)⁻¹ * f Q = if P .y = 1 ∧ Q .y = 1 then (roofs n m x P)⁻¹ * roofs n m x Q else 1)
    (two : ∀ P Q, A P → A Q → Low P → 0 < share m (Q .d) → count n m S x P Q = f P)
    (same : ∀ P g, A P → base n m x ν P (g * f P) = B P g)
    (near : ∀ P g, A P → gap (B P g) (ν g) ≤ nat n)
    {P Q : Co → R} (hP : A P) (hQ : A Q) (flat : ∀ g, gap (B P g) (B Q g) ≤ gap (side n m P) (side n m Q)) (g : G) :
    gap (pot n m S x ν P g) (pot n m S x ν Q (g * rough n m S x P Q)) ≤
      gap (side n m P) (side n m Q) + gap (lift' m N P) (lift' m N Q) := by
  have high : ∀ {Q : Co → R}, ¬ Low Q → share m (Q .d) = 1 := fun q => share_high (Classical.byContradiction q)
  have key : rough n m S x P Q = (if Low P then f P else 1)⁻¹ * (if Low Q then f Q else 1) := by
    unfold rough
    by_cases p : Low P
    · by_cases q : Low Q
      · rw [if_pos p, if_pos q, if_pos p, if_pos q, one P Q hP hQ p q]
      · rw [if_pos p, if_neg q, if_pos p, if_neg q, two P Q hP hQ p (by rw [high q]; exact zero_lt_one)]; exact (Grp.mul_one _).symm
    · by_cases q : Low Q
      · rw [if_neg p, if_pos q, if_neg p, if_pos q, two Q P hQ hP q (by rw [high p]; exact zero_lt_one)]; grp
      · rw [if_neg p, if_neg q, if_neg p, if_neg q]; grp
  have val : ∀ T g, A T → pot n m S x ν T (g * (if Low T then f T else 1)) =
      (1 - share m (T .d)) * B T g + share m (T .d) * ν g := by
    intro T g hT
    unfold pot
    by_cases q : Low T
    · rw [if_pos q, if_pos q, same T g hT]
      rcases lt_or_ge 0 (share m (T .d)) with s | s
      · rw [two T T hT hT q s]
        have e : g * f T * (f T)⁻¹ = g := by grp
        rw [e]
      · have e : share m (T .d) = 0 := Num.le_antisymm' _ _ s (share_bounds _).1
        rw [e]; ring
    · rw [if_neg q, if_neg q, high q, Grp.mul_one]; ring
  have e1 : g = g * (if Low P then f P else 1)⁻¹ * (if Low P then f P else 1) := by grp
  have e2 : g * rough n m S x P Q = g * (if Low P then f P else 1)⁻¹ * (if Low Q then f Q else 1) := by rw [key]; grp
  rw [e2, show pot n m S x ν P g = pot n m S x ν P (g * (if Low P then f P else 1)⁻¹ * (if Low P then f P else 1)) from congrArg _ e1]
  generalize g * (if Low P then f P else 1)⁻¹ = h
  rw [val P h hP, val Q h hQ]
  have s1 := share_bounds (m := m) (P .d)
  have a := gap_ge (B P h) (B Q h)
  have b := flat h
  have c := gap_ge (B Q h) (ν h)
  have d := near Q h hQ
  have G1 : ∀ s s' : R, N * gap s s' ≤ gap (N * s) (N * s') := by
    intro s s'
    have k := gap_ge (N * s) (N * s')
    unfold gap at k ⊢
    by_cases u : s ≤ s'
    · rw [if_pos u]; lin only [k.2]
    · rw [if_neg u]; lin only [k.1]
  have l := G1 (share m (P .d)) (share m (Q .d))
  have r := gap_ge (share m (P .d)) (share m (Q .d))
  have r0 := gap_nonneg (share m (P .d)) (share m (Q .d))
  have q0 := gap_nonneg (B P h) (B Q h)
  have p1 := mul_nonneg (sub_nonneg hN) r0
  unfold lift'
  generalize share m (P .d) = s at *
  generalize share m (Q .d) = s' at *
  generalize B P h = u at *
  generalize B Q h = u' at *
  generalize ν h = v at *
  have w1 := mul_nonneg (sub_nonneg s1.2) (sub_nonneg a.1)
  have w2 := mul_nonneg (sub_nonneg s1.2) (sub_nonneg a.2)
  have w3 := mul_nonneg s1.1 q0
  have y1 := mul_nonneg (sub_nonneg r.1) (show 0 ≤ nat n - (u' - v) by lin only [c.1, d])
  have y2 := mul_nonneg (sub_nonneg r.2) (show 0 ≤ nat n + (u' - v) by lin only [c.2, d])
  have y3 := mul_nonneg (sub_nonneg r.1) (show 0 ≤ nat n + (u' - v) by lin only [c.2, d])
  have y4 := mul_nonneg (sub_nonneg r.2) (show 0 ≤ nat n - (u' - v) by lin only [c.1, d])
  exact gap_le (by lin only [w1, w3, y1, y2, b, l, p1]) (by lin only [w2, w3, y3, y4, b, l, p1])

end Potential

end OneBodyPrices
