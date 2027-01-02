-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import P3

namespace OneBodyPrices
open OneBodyLoops

/-! ## The pieces of the lower half -/

section Pieces

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

/-- Only the page of the second position counts. -/
theorem count_page' {x : Nat → G} {j : Nat} (hj : j ≤ m) {P Q : Co → R} (h : OfPage j Q) (d : 0 < share m (Q .d)) :
    count n m S x P Q = pr x (fun q => S j q = true ∧ ¬ P .y = bottom m ∧
      ((P .y = 1 ∧ nat (col m 0 q) < P .x) ∨ (¬ P .y = 1 ∧ 2 * nat (col m j q) + 1 < 2 * Q .x))) n := by
  apply pr_congr
  intro q _
  constructor
  · rintro ⟨i, _, h', r⟩
    have e := ofPage_one h' h (pos_of_share d)
    subst e; exact r
  · intro r; exact ⟨j, hj, h, r⟩

/-- No free position lies on the middle line of an open window while the switch is moving. -/
theorem no_center' {j q : Nat} (hj : j ≤ m) (hq : q < n) (hS : S j q = true) {Q : Co → R} (f : Free n m S Q) (h : OfPage j Q)
    (d : Q .d ≤ half 1) (sh : 0 < share m (Q .d)) (y0 : Q .y ≤ 0) (y1 : bottom m + 1 ≤ Q .y) :
    ¬ 2 * Q .x = 2 * nat (col m j q) + 1 := by
  intro c
  have hh := half_half (R := R)
  have z := zero_lt_one (R := R)
  have pos := pos_of_share sh
  rcases free_pt f with ⟨x, y, e, _⟩ | ⟨i, x, y, t, _, t0, _, e, _, r⟩
  · have e' : Q .d = 0 := congrFun (e j) .d
    exact ne_of_lt pos e'.symm
  · have e1 : Q .x = x := congrFun e .x
    have e2 : Q .y = y := congrFun e .y
    have e3 : Q .d = t := congrFun e .d
    have k : i = j := ofPage_one (by rw [e]; rfl) h (by rw [e3]; exact t0)
    subst k
    rw [e1] at c; rw [e2] at y0 y1; rw [e3] at d sh
    have hp := half_pos (R := R)
    rcases r with r | ⟨w, nh⟩
    · exact (show False by lin only [r, hh, z, d, hp]).elim
    · have cl : nat (col m i q) < x := by lin only [c, z]
      have cr : x < nat (col m i q) + 1 := by lin only [c, z]
      have u : y = ceil m (col m i q) x := by
        rcases wall_cases w with ⟨_, _, b⟩ | ⟨b | b, _, _⟩ | ⟨a, _, l, r, b⟩ | ⟨p, _, _, _, _, _, b | b | b⟩
        · exact (show False by lin only [b, y1, z]).elim
        · rw [b] at c
          exact (show False by lin only [c, nat_nonneg (R := R) (col m i q), z]).elim
        · exact (odd_even (R := R) (a := col m i q) (b := n*(m+2)+1) (by rw [nat_succ]; lin only [c, b])).elim
        · rw [← one_column l r cl cr]; exact b
        · exact (odd_even (R := R) (a := col m i q) (b := col m 0 p) (by lin only [c, b])).elim
        · exact (odd_even (R := R) (a := col m i q) (b := col m (m+1) p) (by lin only [c, b])).elim
        · exact (show False by lin only [b, y0, z]).elim
      have st := step_height (R := R) (m := m) (p := q) hj 1 x
      have u' : y + nat i * nat i = 0 := by
        rw [u]; unfold ceil; rw [st]
        have v : 2 * x - (2 * nat (col m i q) + 1) * 1 = 0 := by lin only [c]
        rw [v]; ring
      refine nh q hq hS ?_
      have v1 : 2 * x - (2 * nat (col m i q) + 1) * 1 = 0 := by lin only [c]
      have v2 : 0 ≤ 1 - 2 * t := by lin only [two_half (1 : R), d]
      have v3 : y + nat i * nat i * 1 = 0 := by lin only [u']
      have v4 := share_pos sh
      have i0 := nat_nonneg (R := R) i
      have im := nat_le (R := R) hj
      have m0 := nat_nonneg (R := R) m
      have a1 : 8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t) = 2 * nat i * (1 - 2 * t) := by
        rw [v1]; ring
      have a2 : 2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t = 1 - 2 * t := by
        rw [v3]; ring
      have b1 := mul_nonneg i0 v2
      have b2 := mul_nonneg m0 b1
      have b3 := mul_nonneg (sub_nonneg im) v2
      have b4 := mul_nonneg m0 b3
      have b5 := mul_nonneg m0 v2
      have b6 := mul_nonneg m0 b5
      refine ⟨?_, ?_, u, ?_, ?_, ?_, ?_, ?_⟩
      · show nat (col m i q) * 1 ≤ x; lin only [le_of_lt cl]
      · show x ≤ (nat (col m i q) + 1) * 1; lin only [le_of_lt cr]
      · show 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t)) < 2 * 1
        rw [a1]; lin only [v4, b1, b2, b3, b4, b5, b6, v2, z]
      · show -(2 * 1) < 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t))
        rw [a1]; lin only [b1, b2, z]
      · show 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t) < 2 * 1
        rw [a2]; lin only [v4, b5, b6, v2, z]
      · show -(2 * 1) < 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t)
        rw [a2]; lin only [b5, v2, z]
      · show 2 * (8 * ((nat m + 1) * (nat m + 1))) * (4 * (nat m + 1)) * t < (8 * ((nat m + 1) * (nat m + 1)) * (4 * (nat m + 1)) + 2) * 1
        have b7 := mul_nonneg m0 b6
        lin only [b5, b6, b7, v2, z]

open Classical in
/-- A piece on which the potential does not see the roofs. The value `v` is the count of the piece. -/
theorem flat_step {x : Nat → G} {ν : G → R} {N : R} (hν : Slow n x ν) (hN : nat n ≤ N) {A : (Co → R) → Prop} (c : Nat → Prop)
    (one : ∀ P Q, A P → A Q → P .y = 1 → Q .y = 1 → P .x = Q .x)
    (two : ∀ P Q, A P → A Q → Low P → 0 < share m (Q .d) → count n m S x P Q = pr x c n)
    (same : ∀ P g, A P → base n m x ν P g = ν g) {P Q : Co → R} (hP : A P) (hQ : A Q) (g : G) :
    gap (pot n m S x ν P g) (pot n m S x ν Q (g * rough n m S x P Q)) ≤
      gap (side n m P) (side n m Q) + gap (lift' m N P) (lift' m N Q) := by
  refine piece_step hN (A := A) (fun _ => pr x c n) (fun _ g => ν (g * pr x c n)) (fun P Q hP hQ _ _ => ?_) two
    (fun P g hP => same P _ hP) (fun P g _ => slow_pr hν g c n (Nat.le_refl _)) hP hQ (fun g => ?_) g
  · by_cases h : P .y = 1 ∧ Q .y = 1
    · rw [if_pos h]
      have e : roofs n m x P = roofs n m x Q := by unfold roofs; rw [one P Q hP hQ h.1 h.2]
      rw [e]; grp
    · rw [if_neg h]; grp
  · exact Num.le_trans' _ _ _ (gap_le (by lin only []) (by lin only [])) (gap_nonneg _ _)

theorem base_low {x : Nat → G} {ν : G → R} {P : Co → R} (h : ¬ P .y = 1) (g : G) : base n m x ν P g = ν g :=
  if_neg fun k => h k.1

theorem base_none {x : Nat → G} {ν : G → R} {P : Co → R} (h : ∀ p, p < n → ¬ InRoom m p (P .x)) (g : G) :
    base n m x ν P g = ν g := by
  refine if_neg fun k => ?_
  rw [roomAt_none h] at k
  exact Nat.lt_irrefl _ k.2

theorem width (p : Nat) : (nat (col m (m+1) p) : R) = nat (col m 0 p) + nat (m+1) := by
  have e : col m (m+1) p = col m 0 p + (m+1) := by unfold col; omega
  rw [e, nat_add]

theorem inv_width : nat (m+1) * Fld.inv (nat (m+1)) = (1 : R) := Fld.mul_inv' _ (fun k => ne_of_lt (nat_pos m) k.symm)

theorem col_ne {p : Nat} : (nat (col m 0 p) : R) < nat (col m (m+1) p) := by
  rw [width]; lin only [nat_pos (R := R) m]

open Classical in
theorem base_left {x : Nat → G} {ν : G → R} {P : Co → R} {p : Nat} (hp : p < n) (h : P .x = nat (col m 0 p)) (g : G) :
    base n m x ν P g = ν g := by
  by_cases y : P .y = 1
  · have r : roomAt n m (P .x) = p := roomAt_eq hp ⟨le_of_eq h.symm, by rw [h]; exact le_of_lt col_ne⟩
    unfold base part
    rw [r, if_pos ⟨y, hp⟩, h, if_neg (lt_irrefl _), Grp.inv_one, Grp.mul_one]
    lin only []
  · exact base_low y g

open Classical in
theorem base_right {x : Nat → G} {ν : G → R} {P : Co → R} {p : Nat} (hp : p < n) (h : P .x = nat (col m (m+1) p)) (g : G) :
    base n m x ν P g = ν g := by
  by_cases y : P .y = 1
  · have r : roomAt n m (P .x) = p := roomAt_eq hp ⟨by rw [h]; exact le_of_lt col_ne, le_of_eq h⟩
    unfold base part
    rw [r, if_pos ⟨y, hp⟩, h, if_pos col_ne]
    have e : g * (x p)⁻¹ * x p = g := by grp
    have w : (nat (col m (m+1) p) - nat (col m 0 p)) * Fld.inv (nat (m+1)) = (1 : R) := by
      rw [width, ← inv_width (m := m)]; ring
    rw [e, w]
    lin only []
  · exact base_low y g

end Pieces

end OneBodyPrices
