-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import P4

namespace OneBodyPrices
open OneBodyLoops

section Bound

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

open Classical in
/-- The roof of one room. Both positions lie in the same half of it. -/
theorem roof_step {x : Nat → G} {ν : G → R} {N : R} (hν : Slow n x ν) (hN : nat n ≤ N) {j p : Nat} (hj : j ≤ m) (hp : p < n)
    (hS : S j p = true) {P Q : Co → R}
    (hP : In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P)
    (hQ : In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list Q)
    (half' : ∃ s, On s (lf 2 0 0 0 0 0 (-(nat (col m 0 p) + nat (col m (m+1) p)))) P ∧
      On s (lf 2 0 0 0 0 0 (-(nat (col m 0 p) + nat (col m (m+1) p)))) Q) (g : G) :
    gap (pot n m S x ν P g) (pot n m S x ν Q (g * rough n m S x P Q)) ≤
      gap (side n m P) (side n m Q) + gap (lift' m N P) (lift' m N Q) := by
  have z := zero_lt_one (R := R)
  have low : ∀ P : Co → R, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P →
      P .y = 1 ∧ nat (col m 0 p) ≤ P .x ∧ P .x ≤ nat (col m (m+1) p) := fun P h =>
    have h := in_box.mp h
    ⟨Num.le_antisymm' _ _ h.2.2.2.2.1 h.2.2.2.1, h.2.1, h.2.2.1⟩
  have at' : ∀ P : Co → R, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P → roomAt n m (P .x) = p :=
    fun P h => roomAt_eq hp (low P h).2
  have cut : ∀ (P : Co → R) (c : Nat → Prop), c p → nat (col m 0 p) ≤ P .x → P .x ≤ nat (col m (m+1) p) →
      pr x (fun q => c q ∧ nat (col m 0 q) < P .x) n = pr x c p * (if nat (col m 0 p) < P .x then x p else 1) := by
    intro P c hc a b
    have o (q : Nat) := room_order (m := m) (q := q) a b
    rw [pr_cut n hp fun q h _ u => (o q).2 h u.2]
    have e1 : pr x (fun q => c q ∧ nat (col m 0 q) < P .x) p = pr x c p :=
      pr_congr _ fun q h => ⟨fun u => u.1, fun u => ⟨u, (o q).1 h⟩⟩
    have e2 : (c p ∧ nat (col m 0 p) < P .x) = (nat (col m 0 p) < P .x) := propext ⟨fun u => u.2, fun u => ⟨hc, u⟩⟩
    rw [e1, e2]
  have all : ∀ P : Co → R, roofs n m x P = pr x (fun q => True ∧ nat (col m 0 q) < P .x) n := fun P =>
    pr_congr _ fun q _ => ⟨fun u => ⟨trivial, u⟩, fun u => u.2⟩
  have iw : 0 ≤ Fld.inv (nat (m+1) : R) := le_of_lt (inv_pos (nat_pos m))
  have t01 : ∀ P : Co → R, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P →
      0 ≤ part n m (P .x) ∧ part n m (P .x) ≤ 1 := by
    intro P h
    have l := low P h
    have w := width (R := R) (m := m) p
    unfold part
    rw [at' P h]
    refine ⟨mul_nonneg (by lin only [l.2.1]) iw, ?_⟩
    have k := mul_nonneg (show 0 ≤ nat (m+1) - (P .x - nat (col m 0 p)) by lin only [l.2.2, w]) iw
    lin only [k, inv_width (R := R) (m := m)]
  have val : ∀ (P : Co → R) (g : G), In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P →
      base n m x ν P (g * pr x (fun q => S j q = true ∧ nat (col m 0 q) < P .x) n) =
        (1 - part n m (P .x)) * ν (g * pr x (fun q => S j q = true) p) +
          part n m (P .x) * ν (g * pr x (fun q => S j q = true) p * x p) := by
    intro P g h
    have l := low P h
    rw [cut P (fun q => S j q = true) hS l.2.1 l.2.2]
    unfold base
    rw [at' P h, if_pos ⟨l.1, hp⟩]
    generalize (if nat (col m 0 p) < P .x then x p else 1) = b
    have e : g * (pr x (fun q => S j q = true) p * b) * b⁻¹ = g * pr x (fun q => S j q = true) p := by grp
    rw [e]
  refine piece_step hN (A := In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list)
    (fun P => pr x (fun q => S j q = true ∧ nat (col m 0 q) < P .x) n)
    (fun P g => (1 - part n m (P .x)) * ν (g * pr x (fun q => S j q = true) p) +
          part n m (P .x) * ν (g * pr x (fun q => S j q = true) p * x p))
    (fun P Q hP hQ _ _ => ?_) (fun P Q hP hQ _ q => ?_) (fun P g h => val P g h) (fun P g h => ?_) hP hQ (fun g => ?_) g
  · have a := low P hP
    have b := low Q hQ
    have e1 := cut P (fun q => S j q = true) hS a.2.1 a.2.2
    have e2 := cut Q (fun q => S j q = true) hS b.2.1 b.2.2
    have e3 := cut P (fun _ => True) trivial a.2.1 a.2.2
    have e4 := cut Q (fun _ => True) trivial b.2.1 b.2.2
    show (pr x (fun q => S j q = true ∧ nat (col m 0 q) < P .x) n)⁻¹ *
      pr x (fun q => S j q = true ∧ nat (col m 0 q) < Q .x) n = _
    rw [if_pos ⟨a.1, b.1⟩, all P, all Q, e1, e2, e3, e4]
    grp
  · have a := low P hP
    rw [count_page' hj (in_box.mp hQ).1 q]
    refine pr_congr _ fun k _ => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_, .inl ⟨a.1, h.2⟩⟩⟩
    · rcases h.2.2 with ⟨_, u⟩ | ⟨u, _⟩
      · exact u
      · exact (u a.1).elim
    · intro u
      rw [a.1] at u
      exact (show False by lin only [u, bottom_low (R := R) m, z]).elim
  · have a := gap_ge (ν (g * pr x (fun q => S j q = true) p)) (ν g)
    have a' := slow_pr hν g (fun q => S j q = true) p (Nat.le_of_lt hp)
    have b := hν (g * pr x (fun q => S j q = true) p) p hp
    have t := t01 P h
    have pn := nat_lt (R := R) hp
    beta_reduce
    generalize ν (g * pr x (fun q => S j q = true) p) = u at *
    generalize ν (g * pr x (fun q => S j q = true) p * x p) = u' at *
    generalize ν g = v at *
    generalize part n m (P .x) = s at *
    have w1 := mul_nonneg (sub_nonneg t.2) (show 0 ≤ nat n - (u - v) by lin only [a.1, a', pn, z])
    have w2 := mul_nonneg t.1 (show 0 ≤ nat n - (u' - v) by lin only [a.1, a', pn, b.1])
    have w3 := mul_nonneg (sub_nonneg t.2) (show 0 ≤ nat n + (u - v) by lin only [a.2, a', pn, z])
    have w4 := mul_nonneg t.1 (show 0 ≤ nat n + (u' - v) by lin only [a.2, a', pn, b.2])
    exact gap_le (by lin only [w1, w2]) (by lin only [w3, w4])
  · have b := hν (g * pr x (fun q => S j q = true) p) p hp
    have tP := t01 P hP
    have tQ := t01 Q hQ
    have lP := low P hP
    have lQ := low Q hQ
    have w := width (R := R) (m := m) p
    have sval : ∀ T : Co → R, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list T →
        side n m T = mn (part n m (T .x)) (1 - part n m (T .x)) := by
      intro T h
      have t := t01 T h
      unfold side tent
      rw [at' T h, if_pos hp, (low T h).1, mx_right (zero_le_one)]
      refine mn_left ?_
      rcases Num.le_total' (part n m (T .x)) (1 - part n m (T .x)) with k | k
      · rw [mn_left k]; exact t.2
      · rw [mn_right k]; lin only [t.1]
    have same : gap (part n m (P .x)) (part n m (Q .x)) ≤ gap (side n m P) (side n m Q) := by
      rw [sval P hP, sval Q hQ]
      have iv := inv_width (R := R) (m := m)
      obtain ⟨s, sP, sQ⟩ := half'
      have e (T : Co → R) : lf 2 0 0 0 0 0 (-(nat (col m 0 p) + nat (col m (m+1) p))) T = 2 * (T .x - nat (col m 0 p)) - nat (m+1) := by
        unfold lf; rw [w]; ring
      unfold On at sP sQ
      rw [e] at sP sQ
      cases s
      · have hP' : part n m (P .x) ≤ 1 - part n m (P .x) := by
          unfold part; rw [at' P hP]
          have k := mul_nonneg (show 0 ≤ nat (m+1) - 2 * (P .x - nat (col m 0 p)) by simp only [Bool.false_eq_true, if_false] at sP; lin only [sP]) iw
          lin only [k, iv]
        have hQ' : part n m (Q .x) ≤ 1 - part n m (Q .x) := by
          unfold part; rw [at' Q hQ]
          have k := mul_nonneg (show 0 ≤ nat (m+1) - 2 * (Q .x - nat (col m 0 p)) by simp only [Bool.false_eq_true, if_false] at sQ; lin only [sQ]) iw
          lin only [k, iv]
        rw [mn_left hP', mn_left hQ']; exact le_refl _
      · have hP' : 1 - part n m (P .x) ≤ part n m (P .x) := by
          unfold part; rw [at' P hP]
          have k := mul_nonneg (show 0 ≤ 2 * (P .x - nat (col m 0 p)) - nat (m+1) by simp only [if_true] at sP; exact sP) iw
          lin only [k, iv]
        have hQ' : 1 - part n m (Q .x) ≤ part n m (Q .x) := by
          unfold part; rw [at' Q hQ]
          have k := mul_nonneg (show 0 ≤ 2 * (Q .x - nat (col m 0 p)) - nat (m+1) by simp only [if_true] at sQ; exact sQ) iw
          lin only [k, iv]
        rw [mn_right hP', mn_right hQ']
        have k := gap_ge (1 - part n m (P .x)) (1 - part n m (Q .x))
        exact gap_le (by lin only [k.2]) (by lin only [k.1])
    refine Num.le_trans' _ _ _ ?_ same
    have k := gap_ge (part n m (P .x)) (part n m (Q .x))
    have k0 := gap_nonneg (part n m (P .x)) (part n m (Q .x))
    beta_reduce
    generalize ν (g * pr x (fun q => S j q = true) p) = u at *
    generalize ν (g * pr x (fun q => S j q = true) p * x p) = u' at *
    generalize part n m (P .x) = s at *
    generalize part n m (Q .x) = s' at *
    generalize gap s s' = e at *
    have b1 : 0 ≤ 1 - (u' - u) := by lin only [b.1]
    have b2 : 0 ≤ 1 + (u' - u) := by lin only [b.2]
    have y1 := mul_nonneg (sub_nonneg k.1) b1
    have y2 := mul_nonneg (sub_nonneg k.2) b2
    have y3 := mul_nonneg (sub_nonneg k.1) b2
    have y4 := mul_nonneg (sub_nonneg k.2) b1
    exact gap_le (by lin only [y3, y4]) (by lin only [y1, y2])

end Bound

end OneBodyPrices
