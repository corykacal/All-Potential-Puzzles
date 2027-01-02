s=open('body3.txt').read()
s=s.replace("theorem seat_step {N : Int} (hN : 0 < N) (i : Nat) :","theorem seat_step {N : Int} (hN : 0 < N) (i : Nat)\n    (h3 : st N (i / 4) % 3 = 0) :")
s=s.replace("wt]; sorry","wt]; omega")
s+='''
theorem word_zero (N : Int) (j : Nat) : word N (4 * j) = A := by
  have : 4 * j % 4 = 0 := by omega
  simp only [word, this]

/-- For laps of any desired length the cheaper device has a play `q` such that
every play `p` of the dearer one costs at least 100 per crossing more, up to
20 in total. Here `q` has denominator `N` and `p` any denominator `M`. -/
theorem nearly (k : Nat) :
    ∃ (n : Nat) (w : Nat → L) (N : Int) (q : Nat → Pt), k ≤ n ∧ Lap n w ∧ 0 < N ∧
      Route (Cheap N) n w q ∧ ∀ M, 0 < M → ∀ p, Route (Dear M) n w p →
        M * (100 * N * n + bill q n) ≤ N * bill p n + 20 * M * N := by
  let K := k + 1
  let n := 4 * K
  let N : Int := 10 * 3 ^ K
  have p3 : ∀ b : Nat, (1 : Int) ≤ 3 ^ b := by
    intro b
    induction b with
    | zero => decide
    | succ b ih => rw [Int.pow_succ]; omega
  have hN : 0 < N := by have := p3 K; simp only [N]; omega
  have hn : 0 < n := by simp only [n, K]; omega
  have dv : ∀ i, i < n → st N (i / 4) % 3 = 0 := by
    intro i hi
    obtain ⟨c, e⟩ := st_div K (i / 4) (by simp only [n] at hi; omega)
    have : K - i / 4 = K - i / 4 - 1 + 1 := by simp only [n] at hi; omega
    rw [this, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm] at e
    simp only [N]; omega
  have wn : word N n = word N 0 := by rw [word_zero N K]; rfl
  have nxt : ∀ i, (i + 1) % n = (i % n + 1) % n := by intro i; simp [Nat.add_mod]
  have wnx : ∀ i, word N ((i + 1) % n) = word N (i % n + 1) := by
    intro i
    have := Nat.mod_lt i hn
    rw [nxt]
    by_cases h : i % n + 1 = n
    · rw [h, Nat.mod_self, wn]
    · rw [Nat.mod_eq_of_lt (by omega : i % n + 1 < n)]
  let w : Nat → L := fun i => word N (i % n)
  let q : Nat → Pt := fun i => pose N (i % n)
  have one : ∀ i, ty (w i) (w (i + 1)) = 1 := by
    intro i
    simp only [w]; rw [wnx]
    exact (seat_step hN _ (dv _ (Nat.mod_lt _ hn))).1
  have per : ∀ i, (i + n) % n = i % n := fun i => Nat.add_mod_right i n
  have w0 : w n = w 0 := by simp only [w, Nat.mod_self, Nat.zero_mod]
  refine ⟨n, w, N, q, by simp only [n, K]; omega, ⟨hn, fun i => by simp only [w, per], ?_⟩, hN,
    ⟨fun i => by simp only [q, per], ?_⟩, ?_⟩
  · intro i e
    have := one i
    rw [← e] at this
    revert this; cases w i <;> decide
  · intro i
    have hi := Nat.mod_lt i hn
    have d := dv _ hi
    obtain ⟨c, e⟩ := st_div K (i % n / 4) (by simp only [n] at hi ⊢; omega)
    obtain ⟨r1, r2⟩ := st_range hN (i % n / 4)
    have c4 : i % n % 4 = 0 ∨ i % n % 4 = 1 ∨ i % n % 4 = 2 ∨ i % n % 4 = 3 := by omega
    refine seat_ok r1 r2 (by simp only [N]; omega) e ?_ ?_ <;>
      (simp only [word]; rcases c4 with c4 | c4 | c4 | c4 <;> simp only [c4] <;>
        (try split) <;> simp <;> omega)
  · intro M hM p hp
    have lowP := dear_sum w0 one hp
    let S : Int := sum (fun i => wt (w i) (w (i + 1))) n
    have lowP : M * S ≤ bill p n := lowP
    let V : Nat → Int := fun i =>
      val (word N i) (st N (i / 4)) + (if i = n then 20 * N else 0)
    have hq : bill q n ≤ N * S + -(100 * N) * n + 20 * N := by
      have h : bill q n ≤ sum (fun i =>
          N * wt (w i) (w (i + 1)) + -(100 * N) + V (i + 1) + -1 * V i) n := by
        refine sum_le fun i hi => ?_
        have a := (seat_step hN i (dv i hi)).2
        have m : i % n = i := Nat.mod_eq_of_lt hi
        have wi : w i = word N i := by simp only [w, m]
        have wj : w (i + 1) = word N (i + 1) := by simp only [w]; rw [wnx, m]
        have qi : q i = pose N i := by simp only [q, m]
        have n1 : ¬ i = n := by omega
        rw [Int.mul_sub] at a
        simp only [wi, wj, qi, V, if_neg n1]
        by_cases j : i + 1 = n
        · have qj : q (i + 1) = pose N 0 := by simp only [q, j, Nat.mod_self]
          have e1 : pose N (i + 1) = (2 * st N K, -2 * st N K) := by
            have : n / 4 = K := by simp only [n]; omega
            simp only [pose, j, wn, this]; rfl
          have e2 : pose N 0 = (2 * N, -2 * N) := rfl
          obtain ⟨r1, r2⟩ := st_range hN K
          have tri : dist (pose N i) (pose N 0) ≤ dist (pose N i) (pose N (i + 1)) + 20 * N := by
            rw [e1, e2]
            generalize pose N i = u
            simp only [dist, ab]; omega
          rw [qj, if_pos j]; omega
        · have qj : q (i + 1) = pose N (i + 1) := by
            simp only [q]; rw [Nat.mod_eq_of_lt (by omega : i + 1 < n)]
          rw [qj, if_neg j]; omega
      have t := sum_shift V n
      have v0 : V 0 = -2 * N := by
        have : ¬ 0 = n := by omega
        simp only [V, if_neg this]; simp [word, val, pot, st]
      have vn : V n ≤ 18 * N := by
        have a := (st_range hN (n / 4)).1
        have : val (word N n) (st N (n / 4)) = -2 * st N (n / 4) := by rw [wn]; rfl
        simp only [V, this, if_true]; omega
      simp only [sum_add, sum_mul, sum_const] at h
      simp only [S]; omega
    have a := Int.mul_le_mul_of_nonneg_left hq (Int.le_of_lt hM)
    have b := Int.mul_le_mul_of_nonneg_left lowP (Int.le_of_lt hN)
    have c1 := Int.neg_mul (100 * N) n
    rw [c1, Int.mul_add, Int.mul_add, Int.mul_neg] at a
    rw [Int.mul_add, Int.mul_assoc 20 M N, ← Int.mul_left_comm M 20 N]
    have c2 := Int.mul_left_comm M N S
    omega

'''
open('body3.txt','w').write(s)
