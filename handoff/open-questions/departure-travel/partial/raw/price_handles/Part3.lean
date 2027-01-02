-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Part2
namespace TwoSliders
open L
/-! ## Laps that come close to 100 -/

/-- Signed shift of a pose of the dearer device. -/
def off (M : Int) : L → Pt → Int
  | A, p => p.1 - 100 * M | B, p => p.2 - 100 * M | C, p => 100 * M - p.1
  | D, p => 100 * M - p.2 | F, p => 50 * M - p.1 | G, p => 150 * M - p.2

theorem dear_low {M : Int} {X Y : L} {p q : Pt} (e : ty X Y = 1)
    (h : Dear M X p) (k : Dear M Y q) : M * wt X Y + off M Y q - off M X p ≤ dist p q := by
  have h := dear_box h
  have k := dear_box k
  have d1 := ab_ge (q.1 - p.1)
  have d2 := ab_ge (q.2 - p.2)
  simp only [dist]
  generalize ab (q.1 - p.1) = u at d1 ⊢
  generalize ab (q.2 - p.2) = v at d2 ⊢
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | (simp only [InBox, dearBox] at h k; simp only [wt, off]; omega)

/-- On a one-way lap every play of the dearer device costs the sum of `wt`. -/
theorem dear_sum {n : Nat} {w : Nat → L} {M : Int} {p : Nat → Pt} (hw : w n = w 0)
    (one : ∀ i, ty (w i) (w (i + 1)) = 1) (hp : Route (Dear M) n w p) :
    M * sum (fun i => wt (w i) (w (i + 1))) n ≤ bill p n := by
  obtain ⟨per, hp⟩ := hp
  let V : Nat → Int := fun i => off M (w i) (p i)
  have h : sum (fun i => M * wt (w i) (w (i + 1)) + V (i + 1) + -1 * V i) n ≤ bill p n :=
    sum_le (fun i _ => by have := dear_low (one i) (hp i) (hp (i + 1)); simp only [V]; omega)
  have p0 := per 0
  rw [Nat.zero_add] at p0
  have V0 : V n = V 0 := by simp only [V, hw, p0]
  have := sum_shift V n
  simp only [sum_add, sum_mul] at h
  omega

/-- Readings at the visits to `A`: double below three, otherwise divide by three. -/
def st (N : Int) : Nat → Int
  | 0 => N
  | j + 1 => if st N j < 3 * N then 2 * st N j else st N j / 3

theorem st_div (K : Nat) : ∀ j, j ≤ K →
    ∃ c : Int, st (10 * 3 ^ K) j = 10 * (3 ^ (K - j) * c) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨1, by simp [st]⟩
  | succ j ih =>
    intro hj
    obtain ⟨c, e⟩ := ih (by omega)
    have e3 : (3 : Int) ^ (K - j) = 3 * 3 ^ (K - (j + 1)) := by
      have : K - j = K - (j + 1) + 1 := by omega
      rw [this, Int.pow_succ, Int.mul_comm]
    simp only [st]
    split
    · refine ⟨3 * (2 * c), ?_⟩
      rw [e, e3, Int.mul_assoc, Int.mul_left_comm _ 3 (2 * c), Int.mul_left_comm _ 2 c]; omega
    · refine ⟨c, ?_⟩
      rw [e, e3, Int.mul_assoc]; omega

theorem st_range {N : Int} (hN : 0 < N) : ∀ j, N ≤ st N j ∧ st N j ≤ 6 * N := by
  intro j
  induction j with
  | zero => simp only [st]; omega
  | succ j ih => simp only [st]; split <;> omega

/-- Letters of the long route. -/
def word (N : Int) (i : Nat) : L :=
  match i % 4 with
  | 0 => A
  | 1 => B
  | 2 => if st N (i / 4) < 3 * N then C else F
  | _ => if st N (i / 4) < 3 * N then D else G

/-- Poses of the cheaper device at reading `a`. -/
def seat (N : Int) : L → Int → Pt
  | A, a => (2 * a, -2 * a) | B, a => (2 * a, 100 * N + 2 * a)
  | C, a => (100 * N - 3 * a, 100 * N + 2 * a) | D, a => (100 * N - 3 * a, -4 * a)
  | F, a => (200 * N - 4 * (a / 3), 100 * N + 6 * (a / 3))
  | G, a => (200 * N - 4 * (a / 3), -2 * (a / 3))

def pose (N : Int) (i : Nat) : Pt := seat N (word N i) (st N (i / 4))

def val : L → Int → Int
  | F, a => -4 * (a / 3) | G, a => 4 * (a / 3) | X, a => pot X a

theorem seat_ok {N a c : Int} {X : L} (h1 : N ≤ a) (h2 : a ≤ 6 * N) (hN : N % 10 = 0)
    (ha : a = 10 * c) (hC : X = C ∨ X = D → a ≤ 3 * N)
    (hF : X = F ∨ X = G → 3 * N ≤ a ∧ a % 3 = 0) : Cheap N X (seat N X a) := by
  cases X
  · exact ⟨N - (a - N) / 5, (a - N) / 5, 0, by omega, by omega, by omega, by omega,
      by simp only [seat]; omega, by simp only [seat]; omega⟩
  · exact ⟨N - (a - N) / 5, (a - N) / 5, 0, by omega, by omega, by omega, by omega,
      by simp only [seat]; omega, by simp only [seat]; omega⟩
  · have := hC (Or.inl rfl)
    exact ⟨N - (a - N) / 2, (a - N) / 2, 0, by omega, by omega, by omega, by omega,
      by simp only [seat]; omega, by simp only [seat]; omega⟩
  · have := hC (Or.inr rfl)
    exact ⟨N - (a - N) / 2, (a - N) / 2, 0, by omega, by omega, by omega, by omega,
      by simp only [seat]; omega, by simp only [seat]; omega⟩
  · have := hF (Or.inl rfl)
    exact ⟨N - (a / 3 - N), a / 3 - N, 0, by omega, by omega, by omega, by omega,
      by simp only [seat]; omega, by simp only [seat]; omega⟩
  · have := hF (Or.inr rfl)
    exact ⟨N - (a / 3 - N), a / 3 - N, 0, by omega, by omega, by omega, by omega,
      by simp only [seat]; omega, by simp only [seat]; omega⟩

/-- One exact step: forward, and priced by the potential. -/
theorem seat_step {N : Int} (hN : 0 < N) (i : Nat)
    (h3 : st N (i / 4) % 3 = 0) :
    ty (word N i) (word N (i + 1)) = 1 ∧
    (dist (pose N i) (pose N (i + 1)) ≤ N * (wt (word N i) (word N (i + 1)) - 100)
      + val (word N (i + 1)) (st N ((i + 1) / 4)) - val (word N i) (st N (i / 4))) := by
  obtain ⟨r1, r2⟩ := st_range hN (i / 4)
  have c : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases c with c | c | c | c
  · have c' : (i + 1) % 4 = 1 := by omega
    have d : (i + 1) / 4 = i / 4 := by omega
    simp only [pose, word, c, c', d]
    refine ⟨rfl, ?_⟩
    simp only [seat, dist, ab, val, pot, wt]; omega
  · have c' : (i + 1) % 4 = 2 := by omega
    have d : (i + 1) / 4 = i / 4 := by omega
    simp only [pose, word, c, c', d]
    split
    · refine ⟨rfl, ?_⟩; simp only [seat, dist, ab, val, pot, wt]; omega
    · refine ⟨rfl, ?_⟩; simp only [seat, dist, ab, val, pot, wt]; omega
  · have c' : (i + 1) % 4 = 3 := by omega
    have d : (i + 1) / 4 = i / 4 := by omega
    simp only [pose, word, c, c', d]
    split
    · refine ⟨rfl, ?_⟩; simp only [seat, dist, ab, val, pot, wt]; omega
    · refine ⟨rfl, ?_⟩; simp only [seat, dist, ab, val, pot, wt]; omega
  · have c' : (i + 1) % 4 = 0 := by omega
    have d : (i + 1) / 4 = i / 4 + 1 := by omega
    simp only [pose, word, c, c', d, st]
    split
    · refine ⟨rfl, ?_⟩; simp only [seat, dist, ab, val, pot, wt]; omega
    · refine ⟨rfl, ?_⟩; simp only [seat, dist, ab, val, pot, wt]; omega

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
    have e3 : (3 : Int) ^ (K - i / 4) = 3 * 3 ^ (K - i / 4 - 1) := by
      have : K - i / 4 = K - i / 4 - 1 + 1 := by simp only [n] at hi; omega
      rw [this, Int.pow_succ, Int.mul_comm]; rfl
    have e : st N (i / 4) = 10 * (3 ^ (K - i / 4) * c) := e
    rw [e3, Int.mul_assoc] at e; omega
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
      (simp only [w, word]; rcases c4 with c4 | c4 | c4 | c4 <;> simp only [c4] <;>
        (try split) <;> simp <;> omega)
  · intro M hM p hp
    have lowP := dear_sum w0 one hp
    obtain ⟨S, hS⟩ : ∃ S, S = sum (fun i => wt (w i) (w (i + 1))) n := ⟨_, rfl⟩
    rw [← hS] at lowP
    obtain ⟨V, hV⟩ : ∃ V : Nat → Int, ∀ i, V i =
      val (word N i) (st N (i / 4)) + (if i = n then 20 * N else 0) := ⟨_, fun _ => rfl⟩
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
        simp only [wi, wj, qi, hV, if_neg n1]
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
        simp only [hV, if_neg this]; simp [word, val, pot, st]
      have vn : V n ≤ 18 * N := by
        have a := (st_range hN (n / 4)).1
        have : val (word N n) (st N (n / 4)) = -2 * st N (n / 4) := by rw [wn]; rfl
        simp only [hV, this, if_true]; omega
      simp only [sum_add, sum_mul, sum_const] at h
      rw [← hS] at h; omega
    have a := Int.mul_le_mul_of_nonneg_left hq (Int.le_of_lt hM)
    have b := Int.mul_le_mul_of_nonneg_left lowP (Int.le_of_lt hN)
    have c1 := Int.neg_mul (100 * N) n
    rw [c1, Int.mul_add, Int.mul_add, Int.mul_neg] at a
    rw [Int.mul_add, Int.mul_assoc 20 M N, ← Int.mul_left_comm M 20 N]
    have c2 := Int.mul_left_comm M N S
    omega

end TwoSliders
