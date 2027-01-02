-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Part1
namespace TwoSliders
open L
/-! ## No lap reaches 100 -/

/-- Shift of the dearer device at a visit with step types `s` before and `s'` after. -/
def mv (s s' : Int) : Int := if s = 1 ∧ s' = -1 then -20 else if s = -1 ∧ s' = 1 then 20 else 0

theorem mv_or (s s' : Int) : mv s s' = -20 ∨ mv s s' = 0 ∨ mv s s' = 20 := by
  simp only [mv]; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-- Share of an arriving step that is charged to the visit. -/
def inn (N s t k : Int) : Int :=
  if s = 1 then N * t - k else if s = -1 then k - N * t else -26 * N

/-- Share of a leaving step that is charged to the visit. -/
def out (N s t k : Int) : Int :=
  if s = 1 then k - N * t else if s = -1 then N * t - k else -26 * N

def slack (X Y : L) (x y : Int) : Int :=
  if ty X Y = 1 then err X Y x y else if ty X Y = -1 then err Y X y x else 0

theorem err_nonneg (X Y : L) (x y : Int) : 0 ≤ err X Y x y := by
  have h : ∀ z : Int, 0 ≤ ab z := by intro z; simp only [ab]; omega
  cases X <;> cases Y <;> exact h _

theorem slack_nonneg (X Y : L) (x y : Int) : 0 ≤ slack X Y x y := by
  simp only [slack]; split
  · exact err_nonneg ..
  · split
    · exact err_nonneg ..
    · exact Int.le_refl _

theorem visit {N s s' k : Int} (hN : 0 < N) (hs : s = 1 ∨ s = -1 ∨ s = 0)
    (hs' : s' = 1 ∨ s' = -1 ∨ s' = 0) (h1 : -12 * N ≤ k) (h2 : k ≤ 12 * N) :
    inn N s (mv s s') k + out N s' (mv s s') k ≤ 0 ∧
    (inn N s (mv s s') k + out N s' (mv s s') k = 0 → s' = s ∧ s ≠ 0) := by
  rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;>
    simp [inn, out, mv] <;> omega

theorem step {N : Int} {X Y : L} {p q : Pt} {t u : Int} (hp : Cheap N X p) (hq : Cheap N Y q)
    (ht : t = -20 ∨ t = 0 ∨ t = 20) (hu : u = -20 ∨ u = 0 ∨ u = 20)
    (z : ty X Y = 0 → t = 0 ∧ u = 0) :
    N * dist (place X t) (place Y u) - dist p q - 100 * N
      ≤ inn N (ty X Y) u (pot Y (rd N Y q)) + out N (ty X Y) t (pot X (rd N X p))
        - slack X Y (rd N X p) (rd N Y q) := by
  rcases ty_cases X Y with e | e | e
  · have h1 := cheap_step e hp hq
    have h2 := dear_step t u e (by omega) (by omega)
    rw [h2]; simp only [inn, out, slack, e, if_true]
    rw [Int.mul_sub, Int.mul_add]; rw [Int.mul_sub] at h1; omega
  · have e' := ty_rev e
    have h1 := cheap_step e' hq hp
    have h2 := dear_step u t e' (by omega) (by omega)
    rw [dist_comm] at h1 h2
    rw [h2]
    have n1 : ¬ ((-1 : Int) = 1) := by decide
    simp only [inn, out, slack, e, if_true, if_neg n1]
    rw [Int.mul_sub, Int.mul_add]; rw [Int.mul_sub] at h1; omega
  · obtain ⟨rfl, rfl⟩ := z e
    have h1 := cheap_other e hp hq
    rw [dear_other X Y e]
    have n1 : ¬ ((0 : Int) = 1) := by decide
    have n2 : ¬ ((0 : Int) = -1) := by decide
    simp only [inn, out, slack, e, if_neg n1, if_neg n2]
    rw [Int.mul_sub] at h1; omega

def ht : L → Nat
  | A => 0 | B => 1 | C => 2 | D => 3 | F => 2 | G => 3

/-- Reading on the common scale. -/
def full : L → Int → Int
  | F, r => 3 * r | G, r => 3 * r | _, r => r

theorem ab_zero {x : Int} (h : ab x = 0) : x = 0 := by simp only [ab] at h; omega

theorem match_step {X Y : L} {x y : Int} (e : ty X Y = 1) (h : err X Y x y = 0) :
    (ht Y = ht X + 1 ∧ full Y y = full X x) ∨
    (ht X = ht Y + 3 ∧ (full Y y = 2 * full X x ∨ 3 * full Y y = full X x)) := by
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | (simp only [err] at h; have h' := ab_zero h; simp [ht, full]; omega)

theorem powers {a b : Nat} (h : (3 : Int) ^ b = 2 ^ a) : a = 0 ∧ b = 0 := by
  have odd : ∀ b : Nat, (3 : Int) ^ b % 2 = 1 := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih => rw [Int.pow_succ]; omega
  have big : ∀ b : Nat, (1 : Int) ≤ 3 ^ b := by
    intro b
    induction b with
    | zero => decide
    | succ b ih => rw [Int.pow_succ]; omega
  cases a with
  | succ a => have := odd b; rw [h, Int.pow_succ] at this; omega
  | zero =>
    cases b with
    | zero => exact ⟨rfl, rfl⟩
    | succ b => have := big b; rw [Int.pow_succ] at h; simp at h; omega

/-- Exact matching all the way around a one-way lap would give `2^a = 3^b`. -/
theorem no_match {n : Nat} {W : Nat → L} {r : Nat → Int} (hn : 0 < n) (h0 : 0 < full (W 0) (r 0))
    (hW : W n = W 0) (hr : r n = r 0)
    (h : (∀ i, i < n → ty (W i) (W (i + 1)) = 1 ∧ err (W i) (W (i + 1)) (r i) (r (i + 1)) = 0) ∨
         (∀ i, i < n → ty (W (i + 1)) (W i) = 1 ∧ err (W (i + 1)) (W i) (r (i + 1)) (r i) = 0)) :
    False := by
  have fin : ∀ a b : Nat, full (W 0) (r 0) * 3 ^ b = full (W 0) (r 0) * 2 ^ a → a = 0 ∧ b = 0 :=
    fun a b e => powers (Int.eq_of_mul_eq_mul_left (by omega) e)
  rcases h with h | h
  · have inv : ∀ i, i ≤ n → ∃ a b : Nat,
        full (W i) (r i) * 3 ^ b = full (W 0) (r 0) * 2 ^ a ∧
        ht (W i) + 4 * (a + b) = ht (W 0) + i := by
      intro i
      induction i with
      | zero => intro _; exact ⟨0, 0, rfl, rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨a, b, e1, e2⟩ := ih (by omega)
        obtain ⟨t, m⟩ := h i (by omega)
        rcases match_step t m with ⟨k, m⟩ | ⟨k, m | m⟩
        · exact ⟨a, b, by rw [m, e1], by omega⟩
        · refine ⟨a + 1, b, ?_, by omega⟩
          rw [m, Int.mul_assoc, e1, Int.pow_succ, Int.mul_left_comm, Int.mul_comm 2 (2 ^ a)]
        · refine ⟨a, b + 1, ?_, by omega⟩
          rw [← e1, ← m, Int.pow_succ, Int.mul_comm (3 ^ b) 3, ← Int.mul_assoc,
            Int.mul_comm _ 3]
    obtain ⟨a, b, e1, e2⟩ := inv n (Nat.le_refl n)
    rw [hW, hr] at e1; rw [hW] at e2
    have := fin a b e1; omega
  · have inv : ∀ i, i ≤ n → ∃ a b : Nat,
        full (W 0) (r 0) * 3 ^ b = full (W i) (r i) * 2 ^ a ∧
        ht (W i) + i = ht (W 0) + 4 * (a + b) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨0, 0, rfl, rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨a, b, e1, e2⟩ := ih (by omega)
        obtain ⟨t, m⟩ := h i (by omega)
        rcases match_step t m with ⟨k, m⟩ | ⟨k, m | m⟩
        · exact ⟨a, b, by rw [← m, e1], by omega⟩
        · refine ⟨a + 1, b, ?_, by omega⟩
          rw [e1, m, Int.pow_succ, Int.mul_comm (2 ^ a) 2, ← Int.mul_assoc, Int.mul_comm _ 2]
        · refine ⟨a, b + 1, ?_, by omega⟩
          rw [Int.pow_succ, ← Int.mul_assoc, e1, ← m, Int.mul_comm _ 3, Int.mul_assoc]
    obtain ⟨a, b, e1, e2⟩ := inv n (Nat.le_refl n)
    rw [hW, hr] at e1; rw [hW] at e2
    have := fin a b e1; omega

theorem full_pos {X : L} {r : Int} (h : 0 < r) : 0 < full X r := by
  cases X <;> simp only [full] <;> omega

/-- On every lap the dearer device can answer any play of the cheaper one with
less than 100 per crossing more. Its poses `p` have denominator two. -/
theorem never {n : Nat} {w : Nat → L} {N : Int} {q : Nat → Pt} (hw : Lap n w) (hN : 0 < N)
    (hq : Route (Cheap N) n w q) :
    ∃ p, Route (Dear 2) n w p ∧ N * bill p n < 2 * (100 * N * n + bill q n) := by
  obtain ⟨hn, hper, _⟩ := hw
  obtain ⟨qper, hq⟩ := hq
  let s : Nat → Int := fun i => ty (w i) (w (i + 1))
  let t : Nat → Int := fun i => mv (ty (w (i + (n - 1))) (w i)) (s i)
  let k : Nat → Int := fun i => pot (w i) (rd N (w i) (q i))
  let x : Nat → Pt := fun i => place (w i) (t i)
  have wper' : ∀ i, w (i + n + 1) = w (i + 1) := by
    intro i; have := hper (i + 1); rwa [Nat.add_right_comm] at this
  have sper : ∀ i, s (i + n) = s i := by intro i; simp only [s, hper, wper']
  have tper : ∀ i, t (i + n) = t i := by
    intro i
    have : i + n + (n - 1) = i + (n - 1) + n := by omega
    simp only [t, this, hper, sper]
  have tnext : ∀ i, t (i + 1) = mv (s i) (s (i + 1)) := by
    intro i
    have : i + 1 + (n - 1) = i + n := by omega
    simp only [t, this, hper, s]
  have xper : ∀ i, x (i + n) = x i := by intro i; simp only [x, hper, tper]
  refine ⟨fun i => dbl (x i), ⟨fun i => by simp only [xper],
    fun i => dear_place _ _ (mv_or _ _)⟩, ?_⟩
  have hb : bill (fun i => dbl (x i)) n = 2 * bill x n := by
    simp only [bill, dist_dbl, sum_mul]
  rw [hb]
  refine Decidable.byContradiction fun con => ?_
  let U : Nat → Int := fun i => out N (s i) (t i) (k i)
  let Z : Nat → Int := fun i =>
    (N * dist (x i) (x (i + 1)) + -1 * dist (q i) (q (i + 1)) + -(100 * N) + U (i + 1)) + -1 * U i
  have Uper : U n = U 0 := by
    have a := sper 0; have b := tper 0; have c := hper 0; have d := qper 0
    rw [Nat.zero_add] at a b c d
    simp only [U, k, a, b, c, d]
  have zs : ∀ i, Z i ≤ (inn N (s i) (t (i + 1)) (k (i + 1)) + out N (s (i + 1)) (t (i + 1)) (k (i + 1)))
      - slack (w i) (w (i + 1)) (rd N (w i) (q i)) (rd N (w (i + 1)) (q (i + 1))) := by
    intro i
    have h := step (t := t i) (u := t (i + 1)) (hq i) (hq (i + 1)) (mv_or _ _) (mv_or _ _) (by
      intro e
      have e : s i = 0 := e
      constructor
      · simp only [t, e, mv]; simp
      · rw [tnext, e]; simp [mv])
    have e1 : x i = place (w i) (t i) := rfl
    have e2 : x (i + 1) = place (w (i + 1)) (t (i + 1)) := rfl
    have e3 : s i = ty (w i) (w (i + 1)) := rfl
    simp only [Z, U, e1, e2]
    rw [← e3] at h
    simp only [k]
    omega
  have vis : ∀ i, _ := fun i =>
    visit (k := k (i + 1)) hN (ty_cases (w i) (w (i + 1))) (ty_cases (w (i + 1)) (w (i + 1 + 1)))
      (pot_bound (hq (i + 1))).1 (pot_bound (hq (i + 1))).2.1
  have zle : ∀ i, i < n → Z i ≤ 0 := by
    intro i _
    have h1 := zs i; have h2 := (vis i).1
    have h3 := slack_nonneg (w i) (w (i + 1)) (rd N (w i) (q i)) (rd N (w (i + 1)) (q (i + 1)))
    rw [tnext] at h1; simp only [s] at h1; omega
  have tot : sum Z n = N * bill x n - bill q n - 100 * N * n := by
    have h := sum_shift U n
    simp only [Z, sum_add, sum_mul, sum_const, bill]
    have h' := Int.neg_mul (100 * N) n
    omega
  have hz := sum_zero zle (by
    rw [tot]; rw [Int.mul_left_comm] at con; omega)
  have good : ∀ i, i < n → (s (i + 1) = s i ∧ s i ≠ 0) ∧
      slack (w i) (w (i + 1)) (rd N (w i) (q i)) (rd N (w (i + 1)) (q (i + 1))) = 0 := by
    intro i hi
    have h0 := hz i hi
    have h1 := zs i; have h2 := (vis i).1
    have h3 := slack_nonneg (w i) (w (i + 1)) (rd N (w i) (q i)) (rd N (w (i + 1)) (q (i + 1)))
    rw [tnext] at h1; simp only [s] at h1
    exact ⟨(vis i).2 (by omega), by omega⟩
  have same : ∀ i, i ≤ n → s i = s 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [(good i (by omega)).1.1, ih (by omega)]
  have w0 := hper 0; have q0 := qper 0
  rw [Nat.zero_add] at w0 q0
  have pos : 0 < full (w 0) (rd N (w 0) (q 0)) :=
    full_pos (by have := (pot_bound (hq 0)).2.2; omega)
  refine no_match (W := w) (r := fun i => rd N (w i) (q i)) hn pos w0 (by simp only [w0, q0]) ?_
  rcases ty_cases (w 0) (w (0 + 1)) with e | e | e
  · left; intro i hi
    have a : ty (w i) (w (i + 1)) = 1 := (same i (by omega)).trans e
    have b := (good i hi).2
    simp only [slack, a, if_true] at b
    exact ⟨a, b⟩
  · right; intro i hi
    have a : ty (w i) (w (i + 1)) = -1 := (same i (by omega)).trans e
    have b := (good i hi).2
    have n1 : ¬ ((-1 : Int) = 1) := by decide
    simp only [slack, a, if_true, if_neg n1] at b
    exact ⟨ty_rev a, b⟩
  · exact absurd e (good 0 hn).1.2

end TwoSliders
