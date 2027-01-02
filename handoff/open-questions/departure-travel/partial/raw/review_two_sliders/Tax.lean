-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Two sliders and an optimum that no repeating route attains

Six triangular openings in the plane on each of two devices. A lap is a closed
word without equal neighbors. Each device moves from opening to opening in the
order of the lap and pays the Manhattan length. All poses with rational
coordinates are covered: a pose with common denominator `N` is stored as the
integer point that is `N` times as large.

`never` : on every lap the dearer device pays less than 100 per crossing more
than the cheaper one, if it plays well.
`nearly` : on suitable long laps the difference is at least 100 per crossing
minus 20 in total, no matter how the dearer device plays.
-/

namespace TwoSliders

inductive L | A | B | C | D | F | G
open L

abbrev Pt := Int × Int

def ab (x : Int) : Int := max x (-x)
def dist (p q : Pt) : Int := ab (q.1 - p.1) + ab (q.2 - p.2)

/-- `p / N` lies in the triangle with corners `u v t`. -/
def Hull (N : Int) (u v t p : Pt) : Prop :=
  ∃ a b c : Int, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = N ∧
    p.1 = u.1 * a + v.1 * b + t.1 * c ∧ p.2 = u.2 * a + v.2 * b + t.2 * c

/-- Openings of the dearer device. -/
def Dear (N : Int) : L → Pt → Prop
  | A => Hull N (80, 0) (120, 0) (100, -1)
  | B => Hull N (200, 80) (200, 120) (201, 100)
  | C => Hull N (80, 200) (120, 200) (100, 201)
  | D => Hull N (0, 80) (0, 120) (-1, 100)
  | F => Hull N (30, 250) (70, 250) (50, 251)
  | G => Hull N (-50, 130) (-50, 170) (-51, 150)

/-- Openings of the cheaper device. -/
def Cheap (N : Int) : L → Pt → Prop
  | A => Hull N (2, -2) (12, -12) (1, -3)
  | B => Hull N (2, 102) (12, 112) (1, 103)
  | C => Hull N (97, 102) (91, 106) (98, 103)
  | D => Hull N (97, -4) (91, -12) (98, -5)
  | F => Hull N (196, 106) (192, 112) (197, 107)
  | G => Hull N (196, -2) (192, -4) (197, -3)

/-- Corners of a box around each opening: left, right, bottom, top. -/
def dearBox : L → Int × Int × Int × Int
  | A => (80, 120, -1, 0) | B => (200, 201, 80, 120) | C => (80, 120, 200, 201)
  | D => (-1, 0, 80, 120) | F => (30, 70, 250, 251) | G => (-51, -50, 130, 170)

def cheapBox : L → Int × Int × Int × Int
  | A => (1, 12, -12, -2) | B => (1, 12, 102, 112) | C => (91, 98, 102, 106)
  | D => (91, 98, -12, -4) | F => (192, 197, 106, 112) | G => (192, 197, -4, -2)

def InBox (N : Int) (b : Int × Int × Int × Int) (p : Pt) : Prop :=
  b.1 * N ≤ p.1 ∧ p.1 ≤ b.2.1 * N ∧ b.2.2.1 * N ≤ p.2 ∧ p.2 ≤ b.2.2.2 * N

theorem dear_box {N : Int} {X : L} {p : Pt} (h : Dear N X p) : InBox N (dearBox X) p := by
  cases X <;> (obtain ⟨a, b, c, _, _, _, _, h1, h2⟩ := h
               simp only at h1 h2; simp only [InBox, dearBox]; omega)

theorem cheap_box {N : Int} {X : L} {p : Pt} (h : Cheap N X p) : InBox N (cheapBox X) p := by
  cases X <;> (obtain ⟨a, b, c, _, _, _, _, h1, h2⟩ := h
               simp only at h1 h2; simp only [InBox, cheapBox]; omega)

/-- Different openings of one device are disjoint. -/
theorem dear_apart {N : Int} (hN : 0 < N) {X Y : L} {p : Pt}
    (h : Dear N X p) (k : Dear N Y p) : X = Y := by
  have h := dear_box h
  have k := dear_box k
  cases X <;> cases Y <;> first
    | rfl
    | (exfalso; simp only [InBox, dearBox] at h k; omega)

theorem cheap_apart {N : Int} (hN : 0 < N) {X Y : L} {p : Pt}
    (h : Cheap N X p) (k : Cheap N Y p) : X = Y := by
  have h := cheap_box h
  have k := cheap_box k
  cases X <;> cases Y <;> first
    | rfl
    | (exfalso; simp only [InBox, cheapBox] at h k; omega)

def Lap (n : Nat) (w : Nat → L) : Prop :=
  0 < n ∧ (∀ i, w (i + n) = w i) ∧ ∀ i, w i ≠ w (i + 1)

def Route (g : L → Pt → Prop) (n : Nat) (w : Nat → L) (x : Nat → Pt) : Prop :=
  (∀ i, x (i + n) = x i) ∧ ∀ i, g (w i) (x i)

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum f n + f n

/-- Length of one lap, including the step back to its start. -/
def bill (x : Nat → Pt) (n : Nat) : Int := sum (fun i => dist (x i) (x (i + 1))) n

theorem ab_ge (x : Int) : x ≤ ab x ∧ -x ≤ ab x := by simp only [ab]; omega
theorem ab_or (x : Int) : ab x = x ∨ ab x = -x := by simp only [ab]; omega

/-! ## Sums -/

theorem sum_le {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have := ih (fun i hi => h i (by omega)); have := h n (by omega)
    simp only [sum]; omega

theorem sum_add (f g : Nat → Int) (n : Nat) :
    sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_mul (c : Int) (f : Nat → Int) (n : Nat) :
    sum (fun i => c * f i) n = c * sum f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Int.mul_add]

theorem sum_const (c : Int) (n : Nat) : sum (fun _ => c) n = c * n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Int.ofNat_succ, Int.mul_add, Int.mul_one]

theorem sum_shift (f : Nat → Int) (n : Nat) :
    sum (fun i => f (i + 1)) n + f 0 = sum f n + f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum]; omega

theorem sum_zero {f : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i ≤ 0)
    (s : 0 ≤ sum f n) : ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h1 : sum f n ≤ 0 := by
      have := sum_le (g := fun _ => 0) (fun i hi => h i (Nat.lt_succ_of_lt hi))
      rw [sum_const] at this; omega
    have h2 := h n (by omega)
    simp only [sum] at s
    intro i hi
    by_cases e : i = n
    · subst e; omega
    · exact ih (fun i hi => h i (by omega)) (by omega) i (by omega)

/-! ## Single steps -/

/-- 1 for a forward step, -1 for its reverse, 0 for all other pairs. -/
def ty : L → L → Int
  | A, B => 1 | B, C => 1 | C, D => 1 | D, A => 1 | B, F => 1 | F, G => 1 | G, A => 1
  | B, A => -1 | C, B => -1 | D, C => -1 | A, D => -1 | F, B => -1 | G, F => -1 | A, G => -1
  | _, _ => 0

/-- Distance between the middles of two openings of the dearer device. -/
def wt : L → L → Int
  | A, B => 200 | B, C => 200 | C, D => 200 | D, A => 200 | B, F => 300 | F, G => 200 | G, A => 300
  | B, A => 200 | C, B => 200 | D, C => 200 | A, D => 200 | F, B => 300 | G, F => 200 | A, G => 300
  | A, C => 200 | C, A => 200 | B, D => 200 | D, B => 200 | A, F => 300 | F, A => 300
  | B, G => 300 | G, B => 300 | C, F => 100 | F, C => 100 | D, G => 100 | G, D => 100
  | C, G => 200 | G, C => 200 | D, F => 200 | F, D => 200
  | _, _ => 0

/-- Pose of the dearer device, moved by `t` from the middle. -/
def place : L → Int → Pt
  | A, t => (100 + t, 0) | B, t => (200, 100 + t) | C, t => (100 - t, 200)
  | D, t => (0, 100 - t) | F, t => (50 - t, 250) | G, t => (-50, 150 - t)

/-- The reading of a pose of the cheaper device. -/
def rd (N : Int) : L → Pt → Int
  | A, p => (p.1 - p.2) / 4
  | B, p => (p.1 + p.2 - 100 * N) / 4
  | C, p => (p.2 - p.1) / 5
  | D, p => (100 * N - p.1 - p.2) / 7
  | F, p => (100 * N + p.2 - p.1) / 10
  | G, p => (200 * N - p.1 - p.2) / 6

/-- Potential of a reading. -/
def pot : L → Int → Int
  | A, r => -2 * r | B, r => 2 * r | C, r => -3 * r
  | D, r => 3 * r | F, r => -4 * r | G, r => 4 * r

/-- Mismatch of two readings on a forward step. -/
def err : L → L → Int → Int → Int
  | D, A, x, y => ab (y - 2 * x)
  | B, F, x, y => ab (3 * y - x)
  | _, _, x, y => ab (y - x)

theorem pot_bound {N : Int} {X : L} {p : Pt} (h : Cheap N X p) :
    -12 * N ≤ pot X (rd N X p) ∧ pot X (rd N X p) ≤ 12 * N ∧ N ≤ rd N X p := by
  cases X <;> (obtain ⟨a, b, c, _, _, _, _, h1, h2⟩ := h
               simp only at h1 h2; simp only [pot, rd]; omega)

set_option linter.unusedVariables false in
theorem cheap_step {N : Int} {X Y : L} {p q : Pt} (e : ty X Y = 1)
    (h : Cheap N X p) (k : Cheap N Y q) :
    N * (wt X Y - 100) + pot Y (rd N Y q) - pot X (rd N X p)
      + err X Y (rd N X p) (rd N Y q) ≤ dist p q := by
  have d1 := ab_ge (q.1 - p.1)
  have d2 := ab_ge (q.2 - p.2)
  simp only [dist]
  generalize ab (q.1 - p.1) = u at d1 ⊢
  generalize ab (q.2 - p.2) = v at d2 ⊢
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | (obtain ⟨a, b, c, _, _, _, _, h1, h2⟩ := h
       obtain ⟨a', b', c', _, _, _, _, k1, k2⟩ := k
       simp only at h1 h2 k1 k2
       simp only [pot, rd, wt, err]
       generalize hx : (_ / _ : Int) = x
       generalize hy : (_ / _ : Int) = y
       first
       | (rcases ab_or (y - x) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (x - y) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (y - 2 * x) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (x - 2 * y) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (3 * y - x) with z | z <;> rw [z] <;> omega)
       | (rcases ab_or (3 * x - y) with z | z <;> rw [z] <;> omega))

theorem cheap_other {N : Int} {X Y : L} {p q : Pt} (e : ty X Y = 0)
    (h : Cheap N X p) (k : Cheap N Y q) : N * (wt X Y - 48) ≤ dist p q := by
  have h := cheap_box h
  have k := cheap_box k
  have d1 := ab_ge (q.1 - p.1)
  have d2 := ab_ge (q.2 - p.2)
  simp only [dist]
  generalize ab (q.1 - p.1) = u at d1 ⊢
  generalize ab (q.2 - p.2) = v at d2 ⊢
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | (simp only [InBox, cheapBox] at h k; simp only [wt]; omega)

theorem dist_comm (p q : Pt) : dist p q = dist q p := by simp only [dist, ab]; omega

theorem ty_rev {X Y : L} (e : ty X Y = -1) : ty Y X = 1 := by
  cases X <;> cases Y <;> first | rfl | exact absurd e (by decide)

theorem wt_rev (X Y : L) : wt X Y = wt Y X := by cases X <;> cases Y <;> rfl

theorem ty_cases (X Y : L) : ty X Y = 1 ∨ ty X Y = -1 ∨ ty X Y = 0 := by
  cases X <;> cases Y <;> simp [ty]

/-- Twice the pose, as a pose with denominator two. -/
def dbl (p : Pt) : Pt := (2 * p.1, 2 * p.2)

theorem dist_dbl (p q : Pt) : dist (dbl p) (dbl q) = 2 * dist p q := by
  have h : ∀ x y : Int, ab (2 * x - 2 * y) = 2 * ab (x - y) := by
    intro x y; simp only [ab]; omega
  simp only [dist, dbl, h]; omega

theorem dear_step {X Y : L} (s t : Int) (e : ty X Y = 1)
    (hs : -20 ≤ s ∧ s ≤ 20) (ht : -20 ≤ t ∧ t ≤ 20) :
    dist (place X s) (place Y t) = wt X Y + t - s := by
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | (simp only [place, dist, ab, wt]; omega)

theorem dear_other (X Y : L) (e : ty X Y = 0) :
    dist (place X 0) (place Y 0) = wt X Y := by
  cases X <;> cases Y <;> first
    | (exact absurd e (by decide))
    | decide

theorem dear_place (X : L) (t : Int) (h : t = -20 ∨ t = 0 ∨ t = 20) :
    Dear 2 X (dbl (place X t)) := by
  rcases h with rfl | rfl | rfl <;> cases X <;>
    first
    | exact ⟨2, 0, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 1, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩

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
theorem no_match {n : Nat} {W : Nat → L} {r : Nat → Int} (hn : 0 < n)
    (h0 : 0 < full (W 0) (r 0))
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

#print axioms TwoSliders.never
#print axioms TwoSliders.nearly
#print axioms TwoSliders.dear_apart
#print axioms TwoSliders.cheap_apart
