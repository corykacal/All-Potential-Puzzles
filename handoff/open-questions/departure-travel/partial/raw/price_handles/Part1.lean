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

end TwoSliders
