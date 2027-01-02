-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
prelude
import Init

/-!
Price bounds for pressing a sampled play onto an inner diamond.
A frame stores the ordinary control readings z and the height h, which is
the distance of progress from its middle. Its level is mass z + h.
For a radius R at most every level, the pressed reading w is the multiple
of z with mass max (R - h) 0. The defining equation is written without
division. All amounts are integers, or rationals after clearing
denominators. Nothing here refers to topology or to continuous variation.
-/

namespace InnerDiamond

variable {C : Type}

def mag (x : Int) : Int := if 0 ≤ x then x else -x

theorem mag_nonneg (x : Int) : 0 ≤ mag x := by unfold mag; split <;> omega
theorem le_mag (x : Int) : x ≤ mag x := by unfold mag; split <;> omega
theorem neg_le_mag (x : Int) : -x ≤ mag x := by unfold mag; split <;> omega
theorem mag_add (x y : Int) : mag (x + y) ≤ mag x + mag y := by
  unfold mag; split <;> split <;> split <;> omega
theorem mag_sub (x y : Int) : mag (x - y) ≤ mag x + mag y := by
  unfold mag; split <;> split <;> split <;> omega
theorem mag_of_nonneg {x : Int} (h : 0 ≤ x) : mag x = x := by unfold mag; split <;> omega
theorem mag_of_nonpos {x : Int} (h : x ≤ 0) : mag x = -x := by unfold mag; split <;> omega

theorem mag_scale {k : Int} (hk : 0 ≤ k) (x : Int) : mag (k * x) = k * mag x := by
  by_cases h : 0 ≤ x
  · rw [mag_of_nonneg h, mag_of_nonneg (Int.mul_nonneg hk h)]
  · have hx : x ≤ 0 := by omega
    have hn : 0 ≤ k * (-x) := Int.mul_nonneg hk (by omega)
    rw [Int.mul_neg] at hn
    rw [mag_of_nonpos hx, mag_of_nonpos (by omega), Int.mul_neg]

def mass : List C → (C → Int) → Int
  | [], _ => 0
  | i :: rest, f => f i + mass rest f

theorem mass_add (cs : List C) (f g : C → Int) :
    mass cs (fun i => f i + g i) = mass cs f + mass cs g := by
  induction cs with
  | nil => rfl
  | cons i cs ih => simp only [mass, ih]; omega

theorem mass_sub (cs : List C) (f g : C → Int) :
    mass cs (fun i => f i - g i) = mass cs f - mass cs g := by
  induction cs with
  | nil => rfl
  | cons i cs ih => simp only [mass, ih]; omega

theorem mass_scale (cs : List C) (k : Int) (f : C → Int) :
    mass cs (fun i => k * f i) = k * mass cs f := by
  induction cs with
  | nil => simp [mass]
  | cons i cs ih => simp only [mass, ih, Int.mul_add]

theorem mass_mono (cs : List C) {f g : C → Int} (h : ∀ i, f i ≤ g i) :
    mass cs f ≤ mass cs g := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons i cs ih => have := h i; simp only [mass]; omega

theorem mass_nonneg (cs : List C) {f : C → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ mass cs f := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons i cs ih => have := h i; simp only [mass]; omega

/-- Summed change of all readings. -/
def gap (cs : List C) (f g : C → Int) : Int := mass cs (fun i => mag (f i - g i))

theorem gap_nonneg (cs : List C) (f g : C → Int) : 0 ≤ gap cs f g :=
  mass_nonneg cs (fun _ => mag_nonneg _)

theorem mass_change (cs : List C) (f g : C → Int) :
    mag (mass cs f - mass cs g) ≤ gap cs f g := by
  unfold gap
  induction cs with
  | nil => simp [mass, mag]
  | cons i cs ih =>
    have a := mag_add (f i - g i) (mass cs f - mass cs g)
    have e : f i - g i + (mass cs f - mass cs g) = f i + mass cs f - (g i + mass cs g) := by omega
    rw [e] at a
    simp only [mass]
    omega

theorem gap_comm (cs : List C) (f g : C → Int) : gap cs f g = gap cs g f := by
  unfold gap
  have e : (fun i => mag (f i - g i)) = (fun i => mag (g i - f i)) := by
    funext i; unfold mag; split <;> split <;> omega
  rw [e]

/-- One sampled pose with its pressed reading. -/
structure Frame (cs : List C) (R : Int) where
  z : C → Int
  h : Int
  w : C → Int
  z_nonneg : ∀ i, 0 ≤ z i
  w_nonneg : ∀ i, 0 ≤ w i
  outside : R ≤ mass cs z + h
  pressed : ∀ i, mass cs z * w i = (if h ≤ R then R - h else 0) * z i
  size : mass cs w = if h ≤ R then R - h else 0

variable {cs : List C} {R : Int}

def level (a : Frame cs R) : Int := mass cs a.z + a.h

/-- A family of numbers of one weak sign has total size equal to the size of its sum. -/
theorem same_sign (cs : List C) (f : C → Int) (h : (∀ i, 0 ≤ f i) ∨ (∀ i, f i ≤ 0)) :
    mass cs (fun i => mag (f i)) = mag (mass cs f) := by
  rcases h with h | h
  · rw [mag_of_nonneg (mass_nonneg cs h)]
    have e : (fun i => mag (f i)) = f := by funext i; exact mag_of_nonneg (h i)
    rw [e]
  · have n : 0 ≤ mass cs (fun i => 0 - f i) := mass_nonneg cs (fun i => by have := h i; omega)
    have z : mass cs (fun _ : C => (0 : Int)) = 0 := by
      have := mass_scale cs 0 (fun _ : C => (0 : Int))
      simpa using this
    rw [mass_sub, z] at n
    rw [mag_of_nonpos (by omega)]
    have e : (fun i => mag (f i)) = (fun i => 0 - f i) := by
      funext i; rw [mag_of_nonpos (h i)]; omega
    rw [e, mass_sub, z]; omega

theorem gap_zero_left (a b : Frame cs R) (ha : mass cs a.w = 0) :
    gap cs a.w b.w ≤ mass cs b.w := by
  have h : gap cs a.w b.w ≤ mass cs (fun i => a.w i + b.w i) :=
    mass_mono cs (fun i => by
      have p := mag_sub (a.w i) (b.w i)
      rw [mag_of_nonneg (a.w_nonneg i), mag_of_nonneg (b.w_nonneg i)] at p
      exact p)
  rw [mass_add] at h
  omega

/-- If one frame is pressed to an axis, the new charge is covered. -/
theorem step_axis (a b : Frame cs R) (ha : R ≤ a.h) :
    gap cs a.w b.w ≤ gap cs a.z b.z + mag (level a - level b) := by
  have sa := a.size
  have za : mass cs a.w = 0 := by rw [sa]; split <;> omega
  have g := gap_zero_left a b za
  have sb := b.size
  have c := mass_change cs a.z b.z
  have c1 := le_mag (mass cs a.z - mass cs b.z)
  have c2 := neg_le_mag (mass cs a.z - mass cs b.z)
  have r1 := le_mag (level a - level b)
  have q := mag_nonneg (level a - level b)
  unfold level at r1 q ⊢
  split at sb <;> omega

/-- Main increment bound. Pressing costs no more than the original change
of the readings together with the original change of level. -/
theorem step (a b : Frame cs R) :
    gap cs a.w b.w ≤ gap cs a.z b.z + mag (level a - level b) := by
  by_cases ha : R ≤ a.h
  · exact step_axis a b ha
  by_cases hb : R ≤ b.h
  · have h := step_axis b a hb
    have e : mag (level a - level b) = mag (level b - level a) := by
      unfold mag; split <;> split <;> omega
    rw [gap_comm cs a.w, gap_comm cs a.z, e]; exact h
  have pa : ∀ i, mass cs a.z * a.w i = (R - a.h) * a.z i := by
    intro i; have := a.pressed i; rw [if_pos (by omega)] at this; exact this
  have pb : ∀ i, mass cs b.z * b.w i = (R - b.h) * b.z i := by
    intro i; have := b.pressed i; rw [if_pos (by omega)] at this; exact this
  have sb : mass cs b.w = R - b.h := by have := b.size; rw [if_pos (by omega)] at this; exact this
  have oa := a.outside
  have ob := b.outside
  generalize hA : mass cs a.z = A at *
  generalize hB : mass cs b.z = B at *
  generalize hp : R - a.h = p at *
  generalize hq : R - b.h = q at *
  have Apos : 0 < A := by omega
  have Bpos : 0 < B := by omega
  have sgn : (∀ i, 0 ≤ p * b.z i - A * b.w i) ∨ (∀ i, p * b.z i - A * b.w i ≤ 0) := by
    have key : ∀ i, B * (p * b.z i - A * b.w i) = (p * B - A * q) * b.z i := by
      intro i
      have h1 : B * (A * b.w i) = A * (q * b.z i) := by
        rw [Int.mul_left_comm, pb i]
      rw [Int.mul_sub, h1, Int.sub_mul, Int.mul_left_comm B p, Int.mul_assoc, Int.mul_assoc]
    by_cases s : 0 ≤ p * B - A * q
    · left; intro i
      have k := Int.mul_nonneg s (b.z_nonneg i)
      rw [← key i] at k
      exact Int.le_of_mul_le_mul_left (by simpa using k) Bpos
    · right; intro i
      have k := Int.mul_nonneg (show 0 ≤ -(p * B - A * q) by omega) (b.z_nonneg i)
      rw [Int.neg_mul, ← key i] at k
      exact Int.le_of_mul_le_mul_left (show B * _ ≤ B * 0 by rw [Int.mul_zero]; omega) Bpos
  have tot : mass cs (fun i => mag (p * b.z i - A * b.w i)) = mag (p * B - A * q) := by
    rw [same_sign cs _ sgn, mass_sub, mass_scale, mass_scale, hB, sb]
  have big : A * gap cs a.w b.w ≤ p * gap cs a.z b.z + mag (p * B - A * q) := by
    unfold gap
    rw [← tot, ← mass_scale, ← mass_scale, ← mass_add]
    apply mass_mono
    intro i
    rw [← mag_scale (by omega : 0 ≤ A), ← mag_scale (by omega : 0 ≤ p)]
    have e : A * (a.w i - b.w i) = p * (a.z i - b.z i) + (p * b.z i - A * b.w i) := by
      rw [Int.mul_sub, pa i, Int.mul_sub]; omega
    rw [e]; exact mag_add _ _
  have lev : level a - level b = (A - p) - (B - q) := by unfold level; omega
  have cross : p * B - A * q = A * ((B - q) - (A - p)) + (A - p) * (A - B) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have := Int.mul_comm B p
    have := Int.mul_comm A p
    omega
  have bound : mag (p * B - A * q) ≤ A * mag (level a - level b) + (A - p) * gap cs a.z b.z := by
    have m := mag_add (A * ((B - q) - (A - p))) ((A - p) * (A - B))
    rw [← cross, mag_scale (by omega : 0 ≤ A), mag_scale (by omega : 0 ≤ A - p)] at m
    have e : mag ((B - q) - (A - p)) = mag (level a - level b) := by
      rw [lev]; unfold mag; split <;> split <;> omega
    rw [e] at m
    have c := mass_change cs a.z b.z
    rw [hA, hB] at c
    have := Int.mul_le_mul_of_nonneg_left c (show 0 ≤ A - p by omega)
    omega
  have fin : A * gap cs a.w b.w ≤ A * (gap cs a.z b.z + mag (level a - level b)) := by
    rw [Int.mul_add]
    rw [Int.sub_mul] at bound
    omega
  exact Int.le_of_mul_le_mul_left fin Apos

/-- Summed changes along a list of later frames, starting from a given one. -/
def walk {A : Type} (d : A → A → Int) : A → List A → Int
  | _, [] => 0
  | a, b :: rest => d a b + walk d b rest

def last {A : Type} : A → List A → A
  | a, [] => a
  | _, b :: rest => last b rest

def readings (a b : Frame cs R) : Int := gap cs a.z b.z
def pressings (a b : Frame cs R) : Int := gap cs a.w b.w
def levels (a b : Frame cs R) : Int := mag (level a - level b)
def heights (a b : Frame cs R) : Int := mag (a.h - b.h)

theorem path_step (a : Frame cs R) (l : List (Frame cs R)) :
    walk pressings a l ≤ walk readings a l + walk levels a l := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons b l ih =>
    have s := step a b
    have t := ih b
    simp only [walk, pressings, readings, levels] at *
    omega

theorem walk_end (f : Frame cs R → Int) (d : Frame cs R → Frame cs R → Int)
    (h : ∀ a b, mag (f a - f b) ≤ d a b) (a : Frame cs R) (l : List (Frame cs R)) :
    mag (f a - f (last a l)) ≤ walk d a l := by
  induction l generalizing a with
  | nil => simp [walk, last, mag]
  | cons b l ih =>
    have s := h a b
    have t := ih b
    have u := mag_add (f a - f b) (f b - f (last b l))
    have e : f a - f b + (f b - f (last b l)) = f a - f (last b l) := by omega
    rw [e] at u
    simp only [walk, last]
    omega

theorem walk_append {A : Type} (d : A → A → Int) (a : A) (l m : List A) :
    walk d a (l ++ m) = walk d a l + walk d (last a l) m := by
  induction l generalizing a with
  | nil => simp [walk, last]
  | cons b l ih =>
    have h := ih b
    show d a b + walk d b (l ++ m) = d a b + walk d b l + walk d (last b l) m
    omega

/-- A stretch before the first low frame, all pressed to the axis. -/
theorem axis_still (a : Frame cs R) (l : List (Frame cs R))
    (ha : R ≤ a.h) (hl : ∀ b ∈ l, R ≤ b.h) : walk pressings a l = 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have hb := hl b (by simp)
    have g := gap_zero_left a b (by rw [a.size]; split <;> omega)
    have n := gap_nonneg cs a.w b.w
    have sb : mass cs b.w = 0 := by rw [b.size]; split <;> omega
    have t := ih b hb (fun c hc => hl c (List.mem_cons_of_mem _ hc))
    simp only [walk, pressings] at *
    omega

/-- Each end of a play repays one full drop from the outer level H to R.
The axis stretch runs from an end at height H to a frame at height R. -/
theorem end_gain {H : Int} (a : Frame cs R) (l : List (Frame cs R))
    (ha : a.h = H) (za : mass cs a.z = 0) (hR : R ≤ H) (hl : ∀ b ∈ l, R ≤ b.h)
    (he : (last a l).h = R) :
    walk pressings a l + (H - R) ≤ walk readings a l + walk levels a l := by
  have s := axis_still a l (by omega) hl
  have p := walk_end (fun a => mass cs a.z) readings (fun a b => mass_change cs a.z b.z) a l
  have q := walk_end level levels (fun a b => Int.le_refl _) a l
  have p2 := neg_le_mag (mass cs a.z - mass cs (last a l).z)
  have q1 := le_mag (level a - level (last a l))
  have ea : level a = H := by unfold level; omega
  have eb : level (last a l) = mass cs (last a l).z + R := by unfold level; omega
  rw [ea, eb] at q1 q
  simp only at p
  omega

/-- The mirror estimate at the far end. -/
theorem end_gain' {H : Int} (a : Frame cs R) (l : List (Frame cs R))
    (ha : a.h = R) (hl : ∀ b ∈ l, R ≤ b.h)
    (he : (last a l).h = H) (ze : mass cs (last a l).z = 0) :
    walk pressings a l + (H - R) ≤ walk readings a l + walk levels a l := by
  have s := axis_still a l (by omega) hl
  have p := walk_end (fun a => mass cs a.z) readings (fun a b => mass_change cs a.z b.z) a l
  have q := walk_end level levels (fun a b => Int.le_refl _) a l
  have p1 := le_mag (mass cs a.z - mass cs (last a l).z)
  have q2 := neg_le_mag (level a - level (last a l))
  have ea : level a = mass cs a.z + R := by unfold level; omega
  have eb : level (last a l) = H := by unfold level; omega
  rw [ea, eb] at q2 q
  simp only at p
  omega

/-- Full play. `l` leads to a frame at height R, `n` leaves the last one. -/
theorem pressed_play {H : Int} (a : Frame cs R) (l m n : List (Frame cs R))
    (ha : a.h = H) (za : mass cs a.z = 0) (hR : R ≤ H)
    (hl : ∀ b ∈ l, R ≤ b.h) (e1 : (last a l).h = R)
    (e2 : (last (last a l) m).h = R) (hn : ∀ b ∈ n, R ≤ b.h)
    (e3 : (last (last (last a l) m) n).h = H)
    (z3 : mass cs (last (last (last a l) m) n).z = 0) :
    walk pressings a (l ++ (m ++ n)) + 2 * (H - R) ≤
      walk readings a (l ++ (m ++ n)) + walk levels a (l ++ (m ++ n)) := by
  have g1 := end_gain a l ha za hR hl e1
  have g2 := path_step (last a l) m
  have g3 := end_gain' (last (last a l) m) n e2 hn e3 z3
  simp only [walk_append]
  omega

/-- The bill of the pressed play, with readings at price d, level at
price c and progress at price P, is at most the original bill. V, W, L
are the variations of readings, pressed readings and level, Y that of
twice the progress. -/
theorem pressed_price {P d c V W L Y D : Int} (hd : 0 ≤ d) (hc : d ≤ c)
    (play : W + 2 * D ≤ V + L) (drop : 2 * D ≤ L) :
    P * Y + d * W + c * (2 * D) ≤ P * Y + d * V + c * L := by
  have h1 := Int.mul_le_mul_of_nonneg_left play hd
  have h2 := Int.mul_le_mul_of_nonneg_left drop (show 0 ≤ c - d by omega)
  rw [Int.mul_add, Int.mul_add] at h1
  rw [Int.sub_mul, Int.sub_mul] at h2
  omega

/-- Three traverses with both turns within k of a pole ray, on a diamond
of radius R inside outer level H. The angular bill M is then at least
(P + d) (6 R - 4 k). If k / R is at most half of (2 P + 3 d - c) / (P + d),
shrinking the same angular path to radius S, with angular bill N, never
raises the whole bill. -/
theorem lower_radius {P d c M N H R S k : Int} (hR : 0 < R) (hS : S ≤ R)
    (arcs : (P + d) * (6 * R - 4 * k) ≤ M)
    (near : 2 * ((P + d) * k) ≤ (2 * P + 3 * d - c) * R)
    (shrunk : R * N = S * M) :
    N + 2 * (P + c) * (H - S) ≤ M + 2 * (P + c) * (H - R) := by
  have e : (P + d) * (6 * R - 4 * k) = 6 * (P * R) + 6 * (d * R) - 4 * ((P + d) * k) := by
    rw [Int.mul_sub, Int.mul_left_comm, Int.mul_left_comm (P + d) 4 k, Int.add_mul P d R]; omega
  have f : (2 * P + 3 * d - c) * R = 2 * (P * R) + 3 * (d * R) - c * R := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  have g : 2 * (P + c) * R = 2 * (P * R) + 2 * (c * R) := by
    rw [Int.mul_assoc, Int.add_mul]; omega
  have low : 2 * (P + c) * R ≤ M := by omega
  have k1 := Int.mul_le_mul_of_nonneg_left low (show 0 ≤ R - S by omega)
  have k2 : R * (2 * (P + c) * (R - S)) ≤ R * (M - N) := by
    have a : R * (2 * (P + c) * (R - S)) = (R - S) * (2 * (P + c) * R) := by
      rw [Int.mul_comm R, Int.mul_comm (2 * (P + c)) (R - S), Int.mul_assoc]
    rw [a, Int.mul_sub R M N, shrunk]
    rw [Int.sub_mul R S M] at k1
    exact k1
  have k3 := Int.le_of_mul_le_mul_left k2 hR
  rw [Int.mul_sub] at k3 ⊢
  rw [Int.mul_sub]
  omega

/-- At any larger apex price three full traverses are cheaper than
reaching the central pose. With p = 2P this is c > p + 3d. -/
theorem three_before_center {P d c : Int} :
    3 * (2 * P + 2 * d) < 2 * P + 2 * c ↔ 2 * P + 3 * d < c := by omega

end InnerDiamond
#print axioms InnerDiamond.pressed_play
#print axioms InnerDiamond.pressed_price
#print axioms InnerDiamond.lower_radius
#print axioms InnerDiamond.three_before_center
#print axioms InnerDiamond.step
