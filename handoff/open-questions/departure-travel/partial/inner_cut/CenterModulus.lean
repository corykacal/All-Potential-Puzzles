-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-
Unfinished. This file does not compile yet with Lean 4.12.0.
It imports proofs/InnerDiamond.lean. Compile that first, in the folder that holds both files:
  lean -o InnerDiamond.olean InnerDiamond.lean
  LEAN_PATH=. lean CenterModulus.lean
The import is not the only problem. Three proofs fail as they stand:
  press_near        the last omega in the helper `axis` lacks a fact it needs
  center_modulus    the rewriting step that proves `f1`
  three_arcs        the omega that proves `R0`, in the case of a negative radius
Lean reported no error in the other theorems, but none of them counts as checked
until the whole file compiles.
-/
import InnerDiamond

/-!
Explicit bounds for the glued deformation of research/universal/inner_cut.md
near plays that touch the top of their inner diamond and later its bottom.
There the cut time and the label lose their meaning. The bounds show that the
part that depends on them has size at most the radius T, and that T, the two
radial terms and the waiting clock move by explicit multiples of the distance
of the two plays. The last part proves the three-traverse bound and the spoke
bound for sampled paths. All amounts are integers, or rationals after clearing
denominators. A play is sampled at the times 0, ..., n. Nothing here refers to
topology.
-/

namespace CenterModulus
open InnerDiamond

variable {C : Type}

/-- Positive part. -/
def pos (x : Int) : Int := if 0 ≤ x then x else 0

def low (x y : Int) : Int := if x ≤ y then x else y
def high (x y : Int) : Int := if x ≤ y then y else x

theorem mag_le {x d : Int} (h1 : x ≤ d) (h2 : -x ≤ d) : mag x ≤ d := by
  unfold mag; split <;> omega
theorem of_mag {x d : Int} (h : mag x ≤ d) : x ≤ d ∧ -x ≤ d := by
  have := le_mag x; have := neg_le_mag x; omega
theorem mag_swap (x y : Int) : mag (x - y) = mag (y - x) := by
  unfold mag; split <;> split <;> omega

/-! ### Two radii at once -/

/-- Pressing two poses onto diamonds of different radii. The pressed readings
differ by at most the change of readings, of level and of radius. This is the
increment bound of the note with a second radius, and it bounds Stage A. -/
theorem press_near {cs : List C} {R S : Int} (a : Frame cs R) (b : Frame cs S) :
    gap cs a.w b.w ≤ gap cs a.z b.z + mag (level a - level b) + mag (R - S) := by
  have axis : ∀ {R S : Int} (a : Frame cs R) (b : Frame cs S), R ≤ a.h →
      gap cs a.w b.w ≤ gap cs a.z b.z + mag (level a - level b) + mag (R - S) := by
    intro R S a b ha
    have za : mass cs a.w = 0 := by rw [a.size]; split <;> omega
    have g : gap cs a.w b.w ≤ mass cs (fun i => a.w i + b.w i) :=
      mass_mono cs (fun i => by
        have p := mag_sub (a.w i) (b.w i)
        rw [mag_of_nonneg (a.w_nonneg i), mag_of_nonneg (b.w_nonneg i)] at p
        exact p)
    rw [mass_add] at g
    have sb := b.size
    have c := mass_change cs a.z b.z
    have c1 := le_mag (mass cs a.z - mass cs b.z)
    have r1 := le_mag (level a - level b)
    have q := mag_nonneg (level a - level b)
    have t1 := neg_le_mag (R - S)
    have t2 := mag_nonneg (R - S)
    have n := gap_nonneg cs a.z b.z
    unfold level at r1 q ⊢
    split at sb <;> omega
  by_cases ha : R ≤ a.h
  · exact axis a b ha
  by_cases hb : S ≤ b.h
  · have h := axis b a hb
    rw [gap_comm cs a.w, gap_comm cs a.z, mag_swap (level a), mag_swap R]; exact h
  have pa : ∀ i, mass cs a.z * a.w i = (R - a.h) * a.z i := by
    intro i; have := a.pressed i; rw [if_pos (by omega)] at this; exact this
  have pb : ∀ i, mass cs b.z * b.w i = (S - b.h) * b.z i := by
    intro i; have := b.pressed i; rw [if_pos (by omega)] at this; exact this
  have sb : mass cs b.w = S - b.h := by have := b.size; rw [if_pos (by omega)] at this; exact this
  have oa := a.outside
  have ob := b.outside
  generalize hA : mass cs a.z = A at *
  generalize hB : mass cs b.z = B at *
  generalize hp : R - a.h = p at *
  generalize hq : S - b.h = q at *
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
  have lev : level a - level b = (A - p) - (B - q) + (R - S) := by unfold level; omega
  have cross : p * B - A * q = A * ((B - q) - (A - p)) + (A - p) * (A - B) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have := Int.mul_comm B p
    have := Int.mul_comm A p
    omega
  have bound : mag (p * B - A * q) ≤
      A * (mag (level a - level b) + mag (R - S)) + (A - p) * gap cs a.z b.z := by
    have m := mag_add (A * ((B - q) - (A - p))) ((A - p) * (A - B))
    rw [← cross, mag_scale (by omega : 0 ≤ A), mag_scale (by omega : 0 ≤ A - p)] at m
    have e : mag ((B - q) - (A - p)) ≤ mag (level a - level b) + mag (R - S) := by
      have := of_mag (Int.le_refl (mag (level a - level b)))
      have := of_mag (Int.le_refl (mag (R - S)))
      apply mag_le <;> omega
    have e' := Int.mul_le_mul_of_nonneg_left e (show 0 ≤ A by omega)
    have c := mass_change cs a.z b.z
    rw [hA, hB] at c
    have := Int.mul_le_mul_of_nonneg_left c (show 0 ≤ A - p by omega)
    omega
  have fin : A * gap cs a.w b.w ≤
      A * (gap cs a.z b.z + mag (level a - level b) + mag (R - S)) := by
    rw [Int.mul_add] at bound
    rw [Int.mul_add, Int.mul_add]
    rw [Int.sub_mul] at bound
    omega
  exact Int.le_of_mul_le_mul_left fin Apos

/-! ### Radius and offset of sampled plays -/

/-- Least value of `f` on the samples `0, ..., n`. -/
def least (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => low (least f n) (f (n + 1))

theorem least_le (f : Nat → Int) {n i : Nat} (h : i ≤ n) : least f n ≤ f i := by
  induction n with
  | zero => have : i = 0 := by omega
            subst this; exact Int.le_refl _
  | succ n ih =>
    unfold least low
    by_cases e : i = n + 1
    · subst e; split <;> omega
    · have := ih (by omega); split <;> omega

theorem least_hit (f : Nat → Int) (n : Nat) : ∃ i, i ≤ n ∧ least f n = f i := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    obtain ⟨i, hi, e⟩ := ih
    unfold least low
    split
    · exact ⟨i, by omega, e⟩
    · exact ⟨n + 1, Nat.le_refl _, rfl⟩

/-- Running minima do not expand distances. -/
theorem least_near {f g : Nat → Int} {n : Nat} {d : Int}
    (h : ∀ i, i ≤ n → mag (f i - g i) ≤ d) : mag (least f n - least g n) ≤ d := by
  obtain ⟨i, hi, e⟩ := least_hit f n
  obtain ⟨j, hj, e'⟩ := least_hit g n
  have a := least_le f hj
  have b := least_le g hi
  have c := of_mag (h i hi)
  have c' := of_mag (h j hj)
  apply mag_le <;> omega

/-- Distance from the top of the diamond of radius R, and from its bottom.
For a pose of level at least R they equal the two entries in the definition
of the offset. -/
def toTop (R y : Int) : Int := pos (R - pos y)
def toBottom (R y : Int) : Int := pos (R - pos (-y))

/-- The two entries written with the pressed readings. -/
theorem entries {R y x : Int} (hR : 0 ≤ R) (hx : x = pos (R - mag y)) :
    x + pos (-(low R (high (-R) y))) = toTop R y ∧
    x + pos (low R (high (-R) y)) = toBottom R y := by
  subst hx
  unfold toTop toBottom pos low high mag
  constructor <;> (repeat' split) <;> omega

/-- `k` is the offset of a sampled play with radius R and heights y. -/
structure Offset (R : Int) (y : Nat → Int) (n : Nat) (k : Int) : Prop where
  below : ∀ s t, s ≤ t → t ≤ n → k ≤ high (toTop R (y s)) (toBottom R (y t))
  hit : ∃ s t, s ≤ t ∧ t ≤ n ∧ high (toTop R (y s)) (toBottom R (y t)) ≤ k

/-- The offset moves by at most the change of radius plus that of height. -/
theorem offset_near {R S k l e d : Int} {y z : Nat → Int} {n : Nat}
    (hk : Offset R y n k) (hl : Offset S z n l)
    (hr : mag (R - S) ≤ e) (hy : ∀ i, i ≤ n → mag (y i - z i) ≤ d) :
    mag (k - l) ≤ e + d := by
  obtain ⟨s, t, st, tn, h⟩ := hk.hit
  obtain ⟨s', t', st', tn', h'⟩ := hl.hit
  have a := hk.below s' t' st' tn'
  have b := hl.below s t st tn
  have r := of_mag hr
  have c1 := of_mag (hy s (by omega))
  have c2 := of_mag (hy t tn)
  have c3 := of_mag (hy s' (by omega))
  have c4 := of_mag (hy t' tn')
  have bound : ∀ u v : Int, u - v ≤ d → -(u - v) ≤ d →
      toTop R u ≤ toTop S v + (e + d) ∧ toTop S v ≤ toTop R u + (e + d) ∧
      toBottom R u ≤ toBottom S v + (e + d) ∧ toBottom S v ≤ toBottom R u + (e + d) := by
    intro u v h1 h2
    unfold toTop toBottom pos
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> omega
  have b1 := bound _ _ c1.1 c1.2
  have b2 := bound _ _ c2.1 c2.2
  have b3 := bound _ _ c3.1 c3.2
  have b4 := bound _ _ c4.1 c4.2
  have m1 : high (toTop S (z s)) (toBottom S (z t)) ≤
      high (toTop R (y s)) (toBottom R (y t)) + (e + d) := by
    unfold high; split <;> split <;> omega
  have m2 : high (toTop R (y s')) (toBottom R (y t')) ≤
      high (toTop S (z s')) (toBottom S (z t')) + (e + d) := by
    unfold high; split <;> split <;> omega
  apply mag_le <;> omega

/-- The level changes by at most the distance of two poses. -/
theorem level_near (cs : List C) (z w : C → Int) (y v : Int) :
    mag ((mass cs z + mag y) - (mass cs w + mag v)) ≤ gap cs z w + mag (y - v) := by
  have a := of_mag (mass_change cs z w)
  have b : mag y ≤ mag v + mag (y - v) ∧ mag v ≤ mag y + mag (y - v) := by
    unfold mag; constructor <;> (repeat' split) <;> omega
  apply mag_le <;> omega

/-- A play within d of a play with offset zero has offset at most 2 d.
With the cut ratio N / D its final radius is at most 2 d D / N. -/
theorem radius_small {cs : List C} {z w : Nat → C → Int} {y v : Nat → Int} {n : Nat}
    {d k N D T : Int}
    (near : ∀ i, i ≤ n → gap cs (z i) (w i) + mag (y i - v i) ≤ d)
    (hk : Offset (least (fun i => mass cs (z i) + mag (y i)) n) y n k)
    (h0 : Offset (least (fun i => mass cs (w i) + mag (v i)) n) v n 0)
    (hD : 0 ≤ D) (hT : N * T ≤ D * k) :
    mag (least (fun i => mass cs (z i) + mag (y i)) n -
      least (fun i => mass cs (w i) + mag (v i)) n) ≤ d ∧ k ≤ 2 * d ∧ N * T ≤ D * (2 * d) := by
  have r : mag (least (fun i => mass cs (z i) + mag (y i)) n -
      least (fun i => mass cs (w i) + mag (v i)) n) ≤ d :=
    least_near (fun i hi => Int.le_trans (level_near cs (z i) (w i) (y i) (v i)) (near i hi))
  have o := of_mag (offset_near hk h0 r (d := d) (fun i hi => by
    have := near i hi; have := gap_nonneg cs (z i) (w i); omega))
  have hk2 : k ≤ 2 * d := by omega
  exact ⟨r, hk2, Int.le_trans hT (Int.mul_le_mul_of_nonneg_left hk2 hD)⟩

/-! ### The waiting clock -/

/-- `f` is the value of the clock with waiting parameter `s` at time `t`, on a
time scale of length `L`. In units of `L` it is (3 t - s) / (3 - 2 s), cut off
to the interval from 0 to 1. -/
structure Clock (L s t f : Int) : Prop where
  low : 0 ≤ f
  high : f ≤ L
  over : f = L ∨ f * (3 * L - 2 * s) ≥ L * (3 * t - s)
  under : f = 0 ∨ f * (3 * L - 2 * s) ≤ L * (3 * t - s)

/-- The clock moves by at most the change of its parameter. -/
theorem clock_le {L s s' t f g : Int} (hL : 0 < L) (h1 : s' ≤ L)
    (a : Clock L s t f) (b : Clock L s' t g) : f - g ≤ mag (s - s') := by
  have n := mag_nonneg (s - s')
  have m1 := le_mag (s - s')
  have m2 := neg_le_mag (s - s')
  by_cases c : f ≤ g
  · omega
  have gL : g ≠ L := by have := a.high; omega
  have f0 : f ≠ 0 := by have := b.low; omega
  have u := a.under.resolve_left f0
  have o := b.over.resolve_left gL
  -- subtract the two equations of the clock
  have e : (f - g) * (3 * L - 2 * s') ≤ (s - s') * (2 * f - L) := by
    have x1 : f * (3 * L - 2 * s) = f * (3 * L - 2 * s') - (s - s') * (2 * f) := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_left_comm f 2 s, Int.mul_left_comm f 2 s',
        Int.mul_left_comm s 2 f, Int.mul_left_comm s' 2 f, Int.mul_comm s f, Int.mul_comm s' f]
      omega
    have x2 : L * (3 * t - s) = L * (3 * t - s') - (s - s') * L := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_comm s L, Int.mul_comm s' L]; omega
    rw [x1, x2] at u
    rw [Int.sub_mul, Int.mul_sub (s - s')]
    omega
  have w : (s - s') * (2 * f - L) ≤ mag (s - s') * L := by
    have h := mag_nonneg ((s - s') * (2 * f - L))
    have h2 := le_mag ((s - s') * (2 * f - L))
    have h3 : mag ((s - s') * (2 * f - L)) ≤ mag (s - s') * L := by
      have p1 := a.low
      have p2 := a.high
      have k1 := Int.mul_le_mul_of_nonneg_left (show 2 * f - L ≤ L by omega) n
      have k2 := Int.mul_le_mul_of_nonneg_left (show -(2 * f - L) ≤ L by omega) n
      rw [Int.mul_neg] at k2
      by_cases q : 0 ≤ s - s'
      · rw [mag_of_nonneg q] at k1 k2 ⊢
        exact mag_le k1 k2
      · rw [mag_of_nonpos (by omega : s - s' ≤ 0)] at k1 k2 ⊢
        rw [Int.neg_mul] at k1 k2
        exact mag_le (by omega) k1
    omega
  have l : (f - g) * L ≤ (f - g) * (3 * L - 2 * s') :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  exact Int.le_of_mul_le_mul_right (Int.le_trans l (Int.le_trans e w)) hL

theorem clock_near {L s s' t f g : Int} (hL : 0 < L) (h : s ≤ L) (h' : s' ≤ L)
    (a : Clock L s t f) (b : Clock L s' t g) : mag (f - g) ≤ mag (s - s') := by
  have p := clock_le hL h' a b
  have q := clock_le hL h b a
  rw [mag_swap s' s] at q
  exact mag_le p (by omega)

/-! ### One time of Stage C -/

/-- A weighted mean with weights H - h and h moves no more than its two parts.
The mean is kept multiplied by H. -/
theorem blend_near {H h a b a' b' e : Int} (h0 : 0 ≤ h) (h1 : h ≤ H)
    (ha : mag (a - a') ≤ e) (hb : mag (b - b') ≤ e) :
    mag (((H - h) * a + h * b) - ((H - h) * a' + h * b')) ≤ H * e := by
  have p := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ H - h by omega)
  have q := Int.mul_le_mul_of_nonneg_left hb h0
  rw [← mag_scale (by omega)] at p
  rw [← mag_scale h0] at q
  have r := mag_add ((H - h) * (a - a')) (h * (b - b'))
  have e1 : (H - h) * (a - a') + h * (b - b') =
      ((H - h) * a + h * b) - ((H - h) * a' + h * b') := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  have e2 : (H - h) * e + h * e = H * e := by rw [← Int.add_mul]; congr 1; omega
  rw [e1] at r
  omega

/-- The target (L - T - 2 t)_+ of a radial term, and its minimum with the term.
Both move by at most the larger of the change of the term and of T. -/
theorem ramp_near {L T T' t a a' e : Int} (ha : mag (a - a') ≤ e) (hT : mag (T - T') ≤ e) :
    mag (pos (L - T - 2 * t) - pos (L - T' - 2 * t)) ≤ e ∧
    mag (low a (pos (L - T - 2 * t)) - low a' (pos (L - T' - 2 * t))) ≤ e := by
  have x := of_mag ha
  have y := of_mag hT
  have p : mag (pos (L - T - 2 * t) - pos (L - T' - 2 * t)) ≤ e := by
    apply mag_le <;> (unfold pos; split <;> split <;> omega)
  refine ⟨p, ?_⟩
  have q := of_mag p
  apply mag_le <;> (unfold low; split <;> split <;> omega)

/-- **Gluing at offset zero, one time.** The pose of Stage C has angular part
`w` with height `c` and size at most T, and radial terms `a` and `b`. The limit
has angular part zero and radial terms `a'`, `b'`. Nothing is asked about how
`w` and `c` depend on the play. -/
theorem pose_near {cs : List C} {w : C → Int} {c a b a' b' T e : Int}
    (nonneg : ∀ i, 0 ≤ w i) (size : mass cs w + mag c ≤ T)
    (ha : mag (a - a') ≤ e) (hb : mag (b - b') ≤ e) :
    gap cs w (fun _ => 0) + mag ((c - a + b) - (0 - a' + b')) ≤ T + 2 * e := by
  have g : gap cs w (fun _ => 0) = mass cs w := by
    unfold gap
    have f : (fun i => mag (w i - 0)) = w := by
      funext i; rw [Int.sub_zero]; exact mag_of_nonneg (nonneg i)
    rw [f]
  have x := of_mag ha
  have y := of_mag hb
  have z := of_mag (Int.le_refl (mag c))
  have q : mag ((c - a + b) - (0 - a' + b')) ≤ mag c + 2 * e := by apply mag_le <;> omega
  omega

/-- **Modulus at offset zero.** Let two plays be d apart and let the second one
have offset zero. `R`, `S` are their radii and `T` is the final radius of the
first, with cut ratio N / D. `p` and `p'` are the unwaited approach terms of the
two plays at their own clock readings and `o` is that of the second play at the
clock reading of the first, so `m` is a modulus of continuity of the second play
alone. The same letters with `q` stand for the exit terms. Then the radial
terms after waiting differ by at most 2 d + (1 + 2 D / N) d + m, and the poses
differ by at most 6 (1 + D / N) d + 2 m. Bounds are multiplied by N. -/
theorem center_modulus {cs : List C} {w : C → Int}
    {c p p' o q q' r R S T d k N D m t L : Int}
    (hN : 0 < N)
    (nonneg : ∀ i, 0 ≤ w i) (size : mass cs w + mag c ≤ T) (T0 : 0 ≤ T)
    (hk : k ≤ 2 * d) (hD : 0 ≤ D) (hT : N * T ≤ D * k) (hr : mag (R - S) ≤ d)
    (h1 : mag (p - o) ≤ 2 * d) (h2 : mag (o - p') ≤ m)
    (h3 : mag (q - r) ≤ 2 * d) (h4 : mag (r - q') ≤ m) :
    N * (gap cs w (fun _ => 0) +
      mag ((c - (p + pos (R - T - 3 * t)) + (q + pos (R - T - 3 * (L - t)))) -
        (0 - (p' + pos (S - 3 * t)) + (q' + pos (S - 3 * (L - t))))))
      ≤ 6 * ((N + D) * d) + 2 * (N * m) := by
  have a1 := of_mag h1
  have a2 := of_mag h2
  have a3 := of_mag h3
  have a4 := of_mag h4
  have a5 := of_mag hr
  have e1 : mag ((p + pos (R - T - 3 * t)) - (p' + pos (S - 3 * t))) ≤ 3 * d + T + m := by
    apply mag_le <;> (unfold pos; split <;> split <;> omega)
  have e2 : mag ((q + pos (R - T - 3 * (L - t))) - (q' + pos (S - 3 * (L - t))))
      ≤ 3 * d + T + m := by
    apply mag_le <;> (unfold pos; split <;> split <;> omega)
  have x := pose_near nonneg size e1 e2
  have y := Int.mul_le_mul_of_nonneg_left x (show 0 ≤ N by omega)
  have z := Int.mul_le_mul_of_nonneg_left hk hD
  have f1 : N * (T + 2 * (3 * d + T + m)) = 3 * (N * T) + 6 * (N * d) + 2 * (N * m) := by
    rw [Int.mul_add, Int.mul_left_comm N 2, Int.mul_add, Int.mul_add, Int.mul_left_comm N 3]
    omega
  have f2 : D * (2 * d) = 2 * (D * d) := Int.mul_left_comm D 2 d
  rw [Int.add_mul]
  omega

/-! ### The local correction at peak zero -/

/-- The corrected play has surviving size V at a given time and peak m. The
canonical play next to it has V' = m' x / L with 0 ≤ x ≤ L. If V and m are
within a e and b e of V' and m', and e is at most 2 m^2 on the scale U of the
readings, then V / m is within 2 (a + b) m of x / L. -/
theorem ratio_near {V V' m m' x L U e a b : Int} (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hx0 : 0 ≤ x) (hx : x ≤ L) (can : L * V' = m' * x)
    (hV : mag (V - V') ≤ a * e) (hm : mag (m - m') ≤ b * e)
    (hab : 0 ≤ a + b) (he : U * e ≤ 2 * (m * m)) (hb : 0 ≤ b * e) :
    U * mag (L * V - m * x) ≤ L * ((a + b) * (2 * (m * m))) := by
  have s := mag_sub (L * (V - V')) ((m - m') * x)
  have e1 : L * (V - V') - (m - m') * x = L * V - m * x := by
    rw [Int.mul_sub, Int.sub_mul, can]; omega
  rw [e1, mag_scale hL, Int.mul_comm (m - m') x, mag_scale hx0] at s
  have p := Int.mul_le_mul_of_nonneg_left hV hL
  have q := Int.mul_le_mul_of_nonneg_left hm hx0
  have q' := Int.mul_le_mul_of_nonneg_right hx hb
  have r : mag (L * V - m * x) ≤ L * ((a + b) * e) := by
    rw [Int.add_mul, Int.mul_add]; omega
  have u := Int.mul_le_mul_of_nonneg_left r hU
  have v := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left he hab) hL
  have f : U * (L * ((a + b) * e)) = L * ((a + b) * (U * e)) := by
    rw [Int.mul_left_comm U L, Int.mul_left_comm U (a + b)]
  rw [f] at u
  exact Int.le_trans u v

/-! ### Sampled paths on one diamond -/

/-- A pose of level exactly R with signed height y. -/
structure Spot (cs : List C) (R : Int) where
  z : C → Int
  y : Int
  on : mass cs z + mag y = R

variable {cs : List C} {R : Int}

def turnZ (a b : Spot cs R) : Int := gap cs a.z b.z
def turnY (a b : Spot cs R) : Int := mag (a.y - b.y)

/-- Price of a sampled path with d on readings and P on height. -/
def toll (P d : Int) (a : Spot cs R) (l : List (Spot cs R)) : Int :=
  P * walk turnY a l + d * walk turnZ a l

theorem spot_walk (f : Spot cs R → Int) (g : Spot cs R → Spot cs R → Int)
    (h : ∀ a b, mag (f a - f b) ≤ g a b) (a : Spot cs R) (l : List (Spot cs R)) :
    mag (f a - f (last a l)) ≤ walk g a l := by
  induction l generalizing a with
  | nil => simp [walk, last, mag]
  | cons b l ih =>
    have s := of_mag (h a b)
    have t := of_mag (ih b)
    simp only [walk, last]
    apply mag_le <;> omega

/-- Two poses in one closed half are at least their height difference apart,
at the joint price P + d. -/
theorem leg {P d : Int} (hP : 0 ≤ P) (hd : 0 ≤ d) (a : Spot cs R) (l : List (Spot cs R))
    (half : (0 ≤ a.y ∧ 0 ≤ (last a l).y) ∨ (a.y ≤ 0 ∧ (last a l).y ≤ 0)) :
    (P + d) * mag (a.y - (last a l).y) ≤ toll P d a l := by
  have p := spot_walk (fun a => a.y) turnY (fun _ _ => Int.le_refl _) a l
  have q := spot_walk (fun a => mass cs a.z) turnZ (fun a b => mass_change cs a.z b.z) a l
  have e : mag (mass cs a.z - mass cs (last a l).z) = mag (a.y - (last a l).y) := by
    have h1 := a.on
    have h2 := (last a l).on
    rcases half with h | h
    · rw [mag_of_nonneg h.1] at h1; rw [mag_of_nonneg h.2] at h2
      have : mass cs a.z - mass cs (last a l).z = (last a l).y - a.y := by omega
      rw [this, mag_swap]
    · rw [mag_of_nonpos h.1] at h1; rw [mag_of_nonpos h.2] at h2
      have : mass cs a.z - mass cs (last a l).z = a.y - (last a l).y := by omega
      rw [this]
  simp only at q p
  rw [e] at q
  have x := Int.mul_le_mul_of_nonneg_left p hP
  have y := Int.mul_le_mul_of_nonneg_left q hd
  rw [Int.add_mul]
  unfold toll
  omega

theorem toll_append (P d : Int) (a : Spot cs R) (l m : List (Spot cs R)) :
    toll P d a (l ++ m) = toll P d a l + toll P d (last a l) m := by
  unfold toll
  rw [walk_append, walk_append, Int.mul_add, Int.mul_add]; omega

/-- **Spokes are shortest.** A sampled path from the bottom pole to a pose at
height h, with a sample at height zero if h is positive, costs at least the
constant-label path (P + d) (R + h). -/
theorem spoke_shortest {P d : Int} (hP : 0 ≤ P) (hd : 0 ≤ d)
    (a : Spot cs R) (l m : List (Spot cs R)) (ha : a.y = -R) (hR : 0 ≤ R)
    (h0 : (last a l).y = 0 ∨ (m = [] ∧ (last a l).y ≤ 0))
    (h1 : m = [] ∨ 0 ≤ (last (last a l) m).y) :
    (P + d) * (R + (last (last a l) m).y) ≤ toll P d a (l ++ m) := by
  rw [toll_append]
  have n : toll P d (last a l) [] = 0 := by unfold toll walk; omega
  have g1 := leg hP hd a l (Or.inr ⟨by omega, by rcases h0 with h | h <;> omega⟩)
  have b : a.y - (last a l).y = -(R + (last a l).y) := by omega
  have on := (last a l).on
  by_cases hm : m = []
  · subst hm
    rw [n]
    show (P + d) * (R + (last a l).y) ≤ _
    have t := neg_le_mag (a.y - (last a l).y)
    have := Int.mul_le_mul_of_nonneg_left
      (show R + (last a l).y ≤ mag (a.y - (last a l).y) by omega) (show 0 ≤ P + d by omega)
    omega
  · have z : (last a l).y = 0 := h0.resolve_right (fun h => hm h.1)
    have hq := h1.resolve_left hm
    have g2 := leg hP hd (last a l) m (Or.inl ⟨by omega, hq⟩)
    have t1 : R ≤ mag (a.y - (last a l).y) := by have := neg_le_mag (a.y - (last a l).y); omega
    have t2 : (last (last a l) m).y ≤ mag ((last a l).y - (last (last a l) m).y) := by
      have := neg_le_mag ((last a l).y - (last (last a l) m).y); omega
    have u1 := Int.mul_le_mul_of_nonneg_left t1 (show 0 ≤ P + d by omega)
    have u2 := Int.mul_le_mul_of_nonneg_left t2 (show 0 ≤ P + d by omega)
    rw [Int.mul_add]
    omega

/-- **Near turns are expensive.** A sampled path from the bottom pole to the
top pole reaches height at least R - k, later height at most k - R, and has a
sample at height zero on each of the three crossings. It costs at least
(P + d) (6 R - 4 k). -/
theorem three_arcs {P d k : Int} (hP : 0 ≤ P) (hd : 0 ≤ d) (hk : k ≤ R)
    (a : Spot cs R) (l1 l2 l3 l4 l5 l6 : List (Spot cs R))
    (b1 b2 b3 b4 b5 : Spot cs R)
    (ha : a.y = -R)
    (e1 : last a l1 = b1) (z1 : b1.y = 0)
    (e2 : last b1 l2 = b2) (top : R - k ≤ b2.y)
    (e3 : last b2 l3 = b3) (z3 : b3.y = 0)
    (e4 : last b3 l4 = b4) (bottom : b4.y ≤ k - R)
    (e5 : last b4 l5 = b5) (z5 : b5.y = 0)
    (e6 : (last b5 l6).y = R) :
    (P + d) * (6 * R - 4 * k) ≤ toll P d a (l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ l6))))) := by
  have R0 : 0 ≤ R := by
    have := (last b5 l6).on
    rw [e6] at this
    have h := b1.on
    rw [z1] at h
    have := mag_nonneg b2.y
    have hb := b4.on
    have := le_mag b2.y
    by_cases c : 0 ≤ R
    · exact c
    · exfalso
      have n : mag (-R) = -R := mag_of_nonneg (by omega)
      have s1 := leg (P := 1) (d := 0) (by omega) (by omega) b5 l6
      have on5 := b5.on
      omega
  simp only [toll_append, e1, e2, e3, e4, e5]
  have g1 := leg hP hd a l1 (Or.inr ⟨by omega, by rw [e1]; omega⟩)
  have g2 := leg hP hd b1 l2 (Or.inl ⟨by omega, by rw [e2]; omega⟩)
  have g3 := leg hP hd b2 l3 (Or.inl ⟨by omega, by rw [e3]; omega⟩)
  have g4 := leg hP hd b3 l4 (Or.inr ⟨by omega, by rw [e4]; omega⟩)
  have g5 := leg hP hd b4 l5 (Or.inr ⟨by omega, by rw [e5]; omega⟩)
  have g6 := leg hP hd b5 l6 (Or.inl ⟨by omega, by omega⟩)
  rw [e1] at g1; rw [e2] at g2; rw [e3] at g3; rw [e4] at g4; rw [e5] at g5
  have s : 6 * R - 4 * k ≤ mag (a.y - b1.y) + mag (b1.y - b2.y) + mag (b2.y - b3.y)
      + mag (b3.y - b4.y) + mag (b4.y - b5.y) + mag (b5.y - (last b5 l6).y) := by
    have := neg_le_mag (a.y - b1.y)
    have := neg_le_mag (b1.y - b2.y)
    have := le_mag (b2.y - b3.y)
    have := le_mag (b3.y - b4.y)
    have := neg_le_mag (b4.y - b5.y)
    have := neg_le_mag (b5.y - (last b5 l6).y)
    omega
  have f := Int.mul_le_mul_of_nonneg_left s (show 0 ≤ P + d by omega)
  simp only [Int.mul_add] at f
  omega

end CenterModulus
