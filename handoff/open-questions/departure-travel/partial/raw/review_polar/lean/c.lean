-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Why a lap around a circle turns every label over, for
research/travel/polar_average.md.

`D` is any ring without zero divisors, for example the real quaternions. A
vector is a pair of elements with scalars on the right. Two vectors `u`, `w`
span the plane of all `u*a + w*b` with central `a`, `b`. This is the real plane
that serves one circle. A frame vector over a point of the circle is a plane
vector times a label.

* `turn`: when the plane vector comes back reversed and the frame vector comes
  back unchanged, the label comes back reversed.
* `lap`: so the steps of the labels along any closed list add up to at least
  the distance between a label and its opposite. The frame vectors may depend
  on the point in any way. No continuity is assumed.
* `one_label`: a row that kills one plane vector sends every plane vector to a
  central multiple of one fixed element. So the same labels serve all centres.

Not covered: that a circle has such a plane, that the plane vector reverses
after one lap, random choices, averages and the limit.
-/
namespace PlaneLabels

structure Ring (D : Type) where
  zero : D
  add : D → D → D
  neg : D → D
  mul : D → D → D
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  no_div : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace Ring
variable {D : Type} (R : Ring D)

theorem cancel {a b c : D} (h : R.add a b = R.add a c) : b = c := by
  have e (x : D) : R.add (R.neg a) (R.add a x) = x := by
    rw [← R.add_assoc, R.add_comm (R.neg a), R.add_neg, R.add_comm, R.add_zero]
  rw [← e b, h, e]

theorem neg_unique {a b : D} (h : R.add a b = R.zero) : b = R.neg a :=
  R.cancel (h.trans (R.add_neg a).symm)

theorem mul_zero (a : D) : R.mul a R.zero = R.zero := by
  refine R.cancel (a := R.mul a R.zero) ?_
  rw [← R.mul_add, R.add_zero, R.add_zero]

theorem zero_mul (a : D) : R.mul R.zero a = R.zero := by
  refine R.cancel (a := R.mul R.zero a) ?_
  rw [← R.add_mul, R.add_zero, R.add_zero]

theorem mul_neg (a b : D) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  refine R.neg_unique ?_
  rw [← R.mul_add, R.add_neg, R.mul_zero]

theorem neg_mul (a b : D) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  refine R.neg_unique ?_
  rw [← R.add_mul, R.add_neg, R.zero_mul]

theorem swap (a b c d : D) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, R.add_assoc, ← R.add_assoc b, R.add_comm b c, R.add_assoc c]

/-- An element that commutes with everything, such as a real number. -/
def Central (a : D) : Prop := ∀ x, R.mul a x = R.mul x a

/-- Scalar times vector, scalars on the right. -/
def scale (v : D × D) (k : D) : D × D := (R.mul v.1 k, R.mul v.2 k)

/-- The plane vector `u*a + w*b`. -/
def comb (u w : D × D) (a b : D) : D × D :=
  (R.add (R.mul u.1 a) (R.mul w.1 b), R.add (R.mul u.2 a) (R.mul w.2 b))

/-- A row applied to a vector. -/
def row (g v : D × D) : D := R.add (R.mul g.1 v.1) (R.mul g.2 v.2)

theorem comb_neg (u w : D × D) (a b : D) :
    R.comb u w (R.neg a) (R.neg b) = (R.neg (R.comb u w a b).1, R.neg (R.comb u w a b).2) := by
  have n (x y : D) : R.add (R.neg x) (R.neg y) = R.neg (R.add x y) := by
    refine R.neg_unique ?_
    rw [R.swap, R.add_neg, R.add_neg, R.add_zero]
  simp only [comb, R.mul_neg, n]

theorem eq_neg {e k l : D} (he : e ≠ R.zero) (h : R.mul e k = R.mul (R.neg e) l) :
    l = R.neg k := by
  refine R.neg_unique ?_
  have z : R.mul e (R.add k l) = R.zero := by
    rw [R.mul_add, h, R.neg_mul, R.add_comm, R.add_neg]
  exact (R.no_div _ _ z).resolve_left he

/-- The plane vector comes back reversed and the frame vector unchanged. Then
the label comes back reversed. -/
theorem turn {u w : D × D} {a b k l : D}
    (live : R.comb u w a b ≠ (R.zero, R.zero))
    (same : R.scale (R.comb u w a b) k = R.scale (R.comb u w (R.neg a) (R.neg b)) l) :
    l = R.neg k := by
  rw [comb_neg] at same
  have h1 := congrArg Prod.fst same
  have h2 := congrArg Prod.snd same
  by_cases z : (R.comb u w a b).1 = R.zero
  · refine R.eq_neg (fun z2 => live (Prod.ext z z2)) h2
  · exact R.eq_neg z h1

theorem row_comb (g u w : D × D) (a b : D) :
    R.row g (R.comb u w a b) = R.add (R.mul (R.row g u) a) (R.mul (R.row g w) b) := by
  simp only [row, comb, R.mul_add, R.add_mul, R.mul_assoc]
  exact R.swap _ _ _ _

/-- A row that kills `u*a + w*b` takes the value `(g u)(c b - a d)` on
`u*c + w*d`, after multiplication by `b`. -/
theorem one_label {g u w : D × D} {a b c d : D}
    (hb : R.Central b)
    (kill : R.row g (R.comb u w a b) = R.zero) :
    R.mul (R.row g (R.comb u w c d)) b
      = R.mul (R.row g u) (R.add (R.mul c b) (R.neg (R.mul a d))) := by
  rw [row_comb] at kill
  have e : R.mul (R.row g w) b = R.neg (R.mul (R.row g u) a) := R.neg_unique kill
  rw [row_comb, R.add_mul, R.mul_assoc, R.mul_assoc, ← hb d, ← R.mul_assoc _ b d, e,
    R.neg_mul, R.mul_assoc, R.mul_add, R.mul_neg]

end Ring

/-- Values for lengths. The real numbers satisfy these laws. -/
structure Lengths (T : Type) where
  zero : T
  add : T → T → T
  le : T → T → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  add_right : ∀ {a b} c, le a b → le (add a c) (add b c)

def sum {T : Type} (L : Lengths T) (f : Nat → T) : Nat → T
  | 0 => L.zero
  | n+1 => L.add (sum L f n) (f n)

/-- One lap. The point `x i` has the plane vector with coordinates `a i`, `b i`
and the frame vector `s (x i)`, for an arbitrary function `s` of the point. The
last point is the first one and its plane vector is reversed. Then the label
steps add up to at least `half`. -/
theorem lap {D X T : Type} (R : Ring D) (L : Lengths T) (dist : D → D → T) (half : T)
    (self : ∀ a, dist a a = L.zero)
    (tri : ∀ a b c, L.le (dist a c) (L.add (dist a b) (dist b c)))
    (u w : D × D) (s : X → D × D) (x : Nat → X) (a b k : Nat → D) (n : Nat)
    (far : dist (k 0) (R.neg (k 0)) = half)
    (frame : ∀ i, s (x i) = R.scale (R.comb u w (a i) (b i)) (k i))
    (live : R.comb u w (a 0) (b 0) ≠ (R.zero, R.zero))
    (closed : x n = x 0) (ha : a n = R.neg (a 0)) (hb : b n = R.neg (b 0)) :
    L.le half (sum L (fun i => dist (k i) (k (i+1))) n) := by
  have path : ∀ m, L.le (dist (k 0) (k m)) (sum L (fun i => dist (k i) (k (i+1))) m) := by
    intro m
    induction m with
    | zero => rw [self]; exact L.refl _
    | succ m ih => exact L.trans (tri _ (k m) _) (L.add_right _ ih)
  have same : R.scale (R.comb u w (a 0) (b 0)) (k 0)
      = R.scale (R.comb u w (R.neg (a 0)) (R.neg (b 0))) (k n) := by
    rw [← frame 0, ← closed, frame n, ha, hb]
  have h := path n
  rwa [R.turn live same, far] at h

end PlaneLabels
#print axioms PlaneLabels.lap
#print axioms PlaneLabels.Ring.turn
#print axioms PlaneLabels.Ring.one_label
