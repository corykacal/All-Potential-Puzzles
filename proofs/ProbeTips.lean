prelude
import Init

/-!
Six contact tests for a translating body inside a fixed housing.

The coordinate laws below abstract an ordered additive line with an
absolute value. In the ordinary metric, mag t = |t| and A u = a*u
for a positive constant a. No division, convexity of the solid or
compactness argument is needed. Integer coordinates are instantiated
below. Lower endpoints of the nested intervals are stored negated
so that each signed coordinate has an upper bound.

For nested S and the anisotropic octahedron P, if all six axial tips
translated by q lie in S + P, then q lies in S. Every body containing
the tips and contained in P therefore has exactly S as its set of
legal translations in S + P. The hypotheses are pointwise, with
Lipschitz conditions restricted to admissible base coordinates.

The clearance theorem permits every error set between the six error
tips and their octahedron. Testing only these six displacements is
exact. The final cube example shows that none of the six contact
tests can be dropped uniformly for this choice of envelope. Rotation,
continuous mechanics and the Lipschitz estimates for a specific
housing recipe lie outside this file.
-/

namespace ProbeTips

class Axis (R : Type) [Add R] [OfNat R 0] [Neg R] [LE R] where
  mag : R → R
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  add : ∀ {x y u v : R}, x ≤ y → u ≤ v → x+u ≤ y+v
  cancel : ∀ {x y t : R}, x+t ≤ y+t → x ≤ y
  assoc : ∀ x y z : R, (x+y)+z = x+(y+z)
  comm : ∀ x y : R, x+y = y+x
  plusZero : ∀ x : R, x+0 = x
  negSum : ∀ x y : R, -(x+y) = -x + -y
  negNeg : ∀ x : R, -(-x) = x
  magNonneg : ∀ x, 0 ≤ mag x
  magUpper : ∀ x, x ≤ mag x
  magNeg : ∀ x, mag (-x) = mag x
  magOfNonneg : ∀ {x}, 0 ≤ x → mag x = x

open Axis

variable {R : Type} [Add R] [OfNat R 0] [Neg R] [LE R] [Axis R]

theorem zeroPlus (x : R) : 0+x = x := by rw [comm, plusZero]

theorem magZero : mag (0 : R) = 0 := magOfNonneg (refl _)

def sign (s : Bool) (x : R) := if s then x else -x

theorem signPlus (s : Bool) (x y : R) :
    sign s (x+y) = sign s x + sign s y := by
  cases s <;> simp [sign, negSum]

theorem signTwice (s : Bool) (x : R) : sign s (sign s x) = x := by
  cases s <;> simp [sign, negNeg]

theorem magSign (s : Bool) (x : R) : mag (sign s x) = mag x := by
  cases s <;> simp [sign, magNeg]

theorem signUpper (s : Bool) (x : R) : sign s x ≤ mag x := by
  rw [← magSign s x]
  exact magUpper _

/-- A positive linear stretch suffices. The proof only uses the stated
    order equivalence and preservation of the origin. -/
structure Stretch (R : Type) [OfNat R 0] [LE R] where
  apply : R → R
  zero : apply 0 = 0
  order : ∀ {x y}, apply x ≤ apply y ↔ x ≤ y

instance : CoeFun (Stretch R) (fun _ => R → R) := ⟨Stretch.apply⟩

structure Point (R : Type) where
  x : R
  y : R
  z : R

instance : Add (Point R) := ⟨fun u v => ⟨u.x+v.x, u.y+v.y, u.z+v.z⟩⟩

abbrev Region (R : Type) := Point R → Prop

/-- The positive sign records the upper endpoint. The negative sign
    records minus the lower endpoint. -/
structure Nest (R : Type) where
  z : Bool → R
  y : Bool → R → R
  x : Bool → R → R → R

def Z (S : Nest R) (z : R) := ∀ s, sign s z ≤ S.z s

def YZ (S : Nest R) (y z : R) := Z S z ∧ ∀ s, sign s y ≤ S.y s z

def inside (S : Nest R) : Region R :=
  fun p => YZ S p.y p.z ∧ ∀ s, sign s p.x ≤ S.x s p.y p.z

structure Regular (S : Nest R) (A : Stretch R) : Prop where
  y : ∀ (s : Bool) (z z' dz : R), Z S z → Z S z' → z+dz = z' →
      S.y s z ≤ S.y s z' + mag dz
  x : ∀ (s : Bool) (y z y' z' dy dz : R), YZ S y z → YZ S y' z' →
      y+dy = y' → z+dz = z' →
      S.x s y z ≤ S.x s y' z' + A (mag dy + mag dz)

def oct (A : Stretch R) (r : R) : Region R :=
  fun p => mag p.x + A (mag p.y + mag p.z) ≤ A r

def tx (A : Stretch R) (r : R) (s : Bool) : Point R := ⟨sign s (A r), 0, 0⟩
def ty (r : R) (s : Bool) : Point R := ⟨0, sign s r, 0⟩
def tz (r : R) (s : Bool) : Point R := ⟨0, 0, sign s r⟩

def tips (A : Stretch R) (r : R) (B : Region R) :=
  ∀ s, B (tx A r s) ∧ B (ty r s) ∧ B (tz r s)

def sum (S B : Region R) : Region R :=
  fun v => ∃ p b, S p ∧ B b ∧ p+b = v

def fits (H B : Region R) : Region R :=
  fun q => ∀ b, B b → H (q+b)

def probes (A : Stretch R) (r : R) (H : Region R) (q : Point R) :=
  ∀ s, H (q + tx A r s) ∧ H (q + ty r s) ∧ H (q + tz r s)

variable {S : Nest R} {A : Stretch R} {r : R} {p q b : Point R}

theorem oct_yz (h : oct A r b) : mag b.y + mag b.z ≤ r := by
  apply A.order.mp
  have stop := add (magNonneg b.x) (refl (A (mag b.y + mag b.z)))
  rw [zeroPlus] at stop
  exact trans stop h

theorem oct_z (h : oct A r b) : mag b.z ≤ r := by
  have h0 := add (magNonneg b.y) (refl (mag b.z))
  rw [zeroPlus] at h0
  exact trans h0 (oct_yz h)

theorem oct_tips (A : Stretch R) (hr : 0 ≤ r) : tips A r (oct A r) := by
  have hn : 0 ≤ A r := by
    have h := A.order.mpr hr
    rw [A.zero] at h
    exact h
  intro s
  simp only [oct, tx, ty, tz, magSign, magOfNonneg hn, magOfNonneg hr,
    magZero, plusZero, zeroPlus, A.zero]
  exact ⟨refl _, refl _, refl _⟩

/-- The budget t used sideways is at most the slack in the axial tip.
    Thus an endpoint drifting by at most t cannot compensate a violation. -/
theorem recover (s : Bool) {u d v a t w : R}
    (eq : u+d = v + sign s a) (bound : sign s u ≤ w+t) (budget : mag d+t ≤ a) :
    sign s v ≤ w := by
  have h := congrArg (sign s) eq
  rw [signPlus, signPlus, signTwice] at h
  apply cancel (t:=a)
  rw [← h]
  have h1 := add bound (signUpper s d)
  rw [assoc, comm t] at h1
  exact trans h1 (add (refl _) budget)

/-- At the z tips nothing is yet known about the reference coordinates. -/
theorem recover_z (hit : ∀ s, sum (inside S) (oct A r) (q + tz r s)) :
    Z S q.z := by
  intro s
  obtain ⟨p, b, hp, hb, eq⟩ := hit s
  have ez : p.z + b.z = q.z + sign s r := congrArg Point.z eq
  apply recover s (t:=0) ez
  · rw [plusZero]
    exact hp.1.1 s
  · rw [plusZero]
    exact oct_z hb

/-- The z check ensures the two y endpoints are defined at q.z. -/
theorem recover_y (reg : Regular S A) (hq : Z S q.z)
    (hit : ∀ s, sum (inside S) (oct A r) (q + ty r s)) : YZ S q.y q.z := by
  refine ⟨hq, ?_⟩
  intro s
  obtain ⟨p, b, hp, hb, eq⟩ := hit s
  have ey : p.y + b.y = q.y + sign s r := congrArg Point.y eq
  have ez : p.z + b.z = q.z + 0 := congrArg Point.z eq
  rw [plusZero] at ez
  exact recover s ey (trans (hp.1.2 s) (reg.y s _ _ _ hp.1.1 hq ez)) (oct_yz hb)

/-- Now the true projected base (q.y,q.z) is admissible for the x bounds. -/
theorem recover_x (reg : Regular S A) (hq : YZ S q.y q.z)
    (hit : ∀ s, sum (inside S) (oct A r) (q + tx A r s)) : inside S q := by
  refine ⟨hq, ?_⟩
  intro s
  obtain ⟨p, b, hp, hb, eq⟩ := hit s
  have ex : p.x + b.x = q.x + sign s (A r) := congrArg Point.x eq
  have ey : p.y + b.y = q.y + 0 := congrArg Point.y eq
  have ez : p.z + b.z = q.z + 0 := congrArg Point.z eq
  rw [plusZero] at ey ez
  exact recover s ex (trans (hp.2 s) (reg.x s _ _ _ _ _ _ hp.1 hq ey ez)) hb

theorem six_suffice (reg : Regular S A)
    (h : probes A r (sum (inside S) (oct A r)) q) : inside S q := by
  have hz := recover_z (A:=A) (fun s => (h s).2.2)
  have hy := recover_y reg hz (fun s => (h s).2.1)
  exact recover_x reg hy (fun s => (h s).1)

variable {B H : Region R}

theorem center_test (reg : Regular S A) (hr : 0 ≤ r) :
    probes A r (sum (inside S) (oct A r)) q ↔ inside S q := by
  refine ⟨six_suffice reg, ?_⟩
  intro h s
  obtain ⟨hx, hy, hz⟩ := oct_tips A hr s
  exact ⟨⟨q, _, h, hx, rfl⟩, ⟨q, _, h, hy, rfl⟩, ⟨q, _, h, hz, rfl⟩⟩

/-- Any housing between the two indicated Minkowski sums has the
    same legal translations. The body need not be convex or connected. -/
theorem housing_bounds (reg : Regular S A) (ends : tips A r B)
    (inner : ∀ u, sum (inside S) B u → H u)
    (outer : ∀ u, H u → sum (inside S) (oct A r) u) :
    fits H B q ↔ inside S q := by
  constructor
  · intro legal
    apply six_suffice (r:=r) reg
    intro s
    obtain ⟨hx, hy, hz⟩ := ends s
    exact ⟨outer _ (legal _ hx), outer _ (legal _ hy), outer _ (legal _ hz)⟩
  · intro h b hb
    exact inner _ ⟨q, b, h, hb, rfl⟩

theorem body_iff (reg : Regular S A) (ends : tips A r B)
    (enclosed : ∀ b, B b → oct A r b) :
    fits (sum (inside S) (oct A r)) B q ↔ inside S q := by
  refine housing_bounds reg ends ?_ (fun _ h => h)
  rintro _ ⟨p,b,hp,hb,rfl⟩
  exact ⟨p,b,hp,enclosed _ hb,rfl⟩

theorem oct_iff (reg : Regular S A) (hr : 0 ≤ r) :
    fits (sum (inside S) (oct A r)) (oct A r) q ↔ inside S q :=
  body_iff reg (oct_tips A hr) (fun _ h => h)

/-- Exact equality as predicates on reference positions. -/
theorem configuration (reg : Regular S A) (ends : tips A r B)
    (enclosed : ∀ b, B b → oct A r b) :
    fits (sum (inside S) (oct A r)) B = inside S := by
  funext u
  exact propext (body_iff reg ends enclosed)

/-- Any additional predicate on a reference-position trajectory is
    preserved, including common start, endpoint, and travel constraints. -/
theorem paths {T : Type} (reg : Regular S A) (ends : tips A r B)
    (enclosed : ∀ b, B b → oct A r b) (extra : (T → Point R) → Prop) :
    (fun f : T → Point R => extra f ∧ ∀ t, fits (sum (inside S) (oct A r)) B (f t)) =
      (fun f : T → Point R => extra f ∧ ∀ t, inside S (f t)) := by
  rw [configuration reg ends enclosed]

instance intAxis : Axis Int where
  mag x := max x (-x)
  refl := Int.le_refl
  trans := fun a b => Int.le_trans a b
  add := fun a b => Int.add_le_add a b
  cancel := by intros; omega
  assoc := Int.add_assoc
  comm := Int.add_comm
  plusZero := Int.add_zero
  negSum := by intros; omega
  negNeg := Int.neg_neg
  magNonneg := by intros; dsimp only; omega
  magUpper := by intros; dsimp only; omega
  magNeg := by intros; dsimp only; omega
  magOfNonneg := by intros; dsimp only; omega

def integerScale (a : Int) (pos : 0 < a) : Stretch Int where
  apply x := a*x
  zero := Int.mul_zero _
  order := ⟨fun h => Int.le_of_mul_le_mul_left h pos,
            fun h => Int.mul_le_mul_of_nonneg_left h (by omega)⟩

theorem integer_iff (a : Int) (positive : 0 < a) {s : Nest Int} {r : Int}
    {b : Region Int} (reg : Regular s (integerScale a positive))
    (ends : tips (integerScale a positive) r b)
    (enclosed : ∀ u, b u → oct (integerScale a positive) r u) (q : Point Int) :
    fits (sum (inside s) (oct (integerScale a positive) r)) b q ↔ inside s q :=
  body_iff reg ends enclosed

/-!
A clearance variant. Two smaller test sets, one for the piece and one for
allowed reference-point errors, may independently be anything between
their six tips and their octahedra. We need only the triangle inequality
and additivity of the stretch, not a decomposition of every point of a
large octahedron into two smaller ones.
-/
def additive (A : Stretch R) := ∀ x y, A (x+y) = A x + A y
def triangle (R : Type) [Add R] [OfNat R 0] [Neg R] [LE R] [Axis R] :=
  ∀ x y : R, mag (x+y) ≤ mag x + mag y

theorem point_assoc (u v w : Point R) : (u+v)+w = u+(v+w) := by
  change Point.mk ((u.x+v.x)+w.x) ((u.y+v.y)+w.y) ((u.z+v.z)+w.z) =
    Point.mk (u.x+(v.x+w.x)) (u.y+(v.y+w.y)) (u.z+(v.z+w.z))
  rw [assoc, assoc, assoc]

theorem shuffle (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [assoc, ← assoc b, comm b c, assoc c, ← assoc]

theorem fits_sum {E : Region R} :
    fits H (sum E B) q ↔ ∀ t, E t → fits H B (q+t) := by
  constructor
  · intro h t ht b hb
    rw [point_assoc]
    exact h _ ⟨t,b,ht,hb,rfl⟩
  · rintro h _ ⟨t,b,ht,hb,rfl⟩
    rw [← point_assoc]
    exact h t ht b hb

theorem sum_tips {E : Region R} {u : R} (ha : additive A)
    (he : tips A u E) (hb : tips A r B) : tips A (u+r) (sum E B) := by
  intro s
  obtain ⟨ex,ey,ez⟩ := he s
  obtain ⟨bx,byy,bz⟩ := hb s
  refine ⟨⟨_,_,ex,bx,?_⟩, ⟨_,_,ey,byy,?_⟩, ⟨_,_,ez,bz,?_⟩⟩
  · change Point.mk (sign s (A u) + sign s (A r)) (0+0) (0+0) = tx A (u+r) s
    unfold tx
    rw [ha, signPlus, plusZero]
  · change Point.mk (0+0) (sign s u + sign s r) (0+0) = ty (u+r) s
    unfold ty
    rw [signPlus, plusZero]
  · change Point.mk (0+0) (0+0) (sign s u + sign s r) = tz (u+r) s
    unfold tz
    rw [signPlus, plusZero]

theorem oct_sum {u : R} (ha : additive A) (ht : triangle R)
    (hp : oct A u p) (hb : oct A r b) : oct A (u+r) (p+b) := by
  have sides := add (ht p.y b.y) (ht p.z b.z)
  rw [shuffle (mag p.y)] at sides
  have h := add (ht p.x b.x) (A.order.mpr sides)
  rw [ha (mag p.y + mag p.z) (mag b.y + mag b.z), shuffle (mag p.x)] at h
  unfold oct
  rw [ha u r]
  exact Axis.trans h (add hp hb)

theorem clearance {E : Region R} {u : R}
    (reg : Regular S A) (ha : additive A) (ht : triangle R)
    (errors : tips A u E) (errorBound : ∀ t, E t → oct A u t)
    (ends : tips A r B) (enclosed : ∀ v, B v → oct A r v) :
    (∀ t, E t → fits (sum (inside S) (oct A (u+r))) B (q+t)) ↔ inside S q := by
  rw [← fits_sum]
  apply body_iff reg (sum_tips ha errors ends)
  rintro _ ⟨t,b,et,bb,rfl⟩
  exact oct_sum ha ht (errorBound _ et) (enclosed _ bb)

theorem int_clearance (a : Int) (pos : 0 < a) {s : Nest Int} {r u : Int}
    (reg : Regular s (integerScale a pos)) (hr : 0 ≤ r) (hu : 0 ≤ u) (q : Point Int) :
    (∀ t, oct (integerScale a pos) u t →
      fits (sum (inside s) (oct (integerScale a pos) (u+r)))
        (oct (integerScale a pos) r) (q+t)) ↔ inside s q := by
  have ht : triangle Int := by
    intro x y
    change max (x+y) (-(x+y)) ≤ max x (-x) + max y (-y)
    omega
  exact clearance reg (fun x y => Int.mul_add a x y) ht
    (oct_tips _ hu) (fun _ h => h) (oct_tips _ hr) (fun _ h => h)

/-- Even the six extreme error shifts already certify clearance at
    every intermediate shift. -/
def corners (A : Stretch R) (u : R) : Region R :=
  fun p => ∃ s, p = tx A u s ∨ p = ty u s ∨ p = tz u s

theorem six_shifts {u : R} (reg : Regular S A) (ha : additive A) (ht : triangle R)
    (hu : 0 ≤ u) (ends : tips A r B) (enclosed : ∀ v, B v → oct A r v) :
    (∀ t, corners A u t → fits (sum (inside S) (oct A (u+r))) B (q+t)) ↔
    (∀ t, oct A u t → fits (sum (inside S) (oct A (u+r))) B (q+t)) := by
  have tc : tips A u (corners A u) := by
    intro s
    exact ⟨⟨s, Or.inl rfl⟩, ⟨s, Or.inr (Or.inl rfl)⟩, ⟨s, Or.inr (Or.inr rfl)⟩⟩
  have cap : ∀ t, corners A u t → oct A u t := by
    rintro _ ⟨s, rfl | rfl | rfl⟩
    · exact (oct_tips A hu s).1
    · exact (oct_tips A hu s).2.1
    · exact (oct_tips A hu s).2.2
  exact (clearance reg ha ht tc cap ends enclosed).trans
    (clearance reg ha ht (oct_tips A hu) (fun _ h => h) ends enclosed).symm

/-! The same translation test after a common injective additive map. -/

def image (f : Point R → Point R) (D : Region R) : Region R :=
  fun t => ∃ d, D d ∧ f d = t

omit [OfNat R 0] [Neg R] [LE R] [Axis R] in
theorem map_fit (f : Point R → Point R)
    (sumRule : ∀ u v, f (u+v) = f u + f v)
    (injective : ∀ u v, f u = f v → u = v) :
    fits (image f H) (image f B) (f q) ↔ fits H B q := by
  constructor
  · intro legal b hb
    obtain ⟨u, hu, eq⟩ := legal (f b) ⟨b,hb,rfl⟩
    rw [← sumRule] at eq
    exact (injective _ _ eq) ▸ hu
  · rintro legal _ ⟨b,hb,rfl⟩
    exact ⟨q+b, legal b hb, sumRule q b⟩

def ordinary (v : Point Int) : Point Int := ⟨v.x, v.y, v.x - 3*v.z⟩

theorem ordinary_iff {s : Nest Int} {A : Stretch Int} {r : Int} {b : Region Int}
    (reg : Regular s A) (ends : tips A r b) (enclosed : ∀ v, b v → oct A r v)
    (q : Point Int) :
    fits (image ordinary (sum (inside s) (oct A r))) (image ordinary b) (ordinary q)
      ↔ inside s q := by
  have hr : ∀ u v, ordinary (u+v) = ordinary u + ordinary v := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩
    change Point.mk (x+x') (y+y') ((x+x')-3*(z+z')) =
      Point.mk (x+x') (y+y') ((x-3*z)+(x'-3*z'))
    congr 1
    omega
  have hi : ∀ u v, ordinary u = ordinary v → u = v := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ e
    simp only [ordinary, Point.mk.injEq] at e
    simp only [Point.mk.injEq]
    omega
  exact (map_fit ordinary hr hi).trans (body_iff reg ends enclosed)


/-! No one of the six axial tests can be discarded uniformly, even for a
    cube. For each omitted tip v the false center 2v passes the five
    remaining tests, using v+t in the cube and v in the octahedron. -/

namespace Cube
inductive Tip where
  | xp | xm | yp | ym | zp | zm
  deriving DecidableEq

def v : Tip → Point Int
  | .xp => ⟨1,0,0⟩
  | .xm => ⟨-1,0,0⟩
  | .yp => ⟨0,1,0⟩
  | .ym => ⟨0,-1,0⟩
  | .zp => ⟨0,0,1⟩
  | .zm => ⟨0,0,-1⟩

def cube : Nest Int := ⟨fun _ => 1, fun _ _ => 1, fun _ _ _ => 1⟩
def unitScale := integerScale 1 (by decide)

theorem regular : Regular cube unitScale := by
  constructor
  · intro _ z z' dz _ _ _
    change 1 ≤ 1 + max dz (-dz)
    omega
  · intro _ y z y' z' dy dz _ _ _ _
    change 1 ≤ 1 + 1*(max dy (-dy) + max dz (-dz))
    omega

theorem unit_tip (i : Tip) : oct unitScale 1 (v i) := by
  change max (v i).x (-(v i).x) + 1*(max (v i).y (-(v i).y) +
    max (v i).z (-(v i).z)) ≤ 1 * 1
  cases i <;> decide

theorem in_cube (p : Point Int) :
    inside cube p ↔ (p.z ≤ 1 ∧ -p.z ≤ 1) ∧ (p.y ≤ 1 ∧ -p.y ≤ 1) ∧
      (p.x ≤ 1 ∧ -p.x ≤ 1) := by
  simp only [inside,YZ,Z,cube,sign,Bool.forall_bool]
  simp only [Bool.false_eq_true,if_false,if_true]
  omega

theorem irredundant (i : Tip) :
    ¬ inside cube (v i + v i) ∧ ∀ j, j ≠ i →
      sum (inside cube) (oct unitScale 1) ((v i + v i) + v j) := by
  constructor
  · rw [in_cube]
    cases i <;> decide
  · intro j ne
    refine ⟨v i + v j, v i, ?_, unit_tip i, ?_⟩
    · rw [in_cube]
      cases i <;> cases j <;> first | decide | exact (ne rfl).elim
    · cases i <;> cases j <;> rfl

theorem missing (i : Tip) :
    ¬ sum (inside cube) (oct unitScale 1) ((v i + v i) + v i) := by
  intro bad
  have he (j : Tip) : sum (inside cube) (oct unitScale 1) ((v i + v i) + v j) := by
    by_cases eq : j = i
    · rw [eq]
      exact bad
    · exact (irredundant i).2 j eq
  apply (irredundant i).1
  apply six_suffice (r:=1) regular
  intro s
  cases s
  · exact ⟨he .xm, he .ym, he .zm⟩
  · exact ⟨he .xp, he .yp, he .zp⟩

end Cube

end ProbeTips
