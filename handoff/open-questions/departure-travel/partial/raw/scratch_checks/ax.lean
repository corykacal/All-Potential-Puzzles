-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Init

/-!
The exact algebra of the device in four_sphere_bypass.md. First, the
corrected reading off the tip is one coordinate of a bijection, a steered
pose reads exactly the requested direction, and the preimage of the zero
disk point is a section. Second, the connected sum calculation behind
Theorem 3 in an arbitrary commutative monoid with reversal. Continuity,
the limit at the tip, the existence of the identification h and every
statement about manifolds are outside this file.
-/
namespace PushLift

/-- A map with a two-sided inverse. -/
structure Bij (A B : Type) where
  to : A → B
  back : B → A
  left : ∀ a, back (to a) = a
  right : ∀ b, to (back b) = b

/-! ### The larger of one and the radius -/

/-- A total order, given by its laws. -/
structure Total (N : Type) where
  le : N → N → Prop
  refl : ∀ a, le a a
  anti : ∀ a b, le a b → le b a → a = b
  total : ∀ a b, le a b ∨ le b a

open Classical in
/-- The larger of `one` and `a`. -/
noncomputable def top {N : Type} (T : Total N) (one a : N) : N :=
  if T.le a one then one else a

/-- A change of radius that is the identity from one on and keeps the unit
disk inside itself does not change the larger of one and the radius. -/
theorem top_eq {N : Type} (T : Total N) (one a b : N)
    (far : T.le one a → b = a) (near : T.le a one → T.le b one) :
    top T one b = top T one a := by
  unfold top
  by_cases ha : T.le a one
  · rw [if_pos ha, if_pos (near ha)]
  · have hb : b = a := far ((T.total one a).resolve_right ha)
    rw [hb]

/-! ### The device over one cone -/

variable {U X W C N : Type}

/-- The data of Step 4 at one positive radius. `h` identifies the products
with the disk plane, `push` is the push at each strength, `move` the control. -/
structure Device (U X W C N : Type) where
  h : Bij (U × W) (X × W)
  size : W → N
  keep : ∀ p, size (h.to p).2 = size p.2
  push : N → Bij X X
  move : C → Bij X X

namespace Device
variable (D : Device U X W C N)

/-- The direction that is read. -/
def read (u : U) (w : W) (c : C) : X :=
  (D.move c).to ((D.push (D.size w)).to (D.h.to (u, w)).1)

/-- Off the tip the reading is a product projection: together with the disk
coordinate and the control it is a bijection. -/
def bundle : Bij (U × W × C) (X × W × C) where
  to p := (D.read p.1 p.2.1 p.2.2, (D.h.to (p.1, p.2.1)).2, p.2.2)
  back q :=
    let y := (D.push (D.size q.2.1)).back ((D.move q.2.2).back q.1)
    ((D.h.back (y, q.2.1)).1, (D.h.back (y, q.2.1)).2, q.2.2)
  left := by
    intro p
    obtain ⟨u, w, c⟩ := p
    simp only [read, D.keep (u, w), (D.move c).left, (D.push (D.size w)).left,
      D.h.left]
  right := by
    intro q
    obtain ⟨x, w, c⟩ := q
    have k := D.keep (D.h.back ((D.push (D.size w)).back ((D.move c).back x), w))
    simp only [D.h.right] at k
    simp only [read, D.h.right, ← k, (D.push (D.size w)).right,
      (D.move c).right]

theorem bundle_reads (p : U × W × C) :
    (D.bundle.to p).1 = D.read p.1 p.2.1 p.2.2 := rfl

/-- The lift near the tip. On the ball the identification is the identity,
written with the two inclusions `inU`, `inX`. If `steer c x y` always carries
`x` to `y`, the steered pose reads the requested direction exactly. -/
theorem lift_reads {A : Type} (inU : A → U) (inX : A → X)
    (same : ∀ a w, D.h.to (inU a, w) = (inX a, w))
    (steer : C → X → X → C) (exact : ∀ c x y, (D.move (steer c x y)).to x = y)
    (a : A) (w : W) (c : C) (y : X) :
    D.read (inU a) w (steer c ((D.push (D.size w)).to (inX a)) y) = y := by
  unfold read
  rw [same]
  exact exact _ _ _

/-- The standard setup: the preimage of `(x, zero)` with the control at rest. -/
theorem section_reads (zero : W) (rest : C)
    (still : ∀ x, (D.push (D.size zero)).to x = x)
    (calm : ∀ x, (D.move rest).to x = x) (x : X) :
    D.read (D.h.back (x, zero)).1 (D.h.back (x, zero)).2 rest = x := by
  have k := D.keep (D.h.back (x, zero))
  simp only [D.h.right] at k
  show (D.move rest).to ((D.push (D.size (D.h.back (x, zero)).2)).to
    (D.h.to (D.h.back (x, zero))).1) = x
  rw [D.h.right, ← k, still, calm]

/-- Over one direction every disk coordinate and control is allowed, so two
poses over the same direction differ only in a free product coordinate. -/
theorem fiber_free (x : X) (w : W) (c : C) :
    ∃ p : U × W × C, D.read p.1 p.2.1 p.2.2 = x ∧
      (D.h.to (p.1, p.2.1)).2 = w ∧ p.2.2 = c := by
  have r := D.bundle.right (x, w, c)
  exact ⟨D.bundle.back (x, w, c), congrArg Prod.fst r,
    congrArg (fun q => q.2.1) r, congrArg (fun q => q.2.2) r⟩

end Device

/-! ### Connected sums -/

/-- Oriented closed manifolds up to isomorphism: a commutative monoid with
reversal. `one` is the sphere. -/
structure Sums (M : Type) where
  mul : M → M → M
  one : M
  bar : M → M
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  comm : ∀ a b, mul a b = mul b a
  unit : ∀ a, mul one a = a
  bar_mul : ∀ a b, bar (mul a b) = mul (bar a) (bar b)
  bar_one : bar one = one

namespace Sums
variable {M : Type} (S : Sums M)

def Inv (x : M) : Prop := ∃ q, S.mul x q = S.one

theorem swap (a b c d : M) :
    S.mul (S.mul a b) (S.mul c d) = S.mul (S.mul a c) (S.mul b d) := by
  rw [S.assoc, ← S.assoc b c d, S.comm b c, S.assoc c b d, ← S.assoc]

theorem inv_mul {x y : M} (hx : S.Inv x) (hy : S.Inv y) : S.Inv (S.mul x y) := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact ⟨S.mul p q, by rw [S.swap, hp, hq, S.unit]⟩

theorem inv_bar {x : M} (hx : S.Inv x) : S.Inv (S.bar x) := by
  obtain ⟨p, hp⟩ := hx
  exact ⟨S.bar p, by rw [← S.bar_mul, hp, S.bar_one]⟩

/-- The double of a punctured sphere is the sum with its reversal. It has an
inverse exactly when the sphere itself has one. -/
theorem double_iff (x : M) : S.Inv (S.mul x (S.bar x)) ↔ S.Inv x := by
  constructor
  · intro ⟨q, hq⟩
    exact ⟨S.mul (S.bar x) q, by rw [← S.assoc]; exact hq⟩
  · intro hx
    exact S.inv_mul hx (S.inv_bar hx)

/-- The sum of `n` copies. -/
def copies (x : M) : Nat → M
  | 0 => S.one
  | n + 1 => S.mul x (copies x n)

/-- If `d` and `q` cancel then so do `n` copies of each. The note uses five. -/
theorem copies_cancel {d q : M} (e : S.mul d q = S.one) (n : Nat) :
    S.mul (S.copies d n) (S.copies q n) = S.one := by
  induction n with
  | zero => exact S.unit _
  | succ n ih => rw [copies, copies, S.swap, e, ih, S.unit]

end Sums
end PushLift
#print axioms PushLift.Device.bundle
#print axioms PushLift.Device.lift_reads
#print axioms PushLift.Device.section_reads
#print axioms PushLift.top_eq
#print axioms PushLift.Sums.double_iff
#print axioms PushLift.Sums.copies_cancel
#print axioms PushLift.Device.fiber_free
