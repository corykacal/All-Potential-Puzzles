prelude
import Init.Core
import Init.Tactics
import Init.Data.Nat.Basic
import Init.Data.List.Basic
/- Certificates for puzzle systems, using only Lean core.
   The geometric projection to gate parity is a separate mathematical argument.
   All walks count declared events, which need not be hand gestures. -/
namespace Puzzle
universe u v
variable {S : Type u} {T : Type v}
inductive Walk (R : S → S → Prop) : Nat → S → S → Prop where
| nil (x) : Walk R 0 x x
| cons {x y z n} : R x y → Walk R n y z → Walk R (n+1) x z

def Solves (R : S → S → Prop) (x y : S) := Exists (fun n => Walk R n x y)

theorem invariant {R : S → S → Prop} (I : S → Prop)
    (keep : ∀ a b, R a b → I a → I b) {x y n}
    (p : Walk R n x y) : I x → I y := by
  induction p with
  | nil => exact fun h => h
  | cons step _ ih => exact fun h => ih (keep _ _ step h)

theorem blocked {R : S → S → Prop} (I : S → Prop)
    (keep : ∀ a b, R a b → I a → I b) {x y}
    (start : I x) (stop : ¬ I y) : ¬ Solves R x y := by
  intro h
  exact Exists.elim h (fun _ p => stop (invariant I keep p start))

theorem lower {R : S → S → Prop} (d : S → Nat)
    (limit : ∀ a b, R a b → d a ≤ d b + 1) {x y n}
    (p : Walk R n x y) : d x ≤ d y + n := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons step _ ih => exact Nat.le_trans (limit _ _ step) (Nat.succ_le_succ ih)

theorem project {A : S → S → Prop} {B : T → T → Prop} (f : S → T)
    (sound : ∀ a b, A a b → B (f a) (f b)) {x y n}
    (p : Walk A n x y) : Walk B n (f x) (f y) := by
  induction p with
  | nil => exact Walk.nil _
  | cons step _ ih => exact Walk.cons (sound _ _ step) ih

-- Synchronous coupling. Projection is necessary, but it is not sufficient.
def Sync (A : S → S → Prop) (B : T → T → Prop) (p q : S × T) :=
  A p.1 q.1 ∧ B p.2 q.2

theorem sync_projects {A : S → S → Prop} {B : T → T → Prop}
    {x y : S × T} {n} (p : Walk (Sync A B) n x y) :
    Walk A n x.1 y.1 ∧ Walk B n x.2 y.2 :=
  ⟨project Prod.fst (fun _ _ h => h.1) p, project Prod.snd (fun _ _ h => h.2) p⟩

def Toggle (a b : Bool) := b = !a

theorem sync_trap :
    Solves Toggle false true ∧ Solves Toggle false false ∧
    ¬ Solves (Sync Toggle Toggle) (false,false) (true,false) := by
  have eqkeep : ∀ a b, Sync Toggle Toggle a b → a.1 = a.2 → b.1 = b.2 := by
    intro a b h ha
    exact Eq.trans h.1 (Eq.trans (congrArg (fun b : Bool => !b) ha) (Eq.symm h.2))
  have bad : ¬ Solves (Sync Toggle Toggle) (false,false) (true,false) :=
    blocked (fun z : Bool × Bool => z.1 = z.2) eqkeep rfl (by intro h; cases h)
  have step : Toggle false true := rfl
  exact ⟨⟨1,Walk.cons step (Walk.nil true)⟩,⟨0,Walk.nil false⟩,bad⟩

-- One relevant gate crossing changes one parity bit.
inductive Flip : List Bool → List Bool → Prop where
| first (b : Bool) (l : List Bool) : Flip (b :: l) ((!b) :: l)
| more (b : Bool) {l r} : Flip l r → Flip (b :: l) (b :: r)

def debt : List Bool → Nat
| [] => 0
| true :: l => debt l + 1
| false :: l => debt l

theorem flip_limit (a b : List Bool) (s : Flip a b) : debt a ≤ debt b + 1 := by
  induction s with
  | first v l =>
    cases v
    case false => exact Nat.le_step (Nat.le_succ (debt l))
    case true => exact Nat.le_refl _
  | more v _ ih =>
    cases v
    case false => exact ih
    case true => exact Nat.succ_le_succ ih

def row (v : Bool) : Nat → List Bool
| 0 => []
| n+1 => v :: row v n

theorem true_debt (n : Nat) : debt (row true n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem false_debt (n : Nat) : debt (row false n) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem exact_gates (k : Nat) :
    Walk Flip k (row true k) (row false k) ∧
    ∀ n, Walk Flip n (row true k) (row false k) → k ≤ n := by
  constructor
  case left =>
    induction k with
    | zero => exact Walk.nil []
    | succ k ih =>
      exact Walk.cons (Flip.first true (row true k))
        (project (fun l => false :: l) (fun _ _ s => Flip.more false s) ih)
  case right =>
    intro n p
    have h := lower debt flip_limit p
    rw [true_debt, false_debt, Nat.zero_add] at h
    exact h

-- A concrete system can be more restrictive. A projection gives only a lower
-- bound. A concrete witness of matching length promotes it to an optimum.
theorem concrete_optimum {R : S → S → Prop} (f : S → List Bool)
    (sound : ∀ a b, R a b → Flip (f a) (f b)) {x y : S} {k : Nat}
    (initial : f x = row true k) (final : f y = row false k)
    (witness : Walk R k x y) :
    Walk R k x y ∧ ∀ n, Walk R n x y → k ≤ n := by
  refine ⟨witness, ?_⟩
  intro n p
  have q := project f sound p
  rw [initial,final] at q
  exact (exact_gates k).2 n q

theorem relay_bound (n : Nat) (p : Walk Flip n (row true 5) (row false 5)) :
    5 ≤ n := (exact_gates 5).2 n p
theorem switchback_bound (n : Nat) (p : Walk Flip n (row true 9) (row false 9)) :
    9 ≤ n := (exact_gates 9).2 n p

end Puzzle
