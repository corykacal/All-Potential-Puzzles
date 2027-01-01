prelude
import Init.Core
import Init.Tactics
import Init.Data.Nat.Basic
import Init.Data.List.Basic

/-!
Finite event traces with arbitrary unrecorded motion.
The projection and the lift may use different relations and different graphs.
A motion segment is an input relation. Theorems here do not check geometry.
-/

namespace Lifting

universe u v w z

/-- An observable event may have zero cost. Quiet steps emit nothing. -/
structure System (S : Type u) (E : Type v) where
  quiet : S → S → Prop
  event : S → E → S → Prop
  accepts : S → List E → Prop

variable {S : Type u} {E : Type v} {T : Type w} {U : Type z}

/-- The list retains the whole event trace in forward order. -/
inductive Run (A : System S E) : S → List E → S → Prop where
  | stop (x) : Run A x [] x
  | shift {x y z t} : A.quiet x y → Run A y t z → Run A x t z
  | emit {x y z t e} : A.event x e y → Run A y t z → Run A x (e :: t) z

variable {A : System S E} {B : System T E} {C : System U E}
variable {R : S → T → Prop} {Q : T → U → Prop}

theorem Run.join {a b c : S} {t s : List E}
    (p : Run A a t b) (q : Run A b s c) : Run A a (t ++ s) c := by
  induction p with
  | stop => exact q
  | shift h _ ih => exact Run.shift h (ih q)
  | emit h _ ih => exact Run.emit h (ih q)

/-- The last, possibly silent, adjustment is part of a physical solution. -/
theorem Run.finish {a b c : S} {t : List E}
    (p : Run A a t b) (q : Run A b [] c) : Run A a t c := by
  induction p with
  | stop => exact q
  | shift h _ ih => exact Run.shift h (ih q)
  | emit h _ ih => exact Run.emit h (ih q)

def Wins (A : System S E) (a : S) (t : List E) : Prop :=
  Exists (fun b => Run A a t b ∧ A.accepts b t)

/-- A local transfer test. The relation need only cover the indicated starts
and the landing states selected by the witnesses. -/
structure Transfer (A : System S E) (B : System T E) (R : S → T → Prop) : Prop where
  shift : ∀ {a b x}, R a x → A.quiet a b → Exists (fun y => Run B x [] y ∧ R b y)
  emit : ∀ {a b x e}, R a x → A.event a e b → Exists (fun y => Run B x [e] y ∧ R b y)
  finish : ∀ {a x t}, R a x → A.accepts a t →
    Exists (fun y => Run B x [] y ∧ B.accepts y t)

theorem Transfer.run (h : Transfer A B R) {a b : S} {t : List E}
    (p : Run A a t b) : ∀ {x}, R a x → Exists (fun y => Run B x t y ∧ R b y) := by
  induction p with
  | stop =>
    intro x r
    exact ⟨x, Run.stop x, r⟩
  | shift step _ ih =>
    intro x r
    exact Exists.elim (h.shift r step) (fun _ f =>
      Exists.elim (ih f.2) (fun y g => ⟨y, f.1.join g.1, g.2⟩))
  | emit step _ ih =>
    intro x r
    exact Exists.elim (h.emit r step) (fun _ f =>
      Exists.elim (ih f.2) (fun y g => ⟨y, f.1.join g.1, g.2⟩))

theorem Transfer.wins (h : Transfer A B R) {a : S} {x : T} {t : List E}
    (r : R a x) (w : Wins A a t) : Wins B x t :=
  Exists.elim w (fun _ p => Exists.elim (h.run p.1 r) (fun _ q =>
    Exists.elim (h.finish q.2 p.2) (fun y f => ⟨y, q.1.finish f.1, f.2⟩)))

/-- A sequence of independently checked changes of medium. -/
theorem Transfer.compose (h : Transfer A B R) (k : Transfer B C Q) :
    Transfer A C (fun a z => Exists (fun x => R a x ∧ Q x z)) := by
  constructor
  case shift =>
    intro a b z r step
    exact Exists.elim r (fun _ d => Exists.elim (h.shift d.1 step) (fun y f =>
      Exists.elim (k.run f.1 d.2) (fun u g => ⟨u, g.1, y, f.2, g.2⟩)))
  case emit =>
    intro a b z e r step
    exact Exists.elim r (fun _ d => Exists.elim (h.emit d.1 step) (fun y f =>
      Exists.elim (k.run f.1 d.2) (fun u g => ⟨u, g.1, y, f.2, g.2⟩)))
  case finish =>
    intro a z t r done
    exact Exists.elim r (fun _ d => Exists.elim (h.finish d.1 done) (fun _ f =>
      Exists.elim (k.run f.1 d.2) (fun _ g => Exists.elim (k.finish g.2 f.2)
        (fun u j => ⟨u, g.1.finish j.1, j.2⟩))))

/-- Collapse all silent motion in a physical model into its station label. -/
theorem projection (f : S → T)
    (silent : ∀ {a b}, A.quiet a b → f a = f b)
    (sound : ∀ {a b e}, A.event a e b → B.event (f a) e (f b))
    (accept : ∀ {a t}, A.accepts a t → B.accepts (f a) t) :
    Transfer A B (fun a x => f a = x) := by
  constructor
  case shift =>
    intro a b x r step
    exact ⟨x, Run.stop _, Eq.trans (Eq.symm (silent step)) r⟩
  case emit =>
    intro a b x e r step
    cases r
    exact ⟨f b, Run.emit (sound step) (Run.stop _), rfl⟩
  case finish =>
    intro a x t r done
    cases r
    exact ⟨f a, Run.stop _, accept done⟩

/-- Lift a discrete graph from selected landing poses. Departure and arrival
connectors are directed. No global connectivity of a station is assumed. -/
theorem ports (discrete : ∀ {a b}, ¬ A.quiet a b)
    (bridge : ∀ {a b x e}, R a x → A.event a e b →
      Exists (fun u => Exists (fun v => Exists (fun y =>
        Run B x [] u ∧ B.event u e v ∧ Run B v [] y ∧ R b y))))
    (dock : ∀ {a x t}, R a x → A.accepts a t →
      Exists (fun y => Run B x [] y ∧ B.accepts y t)) : Transfer A B R := by
  constructor
  case shift =>
    intro a b x _ step
    exact False.elim (discrete step)
  case emit =>
    intro a b x e r step
    exact Exists.elim (bridge r step) (fun _ p => Exists.elim p (fun _ q =>
      Exists.elim q (fun y f =>
        ⟨y, f.1.join (Run.emit f.2.1 f.2.2.1), f.2.2.2⟩)))
  case finish => exact dock

def Minimum (A : System S E) (a : S) (cost : List E → Nat) (k : Nat) : Prop :=
  Exists (fun t => Wins A a t ∧ cost t = k) ∧ ∀ t, Wins A a t → k ≤ cost t

/-- A may be a single certified route. C may admit extra routes. The same
event score, including an order-sensitive one, is used on all three systems. -/
theorem exact_between (lift : Transfer A B R) (project : Transfer B C Q)
    {a : S} {x : T} {z : U} (entry : R a x) (label : Q x z)
    (cost : List E → Nat) {t : List E} (witness : Wins A a t)
    (bound : ∀ s, Wins C z s → cost t ≤ cost s) :
    Minimum B x cost (cost t) :=
  ⟨⟨t, lift.wins entry witness, rfl⟩, fun s w => bound s (project.wins label w)⟩

/-- The same certificate can cover a whole set of initial physical poses.
The optimum is common, while quiet connector motions may depend on the pose. -/
theorem uniform_minimum (lift : Transfer A B R) (project : Transfer B C Q)
    {a : S} {z : U} (cost : List E → Nat) {t : List E} (witness : Wins A a t)
    (bound : ∀ s, Wins C z s → cost t ≤ cost s) :
    ∀ x, R a x → Q x z → Wins B x t ∧ Minimum B x cost (cost t) :=
  fun _ entry label =>
    ⟨lift.wins entry witness, exact_between lift project entry label cost witness bound⟩

/-- Observable checkpoints can be priced at zero. -/
def total (price : E → Nat) : List E → Nat
  | [] => 0
  | e :: t => price e + total price t

/-- A lower certificate may increase the outstanding distance during an
unrecorded move, but may not decrease it for free. -/
theorem run_bound (d : S → Nat) (price : E → Nat)
    (silent : ∀ {a b}, A.quiet a b → d a ≤ d b)
    (paid : ∀ {a b e}, A.event a e b → d a ≤ price e + d b)
    {a b : S} {t : List E} (p : Run A a t b) : d a ≤ total price t + d b := by
  induction p with
  | stop =>
    rw [total, Nat.zero_add]
    exact Nat.le_refl _
  | shift step _ ih => exact Nat.le_trans (silent step) ih
  | emit step _ ih =>
    rw [total, Nat.add_assoc]
    exact Nat.le_trans (paid step) (Nat.add_le_add_left ih _)

/-- Local lower checks plus a lift of just one winning event sequence. -/
theorem exact_by_potential (lift : Transfer A B R) (project : Transfer B C Q)
    {a : S} {x : T} {z : U} (entry : R a x) (label : Q x z)
    (d : U → Nat) (price : E → Nat)
    (silent : ∀ {i j}, C.quiet i j → d i ≤ d j)
    (paid : ∀ {i j e}, C.event i e j → d i ≤ price e + d j)
    (terminal : ∀ {i s}, C.accepts i s → d i = 0)
    {t : List E} (witness : Wins A a t) (tight : d z = total price t) :
    Minimum B x (total price) (d z) := by
  rw [tight]
  apply exact_between lift project entry label (total price) witness
  intro s win
  apply Exists.elim win
  intro u p
  have h := run_bound d price silent paid p.1
  rw [terminal p.2, tight] at h
  exact h

end Lifting
