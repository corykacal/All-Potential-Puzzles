-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PlatesOnRods
namespace HiddenWork
section Rods
open PlatesOnRods
variable {V H I : Type}

/-- The choice that the rod looks at in a place. -/
def at3 (m0 m1 m2 : Bool) (w : Bool × Bool) : Bool := if w.2 then m2 else if w.1 then m1 else m0

/-- The debt of a rod in quarters of a push. `e01` says that choices `0` and `1` are equal, and so
on. `m0`, `m1` and `m2` say which choices are met. -/
def table (e01 e02 e12 m0 m1 m2 : Bool) (w : Bool × Bool) : Nat :=
  match e01, e02, e12 with
  | true, true, _ => 0
  | true, false, _ => if m0 && m2 then 1 else 0
  | false, true, _ => match m0, m1, w with
    | true, true, (false, true) => 5
    | true, true, _ => 1
    | true, false, (false, true) => 2
    | _, _, _ => 0
  | false, false, true => match m0, m1, w with
    | true, true, (true, true) => 5
    | true, true, _ => 1
    | false, true, (true, true) => 2
    | _, _, _ => 0
  | false, false, false => match m0, m1, m2, w with
    | false, false, true, _ => 2
    | true, true, false, _ => 1
    | true, false, true, (false, false) => 3
    | true, false, true, (false, true) => 1
    | true, false, true, (true, true) => 5
    | false, true, true, (true, false) => 3
    | false, true, true, (true, true) => 1
    | false, true, true, (false, true) => 5
    | true, true, true, (_, false) => 4
    | true, true, true, (_, true) => 2
    | _, _, _, _ => 0

theorem table_le : ∀ e01 e02 e12 m0 m1 m2 a b, table e01 e02 e12 m0 m1 m2 (a, b) ≤ 5 := by decide

/-- One move of a piece, seen from one rod. `f0`, `f1` and `f2` say which choices name the piece.
-/
def plan (e01 e02 e12 f0 f1 f2 m0 m1 m2 a b : Bool) : Bool :=
  let on := at3 m0 m1 m2
  let on' := at3 (xor m0 f0) (xor m1 f1) (xor m2 f2)
  let old := table e01 e02 e12 m0 m1 m2 (a, b) + if f0 || f1 || f2 then 3 else 0
  let new := table e01 e02 e12 (xor m0 f0) (xor m1 f1) (xor m2 f2)
  (on' (a, b) && decide (new (a, b) ≤ old)) ||
  (on (!a, b) && on' (!a, b) && decide (4 + new (!a, b) ≤ old)) ||
  (on (a, !b) && on' (a, !b) && decide (4 + new (a, !b) ≤ old)) ||
  (on (!a, b) && on (!a, !b) && on' (!a, !b) && decide (8 + new (!a, !b) ≤ old)) ||
  (on (a, !b) && on (!a, !b) && on' (!a, !b) && decide (8 + new (!a, !b) ≤ old))

/-- What the ties between the choices say. -/
def ties (e01 e02 e12 f0 f1 f2 m0 m1 m2 : Bool) : Bool :=
  (!e01 || (f0 == f1 && m0 == m1)) && (!e02 || (f0 == f2 && m0 == m2)) &&
  (!e12 || (f1 == f2 && m1 == m2)) && (!(f0 && f1) || e01) && (!(f0 && f2) || e02) &&
  (!(f1 && f2) || e12) && (!(e01 && e02) || e12) && (!(e01 && e12) || e02) && (!(e02 && e12) || e01)

set_option maxRecDepth 100000 in
theorem plan_ok : ∀ e01 e02 e12 f0 f1 f2 m0 m1 m2 a b,
    (!ties e01 e02 e12 f0 f1 f2 m0 m1 m2 || !at3 m0 m1 m2 (a, b) ||
      !((xor m0 f0) || (xor m1 f1) || (xor m2 f2)) ||
      plan e01 e02 e12 f0 f1 f2 m0 m1 m2 a b) = true := by
  decide
end Rods
end HiddenWork
