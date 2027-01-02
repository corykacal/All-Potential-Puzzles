import PlatesOnRods
import UniversalBox

/-!
WORK IN PROGRESS. How many hidden pushes a visible move takes.

In the boxes of this library hidden parts move between the moves that a person sees, and the
theorems about these boxes count only the visible moves. A person has to make the hidden pushes
too. This file counts them.

Still unproved here: the counts for the universal box and the general law for few hidden parts.
-/

namespace HiddenWork

section Rods

open PlatesOnRods

variable {V H I : Type}

/-! ## Runs of single pushes -/

/-- A run of single pushes, first push first. The list names the part of every push. A push moves
one part by one cube, and everything fits before and after it. -/
inductive Run (B : Box V) : (B.Part → Place) → List B.Part → (B.Part → Place) → Prop
  | stay {a} : B.Fits a → Run B a [] a
  | push {a b c p l} : B.Fits a → Slide p a b → Run B b l c → Run B a (p :: l) c

theorem Run.start {B : Box V} {a b : B.Part → Place} {l : List B.Part} (r : Run B a l b) :
    B.Fits a := by
  cases r <;> assumption

theorem Run.trans {B : Box V} {a b c : B.Part → Place} {l m : List B.Part} (r : Run B a l b)
    (q : Run B b m c) : Run B a (l ++ m) c := by
  induction r with
  | stay _ => exact q
  | push fits s _ ih => exact .push fits s (ih q)

/-- The pieces that move in a run, in order. -/
def moves {m : Nat} : List (I ⊕ Fin m) → List I
  | [] => []
  | .inl i :: l => i :: moves l
  | .inr _ :: l => moves l

/-- How often rod `r` is pushed in a run. -/
def pushed {m : Nat} (r : Fin m) : List (I ⊕ Fin m) → Nat
  | [] => 0
  | .inl _ :: l => pushed r l
  | .inr q :: l => (if q = r then 1 else 0) + pushed r l

/-- How many pushes of rods a run has. -/
def rods {m : Nat} : List (I ⊕ Fin m) → Nat
  | [] => 0
  | .inl _ :: l => rods l
  | .inr _ :: l => 1 + rods l

theorem moves_append {m : Nat} (k l : List (I ⊕ Fin m)) : moves (k ++ l) = moves k ++ moves l := by
  induction k with
  | nil => rfl
  | cons p k ih => cases p <;> simp [moves, ih]

theorem pushed_append {m : Nat} (r : Fin m) (k l : List (I ⊕ Fin m)) :
    pushed r (k ++ l) = pushed r k + pushed r l := by
  induction k with
  | nil => simp [pushed]
  | cons p k ih => cases p <;> simp [pushed, ih, Nat.add_assoc]

/-- Every push moves a piece or a rod. -/
theorem length_moves {m : Nat} (l : List (I ⊕ Fin m)) : l.length = (moves l).length + rods l := by
  induction l with
  | nil => rfl
  | cons p l ih => cases p <;> simp only [List.length_cons, moves, rods, ih] <;> omega

/-! ## Tours -/

/-- The pieces of the list move one after the other, and every position on the way meets the
rules. -/
inductive Tour (F : List (Rule I)) : (I → Bool) → List I → (I → Bool) → Prop
  | stay {s} : Meets F s → Tour F s [] s
  | move {s t u i l} : Meets F s → t i ≠ s i → (∀ j, j ≠ i → t j = s j) → Tour F t l u →
      Tour F s (i :: l) u

theorem Tour.start {F : List (Rule I)} {s t : I → Bool} {l : List I} (h : Tour F s l t) :
    Meets F s := by
  cases h <;> assumption

/-- Rule `c` names piece `i`. -/
def Names (c : Rule I) (i : I) : Prop := ∃ b, (i, b) ∈ c

open Classical in
/-- How many moves of the list move a piece that rule `c` names. -/
noncomputable def hits (c : Rule I) : List I → Nat
  | [] => 0
  | i :: l => (if Names c i then 1 else 0) + hits c l

/-- The pushes come in blocks. A block pushes some rods and then moves one piece. It pushes only
rods whose rules name this piece, and each of them at most twice. -/
inductive Blocks (F : List (Rule I)) : List (I ⊕ Fin F.length) → List I → Prop
  | none : Blocks F [] []
  | block {P L i l} : moves P = [] → (∀ r, pushed r P ≠ 0 → Names (F.get r) i) →
      (∀ r, pushed r P ≤ 2) → Blocks F L l → Blocks F (P ++ .inl i :: L) (i :: l)

theorem Blocks.moves_eq {F : List (Rule I)} {L : List (I ⊕ Fin F.length)} {l : List I}
    (b : Blocks F L l) : moves L = l := by
  induction b with
  | none => rfl
  | block e _ _ _ ih => rw [moves_append, e, List.nil_append, moves, ih]

end Rods

end HiddenWork
