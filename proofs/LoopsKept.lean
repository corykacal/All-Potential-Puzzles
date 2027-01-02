/-!
WORK IN PROGRESS. So far this file holds the definitions and the basic facts about walks and
loops. Still unproved: no_loops, same_loops, rods_keep_loops, split_keeps_loops and
every_puzzle_keeps_loops.

Every puzzle can be rebuilt from parts that only get in each other's way two at a time, and the
new machine has the same solutions and the same loops.
-/

namespace LoopsKept

variable {I J K M V H P Q : Type}

/-! ### Positions, moves, walks and loops

Every piece has two places. A position says for each piece in which place it is. -/

/-- The piece `i` changes its place and every other piece stays. -/
def Flip (i : I) (x y : I → Bool) : Prop := y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- One piece changes position and every other piece stays. -/
def OneMove (x y : I → Bool) : Prop := ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A walk through legal positions. The list holds the positions after the first one. -/
inductive Walk (S : (I → Bool) → Prop) : (I → Bool) → List (I → Bool) → (I → Bool) → Prop
  | stop {x} : S x → Walk S x [] x
  | move {x y z a} : S x → OneMove x y → Walk S y a z → Walk S x (y :: a) z

/-- Two walks from `x` deform into each other. There are two ways to change a walk. A move and
its undo may be cancelled or put in. Two moves of different pieces in a row may be swapped
when all four positions are legal. A walk that comes back to its start is a loop, and loops up
to deformation are the fundamental group of the space of positions. -/
inductive Deform (S : (I → Bool) → Prop) :
    (I → Bool) → List (I → Bool) → List (I → Bool) → Prop
  | refl (x a) : Deform S x a a
  | symm {x a b} : Deform S x a b → Deform S x b a
  | trans {x a b c} : Deform S x a b → Deform S x b c → Deform S x a c
  | cons {x y a b} : S y → OneMove x y → Deform S y a b → Deform S x (y :: a) (y :: b)
  | back {x y} (a) : S y → OneMove x y → Deform S x (y :: x :: a) a
  | square {x y z u i j} (a) : i ≠ j → S y → S z → S u → Flip i x y → Flip j y z →
      Flip j x u → Flip i u z → Deform S x (y :: z :: a) (u :: z :: a)

/-- What the pieces `e v` of a machine show when the machine is in the state `s`. -/
def look (e : V → I) (s : I → Bool) : V → Bool := fun v => s (e v)

open Classical in
/-- What a walk of the machine shows. Moves that change nothing visible are left out. -/
noncomputable def seen (e : V → I) : (I → Bool) → List (I → Bool) → List (V → Bool)
  | _, [] => []
  | s, t :: a => if look e t = look e s then seen e t a else look e t :: seen e t a

/-- The machine `S` has the same solutions and the same loops as the puzzle `R`. The piece `v`
of the puzzle is the piece `e v` of the machine.

* `fit` and `fill`: the machine shows the legal positions and no others.
* `play`: every walk of the machine shows a walk of the puzzle.
* `lift`: every walk of the puzzle can be played between any two states of the machine that
  show its ends, without any extra visible move.
* `loops`: two walks of the machine with the same ends deform into each other exactly when the
  walks that they show do. -/
structure SameLoops (e : V → I) (R : (V → Bool) → Prop) (S : (I → Bool) → Prop) : Prop where
  fit : ∀ s, S s → R (look e s)
  fill : ∀ x, R x → ∃ s, S s ∧ look e s = x
  play : ∀ {s a t}, Walk S s a t → Walk R (look e s) (seen e s a) (look e t)
  lift : ∀ {s t w}, S s → S t → Walk R (look e s) w (look e t) → ∃ a, Walk S s a t ∧ seen e s a = w
  loops : ∀ {s t a b}, Walk S s a t → Walk S s b t →
    (Deform S s a b ↔ Deform R (look e s) (seen e s a) (seen e s b))

/-! ### Walks -/

section Walks

variable {S T : (I → Bool) → Prop} {x y z : I → Bool} {a b c : List (I → Bool)} {i : I}

theorem Flip.symm (h : Flip i x y) : Flip i y x :=
  ⟨fun e => h.1 e.symm, fun j n => (h.2 j n).symm⟩

theorem OneMove.symm (h : OneMove x y) : OneMove y x :=
  let ⟨i, k⟩ := h
  ⟨i, Flip.symm k⟩

theorem OneMove.ne (h : OneMove x y) : y ≠ x := fun e =>
  let ⟨i, a, _⟩ := h
  a (congrFun e i)

theorem Walk.first (h : Walk S x a y) : S x := by
  cases h <;> assumption

theorem Walk.last (h : Walk S x a y) : S y := by
  induction h with
  | stop ok => exact ok
  | move _ _ _ ih => exact ih

theorem Walk.append (h : Walk S x a y) (k : Walk S y b z) : Walk S x (a ++ b) z := by
  induction h with
  | stop _ => exact k
  | move ok m _ ih => exact .move ok m (ih k)

theorem Walk.mono (f : ∀ x, S x → T x) (h : Walk S x a y) : Walk T x a y := by
  induction h with
  | stop ok => exact .stop (f _ ok)
  | move ok m _ ih => exact .move (f _ ok) m ih

/-- The same walk can be put in front of both sides of a deformation. -/
theorem Deform.left (h : Walk S x a y) (k : Deform S y b c) : Deform S x (a ++ b) (a ++ c) := by
  induction h with
  | stop _ => exact k
  | move _ m w ih => exact .cons w.first m (ih k)

/-- The same walk can be put behind both sides of a deformation. -/
theorem Deform.right (c : List (I → Bool)) (h : Deform S x a b) :
    Deform S x (a ++ c) (b ++ c) := by
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih => exact .cons ok m ih
  | back _ ok m => exact .back _ ok m
  | square _ n oy oz ou f g f' g' => exact .square _ n oy oz ou f g f' g'

/-- A deformation keeps the end of a walk. -/
theorem Deform.walk (h : Deform S x a b) : ∀ y, Walk S x a y ↔ Walk S x b y := by
  induction h with
  | refl _ _ => exact fun _ => Iff.rfl
  | symm _ ih => exact fun y => (ih y).symm
  | trans _ _ ih1 ih2 => exact fun y => (ih1 y).trans (ih2 y)
  | cons _ _ _ ih =>
    intro y
    constructor
    · intro w
      cases w with
      | move ok m w => exact .move ok m ((ih y).1 w)
    · intro w
      cases w with
      | move ok m w => exact .move ok m ((ih y).2 w)
  | back a oy m =>
    intro y
    constructor
    · intro w
      cases w with
      | move _ _ w =>
        cases w with
        | move _ _ w => exact w
    · intro w
      exact .move w.first m (.move oy m.symm w)
  | square a _ oy _ ou f g f' g' =>
    intro y
    constructor
    · intro w
      cases w with
      | move ok _ w =>
        cases w with
        | move _ _ w => exact .move ok ⟨_, f'⟩ (.move ou ⟨_, g'⟩ w)
    · intro w
      cases w with
      | move ok _ w =>
        cases w with
        | move _ _ w => exact .move ok ⟨_, f⟩ (.move oy ⟨_, g⟩ w)

/-- Every walk can be walked back. -/
theorem Walk.reverse (h : Walk S x a y) :
    ∃ b, Walk S y b x ∧ Deform S x (a ++ b) [] ∧ Deform S y (b ++ a) [] := by
  induction h with
  | stop ok => exact ⟨[], .stop ok, .refl _ _, .refl _ _⟩
  | @move c x e a ok m w ih =>
    obtain ⟨b, r, s, t⟩ := ih
    have step : Walk S x [c] c := .move w.first m.symm (.stop ok)
    refine ⟨b ++ [c], r.append step, ?_, ?_⟩
    · have := (Deform.cons w.first m (s.right [c])).trans (.back [] w.first m)
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using this
    · have := (Deform.left r (Deform.back a ok m.symm)).trans t
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- If every walk that returns to its start can be deformed to nothing, then any two walks with
the same ends deform into each other. -/
theorem same_of_closed (closed : ∀ {x a}, Walk S x a x → Deform S x a [])
    (h : Walk S x a y) (k : Walk S x b y) : Deform S x a b := by
  obtain ⟨b', r, _, t⟩ := k.reverse
  have h1 : Deform S x (a ++ (b' ++ b)) a := by
    simpa only [List.append_nil] using Deform.left h t
  have h2 : Deform S x (a ++ (b' ++ b)) b := by
    simpa only [List.append_assoc, List.nil_append] using (closed (h.append r)).right b
  exact h1.symm.trans h2

end Walks

end LoopsKept
