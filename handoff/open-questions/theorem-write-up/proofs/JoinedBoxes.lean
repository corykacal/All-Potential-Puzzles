-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import CompactMachine
import UniversalPuzzle
import GridMotion
import PlatesOnRods

/-!
# The solid boxes without open hypotheses

`PlatesOnRods.lean` stands alone. So three of its main theorems take a result of another file as a
hypothesis, and its theorem on continuous sliding speaks of steps. This file fills these places in.
Nothing here is a new idea. Each theorem is a join of theorems that Lean has accepted elsewhere.

* `every_box`: every set of positions of two-place pieces is a closed box of loose solid blocks.
* `circuit_box`: if a circuit of `g` NAND gates checks a position of `n` pieces, then
  `37 n + 40 g + 19` blocks are enough.
* `box_iff_undoable`: a finite puzzle is such a box exactly when its moves can be reversed.
* `small_box`: if a circuit of `g` NAND gates checks a move between pictures of `n` bits, then
  `14 n + 10 g + 7` blocks are enough. A move may change many things at once.
* `glide_route`: sliding many parts at once, at any speeds, reaches no other arrangement.

What is not covered: turning, gaps, loops, one-way moves, and how many moves a continuous motion
shows.

The files repeat the same definitions under their own names. Most of the work here is to carry
statements from one copy to the other. Put the four imported files in front of this one, in the
order of the import lines.
-/

namespace JoinedBoxes

variable {I V H P : Type}

/-! ### From `CompactMachine` to `PlatesOnRods` -/

theorem join_eq (x : V → Bool) (h : H → Bool) :
    CompactMachine.join x h = PlatesOnRods.join x h := by
  funext i
  cases i <;> rfl

theorem written_eq (F : List (List ((V ⊕ H) × Bool))) :
    CompactMachine.Written F = PlatesOnRods.Written F := by
  funext x h
  show CompactMachine.Meets F (CompactMachine.join x h) = PlatesOnRods.Meets F (PlatesOnRods.join x h)
  rw [join_eq]
  rfl

theorem route_iff {R : (V → Bool) → Prop} {x y : V → Bool} {k : Nat} :
    CompactMachine.Route R x k y ↔ PlatesOnRods.Route R x k y := by
  constructor <;> intro r
  · induction r with
    | stay a => exact .stay a
    | move _ m a ih => exact .move ih m a
  · induction r with
    | stay a => exact .stay a
    | move _ m a ih => exact .move ih m a

theorem play_iff {L : (V → Bool) → (H → Bool) → Prop} {x y : V → Bool} {h g : H → Bool} {k : Nat} :
    CompactMachine.Play L x h k y g ↔ PlatesOnRods.Play L x h k y g := by
  constructor <;> intro r
  · induction r with
    | stay a => exact .stay a
    | hidden _ m a ih => exact .hidden ih m a
    | visible _ m a ih => exact .visible ih m a
  · induction r with
    | stay a => exact .stay a
    | hidden _ m a ih => exact .hidden ih m a
    | visible _ m a ih => exact .visible ih m a

theorem same_puzzle {R : (V → Bool) → Prop} {F : List (List ((V ⊕ H) × Bool))}
    (s : CompactMachine.SamePuzzle R (CompactMachine.Written F)) :
    PlatesOnRods.SamePuzzle R (PlatesOnRods.Written F) := by
  rw [written_eq] at s
  exact ⟨s.positions, fun k x h y g a b => play_iff.symm.trans ((s.solutions k x h y g a b).trans route_iff)⟩

/-- `every_box` without its hypothesis. -/
theorem every_box (n : Nat) (R : (Fin n → Bool) → Prop) :
    ∃ (B : PlatesOnRods.Box (Fin n)) (_ : PlatesOnRods.Listed B.Part) (lo hi : PlatesOnRods.Place),
      B.Same R ∧ B.Single ∧ B.Made lo hi :=
  PlatesOnRods.every_box (fun _ R => by
    obtain ⟨K, inst, G, small, same⟩ := CompactMachine.every_puzzle R
    exact ⟨K, ⟨inst.all, inst.complete⟩, G, small, same_puzzle same⟩) n R

/-- `circuit_box` without its hypotheses. The box belongs to the circuit `C`. -/
theorem circuit_box {n g : Nat} (C : CompactMachine.Circuit n g) :
    ∃ (K : Type) (_ : PlatesOnRods.Listed K) (G : List (PlatesOnRods.Rule (Fin n ⊕ K))),
      (PlatesOnRods.box G).Same C.Accepts ∧ (PlatesOnRods.box G).Single ∧
      (PlatesOnRods.box G).Made
        (PlatesOnRods.low (17 * n + 16 * g + 9) (20 * n + 24 * g + 10))
        (PlatesOnRods.high (17 * n + 16 * g + 9) (20 * n + 24 * g + 10)) ∧
      PlatesOnRods.size (PlatesOnRods.box G).Part = 37 * n + 40 * g + 19 := by
  obtain ⟨same, small, rules, inner⟩ := CompactMachine.circuit_machine C
  letI : PlatesOnRods.Listed (CompactMachine.Inner C.wiring) :=
    ⟨CompactMachine.Listed.all, CompactMachine.Listed.complete⟩
  exact ⟨_, this, CompactMachine.compact C.wiring,
    PlatesOnRods.circuit_box _ (same_puzzle same) small rules inner⟩

/-! ### From `UniversalPuzzle` to `PlatesOnRods` -/

/-- The same puzzle in the other file. -/
def there (Z : PlatesOnRods.Puzzle P) : UniversalPuzzle.Puzzle P := ⟨Z.move, Z.changes⟩

theorem there_route {Z : PlatesOnRods.Puzzle P} {p q : P} {k : Nat} :
    (there Z).Route p k q ↔ Z.Route p k q := by
  constructor <;> intro r
  · induction r with
    | stay => exact .stay
    | move _ m ih => exact .move ih m
  · induction r with
    | stay => exact .stay
    | move _ m ih => exact .move ih m

theorem turns_iff {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t : I → Bool} {k m : Nat} :
    UniversalPuzzle.Play L read s k m t ↔ PlatesOnRods.Turns L read s k m t := by
  constructor <;> intro r
  · induction r with
    | stay a => exact .stay a
    | still _ m a e ih => exact .still ih m a e
    | turn _ m a e ih => exact .turn ih m a e
  · induction r with
    | stay a => exact .stay a
    | still _ m a e ih => exact .still ih m a e
    | turn _ m a e ih => exact .turn ih m a e

/-- `box_iff_undoable` without its hypothesis. The puzzle has finitely many positions, and it has at
least one. -/
theorem box_iff_undoable [UniversalPuzzle.Listed P] (start : P) (Z : PlatesOnRods.Puzzle P) :
    Z.Undoable ↔ ∃ (K : Type) (B : PlatesOnRods.Box K) (_ : PlatesOnRods.Listed B.Part)
      (lo hi : PlatesOnRods.Place) (read : (K → Bool) → P), B.Made lo hi ∧ B.Plays read Z :=
  PlatesOnRods.box_iff_undoable fun undo => by
    obtain ⟨K, inst, F, read, d, short, plays⟩ :=
      (UniversalPuzzle.machine_iff_undoable P start (there Z)).1 undo
    exact ⟨K, ⟨inst.all, inst.complete⟩, F, read, short, plays.shows, fun k s t a b =>
      (exists_congr fun _ => turns_iff.symm).trans ((plays.same k s t a b).trans there_route)⟩

/-! ### From `GridMotion` to `PlatesOnRods` -/

theorem steps_walk {K : Type} {shape : P → (K → Int) → Prop} {M : P → Prop} {g h : P → K → Int} :
    PlatesOnRods.Steps shape M g h ↔
      ∃ k, GridMotion.Walk (GridMotion.solids shape) (GridMotion.Step M) g k h := by
  constructor
  · intro r
    induction r with
    | stay a => exact ⟨0, .stay (GridMotion.legal_whole.2 a)⟩
    | step _ m a ih =>
      obtain ⟨k, w⟩ := ih
      exact ⟨k + 1, .step w m (GridMotion.legal_whole.2 a)⟩
  · rintro ⟨k, r⟩
    induction r with
    | stay a => exact .stay (GridMotion.legal_whole.1 a)
    | step _ m a ih => exact .step ih m (GridMotion.legal_whole.1 a)

/-- Continuous sliding. Parts may slide at once and at any speeds, without the latch or any other
house rule. The number of moves is not read off from the motion. -/
theorem glide_route {T : Type} [GridMotion.Continuum T] [PlatesOnRods.Listed V]
    {B : PlatesOnRods.Box V} [PlatesOnRods.Listed B.Part] {R : (V → Bool) → Prop} (same : B.Same R)
    (single : B.Single) {a b : B.Part → PlatesOnRods.Place} {x y : V → Bool} (fa : B.Fits a)
    (fb : B.Fits b) (ra : B.Reads a x) (rb : B.Reads b y) :
    GridMotion.Glide (GridMotion.solids B.solid) (· ≠ none)
        (GridMotion.marks (PlatesOnRods.grid a) : Option B.Part → PlatesOnRods.Axis → T)
        (GridMotion.marks (PlatesOnRods.grid b)) ↔ ∃ k, PlatesOnRods.Route R x k y := by
  have parts : ∀ p : Option B.Part, p ∈ none :: (PlatesOnRods.Listed.all : List B.Part).map some := by
    intro p
    cases p with
    | none => exact List.mem_cons_self _ _
    | some p => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, PlatesOnRods.Listed.complete p, rfl⟩)
  have axes : ∀ x : PlatesOnRods.Axis, x ∈ [PlatesOnRods.Axis.first, .second, .third] := by
    intro x
    cases x <;> simp
  exact (GridMotion.glide_iff_whole parts axes).trans
    (steps_walk.symm.trans (PlatesOnRods.steps_route same single fa fb ra rb))

/-- **A small box for a puzzle with a simple move test.** Every move can be reversed, and every
picture of `size V` bits shows a position. A circuit of `g` NAND gates tells of two different
pictures whether they show the same position or positions joined by a move. Then there is a closed
box of exactly `14 (size V) + 10 g + 7` loose solid blocks that is the puzzle. -/
theorem small_box [UniversalPuzzle.Listed V] {g : Nat} {Z : PlatesOnRods.Puzzle P}
    (undo : Z.Undoable) {pos : (V → Bool) → P} (onto : ∀ p, ∃ x, pos x = p)
    (C : UniversalPuzzle.Gates (UniversalPuzzle.Input V Empty) g)
    (out : UniversalPuzzle.Input V Empty ⊕ Fin g)
    (right : UniversalPuzzle.Right C out (fun e => e.elim) pos (there Z)) :
    ∃ (K : Type) (B : PlatesOnRods.Box K) (_ : PlatesOnRods.Listed B.Part)
      (lo hi : PlatesOnRods.Place) (read : (K → Bool) → P),
      PlatesOnRods.size B.Part = 14 * UniversalPuzzle.size V + 10 * g + 7 ∧
      B.Made lo hi ∧ B.Plays read Z := by
  obtain ⟨F, short, rules, pieces, plays⟩ := UniversalPuzzle.small_machine (Z := there Z) undo onto C out right
  letI : PlatesOnRods.Listed (UniversalPuzzle.Piece V g) :=
    ⟨UniversalPuzzle.Listed.all, UniversalPuzzle.Listed.complete⟩
  have machine : PlatesOnRods.Machine (PlatesOnRods.Meets F)
      (fun s => pos (UniversalPuzzle.shown s)) Z :=
    ⟨plays.shows, fun k s t a b =>
      (exists_congr fun _ => turns_iff.symm).trans ((plays.same k s t a b).trans there_route)⟩
  obtain ⟨one, two, three⟩ := PlatesOnRods.machine_box F short machine
  have pieces : PlatesOnRods.size (UniversalPuzzle.Piece V g) =
      4 * UniversalPuzzle.size V + 3 * g + 4 := pieces
  have rules : F.length = 10 * UniversalPuzzle.size V + 7 * g + 3 := rules
  refine ⟨_, _, inferInstance, _, _, _, ?_, two, one⟩
  rw [three, pieces, rules]
  omega

end JoinedBoxes

#print axioms JoinedBoxes.every_box
#print axioms JoinedBoxes.circuit_box
#print axioms JoinedBoxes.box_iff_undoable
#print axioms JoinedBoxes.small_box
#print axioms JoinedBoxes.glide_route


