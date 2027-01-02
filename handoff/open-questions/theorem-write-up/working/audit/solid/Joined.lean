-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The hypotheses of `every_box`, `circuit_box`, `box_iff_undoable` and the continuous reading of
`steps_route` in `PlatesOnRods.lean`, filled in by the theorems of the other files.

Order of concatenation, all from /root/app/proofs, then this file:

  CompactMachine.lean  UniversalPuzzle.lean  GridMotion.lean  PlatesOnRods.lean  Joined.lean

  cd /root/app/proofs && cat CompactMachine.lean UniversalPuzzle.lean GridMotion.lean \
    PlatesOnRods.lean /root/out/audit/solid/Joined.lean | lean --stdin

None of the four files has an import, and each stays in its own namespace. The files repeat the same
definitions under different names, so the work here is only to carry statements across the copies.
-/

namespace Joined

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

end Joined

#check @Joined.every_box
#check @Joined.circuit_box
#check @Joined.box_iff_undoable
#check @Joined.glide_route
#print axioms Joined.every_box
#print axioms Joined.circuit_box
#print axioms Joined.box_iff_undoable
#print axioms Joined.glide_route
