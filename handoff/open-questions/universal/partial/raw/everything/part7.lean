-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Examples that meet the hypotheses -/

/-- One NAND gate on two pieces. -/
def oneGate : CompactMachine.Circuit 2 1 where
  left _ := .inl 0
  right _ := .inl 1
  out := .inr 0

/-- The gate accepts every position but the one with both pieces on. -/
theorem oneGate_accepts (x : Fin 2 → Bool) : oneGate.Accepts x ↔ (x 0 && x 1) = false := by
  have e : oneGate.Accepts x ↔ oneGate.gate x 0 = true := Iff.rfl
  rw [e, CompactMachine.Circuit.gate_eq]
  show (!(x 0 && x 1)) = true ↔ _
  cases x 0 <;> cases x 1 <;> decide

/-- The box of the one-gate circuit: at most 414 parts, the three positions with at most one piece
on, and their loops. -/
theorem oneGate_box : ∃ (H : Type) (_ : PlatesOnRods.Listed H) (F : List (Rule (Fin 2 ⊕ H))),
    PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 414 ∧
      (PlatesOnRods.box F).Same (fun x => (x 0 && x 1) = false) ∧ (PlatesOnRods.box F).Single ∧
      Keeps (PlatesOnRods.box F) (fun x => (x 0 && x 1) = false) := by
  obtain ⟨H, l, F, -, -, parts, -, -, same, single, keep⟩ := circuit_all oneGate
  have e : oneGate.Accepts = fun x => (x 0 && x 1) = false :=
    funext fun x => propext (oneGate_accepts x)
  rw [e] at same keep
  exact ⟨H, l, F, Nat.le_trans parts (by omega), same, single, keep⟩

instance : UniversalPuzzle.Listed (Fin 2) := ⟨UniversalPuzzle.fins 2, UniversalPuzzle.fins_complete 2⟩

/-- Every two different pictures of two bits are joined by a move. The moves between `00` and `11`
and between `01` and `10` change both bits at once. -/
def allMoves : UniversalPuzzle.Puzzle (Fin 2 → Bool) := ⟨fun p q => p ≠ q, fun _ h => h rfl⟩

/-- Two gates. The second one is always on. -/
def alwaysOn : UniversalPuzzle.Gates (UniversalPuzzle.Input (Fin 2) Empty) 2 :=
  .add (.add .none (.inl (.inl (false, 0))) (.inl (.inl (false, 0)))) (.inl (.inl (false, 0)))
    (.inr 0)

theorem alwaysOn_says (x y : Fin 2 → Bool) :
    UniversalPuzzle.Says alwaysOn (.inr 1) (fun e => e.elim) x y := by
  show (!(x 0 && !(x 0 && x 0))) = true
  cases x 0 <;> rfl

/-- The box of the puzzle on pictures: at most 205 parts, exactly the solutions and the loops of
the complete graph on the four pictures. -/
theorem allMoves_box : ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
    (read : (K → Bool) → (Fin 2 → Bool)) (lo hi : Place),
    PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 205 ∧ (PlatesOnRods.box F).Made lo hi ∧
      Plays (PlatesOnRods.box F) read allMoves := by
  obtain ⟨K, l, F, read, lo, hi, parts, made, plays⟩ :=
    pictures_all (Z := allMoves) (pos := id) (fun _ _ h => Ne.symm h) (fun p => ⟨p, rfl⟩)
      (fun _ _ h => h) alwaysOn (.inr 1) fun x y ne => ⟨fun _ => .inr ne, fun _ => alwaysOn_says x y⟩
  have s : UniversalPuzzle.size (Fin 2) = 2 := UniversalPuzzle.fins_length 2
  rw [s] at parts
  exact ⟨K, l, F, read, lo, hi, parts, made, plays⟩

/-- The same puzzle through `puzzle_all`: at most 325 parts. -/
theorem allMoves_box' : ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
    (read : (K → Bool) → (Fin 2 → Bool)) (lo hi : Place),
    PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 325 ∧ (PlatesOnRods.box F).Made lo hi ∧
      Plays (PlatesOnRods.box F) read allMoves := by
  obtain ⟨K, l, F, read, lo, hi, parts, made, plays⟩ :=
    puzzle_all (Z := allMoves) (fun _ _ h => Ne.symm h) (fun _ => false) id (fun _ _ h => h)
      alwaysOn (.inr 1) (.inr 1) (.inr 1)
      (fun x y => ⟨fun _ => ⟨x, rfl⟩, fun _ => alwaysOn_says x y⟩)
      (fun x y => ⟨fun _ => ⟨y, rfl⟩, fun _ => alwaysOn_says x y⟩)
      (fun p q ne => ⟨fun _ => ne, fun _ => alwaysOn_says p q⟩)
  have s : UniversalPuzzle.size (Fin 2) = 2 := UniversalPuzzle.fins_length 2
  rw [s] at parts
  exact ⟨K, l, F, read, lo, hi, parts, made, plays⟩
