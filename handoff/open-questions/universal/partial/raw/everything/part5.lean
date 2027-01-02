-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### First answer: positions given by a circuit, commuting moves may be swapped -/

/-- **Size, rules, loops and prices at once.** Let a circuit of `g` NAND gates recognise the legal
positions of `n` two-place pieces. Then there is one closed box of loose solid blocks with these
properties.

* It has at most `151 n + 72 g + 40` parts: a plate for each of the `n` pieces, `54 n + 24 g + 15`
  hidden plates and at most `96 n + 48 g + 25` rods. The walls and all parts are one block each, and
  the outside has the stated measures (`Made`).
* After one level cut every part lifts straight out (`Lifts`).
* It shows exactly the legal positions, plays with exactly `k` slides of shown plates match solutions
  with exactly `k` moves (`Same`), and pushing several parts at once gains nothing (`Single`).
* It has exactly the loops of the puzzle, where two independent moves may be swapped (`Keeps`). By
  `Keeps.cheapest` the least number of shown moves in every class of plays is the length of the
  shortest solution in the class of solutions that it shows. -/
theorem circuit_all {n g : Nat} (C : CompactMachine.Circuit n g) :
    ∃ (H : Type) (_ : PlatesOnRods.Listed H) (F : List (Rule (Fin n ⊕ H))),
      PlatesOnRods.size H = 54 * n + 24 * g + 15 ∧ F.length ≤ 96 * n + 48 * g + 25 ∧
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 151 * n + 72 * g + 40 ∧
      (PlatesOnRods.box F).Made (PlatesOnRods.low (55 * n + 24 * g + 15) F.length)
        (PlatesOnRods.high (55 * n + 24 * g + 15) F.length) ∧
      (∀ a, (PlatesOnRods.box F).Fits a →
        (∀ p, PlatesOnRods.Whole (PlatesOnRods.piece F a p)) ∧
          PlatesOnRods.Lifts (PlatesOnRods.piece F a) PlatesOnRods.Piece.turn) ∧
      (PlatesOnRods.box F).Same C.Accepts ∧ (PlatesOnRods.box F).Single ∧
      Keeps (PlatesOnRods.box F) C.Accepts := by
  obtain ⟨A, small, count, inner⟩ := ThreeCopies.circuit_keeps_loops C
  let E : List (Rule (Fin n ⊕ ThreeCopies.Inner C.wiring)) := ThreeCopies.machine C.wiring
  have A : LoopsKept.SameLoops Sum.inl C.Accepts (Meets E) := A
  have small : ∀ c, c ∈ E → c.length ≤ 3 := small
  have count : E.length = 96 * n + 48 * g + 25 := count
  let here : PlatesOnRods.Listed (ThreeCopies.Inner C.wiring) :=
    ⟨LoopsKept.Listed.all, LoopsKept.Listed.complete⟩
  have hidden : PlatesOnRods.size (ThreeCopies.Inner C.wiring) = 54 * n + 24 * g + 15 := inner
  have keep := rules_keep small A
  rw [← trim_meets E] at A
  have small' : ∀ c, c ∈ trim E → c.length ≤ 3 := fun c hc => small c (trim_mem.1 hc).1
  have fewer := trim_length E
  rw [count] at fewer
  obtain ⟨same, single, made, parts⟩ := PlatesOnRods.rules_box (trim E) small' (same_puzzle A)
  have total : PlatesOnRods.size (Fin n ⊕ ThreeCopies.Inner C.wiring) = 55 * n + 24 * g + 15 := by
    rw [PlatesOnRods.size_sum, PlatesOnRods.size_fin, hidden]; omega
  rw [total] at made
  refine ⟨_, here, trim E, hidden, fewer, ?_, made,
    fun a h => PlatesOnRods.box_opens small' h, same, single, keep⟩
  rw [parts, PlatesOnRods.size_fin, hidden]
  omega
