-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace T
theorem pigeon : ∀ (n : Nat) (c : Fin (n + 1) → Fin n), ∃ j j', j ≠ j' ∧ c j = c j'
  | 0, c => (c 0).elim0
  | n + 1, c => by
    let t := c (Fin.last (n + 1))
    by_cases hit : ∃ j : Fin (n + 1), c j.castSucc = t
    · obtain ⟨j, hj⟩ := hit
      refine ⟨j.castSucc, Fin.last (n + 1), ?_, hj⟩
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    · have miss : ∀ j : Fin (n + 1), (c j.castSucc).val ≠ t.val := by
        intro j e
        exact hit ⟨j, Fin.ext e⟩
      let c' : Fin (n + 1) → Fin n := fun j =>
        if h : (c j.castSucc).val < t.val then ⟨(c j.castSucc).val, by have := t.isLt; omega⟩
        else ⟨(c j.castSucc).val - 1, by
          have := (c j.castSucc).isLt; have := miss j; omega⟩
      obtain ⟨j, j', ne, e⟩ := pigeon n c'
      refine ⟨j.castSucc, j'.castSucc, ?_, ?_⟩
      · intro h; apply ne; apply Fin.ext; have := congrArg Fin.val h; simpa using this
      · have m1 := miss j
        have m2 := miss j'
        have ev := congrArg Fin.val e
        apply Fin.ext
        simp only [c'] at ev
        split at ev <;> split at ev <;> simp at ev <;> omega
end T
