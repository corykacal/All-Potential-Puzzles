-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
example (p : ∃ x : Nat, x = 1 ∧ True) : True := by
  obtain ⟨x, hx, -⟩ := p
  trivial
example (l m : List Nat) (a : Nat) : l ++ a :: m = (l ++ [a]) ++ m := by simp
example : ∀ (l : List Nat), l ++ [] = l := by intro l; simp
theorem t (a b : Nat × Nat) (h : (a.2, a.1) = b) : (b.2, b.1) = a := by subst h; rfl
#check @List.append_assoc
#check @EqvGen
