-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## Plays and how they are counted -/

section Runs

variable {S T R R' : Type}

/-- `Run step read a k b`: the machine gets from `a` to `b`, and exactly `k` of its steps change what
is read. -/
inductive Run (step : S → S → Prop) (read : S → R) (a : S) : Nat → S → Prop
  | stay : Run step read a 0 a
  | still {k b c} : Run step read a k b → step b c → read c = read b → Run step read a k c
  | turn {k b c} : Run step read a k b → step b c → read c ≠ read b → Run step read a (k + 1) c

theorem Run.trans {step : S → S → Prop} {read : S → R} {a b c : S} {k l : Nat}
    (p : Run step read a k b) (q : Run step read b l c) : Run step read a (k + l) c := by
  induction q with
  | stay => exact p
  | still _ s e ih => exact .still ih s e
  | turn _ s e ih => exact .turn ih s e

theorem Run.zero {step : S → S → Prop} {read : S → R} {a b c : S} {k : Nat}
    (p : Run step read a 0 b) (q : Run step read b k c) : Run step read a k c := by
  have r := p.trans q
  rwa [Nat.zero_add] at r

/-- A machine that copies every single step of another one copies all its plays. -/
theorem Run.lift {step : S → S → Prop} {read : S → R} {step' : T → T → Prop} {read' : T → R'}
    (I : S → Prop) (f : S → T)
    (keep : ∀ a b, I a → step a b → I b ∧
      (read b = read a → Run step' read' (f a) 0 (f b)) ∧
      (read b ≠ read a → Run step' read' (f a) 1 (f b)))
    {a b : S} {k : Nat} (ia : I a) (p : Run step read a k b) :
    I b ∧ Run step' read' (f a) k (f b) := by
  induction p with
  | stay => exact ⟨ia, .stay⟩
  | still _ s e ih =>
    have t := keep _ _ ih.1 s
    exact ⟨t.1, ih.2.trans (t.2.1 e)⟩
  | turn _ s e ih =>
    have t := keep _ _ ih.1 s
    exact ⟨t.1, ih.2.trans (t.2.2 e)⟩

/-- If every step has a step back, then every play has a play back with the same count. -/
theorem Run.back {step step' : S → S → Prop} {read : S → R} (fair : ∀ a b, step a b → step' b a)
    {a b : S} {k : Nat} (p : Run step read a k b) : Run step' read b k a := by
  induction p with
  | stay => exact .stay
  | still _ s e ih => exact Run.zero (.still .stay (fair _ _ s) e.symm) ih
  | @turn k b c _ s e ih =>
    have q := (Run.turn .stay (fair _ _ s) fun c => e c.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at q

end Runs
