# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
p="<notes>/hw/L1.lean"
t=open(p,encoding="utf-8").read()
i=t.index("/-- The contact table says which arrangements fit. -/")
t=t[:i]+'''/-- Only the place of a cell in its part matters. -/
theorem covers_move {s : Solid} {d e : Place} {x y z x' y' z' : Int} (h : Covers s d x y z)
    (hx : x - d.1 = x' - e.1) (hy : y - d.2.1 = y' - e.2.1) (hz : z - d.2.2 = z' - e.2.2) :
    Covers s e x' y' z' := by
  unfold Covers at *
  rw [← hx, ← hy, ← hz]
  exact h

/-- The contact table says which arrangements fit. -/
theorem free_fits (B : Box V) (a b : B.Part → Place) :
    B.Fits b ↔ (∀ p, Free B a p p (sub (b p) (a p))) ∧
      ∀ p q, p ≠ q → Free B a p q (sub (sub (b q) (a q)) (sub (b p) (a p))) := by
  constructor
  · intro h
    refine ⟨fun p => ⟨fun _ x y z c => ?_, fun ne => absurd rfl ne⟩,
      fun p q ne => ⟨fun e => absurd e ne, fun _ x y z c e => ?_⟩⟩
    · rw [add_sub] at c
      exact h.inside p x y z c
    · refine h.apart p q ne (x + ((b p).1 - (a p).1)) (y + ((b p).2.1 - (a p).2.1))
        (z + ((b p).2.2 - (a p).2.2)) (covers_move c ?_ ?_ ?_) (covers_move e ?_ ?_ ?_) <;>
        simp only [add, sub] <;> omega
  · intro ⟨one, two⟩
    refine ⟨fun p x y z c => ?_, fun p q ne x y z c e => ?_⟩
    · have h := (one p).1 rfl x y z
      rw [add_sub] at h
      exact h c
    · refine (two p q ne).2 ne (x - ((b p).1 - (a p).1)) (y - ((b p).2.1 - (a p).2.1))
        (z - ((b p).2.2 - (a p).2.2)) (covers_move c ?_ ?_ ?_) (covers_move e ?_ ?_ ?_) <;>
        simp only [add, sub] <;> omega
'''
open(p,"w",encoding="utf-8",newline="\n").write(t)
