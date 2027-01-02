s=open('A.lean').read()
s=s.replace("{h : P × Fin (m + 1)}","{h : P × Fin (m + 2)}").replace("⟨P × Fin (m + 1), _,","⟨P × Fin (m + 2), _,")
s=s.replace("""fun _ _ => mem_rows _ fun _ => by
      cases f _ _ <;> simp""","""fun _ _ => mem_rows _ fun _ => two _""")
s=s.replace("""  intro lt
  obtain ⟨i, j, ij""","""  intro lt
  have two : ∀ b : Bool, b ∈ [true, false] := fun b => by cases b <;> simp
  obtain ⟨i, j, ij""")
open('A.lean','w').write(s)
