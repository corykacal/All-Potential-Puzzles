s=open('A.lean').read()
s=s.replace("        show c.1.1 = b.1.1\n        rw [e, e', put_self]","        show c.1.1 = b.1.1\n        rw [e, e']; exact put_self b.1.1 i")
s=s.replace("          subst b\n          have b : put t","          rw [b]\n          have b : put t")
i=s.index("  -- What the front and the back"); 
s=s[:i]+'''  -- What the front of one and the back of the other have in common.
  have cross : ∀ {a b a' b' : Fin w × Fin w} {s t}, S.Fits (P a b) s → S.Fits (P a' b') t →
      s 1 = t 1 → a.1.val = b'.1.val ∨ a.1.val = b'.2.val ∨ a.2.val = b'.1.val ∨
        a.2.val = b'.2.val := by
    intro a b a' b' s t x y e
    obtain ⟨v, x | x, y | y⟩ := acc _ _ (splice x y e)
    · exact .inl (congrArg _ (x.symm.trans y))
    · exact .inr (.inl (congrArg _ (x.symm.trans y)))
    · exact .inr (.inr (.inl (congrArg _ (x.symm.trans y))))
    · exact .inr (.inr (.inr (congrArg _ (x.symm.trans y))))
  refine ⟨fun c => (find c).choose 1, fun c d e => ?_⟩
  have e : (find c).choose 1 = (find d).choose 1 := e
  obtain ⟨c0, c1, c2⟩ := (find c).choose_spec
  obtain ⟨d0, d1, d2⟩ := (find d).choose_spec
  generalize (find c).choose = s at *
  generalize (find d).choose = t at *
  have same : c.1.val = d.1.val ∧ c.2.val = d.2.val := by
    rcases Nat.lt_trichotomy c.1.val c.2.val with l | l | l <;>
      rcases Nat.lt_trichotomy d.1.val d.2.val with l' | l' | l'
    · have h1 := cross (c1 l).1 (d1 l').1 e
      have h2 := cross (c1 l).2 (d1 l').1 e
      simp only [one] at h1 h2; omega
    · have h1 := cross (c1 l).1 (d0 (Fin.ext l')) e
      have h2 := cross (c1 l).2 (d0 (Fin.ext l')) e
      simp only [one] at h1 h2; omega
    · have h1 := cross (c1 l).1 (d2 l').1 e
      have h2 := cross (c1 l).2 (d2 l').1 e
      simp only [one] at h1 h2; omega
    · have h1 := cross (d1 l').1 (c0 (Fin.ext l)) e.symm
      have h2 := cross (d1 l').2 (c0 (Fin.ext l)) e.symm
      simp only [one] at h1 h2; omega
    · have h1 := cross (c0 (Fin.ext l)) (d0 (Fin.ext l')) e
      omega
    · have h1 := cross (c0 (Fin.ext l)) (d2 l').1 e
      have h2 := cross (c0 (Fin.ext l)) (d2 l').2 e
      simp only [one] at h1 h2; omega
    · have h1 := cross (d1 l').1 (c2 l).1 e.symm
      have h2 := cross (d1 l').2 (c2 l).1 e.symm
      simp only [one] at h1 h2; omega
    · have h1 := cross (d0 (Fin.ext l')) (c2 l).1 e.symm
      have h2 := cross (d0 (Fin.ext l')) (c2 l).2 e.symm
      simp only [one] at h1 h2; omega
    · have h1 := cross (c2 l).1 (d2 l').1 e
      have h2 := cross (c2 l).1 (d2 l').2 e
      have h3 := cross (d2 l').1 (c2 l).1 e.symm
      simp only [one] at h1 h2 h3; omega
  exact Prod.ext (Fin.ext same.1) (Fin.ext same.2)

end FlexiblePart
'''
open('A.lean','w').write(s)
