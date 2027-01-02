s=open('A.lean').read()
s=s.replace("cases d <;> simp only [Cell.go, Cell.mk.injEq] <;> omega\n","cases d <;> simp only [Cell.go, Cell.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega\n")
i=s.index("/-- While some parts are one step ahead"); j=s.index("/-- How many members of a list have")
new='''/-- While the parts in `D` are one step ahead of a legal arrangement, pushing some of them back
moves only parts that are ahead. Fewer parts `E` are ahead then, and the arrangement is legal. -/
theorem pull_back (H : I → Prop) (ha : B.Legal a) (hr : B.Legal (moved a d D))
    (sub : ∀ i, H i → D i) : ∃ E : I → Prop,
      (∀ i, E i ↔ D i ∧ ¬ B.Pushed (moved a d D) d.flip H i) ∧
      moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) = moved a d E ∧
      B.Legal (moved a d E) := by
  have key : ∀ i, B.Pushed (moved a d D) d.flip H i → D i := by
    intro i p
    induction p with
    | held h => exact sub _ h
    | @next i j c _ f g ih =>
      apply Classical.byContradiction
      intro no
      rw [fills_still no] at g
      have f' : B.Fills a i (c.go d.flip) := by
        rw [← fills_moved (d := d) ih, flip_go]
        exact f
      exact ha.apart i j _ (fun e => no (e ▸ ih)) f' g
  obtain ⟨E, hE⟩ : ∃ E : I → Prop, ∀ i, E i ↔ D i ∧ ¬ B.Pushed (moved a d D) d.flip H i :=
    ⟨_, fun _ => Iff.rfl⟩
  have up : ∀ {i c}, E i → B.Fills (moved a d E) i c → B.Fills (moved a d D) i c := by
    intro i c p f
    rw [← flip_go c d] at f ⊢
    rw [fills_moved p] at f
    rw [fills_moved ((hE i).1 p).1]
    exact f
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · funext i
    by_cases p : B.Pushed (moved a d D) d.flip H i
    · have q : D i := key i p
      have r : ¬ E i := fun h => ((hE i).1 h).2 p
      have e : moved a d D i = (a i).go d := if_pos q
      have e' : moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) i =
        (moved a d D i).go d.flip := if_pos p
      have e'' : moved a d E i = a i := if_neg r
      rw [e', e'', e, go_flip]
    · have e' : moved (moved a d D) d.flip (B.Pushed (moved a d D) d.flip H) i =
        moved a d D i := if_neg p
      rw [e']
      by_cases q : D i <;> simp [moved, hE, p, q]
  · intro i c f
    by_cases p : E i
    · exact hr.inside i c (up p f)
    · rw [fills_still p] at f
      exact ha.inside i c f
  · have half : ∀ i j c, E i → ¬ E j → i ≠ j → B.Fills (moved a d E) i c →
        B.Fills (moved a d E) j c → False := by
      intro i j c p q ne f g
      rw [fills_still q] at g
      have f' := up p f
      by_cases dj : D j
      · have pj : B.Pushed (moved a d D) d.flip H j :=
          Classical.byContradiction fun no => q ((hE j).2 ⟨dj, no⟩)
        have g' : B.Fills (moved a d D) j (c.go d) := (fills_moved dj).2 g
        exact ((hE i).1 p).2 (.next pj g' (by rw [go_flip]; exact f'))
      · exact hr.apart i j c ne f' ((fills_still dj).2 g)
    intro i j c ne f g
    by_cases p : E i
    · by_cases q : E j
      · rw [← flip_go c d] at f g
        rw [fills_moved p] at f
        rw [fills_moved q] at g
        exact ha.apart i j _ ne f g
      · exact half i j c p q ne f g
    · by_cases q : E j
      · exact half j i c q p ne.symm g f
      · rw [fills_still p] at f
        rw [fills_still q] at g
        exact ha.apart i j _ ne f g

'''
s=s[:i]+new+s[j:]
a=s.index("      obtain ⟨sub, e, legal⟩ := pull_back"); b=s.index("      have join : ∀ {x y z")
s=s[:a]+'''      obtain ⟨E, hE, e, legal⟩ := pull_back (fun j => j = i) ha hr fun j h => h ▸ yes
      have less := count_lt (D := D) (E := E) (fun j h => ((hE j).1 h).1) yes
        (fun h => ((hE i).1 h).2 (.held rfl)) _ (Listed.complete i)
      have rest := ih _ (by omega) legal
      have first : B.Push (finger touch) (moved a d D) (moved a d E) :=
        ⟨_, d.flip, ⟨i, all i, rfl⟩, legal, e.symm⟩
'''+s[b:]
a=s.index("  obtain ⟨_, e', legal'⟩ := pull_back (B.Pushed s.1 d H)"); b=s.index("end FrictionHolds")
s=s[:a]+'''  rw [e] at legal
  obtain ⟨E, hE, e', _⟩ := pull_back (B.Pushed s.1 d H) ha legal fun _ h => h
  have back : moved s.1 d E = s.1 := by
    funext i
    exact if_neg fun h => ((hE i).1 h).2 (.held ((hE i).1 h).1)
  refine ⟨B.Pushed s.1 d H, d.flip, fun i _ => all i, ha, ?_⟩
  rw [e, e', back]

'''+s[b:]
open('A.lean','w').write(s)
