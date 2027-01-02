s=open('B.lean').read()
s=s.replace("""    by_cases h : x = z
    · exact absurd h.symm (T.noloop p)""","""    have far := T.noloop p
    by_cases h : x = _
    · exact absurd h.symm far""")
s=s.replace("by rw [if_neg (by omega)], fun","if_neg (by omega), fun")
s=s.replace("""theorem extend (T : Tree J) (pos : 1 ≤ m) (t""","""theorem extend (T : Tree J) (t""").replace("extend T pos","extend T")
s=s.replace("obtain ⟨j, j0, jn, e⟩ := h1","obtain ⟨j, _, jn, e⟩ := h1") if False else s
open('B.lean','w').write(s)
