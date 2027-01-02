s=open('B.lean').read()
i=s.index("  | more p i e =>\n    rename_i n u"); j=s.index("/-- The track made of these places")
s=s[:i]+"""  | @more n u z _ p i e =>
    by_cases h : x = z
    · exact absurd h.symm (T.noloop p)
    · exact absurd rfl (T.noloop (.more (.more p i e) j h))

"""+s[j:]
s=s.replace("""  rcases roll 0 n0 with r | r
""","""  have r := roll 0 n0
  rw [Nat.add_zero] at r
  rcases r with r | r
""")
s=s.replace("by simp [g0], by simp, fun i lt => ?_","by simp [g0],\n      by rw [if_neg (by omega)], fun i lt => ?_")
s=s.replace("theorem enough' (T","theorem enough' (T").replace("(pos : 1 ≤ m) {s t : Train (road J) m} (h : Ahead s t) :\n    Ahead (turned T t)","(pos : 1 ≤ m) {s t : Train (road J) m} (h : Ahead s t) :\n    Ahead (turned T t)")
open('B.lean','w').write(s)
