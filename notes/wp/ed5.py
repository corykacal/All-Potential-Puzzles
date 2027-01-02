# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
s=open("W2.lean",encoding="utf-8").read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r("""  have c := room_left c a.1 a.2.1 a.2.2.1
  simp only
  omega
""","""  have c := room_left c a.1 a.2.1 a.2.2.1
  have own : (3 * i + 1 + dy) / 3 = i := by omega
  have still : dx = 0 := by omega
  exact ⟨still, by simp only; omega, rfl⟩
""")
open("W2.lean","w",encoding="utf-8",newline="\n").write(s)
