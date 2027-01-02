# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
s=open("partB.txt",encoding="utf-8").read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("  exact ⟨⟨(corner _ _ _ _ _).2 (by omega), fun r => solid (room_up r (by omega) z1)⟩, by omega⟩",
  "  have below : t ≤ z := by omega\n  exact ⟨⟨(corner _ _ _ _ _).2 (by omega), fun r => solid (room_up r below z1)⟩, by omega⟩")
r("    rcases h with h | h | h | h | h | h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, h', -⟩","    rcases h with h | h | h | h | h | h | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩")
open("partB.txt","w",encoding="utf-8",newline="\n").write(s)
