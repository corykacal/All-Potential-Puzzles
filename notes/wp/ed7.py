# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
s=open("partB.txt",encoding="utf-8").read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("(.inr (.inr ⟨rfl, rfl, .inr rfl⟩)) (foot x h1 h2))","(.inr (.inr ⟨rfl, rfl, .inr (by decide)⟩)) (foot x h1 h2))",2)
r("""    have self : comb D i x (3 * i + 1) z := .inl ⟨z1, rfl, h1, h2, h3, by omega, h⟩
""","""    have self : comb D i x (3 * i + 1) z := .inl ⟨z1, rfl, h1, h2, h3, by omega, h⟩
    by_cases left : x < 0
    · exact column x z h1 h2 h3 z1 (.inl left)
""")
r("    (full _ _ (by omega) (by omega) (by omega) (by omega)) ?_","    (full (-1 - 2 * (D.plates : Int)) 0 (by omega) (by omega) (by omega) (by omega)) ?_",2)
open("partB.txt","w",encoding="utf-8",newline="\n").write(s)
