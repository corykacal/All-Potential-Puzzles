# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
s=open("partB.txt",encoding="utf-8").read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("exact Way.trans (.step (.stay self) (.inr (.inr ⟨rfl, rfl, .inr rfl⟩)) (foot x h1 h2))",
  "exact Way.trans (.step (c := (x, 3 * i + 1, -1)) (.stay self)\n          (.inr (.inr ⟨rfl, rfl, .inr rfl⟩)) (foot x h1 h2))",2)
r("exact Way.trans (.step (.stay self) (.inl ⟨.inr (by simp only; omega), rfl, rfl⟩)\n          way.start) way",
  "exact Way.trans (.step (c := (x - 1, 3 * i + 1, z)) (.stay self)\n          (.inl ⟨.inr rfl, rfl, rfl⟩) way.start) way")
r("exact Way.trans (.step (.stay self) (.inl ⟨.inl rfl, rfl, rfl⟩) way.start) way",
  "exact Way.trans (.step (c := (x + 1, 3 * i + 1, z)) (.stay self)\n          (.inl ⟨.inl rfl, rfl, rfl⟩) way.start) way")
open("partB.txt","w",encoding="utf-8",newline="\n").write(s)
