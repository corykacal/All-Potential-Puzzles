# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
s=open("partB.txt",encoding="utf-8").read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("(.inr (.inr ⟨rfl, rfl, .inr (by decide)⟩)) (foot x h1 h2))","(.inr (.inr ⟨rfl, rfl, .inr (show (-1 : Int) = 0 - 1 by decide)⟩)) (foot x h1 h2))",2)
r("  refine Way.trans (way_z (b := -2) fun t ht => ?_)","  refine Way.trans (way_z (a := z) (b := -2) fun t ht => ?_)")
r("  · exact Way.mono (fun _ _ _ h => h.1) (tw.2 (x, y, z) _ h t0)","  · exact Way.mono (fun _ _ _ h => h.1) (tw.2 (x, y, z) (-1 - 2 * (D.plates : Int), 0, -2) h t0)")
r("  · exact (Way.mono (fun _ _ _ h => h.1) (lw.2 (x, y, z) _ h l0)).trans\n      (way_z fun t ht => post t (by omega) (by omega))",
  "  · exact (Way.mono (fun _ _ _ h => h.1)\n      (lw.2 (x, y, z) (-1 - 2 * (D.plates : Int), 0, 2) h l0)).trans\n      (way_z (a := 2) (b := -2) fun t ht => post t (by omega) (by omega))")
open("partB.txt","w",encoding="utf-8",newline="\n").write(s)
