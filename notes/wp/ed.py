# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
p="WholePlates.lean"; s=open(p,encoding="utf-8").read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r("  have sound := plan_sound lt small\n  constructor\n  · intro fits\n    have plates","  constructor\n  · intro fits\n    have plates")
r("    exact ⟨play_of fun a => (fits a).2, play_of fun a => (fits a).1⟩\n","    exact ⟨play_of (h := h') (s := s') fun a => (fits a).2, play_of fun a => (fits a).1⟩\n")
r("""  ⟨fun p => play_of (fun a => (fits a).1) ((single a k b).1 (pushes_of (fun a => (fits a).2) p)),
    fun p => pushes_of (fun a => (fits a).1)
      ((single a k b).2 (play_of (fun a => (fits a).2) p))⟩""","""  ⟨fun p => play_of (fun a => (fits a).1)
      ((single a k b).1 (pushes_of (h := h') (s := s') (fun a => (fits a).2) p)),
    fun p => pushes_of (fun a => (fits a).1)
      ((single a k b).2 (play_of (h := h') (s := s') (fun a => (fits a).2) p))⟩""")
open(p,"w",encoding="utf-8",newline="\n").write(s)
