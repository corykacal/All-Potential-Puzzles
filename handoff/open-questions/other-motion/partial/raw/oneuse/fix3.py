s=open('part3.txt').read()
def r(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
r("fun l u v => ban_holds.1 (a","fun l u v => (ban_holds (s := join s h)).1 (a")
r("fun i u v => ban_holds.1 (a","fun i u v => (ban_holds (s := join s h)).1 (a")
r("4 * ((k + 1) * (n + 3))","3 * ((k + 1) * (n + 3))")
r("4 (k + 1) N","3 (k + 1) N")
r("(∀ i : Fin k, ∀ h : 0 < i.val, f i","(∀ i : Fin k, ∀ _ : 0 < i.val, f i")
r("obtain ⟨good, al⟩","obtain ⟨good, _⟩")
r("""          have : x ≠ i := fun e => hx (by rw [e])
          simp [same x this]""","""          simp [same x fun e => hx (by rw [e])]""")
r("  rw [e, pieces, rules]\n  simp only [size_sum, size_prod, size_fin]\n","""  have names : size (Name n k) = k + ((k + 1) * ((n + 3) * (n + 3)) +
      (k * ((n + 3) * (n + 3)) + ((k + 1) + (k + 1) * (n + 1 + 1)))) := by
    unfold Name
    rw [size_sum, size_sum, size_sum, size_sum, size_prod, size_prod, size_prod, size_prod]
    simp only [size_fin]
  have helps : size (Help n k) = (k + 1) * (n + 1) := by
    unfold Help
    rw [size_prod, size_fin, size_fin]
  rw [e, pieces, rules, names, helps]
""")
open('part3.txt','w').write(s)
