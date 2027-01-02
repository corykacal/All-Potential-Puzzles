s=open('body3.txt').read()
def r(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
r('''    have : K - i / 4 = K - i / 4 - 1 + 1 := by simp only [n] at hi; omega
    rw [this, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm] at e
    simp only [N]; omega''','''    have e3 : (3 : Int) ^ (K - i / 4) = 3 * 3 ^ (K - i / 4 - 1) := by
      have : K - i / 4 = K - i / 4 - 1 + 1 := by simp only [n] at hi; omega
      rw [this, Int.pow_succ, Int.mul_comm]; rfl
    have e : st N (i / 4) = 10 * (3 ^ (K - i / 4) * c) := e
    rw [e3, Int.mul_assoc] at e; omega''')
r("(simp only [word]; rcases","(simp only [w, word]; rcases")
r('''    let S : Int := sum (fun i => wt (w i) (w (i + 1))) n
''','''    obtain ⟨S, hS⟩ : ∃ S, S = sum (fun i => wt (w i) (w (i + 1))) n := ⟨_, rfl⟩
    rw [← hS] at lowP
''')
r("    have lowP : M * S ≤ bill p n := lowP\n","")
r('''    let V : Nat → Int := fun i =>
      val (word N i) (st N (i / 4)) + (if i = n then 20 * N else 0)
''','''    obtain ⟨V, hV⟩ : ∃ V : Nat → Int, ∀ i, V i =
      val (word N i) (st N (i / 4)) + (if i = n then 20 * N else 0) := ⟨_, fun _ => rfl⟩
''')
r("simp only [wi, wj, qi, V, if_neg n1]","simp only [wi, wj, qi, hV, if_neg n1]")
r("simp only [V, if_neg this]; simp","simp only [hV, if_neg this]; simp")
r("simp only [V, this, if_true]; omega","simp only [hV, this, if_true]; omega")
r("      simp only [S]; omega","      rw [← hS] at h; omega")
open('body3.txt','w').write(s)
