s=open('part2.txt').read()
def r(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
r("""        have : (i ∈ j :: l) = (i ∈ l) := by simp [hi]
        rw [this]
""","""        by_cases h : i ∈ l
        · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
        · rw [if_neg h, if_neg fun h' => (List.mem_cons.1 h').elim hi h]
""")
r("""(.cell m u) = true ↔ on m u :=
  decide_eq_true_iff _
""","""(.cell m u) = true ↔ on m u := by
  simp [build]

theorem build_idle {m} : build (k := k) l.val idle on (.idle m) = true ↔ idle m := by
  simp [build]
""")
r("off (h.one build_at ▸ of_decide_eq_true a)","off (h.one build_at ▸ build_idle.1 a)")
r("(some m).imp decide_eq_true fun","(some m).imp build_idle.2 fun")
r("  rw [← e]\n  exact h\n","  rw [e] at h\n  exact h\n")
open('part2.txt','w').write(s)
