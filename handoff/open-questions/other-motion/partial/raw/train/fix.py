s=open('A.lean').read()
def r(a,b,n=1):
    global s
    assert s.count(a)>=1,a
    s=s.replace(a,b)
r("List.cons_bind","List.bind_cons")
r("theorem Clock.ahead {","theorem Clock.ahead {")
r("⟨n, free, front_succ _ _⟩","⟨n, free, front_succ s.car h⟩")
r("  small : ∀ a, hour (T.spot a) < L","  small : ∀ a, hour (T.spot a) < L")
r("    have a := C.small (c ⟨i + 1, h⟩)\n    have b := C.small (c ⟨i, by omega⟩)\n","")
r("if z : i.val = 0 then h else c","if _ : i.val = 0 then h else c")
i=s.index("/-! ### The station track"); j=s.index("/-! ### Forward only, the cars")
a,b,c=s[:i],s[i:j],s[j:]
b=b.replace("a straight track of `m + 1` pieces","a straight track of `m + 2` pieces").replace("Fin (m + 1))","Fin (m + 2))").replace("finRange (m + 1)","finRange (m + 2)").replace("Clock (stations Z m) (m + 1)","Clock (stations Z m) (m + 2)")
b=b.replace("(a.2.val = m ∧","(a.2.val = m + 1 ∧").replace("⟨by rw [← h.1]; rfl, h.2.1⟩","⟨congrArg (· + 1) h.1, h.2.1⟩")
b=b.replace("m - i.succ.val","m + 1 - i.succ.val").replace("m - i.castSucc.val","m + 1 - i.castSucc.val").replace("⟨m - i.val","⟨m + 1 - i.val")
b=b.replace("(Nat.lt_succ_self _)⟩\n\n/-- A train whose","(by omega)⟩\n\n/-- A train whose").replace("(e : (s.car 0).2.val = m)","(e : (s.car 0).2.val = m + 1)").replace(".2.val = m - i := by",".2.val = m + 1 - i := by")
k=b.index("  refine (stationClock Z m).ahead"); l=b.index("variable {M : Mech P} (L")
l2=b.index("/-- From everywhere")
b=b[:k]+"""  refine (stationClock Z m).ahead (by omega) s n fun e => ?_
  have b := (stationClock Z m).behind s.joined (by omega) m (Nat.lt_succ_self _)
  have e : h = s.car (Fin.last m) := e
  have a : (stationClock Z m).hour ((stations Z m).spot (s.car 0)) = (s.car 0).2.val := rfl
  have c : (stationClock Z m).hour ((stations Z m).spot (s.car ⟨m, Nat.lt_succ_self _⟩)) =
    h.2.val := by rw [e]; rfl
  have := (s.car 0).2.isLt
  rcases n with n | n <;> omega

"""+b[l2:]
b=b.replace(".2.val + d = m →",".2.val + d = m + 1 →").replace("(m - (s.car 0).2.val)","(m + 1 - (s.car 0).2.val)")
b=b.replace("""List.finRange (m + 2)).map fun i => (p, i)""","""(upTo (m + 2)).map fun i => (p, i)""".replace("(upTo","upTo")) if False else b
b=b.replace("(List.finRange (m + 2)).map","(upTo (m + 2)).map").replace("""List.mem_map.2 ⟨a.2, by
          simp [List.finRange, Array.mem_def] , rfl⟩""","""List.mem_map.2 ⟨a.2, mem_upTo _, rfl⟩""")
b=b.replace("/-- **Which finite","""def upTo (n : Nat) : List (Fin n) :=
  (List.range n).filterMap fun i => if h : i < n then some ⟨i, h⟩ else none

theorem mem_upTo {n : Nat} (i : Fin n) : i ∈ upTo n :=
  List.mem_filterMap.2 ⟨i.val, List.mem_range.2 i.isLt, by rw [dif_pos i.isLt]⟩

/-- **Which finite""")
s=a+b+c
s=s.replace("Nat.pow_lt_pow_right (by omega) lt","Nat.pow_lt_pow_of_lt (by omega) lt")
open('A.lean','w').write(s)
