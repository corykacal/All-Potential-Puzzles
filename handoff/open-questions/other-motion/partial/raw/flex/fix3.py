s=open('B.lean').read()
def R(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
R("""have e1 : (_ : Nat) % q = _ % q := congrArg (· % q) e
      have e2 : (_ : Nat) / q = _ / q := congrArg (· / q) e
""","""have e1 := congrArg (fun z => z % q) e
      have e2 := congrArg (fun z => z / q) e
      simp only at e1 e2
""")
R("S.mech near L sound, ⟨Listed.mk","S.mech near L sound, ⟨Listed.mk")
i=s.index("  refine S.mech near L sound, ⟨Listed"); j=s.index("  intro ⟨⟨p, s⟩, x⟩\n  refine List.mem_filterMap")
s=s[:i]+'''  let keep : (Fin n → A) × (Fin (n + 1) → W) → Option (S.mech near L sound).State := fun x =>
    open Classical in if h : S.Fits x.1 x.2 then some ⟨x, h⟩ else none
  refine ⟨S.mech near L sound, ⟨⟨(r.bind fun p => t.map fun s => (p, s)).filterMap keep, ?_⟩⟩,
    Alike.refl _⟩
'''+s[j:]
R("(by rw [Nat.mul_comm]; exact i.isLt)","(Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm _ _))")
R("def single {k","open Classical in\nnoncomputable def single {k")
R("/-- The setting with just one plate on in each group. -/\nopen Classical in\n","open Classical in\n/-- The setting with just one plate on in each group. -/\n")
R("    have ch : ∀ h (x y : ∃ g, H g = h), x.choose = y.choose := fun _ _ _ => rfl\n","")
R("fun x y _ => Fin.ext (by\n      have := x.isLt; have := y.isLt; simp only","fun x y _ => Fin.ext (by\n      have := x.isLt; have := y.isLt; simp only")
R("fun x => Quot.inductionOn x fun s => ⟨s, rfl⟩⟩\n\n/-- In","fun x => Quot.inductionOn x fun s => ⟨s, rfl⟩⟩\n\n/-- In")
open('B.lean','w').write(s)
a=open('A.lean').read()
a=a.replace("fun e => ?_, fun _ => ⟨x, y⟩, fun l' => ?_⟩","fun e => ?_, fun _ => ⟨x, y⟩, fun (l' : c.2.val < c.1.val) => ?_⟩").replace("      · have l' : c.2.val < c.1.val := l'\n        omega\n","      · omega\n")
a=a.replace("fun _ => x, fun l => ?_, fun l => ?_⟩","fun _ => x, fun (l : c.1.val < c.2.val) => ?_,\n        fun (l : c.2.val < c.1.val) => ?_⟩").replace("      · have l : c.1.val < c.2.val := l\n        omega\n      · have l : c.2.val < c.1.val := l\n        omega\n","      · omega\n      · omega\n")
a=a.replace("fun e => ?_, fun l' => ?_, fun _ => ⟨x, y⟩⟩","fun e => ?_, fun (l' : c.1.val < c.2.val) => ?_, fun _ => ⟨x, y⟩⟩").replace("      · have l' : c.1.val < c.2.val := l'\n        omega\n","      · omega\n")
open('A.lean','w').write(a)
