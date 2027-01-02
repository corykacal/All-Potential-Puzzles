s=open('B.lean').read()
def R(a,b,c=1):
    global s
    assert a in s,a
    s=s.replace(a,b)
R("""      rw [dif_pos (by omega), List.mem_range]
      exact (f _).isLt)""","""      show (if h : i < a then (f ⟨i, h⟩).val else 0) ∈ _
      rw [dif_pos (by omega), List.mem_range]
      exact (f _).isLt)""")
R("""  rw [dif_pos (by omega), dif_pos (by omega)] at e
  have := congrArg Fin.val (inj _ _ (Fin.ext e))""","""  have e : (if h : i < a then (f ⟨i, h⟩).val else 0) =
    if h : j < a then (f ⟨j, h⟩).val else 0 := e
  rw [dif_pos (show i < a by omega), dif_pos (show j < a by omega)] at e
  have := congrArg Fin.val (inj _ _ (Fin.ext e))""")
R("""      have e1 := congrArg (· % q) e
      have e2 := congrArg (· / q) e
      simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt (Fin.isLt _)] at e1
      rw [Nat.mul_comm _ q, Nat.mul_comm _ q, Nat.mul_add_div qpos, Nat.mul_add_div qpos,
        Nat.div_eq_of_lt (x 0).isLt, Nat.div_eq_of_lt (y 0).isLt] at e2
""","""      rw [Nat.mul_comm _ q, Nat.mul_comm _ q] at e
      have e1 : (_ : Nat) % q = _ % q := congrArg (· % q) e
      have e2 : (_ : Nat) / q = _ / q := congrArg (· / q) e
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (x 0).isLt,
        Nat.mod_eq_of_lt (y 0).isLt] at e1
      rw [Nat.mul_add_div qpos, Nat.mul_add_div qpos,
        Nat.div_eq_of_lt (x 0).isLt, Nat.div_eq_of_lt (y 0).isLt] at e2
""")
R("""      have := x.isLt
      rcases Nat.eq_zero_or_pos r with e | e
      · rw [e, Nat.pow_succ, Nat.mul_zero] at this; omega
      · exact e""","""      rcases Nat.eq_zero_or_pos r with e | e
      · subst e
        have := x.isLt
        have z : 0 ^ (k + 1) = 0 := by rw [Nat.pow_succ, Nat.mul_zero]
        omega
      · exact e""")
R("""        have := x.isLt; rwa [Nat.pow_succ, Nat.mul_comm] at this)""","""        exact Nat.lt_of_lt_of_eq x.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))""")
R("fun h => h.trans ab, fun h => h.trans ab.symm","fun h => Twins.trans h ab, fun h => Twins.trans h (Twins.symm ab)")
R("""⟨_, ⟨⟨(r.bind fun p => t.map fun s => (p, s)).filterMap fun x =>
    open Classical in if h : S.Fits x.1 x.2 then some ⟨x, h⟩ else none, ?_⟩⟩, Alike.refl _⟩""","""S.mech near L sound, ⟨Listed.mk ((r.bind fun p => t.map fun s => (p, s)).filterMap fun x =>
    open Classical in if h : S.Fits x.1 x.2 then some ⟨x, h⟩ else none) ?_⟩, Alike.refl _⟩""")
R("def Groups (k r : Nat) (p : Fin (k * r) → Bool) : Prop := ∀","def Groups (k r : Nat) (p : Fin (k * r) → Bool) : Prop :=\n  ∀")
i=s.index("theorem two_bends")
s=s[:i]+'''/-- Where a plate stands in its group. -/
theorem place {r c : Nat} (g : Nat) (h : c < r) : (g * r + c) % r = c ∧ (g * r + c) / r = g := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt h]
  exact ⟨rfl, rfl⟩

theorem in_row {k r : Nat} (g : Fin k) : g.val * r + r ≤ k * r := by
  have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt g.isLt)
  rwa [Nat.succ_mul] at this

theorem groups_shows {r : Nat} (k : Nat) (rpos : 0 < r) :
    (groupStrip k r).Shows (Groups k r) := by
  intro p
  constructor
  · intro ⟨s, x⟩ g
    have top := in_row (r := r) g
    have start : s ⟨g.val * r, by omega⟩ = 0 := by
      by_cases z : g.val * r = 0
      · have : (⟨g.val * r, by omega⟩ : Fin (k * r + 1)) = 0 := Fin.ext z
        rw [this]; exact x.first
      · have q := x.gate ⟨g.val * r - 1, by omega⟩
        have e : g.val * r - 1 + 1 = g.val * r := by omega
        simp only [groupStrip, e, Nat.mul_mod_left, if_true, Fin.succ_mk] at q
        exact q.2
    have inv : ∀ c (h : c < r), s ⟨g.val * r + c, by omega⟩ = 1 →
        ∃ d : Fin r, p (cell g d) = true := by
      intro c
      induction c with
      | zero => intro _ h; rw [show s ⟨g.val * r + 0, _⟩ = 0 from start] at h; cases h
      | succ c ih =>
        intro h o
        have q := x.gate ⟨g.val * r + c, by omega⟩
        have e : ¬ (g.val * r + c + 1) % r = 0 := by rw [Nat.add_assoc, (place _ h).1]; omega
        simp only [groupStrip, if_neg e, Fin.succ_mk, Fin.castSucc_mk] at q
        rcases q.1 o with q | q
        · exact ih (by omega) q
        · exact ⟨⟨c, by omega⟩, q⟩
    have q := x.gate ⟨g.val * r + (r - 1), by omega⟩
    have e : (g.val * r + (r - 1) + 1) % r = 0 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel rpos, ← Nat.succ_mul, Nat.mul_mod_left]
    simp only [groupStrip, if_pos e, Fin.castSucc_mk] at q
    rcases q.1 with q | q
    · exact inv _ (by omega) q
    · exact ⟨⟨r - 1, by omega⟩, q⟩
  · intro l
    let on : Nat → Prop := fun i => ∃ h : i < k * r, p ⟨i, h⟩ = true
    let seen : Nat → Prop := fun j => ∃ c, c < j % r ∧ on (j / r * r + c)
    refine ⟨fun j => open Classical in if seen j.val then 1 else 0, ?_, fun i => ?_, trivial⟩
    · show (if seen 0 then (1 : Fin 2) else 0) = 0
      refine if_neg ?_
      intro ⟨c, h, _⟩
      rw [Nat.zero_mod] at h; omega
    · have bit : ∀ j, (open Classical in if seen j then (1 : Fin 2) else 0) = 1 ↔ seen j := by
        intro j; split <;> simp_all
      have bit0 : ∀ j, (open Classical in if seen j then (1 : Fin 2) else 0) = 0 ↔ ¬ seen j := by
        intro j; split <;> simp_all
      have c := Nat.mod_lt i.val rpos
      have d := Nat.div_add_mod i.val r
      rw [Nat.mul_comm] at d
      have gk : i.val / r < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact i.isLt)
      have on_i : on (i.val / r * r + i.val % r) ↔ p i = true := by
        rw [d]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩
      show if (i.val + 1) % r = 0 then (_ = 1 ∨ _) ∧ _ = 0 else (_ = 1 ↔ (_ = 1 ∨ _))
      simp only [Fin.coe_castSucc, Fin.val_succ]
      rw [bit, bit, bit0]
      by_cases last : i.val % r + 1 = r
      · have e : (i.val + 1) % r = 0 := by
          rw [← d, Nat.add_assoc, last, ← Nat.succ_mul, Nat.mul_mod_left]
        rw [if_pos e]
        refine ⟨?_, fun ⟨c, h, _⟩ => by rw [e] at h; omega⟩
        obtain ⟨c, h⟩ := l ⟨i.val / r, gk⟩
        have h : on (i.val / r * r + c.val) := ⟨_, h⟩
        by_cases z : c.val = i.val % r
        · rw [z] at h; exact .inr (on_i.1 h)
        · exact .inl ⟨c.val, by omega, h⟩
      · have t := place (i.val / r) (show i.val % r + 1 < r by omega)
        rw [← Nat.add_assoc, d] at t
        rw [if_neg (by omega)]
        show (∃ c, c < (i.val + 1) % r ∧ on ((i.val + 1) / r * r + c)) ↔ _
        rw [t.1, t.2]
        constructor
        · intro ⟨c, h, o⟩
          by_cases z : c = i.val % r
          · rw [z] at o; exact .inr (on_i.1 o)
          · exact .inl ⟨c, by omega, o⟩
        · rintro (⟨c, h, o⟩ | h)
          · exact ⟨c, by omega, o⟩
          · exact ⟨_, Nat.lt_succ_self _, on_i.2 h⟩

/-- **One strip for all groups.** A strip with four bends at each site plays this rule, however many
groups there are. -/
theorem groups_plays {r : Nat} (k : Nat) (rpos : 0 < r) :
    (groupStrip k r).square.Plays (fun _ _ => True) (Groups k r) :=
  square_plays _ (groups_shows k rpos)

/-- Visible plates with two places and `m` hidden rigid parts with `q` places each. Rigid parts only
keep each other out of a place, so a position is legal when every two parts get along. -/
structure Rigid (n m q : Nat) where
  seen : Fin n → Fin n → Bool → Bool → Prop
  mixed : Fin n → Fin m → Bool → Fin q → Prop
  hidden : Fin m → Fin m → Fin q → Fin q → Prop

structure Rigid.Fits {n m q : Nat} (R : Rigid n m q) (p : Fin n → Bool) (h : Fin m → Fin q) :
    Prop where
  seen : ∀ i j, R.seen i j (p i) (p j)
  mixed : ∀ i j, R.mixed i j (p i) (h j)
  hidden : ∀ i j, R.hidden i j (h i) (h j)

def Rigid.Shows {n m q : Nat} (R : Rigid n m q) (L : (Fin n → Bool) → Prop) : Prop :=
  ∀ p, (∃ h, R.Fits p h) ↔ L p

/-- The setting with just one plate on in each group. -/
def single {k r : Nat} (f : Fin k → Fin r) (i : Fin (k * r)) : Bool :=
  decide (∃ g, i = cell g (f g))

theorem single_cell {k r : Nat} (f : Fin k → Fin r) (g : Fin k) (c : Fin r) :
    single f (cell g c) = true ↔ f g = c := by
  simp only [single, decide_eq_true_eq]
  constructor
  · intro ⟨g', e⟩
    have e := congrArg Fin.val e
    have e : g.val * r + c.val = g'.val * r + (f g').val := e
    have a := place g.val c.isLt
    have b := place g'.val (f g').isLt
    rw [e] at a
    have : g = g' := Fin.ext (a.2.symm.trans b.2)
    subst this
    exact Fin.ext (b.1.symm.trans a.1)
  · intro e; exact ⟨g, by rw [e]⟩

theorem single_legal {k r : Nat} (f : Fin k → Fin r) : Groups k r (single f) :=
  fun g => ⟨f g, (single_cell f g _).2 rfl⟩

/-- Three settings that go with the same hidden position can be joined by majority vote. -/
theorem vote {n m q : Nat} {R : Rigid n m q} {a b c : Fin n → Bool} {h : Fin m → Fin q}
    (x : R.Fits a h) (y : R.Fits b h) (z : R.Fits c h) :
    R.Fits (fun i => (a i && b i) || (a i && c i) || (b i && c i)) h := by
  refine ⟨fun i j => ?_, fun i j => ?_, x.hidden⟩
  · have x := x.seen i j
    have y := y.seen i j
    have z := z.seen i j
    show R.seen i j _ _
    revert x y z
    cases a i <;> cases b i <;> cases c i <;> cases a j <;> cases b j <;> cases c j <;>
      intro x y z <;> first | exact x | exact y | exact z
  · have x := x.mixed i j
    have y := y.mixed i j
    have z := z.mixed i j
    show R.mixed i j _ _
    revert x y z
    cases a i <;> cases b i <;> cases c i <;>
      intro x y z <;> first | exact x | exact y | exact z

/-- **Rigid parts pay for every group.** If `m` hidden rigid parts with `q` places each enforce "at
least one of `r`" in each of `k` groups, then `r ^ k` is at most `2 ^ k * q ^ m`. So `m` is at least
`k` times the logarithm of `r / 2` to the base `q`. The plates may also touch each other. -/
theorem rigid_price {k r m q : Nat} {R : Rigid (k * r) m q} (shows_ : R.Shows (Groups k r)) :
    r ^ k ≤ 2 ^ k * q ^ m := by
  have pick : ∀ f : Fin k → Fin r, ∃ h, R.Fits (single f) h := fun f => (shows_ _).2 (single_legal f)
  let H : (Fin k → Fin r) → Fin m → Fin q := fun f => (pick f).choose
  have fits : ∀ f, R.Fits (single f) (H f) := fun f => (pick f).choose_spec
  have most : ∀ a b c g, H a = H b → H a = H c → a g ≠ b g → a g ≠ c g → b g = c g := by
    intro a b c g ab ac n1 n2
    apply Classical.byContradiction
    intro n3
    obtain ⟨d, v⟩ := (shows_ _).1 ⟨_, vote (fits a) (ab ▸ fits b) (ac ▸ fits c)⟩ g
    simp only [Bool.or_eq_true, Bool.and_eq_true, single_cell] at v
    rcases v with (⟨u, v⟩ | ⟨u, v⟩) | ⟨u, v⟩
    · exact n1 (u.trans v.symm)
    · exact n2 (u.trans v.symm)
    · exact n3 (u.trans v.symm)
  have again : ∃ rep : (Fin k → Fin r) → Fin k → Fin r,
      (∀ f, H (rep f) = H f) ∧ ∀ f g, H f = H g → rep f = rep g := by
    have ex : ∀ f, ∃ g, H g = H f := fun f => ⟨f, rfl⟩
    have ch : ∀ h (x y : ∃ g, H g = h), x.choose = y.choose := fun _ _ _ => rfl
    refine ⟨fun f => (ex f).choose, fun f => (ex f).choose_spec, fun f g e => ?_⟩
    have : ∀ h h' (x : ∃ g, H g = h) (y : ∃ g, H g = h'), h = h' → x.choose = y.choose := by
      intro h h' x y e; subst e; rfl
    exact this _ _ _ _ e
  obtain ⟨rep, r1, r2⟩ := again
  obtain ⟨num, i1⟩ := numbers q m
  obtain ⟨two, i2⟩ := numbers 2 k
  obtain ⟨row, i3⟩ := rows r k
  let bits : (Fin k → Fin r) → Fin k → Fin 2 := fun f g => if f g = rep f g then 0 else 1
  have inj : ∀ a b, H a = H b → bits a = bits b → a = b := by
    intro a b h e
    funext g
    have e := congrFun e g
    have t := r2 _ _ h
    simp only [bits, ← t] at e
    by_cases x : a g = rep a g
    · rw [if_pos x] at e
      by_cases y : b g = rep a g
      · rw [x, y]
      · rw [if_neg y] at e; cases e
    · rw [if_neg x] at e
      by_cases y : b g = rep a g
      · rw [if_pos y] at e; cases e
      · exact most (rep a) a b g (r1 a) ((r1 a).trans h) (fun z => x z.symm) fun z => y z.symm
  refine room_for (fun i => ⟨(two (bits (row i))).val * q ^ m + (num (H (row i))).val, ?_⟩) ?_
  · have a := Nat.mul_le_mul_right (q ^ m) (Nat.succ_le_of_lt (two (bits (row i))).isLt)
    rw [Nat.succ_mul] at a
    have := (num (H (row i))).isLt
    omega
  · intro x y e
    have e := congrArg Fin.val e
    simp only at e
    have a := place (two (bits (row x))).val (num (H (row x))).isLt
    have b := place (two (bits (row y))).val (num (H (row y))).isLt
    rw [e] at a
    exact i3 _ _ (inj _ _ (i1 _ _ (Fin.ext (a.1.symm.trans b.1)))
      (i2 _ _ (Fin.ext (a.2.symm.trans b.2))))

/-- **One hidden part for each group, if the plates don't touch each other.** Then `r ^ k` is at
most `q ^ m`. With as many places as plates in a group (`q = r`) the strip replaces `k` parts. -/
theorem rigid_price_apart {k r m q : Nat} {R : Rigid (k * r) m q}
    (free : ∀ i j, i ≠ j → ∀ a b, R.seen i j a b) (shows_ : R.Shows (Groups k r)) :
    r ^ k ≤ q ^ m := by
  have pick : ∀ f : Fin k → Fin r, ∃ h, R.Fits (single f) h := fun f => (shows_ _).2 (single_legal f)
  obtain ⟨num, i1⟩ := numbers q m
  obtain ⟨row, i3⟩ := rows r k
  refine room_for (fun i => num (pick (row i)).choose) fun x y e => i3 _ _ ?_
  have e := i1 _ _ e
  have a := (pick (row x)).choose_spec
  have b := (pick (row y)).choose_spec
  rw [← e] at b
  funext g
  apply Classical.byContradiction
  intro ne
  -- Take a plate off as soon as one of the two settings has it off.
  have part : ∀ i, (single (row x) i && single (row y) i) = single (row x) i ∨
      (single (row x) i && single (row y) i) = single (row y) i := by
    intro i; cases single (row x) i <;> cases single (row y) i <;> simp
  obtain ⟨d, v⟩ := (shows_ fun i => single (row x) i && single (row y) i).1
    ⟨_, fun i j => by
      by_cases z : i = j
      · subst z
        show R.seen i i _ _
        rcases part i with w | w <;> rw [w]
        · exact a.seen i i
        · exact b.seen i i
      · exact free i j z _ _, fun i j => by
      show R.mixed i j _ _
      rcases part i with w | w <;> rw [w]
      · exact a.mixed i j
      · exact b.mixed i j, a.hidden⟩ g
  simp only [Bool.and_eq_true, single_cell] at v
  exact ne (v.1.trans v.2.symm)

end FlexiblePart

#print axioms FlexiblePart.square_plays
#print axioms FlexiblePart.square_needed
#print axioms FlexiblePart.Strip.small
#print axioms FlexiblePart.Strip.fair
#print axioms FlexiblePart.hidden_price
#print axioms FlexiblePart.fewest_states
#print axioms FlexiblePart.groups_plays
#print axioms FlexiblePart.rigid_price
#print axioms FlexiblePart.rigid_price_apart
'''
open('B.lean','w').write(s)
