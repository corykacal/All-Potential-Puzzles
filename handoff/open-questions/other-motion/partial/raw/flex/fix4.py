s=open('B.lean').read()
def R(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
R("      | ⟨i + 1, h⟩ => exact congrFun t ⟨i, by omega⟩","      | ⟨j + 1, h⟩ => exact congrFun t ⟨j, Nat.lt_of_succ_lt_succ h⟩")
R("Nat.pow_succ, Nat.mul_comm]))⟩ ⟨i.val - 1, by omega⟩,","Nat.pow_succ, Nat.mul_comm]))⟩\n        ⟨i.val - 1, by omega⟩,")
R("∃ h, R.Fits (single f) h := fun f => (shows_ _).2","∃ h, R.Fits (single f) h := fun f =>\n    (shows_ _).2")
R("    have pos : ∀ x : Fin (r ^ (k + 1)), 0 < r := fun x => by","    have pos : Fin (r ^ (k + 1)) → 0 < r := fun x => by")
R("/-! ### The general law for hidden parts -/",'''/-- The same as a number. A strip with `b` bends at each site that plays the rule `Share w` has `b`
at least `w * w`. -/
theorem square_least {w b : Nat} {S : Strip 2 (Fin w × Fin w) (Fin b)}
    (h : S.Plays (fun _ _ => True) (Share w)) : w * w ≤ b := by
  obtain ⟨f, inj⟩ := square_needed h
  have pos : Fin (w * w) → 0 < w := fun x => by
    rcases Nat.eq_zero_or_pos w with e | e
    · subst e; exact absurd x.isLt (by omega)
    · exact e
  refine room_for (fun x : Fin (w * w) => f (⟨x.val / w, Nat.div_lt_of_lt_mul x.isLt⟩,
    ⟨x.val % w, Nat.mod_lt _ (pos x)⟩)) fun x y e => ?_
  have e := inj _ _ e
  simp only [Prod.mk.injEq, Fin.mk.injEq] at e
  apply Fin.ext
  rw [← Nat.div_add_mod x.val w, ← Nat.div_add_mod y.val w, e.1, e.2]

/-! ### Which families of rules a strip can follow -/

section pasts

variable {n : Nat} {A : Type}

/-- The setting `p` before the cut `i` and the setting `q` after it. -/
def front (i : Nat) (p q : Fin n → A) : Fin n → A := fun j => if j.val < i then p j else q j

/-- At the cut `i` the plates before it have the same effect in `p` and in `p'`. Whatever comes
after the cut, both are legal or none of them is. -/
def SamePast (L : (Fin n → A) → Prop) (i : Nat) (p p' : Fin n → A) : Prop :=
  ∀ q, L (front i p q) ↔ L (front i p' q)

/-- At every cut there are at most `k` kinds of pasts. -/
def FewPasts (L : (Fin n → A) → Prop) (k : Nat) : Prop :=
  ∀ i, i < n + 1 → ∃ f : (Fin n → A) → Fin k, ∀ p p', f p = f p' → SamePast L i p p'

/-- A strip with `w` bends leaves at most `2 ^ w` kinds of pasts. -/
theorem few_pasts {w : Nat} {S : Strip n A (Fin w)} {L : (Fin n → A) → Prop} (h : S.Shows L) :
    FewPasts L (2 ^ w) := by
  intro i le
  let Reach : (Fin n → A) → Fin w → Prop := fun p v => ∃ s : Fin (n + 1) → Fin w, S.first (s 0) ∧
    (∀ j : Fin n, j.val < i → S.gate j (s j.castSucc) (p j) (s j.succ)) ∧ s ⟨i, le⟩ = v
  obtain ⟨num, inj⟩ := numbers 2 w
  let bits : (Fin n → A) → Fin w → Fin 2 := fun p v =>
    open Classical in if Reach p v then 1 else 0
  have half : ∀ p p' q, (∀ v, Reach p v → Reach p' v) → L (front i p q) → L (front i p' q) := by
    intro p p' q sub l
    obtain ⟨s, x⟩ := (h _).2 l
    obtain ⟨t, f, g, e⟩ := sub (s ⟨i, le⟩) ⟨s, x.first, fun j lt => by
      have := x.gate j
      rwa [show front i p q j = p j from if_pos lt] at this, rfl⟩
    refine (h _).1 ⟨fun j => if j.val < i then t j else s j, ?_, fun j => ?_, ?_⟩
    · show S.first (if 0 < i then _ else _)
      split
      · exact f
      · exact x.first
    · have y := x.gate j
      show S.gate j (if j.val < i then _ else _) (if j.val < i then _ else _)
        (if j.val + 1 < i then _ else _)
      by_cases lt : j.val < i
      · rw [if_pos lt, if_pos lt]
        have z := g j lt
        split
        · exact z
        · have : j.succ = ⟨i, le⟩ := Fin.ext (by rw [Fin.val_succ]; simp only; omega)
          rw [this] at z ⊢
          rw [← e]; exact z
      · rw [if_neg lt, if_neg lt, if_neg (by omega)]
        rwa [show front i p q j = q j from if_neg lt] at y
    · show S.last (if n < i then _ else _)
      rw [if_neg (by omega)]
      exact x.last
  refine ⟨fun p => num (bits p), fun p p' e q => ?_⟩
  have e := inj _ _ e
  have same : ∀ v, Reach p v ↔ Reach p' v := by
    intro v
    have e := congrFun e v
    simp only [bits] at e
    by_cases a : Reach p v <;> by_cases b : Reach p' v <;> simp_all
  exact ⟨half _ _ _ fun v => (same v).1, half _ _ _ fun v => (same v).2⟩

/-- With at most `k` kinds of pasts a strip with `k` bends shows the rule. Its bend remembers the
kind of the past. -/
theorem pasts_enough {k : Nat} {L : (Fin n → A) → Prop} (h : FewPasts L k) :
    ∃ S : Strip n A (Fin k), S.Shows L := by
  have h : ∀ i : Fin (n + 1), ∃ f : (Fin n → A) → Fin k, ∀ p p', f p = f p' →
      SamePast L i.val p p' := fun i => h i.val i.isLt
  let f : Fin (n + 1) → (Fin n → A) → Fin k := fun i => (h i).choose
  have hf : ∀ i p p', f i p = f i p' → SamePast L i.val p p' := fun i => (h i).choose_spec
  refine ⟨⟨fun c => ∃ p, f 0 p = c, fun i c a c' => ∃ p, f i.castSucc p = c ∧ p i = a ∧
    f i.succ p = c', fun c => ∃ p, f (Fin.last n) p = c ∧ L p⟩, fun p => ⟨?_, fun l => ?_⟩⟩
  · intro ⟨s, x⟩
    have inv : ∀ i (lt : i < n + 1) q, f ⟨i, lt⟩ q = s ⟨i, lt⟩ → SamePast L i q p := by
      intro i
      induction i with
      | zero =>
        intro _ q _ r
        have : front 0 q r = front 0 p r := by funext j; simp [front]
        rw [this]
      | succ i ih =>
        intro lt q e r
        obtain ⟨p', a, b, c⟩ := x.gate ⟨i, by omega⟩
        have one := ih (by omega) p' a
        have two := hf ⟨i + 1, lt⟩ q p' (e.trans c.symm) r
        refine two.trans ?_
        have move : ∀ u : Fin n → A, u ⟨i, by omega⟩ = p ⟨i, by omega⟩ →
            front (i + 1) u r = front i u (put r ⟨i, by omega⟩ (p ⟨i, by omega⟩)) := by
          intro u eu
          funext j
          simp only [front, put]
          by_cases z : j = ⟨i, by omega⟩
          · subst z; simp [eu]
          · have : j.val ≠ i := fun y => z (Fin.ext y)
            rw [if_neg z]
            by_cases y : j.val < i
            · rw [if_pos y, if_pos (by omega)]
            · rw [if_neg y, if_neg (by omega)]
        show L (front (i + 1) p' r) ↔ L (front (i + 1) p r)
        rw [move p' b, move p rfl]
        exact one _
    obtain ⟨q, e, l⟩ := x.last
    have all : ∀ u r : Fin n → A, front n u r = u := fun u r => funext fun j => if_pos j.isLt
    have := (inv n (Nat.lt_succ_self n) q e p).1 (by rw [all]; exact l)
    rwa [all] at this
  · exact ⟨fun i => f i p, ⟨p, rfl⟩, fun i => ⟨p, rfl, rfl, rfl⟩, p, rfl, l⟩

/-- **Which rules can a strip play?** Take a list of rules, each with its own number of plates.
There is one number of bends that lets strips play all of them exactly when there is one number that
bounds the kinds of pasts in all of them. -/
theorem playable {I : Type} (size_ : I → Nat) (L : ∀ i, (Fin (size_ i) → A) → Prop)
    (near : A → A → Prop) :
    (∃ w, ∀ i, ∃ S : Strip (size_ i) A (Fin w × Fin w), S.Plays near (L i)) ↔
      ∃ k, ∀ i, FewPasts (L i) k := by
  constructor
  · intro ⟨w, h⟩
    refine ⟨2 ^ (w * w), fun i => ?_⟩
    obtain ⟨S, h⟩ := h i
    obtain ⟨num, unnum⟩ : ∃ num : Fin w × Fin w → Fin (w * w), ∃ back : Fin (w * w) → Fin w × Fin w,
        ∀ c, back (num c) = c := by
      refine ⟨fun c => ⟨c.1.val * w + c.2.val, ?_⟩, fun x => ?_, fun c => ?_⟩
      · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c.1.isLt)
        rw [Nat.succ_mul] at this
        have := c.2.isLt; omega
      · have pos : 0 < w := by
          rcases Nat.eq_zero_or_pos w with e | e
          · exact absurd x.isLt (by rw [e]; omega)
          · exact e
        exact (⟨x.val / w, Nat.div_lt_of_lt_mul x.isLt⟩, ⟨x.val % w, Nat.mod_lt _ pos⟩)
      · have pos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
        have a : (c.1.val * w + c.2.val) / w = c.1.val := by
          rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt c.2.isLt]; rfl
        have b : (c.1.val * w + c.2.val) % w = c.2.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2.isLt]
        exact Prod.ext (Fin.ext a) (Fin.ext b)
    obtain ⟨back, inv⟩ := unnum
    let T : Strip (size_ i) A (Fin (w * w)) := ⟨fun c => S.first (back c),
      fun j c a d => S.gate j (back c) a (back d), fun c => S.last (back c)⟩
    refine few_pasts (S := T) fun p => Iff.trans ?_ (h.shows p)
    constructor
    · intro ⟨s, x⟩
      exact ⟨fun j => back (s j), x.first, x.gate, x.last⟩
    · intro ⟨s, x⟩
      refine ⟨fun j => num (s j), ?_, fun j => ?_, ?_⟩
      · show S.first (back (num _)); rw [inv]; exact x.first
      · show S.gate j (back (num _)) _ (back (num _)); rw [inv, inv]; exact x.gate j
      · show S.last (back (num _)); rw [inv]; exact x.last
  · intro ⟨k, h⟩
    exact ⟨k, fun i => let ⟨_, s⟩ := pasts_enough (h i); ⟨_, square_plays near s⟩⟩

end pasts

/-! ### The general law for hidden parts -/''')
R("#print axioms FlexiblePart.Strip.small","#print axioms FlexiblePart.square_least\n#print axioms FlexiblePart.playable\n#print axioms FlexiblePart.Strip.small")
open('B.lean','w').write(s)
