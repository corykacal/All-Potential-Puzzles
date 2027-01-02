-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## Two bars with attached walls have no loops -/

section Flat

variable {C : Type}

/-- Any two plays with the same ends are of the same kind. -/
def Flat (A : Table X) : Prop := ∀ {x y a b}, Walk A x a y → Walk A x b y → Deform A x a b

/-- It is enough to contract closed plays. -/
theorem flat_of_closed {A : Table X} (h : ∀ x a, Walk A x a x → Deform A x a []) : Flat A := by
  intro x y a b k l
  obtain ⟨c, r, _, t⟩ := l.reverse
  have h1 : Deform A x (a ++ (c ++ b)) a := by
    simpa only [List.append_nil] using Deform.left k t
  have h2 : Deform A x (a ++ (c ++ b)) b := by
    simpa only [List.append_assoc, List.nil_append] using (h x _ (k.append r)).right b
  exact h1.symm.trans h2

/-- Each step acts on a set. Undoing a step undoes its action, and the two ways around a square act
alike. -/
structure Action (A : Table X) (f : X → X → C → C) : Prop where
  back : ∀ {x y}, A.ok x → A.ok y → A.step x y → ∀ k, f x y (f y x k) = k
  square : ∀ {x y z u}, A.ok x → A.ok y → A.ok z → A.ok u → A.square x y z u →
    ∀ k, f x y (f y z k) = f x u (f u z k)

/-- The action of a list of steps. -/
def act (f : X → X → C → C) : X → List X → C → C
  | _, [], k => k
  | x, y :: a, k => f x y (act f y a k)

/-- Plays of the same kind act alike. -/
theorem Action.same {A : Table X} {f : X → X → C → C} (h : Action A f) {x : X} {a b : List X}
    (d : Deform A x a b) : A.ok x → ∀ k, act f x a k = act f x b k := by
  induction d with
  | refl _ _ => exact fun _ _ => rfl
  | symm _ ih => exact fun o k => (ih o k).symm
  | trans _ _ i1 i2 => exact fun o k => (i1 o k).trans (i2 o k)
  | cons oy _ _ ih => exact fun _ k => congrArg (f _ _) (ih oy k)
  | back _ oy m => exact fun o _ => h.back o oy m _
  | square _ q oy oz ou => exact fun o _ => h.square o oy oz ou q _

open Classical in
/-- Every machine has an action in which a closed play from `x` that fixes a certain element can be
contracted. It acts on the kinds of closed plays from `x`. -/
theorem faithful {A : Table X} {x : X} (hx : A.ok x) :
    ∃ (C : Type) (f : X → X → C → C) (o : C), Action A f ∧
      ∀ a, Walk A x a x → act f x a o = o → Deform A x a [] := by
  have pick : ∀ y, ∃ g : List X × List X, (y = x → g = ([], [])) ∧ ((∃ a, Walk A x a y) →
      Walk A x g.1 y ∧ Walk A y g.2 x ∧ Deform A x (g.1 ++ g.2) [] ∧
        Deform A y (g.2 ++ g.1) []) := by
    intro y
    by_cases e : y = x
    · subst e; exact ⟨([], []), fun _ => rfl, fun _ => ⟨.stop hx, .stop hx, .refl _ _, .refl _ _⟩⟩
    · by_cases h : ∃ a, Walk A x a y
      · obtain ⟨a, w⟩ := h
        obtain ⟨b, h1, h2, h3⟩ := w.reverse
        exact ⟨(a, b), fun z => absurd z e, fun _ => ⟨w, h1, h2, h3⟩⟩
      · exact ⟨([], []), fun _ => rfl, fun z => absurd z h⟩
  obtain ⟨g, hg⟩ : ∃ g : X → List X × List X, ∀ y, (y = x → g y = ([], [])) ∧
      ((∃ a, Walk A x a y) → Walk A x (g y).1 y ∧ Walk A y (g y).2 x ∧
        Deform A x ((g y).1 ++ (g y).2) [] ∧ Deform A y ((g y).2 ++ (g y).1) []) :=
    ⟨fun y => Classical.choose (pick y), fun y => Classical.choose_spec (pick y)⟩
  have g0 : g x = ([], []) := (hg x).1 rfl
  let s : Setoid (List X) := ⟨Deform A x, .refl x, .symm, .trans⟩
  have next : ∀ {y z}, (∃ a, Walk A x a y) → A.ok z → A.step y z → ∃ a, Walk A x a z :=
    fun ⟨_, w⟩ oz m => ⟨_, w.append (.move w.last m (.stop oz))⟩
  let f : X → X → Quotient s → Quotient s := fun y z =>
    if h : (∃ a, Walk A x a y) ∧ A.ok z ∧ A.step y z then
      Quotient.lift (fun a => Quotient.mk s ((g y).1 ++ z :: ((g z).2 ++ a))) fun a b d =>
        Quotient.sound (Deform.left ((hg y).2 h.1).1 (.cons h.2.1 h.2.2
          (Deform.left ((hg z).2 (next h.1 h.2.1 h.2.2)).2.1 d)))
    else id
  have f1 : ∀ {y z}, (∃ a, Walk A x a y) → A.ok z → A.step y z → ∀ a,
      f y z (Quotient.mk s a) = Quotient.mk s ((g y).1 ++ z :: ((g z).2 ++ a)) := by
    intro y z h oz m a
    show (if h : _ then _ else _ : Quotient s → Quotient s) _ = _
    rw [dif_pos ⟨h, oz, m⟩]; rfl
  have f2 : ∀ {y z}, (¬ ∃ a, Walk A x a y) → ∀ k, f y z k = k := by
    intro y z h k
    show (if h : _ then _ else _ : Quotient s → Quotient s) _ = _
    rw [dif_neg fun z => h z.1]; rfl
  -- going to `z`, home and back to `z` is the same as going to `z`
  have pass : ∀ {y z} b, (∃ a, Walk A x a y) → A.ok z → A.step y z →
      Deform A x ((g y).1 ++ z :: ((g z).2 ++ ((g z).1 ++ b))) ((g y).1 ++ z :: b) := by
    intro y z b h oz m
    have := ((hg z).2 (next h oz m)).2.2.2.right b
    rw [List.append_assoc, List.nil_append] at this
    exact Deform.left ((hg y).2 h).1 (.cons oz m this)
  refine ⟨Quotient s, f, Quotient.mk s [], ⟨?_, ?_⟩, ?_⟩
  · intro y z oy oz m k
    by_cases h : ∃ a, Walk A x a y
    · refine Quotient.inductionOn k fun a => ?_
      rw [f1 (next h oz m) oy (A.sym m), f1 h oz m]
      refine Quotient.sound ((pass _ h oz m).trans ?_)
      have := ((hg y).2 h).2.2.1.right a
      rw [List.append_assoc, List.nil_append] at this
      exact (Deform.left ((hg y).2 h).1 (.back _ oz m)).trans this
    · rw [f2 h, f2 fun h' => h (next h' oy (A.sym m))]
  · intro p q r t op oq or' ot sq k
    obtain ⟨m1, m2, m3, m4⟩ := A.sides sq
    by_cases h : ∃ a, Walk A x a p
    · refine Quotient.inductionOn k fun a => ?_
      rw [f1 (next h oq m1) or' m2, f1 h oq m1, f1 (next h ot m3) or' m4, f1 h ot m3]
      exact Quotient.sound ((pass _ h oq m1).trans
        ((Deform.left ((hg p).2 h).1 (.square _ sq oq or' ot)).trans (pass _ h ot m3).symm))
    · rw [f2 h, f2 h, f2 fun h' => h (next h' op (A.sym m1)),
        f2 fun h' => h (next h' op (A.sym m3))]
  · have main : ∀ {y z a}, Walk A y a z → (∃ a, Walk A x a y) → ∀ b,
        act f y a (Quotient.mk s b) = Quotient.mk s ((g y).1 ++ (a ++ ((g z).2 ++ b))) := by
      intro y z a w
      induction w with
      | @stop y _ =>
        intro h b
        have := ((hg y).2 h).2.2.1.right b
        rw [List.append_assoc, List.nil_append] at this
        exact Quotient.sound this.symm
      | @move y t z a _ m w ih =>
        intro h b
        show f y t (act f t a _) = _
        rw [ih (next h w.first m) b, f1 h w.first m]
        exact Quotient.sound (pass _ h w.first m)
    intro a w e
    rw [main w ⟨[], .stop hx⟩, g0] at e
    have := Quotient.exact e
    simpa only [List.nil_append, List.append_nil] using this

end Flat

section Plane

variable {S : (J → Nat) → Prop} {c : J → Nat} {i j : J} {C : Type}

open Classical in
/-- Two bars `i` and `j` and a pose `c`. Along `i` it has at most the neighbours at `α` and `α'`, along
`j` at most those at `β` and `β'`. Suppose that the square with the corner `c` and the sides `α'` and
`β'` is not full. Then every action on `S` without `c` is part of an action on `S`. -/
theorem extend (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) {α α' β β' : Nat} (αα : α ≠ α') (ββ : β ≠ β')
    (hi : ∀ u, S u → Slide i c u → u i = α ∨ u i = α')
    (hj : ∀ u, S u → Slide j c u → u j = β ∨ u j = β')
    (miss : ∀ u v w, S u → S v → S w → Slide i c u → Slide j u v → Slide j c w → Slide i w v →
      u i = α' → w j = β' → False) {f : (J → Nat) → (J → Nat) → C → C}
    (h : Action (poses fun p => S p ∧ p ≠ c) f) :
    ∃ f', Action (poses S) f' ∧ ∀ y z, y ≠ c → z ≠ c → f' y z = f y z := by
  have moved : ∀ {k : J} {u v : J → Nat}, Slide k u v → u ≠ v := by
    rintro k u v m rfl; have := m.one; omega
  have ext : ∀ {u v : J → Nat}, u i = v i → u j = v j → u = v := by
    intro u v h1 h2; funext k
    rcases two k with rfl | rfl <;> assumption
  have ji := Ne.symm ij
  -- carry an action from one neighbour of `c` to the next around a square
  let Sq : (J → Nat) → (J → Nat) → (J → Nat) → Prop := fun u v w =>
    (S u ∧ u ≠ c) ∧ (S v ∧ v ≠ c) ∧ (S w ∧ w ≠ c) ∧ (∃ a, Slide a u v) ∧ ∃ a, Slide a v w
  let go : (C → C) → (J → Nat) → (J → Nat) → (J → Nat) → C → C := fun m u v w k =>
    if Sq u v w then m (f u v (f v w k)) else m k
  let un : (C → C) → (J → Nat) → (J → Nat) → (J → Nat) → C → C := fun m' u v w k =>
    if Sq u v w then f w v (f v u (m' k)) else m' k
  have flip : ∀ {u v : J → Nat}, (∃ a, Slide a u v) → ∃ a, Slide a v u := fun ⟨a, s⟩ => ⟨a, s.back⟩
  have pair : ∀ {m m' : C → C} (u v w), ((∀ k, m (m' k) = k) ∧ ∀ k, m' (m k) = k) →
      (∀ k, go m u v w (un m' u v w k) = k) ∧ ∀ k, un m' u v w (go m u v w k) = k := by
    intro m m' u v w ⟨h1, h2⟩
    by_cases q : Sq u v w
    · have g1 : ∀ k, go m u v w k = m (f u v (f v w k)) := fun _ => if_pos q
      have g2 : ∀ k, un m' u v w k = f w v (f v u (m' k)) := fun _ => if_pos q
      obtain ⟨su, sv, sw, e1, e2⟩ := q
      constructor
      · intro k; rw [g1, g2, h.back sv sw e2, h.back su sv e1, h1]
      · intro k; rw [g1, g2, h2, h.back sv su (flip e1), h.back sw sv (flip e2)]
    · have g1 : ∀ k, go m u v w k = m k := fun _ => if_neg q
      have g2 : ∀ k, un m' u v w k = m' k := fun _ => if_neg q
      exact ⟨fun k => by rw [g1, g2, h1], fun k => by rw [g1, g2, h2]⟩
  have law : ∀ (m : C → C) {u v w}, Sq u v w → ∀ k, go m u v w (f w v k) = m (f u v k) := by
    intro m u v w q k
    have g1 : ∀ k, go m u v w k = m (f u v (f v w k)) := fun _ => if_pos q
    rw [g1, h.back q.2.1 q.2.2.1 q.2.2.2.2]
  -- the neighbours in their order around `c`, starting at the gap
  let n0 : J → Nat := put j β' c
  let n1 : J → Nat := put i α c
  let n2 : J → Nat := put j β c
  let n3 : J → Nat := put i α' c
  let v1 : J → Nat := put i α (put j β' c)
  let v2 : J → Nat := put i α (put j β c)
  let v3 : J → Nat := put i α' (put j β c)
  let r0 : C → C := fun k => k
  let r1 := go r0 n0 v1 n1
  let r2 := go r1 n1 v2 n2
  let r3 := go r2 n2 v3 n3
  let l1 := un r0 n0 v1 n1
  let l2 := un l1 n1 v2 n2
  let l3 := un l2 n2 v3 n3
  have i0 : (∀ k, r0 (r0 k) = k) ∧ ∀ k, r0 (r0 k) = k := ⟨fun _ => rfl, fun _ => rfl⟩
  have i1 : (∀ k, r1 (l1 k) = k) ∧ ∀ k, l1 (r1 k) = k := pair n0 v1 n1 i0
  have i2 : (∀ k, r2 (l2 k) = k) ∧ ∀ k, l2 (r2 k) = k := pair n1 v2 n2 i1
  have i3 : (∀ k, r3 (l3 k) = k) ∧ ∀ k, l3 (r3 k) = k := pair n2 v3 n3 i2
  let m : (J → Nat) → C → C := fun u =>
    if u j = c j then (if u i = α then r1 else r3) else if u j = β' then r0 else r2
  let m' : (J → Nat) → C → C := fun u =>
    if u j = c j then (if u i = α then l1 else l3) else if u j = β' then r0 else l2
  have both : ∀ u, (∀ k, m u (m' u k) = k) ∧ ∀ k, m' u (m u k) = k := by
    intro u
    by_cases a1 : u j = c j
    · by_cases a2 : u i = α
      · have e1 : m u = r1 := (if_pos a1).trans (if_pos a2)
        have e2 : m' u = l1 := (if_pos a1).trans (if_pos a2)
        rw [e1, e2]; exact i1
      · have e1 : m u = r3 := (if_pos a1).trans (if_neg a2)
        have e2 : m' u = l3 := (if_pos a1).trans (if_neg a2)
        rw [e1, e2]; exact i3
    · by_cases a2 : u j = β'
      · have e1 : m u = r0 := (if_neg a1).trans (if_pos a2)
        have e2 : m' u = r0 := (if_neg a1).trans (if_pos a2)
        rw [e1, e2]; exact i0
      · have e1 : m u = r2 := (if_neg a1).trans (if_neg a2)
        have e2 : m' u = l2 := (if_neg a1).trans (if_neg a2)
        rw [e1, e2]; exact i2
  have mi1 := fun u => (both u).1
  have mi2 := fun u => (both u).2
  -- the law for a square that starts at `c` with a step along `i`
  have star0 : ∀ {u v w}, S u → S v → S w → Slide i c u → Slide j u v → Slide j c w → Slide i w v →
      ∀ k, m u (f u v k) = m w (f w v k) := by
    intro u v w su sv sw s1 s2 s3 s4 k
    have a2 := s1.rest j ji
    have a3 := s2.rest i ij
    have a4 := s3.rest i ij
    have a5 := s4.rest j ji
    have a6 := s3.one
    have a7 := s1.one
    have nu := (moved s1).symm
    have nw := (moved s3).symm
    have nv : v ≠ c := fun z => by have := congrFun z i; omega
    have eu : ∀ {t}, u i = t → u = put i t c := fun {t} e => ext (by rw [put_same, e])
      (by rw [put_other ji, a2])
    have ew : ∀ {t}, w j = t → w = put j t c := fun {t} e => ext (by rw [put_other ij, a4])
      (by rw [put_same, e])
    have ev : ∀ {t t'}, u i = t → w j = t' → v = put i t (put j t' c) := fun {t t'} e e' =>
      ext (by rw [put_same, a3, e]) (by rw [put_other ji, put_same, a5, e'])
    have hu : m u = if u i = α then r1 else r3 := if_pos a2
    have hw : m w = if w j = β' then r0 else r2 := if_neg (by omega)
    have sq1 : Sq u v w := ⟨⟨su, nu⟩, ⟨sv, nv⟩, ⟨sw, nw⟩, ⟨j, s2⟩, ⟨i, s4.back⟩⟩
    have sq2 : Sq w v u := ⟨⟨sw, nw⟩, ⟨sv, nv⟩, ⟨su, nu⟩, ⟨i, s4⟩, ⟨j, s2.back⟩⟩
    rcases hi u su s1 with b1 | b1 <;> rcases hj w sw s3 with b2 | b2
    · rw [hu, hw, if_pos b1, if_neg (by omega)]
      have := law r1 sq1 k
      rw [eu b1, ew b2, ev b1 b2] at this ⊢
      exact this.symm
    · rw [hu, hw, if_pos b1, if_pos b2]
      have := law r0 sq2 k
      rw [eu b1, ew b2, ev b1 b2] at this ⊢
      exact this
    · rw [hu, hw, if_neg (by omega), if_neg (by omega)]
      have := law r2 sq2 k
      rw [eu b1, ew b2, ev b1 b2] at this ⊢
      exact this
    · exact (miss u v w su sv sw s1 s2 s3 s4 b1 b2).elim
  have star : ∀ {u v w a b}, a ≠ b → S u → S v → S w → Slide a c u → Slide b u v → Slide b c w →
      Slide a w v → ∀ k, m u (f u v k) = m w (f w v k) := by
    intro u v w a b ne su sv sw m1 m2 m3 m4 k
    rcases two a with rfl | rfl
    · obtain rfl : b = j := (two b).resolve_left (Ne.symm ne)
      exact star0 su sv sw m1 m2 m3 m4 k
    · obtain rfl : b = i := (two b).resolve_right (Ne.symm ne)
      exact (star0 sw sv su m3 m4 m1 m2 k).symm
  let f' : (J → Nat) → (J → Nat) → C → C := fun y z =>
    if y = c then m z else if z = c then m' y else f y z
  have f1 : ∀ z, f' c z = m z := fun z => if_pos rfl
  have f2 : ∀ {y}, y ≠ c → f' y c = m' y := fun {y} n => (if_neg n).trans (if_pos rfl)
  have f3 : ∀ {y z}, y ≠ c → z ≠ c → f' y z = f y z := fun {y z} n n' => (if_neg n).trans (if_neg n')
  refine ⟨f', ⟨?_, ?_⟩, fun y z n n' => f3 n n'⟩
  · rintro y z sy sz ⟨a, s⟩ k
    by_cases e1 : y = c
    · subst e1
      have n := (moved s).symm
      rw [f1, f2 n, mi1]
    · by_cases e2 : z = c
      · subst e2; rw [f1, f2 e1, mi2]
      · rw [f3 e1 e2, f3 e2 e1]
        exact h.back ⟨sy, e1⟩ ⟨sz, e2⟩ ⟨a, s⟩ k
  · rintro p q r t sp sq sr st ⟨a, b, ne, m1, m2, m3, m4⟩ k
    have pr : p ≠ r := by
      rintro rfl
      have := m1.one
      have := m2.rest a ne
      omega
    have qt : q ≠ t := by
      rintro rfl
      have := m1.one
      have := m3.rest a ne
      omega
    by_cases e1 : p = c
    · subst e1
      have n1 := (moved m1).symm; have n2 := (moved m3).symm
      rw [f1, f1, f3 n1 (Ne.symm pr), f3 n2 (Ne.symm pr)]
      exact star ne sq sr st m1 m2 m3 m4 k
    · by_cases e2 : q = c
      · subst e2
        have n1 := (moved m2).symm
        rw [f1, f2 e1, f3 e1 (Ne.symm qt), f3 (Ne.symm qt) n1]
        have := star ne sp st sr m1.back m3 m2 m4.back (f t r k)
        rw [h.back ⟨sr, n1⟩ ⟨st, Ne.symm qt⟩ ⟨a, m4.back⟩] at this
        rw [← this, mi2]
      · by_cases e3 : t = c
        · subst e3
          have n1 := (moved m4).symm
          rw [f1, f2 e1, f3 e1 e2, f3 e2 n1]
          have := star (Ne.symm ne) sp sq sr m3.back m1 m4 m2.back (f q r k)
          rw [h.back ⟨sr, n1⟩ ⟨sq, e2⟩ ⟨b, m2.back⟩] at this
          rw [← this, mi2]
        · by_cases e4 : r = c
          · subst e4
            rw [f2 e2, f2 e3, f3 e1 e2, f3 e1 e3]
            have := star (Ne.symm ne) sq sp st m2.back m1.back m4.back m3.back (f p q (m' q k))
            rw [h.back ⟨sq, e2⟩ ⟨sp, e1⟩ ⟨a, m1.back⟩, mi1] at this
            have := congrArg (m' t) this
            rw [mi2] at this
            rw [this, h.back ⟨sp, e1⟩ ⟨st, e3⟩ ⟨b, m3⟩]
          · rw [f3 e1 e2, f3 e2 e4, f3 e1 e3, f3 e3 e4]
            exact h.square ⟨sp, e1⟩ ⟨sq, e2⟩ ⟨sr, e4⟩ ⟨st, e3⟩ ⟨a, b, ne, m1, m2, m3, m4⟩ k

end Plane
