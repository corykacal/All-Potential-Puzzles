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
      | @stop y o =>
        intro h b
        have := ((hg y).2 h).2.2.1.right b
        rw [List.append_assoc, List.nil_append] at this
        exact Quotient.sound this.symm
      | @move y t z a o m w ih =>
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
/-- Two bars `i` and `j`. Suppose that the pose `c` has at most one neighbour in `S` along `i`. Then
every action on `S` without `c` is part of an action on `S`. -/
theorem extend (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) {e : Nat}
    (miss : ∀ u, S u → Slide i c u → u i = e) {f : (J → Nat) → (J → Nat) → C → C}
    (h : Action (poses fun p => S p ∧ p ≠ c) f) :
    ∃ f', Action (poses S) f' ∧ ∀ y z, y ≠ c → z ≠ c → f' y z = f y z := by
  have moved : ∀ {k : J} {u v : J → Nat}, Slide k u v → u ≠ v := by
    rintro k u v m rfl; have := m.one; omega
  have ext : ∀ {u v : J → Nat}, u i = v i → u j = v j → u = v := by
    intro u v h1 h2; funext k
    rcases two k with rfl | rfl <;> assumption
  -- the neighbour along `i`, the neighbours along `j` and the corners between them
  let n0 : J → Nat := put i e c
  let side : Nat → J → Nat := fun t => put j t c
  let corner : Nat → J → Nat := fun t => put i e (put j t c)
  let Full : Nat → Prop := fun t => S n0 ∧ S (corner t) ∧ S (side t) ∧ Slide i c n0 ∧ Slide j c (side t)
  let M : Nat → C → C := fun t k =>
    if Full t then f n0 (corner t) (f (corner t) (side t) k) else k
  let M' : Nat → C → C := fun t k =>
    if Full t then f (side t) (corner t) (f (corner t) n0 k) else k
  let m : (J → Nat) → C → C := fun u k => if u j = c j then k else M (u j) k
  let m' : (J → Nat) → C → C := fun u k => if u j = c j then k else M' (u j) k
  have steps : ∀ {t}, Full t → Slide j n0 (corner t) ∧ Slide i (side t) (corner t) ∧ n0 ≠ c ∧
      side t ≠ c ∧ corner t ≠ c := by
    rintro t ⟨-, -, -, h1, h2⟩
    have a1 := h1.one
    have a2 := h2.one
    have e1 : n0 i = e := put_same _ _ _
    have e2 : side t j = t := put_same _ _ _
    have e3 : corner t i = e := put_same _ _ _
    have e4 : corner t j = t := (put_other (Ne.symm ij) _ _).trans (put_same _ _ _)
    have e5 : n0 j = c j := put_other (Ne.symm ij) _ _
    have e6 : side t i = c i := put_other ij _ _
    refine ⟨⟨by omega, fun k ne => ?_⟩, ⟨by omega, fun k ne => ?_⟩, (moved h1).symm, (moved h2).symm,
      fun z => by rw [z] at e3; omega⟩
    · rcases two k with rfl | rfl
      · omega
      · exact absurd rfl ne
    · rcases two k with rfl | rfl
      · exact absurd rfl ne
      · omega
  have inv1 : ∀ t k, M t (M' t k) = k := by
    intro t k
    by_cases full : Full t
    · obtain ⟨s1, s2, n1, n2, n3⟩ := steps full
      show (if Full t then _ else _) = k
      rw [if_pos full]
      show f _ _ (f _ _ (if Full t then _ else _)) = k
      rw [if_pos full, h.back ⟨full.2.1, n3⟩ ⟨full.2.2.1, n2⟩ ⟨i, s2.back⟩,
        h.back ⟨full.1, n1⟩ ⟨full.2.1, n3⟩ ⟨j, s1⟩]
    · show (if Full t then _ else _) = k
      rw [if_neg full]
      exact if_neg full
  have inv2 : ∀ t k, M' t (M t k) = k := by
    intro t k
    by_cases full : Full t
    · obtain ⟨s1, s2, n1, n2, n3⟩ := steps full
      show (if Full t then _ else _) = k
      rw [if_pos full]
      show f _ _ (f _ _ (if Full t then _ else _)) = k
      rw [if_pos full, h.back ⟨full.2.1, n3⟩ ⟨full.1, n1⟩ ⟨j, s1.back⟩,
        h.back ⟨full.2.2.1, n2⟩ ⟨full.2.1, n3⟩ ⟨i, s2⟩]
    · show (if Full t then _ else _) = k
      rw [if_neg full]
      exact if_neg full
  have mi1 : ∀ u k, m u (m' u k) = k := by
    intro u k
    by_cases z : u j = c j
    · show (if _ then _ else _) = k
      rw [if_pos z]; exact if_pos z
    · show (if _ then _ else M _ (if _ then _ else _)) = k
      rw [if_neg z, if_neg z]; exact inv1 _ _
  have mi2 : ∀ u k, m' u (m u k) = k := by
    intro u k
    by_cases z : u j = c j
    · show (if _ then _ else _) = k
      rw [if_pos z]; exact if_pos z
    · show (if _ then _ else M' _ (if _ then _ else _)) = k
      rw [if_neg z, if_neg z]; exact inv2 _ _
  -- the law for a square that starts at `c` with a step along `i`
  have star0 : ∀ {u v w}, S u → S v → S w → Slide i c u → Slide j u v → Slide j c w → Slide i w v →
      ∀ k, m u (f u v k) = m w (f w v k) := by
    intro u v w su sv sw m1 m2 m3 m4 k
    have a1 := miss u su m1
    have a2 := m1.rest j (Ne.symm ij)
    have a3 := m2.rest i ij
    have a4 := m3.rest i ij
    have a5 := m4.rest j (Ne.symm ij)
    have a6 := m3.one
    obtain rfl : u = n0 := ext (a1.trans (put_same _ _ _).symm)
      (a2.trans (put_other (Ne.symm ij) _ _).symm)
    obtain rfl : v = corner (w j) := ext ((a3.trans a1).trans (put_same _ _ _).symm)
      (a5.trans ((put_other (Ne.symm ij) _ _).trans (put_same _ _ _)).symm)
    have ew : w = side (w j) := ext (a4.trans (put_other ij _ _).symm) (put_same _ _ _).symm
    have full : Full (w j) := ⟨su, sv, ew ▸ sw, m1, ew ▸ m3⟩
    obtain ⟨_, s2, _, n2, n3⟩ := steps full
    have l : m n0 (f n0 (corner (w j)) k) = f n0 (corner (w j)) k := if_pos a2
    have r : m w (f w (corner (w j)) k) =
        f n0 (corner (w j)) (f (corner (w j)) (side (w j)) (f w (corner (w j)) k)) :=
      (if_neg (by omega)).trans (if_pos full)
    have b : f (corner (w j)) (side (w j)) (f w (corner (w j)) k) = k := by
      have := h.back ⟨full.2.1, n3⟩ ⟨full.2.2.1, n2⟩ ⟨i, s2.back⟩ k
      rwa [← ew] at this ⊢
    rw [l, r, b]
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
