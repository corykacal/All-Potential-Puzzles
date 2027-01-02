-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### The least push between any two wells -/

/-- The first step out of a well already needs work. -/
theorem needs_work {S : Springs Int P} {p q : P} :
    ¬ S.Carry (S.height (S.well p)) p q := by
  intro ⟨_, l, t⟩
  have : ∀ z, Thread S.near S.height (fun _ => True) (S.height (S.well p)) (S.well p) z →
      ¬ S.height z ≤ S.height (S.well p) := by
    intro z t
    induction t with
    | one n => exact S.low p _ n
    | more _ _ l _ ih => exact fun _ => ih l
  exact this _ t l

/-- **Which tables of pushes are possible.** `t p q` is the least work that brings the part from
`p` to the next well `q`. A table belongs to a landscape exactly when all entries are positive and
the three pushes around every triangle cost the same in both directions. So as the hand gets
stronger, a pair of wells is first closed, then one-way downhill, then open both ways. -/
theorem pushes_iff (p0 : P) (t : P → P → Int) :
    (∃ S : Springs Int P, ∀ p q, p ≠ q → ∀ F,
      (S.Snap (S.height (S.well p) + F) p q ↔ t p q ≤ F)) ↔
    (∀ p q, p ≠ q → 0 < t p q) ∧
      ∀ p q r, p ≠ q → q ≠ r → p ≠ r → t p q + t q r + t r p = t q p + t r q + t p r := by
  constructor
  · intro ⟨S, h⟩
    have same : ∀ p q, p ≠ q →
        t p q + S.height (S.well p) = t q p + S.height (S.well q) := by
      have le : ∀ p q, p ≠ q → t q p + S.height (S.well q) ≤ t p q + S.height (S.well p) := by
        intro p q ne
        have a := ((h p q ne (t p q)).2 (Int.le_refl _)).back
        have b := (h q p (Ne.symm ne) (S.height (S.well p) + t p q - S.height (S.well q))).1 (by
          rw [show S.height (S.well q) + (S.height (S.well p) + t p q - S.height (S.well q))
            = S.height (S.well p) + t p q by omega]
          exact a)
        omega
      intro p q ne
      have := le p q ne
      have := le q p (Ne.symm ne)
      omega
    refine ⟨fun p q ne => ?_, fun p q r a b c => ?_⟩
    · apply Classical.byContradiction
      intro no
      have := (h p q ne 0).2 (by omega)
      rw [Int.add_zero] at this
      exact needs_work this.carry
    · have := same p q a
      have := same q r b
      have := same p r c
      omega
  · intro ⟨pos, tri⟩
    have dec : DecidableEq P := fun _ _ => Classical.propDecidable _
    let E : P → Int := fun p => if p = p0 then 0 else t p0 p - t p p0
    have root : E p0 = 0 := if_pos rfl
    have other : ∀ p, p ≠ p0 → E p = t p0 p - t p p0 := fun p h => if_neg h
    have same : ∀ p q, p ≠ q → t p q + E p = t q p + E q := by
      intro p q ne
      by_cases a : p = p0
      · rw [a] at ne ⊢
        rw [root, other q (Ne.symm ne)]; omega
      · by_cases b : q = p0
        · rw [b] at ne ⊢
          rw [root, other p a]; omega
        · rw [other p a, other q b]
          have := tri p0 p q (Ne.symm a) ne (Ne.symm b)
          omega
    let B : P → P → Int := fun p q => if p = q then 0 else t p q + E p
    have hB : ∀ p q, p ≠ q → B p q = t p q + E p := fun p q h => if_neg h
    obtain ⟨S, base, law⟩ := humps E B (by
      intro a b
      by_cases e : a = b
      · rw [e]
      · rw [hB a b e, hB b a (Ne.symm e)]; exact same a b e) (by
      intro a b ne
      rw [hB a b ne]
      have := pos a b ne
      omega)
    refine ⟨S, fun p q ne F => ?_⟩
    rw [law _ _ _ ne, base, hB p q ne]
    constructor <;> intro h <;> omega

/-! ### A limited force in place of limited work -/

/-- A walk on which no single step climbs more than `F`. The whole climb has no limit. -/
inductive Climb {Place : Type} (near : Place → Place → Prop) (height : Place → Int)
    (free : Place → Prop) (F : Int) (x : Place) : Place → Prop
  | one {z} : near x z → height z ≤ height x + F → Climb near height free F x z
  | more {y z} : Climb near height free F x y → free y → near y z → height z ≤ height y + F →
      Climb near height free F x z

/-- A hand of limited force pushes the part from one well to the next one. -/
def Springs.Press (S : Springs Int W) (F : Int) (v w : W) : Prop :=
  Climb S.near S.height S.Open F (S.well v) (S.well w)

/-- The same when the push may go on through other wells. -/
def Springs.PressOn (S : Springs Int W) (F : Int) (v w : W) : Prop :=
  Climb S.near S.height (fun _ => True) F (S.well v) (S.well w)

/-- **Ramps of two kinds.** Between two wells stand two ramps back to back. A ramp is gentle if the
move is wanted and steep if it is not. -/
theorem ramps (Z : Puzzle P) : ∃ S : Springs Int P,
    (∀ p q, p ≠ q → (Z.move p q ↔ S.Press 1 p q)) ∧
    ((∀ p q r, Z.move p q → Z.move q r → p ≠ r → Z.move p r) →
      ∀ p q, p ≠ q → (Z.move p q ↔ S.PressOn 1 p q)) := by
  have dec : ∀ p q, Decidable (Z.move p q) := fun _ _ => Classical.propDecidable _
  let Foot := {x : P × P // x.1 ≠ x.2}
  let top : Foot → Int := fun x => if Z.move x.1.1 x.1.2 then 1 else 2
  have yes : ∀ x : Foot, Z.move x.1.1 x.1.2 → top x = 1 := fun _ h => if_pos h
  have no : ∀ x : Foot, ¬ Z.move x.1.1 x.1.2 → top x = 2 := fun _ h => if_neg h
  have tops : ∀ x, 1 ≤ top x ∧ top x ≤ 2 := by
    intro x
    by_cases h : Z.move x.1.1 x.1.2
    · rw [yes x h]; decide
    · rw [no x h]; decide
  have gentle : ∀ x : Foot, top x ≤ 1 ↔ Z.move x.1.1 x.1.2 := by
    intro x
    by_cases h : Z.move x.1.1 x.1.2
    · rw [yes x h]; exact ⟨fun _ => h, fun _ => by decide⟩
    · rw [no x h]; exact ⟨fun h => absurd h (by decide), fun h' => absurd h' h⟩
  let Good : P → P ⊕ Foot → Prop := fun p z => match z with
    | .inl q => Within Z p q
    | .inr x => Within Z p x.1.1 ∧ Within Z p x.1.2
  let S : Springs Int P :=
    { Place := P ⊕ Foot
      near := fun x y => match x, y with
        | .inl p, .inr x => x.1.1 = p
        | .inr x, .inl p => x.1.1 = p
        | .inr x, .inr y => y.1.1 = x.1.2 ∧ y.1.2 = x.1.1
        | _, _ => False
      symm := by
        intro x y h
        cases x with
        | inl _ => cases y <;> exact h
        | inr _ =>
          cases y with
          | inl _ => exact h
          | inr _ => exact ⟨h.2.symm, h.1.symm⟩
      height := fun x => match x with
        | .inl _ => 0
        | .inr x => top x
      well := .inl
      apart := fun e => Sum.inl.inj e
      low := by
        intro w x n
        cases x with
        | inl _ => exact n.elim
        | inr x => show ¬ top x ≤ 0; have := tops x; omega
      slides := by
        intro x h
        cases x with
        | inl w => exact absurd rfl (h w)
        | inr x => exact ⟨.inl x.1.1, rfl, by show ¬ top x ≤ 0; have := tops x; omega⟩ }
  have fwd : ∀ p q : P, p ≠ q → Z.move p q → S.Press 1 p q := by
    intro p q ne m
    let x : Foot := ⟨(p, q), ne⟩
    let y : Foot := ⟨(q, p), Ne.symm ne⟩
    have tx := (gentle x).2 m
    have hx := tops x
    have hy := tops y
    have shut : ∀ z : Foot, S.Open (.inr z) := by intro _ _ e; cases e
    have n1 : S.near (.inl p) (.inr x) := rfl
    have n2 : S.near (.inr x) (.inr y) := ⟨rfl, rfl⟩
    have n3 : S.near (.inr y) (.inl q) := rfl
    have h1 : S.height (.inr x) ≤ S.height (.inl p) + 1 := by show top x ≤ 0 + 1; omega
    have h2 : S.height (.inr y) ≤ S.height (.inr x) + 1 := by show top y ≤ top x + 1; omega
    have h3 : S.height (.inl q) ≤ S.height (.inr y) + 1 := by show 0 ≤ top y + 1; omega
    exact .more (.more (.one n1 h1) (shut x) n2 h2) (shut y) n3 h3
  have inv : ∀ (free : S.Place → Prop) (p : P),
      (∀ a b : P, free (S.well a) → Within Z p a → Z.move a b → Within Z p b) →
      ∀ z, Climb S.near S.height free 1 (S.well p) z → Good p z := by
    intro free p pass z c
    induction c with
    | @one z n h =>
      cases z with
      | inl _ => exact n.elim
      | inr x =>
        have n : x.1.1 = p := n
        have h : top x ≤ 0 + 1 := h
        have m := (gentle x).1 (by omega)
        rw [n] at m
        exact ⟨Or.inl n, Or.inr m⟩
    | @more y z _ f n h ih =>
      cases y with
      | inl a =>
        cases z with
        | inl _ => exact n.elim
        | inr x =>
          have n : x.1.1 = a := n
          have h : top x ≤ 0 + 1 := h
          have m := (gentle x).1 (by omega)
          rw [n] at m
          have ih : Within Z p a := ih
          exact ⟨by rw [n]; exact ih, pass a _ f ih m⟩
      | inr x =>
        cases z with
        | inl q =>
          have n : x.1.1 = q := n
          show Within Z p q
          rw [← n]; exact ih.1
        | inr y =>
          have n : y.1.1 = x.1.2 ∧ y.1.2 = x.1.1 := n
          show Within Z p y.1.1 ∧ Within Z p y.1.2
          rw [n.1, n.2]; exact ⟨ih.2, ih.1⟩
  refine ⟨S, fun p q ne => ⟨fwd p q ne, fun c => ?_⟩, fun tr p q ne => ⟨fun m => ?_, fun c => ?_⟩⟩
  · exact (inv S.Open p (fun a _ f => absurd rfl (f a)) _ c).resolve_left fun e => ne e.symm
  · have : ∀ z, Climb S.near S.height S.Open 1 (S.well p) z →
        Climb S.near S.height (fun _ => True) 1 (S.well p) z := by
      intro z c
      induction c with
      | one n h => exact .one n h
      | more _ _ n h ih => exact .more ih trivial n h
    exact this _ (fwd p q ne m)
  · have pass : ∀ a b, True → Within Z p a → Z.move a b → Within Z p b := by
      intro a b _ ha m
      by_cases e : b = p
      · exact Or.inl e
      · rcases ha with ha | ha
        · rw [ha] at m; exact Or.inr m
        · exact Or.inr (tr p a b ha m (Ne.symm e))
    exact (inv (fun _ => True) p pass _ c).resolve_left fun e => ne e.symm

/-- **A hand of limited force plays every puzzle**, with one well for each position, no shelf and
no latch. The puzzle may even be infinite. -/
theorem force_plays_all (Z : Puzzle P) : ∃ (S : Springs Int P) (F : Int),
    ∀ p q, p ≠ q → (Z.move p q ↔ S.Press F p q) :=
  let ⟨S, h, _⟩ := ramps Z
  ⟨S, 1, h⟩

/-- **If the push may go on through other wells**, a hand of limited force plays exactly the puzzles
in which two moves after each other can also be made as one. -/
theorem force_on_iff (Z : Puzzle P) :
    (∃ (S : Springs Int P) (F : Int), ∀ p q, p ≠ q → (Z.move p q ↔ S.PressOn F p q)) ↔
    ∀ p q r, Z.move p q → Z.move q r → p ≠ r → Z.move p r := by
  constructor
  · intro ⟨S, F, h⟩ p q r a b ne
    have pq : p ≠ q := fun e => Z.changes p (by rw [← e] at a; exact a)
    have qr : q ≠ r := fun e => Z.changes q (by rw [← e] at b; exact b)
    refine (h p r ne).2 ?_
    have x := (h p q pq).1 a
    have y := (h q r qr).1 b
    have : ∀ z, Climb S.near S.height (fun _ => True) F (S.well q) z →
        Climb S.near S.height (fun _ => True) F (S.well p) z := by
      intro z c
      induction c with
      | one n h => exact .more x trivial n h
      | more _ _ n h ih => exact .more ih trivial n h
    exact this _ y
  · intro tr
    obtain ⟨S, _, h⟩ := ramps Z
    exact ⟨S, 1, h tr⟩
