-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
What folded layers of paper can enforce.

Prepend `Motion.lean`.

Paper that lies folded flat is a stack of faces at every place of the table. The maps of the faces
are fixed here and only the order of the layers is open. For two faces that overlap, one piece with
two places says which of them is below. The file asks which settings of such pieces are folded
states, and which rules a designer can build from them.

What is proved:

* `folded_iff`. A choice of who is below is a flat folded state exactly when it obeys a list of
  rules, and each rule is about at most three pairs. No hidden pieces are needed.
* `two_not_enough`. Rules about two pairs are not enough, also with hidden pieces. Three loose
  squares in a stack already need three.
* `shown_iff`. Look at n pairs of faces. Some finite arrangement of folded sheets allows exactly the
  settings of a rule if and only if the rule stays true when all pairs are turned.
* `held_shows`. If the order of one further pair is held, every rule on n pairs is possible.

What was known. The rules at folds are due to Justin. The form for faces, with the names taco-taco,
taco-tortilla and transitivity, is from Akitaya, Demaine and Ku, Computing flat-folded states
(https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf). There the rule for two folds at one
border is one equation about four pairs. Here it is split into rules on three pairs. That folds can
build hard rules is known since Bern and Hayes, The complexity of flat origami (1996).

What is not modelled. A place is only a name here. The drawing for `shown_iff` consists of several
sheets, and the file does not prove that its places fit side by side in the plane or that one
uncut sheet does the same. Two faces are supposed to overlap in one connected region, as convex
faces do. Thickness, stiffness and the motion from one folded state to another are not modelled.
-/

namespace PaperLayers

open Motion

/-! ### Folded sheets -/

/-- Sheets that lie folded flat, without the order of their layers. A face is a part of the paper
without a crease. A place is a region of the table over which the same faces lie everywhere, and
`faces` lists them. A border is one side of a place. At a border two faces can be joined by a
folded crease that lies exactly there, and other faces can go on beyond the border. -/
structure Sheets where
  Face : Type
  Place : Type
  Border : Type
  faces : Place → List Face
  side : Border → Place
  fold : Border → Face → Face → Prop
  through : Border → Face → Prop
  fold_here : ∀ e a b, fold e a b → a ∈ faces (side e)
  fold_back : ∀ e a b, fold e a b → fold e b a
  fold_two : ∀ e a, ¬ fold e a a
  fold_one : ∀ e a b c, fold e a b → fold e a c → b = c
  through_here : ∀ e a, through e a → a ∈ faces (side e)
  through_free : ∀ e a b, through e a → ¬ fold e a b

/-- A flat folded state. At every place the faces lie at different heights. Two faces have the same
order wherever both of them lie. A face that goes on beyond a border doesn't lie between two faces
joined there, and two folds at one border don't cross. -/
structure Sheets.State (S : Sheets) where
  height : S.Place → S.Face → Int
  apart : ∀ p a b, a ∈ S.faces p → b ∈ S.faces p → a ≠ b → height p a ≠ height p b
  agree : ∀ p q a b, a ∈ S.faces p → b ∈ S.faces p → a ∈ S.faces q → b ∈ S.faces q →
    height p a < height p b → height q a < height q b
  pass : ∀ e a b c, S.fold e a b → S.through e c →
    ¬ (height (S.side e) a < height (S.side e) c ∧ height (S.side e) c < height (S.side e) b)
  nest : ∀ e a b c d, S.fold e a b → S.fold e c d →
    ¬ (height (S.side e) a < height (S.side e) c ∧ height (S.side e) c < height (S.side e) b ∧
      height (S.side e) b < height (S.side e) d)

/-- Two different faces lie over one place. -/
def Sheets.Overlap (S : Sheets) (a b : S.Face) : Prop :=
  a ≠ b ∧ ∃ p, a ∈ S.faces p ∧ b ∈ S.faces p

/-- The first face lies below the second one. -/
def Sheets.State.Below {S : Sheets} (s : S.State) (a b : S.Face) : Prop :=
  ∃ p, a ∈ S.faces p ∧ b ∈ S.faces p ∧ s.height p a < s.height p b

section
variable {S : Sheets} (s : S.State) {a b c : S.Face} {p : S.Place}

theorem Sheets.State.below_iff (ha : a ∈ S.faces p) (hb : b ∈ S.faces p) :
    s.Below a b ↔ s.height p a < s.height p b :=
  ⟨fun ⟨q, qa, qb, lt⟩ => s.agree q p a b qa qb ha hb lt, fun lt => ⟨p, ha, hb, lt⟩⟩

theorem Sheets.State.below_turn (o : S.Overlap a b) : s.Below b a ↔ ¬ s.Below a b := by
  obtain ⟨ne, p, ha, hb⟩ := o
  rw [s.below_iff hb ha, s.below_iff ha hb]
  have := s.apart p a b ha hb ne
  omega

end

/-! ### The rules for pairs of layers

One piece with two places stands for two faces that overlap. It says which of them is below. The
piece has two names, `(a, b)` and `(b, a)`, and they always say the opposite. -/

/-- A rule lists choices, and at least one of them has to hold. -/
abbrev Rule (I : Type) := List (I × Bool)

/-- At least one choice of the rule is met. -/
def Holds {I : Type} (c : Rule I) (x : I → Bool) : Prop := ∃ l, l ∈ c ∧ x l.1 = l.2

/-- Both names of a piece mean the same piece. -/
def Sheets.Named (S : Sheets) (x : S.Face × S.Face → Bool) : Prop :=
  ∀ a b, S.Overlap a b → x (b, a) = !x (a, b)

/-- The rules. Three faces over one place don't go around in a circle. No face that goes on lies
inside a fold. Two folds don't cross. -/
inductive Sheets.Law (S : Sheets) : Rule (S.Face × S.Face) → Prop
  | circle (p a b c) : a ∈ S.faces p → b ∈ S.faces p → c ∈ S.faces p → a ≠ b → b ≠ c → c ≠ a →
      S.Law [((a, b), false), ((b, c), false), ((c, a), false)]
  | pass (e a b c) : S.fold e a b → S.through e c → S.Law [((a, c), false), ((c, b), false)]
  | nest (e a b c d) : S.fold e a b → S.fold e c d → a ≠ c → c ≠ b →
      S.Law [((a, c), false), ((c, b), false), ((b, d), false)]

/-- Every rule is about at most three pieces. -/
theorem Sheets.Law.short {S : Sheets} {c : Rule (S.Face × S.Face)} (h : S.Law c) :
    c.length ≤ 3 := by
  cases h <;> simp

theorem holds_three {I : Type} {x : I → Bool} {u v w : I} :
    Holds [(u, false), (v, false), (w, false)] x ↔
      ¬ (x u = true ∧ x v = true ∧ x w = true) := by
  simp only [Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  cases x u <;> cases x v <;> cases x w <;> simp

theorem holds_two {I : Type} {x : I → Bool} {u v : I} :
    Holds [(u, false), (v, false)] x ↔ ¬ (x u = true ∧ x v = true) := by
  simp only [Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  cases x u <;> cases x v <;> simp

/-- How many members of a list lie below. -/
def rank {F : Type} (x : F × F → Bool) (l : List F) (a : F) : Nat :=
  (l.filter fun b => x (b, a)).length

theorem filter_le {F : Type} (f g : F → Bool) : ∀ l : List F, (∀ c ∈ l, f c = true → g c = true) →
    (l.filter f).length ≤ (l.filter g).length
  | [], _ => Nat.le_refl _
  | c :: l, h => by
    have ih := filter_le f g l fun c m => h c (List.mem_cons_of_mem _ m)
    have hc := h c (List.mem_cons_self _ _)
    simp only [List.filter_cons]
    cases hf : f c <;> cases hg : g c <;> simp_all
    omega

theorem filter_lt {F : Type} (f g : F → Bool) : ∀ l : List F, (∀ c ∈ l, f c = true → g c = true) →
    (∃ c ∈ l, f c = false ∧ g c = true) → (l.filter f).length < (l.filter g).length
  | [], _, ⟨_, m, _⟩ => absurd m (List.not_mem_nil _)
  | c :: l, h, ⟨d, m, df, dg⟩ => by
    have rest := fun c m => h c (List.mem_cons_of_mem _ m)
    have le := filter_le f g l rest
    have hc := h c (List.mem_cons_self _ _)
    simp only [List.filter_cons]
    rcases List.mem_cons.1 m with rfl | m
    · simp only [df, dg, List.length_cons]
      simp
      omega
    · have lt := filter_lt f g l rest ⟨d, m, df, dg⟩
      cases hf : f c <;> cases hg : g c <;> simp_all
      omega

/-- **Folding is a list of short rules.** A choice of who is below for every pair of faces is a
flat folded state exactly when it obeys the rules, and every rule is about at most three pairs. -/
theorem folded_iff (S : Sheets) (x : S.Face × S.Face → Bool) (two : S.Named x) :
    (∃ s : S.State, ∀ a b, S.Overlap a b → (x (a, b) = true ↔ s.Below a b)) ↔
      ∀ c, S.Law c → Holds c x := by
  constructor
  · intro ⟨s, same⟩ c law
    cases law with
    | circle p a b c ha hb hc ab bc ca =>
      rw [holds_three, same a b ⟨ab, p, ha, hb⟩, same b c ⟨bc, p, hb, hc⟩, same c a ⟨ca, p, hc, ha⟩,
        s.below_iff ha hb, s.below_iff hb hc, s.below_iff hc ha]
      omega
    | pass e a b c f t =>
      have ha := S.fold_here e a b f
      have hb := S.fold_here e b a (S.fold_back _ _ _ f)
      have hc := S.through_here e c t
      have ac : a ≠ c := fun h => S.through_free e c b t (h ▸ f)
      have cb : c ≠ b := fun h => S.through_free e c a t (h ▸ S.fold_back _ _ _ f)
      rw [holds_two, same a c ⟨ac, _, ha, hc⟩, same c b ⟨cb, _, hc, hb⟩,
        s.below_iff ha hc, s.below_iff hc hb]
      exact s.pass e a b c f t
    | nest e a b c d f g ac cb =>
      have ha := S.fold_here e a b f
      have hb := S.fold_here e b a (S.fold_back _ _ _ f)
      have hc := S.fold_here e c d g
      have hd := S.fold_here e d c (S.fold_back _ _ _ g)
      have bd : b ≠ d := fun h => ac (S.fold_one e b a c (S.fold_back _ _ _ f)
        (h ▸ S.fold_back _ _ _ g))
      rw [holds_three, same a c ⟨ac, _, ha, hc⟩, same c b ⟨cb, _, hc, hb⟩, same b d ⟨bd, _, hb, hd⟩,
        s.below_iff ha hc, s.below_iff hc hb, s.below_iff hb hd]
      exact s.nest e a b c d f g
  · intro laws
    have circle : ∀ {p a b c}, a ∈ S.faces p → b ∈ S.faces p → c ∈ S.faces p → a ≠ b → b ≠ c →
        x (a, b) = true → x (b, c) = true → a ≠ c → x (a, c) = true := by
      intro p a b c ha hb hc ab bc h1 h2 ac
      have h := holds_three.1 (laws _ (.circle p a b c ha hb hc ab bc (Ne.symm ac)))
      have t := two a c ⟨ac, p, ha, hc⟩
      cases e : x (a, c)
      · rw [e] at t
        exact absurd ⟨h1, h2, by simpa using t⟩ h
      · rfl
    -- the height counts the faces below, and a face itself never counts
    let y : S.Face × S.Face → Bool := fun q =>
      @decide (q.1 ≠ q.2) (Classical.propDecidable _) && x q
    have hy : ∀ {a b}, a ≠ b → y (a, b) = x (a, b) := fun ne => by simp [y, ne]
    have hz : ∀ a, y (a, a) = false := fun a => by simp [y]
    have rise : ∀ {p a b}, a ∈ S.faces p → b ∈ S.faces p → a ≠ b → x (a, b) = true →
        rank y (S.faces p) a < rank y (S.faces p) b := by
      intro p a b ha hb ab h
      refine filter_lt _ _ _ (fun c hc h' => ?_) ⟨a, ha, hz a, by rw [hy ab]; exact h⟩
      have ca : c ≠ a := fun e => by rw [e, hz] at h'; exact Bool.noConfusion h'
      rw [hy ca] at h'
      by_cases cb : c = b
      · have t := two a b ⟨ab, p, ha, hb⟩
        rw [cb] at h'
        rw [h, h'] at t
        exact Bool.noConfusion t
      · rw [hy cb]
        exact circle hc ha hb ca ab h' h cb
    have key : ∀ {p a b}, a ∈ S.faces p → b ∈ S.faces p → a ≠ b →
        ((rank y (S.faces p) a : Int) < rank y (S.faces p) b ↔ x (a, b) = true) := by
      intro p a b ha hb ab
      refine ⟨fun lt => ?_, fun h => by have := rise ha hb ab h; omega⟩
      cases e : x (a, b)
      · have t := two a b ⟨ab, p, ha, hb⟩
        rw [e] at t
        have := rise hb ha (Ne.symm ab) (by simpa using t)
        omega
      · rfl
    refine ⟨⟨fun p a => rank y (S.faces p) a, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p a b ha hb ab e
      have e : (rank y (S.faces p) a : Int) = rank y (S.faces p) b := e
      have t := two a b ⟨ab, p, ha, hb⟩
      have h1 := key ha hb ab
      have h2 := key hb ha (Ne.symm ab)
      cases h : x (a, b)
      · rw [h] at t
        have := h2.2 (by simpa using t)
        omega
      · have := h1.2 h
        omega
    · intro p q a b pa pb qa qb lt
      by_cases ab : a = b
      · subst ab; omega
      · exact (key qa qb ab).2 ((key pa pb ab).1 lt)
    · intro e a b c f t ⟨h1, h2⟩
      have ha := S.fold_here e a b f
      have hb := S.fold_here e b a (S.fold_back _ _ _ f)
      have hc := S.through_here e c t
      have ac : a ≠ c := fun h => S.through_free e c b t (h ▸ f)
      have cb : c ≠ b := fun h => S.through_free e c a t (h ▸ S.fold_back _ _ _ f)
      exact holds_two.1 (laws _ (.pass e a b c f t)) ⟨(key ha hc ac).1 h1, (key hc hb cb).1 h2⟩
    · intro e a b c d f g ⟨h1, h2, h3⟩
      have ha := S.fold_here e a b f
      have hb := S.fold_here e b a (S.fold_back _ _ _ f)
      have hc := S.fold_here e c d g
      have hd := S.fold_here e d c (S.fold_back _ _ _ g)
      have ac : a ≠ c := fun h => by subst h; omega
      have cb : c ≠ b := fun h => by subst h; omega
      have bd : b ≠ d := fun h => by subst h; omega
      exact holds_three.1 (laws _ (.nest e a b c d f g ac cb))
        ⟨(key ha hc ac).1 h1, (key hc hb cb).1 h2, (key hb hd bd).1 h3⟩
    · intro a b ⟨ab, p, ha, hb⟩
      constructor
      · exact fun h => ⟨p, ha, hb, (key ha hb ab).2 h⟩
      · exact fun ⟨q, qa, qb, lt⟩ => (key qa qb ab).1 lt

/-! ### Two pieces per rule are not enough -/

/-- Visible and hidden pieces side by side. -/
def join {V H : Type} (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The value that two of three settings share. -/
def most {I : Type} (x y z : I → Bool) (i : I) : Bool :=
  (x i && y i) || (y i && z i) || (z i && x i)

/-- A rule about at most two pieces that holds for three settings holds for their majority. -/
theorem most_holds {I : Type} {x y z : I → Bool} : ∀ {c : Rule I}, c.length ≤ 2 →
    Holds c x → Holds c y → Holds c z → Holds c (most x y z)
  | [], _, ⟨_, m, _⟩, _, _ => absurd m (List.not_mem_nil _)
  | [(i, u)], _, hx, hy, hz => by
    simp only [Holds, List.mem_singleton, exists_eq_left] at *
    simp [most, hx, hy, hz]
  | [(i, u), (j, v)], _, hx, hy, hz => by
    simp only [Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] at *
    simp only [most]
    revert hx hy hz
    cases u <;> cases v <;> cases x i <;> cases y i <;> cases z i <;> cases x j <;> cases y j <;>
      cases z j <;> simp
  | _ :: _ :: _ :: _, h, _, _, _ => by simp at h

/-- Three loose squares in one stack. -/
def loose : Sheets where
  Face := Fin 3
  Place := Unit
  Border := Empty
  faces _ := [0, 1, 2]
  side e := e.elim
  fold e := e.elim
  through e := e.elim
  fold_here e := e.elim
  fold_back e := e.elim
  fold_two e := e.elim
  fold_one e := e.elim
  through_here e := e.elim
  through_free e := e.elim

/-- The order of three squares after `r` times taking the lowest one and putting it on top. -/
def cut (r : Fin 3) (q : Fin 3 × Fin 3) : Bool := decide ((q.1 + r).1 < (q.2 + r).1)

/-- **Rules on pairs of pieces are not enough.** Already for three loose squares in a stack no
list of rules on at most two pieces each says which orders are possible, also with any number of
hidden pieces. -/
theorem two_not_enough : ¬ ∃ (H : Type) (G : Rule ((Fin 3 × Fin 3) ⊕ H) → Prop),
    (∀ c, G c → c.length ≤ 2) ∧ ∀ x : Fin 3 × Fin 3 → Bool, loose.Named x →
      ((∃ s : loose.State, ∀ a b, loose.Overlap a b → (x (a, b) = true ↔ s.Below a b)) ↔
        ∃ h, ∀ c, G c → Holds c (join x h)) := by
  intro ⟨H, G, short, same⟩
  have named : ∀ r, loose.Named (cut r) := by
    intro r a b ⟨ne, _⟩
    have : ∀ r a b : Fin 3, a ≠ b → cut r (b, a) = !cut r (a, b) := by decide
    exact this r a b ne
  have good : ∀ r, ∃ h, ∀ c, G c → Holds c (join (cut r) h) := by
    intro r
    refine (same _ (named r)).1 ((folded_iff loose _ (named r)).2 fun c law => ?_)
    cases law with
    | circle p a b c _ _ _ ab bc ca =>
      rw [holds_three]
      have : ∀ r a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
          ¬ (cut r (a, b) = true ∧ cut r (b, c) = true ∧ cut r (c, a) = true) := by decide
      exact this r a b c ab bc ca
    | pass e => exact e.elim
    | nest e => exact e.elim
  obtain ⟨h0, g0⟩ := good 0
  obtain ⟨h1, g1⟩ := good 1
  obtain ⟨h2, g2⟩ := good 2
  have nm : loose.Named (most (cut 0) (cut 1) (cut 2)) := by
    intro a b ⟨ne, _⟩
    have : ∀ a b : Fin 3, a ≠ b → most (cut 0) (cut 1) (cut 2) (b, a) =
      !most (cut 0) (cut 1) (cut 2) (a, b) := by decide
    exact this a b ne
  have three : loose.Law [(((0 : Fin 3), (1 : Fin 3)), false), (((1 : Fin 3), (2 : Fin 3)), false),
      (((2 : Fin 3), (0 : Fin 3)), false)] :=
    .circle () (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (by simp [loose]) (by simp [loose])
      (by simp [loose]) (by show (0 : Fin 3) ≠ 1; decide) (by show (1 : Fin 3) ≠ 2; decide)
      (by show (2 : Fin 3) ≠ 0; decide)
  have bad := (folded_iff loose _ nm).1 ((same _ nm).2 ⟨most h0 h1 h2, fun c hc => by
    have h := most_holds (short c hc) (g0 c hc) (g1 c hc) (g2 c hc)
    have e : most (join (cut 0) h0) (join (cut 1) h1) (join (cut 2) h2) =
        join (most (cut 0) (cut 1) (cut 2)) (most h0 h1 h2) := by
      funext i
      cases i <;> rfl
    rwa [e] at h⟩) _ three
  rw [holds_three] at bad
  exact bad (by decide)

/-! ### What layers can enforce -/

/-- Every piece is turned to its other position. -/
def flip {V : Type} (y : V → Bool) : V → Bool := fun v => !y v

theorem flip_flip {V : Type} (y : V → Bool) : flip (flip y) = y := by
  funext v
  simp [flip]

/-- Finitely many faces, places and borders. -/
def Sheets.Finite (S : Sheets) : Prop :=
  Nonempty (Listed S.Face) ∧ Nonempty (Listed S.Place) ∧ Nonempty (Listed S.Border)

/-- Some pairs of faces are looked at. The settings of these pairs that occur in flat folded
states are exactly the settings that `R` allows. -/
def Sheets.Shows {V : Type} (S : Sheets) (a b : V → S.Face) (R : (V → Bool) → Prop) : Prop :=
  (∀ v, S.Overlap (a v) (b v)) ∧
    ∀ y, R y ↔ ∃ s : S.State, ∀ v, y v = true ↔ s.Below (a v) (b v)

/-- The folded sheets are turned over. -/
def Sheets.State.turn {S : Sheets} (s : S.State) : S.State where
  height p a := - s.height p a
  apart p a b ha hb ne e := s.apart p a b ha hb ne (by dsimp only at e; omega)
  agree p q a b pa pb qa qb lt := by
    have := s.agree p q b a pb pa qb qa (by dsimp only at lt; omega)
    dsimp only
    omega
  pass e a b c f t h := s.pass e b a c (S.fold_back _ _ _ f) t (by dsimp only at h; omega)
  nest e a b c d f g h := s.nest e d c b a (S.fold_back _ _ _ g) (S.fold_back _ _ _ f)
    (by dsimp only at h; omega)

theorem Sheets.State.turn_below {S : Sheets} (s : S.State) {a b : S.Face} (o : S.Overlap a b) :
    s.turn.Below a b ↔ ¬ s.Below a b := by
  rw [← s.below_turn o]
  obtain ⟨_, p, ha, hb⟩ := o
  rw [s.turn.below_iff ha hb, s.below_iff hb ha]
  simp only [Sheets.State.turn]
  omega

/-- One direction. Turning the paper over turns every pair. -/
theorem Sheets.Shows.turned {V : Type} {S : Sheets} {a b : V → S.Face} {R : (V → Bool) → Prop}
    (h : S.Shows a b R) (y : V → Bool) (r : R y) : R (flip y) := by
  obtain ⟨s, same⟩ := (h.2 y).1 r
  refine (h.2 _).2 ⟨s.turn, fun v => ?_⟩
  rw [s.turn_below (h.1 v), ← same v]
  cases e : y v <;> simp [flip, e]

/-! The other direction needs a drawing. First the heights in one ring of layers. -/

/-- A walk that goes up by `D` and down by `U`. -/
def walk (l : Nat → Bool) (D U : Int) : Nat → Int
  | 0 => 0
  | i + 1 => walk l D U i + if l i then D else -U

def ups (l : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => ups l i + if l i then 1 else 0

def downs (l : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => downs l i + if l i then 0 else 1

theorem walk_eq (l : Nat → Bool) (D U : Int) (i : Nat) :
    walk l D U i = D * ups l i - U * downs l i := by
  induction i with
  | zero => simp [walk, ups, downs]
  | succ i ih =>
    simp only [walk, ups, downs, ih]
    cases l i <;> simp [Int.mul_add] <;> omega

theorem ups_pos {l : Nat → Bool} {m i : Nat} (h : i < m) (e : l i = true) : 0 < ups l m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [ups]
    by_cases c : i = m
    · rw [← c, e]; simp
    · have := ih (by omega); omega

theorem downs_pos {l : Nat → Bool} {m i : Nat} (h : i < m) (e : l i = false) : 0 < downs l m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [downs]
    by_cases c : i = m
    · rw [← c, e]; simp
    · have := ih (by omega); omega

/-- The next number on a circle with `m` numbers. -/
def nx (m i : Nat) : Nat := if i + 1 = m then 0 else i + 1

/-- `m` layers have heights with any wanted ups and downs around the circle, unless all are up or
all are down. -/
theorem ring_heights {m : Nat} (two : 2 ≤ m) (l : Nat → Bool) (u : ∃ i, i < m ∧ l i = true)
    (d : ∃ i, i < m ∧ l i = false) : ∃ g : Nat → Int,
      (∀ i j, i < m → j < m → i ≠ j → g i ≠ g j) ∧
      ∀ i, i < m → (g i < g (nx m i) ↔ l i = true) := by
  obtain ⟨_, hu, eu⟩ := u
  obtain ⟨_, hd, ed⟩ := d
  have up := ups_pos hu eu
  have dp := downs_pos hd ed
  generalize hU : ups l m = U at up
  generalize hD : downs l m = D at dp
  have close : walk l D U m = 0 := by
    rw [walk_eq, hU, hD, Int.mul_comm]
    omega
  have big : ∀ X : Nat, 0 < X → (m : Int) ≤ m * X := by
    intro X hX
    have := Nat.mul_le_mul_left m hX
    rw [Nat.mul_one] at this
    exact_mod_cast this
  have bU := big U up
  have bD := big D dp
  have next : ∀ i, (m : Int) * walk l D U (i + 1) =
      m * walk l D U i + if l i then (m : Int) * D else - (m * U) := by
    intro i
    simp only [walk, Int.mul_add]
    cases l i <;> simp [Int.mul_neg]
  refine ⟨fun i => m * walk l D U i + i, fun i j hi hj ne e => ne ?_, fun i _ => ?_⟩
  · have e : (m : Int) * walk l D U i + i = m * walk l D U j + j := e
    have r : ∀ {k : Nat} {w : Int}, k < m → (m * w + k) % m = k := by
      intro k w _
      rw [Int.add_comm, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have := r (w := walk l D U i) hi
    rw [e, r hj] at this
    omega
  · show (m : Int) * walk l D U i + i < m * walk l D U (nx m i) + (nx m i : Nat) ↔ _
    have n := next i
    unfold nx
    split
    · rename_i h
      rw [h, close] at n
      simp only [walk, Int.mul_zero] at n ⊢
      cases e : l i <;> simp only [e, if_true] at n ⊢ <;> simp at n ⊢ <;> omega
    · cases e : l i <;> simp only [e, if_true] at n ⊢ <;> simp at n ⊢ <;> omega

/-! ### The drawing

Every pair that is looked at is a low and a high face over its own place. Let `F` list the settings
that are forbidden. Each of them gets a ring, a stack of `2 n` faces over one place. The order of
neighbors in the ring is tied to the order of a pair that is looked at. Two folds do this. The
first face of the pair is joined to one neighbor while the second face goes on, and then the second
face is joined to the other neighbor while the first neighbor goes on. In a ring not all neighbors
can go up and not all can go down. This forbids the setting and the setting turned over. -/

section drawing
variable {n k : Nat}

inductive Leaf (n k : Nat) | low (v : Fin n) | high (v : Fin n) | ring (j : Fin k) (t : Fin (n + n))

inductive Spot (n k : Nat)
  | home (v : Fin n) | stack (j : Fin k) | link (j : Fin k) (t : Fin (n + n))

/-- The pair that the ring looks at here. -/
def var (t : Fin (n + n)) : Fin n := ⟨t.1 % n, Nat.mod_lt _ (by have := t.2; omega)⟩

def after (t : Fin (n + n)) : Fin (n + n) :=
  ⟨nx (n + n) t.1, by have := t.2; unfold nx; split <;> omega⟩

theorem after_ne (t : Fin (n + n)) : t ≠ after t := by
  intro e
  have h := congrArg Fin.val e
  have := t.2
  simp only [after, nx] at h
  split at h <;> omega

def first (F : Fin k → Fin n → Bool) (j : Fin k) (t : Fin (n + n)) : Leaf n k :=
  if F j (var t) then .low (var t) else .high (var t)

def second (F : Fin k → Fin n → Bool) (j : Fin k) (t : Fin (n + n)) : Leaf n k :=
  if F j (var t) then .high (var t) else .low (var t)

theorem first_ring (F : Fin k → Fin n → Bool) (j i t s) : first F j t ≠ .ring i s := by
  unfold first
  split <;> simp

theorem second_ring (F : Fin k → Fin n → Bool) (j i t s) : second F j t ≠ .ring i s := by
  unfold second
  split <;> simp

theorem first_second (F : Fin k → Fin n → Bool) (j t) : first F j t ≠ second F j t := by
  unfold first second
  split <;> simp

def everyFin (m : Nat) : List (Fin m) := (List.range m).attach.map fun i =>
  ⟨i.1, List.mem_range.1 i.2⟩

theorem mem_everyFin {m : Nat} (i : Fin m) : i ∈ everyFin m :=
  List.mem_map.2 ⟨⟨i.1, List.mem_range.2 i.2⟩, List.mem_attach _ _, rfl⟩

def leavesAt (F : Fin k → Fin n → Bool) : Spot n k → List (Leaf n k)
  | .home v => [.low v, .high v]
  | .stack j => (everyFin (n + n)).map (.ring j)
  | .link j t => [first F j t, second F j t, .ring j t, .ring j (after t)]

/-- Two faces joined at a border. -/
def Joined (F : Fin k → Fin n → Bool) : Fin k × Fin (n + n) × Bool → Leaf n k → Leaf n k → Prop
  | (j, t, false), a, b => (a = first F j t ∧ b = .ring j t) ∨ (b = first F j t ∧ a = .ring j t)
  | (j, t, true), a, b =>
    (a = second F j t ∧ b = .ring j (after t)) ∨ (b = second F j t ∧ a = .ring j (after t))

/-- The face that goes on beyond a border. -/
def Goes (F : Fin k → Fin n → Bool) : Fin k × Fin (n + n) × Bool → Leaf n k → Prop
  | (j, t, false), a => a = second F j t
  | (j, t, true), a => a = .ring j t

/-- The sheets that forbid the settings of `F` and the same settings turned over. -/
def drawing (F : Fin k → Fin n → Bool) : Sheets where
  Face := Leaf n k
  Place := Spot n k
  Border := Fin k × Fin (n + n) × Bool
  faces := leavesAt F
  side e := .link e.1 e.2.1
  fold := Joined F
  through := Goes F
  fold_here := by
    rintro ⟨j, t, b⟩ x y h
    cases b <;> rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [leavesAt, h]
  fold_back := by
    rintro ⟨j, t, b⟩ x y h
    cases b <;> exact h.symm
  fold_two := by
    rintro ⟨j, t, b⟩ x h
    cases b <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      first
        | exact first_ring F _ _ _ _ (h.symm.trans h')
        | exact second_ring F _ _ _ _ (h.symm.trans h')
  fold_one := by
    rintro ⟨j, t, b⟩ x y z h h'
    cases b <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      first
        | exact h2.trans h4.symm
        | exact h1.trans h3.symm
        | exact absurd (h1.symm.trans h4) (first_ring F _ _ _ _)
        | exact absurd (h3.symm.trans h2) (first_ring F _ _ _ _)
        | exact absurd (h1.symm.trans h4) (second_ring F _ _ _ _)
        | exact absurd (h3.symm.trans h2) (second_ring F _ _ _ _)
  through_here := by
    rintro ⟨j, t, b⟩ x h
    cases b <;> simp only [Goes] at h <;> simp [leavesAt, h]
  through_free := by
    rintro ⟨j, t, b⟩ x y h h'
    cases b <;> simp only [Goes] at h <;> rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact first_second F j t (h1.symm.trans h)
    · exact second_ring F _ _ _ _ (h.symm.trans h1)
    · exact second_ring F _ _ _ _ (h1.symm.trans h)
    · have h1 : x = Leaf.ring j (after t) := h1
      rw [h] at h1
      injection h1 with _ h1
      exact after_ne t h1

theorem drawing_finite (F : Fin k → Fin n → Bool) : (drawing F).Finite := by
  have pair : ∀ (j : Fin k) (t : Fin (n + n)), (j, t) ∈ (everyFin k).bind fun j =>
      (everyFin (n + n)).map fun t => (j, t) := fun j t =>
    List.mem_bind.2 ⟨j, mem_everyFin j, List.mem_map.2 ⟨t, mem_everyFin t, rfl⟩⟩
  refine ⟨⟨⟨(everyFin n).map .low ++ ((everyFin n).map .high ++
      ((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t)).map
        fun q => .ring q.1 q.2), ?_⟩⟩,
    ⟨⟨(everyFin n).map .home ++ ((everyFin k).map .stack ++
      ((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t)).map
        fun q => .link q.1 q.2), ?_⟩⟩,
    ⟨⟨(((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t)).map
        fun q => (q.1, q.2, false)) ++
      (((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t)).map
        fun q => (q.1, q.2, true)), ?_⟩⟩⟩
  · intro a
    cases a with
    | low v => exact List.mem_append_left _ (List.mem_map.2 ⟨v, mem_everyFin v, rfl⟩)
    | high v => exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨v, mem_everyFin v, rfl⟩))
    | ring j t => exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨(j, t), pair j t, rfl⟩))
  · intro a
    cases a with
    | home v => exact List.mem_append_left _ (List.mem_map.2 ⟨v, mem_everyFin v, rfl⟩)
    | stack v => exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨v, mem_everyFin v, rfl⟩))
    | link j t => exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨(j, t), pair j t, rfl⟩))
  · rintro ⟨j, t, b⟩
    cases b
    · exact List.mem_append_left _ (List.mem_map.2 ⟨(j, t), pair j t, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨(j, t), pair j t, rfl⟩)

/-- The two folds tie the order of neighbors in the ring to the pair. -/
theorem tied {F : Fin k → Fin n → Bool} (s : (drawing F).State) (j t) :
    s.Below (first F j t) (second F j t) ↔
      s.Below (Leaf.ring j t) (Leaf.ring j (after t)) := by
  have h1 : first F j t ∈ (drawing F).faces (.link j t) := by simp [drawing, leavesAt]
  have h2 : second F j t ∈ (drawing F).faces (.link j t) := by simp [drawing, leavesAt]
  have h3 : Leaf.ring j t ∈ (drawing F).faces (.link j t) := by simp [drawing, leavesAt]
  have h4 : Leaf.ring j (after t) ∈ (drawing F).faces (.link j t) := by
    simp [drawing, leavesAt]
  rw [s.below_iff h1 h2, s.below_iff h3 h4]
  have a1 := s.pass (j, t, false) (first F j t) (.ring j t) (second F j t) (.inl ⟨rfl, rfl⟩) rfl
  have a2 := s.pass (j, t, false) (.ring j t) (first F j t) (second F j t) (.inr ⟨rfl, rfl⟩) rfl
  have b1 := s.pass (j, t, true) (second F j t) (.ring j (after t)) (.ring j t)
    (.inl ⟨rfl, rfl⟩) rfl
  have b2 := s.pass (j, t, true) (.ring j (after t)) (second F j t) (.ring j t)
    (.inr ⟨rfl, rfl⟩) rfl
  have n1 := s.apart _ _ _ h1 h2 (first_second F j t)
  have n2 := s.apart _ _ _ h3 h4 (fun e => after_ne t (by injection e))
  have n3 := s.apart _ _ _ h2 h3 (second_ring F _ _ _ _)
  have e1 : (drawing F).side (j, t, false) = Spot.link j t := rfl
  have e2 : (drawing F).side (j, t, true) = Spot.link j t := rfl
  rw [e1] at a1 a2
  rw [e2] at b1 b2
  omega

/-- A walk around the whole ring can't only go up. -/
theorem no_circle {m : Nat} (pos : 0 < m) (g : Nat → Int) (up : ∀ i, i < m → g i < g (nx m i)) :
    False := by
  have climb : ∀ i, i < m → g 0 ≤ g i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := up i (by omega)
      have e : nx m i = i + 1 := by unfold nx; split <;> omega
      rw [e] at h2
      omega
  have h1 := climb (m - 1) (by omega)
  have h2 := up (m - 1) (by omega)
  have e : nx m (m - 1) = 0 := by unfold nx; split <;> omega
  rw [e] at h2
  omega

/-- Finitely many numbers lie between two numbers. -/
theorem bounded {α : Type} (f : α → Int) : ∀ l : List α, ∃ M : Int, 0 < M ∧
    ∀ a ∈ l, -M < f a ∧ f a < M
  | [] => ⟨1, by decide, fun _ m => absurd m (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨M, pos, h⟩ := bounded f l
    refine ⟨M + (f a).natAbs, by omega, fun b m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := h b m; omega

/-- The drawing shows exactly the settings that are neither in the list nor turned over in it. -/
theorem drawing_shows (pos : 0 < n) (F : Fin k → Fin n → Bool) :
    (drawing F).Shows (Leaf.low (k := k)) Leaf.high fun y => ∀ j, y ≠ F j ∧ y ≠ flip (F j) := by
  have home : ∀ v, Leaf.low v ∈ (drawing F).faces (.home v) ∧
      Leaf.high v ∈ (drawing F).faces (.home v) := fun v => by simp [drawing, leavesAt]
  have over : ∀ v, (drawing F).Overlap (Leaf.low v) (Leaf.high v) := fun v =>
    ⟨fun e => Leaf.noConfusion e, _, (home v).1, (home v).2⟩
  refine ⟨over, fun y => ⟨fun ok => ?_, fun ⟨s, same⟩ j => ?_⟩⟩
  · -- heights for an allowed setting
    have rings : ∀ j, ∃ g : Nat → Int, (∀ a b, a < n + n → b < n + n → a ≠ b → g a ≠ g b) ∧
        ∀ i, i < n + n → (g i < g (nx (n + n) i) ↔
          (if h : i < n + n then y (var ⟨i, h⟩) == F j (var ⟨i, h⟩) else false) = true) := by
      intro j
      have vr : ∀ v : Fin n, ∃ h : v.1 < n + n, var ⟨v.1, h⟩ = v := fun v =>
        ⟨by omega, Fin.ext (Nat.mod_eq_of_lt v.2)⟩
      refine ring_heights (by omega) _ ?_ ?_
      · refine Classical.byContradiction fun no => (ok j).2 (funext fun v => ?_)
        obtain ⟨h, e⟩ := vr v
        refine Classical.byContradiction fun ne => no ⟨v.1, h, ?_⟩
        rw [dif_pos h, e]
        revert ne
        simp only [flip]
        cases y v <;> cases F j v <;> simp
      · refine Classical.byContradiction fun no => (ok j).1 (funext fun v => ?_)
        obtain ⟨h, e⟩ := vr v
        refine Classical.byContradiction fun ne => no ⟨v.1, h, ?_⟩
        rw [dif_pos h, e]
        revert ne
        cases y v <;> cases F j v <;> simp
    let g := fun j => (rings j).choose
    have gi : ∀ j, _ := fun j => (rings j).choose_spec.1
    have gu : ∀ j, _ := fun j => (rings j).choose_spec.2
    obtain ⟨M, Mpos, inside⟩ := bounded (fun q : Fin k × Fin (n + n) => g q.1 q.2.1)
      ((everyFin k).bind fun j => (everyFin (n + n)).map fun t => (j, t))
    have inside : ∀ j (t : Fin (n + n)), -M < g j t.1 ∧ g j t.1 < M := fun j t =>
      inside (j, t) (List.mem_bind.2 ⟨j, mem_everyFin j, List.mem_map.2 ⟨t, mem_everyFin t, rfl⟩⟩)
    let h : Leaf n k → Int
      | .low v => if y v then -M else M
      | .high v => if y v then M else -M
      | .ring j t => g j t.1
    have hf : ∀ j t, h (first F j t) = if y (var t) == F j (var t) then -M else M := by
      intro j t
      unfold first
      cases F j (var t) <;> cases e' : y (var t) <;> simp [h, e']
    have hs : ∀ j t, h (second F j t) = if y (var t) == F j (var t) then M else -M := by
      intro j t
      unfold second
      cases F j (var t) <;> cases e' : y (var t) <;> simp [h, e']
    have hr : ∀ j (t : Fin (n + n)), h (.ring j t) < h (.ring j (after t)) ↔
        (y (var t) == F j (var t)) = true := by
      intro j t
      have := gu j t.1 t.2
      rw [dif_pos t.2] at this
      exact this
    have hi : ∀ j (t u : Fin (n + n)), t ≠ u → h (.ring j t) ≠ h (.ring j u) := fun j t u ne =>
      gi j t.1 u.1 t.2 u.2 fun e => ne (Fin.ext e)
    have hm : ∀ j (t : Fin (n + n)), -M < h (.ring j t) ∧ h (.ring j t) < M := inside
    have only : ∀ {e a b c d}, Joined F e a b → Joined F e c d → a = c ∨ a = d := by
      rintro ⟨j, t, b⟩ a b' c d p q
      cases b <;> rcases p with ⟨p, _⟩ | ⟨_, p⟩ <;> rcases q with ⟨q, q'⟩ | ⟨q, q'⟩ <;>
        first
          | exact .inl (p.trans q.symm)
          | exact .inr (p.trans q.symm)
          | exact .inl (p.trans q'.symm)
          | exact .inr (p.trans q'.symm)
    have other : ∀ {e a b c d}, Joined F e a b → Joined F e c d → a = d → b = c := by
      intro e a b c d p q r
      exact (drawing F).fold_one e a b c p (r ▸ (drawing F).fold_back e c d q)
    refine ⟨⟨fun _ => h, ?_, fun _ _ _ _ _ _ _ _ lt => lt, ?_, ?_⟩, fun v => ?_⟩
    · intro p a b ha hb ne
      cases p with
      | home v =>
        have ha : a ∈ [Leaf.low v, Leaf.high v] := ha
        have hb : b ∈ [Leaf.low v, Leaf.high v] := hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first
            | exact absurd rfl ne
            | (simp only [h]; cases y v <;> simp <;> omega)
      | stack j =>
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
        obtain ⟨u, _, rfl⟩ := List.mem_map.1 hb
        exact hi j t u fun e => ne (by rw [e])
      | link j t =>
        have ha : a ∈ [first F j t, second F j t, .ring j t, .ring j (after t)] := ha
        have hb : b ∈ [first F j t, second F j t, .ring j t, .ring j (after t)] := hb
        have x1 := hf j t
        have x2 := hs j t
        have x3 := hm j t
        have x4 := hm j (after t)
        have x5 := hi j _ _ (after_ne t)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        show h a ≠ h b
        by_cases c : (y (var t) == F j (var t)) = true
        · rw [if_pos c] at x1 x2
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
            first
              | exact absurd rfl ne
              | omega
        · rw [if_neg c] at x1 x2
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
            first
              | exact absurd rfl ne
              | omega
    · rintro ⟨j, t, b⟩ x y' z p q l
      have x1 := hf j t
      have x2 := hs j t
      have x3 := hm j t
      have x4 := hm j (after t)
      have x5 := hr j t
      replace l : h x < h z ∧ h z < h y' := l
      by_cases c : (y (var t) == F j (var t)) = true
      · rw [if_pos c] at x1 x2
        have x5 := x5.2 c
        cases b
        · have q : z = second F j t := q
          subst q
          rcases p with ⟨p, p'⟩ | ⟨p, p'⟩ <;> subst p <;> subst p' <;> omega
        · have q : z = .ring j t := q
          subst q
          rcases p with ⟨p, p'⟩ | ⟨p, p'⟩ <;> subst p <;> subst p' <;> omega
      · rw [if_neg c] at x1 x2
        have x5 : ¬ h (.ring j t) < h (.ring j (after t)) := fun h => c (x5.1 h)
        cases b
        · have q : z = second F j t := q
          subst q
          rcases p with ⟨p, p'⟩ | ⟨p, p'⟩ <;> subst p <;> subst p' <;> omega
        · have q : z = .ring j t := q
          subst q
          rcases p with ⟨p, p'⟩ | ⟨p, p'⟩ <;> subst p <;> subst p' <;> omega
    · intro e a b c d p q ⟨l1, l2, l3⟩
      rcases only p q with r | r
      · rw [r] at l1; exact absurd l1 (Int.lt_irrefl _)
      · rw [other p q r] at l2; exact absurd l2 (Int.lt_irrefl _)
    · rw [Sheets.State.below_iff _ (home v).1 (home v).2]
      show y v = true ↔ h (.low v) < h (.high v)
      simp only [h]
      cases y v <;> simp <;> omega
  · -- a state never shows a forbidden setting
    have see : ∀ t, y (var t) = F j (var t) ↔
        s.Below (Leaf.ring j t) (Leaf.ring j (after t)) := by
      intro t
      rw [← tied s j t]
      have h := same (var t)
      have h' := s.below_turn (over (var t))
      unfold first second
      cases F j (var t)
      · simp only [if_false, Bool.false_eq_true]
        rw [h', ← h]
        cases y (var t) <;> simp
      · simp only [if_true]
        rw [← h]
    have mem : ∀ t, Leaf.ring j t ∈ (drawing F).faces (.stack j) := fun t =>
      List.mem_map.2 ⟨t, mem_everyFin t, rfl⟩
    have see' : ∀ t, y (var t) = F j (var t) ↔
        s.height (.stack j) (.ring j t) < s.height (.stack j) (.ring j (after t)) := fun t => by
      rw [see t, s.below_iff (mem t) (mem _)]
    let g : Nat → Int := fun i => if h : i < n + n then s.height (.stack j) (.ring j ⟨i, h⟩) else 0
    have gt : ∀ t : Fin (n + n), g t.1 = s.height (.stack j) (.ring j t) := fun t => by
      simp only [g, dif_pos t.2]
    constructor
    · intro e
      refine no_circle (m := n + n) (by omega) g fun i hi => ?_
      have := (see' ⟨i, hi⟩).1 (by rw [e])
      rw [← gt, ← gt] at this
      exact this
    · intro e
      refine no_circle (m := n + n) (by omega) (fun i => - g i) fun i hi => ?_
      have h1 := fun h => see' ⟨i, hi⟩ |>.2 h
      have h2 := s.apart (.stack j) _ _ (mem ⟨i, hi⟩) (mem (after ⟨i, hi⟩))
        fun e => after_ne _ (by injection e)
      have h3 : ¬ y (var ⟨i, hi⟩) = F j (var ⟨i, hi⟩) := by
        rw [e]
        simp [flip]
      rw [← gt, ← gt] at h1 h2
      have h4 : ¬ g i < g (nx (n + n) i) := fun h => h3 (h1 h)
      have h5 : g i ≠ g (nx (n + n) i) := h2
      show - g i < - g (nx (n + n) i)
      omega

end drawing

/-- All settings of `n` switches. -/
def settings : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (settings n).bind fun f => [Fin.cases true f, Fin.cases false f]

theorem mem_settings : ∀ {n : Nat} (y : Fin n → Bool), y ∈ settings n
  | 0, y => by
    rw [settings, List.mem_singleton]
    exact funext fun i => i.elim0
  | n + 1, y => by
    refine List.mem_bind.2 ⟨fun i => y i.succ, mem_settings _, ?_⟩
    have : y = Fin.cases (y 0) fun i => y i.succ := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    rw [this]
    cases y 0 <;> simp

/-- **Folded layers enforce exactly the rules that don't mind turning over.** Look at the orders of
`n` pairs of faces. Some finite arrangement of folded sheets allows exactly the settings of a rule
if and only if the rule stays true when all pairs are turned. -/
theorem shown_iff {n : Nat} (pos : 0 < n) (R : (Fin n → Bool) → Prop) :
    (∃ (S : Sheets) (a b : Fin n → S.Face), S.Finite ∧ S.Shows a b R) ↔
      ∀ y, R y → R (flip y) := by
  constructor
  · intro ⟨S, a, b, _, h⟩
    exact h.turned
  · intro even
    let L := (settings n).filter fun y => @decide (¬ R y) (Classical.propDecidable _)
    refine ⟨drawing fun j : Fin L.length => L.get j, .low, .high, drawing_finite _, ?_⟩
    have h := drawing_shows pos fun j : Fin L.length => L.get j
    have bad : ∀ j : Fin L.length, ¬ R (L.get j) := by
      intro j
      have := List.get_mem L j.1 j.2
      simpa using (List.mem_filter.1 this).2
    refine ⟨h.1, fun y => ⟨fun r => (h.2 y).1 fun j => ⟨fun e => bad j (e ▸ r), fun e => ?_⟩,
      fun s => ?_⟩⟩
    · have := even _ r
      rw [e, flip_flip] at this
      exact bad j this
    · have ok := (h.2 y).2 s
      refine Classical.byContradiction fun nr => ?_
      have m : y ∈ L := List.mem_filter.2
        ⟨mem_settings y, @decide_eq_true _ (Classical.propDecidable _) nr⟩
      obtain ⟨i, e⟩ := List.get_of_mem m
      exact (ok i).1 e.symm

/-- **With one pair held, layers enforce every rule.** Hold the order of one further pair, as a
table does that always lies below the paper. Then every rule on `n` pairs is possible. -/
theorem held_shows {n : Nat} (R : (Fin n → Bool) → Prop) :
    ∃ (S : Sheets) (a b : Fin n → S.Face) (t u : S.Face), S.Finite ∧ S.Overlap t u ∧
      (∀ v, S.Overlap (a v) (b v)) ∧
      ∀ y, R y ↔ ∃ s : S.State, s.Below t u ∧ ∀ v, y v = true ↔ s.Below (a v) (b v) := by
  let Q : (Fin (n + 1) → Bool) → Prop := fun z =>
    if z 0 then R fun v => z v.succ else R (flip fun v => z v.succ)
  have even : ∀ z, Q z → Q (flip z) := by
    intro z h
    simp only [Q] at h ⊢
    cases e : z 0
    · rw [e] at h
      have : (flip z) 0 = true := by simp [flip, e]
      rw [this]
      exact h
    · rw [e] at h
      have : (flip z) 0 = false := by simp [flip, e]
      rw [this]
      have h : R fun v => z v.succ := h
      show R (flip (flip fun v => z v.succ))
      rwa [flip_flip]
  obtain ⟨S, a, b, fin, over, same⟩ := (shown_iff (Nat.succ_pos n) Q).2 even
  refine ⟨S, fun v => a v.succ, fun v => b v.succ, a 0, b 0, fin, over 0, fun v => over _,
    fun y => ?_⟩
  have h := same (Fin.cases true y)
  have e : Q (Fin.cases true y) ↔ R y := Iff.rfl
  rw [← e, h]
  constructor
  · intro ⟨s, h⟩
    exact ⟨s, (h 0).1 rfl, fun v => h v.succ⟩
  · intro ⟨s, h0, h⟩
    refine ⟨s, fun v => ?_⟩
    refine Fin.cases ?_ (fun v => ?_) v
    · exact ⟨fun _ => h0, fun _ => rfl⟩
    · exact h v

/-! ### Two layers that change places alone -/

/-- At this border the face is neither joined to another one nor does it go on. -/
def Sheets.Free (S : Sheets) (e : S.Border) (a : S.Face) : Prop :=
  ¬ S.through e a ∧ ∀ b, ¬ S.fold e a b

/-- The pair of `a` and `b` is the only piece that differs. -/
def Sheets.State.Alone {S : Sheets} (s t : S.State) (a b : S.Face) : Prop :=
  (t.Below a b ↔ ¬ s.Below a b) ∧ ∀ u v, S.Overlap u v → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) →
    (t.Below u v ↔ s.Below u v)

/-- Two folds at neighboring layers cross either before or after the neighbors change places. -/
theorem neighbors_cross {a b c d : Int} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a)
    (db : d ≠ b) (cd : c ≠ d) (c1 : ¬ (a < c ∧ c < b)) (c2 : ¬ (b < c ∧ c < a))
    (d1 : ¬ (a < d ∧ d < b)) (d2 : ¬ (b < d ∧ d < a)) :
    ¬ (a < b ∧ b < c ∧ c < d) → ¬ (a < d ∧ d < c ∧ c < b) →
    ¬ (c < b ∧ b < a ∧ a < d) → ¬ (c < d ∧ d < a ∧ a < b) →
    ¬ (b < a ∧ a < d ∧ d < c) → ¬ (b < c ∧ c < d ∧ d < a) →
    ¬ (d < a ∧ a < b ∧ b < c) → ¬ (d < c ∧ c < b ∧ b < a) →
    ¬ (¬ a < b ∧ b < c ∧ c < d) → ¬ (a < d ∧ d < c ∧ c < b) →
    ¬ (c < b ∧ ¬ b < a ∧ a < d) → ¬ (c < d ∧ d < a ∧ ¬ a < b) →
    ¬ (¬ b < a ∧ a < d ∧ d < c) → ¬ (b < c ∧ c < d ∧ d < a) →
    ¬ (d < a ∧ ¬ a < b ∧ b < c) → ¬ (d < c ∧ c < b ∧ ¬ b < a) → False := by
  have o1 : (a < b ∧ ¬ b < a) ∨ (b < a ∧ ¬ a < b) := by omega
  have o2 : (c < a ∧ c < b) ∨ (a < c ∧ b < c) := by omega
  have o3 : (d < a ∧ d < b) ∨ (a < d ∧ b < d) := by omega
  have o4 : c < d ∨ d < c := by omega
  clear ab ca cb da db cd c1 c2 d1 d2
  intro s1 s2 s3 s4 s5 s6 s7 s8 t1 t2 t3 t4 t5 t6 t7 t8
  have use : ∀ {p q r : Prop}, ¬ (p ∧ q ∧ r) → p → q → r → False := fun h i j k => h ⟨i, j, k⟩
  rcases o1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases o2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases o3 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases o4 with _ | _ <;>
    first
      | (refine use s1 ?_ ?_ ?_ <;> assumption)
      | (refine use s2 ?_ ?_ ?_ <;> assumption)
      | (refine use s3 ?_ ?_ ?_ <;> assumption)
      | (refine use s4 ?_ ?_ ?_ <;> assumption)
      | (refine use s5 ?_ ?_ ?_ <;> assumption)
      | (refine use s6 ?_ ?_ ?_ <;> assumption)
      | (refine use s7 ?_ ?_ ?_ <;> assumption)
      | (refine use s8 ?_ ?_ ?_ <;> assumption)
      | (refine use t1 ?_ ?_ ?_ <;> assumption)
      | (refine use t2 ?_ ?_ ?_ <;> assumption)
      | (refine use t3 ?_ ?_ ?_ <;> assumption)
      | (refine use t4 ?_ ?_ ?_ <;> assumption)
      | (refine use t5 ?_ ?_ ?_ <;> assumption)
      | (refine use t6 ?_ ?_ ?_ <;> assumption)
      | (refine use t7 ?_ ?_ ?_ <;> assumption)
      | (refine use t8 ?_ ?_ ?_ <;> assumption)

/-- **When one piece can change alone.** Two faces can change places while all other pairs keep
their order exactly if no face lies between them, and at every border where both of them lie they
are joined to each other, or both go on, or one of them is free. -/
theorem alone_iff {S : Sheets} (s : S.State) {a b : S.Face} (o : S.Overlap a b) :
    (∃ t, s.Alone t a b) ↔
      (∀ p c, a ∈ S.faces p → b ∈ S.faces p → c ∈ S.faces p →
        ¬ (s.Below a c ∧ s.Below c b) ∧ ¬ (s.Below b c ∧ s.Below c a)) ∧
      ∀ e, a ∈ S.faces (S.side e) → b ∈ S.faces (S.side e) →
        S.fold e a b ∨ (S.through e a ∧ S.through e b) ∨ S.Free e a ∨ S.Free e b := by
  have ab := o.1
  constructor
  · intro ⟨t, turn, rest⟩
    have turn' : t.Below b a ↔ ¬ s.Below b a := by
      rw [t.below_turn o, s.below_turn o, turn]
    have near : ∀ p c, a ∈ S.faces p → b ∈ S.faces p → c ∈ S.faces p →
        ¬ (s.Below a c ∧ s.Below c b) ∧ ¬ (s.Below b c ∧ s.Below c a) := by
      intro p c ha hb hc
      by_cases ac : a = c
      · subst ac
        rw [s.below_iff ha ha, s.below_iff ha hb, s.below_iff hb ha]
        omega
      by_cases bc : b = c
      · subst bc
        rw [s.below_iff hb hb, s.below_iff ha hb, s.below_iff hb ha]
        omega
      have h1 := rest a c ⟨ac, p, ha, hc⟩ (fun h => bc h.2.symm) (fun h => ab h.1)
      have h2 := rest c b ⟨Ne.symm bc, p, hc, hb⟩ (fun h => ac h.1.symm) (fun h => ab h.2.symm)
      have h3 := rest b c ⟨bc, p, hb, hc⟩ (fun h => ab h.1.symm) (fun h => ac h.2.symm)
      have h4 := rest c a ⟨Ne.symm ac, p, hc, ha⟩ (fun h => ab h.2) (fun h => bc h.1.symm)
      rw [s.below_iff ha hb, t.below_iff ha hb] at turn
      rw [s.below_iff hb ha, t.below_iff hb ha] at turn'
      rw [s.below_iff ha hc, t.below_iff ha hc] at h1
      rw [s.below_iff hc hb, t.below_iff hc hb] at h2
      rw [s.below_iff hb hc, t.below_iff hb hc] at h3
      rw [s.below_iff hc ha, t.below_iff hc ha] at h4
      rw [s.below_iff ha hc, s.below_iff hc hb, s.below_iff hb hc, s.below_iff hc ha]
      omega
    refine ⟨near, fun e ha hb => ?_⟩
    -- the heights of two faces and of one joined partner before and after the change
    have facts : ∀ c, c ∈ S.faces (S.side e) → c ≠ a → c ≠ b → ∀ {h g : S.Face → Int},
        h = s.height (S.side e) → g = t.height (S.side e) →
        (g a < g b ↔ ¬ h a < h b) ∧ (g b < g a ↔ ¬ h b < h a) ∧ (g a < g c ↔ h a < h c) ∧
        (g c < g b ↔ h c < h b) ∧ (g b < g c ↔ h b < h c) ∧ (g c < g a ↔ h c < h a) ∧
        ¬ (h a < h c ∧ h c < h b) ∧ ¬ (h b < h c ∧ h c < h a) ∧ h c ≠ h a ∧ h c ≠ h b := by
      intro c hc ca cb h g eh eg
      subst eh eg
      have h1 := rest a c ⟨Ne.symm ca, _, ha, hc⟩ (fun h => cb h.2) (fun h => ab h.1)
      have h2 := rest c b ⟨cb, _, hc, hb⟩ (fun h => ca h.1) (fun h => ab h.2.symm)
      have h3 := rest b c ⟨Ne.symm cb, _, hb, hc⟩ (fun h => ab h.1.symm) (fun h => ca h.2)
      have h4 := rest c a ⟨ca, _, hc, ha⟩ (fun h => ab h.2) (fun h => cb h.1)
      have h5 := near _ c ha hb hc
      rw [s.below_iff ha hc, s.below_iff hc hb, s.below_iff hb hc, s.below_iff hc ha] at h5
      rw [s.below_iff ha hb, t.below_iff ha hb] at turn
      rw [s.below_iff hb ha, t.below_iff hb ha] at turn'
      rw [s.below_iff ha hc, t.below_iff ha hc] at h1
      rw [s.below_iff hc hb, t.below_iff hc hb] at h2
      rw [s.below_iff hb hc, t.below_iff hb hc] at h3
      rw [s.below_iff hc ha, t.below_iff hc ha] at h4
      exact ⟨turn, turn', h1, h2, h3, h4, h5.1, h5.2, s.apart _ _ _ hc ha ca,
        s.apart _ _ _ hc hb cb⟩
    have ne := s.apart _ _ _ ha hb ab
    refine Classical.byContradiction fun no => ?_
    simp only [not_or, not_and, Sheets.Free, Classical.not_forall, Classical.not_not,
      Classical.not_imp] at no
    obtain ⟨nf, both, fa, fb⟩ := no
    -- a fold at one of them and the other one that goes on
    have case1 : ∀ x y, (x = a ∧ y = b) ∨ (x = b ∧ y = a) → ∀ c, S.fold e x c → S.through e y →
        False := by
      intro x y xy c fc ty
      have hc := S.fold_here e c x (S.fold_back _ _ _ fc)
      have cx : c ≠ x := fun h => S.fold_two e x (by rw [h] at fc; exact fc)
      have cy : c ≠ y := fun h => S.through_free e y x ty
        (S.fold_back _ _ _ (by rw [h] at fc; exact fc))
      have s1 := s.pass e x c y fc ty
      have s2 := s.pass e c x y (S.fold_back _ _ _ fc) ty
      have t1 := t.pass e x c y fc ty
      have t2 := t.pass e c x y (S.fold_back _ _ _ fc) ty
      rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := facts c hc cx cy rfl rfl
        omega
      · have := facts c hc cy cx rfl rfl
        omega
    by_cases ta : S.through e a
    · obtain ⟨c, fc⟩ := fb (both ta)
      exact case1 b a (.inr ⟨rfl, rfl⟩) c fc ta
    · obtain ⟨c, fc⟩ := fa ta
      by_cases tb : S.through e b
      · exact case1 a b (.inl ⟨rfl, rfl⟩) c fc tb
      · obtain ⟨d, fd⟩ := fb tb
        have hc := S.fold_here e c a (S.fold_back _ _ _ fc)
        have hd := S.fold_here e d b (S.fold_back _ _ _ fd)
        have ca : c ≠ a := fun h => S.fold_two e a (by rw [h] at fc; exact fc)
        have db : d ≠ b := fun h => S.fold_two e b (by rw [h] at fd; exact fd)
        have cb : c ≠ b := fun h => nf (h ▸ fc)
        have da : d ≠ a := fun h => nf (S.fold_back _ _ _ (h ▸ fd))
        have c1 := facts c hc ca cb rfl rfl
        have d1 := facts d hd da db rfl rfl
        have cd : c ≠ d := fun h => ab (S.fold_one e c a b (S.fold_back _ _ _ fc)
          (h ▸ S.fold_back _ _ _ fd))
        have e1 := rest c d ⟨cd, _, hc, hd⟩ (fun h => ca h.1) (fun h => da h.2)
        have e2 := rest d c ⟨Ne.symm cd, _, hd, hc⟩ (fun h => da h.1) (fun h => ca h.2)
        rw [s.below_iff hc hd, t.below_iff hc hd] at e1
        rw [s.below_iff hd hc, t.below_iff hd hc] at e2
        have e3 := s.apart _ _ _ hc hd cd
        have fc' := S.fold_back _ _ _ fc
        have fd' := S.fold_back _ _ _ fd
        have s1 := s.nest e a c b d fc fd
        have s2 := s.nest e a c d b fc fd'
        have s3 := s.nest e c a b d fc' fd
        have s4 := s.nest e c a d b fc' fd'
        have s5 := s.nest e b d a c fd fc
        have s6 := s.nest e b d c a fd fc'
        have s7 := s.nest e d b a c fd' fc
        have s8 := s.nest e d b c a fd' fc'
        have t1 := t.nest e a c b d fc fd
        have t2 := t.nest e a c d b fc fd'
        have t3 := t.nest e c a b d fc' fd
        have t4 := t.nest e c a d b fc' fd'
        have t5 := t.nest e b d a c fd fc
        have t6 := t.nest e b d c a fd fc'
        have t7 := t.nest e d b a c fd' fc
        have t8 := t.nest e d b c a fd' fc'
        have turn := c1.1
        have turn' := c1.2.1
        obtain ⟨_, _, c3, c4, c5, c6, c7, c8, c9, c10⟩ := c1
        obtain ⟨_, _, d3, d4, d5, d6, d7, d8, d9, d10⟩ := d1
        simp only [turn, turn', c3, c4, c5, c6, d3, d4, d5, d6, e1, e2] at t1 t2 t3 t4 t5 t6 t7 t8
        exact neighbors_cross ne c9 c10 d9 d10 e3 c7 c8 d7 d8 s1 s2 s3 s4 s5 s6 s7 s8
          t1 t2 t3 t4 t5 t6 t7 t8
  · intro ⟨near, edge⟩
    let x : S.Face × S.Face → Bool := fun q => @decide (s.Below q.1 q.2) (Classical.propDecidable _)
    have hx : ∀ {u v}, x (u, v) = true ↔ s.Below u v := fun {u v} =>
      @decide_eq_true_iff _ (Classical.propDecidable _)
    let y : S.Face × S.Face → Bool := fun q =>
      if @decide ((q.1 = a ∧ q.2 = b) ∨ (q.1 = b ∧ q.2 = a)) (Classical.propDecidable _) then !x q
      else x q
    have y1 : ∀ {u v}, (u = a ∧ v = b) ∨ (u = b ∧ v = a) → y (u, v) = !x (u, v) := fun h => by
      simp [y, h]
    have y2 : ∀ {u v}, ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → y (u, v) = x (u, v) := fun h => by
      simp only [y]
      rw [if_neg]
      simpa using h
    have xn : S.Named x := by
      intro u v q
      have := s.below_turn q
      rw [← hx, ← hx] at this
      cases e : x (u, v) <;> cases e' : x (v, u) <;> simp_all
    have yn : S.Named y := by
      intro u v q
      by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · rw [y1 h, y1 (h.symm.imp And.symm And.symm), xn u v q]
      · rw [y2 h, y2 (fun h' => h (h'.symm.imp And.symm And.symm)), xn u v q]
    have old := (folded_iff S x xn).1 ⟨s, fun u v _ => hx⟩
    have far : ∀ {e u v}, u ∈ S.faces (S.side e) → v ∈ S.faces (S.side e) → ¬ S.fold e u v →
        ¬ (S.through e u ∧ S.through e v) → ¬ S.Free e u → ¬ S.Free e v →
        y (u, v) = x (u, v) := by
      intro e u v hu hv h1 h2 h3 h4
      refine y2 fun h => ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases edge e hu hv with h | h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 h
      · rcases edge e hv hu with h | h | h | h
        · exact h1 (S.fold_back _ _ _ h)
        · exact h2 h.symm
        · exact h4 h
        · exact h3 h
    have busy : ∀ {e u v}, S.fold e u v → ¬ S.Free e u := fun f h => h.2 _ f
    obtain ⟨t, ht⟩ := (folded_iff S y yn).2 fun c law => by
      cases law with
      | circle p u v w hu hv hw uv vw wu =>
        have h := old _ (.circle p u v w hu hv hw uv vw wu)
        rw [holds_three] at h ⊢
        -- if one of the three pairs is turned then the third face lies between
        have key : ∀ {u v w}, u ∈ S.faces p → v ∈ S.faces p → w ∈ S.faces p →
            (u = a ∧ v = b) ∨ (u = b ∧ v = a) → w ≠ u → v ≠ w →
            ¬ (y (u, v) = true ∧ y (v, w) = true ∧ y (w, u) = true) := by
          intro u v w hu hv hw q wu vw ⟨i, j, k⟩
          rw [y1 q] at i
          have j' : y (v, w) = x (v, w) := y2 (by
            rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
              first
                | exact vw h.symm
                | exact wu h)
          have k' : y (w, u) = x (w, u) := y2 (by
            rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
              first
                | exact vw h.symm
                | exact wu h)
          rw [j', hx] at j
          rw [k', hx] at k
          rcases q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (near p w hu hv hw).2 ⟨j, k⟩
          · exact (near p w hv hu hw).1 ⟨j, k⟩
        by_cases q1 : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        · exact key hu hv hw q1 wu vw
        by_cases q2 : (v = a ∧ w = b) ∨ (v = b ∧ w = a)
        · exact fun ⟨i, j, k⟩ => key hv hw hu q2 uv wu ⟨j, k, i⟩
        by_cases q3 : (w = a ∧ u = b) ∨ (w = b ∧ u = a)
        · exact fun ⟨i, j, k⟩ => key hw hu hv q3 vw uv ⟨k, i, j⟩
        rw [y2 q1, y2 q2, y2 q3]
        exact h
      | pass e u v w f t =>
        have h := old _ (.pass e u v w f t)
        rw [holds_two] at h ⊢
        have hu := S.fold_here e u v f
        have hv := S.fold_here e v u (S.fold_back _ _ _ f)
        have hw := S.through_here e w t
        rw [far hu hw (fun g => S.through_free e w u t (S.fold_back _ _ _ g))
            (fun g => S.through_free e u v g.1 f) (busy f) (fun g => g.1 t),
          far hw hv (fun g => S.through_free e w v t g)
            (fun g => S.through_free e v u g.2 (S.fold_back _ _ _ f)) (fun g => g.1 t)
            (busy (S.fold_back _ _ _ f))]
        exact h
      | nest e u v w z f g uw wv =>
        have h := old _ (.nest e u v w z f g uw wv)
        rw [holds_three] at h ⊢
        have f' := S.fold_back _ _ _ f
        have g' := S.fold_back _ _ _ g
        have hu := S.fold_here e u v f
        have hv := S.fold_here e v u f'
        have hw := S.fold_here e w z g
        have hz := S.fold_here e z w g'
        rw [far hu hw (fun k => wv (S.fold_one e u w v k f)) (fun k => S.through_free e u v k.1 f)
            (busy f) (busy g),
          far hw hv (fun k => uw (S.fold_one e v u w f' (S.fold_back _ _ _ k)))
            (fun k => S.through_free e v u k.2 f') (busy g) (busy f'),
          far hv hz (fun k => uw (S.fold_one e v u w f' (by
            have := S.fold_one e z v w (S.fold_back _ _ _ k) g'
            exact absurd this (Ne.symm wv))))
            (fun k => S.through_free e v u k.1 f') (busy f') (busy g')]
        exact h
    refine ⟨t, ?_, fun u v q h1 h2 => ?_⟩
    · rw [← ht a b o, y1 (.inl ⟨rfl, rfl⟩), ← hx]
      cases x (a, b) <;> simp
    · rw [← ht u v q, y2 (fun h => h.elim h1 h2), hx]

/-! ### Strips -/

/-- A strip with `c` creases, all of them folded, so the `c + 1` squares lie in one stack. The
crease after square `i` lies on the left border for even `i` and on the right one for odd `i`. If
the ends are long then each of them goes on beyond the border where it has no crease. -/
def strip (c : Nat) (long : Bool) : Sheets where
  Face := Fin (c + 1)
  Place := Unit
  Border := Bool
  faces _ := everyFin (c + 1)
  side _ := ()
  fold e a b := (a.1 + 1 = b.1 ∧ a.1 % 2 = e.toNat) ∨ (b.1 + 1 = a.1 ∧ b.1 % 2 = e.toNat)
  through e a := long = true ∧ ((a.1 = 0 ∧ e.toNat = 1) ∨ (a.1 = c ∧ c % 2 = e.toNat))
  fold_here _ a _ _ := mem_everyFin a
  fold_back _ _ _ h := h.symm
  fold_two _ _ h := by omega
  fold_one _ a b d h h' := Fin.ext (by omega)
  through_here _ a _ := mem_everyFin a
  through_free _ a b h h' := by
    have := a.2
    have := b.2
    omega

theorem strip_overlap {c : Nat} {long : Bool} {a b : Fin (c + 1)} (h : a ≠ b) :
    (strip c long).Overlap a b := ⟨h, (), mem_everyFin a, mem_everyFin b⟩

theorem strip_below {c : Nat} {long : Bool} (s : (strip c long).State) (a b : Fin (c + 1)) :
    s.Below a b ↔ s.height () a < s.height () b :=
  s.below_iff (mem_everyFin a) (mem_everyFin b)

/-- Square number `i` of the strip. -/
abbrev sq {c : Nat} (i : Nat) (h : i ≤ c) : Fin (c + 1) := ⟨i, Nat.lt_succ_of_le h⟩

/-- Every strip lies flat as a fan. If all layers but the last follow in order, the last one may
also lie next to the first one when the number of creases is even. -/
def fan (c : Nat) (back : Bool) (even : back = true → c % 2 = 0) : (strip c false).State where
  height _ a := if back = true ∧ a.1 = c then 1 else 2 * (a.1 : Int)
  apart _ a b _ _ ne e := by
    refine ne (Fin.ext ?_)
    dsimp only at e
    split at e <;> split at e <;> omega
  agree _ _ _ _ _ _ _ _ h := h
  pass _ _ _ _ _ h := by simp [strip] at h
  nest e a b u v f g h := by
    have := a.2
    have := b.2
    have := u.2
    have := v.2
    simp only [strip] at f g
    dsimp only at h
    cases back
    · simp at h
      omega
    · have := even rfl
      simp only [true_and] at h
      split at h <;> split at h <;> split at h <;> split at h <;> omega

/-- **Only the ends of a strip can change places alone.** In a strip of equal squares with at least
two creases, two squares can change places while all other orders stay exactly if they are the first
two, the last two, or the two ends of a strip with an even number of creases. -/
theorem end_squares {c : Nat} (two : 2 ≤ c) {i j : Fin (c + 1)} (lt : i.1 < j.1) :
    (∃ s t : (strip c false).State, s.Alone t i j) ↔
      (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = c ∧ j.1 = c) ∨ (i.1 = 0 ∧ j.1 = c ∧ c % 2 = 0) := by
  have o : (strip c false).Overlap i j := strip_overlap fun e => by rw [e] at lt; omega
  constructor
  · intro ⟨s, h⟩
    have edge := ((alone_iff s o).1 h).2
    have l := edge false (mem_everyFin i) (mem_everyFin j)
    have r := edge true (mem_everyFin i) (mem_everyFin j)
    -- a square with a neighbor on both sides is nowhere free
    have busy : ∀ (a : Fin (c + 1)) (e : Bool), (strip c false).Free e a →
        (a.1 = 0 ∧ e.toNat = 1) ∨ (a.1 = c ∧ c % 2 = e.toNat) := by
      intro a e f
      have ha := a.2
      refine Classical.byContradiction fun no => ?_
      by_cases p : a.1 % 2 = e.toNat
      · exact f.2 (sq (a.1 + 1) (by omega)) (.inl ⟨rfl, p⟩)
      · have : e.toNat ≤ 1 := by cases e <;> simp
        exact f.2 (sq (a.1 - 1) (by omega)) (.inr ⟨by show a.1 - 1 + 1 = a.1; omega,
          by show (a.1 - 1) % 2 = _; omega⟩)
    have l' : (i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (i.1 = c ∧ c % 2 = 0) ∨ (j.1 = c ∧ c % 2 = 0) := by
      rcases l with h | h | h | h
      · simp only [strip, Bool.toNat_false] at h
        omega
      · simp [strip] at h
      · have := busy i false h
        simp only [Bool.toNat_false] at this
        omega
      · have := busy j false h
        simp only [Bool.toNat_false] at this
        omega
    have r' : (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ i.1 = 0 ∨ (j.1 = c ∧ c % 2 = 1) := by
      rcases r with h | h | h | h
      · simp only [strip, Bool.toNat_true] at h
        omega
      · simp [strip] at h
      · have := busy i true h
        simp only [Bool.toNat_true] at this
        omega
      · have := busy j true h
        simp only [Bool.toNat_true] at this
        omega
    omega
  · intro cases3
    -- the first two and the last two are neighbors in a fan, the ends in a fan that closes
    have make : ∀ (back : Bool), (back = true → c % 2 = 0) →
        (back = true → i.1 = 0 ∧ j.1 = c) → (back = false → i.1 + 1 = j.1 ∧ (i.1 = 0 ∨ j.1 = c)) →
        ∃ s t : (strip c false).State, s.Alone t i j := by
      intro back even h1 h2
      refine ⟨fan c back even, (alone_iff _ o).2 ⟨fun p a _ _ _ => ?_, fun e _ _ => ?_⟩⟩
      · have ha := a.2
        rw [strip_below, strip_below, strip_below, strip_below]
        simp only [fan]
        cases back
        · have := h2 rfl
          simp
          omega
        · have := h1 rfl
          simp only [true_and]
          split <;> split <;> split <;> omega
      · have free0 : i.1 = 0 → e = true → (strip c false).Free e i := by
          intro h h'
          subst h'
          refine ⟨fun k => by simp [strip] at k, fun b k => ?_⟩
          simp only [strip, Bool.toNat_true] at k
          omega
        have freec : j.1 = c → c % 2 = e.toNat → (strip c false).Free e j := by
          intro h h'
          refine ⟨fun k => by simp [strip] at k, fun b k => ?_⟩
          have := b.2
          simp only [strip] at k
          omega
        cases back
        · obtain ⟨h, h'⟩ := h2 rfl
          by_cases p : i.1 % 2 = e.toNat
          · exact .inl (.inl ⟨h, p⟩)
          · have : e.toNat ≤ 1 := by cases e <;> simp
            rcases h' with h' | h'
            · refine .inr (.inr (.inl (free0 h' ?_)))
              cases e
              · simp at p; omega
              · rfl
            · exact .inr (.inr (.inr (freec h' (by omega))))
        · obtain ⟨h, h'⟩ := h1 rfl
          have := even rfl
          cases e
          · exact .inr (.inr (.inr (freec h' (by simpa using this))))
          · exact .inr (.inr (.inl (free0 h rfl)))
    rcases cases3 with h | h | h
    · exact make false (fun h => by simp at h) (fun h => by simp at h) fun _ => by omega
    · exact make false (fun h => by simp at h) (fun h => by simp at h) fun _ => by omega
    · exact make true (fun _ => h.2.2) (fun _ => ⟨h.1, h.2.1⟩) fun h => by simp at h

/-- **A strip of equal squares enforces nothing.** Every choice of fold directions is possible. -/
theorem every_direction (c : Nat) (d : Nat → Bool) : ∃ s : (strip c false).State,
    ∀ i (h : i < c), d i = true ↔ s.Below (sq i (by omega)) (sq (i + 1) h) := by
  -- every later square lies on the same side of square `i` as square `i + 1`
  let x : Fin (c + 1) × Fin (c + 1) → Bool := fun q => if q.1.1 < q.2.1 then d q.1.1 else !d q.2.1
  have up : ∀ {u v : Fin (c + 1)}, u.1 < v.1 → x (u, v) = d u.1 := fun h => if_pos h
  have dn : ∀ {u v : Fin (c + 1)}, v.1 < u.1 → x (u, v) = !d v.1 := fun h =>
    if_neg (Nat.lt_asymm h)
  have named : (strip c false).Named x := by
    intro u v o
    have : u.1 ≠ v.1 := fun h => o.1 (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne this with h | h
    · rw [dn h, up h]
    · rw [up h, dn h, Bool.not_not]
  obtain ⟨s, hs⟩ := (folded_iff _ x named).2 fun r law => by
    cases law with
    | circle p u v w _ _ _ uv vw wu =>
      rw [holds_three]
      have uv : u.1 ≠ v.1 := fun h => uv (Fin.ext h)
      have vw : v.1 ≠ w.1 := fun h => vw (Fin.ext h)
      have wu : w.1 ≠ u.1 := fun h => wu (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne uv with a | a <;> rcases Nat.lt_or_gt_of_ne vw with b | b <;>
        rcases Nat.lt_or_gt_of_ne wu with e | e <;> simp only [up, dn, a, b, e] <;>
        first
          | omega
          | (cases d u.1 <;> simp; done)
          | (cases d v.1 <;> simp; done)
          | (cases d w.1 <;> simp; done)
    | pass e u v w f t => simp [strip] at t
    | nest e u v w z f g uw wv =>
      rw [holds_three]
      have uw : u.1 ≠ w.1 := fun h => uw (Fin.ext h)
      have wv : w.1 ≠ v.1 := fun h => wv (Fin.ext h)
      simp only [strip] at f g
      by_cases low : u.1 < w.1
      · rw [up low, dn (show v.1 < w.1 by omega), up (show v.1 < z.1 by omega)]
        cases d v.1 <;> simp
      · by_cases zw : z.1 < w.1
        · rw [dn (show w.1 < u.1 by omega), up (show w.1 < v.1 by omega)]
          cases d w.1 <;> simp
        · rw [dn (show w.1 < u.1 by omega), up (show w.1 < v.1 by omega)]
          cases d w.1 <;> simp
  refine ⟨s, fun i h => ?_⟩
  rw [← hs _ _ (strip_overlap fun e => by have := congrArg Fin.val e; simp at this), up (by simp)]

theorem nx_eq (m k : Nat) : (k + 1 = m ∧ nx m k = 0) ∨ (k + 1 ≠ m ∧ nx m k = k + 1) := by
  unfold nx
  split <;> omega

/-- A closed band of `m` squares, folded into one stack. -/
def band (m : Nat) (four : 4 ≤ m) (even : m % 2 = 0) : Sheets where
  Face := Fin m
  Place := Unit
  Border := Bool
  faces _ := everyFin m
  side _ := ()
  fold e a b := (nx m a.1 = b.1 ∧ a.1 % 2 = e.toNat) ∨ (nx m b.1 = a.1 ∧ b.1 % 2 = e.toNat)
  through _ _ := False
  fold_here _ a _ _ := mem_everyFin a
  fold_back _ _ _ h := h.symm
  fold_two _ a h := by
    have := nx_eq m a.1
    omega
  fold_one _ a b d h h' := Fin.ext (by
    have := a.2
    have := b.2
    have := d.2
    have := nx_eq m a.1
    have := nx_eq m b.1
    have := nx_eq m d.1
    dsimp only at h h'
    omega)
  through_here _ _ h := h.elim
  through_free _ _ _ h := h.elim

/-- **A folded band is stiff.** No two squares of a closed band can change places alone. -/
theorem band_frozen {m : Nat} (four : 4 ≤ m) (even : m % 2 = 0) {i j : Fin m} (ne : i ≠ j) :
    ¬ ∃ s t : (band m four even).State, s.Alone t i j := by
  intro ⟨s, h⟩
  have o : (band m four even).Overlap i j := ⟨ne, (), mem_everyFin i, mem_everyFin j⟩
  have edge := ((alone_iff s o).1 h).2
  have busy : ∀ (a : Fin m) (e : Bool), ¬ (band m four even).Free e a := by
    intro a e f
    have ha := a.2
    have : e.toNat ≤ 1 := by cases e <;> simp
    by_cases p : a.1 % 2 = e.toNat
    · exact f.2 ⟨nx m a.1, by unfold nx; split <;> omega⟩ (.inl ⟨rfl, p⟩)
    · by_cases z : a.1 = 0
      · exact f.2 ⟨m - 1, by omega⟩ (.inr ⟨by show nx m (m - 1) = _; unfold nx; split <;> omega,
          by show (m - 1) % 2 = _; omega⟩)
      · exact f.2 ⟨a.1 - 1, by omega⟩ (.inr
          ⟨by show nx m (a.1 - 1) = _; unfold nx; split <;> omega,
          by show (a.1 - 1) % 2 = _; omega⟩)
  have both : ∀ e, (band m four even).fold e i j := fun e => by
    rcases edge e (mem_everyFin i) (mem_everyFin j) with h | h | h | h
    · exact h
    · exact h.1.elim
    · exact absurd h (busy i e)
    · exact absurd h (busy j e)
  have l := both false
  have r := both true
  have := i.2
  have := j.2
  simp only [band, Bool.toNat_false, Bool.toNat_true] at l r
  have := nx_eq m i.1
  have := nx_eq m j.1
  omega

/-! ### A strip that counts -/

/-- Heights of a folded strip with `c` creases and two long ends. -/
structure Flat (c : Nat) (h : Nat → Int) : Prop where
  apart : ∀ i j, i ≤ c → j ≤ c → i ≠ j → h i ≠ h j
  nest : ∀ i j, i < c → j < c → i ≠ j → i % 2 = j % 2 →
    ¬ (h i < h j ∧ h j < h (i + 1) ∧ h (i + 1) < h (j + 1)) ∧
    ¬ (h i < h (j + 1) ∧ h (j + 1) < h (i + 1) ∧ h (i + 1) < h j) ∧
    ¬ (h (i + 1) < h j ∧ h j < h i ∧ h i < h (j + 1)) ∧
    ¬ (h (i + 1) < h (j + 1) ∧ h (j + 1) < h i ∧ h i < h j)
  first : ∀ i, i < c → i % 2 = 1 →
    ¬ (h i < h 0 ∧ h 0 < h (i + 1)) ∧ ¬ (h (i + 1) < h 0 ∧ h 0 < h i)
  last : ∀ i, i < c → i % 2 = c % 2 →
    ¬ (h i < h c ∧ h c < h (i + 1)) ∧ ¬ (h (i + 1) < h c ∧ h c < h i)

theorem flat_of_state {c : Nat} (s : (strip c true).State) :
    ∃ h, Flat c h ∧ ∀ i (hi : i ≤ c), h i = s.height () (sq i hi) := by
  let h : Nat → Int := fun i => if hi : i ≤ c then s.height () (sq i hi) else 0
  have hh : ∀ i (hi : i ≤ c), h i = s.height () (sq i hi) := fun i hi => dif_pos hi
  have fold : ∀ i (hi : i < c), ∃ e : Bool, e.toNat = i % 2 ∧
      (strip c true).fold e (sq i (by omega)) (sq (i + 1) hi) := by
    intro i hi
    rcases Nat.mod_two_eq_zero_or_one i with p | p
    · exact ⟨false, p.symm, .inl ⟨rfl, p⟩⟩
    · exact ⟨true, p.symm, .inl ⟨rfl, p⟩⟩
  have inj : ∀ {e f : Bool}, e.toNat = f.toNat → e = f := by
    intro e f
    cases e <;> cases f <;> simp
  refine ⟨h, ⟨?_, ?_, ?_, ?_⟩, hh⟩
  · intro i j hi hj ne
    rw [hh i hi, hh j hj]
    exact s.apart () _ _ (mem_everyFin _) (mem_everyFin _) fun e => ne (congrArg Fin.val e)
  · intro i j hi hj _ p
    obtain ⟨e, he, fe⟩ := fold i hi
    obtain ⟨f, hf, ff⟩ := fold j hj
    cases inj (he.trans (p.trans hf.symm))
    have fe' := (strip c true).fold_back _ _ _ fe
    have ff' := (strip c true).fold_back _ _ _ ff
    rw [hh i (by omega), hh j (by omega), hh (i + 1) hi, hh (j + 1) hj]
    exact ⟨s.nest e _ _ _ _ fe ff, s.nest e _ _ _ _ fe ff', s.nest e _ _ _ _ fe' ff,
      s.nest e _ _ _ _ fe' ff'⟩
  · intro i hi p
    obtain ⟨e, he, fe⟩ := fold i hi
    rw [hh i (by omega), hh (i + 1) hi, hh 0 (by omega)]
    have t : (strip c true).through e (sq 0 (by omega)) := ⟨rfl, .inl ⟨rfl, he.trans p⟩⟩
    exact ⟨s.pass e _ _ _ fe t, s.pass e _ _ _ ((strip c true).fold_back _ _ _ fe) t⟩
  · intro i hi p
    obtain ⟨e, he, fe⟩ := fold i hi
    rw [hh i (by omega), hh (i + 1) hi, hh c (by omega)]
    have t : (strip c true).through e (sq c (by omega)) := ⟨rfl, .inr ⟨rfl, (he.trans p).symm⟩⟩
    exact ⟨s.pass e _ _ _ fe t, s.pass e _ _ _ ((strip c true).fold_back _ _ _ fe) t⟩

theorem state_of_flat {c : Nat} {h : Nat → Int} (f : Flat c h) :
    ∃ s : (strip c true).State, ∀ i (hi : i ≤ c), h i = s.height () (sq i hi) := by
  refine ⟨⟨fun _ a => h a.1, ?_, fun _ _ _ _ _ _ _ _ l => l, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro _ a b _ _ ne
    exact f.apart a.1 b.1 (by have := a.2; omega) (by have := b.2; omega) fun e => ne (Fin.ext e)
  · rintro e ⟨a, ha⟩ ⟨b, hb⟩ ⟨t, ht⟩ fe ⟨_, te⟩
    simp only [strip] at fe te
    rcases fe with ⟨rfl, p⟩ | ⟨rfl, p⟩ <;> rcases te with ⟨rfl, q⟩ | ⟨rfl, q⟩
    · exact (f.first a (by omega) (by omega)).1
    · exact (f.last a (by omega) (by omega)).1
    · exact (f.first b (by omega) (by omega)).2
    · exact (f.last b (by omega) (by omega)).2
  · rintro e ⟨a, ha⟩ ⟨b, hb⟩ ⟨u, hu⟩ ⟨v, hv⟩ fe ge
    simp only [strip] at fe ge
    have same : ∀ x y : Nat, h x < h y → x ≠ y := fun x y l e => by rw [e] at l; omega
    rcases fe with ⟨rfl, p⟩ | ⟨rfl, p⟩ <;> rcases ge with ⟨rfl, q⟩ | ⟨rfl, q⟩ <;> intro l <;>
      dsimp only at l
    · exact (f.nest a u (by omega) (by omega) (same _ _ l.1) (by omega)).1 l
    · exact (f.nest a v (by omega) (by omega) (fun e => by subst e; omega) (by omega)).2.1 l
    · exact (f.nest b u (by omega) (by omega) (fun e => by subst e; omega) (by omega)).2.2.1 l
    · exact (f.nest b v (by omega) (by omega) (fun e => by subst e; omega) (by omega)).2.2.2 l

/-- The sign of a height difference. -/
def sg (h : Nat → Int) (i j : Nat) : Int := if h i < h j then 1 else -1

/-- The sign of the border on which crease `i` lies. -/
def sd (i : Nat) (x : Int) : Int := if i % 2 = 0 then -x else x

/-- The turns of the strip at its first creases, added up. -/
def bend (h : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => bend h i + sd i (sg h i (i + 1))

/-- The turns of the line of sight from square `i` while the other end walks on from `i + 1`. -/
def row (h : Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => row h i k + sd (i + 1 + k) (sg h i (i + 1 + k + 1) - sg h i (i + 1 + k))

theorem square {c : Nat} {h : Nat → Int} (f : Flat c h) {i j : Nat} (lt : i + 2 ≤ j) (hj : j < c)
    (p : i % 2 = j % 2) :
    sg h (i + 1) (j + 1) - sg h (i + 1) j - sg h i (j + 1) + sg h i j = 0 := by
  have n := f.nest i j (by omega) hj (by omega) p
  have n' := f.nest j i hj (by omega) (by omega) p.symm
  have a1 := f.apart i j (by omega) (by omega) (by omega)
  have a2 := f.apart i (j + 1) (by omega) (by omega) (by omega)
  have a3 := f.apart (i + 1) j (by omega) (by omega) (by omega)
  have a4 := f.apart (i + 1) (j + 1) (by omega) (by omega) (by omega)
  unfold sg
  split <;> split <;> split <;> split <;> omega

theorem shear {c : Nat} {h : Nat → Int} (f : Flat c h) (i : Nat) : ∀ k, i + 2 + k ≤ c →
    sd i (sg h i (i + 1)) + sd (i + 1) (sg h (i + 1) (i + 2)) + row h (i + 1) k - row h i (k + 1) =
      - sd i (sg h (i + 1) (i + 2 + k) - sg h i (i + 2 + k))
  | 0, _ => by
    simp only [row, sd, Nat.add_zero]
    split <;> split <;> omega
  | k + 1, hk => by
    have ih := shear f i k (by omega)
    have e1 : i + 1 + 1 + k = i + 2 + k := by omega
    have e2 : i + 1 + (k + 1) = i + 2 + k := by omega
    have e3 : i + 2 + (k + 1) = i + 2 + k + 1 := by omega
    rw [show row h i (k + 1 + 1) = row h i (k + 1) +
      sd (i + 1 + (k + 1)) (sg h i (i + 1 + (k + 1) + 1) - sg h i (i + 1 + (k + 1))) from rfl,
      show row h (i + 1) (k + 1) = row h (i + 1) k +
      sd (i + 1 + 1 + k) (sg h (i + 1) (i + 1 + 1 + k + 1) - sg h (i + 1) (i + 1 + 1 + k)) from rfl,
      e1, e2, e3]
    have q := @square c h f i (i + 2 + k) (by omega) (by omega)
    generalize i + 2 + k = j at *
    simp only [sd] at ih ⊢
    by_cases p : i % 2 = j % 2
    · have q := q p
      split at ih <;> split at ih <;> split <;> split <;> omega
    · clear q
      split at ih <;> split at ih <;> split <;> split <;> omega

/-- The total turn is fixed by which long end is below. -/
theorem bend_eq {c : Nat} {h : Nat → Int} (f : Flat (c + 1) h) :
    bend h (c + 1) = if c % 2 = 0 then - sg h 0 (c + 1) else 0 := by
  have top : ∀ k, k ≤ c → row h 0 k = sg h 0 1 - sg h 0 (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [row]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have e : 0 + 1 + k = k + 1 := by omega
      simp only [row, e, ih, sd]
      split
      · omega
      · have l := f.first (k + 1) (by omega) (by omega)
        have a1 := f.apart 0 (k + 1) (by omega) (by omega) (by omega)
        have a2 := f.apart 0 (k + 1 + 1) (by omega) (by omega) (by omega)
        have : sg h 0 (k + 1 + 1) = sg h 0 (k + 1) := by
          unfold sg
          split <;> split <;> omega
        rw [this]
        omega
  have down : ∀ i, i ≤ c →
      2 * bend h i + sd i (sg h i (i + 1)) - sd 0 (sg h 0 1) + row h i (c - i) = row h 0 c - sd c (sg h i (c + 1) - sg h 0 (c + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have : sd c (sg h 0 (c + 1) - sg h 0 (c + 1)) = 0 := by
        rw [Int.sub_self]; unfold sd; split <;> rfl
      rw [this]
      simp [bend]
      omega
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have s := shear f i (c - (i + 1)) (by omega)
      rw [show c - (i + 1) + 1 = c - i by omega, show i + 2 + (c - (i + 1)) = c + 1 by omega] at s
      simp only [bend]
      have l := fun p => f.last i (by omega) p
      have a1 := f.apart i (c + 1) (by omega) (by omega) (by omega)
      have a2 := f.apart (i + 1) (c + 1) (by omega) (by omega) (by omega)
      have same : i % 2 ≠ c % 2 → sg h (i + 1) (c + 1) = sg h i (c + 1) := by
        intro p
        have l := l (by omega)
        unfold sg
        split <;> split <;> omega
      simp only [show i + 1 + 1 = i + 2 from rfl] at *
      generalize row h (i + 1) (c - (i + 1)) = r1 at *
      generalize row h i (c - i) = r2 at *
      generalize row h 0 c = r3 at *
      generalize sg h (i + 1) (c + 1) = x1 at *
      generalize sg h i (c + 1) = x2 at *
      generalize sg h 0 (c + 1) = x3 at *
      generalize sd (i + 1) (sg h (i + 1) (i + 2)) = y1 at *
      generalize sd i (sg h i (i + 1)) = y2 at *
      have key : sd i (x1 - x2) = sd c (x1 - x2) := by
        by_cases p : i % 2 = c % 2
        · simp only [sd, p]
        · rw [same p, Int.sub_self]
          simp [sd]
      rw [key] at s
      simp only [sd] at s ih ⊢
      split at s <;> split at ih <;> split <;> omega
  have h1 := down c (Nat.le_refl c)
  have h2 := top c (Nat.le_refl c)
  rw [Nat.sub_self, h2] at h1
  simp only [row, bend] at h1 ⊢
  simp only [sd] at h1 ⊢
  simp only [Nat.zero_mod, if_true] at h1
  split at h1 <;> rename_i p
  · simp only [if_pos p]; omega
  · simp only [if_neg p]; omega

/-- A crimp. Square `i` is replaced by three squares in a zigzag. -/
def grow (h : Nat → Int) (i : Nat) (u : Int) (m : Nat) : Int :=
  if m ≤ i then 3 * h m else if m = i + 1 then 3 * h i + u else
    3 * h (m - 2) + if m = i + 2 then 2 * u else 0

theorem grow_flat {c : Nat} {h : Nat → Int} (f : Flat c h) {i : Nat} (hi : i ≤ c) {u : Int}
    (hu : u = 1 ∨ u = -1) : Flat (c + 2) (grow h i u) := by
  -- where a square comes from
  have at_ : ∀ m, m ≤ c + 2 → (m ≤ i ∧ grow h i u m = 3 * h m) ∨
      (m = i + 1 ∧ grow h i u m = 3 * h i + u) ∨
      ∃ k, m = k + 2 ∧ i ≤ k ∧ k ≤ c ∧ ((k = i ∧ grow h i u m = 3 * h i + 2 * u) ∨
        (i < k ∧ grow h i u m = 3 * h k)) := by
    intro m hm
    unfold grow
    split
    · exact .inl ⟨by assumption, rfl⟩
    · split
      · exact .inr (.inl ⟨by assumption, rfl⟩)
      · refine .inr (.inr ⟨m - 2, by omega, by omega, by omega, ?_⟩)
        split
        · rename_i e
          refine .inl ⟨by omega, ?_⟩
          rw [show m - 2 = i by omega]
        · exact .inr ⟨by omega, by omega⟩
  -- where a crease comes from
  have crease : ∀ m, m < c + 2 → (m = i ∧ grow h i u m = 3 * h i ∧
        grow h i u (m + 1) = 3 * h i + u) ∨
      (m = i + 1 ∧ grow h i u m = 3 * h i + u ∧ grow h i u (m + 1) = 3 * h i + 2 * u) ∨
      ∃ k, k < c ∧ ((m = k ∧ k < i) ∨ (m = k + 2 ∧ i ≤ k)) ∧
        grow h i u (m + 1) = 3 * h (k + 1) ∧
        ((k = i ∧ grow h i u m = 3 * h k + 2 * u) ∨ grow h i u m = 3 * h k) := by
    intro m hm
    by_cases m1 : m = i
    · subst m1
      refine .inl ⟨rfl, by simp [grow], ?_⟩
      unfold grow
      rw [if_neg (by omega), if_pos rfl]
    · by_cases m2 : m = i + 1
      · subst m2
        refine .inr (.inl ⟨rfl, ?_, ?_⟩)
        · unfold grow
          rw [if_neg (by omega), if_pos rfl]
        · unfold grow
          rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          rfl
      · by_cases lt : m < i
        · refine .inr (.inr ⟨m, by omega, .inl ⟨rfl, lt⟩, ?_, .inr ?_⟩)
          · unfold grow; rw [if_pos (by omega)]
          · unfold grow; rw [if_pos (by omega)]
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
          refine .inr (.inr ⟨k, by omega, .inr ⟨rfl, by omega⟩, ?_, ?_⟩)
          · unfold grow
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              show k + 2 + 1 - 2 = k + 1 by omega]
            omega
          · by_cases e : k = i
            · refine .inl ⟨e, ?_⟩
              unfold grow
              rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              rfl
            · refine .inr ?_
              unfold grow
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              simp
  have near : ∀ k, k ≤ c → (k = i ∧ h k = h i) ∨ (k ≠ i ∧ h k ≠ h i) := by
    intro k hk
    by_cases e : k = i
    · exact .inl ⟨e, by rw [e]⟩
    · exact .inr ⟨e, f.apart k i hk hi e⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb ne
    rcases at_ a ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨k, a1, a3, a4, a2⟩ <;>
      rcases at_ b hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨l, b1, b3, b4, b2⟩
    · have := f.apart a b (by omega) (by omega) ne; omega
    · omega
    · have := near a (by omega); have := f.apart a l (by omega) b4; omega
    · omega
    · omega
    · omega
    · have := near b (by omega); have := f.apart b k (by omega) a4; omega
    · omega
    · have := f.apart k l a4 b4 (by omega); have := near k a4; have := near l b4; omega
  · intro a b ha hb ne p
    rcases crease a ha with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨k, hk, a1, a3, a2⟩ <;>
      rcases crease b hb with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨l, hl, b1, b3, b2⟩ <;>
      rw [a3, b3]
    · omega
    · omega
    · have := near l (by omega); have := near (l + 1) hl; omega
    · omega
    · omega
    · have := near l (by omega); have := near (l + 1) hl; omega
    · have := near k (by omega); have := near (k + 1) hk; omega
    · have := near k (by omega); have := near (k + 1) hk; omega
    · have n := f.nest k l hk hl (by omega) (by omega)
      have := f.apart k l (by omega) (by omega) (by omega)
      have := f.apart k (l + 1) (by omega) (by omega) (by omega)
      have := f.apart (k + 1) l (by omega) (by omega) (by omega)
      have := f.apart (k + 1) (l + 1) (by omega) (by omega) (by omega)
      rcases a2 with ⟨_, a2⟩ | a2 <;> rcases b2 with ⟨_, b2⟩ | b2 <;> rw [a2, b2] <;> omega
  · intro a ha p
    have z : grow h i u 0 = 3 * h 0 := by simp [grow]
    have := near 0 (by omega)
    rcases crease a ha with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨k, hk, a1, a3, a2⟩ <;> rw [a3, z]
    · omega
    · omega
    · have n := f.first k hk (by omega)
      have := f.apart k 0 (by omega) (by omega) (by omega)
      have := f.apart (k + 1) 0 (by omega) (by omega) (by omega)
      rcases a2 with ⟨_, a2⟩ | a2 <;> rw [a2] <;> omega
  · intro a ha p
    have z := at_ (c + 2) (Nat.le_refl _)
    have := near c (by omega)
    have z : (c = i ∧ grow h i u (c + 2) = 3 * h i + 2 * u) ∨
        (c ≠ i ∧ grow h i u (c + 2) = 3 * h c) := by
      rcases z with z | z | ⟨k, k1, _, _, k2⟩
      · omega
      · omega
      · have : k = c := by omega
        subst this
        omega
    rcases crease a ha with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨k, hk, a1, a3, a2⟩ <;> rw [a3]
    · omega
    · omega
    · have n := f.last k hk (by omega)
      have := f.apart k c (by omega) (by omega) (by omega)
      have ap := f.apart (k + 1) c (by omega) (by omega)
      have := near k (by omega)
      have := near (k + 1) hk
      by_cases e : k + 1 = c
      · rw [e] at *
        rcases a2 with ⟨_, a2⟩ | a2 <;> rw [a2] <;> omega
      · have := ap e
        rcases a2 with ⟨_, a2⟩ | a2 <;> rw [a2] <;> omega

/-- Says whether crease `i` is a valley, seen from the upper face of square 0. The paper is turned
over at every crease, so going up means valley and mountain in turn. -/
def valley (d : Nat → Bool) (i : Nat) : Bool := d i == decide (i % 2 = 0)

theorem bend_count {h : Nat → Int} {d : Nat → Bool} : ∀ c,
    (∀ i, i < c → (d i = true ↔ h i < h (i + 1))) →
    bend h c = (downs (valley d) c : Int) - ups (valley d) c
  | 0, _ => rfl
  | c + 1, hd => by
    have ih := bend_count c fun i hi => hd i (by omega)
    have t := hd c (by omega)
    simp only [bend, ih, ups, downs, valley, sd, sg]
    by_cases p : c % 2 = 0 <;> cases e : d c <;> simp [e] at t <;> simp [p] <;>
      first
        | (rw [if_pos t]; omega)
        | (rw [if_neg (by omega)]; omega)

theorem count_all (l : Nat → Bool) (c : Nat) : ups l c + downs l c = c := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [ups, downs]; cases l c <;> simp <;> omega

/-- The directions that are left when creases `i` and `i + 1` are taken out. -/
def drop2 (d : Nat → Bool) (i m : Nat) : Bool := if m < i then d m else d (m + 2)

theorem drop_count {d : Nat → Bool} {i : Nat} (ne : valley d i ≠ valley d (i + 1)) :
    ∀ k, ups (valley d) (i + k + 2) = ups (valley (drop2 d i)) (i + k) + 1 ∧
      downs (valley d) (i + k + 2) = downs (valley (drop2 d i)) (i + k) + 1
  | 0 => by
    have same : ∀ m, m ≤ i → ups (valley (drop2 d i)) m = ups (valley d) m ∧
        downs (valley (drop2 d i)) m = downs (valley d) m := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨rfl, rfl⟩
      | succ m ih =>
        intro hm
        have ih := ih (by omega)
        have : valley (drop2 d i) m = valley d m := by
          simp only [valley, drop2]
          rw [if_pos (by omega)]
        simp only [ups, downs, this, ih.1, ih.2, and_self]
    have := same i (Nat.le_refl i)
    simp only [Nat.add_zero, ups, downs, this.1, this.2]
    revert ne
    cases valley d i <;> cases valley d (i + 1) <;> simp
  | k + 1 => by
    have ih := drop_count ne k
    have : valley (drop2 d i) (i + k) = valley d (i + k + 2) := by
      simp only [valley, drop2]
      rw [if_neg (by omega), show (i + k + 2) % 2 = (i + k) % 2 by omega]
    rw [show i + (k + 1) + 2 = (i + k + 2) + 1 by omega, show i + (k + 1) = (i + k) + 1 by omega]
    have u1 : ∀ (l : Nat → Bool) n, ups l (n + 1) = ups l n + if l n then 1 else 0 := fun _ _ => rfl
    have u2 : ∀ (l : Nat → Bool) n, downs l (n + 1) = downs l n + if l n then 0 else 1 :=
      fun _ _ => rfl
    rw [u1, u1, u2, u2, ih.1, ih.2, this]
    omega

/-- Balanced directions always fold. -/
theorem balanced_flat : ∀ (n c : Nat), c ≤ n → ∀ d : Nat → Bool,
    ups (valley d) c ≤ downs (valley d) c + 1 → downs (valley d) c ≤ ups (valley d) c + 1 →
    ∃ h, Flat c h ∧ ∀ i, i < c → (d i = true ↔ h i < h (i + 1))
  | n, 0, _, d, _, _ => ⟨fun _ => 0, ⟨fun _ _ _ _ _ => by omega, fun _ _ _ => by omega,
      fun _ _ => by omega, fun _ _ => by omega⟩, fun _ _ => by omega⟩
  | n, 1, _, d, _, _ => by
    refine ⟨fun i => if d 0 then (i : Int) else -(i : Int), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j _ _ _
      dsimp only
      split <;> omega
    · intro i j _ _ _; omega
    · intro i _ _; omega
    · intro i _ _; omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      cases d 0 <;> simp
  | 0, c + 2, hn, _, _, _ => by omega
  | n + 1, c + 2, hn, d, h1, h2 => by
    -- two creases next to each other fold in different ways
    have pair : ∃ i, i + 1 < c + 2 ∧ valley d i ≠ valley d (i + 1) := by
      refine Classical.byContradiction fun no => ?_
      have same : ∀ i, i < c + 2 → valley d i = valley d 0 := by
        intro i
        induction i with
        | zero => exact fun _ => rfl
        | succ i ih =>
          intro hi
          rw [← ih (by omega)]
          exact Classical.byContradiction fun ne => no ⟨i, hi, fun e => ne e.symm⟩
      have all := count_all (valley d) (c + 2)
      have none : ∀ m, m ≤ c + 2 → ups (valley d) m = (if valley d 0 then m else 0) := by
        intro m
        induction m with
        | zero => intro _; simp [ups]
        | succ m ih =>
          intro hm
          simp only [ups, ih (by omega), same m (by omega)]
          split <;> rfl
      have := none (c + 2) (Nat.le_refl _)
      split at this <;> omega
    obtain ⟨i, hi, ne⟩ := pair
    have cnt := drop_count ne (c - i)
    rw [show i + (c - i) = c by omega] at cnt
    obtain ⟨h, f, hd⟩ := balanced_flat n c (by omega) (drop2 d i) (by omega) (by omega)
    -- the two creases go the same way up or down
    have both : d (i + 1) = d i := by
      revert ne
      simp only [valley]
      rcases Nat.mod_two_eq_zero_or_one i with p | p
      · rw [p, show (i + 1) % 2 = 1 by omega]
        cases d i <;> cases d (i + 1) <;> simp
      · rw [p, show (i + 1) % 2 = 0 by omega]
        cases d i <;> cases d (i + 1) <;> simp
    have hu : (if d i then (1 : Int) else -1) = 1 ∨ (if d i then (1 : Int) else -1) = -1 := by
      cases d i <;> simp
    refine ⟨grow h i (if d i then 1 else -1), grow_flat f (by omega) hu, fun m hm => ?_⟩
    by_cases m1 : m = i
    · subst m1
      unfold grow
      rw [if_pos (Nat.le_refl _), if_neg (by omega), if_pos rfl]
      cases d m <;> simp <;> omega
    · by_cases m2 : m = i + 1
      · subst m2
        rw [both]
        unfold grow
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]
        simp only [show i + 1 + 1 - 2 = i by omega]
        cases d i <;> simp <;> omega
      · by_cases lt : m < i
        · have := hd m (by omega)
          simp only [drop2, if_pos lt] at this
          rw [this]
          unfold grow
          rw [if_pos (by omega), if_pos (by omega)]
          omega
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
          have := hd k (by omega)
          simp only [drop2, if_neg (show ¬ k < i by omega)] at this
          rw [this]
          have ap := f.apart k (k + 1) (by omega) (by omega) (by omega)
          unfold grow
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (show ¬ k + 2 + 1 = i + 2 by omega), show k + 2 - 2 = k by omega,
            show k + 2 + 1 - 2 = k + 1 by omega]
          split
          · cases d i <;> simp <;> omega
          · omega

/-- **A strip with two long ends counts.** Between the long ends lie equal short squares. Some fold
directions are possible exactly when the numbers of mountains and valleys are as equal as they can
be. They are equal for an even number of creases and differ by one for an odd number. -/
theorem balanced (c : Nat) (d : Nat → Bool) :
    (∃ s : (strip c true).State,
      ∀ i (h : i < c), d i = true ↔ s.Below (sq i (by omega)) (sq (i + 1) h)) ↔
    ups (valley d) c ≤ downs (valley d) c + 1 ∧ downs (valley d) c ≤ ups (valley d) c + 1 := by
  constructor
  · intro ⟨s, hd⟩
    obtain ⟨h, f, same⟩ := flat_of_state s
    have b := bend_count (h := h) (d := d) c fun i hi => by
      rw [hd i hi, strip_below, same i (by omega), same (i + 1) hi]
    cases c with
    | zero => exact ⟨by simp [ups, downs], by simp [ups, downs]⟩
    | succ c =>
      rw [bend_eq f] at b
      unfold sg at b
      split at b
      · split at b <;> omega
      · omega
  · intro ⟨h1, h2⟩
    obtain ⟨h, f, hd⟩ := balanced_flat c c (Nat.le_refl c) d h1 h2
    obtain ⟨s, same⟩ := state_of_flat f
    refine ⟨s, fun i hi => ?_⟩
    rw [hd i hi, strip_below, same i (by omega), same (i + 1) hi]

/-! ### What the strip saves -/

theorem ups_le {y : Nat → Bool} : ∀ (n : Nat) (l : List Nat),
    (∀ i, i < n → y i = true → i ∈ l) → ups y n ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, l, h => by
    simp only [ups]
    cases e : y n
    · have := ups_le n l fun i hi => h i (by omega)
      simpa using this
    · have m := h n (by omega) e
      have := ups_le n (l.erase n) fun i hi hy =>
        (List.mem_erase_of_ne (by omega)).2 (h i (by omega) hy)
      rw [List.length_erase_of_mem m] at this
      have := List.length_pos_of_mem m
      simp
      omega

theorem ups_off {y z : Nat → Bool} {i : Nat} (yi : y i = true) (zi : z i = false)
    (same : ∀ j, j ≠ i → z j = y j) :
    ∀ n, ups y n = ups z n + if i < n then 1 else 0
  | 0 => by simp [ups]
  | n + 1 => by
    have ih := ups_off yi zi same n
    simp only [ups, ih]
    by_cases e : n = i
    · subst e
      simp [yi, zi]
    · rw [same n e]
      have : i < n + 1 ↔ i < n := by omega
      simp only [this]
      omega

/-- Too many pieces are on. Some that are not named can be turned off. -/
theorem lower {m : Nat} (l : List Nat) (short : l.length ≤ m) : ∀ (k : Nat) (y : Nat → Bool),
    ups y (2 * m) = m + k → ∃ z, ups z (2 * m) = m ∧ ∀ i ∈ l, z i = y i
  | 0, y, h => ⟨y, h, fun _ _ => rfl⟩
  | k + 1, y, h => by
    have : ∃ i, i < 2 * m ∧ y i = true ∧ i ∉ l := by
      refine Classical.byContradiction fun no => ?_
      have := ups_le (y := y) (2 * m) l fun i hi hy =>
        Classical.byContradiction fun nm => no ⟨i, hi, hy, nm⟩
      omega
    obtain ⟨i, hi, hy, nm⟩ := this
    let w : Nat → Bool := fun j => if j = i then false else y j
    have cnt := ups_off (z := w) hy (by simp [w]) (fun j hj => by simp [w, hj]) (2 * m)
    rw [if_pos hi] at cnt
    obtain ⟨z, hz, same⟩ := lower l short k w (by omega)
    refine ⟨z, hz, fun j hj => ?_⟩
    have : j ≠ i := fun e => nm (e ▸ hj)
    rw [same j hj]
    simp [w, this]

/-- **Short rules can't count.** Take `2 m` pieces and only rules about at most `m` of them. If
every setting with exactly half of the pieces on obeys the rules, then every setting does. So the
rule of a strip with `2 m` creases is not any list of shorter rules, unless pieces are hidden. -/
theorem few_say_nothing {m : Nat} (G : Rule Nat → Prop) (short : ∀ c, G c → c.length ≤ m)
    (half : ∀ y, ups y (2 * m) = m → ∀ c, G c → Holds c y) : ∀ y c, G c → Holds c y := by
  intro y c hc
  have len : (c.map Prod.fst).length ≤ m := by rw [List.length_map]; exact short c hc
  have use : ∀ z, ups z (2 * m) = m → (∀ i ∈ c.map Prod.fst, z i = y i) → Holds c y := by
    intro z hz same
    obtain ⟨l, ml, e⟩ := half z hz c hc
    exact ⟨l, ml, by rw [← same l.1 (List.mem_map.2 ⟨l, ml, rfl⟩)]; exact e⟩
  by_cases many : m ≤ ups y (2 * m)
  · obtain ⟨z, hz, same⟩ := lower _ len (ups y (2 * m) - m) y (by omega)
    exact use z hz same
  · have turned : ∀ (y : Nat → Bool) n, ups (flip y) n = downs y n := by
      intro y n
      induction n with
      | zero => rfl
      | succ n ih => simp only [ups, downs, ih, flip]; cases y n <;> rfl
    have all := count_all y (2 * m)
    obtain ⟨z, hz, same⟩ := lower _ len (downs y (2 * m) - m) (flip y) (by rw [turned]; omega)
    refine use (flip z) ?_ fun i hi => ?_
    · have := count_all z (2 * m)
      rw [turned]
      omega
    · simp only [flip, same i hi, Bool.not_not]

/-- With rules on `m + 1` of the `2 m` pieces it can be said. Not all of them are on and not all of
them are off. -/
theorem half_iff {m : Nat} (y : Nat → Bool) : ups y (2 * m) = m ↔
    (∀ l : List Nat, l.Nodup → (∀ i ∈ l, i < 2 * m) → l.length = m + 1 →
      (∃ i ∈ l, y i = false) ∧ ∃ i ∈ l, y i = true) := by
  have le : ∀ (y : Nat → Bool) (n : Nat), ∃ l : List Nat, l.Nodup ∧ (∀ i ∈ l, i < n ∧ y i = true) ∧
      l.length = ups y n := by
    intro y n
    induction n with
    | zero => exact ⟨[], .nil, fun _ h => absurd h (List.not_mem_nil _), rfl⟩
    | succ n ih =>
      obtain ⟨l, nd, hl, len⟩ := ih
      cases e : y n
      · exact ⟨l, nd, fun i hi => ⟨by have := (hl i hi).1; omega, (hl i hi).2⟩, by simp [ups, e, len]⟩
      · refine ⟨n :: l, List.nodup_cons.2 ⟨fun h => by have := (hl n h).1; omega, nd⟩,
          fun i hi => ?_, by simp [ups, e, len]⟩
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨by omega, e⟩
        · exact ⟨by have := (hl i hi).1; omega, (hl i hi).2⟩
  have ge : ∀ (n : Nat) (y : Nat → Bool) (l : List Nat), l.Nodup →
      (∀ i ∈ l, i < n ∧ y i = true) → l.length ≤ ups y n := by
    intro n
    induction n with
    | zero =>
      intro y l _ h
      cases l with
      | nil => exact Nat.zero_le _
      | cons a l => have := (h a (List.mem_cons_self _ _)).1; omega
    | succ n ih =>
      intro y l nd h
      by_cases m : n ∈ l
      · have := ih y (l.erase n) (nd.erase n) fun i hi => by
          have hi' := List.mem_of_mem_erase hi
          have ne : i ≠ n := fun e => by rw [e] at hi; exact nd.not_mem_erase hi
          exact ⟨by have := (h i hi').1; omega, (h i hi').2⟩
        rw [List.length_erase_of_mem m] at this
        simp only [ups, (h n m).2, if_true]
        omega
      · have := ih y l nd fun i hi => ⟨by
          have := (h i hi).1
          have ne : i ≠ n := fun e => m (e ▸ hi)
          omega, (h i hi).2⟩
        simp only [ups]
        omega
  have turned : ∀ n, ups (flip y) n = downs y n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [ups, downs, ih, flip]; cases y n <;> rfl
  have all := count_all y (2 * m)
  constructor
  · intro h l nd hl len
    constructor
    · refine Classical.byContradiction fun no => ?_
      have := ge (2 * m) y l nd fun i hi => ⟨hl i hi, by
        cases e : y i
        · exact absurd ⟨i, hi, e⟩ no
        · rfl⟩
      omega
    · refine Classical.byContradiction fun no => ?_
      have := ge (2 * m) (flip y) l nd fun i hi => ⟨hl i hi, by
        cases e : y i
        · simp [flip, e]
        · exact absurd ⟨i, hi, e⟩ no⟩
      rw [turned] at this
      omega
  · intro h
    have cut : ∀ z : Nat → Bool, m < ups z (2 * m) → ∃ l : List Nat, l.Nodup ∧
        (∀ i ∈ l, i < 2 * m ∧ z i = true) ∧ l.length = m + 1 := by
      intro z hz
      obtain ⟨l, nd, hl, len⟩ := le z (2 * m)
      exact ⟨l.take (m + 1), nd.sublist (List.take_sublist _ _),
        fun i hi => hl i (List.mem_of_mem_take hi), by rw [List.length_take]; omega⟩
    refine Classical.byContradiction fun ne => ?_
    by_cases more : m < ups y (2 * m)
    · obtain ⟨l, nd, hl, len⟩ := cut y more
      obtain ⟨⟨i, hi, e⟩, _⟩ := h l nd (fun i hi => (hl i hi).1) len
      rw [(hl i hi).2] at e
      exact Bool.noConfusion e
    · obtain ⟨l, nd, hl, len⟩ := cut (flip y) (by rw [turned]; omega)
      obtain ⟨_, i, hi, e⟩ := h l nd (fun i hi => (hl i hi).1) len
      have := (hl i hi).2
      simp [flip, e] at this

/-! ### Folding adds nothing to sliding parts -/

/-- The orders of all pairs of faces. -/
noncomputable def Sheets.State.order {S : Sheets} (s : S.State) : S.Face × S.Face → Bool := fun q =>
  @decide (s.Below q.1 q.2) (Classical.propDecidable _)

theorem every_function {A : Type} : ∀ l : List A, ∃ L : List (A → Bool), ∀ f : A → Bool,
    ∃ g ∈ L, ∀ a ∈ l, g a = f a
  | [] => ⟨[fun _ => true], fun _ => ⟨_, List.mem_singleton.2 rfl, fun _ h =>
      absurd h (List.not_mem_nil _)⟩⟩
  | b :: l => by
    obtain ⟨L, hL⟩ := every_function l
    let set : Bool → (A → Bool) → A → Bool := fun v g a =>
      if @decide (a = b) (Classical.propDecidable _) then v else g a
    refine ⟨L.map (set true) ++ L.map (set false), fun f => ?_⟩
    obtain ⟨g, mg, hg⟩ := hL f
    refine ⟨set (f b) g, ?_, fun a ha => ?_⟩
    · cases f b
      · exact List.mem_append_right _ (List.mem_map.2 ⟨g, mg, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.2 ⟨g, mg, rfl⟩)
    · by_cases e : a = b
      · simp [set, e]
      · rcases List.mem_cons.1 ha with h | h
        · exact absurd h e
        · simp [set, e, hg a h]

/-- **Folding plays like a finite mechanism.** Take finitely many faces, and let any moves between
flat folded states be possible, as long as they and what the player sees depend on the layer orders
only. Then this mechanism plays like one with finitely many states. -/
theorem folding_small {P : Type} (S : Sheets) (fin : Nonempty (Listed S.Face))
    (move : (S.Face × S.Face → Bool) → (S.Face × S.Face → Bool) → Prop)
    (look : (S.Face × S.Face → Bool) → P) :
    Motion.Mech.Small ⟨S.State, fun s t => move s.order t.order, fun s => look s.order⟩ := by
  obtain ⟨⟨F, hF⟩⟩ := fin
  let pairs := F.bind fun a => F.map fun b => (a, b)
  have hp : ∀ q : S.Face × S.Face, q ∈ pairs := fun q =>
    List.mem_bind.2 ⟨q.1, hF _, List.mem_map.2 ⟨q.2, hF _, rfl⟩⟩
  obtain ⟨L, hL⟩ := every_function pairs
  have full : ∀ f, f ∈ L := fun f => by
    obtain ⟨g, mg, e⟩ := hL f
    have : g = f := funext fun q => e q (hp q)
    exact this ▸ mg
  let T := { x : S.Face × S.Face → Bool // ∃ s : S.State, s.order = x }
  let pick : (S.Face × S.Face → Bool) → List T := fun x =>
    @dite _ (∃ s : S.State, s.order = x) (Classical.propDecidable _) (fun h => [⟨x, h⟩]) fun _ => []
  refine ⟨⟨T, fun x y => move x.1 y.1, fun x => look x.1⟩, ⟨⟨L.bind pick, fun x => ?_⟩⟩,
    fun s x => s.order = x.1, Motion.Match.of_steps (fun r => by show look _ = look _; rw [r]) ?_ ?_,
    fun s => ⟨⟨s.order, s, rfl⟩, rfl⟩, fun x => x.2⟩
  · refine List.mem_bind.2 ⟨x.1, full _, ?_⟩
    simp only [pick]
    rw [dif_pos x.2]
    exact List.mem_singleton.2 rfl
  · intro s x s' r step
    let y : T := ⟨s'.order, s', rfl⟩
    have st : move x.1 y.1 := by rw [← r]; exact step
    obtain ⟨k, p, c⟩ := Motion.Mech.Play.one
      (M := ⟨T, fun x y => move x.1 y.1, fun x => look x.1⟩) st
    refine ⟨k, y, p, rfl, fun e => ?_, fun e => ?_⟩
    · have e : look y.1 = look x.1 := by rw [← r]; exact e
      rcases c with c | c
      · exact c.1
      · exact absurd e c.2
    · have e : look y.1 ≠ look x.1 := by rw [← r]; exact e
      rcases c with c | c
      · exact absurd c.2 e
      · exact c.1
  · intro s x y r step
    obtain ⟨s', hs⟩ := y.2
    have st : move s.order s'.order := by rw [r, hs]; exact step
    obtain ⟨k, p, c⟩ := Motion.Mech.Play.one
      (M := ⟨S.State, fun s t => move s.order t.order, fun s => look s.order⟩) st
    refine ⟨k, s', p, hs, fun e => ?_, fun e => ?_⟩
    · have e : look s'.order = look s.order := by rw [r, hs]; exact e
      rcases c with c | c
      · exact c.1
      · exact absurd e c.2
    · have e : look s'.order ≠ look s.order := by rw [r, hs]; exact e
      rcases c with c | c
      · exact absurd c.2 e
      · exact c.1

end PaperLayers

#print axioms PaperLayers.folded_iff
#print axioms PaperLayers.two_not_enough
#print axioms PaperLayers.shown_iff
#print axioms PaperLayers.held_shows
#print axioms PaperLayers.alone_iff
#print axioms PaperLayers.end_squares
#print axioms PaperLayers.every_direction
#print axioms PaperLayers.band_frozen
#print axioms PaperLayers.balanced
#print axioms PaperLayers.few_say_nothing
#print axioms PaperLayers.folding_small
