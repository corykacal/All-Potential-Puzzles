-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion

namespace PaperLayers

open Motion (Listed)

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

end PaperLayers
