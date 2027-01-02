-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-! ### Trees of triangles -/

/-- Three positions that are joined by moves in pairs. -/
abbrev Tri (P : Type) := P × P × P

/-- `e` is a corner of the triangle. -/
def On {P : Type} (e : P) (T : Tri P) : Prop := e = T.1 ∨ e = T.2.1 ∨ e = T.2.2

/-- The positions of a picture with the first position `a` and the triangles `l`. -/
def Place {P : Type} (a : P) (l : List (Tri P)) (e : P) : Prop := e = a ∨ ∃ T, T ∈ l ∧ On e T

/-- Two different corners of one triangle. -/
def Joined {P : Type} (l : List (Tri P)) (e f : P) : Prop := e ≠ f ∧ ∃ T, T ∈ l ∧ On e T ∧ On f T

/-- At most one triangle has the corner `e`. -/
def Free {P : Type} (l : List (Tri P)) (e : P) : Prop :=
  ∀ T T', T ∈ l → T' ∈ l → On e T → On e T' → T = T'

/-- **How a tree of triangles grows.** It starts with one position. Again and again a triangle with
two new positions is hung on an old position, which until then lies on at most one triangle. -/
inductive Grown {P : Type} (a : P) : List (Tri P) → Prop
  | start : Grown a []
  | grow {l e x y} : Grown a l → Place a l e → Free l e → ¬ Place a l x → ¬ Place a l y → x ≠ y →
      Grown a ((e, x, y) :: l)

/-- The puzzle is a tree of `t` triangles. Two positions are joined by a move exactly when they are
corners of one triangle. -/
def TriangleTree {P : Type} (t : Nat) (Z : Puzzle P) : Prop :=
  ∃ a l, Grown a l ∧ l.length = t ∧ (∀ e, Place a l e) ∧ ∀ e f, Z.move e f ↔ Joined l e f

/-! ### The triangles of a ring -/

/-- The pair of faces that is seen when the stack is a whole stack of the ring. Layers inside a
stack lie upside down in turn, and `s` keeps track of that. -/
def Pat.place (s : Bool) (p : Pat) : Nat × Nat := if s then (p.up, p.down) else (p.down, p.up)

/-- One triangle for every pair of stacks that hang together at the rim. -/
def Pat.tris : Bool → Pat → List (Tri (Nat × Nat))
  | _, .sheet _ _ => []
  | s, .pile t b => b.tris (!s) ++ (t.tris (!s) ++
      [(Pat.place s (.pile t b), t.place (!s), b.place (!s))])

/-- All triangles of the ring. -/
def Ring.tris (r : Ring) : List (Tri (Nat × Nat)) := r.two.tris true ++ r.one.tris true

theorem tris_length : ∀ (p : Pat) (s : Bool), (p.tris s).length + 1 = p.sheets
  | .sheet _ _, _ => rfl
  | .pile t b, s => by
    have := tris_length t (!s); have := tris_length b (!s)
    simp only [Pat.tris, Pat.sheets, List.length_append, List.length_cons, List.length_nil]
    omega

theorem ring_tris_length (r : Ring) : r.tris.length + 2 = r.faces := by
  have := tris_length r.one true; have := tris_length r.two true
  simp only [Ring.tris, Ring.faces, List.length_append]
  omega

theorem place_turn (p : Pat) (s : Bool) : p.turn.place (!s) = p.place s := by
  cases s <;> simp [Pat.place, up_turn, down_turn]

/-- A stack that is turned over has the same triangles. -/
theorem tris_turn : ∀ (p : Pat) (s : Bool) (T), T ∈ p.tris s →
    ∃ T', T' ∈ p.turn.tris (!s) ∧ ∀ e, On e T ↔ On e T'
  | .sheet _ _, _, _, h => absurd h (List.not_mem_nil _)
  | .pile t b, s, T, h => by
    simp only [Pat.tris, List.mem_append, List.mem_singleton, Pat.turn] at h ⊢
    rcases h with h | h | h
    · obtain ⟨T', m, e⟩ := tris_turn b _ T h
      exact ⟨T', .inr (.inl m), e⟩
    · obtain ⟨T', m, e⟩ := tris_turn t _ T h
      exact ⟨T', .inl m, e⟩
    · refine ⟨_, .inr (.inr rfl), fun e => ?_⟩
      rw [h, place_turn b (!s), place_turn t (!s)]
      have : Pat.place (!s) (.pile b.turn t.turn) = Pat.place s (.pile t b) :=
        place_turn (.pile t b) s
      rw [this]
      simp only [On]
      constructor <;> rintro (h | h | h) <;> simp [h]

/-- A step keeps every triangle. -/
theorem tris_kept {r s : Ring} (h : Step r s) (good : r.Painted) (T) (m : T ∈ r.tris) :
    ∃ T', T' ∈ s.tris ∧ ∀ e, On e T ↔ On e T' := by
  cases h with
  | around p q =>
    simp only [Ring.tris, List.mem_append] at m ⊢
    exact ⟨T, m.symm, fun _ => Iff.rfl⟩
  | down t b q =>
    obtain ⟨⟨m', _, _⟩, _, c, d, _⟩ := good
    simp only [Pat.up, Pat.down] at c d m'
    simp only [Ring.tris, Pat.tris, List.mem_append, List.mem_singleton] at m ⊢
    rcases m with m | m | m | m
    · obtain ⟨T', m, e⟩ := tris_turn q _ T m
      exact ⟨T', .inl (.inl m), e⟩
    · exact ⟨T, .inl (.inr (.inl m)), fun _ => Iff.rfl⟩
    · obtain ⟨T', m, e⟩ := tris_turn t _ T m
      exact ⟨T', .inr m, e⟩
    · refine ⟨_, .inl (.inr (.inr rfl)), fun e => ?_⟩
      rw [m, show (!true) = false from rfl]
      simp only [On, Pat.place, Pat.up, Pat.down, up_turn, down_turn, c, d, m', if_true, if_false,
        Bool.false_eq_true]
      constructor <;> rintro (h | h | h) <;> simp [h]
  | up p t b =>
    obtain ⟨_, ⟨m', _, _⟩, c, d, _⟩ := good
    simp only [Pat.up, Pat.down] at c d m'
    simp only [Ring.tris, Pat.tris, List.mem_append, List.mem_singleton] at m ⊢
    rcases m with (m | m | m) | m
    · obtain ⟨T', m, e⟩ := tris_turn b _ T m
      exact ⟨T', .inl m, e⟩
    · exact ⟨T, .inr (.inl m), fun _ => Iff.rfl⟩
    · refine ⟨_, .inr (.inr (.inr rfl)), fun e => ?_⟩
      rw [m, show (!true) = false from rfl]
      simp only [On, Pat.place, Pat.up, Pat.down, up_turn, down_turn, c, d, m', if_true, if_false,
        Bool.false_eq_true]
      constructor <;> rintro (h | h | h) <;> simp [h]
    · obtain ⟨T', m, e⟩ := tris_turn p _ T m
      exact ⟨T', .inr (.inr (.inl m)), e⟩

/-- All pairs of faces that the ring can show. -/
def Ring.Shows (r : Ring) (e : Nat × Nat) : Prop := Place r.seen r.tris e

theorem root_on (t b : Pat) (s : Bool) : On (Pat.place s (.pile t b))
    (Pat.place s (.pile t b), t.place (!s), b.place (!s)) := .inl rfl

theorem shows_step {r s : Ring} (h : Step r s) (good : r.Painted) {e} (m : r.Shows e) :
    s.Shows e := by
  rcases m with m | ⟨T, m, o⟩
  · cases h with
    | around p q => exact .inl (by simp only [m, Ring.seen, good.up.symm, good.down.symm])
    | down t b q =>
      have : On e (Pat.place true (.pile t b), t.place false, b.place false) := .inl m
      obtain ⟨T, m, o⟩ := tris_kept (.down t b q) good _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))
      exact .inr ⟨T, m, (o _).1 this⟩
    | up p t b =>
      have : On e (Pat.place true (.pile t b), t.place false, b.place false) := by
        refine .inl (m.trans ?_)
        have a := good.up; have b := good.down
        simp only [Ring.seen, Pat.place, if_true] at a b ⊢
        rw [a, b]
      obtain ⟨T, m, o⟩ := tris_kept (.up p t b) good _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))
      exact .inr ⟨T, m, (o _).1 this⟩
  · obtain ⟨T', m, o'⟩ := tris_kept h good T m
    exact .inr ⟨T', m, (o' _).1 o⟩

theorem joined_step {r s : Ring} (h : Step r s) (good : r.Painted) {e f} (m : Joined r.tris e f) :
    Joined s.tris e f := by
  obtain ⟨ne, T, m, a, b⟩ := m
  obtain ⟨T', m, o⟩ := tris_kept h good T m
  exact ⟨ne, T', m, (o _).1 a, (o _).1 b⟩

/-- Everything about a ring that stays when it is flexed. -/
structure Kept (r s : Ring) : Prop where
  painted : s.Painted
  faces : s.faces = r.faces
  shows : ∀ e, s.Shows e ↔ r.Shows e
  joined : ∀ e f, Joined s.tris e f ↔ Joined r.tris e f

theorem kept {r s : Ring} (good : r.Painted) (h : Reach r s) : Kept r s := by
  induction h with
  | stay => exact ⟨good, rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | step _ m ih =>
    have good' := painted_kept m ih.painted
    exact ⟨good', (faces_kept m).trans ih.faces,
      fun e => ⟨fun h => (ih.shows e).1 (shows_step (step_back m) good' h),
        fun h => shows_step m ih.painted ((ih.shows e).2 h)⟩,
      fun e f => ⟨fun h => (ih.joined e f).1 (joined_step (step_back m) good' h),
        fun h => joined_step m ih.painted ((ih.joined e f).2 h)⟩⟩

/-! ### Different stacks show different faces -/

/-- All colors of a stack. -/
def Pat.colors (p : Pat) : List Nat := p.up :: p.down :: p.inner

theorem colors_pile {t b : Pat} (e : t.down = b.up) (x : Nat) :
    x ∈ Pat.colors (.pile t b) ↔ x ∈ t.colors ∨ x ∈ b.colors := by
  simp only [Pat.colors, Pat.up, Pat.down, Pat.inner, List.mem_cons, List.mem_append, e]
  constructor
  · rintro (h | h | h | h | h) <;> simp [h]
  · rintro ((h | h | h) | (h | h | h)) <;> simp [h]

theorem place_colors (p : Pat) (s : Bool) :
    (p.place s).1 ∈ p.colors ∧ (p.place s).2 ∈ p.colors := by
  cases s <;> simp [Pat.place, Pat.colors]

/-- A corner of a triangle inside a stack shows colors of this stack. Unless it is the place of the
whole stack, it shows a color from between the layers. -/
theorem on_tris : ∀ (p : Pat) (s : Bool), p.Painted → ∀ {T e}, T ∈ p.tris s → On e T →
    (e.1 ∈ p.colors ∧ e.2 ∈ p.colors) ∧ (e = p.place s ∨ e.1 ∈ p.inner ∨ e.2 ∈ p.inner)
  | .sheet _ _, _, _, _, _, h, _ => absurd h (List.not_mem_nil _)
  | .pile t b, s, ⟨c, x, y⟩, T, e, h, o => by
    have here : ∀ {q : Pat}, (q = t ∨ q = b) → ((e.1 ∈ q.colors ∧ e.2 ∈ q.colors) ∧
        (e = q.place (!s) ∨ e.1 ∈ q.inner ∨ e.2 ∈ q.inner)) →
        (e.1 ∈ Pat.colors (.pile t b) ∧ e.2 ∈ Pat.colors (.pile t b)) ∧
        (e = Pat.place s (.pile t b) ∨ e.1 ∈ Pat.inner (.pile t b) ∨
          e.2 ∈ Pat.inner (.pile t b)) := by
      intro q hq ⟨⟨a, a'⟩, w⟩
      rw [colors_pile c, colors_pile c]
      simp only [Pat.inner, List.mem_append, List.mem_cons]
      rcases hq with rfl | rfl
      · refine ⟨⟨.inl a, .inl a'⟩, .inr ?_⟩
        rcases w with w | w | w
        · cases s <;> simp [w, Pat.place]
        · exact .inl (.inl w)
        · exact .inr (.inl w)
      · refine ⟨⟨.inr a, .inr a'⟩, .inr ?_⟩
        rcases w with w | w | w
        · cases s <;> simp [w, Pat.place, c]
        · exact .inl (.inr (.inr w))
        · exact .inr (.inr (.inr w))
    simp only [Pat.tris, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    · exact here (.inr rfl) (on_tris b _ y h o)
    · exact here (.inl rfl) (on_tris t _ x h o)
    · rw [h] at o
      rcases o with o | o | o
      · exact ⟨by rw [o]; exact place_colors _ s, .inl o⟩
      · exact here (.inl rfl) ⟨by rw [o]; exact place_colors _ _, .inl o⟩
      · exact here (.inr rfl) ⟨by rw [o]; exact place_colors _ _, .inl o⟩

/-- The place of the whole stack lies only on its outermost triangle. -/
theorem root_only {t b : Pat} {s : Bool} (good : Pat.Painted (.pile t b))
    (diff : (Pat.colors (.pile t b)).Nodup) {T} (h : T ∈ Pat.tris s (.pile t b))
    (o : On (Pat.place s (.pile t b)) T) :
    T = (Pat.place s (.pile t b), t.place (!s), b.place (!s)) := by
  obtain ⟨c, x, y⟩ := good
  simp only [Pat.colors, Pat.up, Pat.down, Pat.inner, List.nodup_cons, List.mem_cons,
    List.mem_append, not_or] at diff
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, _⟩ := diff
  simp only [Pat.tris, List.mem_append, List.mem_singleton] at h
  rcases h with h | h | h
  · obtain ⟨_, w⟩ := on_tris b _ y h o
    cases s <;> simp [Pat.place, Pat.up, Pat.down, n1, Ne.symm n1, n4, n7, ← c, n3, n6, Ne.symm n3,
      Ne.symm n6] at w
  · obtain ⟨_, w⟩ := on_tris t _ x h o
    cases s <;> simp [Pat.place, Pat.up, Pat.down, n1, Ne.symm n1, n2, n5, n3, n6, Ne.symm n3,
      Ne.symm n6] at w
  · exact h
