-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-! ### Every ring gives a tree of triangles -/

theorem place_cons {P : Type} {a : P} {l : List (Tri P)} {T e} (h : Place a (T :: l) e) :
    Place a l e ∨ On e T := by
  rcases h with h | ⟨T', m, o⟩
  · exact .inl (.inl h)
  · rcases List.mem_cons.1 m with rfl | m
    · exact .inr o
    · exact .inl (.inr ⟨T', m, o⟩)

theorem place_more {P : Type} {a : P} {l l' : List (Tri P)} {e} (h : Place a l e) :
    Place a (l' ++ l) e := by
  rcases h with h | ⟨T, m, o⟩
  · exact .inl h
  · exact .inr ⟨T, List.mem_append_right _ m, o⟩

theorem place_append {P : Type} {a : P} {l l' : List (Tri P)} {e} (h : Place a (l' ++ l) e) :
    Place a l e ∨ ∃ T, T ∈ l' ∧ On e T := by
  rcases h with h | ⟨T, m, o⟩
  · exact .inl (.inl h)
  · rcases List.mem_append.1 m with m | m
    · exact .inr ⟨T, m, o⟩
    · exact .inl (.inr ⟨T, m, o⟩)

theorem nodup_parts {l l' : List Nat} (h : (l ++ l').Nodup) :
    l.Nodup ∧ l'.Nodup ∧ ∀ {x}, x ∈ l → x ∈ l' → False := by
  obtain ⟨a, b, c⟩ := List.pairwise_append.1 h
  exact ⟨a, b, fun h h' => c _ h _ h' rfl⟩

/-- The triangles of a stack can be hung on its place one after the other. -/
theorem grow_pat {a : Nat × Nat} : ∀ (p : Pat) (s : Bool) (l : List (Tri (Nat × Nat))),
    p.Painted → p.colors.Nodup → Grown a l → Place a l (p.place s) → Free l (p.place s) →
    (∀ e, Place a l e → e.1 ∉ p.inner ∧ e.2 ∉ p.inner) → Grown a (p.tris s ++ l)
  | .sheet _ _, _, _, _, _, g, _, _, _ => g
  | .pile t b, s, l, ⟨c, gt, gb⟩, diff, g, at', free, fresh => by
    have d := diff
    simp only [Pat.colors, Pat.up, Pat.down, Pat.inner, List.nodup_cons, List.mem_cons,
      List.mem_append, not_or] at d
    obtain ⟨⟨_, n2, n3, n4⟩, ⟨n5, n6, n7⟩, rest⟩ := d
    obtain ⟨dt, db, tb⟩ := nodup_parts rest
    obtain ⟨ct, db⟩ := List.nodup_cons.1 db
    have tc : t.down ∉ t.inner := fun h => tb h (List.mem_cons_self _ _)
    have mid : t.down ∈ Pat.inner (.pile t b) := by simp [Pat.inner]
    have freshX : ¬ Place a l (t.place (!s)) := fun h => by
      have := fresh _ h
      cases s <;> simp [Pat.place, mid] at this
    have freshY : ¬ Place a l (b.place (!s)) := fun h => by
      have := fresh _ h
      cases s <;> simp [Pat.place, ← c, mid] at this
    have ne : t.place (!s) ≠ b.place (!s) := by
      cases s <;> simp [Pat.place, ← c, n3, n6, Ne.symm n3, Ne.symm n6]
    have g1 := Grown.grow g at' free freshX freshY ne
    have root : ∀ {e}, On e (Pat.place s (.pile t b), t.place (!s), b.place (!s)) →
        (e.1 ∉ t.inner ∧ e.2 ∉ t.inner) ∧ (e.1 ∉ b.inner ∧ e.2 ∉ b.inner) := by
      rintro e (o | o | o) <;> rw [o] <;> cases s <;>
        simp [Pat.place, Pat.up, Pat.down, ← c, n2, n4, n5, n7, tc, ct]
    have old : ∀ {e}, Place a l e →
        (e.1 ∉ t.inner ∧ e.2 ∉ t.inner) ∧ (e.1 ∉ b.inner ∧ e.2 ∉ b.inner) := by
      intro e h
      have := fresh _ h
      simp only [Pat.inner, List.mem_append, List.mem_cons, not_or] at this
      exact ⟨⟨this.1.1, this.2.1⟩, this.1.2.2, this.2.2.2⟩
    have g2 := grow_pat t (!s) _ gt
      (by simp only [Pat.colors, List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨n3, n2⟩, tc, dt⟩) g1
      (.inr ⟨_, List.mem_cons_self _ _, .inr (.inl rfl)⟩)
      (by
        intro T T' m m' o o'
        rcases List.mem_cons.1 m with rfl | m
        · rcases List.mem_cons.1 m' with rfl | m'
          · rfl
          · exact absurd (.inr ⟨_, m', o'⟩) freshX
        · exact absurd (.inr ⟨_, m, o⟩) freshX)
      (fun e h => (place_cons h).elim (fun h => (old h).1) fun o => (root o).1)
    have stay : ∀ {T e}, T ∈ t.tris (!s) → On e T →
        (e = t.place (!s) ∨ e.1 ∈ t.inner ∨ e.2 ∈ t.inner) ∧ e.1 ∉ b.inner ∧ e.2 ∉ b.inner := by
      intro T e m o
      obtain ⟨⟨h1, h2⟩, w⟩ := on_tris t _ gt m o
      have out : ∀ x, x ∈ t.colors → x ∉ b.inner := by
        intro x hx hb
        rcases List.mem_cons.1 hx with rfl | hx
        · exact n4 hb
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ct hb
          · exact tb hx (List.mem_cons_of_mem _ hb)
      exact ⟨w, out _ h1, out _ h2⟩
    have g3 := grow_pat b (!s) _ gb
      (by simp only [Pat.colors, List.nodup_cons, List.mem_cons, not_or, ← c]
          exact ⟨⟨Ne.symm n6, ct⟩, n7, db⟩) g2
      (place_more (.inr ⟨_, List.mem_cons_self _ _, .inr (.inr rfl)⟩))
      (by
        have only : ∀ {T}, T ∈ t.tris (!s) ++
            (Pat.place s (.pile t b), t.place (!s), b.place (!s)) :: l → On (b.place (!s)) T →
            T = (Pat.place s (.pile t b), t.place (!s), b.place (!s)) := by
          intro T m o
          rcases List.mem_append.1 m with m | m
          · have h := (stay m o).1
            have h' := (root (.inr (.inr rfl) : On (b.place (!s)) _)).1
            rcases h with h | h | h
            · exact absurd h.symm ne
            · exact absurd h h'.1
            · exact absurd h h'.2
          · rcases List.mem_cons.1 m with m | m
            · exact m
            · exact absurd (.inr ⟨_, m, o⟩) freshY
        intro T T' m m' o o'
        rw [only m o, only m' o'])
      (fun e h => (place_append h).elim
        (fun h => (place_cons h).elim (fun h => (old h).2) fun o => (root o).2)
        fun ⟨_, m, o⟩ => (stay m o).2)
    simpa only [Pat.tris, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using g3

theorem ring_grown {r : Ring} (good : r.Painted) : Grown r.seen r.tris := by
  obtain ⟨p, q⟩ := r
  have d := good.different
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at d
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, rest⟩ := d
  obtain ⟨_, _, apart⟩ := nodup_parts rest
  have g := grow_pat (a := Ring.seen ⟨p, q⟩) p true [] good.one (diff_one good) .start
    (.inl (by simp [Ring.seen, Pat.place])) (fun _ _ m => absurd m (List.not_mem_nil _))
    (by
      rintro e (h | ⟨_, m, _⟩)
      · rw [h]; exact ⟨n2, n4⟩
      · exact absurd m (List.not_mem_nil _))
  rw [List.append_nil] at g
  have same : q.place true = p.place true := by
    simp only [Pat.place, if_true]
    rw [show q.up = p.up from good.up, show q.down = p.down from good.down]
  refine grow_pat q true _ good.two (diff_two good) g ?_ ?_ ?_
  · exact .inl same
  · rw [same]
    cases p with
    | sheet => exact fun _ _ m => absurd m (List.not_mem_nil _)
    | pile t b =>
      intro T T' m m' o o'
      rw [root_only good.one (diff_one good) m o, root_only good.one (diff_one good) m' o']
  · rintro e (h | ⟨T, m, o⟩)
    · rw [h]; exact ⟨n3, n5⟩
    · obtain ⟨⟨h1, h2⟩, _⟩ := on_tris p _ good.one m o
      have out : ∀ x, x ∈ p.colors → x ∉ q.inner := by
        intro x hx hb
        rcases List.mem_cons.1 hx with rfl | hx
        · exact n3 hb
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact n5 hb
          · exact apart hx hb
      exact ⟨out _ h1, out _ h2⟩

/-- New names for the corners of a triangle. -/
def Tri.map {P Q : Type} (g : P → Q) (T : Tri P) : Tri Q := (g T.1, g T.2.1, g T.2.2)

theorem on_map {P Q : Type} {g : P → Q} {T : Tri P} {z : Q} :
    On z (Tri.map g T) ↔ ∃ e, On e T ∧ g e = z := by
  constructor
  · rintro (h | h | h)
    · exact ⟨_, .inl rfl, h.symm⟩
    · exact ⟨_, .inr (.inl rfl), h.symm⟩
    · exact ⟨_, .inr (.inr rfl), h.symm⟩
  · rintro ⟨e, h | h | h, rfl⟩
    · exact .inl (by rw [h]; rfl)
    · exact .inr (.inl (by rw [h]; rfl))
    · exact .inr (.inr (by rw [h]; rfl))

theorem place_map {P Q : Type} {g : P → Q} {a : P} {l : List (Tri P)} {z : Q} :
    Place (g a) (l.map (Tri.map g)) z ↔ ∃ e, Place a l e ∧ g e = z := by
  constructor
  · rintro (h | ⟨T, m, o⟩)
    · exact ⟨a, .inl rfl, h.symm⟩
    · obtain ⟨T, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨e, o, h⟩ := on_map.1 o
      exact ⟨e, .inr ⟨T, m', o⟩, h⟩
  · rintro ⟨e, h | ⟨T, m, o⟩, rfl⟩
    · exact .inl (by rw [h])
    · exact .inr ⟨_, List.mem_map_of_mem _ m, on_map.2 ⟨e, o, rfl⟩⟩

theorem grown_map {P Q : Type} {g : P → Q} {a : P} {l : List (Tri P)} (h : Grown a l) :
    (∀ e f, Place a l e → Place a l f → g e = g f → e = f) →
    Grown (g a) (l.map (Tri.map g)) := by
  induction h with
  | start => exact fun _ => .start
  | @grow l e x y _ at' free nx ny ne ih =>
    intro inj
    have more : ∀ {f}, Place a l f → Place a ((e, x, y) :: l) f := fun h => place_more (l' := [_]) h
    have px : Place a ((e, x, y) :: l) x := .inr ⟨_, List.mem_cons_self _ _, .inr (.inl rfl)⟩
    have py : Place a ((e, x, y) :: l) y := .inr ⟨_, List.mem_cons_self _ _, .inr (.inr rfl)⟩
    refine .grow (ih fun f f' h h' => inj f f' (more h) (more h')) (place_map.2 ⟨e, at', rfl⟩)
      ?_ ?_ ?_ fun h => ne (inj _ _ px py h)
    · intro T T' m m' o o'
      obtain ⟨T, n, rfl⟩ := List.mem_map.1 m
      obtain ⟨T', n', rfl⟩ := List.mem_map.1 m'
      clear m m'
      obtain ⟨f, o, h⟩ := on_map.1 o
      obtain ⟨f', o', h'⟩ := on_map.1 o'
      have h := inj _ _ (more (.inr ⟨T, n, o⟩)) (more at') h
      have h' := inj _ _ (more (.inr ⟨T', n', o'⟩)) (more at') h'
      rw [free T T' n n' (h ▸ o) (h' ▸ o')]
    · intro h
      obtain ⟨f, h, e'⟩ := place_map.1 h
      exact nx (inj _ _ (more h) px e' ▸ h)
    · intro h
      obtain ⟨f, h, e'⟩ := place_map.1 h
      exact ny (inj _ _ (more h) py e' ▸ h)

theorem joined_map {P Q : Type} {g : P → Q} {a : P} {l : List (Tri P)}
    (inj : ∀ e f, Place a l e → Place a l f → g e = g f → e = f) {z w : Q} :
    Joined (l.map (Tri.map g)) z w ↔ ∃ e f, Joined l e f ∧ g e = z ∧ g f = w := by
  constructor
  · rintro ⟨ne, T, m, o, o'⟩
    obtain ⟨T, n, rfl⟩ := List.mem_map.1 m
    obtain ⟨e, q, rfl⟩ := on_map.1 o
    obtain ⟨f, q', rfl⟩ := on_map.1 o'
    exact ⟨e, f, ⟨fun h => ne (by rw [h]), T, n, q, q'⟩, rfl, rfl⟩
  · rintro ⟨e, f, ⟨ne, T, m, o, o'⟩, rfl, rfl⟩
    exact ⟨fun h => ne (inj _ _ (.inr ⟨T, m, o⟩) (.inr ⟨T, m, o'⟩) h), _, List.mem_map_of_mem _ m,
      on_map.2 ⟨e, o, rfl⟩, on_map.2 ⟨f, o', rfl⟩⟩

/-! ### Every tree of triangles is a ring -/

theorem fresh_color : ∀ l : List Nat, ∃ c, ∀ x, x ∈ l → x < c
  | [] => ⟨0, fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨c, h⟩ := fresh_color l
    refine ⟨a + c + 1, fun x m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := h x m; omega

/-- The single sheet of a stack is slit into two layers, with a new color between them. -/
def Ring.slit (p : Pat) (c : Nat) : Ring := ⟨p, .pile (.sheet p.up c) (.sheet c p.down)⟩

/-- Every triangle that is hung on a free place of the ring is the slitting of one sheet. -/
theorem slit_ring {p : Pat} {u d : Nat} (good : Ring.Painted ⟨p, .sheet u d⟩) :
    ∃ c, (Ring.slit p c).Painted ∧ (Ring.slit p c).faces = p.sheets + 2 ∧
      (Ring.slit p c).tris = ((p.up, p.down), (c, p.up), (p.down, c)) :: p.tris true ∧
      ¬ Ring.Shows ⟨p, .sheet u d⟩ (c, p.up) ∧ ¬ Ring.Shows ⟨p, .sheet u d⟩ (p.down, c) ∧
      (c, p.up) ≠ (p.down, c) := by
  obtain ⟨c, hc⟩ := fresh_color p.colors
  have new : c ∉ p.colors := fun h => Nat.lt_irrefl _ (hc c h)
  have diff := diff_one good
  have n := new
  simp only [Pat.colors, List.mem_cons, not_or] at n
  have out : ∀ e, Ring.Shows ⟨p, .sheet u d⟩ e → e.1 ∈ p.colors ∧ e.2 ∈ p.colors := by
    rintro e (h | ⟨T, m, o⟩)
    · rw [h]; exact ⟨by simp [Ring.seen, Pat.colors], by simp [Ring.seen, Pat.colors]⟩
    · exact (on_tris p _ good.one m o).1
  refine ⟨c, ⟨good.one, ⟨rfl, trivial, trivial⟩, rfl, rfl, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩
  · refine (List.Perm.nodup_iff (l₁ := c :: p.colors) ?_).1 (List.nodup_cons.2 ⟨new, diff⟩)
    refine List.perm_iff_count.2 fun x => ?_
    simp only [Ring.slit, Pat.colors, Pat.inner, Pat.down, List.count_cons, List.count_append,
      List.count_nil, List.nil_append]
    omega
  · simp [Ring.slit, Ring.tris, Pat.tris, Pat.place, Pat.up, Pat.down]
  · exact fun h => new (out _ h).1
  · exact fun h => new (out _ h).2
  · intro h
    exact n.2.1 (congrArg Prod.fst h)

/-- A ring that plays a given picture. -/
structure Draws {P : Type} (r : Ring) (g : Nat × Nat → P) (a : P) (l : List (Tri P)) : Prop where
  painted : r.Painted
  faces : r.faces = l.length + 2
  apart : ∀ e f, r.Shows e → r.Shows f → g e = g f → e = f
  shows : ∀ z, Place a l z ↔ ∃ e, r.Shows e ∧ g e = z
  moves : ∀ z w, Joined l z w ↔ ∃ e f, Joined r.tris e f ∧ g e = z ∧ g f = w
