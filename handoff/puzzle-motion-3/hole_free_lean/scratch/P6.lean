-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-- The poses of a column can be pushed to its upper end: first to the line `y = 3i`, then along
this line. -/
theorem column_simple {i : Nat} (hi : i < n) :
    Simple (table (card n mark)) (Over (table (card n mark)) place (true, i)) := by
  have read : ∀ {p}, Over (table (card n mark)) place (true, i) p →
      Good n mark p ∧ p .x = 2 ∧ p .y / 3 = i := by
    rintro p ⟨o, e⟩
    have g := card_legal.1 o
    by_cases c : p .x = 2
    · rw [place_column c] at e; exact ⟨g, c, congrArg Prod.snd e⟩
    · rw [place_row c] at e; exact Bool.noConfusion (congrArg Prod.fst e)
  have back : ∀ {p}, Good n mark p → p .x = 2 → p .y / 3 = i →
      Over (table (card n mark)) place (true, i) p := fun {p} g c e =>
    ⟨card_legal.2 g, by rw [place_column c, e]⟩
  let rank : (Bar → Nat) → Nat := fun p => if p .y % 3 = 1 then 3 * n + 1 else p .z
  let f : (Bar → Nat) → Bar → Nat := fun p =>
    if p .y % 3 = 1 then put .y (p .y - 1) p else put .z (p .z - 1) p
  have r1 : ∀ {p}, p .y % 3 = 1 → rank p = 3 * n + 1 ∧ f p = put .y (p .y - 1) p := fun h =>
    ⟨if_pos h, if_pos h⟩
  have r2 : ∀ {p}, p .y % 3 ≠ 1 → rank p = p .z ∧ f p = put .z (p .z - 1) p := fun h =>
    ⟨if_neg h, if_neg h⟩
  refine simple_of_rank (t := at3 2 (3 * i) 0) rank f (3 * n + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p o
    have g := (read o).1.low
    by_cases h : p .y % 3 = 1
    · rw [(r1 h).1]; exact Nat.le_refl _
    · rw [(r2 h).1]; omega
  · refine back ⟨⟨by show 2 ≤ 2; omega, by show 3 * i ≤ 3 * n - 2; omega,
      by show 0 ≤ 3 * n - 2; omega⟩, .inr (.inr ⟨rfl, by show 3 * i % 3 = 0; omega⟩), .inl rfl,
      fun h _ => absurd h (by show ¬ 3 * i % 3 = 1; omega)⟩ rfl (by show 3 * i / 3 = i; omega)
  · exact (r2 (p := at3 2 (3 * i) 0) (by show ¬ 3 * i % 3 = 1; omega)).1
  · intro p o e
    obtain ⟨g, c, z⟩ := read o
    have w := g.column c
    by_cases h : p .y % 3 = 1
    · rw [(r1 h).1] at e; omega
    · rw [(r2 h).1] at e
      exact bar_ext c (by show p .y = 3 * i; omega) e
  · intro p o e
    obtain ⟨g, c, z⟩ := read o
    have l := g.low
    have w := g.column c
    by_cases h : p .y % 3 = 1
    · have m := lower .y p (by omega)
      obtain ⟨e, _⟩ | ⟨-, a1, _, a3⟩ | ⟨e, _⟩ := slide_cases m
      · cases e
      · rw [(r1 h).1, (r1 h).2]
        have y0 : put .y (p .y - 1) p .y = p .y - 1 := put_same _ _ _
        have o' := back (p := put .y (p .y - 1) p)
          ⟨by rw [a1, a3, y0]; omega, .inr (.inr ⟨by omega, by omega⟩), .inl (by omega),
            fun k _ => by omega⟩ (by omega) (by omega)
        refine ⟨o', ?_, _, m⟩
        rw [(r2 (by omega)).1, a3]; omega
      · cases e
    · rw [(r2 h).1] at e
      have m := lower .z p e
      obtain ⟨e, _⟩ | ⟨e, _⟩ | ⟨-, a1, a2, _⟩ := slide_cases m
      · cases e
      · cases e
      · rw [(r2 h).1, (r2 h).2]
        have z0 : put .z (p .z - 1) p .z = p .z - 1 := put_same _ _ _
        have o' := back (p := put .z (p .z - 1) p)
          ⟨by rw [a1, a2, z0]; omega, .inr (.inr ⟨by omega, by omega⟩), .inl (by omega),
            fun k _ => by omega⟩ (by omega) (by omega)
        refine ⟨o', ?_, _, m⟩
        rw [(r2 (by omega)).1, z0]; omega
  · rintro p q o o' ⟨b, m⟩ lt
    obtain ⟨g, c, z⟩ := read o
    obtain ⟨g', c', z'⟩ := read o'
    have l := g.low; have l' := g'.low
    have w := g.column c; have w' := g'.column c'
    by_cases h : p .y % 3 = 1
    · rw [(r1 h).1] at lt
      rw [(r1 h).2]
      have q2 : q .y % 3 ≠ 1 := fun k => by rw [(r1 k).1] at lt; omega
      obtain ⟨-, a, _, _⟩ | ⟨rfl, a1, _, a3⟩ | ⟨-, _, a, _⟩ := slide_cases m
      · omega
      · exact bar_ext (by rw [put_other (by decide)]; exact a1.symm) (by rw [put_same]; omega)
          (by rw [put_other (by decide)]; exact a3.symm)
      · omega
    · rw [(r2 h).1] at lt
      rw [(r2 h).2]
      have q2 : q .y % 3 ≠ 1 := fun k => by rw [(r1 k).1] at lt; omega
      rw [(r2 q2).1] at lt
      obtain ⟨-, a, _, _⟩ | ⟨-, _, a, _⟩ | ⟨rfl, a1, a2, _⟩ := slide_cases m
      · omega
      · omega
      · exact bar_ext (by rw [put_other (by decide)]; exact a1.symm)
          (by rw [put_other (by decide)]; exact a2.symm) (by rw [put_same]; omega)
  · rintro p q o o' ⟨b, m⟩ eq
    obtain ⟨g, c, z⟩ := read o
    obtain ⟨g', c', z'⟩ := read o'
    have l := g.low; have l' := g'.low
    have w := g.column c; have w' := g'.column c'
    by_cases h : p .y % 3 = 1
    · rw [(r1 h).1] at eq
      have q2 : q .y % 3 = 1 := Classical.byContradiction fun k => by
        rw [(r2 k).1] at eq; omega
      rw [(r1 h).2, (r1 q2).2]
      obtain ⟨-, a, _, _⟩ | ⟨-, _, a, _⟩ | ⟨rfl, _, a2, _⟩ := slide_cases m
      · omega
      · omega
      · refine ⟨.z, .y, by decide, m, lower .y q (by omega), lower .y p (by omega), ?_⟩
        rw [a2]
        exact slide_put _ m (by decide)
    · rw [(r2 h).1] at eq
      have q2 : q .y % 3 ≠ 1 := fun k => by rw [(r1 k).1] at eq; omega
      rw [(r2 q2).1] at eq
      obtain ⟨-, a, _, _⟩ | ⟨-, _, a, _⟩ | ⟨-, _, _, a⟩ := slide_cases m
      · omega
      · omega
      · omega

/-- **The card reads as its rows and columns.** -/
theorem card_tight (pos : 0 < n) : Tight (table (card n mark)) (grid n mark) place where
  fit {p} o := by
    have g := (card_legal.1 o).low
    by_cases c : p .x = 2
    · rw [place_column c]; show p .y / 3 < n; omega
    · rw [place_row c]; show p .z / 3 < n; omega
  move {p q} o o' := fun ⟨b, m⟩ => by
    have g := card_legal.1 o
    have g' := card_legal.1 o'
    by_cases e : place q = place p
    · exact .inl e
    · obtain ⟨h, h1, h2, _, _, k⟩ := crossing_at g g' m e
      rcases h with ⟨a, a'⟩ | ⟨a, a'⟩
      · rw [place_row (p := p) (by omega), place_column a', h1]
        exact .inr (.inl ⟨rfl, rfl, k⟩)
      · rw [place_column a, place_row (p := q) (by omega), h2]
        exact .inr (.inr ⟨rfl, rfl, k⟩)
  down {p q r s} o1 o2 o3 o4 := fun ⟨b, c, ne, m1, m2, m3, m4⟩ => by
    have g1 := card_legal.1 o1; have g2 := card_legal.1 o2
    have g3 := card_legal.1 o3; have g4 := card_legal.1 o4
    have hb : b ≠ .x := by
      rintro rfl; exact no_x g1 g2 g3 g4 m1 (Ne.symm ne) m2 m3
    exact .inl ⟨stay g1 g2 m1 hb, (stay g4 g3 m4 hb).symm⟩
  fiber := fun (b, v) o => by
    cases b with
    | false => exact row_simple o
    | true => exact column_simple o
  edge := fun {u v} ou ov h => by
    obtain ⟨b, i⟩ := u
    obtain ⟨c, j⟩ := v
    have ou : i < n := ou
    have ov : j < n := ov
    have col : ∀ {i j : Nat}, place (at3 2 (3 * i + 1) (3 * j + 1)) = (true, i) := fun {i j} => by
      rw [place_column rfl]; show (true, (3 * i + 1) / 3) = _; rw [show (3 * i + 1) / 3 = i by omega]
    have row : ∀ {i j : Nat}, place (at3 1 (3 * i + 1) (3 * j + 1)) = (false, j) := fun {i j} => by
      rw [place_row (by show ¬ (1 : Nat) = 2; decide)]
      show (false, (3 * j + 1) / 3) = _; rw [show (3 * j + 1) / 3 = j by omega]
    rcases h with ⟨h1, h2, k⟩ | ⟨h1, h2, k⟩
    · obtain rfl : b = false := h1
      obtain rfl : c = true := h2
      exact ⟨_, _, ⟨card_legal.2 (mark_ends ov ou k (by omega)), row⟩,
        ⟨card_legal.2 (mark_ends ov ou k (by omega)), col⟩, .x, slide_x (.inl rfl)⟩
    · obtain rfl : b = true := h1
      obtain rfl : c = false := h2
      exact ⟨_, _, ⟨card_legal.2 (mark_ends ou ov k (by omega)), col⟩,
        ⟨card_legal.2 (mark_ends ou ov k (by omega)), row⟩, .x, slide_x (.inr rfl)⟩
  ladder := fun {u v p p' q q'} h c d => by
    have ne : ∀ {p p'}, Cross (table (card n mark)) place u v p p' → place p' ≠ place p := by
      intro p p' c e
      rw [c.start.2, c.stop.2] at e
      exact (grid n mark).irr (e ▸ h)
    obtain ⟨b, m⟩ := c.step
    obtain ⟨b', m'⟩ := d.step
    obtain ⟨h0, h1, h2, h3, h4, _⟩ :=
      crossing_at (card_legal.1 c.start.1) (card_legal.1 c.stop.1) m (ne c)
    obtain ⟨k0, k1, k2, k3, k4, _⟩ :=
      crossing_at (card_legal.1 d.start.1) (card_legal.1 d.stop.1) m' (ne d)
    have e1 := c.start.2.trans d.start.2.symm
    have e2 := c.stop.2.trans d.stop.2.symm
    have same : p = q ∧ p' = q' := by
      rcases h0 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases k0 with ⟨l, l'⟩ | ⟨l, l'⟩
      · rw [place_row (p := p) (by omega), place_row (p := q) (by omega)] at e1
        rw [place_column a', place_column l'] at e2
        have e1 := congrArg Prod.snd e1
        have e2 := congrArg Prod.snd e2
        simp only at e1 e2
        exact ⟨bar_ext (by omega) (by omega) (by omega), bar_ext (by omega) (by omega) (by omega)⟩
      · rw [place_row (p := p) (by omega), place_column l] at e1
        exact Bool.noConfusion (congrArg Prod.fst e1)
      · rw [place_column a, place_row (p := q) (by omega)] at e1
        exact Bool.noConfusion (congrArg Prod.fst e1)
      · rw [place_column a, place_column l] at e1
        rw [place_row (p := p') (by omega), place_row (p := q') (by omega)] at e2
        have e1 := congrArg Prod.snd e1
        have e2 := congrArg Prod.snd e2
        simp only at e1 e2
        exact ⟨bar_ext (by omega) (by omega) (by omega), bar_ext (by omega) (by omega) (by omega)⟩
    obtain ⟨rfl, rfl⟩ := same
    exact .refl c
  up _ _ _ _ h := h.elim

end Card

/-! ### Rows and columns make vertices -/

/-- The simple graph on the vertices `0, ..., n-1` with the edges `adj`, as a table: a move goes
along an edge and there are no squares. -/
def graph (n : Nat) (adj : Nat → Nat → Prop) (sym : ∀ {u v}, adj u v → adj v u)
    (irr : ∀ {v}, ¬ adj v v) : Table Nat where
  ok v := v < n
  step := adj
  square _ _ _ _ := False
  sym := sym
  irr := irr
  sides h := h.elim

/-- The marks of a graph. Row `v` and column `v` always meet. Column `u` and row `v` with `u < v`
meet when `u` and `v` are joined. -/
def marks (adj : Nat → Nat → Prop) (i j : Nat) : Prop := i = j ∨ (i < j ∧ adj i j)

section Merge

variable {n : Nat} {adj : Nat → Nat → Prop} {sym : ∀ {u v}, adj u v → adj v u}
  {irr : ∀ {v}, ¬ adj v v}

/-- Row `v` and column `v` together are the vertex `v`. -/
theorem merge_tight : Tight (grid n (marks adj)) (graph n adj sym irr) Prod.snd where
  fit o := o
  move _ _ h := by
    rcases h with ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩
    · exact .inl h
    · exact .inr (sym h.2)
    · exact .inl h.symm
    · exact .inr h.2
  down _ _ _ _ h := h.elim
  fiber := fun v o => by
    refine Simple.push (T := fun u => u = (false, v)) (.point rfl fun _ h => h)
      (fun u e => e ▸ ⟨o, rfl⟩) (fun _ => (false, v)) (fun _ _ => rfl) ?_ ?_
    · rintro ⟨b, w⟩ ⟨_, e⟩
      obtain rfl : w = v := e
      cases b with
      | false => exact .inl rfl
      | true => exact .inr (.inr ⟨rfl, rfl, .inl rfl⟩)
    · rintro ⟨b, w⟩ ⟨c, w'⟩ ⟨_, e⟩ ⟨_, e'⟩ m
      obtain rfl : w = v := e
      obtain rfl : w' = w := e'
      refine .inl ⟨rfl, ?_⟩
      rcases m with ⟨h, _⟩ | ⟨_, h, _⟩
      · obtain rfl : b = false := h
        exact .inl rfl
      · obtain rfl : c = false := h
        exact .inr rfl
  edge := fun {u v} ou ov m => by
    have m : adj u v := m
    have ne : u ≠ v := fun e => irr (e ▸ m)
    by_cases lt : u < v
    · exact ⟨(true, u), (false, v), ⟨ou, rfl⟩, ⟨ov, rfl⟩, .inr ⟨rfl, rfl, .inr ⟨lt, m⟩⟩⟩
    · exact ⟨(false, u), (true, v), ⟨ou, rfl⟩, ⟨ov, rfl⟩,
        .inl ⟨rfl, rfl, .inr ⟨by show v < u; omega, sym m⟩⟩⟩
  ladder := fun {u v p p' q q'} m c d => by
    have m : adj u v := m
    have ne : u ≠ v := fun e => irr (e ▸ m)
    have shape : ∀ {p p'}, Cross (grid n (marks adj)) Prod.snd u v p p' →
        (u < v ∧ p = (true, u) ∧ p' = (false, v)) ∨ (v < u ∧ p = (false, u) ∧ p' = (true, v)) := by
      rintro ⟨b, w⟩ ⟨b', w'⟩ ⟨⟨_, e⟩, ⟨_, e'⟩, s⟩
      obtain rfl : w = u := e
      obtain rfl : w' = v := e'
      rcases s with ⟨h1, h2, h | h⟩ | ⟨h1, h2, h | h⟩
      · exact absurd (show w' = w from h).symm ne
      · obtain rfl : b = false := h1
        obtain rfl : b' = true := h2
        exact .inr ⟨h.1, rfl, rfl⟩
      · exact absurd (show w = w' from h) ne
      · obtain rfl : b = true := h1
        obtain rfl : b' = false := h2
        exact .inl ⟨h.1, rfl, rfl⟩
    have same : p = q ∧ p' = q' := by
      rcases shape c with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩ <;> rcases shape d with ⟨l', k1, k2⟩ | ⟨l', k1, k2⟩
      · exact ⟨h1.trans k1.symm, h2.trans k2.symm⟩
      · omega
      · omega
      · exact ⟨h1.trans k1.symm, h2.trans k2.symm⟩
    obtain ⟨rfl, rfl⟩ := same
    exact .refl c
  up _ _ _ _ h := h.elim

end Merge

/-! ### The graph theorem -/

section Graphs

variable {n : Nat} {adj : Nat → Nat → Prop}

/-- The loose cells of column `s`: all cells without a mark, except in the last column and the last
row, which lie on the rim. -/
def islands (n : Nat) (adj : Nat → Nat → Prop) (s : Fin (n - 1)) : Block Bar where
  x := .y
  y := .z
  ne := by decide
  rows a := a = 3 * s.val + 1
  cols b := b % 3 = 1 ∧ b / 3 < n - 1 ∧ ¬ marks adj s.val (b / 3)

/-- The machine of a graph: three visible bars and a slider for every vertex except the last. -/
def machine (n : Nat) (adj : Nat → Nat → Prop) : Machine (Bar ⊕ Fin (n - 1)) :=
  slide (card n (marks adj)) (islands n adj)

/-- The vertex that a pose shows: the column at `x = 2` and the row otherwise. -/
def vertex (p : Bar ⊕ Fin (n - 1) → Nat) : Nat :=
  if p (.inl .x) = 2 then p (.inl .y) / 3 else p (.inl .z) / 3

theorem vertex_eq : (vertex : (Bar ⊕ Fin (n - 1) → Nat) → Nat) = fun p => (place (shown p)).2 := by
  funext p
  unfold vertex place shown
  by_cases h : p (.inl .x) = 2
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem machine_same (pos : 0 < n) (sym : ∀ {u v}, adj u v → adj v u) (irr : ∀ {v}, ¬ adj v v) :
    Same (table (machine n adj)) (graph n adj sym irr) vertex := by
  rw [vertex_eq]
  refine (block_lemma (card n (marks adj)) (islands n adj) (fins _) mem_fins ?_).comp
    ((card_tight pos).same.comp merge_tight.same)
  rintro s a b _ _ r ⟨c, _, k⟩ ⟨o, _⟩
  obtain rfl : a = 3 * s.val + 1 := r
  have : marks adj ((3 * s.val + 1) / 3) (b / 3) := o (by omega) c
  rw [show (3 * s.val + 1) / 3 = s.val by omega] at this
  exact k this

/-- No board of the machine has a loose cell. -/
theorem machine_onePiece (pos : 0 < n) : OnePiece (machine n adj) := by
  have half : ∀ {i j : Bar ⊕ Fin (n - 1)}, (∀ a b, Closed (machine n adj) i j a b →
      Attached (machine n adj) i j a b) → ∀ a b, Closed (machine n adj) j i a b →
      Attached (machine n adj) j i a b := fun h a b c => (h b a c.swap).swap
  have noXY : ∀ {a b}, ¬ ∃ k, (islands n adj k).Covers .x .y a b := by
    rintro a b ⟨k, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> exact Bar.noConfusion h
  have noYX : ∀ {a b}, ¬ ∃ k, (islands n adj k).Covers .y .x a b := by
    rintro a b ⟨k, ⟨_, h, _⟩ | ⟨_, h, _⟩⟩ <;> exact Bar.noConfusion h
  have noXZ : ∀ {a b}, ¬ ∃ k, (islands n adj k).Covers .x .z a b := by
    rintro a b ⟨k, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> exact Bar.noConfusion h
  -- the board between `x` and `y`
  have xy : ∀ a b, Closed (machine n adj) (.inl .x) (.inl .y) a b →
      Attached (machine n adj) (.inl .x) (.inl .y) a b := by
    have shut : ∀ {a b}, a ≤ 2 → b ≤ 3 * n - 2 → ¬ (a = 0 ∨ b % 3 = 1 ∨ (a = 2 ∧ b % 3 = 0)) →
        Closed (machine n adj) (.inl .x) (.inl .y) a b := fun l1 l2 h =>
      ⟨l1, l2, fun o => h (o.1.resolve_right noXY)⟩
    have last : ∀ {b}, b ≤ 3 * n - 2 → b % 3 = 2 →
        Attached (machine n adj) (.inl .x) (.inl .y) 1 b := fun l h =>
      .next (shut (by omega) l (by omega)) (.inr ⟨rfl, .inl rfl⟩)
        (.rim (shut (a := 2) (by omega) l (by omega)) (.inr (.inl rfl)))
    rintro a b ⟨l1, l2, h⟩
    have l1 : a ≤ 2 := l1
    have l2 : b ≤ 3 * n - 2 := l2
    have h : ¬ (a = 0 ∨ b % 3 = 1 ∨ (a = 2 ∧ b % 3 = 0)) := fun o => h ⟨.inl o, .inl trivial⟩
    have c := shut l1 l2 h
    by_cases h1 : a = 1
    · subst h1
      by_cases h2 : b % 3 = 2
      · exact last l2 h2
      · by_cases h3 : b = 0
        · exact .rim c (.inr (.inr (.inl h3)))
        · exact .next c (b' := b - 1) (.inl ⟨rfl, by omega⟩) (last (by omega) (by omega))
    · exact .rim c (.inr (.inl (by show a = 2; omega)))
  have xz : ∀ a b, Closed (machine n adj) (.inl .x) (.inl .z) a b →
      Attached (machine n adj) (.inl .x) (.inl .z) a b := by
    have shut : ∀ {a b}, a ≤ 2 → b ≤ 3 * n - 2 → ¬ (a = 2 ∨ b % 3 = 1 ∨ (a = 0 ∧ b % 3 = 0)) →
        Closed (machine n adj) (.inl .x) (.inl .z) a b := fun l1 l2 h =>
      ⟨l1, l2, fun o => h (o.1.resolve_right noXZ)⟩
    have last : ∀ {b}, b ≤ 3 * n - 2 → b % 3 = 2 →
        Attached (machine n adj) (.inl .x) (.inl .z) 1 b := fun l h =>
      .next (shut (by omega) l (by omega)) (.inr ⟨rfl, .inr rfl⟩)
        (.rim (shut (a := 0) (by omega) l (by omega)) (.inl rfl))
    rintro a b ⟨l1, l2, h⟩
    have l1 : a ≤ 2 := l1
    have l2 : b ≤ 3 * n - 2 := l2
    have h : ¬ (a = 2 ∨ b % 3 = 1 ∨ (a = 0 ∧ b % 3 = 0)) := fun o => h ⟨.inl o, .inl trivial⟩
    have c := shut l1 l2 h
    by_cases h1 : a = 1
    · subst h1
      by_cases h2 : b % 3 = 2
      · exact last l2 h2
      · by_cases h3 : b = 0
        · exact .rim c (.inr (.inr (.inl h3)))
        · exact .next c (b' := b - 1) (.inl ⟨rfl, by omega⟩) (last (by omega) (by omega))
    · exact .rim c (.inl (by omega))
  have yz : ∀ a b, Closed (machine n adj) (.inl .y) (.inl .z) a b →
      Attached (machine n adj) (.inl .y) (.inl .z) a b := by
    intro a b c
    have l1 : a ≤ 3 * n - 2 := c.1
    have l2 : b ≤ 3 * n - 2 := c.2.1
    refine .rim c ?_
    show a = 0 ∨ a = 3 * n - 2 ∨ b = 0 ∨ b = 3 * n - 2
    refine Classical.byContradiction fun no => c.2.2 ⟨?_, .inl trivial⟩
    by_cases h : a % 3 = 1 ∧ b % 3 = 1 ∧ ¬ marks adj (a / 3) (b / 3)
    · obtain ⟨h1, h2, h3⟩ := h
      exact .inr ⟨⟨a / 3, by omega⟩, .inl ⟨rfl, rfl, by show a = 3 * (a / 3) + 1; omega, h2,
        by omega, h3⟩⟩
    · exact .inl fun h1 h2 => Classical.byContradiction fun h3 => h ⟨h1, h2, h3⟩
  have side : ∀ (s : Fin (n - 1)) (i : Bar) a b, Closed (machine n adj) (.inr s) (.inl i) a b →
      Attached (machine n adj) (.inr s) (.inl i) a b := by
    intro s i a b c
    have : a ≤ 1 := c.1
    exact .rim c (by show a = 0 ∨ a = 1 ∨ b = 0 ∨ b = _; omega)
  rintro (i | s) (j | t) ne
  · cases i <;> cases j
    · exact absurd rfl ne
    · exact xy
    · exact xz
    · exact half xy
    · exact absurd rfl ne
    · exact yz
    · exact half xz
    · exact half yz
    · exact absurd rfl ne
  · exact half (side t i)
  · exact side s j
  · intro a b c
    exact absurd ⟨trivial, trivial⟩ c.2.2

/-- **Every simple graph with three visible bars and no loose wall.** Take any simple graph with the
vertices `0, ..., n-1`. There is a machine of bars with pair rules with three visible bars of 3,
`3n-1` and `3n-1` positions and `n-1` sliders of 2 positions. No board between two bars has a loose
closed cell. The machine plays the graph: each legal pose shows a vertex, which can be read from
the visible bars, and plays show walks, every walk can be played between any two poses over its
ends, and two plays are of the same kind exactly when their walks are. -/
theorem every_graph (n : Nat) (pos : 0 < n) (adj : Nat → Nat → Prop)
    (sym : ∀ {u v}, adj u v → adj v u) (irr : ∀ {v}, ¬ adj v v) :
    ∃ (N : Machine (Bar ⊕ Fin (n - 1))) (read : (Bar → Nat) → Nat),
      N.top (.inl .x) + 1 = 3 ∧ N.top (.inl .y) + 1 = 3 * n - 1 ∧ N.top (.inl .z) + 1 = 3 * n - 1 ∧
      (∀ s, N.top (.inr s) + 1 = 2) ∧ OnePiece N ∧
      Same (table N) (graph n adj sym irr) fun p => read (shown p) :=
  ⟨machine n adj, fun p => (place p).2, rfl, by show 3 * n - 2 + 1 = _; omega,
    by show 3 * n - 2 + 1 = _; omega, fun _ => rfl, machine_onePiece pos, by
      have := machine_same (adj := adj) pos sym irr
      rwa [vertex_eq] at this⟩

end Graphs
