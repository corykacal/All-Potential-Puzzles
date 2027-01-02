-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
theorem Draws.kept {P : Type} {r s : Ring} {g : Nat × Nat → P} {a : P} {l : List (Tri P)}
    (D : Draws r g a l) (h : Reach r s) : Draws s g a l := by
  have K := Flexagon.kept D.painted h
  refine ⟨K.painted, K.faces.trans D.faces, fun e f h h' => D.apart e f ((K.shows e).1 h)
    ((K.shows f).1 h'), fun z => (D.shows z).trans ?_, fun z w => (D.moves z w).trans ?_⟩
  · exact ⟨fun ⟨e, h, h'⟩ => ⟨e, (K.shows e).2 h, h'⟩, fun ⟨e, h, h'⟩ => ⟨e, (K.shows e).1 h, h'⟩⟩
  · exact ⟨fun ⟨e, f, h, h'⟩ => ⟨e, f, (K.joined e f).2 h, h'⟩,
      fun ⟨e, f, h, h'⟩ => ⟨e, f, (K.joined e f).1 h, h'⟩⟩

theorem three_corners {P : Type} {T : Tri P} {a b c d : P} (ha : On a T) (hb : On b T)
    (hc : On c T) (hd : On d T) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    c = d := by
  obtain ⟨x, y, z⟩ := T
  simp only [On] at ha hb hc hd
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> subst ha <;> subst hb <;>
    (first | exact absurd rfl ab | skip) <;> rcases hc with hc | hc | hc <;>
    rcases hd with hd | hd | hd <;> first
      | exact hc.trans hd.symm
      | exact absurd hc.symm ac
      | exact absurd hc.symm bc
      | exact absurd hd.symm ad
      | exact absurd hd.symm bd

/-- Where both stacks can be opened, two triangles meet. -/
theorem not_free {P : Type} {t b t' b' : Pat} {g : Nat × Nat → P} {a : P} {l : List (Tri P)}
    (D : Draws ⟨.pile t b, .pile t' b'⟩ g a l)
    (free : Free l (g (Ring.seen ⟨.pile t b, .pile t' b'⟩))) : False := by
  have good := D.painted
  have d := good.different
  have c : t.down = b.up := good.one.1
  have c' : t'.down = b'.up := good.two.1
  have u : t'.up = t.up := good.up
  have w : b'.down = b.down := good.down
  simp only [Pat.up, Pat.down, Pat.inner, List.nodup_cons, List.mem_cons, List.mem_append,
    not_or] at d
  obtain ⟨⟨n1, ⟨n2, n3, n4⟩, n5, n6, n7⟩, ⟨⟨n8, n9, n10⟩, n11, n12, n13⟩, rest⟩ := d
  obtain ⟨_, _, far⟩ := nodup_parts rest
  have cc : t.down ≠ t'.down := fun h =>
    far (List.mem_append_right _ (List.mem_cons_self _ _))
      (h ▸ List.mem_append_right _ (List.mem_cons_self _ _))
  have in1 : (Pat.place true (.pile t b), t.place false, b.place false) ∈
      Ring.tris ⟨.pile t b, .pile t' b'⟩ := by simp [Ring.tris, Pat.tris]
  have in2 : (Pat.place true (.pile t' b'), t'.place false, b'.place false) ∈
      Ring.tris ⟨.pile t b, .pile t' b'⟩ := by simp [Ring.tris, Pat.tris]
  have e1 : Ring.seen ⟨.pile t b, .pile t' b'⟩ = (t.up, b.down) := rfl
  have j1 : Joined (Ring.tris ⟨.pile t b, .pile t' b'⟩) (t.up, b.down) (t.down, t.up) :=
    ⟨fun h => n3 (congrArg Prod.fst h), _, in1, .inl rfl, .inr (.inl rfl)⟩
  have j2 : Joined (Ring.tris ⟨.pile t b, .pile t' b'⟩) (t.up, b.down) (b.down, t.down) :=
    ⟨fun h => n1 (congrArg Prod.fst h), _, in1, .inl rfl,
      .inr (.inr (by simp [Pat.place, c]))⟩
  have j3 : Joined (Ring.tris ⟨.pile t b, .pile t' b'⟩) (t.up, b.down) (t'.down, t.up) :=
    ⟨fun h => n6 (congrArg Prod.fst h), _, in2, .inl (by simp [Pat.place, Pat.up, Pat.down, u, w]),
      .inr (.inl (by simp [Pat.place, u]))⟩
  have see : ∀ {e f}, Joined (Ring.tris ⟨.pile t b, .pile t' b'⟩) e f →
      Ring.Shows ⟨.pile t b, .pile t' b'⟩ e ∧ Ring.Shows ⟨.pile t b, .pile t' b'⟩ f :=
    fun ⟨_, T, m, o, o'⟩ => ⟨.inr ⟨T, m, o⟩, .inr ⟨T, m, o'⟩⟩
  have tell : ∀ {e f}, Ring.Shows ⟨.pile t b, .pile t' b'⟩ e →
      Ring.Shows ⟨.pile t b, .pile t' b'⟩ f → e ≠ f → g e ≠ g f :=
    fun h h' ne e => ne (D.apart _ _ h h' e)
  obtain ⟨_, T, m, o1, o2⟩ := (D.moves _ _).2 ⟨_, _, j1, rfl, rfl⟩
  obtain ⟨_, T', m', o3, o4⟩ := (D.moves _ _).2 ⟨_, _, j2, rfl, rfl⟩
  obtain ⟨_, T'', m'', o5, o6⟩ := (D.moves _ _).2 ⟨_, _, j3, rfl, rfl⟩
  rw [e1] at free
  rw [← free T T' m m' o1 o3] at o4
  rw [← free T T'' m m'' o1 o5] at o6
  have s0 := (see j1).1
  have s1 := (see j1).2
  have s2 := (see j2).2
  have s3 := (see j3).2
  have := three_corners o1 o2 o4 o6 (tell s0 s1 j1.1) (tell s0 s2 j2.1) (tell s0 s3 j3.1)
    (tell s1 s2 fun h => n9 (congrArg Prod.fst h).symm)
    (tell s1 s3 fun h => cc (congrArg Prod.fst h))
  exact tell s2 s3 (fun h => n12 (congrArg Prod.fst h)) this

/-- **Every tree of triangles is drawn by a ring.** -/
theorem grown_ring {P : Type} {a : P} {l : List (Tri P)} (h : Grown a l) :
    ∃ r g, Draws r g a l := by
  induction h with
  | start =>
    refine ⟨⟨.sheet 0 1, .sheet 0 1⟩, fun _ => a, ⟨trivial, trivial, rfl, rfl, by decide⟩, rfl, ?_,
      ?_, ?_⟩
    · rintro e f (h | ⟨_, m, _⟩) (h' | ⟨_, m', _⟩) _
      · rw [h, h']
      · exact absurd m' (List.not_mem_nil _)
      · exact absurd m (List.not_mem_nil _)
      · exact absurd m (List.not_mem_nil _)
    · intro z
      constructor
      · rintro (h | ⟨_, m, _⟩)
        · exact ⟨_, .inl rfl, h.symm⟩
        · exact absurd m (List.not_mem_nil _)
      · rintro ⟨_, _, h⟩
        exact .inl h.symm
    · intro z w
      constructor
      · rintro ⟨_, _, m, _⟩
        exact absurd m (List.not_mem_nil _)
      · rintro ⟨_, _, ⟨_, _, m, _⟩, _⟩
        exact absurd m (List.not_mem_nil _)
  | @grow l e x y _ at' free nx ny ne ih =>
    obtain ⟨r, g, D⟩ := ih
    obtain ⟨e0, h0, rfl⟩ := (D.shows e).1 at'
    obtain ⟨s, hs, rfl⟩ := (shows_iff D.painted e0).1 h0
    -- turn the ring such that a single sheet lies at the second place
    have one : ∃ p u d, Draws ⟨p, .sheet u d⟩ g a l ∧ Ring.seen ⟨p, .sheet u d⟩ = s.seen := by
      have D := D.kept hs
      obtain ⟨p, q⟩ := s
      cases q with
      | sheet u d => exact ⟨p, u, d, D, rfl⟩
      | pile t' b' =>
        cases p with
        | sheet u d =>
          refine ⟨.pile t' b', u, d, D.kept (.step .stay (.around _ _)), ?_⟩
          simp only [Ring.seen]
          rw [show Pat.up (.pile t' b') = _ from D.painted.up,
            show Pat.down (.pile t' b') = _ from D.painted.down]
        | pile t b => exact (not_free D free).elim
    clear D hs h0
    obtain ⟨p, u, d, D, seen⟩ := one
    rw [← seen] at free at'
    rw [← seen]
    clear seen
    obtain ⟨c, good, faces, tris, newX, newY, neXY⟩ := slit_ring D.painted
    have see : (Ring.slit p c).seen = Ring.seen ⟨p, .sheet u d⟩ := rfl
    have hE : Ring.seen ⟨p, .sheet u d⟩ = (p.up, p.down) := rfl
    generalize (c, p.up) = X at tris newX neXY
    generalize (p.down, c) = Y at tris newY neXY
    rw [← hE] at tris
    have shown : ∀ f, (Ring.slit p c).Shows f ↔ Ring.Shows ⟨p, .sheet u d⟩ f ∨ f = X ∨ f = Y := by
      intro f
      constructor
      · intro h
        have h : Place (Ring.seen ⟨p, .sheet u d⟩) ((Ring.seen ⟨p, .sheet u d⟩, X, Y) ::
          p.tris true) f := by rw [← tris, ← see]; exact h
        rcases place_cons h with h | h | h | h
        · exact .inl h
        · exact .inl (.inl h)
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · intro h
        show Place _ _ f
        rw [tris, see]
        rcases h with h | h | h
        · exact place_more (l' := [_]) h
        · exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inl h)⟩
        · exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inr h)⟩
    let g' : Nat × Nat → P := fun f => if f = X then x else if f = Y then y else g f
    have gX : g' X = x := by simp [g']
    have gY : g' Y = y := by simp [g', Ne.symm neXY]
    have gO : ∀ f, Ring.Shows ⟨p, .sheet u d⟩ f → g' f = g f := by
      intro f h
      have a : f ≠ X := fun e => newX (e ▸ h)
      have b : f ≠ Y := fun e => newY (e ▸ h)
      simp [g', a, b]
    have gR : (g (Ring.seen ⟨p, .sheet u d⟩), x, y) =
        Tri.map g' (Ring.seen ⟨p, .sheet u d⟩, X, Y) := by
      simp only [Tri.map, gX, gY, gO _ (.inl rfl)]
    have old : ∀ f, Ring.Shows ⟨p, .sheet u d⟩ f → Place a l (g f) := fun f h =>
      (D.shows _).2 ⟨f, h, rfl⟩
    have apart : ∀ f f', (Ring.slit p c).Shows f → (Ring.slit p c).Shows f' → g' f = g' f' →
        f = f' := by
      intro f f' h h' e
      rcases (shown f).1 h with h | h | h <;> rcases (shown f').1 h' with h' | h' | h'
      · rw [gO _ h, gO _ h'] at e; exact D.apart _ _ h h' e
      · rw [gO _ h, h', gX] at e; exact absurd (e ▸ old _ h) nx
      · rw [gO _ h, h', gY] at e; exact absurd (e ▸ old _ h) ny
      · rw [gO _ h', h, gX] at e; exact absurd (e ▸ old _ h') nx
      · rw [h, h']
      · rw [h, h', gX, gY] at e; exact absurd e ne
      · rw [gO _ h', h, gY] at e; exact absurd (e ▸ old _ h') ny
      · rw [h, h', gX, gY] at e; exact absurd e.symm ne
      · rw [h, h']
    refine ⟨Ring.slit p c, g', good, ?_, apart, ?_, ?_⟩
    · have := D.faces
      simp only [Ring.faces, Pat.sheets] at this
      rw [faces, List.length_cons]; omega
    · intro z
      constructor
      · intro h
        rcases place_cons h with h | h
        · obtain ⟨f, k, rfl⟩ := (D.shows z).1 h
          exact ⟨f, (shown f).2 (.inl k), gO _ k⟩
        · rw [gR] at h
          obtain ⟨f, o, h⟩ := on_map.1 h
          refine ⟨f, (shown f).2 ?_, h⟩
          rcases o with o | o | o
          · exact .inl (.inl o)
          · exact .inr (.inl o)
          · exact .inr (.inr o)
      · rintro ⟨f, h, rfl⟩
        rcases (shown f).1 h with h | h | h
        · rw [gO _ h]; exact place_more (l' := [_]) (old _ h)
        · rw [h, gX]; exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inl rfl)⟩
        · rw [h, gY]; exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inr rfl)⟩
    · intro z w
      rw [tris]
      constructor
      · rintro ⟨n, T, m, o, o'⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m, gR] at o o'
          obtain ⟨f, k, rfl⟩ := on_map.1 o
          obtain ⟨f', k', rfl⟩ := on_map.1 o'
          exact ⟨f, f', ⟨fun h => n (by rw [h]), _, List.mem_cons_self _ _, k, k'⟩, rfl, rfl⟩
        · obtain ⟨f, f', ⟨n', T', i, k, k'⟩, rfl, rfl⟩ := (D.moves z w).1 ⟨n, T, m, o, o'⟩
          exact ⟨f, f', ⟨n', T', List.mem_cons_of_mem _ i, k, k'⟩, gO _ (.inr ⟨T', i, k⟩),
            gO _ (.inr ⟨T', i, k'⟩)⟩
      · rintro ⟨f, f', ⟨n, T, m, o, o'⟩, rfl, rfl⟩
        rcases List.mem_cons.1 m with m | m
        · have here : ∀ {f}, On f T → (Ring.slit p c).Shows f := fun {f} o =>
            .inr ⟨T, by rw [tris, m]; exact List.mem_cons_self _ _, o⟩
          refine ⟨fun h => n (apart _ _ (here o) (here o') h), _, List.mem_cons_self _ _, ?_, ?_⟩
          · rw [gR, ← m]; exact on_map.2 ⟨f, o, rfl⟩
          · rw [gR, ← m]; exact on_map.2 ⟨f', o', rfl⟩
        · rw [gO _ (.inr ⟨T, m, o⟩), gO _ (.inr ⟨T, m, o'⟩)]
          obtain ⟨n, T, m, o, o'⟩ := (D.moves _ _).2 ⟨f, f', ⟨n, T, m, o, o'⟩, rfl, rfl⟩
          exact ⟨n, T, List.mem_cons_of_mem _ m, o, o'⟩

/-! ### The theorem -/

/-- **The ring plays the puzzle.** Each face has its own color, different pairs of faces are read
as different positions, and everything that can be done with the ring can be done in the puzzle
with the same number of moves, and the other way round. -/
structure Plays {P : Type} (r : Ring) (name : Nat × Nat → P) (Z : Puzzle P) : Prop where
  painted : r.Painted
  apart : ∀ s s', Reach r s → Reach r s' → name s.seen = name s'.seen → s.seen = s'.seen
  same : (r.mech name).Is Z

theorem route_one {P : Type} {Z : Puzzle P} {z w : P} : Z.Route z 1 w ↔ Z.move z w := by
  constructor
  · intro h
    cases h with
    | move h m => cases h; exact m
  · exact fun h => .move .stay h

/-- **Hexaflexagons are exactly the trees of triangles.** A puzzle is played by the pinch flexes of
a hexaflexagon with `t + 2` faces exactly when it is a tree of `t` triangles. -/
theorem flexagon_iff {P : Type} (Z : Puzzle P) (t : Nat) :
    (∃ r name, r.faces = t + 2 ∧ Plays r name Z) ↔ TriangleTree t Z := by
  constructor
  · rintro ⟨r, g, faces, good, apart, same⟩
    have inj : ∀ e f, r.Shows e → r.Shows f → g e = g f → e = f := by
      intro e f h h' k
      obtain ⟨s, hs, rfl⟩ := (shows_iff good e).1 h
      obtain ⟨s', hs', rfl⟩ := (shows_iff good f).1 h'
      exact apart s s' hs hs' k
    refine ⟨g r.seen, r.tris.map (Tri.map g), grown_map (ring_grown good) inj, ?_, ?_, ?_⟩
    · have := ring_tris_length r
      rw [List.length_map]; omega
    · intro z
      obtain ⟨s, h⟩ := same.shows z
      exact place_map.2 ⟨s.1.seen, (shows_iff good _).2 ⟨s.1, s.2, rfl⟩, h⟩
    · intro z w
      rw [joined_map inj]
      let Z' : Puzzle P := ⟨fun z w => ∃ e f, Joined r.tris e f ∧ g e = z ∧ g f = w, by
        rintro z ⟨e, f, ⟨n, T, m, o, o'⟩, h, h'⟩
        exact n (inj e f (.inr ⟨T, m, o⟩) (.inr ⟨T, m, o'⟩) (h.trans h'.symm))⟩
      have same' : (r.mech g).Is Z' := by
        refine ring_is good inj (fun z => ?_) fun _ _ => Iff.rfl
        obtain ⟨s, h⟩ := same.shows z
        exact ⟨s.1.seen, (shows_iff good _).2 ⟨s.1, s.2, rfl⟩, h⟩
      obtain ⟨s, rfl⟩ := same.shows z
      exact route_one.symm.trans ((same.same s 1 w).symm.trans ((same'.same s 1 w).trans route_one))
  · rintro ⟨a, l, h, len, all, moves⟩
    obtain ⟨r, g, D⟩ := grown_ring h
    refine ⟨r, g, by rw [D.faces, len], D.painted, ?_, ?_⟩
    · intro s s' h h' e
      exact D.apart _ _ ((shows_iff D.painted _).2 ⟨s, h, rfl⟩)
        ((shows_iff D.painted _).2 ⟨s', h', rfl⟩) e
    · exact ring_is D.painted D.apart (fun z => (D.shows z).1 (all z))
        fun z w => (moves z w).trans (D.moves z w)
