-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-! ### Flexing walks along the triangles -/

/-- A change of what is seen is a move along a triangle. -/
theorem step_joined {r s : Ring} (h : Step r s) (good : r.Painted) :
    s.seen = r.seen ∨ Joined r.tris r.seen s.seen := by
  by_cases e : s.seen = r.seen
  · exact .inl e
  · refine .inr ⟨Ne.symm e, ?_⟩
    cases h with
    | around p q => exact absurd (by simp only [Ring.seen, good.up, good.down]) e
    | down t b q =>
      refine ⟨_, List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))),
        .inl rfl, .inr (.inl ?_)⟩
      simp [Ring.seen, Pat.place, up_turn, down_turn]
    | up p t b =>
      refine ⟨_, List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))),
        .inl ?_, .inr (.inr ?_)⟩
      · simp only [Ring.seen, Pat.place, if_true, good.up, good.down]
      · have m : t.down = b.up := good.two.1
        have c : b.down = p.down := good.down
        simp [Ring.seen, Pat.place, Pat.up, Pat.down, up_turn, m, c]

theorem diff_one {r : Ring} (good : r.Painted) : r.one.colors.Nodup := by
  refine List.Nodup.sublist ?_ good.different
  exact ((List.sublist_append_left _ _).cons₂ _).cons₂ _

theorem diff_two {r : Ring} (good : r.Painted) : r.two.colors.Nodup := by
  refine List.Nodup.sublist ?_ good.different
  rw [Pat.colors, good.up, good.down]
  exact ((List.sublist_append_right _ _).cons₂ _).cons₂ _

/-- One flex, if need be after turning the ring by one sixth. -/
def Flex (r s : Ring) : Prop := Step r s ∨ ∃ m, Step r m ∧ m.seen = r.seen ∧ Step m s

/-- **Every move along a triangle is a single flex.** -/
theorem joined_flex {r : Ring} (good : r.Painted) {f} (h : Joined r.tris r.seen f) :
    ∃ s, Flex r s ∧ s.seen = f := by
  obtain ⟨p, q⟩ := r
  obtain ⟨ne, T, m, o, o'⟩ := h
  have d1 := diff_one good
  have d2 := diff_two good
  have g1 := good.one
  have g2 := good.two
  have turn : Ring.seen ⟨q, p⟩ = Ring.seen ⟨p, q⟩ := by
    simp only [Ring.seen]; rw [show q.up = p.up from good.up, show q.down = p.down from good.down]
  have back : Step ⟨p, q⟩ ⟨q, p⟩ := .around p q
  rcases List.mem_append.1 m with m | m
  · cases q with
    | sheet => exact absurd m (List.not_mem_nil _)
    | pile t b =>
      have o2 : On (Pat.place true (.pile t b)) T := by
        have : Pat.place true (.pile t b) = Ring.seen ⟨p, .pile t b⟩ := turn
        rw [this]; exact o
      rw [root_only g2 d2 m o2] at o'
      have c : t.down = b.up := g2.1
      have d : b.down = p.down := good.down
      rcases o' with o' | o' | o'
      · exact absurd (turn.symm.trans o'.symm) ne
      · refine ⟨_, .inr ⟨_, back, turn, .down t b p⟩, ?_⟩
        rw [o']; simp [Ring.seen, Pat.place, up_turn, down_turn]
      · refine ⟨_, .inl (.up p t b), ?_⟩
        rw [o']; simp [Ring.seen, Pat.place, Pat.up, Pat.down, up_turn, c, d]
  · cases p with
    | sheet => exact absurd m (List.not_mem_nil _)
    | pile t b =>
      rw [root_only g1 d1 m o] at o'
      have c : t.down = b.up := g1.1
      have d : q.down = b.down := good.down
      rcases o' with o' | o' | o'
      · exact absurd o'.symm ne
      · refine ⟨_, .inl (.down t b q), ?_⟩
        rw [o']; simp [Ring.seen, Pat.place, up_turn, down_turn]
      · refine ⟨_, .inr ⟨_, back, turn, .up q t b⟩, ?_⟩
        rw [o']; simp [Ring.seen, Pat.place, Pat.up, Pat.down, up_turn, c, d]

/-- Every pair of faces in the list comes up. -/
theorem find : ∀ (n : Nat) (p q : Pat), p.sheets ≤ n → ∀ {T e}, T ∈ p.tris true → On e T →
    ∃ s, Reach ⟨p, q⟩ s ∧ s.seen = e
  | 0, p, _, le, _, _, _, _ => absurd (sheets_pos p) (by omega)
  | _ + 1, .sheet _ _, _, _, _, _, m, _ => absurd m (List.not_mem_nil _)
  | n + 1, .pile t b, q, le, T, e, m, o => by
    have ht := sheets_pos t
    have hb := sheets_pos b
    simp only [Pat.sheets] at le
    have goT : Reach ⟨.pile t b, q⟩ ⟨t.turn, .pile b q.turn⟩ := .step .stay (.down t b q)
    have goB : Reach ⟨.pile t b, q⟩ ⟨b.turn, .pile q.turn t⟩ :=
      .step (.step (.step .stay (.around _ _)) (.up q t b)) (.around _ _)
    have seeT : Ring.seen ⟨t.turn, .pile b q.turn⟩ = t.place false := by
      simp [Ring.seen, Pat.place, up_turn, down_turn]
    have seeB : Ring.seen ⟨b.turn, .pile q.turn t⟩ = b.place false := by
      simp [Ring.seen, Pat.place, up_turn, down_turn]
    simp only [Pat.tris, List.mem_append, List.mem_singleton] at m
    rcases m with m | m | m
    · obtain ⟨T', m, o'⟩ := tris_turn b _ T m
      obtain ⟨s, r, e⟩ := find n b.turn (.pile q.turn t) (by rw [sheets_turn]; omega) m ((o' _).1 o)
      exact ⟨s, reach_trans goB r, e⟩
    · obtain ⟨T', m, o'⟩ := tris_turn t _ T m
      obtain ⟨s, r, e⟩ := find n t.turn (.pile b q.turn) (by rw [sheets_turn]; omega) m ((o' _).1 o)
      exact ⟨s, reach_trans goT r, e⟩
    · rw [m] at o
      rcases o with o | o | o
      · exact ⟨_, .stay, by rw [o]; simp [Ring.seen, Pat.place]⟩
      · exact ⟨_, goT, by rw [o]; exact seeT⟩
      · exact ⟨_, goB, by rw [o]; exact seeB⟩

/-- **The ring shows exactly the pairs of faces in the list.** -/
theorem shows_iff {r : Ring} (good : r.Painted) (e) : r.Shows e ↔ ∃ s, Reach r s ∧ s.seen = e := by
  constructor
  · rintro (h | ⟨T, m, o⟩)
    · exact ⟨r, .stay, h.symm⟩
    · obtain ⟨p, q⟩ := r
      rcases List.mem_append.1 m with m | m
      · obtain ⟨s, r, e⟩ := find _ q p (Nat.le_refl _) m o
        exact ⟨s, reach_trans (.step .stay (.around p q)) r, e⟩
      · exact find _ p q (Nat.le_refl _) m o
  · rintro ⟨s, h, w⟩
    exact ((kept good h).shows e).1 (.inl w.symm)

/-- **The ring is the puzzle of its triangles.** -/
theorem ring_is {P : Type} {r : Ring} (good : r.Painted) {name : Nat × Nat → P}
    (apart : ∀ e f, r.Shows e → r.Shows f → name e = name f → e = f) {Z : Puzzle P}
    (all : ∀ z, ∃ e, r.Shows e ∧ name e = z)
    (moves : ∀ z w, Z.move z w ↔ ∃ e f, Joined r.tris e f ∧ name e = z ∧ name f = w) :
    (r.mech name).Is Z := by
  have here : ∀ s : (r.mech name).State, r.Shows s.1.seen := fun s =>
    (shows_iff good _).2 ⟨s.1, s.2, rfl⟩
  refine ⟨fun z => ?_, fun s k z => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨e, h, rfl⟩ := all z
    obtain ⟨s, h', rfl⟩ := (shows_iff good e).1 h
    exact ⟨⟨s, h'⟩, rfl⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | @still k b c _ h e ih => rw [e]; exact ih
    | @turn k b c _ h e ih =>
      refine .move ih ((moves _ _).2 ⟨b.1.seen, c.1.seen, ?_, rfl, rfl⟩)
      have K := kept good b.2
      rcases step_joined (show Step b.1 c.1 from h) K.painted with w | w
      · exact absurd (by simp only [Ring.mech, w]) e
      · exact (K.joined _ _).1 w
  · induction h with
    | stay => exact ⟨s, .stay, rfl⟩
    | @move k z w _ m ih =>
      obtain ⟨t, p, hz⟩ := ih
      obtain ⟨e, f, j, he, hf⟩ := (moves _ _).1 m
      have K := kept good t.2
      have back : ∀ {e f}, Joined r.tris e f → r.Shows e := by
        rintro e f ⟨_, T, m, a, _⟩
        exact .inr ⟨T, m, a⟩
      have e0 : e = t.1.seen := apart _ _ (back j) (here t) (he.trans hz.symm)
      have f0 : r.Shows f := by
        obtain ⟨_, T, m, _, b⟩ := j
        exact .inr ⟨T, m, b⟩
      have j' : Joined t.1.tris t.1.seen f := (K.joined _ _).2 (e0 ▸ j)
      obtain ⟨u, flex, hu⟩ := joined_flex K.painted j'
      have seen : ∀ v : (r.mech name).State, v.1.seen = f → (r.mech name).look v = w :=
        fun v h => by rw [← hf, ← h]; rfl
      have new : name f ≠ name t.1.seen := fun h => j'.1 (apart _ _ f0 (here t) h).symm
      rcases flex with h | ⟨m, h, e1, h'⟩
      · refine ⟨⟨u, .step t.2 h⟩, .turn p h ?_, seen _ hu⟩
        show name u.seen ≠ name t.1.seen
        rw [hu]; exact new
      · let v : (r.mech name).State := ⟨m, .step t.2 h⟩
        refine ⟨⟨u, .step v.2 h'⟩, .turn (.still (c := v) p h ?_) h' ?_, seen _ hu⟩
        · show name m.seen = name t.1.seen
          rw [e1]
        · show name u.seen ≠ name m.seen
          rw [hu, e1]; exact new
