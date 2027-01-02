-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-! ### What follows -/

/-- **A ring adds nothing to sliding solids.** However its faces are read, also if several faces
have one color, the ring plays like a mechanism with finitely many states, and every step can be
taken back. -/
theorem adds_nothing {P : Type} {r : Ring} (good : r.Painted) (name : Nat × Nat → P) :
    (r.mech name).Small ∧ (r.mech name).Fair := by
  refine ⟨?_, fun a b h => step_back h⟩
  let F : Mech P := ⟨{e // r.Shows e}, fun e f => e = f ∨ Joined r.tris e.1 f.1, fun e => name e.1⟩
  have fin : Listed F.State := by
    let l := r.seen :: r.tris.bind fun T => [T.1, T.2.1, T.2.2]
    have full : ∀ e, r.Shows e → e ∈ l := by
      rintro e (h | ⟨T, m, o⟩)
      · rw [h]; exact List.mem_cons_self _ _
      · refine List.mem_cons_of_mem _ (List.mem_bind.2 ⟨T, m, ?_⟩)
        simpa [On] using o
    have sound : ∀ e, e ∈ l → r.Shows e := by
      intro e h
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · obtain ⟨T, m, o⟩ := List.mem_bind.1 h
        exact .inr ⟨T, m, by simpa [On] using o⟩
    exact ⟨l.attach.map fun x => ⟨x.1, sound _ x.2⟩, fun a =>
      List.mem_map.2 ⟨⟨a.1, full _ a.2⟩, List.mem_attach _ _, rfl⟩⟩
  have here : ∀ s : (r.mech name).State, r.Shows s.1.seen := fun s =>
    (shows_iff good _).2 ⟨s.1, s.2, rfl⟩
  refine ⟨F, ⟨fin⟩, fun s e => s.1.seen = e.1, Match.of_steps ?_ ?_ ?_, fun s => ⟨⟨_, here s⟩, rfl⟩,
    fun e => ?_⟩
  · intro s e h
    show name e.1 = name s.1.seen
    rw [h]
  · intro s e s' h m
    have K := kept good s.2
    have go : F.step e ⟨_, here s'⟩ := by
      rcases step_joined (show Step s.1 s'.1 from m) K.painted with w | w
      · exact .inl (Subtype.ext (h.symm.trans w.symm))
      · exact .inr (h ▸ (K.joined _ _).1 w)
    have e1 : F.look e = (r.mech name).look s := by show name e.1 = name s.1.seen; rw [h]
    have e2 : F.look ⟨_, here s'⟩ = (r.mech name).look s' := rfl
    obtain ⟨k, p, w⟩ := Mech.Play.one go
    rw [e1, e2] at w
    exact ⟨k, _, p, rfl, fun h => w.elim (·.1) fun w => absurd h w.2,
      fun h => w.elim (fun w => absurd w.2 h) (·.1)⟩
  · intro s e f h m
    have K := kept good s.2
    have e1 : F.look e = (r.mech name).look s := by show name e.1 = name s.1.seen; rw [h]
    rcases m with m | m
    · subst m
      exact ⟨0, s, .stay, h, fun _ => rfl, fun h => absurd rfl h⟩
    · obtain ⟨u, flex, hu⟩ := joined_flex K.painted ((K.joined _ _).2 (h ▸ m))
      rcases flex with w | ⟨v, w, e3, w'⟩
      · let u' : (r.mech name).State := ⟨u, .step s.2 w⟩
        have e2 : F.look f = (r.mech name).look u' := by show name f.1 = name u.seen; rw [hu]
        obtain ⟨k, p, c⟩ := Mech.Play.one (M := r.mech name) (a := s) (b := u') w
        rw [e1, e2]
        exact ⟨k, u', p, hu, fun h => c.elim (·.1) fun c => absurd h c.2,
          fun h => c.elim (fun c => absurd c.2 h) (·.1)⟩
      · let v' : (r.mech name).State := ⟨v, .step s.2 w⟩
        let u' : (r.mech name).State := ⟨u, .step v'.2 w'⟩
        have e2 : F.look f = (r.mech name).look u' := by show name f.1 = name u.seen; rw [hu]
        have e4 : (r.mech name).look v' = (r.mech name).look s := by
          show name v.seen = name s.1.seen; rw [e3]
        have start : (r.mech name).Play s 0 v' := .still .stay w e4
        obtain ⟨k, p, c⟩ := Mech.Play.one (M := r.mech name) (a := v') (b := u') w'
        rw [e1, e2, ← e4]
        have p := start.trans p
        rw [Nat.zero_add] at p
        exact ⟨k, u', p, hu, fun h => c.elim (·.1) fun c => absurd h c.2,
          fun h => c.elim (fun c => absurd c.2 h) (·.1)⟩
  · obtain ⟨s, h, w⟩ := (shows_iff good e.1).1 e.2
    exact ⟨⟨s, h⟩, w⟩

/-- Two different triangles of a tree share at most one corner. -/
theorem one_triangle {P : Type} {a : P} {l : List (Tri P)} (h : Grown a l) : ∀ {T T' e f},
    T ∈ l → T' ∈ l → e ≠ f → On e T → On f T → On e T' → On f T' → T = T' := by
  induction h with
  | start => exact fun m => absurd m (List.not_mem_nil _)
  | @grow l e0 x y _ _ _ nx ny _ ih =>
    intro T T' e f m m' n o1 o2 o3 o4
    have new : ∀ {T e f}, T ∈ l → e ≠ f → On e T → On f T → On e (e0, x, y) →
        On f (e0, x, y) → False := by
      intro T e f m n o1 o2 o3 o4
      have hx : ∀ z, On z T → z ≠ x := fun z o h => nx (h ▸ .inr ⟨T, m, o⟩)
      have hy : ∀ z, On z T → z ≠ y := fun z o h => ny (h ▸ .inr ⟨T, m, o⟩)
      rcases o3 with o3 | o3 | o3
      · rcases o4 with o4 | o4 | o4
        · exact n (o3.trans o4.symm)
        · exact hx _ o2 o4
        · exact hy _ o2 o4
      · exact hx _ o1 o3
      · exact hy _ o1 o3
    rcases List.mem_cons.1 m with r | m <;> rcases List.mem_cons.1 m' with r' | m'
    · rw [r, r']
    · exact (new m' n o3 o4 (r ▸ o1) (r ▸ o2)).elim
    · exact (new m n o1 o2 (r' ▸ o3) (r' ▸ o4)).elim
    · exact ih m m' n o1 o2 o3 o4

/-- **The exact size.** A tree of `t` triangles has `2 t + 1` positions and `3 t` moves, where a
move and its reverse are counted once. So a hexaflexagon with `n` faces shows `2 n - 3` pairs of
faces and has `3 n - 6` flexes. -/
theorem exact_size {P : Type} {t : Nat} {Z : Puzzle P} (h : TriangleTree t Z) :
    (∃ L : List P, L.Nodup ∧ L.length = 2 * t + 1 ∧ ∀ p, p ∈ L) ∧
    ∃ M : List (P × P), M.length = 3 * t ∧ M.Nodup ∧ (∀ p q, (p, q) ∈ M → (q, p) ∉ M) ∧
      ∀ p q, Z.move p q ↔ (p, q) ∈ M ∨ (q, p) ∈ M := by
  obtain ⟨a, l, h, len, all, moves⟩ := h
  have places : ∃ L : List P, L.Nodup ∧ L.length = 2 * l.length + 1 ∧
      ∀ p, p ∈ L ↔ Place a l p := by
    clear all moves len
    induction h with
    | start => exact ⟨[a], by simp, rfl, fun p => by simp [Place]⟩
    | @grow l e x y _ at' _ nx ny ne ih =>
      obtain ⟨L, d, n, h⟩ := ih
      refine ⟨x :: y :: L, ?_, by simp only [List.length_cons]; omega, fun p => ?_⟩
      · rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨ne, fun m => nx ((h x).1 m)⟩, fun m => ny ((h y).1 m), d⟩
      · rw [List.mem_cons, List.mem_cons, h]
        constructor
        · rintro (h | h | h)
          · exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inl h)⟩
          · exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inr h)⟩
          · exact place_more (l' := [_]) h
        · intro h
          rcases place_cons h with h | h | h | h
          · exact .inr (.inr h)
          · exact .inr (.inr (by rw [h]; exact at'))
          · exact .inl h
          · exact .inr (.inl h)
  have pairs : ∃ M : List (P × P), M.length = 3 * l.length ∧ M.Nodup ∧
      (∀ p q, (p, q) ∈ M → (q, p) ∉ M) ∧
      (∀ p q, (p, q) ∈ M → Place a l p ∧ Place a l q) ∧
      ∀ p q, Joined l p q ↔ (p, q) ∈ M ∨ (q, p) ∈ M := by
    clear all moves len places
    induction h with
    | start =>
      exact ⟨[], rfl, .nil, by simp, by simp, fun p q => by simp [Joined]⟩
    | @grow l e x y _ at' _ nx ny ne ih =>
      obtain ⟨M, n, d, one, inside, h⟩ := ih
      have ex : e ≠ x := fun h => nx (h ▸ at')
      have ey : e ≠ y := fun h => ny (h ▸ at')
      have out : ∀ {p q}, (p, q) ∈ M → p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y := by
        intro p q m
        obtain ⟨h, h'⟩ := inside p q m
        exact ⟨fun e => nx (e ▸ h), fun e => ny (e ▸ h), fun e => nx (e ▸ h'),
          fun e => ny (e ▸ h')⟩
      refine ⟨(e, x) :: (x, y) :: (y, e) :: M, by simp only [List.length_cons]; omega, ?_, ?_, ?_,
        ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, not_or]
        exact ⟨⟨fun h => ex h.1, fun h => ey h.1, fun m => (out m).2.2.1 rfl⟩,
          ⟨fun h => ne h.1, fun m => (out m).1 rfl⟩, fun m => (out m).2.1 rfl, d⟩
      · intro p q m m'
        simp only [List.mem_cons, Prod.mk.injEq] at m m'
        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m
        · rcases m' with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | m'
          · exact ex h.symm
          · exact ey h
          · exact ne h
          · exact (out m').1 rfl
        · rcases m' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | m'
          · exact ey h.symm
          · exact ne h.symm
          · exact ex h.symm
          · exact (out m').2.1 rfl
        · rcases m' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | m'
          · exact ne h.symm
          · exact ex h
          · exact ey h
          · exact (out m').2.2.2 rfl
        · rcases m' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | m'
          · exact (out m).1 h
          · exact (out m).2.2.1 h
          · exact (out m).2.2.2 h
          · exact one p q m m'
      · intro p q m
        have old : ∀ {z}, Place a l z → Place a ((e, x, y) :: l) z :=
          fun h => place_more (l' := [_]) h
        have px : Place a ((e, x, y) :: l) x := .inr ⟨_, List.mem_cons_self _ _, .inr (.inl rfl)⟩
        have py : Place a ((e, x, y) :: l) y := .inr ⟨_, List.mem_cons_self _ _, .inr (.inr rfl)⟩
        simp only [List.mem_cons, Prod.mk.injEq] at m
        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m
        · exact ⟨old at', px⟩
        · exact ⟨px, py⟩
        · exact ⟨py, old at'⟩
        · exact ⟨old (inside p q m).1, old (inside p q m).2⟩
      · intro p q
        have split : Joined ((e, x, y) :: l) p q ↔
            (p ≠ q ∧ On p (e, x, y) ∧ On q (e, x, y)) ∨ Joined l p q := by
          constructor
          · rintro ⟨n, T, m, o, o'⟩
            rcases List.mem_cons.1 m with rfl | m
            · exact .inl ⟨n, o, o'⟩
            · exact .inr ⟨n, T, m, o, o'⟩
          · rintro (⟨n, o, o'⟩ | ⟨n, T, m, o, o'⟩)
            · exact ⟨n, _, List.mem_cons_self _ _, o, o'⟩
            · exact ⟨n, T, List.mem_cons_of_mem _ m, o, o'⟩
        rw [split, h]
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨n, o, o'⟩ | h | h)
          · rcases o with rfl | rfl | rfl <;> rcases o' with rfl | rfl | rfl <;> simp_all
          · simp [h]
          · simp [h]
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h))
          · exact .inl ⟨ex, .inl rfl, .inr (.inl rfl)⟩
          · exact .inl ⟨ne, .inr (.inl rfl), .inr (.inr rfl)⟩
          · exact .inl ⟨ey.symm, .inr (.inr rfl), .inl rfl⟩
          · exact .inr (.inl h)
          · exact .inl ⟨ex.symm, .inr (.inl rfl), .inl rfl⟩
          · exact .inl ⟨ne.symm, .inr (.inr rfl), .inr (.inl rfl)⟩
          · exact .inl ⟨ey, .inl rfl, .inr (.inr rfl)⟩
          · exact .inr (.inr h)
  constructor
  · obtain ⟨L, d, n, h⟩ := places
    exact ⟨L, d, by rw [n, len], fun p => (h p).2 (all p)⟩
  · obtain ⟨M, n, d, one, _, h⟩ := pairs
    exact ⟨M, by rw [n, len], d, one, fun p q => (moves p q).trans (h p q)⟩
