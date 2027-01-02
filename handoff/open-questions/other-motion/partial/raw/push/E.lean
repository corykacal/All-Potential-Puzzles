-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### How many resting places a puzzle needs -/

/-- The mechanism of a landscape. The part rests in a well, a push brings it to the next well, and
the player sees the position that is written on the well. -/
def snapper (S : Springs Int W) (F : Int) (look : W → P) : Mech P :=
  ⟨W, fun v w => v ≠ w ∧ S.Snap (S.height (S.well v) + F) v w, look⟩

/-- The same when one push may carry the part over several wells. -/
def carrier (S : Springs Int W) (F : Int) (look : W → P) : Mech P :=
  ⟨W, fun v w => v ≠ w ∧ S.Carry (S.height (S.well v) + F) v w, look⟩

theorem is_move {M : Mech P} {Z : Puzzle P} (h : M.Is Z) {s t : M.State} (p : M.Play s 1 t) :
    Z.move (M.look s) (M.look t) := by
  have r := (h.same s 1 (M.look t)).1 ⟨t, p, rfl⟩
  cases r with
  | move r m => cases r; exact m

theorem move_is {M : Mech P} {Z : Puzzle P} (h : M.Is Z) {s : M.State} {q : P}
    (m : Z.move (M.look s) q) : ∃ t, M.Play s 1 t ∧ M.look t = q :=
  (h.same s 1 q).2 (.move .stay m)

/-- A play with one change has a last state before the change and a first state after it. -/
theorem play_split {M : Mech P} {a c : M.State} {k : Nat} (p : M.Play a k c) : k = 1 →
    ∃ b b', M.Play a 0 b ∧ M.step b b' ∧ M.look b' ≠ M.look b ∧ M.Play b' 0 c := by
  induction p with
  | stay => intro e; exact absurd e (by decide)
  | still _ s e ih =>
    intro k
    obtain ⟨b, b', x, y, z, w⟩ := ih k
    exact ⟨b, b', x, y, z, .still w s e⟩
  | @turn k b c p s e _ =>
    intro h
    have : k = 0 := by omega
    subst this
    exact ⟨b, c, p, s, e, .stay⟩

theorem step_move {M : Mech P} {Z : Puzzle P} (h : M.Is Z) {s t : M.State} (st : M.step s t)
    (ne : M.look t ≠ M.look s) : Z.move (M.look s) (M.look t) :=
  is_move h (.turn .stay st ne)

/-- **Shelves don't help a hand that carries.** The same position may now be shown by many wells.
Still, when a move from `p` to `q` has no move back, everything one move from `q` is one move from
`p`. -/
theorem carried_shelves (S : Springs Int W) (F : Int) (look : W → P) (Z : Puzzle P)
    (is : (carrier S F look).Is Z) {p q r : P} (one : OneWay Z p q) (m : Z.move q r) :
    Z.move p r := by
  obtain ⟨s, hs⟩ := is.shows p
  obtain ⟨t, pt, ht⟩ := move_is is (s := s) (q := q) (by rw [hs]; exact one.1)
  obtain ⟨b, t0, pb, st, _, pt0⟩ := play_split pt rfl
  have hb : look b = p := (pb.same rfl).trans hs
  have ht0 : look t0 = q := (pt0.same rfl).symm.trans ht
  -- states that show `q` are not stronger than `b`
  have weak : ∀ x, look x = q → S.Carry (S.height (S.well b) + F) b x →
      S.height (S.well x) ≤ S.height (S.well b) := by
    intro x hx c
    apply Classical.byContradiction
    intro no
    have ne : look b ≠ look x := by
      intro e; rw [hb, hx] at e; rw [e] at one; exact Z.changes _ one.1
    have := step_move is (s := x) (t := b) ⟨fun e => ne (by rw [e]),
      (c.mono (by show _ + F ≤ _ + F; omega)).back⟩ ne
    have this : Z.move (look x) (look b) := this
    rw [hx, hb] at this
    exact one.2 this
  have reach : ∀ {k x}, (carrier S F look).Play t0 k x → k = 0 →
      look x = q ∧ S.Carry (S.height (S.well b) + F) b x := by
    intro k x pl
    induction pl with
    | stay => exact fun _ => ⟨ht0, st.2⟩
    | @still k x y _ s e ih =>
      intro z
      obtain ⟨hx, c⟩ := ih z
      have w := weak x hx c
      exact ⟨e.trans hx, c.join (s.2.mono (by show _ + F ≤ _ + F; omega))⟩
    | turn => exact fun z => absurd z (Nat.succ_ne_zero _)
  obtain ⟨u, pu, hu⟩ := move_is is (s := t0) (q := r) (by
    show Z.move (look t0) r; rw [ht0]; exact m)
  obtain ⟨x, y, px, sy, _, py⟩ := play_split pu rfl
  obtain ⟨hx, c⟩ := reach px rfl
  have w := weak x hx c
  have hy : look y = r := (py.same rfl).symm.trans hu
  have cy := c.join (sy.2.mono (by show _ + F ≤ S.height (S.well b) + F; omega))
  have rp : r ≠ p := fun e => one.2 (e ▸ m)
  have ne : look y ≠ look b := by rw [hy, hb]; exact rp
  have := step_move is (s := b) (t := y) ⟨fun e => ne (by rw [e]), cy⟩ ne
  have this : Z.move (look b) (look y) := this
  rwa [hb, hy] at this

/-- All numbers below `n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_length : ∀ n, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

theorem fins_all : ∀ n (i : Fin n), i ∈ fins n
  | n + 1, ⟨0, _⟩ => List.mem_cons_self _ _
  | n + 1, ⟨i + 1, h⟩ => List.mem_cons_of_mem _
      (List.mem_map.2 ⟨⟨i, by omega⟩, fins_all n _, rfl⟩)

theorem fins_nodup : ∀ n, (fins n).Nodup
  | 0 => .nil
  | n + 1 => by
    refine .cons ?_ ?_
    · intro a h e
      obtain ⟨b, _, hb⟩ := List.mem_map.1 h
      rw [← hb] at e
      exact absurd (congrArg Fin.val e) (by simp)
    · refine List.pairwise_map.2 ((fins_nodup n).imp ?_)
      intro a b ne e
      exact ne (Fin.ext (by have := congrArg Fin.val e; simpa using this))

theorem nodup_length {α : Type} : ∀ (l m : List α), l.Nodup → (∀ a, a ∈ l → a ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, nd, sub => by
    obtain ⟨s, t, e⟩ := List.append_of_mem (sub a (List.mem_cons_self _ _))
    cases nd with
    | cons h nd =>
      have := nodup_length l (s ++ t) nd (by
        intro b hb
        have := sub b (List.mem_cons_of_mem _ hb)
        rw [e] at this
        rcases List.mem_append.1 this with x | x
        · exact List.mem_append_left _ x
        · rcases List.mem_cons.1 x with x | x
          · exact absurd x.symm (h b hb)
          · exact List.mem_append_right _ x)
      rw [e]
      simp only [List.length_append, List.length_cons] at this ⊢
      omega

/-- The positions of `l` meet every circle of one-way moves. -/
def Meets (l : List P) (Z : Puzzle P) : Prop :=
  ∀ p, ¬ Trail (fun p q => OneWay Z p q ∧ ¬ p ∈ l ∧ ¬ q ∈ l) p p

/-- Few wells give few positions that meet every circle. -/
theorem meets_of_wells {n k : Nat} [Listed W] (Z : Puzzle (Fin n)) (S : Springs Int W) (F : Int)
    (look : W → Fin n) (few : size W ≤ n + k) (is : (snapper S F look).Is Z) :
    ∃ l : List (Fin n), l.length ≤ k ∧ Meets l Z := by
  have sh : ∀ p, ∃ w, look w = p := is.shows
  let one : Fin n → W := fun p => (sh p).choose
  have hone : ∀ p, look (one p) = p := fun p => (sh p).choose_spec
  have dec : ∀ p, Decidable (∃ w, look w = p ∧ w ≠ one p) := fun _ => Classical.propDecidable _
  let two : Fin n → W := fun p => if h : ∃ w, look w = p ∧ w ≠ one p then h.choose else one p
  let l := (fins n).filter fun p => decide (∃ w, look w = p ∧ w ≠ one p)
  have mem : ∀ p, p ∈ l ↔ ∃ w, look w = p ∧ w ≠ one p := by
    intro p; simp [l, List.mem_filter, fins_all]
  have htwo : ∀ p, p ∈ l → look (two p) = p ∧ two p ≠ one p := by
    intro p h
    have h := (mem p).1 h
    show look (if h : _ then _ else _) = p ∧ (if h : _ then _ else _) ≠ one p
    rw [dif_pos h]; exact h.choose_spec
  have alone : ∀ p, ¬ p ∈ l → ∀ w, look w = p → w = one p := fun p h w e =>
    Classical.byContradiction fun ne => h ((mem p).2 ⟨w, e, ne⟩)
  refine ⟨l, ?_, ?_⟩
  · have nd : ((fins n).map one ++ l.map two).Nodup := by
      refine List.pairwise_append.2 ⟨List.pairwise_map.2 ((fins_nodup n).imp ?_),
        List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ ((fins_nodup n).filter _)), ?_⟩
      · intro a b ne e; exact ne (by rw [← hone a, e, hone b])
      · intro a b ha hb ne e; exact ne (by rw [← (htwo a ha).1, e, (htwo b hb).1])
      · intro a ha b hb e
        obtain ⟨p, _, hp⟩ := List.mem_map.1 ha
        obtain ⟨q, hq, hq'⟩ := List.mem_map.1 hb
        have pq : p = q := by rw [← hone p, hp, e, ← hq', (htwo q hq).1]
        exact (htwo q hq).2 (by rw [hq', ← e, ← hp, pq])
    have := nodup_length _ (Listed.all : List W) nd fun _ _ => Listed.complete _
    rw [List.length_append, List.length_map, List.length_map, fins_length] at this
    have few : (Listed.all : List W).length ≤ n + k := few
    omega
  · intro p t
    refine trail_drop (top := fun p => S.height (S.well (one p)) + F) ?_ t (Int.le_refl _)
    intro p q ⟨⟨a, b⟩, hp, hq⟩
    obtain ⟨c, pl, hc⟩ := move_is is (s := one p) (q := q) (by
      show Z.move (look (one p)) q; rw [hone]; exact a)
    obtain ⟨x, y, px, st, _, py⟩ := play_split pl rfl
    have ex : x = one p := alone p hp x ((px.same rfl).trans (hone p))
    have ey : y = one q := alone q hq y ((py.same rfl).symm.trans hc)
    rw [ex, ey] at st
    refine oneway_drop (top := fun w => S.height (S.well w) + F) st.2 fun back => b ?_
    have pq : p ≠ q := fun e => Z.changes p (by rw [← e] at a; exact a)
    have := step_move is (s := one q) (t := one p) ⟨fun e => st.1 e.symm, back⟩
      (by show look _ ≠ look _; rw [hone, hone]; exact pq)
    have this : Z.move (look (one q)) (look (one p)) := this
    rwa [hone, hone] at this

instance sumListed {A B : Type} [Listed A] [Listed B] : Listed (A ⊕ B) where
  all := (Listed.all : List A).map .inl ++ (Listed.all : List B).map .inr
  complete := by
    intro x
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.2 ⟨a, Listed.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.2 ⟨b, Listed.complete b, rfl⟩)

instance finListed (n : Nat) : Listed (Fin n) := ⟨fins n, fins_all n⟩

/-- One high shelf for every position that meets the circles is enough. -/
theorem wells_of_meets {n : Nat} (Z : Puzzle (Fin n)) (l : List (Fin n)) (meets : Meets l Z) :
    ∃ (S : Springs Int (Fin n ⊕ Fin l.length)) (F : Int) (look : Fin n ⊕ Fin l.length → Fin n),
      (snapper S F look).Is Z := by
  let W := Fin n ⊕ Fin l.length
  let look : W → Fin n := fun w => match w with
    | .inl p => p
    | .inr j => l[j.val]
  let Src : W → Prop := fun w => match w with
    | .inl p => ¬ p ∈ l
    | .inr _ => True
  let Low : W → Prop := fun w => ∃ p, w = .inl p
  let r : W → W → Prop := fun v w => look v = look w ∨ (Z.move (look v) (look w) ∧ Src v ∧ Low w)
  let o : W → W → Prop := fun v w => r v w ∧ ¬ r w v
  have ostep : ∀ v w, o v w → Z.move (look v) (look w) ∧ Src v ∧ Low w := fun v w ⟨a, b⟩ =>
    a.resolve_left fun e => b (Or.inl e.symm)
  have ends : ∀ v w, Trail o v w → Src v ∧ Low w := by
    intro v w t
    induction t with
    | one h => exact (ostep _ _ h).2
    | more _ h ih => exact ⟨ih.1, (ostep _ _ h).2.2⟩
  have down : ∀ v w, Trail o v w → ∀ p q, v = .inl p → w = .inl q → ¬ q ∈ l →
      Trail (fun p q => OneWay Z p q ∧ ¬ p ∈ l ∧ ¬ q ∈ l) p q := by
    have single : ∀ (p q : Fin n) (v w : W), v = .inl p → w = .inl q → o v w → ¬ q ∈ l →
        OneWay Z p q ∧ ¬ p ∈ l ∧ ¬ q ∈ l := by
      intro p q v w ev ew h hq
      have s := ostep v w h
      subst ev ew
      exact ⟨⟨s.1, fun b => h.2 (Or.inr ⟨b, hq, p, rfl⟩)⟩, s.2.1, hq⟩
    intro v w t
    induction t with
    | one h =>
      intro p q e e' hq
      exact .one (single p q _ _ e e' h hq)
    | @more y w t h ih =>
      intro p q e e' hq
      obtain ⟨y', ey⟩ := (ends _ _ t).2
      have s := single y' q _ _ ey e' h hq
      exact .more (ih p y' e ey s.2.1) s
  have calm : ∀ w, ¬ Trail o w w := by
    intro w t
    obtain ⟨a, p, e⟩ := ends w w t
    rw [e] at a
    exact meets p (down w w t p p e e a)
  obtain ⟨E, m, low, high, fall⟩ := falling o calm
  obtain ⟨S, F, _, law⟩ := humps_play r E m low high fun v w a b => fall v w ⟨a, b⟩
  have go : ∀ v w, v ≠ w → r v w → (snapper S F look).step v w := fun v w ne h =>
    ⟨ne, (law v w ne).2 h⟩
  refine ⟨S, F, look, fun p => ⟨.inl p, rfl⟩, fun s k q => ⟨?_, ?_⟩⟩
  · intro ⟨t, p, e⟩
    rw [← e]
    clear e
    induction p with
    | stay => exact .stay
    | @still k b c _ _ e ih => rw [e]; exact ih
    | @turn k b c _ h e ih =>
      refine .move ih ?_
      rcases (law b c h.1).1 h.2 with x | x
      · exact absurd x.symm e
      · exact x.1
  · intro route
    induction route with
    | stay => exact ⟨s, .stay, rfl⟩
    | @move k q u _ mv ih =>
      obtain ⟨t, p, e⟩ := ih
      have e : look t = q := e
      obtain ⟨t', src, e'⟩ : ∃ t', Src t' ∧ look t' = q := by
        by_cases h : q ∈ l
        · obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
          exact ⟨.inr ⟨j, hj⟩, trivial, e⟩
        · exact ⟨.inl q, h, rfl⟩
      have p' : (snapper S F look).Play s k t' := by
        by_cases same : t = t'
        · rw [← same]; exact p
        · exact .still p (go t t' same (Or.inl (e.trans e'.symm))) (e'.trans e.symm)
      have ne : look (.inl u) ≠ look t' := by
        intro x
        have x : u = look t' := x
        rw [e'] at x
        rw [x] at mv
        exact Z.changes _ mv
      refine ⟨.inl u, .turn p' (go t' (.inl u) (fun x => ne (by rw [x])) (Or.inr ⟨?_, src, u, rfl⟩))
        ne, rfl⟩
      show Z.move (look t') u
      rw [e']; exact mv

/-- **The exact number of resting places.** One landscape and a hand of limited work play a puzzle
with `n` positions with at most `n + k` wells exactly when some `k` positions meet every circle of
one-way moves. -/
theorem wells_iff {n k : Nat} (Z : Puzzle (Fin n)) :
    (∃ (W : Type) (_ : Listed W) (S : Springs Int W) (F : Int) (look : W → Fin n),
      size W ≤ n + k ∧ (snapper S F look).Is Z) ↔
    ∃ l : List (Fin n), l.length ≤ k ∧ Meets l Z := by
  constructor
  · intro ⟨W, _, S, F, look, few, is⟩
    exact meets_of_wells Z S F look few is
  · intro ⟨l, short, meets⟩
    obtain ⟨S, F, look, is⟩ := wells_of_meets Z l meets
    refine ⟨_, inferInstance, S, F, look, ?_, is⟩
    show (((fins n).map Sum.inl ++ (fins l.length).map Sum.inr : List (Fin n ⊕ Fin l.length))).length
      ≤ _
    rw [List.length_append, List.length_map, List.length_map, fins_length, fins_length]
    omega

/-- **One landscape plays every finite puzzle**, also with one-way moves, when a position may have
two resting places. There are at most `2 n` wells and there is no latch. -/
theorem every_puzzle {n : Nat} (Z : Puzzle (Fin n)) :
    ∃ (W : Type) (_ : Listed W) (S : Springs Int W) (F : Int) (look : W → Fin n),
      size W ≤ n + n ∧ (snapper S F look).Is Z := by
  refine (wells_iff Z).2 ⟨fins n, Nat.le_of_eq (fins_length n), fun p t => ?_⟩
  have : ∀ q, ¬ Trail (fun p q => OneWay Z p q ∧ ¬ p ∈ fins n ∧ ¬ q ∈ fins n) p q := by
    intro q t
    cases t with
    | one h => exact h.2.1 (fins_all _ _)
    | more _ h => exact h.2.1 (fins_all _ _)
  exact this p t
