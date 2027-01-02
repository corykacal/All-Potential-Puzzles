-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### Turns and slides -/

theorem lifter_ne : (.inr .lifter : Q ⊕ Extra) ≠ .inr .pawl := by simp

/-- Every turn slides some old parts together, or none. -/
theorem slid_of_turn (K : Keeps Old New l b) {g : Int} {x z : Q ⊕ Extra → Place}
    (h : Turn New g x z) : Slid Old (old x) (old z) := by
  obtain ⟨y, ⟨nx, ny, S, push, -⟩, fall, -⟩ := h
  rw [fall_old fall]
  obtain ⟨p, e, hx⟩ := K.stands _ nx
  obtain ⟨p', e', hy⟩ := K.stands _ ny
  rw [hx] at nx
  rw [hy] at ny
  exact ⟨((K.fits _ _ _).1 nx).1, ((K.fits _ _ _).1 ny).1, _, push_old push⟩

/-- **The pawl keeps the latch.** From an arrangement at rest in the upright box the plate `l` comes
out only while the plate `b` is in and stays in. -/
theorem held_of_turn (K : Keeps Old New l b) {x z : Q ⊕ Extra → Place} (hx : Rest New (-1) x)
    (h : Turn New (-1) x z) : Held l b (old x) (old z) := by
  obtain ⟨y, ⟨nx, ny, S, ⟨d, -, go, rest⟩, -⟩, fall, -⟩ := h
  rw [fall_old fall]
  intro lin lout
  obtain ⟨e, ex, -, -⟩ := top_of_rest K hx
  obtain ⟨p', e', ey⟩ := K.stands _ ny
  have okx := nx
  have oky := ny
  rw [ex] at okx
  rw [ey] at oky
  have okx := (K.fits _ _ _).1 okx
  have oky := (K.fits _ _ _).1 oky
  have hS : S (.inl l) := Classical.byContradiction fun no => lout (by
    show (y (.inl l)).2.1 = 1
    rw [rest _ no]
    exact lin)
  have hd : d.2.1 ≠ 0 := by
    intro zero
    refine lout ?_
    have := congrArg (fun c : Place => c.2.1) (go _ hS)
    show (y (.inl l)).2.1 = 1
    have lin' : (x (.inl l)).2.1 = 1 := lin
    simp only at this
    omega
  have still : ∀ m : Extra, y (.inr m) = x (.inr m) := by
    intro m
    refine rest _ fun hm => hd ?_
    have h2 := congrArg (fun c : Place => c.2.1) (go _ hm)
    have a1 : (x (.inr m)).2.1 = 0 := by
      rw [ex]
      cases m <;> rfl
    have a2 : (y (.inr m)).2.1 = 0 := by
      rw [ey]
      cases m <;> rfl
    simp only at h2
    omega
  have pp : p' = top l (old x) e := by
    have := still .pawl
    rw [ex, ey] at this
    exact bit_inj (congrArg (fun c : Place => c.2.2) this)
  have ee : e' = e := by
    have := still .lifter
    rw [ex, ey] at this
    exact bit_inj (congrArg (fun c : Place => c.2.2) this)
  have pt : p' = true := by
    cases p' with
    | true => rfl
    | false => exact absurd (oky.2.1 rfl).1 lout
  have et : e = true := by
    cases e with
    | true => rfl
    | false =>
      have := top_false.2 ⟨lin, rfl⟩
      rw [← pp, pt] at this
      exact Bool.noConfusion this
  exact ⟨okx.2.2 et, oky.2.2 (ee.trans et)⟩

/-- The hand moves the lifter, up or down. Nothing else changes but the pawl. -/
theorem move_lifter (K : Keeps Old New l b) {a : Q → Place} {e e' : Bool} (ha : Old a)
    (he : e = true → In a b) (he' : e' = true → In a b) (ne : e' ≠ e) :
    Turn New (-1) (stand a (top l a e) e) (stand a (top l a e') e') := by
  have ok := (rest_top K ha he).1
  have goal := rest_top K ha he'
  cases e with
  | false =>
    cases e' with
    | false => exact absurd rfl ne
    | true =>
      refine ⟨stand a true true, ⟨ok, (K.fits _ _ _).2 ⟨ha, fun h => Bool.noConfusion h, he'⟩,
        fun r => r = .inr .lifter ∨ (r = .inr .pawl ∧ top l a false = false),
        ⟨(0, 0, 1), .inr (.inr ⟨rfl, rfl, .inl rfl⟩), ?_, ?_⟩, _, .inl rfl, lifter_ne⟩, ?_, goal⟩
      · rintro r (rfl | ⟨rfl, ht⟩)
        · rfl
        · show ((0, 0, bit true) : Place) = (0 + 0, 0 + 0, bit (top l a false) + 1)
          rw [ht]
          rfl
      · intro r hr
        rcases r with q | _ | _
        · rfl
        · have ht : top l a false = true := by
            cases h : top l a false with
            | true => rfl
            | false => exact absurd (.inr ⟨rfl, h⟩) hr
          show ((0, 0, bit true) : Place) = (0, 0, bit (top l a false))
          rw [ht]
        · exact absurd (.inl rfl) hr
      · exact fall_top K ((K.fits _ _ _).2 ⟨ha, fun h => Bool.noConfusion h, he'⟩)
  | true =>
    cases e' with
    | true => exact absurd rfl ne
    | false =>
      have mid : New (stand a true false) :=
        (K.fits _ _ _).2 ⟨ha, fun h => Bool.noConfusion h, he'⟩
      refine ⟨stand a true false, ⟨ok, mid, fun r => r = .inr .lifter,
        ⟨(0, 0, -1), .inr (.inr ⟨rfl, rfl, .inr (by decide)⟩), ?_, ?_⟩, _, rfl, lifter_ne⟩,
        fall_top K mid, goal⟩
      · rintro r rfl
        rfl
      · intro r hr
        rcases r with q | _ | _
        · rfl
        · show ((0, 0, bit true) : Place) = (0, 0, bit (top l a true))
          rw [top_true]
        · exact absurd rfl hr

/-- The hand slides old parts while the lifter stays. Before `l` comes out the lifter must be up. -/
theorem move_old (K : Keeps Old New l b) {S : Q → Prop} {a c : Q → Place} {e : Bool} (ha : Old a)
    (hc : Old c) (push : Push S a c) (some : ∃ q, S q) (he : e = true → In a b)
    (he' : e = true → In c b) (up : In a l → ¬ In c l → e = true) :
    Turn New (-1) (stand a (top l a e) e) (stand c (top l c e) e) := by
  have mid : New (stand c (top l a e) e) := by
    refine (K.fits _ _ _).2 ⟨hc, fun h => ?_, he'⟩
    obtain ⟨lin, he0⟩ := top_false.1 h
    refine ⟨Classical.byContradiction fun lout => ?_, he0⟩
    have := up lin lout
    rw [he0] at this
    exact Bool.noConfusion this
  obtain ⟨q, hq⟩ := some
  exact ⟨_, ⟨(rest_top K ha he).1, mid, _, push_stand push _ _, .inl q, ⟨q, rfl, hq⟩, by simp⟩,
    fall_top K mid, rest_top K hc he'⟩

/-- On its head the box lets the lifter move while the pawl stays up. -/
theorem move_lifter_up (K : Keeps Old New l b) {a : Q → Place} {e e' : Bool} (ha : Old a)
    (he : e = true → In a b) (he' : e' = true → In a b) (ne : e' ≠ e) :
    Turn New 1 (stand a true e) (stand a true e') := by
  refine ⟨stand a true e', ⟨(rest_up K ha he).1, (rest_up K ha he').1, fun r => r = .inr .lifter,
    ⟨(0, 0, bit e' - bit e), ?_, ?_, ?_⟩, _, rfl, lifter_ne⟩, .stay, rest_up K ha he'⟩
  · cases e <;> cases e'
    · exact absurd rfl ne
    · exact .inr (.inr ⟨rfl, rfl, .inl rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl, .inr rfl⟩)
    · exact absurd rfl ne
  · rintro r rfl
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show bit e' = bit e + (bit e' - bit e)
    omega
  · intro r hr
    rcases r with q | _ | _
    · rfl
    · rfl
    · exact absurd rfl hr

/-- On its head the box lets the old parts slide as if the two new parts were not there. Only the
lifter has to be down before the plate `b` comes out. -/
theorem move_old_up (K : Keeps Old New l b) {S : Q → Prop} {a c : Q → Place} {e : Bool}
    (ha : Old a) (hc : Old c) (push : Push S a c) (some : ∃ q, S q) (he : e = true → In a b)
    (he' : e = true → In c b) : Turn New 1 (stand a true e) (stand c true e) := by
  obtain ⟨q, hq⟩ := some
  exact ⟨_, ⟨(rest_up K ha he).1, (rest_up K hc he').1, _, push_stand push _ _, .inl q,
    ⟨q, rfl, hq⟩, by simp⟩, .stay, rest_up K hc he'⟩

/-- A group slides back. -/
theorem push_back {P : Type} {S : P → Prop} {a b : P → Place} (h : Push S a b) : Push S b a := by
  obtain ⟨d, near, go, rest⟩ := h
  refine ⟨(-d.1, -d.2.1, -d.2.2), ?_, ?_, fun p hp => (rest p hp).symm⟩
  · unfold Near at near ⊢
    simp only at near ⊢
    omega
  · intro p hp
    rw [go p hp]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- **On its head the box has no one-way turns.** The pawl is up and stays out of the way, so the
hand can take every turn back. -/
theorem turn_back (K : Keeps Old New l b) {x z : Q ⊕ Extra → Place} (hx : Rest New 1 x)
    (h : Turn New 1 x z) : Turn New 1 z x := by
  obtain ⟨y, ⟨nx, ny, S, ⟨d, near, go, rest⟩, r, hr, rn⟩, fall, hz⟩ := h
  obtain ⟨e, ex, -, -⟩ := up_of_rest K hx
  obtain ⟨e', ez, -, -⟩ := up_of_rest K hz
  have same : ∀ r, r ≠ .inr .pawl → z r = y r := by
    clear hz ez e' hr rn go rest ny
    intro r rn
    induction fall with
    | stay => rfl
    | drop _ _ ih =>
      rcases r with q | _ | _
      · exact ih
      · exact absurd rfl rn
      · exact ih
  have pawl : z (.inr .pawl) = x (.inr .pawl) := by
    rw [ex, ez]
    rfl
  refine ⟨x, ⟨hz.1, nx, fun r => S r ∧ r ≠ .inr .pawl, push_back ⟨d, near, ?_, ?_⟩, r, ⟨hr, rn⟩,
    rn⟩, .stay, hx⟩
  · intro r ⟨hr, rn⟩
    rw [same r rn]
    exact go r hr
  · intro r hr
    by_cases rn : r = .inr .pawl
    · rw [rn]
      exact pawl
    · rw [same r rn]
      exact rest r fun h => hr ⟨h, rn⟩

