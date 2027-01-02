-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### Any number of turns -/

/-- A slide of the old parts is played in the upright box. First the lifter goes up if the plate `l`
is to come out, and otherwise it goes down. -/
theorem lift_slide (K : Keeps Old New l b) {x : Q ⊕ Extra → Place} (hx : Rest New (-1) x)
    {c : Q → Place} (h : Slid Old (old x) c) (held : Held l b (old x) c) :
    ∃ x' y, old x' = old x ∧ (x' = x ∨ Turn New (-1) x x') ∧ Rest New (-1) y ∧ old y = c ∧
      (y = x' ∨ Turn New (-1) x' y) := by
  obtain ⟨ha, hc, S, push⟩ := h
  by_cases some : ∃ q, S q
  case neg =>
    have e : old x = c := by
      obtain ⟨d, -, -, rest⟩ := push
      exact funext fun q => (rest q fun hq => some ⟨q, hq⟩).symm
    exact ⟨x, x, rfl, .inl rfl, hx, e, .inl rfl⟩
  case pos =>
    obtain ⟨e, ex, -, he⟩ := top_of_rest K hx
    have key : ∀ e', (e' = true → In (old x) b) → (e' = true → In c b) →
        (In (old x) l → ¬ In c l → e' = true) →
        ∃ x' y, old x' = old x ∧ (x' = x ∨ Turn New (-1) x x') ∧ Rest New (-1) y ∧ old y = c ∧
          (y = x' ∨ Turn New (-1) x' y) := by
      intro e' h1 h2 h3
      refine ⟨stand (old x) (top l (old x) e') e', stand c (top l c e') e', rfl, ?_,
        rest_top K hc h2, rfl, .inr (move_old K ha hc push some h1 h2 h3)⟩
      by_cases same : e' = e
      · rw [same]
        exact .inl ex.symm
      · refine .inr ?_
        have t := move_lifter K ha he h1 same
        rw [← ex] at t
        exact t
    by_cases out : In (old x) l ∧ ¬ In c l
    · have := held out.1 out.2
      exact key true (fun _ => this.1) (fun _ => this.2) fun _ _ => rfl
    · exact key false (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
        fun h1 h2 => absurd ⟨h1, h2⟩ out

/-- The same in the box on its head, for every slide of the old parts. -/
theorem lift_slide_up (K : Keeps Old New l b) {x : Q ⊕ Extra → Place} (hx : Rest New 1 x)
    {c : Q → Place} (h : Slid Old (old x) c) :
    ∃ x' y, old x' = old x ∧ (x' = x ∨ Turn New 1 x x') ∧ Rest New 1 y ∧ old y = c ∧
      (y = x' ∨ Turn New 1 x' y) := by
  obtain ⟨ha, hc, S, push⟩ := h
  by_cases some : ∃ q, S q
  case neg =>
    have e : old x = c := by
      obtain ⟨d, -, -, rest⟩ := push
      exact funext fun q => (rest q fun hq => some ⟨q, hq⟩).symm
    exact ⟨x, x, rfl, .inl rfl, hx, e, .inl rfl⟩
  case pos =>
    obtain ⟨e, ex, -, he⟩ := up_of_rest K hx
    have no : false = true → In (old x) b := fun h => Bool.noConfusion h
    have no' : false = true → In c b := fun h => Bool.noConfusion h
    refine ⟨stand (old x) true false, stand c true false, rfl, ?_, rest_up K hc no', rfl,
      .inr (move_old_up K ha hc push some no no')⟩
    by_cases same : false = e
    · rw [same]
      exact .inl ex.symm
    · refine .inr ?_
      have t := move_lifter_up K ha he no same
      rw [← ex] at t
      exact t

/-- Two arrangements at rest with the same old parts are joined by one turn. -/
theorem same_old (K : Keeps Old New l b) {x y : Q ⊕ Extra → Place} (hx : Rest New (-1) x)
    (hy : Rest New (-1) y) (e : old y = old x) : y = x ∨ Turn New (-1) x y := by
  obtain ⟨p, ex, ha, hp⟩ := top_of_rest K hx
  obtain ⟨q, ey, -, hq⟩ := top_of_rest K hy
  rw [e] at ey hq
  by_cases same : q = p
  · rw [same] at ey
    exact .inl (ey.trans ex.symm)
  · have t := move_lifter K ha hp hq same
    rw [← ex, ← ey] at t
    exact .inr t

theorem same_old_up (K : Keeps Old New l b) {x y : Q ⊕ Extra → Place} (hx : Rest New 1 x)
    (hy : Rest New 1 y) (e : old y = old x) : y = x ∨ Turn New 1 x y := by
  obtain ⟨p, ex, ha, hp⟩ := up_of_rest K hx
  obtain ⟨q, ey, -, hq⟩ := up_of_rest K hy
  rw [e] at ey hq
  by_cases same : q = p
  · rw [same] at ey
    exact .inl (ey.trans ex.symm)
  · have t := move_lifter_up K ha hp hq same
    rw [← ex, ← ey] at t
    exact .inr t

variable {P : Type}

/-- Turns that do not change the old parts are free. -/
theorem free_turn {g : Int} {H : (Q → Place) → (Q → Place) → Prop} (refl : ∀ a, H a a)
    (read : (Q → Place) → P) {x y : Q ⊕ Extra → Place} (e : old y = old x)
    (h : y = x ∨ Turn New g x y) :
    Run (fun a c => Turn New g a c ∧ H (old a) (old c)) (fun a => read (old a)) x 0 y := by
  rcases h with rfl | h
  · exact .stay
  · refine .one ⟨h, ?_⟩ (congrArg read e)
    rw [e]
    exact refl _

/-- Turns and slides give the same plays, if each turn is an allowed slide and each allowed slide can
be played. -/
theorem same_runs {g : Int} {H H' : (Q → Place) → (Q → Place) → Prop} (refl : ∀ a, H a a)
    (read : (Q → Place) → P)
    (down : ∀ x z, Rest New g x → Turn New g x z → H (old x) (old z) → H' (old x) (old z))
    (up : ∀ x c, Rest New g x → H' (old x) c → H (old x) c ∧
      ∃ x' y, old x' = old x ∧ (x' = x ∨ Turn New g x x') ∧ Rest New g y ∧ old y = c ∧
        (y = x' ∨ Turn New g x' y))
    (join : ∀ x y, Rest New g x → Rest New g y → old y = old x → y = x ∨ Turn New g x y)
    {x y : Q ⊕ Extra → Place} (hx : Rest New g x) (hy : Rest New g y) (k : Nat) :
    Run (fun a c => Turn New g a c ∧ H (old a) (old c)) (fun a => read (old a)) x k y ↔
      Run H' read (old x) k (old y) := by
  constructor
  · intro p
    have key : ∀ {k z}, Run (fun a c => Turn New g a c ∧ H (old a) (old c))
        (fun a => read (old a)) x k z → Rest New g z ∧ Run H' read (old x) k (old z) := by
      intro k z p
      induction p with
      | stay => exact ⟨hx, .stay⟩
      | still _ h e ih =>
        obtain ⟨_, _, _, r⟩ := h.1
        exact ⟨r, .still ih.2 (down _ _ ih.1 h.1 h.2) e⟩
      | turn _ h e ih =>
        obtain ⟨_, _, _, r⟩ := h.1
        exact ⟨r, .turn ih.2 (down _ _ ih.1 h.1 h.2) e⟩
    exact (key p).2
  · intro p
    have key : ∀ {k c}, Run H' read (old x) k c → ∃ z, Rest New g z ∧ old z = c ∧
        Run (fun a c => Turn New g a c ∧ H (old a) (old c)) (fun a => read (old a)) x k z := by
      intro k c p
      induction p with
      | stay => exact ⟨x, hx, rfl, .stay⟩
      | still _ h e ih =>
        obtain ⟨z, hz, rfl, q⟩ := ih
        obtain ⟨ok, x', y, e1, t1, hy, rfl, t2⟩ := up _ _ hz h
        refine ⟨y, hy, rfl, ?_⟩
        have q' := q.trans (free_turn (H := H) refl read e1 t1)
        rcases t2 with e2 | t2
        · rw [e2]
          exact q'
        · refine .still q' ⟨t2, ?_⟩ ?_
          · rw [e1]
            exact ok
          · show read (old y) = read (old x')
            rw [e1]
            exact e
      | turn _ h e ih =>
        obtain ⟨z, hz, rfl, q⟩ := ih
        obtain ⟨ok, x', y, e1, t1, hy, rfl, t2⟩ := up _ _ hz h
        refine ⟨y, hy, rfl, ?_⟩
        have q' := q.trans (free_turn (H := H) refl read e1 t1)
        have e' : read (old y) ≠ read (old x') := by
          rw [e1]
          exact e
        rcases t2 with e2 | t2
        · exact absurd (congrArg (fun z => read (old z)) e2) e'
        · refine .turn q' ⟨t2, ?_⟩ e'
          rw [e1]
          exact ok
    obtain ⟨z, hz, e, q⟩ := key p
    exact q.trans (free_turn refl read e.symm (join _ _ hz hy e.symm))

/-- **The chamber adds one rule.** The hand slides groups of parts in the upright box, and after each
slide the pawl falls as far as it can. A way through the arrangements at rest exists exactly if the
old parts alone can go the same way under one more rule: the plate `l` comes out only while the plate
`b` is in and stays in. The condition `H` is any further rule about the old parts that allows
standing still, and `read` is anything that is read off from the old parts. The number `k` counts how
often the reading changes. -/
theorem upright (K : Keeps Old New l b) {H : (Q → Place) → (Q → Place) → Prop}
    (refl : ∀ a, H a a) (read : (Q → Place) → P) {x y : Q ⊕ Extra → Place}
    (hx : Rest New (-1) x) (hy : Rest New (-1) y) (k : Nat) :
    Run (fun a c => Turn New (-1) a c ∧ H (old a) (old c)) (fun a => read (old a)) x k y ↔
      Run (fun a c => Slid Old a c ∧ Held l b a c ∧ H a c) read (old x) k (old y) :=
  same_runs refl read (fun _ _ hx t h => ⟨slid_of_turn K t, held_of_turn K hx t, h⟩)
    (fun _ _ hx h => ⟨h.2.2, lift_slide K hx h.1 h.2.1⟩) (fun _ _ => same_old K) hx hy k

/-- **On its head the box has its old rules.** The pawl is up and does not hinder any slide of the old
parts. -/
theorem turned_over (K : Keeps Old New l b) {H : (Q → Place) → (Q → Place) → Prop}
    (refl : ∀ a, H a a) (read : (Q → Place) → P) {x y : Q ⊕ Extra → Place}
    (hx : Rest New 1 x) (hy : Rest New 1 y) (k : Nat) :
    Run (fun a c => Turn New 1 a c ∧ H (old a) (old c)) (fun a => read (old a)) x k y ↔
      Run (fun a c => Slid Old a c ∧ H a c) read (old x) k (old y) :=
  same_runs refl read (fun _ _ _ t h => ⟨slid_of_turn K t, h⟩)
    (fun _ _ hx h => ⟨h.2, lift_slide_up K hx h.1⟩) (fun _ _ => same_old_up K) hx hy k

/-- **Turning the box over.** From every arrangement the pawl falls to a place of rest, and the old
parts stay where they are. So every arrangement of the old parts is at rest in some place of the two
new parts, upright and on its head. -/
theorem turn_over (K : Keeps Old New l b) {x : Q ⊕ Extra → Place} (h : New x) :
    (∃ y, Fall New (-1) x y ∧ Rest New (-1) y ∧ old y = old x) ∧
      ∃ y, Fall New 1 x y ∧ Rest New 1 y ∧ old y = old x := by
  obtain ⟨p, e, hx⟩ := K.stands _ h
  have h' := h
  rw [hx] at h'
  have ok := (K.fits _ _ _).1 h'
  refine ⟨⟨stand (old x) (top l (old x) e) e, ?_, rest_top K ok.1 ok.2.2, rfl⟩,
    ⟨stand (old x) true e, ?_, rest_up K ok.1 ok.2.2, rfl⟩⟩
  · have f := fall_top K h'
    rw [← hx] at f
    exact f
  · have f := fall_up K h'
    rw [← hx] at f
    exact f

/-- The pawl has one place of rest only. -/
theorem fall_unique (K : Keeps Old New l b) {g : Int} (hg : g = -1 ∨ g = 1)
    {x y z : Q ⊕ Extra → Place} (fy : Fall New g x y) (ry : Rest New g y)
    (fz : Fall New g x z) (rz : Rest New g z) : y = z := by
  have lifter : ∀ {w}, Fall New g x w → w (.inr .lifter) = x (.inr .lifter) := by
    intro w f
    induction f with
    | stay => rfl
    | drop _ _ ih => exact ih
  rcases hg with rfl | rfl
  · obtain ⟨e, ey, -, -⟩ := top_of_rest K ry
    obtain ⟨e', ez, -, -⟩ := top_of_rest K rz
    have same : e = e' := by
      have := (lifter fy).trans (lifter fz).symm
      rw [ey, ez] at this
      exact bit_inj (congrArg (fun c : Place => c.2.2) this)
    rw [fall_old fy] at ey
    rw [fall_old fz] at ez
    rw [ey, ez, same]
  · obtain ⟨e, ey, -, -⟩ := up_of_rest K ry
    obtain ⟨e', ez, -, -⟩ := up_of_rest K rz
    have same : e = e' := by
      have := (lifter fy).trans (lifter fz).symm
      rw [ey, ez] at this
      exact bit_inj (congrArg (fun c : Place => c.2.2) this)
    rw [fall_old fy] at ey
    rw [fall_old fz] at ez
    rw [ey, ez, same]

end chamber
