-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## Which parts touch -/

section Touch

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

/-- Between two lanes there is only the long pocket of the slider that moves. -/
theorem Rule.Pocket.odd {e : Rule n} {i : Fin n} {d : Int} (h : e.Pocket i d) (o : d % 2 = 1) :
    i = e.who ∧ d = 2 * (e.low : Int) + 1 := by
  by_cases w : i = e.who
  · have := h.1 w
    exact ⟨w, by omega⟩
  · obtain ⟨k, hk, _⟩ := h.2 w
    omega

/-- A slider that stands in its slot stays in its own rows. -/
theorem slider_rows {i : Fin n} {o x y z : Int} (o0 : 0 ≤ o) (o1 : o ≤ 2 * (T.m i : Int) - 2)
    (h : T.slider i x (y - o) z) :
    T.row i - 2 * (T.m i : Int) < y ∧ y < T.row i + 2 * (T.m i : Int) ∧ 0 ≤ z ∧ z ≤ 1 := by
  obtain ⟨d0, d1, h | h⟩ := h
  · have := h.1
    omega
  · have := h.1
    omega

theorem sliders_apart {i j : Fin n} (ij : i ≠ j) {b c : Int} (b0 : 0 ≤ b)
    (b1 : b ≤ 2 * (T.m i : Int) - 2) (c0 : 0 ≤ c) (c1 : c ≤ 2 * (T.m j : Int) - 2) (u v : Int) :
    Apart (T.slider i) ⟨0, b, u⟩ (T.slider j) ⟨0, c, v⟩ := by
  intro x y z h g
  have h := slider_rows b0 b1 h
  have g := slider_rows c0 c1 g
  exact ij (same_row h.1 h.2.1 g.1 g.2.1)

theorem slider_card {i : Fin n} {b : Int} (b0 : 0 ≤ b) (b1 : b ≤ 2 * (T.m i : Int) - 2)
    (u : Int) : Apart (T.slider i) ⟨0, b, 0⟩ (T.card on) ⟨0, 0, u⟩ := by
  intro x y z h g
  have h := slider_rows b0 b1 h
  have := T.low i
  obtain ⟨_, _, _, g⟩ := g
  simp only at g
  omega

/-- The foot of the bar needs a hole in the card when the bar is down. -/
theorem bar_card {X h : Int} (hh : h = 0 ∨ h = 1) (x0 : 0 ≤ X) (x1 : X ≤ 3 * (T.E : Int) + 1) :
    Apart T.bar ⟨X, 0, h⟩ (T.card on) ⟨0, 0, 0⟩ ↔
      (h = 0 → ∃ j : Fin T.E, on j ∧ X = 3 * (j.val : Int)) := by
  constructor
  · intro ap h0
    subst h0
    refine Classical.byContradiction fun no => ?_
    refine ap X (-1) 0 (.inr (.inl ⟨by simp only; omega, by simp, .inl (by simp)⟩))
      ⟨by simp, by simp only; omega, by simp only; omega,
        .inr ⟨by simp, fun j oj e => no ⟨j, oj, ?_⟩⟩⟩
    simp only at e
    omega
  · intro hole x y z b c
    obtain ⟨z0, _, _, c⟩ := c
    simp only at z0 c
    rcases b with b | b | ⟨i, b⟩
    · simp only at b
      omega
    · simp only at b
      have h0 : h = 0 := by omega
      obtain ⟨j, oj, e⟩ := hole h0
      rcases c with c | ⟨_, c⟩
      · omega
      · exact c j oj (by omega)
    · simp only at b
      have := T.low i
      have := T.pos i
      omega

/-- A slider and the bar can only meet at the prong of this slider. -/
theorem meet {i : Fin n} {o X h x y z : Int} (hh : 0 ≤ h) (o0 : 0 ≤ o)
    (o1 : o ≤ 2 * (T.m i : Int) - 2) (s : T.slider i (x - 0) (y - o) (z - 0))
    (b : T.bar (x - X) (y - 0) (z - h)) :
    y = T.row i ∧ ((x = X ∧ (z = h ∨ z = h + 1)) ∨ (x = X + 1 ∧ z = h)) := by
  rw [Int.sub_zero] at s b
  rw [Int.sub_zero] at s
  have s := slider_rows o0 o1 s
  have := T.low i
  rcases b with b | b | ⟨k, yk, b⟩
  · omega
  · omega
  · have := T.pos k
    have e : i = k := same_row (y := y) s.1 s.2.1 (by omega) (by omega)
    subst e
    exact ⟨yk, by omega⟩

/-- While the bar is up, each slider stands at one of its places. -/
theorem slider_bar_up {i : Fin n} {o X : Int} (o0 : 0 ≤ o) (o1 : o ≤ 2 * (T.m i : Int) - 2)
    (x0 : 0 ≤ X) (x1 : X ≤ 3 * (T.E : Int)) :
    Apart (T.slider i) ⟨0, o, 0⟩ T.bar ⟨X, 0, 1⟩ ↔ o % 2 = 0 := by
  constructor
  · intro ap
    refine Classical.byContradiction fun odd => ?_
    have wall : ∀ x : Int, 0 ≤ x → x ≤ 3 * (T.E : Int) + 1 → x % 3 ≠ 0 →
        T.slider i (x - 0) (T.row i - o) (1 - 0) := fun x h0 h1 h3 =>
      ⟨by omega, by omega, .inr ⟨rfl, by omega, by omega, by omega, fun j e _ => by omega⟩⟩
    by_cases h3 : X % 3 = 0
    · exact ap (X + 1) (T.row i) 1 (wall (X + 1) (by omega) (by omega) (by omega))
        (.inr (.inr ⟨i, by simp only; omega, .inr ⟨by simp only; omega, rfl⟩⟩))
    · exact ap X (T.row i) 1 (wall X x0 (by omega) h3)
        (.inr (.inr ⟨i, by simp only; omega, .inl ⟨by simp only; omega, .inl rfl⟩⟩))
  · intro even x y z s b
    obtain ⟨e, h⟩ := meet (X := X) (h := 1) (by omega) o0 o1 s b
    subst e
    obtain ⟨_, _, s | s⟩ := s
    · have := s.1
      simp only at this
      omega
    · have := s.2.2.2.1
      simp only at this
      omega

/-- While the bar is down at dock `j`, each slider stands at a pocket of this dock. -/
theorem slider_bar_down {i : Fin n} {o : Int} (j : Fin T.E) (o0 : 0 ≤ o)
    (o1 : o ≤ 2 * (T.m i : Int) - 2) :
    Apart (T.slider i) ⟨0, o, 0⟩ T.bar ⟨3 * (j.val : Int), 0, 0⟩ ↔ (T.rule j).Pocket i o := by
  have hj := j.isLt
  have hi := i.isLt
  have d : T.row i - (T.row i - o) = o := by omega
  constructor
  · intro ap
    refine Classical.byContradiction fun no => ?_
    refine ap (3 * (j.val : Int)) (T.row i) 0
      ⟨by simp only; omega, by simp only; omega, .inl ⟨rfl, by simp only; omega,
        by simp only; omega, fun k hk => ?_⟩⟩
      (.inr (.inr ⟨i, by simp only; omega, .inl ⟨by simp only; omega, .inl rfl⟩⟩))
    simp only at hk
    have e : k = j := Fin.ext (by omega)
    simp only
    rwa [d, e]
  · intro pocket x y z s b
    obtain ⟨e, h⟩ := meet (X := 3 * (j.val : Int)) (h := 0) (by omega) o0 o1 s b
    subst e
    obtain ⟨_, _, s | s⟩ := s
    · obtain ⟨_, _, _, s⟩ := s
      simp only [d] at s
      exact s j (by omega) pocket
    · obtain ⟨z1, _, _, odd, s⟩ := s
      simp only [d] at s odd z1
      obtain ⟨w, e⟩ := pocket.odd odd
      exact s j (by omega) w e

end Touch

/-! ## All arrangements -/

/-- The numbers that describe an arrangement: how far each slider has moved, where the bar is
along the tray and whether the bar is up, `h = 1`, or down, `h = 0`. -/
structure State (n : Nat) where
  o : Fin n → Int
  X : Int
  h : Int

/-- The places of the parts. The bar is shifted as a whole, so it stays level. -/
def arr {n : Nat} (t : State n) : Part n → Place
  | .slider i => ⟨0, t.o i, 0⟩
  | .bar => ⟨t.X, 0, t.h⟩
  | .card => ⟨0, 0, 0⟩

/-- The shapes of the parts in the tray `T` with the card `on`. -/
def Tray.shape {n : Nat} (T : Tray n) (on : Fin T.E → Prop) : Part n → Cells :=
  parts T.slider T.bar (T.card on)

/-- The conditions for an arrangement. Either the bar is up and every slider stands at a place, or
the bar is down at a dock that is switched on and every slider stands at a pocket of this dock. -/
structure Ok {n : Nat} (T : Tray n) (on : Fin T.E → Prop) (t : State n) : Prop where
  o0 : ∀ i, 0 ≤ t.o i
  o1 : ∀ i, t.o i ≤ 2 * (T.m i : Int) - 2
  x0 : 0 ≤ t.X
  x1 : t.X ≤ 3 * (T.E : Int) + 1
  x2 : ∀ _ : Fin n, t.X ≤ 3 * (T.E : Int)
  held : (t.h = 1 ∧ ∀ i, t.o i % 2 = 0) ∨
    (t.h = 0 ∧ ∃ j : Fin T.E, on j ∧ t.X = 3 * (j.val : Int) ∧ ∀ i, (T.rule j).Pocket i (t.o i))

theorem place_eq {p : Place} {x y z : Int} (hx : p.x = x) (hy : p.y = y) (hz : p.z = z) :
    p = ⟨x, y, z⟩ := by
  cases p
  cases hx
  cases hy
  cases hz
  rfl

theorem ok_legal {n : Nat} {T : Tray n} {on : Fin T.E → Prop} {t : State n} (ok : Ok T on t) :
    Legal T.room (T.shape on) (arr t) := by
  have hh : t.h = 0 ∨ t.h = 1 := by rcases ok.held with h | h <;> omega
  have sb : ∀ i, Apart (T.slider i) ⟨0, t.o i, 0⟩ T.bar ⟨t.X, 0, t.h⟩ := by
    intro i
    rcases ok.held with ⟨h, even⟩ | ⟨h, j, _, e, pockets⟩
    · rw [h]
      exact (slider_bar_up (ok.o0 i) (ok.o1 i) ok.x0 (ok.x2 i)).2 (even i)
    · rw [h, e]
      exact (slider_bar_down j (ok.o0 i) (ok.o1 i)).2 (pockets i)
  have bc : Apart T.bar ⟨t.X, 0, t.h⟩ (T.card on) ⟨0, 0, 0⟩ := by
    refine (bar_card hh ok.x0 ok.x1).2 fun h0 => ?_
    rcases ok.held with ⟨h, _⟩ | ⟨_, j, oj, e, _⟩
    · omega
    · exact ⟨j, oj, e⟩
  have sc : ∀ i, Apart (T.slider i) ⟨0, t.o i, 0⟩ (T.card on) ⟨0, 0, 0⟩ := fun i =>
    slider_card (ok.o0 i) (ok.o1 i) 0
  constructor
  · intro p
    cases p with
    | slider i => exact (slider_fits i _).2 ⟨rfl, rfl, ok.o0 i, ok.o1 i⟩
    | bar => exact (bar_fits _).2 ⟨rfl, hh, ok.x0, ok.x1, fun _ => ok.x2⟩
    | card => exact (card_fits _).2 rfl
  · intro p q pq
    cases p with
    | slider i =>
      cases q with
      | slider j =>
        exact sliders_apart (fun e => pq (congrArg Part.slider e)) (ok.o0 i) (ok.o1 i) (ok.o0 j) (ok.o1 j) 0 0
      | bar => exact sb i
      | card => exact sc i
    | bar =>
      cases q with
      | slider j => exact (sb j).symm
      | bar => exact absurd rfl pq
      | card => exact bc
    | card =>
      cases q with
      | slider j => exact (sc j).symm
      | bar => exact bc.symm
      | card => exact absurd rfl pq

/-- **The table of all arrangements.** The parts fit together exactly when `Ok` holds. -/
theorem legal_iff {n : Nat} {T : Tray n} {on : Fin T.E → Prop} (a : Part n → Place) :
    Legal T.room (T.shape on) a ↔ ∃ t, Ok T on t ∧ a = arr t := by
  constructor
  · rintro ⟨fit, apart⟩
    have hs := fun i => (slider_fits i _).1 (fit (.slider i))
    have hb := (bar_fits _).1 (fit .bar)
    have es : ∀ i, a (.slider i) = ⟨0, (a (.slider i)).y, 0⟩ := fun i =>
      place_eq (hs i).1 rfl (hs i).2.1
    have eb : a .bar = ⟨(a .bar).x, 0, (a .bar).z⟩ := place_eq rfl hb.1 rfl
    have ec : a .card = ⟨0, 0, 0⟩ := (card_fits _).1 (fit .card)
    have bc := apart .bar .card (fun h => nomatch h)
    have sb := fun i => apart (.slider i) .bar (fun h => nomatch h)
    refine ⟨⟨fun i => (a (.slider i)).y, (a .bar).x, (a .bar).z⟩, ?_, ?_⟩
    · rw [eb, ec] at bc
      have sb : ∀ i, Apart (T.slider i) ⟨0, (a (.slider i)).y, 0⟩ T.bar
          ⟨(a .bar).x, 0, (a .bar).z⟩ := fun i => by
        have h := sb i
        rw [es i, eb] at h
        exact h
      have down := (bar_card hb.2.1 hb.2.2.1 hb.2.2.2.1).1 bc
      have far : ∀ _ : Fin n, (a .bar).x ≤ 3 * (T.E : Int) := fun i => by
        rcases hb.2.1 with h | h
        · obtain ⟨j, _, e⟩ := down h
          have := j.isLt
          omega
        · exact hb.2.2.2.2 h i
      refine ⟨fun i => (hs i).2.2.1, fun i => (hs i).2.2.2, hb.2.2.1, hb.2.2.2.1, far, ?_⟩
      rcases hb.2.1 with h | h
      · obtain ⟨j, oj, e⟩ := down h
        refine .inr ⟨h, j, oj, e, fun i => ?_⟩
        have s := sb i
        rw [h, e] at s
        exact (slider_bar_down j (hs i).2.2.1 (hs i).2.2.2).1 s
      · refine .inl ⟨h, fun i => ?_⟩
        have s := sb i
        rw [h] at s
        exact (slider_bar_up (hs i).2.2.1 (hs i).2.2.2 hb.2.2.1 (far i)).1 s
    · funext p
      cases p with
      | slider i => exact es i
      | bar => exact eb
      | card => exact ec
  · rintro ⟨t, ok, rfl⟩
    exact ok_legal ok

