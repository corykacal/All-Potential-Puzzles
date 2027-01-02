import UniversalBox

/-!
# One loose bar and a punched card

WORK IN PROGRESS. Unfinished. The file has the solids, the moves, the table of all arrangements
(`legal_iff`), the theorem about plays (`Tray.plays`) and the proof that every part is one piece. It
is not proved here yet that the tray can be put together, and the theorem for lists of moves is not
stated yet. Those are the next steps.

Take a tray with `n` sliding pieces, one loose bar that lies across them and one card on the floor
of the tray. The player slides the pieces. A list of rules says which single moves are allowed. Each
rule names one piece, two neighboring places of it, and for every other piece the places where that
piece may stand meanwhile. The claim is that the tray plays exactly this list when the card has the
right holes. The tray, the pieces and the bar do not depend on the holes.

All parts are solids made of unit cubes, and they move by whole cells along the axes. No part ever
turns. So the bar stays level. This is an assumption about the tray and not a result. A bar with
room to lean can bring one end down alone and slip past a stop.

## The parts

The tray has one dock for each rule. Dock `j` is the bar position `3 j`. The bar has a foot over the
card and an L-shaped prong for each slider, a neck with a toe that points forward. The bar can
travel along the tray and can sink by one cell.

A slider has two layers. The upper layer has a lane for each place of the slider. While the bar is
up, its toes lie in these lanes, and the walls between the lanes hold every slider at its place. The
lower layer has the pockets. The bar can sink at dock `j` when the card has a hole there and every
toe is over a pocket. Dock `j` has a pocket for every place that rule `j` allows. The slider that
moves has one long pocket from its lower place to its upper place. So this slider can be pushed by
two cells while the bar is down, and the bar can come up again only when the slider stands at a
place.
-/

namespace PunchedCard

open UniversalBox (Cells Place Fits Apart Legal Slide Face Path OnePiece one_piece Walls Layer Clear
  Steps Spread Over Low lifted lift_all lifted_spread OneMove bit bit_cases bit_inj fins
  fins_complete positions positions_complete)

/-! ## Rules and their solutions -/

/-- A rule for `n` pieces. The piece `who` may go from its place `low` to the place `low + 1` and
back, while every other piece `i` stands at some place `k` with `ok i k`. -/
structure Rule (n : Nat) where
  who : Fin n
  low : Nat
  ok : Fin n → Nat → Prop

/-- The rule `e` allows the move between the positions `x` and `y`. -/
def Rule.Joins {n : Nat} (e : Rule n) (x y : Fin n → Nat) : Prop :=
  (∀ i, i ≠ e.who → y i = x i ∧ e.ok i (x i)) ∧
    ((x e.who = e.low ∧ y e.who = e.low + 1) ∨ (x e.who = e.low + 1 ∧ y e.who = e.low))

/-- A solution with exactly `k` moves from `x` to `y`. `J` says which moves are allowed. -/
inductive Route {V : Type} (J : V → V → Prop) (x : V) : Nat → V → Prop
  | stay : Route J x 0 x
  | move {k y z} : Route J x k y → J y z → Route J x (k + 1) z

/-! ## The solids

Slider `i` has the places `0` to `m i - 1`. Two neighboring places are two cells apart. Its row `y =
row i` is where the prong of the bar stands. The coordinate `d = row i - y` of a cell of the slider
says how far the slider has moved when this cell lies under the prong. So the lanes are at the even
`d`, and the slider stands at its place `k` when it has moved by `2 k`. -/

/-- The measures of a tray: the places of every slider, the rules, the rows and the length of the
bar. The sliders have room to move and do not reach each other. -/
structure Tray (n : Nat) where
  m : Fin n → Nat
  E : Nat
  rule : Fin E → Rule n
  row : Fin n → Int
  top : Int
  pos : ∀ i, 0 < m i
  inside : ∀ j, (rule j).low + 1 < m (rule j).who
  low : ∀ i, 2 * (m i : Int) ≤ row i
  high : ∀ i, row i + 2 * (m i : Int) ≤ top
  apart : ∀ i j, i.val < j.val → row i + 2 * (m i : Int) + 2 * (m j : Int) ≤ row j
  top0 : 0 ≤ top

/-- The pockets for the rule `e` in slider `i`. The slider that moves has one long pocket. Every
other slider has a pocket at each place that the rule allows. -/
def Rule.Pocket {n : Nat} (e : Rule n) (i : Fin n) (d : Int) : Prop :=
  (i = e.who → 2 * (e.low : Int) ≤ d ∧ d ≤ 2 * (e.low : Int) + 2) ∧
    (i ≠ e.who → ∃ k : Nat, d = 2 * (k : Int) ∧ e.ok i k)

section Solids

variable {n : Nat} (T : Tray n)

/-- Slider `i`. The lower layer `z = 0` is a plate with the pockets. In the upper layer `z = 1` there
is a wall between any two neighboring lanes, with one gap at each dock where this slider moves. The
gap lets the neck of the prong through and is too short for the toe. -/
def Tray.slider (i : Fin n) : Cells := fun x y z =>
  -1 ≤ T.row i - y ∧ T.row i - y ≤ 2 * (T.m i : Int) - 1 ∧
    ((z = 0 ∧ -1 - (i.val : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 1 + n - i.val ∧
        ∀ j : Fin T.E, (x = 3 * (j.val : Int) ∨ x = 3 * (j.val : Int) + 1) →
          ¬ (T.rule j).Pocket i (T.row i - y)) ∨
      (z = 1 ∧ 0 ≤ x ∧ x ≤ 3 * (T.E : Int) + 1 ∧ (T.row i - y) % 2 = 1 ∧
        ∀ j : Fin T.E, x = 3 * (j.val : Int) → i = (T.rule j).who →
          T.row i - y ≠ 2 * ((T.rule j).low : Int) + 1))

/-- The bar: a beam across all sliders, a foot at its end and one prong for each slider. -/
def Tray.bar : Cells := fun x y z =>
  (x = 0 ∧ z = 2 ∧ -1 ≤ y ∧ y ≤ T.top) ∨
  (x = 0 ∧ y = -1 ∧ (z = 0 ∨ z = 1)) ∨
  ∃ i : Fin n, y = T.row i ∧ ((x = 0 ∧ (z = 0 ∨ z = 1)) ∨ (x = 1 ∧ z = 0))

/-- The card: a flat strip with a hole at every dock `j` that is switched on. -/
def Tray.card (on : Fin T.E → Prop) : Cells := fun x y z =>
  z = 0 ∧ -1 - (n : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 2 + n ∧
    (y = -2 ∨ (y = -1 ∧ ∀ j : Fin T.E, on j → x ≠ 3 * (j.val : Int)))

/-- The empty space of the tray: a slot for the card, a slot for each slider and above them one
chamber for the bar. Everything else is solid. -/
def Tray.room : Cells := fun x y z =>
  (z = 0 ∧ -1 - (n : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 2 + n ∧ (y = -2 ∨ y = -1)) ∨
  (z = 0 ∧ ∃ i : Fin n, -1 - (i.val : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 1 + n - i.val ∧
    T.row i - 2 * (T.m i : Int) < y ∧ y < T.row i + 2 * (T.m i : Int)) ∨
  (1 ≤ z ∧ z ≤ 3 ∧ 0 ≤ x ∧ x ≤ 3 * (T.E : Int) + 1 ∧ -1 ≤ y ∧ y ≤ T.top)

end Solids

/-! ## Moves and what the player sees -/

/-- The parts in the tray: `n` sliders, the bar and the card. -/
inductive Part (n : Nat) where
  | slider (i : Fin n)
  | bar
  | card

/-- The shapes of the parts. -/
def parts {n : Nat} (sliders : Fin n → Cells) (bar card : Cells) : Part n → Cells
  | .slider i => sliders i
  | .bar => bar
  | .card => card

/-- What the sliders show. A slider that has moved by `2 k` cells shows its place `k`. Half way to
the next place it still shows `k`. -/
def shown {n : Nat} (a : Part n → Place) : Fin n → Nat := fun i => ((a (.slider i)).y / 2).toNat

/-- A play with exactly `k` visible moves in which the bar stays level. Each step slides any group
of parts together by one cell along one axis. No part turns or tilts. A step counts when it changes
what the sliders show. So a full push of a slider from one place to the next counts once. Steps of
the bar are free. -/
inductive LevelPlay {n : Nat} (room : Cells) (shape : Part n → Cells) (a : Part n → Place) :
    Nat → (Part n → Place) → Prop
  | stay : Legal room shape a → LevelPlay room shape a 0 a
  | hidden {k b c} : LevelPlay room shape a k b → Slide b c → Legal room shape c →
      shown c = shown b → LevelPlay room shape a k c
  | visible {k b c} : LevelPlay room shape a k b → Slide b c → Legal room shape c →
      shown c ≠ shown b → LevelPlay room shape a (k + 1) c

/-! ## Where the parts fit -/

section Fit

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

theorem room_floor {x y z : Int} (h : T.room x y z) : 0 ≤ z ∧ z ≤ 3 := by
  rcases h with h | h | h
  · have := h.1; omega
  · have := h.1; omega
  · omega

/-- Above the floor there is only the chamber. -/
theorem room_up {x y z : Int} (h : T.room x y z) (hz : z ≠ 0) :
    1 ≤ z ∧ z ≤ 3 ∧ 0 ≤ x ∧ x ≤ 3 * (T.E : Int) + 1 ∧ -1 ≤ y ∧ y ≤ T.top := by
  rcases h with h | h | h
  · exact absurd h.1 hz
  · exact absurd h.1 hz
  · exact h

/-- On the floor there are the slot of the card and the slots of the sliders. -/
theorem room_slot {x y : Int} (h : T.room x y 0) :
    (-1 - (n : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 2 + n ∧ (y = -2 ∨ y = -1)) ∨
      (1 ≤ y ∧ ∃ i : Fin n, -1 - (i.val : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 1 + n - i.val ∧
        T.row i - 2 * (T.m i : Int) < y ∧ y < T.row i + 2 * (T.m i : Int)) := by
  rcases h with h | h | h
  · exact .inl h.2
  · obtain ⟨_, i, h⟩ := h
    have := T.low i
    exact .inr ⟨by omega, i, h⟩
  · omega

theorem room_row {x y : Int} (h : T.room x y 0) : y = -2 ∨ y = -1 ∨ 1 ≤ y := by
  rcases room_slot h with h | ⟨h, _⟩ <;> omega

/-- The slots of two sliders share no row. -/
theorem same_row {i j : Fin n} {y : Int} (h0 : T.row i - 2 * (T.m i : Int) < y)
    (h1 : y < T.row i + 2 * (T.m i : Int)) (g0 : T.row j - 2 * (T.m j : Int) < y)
    (g1 : y < T.row j + 2 * (T.m j : Int)) : i = j := by
  rcases Nat.lt_trichotomy i.val j.val with c | c | c
  · have := T.apart i j c; omega
  · exact Fin.ext c
  · have := T.apart j i c; omega

/-- Only slot `i` is long enough at both ends for slider `i`. -/
theorem own_slot {i : Fin n} {y : Int} (hy : 0 ≤ y) (l : T.room (-1 - (i.val : Int)) y 0)
    (r : T.room (3 * (T.E : Int) + 1 + n - i.val) y 0) :
    T.row i - 2 * (T.m i : Int) < y ∧ y < T.row i + 2 * (T.m i : Int) := by
  rcases room_slot l with l | ⟨_, j, l0, l1, l2, l3⟩
  · omega
  rcases room_slot r with r | ⟨_, k, r0, r1, r2, r3⟩
  · omega
  have e := same_row l2 l3 r2 r3
  subst e
  have e : i = j := Fin.ext (by omega)
  subst e
  exact ⟨l2, l3⟩

theorem slider_fits (i : Fin n) (p : Place) :
    Fits T.room (T.slider i) p ↔
      p.x = 0 ∧ p.z = 0 ∧ 0 ≤ p.y ∧ p.y ≤ 2 * (T.m i : Int) - 2 := by
  obtain ⟨a, b, c⟩ := p
  have m0 := T.pos i
  have hi := i.isLt
  have lo := T.low i
  have hh := T.high i
  constructor
  · intro fit
    have left : ∀ d : Int, -1 ≤ d → d ≤ 2 * (T.m i : Int) - 1 →
        T.room (-1 - (i.val : Int) + a) (T.row i - d + b) (0 + c) := fun d d0 d1 =>
      fit _ _ _ ⟨by omega, by omega, .inl ⟨rfl, by omega, by omega, fun j hj => by omega⟩⟩
    have right : ∀ d : Int, -1 ≤ d → d ≤ 2 * (T.m i : Int) - 1 →
        T.room (3 * (T.E : Int) + 1 + n - i.val + a) (T.row i - d + b) (0 + c) := fun d d0 d1 =>
      fit _ _ _ ⟨by omega, by omega, .inl ⟨rfl, by omega, by omega, fun j hj => by
        have := j.isLt; omega⟩⟩
    have c0 : c = 0 := by
      have l := left (-1) (by omega) (by omega)
      have r := right (-1) (by omega) (by omega)
      by_cases h : (0 : Int) + c = 0
      · omega
      · have := room_up l h
        have := room_up r h
        omega
    have a0 : a = 0 := by
      have l := fit 0 (T.row i + 1) 1 ⟨by omega, by omega, .inr ⟨rfl, by omega, by omega, by omega,
        fun j _ _ => by omega⟩⟩
      have r := fit (3 * (T.E : Int) + 1) (T.row i + 1) 1 ⟨by omega, by omega, .inr ⟨rfl, by omega,
        by omega, by omega, fun j _ _ => by omega⟩⟩
      simp only at l r
      have := room_up l (by omega)
      have := room_up r (by omega)
      omega
    subst c0 a0
    simp only [Int.add_zero] at left right
    have y1 : 0 ≤ T.row i - 1 + b := by
      have h1 := room_row (left 1 (by omega) (by omega))
      have h0 := room_row (left 0 (by omega) (by omega))
      have h2 := room_row (left (-1) (by omega) (by omega))
      omega
    have own : ∀ d : Int, -1 ≤ d → d ≤ 2 * (T.m i : Int) - 1 → 0 ≤ T.row i - d + b →
        T.row i - 2 * (T.m i : Int) < T.row i - d + b ∧
          T.row i - d + b < T.row i + 2 * (T.m i : Int) :=
      fun d d0 d1 h => own_slot h (left d d0 d1) (right d d0 d1)
    have o1 := own (-1) (by omega) (by omega) (by omega)
    refine ⟨rfl, rfl, ?_, by simp only; omega⟩
    simp only
    by_cases b0 : 0 ≤ b
    · exact b0
    · have := own (2 * (T.m i : Int) + b) (by omega) (by omega) (by omega)
      omega
  · rintro ⟨a0, c0, b0, b1⟩
    simp only at a0 c0 b0 b1
    subst a0 c0
    intro x y z h
    obtain ⟨d0, d1, h | h⟩ := h
    · obtain ⟨rfl, x0, x1, _⟩ := h
      exact .inr (.inl ⟨rfl, i, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega⟩)
    · obtain ⟨rfl, x0, x1, _⟩ := h
      exact .inr (.inr ⟨by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, by simp only; omega, by simp only; omega⟩)

theorem bar_fits (p : Place) :
    Fits T.room T.bar p ↔ p.y = 0 ∧ (p.z = 0 ∨ p.z = 1) ∧ 0 ≤ p.x ∧ p.x ≤ 3 * (T.E : Int) + 1 ∧
      (p.z = 1 → ∀ _ : Fin n, p.x ≤ 3 * (T.E : Int)) := by
  obtain ⟨a, b, c⟩ := p
  have t0 := T.top0
  constructor
  · intro fit
    have foot := room_floor (fit 0 (-1) 0 (.inr (.inl ⟨rfl, rfl, .inl rfl⟩)))
    have beam := room_up (fit 0 (-1) 2 (.inl ⟨rfl, rfl, by omega, by omega⟩))
      (by simp only at foot ⊢; omega)
    have beam' := room_up (fit 0 T.top 2 (.inl ⟨rfl, rfl, by omega, by omega⟩))
      (by simp only at foot ⊢; omega)
    simp only at foot beam beam' ⊢
    refine ⟨by omega, by omega, by omega, by omega, fun c1 i => ?_⟩
    have toe := room_up (fit 1 (T.row i) 0 (.inr (.inr ⟨i, rfl, .inr ⟨rfl, rfl⟩⟩)))
      (by simp only; omega)
    simp only at toe
    omega
  · rintro ⟨b0, hc, a0, a1, far⟩
    simp only at b0 hc a0 a1 far
    subst b0
    intro x y z h
    simp only
    rcases h with ⟨rfl, rfl, y0, y1⟩ | ⟨rfl, rfl, hz⟩ | ⟨i, rfl, h⟩
    · exact .inr (.inr (by omega))
    · by_cases z0 : z + c = 0
      · exact .inl (by omega)
      · exact .inr (.inr (by omega))
    · have := T.low i
      have := T.high i
      have := T.pos i
      have := i.isLt
      by_cases z0 : z + c = 0
      · exact .inr (.inl ⟨z0, i, by omega, by omega, by omega, by omega⟩)
      · rcases hc with c0 | c1
        · exact .inr (.inr (by omega))
        · have := far c1 i
          exact .inr (.inr (by omega))

theorem card_fits (p : Place) : Fits T.room (T.card on) p ↔ p = ⟨0, 0, 0⟩ := by
  obtain ⟨a, b, c⟩ := p
  constructor
  · intro fit
    have l := fit (-1 - (n : Int)) (-2) 0 ⟨rfl, by omega, by omega, .inl rfl⟩
    have r := fit (3 * (T.E : Int) + 2 + n) (-2) 0 ⟨rfl, by omega, by omega, .inl rfl⟩
    have s := fit (-1 - (n : Int)) (-1) 0 ⟨rfl, by omega, by omega, .inr ⟨rfl, fun j _ => by omega⟩⟩
    simp only at l r s
    have c0 : c = 0 := by
      by_cases h : (0 : Int) + c = 0
      · omega
      · have := room_up l h
        have := room_up r h
        omega
    subst c0
    have l := room_slot l
    have r := room_slot r
    have s := room_slot s
    have l' : -1 - (n : Int) ≤ -1 - (n : Int) + a ∧ (-2 + b = -2 ∨ -2 + b = -1) ∧
        3 * (T.E : Int) + 2 + n + a ≤ 3 * (T.E : Int) + 2 + n := by
      rcases l with l | ⟨_, i, l0, _, l2, l3⟩
      · rcases r with r | ⟨_, i, _, r1, _⟩
        · omega
        · omega
      · rcases r with r | ⟨_, j, _, r1, r2, r3⟩
        · omega
        · have e := same_row l2 l3 r2 r3
          subst e
          have := i.isLt
          omega
    have b0 : b = 0 := by
      rcases s with s | ⟨_, _⟩ <;> omega
    have a0 : a = 0 := by omega
    subst a0 b0
    rfl
  · intro e
    cases e
    intro x y z h
    obtain ⟨rfl, x0, x1, h⟩ := h
    simp only
    exact .inl (by omega)

end Fit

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

/-! ## Steps that leave the reading alone -/

section Walk

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

/-- The places that the sliders show. -/
def reads (t : State n) : Fin n → Nat := fun i => (t.o i / 2).toNat

theorem shown_arr (t : State n) : shown (arr t) = reads t := rfl

/-- Two arrangements that differ by one step of one part. -/
def Near (t u : State n) : Prop :=
  ∃ p, Face (arr t p) (arr u p) ∧ ∀ q, q ≠ p → arr u q = arr t q

theorem Near.symm {t u : State n} (h : Near t u) : Near u t := by
  obtain ⟨p, f, o⟩ := h
  exact ⟨p, by simp only [Face] at f ⊢; omega, fun q hq => (o q hq).symm⟩

theorem Near.slide {t u : State n} (h : Near t u) : Slide (arr t) (arr u) := by
  obtain ⟨p, f, o⟩ := h
  refine ⟨(arr u p).x - (arr t p).x, (arr u p).y - (arr t p).y, (arr u p).z - (arr t p).z, f,
    fun q => ?_⟩
  by_cases e : q = p
  · subst e
    exact .inr (place_eq (by omega) (by omega) (by omega))
  · exact .inl (o q e)

/-- One slider moves by one cell. -/
theorem near_slider {t u : State n} (i : Fin n) (hX : u.X = t.X) (hh : u.h = t.h)
    (one : (u.o i - t.o i).natAbs = 1) (rest : ∀ j, j ≠ i → u.o j = t.o j) : Near t u := by
  refine ⟨.slider i, by simp only [Face, arr]; omega, fun q hq => ?_⟩
  cases q with
  | slider j =>
    have := rest j fun e => hq (congrArg Part.slider e)
    simp only [arr, this]
  | bar => simp only [arr, hX, hh]
  | card => rfl

/-- The bar moves by one cell. -/
theorem near_bar {o : Fin n → Int} {X X' h h' : Int}
    (one : (X' - X).natAbs + (h' - h).natAbs = 1) : Near ⟨o, X, h⟩ ⟨o, X', h'⟩ := by
  refine ⟨.bar, by simp only [Face, arr]; omega, fun q hq => ?_⟩
  cases q with
  | slider j => rfl
  | bar => exact absurd rfl hq
  | card => rfl

/-- A chain of steps of single parts during which the sliders always show the same places. -/
inductive Quiet (T : Tray n) (on : Fin T.E → Prop) (t : State n) : State n → Prop
  | start : Ok T on t → Quiet T on t t
  | step {u v : State n} : Quiet T on t u → Near u v → Ok T on v → reads v = reads u → Quiet T on t v

theorem Quiet.finish {t u : State n} (h : Quiet T on t u) : Ok T on u := by
  cases h <;> assumption

theorem Quiet.trans {t u v : State n} (h : Quiet T on t u) (g : Quiet T on u v) : Quiet T on t v := by
  induction g with
  | start _ => exact h
  | step _ near ok same ih => exact ih.step near ok same

theorem Quiet.symm {t u : State n} (h : Quiet T on t u) : Quiet T on u t := by
  induction h with
  | start ok => exact .start ok
  | step g near ok same ih =>
    exact ((Quiet.start ok).step near.symm g.finish same.symm).trans ih

/-- The bar is up at the end of the tray and the sliders show `x`. -/
def home (x : Fin n → Nat) : State n := ⟨fun i => 2 * (x i : Int), 0, 1⟩

theorem reads_home (x : Fin n → Nat) : reads (home x) = x := by
  funext i
  show (2 * (x i : Int) / 2).toNat = x i
  rw [show 2 * (x i : Int) / 2 = x i by omega]
  rfl

theorem up_ok {o : Fin n → Int} {X : Int} (o0 : ∀ i, 0 ≤ o i)
    (o1 : ∀ i, o i ≤ 2 * (T.m i : Int) - 2) (even : ∀ i, o i % 2 = 0) (x0 : 0 ≤ X)
    (x1 : X ≤ 3 * (T.E : Int) + 1) (x2 : ∀ _ : Fin n, X ≤ 3 * (T.E : Int)) :
    Ok T on ⟨o, X, 1⟩ :=
  ⟨o0, o1, x0, x1, x2, .inl ⟨rfl, even⟩⟩

theorem home_ok {x : Fin n → Nat} (hx : ∀ i, x i < T.m i) : Ok T on (home x) :=
  up_ok (fun i => by omega) (fun i => by have := hx i; omega) (fun i => by omega) (by omega)
    (by omega) (fun _ => by omega)

/-- While the bar is up it slides along the whole tray. -/
theorem along {o : Fin n → Int} (o0 : ∀ i, 0 ≤ o i) (o1 : ∀ i, o i ≤ 2 * (T.m i : Int) - 2)
    (even : ∀ i, o i % 2 = 0) : ∀ k : Nat, (k : Int) ≤ 3 * (T.E : Int) + 1 →
      (∀ _ : Fin n, (k : Int) ≤ 3 * (T.E : Int)) → Quiet T on ⟨o, 0, 1⟩ ⟨o, k, 1⟩
  | 0, _, _ => .start (up_ok o0 o1 even (by omega) (by omega) fun _ => by omega)
  | k + 1, h, g =>
    (along o0 o1 even k (by omega) fun i => by have := g i; omega).step (near_bar (by omega))
      (up_ok o0 o1 even (by omega) h g) rfl

/-- From every arrangement the bar can be lifted and brought home, and the sliders show the same
places all the time. -/
theorem to_home {t : State n} (ok : Ok T on t) : Quiet T on t (home (reads t)) := by
  have lifted : ∀ {o : Fin n → Int} {X : Int}, Ok T on ⟨o, X, 1⟩ →
      Quiet T on ⟨o, X, 1⟩ (home (reads ⟨o, X, 1⟩)) := by
    intro o X ok
    have even : ∀ i, o i % 2 = 0 := by
      rcases ok.held with h | h
      · exact h.2
      · exact absurd h.1 (by simp)
    have o0 := ok.o0
    have x0 := ok.x0
    have x1 := ok.x1
    have x2 := ok.x2
    simp only at o0 x0 x1 x2
    have e : home (reads ⟨o, X, 1⟩) = ⟨o, 0, 1⟩ := by
      have : (fun i => 2 * ((o i / 2).toNat : Int)) = o := by
        funext i
        have h0 := o0 i
        have := even i
        have := Int.toNat_of_nonneg (show 0 ≤ o i / 2 by omega)
        omega
      simp only [home, reads, this]
    have xt := Int.toNat_of_nonneg x0
    have a := along (T := T) (on := on) o0 ok.o1 even X.toNat (by omega) fun i => by
      have := x2 i; omega
    rw [e]
    rw [show ((X.toNat : Nat) : Int) = X by omega] at a
    exact a.symm
  have sunk : ∀ {o : Fin n → Int} {X : Int}, Ok T on ⟨o, X, 0⟩ → (∀ i, o i % 2 = 0) →
      Quiet T on ⟨o, X, 0⟩ (home (reads ⟨o, X, 0⟩)) := by
    intro o X ok even
    have ok' : Ok T on ⟨o, X, 1⟩ := up_ok ok.o0 ok.o1 even ok.x0 ok.x1 ok.x2
    exact ((Quiet.start ok).step (near_bar (by omega)) ok' rfl).trans (lifted ok')
  obtain ⟨o, X, h⟩ := t
  rcases ok.held with ⟨h1, _⟩ | ⟨h0, j, oj, e, pockets⟩
  · simp only at h1
    subst h1
    exact lifted ok
  · simp only at h0 e pockets
    subst h0
    have pw := (pockets (T.rule j).who).1 rfl
    have others : ∀ i, i ≠ (T.rule j).who → o i % 2 = 0 := fun i hi => by
      obtain ⟨k, hk, _⟩ := (pockets i).2 hi
      omega
    by_cases odd : o (T.rule j).who % 2 = 0
    · refine sunk ok fun i => ?_
      by_cases hi : i = (T.rule j).who
      · rw [hi]
        exact odd
      · exact others i hi
    · have ok' : Ok T on ⟨fun i => if i = (T.rule j).who then 2 * ((T.rule j).low : Int) else o i,
          X, 0⟩ := by
        refine ⟨fun i => ?_, fun i => ?_, ok.x0, ok.x1, ok.x2, .inr ⟨rfl, j, oj, e, fun i => ?_⟩⟩
        · have := ok.o0 i
          simp only at this ⊢
          split <;> omega
        · have h1 := ok.o1 i
          have := T.inside j
          simp only at h1 ⊢
          split
          · rename_i w
            rw [w]
            omega
          · omega
        · simp only
          split
          · rename_i w
            exact ⟨fun _ => by omega, fun no => absurd w no⟩
          · exact pockets i
      have same : reads ⟨fun i => if i = (T.rule j).who then 2 * ((T.rule j).low : Int) else o i,
          X, 0⟩ = reads ⟨o, X, 0⟩ := by
        funext i
        simp only [reads]
        split
        · rename_i w
          rw [w]
          exact congrArg Int.toNat (by omega)
        · rfl
      have there := sunk ok' fun i => by
        split
        · omega
        · rename_i w
          exact others i w
      rw [same] at there
      have near : Near ⟨o, X, 0⟩ ⟨fun i => if i = (T.rule j).who then 2 * ((T.rule j).low : Int)
          else o i, X, 0⟩ := by
        refine near_slider (T.rule j).who rfl rfl ?_ fun i hi => ?_
        · simp only [if_true]
          omega
        · simp only [if_neg hi]
      exact ((Quiet.start ok).step near ok' same).trans there

end Walk

/-! ## Plays with counted moves -/

section Count

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

/-- The moves that the card `on` allows: one rule with a hole in the card joins `x` and `y`. -/
def Tray.Moves (T : Tray n) (on : Fin T.E → Prop) (x y : Fin n → Nat) : Prop :=
  ∃ j, on j ∧ (T.rule j).Joins x y

theorem half {a : Int} {k : Nat} (h : a / 2 = k) : (a / 2).toNat = k := by
  rw [h]
  rfl

/-- A step that changes the places shown is a move of one rule with a hole in the card. This also
covers steps in which several parts move together. -/
theorem slide_rule {t u : State n} (ot : Ok T on t) (ou : Ok T on u) (s : Slide (arr t) (arr u))
    (new : reads u ≠ reads t) : T.Moves on (reads t) (reads u) := by
  obtain ⟨dx, dy, dz, one, each⟩ := s
  obtain ⟨i, hi⟩ : ∃ i, reads u i ≠ reads t i := Classical.byContradiction fun no =>
    new (funext fun i => Classical.byContradiction fun h => no ⟨i, h⟩)
  have oi : u.o i ≠ t.o i := fun e => hi (by simp only [reads, e])
  have sl : ∀ k, u.o k = t.o k ∨ u.o k = t.o k + dy := fun k => by
    rcases each (.slider k) with e | e
    · exact .inl (congrArg Place.y e)
    · exact .inr (congrArg Place.y e)
  have si : (0 : Int) = 0 + dx ∧ (0 : Int) = 0 + dz := by
    rcases each (.slider i) with e | e
    · exact absurd (congrArg Place.y e) oi
    · exact ⟨congrArg Place.x e, congrArg Place.z e⟩
  have sb : u.X = t.X ∧ u.h = t.h := by
    rcases each .bar with e | e
    · exact ⟨congrArg Place.x e, congrArg Place.z e⟩
    · have : (0 : Int) = 0 + dy := congrArg Place.y e
      omega
  rcases ot.held with ⟨h1, even⟩ | ⟨h0, j, oj, ej, pt⟩
  · rcases ou.held with ⟨_, even'⟩ | ⟨h0, _⟩
    · have := even i
      have := even' i
      have := sl i
      omega
    · omega
  · rcases ou.held with ⟨h1, _⟩ | ⟨_, j', _, ej', pu⟩
    · omega
    have e : j' = j := Fin.ext (by omega)
    subst e
    have others : ∀ k, k ≠ (T.rule j').who → u.o k = t.o k ∧ (T.rule j').ok k (reads t k) := by
      intro k hk
      obtain ⟨a, ha, oka⟩ := (pt k).2 hk
      obtain ⟨b, hb, _⟩ := (pu k).2 hk
      have := sl k
      have r : reads t k = a := half (by omega)
      exact ⟨by omega, r ▸ oka⟩
    have w : i = (T.rule j').who := Classical.byContradiction fun h => oi (others i h).1
    refine ⟨j', oj, fun k hk => ⟨by simp only [reads, (others k hk).1], (others k hk).2⟩, ?_⟩
    have a := (pt _).1 rfl
    have b := (pu _).1 rfl
    have c := sl (T.rule j').who
    rw [w] at hi
    have hi : u.o (T.rule j').who / 2 ≠ t.o (T.rule j').who / 2 := fun e =>
      hi (by simp only [reads, e])
    rcases (show (t.o (T.rule j').who / 2 = (T.rule j').low ∧
        u.o (T.rule j').who / 2 = ((T.rule j').low + 1 : Nat)) ∨
        (t.o (T.rule j').who / 2 = ((T.rule j').low + 1 : Nat) ∧
        u.o (T.rule j').who / 2 = (T.rule j').low) by omega) with h | h
    · exact .inl ⟨half h.1, half h.2⟩
    · exact .inr ⟨half h.1, half h.2⟩

/-- Every play follows the rules, and its visible steps are their moves, one for one. -/
theorem play_route {t : State n} (ot : Ok T on t) {k : Nat} {b : Part n → Place}
    (p : LevelPlay T.room (T.shape on) (arr t) k b) :
    ∃ u, Ok T on u ∧ b = arr u ∧ Route (T.Moves on) (reads t) k (reads u) := by
  induction p with
  | stay _ => exact ⟨t, ot, rfl, .stay⟩
  | hidden _ s l same ih =>
    obtain ⟨u, _, rfl, r⟩ := ih
    obtain ⟨v, ov, rfl⟩ := (legal_iff _).1 l
    have same : reads v = reads u := same
    exact ⟨v, ov, rfl, same ▸ r⟩
  | visible _ s l new ih =>
    obtain ⟨u, ou, rfl, r⟩ := ih
    obtain ⟨v, ov, rfl⟩ := (legal_iff _).1 l
    exact ⟨v, ov, rfl, r.move (slide_rule ou ov s new)⟩

theorem Quiet.play {t u : State n} (h : Quiet T on t u) {a : Part n → Place} {k : Nat}
    (p : LevelPlay T.room (T.shape on) a k (arr t)) : LevelPlay T.room (T.shape on) a k (arr u) := by
  induction h with
  | start _ => exact p
  | step _ near ok same ih => exact .hidden ih near.slide (ok_legal ok) same

/-- One visible step at a dock, with the bar at home before and after. -/
theorem cross {t u : State n} (ot : Ok T on t) (ou : Ok T on u) (near : Near t u)
    (new : reads u ≠ reads t) {a : Part n → Place} {k : Nat}
    (p : LevelPlay T.room (T.shape on) a k (arr (home (reads t)))) :
    LevelPlay T.room (T.shape on) a (k + 1) (arr (home (reads u))) :=
  (to_home ou).play (.visible ((to_home ot).symm.play p) near.slide (ok_legal ou) new)

/-- The bar is down in the dock of the rule `e`, and the slider of this rule has come `c` cells
from its lower place. -/
def docked (e : Rule n) (X : Int) (x : Fin n → Nat) (c : Int) : State n :=
  ⟨fun i => if i = e.who then 2 * (e.low : Int) + c else 2 * (x i : Int), X, 0⟩

theorem docked_ok {j : Fin T.E} (oj : on j) {x : Fin n → Nat} (hx : ∀ i, x i < T.m i)
    (others : ∀ i, i ≠ (T.rule j).who → (T.rule j).ok i (x i)) {c : Int} (c0 : 0 ≤ c)
    (c2 : c ≤ 2) : Ok T on (docked (T.rule j) (3 * (j.val : Int)) x c) := by
  have hj := j.isLt
  have inside := T.inside j
  refine ⟨fun i => ?_, fun i => ?_, by simp only [docked]; omega, by simp only [docked]; omega,
    fun _ => by simp only [docked]; omega, .inr ⟨rfl, j, oj, rfl, fun i => ?_⟩⟩
  · simp only [docked]
    split <;> omega
  · have := hx i
    simp only [docked]
    split
    · rename_i w
      rw [w]
      omega
    · omega
  · simp only [docked]
    split
    · rename_i w
      exact ⟨fun _ => by omega, fun no => absurd w no⟩
    · rename_i w
      exact ⟨fun yes => absurd yes w, fun _ => ⟨x i, rfl, others i w⟩⟩

theorem docked_reads (e : Rule n) (X : Int) {x y : Fin n → Nat} {c : Int} {k : Nat}
    (hc : (2 * (e.low : Int) + c) / 2 = k) (w : y e.who = k) (r : ∀ i, i ≠ e.who → y i = x i) :
    reads (docked e X x c) = y := by
  funext i
  simp only [reads, docked]
  split
  · rename_i h
    rw [h, w]
    exact half hc
  · rename_i h
    rw [r i h]
    exact half (by omega)

/-- Every allowed move can be played with one visible step. -/
theorem rule_play {x y : Fin n → Nat} (hx : ∀ i, x i < T.m i) (m : T.Moves on x y) :
    (∀ i, y i < T.m i) ∧ ∀ {a : Part n → Place} {k : Nat},
      LevelPlay T.room (T.shape on) a k (arr (home x)) →
      LevelPlay T.room (T.shape on) a (k + 1) (arr (home y)) := by
  obtain ⟨j, oj, rest, ends⟩ := m
  have inside := T.inside j
  refine ⟨fun i => ?_, fun {a k} p => ?_⟩
  · by_cases w : i = (T.rule j).who
    · rw [w]
      omega
    · rw [(rest i w).1]
      exact hx i
  have ok1 := docked_ok (c := 1) oj hx (fun i w => (rest i w).2) (by omega) (by omega)
  have ok2 := docked_ok (c := 2) oj hx (fun i w => (rest i w).2) (by omega) (by omega)
  have near : Near (docked (T.rule j) (3 * (j.val : Int)) x 1)
      (docked (T.rule j) (3 * (j.val : Int)) x 2) := by
    refine near_slider (T.rule j).who rfl rfl ?_ fun i hi => ?_
    · simp only [docked, if_true]
      omega
    · simp only [docked, if_neg hi]
  have new : x ≠ y := fun e => by
    subst e
    omega
  rcases ends with ⟨xl, yl⟩ | ⟨xl, yl⟩
  · have r1 : reads (docked (T.rule j) (3 * (j.val : Int)) x 1) = x :=
      docked_reads _ _ (by omega) xl fun _ _ => rfl
    have r2 : reads (docked (T.rule j) (3 * (j.val : Int)) x 2) = y :=
      docked_reads _ _ (by omega) yl fun i hi => (rest i hi).1
    have c := cross (a := a) (k := k) ok1 ok2 near (by rw [r1, r2]; exact new.symm)
    rw [r1, r2] at c
    exact c p
  · have r1 : reads (docked (T.rule j) (3 * (j.val : Int)) x 1) = y :=
      docked_reads _ _ (by omega) yl fun i hi => (rest i hi).1
    have r2 : reads (docked (T.rule j) (3 * (j.val : Int)) x 2) = x :=
      docked_reads _ _ (by omega) xl fun _ _ => rfl
    have c := cross (a := a) (k := k) ok2 ok1 near.symm (by rw [r1, r2]; exact new.symm)
    rw [r1, r2] at c
    exact c p

theorem route_play {x y : Fin n → Nat} (hx : ∀ i, x i < T.m i) {k : Nat}
    (r : Route (T.Moves on) x k y) {a : Part n → Place}
    (p : LevelPlay T.room (T.shape on) a 0 (arr (home x))) :
    (∀ i, y i < T.m i) ∧ LevelPlay T.room (T.shape on) a k (arr (home y)) := by
  induction r with
  | stay => exact ⟨hx, p⟩
  | move _ m ih =>
    have c := rule_play ih.1 m
    exact ⟨c.1, c.2 ih.2⟩

theorem reads_lt {t : State n} (ok : Ok T on t) (i : Fin n) : reads t i < T.m i := by
  have h0 := ok.o0 i
  have h1 := ok.o1 i
  have := Int.toNat_of_nonneg (show 0 ≤ t.o i / 2 by omega)
  simp only [reads]
  omega

/-- **The tray plays its rules.** Take two arrangements `a` and `b` of the parts of the tray with
the card `on`. There is a play from `a` to `b` with exactly `k` visible moves when and only when
`k` moves of the rules with a hole in the card lead from the places shown in `a` to the places shown
in `b`. The parts slide and do not turn, so the bar stays level. -/
theorem Tray.plays (T : Tray n) (on : Fin T.E → Prop) {a b : Part n → Place}
    (la : Legal T.room (T.shape on) a) (lb : Legal T.room (T.shape on) b) (k : Nat) :
    LevelPlay T.room (T.shape on) a k b ↔ Route (T.Moves on) (shown a) k (shown b) := by
  obtain ⟨t, ot, rfl⟩ := (legal_iff a).1 la
  obtain ⟨u, ou, rfl⟩ := (legal_iff b).1 lb
  constructor
  · intro p
    obtain ⟨v, _, e, r⟩ := play_route ot p
    have e : reads u = reads v := congrArg shown e
    rw [shown_arr, shown_arr, e]
    exact r
  · intro r
    have start := (to_home ot).play (.stay (ok_legal ot))
    exact (to_home ou).symm.play (route_play (reads_lt ot) r start).2

end Count


/-! ## Every part is one piece -/

section Pieces

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

/-- The back row of a slider has no pockets. -/
theorem back_row (i : Fin n) {x : Int} (x0 : -1 - (i.val : Int) ≤ x)
    (x1 : x ≤ 3 * (T.E : Int) + 1 + n - i.val) : T.slider i x (T.row i + 1) 0 := by
  have := T.pos i
  refine ⟨by omega, by omega, .inl ⟨rfl, x0, x1, fun j _ p => ?_⟩⟩
  have := (p.odd (by omega)).2
  omega

/-- A slider is one piece, whatever pockets it has. -/
theorem slider_piece (i : Fin n) : OnePiece (T.slider i) := by
  have back : ∀ x, -1 - (i.val : Int) ≤ x → x ≤ 3 * (T.E : Int) + 1 + n - i.val →
      Path (T.slider i) ⟨x, T.row i + 1, 0⟩ ⟨0, T.row i + 1, 0⟩ :=
    fun x x0 x1 => .alongX fun m hm => back_row i (by omega) (by omega)
  have free : ∀ x y, -1 - (i.val : Int) ≤ x → x ≤ 3 * (T.E : Int) + 1 + n - i.val →
      (∀ j : Fin T.E, x ≠ 3 * (j.val : Int) ∧ x ≠ 3 * (j.val : Int) + 1) → -1 ≤ T.row i - y →
      T.row i - y ≤ 2 * (T.m i : Int) - 1 →
      Path (T.slider i) ⟨x, y, 0⟩ ⟨0, T.row i + 1, 0⟩ := fun x y x0 x1 c d0 d1 =>
    (Path.alongY (b := T.row i + 1) fun m hm => ⟨by omega, by omega, .inl ⟨rfl, x0, x1,
      fun j hj => by have := c j; omega⟩⟩).trans (back x x0 x1)
  have lower : ∀ x y, T.slider i x y 0 →
      Path (T.slider i) ⟨x, y, 0⟩ ⟨0, T.row i + 1, 0⟩ := by
    intro x y h
    obtain ⟨d0, d1, h | h⟩ := h
    · by_cases c : ∃ j : Fin T.E, x = 3 * (j.val : Int) ∨ x = 3 * (j.val : Int) + 1
      · obtain ⟨j, hj⟩ := c
        have := j.isLt
        refine (Path.alongX (b := 3 * (j.val : Int) + 2) fun m hm => ?_).trans
          (free _ _ (by omega) (by omega) (fun k => by omega) d0 d1)
        refine ⟨d0, d1, .inl ⟨rfl, by omega, by omega, fun k hk p => ?_⟩⟩
        have e : k = j := Fin.ext (by omega)
        rw [e] at p
        exact h.2.2.2 j hj p
      · exact free x y h.2.1 h.2.2.1 (fun j => ⟨fun e => c ⟨j, .inl e⟩, fun e => c ⟨j, .inr e⟩⟩)
          d0 d1
    · exact absurd h.1 (by omega)
  have down : ∀ x y, T.slider i x y 1 → T.slider i x y 0 →
      Path (T.slider i) ⟨x, y, 1⟩ ⟨0, T.row i + 1, 0⟩ := fun x y up lo =>
    (Path.step (.start up) (by simp only [Face]; omega) lo).trans (lower x y lo)
  refine one_piece ⟨0, T.row i + 1, 0⟩ (back_row i (x := 0) (by omega) (by omega)) fun x y z h => ?_
  obtain ⟨d0, d1, ⟨rfl, x0, x1, hh⟩ | ⟨rfl, x0, x1, odd, hh⟩⟩ := h
  · exact lower x y ⟨d0, d1, .inl ⟨rfl, x0, x1, hh⟩⟩
  · by_cases c : ∃ j : Fin T.E, x = 3 * (j.val : Int) + 1
    · obtain ⟨j, rfl⟩ := c
      have := j.isLt
      have up : T.slider i (3 * (j.val : Int) + 2) y 1 :=
        ⟨d0, d1, .inr ⟨rfl, by omega, by omega, odd, fun k hk => by omega⟩⟩
      exact (Path.step (.start ⟨d0, d1, .inr ⟨rfl, x0, x1, odd, hh⟩⟩)
        (by simp only [Face]; omega) up).trans
        (down _ _ up ⟨d0, d1, .inl ⟨rfl, by omega, by omega, fun k hk => by omega⟩⟩)
    · refine down x y ⟨d0, d1, .inr ⟨rfl, x0, x1, odd, hh⟩⟩
        ⟨d0, d1, .inl ⟨rfl, by omega, by omega, fun j hj p => ?_⟩⟩
      obtain ⟨w, e⟩ := p.odd odd
      exact hh j (hj.resolve_right fun e => c ⟨j, e⟩) w e

/-- The bar is one piece. -/
theorem bar_piece : OnePiece T.bar := by
  have ht := T.top0
  have beam : ∀ y, -1 ≤ y → y ≤ T.top → T.bar 0 y 2 := fun y y0 y1 => .inl ⟨rfl, rfl, y0, y1⟩
  have way : ∀ y, -1 ≤ y → y ≤ T.top → Path T.bar ⟨0, y, 2⟩ ⟨0, -1, 2⟩ := fun y y0 y1 =>
    .alongY fun m hm => beam m (by omega) (by omega)
  refine one_piece ⟨0, -1, 2⟩ (beam (-1) (by omega) (by omega)) fun x y z h => ?_
  rcases h with ⟨rfl, rfl, y0, y1⟩ | ⟨rfl, rfl, hz⟩ | ⟨i, rfl, h⟩
  · exact way y y0 y1
  · refine .alongZ fun m hm => ?_
    by_cases e : m = 2
    · rw [e]; exact beam _ (by omega) (by omega)
    · exact .inr (.inl ⟨rfl, rfl, by omega⟩)
  · have := T.pos i
    have := T.low i
    have := T.high i
    have neck : ∀ z, (z = 0 ∨ z = 1) → Path T.bar ⟨0, T.row i, z⟩ ⟨0, -1, 2⟩ := by
      intro z hz
      refine (Path.alongZ (b := 2) fun m hm => ?_).trans (way _ (by omega) (by omega))
      by_cases e : m = 2
      · rw [e]; exact beam _ (by omega) (by omega)
      · exact .inr (.inr ⟨i, rfl, .inl ⟨rfl, by omega⟩⟩)
    rcases h with ⟨rfl, hz⟩ | ⟨rfl, rfl⟩
    · exact neck z hz
    · exact (Path.step (.start (.inr (.inr ⟨i, rfl, .inr ⟨rfl, rfl⟩⟩)))
        (by simp only [Face]; omega) (.inr (.inr ⟨i, rfl, .inl ⟨rfl, .inl rfl⟩⟩))).trans
        (neck 0 (.inl rfl))

/-- The card is one piece, whatever holes it has. -/
theorem card_piece : OnePiece (T.card on) := by
  have line : ∀ x, -1 - (n : Int) ≤ x → x ≤ 3 * (T.E : Int) + 2 + n → T.card on x (-2) 0 :=
    fun x x0 x1 => ⟨rfl, x0, x1, .inl rfl⟩
  have way : ∀ x, -1 - (n : Int) ≤ x → x ≤ 3 * (T.E : Int) + 2 + n →
      Path (T.card on) ⟨x, -2, 0⟩ ⟨0, -2, 0⟩ := fun x x0 x1 =>
    .alongX fun m hm => line m (by omega) (by omega)
  refine one_piece ⟨0, -2, 0⟩ (line 0 (by omega) (by omega)) fun x y z h => ?_
  obtain ⟨rfl, x0, x1, rfl | ⟨rfl, free⟩⟩ := h
  · exact way x x0 x1
  · exact (Path.step (.start ⟨rfl, x0, x1, .inr ⟨rfl, free⟩⟩) (by simp only [Face]; omega)
      (line x x0 x1)).trans (way x x0 x1)

/-! ## The walls in two halves -/

theorem room_bound {x y z : Int} (h : T.room x y z) :
    -1 - (n : Int) ≤ x ∧ x ≤ 3 * (T.E : Int) + 2 + n ∧ -2 ≤ y ∧ y ≤ T.top ∧ 0 ≤ z ∧ z ≤ 3 := by
  have := T.top0
  rcases h with h | ⟨rfl, i, h⟩ | h
  · omega
  · have := T.low i
    have := T.high i
    omega
  · omega

theorem path_mono {C D : Cells} (sub : ∀ x y z, C x y z → D x y z) {a b : Place}
    (h : Path C a b) : Path D a b := by
  induction h with
  | start ok => exact .start (sub _ _ _ ok)
  | step _ f ok ih => exact .step ih f (sub _ _ _ ok)

variable {N : Nat}

/-- The lower half of the walls is one piece. -/
theorem base_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) :
    OnePiece (Layer N T.room (-N) 0) := by
  have ht := T.top0
  have bottom : ∀ x y : Int, x.natAbs ≤ N → y.natAbs ≤ N → Layer N T.room (-N) 0 x y (-N) :=
    fun x y hx hy => ⟨⟨⟨hx, hy, by omega⟩, fun h => by have := room_floor h; omega⟩,
      by omega, by omega⟩
  refine one_piece ⟨0, 0, -N⟩ (bottom 0 0 (by omega) (by omega)) fun x y z cell => ?_
  obtain ⟨⟨⟨hx, hy, _⟩, no⟩, z0, z1⟩ := cell
  refine ((Path.alongZ (b := -N) fun m hm => ⟨⟨⟨hx, hy, by omega⟩, fun h => ?_⟩, by omega,
    by omega⟩).trans (.alongX (b := 0) fun m hm => bottom _ _ (by omega) hy)).trans
    (.alongY (b := 0) fun m hm => bottom _ _ (by omega) (by omega))
  have := room_floor h
  rw [show m = z by omega] at h
  exact no h

/-- The upper half of the walls is one piece. -/
theorem cover_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) : OnePiece (Layer N T.room 1 N) := by
  have ht := T.top0
  have lid : ∀ x y : Int, x.natAbs ≤ N → y.natAbs ≤ N → Layer N T.room 1 N x y N :=
    fun x y hx hy => ⟨⟨⟨hx, hy, by omega⟩, fun h => by have := room_floor h; omega⟩,
      by omega, by omega⟩
  refine one_piece ⟨0, 0, N⟩ (lid 0 0 (by omega) (by omega)) fun x y z cell => ?_
  obtain ⟨⟨⟨hx, hy, _⟩, no⟩, z0, z1⟩ := cell
  refine ((Path.alongZ (b := N) fun m hm => ⟨⟨⟨hx, hy, by omega⟩, fun h => ?_⟩, by omega,
    by omega⟩).trans (.alongX (b := 0) fun m hm => lid _ _ (by omega) hy)).trans
    (.alongY (b := 0) fun m hm => lid _ _ (by omega) (by omega))
  have := room_up h (by omega)
  exact no (.inr (.inr ⟨z0, by omega, this.2.2⟩))

/-- All walls together are one piece. -/
theorem walls_piece (hN : 3 * (T.E : Int) + n + T.top + 5 ≤ N) : OnePiece (Walls N T.room) := by
  have ht := T.top0
  have out : ∀ y z : Int, y.natAbs ≤ N → z.natAbs ≤ N → Walls N T.room N y z := fun y z hy hz =>
    ⟨⟨by omega, hy, hz⟩, fun h => by have := room_bound h; omega⟩
  have bottom : ∀ x : Int, x.natAbs ≤ N → Walls N T.room x 0 (-N) := fun x hx =>
    ⟨⟨hx, by omega, by omega⟩, fun h => by have := room_floor h; omega⟩
  have lid : ∀ x : Int, x.natAbs ≤ N → Walls N T.room x 0 N := fun x hx =>
    ⟨⟨hx, by omega, by omega⟩, fun h => by have := room_floor h; omega⟩
  refine one_piece ⟨0, 0, N⟩ (lid 0 (by omega)) fun x y z cell => ?_
  have hz := cell.1.2.2
  by_cases c : 1 ≤ z
  · have here : Layer N T.room 1 N x y z := ⟨cell, c, by omega⟩
    have there : Layer N T.room 1 N 0 0 N := ⟨lid 0 (by omega), by omega, by omega⟩
    exact path_mono (fun _ _ _ h => h.1) ((cover_piece hN).2 ⟨x, y, z⟩ ⟨0, 0, N⟩ here there)
  · have here : Layer N T.room (-N) 0 x y z := ⟨cell, by omega, by omega⟩
    have there : Layer N T.room (-N) 0 0 0 (-N) := ⟨bottom 0 (by omega), by omega, by omega⟩
    refine (path_mono (fun _ _ _ h => h.1)
      ((base_piece hN).2 ⟨x, y, z⟩ ⟨0, 0, -N⟩ here there)).trans ?_
    exact ((Path.alongX (b := N) fun m hm => bottom m (by omega)).trans
      (.alongZ (b := N) fun m hm => out 0 m (by omega) (by omega))).trans
      (.alongX (b := 0) fun m hm => lid m (by omega))

end Pieces
end PunchedCard
