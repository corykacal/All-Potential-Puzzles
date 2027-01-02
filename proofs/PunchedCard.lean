import UniversalBox

/-!
# One loose bar and a punched card

WORK IN PROGRESS. This file has the solids, the moves and the table of all arrangements
(`legal_iff`). The theorem about plays is not proved here yet.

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

/-- A play with exactly `k` visible moves. Each step slides any group of parts together by one cell
along one axis. A step counts when it changes what the sliders show. So a full push of a slider
from one place to the next counts once. Steps of the bar are free. -/
inductive Play {n : Nat} (room : Cells) (shape : Part n → Cells) (a : Part n → Place) :
    Nat → (Part n → Place) → Prop
  | stay : Legal room shape a → Play room shape a 0 a
  | hidden {k b c} : Play room shape a k b → Slide b c → Legal room shape c →
      shown c = shown b → Play room shape a k c
  | visible {k b c} : Play room shape a k b → Slide b c → Legal room shape c →
      shown c ≠ shown b → Play room shape a (k + 1) c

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

end PunchedCard
