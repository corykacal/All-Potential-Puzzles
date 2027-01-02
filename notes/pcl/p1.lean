-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import UniversalBox

/-!
# One loose bar and a punched card

WORK IN PROGRESS. Unfinished. The theorem for every list of rules (`punched_rules`) is proved,
with the order in which the tray goes together. The same theorem in terms of a list of moves between
settings of two-place pieces is not stated yet. That is the next step.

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

