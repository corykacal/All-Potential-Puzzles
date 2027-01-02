import FallingLatch

/-!
WORK IN PROGRESS. The definitions below are final. The theorems named in the list at the end of this
comment are not all in the file yet.

One ball plays every puzzle. Only a punched card is exchanged.

A puzzle has positions with the numbers 0, 1, ... and a table. The table says from which position to
which position one move leads. Here the table itself is the machine. A box has lower lanes in one
direction and upper lanes across them. A flat card lies between the two levels. It has a hole where
upper lane i crosses lower lane j exactly when the puzzle has the move from i to j. One ball runs in
the lanes. Lane number i, upper or lower, means position i.

**The flat box, without weight.** N upper lanes `x = 2i` at height 2, N lower lanes `y = 2j` at height
0, the card at height 1. The card also has every hole (i, i). The box measures 2N+3 by 2N+3 by 5 and the
card 2N+2 by 2N+1 by 1.

**The falling box, with weight.** The third axis points up. All numbers are cells of a cube grid.

* The block is -2 ≤ x ≤ 3N, -2 ≤ y ≤ 2N, -5 ≤ z ≤ 3. This is 3N+3 by 2N+3 by 9.
* Upper lane i is the row x = 3i, 0 ≤ y ≤ 2N-2 at z = 2. At every crossing it has a bay of one cell
  at x = 3i+1, y = 2j. The ball passes a crossing in the lane and goes into the bay only on purpose.
* The card fills z = 1, -2 ≤ x ≤ 3N-1, -1 ≤ y ≤ 2N-1. This is 3N+2 by 2N+1 by 1. It goes in through a
  slot at x = -2. Its table holes are at (3i+1, 2j), under the bays. Every card also has the N holes
  (3j, 2j) for the lift.
* Lower lane j is the row y = 2j, 0 ≤ x ≤ 3N-2 at z = 0.
* Under (3j, 2j) a shaft goes down from every lower lane into the room of the lift at -4 ≤ z ≤ -2.
* The lift is one loose piece. It is a plate at z = -4 with N posts of height 4 at (3j, 2j) and a
  handle that leaves the box at y = 0, x < 0. It goes up by two cells. Then the ball that lay on post j
  in lower lane j lies in upper lane j.
* A strip at x = -3, z = 1 closes the slot after the card is in.

The hand pushes the ball sideways or moves the lift. The ball falls whenever it can.

Theorems to come: `flat_ball`, `falling_ball`, `every_puzzle`, `one_piece_box`, `card_goes_in`,
`ball_stays`, `weight_needed`.

Checked by program for N up to 4: every table for N up to 3, and every table without moves from a
position to itself for N = 4.
-/

namespace BallCard

open UniversalBox (Cells Place Fits Apart Legal Slide Face Path OnePiece one_piece)
open FallingLatch (place_eq px py pz push_back)

/-! ### Puzzles and plays -/

/-- `k` moves of the table `T` lead from `i` to `j`. -/
inductive Walk {L : Type} (T : L → L → Prop) (i : L) : Nat → L → Prop
  | start : Walk T i 0 i
  | move {k j l} : Walk T i k j → T j l → Walk T i (k + 1) l

/-- A play that counts some of its steps. The steps of the kind `loud` are counted, those of the kind
`quiet` are not. -/
inductive Run {S : Type} (quiet loud : S → S → Prop) (a : S) : Nat → S → Prop
  | start : Run quiet loud a 0 a
  | quiet {k b c} : Run quiet loud a k b → quiet b c → Run quiet loud a k c
  | loud {k b c} : Run quiet loud a k b → loud b c → Run quiet loud a (k + 1) c

/-! ### The falling box -/

/-- All that is hollow in the falling box: the upper lanes with their bays, the place of the card, the
lower lanes, the shafts, the room of the lift, and the opening for the handle. -/
def Hollow (N : Int) : Cells := fun x y z =>
  (z = 2 ∧ 0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧
    (x % 3 = 0 ∨ (x % 3 = 1 ∧ y % 2 = 0))) ∨
  (z = 1 ∧ -2 ≤ x ∧ x ≤ 3 * N - 1 ∧ -1 ≤ y ∧ y ≤ 2 * N - 1) ∨
  (z = 0 ∧ 0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧ y % 2 = 0) ∨
  (z = -1 ∧ 0 ≤ x ∧ x ≤ 3 * N - 3 ∧ 2 * x = 3 * y) ∨
  (-4 ≤ z ∧ z ≤ -2 ∧ 0 ≤ x ∧ x ≤ 3 * N - 3 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∨
  (-4 ≤ z ∧ z ≤ -2 ∧ -2 ≤ x ∧ x ≤ -1 ∧ y = 0)

/-- The falling box. It depends on `N` and on nothing else. -/
def Box (N : Int) : Cells := fun x y z =>
  (-2 ≤ x ∧ x ≤ 3 * N ∧ -2 ≤ y ∧ y ≤ 2 * N ∧ -5 ≤ z ∧ z ≤ 3) ∧ ¬ Hollow N x y z

/-- The strip that closes the slot. -/
def Strip (N : Int) : Cells := fun x y z => x = -3 ∧ -2 ≤ y ∧ y ≤ 2 * N ∧ z = 1

/-- The holes of the card: one for every move of the table, and one for every post of the lift. -/
def Hole (N : Int) (T : Int → Int → Prop) (x y : Int) : Prop :=
  0 ≤ x ∧ x ≤ 3 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧
    ((x % 3 = 1 ∧ y % 2 = 0 ∧ T (x / 3) (y / 2)) ∨ 2 * x = 3 * y)

/-- The card of the table `T`. -/
def Card (N : Int) (T : Int → Int → Prop) : Cells := fun x y z =>
  (z = 1 ∧ -2 ≤ x ∧ x ≤ 3 * N - 1 ∧ -1 ≤ y ∧ y ≤ 2 * N - 1) ∧ ¬ Hole N T x y

/-- The lift: a plate, its posts and its handle. -/
def Lift (N : Int) : Cells := fun x y z =>
  (z = -4 ∧ 0 ≤ x ∧ x ≤ 3 * N - 3 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2) ∨
  (-4 ≤ z ∧ z ≤ -1 ∧ 0 ≤ x ∧ x ≤ 3 * N - 3 ∧ 2 * x = 3 * y) ∨
  (z = -4 ∧ -3 ≤ x ∧ x ≤ -1 ∧ y = 0)

/-- The ball is one cube. -/
def Ball : Cells := fun x y z => x = 0 ∧ y = 0 ∧ z = 0

/-- The three loose parts. -/
inductive Part | ball | lift | card
  deriving DecidableEq

/-- The solids of the loose parts. Only the card looks at the table. -/
def shape (N : Int) (T : Int → Int → Prop) : Part → Cells
  | .ball => Ball
  | .lift => Lift N
  | .card => Card N T

/-- All space outside the closed box. The ball is not assumed to be inside. -/
def room (N : Int) : Cells := fun x y z => ¬ Box N x y z ∧ ¬ Strip N x y z

/-- No part cuts into the box or into another part. Every shift of every part is allowed. -/
abbrev Ok (N : Int) (T : Int → Int → Prop) (a : Part → Place) : Prop := Legal (room N) (shape N T) a

/-- The ball is at `p`, the lift is raised by `h` and the card is in its place. -/
def stand (p : Place) (h : Int) : Part → Place
  | .ball => p
  | .lift => ⟨0, 0, h⟩
  | .card => ⟨0, 0, 0⟩

/-! ### Weight -/

/-- The ball goes down by one cell. -/
def lower (a : Part → Place) : Part → Place
  | .ball => ⟨(a .ball).x, (a .ball).y, (a .ball).z - 1⟩
  | .lift => a .lift
  | .card => a .card

/-- The ball falls by some cells. -/
inductive Fall (N : Int) (T : Int → Int → Prop) (a : Part → Place) : (Part → Place) → Prop
  | stay : Fall N T a a
  | drop {b} : Fall N T a b → Ok N T (lower b) → Fall N T a (lower b)

/-- The ball lies still. -/
def Rest (N : Int) (T : Int → Int → Prop) (a : Part → Place) : Prop := Ok N T a ∧ ¬ Ok N T (lower a)

/-- One push of the hand by one cell. It takes any group of parts along. It changes the height of the
ball only if it moves the lift, so the hand itself pushes the ball only sideways. -/
def Push (N : Int) (T : Int → Int → Prop) (a b : Part → Place) : Prop :=
  Ok N T a ∧ Ok N T b ∧ Slide a b ∧ ((b .ball).z ≠ (a .ball).z → b .lift ≠ a .lift)

/-- One push, and then the ball falls until it lies still. -/
def Turn (N : Int) (T : Int → Int → Prop) (a c : Part → Place) : Prop :=
  ∃ b, Push N T a b ∧ Fall N T b c ∧ Rest N T c

/-- The number of the lane with the ball. A ball in the layer of the card counts for the upper lane. -/
def lane (a : Part → Place) : Int := if (a .ball).z ≤ 0 then (a .ball).y / 2 else (a .ball).x / 3

/-- The ball went down through a table hole. -/
def Through (a c : Part → Place) : Prop := 1 ≤ (a .ball).z ∧ (c .ball).z = 0 ∧ (c .ball).x % 3 = 1

/-- The box plays from `a` to `b` and the ball falls through exactly `k` table holes. -/
def Falls (N : Int) (T : Int → Int → Prop) (a : Part → Place) (k : Nat) (b : Part → Place) : Prop :=
  Run (fun a c => Turn N T a c ∧ ¬ Through a c) (fun a c => Turn N T a c ∧ Through a c) a k b

/-! ### The flat box -/

/-- The flat box has no lift. Its upper lanes have no bays. -/
def FlatBox (N : Int) : Cells := fun x y z =>
  (-2 ≤ x ∧ x ≤ 2 * N ∧ -2 ≤ y ∧ y ≤ 2 * N ∧ -1 ≤ z ∧ z ≤ 3) ∧
  ¬ ((z = 2 ∧ 0 ≤ x ∧ x ≤ 2 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧ x % 2 = 0) ∨
    (z = 1 ∧ -2 ≤ x ∧ x ≤ 2 * N - 1 ∧ -1 ≤ y ∧ y ≤ 2 * N - 1) ∨
    (z = 0 ∧ 0 ≤ x ∧ x ≤ 2 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧ y % 2 = 0))

/-- The holes of the flat card: one for every move, and one where lane `i` crosses lane `i`. -/
def FlatHole (N : Int) (T : Int → Int → Prop) (x y : Int) : Prop :=
  0 ≤ x ∧ x ≤ 2 * N - 2 ∧ 0 ≤ y ∧ y ≤ 2 * N - 2 ∧ x % 2 = 0 ∧ y % 2 = 0 ∧
    (x = y ∨ T (x / 2) (y / 2))

/-- The flat card of the table `T`. -/
def FlatCard (N : Int) (T : Int → Int → Prop) : Cells := fun x y z =>
  (z = 1 ∧ -2 ≤ x ∧ x ≤ 2 * N - 1 ∧ -1 ≤ y ∧ y ≤ 2 * N - 1) ∧ ¬ FlatHole N T x y

/-- The flat box holds the ball (`true`) and the card (`false`). -/
def flatShape (N : Int) (T : Int → Int → Prop) : Bool → Cells
  | true => Ball
  | false => FlatCard N T

/-- All space outside the closed flat box. -/
def flatRoom (N : Int) : Cells := fun x y z => ¬ FlatBox N x y z ∧ ¬ Strip N x y z

/-- One slide of any group of parts of the flat box. -/
def FlatSlide (N : Int) (T : Int → Int → Prop) (a b : Bool → Place) : Prop :=
  Legal (flatRoom N) (flatShape N T) a ∧ Legal (flatRoom N) (flatShape N T) b ∧ Slide a b

/-- The number of the lane with the ball in the flat box. -/
def flatLane (a : Bool → Place) : Int := if (a true).z ≤ 0 then (a true).y / 2 else (a true).x / 2

/-- The flat box plays from `a` to `b` and the lane number changes exactly `k` times. -/
def Changes (N : Int) (T : Int → Int → Prop) (a : Bool → Place) (k : Nat) (b : Bool → Place) : Prop :=
  Run (fun a c => FlatSlide N T a c ∧ flatLane c = flatLane a)
    (fun a c => FlatSlide N T a c ∧ flatLane c ≠ flatLane a) a k b

end BallCard
