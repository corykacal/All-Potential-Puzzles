/-!
WORK IN PROGRESS. So far this file holds the definitions. Still unproved: the places of
every part, the contacts of plates and rods, the play and the theorem itself.

Every puzzle with short rules is a box of sliding solid blocks.

A puzzle here is a set of pieces that each have two positions, a list of legal positions,
and moves that change one piece at a time and stay legal. A rule names at most three pieces
and says that at least one of them is in the position it names.
-/

namespace PlatesOnRods

variable {V H K I J P : Type}

/-! ### Puzzles, machines and rules

These definitions are copied from `CompactMachine.lean`. -/

/-- One piece changes position and every other piece stays. -/
def OneMove (x y : I → Bool) : Prop :=
  ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A solution of the puzzle with exactly `k` moves. -/
inductive Route (R : (V → Bool) → Prop) (x : V → Bool) : Nat → (V → Bool) → Prop
  | stay : R x → Route R x 0 x
  | move {k y z} : Route R x k y → OneMove y z → R z → Route R x (k + 1) z

/-- A play of the machine with exactly `k` visible moves. -/
inductive Play (L : (V → Bool) → (H → Bool) → Prop) (x : V → Bool) (h : H → Bool) :
    Nat → (V → Bool) → (H → Bool) → Prop
  | stay : L x h → Play L x h 0 x h
  | hidden {k y g g'} : Play L x h k y g → OneMove g g' → L y g' → Play L x h k y g'
  | visible {k y g z} : Play L x h k y g → OneMove y z → L z g → Play L x h (k + 1) z g

/-- The machine reads as the puzzle and has the same solutions of every length. -/
structure SamePuzzle (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  positions : ∀ x, R x ↔ ∃ h, L x h
  solutions : ∀ k x h y g, L x h → L y g → (Play L x h k y g ↔ Route R x k y)

theorem Play.finish {L : (V → Bool) → (H → Bool) → Prop} {x h k y g}
    (p : Play L x h k y g) : L y g := by
  cases p <;> assumption

theorem Play.trans {L : (V → Bool) → (H → Bool) → Prop} {x h k y g m z f}
    (p : Play L x h k y g) (q : Play L y g m z f) : Play L x h (k + m) z f := by
  induction q with
  | stay _ => exact p
  | hidden _ move ok ih => exact .hidden ih move ok
  | visible _ move ok ih => exact .visible ih move ok

/-- A rule lists allowed choices: some named piece is in the named position. -/
abbrev Rule (I : Type) := List (I × Bool)

/-- At least one choice of the rule is met. -/
def Holds (c : Rule I) (s : I → Bool) : Prop := ∃ l, l ∈ c ∧ s l.1 = l.2

/-- Every rule is met. -/
def Meets (F : List (Rule I)) (s : I → Bool) : Prop := ∀ c, c ∈ F → Holds c s

/-- The rule does not name one piece in both positions. Such a rule would say nothing. -/
def Sharp (c : Rule I) : Prop := ∀ i, (i, true) ∈ c → (i, false) ∈ c → False

/-- Visible and hidden pieces side by side. -/
def join (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The machine given by a list of rules. -/
def Written (F : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) : Prop :=
  Meets F (join x h)

/-! ### Solids, boxes and play with the hands -/

/-- A solid made of unit cubes. `s x y z` says that the cube at `(x, y, z)` belongs to it. -/
abbrev Solid := Int → Int → Int → Prop

/-- How far a part is shifted along the three axes. -/
abbrev Place := Int × Int × Int

/-- The cubes that a solid covers after a shift. -/
def Covers (s : Solid) (d : Place) (x y z : Int) : Prop :=
  s (x - d.1) (y - d.2.1) (z - d.2.2)

/-- A box with loose parts. Every cube outside the hollow is solid wall. Some parts show
the positions of the visible pieces. -/
structure Box (V : Type) where
  Part : Type
  hollow : Solid
  shape : Part → Solid
  shown : V → Part

/-- All parts lie in the hollow and no two parts share a cube. Every shift of every part
is allowed here, not only the shifts that we have in mind. -/
structure Box.Fits (B : Box V) (a : B.Part → Place) : Prop where
  inside : ∀ p x y z, Covers (B.shape p) (a p) x y z → B.hollow x y z
  apart : ∀ p q, p ≠ q → ∀ x y z, Covers (B.shape p) (a p) x y z →
    Covers (B.shape q) (a q) x y z → False

/-- Two places are one cube apart along one axis. -/
def Near (d e : Place) : Prop :=
  ((e.1 = d.1 + 1 ∨ e.1 = d.1 - 1) ∧ e.2.1 = d.2.1 ∧ e.2.2 = d.2.2) ∨
  (e.1 = d.1 ∧ (e.2.1 = d.2.1 + 1 ∨ e.2.1 = d.2.1 - 1) ∧ e.2.2 = d.2.2) ∨
  (e.1 = d.1 ∧ e.2.1 = d.2.1 ∧ (e.2.2 = d.2.2 + 1 ∨ e.2.2 = d.2.2 - 1))

/-- Part `p` slides by one cube and nothing else moves. -/
def Slide (p : P) (a b : P → Place) : Prop := Near (a p) (b p) ∧ ∀ q, q ≠ p → b q = a q

/-- Playing with the box. One part after the other slides by one cube. Only the slides of
shown parts are counted. -/
inductive Box.Play (B : Box V) (a : B.Part → Place) : Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → B.Play a 0 a
  | hidden {k b c p} : B.Play a k b → (∀ v, B.shown v ≠ p) → Slide p b c → B.Fits c → B.Play a k c
  | visible {k b c v} : B.Play a k b → Slide (B.shown v) b c → B.Fits c → B.Play a (k + 1) c

/-- The position `true` is one step along the second axis. -/
def bit (b : Bool) : Int := if b then 1 else 0

/-- The box shows the position `x`. -/
def Box.Reads (B : Box V) (a : B.Part → Place) (x : V → Bool) : Prop :=
  ∀ v, a (B.shown v) = (0, bit (x v), 0)

/-- The box is the same puzzle as `R`. Every arrangement of the parts shows a position. The
positions that can be shown are the legal ones. Between two full arrangements there is a
play with exactly `k` visible slides exactly when the puzzle has a solution with `k` moves. -/
structure Box.Same (B : Box V) (R : (V → Bool) → Prop) : Prop where
  shows : ∀ a, B.Fits a → ∃ x, B.Reads a x
  positions : ∀ x, R x ↔ ∃ a, B.Fits a ∧ B.Reads a x
  solutions : ∀ k a b x y, B.Fits a → B.Fits b → B.Reads a x → B.Reads b y →
    (B.Play a k b ↔ Route R x k y)

/-! ### The shapes -/

/-- What the builder has to know about the rules. Plates and rods are numbered from zero. -/
structure Plan where
  /-- the number of plates -/
  plates : Nat
  /-- the number of rods -/
  rods : Nat
  /-- rod `r` has arms in the layer `y` -/
  arm : Int → Int → Prop
  /-- plate `i` has cubes that stop the arms of rod `r` at choice `k` -/
  stop : Int → Nat → Int → Prop
  /-- rod `r` is made too wide, because its rule has no choice -/
  spoiled : Int → Prop

/-- Rod `r` has a large hole in plate `i`. -/
def Plan.named (D : Plan) (r i : Int) : Prop := D.stop r 0 i ∨ D.stop r 1 i ∨ D.stop r 2 i

/-- The windows of the rods, two cubes wide and two cubes high. -/
def Plan.window (D : Plan) (x z : Int) : Prop :=
  0 ≤ x ∧ x < 8 * D.rods ∧ 2 ≤ x % 8 ∧ x % 8 ≤ 3 ∧ 0 ≤ z ∧ z ≤ 1

/-- The hollow of the box. Every plate has a chamber two layers deep. Walls with one window
for each rod separate the chambers. Behind the last wall at each end there is a room for
each rod, and behind this room a well. The wells have different depths. -/
def Plan.hollow (D : Plan) : Solid := fun x y z =>
  (0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0 ∧ -1 - y / 3 ≤ x ∧ x ≤ 8 * D.rods ∧
    -1 ≤ z ∧ z ≤ 3 + D.plates - y / 3) ∨
  (0 ≤ y ∧ y ≤ 3 * D.plates ∧ y % 3 = 0 ∧ D.window x z) ∨
  ((y = -1 ∨ y = 3 * D.plates + 1) ∧ 0 ≤ x ∧ x < 8 * D.rods ∧ 2 ≤ x % 8 ∧ x % 8 ≤ 5 ∧
    0 ≤ z ∧ z ≤ 1) ∨
  (y ≤ -2 ∧ -1 - x / 8 ≤ y ∧ D.window x z) ∨
  (3 * D.plates + 2 ≤ y ∧ y ≤ 3 * D.plates + D.rods - x / 8 ∧ D.window x z)

/-- Rod `r` has a long core, a row of three cubes in each end room, and a row of five cubes
in each layer where a plate that it names would be wrong. -/
def Plan.rod (D : Plan) (r : Int) : Solid := fun x y z =>
  z = 0 ∧
  ((x = 8 * r + 2 ∧ -1 - r ≤ y ∧ y ≤ 3 * D.plates + D.rods - r) ∨
   ((y = -1 ∨ y = 3 * D.plates + 1) ∧ (x = 8 * r + 3 ∨ x = 8 * r + 4)) ∨
   (D.arm r y ∧ (x = 8 * r ∨ x = 8 * r + 1 ∨ x = 8 * r + 3 ∨ x = 8 * r + 4)) ∨
   (D.spoiled r ∧ y = -1 ∧ (x = 8 * r + 5 ∨ x = 8 * r + 6)))

/-- Plate `i` is one cube thick and fills one layer of its chamber except for one hole for
each rod. A rod that does not name the plate gets a hole of two by two cubes. A rod that
names it gets a hole of six by two cubes with some cubes left standing in the corners. -/
def Plan.plate (D : Plan) (i : Int) : Solid := fun x y z =>
  y = 3 * i + 1 ∧ -1 - i ≤ x ∧ x ≤ 8 * D.rods ∧ -1 ≤ z ∧ z ≤ 3 + D.plates - i ∧
  (x < 0 ∨ x = 8 * D.rods ∨ z = -1 ∨ 2 ≤ z ∨ 6 ≤ x % 8 ∨
   ((x % 8 ≤ 1 ∨ 4 ≤ x % 8) ∧ ¬ D.named (x / 8) i) ∨
   (x % 8 = 0 ∧ z = 0 ∧ D.stop (x / 8) 0 i) ∨
   (x % 8 = 5 ∧ z = 0 ∧ D.stop (x / 8) 1 i) ∨
   ((x % 8 = 0 ∨ x % 8 = 5) ∧ z = 1 ∧ D.stop (x / 8) 2 i))

/-! ### The plan of a list of rules -/

/-- Choice number `k` of a rule. A short rule repeats its choices. -/
def choice (c : Rule I) (k : Nat) : Option (I × Bool) := (c ++ c ++ c).get? k

/-- Rule number `r` of the list. -/
def nth (F : List (Rule I)) (r : Int) : Rule I := F.getD r.toNat []

/-- The plan of the list `F` of rules. The function `code` numbers the pieces. The two layers
of plate `i` are `3 i + 1` for the position `false` and `3 i + 2` for the position `true`. -/
def plan (code : I → Nat) (N : Nat) (F : List (Rule I)) : Plan where
  plates := N
  rods := F.length
  arm r y := Sharp (nth F r) ∧ ∃ l, l ∈ nth F r ∧ y = 3 * code l.1 + (if l.2 then 1 else 2)
  stop r k i := ∃ l, choice (nth F r) k = some l ∧ (code l.1 : Int) = i
  spoiled r := nth F r = []

/-- The box of a list of rules on visible and hidden pieces. There is one plate for every
piece and one rod for every rule. -/
def build (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) : Box V where
  Part := (V ⊕ H) ⊕ Fin F.length
  hollow := (plan code N F).hollow
  shape p := match p with
    | .inl i => (plan code N F).plate (code i)
    | .inr r => (plan code N F).rod (r.val : Int)
  shown v := .inl (.inl v)

end PlatesOnRods
