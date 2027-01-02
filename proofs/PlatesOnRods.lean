/-!
Plates and rods make every puzzle.

Every puzzle that is written with short rules is a closed box of loose solid blocks. The box has one
flat plate for every piece of the puzzle and one rod for every rule. All parts are made of unit
cubes. They slide and never turn.

The puzzle. It has pieces with two positions each. A move takes one piece to its other position, and
the puzzle is legal before and after the move. Short rules say what is legal. A rule names at most
three pieces and asks that at least one of them is in the position that it names. Some of the pieces
may be hidden. Their moves are free.

The box. A plate has two places, and they show the position of its piece. The only law is that all
parts lie in the hollow of the box and that no two parts share a cube. At first every part may be
shifted by any whole numbers. The proof shows that the solids leave only the places that we want.
The player slides one part at a time by one cube. Slides of visible plates are counted. All other
slides are free. A full arrangement gives the place of every part, the hidden ones included.

What is proved:

* `rules_box`. Take M rules on N pieces, the hidden ones included. The box has N plates and M rods.
  It shows exactly the legal positions. Between two full arrangements there is a play with exactly k
  visible slides exactly when the puzzle has a solution with k moves. The outside measures
  8 M + N + 3 by 3 N + 2 M + 3 by N + 7 cubes.
* `every_box`. Every set of legal positions of n pieces has such a box.
* `circuit_box`. If a circuit of g NAND gates tells which positions of n pieces are legal, then
  37 n + 40 g + 19 parts are enough.
* `machine_box` and `box_iff_undoable`. A move may also change many parts of a puzzle at once. Think
  of a turn of the Rubik's Cube. A finite puzzle of this kind is a box with some reading of its
  plates exactly when every move can be undone. `undoable_of_box` is the easy half, and it holds for
  boxes with parts of any shape.
* `pushes_play` and `build_single`. Pushing several parts at once gains nothing. It reaches the same
  arrangements with the same number of visible slides.
* `steps_route`. Walks of whole steps in which groups of parts may slide join two full arrangements
  exactly when the puzzle has a solution. By `glide_iff_whole` of GridMotion.lean the same holds for
  continuous sliding. By `printed_iff_whole` of that file it also holds for printed parts, which are
  a little smaller than their cubes. One gap for every part and one more must add up to less than
  the width of a cube.
* `build_made`. The hollow is closed on all sides. The walls, every plate and every rod are each one
  connected block.
* `box_opens`. The box can be put together. A rod cannot be pushed in lengthwise, because its ends
  are wider than the windows. But one level cut through the walls and all plates opens the box, and
  the rods stay whole. The lid, the upper halves of the plates, the rods and the lower halves of the
  plates then lift straight up one after the other. So the tray is filled from above in the opposite
  order.
* `fits_iff`. The list of all full arrangements.

How the box works. The plates stand one behind the other. Each has its own chamber, two layers deep,
and sits in one of the two layers. Walls with one window for every rod separate the chambers. The
rods run through all walls and all plates. A rod can shift by one cube to the side and by one cube
up, so it has four places. It cannot move along its length, because a row of three cubes at each end
does not pass a window that is two cubes wide.

A rod has arms in the layer where a plate that it names would be wrong. The hole of this plate has
cubes left standing in some corners. While the plate is wrong, they keep the rod out of the places
that stand for this choice of the rule. So the rod can be in a place exactly when the choice of this
place is met. The third choice has two of the four places.

Why no move gets stuck. Any two choices have places side by side. So the rod can go from one met
choice to another while the plates stand still (`allowed_joined`). If one piece moves and the rule
holds before and after, then one choice is met before and after, because the rule does not name a
piece in both positions. There the rod is out of the way (`allowed_shared`).

Why nothing else fits. Each chamber is one cube longer and one cube lower than the one before, so no
plate fits into the chamber of another. Wells behind the end walls take the tips of the rods. They
have different depths, so no rod fits into the lane of another.

Rules at the edge. A rule without choices can never be met. Its rod is too wide and fits nowhere. A
rule that names a piece in both positions always holds. Its rod has no arms. A rule with one or two
choices repeats them.

What was known. Gopalan, Kolaitis, Maneva and Papadimitriou, The connectivity of Boolean
satisfiability (2006, https://arxiv.org/abs/cs/0609072), Definition 3.1, ask that the hidden
settings over each legal position are connected and that neighbouring positions share one. By their
Lemma 3.5 rules with three choices can do this for every set of positions. `allowed_joined` and
`allowed_shared` are these two conditions for the places of a rod. Hearn and Demaine,
PSPACE-completeness of sliding-block puzzles and other problems through the nondeterministic
constraint logic model of computation (2005, https://arxiv.org/abs/cs/0205005), build sliding block
puzzles from small gadgets and show that they are hard to solve. Vergis, Steiglitz and Dickinson,
The complexity of analog computation (1986, https://www.cs.princeton.edu/~ken/MCS86.pdf), Section 7,
propose a mechanical device for rules with three choices.

In this library the nearest result is the written proof in three_positions.md. It realizes every set
of allowed settings of n switches by hidden straight bars. The notes triangle_selector.md and
compact_compiler.md give written proofs for bars and plates in ideal guides. Here the parts are
loose in a closed box without guides, every whole shift of every part is allowed at the start, and
Lean checks the shapes and the lengths of the solutions. UniversalBox.lean does the same for one box
that serves all puzzles with n pieces, with a loose key for each puzzle. The size of that box
follows the number of positions, and it is put together with all its loose parts whole. Here every
puzzle has its own box, the size follows its rules, and every plate is cut in two.

Where the hypotheses come from. The file stands alone. `every_box` takes `every_puzzle` of
CompactMachine.lean as a hypothesis. `circuit_box` takes what `circuit_machine` of that file proves.
`box_iff_undoable` takes one half of `machine_iff_undoable` of UniversalPuzzle.lean. These files and
GridMotion.lean were also joined in one run of Lean, with their theorems in place of the hypotheses.
Lean accepted the results with its three standard axioms.

Not covered. The parts never turn here. A rod is thinner than its windows and has room to tilt, so
turning needs an argument of its own. The box is closed, and the file does not say how a hand
reaches the plates or how the two halves of a plate are joined. Friction and larger gaps are not
treated. Hidden slides and the length of a continuous motion are not counted. Loops in the space of
arrangements are not treated. LoopsKept.lean treats them for plates and rods without solids.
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

/-! ### Where the parts can be -/

/-- Every arm lies in a layer of a chamber, and the plate of this chamber has a large hole
for the rod. -/
structure Plan.Sound (D : Plan) : Prop where
  layer : ∀ r y, D.arm r y → 0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0
  hole : ∀ r i s, s = 0 ∨ s = 1 → D.arm r (3 * i + 1 + s) → D.named r i

/-- A plate fits only into its own chamber, and there it has two places. -/
theorem plate_place (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (D.plate i) d x y z → D.hollow x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩
  simp only [Plan.hollow, Plan.window] at a b ⊢
  omega

/-- A rod fits only into its own window. There it has two places across and two places up
and down, and it cannot move along its length. A spoiled rod fits nowhere. -/
theorem rod_place (D : Plan) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z) :
    (d.1 = 0 ∨ d.1 = 1) ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) ∧ ¬ D.spoiled r := by
  obtain ⟨dx, dy, dz⟩ := d
  have core : ∀ t, -1 - r ≤ t → t ≤ 3 * D.plates + D.rods - r →
      D.hollow (8 * r + 2 + dx) (t + dy) dz := fun t t0 t1 =>
    h _ _ _ ⟨by simp only; omega, .inl ⟨by simp only; omega, by simp only; omega,
      by simp only; omega⟩⟩
  have row : ∀ k, k = 1 ∨ k = 2 → ∀ y, y = -1 ∨ y = 3 * (D.plates : Int) + 1 →
      D.hollow (8 * r + 2 + dx + k) (y + dy) dz := fun k hk y hy =>
    h _ _ _ ⟨by simp only; omega, .inr (.inl ⟨by simp only; omega, by simp only; omega⟩)⟩
  have low := core (-1 - r) (by omega) (by omega)
  have high := core (3 * D.plates + D.rods - r) (by omega) (by omega)
  have bound : r - D.rods < dy ∧ dy ≤ r := by
    simp only [Plan.hollow, Plan.window] at low high
    omega
  have mid : D.window (8 * r + 2 + dx) dz := by
    have m := core (-dy) (by omega) (by omega)
    simp only [Plan.hollow] at m
    rcases m with m | m | m | m | m
    · omega
    · exact m.2.2.2
    · omega
    · omega
    · omega
  have long : dy = r - (8 * r + 2 + dx) / 8 := by
    simp only [Plan.hollow, Plan.window] at low high mid
    omega
  have still : dy = 0 := by
    have a1 := row 1 (by omega) (-1) (by omega)
    have a2 := row 2 (by omega) (-1) (by omega)
    have b1 := row 1 (by omega) (3 * D.plates + 1) (by omega)
    have b2 := row 2 (by omega) (3 * D.plates + 1) (by omega)
    simp only [Plan.hollow, Plan.window] at a1 a2 b1 b2 mid
    have up : ¬ 0 < dy := by omega
    have down : ¬ dy < 0 := by omega
    omega
  simp only [Plan.window] at mid
  refine ⟨by simp only; omega, still, by simp only; omega, fun sp => ?_⟩
  have wide : D.hollow (8 * r + 6 + dx) (-1 + dy) dz :=
    h _ _ _ ⟨by simp only; omega, .inr (.inr (.inr ⟨sp, by simp only; omega,
      by simp only; omega⟩))⟩
  simp only [Plan.hollow, Plan.window] at wide
  omega

/-- A plate fits into both places of its chamber. -/
theorem plate_fits (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (s : Int)
    (hs : s = 0 ∨ s = 1) (x y z : Int) (h : Covers (D.plate i) (0, s, 0) x y z) :
    D.hollow x y z := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  simp only at h1 h2 h3 h4 h5
  exact .inl (by omega)

/-- A rod that is not spoiled fits into all four places of its window. -/
theorem rod_fits (D : Plan) (sound : D.Sound) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods)
    (good : ¬ D.spoiled r) (p q : Int) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1)
    (x y z : Int) (h : Covers (D.rod r) (p, 0, q) x y z) : D.hollow x y z := by
  obtain ⟨hz, h⟩ := h
  simp only [good, false_and, or_false] at hz h
  rcases h with h | h | ⟨arm, h⟩
  · have win : D.window x z := by
      unfold Plan.window
      omega
    have layers : y ≤ -2 ∨ (y = -1 ∨ y = 3 * (D.plates : Int) + 1) ∨
        (0 ≤ y ∧ y ≤ 3 * (D.plates : Int) ∧ y % 3 = 0) ∨
        (0 ≤ y ∧ y < 3 * (D.plates : Int) ∧ y % 3 ≠ 0) ∨ 3 * (D.plates : Int) + 2 ≤ y := by
      omega
    rcases layers with c | c | c | c | c
    · exact .inr (.inr (.inr (.inl ⟨c, by omega, win⟩)))
    · exact .inr (.inr (.inl ⟨c, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · exact .inr (.inl ⟨c.1, c.2.1, c.2.2, win⟩)
    · exact .inl ⟨c.1, c.2.1, c.2.2, by omega, by omega, by omega, by omega⟩
    · exact .inr (.inr (.inr (.inr ⟨c, by omega, win⟩)))
  · exact .inr (.inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩))
  · have l := sound.layer _ _ arm
    simp only [Int.sub_zero] at l
    exact .inl ⟨l.1, l.2.1, l.2.2, by omega, by omega, by omega, by omega⟩

/-- Plates in different chambers never touch each other. -/
theorem plates_apart (D : Plan) (i j : Int) (ne : i ≠ j) (s t : Int) (hs : s = 0 ∨ s = 1)
    (ht : t = 0 ∨ t = 1) (x y z : Int) (h : Covers (D.plate i) (0, s, 0) x y z)
    (g : Covers (D.plate j) (0, t, 0) x y z) : False := by
  have a := h.1
  have b := g.1
  simp only at a b
  omega

/-- A cube of a rod lies at the height of the rod and between the walls of its own columns.
Outside the window and the end rooms it is a cube of an arm. -/
theorem rod_cube (D : Plan) (r : Int) (good : ¬ D.spoiled r) (p q : Int)
    (hp : p = 0 ∨ p = 1) (x y z : Int) (h : Covers (D.rod r) (p, 0, q) x y z) :
    z = q ∧ x / 8 = r ∧ x % 8 ≤ 5 ∧
      ((2 ≤ x % 8 ∧ x % 8 ≤ 3) ∨ (y = -1 ∨ y = 3 * D.plates + 1) ∨
        (D.arm r y ∧ (x % 8 = 0 → p = 0) ∧ (x % 8 = 5 → p = 1))) := by
  obtain ⟨hz, h⟩ := h
  simp only [good, false_and, or_false, Int.sub_zero] at hz h
  refine ⟨by omega, ?_⟩
  rcases h with h | h | ⟨arm, h⟩
  · exact ⟨by omega, by omega, .inl (by omega)⟩
  · exact ⟨by omega, by omega, .inr (.inl h.1)⟩
  · exact ⟨by omega, by omega, .inr (.inr ⟨arm, by omega, by omega⟩)⟩

/-- A cube of a plate in the columns of a rod that it knows is one of the cubes left
standing in the corners of the hole. -/
theorem plate_cube (D : Plan) (i s x y z : Int) (h : Covers (D.plate i) (0, s, 0) x y z)
    (x0 : 0 ≤ x) (xM : x < 8 * D.rods) (z0 : 0 ≤ z) (z1 : z ≤ 1) (x5 : x % 8 ≤ 5) :
    y = 3 * i + 1 + s ∧ (x % 8 ≤ 1 ∨ 4 ≤ x % 8) ∧ (D.named (x / 8) i →
      (x % 8 = 0 ∧ z = 0 ∧ D.stop (x / 8) 0 i) ∨ (x % 8 = 5 ∧ z = 0 ∧ D.stop (x / 8) 1 i) ∨
      ((x % 8 = 0 ∨ x % 8 = 5) ∧ z = 1 ∧ D.stop (x / 8) 2 i)) := by
  obtain ⟨hy, -, -, -, -, g⟩ := h
  simp only [Int.sub_zero] at hy g
  refine ⟨by omega, ?_⟩
  rcases g with g | g | g | g | g | g | g | g | g
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨g.1, fun n => absurd n g.2⟩
  · exact ⟨by omega, fun _ => .inl g⟩
  · exact ⟨by omega, fun _ => .inr (.inl g)⟩
  · exact ⟨by omega, fun _ => .inr (.inr g)⟩

/-- Rods in different windows never touch each other. -/
theorem rods_apart (D : Plan) (r s : Int) (ne : r ≠ s) (p q u v : Int) (hp : p = 0 ∨ p = 1)
    (hu : u = 0 ∨ u = 1) (rs : ¬ D.spoiled r) (ss : ¬ D.spoiled s) (x y z : Int)
    (h : Covers (D.rod r) (p, 0, q) x y z) (g : Covers (D.rod s) (u, 0, v) x y z) : False :=
  ne ((rod_cube D r rs p q hp x y z h).2.1.symm.trans (rod_cube D s ss u v hu x y z g).2.1)

/-- The choice that a rod uses in a place: number 2 in the upper places, and number 0 or 1
in the lower places. -/
def pick (p q : Int) : Nat := if q = 1 then 2 else if p = 1 then 1 else 0

/-- A rod and a plate share a cube exactly when the rod has arms in the layer of the plate
and the plate stops them at the choice that the rod uses. -/
theorem contact (D : Plan) (sound : D.Sound) (r i : Int) (r0 : 0 ≤ r) (rM : r < D.rods)
    (i0 : 0 ≤ i) (iN : i < D.plates) (good : ¬ D.spoiled r) (p q s : Int)
    (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hs : s = 0 ∨ s = 1) :
    (∃ x y z, Covers (D.rod r) (p, 0, q) x y z ∧ Covers (D.plate i) (0, s, 0) x y z) ↔
      D.arm r (3 * i + 1 + s) ∧ D.stop r (pick p q) i := by
  constructor
  · rintro ⟨x, y, z, h, g⟩
    obtain ⟨hz, hx, x5, h⟩ := rod_cube D r good p q hp x y z h
    obtain ⟨hy, side, g⟩ := plate_cube D i s x y z g (by omega) (by omega) (by omega)
      (by omega) x5
    rcases h with h | h | ⟨arm, left, right⟩
    · omega
    · omega
    · rw [hy] at arm
      rw [hx] at g
      refine ⟨arm, ?_⟩
      rcases g (sound.hole r i s hs arm) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨-, b, c⟩
      · have : pick p q = 0 := by
          unfold pick
          rw [if_neg (by omega), if_neg (by omega)]
        exact this ▸ c
      · have : pick p q = 1 := by
          unfold pick
          rw [if_neg (by omega), if_pos (by omega)]
        exact this ▸ c
      · have : pick p q = 2 := by
          unfold pick
          rw [if_pos (by omega)]
        exact this ▸ c
  · rintro ⟨arm, stop⟩
    have hr0 : (8 * r) / 8 = r := by omega
    have hr5 : (8 * r + 5) / 8 = r := by omega
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · refine ⟨8 * r, 3 * i + 1 + s, 0, ⟨by simp only; omega, .inr (.inr (.inl ⟨?_, ?_⟩))⟩,
        by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, ?_⟩
      · simpa only [Int.sub_zero] using arm
      · simp only; omega
      · simp only [Int.sub_zero, hr0]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, trivial, stop⟩))))))
    · refine ⟨8 * r, 3 * i + 1 + s, 1, ⟨by simp only; omega, .inr (.inr (.inl ⟨?_, ?_⟩))⟩,
        by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, ?_⟩
      · simpa only [Int.sub_zero] using arm
      · simp only; omega
      · simp only [Int.sub_zero, hr0]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, trivial, stop⟩)))))))
    · refine ⟨8 * r + 5, 3 * i + 1 + s, 0, ⟨by simp only; omega, .inr (.inr (.inl ⟨?_, ?_⟩))⟩,
        by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, ?_⟩
      · simpa only [Int.sub_zero] using arm
      · simp only; omega
      · simp only [Int.sub_zero, hr5]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, trivial, stop⟩)))))))
    · refine ⟨8 * r + 5, 3 * i + 1 + s, 1, ⟨by simp only; omega, .inr (.inr (.inl ⟨?_, ?_⟩))⟩,
        by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, ?_⟩
      · simpa only [Int.sub_zero] using arm
      · simp only; omega
      · simp only [Int.sub_zero, hr5]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, trivial, stop⟩)))))))

/-! ### The places that a rule allows -/

/-- The choice that a rod uses when its two coordinates are the two bits. -/
def use (w : Bool × Bool) : Nat := if w.2 then 2 else if w.1 then 1 else 0

theorem pick_bit (w : Bool × Bool) : pick (bit w.1) (bit w.2) = use w := by
  obtain ⟨p, q⟩ := w
  cases p <;> cases q <;> rfl

theorem use_le (w : Bool × Bool) : use w ≤ 2 := by
  obtain ⟨p, q⟩ := w
  cases p <;> cases q <;> decide

/-- The rod of rule `c` may be in place `w` when the pieces are in position `s`. The rod
looks at one choice of the rule in every place, and this choice has to be met. A rule that
names a piece in both positions always holds, and its rod is free. -/
def Allowed (c : Rule I) (s : I → Bool) (w : Bool × Bool) : Prop :=
  c ≠ [] ∧ (Sharp c → ∃ l, choice c (use w) = some l ∧ s l.1 = l.2)

theorem choice_mem {c : Rule I} {k : Nat} {l : I × Bool} (h : choice c k = some l) : l ∈ c := by
  have := List.get?_mem h
  simpa using this

theorem choice_some {c : Rule I} (ne : c ≠ []) {k : Nat} (hk : k ≤ 2) :
    ∃ l, choice c k = some l := by
  have long : k < (c ++ c ++ c).length := by
    have : 0 < c.length := List.length_pos.mpr ne
    simp only [List.length_append]
    omega
  exact ⟨_, List.get?_eq_get long⟩

theorem choice_all {c : Rule I} (small : c.length ≤ 3) {l : I × Bool} (h : l ∈ c) :
    choice c 0 = some l ∨ choice c 1 = some l ∨ choice c 2 = some l := by
  match c, small, h with
  | [a], _, h =>
    simp only [List.mem_singleton] at h
    exact .inl (by rw [h]; rfl)
  | [a, b], _, h =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (.inl (by rw [h]; rfl))
  | [a, b, d], _, h =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (.inl (by rw [h]; rfl))
    · exact .inr (.inr (by rw [h]; rfl))
  | _ :: _ :: _ :: _ :: _, small, _ =>
    simp only [List.length_cons] at small
    omega

theorem choice_use {c : Rule I} (small : c.length ≤ 3) {l : I × Bool} (h : l ∈ c) :
    ∃ w, choice c (use w) = some l := by
  rcases choice_all small h with h | h | h
  · exact ⟨(false, false), h⟩
  · exact ⟨(true, false), h⟩
  · exact ⟨(false, true), h⟩

/-- If the rod has a place, then the rule holds. -/
theorem allowed_holds {c : Rule I} {s : I → Bool} {w : Bool × Bool} (h : Allowed c s w) :
    Holds c s := by
  by_cases sharp : Sharp c
  · obtain ⟨l, hl, e⟩ := h.2 sharp
    exact ⟨l, choice_mem hl, e⟩
  · refine Classical.byContradiction fun no => sharp fun i yes' no' => no ?_
    cases e : s i
    · exact ⟨_, no', e⟩
    · exact ⟨_, yes', e⟩

/-- If the rule holds, then the rod has a place. -/
theorem holds_allowed {c : Rule I} (small : c.length ≤ 3) {s : I → Bool} (h : Holds c s) :
    ∃ w, Allowed c s w := by
  obtain ⟨l, hl, e⟩ := h
  obtain ⟨w, hw⟩ := choice_use small hl
  exact ⟨w, List.ne_nil_of_mem hl, fun _ => ⟨l, hw, e⟩⟩

/-- If one piece changes and the rule holds before and after the change, then the rod has a
place that is allowed before and after the change. -/
theorem allowed_shared {c : Rule I} (small : c.length ≤ 3) {s t : I → Bool} (move : OneMove s t)
    (hs : Holds c s) (ht : Holds c t) : ∃ w, Allowed c s w ∧ Allowed c t w := by
  by_cases sharp : Sharp c
  · have both : ∃ l, l ∈ c ∧ s l.1 = l.2 ∧ t l.1 = l.2 := by
      obtain ⟨i, change, rest⟩ := move
      obtain ⟨l, hl, e⟩ := hs
      obtain ⟨m, hm, f⟩ := ht
      by_cases li : l.1 = i
      · by_cases mi : m.1 = i
        · exfalso
          obtain ⟨_, a⟩ := l
          obtain ⟨_, b⟩ := m
          simp only at li mi e f
          subst li
          subst mi
          rw [e, f] at change
          cases a <;> cases b
          · exact change rfl
          · exact sharp _ hm hl
          · exact sharp _ hl hm
          · exact change rfl
        · exact ⟨m, hm, by rw [← rest _ mi, f], f⟩
      · exact ⟨l, hl, e, by rw [rest _ li, e]⟩
    obtain ⟨l, hl, e, f⟩ := both
    obtain ⟨w, hw⟩ := choice_use small hl
    have ne := List.ne_nil_of_mem hl
    exact ⟨w, ⟨ne, fun _ => ⟨l, hw, e⟩⟩, ⟨ne, fun _ => ⟨l, hw, f⟩⟩⟩
  · obtain ⟨l, hl, -⟩ := hs
    have ne := List.ne_nil_of_mem hl
    exact ⟨(false, false), ⟨ne, fun h => absurd h sharp⟩, ⟨ne, fun h => absurd h sharp⟩⟩

/-- One of the two bits changes. -/
def Hop (w v : Bool × Bool) : Prop := (v.1 ≠ w.1 ∧ v.2 = w.2) ∨ (v.1 = w.1 ∧ v.2 ≠ w.2)

/-- A walk through places that satisfy `A`. -/
inductive Walk (A : Bool × Bool → Prop) (w : Bool × Bool) : Bool × Bool → Prop
  | stay : A w → Walk A w w
  | hop {u v} : Walk A w u → Hop u v → A v → Walk A w v

/-- While the pieces stand still, the rod can walk between any two allowed places. -/
theorem allowed_joined {c : Rule I} {s : I → Bool} {w v : Bool × Bool} (hw : Allowed c s w)
    (hv : Allowed c s v) : Walk (Allowed c s) w v := by
  obtain ⟨p, q⟩ := w
  obtain ⟨p', q'⟩ := v
  have upper : ∀ a b, Allowed c s (a, true) → Allowed c s (b, true) := fun _ _ h => h
  by_cases hp : p' = p
  · by_cases hq : q' = q
    · subst hp
      subst hq
      exact .stay hw
    · exact .hop (.stay hw) (.inr ⟨hp, hq⟩) hv
  · by_cases hq : q' = q
    · exact .hop (.stay hw) (.inl ⟨hp, hq⟩) hv
    · cases q
      · have : q' = true := by simpa using hq
        subst this
        have first : Walk (Allowed c s) (p, false) (p, true) :=
          .hop (.stay hw) (.inr ⟨rfl, hq⟩) (upper p' p hv)
        exact .hop first (.inl ⟨hp, rfl⟩) hv
      · have first : Walk (Allowed c s) (p, true) (p', true) :=
          .hop (.stay hw) (.inl ⟨hp, rfl⟩) (upper p p' hw)
        exact .hop first (.inr ⟨rfl, hq⟩) hv

/-! ### The full arrangements -/

theorem nth_small {F : List (Rule I)} (small : ∀ c, c ∈ F → c.length ≤ 3) (r : Int) :
    (nth F r).length ≤ 3 := by
  show ((F.get? r.toNat).getD []).length ≤ 3
  cases e : F.get? r.toNat with
  | none => exact Nat.zero_le _
  | some c => exact small c (List.get?_mem e)

/-- The arms of a choice lie in the layer where the plate of its piece is wrong. -/
theorem layer_iff (m n : Nat) (a b : Bool) :
    3 * (m : Int) + 1 + bit a = 3 * n + (if b then 1 else 2) ↔ m = n ∧ b ≠ a := by
  cases a <;> cases b <;> simp [bit] <;> omega

theorem plan_sound {code : I → Nat} {N : Nat} (lt : ∀ i, code i < N) {F : List (Rule I)}
    (small : ∀ c, c ∈ F → c.length ≤ 3) : (plan code N F).Sound := by
  constructor
  · rintro r y ⟨-, l, -, hy⟩
    have := lt l.1
    simp only [plan]
    split at hy <;> omega
  · rintro r i s hs ⟨-, l, hl, hy⟩
    have hi : (code l.1 : Int) = i := by split at hy <;> omega
    rcases choice_all (nth_small small r) hl with h | h | h
    · exact .inl ⟨l, h, hi⟩
    · exact .inr (.inl ⟨l, h, hi⟩)
    · exact .inr (.inr ⟨l, h, hi⟩)

/-- A rod is free of all plates exactly in the places that its rule allows. -/
theorem free_iff {code : I → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    {F : List (Rule I)} {r : Int} {s : I → Bool} {w : Bool × Bool} (ne : nth F r ≠ []) :
    Allowed (nth F r) s w ↔ ∀ j, ¬ ((plan code N F).arm r (3 * code j + 1 + bit (s j)) ∧
      (plan code N F).stop r (use w) (code j)) := by
  constructor
  · rintro ⟨-, h⟩ j ⟨⟨sharp, l, hl, hy⟩, m, hm, mj⟩
    obtain ⟨k, hk, e⟩ := h sharp
    have km : k = m := Option.some.inj (hk.symm.trans hm)
    subst km
    have hk := choice_mem hk
    obtain ⟨jl, wrong⟩ := (layer_iff _ _ _ _).mp hy
    have mj := inj _ _ (Int.ofNat.inj mj)
    have lj := inj _ _ jl
    obtain ⟨_, a⟩ := k
    obtain ⟨_, b⟩ := l
    simp only at mj lj e wrong
    subst mj
    subst lj
    rw [e] at wrong
    cases a <;> cases b
    · exact wrong rfl
    · exact sharp _ hl hk
    · exact sharp _ hk hl
    · exact wrong rfl
  · intro free
    refine ⟨ne, fun sharp => ?_⟩
    obtain ⟨l, hl⟩ := choice_some ne (use_le w)
    exact ⟨l, hl, Classical.byContradiction fun wrong => free l.1
      ⟨⟨sharp, l, choice_mem hl, (layer_iff _ _ _ _).mpr ⟨rfl, fun e => wrong e.symm⟩⟩,
        l, hl, rfl⟩⟩

/-- The arrangement that belongs to a position of the plates and a place of every rod. -/
def place {m : Nat} (s : I → Bool) (w : Fin m → Bool × Bool) : I ⊕ Fin m → Place
  | .inl i => (0, bit (s i), 0)
  | .inr r => (bit (w r).1, 0, bit (w r).2)

theorem bit_or (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp [bit] at h ⊢

theorem bit_of {d : Int} (h : d = 0 ∨ d = 1) : d = bit (decide (d = 1)) := by
  rcases h with rfl | rfl <;> rfl

theorem nth_get (F : List (Rule I)) (r : Fin F.length) : nth F (r.val : Int) = F.get r := by
  show (F.get? r.val).getD [] = F.get r
  rw [List.get?_eq_get r.isLt]
  rfl

/-- The full arrangements of the box are known. Every plate is in one of its two places,
every rod is in one of its four places, and every rule allows the place of its rod. -/
theorem fits_iff {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    (a : (V ⊕ H) ⊕ Fin F.length → Place) :
    (build code N F).Fits a ↔
      ∃ s w, a = place s w ∧ ∀ r : Fin F.length, Allowed (F.get r) s (w r) := by
  have sound := plan_sound lt small
  have touch := contact (plan code N F) sound
  constructor
  · intro fits
    have hp : ∀ i, (a (.inl i)).1 = 0 ∧ ((a (.inl i)).2.1 = 0 ∨ (a (.inl i)).2.1 = 1) ∧
        (a (.inl i)).2.2 = 0 := fun i =>
      plate_place (plan code N F) (code i) (by omega) (Int.ofNat_lt.mpr (lt i)) _
        (fits.inside (.inl i))
    have hr : ∀ r : Fin F.length, ((a (.inr r)).1 = 0 ∨ (a (.inr r)).1 = 1) ∧
        (a (.inr r)).2.1 = 0 ∧ ((a (.inr r)).2.2 = 0 ∨ (a (.inr r)).2.2 = 1) ∧
        ¬ (plan code N F).spoiled r.val := fun r =>
      rod_place (plan code N F) r.val (by omega) (Int.ofNat_lt.mpr r.isLt) _
        (fits.inside (.inr r))
    have shape : a = place (fun i => decide ((a (.inl i)).2.1 = 1))
        (fun r => (decide ((a (.inr r)).1 = 1), decide ((a (.inr r)).2.2 = 1))) := by
      funext p
      cases p with
      | inl i =>
        obtain ⟨h1, h2, h3⟩ := hp i
        exact Prod.ext h1 (Prod.ext (bit_of h2) h3)
      | inr r =>
        obtain ⟨h1, h2, h3, -⟩ := hr r
        exact Prod.ext (bit_of h1) (Prod.ext h2 (bit_of h3))
    refine ⟨_, _, shape, fun r => ?_⟩
    have good := (hr r).2.2.2
    rw [← nth_get]
    refine (free_iff inj (N := N) good).mpr fun j hit => ?_
    rw [← pick_bit] at hit
    obtain ⟨x, y, z, h, g⟩ := (touch r.val (code j) (by omega) (Int.ofNat_lt.mpr r.isLt)
      (by omega) (Int.ofNat_lt.mpr (lt j)) good _ _ _ (bit_or _) (bit_or _) (bit_or _)).mpr hit
    refine fits.apart (.inr r) (.inl j) (by simp) x y z ?_ ?_
    · rw [shape]
      exact h
    · rw [shape]
      exact g
  · rintro ⟨s, w, rfl, ok⟩
    have good : ∀ r : Fin F.length, ¬ (plan code N F).spoiled r.val := fun r empty =>
      (ok r).1 (nth_get F r ▸ empty)
    have free : ∀ (r : Fin F.length) (j : V ⊕ H) (x y z : Int),
        Covers ((plan code N F).rod r.val) (bit (w r).1, 0, bit (w r).2) x y z →
        Covers ((plan code N F).plate (code j)) (0, bit (s j), 0) x y z → False := by
      intro r j x y z h g
      have hit := (touch r.val (code j) (by omega) (Int.ofNat_lt.mpr r.isLt)
        (by omega) (Int.ofNat_lt.mpr (lt j)) (good r) _ _ _ (bit_or _) (bit_or _)
        (bit_or _)).mp ⟨x, y, z, h, g⟩
      rw [pick_bit] at hit
      have ok' := ok r
      rw [← nth_get] at ok'
      exact (free_iff inj (N := N) (good r)).mp ok' j hit
    constructor
    · intro p x y z h
      cases p with
      | inl i =>
        exact plate_fits (plan code N F) (code i) (by omega) (Int.ofNat_lt.mpr (lt i)) _
          (bit_or _) x y z h
      | inr r =>
        exact rod_fits (plan code N F) sound r.val (by omega) (Int.ofNat_lt.mpr r.isLt)
          (good r) _ _ (bit_or _) (bit_or _) x y z h
    · intro p q ne x y z h g
      cases p with
      | inl i =>
        cases q with
        | inl j =>
          exact plates_apart (plan code N F) (code i) (code j)
            (fun e => ne (congrArg Sum.inl (inj _ _ (Int.ofNat.inj e)))) _ _
            (bit_or _) (bit_or _) x y z h g
        | inr r => exact free r i x y z g h
      | inr r =>
        cases q with
        | inl j => exact free r j x y z h g
        | inr t =>
          exact rods_apart (plan code N F) r.val t.val
            (fun e => ne (congrArg Sum.inr (Fin.ext (Int.ofNat.inj e)))) _ _ _ _
            (bit_or _) (bit_or _) (good r) (good t) x y z h g

/-! ### Playing with plates and rods -/

theorem Box.Play.trans {B : Box V} {a b c : B.Part → Place} {k m : Nat} (p : B.Play a k b)
    (q : B.Play b m c) : B.Play a (k + m) c := by
  induction q with
  | stay _ => exact p
  | hidden _ other move ok ih => exact .hidden ih other move ok
  | visible _ move ok ih => exact .visible ih move ok

theorem bit_step {a b : Bool} (h : b ≠ a) : bit b = bit a + 1 ∨ bit b = bit a - 1 := by
  cases a <;> cases b
  · exact absurd rfl h
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd rfl h

/-- Every rule allows the place of its rod. -/
def Seated (F : List (Rule I)) (s : I → Bool) (w : Fin F.length → Bool × Bool) : Prop :=
  ∀ r, Allowed (F.get r) s (w r)

theorem seated_meets {F : List (Rule I)} {s : I → Bool} {w : Fin F.length → Bool × Bool}
    (h : Seated F s w) : Meets F s := by
  intro c hc
  obtain ⟨r, hr⟩ := List.get_of_mem hc
  exact hr ▸ allowed_holds (h r)

theorem meets_seated {F : List (Rule I)} (small : ∀ c, c ∈ F → c.length ≤ 3) {s : I → Bool}
    (h : Meets F s) : ∃ w, Seated F s w := by
  have each : ∀ r : Fin F.length, ∃ v, Allowed (F.get r) s v := fun r =>
    holds_allowed (small _ (List.get_mem F r.val r.isLt)) (h _ (List.get_mem F r.val r.isLt))
  exact ⟨fun r => Classical.choose (each r), fun r => Classical.choose_spec (each r)⟩

/-- All rods together have places that suit both ends of a legal move of one plate. -/
theorem seated_shared {F : List (Rule I)} (small : ∀ c, c ∈ F → c.length ≤ 3) {s t : I → Bool}
    (move : OneMove s t) (hs : Meets F s) (ht : Meets F t) :
    ∃ w, Seated F s w ∧ Seated F t w := by
  have each : ∀ r : Fin F.length, ∃ v, Allowed (F.get r) s v ∧ Allowed (F.get r) t v := fun r =>
    allowed_shared (small _ (List.get_mem F r.val r.isLt)) move
      (hs _ (List.get_mem F r.val r.isLt)) (ht _ (List.get_mem F r.val r.isLt))
  exact ⟨fun r => Classical.choose (each r), fun r => (Classical.choose_spec (each r)).1,
    fun r => (Classical.choose_spec (each r)).2⟩

/-- Rod `r` goes to the place `v`. -/
def put {m : Nat} (w : Fin m → Bool × Bool) (r : Fin m) (v : Bool × Bool) :
    Fin m → Bool × Bool :=
  fun t => if t = r then v else w t

theorem put_same {m : Nat} (w : Fin m → Bool × Bool) (r : Fin m) (v : Bool × Bool) :
    put w r v r = v := if_pos rfl

theorem put_other {m : Nat} (w : Fin m → Bool × Bool) {r t : Fin m} (v : Bool × Bool)
    (ne : t ≠ r) : put w r v t = w t := if_neg ne

theorem hop_near {u v : Bool × Bool} (h : Hop u v) :
    Near (bit u.1, 0, bit u.2) (bit v.1, 0, bit v.2) := by
  rcases h with ⟨h, e⟩ | ⟨e, h⟩
  · exact .inl ⟨bit_step h, rfl, by rw [e]⟩
  · exact .inr (.inr ⟨by rw [e], rfl, bit_step h⟩)

section play

variable {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
  (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
include inj lt small

/-- One rod walks while everything else stands still. -/
theorem rod_walk {s : V ⊕ H → Bool} {w : Fin F.length → Bool × Bool} (ok : Seated F s w)
    (r : Fin F.length) {v : Bool × Bool} (walk : Walk (Allowed (F.get r) s) (w r) v) :
    (build code N F).Play (place s w) 0 (place s (put w r v)) ∧ Seated F s (put w r v) := by
  have seat : ∀ u, Allowed (F.get r) s u → Seated F s (put w r u) := by
    intro u hu t
    by_cases e : t = r
    · subst e
      rw [put_same]
      exact hu
    · rw [put_other _ _ e]
      exact ok t
  have fits : ∀ u, Allowed (F.get r) s u → (build code N F).Fits (place s (put w r u)) :=
    fun u hu => (fits_iff inj lt small _).mpr ⟨s, _, rfl, seat u hu⟩
  induction walk with
  | stay h =>
    have same : put w r (w r) = w := by
      funext t
      by_cases e : t = r
      · subst e
        exact put_same _ _ _
      · exact put_other _ _ e
    refine ⟨?_, seat _ h⟩
    have := fits _ h
    rw [same] at this ⊢
    exact .stay this
  | @hop u v _ hop hv ih =>
    refine ⟨.hidden (p := .inr r) ih.1 (fun _ => by simp [build]) ⟨?_, ?_⟩ (fits v hv), seat _ hv⟩
    · show Near (bit (put w r u r).1, 0, bit (put w r u r).2)
        (bit (put w r v r).1, 0, bit (put w r v r).2)
      rw [put_same, put_same]
      exact hop_near hop
    · intro q hq
      cases q with
      | inl _ => rfl
      | inr t =>
        have ne : t ≠ r := fun e => hq (congrArg Sum.inr e)
        show (bit (put w r v t).1, 0, bit (put w r v t).2) =
          (bit (put w r u t).1, (0 : Int), bit (put w r u t).2)
        rw [put_other _ _ ne, put_other _ _ ne]

/-- While the plates stand still, the rods can go from any allowed places to any others. -/
theorem rods_joined {s : V ⊕ H → Bool} {w w' : Fin F.length → Bool × Bool} (ok : Seated F s w)
    (ok' : Seated F s w') : (build code N F).Play (place s w) 0 (place s w') := by
  have part : ∀ k, k ≤ F.length → ∃ u, (∀ r : Fin F.length, u r = if r.val < k then w' r else w r) ∧
      Seated F s u ∧ (build code N F).Play (place s w) 0 (place s u) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨w, fun r => by simp, ok, .stay ((fits_iff inj lt small _).mpr ⟨s, _, rfl, ok⟩)⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hu, seated, play⟩ := ih (by omega)
      have walk := allowed_joined (seated ⟨k, hk⟩) (ok' ⟨k, hk⟩)
      obtain ⟨more, seated'⟩ := rod_walk inj lt small seated ⟨k, hk⟩ walk
      refine ⟨_, fun r => ?_, seated', play.trans more⟩
      by_cases e : r = ⟨k, hk⟩
      · subst e
        rw [put_same, if_pos (by simp only; omega)]
      · have ne : r.val ≠ k := fun h => e (Fin.ext h)
        rw [put_other _ _ e, hu]
        by_cases less : r.val < k
        · rw [if_pos less, if_pos (by omega)]
        · rw [if_neg less, if_neg (by omega)]
  obtain ⟨u, hu, -, play⟩ := part F.length (Nat.le_refl _)
  have : u = w' := by
    funext r
    rw [hu, if_pos r.isLt]
  exact this ▸ play

end play

theorem join_parts (s : V ⊕ H → Bool) : s = join (fun v => s (.inl v)) (fun e => s (.inr e)) := by
  funext i
  cases i <;> rfl

theorem place_pieces {m : Nat} {s t : I → Bool} {w u : Fin m → Bool × Bool}
    (h : place s w = place t u) : s = t := by
  funext i
  have : (0, bit (s i), 0) = ((0, bit (t i), 0) : Place) := congrFun h (.inl i)
  exact bit_inj (congrArg (fun d : Place => d.2.1) this)

/-- A slide of a plate changes the position of its piece and nothing else. -/
theorem slide_plate {m : Nat} {s t : I → Bool} {w u : Fin m → Bool × Bool} {i : I}
    (h : Slide (.inl i) (place s w) (place t u)) : t i ≠ s i ∧ ∀ j, j ≠ i → t j = s j := by
  refine ⟨fun e => ?_, fun j ne => ?_⟩
  · have near : Near (0, bit (s i), 0) (0, bit (t i), 0) := h.1
    rw [e] at near
    simp only [Near] at near
    omega
  · have : (0, bit (t j), 0) = ((0, bit (s j), 0) : Place) :=
      h.2 (.inl j) (fun e => ne (Sum.inl.inj e))
    exact bit_inj (congrArg (fun d : Place => d.2.1) this)

/-- A slide of a rod does not change the position of any piece. -/
theorem slide_rod {m : Nat} {s t : I → Bool} {w u : Fin m → Bool × Bool} {r : Fin m}
    (h : Slide (.inr r) (place s w) (place t u)) : t = s := by
  funext j
  have : (0, bit (t j), 0) = ((0, bit (s j), 0) : Place) := h.2 (.inl j) (by simp)
  exact bit_inj (congrArg (fun d : Place => d.2.1) this)

/-- A plate slides when its piece changes and the rods stand still. -/
theorem plate_slides {m : Nat} {s t : I → Bool} (w : Fin m → Bool × Bool) {i : I}
    (change : t i ≠ s i) (rest : ∀ j, j ≠ i → t j = s j) :
    Slide (.inl i) (place s w) (place t w) := by
  refine ⟨.inr (.inl ⟨rfl, bit_step change, rfl⟩), fun q hq => ?_⟩
  cases q with
  | inl j =>
    show (0, bit (t j), 0) = ((0, bit (s j), 0) : Place)
    rw [rest j fun e => hq (congrArg Sum.inl e)]
  | inr _ => rfl

section play

variable {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
  (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
include inj lt small

/-- Every play with the box is a play with the rules. -/
theorem play_rules {a b : (V ⊕ H) ⊕ Fin F.length → Place} {k : Nat}
    (p : (build code N F).Play a k b) {x : V → Bool} {h : H → Bool}
    {w : Fin F.length → Bool × Bool} (ha : a = place (join x h) w) :
    ∃ y g u, b = place (join y g) u ∧ Play (Written F) x h k y g := by
  have known := fits_iff inj lt small
  have written : ∀ {y g u}, (build code N F).Fits (place (join y g) u) → Written F y g := by
    intro y g u fits
    obtain ⟨s, u', e, ok⟩ := (known _).mp fits
    rw [Written, place_pieces e]
    exact seated_meets ok
  induction p with
  | stay fits =>
    subst ha
    exact ⟨x, h, w, rfl, .stay (written fits)⟩
  | @hidden k b c p _ other move fits ih =>
    obtain ⟨y, g, u, rfl, play⟩ := ih
    obtain ⟨t, u', rfl, -⟩ := (known _).mp fits
    rw [join_parts t] at move fits ⊢
    refine ⟨_, _, _, rfl, ?_⟩
    cases p with
    | inl i =>
      cases i with
      | inl v => exact absurd rfl (other v)
      | inr e =>
        obtain ⟨change, rest⟩ := slide_plate move
        have hy : (fun v => t (.inl v)) = y := funext fun v => rest (.inl v) (by simp)
        have := written fits
        rw [hy] at this ⊢
        exact .hidden play ⟨e, change, fun j ne => rest (.inr j) (by simpa using ne)⟩ this
    | inr r =>
      have same := slide_rod move
      have hy : (fun v => t (.inl v)) = y := funext fun v => congrFun same (.inl v)
      have hg : (fun e => t (.inr e)) = g := funext fun e => congrFun same (.inr e)
      rw [hy, hg]
      exact play
  | @visible k b c v _ move fits ih =>
    obtain ⟨y, g, u, rfl, play⟩ := ih
    obtain ⟨t, u', rfl, -⟩ := (known _).mp fits
    rw [join_parts t] at move fits ⊢
    refine ⟨_, _, _, rfl, ?_⟩
    obtain ⟨change, rest⟩ := slide_plate move
    have hg : (fun e => t (.inr e)) = g := funext fun e => rest (.inr e) (by simp)
    have := written fits
    rw [hg] at this ⊢
    exact .visible play ⟨v, change, fun j ne => rest (.inl j) (by simpa using ne)⟩ this

/-- Every play with the rules can be played with the box. It starts and ends at any places
of the rods that the rules allow. -/
theorem rules_play {x : V → Bool} {h : H → Bool} {k : Nat} {y : V → Bool} {g : H → Bool}
    (p : Play (Written F) x h k y g) {w : Fin F.length → Bool × Bool}
    (start : Seated F (join x h) w) {u : Fin F.length → Bool × Bool}
    (finish : Seated F (join y g) u) :
    (build code N F).Play (place (join x h) w) k (place (join y g) u) := by
  have fits : ∀ {s : V ⊕ H → Bool} {u : Fin F.length → Bool × Bool}, Seated F s u →
      (build code N F).Fits (place s u) := fun ok => (fits_iff inj lt small _).mpr ⟨_, _, rfl, ok⟩
  induction p generalizing u with
  | stay _ => exact rods_joined inj lt small start finish
  | @hidden k y g g' before move ok ih =>
    obtain ⟨e, change, rest⟩ := move
    have change' : join y g' (.inr e) ≠ join y g (.inr e) := change
    have rest' : ∀ j, j ≠ .inr e → join y g' j = join y g j := by
      intro j ne
      cases j with
      | inl v => rfl
      | inr i => exact rest i fun same => ne (congrArg Sum.inr same)
    obtain ⟨m, here, there⟩ := seated_shared small ⟨_, change', rest'⟩ before.finish ok
    have := Box.Play.hidden (B := build code N F) (p := Sum.inl (Sum.inr e)) (ih here)
      (fun v => by simp [build]) (plate_slides m change' rest') (fits there)
    exact this.trans (rods_joined inj lt small there finish)
  | @visible k y g z before move ok ih =>
    obtain ⟨v, change, rest⟩ := move
    have change' : join z g (.inl v) ≠ join y g (.inl v) := change
    have rest' : ∀ j, j ≠ .inl v → join z g j = join y g j := by
      intro j ne
      cases j with
      | inl i => exact rest i fun same => ne (congrArg Sum.inl same)
      | inr e => rfl
    obtain ⟨m, here, there⟩ := seated_shared small ⟨_, change', rest'⟩ before.finish ok
    have := Box.Play.visible (B := build code N F) (v := v) (ih here)
      (plate_slides m change' rest') (fits there)
    exact this.trans (rods_joined inj lt small there finish)

/-- The box of a list of short rules is the same puzzle as the list. -/
theorem build_same {R : (V → Bool) → Prop} (same : SamePuzzle R (Written F)) :
    (build code N F).Same R := by
  have known := fits_iff inj lt small
  have reads : ∀ {x x' : V → Bool} {h : H → Bool} {w : Fin F.length → Bool × Bool},
      (build code N F).Reads (place (join x h) w) x' → x' = x := by
    intro x x' h w r
    funext v
    have : (0, bit (x v), 0) = ((0, bit (x' v), 0) : Place) := r v
    exact (bit_inj (congrArg (fun d : Place => d.2.1) this)).symm
  constructor
  · intro a fits
    obtain ⟨s, w, rfl, -⟩ := (known a).mp fits
    exact ⟨fun v => s (.inl v), fun v => rfl⟩
  · intro x
    rw [same.positions]
    constructor
    · rintro ⟨h, legal⟩
      obtain ⟨w, ok⟩ := meets_seated small legal
      exact ⟨place (join x h) w, (known _).mpr ⟨_, _, rfl, ok⟩, fun v => rfl⟩
    · rintro ⟨a, fits, shows⟩
      obtain ⟨s, w, rfl, ok⟩ := (known a).mp fits
      rw [join_parts s] at shows ok
      have := reads shows
      subst this
      exact ⟨_, seated_meets ok⟩
  · intro k a b x y fa fb ra rb
    obtain ⟨s, w, rfl, oka⟩ := (known a).mp fa
    obtain ⟨t, u, rfl, okb⟩ := (known b).mp fb
    rw [join_parts s] at ra oka ⊢
    rw [join_parts t] at rb okb ⊢
    have ex := reads ra
    have ey := reads rb
    subst ex
    subst ey
    rw [← same.solutions k _ _ _ _ (seated_meets oka) (seated_meets okb)]
    constructor
    · intro p
      obtain ⟨y, g, u', e, play⟩ := play_rules inj lt small p rfl
      have e := place_pieces e
      have ey : (fun v => t (.inl v)) = y := funext fun v => congrFun e (.inl v)
      have eg : (fun i => t (.inr i)) = g := funext fun i => congrFun e (.inr i)
      rw [ey, eg]
      exact play
    · intro p
      exact rules_play inj lt small p oka okb

end play

/-! ### Several parts at once -/

/-- The parts in `S` slide together by one cube along one axis. The other parts stay. -/
def Push (S : P → Prop) (a b : P → Place) : Prop :=
  ∃ d : Place, Near (0, 0, 0) d ∧
    (∀ p, S p → b p = ((a p).1 + d.1, (a p).2.1 + d.2.1, (a p).2.2 + d.2.2)) ∧
    ∀ p, ¬ S p → b p = a p

/-- Exactly `m` members of `V` satisfy `Q`. -/
def Count (Q : V → Prop) (m : Nat) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.length = m ∧ ∀ v, v ∈ l ↔ Q v

/-- Playing with the box when several parts may slide at once. A step with `m` shown parts
counts as `m` visible slides. -/
inductive Box.Pushes (B : Box V) (a : B.Part → Place) : Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → B.Pushes a 0 a
  | push {k m b c} (S : B.Part → Prop) : B.Pushes a k b → Push S b c →
      Count (fun v => S (B.shown v)) m → B.Fits c → B.Pushes a (k + m) c

theorem Box.Play.finish {B : Box V} {a b : B.Part → Place} {k : Nat} (p : B.Play a k b) :
    B.Fits b := by
  cases p <;> assumption

theorem slide_push {p : P} {a b : P → Place} (h : Slide p a b) : Push (· = p) a b := by
  refine ⟨((b p).1 - (a p).1, (b p).2.1 - (a p).2.1, (b p).2.2 - (a p).2.2), ?_, ?_, h.2⟩
  · have near := h.1
    unfold Near at near ⊢
    simp only
    omega
  · rintro q rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- Sliding one part is a push of one part. -/
theorem play_pushes {B : Box V} (single : ∀ u v, B.shown u = B.shown v → u = v)
    {a b : B.Part → Place} {k : Nat} (p : B.Play a k b) : B.Pushes a k b := by
  induction p with
  | stay h => exact .stay h
  | hidden _ other move ok ih =>
    exact .push (m := 0) _ ih (slide_push move)
      ⟨[], .nil, rfl, fun v => ⟨fun h => absurd h (List.not_mem_nil _), fun h => absurd h (other v)⟩⟩ ok
  | @visible k b c v _ move ok ih =>
    exact .push (m := 1) _ ih (slide_push move)
      ⟨[v], by simp, rfl, fun u => ⟨fun h => by rw [List.mem_singleton.mp h],
        fun h => List.mem_singleton.mpr (single u v h)⟩⟩ ok

/-- A push moves plates or rods, but never both. The plates in the group are those that
change their position. -/
theorem push_plates {m : Nat} {s t : I → Bool} {w u : Fin m → Bool × Bool}
    {S : I ⊕ Fin m → Prop} (h : Push S (place s w) (place t u)) :
    (∀ i, S (.inl i) ↔ t i ≠ s i) ∧ (u = w ∨ t = s) := by
  obtain ⟨d, near, go, rest⟩ := h
  have plate : ∀ i, S (.inl i) → d.1 = 0 ∧ d.2.2 = 0 ∧ bit (t i) = bit (s i) + d.2.1 := by
    intro i hi
    have e : ((0, bit (t i), 0) : Place) = (0 + d.1, bit (s i) + d.2.1, 0 + d.2.2) := go _ hi
    have e1 : (0 : Int) = 0 + d.1 := congrArg (fun c : Place => c.1) e
    have e2 : bit (t i) = bit (s i) + d.2.1 := congrArg (fun c : Place => c.2.1) e
    have e3 : (0 : Int) = 0 + d.2.2 := congrArg (fun c : Place => c.2.2) e
    omega
  have keep : ∀ i, ¬ S (.inl i) → t i = s i := fun i hi =>
    bit_inj (congrArg (fun c : Place => c.2.1) (rest _ hi))
  have moved : ∀ i, S (.inl i) → t i ≠ s i := by
    intro i hi e
    obtain ⟨h1, h2, h3⟩ := plate i hi
    rw [e] at h3
    simp only [Near] at near
    omega
  refine ⟨fun i => ⟨moved i, fun ne => Classical.byContradiction fun hi => ne (keep i hi)⟩, ?_⟩
  by_cases rod : ∃ r, S (.inr r)
  · obtain ⟨r, hr⟩ := rod
    have e : (0 : Int) = 0 + d.2.1 := congrArg (fun c : Place => c.2.1) (go _ hr)
    refine .inr (funext fun i => ?_)
    by_cases hi : S (.inl i)
    · obtain ⟨-, -, h3⟩ := plate i hi
      exact bit_inj (by omega)
    · exact keep i hi
  · refine .inl (funext fun r => ?_)
    have e := rest (.inr r) fun hr => rod ⟨r, hr⟩
    exact Prod.ext (bit_inj (congrArg (fun c : Place => c.1) e))
      (bit_inj (congrArg (fun c : Place => c.2.2) e))

/-- If the rods fit before and after a push of plates, then they fit when only some of the
plates have moved. Every rod looks at a choice that is met before and after. -/
theorem seated_between {F : List (Rule I)} {s t : I → Bool} {w : Fin F.length → Bool × Bool}
    (hs : Seated F s w) (ht : Seated F t w) {u : I → Bool} (hu : ∀ i, u i = s i ∨ u i = t i) :
    Seated F u w := by
  refine fun r => ⟨(hs r).1, fun sharp => ?_⟩
  obtain ⟨l, hl, e⟩ := (hs r).2 sharp
  obtain ⟨l', hl', e'⟩ := (ht r).2 sharp
  have same : l = l' := Option.some.inj (hl.symm.trans hl')
  subst same
  exact ⟨l, hl, (hu l.1).elim (fun h => h.trans e) fun h => h.trans e'⟩

open Classical in
/-- Hidden pieces can change one after the other if every mixture is legal. -/
theorem turn_hidden {L : (V → Bool) → (H → Bool) → Prop} {x : V → Bool} {g : H → Bool} :
    ∀ (l : List H) (h : H → Bool), (∀ e, e ∉ l → g e = h e) →
      (∀ f, (∀ e, f e = h e ∨ f e = g e) → L x f) → Play L x h 0 x g
  | [], h, same, ok => by
    have : g = h := funext fun e => same e (List.not_mem_nil e)
    subst this
    exact .stay (ok _ fun _ => .inl rfl)
  | e :: l, h, same, ok => by
    by_cases c : g e = h e
    · refine turn_hidden l h (fun i hi => ?_) ok
      by_cases ie : i = e
      · rw [ie, c]
      · exact same i fun m => (List.mem_cons.mp m).elim ie hi
    · have first : Play L x h 0 x fun i => if i = e then g e else h i := by
        refine .hidden (.stay (ok h fun _ => .inl rfl))
          ⟨e, by simpa using c, fun i ne => if_neg ne⟩ (ok _ fun i => ?_)
        by_cases ie : i = e
        · exact .inr (by rw [if_pos ie, ie])
        · exact .inl (if_neg ie)
      refine first.trans (turn_hidden l _ (fun i hi => ?_) fun f hf => ok f fun i => ?_)
      · by_cases ie : i = e
        · rw [if_pos ie, ie]
        · rw [if_neg ie]
          exact same i fun m => (List.mem_cons.mp m).elim ie hi
      · by_cases ie : i = e
        · have := hf i
          rw [if_pos ie, ie] at this
          exact .inr (by rw [ie]; exact this.elim id id)
        · have := hf i
          rw [if_neg ie] at this
          exact this

open Classical in
/-- Visible pieces can change one after the other if every mixture is legal. -/
theorem turn_shown {L : (V → Bool) → (H → Bool) → Prop} {y : V → Bool} {h : H → Bool} :
    ∀ (l : List V) (x : V → Bool), l.Nodup → (∀ v, v ∈ l ↔ y v ≠ x v) →
      (∀ z, (∀ v, z v = x v ∨ z v = y v) → L z h) → Play L x h l.length y h
  | [], x, _, moved, ok => by
    have : y = x := funext fun v => Classical.byContradiction fun ne => by
      cases (moved v).mpr ne
    subst this
    exact .stay (ok _ fun _ => .inl rfl)
  | v :: l, x, once, moved, ok => by
    have change : y v ≠ x v := (moved v).mp (List.mem_cons_self v l)
    have alone : v ∉ l := (List.nodup_cons.mp once).1
    have first : Play L x h 1 (fun i => if i = v then y v else x i) h := by
      refine .visible (.stay (ok x fun _ => .inl rfl))
        ⟨v, by simpa using change, fun i ne => if_neg ne⟩ (ok _ fun i => ?_)
      by_cases iv : i = v
      · exact .inr (by rw [if_pos iv, iv])
      · exact .inl (if_neg iv)
    have more := turn_shown (L := L) (y := y) (h := h) l (fun i => if i = v then y v else x i)
      (List.nodup_cons.mp once).2 (fun i => ?_) fun z hz => ok z fun i => ?_
    · have all := first.trans more
      rwa [Nat.add_comm] at all
    · show i ∈ l ↔ y i ≠ if i = v then y v else x i
      by_cases iv : i = v
      · rw [if_pos iv, iv]
        exact ⟨fun m => absurd m alone, fun ne => absurd rfl ne⟩
      · rw [if_neg iv, ← moved i, List.mem_cons]
        exact ⟨.inr, fun m => m.resolve_left iv⟩
    · have := hz i
      simp only at this
      by_cases iv : i = v
      · rw [if_pos iv, iv] at this
        exact .inr (by rw [iv]; exact this.elim id id)
      · rw [if_neg iv] at this
        exact this

/-- **Pushing several parts at once gains nothing.** Everything that a push of a group does
can be done by single slides, with the same number of visible slides. -/
theorem pushes_play {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    (all : List H) (complete : ∀ e, e ∈ all) {a b : (V ⊕ H) ⊕ Fin F.length → Place} {k : Nat}
    (p : (build code N F).Pushes a k b) : (build code N F).Play a k b := by
  induction p with
  | stay h => exact .stay h
  | @push k m b c S _ push count fits ih =>
    refine ih.trans ?_
    obtain ⟨s, w, rfl, hs⟩ := (fits_iff inj lt small _).mp ih.finish
    obtain ⟨t, u, rfl, ht⟩ := (fits_iff inj lt small _).mp fits
    obtain ⟨moved, still⟩ := push_plates push
    have ht' : Seated F t w := by
      rcases still with e | e
      · exact e ▸ ht
      · exact e ▸ hs
    have mixed : ∀ z f, (∀ v, z v = s (.inl v) ∨ z v = t (.inl v)) →
        (∀ e, f e = s (.inr e) ∨ f e = t (.inr e)) → Written F z f := fun z f hz hf =>
      seated_meets (seated_between hs ht' (u := join z f) fun i => by
        cases i with
        | inl v => exact hz v
        | inr e => exact hf e)
    obtain ⟨l, once, rfl, hl⟩ := count
    have one : Play (Written F) (fun v => s (.inl v)) (fun e => s (.inr e)) 0
        (fun v => s (.inl v)) (fun e => t (.inr e)) :=
      turn_hidden all _ (fun e he => absurd (complete e) he) fun f hf =>
        mixed _ f (fun _ => .inl rfl) hf
    have two : Play (Written F) (fun v => s (.inl v)) (fun e => t (.inr e)) l.length
        (fun v => t (.inl v)) (fun e => t (.inr e)) :=
      turn_shown l _ once (fun v => (hl v).trans (moved (.inl v))) fun z hz =>
        mixed z _ hz fun _ => .inr rfl
    have both := one.trans two
    rw [Nat.zero_add] at both
    have hs' := hs
    have ht'' := ht
    rw [join_parts s] at hs'
    rw [join_parts t] at ht''
    have done := rules_play inj lt small both hs' ht''
    rwa [← join_parts s, ← join_parts t] at done

/-- Pushing several parts at once gains nothing. Pushes of groups and slides of single parts
join the same arrangements, with the same numbers of visible slides. -/
def Box.Single (B : Box V) : Prop := ∀ a k b, B.Pushes a k b ↔ B.Play a k b

theorem build_single {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    (all : List H) (complete : ∀ e, e ∈ all) : (build code N F).Single := fun _ _ _ =>
  ⟨pushes_play inj lt small all complete,
    play_pushes fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩

/-! ### Every part is one block -/

/-- The cube at place `c` belongs to the solid. -/
def At (s : Solid) (c : Place) : Prop := s c.1 c.2.1 c.2.2

/-- A way through the cubes of a solid. Every step crosses a common face of two cubes. -/
inductive Way (s : Solid) (a : Place) : Place → Prop
  | stay : At s a → Way s a a
  | step {b c} : Way s a b → Near b c → At s c → Way s a c

/-- The solid is one connected block. -/
def Whole (s : Solid) : Prop := (∃ a, At s a) ∧ ∀ a b, At s a → At s b → Way s a b

theorem near_symm {a b : Place} (h : Near a b) : Near b a := by
  unfold Near at h ⊢
  omega

theorem Way.start {s : Solid} {a b : Place} (w : Way s a b) : At s a := by
  induction w with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Way.trans {s : Solid} {a b c : Place} (v : Way s a b) (w : Way s b c) : Way s a c := by
  induction w with
  | stay _ => exact v
  | step _ near inside ih => exact .step ih near inside

theorem Way.symm {s : Solid} {a b : Place} (w : Way s a b) : Way s b a := by
  induction w with
  | stay h => exact .stay h
  | step before near inside ih =>
    have back : Way s _ _ := .step (.stay inside) (near_symm near)
      (by cases before <;> assumption)
    exact back.trans ih

/-- It is enough to reach one fixed cube from every cube. -/
theorem whole_of_root {s : Solid} (c : Place) (hc : At s c) (h : ∀ a, At s a → Way s a c) :
    Whole s :=
  ⟨⟨c, hc⟩, fun a b ha hb => (h a ha).trans (h b hb).symm⟩

/-- A straight row of cubes of the solid joins any two of its cubes. -/
theorem way_row {s : Solid} (f : Int → Place) (near : ∀ t, Near (f t) (f (t + 1))) {a b : Int}
    (inside : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → At s (f t)) : Way s (f a) (f b) := by
  have up : ∀ (n : Nat) (a : Int), (∀ t, a ≤ t → t ≤ a + n → At s (f t)) →
      Way s (f a) (f (a + n)) := by
    intro n
    induction n with
    | zero =>
      intro a inside
      have := inside a (Int.le_refl a) (by omega)
      simpa using Way.stay this
    | succ n ih =>
      intro a inside
      have e : a + ((n + 1 : Nat) : Int) = a + n + 1 := by omega
      rw [e]
      exact .step (ih a fun t h1 h2 => inside t h1 (by omega)) (near _)
        (inside _ (by omega) (by omega))
  by_cases h : a ≤ b
  · have n : ((b - a).toNat : Int) = b - a := Int.toNat_of_nonneg (by omega)
    have := up (b - a).toNat a fun t h1 h2 => inside t (.inl ⟨h1, by omega⟩)
    have e : a + ((b - a).toNat : Int) = b := by omega
    rwa [e] at this
  · have n : ((a - b).toNat : Int) = a - b := Int.toNat_of_nonneg (by omega)
    have := up (a - b).toNat b fun t h1 h2 => inside t (.inr ⟨h1, by omega⟩)
    have e : b + ((a - b).toNat : Int) = a := by omega
    rw [e] at this
    exact this.symm

/-- A row of cubes along the first axis. -/
theorem way_x {s : Solid} {y z a b : Int}
    (inside : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → s t y z) : Way s (a, y, z) (b, y, z) :=
  way_row (fun t => (t, y, z)) (fun _ => .inl ⟨.inl rfl, rfl, rfl⟩) inside

/-- A row of cubes along the second axis. -/
theorem way_y {s : Solid} {x z a b : Int}
    (inside : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → s x t z) : Way s (x, a, z) (x, b, z) :=
  way_row (fun t => (x, t, z)) (fun _ => .inr (.inl ⟨rfl, .inl rfl, rfl⟩)) inside

/-- A row of cubes along the third axis. -/
theorem way_z {s : Solid} {x y a b : Int}
    (inside : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → s x y t) : Way s (x, y, a) (x, y, b) :=
  way_row (fun t => (x, y, t)) (fun _ => .inr (.inr ⟨rfl, rfl, .inl rfl⟩)) inside

/-- A plate is one block. It holds together through its bottom row, its first columns and
everything above the holes. -/
theorem plate_whole (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) :
    Whole (D.plate i) := by
  have full : ∀ x z, -1 - i ≤ x → x ≤ 8 * D.rods → -1 ≤ z → z ≤ 3 + D.plates - i →
      (x < 0 ∨ z = -1 ∨ 2 ≤ z) → D.plate i x (3 * i + 1) z := by
    intro x z h1 h2 h3 h4 h
    refine ⟨rfl, h1, h2, h3, h4, ?_⟩
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  refine whole_of_root (-1, 3 * i + 1, -1) (full (-1) (-1) (by omega) (by omega) (by omega)
    (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ h
  have cube : D.plate i x y z := h
  obtain ⟨hy, h1, h2, h3, h4, -⟩ := cube
  subst hy
  have row : ∀ z, -1 ≤ z → z ≤ 3 + D.plates - i → z = -1 ∨ 2 ≤ z →
      Way (D.plate i) (x, 3 * i + 1, z) (-1, 3 * i + 1, -1) := by
    intro z h3 h4 hz
    have across : Way (D.plate i) (x, 3 * i + 1, z) (-1, 3 * i + 1, z) :=
      way_x fun t ht => full t z (by omega) (by omega) h3 h4 (.inr hz)
    exact across.trans (way_z fun t ht => full (-1) t (by omega) (by omega) (by omega) (by omega)
      (.inl (by omega)))
  by_cases low : z = 0
  · subst low
    have down : Way (D.plate i) (x, 3 * i + 1, 0) (x, 3 * i + 1, -1) :=
      .step (.stay h) (.inr (.inr ⟨rfl, rfl, .inr rfl⟩))
        (full x (-1) h1 h2 (by omega) (by omega) (by omega))
    exact down.trans (row _ (by omega) (by omega) (by omega))
  · by_cases mid : z = 1
    · subst mid
      have up : Way (D.plate i) (x, 3 * i + 1, 1) (x, 3 * i + 1, 2) :=
        .step (.stay h) (.inr (.inr ⟨rfl, rfl, .inl rfl⟩))
          (full x 2 h1 h2 (by omega) (by omega) (by omega))
      exact up.trans (row _ (by omega) (by omega) (by omega))
    · exact row z h3 h4 (by omega)

/-- A rod is one block. All its rows cross the core. -/
theorem rod_whole (D : Plan) (sound : D.Sound) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) :
    Whole (D.rod r) := by
  have core : ∀ y, -1 - r ≤ y → y ≤ 3 * D.plates + D.rods - r → D.rod r (8 * r + 2) y 0 :=
    fun y h1 h2 => ⟨rfl, .inl ⟨rfl, h1, h2⟩⟩
  refine whole_of_root (8 * r + 2, 0, 0) (core 0 (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ h
  have cube : D.rod r x y z := h
  obtain ⟨hz, cube⟩ := cube
  subst hz
  have along : -1 - r ≤ y → y ≤ 3 * D.plates + D.rods - r →
      Way (D.rod r) (8 * r + 2, y, 0) (8 * r + 2, 0, 0) := fun h1 h2 =>
    way_y fun t ht => core t (by omega) (by omega)
  rcases cube with ⟨hx, h1, h2⟩ | ⟨hy, hx⟩ | ⟨arm, hx⟩ | ⟨sp, hy, hx⟩
  · subst hx
    exact along h1 h2
  · refine Way.trans (way_x fun t ht => ?_) (along (by omega) (by omega))
    by_cases e : t = 8 * r + 2
    · subst e
      exact core y (by omega) (by omega)
    · exact ⟨rfl, .inr (.inl ⟨hy, by omega⟩)⟩
  · have l := sound.layer _ _ arm
    refine Way.trans (way_x fun t ht => ?_) (along (by omega) (by omega))
    by_cases e : t = 8 * r + 2
    · subst e
      exact core y (by omega) (by omega)
    · exact ⟨rfl, .inr (.inr (.inl ⟨arm, by omega⟩))⟩
  · refine Way.trans (way_x fun t ht => ?_) (along (by omega) (by omega))
    by_cases e : t = 8 * r + 2
    · subst e
      exact core y (by omega) (by omega)
    · by_cases f : t ≤ 8 * r + 4
      · exact ⟨rfl, .inr (.inl ⟨.inl hy, by omega⟩)⟩
      · exact ⟨rfl, .inr (.inr (.inr ⟨sp, hy, by omega⟩))⟩

/-! ### The box can be made -/

/-- The cube lies in the block between two corner cubes. -/
def Inside (low high : Place) (x y z : Int) : Prop :=
  low.1 ≤ x ∧ x ≤ high.1 ∧ low.2.1 ≤ y ∧ y ≤ high.2.1 ∧ low.2.2 ≤ z ∧ z ≤ high.2.2

/-- The box is one block with a hollow in it. The hollow is closed on all sides, the walls
are one connected block, every part is one connected block, and the drawing of every part
fits between the same corner cubes. -/
structure Box.Made (B : Box V) (low high : Place) : Prop where
  closed : ∀ x y z, B.hollow x y z → low.1 < x ∧ x < high.1 ∧ low.2.1 < y ∧ y < high.2.1 ∧
    low.2.2 < z ∧ z < high.2.2
  walls : Whole fun x y z => Inside low high x y z ∧ ¬ B.hollow x y z
  parts : ∀ p, Whole (B.shape p)
  drawn : ∀ p x y z, B.shape p x y z → Inside low high x y z

/-- The first corner cube of the box for `N` plates and `M` rods. -/
def low (N M : Nat) : Place := (-1 - N, -1 - M, -2)

/-- The last corner cube of the box for `N` plates and `M` rods. -/
def high (N M : Nat) : Place := (8 * M + 1, 3 * N + M + 1, N + 4)

theorem hollow_closed (D : Plan) {x y z : Int} (h : D.hollow x y z) :
    -1 - D.plates < x ∧ x < 8 * D.rods + 1 ∧ -1 - D.rods < y ∧
      y < 3 * D.plates + D.rods + 1 ∧ -2 < z ∧ z < D.plates + 4 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h <;> omega

/-- In every upright column of cubes the hollow is one piece. -/
theorem hollow_between (D : Plan) {x y t z u : Int} (h : D.hollow x y t) (h' : D.hollow x y u)
    (tz : t ≤ z) (zu : z ≤ u) : D.hollow x y z := by
  unfold Plan.hollow Plan.window at h h' ⊢
  rcases h with h | h | h | h | h
  · rcases h' with h' | h' | h' | h' | h'
    · exact .inl (by omega)
    all_goals exact absurd h' (by omega)
  · rcases h' with h' | h' | h' | h' | h'
    · exact absurd h' (by omega)
    · exact .inr (.inl (by omega))
    all_goals exact absurd h' (by omega)
  · rcases h' with h' | h' | h' | h' | h'
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact .inr (.inr (.inl (by omega)))
    all_goals exact absurd h' (by omega)
  · rcases h' with h' | h' | h' | h' | h'
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact .inr (.inr (.inr (.inl (by omega))))
    · exact absurd h' (by omega)
  · rcases h' with h' | h' | h' | h' | h'
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact .inr (.inr (.inr (.inr (by omega))))

/-- The walls are one block. From every wall cube a straight way through the wall leads down
to the floor or up to the lid, and one side wall joins the floor and the lid. -/
theorem walls_whole (D : Plan) :
    Whole fun x y z => Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧
      ¬ D.hollow x y z := by
  have outer : ∀ {x y z : Int}, x = -1 - D.plates ∨ z = -2 ∨ z = D.plates + 4 →
      ¬ D.hollow x y z := by
    intro x y z h h'
    have := hollow_closed D h'
    omega
  have corner : ∀ x y z : Int, Inside (low D.plates D.rods) (high D.plates D.rods) x y z ↔
      -1 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  refine whole_of_root (-1 - D.plates, 0, -2)
    ⟨(corner (-1 - D.plates) 0 (-2)).2 (by omega), outer (.inl rfl)⟩ ?_
  rintro ⟨x, y, z⟩ ⟨inside, solid⟩
  have b := (corner x y z).1 inside
  have sheet : ∀ z : Int, z = -2 ∨ z = D.plates + 4 →
      Way (fun x y z => Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧
        ¬ D.hollow x y z) (x, y, z) (-1 - D.plates, 0, -2) := by
    intro z hz
    refine ((way_x (a := x) (b := -1 - D.plates) fun t ht => ?_).trans
      (way_y (a := y) (b := 0) fun t ht => ?_)).trans
      (way_z (a := z) (b := -2) fun t ht => ?_)
    · exact ⟨(corner _ _ _).2 (by omega), outer (.inr hz)⟩
    · exact ⟨(corner _ _ _).2 (by omega), outer (.inl rfl)⟩
    · exact ⟨(corner _ _ _).2 (by omega), outer (.inl rfl)⟩
  by_cases down : ∃ t, t ≤ z ∧ D.hollow x y t
  · obtain ⟨t, tz, ht⟩ := down
    refine Way.trans (way_z (a := z) (b := D.plates + 4) fun u hu => ?_) (sheet _ (.inr rfl))
    have zu : z ≤ u := by
      clear solid ht
      omega
    exact ⟨(corner _ _ _).2 (by omega), fun h => solid (hollow_between D ht h tz zu)⟩
  · refine Way.trans (way_z (a := z) (b := -2) fun u hu => ?_) (sheet _ (.inl rfl))
    exact ⟨(corner _ _ _).2 (by omega), fun h => down ⟨u, by omega, h⟩⟩

/-- The box of a list of rules can be made. -/
theorem build_made {code : V ⊕ H → Nat} {N : Nat} (lt : ∀ i, code i < N)
    {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3) :
    (build code N F).Made (low N F.length) (high N F.length) := by
  have sound := plan_sound lt small
  have corner : ∀ x y z : Int, Inside (low N F.length) (high N F.length) x y z ↔
      -1 - (N : Int) ≤ x ∧ x ≤ 8 * F.length + 1 ∧ -1 - (F.length : Int) ≤ y ∧
        y ≤ 3 * N + F.length + 1 ∧ -2 ≤ z ∧ z ≤ N + 4 := fun _ _ _ => Iff.rfl
  refine ⟨fun x y z h => hollow_closed (plan code N F) h, walls_whole (plan code N F), ?_, ?_⟩
  · rintro (i | r)
    · have := lt i
      exact plate_whole (plan code N F) (code i) (by omega) (by show (code i : Int) < N; omega)
    · have := r.isLt
      exact rod_whole (plan code N F) sound r.val (by omega)
        (by show (r.val : Int) < F.length; omega)
  · rintro (i | r) x y z h
    · have := lt i
      have h : (plan code N F).plate (code i) x y z := h
      obtain ⟨hy, h1, h2, h3, h4, -⟩ := h
      have e1 : ((plan code N F).plates : Int) = N := rfl
      have e2 : ((plan code N F).rods : Int) = F.length := rfl
      exact (corner _ _ _).2 (by omega)
    · have := r.isLt
      have h : (plan code N F).rod r.val x y z := h
      have e1 : ((plan code N F).plates : Int) = N := rfl
      have e2 : ((plan code N F).rods : Int) = F.length := rfl
      obtain ⟨hz, h⟩ := h
      rcases h with h | h | ⟨arm, h⟩ | ⟨-, h⟩
      · exact (corner _ _ _).2 (by omega)
      · exact (corner _ _ _).2 (by omega)
      · have := sound.layer _ _ arm
        exact (corner _ _ _).2 (by omega)
      · exact (corner _ _ _).2 (by omega)

/-! ### From any finite puzzle to its box

The definitions of a listed type are copied from `CompactMachine.lean`. -/

/-- A type with a list of all its members. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The length of the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

instance [Listed H] [Listed K] : Listed (H ⊕ K) :=
  ⟨Listed.all.map .inl ++ Listed.all.map .inr, by intro a; cases a <;> simp [Listed.complete]⟩

/-- The numbers below `n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_complete : ∀ (n : Nat) (i : Fin n), i ∈ fins n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fins]
    · simp only [fins, List.mem_cons, List.mem_map]
      exact Or.inr ⟨j, fins_complete n j, rfl⟩

theorem fins_length : ∀ n : Nat, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

instance (n : Nat) : Listed (Fin n) := ⟨fins n, fins_complete n⟩

theorem size_sum [Listed H] [Listed K] : size (H ⊕ K) = size H + size K := by
  show (Listed.all.map Sum.inl ++ Listed.all.map Sum.inr : List (H ⊕ K)).length = _
  simp [size]

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

/-- The number of a piece is its place in the list. -/
noncomputable def number [Listed I] (i : I) : Nat :=
  Classical.choose (List.mem_iff_get?.mp (Listed.complete i))

theorem number_get [Listed I] (i : I) : (Listed.all : List I).get? (number i) = some i :=
  Classical.choose_spec (List.mem_iff_get?.mp (Listed.complete i))

theorem number_inj [Listed I] (i j : I) (h : number i = number j) : i = j := by
  have hi := number_get i
  rw [h, number_get j] at hi
  exact (Option.some.inj hi).symm

theorem number_lt [Listed I] (i : I) : number i < size I :=
  (List.get?_eq_some.mp (number_get i)).1

/-- The box of a list of rules, with one plate for every piece and one rod for every rule. -/
noncomputable def box [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Box V :=
  build number (size (V ⊕ H)) F

instance [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Listed (box F).Part :=
  inferInstanceAs (Listed ((V ⊕ H) ⊕ Fin F.length))

/-- **A list of short rules is a box of plates and rods.** The box is the same puzzle as the
list. It can be made, and it has one part for every piece and one part for every rule. -/
theorem rules_box [Listed V] [Listed H] {R : (V → Bool) → Prop} (F : List (Rule (V ⊕ H)))
    (small : ∀ c, c ∈ F → c.length ≤ 3) (same : SamePuzzle R (Written F)) :
    (box F).Same R ∧ (box F).Single ∧
      (box F).Made (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) ∧
      size (box F).Part = size V + size H + F.length := by
  refine ⟨build_same number_inj number_lt small same,
    build_single number_inj number_lt small Listed.all Listed.complete,
    build_made number_lt small, ?_⟩
  show size ((V ⊕ H) ⊕ Fin F.length) = _
  rw [size_sum, size_sum, size_fin]

/-- **Every finite puzzle with two-position pieces is a box of sliding solid blocks.** The
hypothesis is the theorem `every_puzzle` of `CompactMachine.lean`. -/
theorem every_box
    (every_puzzle : ∀ (n : Nat) (R : (Fin n → Bool) → Prop),
      ∃ (K : Type) (_ : Listed K) (G : List (Rule (Fin n ⊕ K))),
        (∀ c, c ∈ G → c.length ≤ 3) ∧ SamePuzzle R (Written G))
    (n : Nat) (R : (Fin n → Bool) → Prop) :
    ∃ (B : Box (Fin n)) (_ : Listed B.Part) (lo hi : Place),
      B.Same R ∧ B.Single ∧ B.Made lo hi :=
  let ⟨_, _, G, small, same⟩ := every_puzzle n R
  let ⟨one, two, three, _⟩ := rules_box G small same
  ⟨box G, inferInstance, _, _, one, two, three⟩

/-- **The size of the box of a circuit.** The four hypotheses are the theorem
`circuit_machine` of `CompactMachine.lean` for a circuit with `n` pieces and `g` gates. The
number of parts grows with the size of the circuit and no faster. -/
theorem circuit_box {n g : Nat} [Listed K] {R : (Fin n → Bool) → Prop}
    (G : List (Rule (Fin n ⊕ K))) (same : SamePuzzle R (Written G))
    (small : ∀ c, c ∈ G → c.length ≤ 3) (rules : G.length = 20 * n + 24 * g + 10)
    (inner : size K = 16 * n + 16 * g + 9) :
    (box G).Same R ∧ (box G).Single ∧
      (box G).Made (low (17 * n + 16 * g + 9) (20 * n + 24 * g + 10))
        (high (17 * n + 16 * g + 9) (20 * n + 24 * g + 10)) ∧
      size (box G).Part = 37 * n + 40 * g + 19 := by
  have total : size (Fin n ⊕ K) = 17 * n + 16 * g + 9 := by
    rw [size_sum, size_fin, inner]
    omega
  obtain ⟨one, single, two, three⟩ := rules_box G small same
  rw [total, rules] at two
  refine ⟨one, single, two, ?_⟩
  rw [three, size_fin, inner, rules]
  omega

/-! ### Puzzles in which a move changes many parts at once

`Puzzle`, `Puzzle.Undoable`, `Puzzle.Route` and `Turns` are copied from `UniversalPuzzle.lean`,
where `Turns` is called `Play`. -/

/-- A puzzle is a collection of positions with moves between them. A move may change as many
parts at once as it likes. It only has to change the position. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- Every move can be undone. -/
def Puzzle.Undoable (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- A solution with exactly `k` moves. -/
inductive Puzzle.Route (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Puzzle.Route Z p 0 p
  | move {k q r} : Puzzle.Route Z p k q → Z.move q r → Puzzle.Route Z p (k + 1) r

/-- A play from `s` that moves one piece at a time and stays legal. The first number counts how
often the reading changes. The second number counts all moves of pieces. -/
inductive Turns (L : (I → Bool) → Prop) (read : (I → Bool) → P) (s : I → Bool) :
    Nat → Nat → (I → Bool) → Prop
  | stay : L s → Turns L read s 0 0 s
  | still {k m t u} : Turns L read s k m t → OneMove t u → L u → read u = read t →
      Turns L read s k (m + 1) u
  | turn {k m t u} : Turns L read s k m t → OneMove t u → L u → read u ≠ read t →
      Turns L read s (k + 1) (m + 1) u

/-- The machine with legal states `L` and reading `read` is the puzzle `Z`. This is `Plays` of
`UniversalPuzzle.lean` without its bound on the number of all moves. -/
structure Machine (L : (I → Bool) → Prop) (read : (I → Bool) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ s, L s ∧ read s = p
  same : ∀ k s t, L s → L t → ((∃ m, Turns L read s k m t) ↔ Z.Route (read s) k (read t))

/-- What the shown parts say. A part says `true` after one step along the second axis. -/
def Box.look (B : Box V) (a : B.Part → Place) (v : V) : Bool :=
  decide ((a (B.shown v)).2.1 = 1)

/-- Playing with the box. One part after the other slides by one cube. The number counts how
often the reading of the shown parts changes. -/
inductive Box.Turns (B : Box V) (read : (V → Bool) → P) (a : B.Part → Place) :
    Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → B.Turns read a 0 a
  | still {k b c p} : B.Turns read a k b → Slide p b c → B.Fits c →
      read (B.look c) = read (B.look b) → B.Turns read a k c
  | turn {k b c p} : B.Turns read a k b → Slide p b c → B.Fits c →
      read (B.look c) ≠ read (B.look b) → B.Turns read a (k + 1) c

/-- The box with the reading `read` is the puzzle `Z`. It can show every position. Between two
full arrangements there is a play in which the reading changes exactly `k` times exactly when
the puzzle has a solution with exactly `k` moves. -/
structure Box.Plays (B : Box V) (read : (V → Bool) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  same : ∀ k a b, B.Fits a → B.Fits b →
    (B.Turns read a k b ↔ Z.Route (read (B.look a)) k (read (B.look b)))

theorem Turns.finish {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t : I → Bool}
    {k m : Nat} (p : Turns L read s k m t) : L t := by
  cases p <;> assumption

section turns

variable {B : Box V} {read : (V → Bool) → P} {a b c : B.Part → Place} {k m : Nat}

theorem Box.Turns.finish (p : B.Turns read a k b) : B.Fits b := by
  cases p <;> assumption

theorem Box.Turns.trans (p : B.Turns read a k b) (q : B.Turns read b m c) :
    B.Turns read a (k + m) c := by
  induction q with
  | stay _ => exact p
  | still _ move ok e ih => exact .still ih move ok e
  | turn _ move ok e ih => exact .turn ih move ok e

theorem slide_symm {p : P} {a b : P → Place} (h : Slide p a b) : Slide p b a := by
  refine ⟨?_, fun q hq => (h.2 q hq).symm⟩
  have near := h.1
  unfold Near at near ⊢
  omega

/-- A play with a box can be played backwards. -/
theorem Box.Turns.symm (p : B.Turns read a k b) : B.Turns read b k a := by
  induction p with
  | stay ok => exact .stay ok
  | still before move ok e ih =>
    have back := (Box.Turns.still (.stay ok) (slide_symm move) before.finish e.symm).trans ih
    rwa [Nat.zero_add] at back
  | turn before move ok e ih =>
    have back := (Box.Turns.turn (.stay ok) (slide_symm move) before.finish
      fun h => e h.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at back

/-- A box can only be a puzzle whose moves can be undone. This holds for every box and every
reading. -/
theorem undoable_of_box {Z : Puzzle P} (h : B.Plays read Z) : Z.Undoable := by
  intro p q pq
  obtain ⟨a, fa, ra⟩ := h.shows p
  obtain ⟨b, fb, rb⟩ := h.shows q
  have go : Z.Route (read (B.look a)) 1 (read (B.look b)) := by
    rw [ra, rb]
    exact .move .stay pq
  have back := (h.same 1 b a fb fa).mp ((h.same 1 a b fa fb).mpr go).symm
  rw [ra, rb] at back
  cases back with
  | move r step =>
    cases r with
    | stay => exact step

theorem look_of {x : V → Bool} (h : B.Reads a x) : B.look a = x := by
  funext v
  show decide ((a (B.shown v)).2.1 = 1) = x v
  rw [h v]
  cases x v <;> rfl

/-- A slide of a part that is not shown changes nothing that is shown. -/
theorem look_same {p : B.Part} (h : Slide p b c) (other : ∀ v, B.shown v ≠ p) :
    B.look c = B.look b := by
  funext v
  show decide ((c (B.shown v)).2.1 = 1) = decide ((b (B.shown v)).2.1 = 1)
  rw [h.2 _ (other v)]

/-- Without visible slides the reading never changes. -/
theorem play_still (read : (V → Bool) → P) (p : B.Play a k b) (zero : k = 0) :
    B.Turns read a 0 b ∧ B.look b = B.look a := by
  induction p with
  | stay ok => exact ⟨.stay ok, rfl⟩
  | hidden _ other move ok ih =>
    obtain ⟨t, e⟩ := ih zero
    have same := look_same move other
    exact ⟨.still t move ok (by rw [same]), same.trans e⟩
  | visible _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-- With one visible slide the reading changes once or not at all. -/
theorem play_turn (read : (V → Bool) → P) (p : B.Play a k b) (one : k = 1) :
    (read (B.look b) = read (B.look a) → B.Turns read a 0 b) ∧
      (read (B.look b) ≠ read (B.look a) → B.Turns read a 1 b) := by
  induction p with
  | stay _ => exact absurd one (by omega)
  | hidden _ other move ok ih =>
    obtain ⟨t, t'⟩ := ih one
    have same := look_same move other
    rw [same]
    exact ⟨fun e => .still (t e) move ok (by rw [same]),
      fun e => .still (t' e) move ok (by rw [same])⟩
  | visible before move ok _ =>
    obtain ⟨t, e⟩ := play_still read before (by omega)
    rw [← e]
    exact ⟨fun h => .still t move ok h, fun h => .turn t move ok h⟩

theorem look_legal {R : (V → Bool) → Prop} (same : B.Same R) (fa : B.Fits a) :
    B.Reads a (B.look a) ∧ R (B.look a) := by
  obtain ⟨x, hx⟩ := same.shows a fa
  rw [look_of hx]
  exact ⟨hx, (same.positions x).mpr ⟨a, fa, hx⟩⟩

theorem route_one {R : (V → Bool) → Prop} {x y : V → Bool} (r : Route R x 1 y) :
    OneMove x y ∧ R y := by
  cases r with
  | move r step ok =>
    cases r with
    | stay _ => exact ⟨step, ok⟩

open Classical in
/-- **The reading can be anything.** A box that is the same puzzle as `R` is still the same
puzzle when the player looks at a reading of the shown parts and counts its changes. -/
theorem turns_iff {R : (V → Bool) → Prop} (same : B.Same R) (read : (V → Bool) → P)
    (fa : B.Fits a) (fb : B.Fits b) :
    B.Turns read a k b ↔ ∃ m, Turns R read (B.look a) k m (B.look b) := by
  have shown_step : ∀ {b c : B.Part → Place} {v : V}, B.Fits b → B.Fits c →
      Slide (B.shown v) b c → OneMove (B.look b) (B.look c) ∧ R (B.look c) := by
    intro b c v fb fc move
    exact route_one ((same.solutions 1 b c _ _ fb fc (look_legal same fb).1
      (look_legal same fc).1).mp (.visible (.stay fb) move fc))
  constructor
  · intro p
    clear fb
    induction p with
    | stay ok => exact ⟨0, .stay (look_legal same ok).2⟩
    | @still k b c p before move ok e ih =>
      obtain ⟨m, t⟩ := ih
      by_cases h : ∃ v, B.shown v = p
      · obtain ⟨v, rfl⟩ := h
        obtain ⟨step, good⟩ := shown_step before.finish ok move
        exact ⟨m + 1, .still t step good e⟩
      · rw [look_same move fun v hv => h ⟨v, hv⟩]
        exact ⟨m, t⟩
    | @turn k b c p before move ok e ih =>
      obtain ⟨m, t⟩ := ih
      by_cases h : ∃ v, B.shown v = p
      · obtain ⟨v, rfl⟩ := h
        obtain ⟨step, good⟩ := shown_step before.finish ok move
        exact ⟨m + 1, .turn t step good e⟩
      · exact absurd (by rw [look_same move fun v hv => h ⟨v, hv⟩]) e
  · rintro ⟨m, p⟩
    have reach : ∀ {k m t}, Turns R read (B.look a) k m t → ∀ b, B.Fits b → B.look b = t →
        B.Turns read a k b := by
      intro k m t p
      induction p with
      | stay _ =>
        intro b fb e
        have r : Route R (B.look a) 0 (B.look b) := by
          rw [e]
          exact .stay (look_legal same fa).2
        exact (play_still read ((same.solutions 0 a b _ _ fa fb (look_legal same fa).1
          (look_legal same fb).1).mpr r) rfl).1
      | @still k m t u before step good e ih =>
        intro c fc ec
        obtain ⟨b, fb, rb⟩ := (same.positions t).mp before.finish
        have one := (same.solutions 1 b c t u fb fc rb (ec ▸ (look_legal same fc).1)).mpr
          (.move (.stay before.finish) step good)
        exact (ih b fb (look_of rb)).trans
          ((play_turn read one rfl).1 (by rw [ec, look_of rb]; exact e))
      | @turn k m t u before step good e ih =>
        intro c fc ec
        obtain ⟨b, fb, rb⟩ := (same.positions t).mp before.finish
        have one := (same.solutions 1 b c t u fb fc rb (ec ▸ (look_legal same fc).1)).mpr
          (.move (.stay before.finish) step good)
        exact (ih b fb (look_of rb)).trans
          ((play_turn read one rfl).2 (by rw [ec, look_of rb]; exact e))
    exact reach p b fb rfl

end turns

/-- The same rule when every piece is visible. -/
def lift (c : Rule I) : Rule (I ⊕ Empty) := c.map fun l => (.inl l.1, l.2)

instance : Listed Empty := ⟨[], fun e => e.elim⟩

theorem lift_holds {c : Rule I} {x : I → Bool} {h : Empty → Bool} :
    Holds (lift c) (join x h) ↔ Holds c x := by
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact ⟨m, hm, e⟩
  · rintro ⟨l, hl, e⟩
    exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, e⟩

theorem lift_written {F : List (Rule I)} {x : I → Bool} {h : Empty → Bool} :
    Written (F.map lift) x h ↔ Meets F x := by
  constructor
  · intro all c hc
    exact lift_holds.mp (all _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro all c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact lift_holds.mpr (all d hd)

theorem lift_same (F : List (Rule I)) : SamePuzzle (Meets F) (Written (F.map lift)) := by
  constructor
  · intro x
    exact ⟨fun ok => ⟨fun e => e.elim, lift_written.mpr ok⟩, fun ⟨_, ok⟩ => lift_written.mp ok⟩
  · intro k x h y g _ last
    clear last
    constructor
    · intro p
      induction p with
      | stay ok => exact .stay (lift_written.mp ok)
      | hidden _ move _ _ => exact move.choose.elim
      | visible _ move ok ih => exact .move ih move (lift_written.mp ok)
    · intro r
      have one : g = h := funext fun e => e.elim
      subst one
      induction r with
      | stay ok => exact .stay (lift_written.mpr ok)
      | move _ step ok ih => exact .visible ih step (lift_written.mpr ok)

/-- **A machine with any reading is a box of plates and rods.** There is one plate for every
piece and one rod for every rule. -/
theorem machine_box [Listed I] (F : List (Rule I)) (small : ∀ c, c ∈ F → c.length ≤ 3)
    {read : (I → Bool) → P} {Z : Puzzle P} (machine : Machine (Meets F) read Z) :
    (box (F.map lift)).Plays read Z ∧
      (box (F.map lift)).Made (low (size I) F.length) (high (size I) F.length) ∧
      size (box (F.map lift)).Part = size I + F.length := by
  have short : ∀ c, c ∈ F.map lift → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    rw [lift, List.length_map]
    exact small d hd
  obtain ⟨one, _, two, three⟩ := rules_box (F.map lift) short (lift_same F)
  have total : size (I ⊕ Empty) = size I := by
    rw [size_sum]
    rfl
  rw [total, List.length_map] at two
  rw [List.length_map] at three
  refine ⟨⟨fun p => ?_, fun k a b fa fb => ?_⟩, two, three⟩
  · obtain ⟨s, ok, e⟩ := machine.shows p
    obtain ⟨a, fa, ra⟩ := (one.positions s).mp ok
    exact ⟨a, fa, by rw [look_of ra, e]⟩
  · rw [turns_iff one read fa fb]
    exact machine.same k _ _ (look_legal one fa).2 (look_legal one fb).2

/-- **A finite puzzle is a box of sliding solid blocks exactly when its moves can be undone.**
A move of the puzzle may change many parts at once, like a turn of the Rubik's Cube. The
hypothesis is one half of `machine_iff_undoable` of `UniversalPuzzle.lean`. -/
theorem box_iff_undoable {Z : Puzzle P}
    (machine : Z.Undoable → ∃ (K : Type) (_ : Listed K) (F : List (Rule K))
      (read : (K → Bool) → P), (∀ c, c ∈ F → c.length ≤ 3) ∧ Machine (Meets F) read Z) :
    Z.Undoable ↔ ∃ (K : Type) (B : Box K) (_ : Listed B.Part) (lo hi : Place)
      (read : (K → Bool) → P), B.Made lo hi ∧ B.Plays read Z := by
  constructor
  · intro undo
    obtain ⟨K, _, F, read, small, same⟩ := machine undo
    obtain ⟨one, two, _⟩ := machine_box F small same
    exact ⟨K, _, inferInstance, _, _, read, two, one⟩
  · rintro ⟨_, _, _, _, _, _, _, plays⟩
    exact undoable_of_box plays

/-! ### Continuous sliding

`GridMotion.lean` treats solids that slide without steps, many at once and at different speeds.
Its theorem `glide_iff_whole` says that such a motion joins two whole arrangements exactly when
a walk of whole steps does. Here we show that these walks are the pushes of this file, so
continuous sliding solves nothing new. `Step` is copied from that file. `Clear` is what `Legal`
means there, by its theorem `legal_whole`. -/

/-- The three axes. -/
inductive Axis
  | first | second | third

/-- How far a shift goes along one axis. -/
def along (d : Place) : Axis → Int
  | .first => d.1
  | .second => d.2.1
  | .third => d.2.2

/-- The solids of a box. The walls are one more solid, called `none`. -/
def Box.solid (B : Box V) : Option B.Part → (Axis → Int) → Prop
  | none => fun c => ¬ B.hollow (c .first) (c .second) (c .third)
  | some p => fun c => B.shape p (c .first) (c .second) (c .third)

/-- An arrangement of the parts together with the walls, which are not shifted. -/
def grid (a : P → Place) : Option P → Axis → Int
  | none => fun _ => 0
  | some p => along (a p)

/-- No two solids share a cube. -/
def Clear (shape : P → (K → Int) → Prop) (g : P → K → Int) : Prop :=
  ∀ p q c d, p ≠ q → shape p c → shape q d → ¬ ∀ x, g p x + c x = g q x + d x

/-- A whole step. A group of parts in `M` slides by one cube along one axis. -/
def Step (M : P → Prop) (g h : P → K → Int) : Prop :=
  ∃ (S : P → Prop) (x : K) (e : Int), (e = 1 ∨ e = -1) ∧ (∃ p, S p) ∧ (∀ p, S p → M p) ∧
    (∀ p, S p → h p x = g p x + e) ∧ ∀ p y, (S p → y ≠ x) → h p y = g p y

/-- A walk of whole steps from `g` that stops only at clear arrangements. -/
inductive Steps (shape : P → (K → Int) → Prop) (M : P → Prop) (g : P → K → Int) :
    (P → K → Int) → Prop
  | stay : Clear shape g → Steps shape M g g
  | step {h k} : Steps shape M g h → Step M h k → Clear shape k → Steps shape M g k

theorem covers_of {s : Solid} {d : Place} {c : Axis → Int} (h : s (c .first) (c .second) (c .third))
    {x y z : Int} (hx : d.1 + c .first = x) (hy : d.2.1 + c .second = y) (hz : d.2.2 + c .third = z) :
    Covers s d x y z := by
  have ex : x - d.1 = c .first := by omega
  have ey : y - d.2.1 = c .second := by omega
  have ez : z - d.2.2 = c .third := by omega
  show s (x - d.1) (y - d.2.1) (z - d.2.2)
  rw [ex, ey, ez]
  exact h

theorem clear_iff {B : Box V} {a : B.Part → Place} : Clear B.solid (grid a) ↔ B.Fits a := by
  constructor
  · intro clear
    constructor
    · intro p x y z cover
      refine Classical.byContradiction fun wall => ?_
      refine clear none (some p) (along (x, y, z))
        (along (x - (a p).1, y - (a p).2.1, z - (a p).2.2)) (by simp) wall cover fun k => ?_
      cases k <;> simp only [grid, along] <;> omega
    · intro p q ne x y z one two
      refine clear (some p) (some q) (along (x - (a p).1, y - (a p).2.1, z - (a p).2.2))
        (along (x - (a q).1, y - (a q).2.1, z - (a q).2.2)) (by simpa using ne) one two
        fun k => ?_
      cases k <;> simp only [grid, along] <;> omega
  · intro fits p q c d ne one two same
    have sx := same .first
    have sy := same .second
    have sz := same .third
    cases p with
    | none =>
      cases q with
      | none => exact ne rfl
      | some q =>
        simp only [grid, along, Int.zero_add] at sx sy sz
        exact one (fits.inside q _ _ _ (covers_of two sx.symm sy.symm sz.symm))
    | some p =>
      cases q with
      | none =>
        simp only [grid, along, Int.zero_add] at sx sy sz
        exact two (fits.inside p _ _ _ (covers_of one sx sy sz))
      | some q =>
        simp only [grid, along] at sx sy sz
        exact fits.apart p q (fun e => ne (by rw [e])) _ _ _ (covers_of one sx sy sz)
          (covers_of two rfl rfl rfl)

theorem grid_inj {a b : P → Place} (h : grid a = grid b) : a = b := by
  funext p
  have e : ∀ x, along (a p) x = along (b p) x := fun x => congrFun (congrFun h (some p)) x
  exact Prod.ext (e .first) (Prod.ext (e .second) (e .third))

theorem push_step {S : P → Prop} {a b : P → Place} (push : Push S a b) (one : ∃ p, S p) :
    Step (· ≠ none) (grid a) (grid b) := by
  obtain ⟨d, near, go, rest⟩ := push
  have axis : ∃ (x : Axis) (e : Int), (e = 1 ∨ e = -1) ∧ along d x = e ∧
      ∀ y, y ≠ x → along d y = 0 := by
    unfold Near at near
    simp only at near
    rcases near with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · refine ⟨.first, d.1, by omega, rfl, fun y ne => ?_⟩
      cases y
      · exact absurd rfl ne
      · exact h'
      · exact h''
    · refine ⟨.second, d.2.1, by omega, rfl, fun y ne => ?_⟩
      cases y
      · exact h
      · exact absurd rfl ne
      · exact h''
    · refine ⟨.third, d.2.2, by omega, rfl, fun y ne => ?_⟩
      cases y
      · exact h
      · exact h'
      · exact absurd rfl ne
  obtain ⟨x, e, unit, hx, hy⟩ := axis
  refine ⟨fun q => ∃ p, q = some p ∧ S p, x, e, unit, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := one
    exact ⟨some p, p, rfl, hp⟩
  · rintro _ ⟨p, rfl, _⟩
    simp
  · rintro _ ⟨p, rfl, hp⟩
    show along (b p) x = along (a p) x + e
    rw [go p hp, ← hx]
    cases x <;> rfl
  · intro q y h
    cases q with
    | none => rfl
    | some p =>
      show along (b p) y = along (a p) y
      by_cases hp : S p
      · have zero := hy y (h ⟨p, rfl, hp⟩)
        rw [go p hp]
        cases y <;> simp only [along] at zero ⊢ <;> omega
      · rw [rest p hp]

theorem step_push {a : P → Place} {h : Option P → Axis → Int}
    (step : Step (· ≠ none) (grid a) h) :
    ∃ (S : P → Prop) (b : P → Place), h = grid b ∧ Push S a b := by
  obtain ⟨S, x, e, unit, _, moves, go, rest⟩ := step
  refine ⟨fun p => S (some p), fun p => (h (some p) .first, h (some p) .second, h (some p) .third), ?_, ?_⟩
  · funext q y
    cases q with
    | none => exact rest none y fun s => absurd rfl (moves none s)
    | some p => cases y <;> rfl
  · have still : ∀ p y, (S (some p) → y ≠ x) → h (some p) y = along (a p) y :=
      fun p => rest (some p)
    have moved : ∀ p, S (some p) → h (some p) x = along (a p) x + e := fun p => go (some p)
    cases x with
    | first =>
      refine ⟨(e, 0, 0), .inl ⟨by show e = 0 + 1 ∨ e = 0 - 1; omega, rfl, rfl⟩,
        fun p s => ?_, fun p s => ?_⟩
      · have hx := moved p s
        have hy := still p .second fun _ => by simp
        have hz := still p .third fun _ => by simp
        simp only [along] at hx hy hz
        simp only [hx, hy, hz, Int.add_zero]
      · have hx := still p .first fun t => absurd t s
        have hy := still p .second fun t => absurd t s
        have hz := still p .third fun t => absurd t s
        simp only [along] at hx hy hz
        simp only [hx, hy, hz]
    | second =>
      refine ⟨(0, e, 0), .inr (.inl ⟨rfl, by show e = 0 + 1 ∨ e = 0 - 1; omega, rfl⟩),
        fun p s => ?_, fun p s => ?_⟩
      · have hx := still p .first fun _ => by simp
        have hy := moved p s
        have hz := still p .third fun _ => by simp
        simp only [along] at hx hy hz
        simp only [hx, hy, hz, Int.add_zero]
      · have hx := still p .first fun t => absurd t s
        have hy := still p .second fun t => absurd t s
        have hz := still p .third fun t => absurd t s
        simp only [along] at hx hy hz
        simp only [hx, hy, hz]
    | third =>
      refine ⟨(0, 0, e), .inr (.inr ⟨rfl, rfl, by show e = 0 + 1 ∨ e = 0 - 1; omega⟩),
        fun p s => ?_, fun p s => ?_⟩
      · have hx := still p .first fun _ => by simp
        have hy := still p .second fun _ => by simp
        have hz := moved p s
        simp only [along] at hx hy hz
        simp only [hx, hy, hz, Int.add_zero]
      · have hx := still p .first fun t => absurd t s
        have hy := still p .second fun t => absurd t s
        have hz := still p .third fun t => absurd t s
        simp only [along] at hx hy hz
        simp only [hx, hy, hz]

theorem count_some [Listed V] (Q : V → Prop) : ∃ m, Count Q m := by
  have part : ∀ l : List V, ∃ k : List V, k.Nodup ∧ ∀ v, v ∈ k ↔ v ∈ l ∧ Q v := by
    intro l
    induction l with
    | nil => exact ⟨[], List.nodup_nil, fun v => by simp⟩
    | cons v l ih =>
      obtain ⟨k, once, mem⟩ := ih
      by_cases new : Q v ∧ v ∉ k
      · refine ⟨v :: k, List.nodup_cons.mpr ⟨new.2, once⟩, fun u => ?_⟩
        rw [List.mem_cons, List.mem_cons, mem]
        constructor
        · rintro (rfl | ⟨h, q⟩)
          · exact ⟨.inl rfl, new.1⟩
          · exact ⟨.inr h, q⟩
        · rintro ⟨rfl | h, q⟩
          · exact .inl rfl
          · exact .inr ⟨h, q⟩
      · refine ⟨k, once, fun u => ?_⟩
        rw [List.mem_cons]
        constructor
        · intro h
          exact ⟨.inr ((mem u).mp h).1, ((mem u).mp h).2⟩
        · rintro ⟨rfl | h, q⟩
          · exact Classical.byContradiction fun no => new ⟨q, no⟩
          · exact (mem u).mpr ⟨h, q⟩
  obtain ⟨k, once, mem⟩ := part Listed.all
  exact ⟨k.length, k, once, rfl, fun v =>
    ⟨fun h => ((mem v).mp h).2, fun h => (mem v).mpr ⟨Listed.complete v, h⟩⟩⟩

/-- Walks of whole steps are the same as play with pushes. This holds for every box. -/
theorem steps_iff [Listed V] {B : Box V} {a b : B.Part → Place} :
    Steps B.solid (· ≠ none) (grid a) (grid b) ↔ ∃ k, B.Pushes a k b := by
  constructor
  · intro walk
    have reach : ∀ h, Steps B.solid (· ≠ none) (grid a) h →
        ∃ c k, h = grid c ∧ B.Pushes a k c := by
      intro h walk
      induction walk with
      | stay clear => exact ⟨a, 0, rfl, .stay (clear_iff.mp clear)⟩
      | step _ step clear ih =>
        obtain ⟨c, k, rfl, p⟩ := ih
        obtain ⟨S, d, rfl, push⟩ := step_push step
        obtain ⟨m, count⟩ := count_some fun v => S (B.shown v)
        exact ⟨d, k + m, rfl, .push S p push count (clear_iff.mp clear)⟩
    obtain ⟨c, k, e, p⟩ := reach _ walk
    rw [grid_inj e]
    exact ⟨k, p⟩
  · rintro ⟨k, p⟩
    induction p with
    | stay fits => exact .stay (clear_iff.mpr fits)
    | @push _ _ b c S _ push _ fits ih =>
      by_cases one : ∃ p, S p
      · exact .step ih (push_step push one) (clear_iff.mpr fits)
      · obtain ⟨_, _, _, rest⟩ := push
        rw [show c = b from funext fun p => rest p fun s => one ⟨p, s⟩]
        exact ih

/-- **Continuous sliding solves nothing new.** In a box of plates and rods, walks of whole steps
join two full arrangements exactly when the puzzle can be solved from the one position to the
other. By `glide_iff_whole` of `GridMotion.lean` the same holds for continuous sliding. -/
theorem steps_route [Listed V] {B : Box V} {R : (V → Bool) → Prop} (same : B.Same R)
    (single : B.Single) {a b : B.Part → Place} {x y : V → Bool} (fa : B.Fits a) (fb : B.Fits b)
    (ra : B.Reads a x) (rb : B.Reads b y) :
    Steps B.solid (· ≠ none) (grid a) (grid b) ↔ ∃ k, Route R x k y := by
  rw [steps_iff]
  constructor
  · rintro ⟨k, p⟩
    exact ⟨k, (same.solutions k a b x y fa fb ra rb).mp ((single a k b).mp p)⟩
  · rintro ⟨k, r⟩
    exact ⟨k, (single a k b).mpr ((same.solutions k a b x y fa fb ra rb).mpr r)⟩

/-! ### Putting the box together

A rod cannot be pushed in lengthwise, because its ends are wider than the windows. But every rod
is one cube high and lies at height 0 or 1. So one level cut between these two heights, through
the walls and through every plate, opens the box. The rods stay whole. -/

/-- The cubes of a solid above the cut. -/
def over (s : Solid) : Solid := fun x y z => 1 ≤ z ∧ s x y z

/-- The cubes of a solid below the cut. Every cube of the solid is in one of the two halves. -/
def under (s : Solid) : Solid := fun x y z => z ≤ 0 ∧ s x y z

/-- The pieces of the opened box. The halves of plate `i` are `top i` and `base i`. -/
inductive Piece (I J : Type)
  | lid
  | top (i : I)
  | rod (r : J)
  | base (i : I)
  | tray

/-- The order in which the pieces come off. -/
def Piece.turn : Piece I J → Nat
  | .lid => 0
  | .top _ => 1
  | .rod _ => 2
  | .base _ => 3
  | .tray => 4

/-- The walls of the box of a list of rules. -/
def walls [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Solid := fun x y z =>
  Inside (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) x y z ∧
    ¬ (box F).hollow x y z

/-- The cubes of every piece while the parts of the box lie as in `a`. -/
def piece [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) (a : (box F).Part → Place) :
    Piece (V ⊕ H) (Fin F.length) → Solid
  | .lid => over (walls F)
  | .top i => Covers (over ((box F).shape (.inl i))) (a (.inl i))
  | .rod r => Covers ((box F).shape (.inr r)) (a (.inr r))
  | .base i => Covers (under ((box F).shape (.inl i))) (a (.inl i))
  | .tray => under (walls F)

/-- Every piece can be lifted straight up when its turn has come. At no height `h` does it share a
cube with a piece that is still in its place. Between two whole heights a piece stays inside the
cubes that it covers at these two heights, so whole heights are enough. -/
def Lifts (piece : P → Solid) (turn : P → Nat) : Prop :=
  ∀ p q, p ≠ q → turn p ≤ turn q → ∀ (h : Nat) x y z,
    Covers (piece p) (0, 0, h) x y z → piece q x y z → False

/-- A shifted block is one block. -/
theorem whole_covers {s : Solid} (d : Place) (h : Whole s) : Whole (Covers s d) := by
  have put : ∀ c : Place, At s c →
      At (Covers s d) (c.1 + d.1, c.2.1 + d.2.1, c.2.2 + d.2.2) := by
    intro c hc
    show s (c.1 + d.1 - d.1) (c.2.1 + d.2.1 - d.2.1) (c.2.2 + d.2.2 - d.2.2)
    rw [Int.add_sub_cancel, Int.add_sub_cancel, Int.add_sub_cancel]
    exact hc
  have move : ∀ {a b : Place}, Way s a b →
      Way (Covers s d) (a.1 + d.1, a.2.1 + d.2.1, a.2.2 + d.2.2)
        (b.1 + d.1, b.2.1 + d.2.1, b.2.2 + d.2.2) := by
    intro a b w
    induction w with
    | stay h => exact .stay (put _ h)
    | step _ near inside ih =>
      refine .step ih ?_ (put _ inside)
      unfold Near at near ⊢
      simp only
      omega
  obtain ⟨⟨c, hc⟩, way⟩ := h
  refine ⟨⟨_, put c hc⟩, fun a b ha hb => ?_⟩
  have := move (way (a.1 - d.1, a.2.1 - d.2.1, a.2.2 - d.2.2)
    (b.1 - d.1, b.2.1 - d.2.1, b.2.2 - d.2.2) ha hb)
  simp only [Int.sub_add_cancel] at this
  exact this

/-- Every upright column of the hollow contains a cube at height 0. -/
theorem hollow_zero (D : Plan) {x y u : Int} (h : D.hollow x y u) : D.hollow x y 0 := by
  unfold Plan.hollow Plan.window at h ⊢
  rcases h with h | h | h | h | h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl (by omega))))
  · exact .inr (.inr (.inr (.inr (by omega))))

/-- The walls above the cut are one block, and so are the walls below it. -/
theorem walls_halves (D : Plan) :
    Whole (over fun x y z => Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧
      ¬ D.hollow x y z) ∧
    Whole (under fun x y z => Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧
      ¬ D.hollow x y z) := by
  have outer : ∀ {x y z : Int}, z = -2 ∨ z = D.plates + 4 → ¬ D.hollow x y z := by
    intro x y z h h'
    have := hollow_closed D h'
    omega
  have corner : ∀ x y z : Int, Inside (low D.plates D.rods) (high D.plates D.rods) x y z ↔
      -1 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  constructor
  · refine whole_of_root (-1 - D.plates, 0, D.plates + 4)
      ⟨by show (1 : Int) ≤ D.plates + 4; omega,
        (corner (-1 - D.plates) 0 (D.plates + 4)).2 (by omega), outer (.inr rfl)⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, inside, solid⟩
    have cut : 1 ≤ z := cut
    have b := (corner x y z).1 inside
    refine ((way_z (a := z) (b := D.plates + 4) fun u hu => ?_).trans
      (way_x (a := x) (b := -1 - D.plates) fun u hu => ?_)).trans
      (way_y (a := y) (b := 0) fun u hu => ?_)
    · have zu : z ≤ u := by omega
      exact ⟨by omega, (corner x y u).2 (by omega),
        fun h => solid (hollow_between D (hollow_zero D h) h (by omega) zu)⟩
    · exact ⟨by omega, (corner u y _).2 (by omega), outer (.inr rfl)⟩
    · exact ⟨by omega, (corner _ u _).2 (by omega), outer (.inr rfl)⟩
  · refine whole_of_root (-1 - D.plates, 0, -2)
      ⟨by show (-2 : Int) ≤ 0; omega,
        (corner (-1 - D.plates) 0 (-2)).2 (by omega), outer (.inl rfl)⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, inside, solid⟩
    have cut : z ≤ 0 := cut
    have b := (corner x y z).1 inside
    refine ((way_z (a := z) (b := -2) fun u hu => ?_).trans
      (way_x (a := x) (b := -1 - D.plates) fun u hu => ?_)).trans
      (way_y (a := y) (b := 0) fun u hu => ?_)
    · have uz : u ≤ z := by omega
      exact ⟨by omega, (corner x y u).2 (by omega),
        fun h => solid (hollow_between D h (hollow_zero D h) uz cut)⟩
    · exact ⟨by omega, (corner u y _).2 (by omega), outer (.inl rfl)⟩
    · exact ⟨by omega, (corner _ u _).2 (by omega), outer (.inl rfl)⟩

/-- Each half of a plate is one block. -/
theorem plate_halves (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) :
    Whole (over (D.plate i)) ∧ Whole (under (D.plate i)) := by
  have full : ∀ x z, -1 - i ≤ x → x ≤ 8 * D.rods → -1 ≤ z → z ≤ 3 + D.plates - i →
      z = -1 ∨ 2 ≤ z → D.plate i x (3 * i + 1) z := by
    intro x z h1 h2 h3 h4 h
    refine ⟨rfl, h1, h2, h3, h4, ?_⟩
    rcases h with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  constructor
  · refine whole_of_root (-1, 3 * i + 1, 2) ⟨by show (1 : Int) ≤ 2; omega,
      full (-1) 2 (by omega) (by omega) (by omega) (by omega) (.inr (by omega))⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, h⟩
    have cut : 1 ≤ z := cut
    have cube : D.plate i x y z := h
    obtain ⟨hy, h1, h2, h3, h4, -⟩ := cube
    subst hy
    have row : ∀ z, 2 ≤ z → z ≤ 3 + D.plates - i →
        Way (over (D.plate i)) (x, 3 * i + 1, z) (-1, 3 * i + 1, 2) := fun z h3 h4 =>
      (way_x fun t ht =>
        ⟨by omega, full t z (by omega) (by omega) (by omega) h4 (.inr h3)⟩).trans
      (way_z fun t ht =>
        ⟨by omega, full (-1) t (by omega) (by omega) (by omega) (by omega) (.inr (by omega))⟩)
    by_cases e : z = 1
    · subst e
      have up : Way (over (D.plate i)) (x, 3 * i + 1, 1) (x, 3 * i + 1, 2) :=
        .step (.stay ⟨cut, h⟩) (.inr (.inr ⟨rfl, rfl, .inl rfl⟩))
          ⟨by show (1 : Int) ≤ 2; omega,
            full x 2 h1 h2 (by omega) (by omega) (.inr (by omega))⟩
      exact up.trans (row 2 (by omega) (by omega))
    · exact row z (by omega) h4
  · refine whole_of_root (-1, 3 * i + 1, -1) ⟨by show (-1 : Int) ≤ 0; omega,
      full (-1) (-1) (by omega) (by omega) (by omega) (by omega) (.inl rfl)⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, h⟩
    have cut : z ≤ 0 := cut
    have cube : D.plate i x y z := h
    obtain ⟨hy, h1, h2, h3, h4, -⟩ := cube
    subst hy
    have row : Way (under (D.plate i)) (x, 3 * i + 1, -1) (-1, 3 * i + 1, -1) :=
      way_x fun t ht =>
        ⟨by omega, full t (-1) (by omega) (by omega) (by omega) (by omega) (.inl rfl)⟩
    by_cases e : z = 0
    · subst e
      have down : Way (under (D.plate i)) (x, 3 * i + 1, 0) (x, 3 * i + 1, -1) :=
        .step (.stay ⟨cut, h⟩) (.inr (.inr ⟨rfl, rfl, .inr rfl⟩))
          ⟨by show (-1 : Int) ≤ 0; omega,
            full x (-1) h1 h2 (by omega) (by omega) (.inl rfl)⟩
      exact down.trans row
    · have e : z = -1 := by omega
      subst e
      exact row

/-- Rod `r` stays in its lane of eight cubes, and it is one cube high. -/
theorem rod_lane (D : Plan) {r x y z : Int} {w : Bool × Bool}
    (h : Covers (D.rod r) (bit w.1, 0, bit w.2) x y z) :
    8 * r ≤ x ∧ x < 8 * r + 8 ∧ z = bit w.2 := by
  obtain ⟨hz, h⟩ := h
  have hz : z - bit w.2 = 0 := hz
  have p := bit_or w.1
  refine ⟨?_, ?_, by omega⟩
  all_goals
    rcases h with ⟨hx, -⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, -, hx⟩ <;> simp only at hx <;> omega

/-- The cube of a raised piece lies below in the piece itself. -/
theorem raised {s : Solid} {h x y z : Int} (c : Covers s (0, 0, h) x y z) : s x y (z - h) := by
  have c : s (x - 0) (y - 0) (z - h) := c
  rwa [Int.sub_zero, Int.sub_zero] at c

/-- **The box can be put together.** Cut the walls and all plates once, on one level. Then every
piece is one block. In every full arrangement the lid, the upper halves of the plates, the rods
and the lower halves of the plates can be lifted straight up in this order. So the tray is filled
from above in the opposite order. -/
theorem box_opens [Listed V] [Listed H] {F : List (Rule (V ⊕ H))}
    (small : ∀ c, c ∈ F → c.length ≤ 3) {a : (box F).Part → Place} (fits : (box F).Fits a) :
    (∀ p, Whole (piece F a p)) ∧ Lifts (piece F a) Piece.turn := by
  obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fits
  have between := @hollow_between (plan number (size (V ⊕ H)) F)
  have zero := @hollow_zero (plan number (size (V ⊕ H)) F)
  have lane := fun {r x y z w} => @rod_lane (plan number (size (V ⊕ H)) F) r x y z w
  have layer : ∀ {i j : V ⊕ H} {x y u v : Int},
      Covers ((box F).shape (.inl i)) (0, bit (s i), 0) x y u →
      Covers ((box F).shape (.inl j)) (0, bit (s j), 0) x y v → i = j := by
    intro i j x y u v h h'
    have l : y - bit (s i) = 3 * (number i : Int) + 1 := h.1
    have m : y - bit (s j) = 3 * (number j : Int) + 1 := h'.1
    have p := bit_or (s i)
    have q := bit_or (s j)
    exact number_inj i j (by omega)
  constructor
  · have half := fun i : V ⊕ H => plate_halves (plan number (size (V ⊕ H)) F) (number i)
      (by omega) (Int.ofNat_lt.mpr (number_lt i))
    have ends := walls_halves (plan number (size (V ⊕ H)) F)
    rintro (_ | i | r | i | _)
    · exact ends.1
    · exact whole_covers _ (half i).1
    · exact whole_covers _ (rod_whole (plan number (size (V ⊕ H)) F) (plan_sound number_lt small)
        r.val (by omega) (Int.ofNat_lt.mpr r.isLt))
    · exact whole_covers _ (half i).2
    · exact ends.2
  · intro p q ne turn h x y z hp hq
    have hp := raised hp
    cases p with
    | lid =>
      have cut : 1 ≤ z - (h : Int) := hp.1
      have out : ¬ (box F).hollow x y z := fun c =>
        hp.2.2 (between (zero c) c (by omega) (by omega))
      cases q with
      | lid => exact ne rfl
      | top i => exact out (fits.inside (.inl i) x y z hq.2)
      | rod r => exact out (fits.inside (.inr r) x y z hq)
      | base i =>
        have below : z - 0 ≤ 0 := hq.1
        omega
      | tray =>
        have below : z ≤ 0 := hq.1
        omega
    | top i =>
      have cut : 1 ≤ z - (h : Int) - 0 := hp.1
      cases q with
      | lid => simp [Piece.turn] at turn
      | top j => exact ne (congrArg Piece.top (layer hp.2 hq.2))
      | rod r =>
        have high := (lane hq).2.2
        have two := bit_or (w r).2
        have e : z - (h : Int) = z := by omega
        rw [e] at hp
        exact fits.apart (.inl i) (.inr r) (fun e => nomatch e) x y z hp.2 hq
      | base j =>
        have below : z - 0 ≤ 0 := hq.1
        omega
      | tray =>
        have below : z ≤ 0 := hq.1
        omega
    | rod r =>
      have one := lane hp
      have two := bit_or (w r).2
      cases q with
      | rod t =>
        have other := lane hq
        exact ne (congrArg Piece.rod (Fin.ext (by omega)))
      | base j =>
        have below : z - 0 ≤ 0 := hq.1
        have e : z - (h : Int) = z := by omega
        rw [e] at hp
        exact fits.apart (.inr r) (.inl j) (fun e => nomatch e) x y z hp hq.2
      | tray =>
        have below : z ≤ 0 := hq.1
        have e : z - (h : Int) = z := by omega
        rw [e] at hp
        exact hq.2.2 (fits.inside (.inr r) x y z hp)
      | _ => simp [Piece.turn] at turn
    | base i =>
      cases q with
      | base j => exact ne (congrArg Piece.base (layer hp.2 hq.2))
      | tray =>
        have below : z ≤ 0 := hq.1
        have c := fits.inside (.inl i) x y (z - h) hp.2
        exact hq.2.2 (between c (zero c) (by omega) below)
      | _ => simp [Piece.turn] at turn
    | tray =>
      cases q with
      | tray => exact ne rfl
      | _ => simp [Piece.turn] at turn

end PlatesOnRods

#print axioms PlatesOnRods.rules_box
#print axioms PlatesOnRods.every_box
#print axioms PlatesOnRods.circuit_box
#print axioms PlatesOnRods.machine_box
#print axioms PlatesOnRods.box_iff_undoable
#print axioms PlatesOnRods.undoable_of_box
#print axioms PlatesOnRods.pushes_play
#print axioms PlatesOnRods.build_made
#print axioms PlatesOnRods.box_opens
#print axioms PlatesOnRods.steps_route
#print axioms PlatesOnRods.fits_iff
