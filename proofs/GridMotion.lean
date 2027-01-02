/-!
WORK IN PROGRESS. The definitions compile. Nothing below is proved yet.

Whole steps are enough.

Take a puzzle whose parts are solids made of unit cubes. The parts can slide but never turn. The
fixed box is one more part. Continuous motion, with many parts moving at once and at different
speeds, reaches nothing that whole steps cannot reach. In a whole step one group of parts slides
by one cell along one axis.
-/

namespace GridMotion

variable {P A T : Type}

/-! ### The line along which parts slide -/

/-- A line has an order, a zero and shifts by whole cells, and every point has a whole part. On
the real line the whole part is the floor. -/
class Line (T : Type) where
  le : T → T → Prop
  le_trans : ∀ {r s t}, le r s → le s t → le r t
  zero : T
  shift : T → Int → T
  shift_zero : ∀ t, shift t 0 = t
  shift_shift : ∀ t m n, shift (shift t m) n = shift t (m + n)
  shift_mono : ∀ {s t} n, le s t → le (shift s n) (shift t n)
  shift_le : ∀ t {m n}, m ≤ n → le (shift t m) (shift t n)
  whole : T → Int
  whole_zero : whole zero = 0
  whole_mono : ∀ {s t}, le s t → whole s ≤ whole t
  whole_shift : ∀ t n, whole (shift t n) = whole t + n

open Line

/-- The whole numbers are a line. -/
instance : Line Int where
  le := (· ≤ ·)
  le_trans := Int.le_trans
  zero := 0
  shift := (· + ·)
  shift_zero := Int.add_zero
  shift_shift := Int.add_assoc
  shift_mono := fun n h => Int.add_le_add_right h n
  shift_le := fun t _ _ h => Int.add_le_add_left h t
  whole := id
  whole_zero := rfl
  whole_mono := id
  whole_shift := fun _ _ => rfl

/-- A fine grid whose cells are cut into `N + 1` equal pieces. -/
def Fine (_ : Nat) : Type := Int

instance (N : Nat) : Line (Fine N) where
  le := fun s t : Int => s ≤ t
  le_trans := Int.le_trans
  zero := (0 : Int)
  shift := fun (t n : Int) => (t + n * (N + 1 : Int) : Int)
  shift_zero := fun (t : Int) => by
    show t + 0 * (N + 1 : Int) = t
    omega
  shift_shift := fun (t m n : Int) => by
    show t + m * (N + 1 : Int) + n * (N + 1 : Int) = t + (m + n) * (N + 1 : Int)
    rw [Int.add_mul, Int.add_assoc]
  shift_mono := fun _ h => Int.add_le_add_right h _
  shift_le := fun (t : Int) _ _ h =>
    Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right h (by omega)) t
  whole := fun t : Int => t / (N + 1 : Int)
  whole_zero := Int.zero_ediv _
  whole_mono := fun h => Int.ediv_le_ediv (by omega) h
  whole_shift := fun t n => Int.add_mul_ediv_right t n (by omega)

/-- The point of the line at the whole number `n`. -/
def mark [Line T] (n : Int) : T := shift zero n

/-- At most one cell apart. -/
def Near [Line T] (s t : T) : Prop := le s (shift t 1) ∧ le t (shift s 1)

/-! ### Puzzles -/

/-- A bond says that along one axis one part stays at least `gap` cells ahead of another. The gap
can be negative. -/
structure Bond (P A : Type) where
  back : P
  front : P
  axis : A
  gap : Int

/-- The bond holds in the arrangement `a`. An arrangement gives every part its place along every
axis. -/
def Bond.Holds [Line T] (b : Bond P A) (a : P → A → T) : Prop :=
  le (shift (a b.back b.axis) b.gap) (a b.front b.axis)

/-- The rules of a puzzle are a collection of demands. A demand lists bonds, and at least one of
them has to hold. -/
abbrev Rules (P A : Type) := (Bond P A → Prop) → Prop

/-- Every demand is met. -/
def Legal [Line T] (R : Rules P A) (a : P → A → T) : Prop :=
  ∀ D, R D → ∃ b, D b ∧ b.Holds a

/-- Every demand is met by a bond that holds in both arrangements. -/
def Joint [Line T] (R : Rules P A) (a a' : P → A → T) : Prop :=
  ∀ D, R D → ∃ b, D b ∧ b.Holds a ∧ b.Holds a'

/-- The rules for solids made of unit cubes. A shape says which cells belong to a part, and it may
be infinite, like the outside of a box. Any two cells of different parts need an axis along which
one of them is a whole cell ahead of the other. Faces may touch. -/
def solids (shape : P → (A → Int) → Prop) : Rules P A := fun D =>
  ∃ p q c d, p ≠ q ∧ shape p c ∧ shape q d ∧ D = fun b =>
    (b.back = p ∧ b.front = q ∧ b.gap = c b.axis + 1 - d b.axis) ∨
    (b.back = q ∧ b.front = p ∧ b.gap = d b.axis + 1 - c b.axis)

/-! ### Two kinds of motion -/

/-- A motion in `n` small steps. All parts in `M` may move at once. In a small step no part moves
by more than one cell, and every demand is met by one bond that holds before and after. Parts
outside `M`, like the box, stay where they are. -/
inductive Motion [Line T] (R : Rules P A) (M : P → Prop) (a : P → A → T) :
    Nat → (P → A → T) → Prop
  | stay : Legal R a → Motion R M a 0 a
  | small {n b c} : Motion R M a n b → Joint R b c → (∀ p x, Near (b p x) (c p x)) →
      (∀ p, ¬ M p → c p = b p) → Motion R M a (n + 1) c

/-- A whole step. A group of parts in `M` slides by one cell along one axis. -/
def Step (M : P → Prop) (g h : P → A → Int) : Prop :=
  ∃ (S : P → Prop) (x : A) (e : Int), (e = 1 ∨ e = -1) ∧ (∃ p, S p) ∧ (∀ p, S p → M p) ∧
    (∀ p, S p → h p x = g p x + e) ∧ ∀ p y, (S p → y ≠ x) → h p y = g p y

/-- A walk of `n` steps of the kind `E`. It stops only at legal arrangements. -/
inductive Walk (R : Rules P A) (E : (P → A → Int) → (P → A → Int) → Prop) (g : P → A → Int) :
    Nat → (P → A → Int) → Prop
  | stay : Legal R g → Walk R E g 0 g
  | step {n h k} : Walk R E g n h → E h k → Legal R k → Walk R E g (n + 1) k

/-- Every place rounded down to its whole part. -/
def wholes [Line T] (a : P → A → T) : P → A → Int := fun p x => whole (a p x)

/-- A whole arrangement placed on the line. -/
def marks [Line T] (g : P → A → Int) : P → A → T := fun p x => mark (g p x)

end GridMotion
