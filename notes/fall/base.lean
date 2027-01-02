-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import UniversalBox

/-!
WORK IN PROGRESS. The count of falls and lifts is proved. The results on one
direction and on the fewest parts are still missing.

# What a falling part costs

Some parts of a puzzle fall. After every push of the hand they go down while
they can. So a push and the fall after it can be a move that cannot be undone.
This file says what that costs. It holds for any number of solids of unit cubes
of any shape in any housing.
-/

namespace FallCount

open UniversalBox (Cells Place Fits Apart Legal Slide)

/-! ## Boxes with falling parts -/

/-- A housing, the solid of each part, and which parts fall. The other parts are hand parts. -/
structure Box (P : Type) where
  room : Cells
  shape : P → Cells
  falls : P → Prop

variable {P : Type} {B : Box P}

/-- All parts lie in the housing and no two overlap. -/
def Ok (B : Box P) (a : P → Place) : Prop := Legal B.room B.shape a

/-- The hand pushes. A group of parts moves by one cube along one axis, and a hand part is in
the group. Falling parts may be taken along, whether they touch the hand part or not. -/
def Push (B : Box P) (a b : P → Place) : Prop :=
  Ok B a ∧ Ok B b ∧ Slide a b ∧ ∃ q, ¬ B.falls q ∧ b q ≠ a q

/-- A group of falling parts goes down by one cube. -/
def Drop (B : Box P) (a b : P → Place) : Prop :=
  Ok B a ∧ Ok B b ∧
    (∀ p, b p = a p ∨ (B.falls p ∧ b p = ⟨(a p).x, (a p).y, (a p).z - 1⟩)) ∧ ∃ p, b p ≠ a p

/-- No group of falling parts can go down. -/
def Rest (B : Box P) (a : P → Place) : Prop := Ok B a ∧ ∀ b, ¬ Drop B a b

/-- Falling parts go down any number of times. -/
inductive Fall (B : Box P) (a : P → Place) : (P → Place) → Prop
  | stop : Fall B a a
  | drop {b c} : Fall B a b → Drop B b c → Fall B a c

/-- A turn is one push of the hand and then the fall, until all parts rest. -/
def Turn (B : Box P) (a c : P → Place) : Prop := ∃ b, Push B a b ∧ Fall B b c ∧ Rest B c

theorem place_eq {p q : Place} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; simp only at hx hy hz; rw [hx, hy, hz]

theorem px {p q : Place} (h : p = q) : p.x = q.x := by rw [h]
theorem py {p q : Place} (h : p = q) : p.y = q.y := by rw [h]
theorem pz {p q : Place} (h : p = q) : p.z = q.z := by rw [h]

/-! ## Falls are paid for by lifts -/

/-- The sum of the heights of the listed parts. -/
def height : List P → (P → Place) → Int
  | [], _ => 0
  | p :: L, a => (a p).z + height L a

/-- How many cubes the listed parts go down from `a` to `b`, all together. Parts that go up do
not count. So `down L b a` is how many cubes they go up. -/
def down : List P → (P → Place) → (P → Place) → Nat
  | [], _, _ => 0
  | p :: L, a, b => ((a p).z - (b p).z).toNat + down L a b

/-- A play from `a` in which the hand may push at any time and parts may fall at any time. It
counts the falls `n`, the pushes `u` in which a hand part moves up, and the cubes `f` and `r` by
which the parts in `L` went down and up. -/
inductive Play (B : Box P) (L : List P) (a : P → Place) : Nat → Nat → Nat → Nat → (P → Place) → Prop
  | start : Play B L a 0 0 0 0 a
  | fall {n u f r b c} : Play B L a n u f r b → Drop B b c →
      Play B L a (n + 1) u (f + down L b c) (r + down L c b) c
  | lift {n u f r b c} : Play B L a n u f r b → Push B b c →
      (∃ q, ¬ B.falls q ∧ (b q).z < (c q).z) →
      Play B L a n (u + 1) (f + down L b c) (r + down L c b) c
  | push {n u f r b c} : Play B L a n u f r b → Push B b c →
      (∀ q, ¬ B.falls q → (c q).z ≤ (b q).z) →
      Play B L a n u (f + down L b c) (r + down L c b) c

/-- The cubes of a way down, as a whole number that is never negative. -/
theorem way_down (x y : Int) :
    ((x - y).toNat : Int) = if y ≤ x then x - y else 0 := by
  split
  · exact Int.toNat_of_nonneg (by omega)
  · have : (x - y).toNat = 0 := by
      cases h : (x - y).toNat with
      | zero => rfl
      | succ k => have := Int.toNat_sub_toNat_neg (x - y); have := Int.toNat_of_nonneg (show 0 ≤ -(x - y) by omega); omega
    omega

theorem height_step (L : List P) (a b : P → Place) :
    height L b + down L a b = height L a + down L b a := by
  induction L with
  | nil => simp [height, down]
  | cons p L ih =>
    have h := way_down (a p).z (b p).z
    have h' := way_down (b p).z (a p).z
    simp only [height, down]
    split at h <;> split at h' <;> omega

/-- **Law of height.** What the parts went down is what they went up, plus the height they
lost. -/
theorem height_law {L : List P} {a b : P → Place} {n u f r : Nat} (h : Play B L a n u f r b) :
    height L b + f = height L a + r := by
  induction h with
  | start => rfl
  | @fall _ _ _ _ b c _ _ ih => have := height_step L b c; omega
  | @lift _ _ _ _ b c _ _ _ ih => have := height_step L b c; omega
  | @push _ _ _ _ b c _ _ _ ih => have := height_step L b c; omega

end FallCount

#print axioms FallCount.height_law
