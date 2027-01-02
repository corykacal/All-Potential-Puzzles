-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ### The chamber for a box of plates and rods

The box is the one of PlatesOnRods.lean. Its hollow ends at `x = 8 * rods` on the right, where every
plate has a full column of cubes. The chamber lies behind this end. Number `i` is the plate of the
latch and number `j` is the plate of the button. The plate of the latch fills the layer `3 i + 1`
while it is out and the layer `3 i + 2` while it is in. -/

/-- `y` lies between the layers of the two plates. -/
def Between (i j y : Int) : Prop :=
  (3 * i + 1 ≤ y ∧ y ≤ 3 * j + 1) ∨ (3 * j + 1 ≤ y ∧ y ≤ 3 * i + 1)

/-- The pawl in its lower place. A finger points down into the layer of the latch. Above the plates a
bar leads from the finger to the layer of the button. -/
def pawlShape (D : Plan) (i j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * i + 1 ∧ 3 + D.plates - i ≤ z ∧ z ≤ D.plates + 6) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * i + 1 ∧ z = D.plates + 6) ∨
  (x = 8 * D.rods + 2 ∧ Between i j y ∧ z = D.plates + 6)

/-- The lifter in its lower place. It is a hook in the layer of the button. The short end stands under
the plate of the button, and the long end stands under the bar of the pawl. -/
def lifterShape (D : Plan) (j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -2) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ z = -4) ∨
  (x = 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ D.plates + 5)

/-- The hollow of the chamber. It is the room that the two parts need for their two places. -/
def chamberRoom (D : Plan) (i j : Int) : Solid := fun x y z =>
  (x = 8 * D.rods ∧ y = 3 * i + 1 ∧ 4 + D.plates - i ≤ z ∧ z ≤ D.plates + 7) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * i + 1 ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨
  (x = 8 * D.rods + 2 ∧ Between i j y ∧ D.plates + 6 ≤ z ∧ z ≤ D.plates + 7) ∨
  (x = 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ D.plates + 6) ∨
  (8 * D.rods ≤ x ∧ x ≤ 8 * D.rods + 2 ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -3) ∨
  (x = 8 * D.rods ∧ y = 3 * j + 1 ∧ -4 ≤ z ∧ z ≤ -2)

/-- The box of a list of rules with the chamber for the plates `l` and `b`. -/
def latched (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (l b : V ⊕ H) : Box V :=
  addOn (build code N F) (chamberRoom (plan code N F) (code l) (code b))
    (pawlShape (plan code N F) (code l) (code b)) (lifterShape (plan code N F) (code b))

/-- **The general lemma, as a statement.** In the box with the chamber the pawl and the lifter have
two places each, the pawl keeps the plate `l` and the lifter needs the plate `b`, and the old parts
have exactly their old places. -/
def ChamberWorks (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (l b : V ⊕ H) : Prop :=
  Keeps (build code N F).Fits (latched code N F l b).Fits (.inl l) (.inl b)
