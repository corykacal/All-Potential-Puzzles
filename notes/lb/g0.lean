-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### Two more parts for any box -/

/-- The two parts of the chamber. -/
inductive Extra
  | pawl
  | lifter
  deriving DecidableEq

open Extra

/-- The box `B` with more hollow and two more parts. The other parts stay as they are. -/
def addOn (B : Box V) (room pawl lifter : Solid) : Box V where
  Part := B.Part ⊕ Extra
  hollow x y z := B.hollow x y z ∨ room x y z
  shape
    | .inl p => B.shape p
    | .inr .pawl => pawl
    | .inr .lifter => lifter
  shown v := .inl (B.shown v)

/-- What is left of an arrangement when the two new parts are dropped. -/
def old (a : Q ⊕ Extra → Place) : Q → Place := fun q => a (.inl q)

/-- The old parts are arranged like `a`. The pawl is up when `p` holds, and the lifter is up when `e`
holds. -/
def stand (a : Q → Place) (p e : Bool) : Q ⊕ Extra → Place
  | .inl q => a q
  | .inr .pawl => (0, 0, bit p)
  | .inr .lifter => (0, 0, bit e)

theorem old_stand (a : Q → Place) (p e : Bool) : old (stand a p e) = a := rfl

/-- The plate `q` is in. -/
def In (a : Q → Place) (q : Q) : Prop := (a q).2.1 = 1

instance (a : Q → Place) (q : Q) : Decidable (In a q) := inferInstanceAs (Decidable (_ = _))

/-- **What the chamber does.** `Old` tells which arrangements of the old parts fit, and `New` tells
which arrangements of all parts fit. The pawl and the lifter have two places each. The pawl is down
only while the plate `l` is in and the lifter is down. The lifter is up only while the plate `b` is
in. The old parts notice nothing else. -/
structure Keeps (Old : (Q → Place) → Prop) (New : (Q ⊕ Extra → Place) → Prop) (l b : Q) : Prop where
  stands : ∀ a, New a → ∃ p e, a = stand (old a) p e
  fits : ∀ a p e, New (stand a p e) ↔
    Old a ∧ (p = false → In a l ∧ e = false) ∧ (e = true → In a b)

