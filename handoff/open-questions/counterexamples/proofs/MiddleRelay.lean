-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# A contact between two middle places can be replaced by a two-place bar

Bars `s` and `t` have the places 0, 1, 2 and may not both stand at 1.  The relay bar `u` has two places.
`s = 1` blocks `u = false` and `t = 1` blocks `u = true`.  Neither contact joins two middle places.
-/

/-- The relay machine. -/
def relay (s t : Fin 3) (u : Bool) : Bool := !(s == 1 && u == false) && !(t == 1 && u == true)

/-- The direct contact of the two middle places. -/
def direct (s t : Fin 3) : Bool := !(s == 1 && t == 1)

/-- The relay has a place exactly when the direct contact allows the pose. -/
theorem relay_shows : ∀ s t, direct s t = true ↔ ∃ u, relay s t u = true := by decide

/-- Any two legal poses of `s` and `t` that differ in one bar share a place of the relay,
so every allowed move can be made while the relay rests. -/
theorem relay_moves : ∀ s s' t t', (s = s' ∨ t = t') → direct s t = true → direct s' t' = true →
    ∃ u, relay s t u = true ∧ relay s' t' u = true := by decide

/-- The contact used here is not a corner: both neighbours of the middle place are free. -/
theorem relay_not_corner : relay 1 0 false = false ∧ relay 0 0 false = true ∧ relay 2 0 false = true := by decide
