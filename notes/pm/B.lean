-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

/-! ### What the least travel of one reading satisfies -/

/-- The three facts about the least travel of one reading that the count uses. The last one is
the four point condition of `ScalarMeter.four_point_layered`. -/
structure Tree (t : Nat → Nat → Nat) : Prop where
  symm : ∀ x y, t x y = t y x
  short : ∀ x y z, t x z ≤ t x y + t y z
  four : ∀ x y z w, t x z + t y w ≤ max (t x y + t z w) (t y z + t x w)

/-- The next corner of a polygon with m corners. -/
def next (m j : Nat) : Nat := if j + 1 < m then j + 1 else j + 1 - m

/-- The corner half way round, k steps on. -/
def far (m k j : Nat) : Nat := if j + k < m then j + k else j + k - m

/-- One reading belongs to the half circle that starts after corner j: it moves on the two end
edges of the half circle and does not move inside it. -/
def Serves (m k : Nat) (t : Nat → Nat → Nat) (j : Nat) : Prop :=
  0 < t j (next m j) ∧ t (next m j) (far m k j) = 0 ∧
    0 < t (far m k j) (next m (far m k j))

/-- The comparison of the two ways to pair four corners decides which half circle is served. -/
theorem serves_of_gap {m k j : Nat} {t : Nat → Nat → Nat} (tree : Tree t)
    (one : t j (next m j) + t (next m j) (far m k j) = t j (far m k j))
    (two : t (next m j) (far m k j) + t (far m k j) (next m (far m k j)) =
      t (next m j) (next m (far m k j)))
    (gap : t (next m j) (far m k j) + t j (next m (far m k j)) <
      t j (far m k j) + t (next m j) (next m (far m k j))) : Serves m k t j := by
  have q := tree.four j (next m j) (far m k j) (next m (far m k j))
  have a := tree.short (far m k j) j (next m (far m k j))
  have b := tree.short j (next m (far m k j)) (next m j)
  have s1 := tree.symm (far m k j) j
  have s2 := tree.symm (next m (far m k j)) (next m j)
  refine ⟨?_, ?_, ?_⟩ <;> omega
