-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FirstMoves

namespace FlatContacts

open GridMotion FirstMoves

variable {P : Type}

/-! ### The clasp -/

/-- The half of a clasp that belongs to the lower part. The four conditions switch its four
contacts on. Without them the two halves do not touch. -/
def Low (a b c d : Prop) (u v : Int) : Prop :=
  (v = 4 ∧ -2 ≤ u ∧ u ≤ 4) ∨ (u = -2 ∧ 4 ≤ v ∧ v ≤ 6) ∨ (u = 4 ∧ 4 ≤ v ∧ v ≤ 7) ∨
  (u = 0 ∧ 0 ≤ v ∧ v ≤ 4) ∨ (a ∧ u = -1 ∧ v = 6) ∨ (b ∧ u = 3 ∧ v = 6) ∨ (c ∧ u = 0 ∧ v = 5) ∨
  (d ∧ (u = 2 ∨ u = 3) ∧ v = 7)

/-- The half that belongs to the upper part. -/
def High (u v : Int) : Prop := (u = 0 ∧ 6 ≤ v ∧ v ≤ 12) ∨ (v = 6 ∧ 0 ≤ u ∧ u ≤ 2)

theorem clasp {a b c d : Prop} {u v : Int} :
    (Low a b c d u v → ¬ High u v) ∧ (Low a b c d u v → High (u + 1) v → a) ∧
      (High u v → Low a b c d (u + 1) v → b) ∧ (Low a b c d u v → High u (v + 1) → c) ∧
      (High u v → Low a b c d u (v + 1) → d) := by
  refine ⟨fun h k => ?_, fun h k => ?_, fun k h => ?_, fun h k => ?_, fun k h => ?_⟩ <;>
    unfold High at k <;>
    rcases h with h | h | h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
    first
    | exact i
    | omega

theorem low_box {a b c d : Prop} {u v : Int} (h : Low a b c d u v) :
    -2 ≤ u ∧ u ≤ 4 ∧ 0 ≤ v ∧ v ≤ 7 ∧ (v ≤ 3 → u = 0) := by
  rcases h with h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem high_box {u v : Int} (h : High u v) :
    0 ≤ u ∧ u ≤ 2 ∧ 6 ≤ v ∧ v ≤ 12 ∧ (7 ≤ v → u = 0) := by
  unfold High at h
  omega

/-! ### The new parts -/

/-- Part `p` after the change. Every old cell becomes a point of a grid with twelve times the size,
and `old p i j` says that the cell `(i, j)` belonged to `p`. Neighbours in one part are joined by a
straight line, and between neighbours in different parts there is a clasp. -/
def new (old : P → Int → Int → Prop) (X Y : P → P → Prop) (p : P) (x y z : Int) : Prop :=
  z = 0 ∧ ∃ i j, (old p i j ∧ x = 12 * i ∧ y = 12 * j) ∨
    (old p i j ∧ old p (i + 1) j ∧ 0 ≤ x - 12 * i ∧ x - 12 * i ≤ 12 ∧ y = 12 * j) ∨
    (old p i j ∧ old p i (j + 1) ∧ 0 ≤ y - 12 * j ∧ y - 12 * j ≤ 12 ∧ x = 12 * i) ∨
    (old p i j ∧ ∃ q, p ≠ q ∧ old q i (j + 1) ∧
      Low (X p q) (X q p) (Y p q) (Y q p) (x - 12 * i) (y - 12 * j)) ∨
    (old p i (j + 1) ∧ ∃ q, p ≠ q ∧ old q i j ∧ High (x - 12 * i) (y - 12 * j)) ∨
    (old p i j ∧ ∃ q, p ≠ q ∧ old q (i + 1) j ∧
      Low (Y p q) (Y q p) (X p q) (X q p) (y - 12 * j) (x - 12 * i)) ∨
    (old p (i + 1) j ∧ ∃ q, p ≠ q ∧ old q i j ∧ High (y - 12 * j) (x - 12 * i))

section

variable {old : P → Int → Int → Prop} {X Y : P → P → Prop}

/-- What a cell of a new part can be, with all that is needed to compare two of them. -/
inductive Kind (old : P → Int → Int → Prop) (X Y : P → P → Prop) (p : P) (x y : Int) : Prop
  | point (i j : Int) : old p i j → x = 12 * i → y = 12 * j → Kind old X Y p x y
  | right (i j : Int) : old p i j → old p (i + 1) j → 12 * i < x → x < 12 * i + 12 → y = 12 * j →
      Kind old X Y p x y
  | up (i j : Int) : old p i j → old p i (j + 1) → 12 * j < y → y < 12 * j + 12 → x = 12 * i →
      Kind old X Y p x y
  | lowUp (i j : Int) (q : P) : p ≠ q → old p i j → old q i (j + 1) →
      Low (X p q) (X q p) (Y p q) (Y q p) (x - 12 * i) (y - 12 * j) → 12 * j < y → Kind old X Y p x y
  | highUp (i j : Int) (q : P) : p ≠ q → old p i (j + 1) → old q i j →
      High (x - 12 * i) (y - 12 * j) → y < 12 * j + 12 → Kind old X Y p x y
  | lowRight (i j : Int) (q : P) : p ≠ q → old p i j → old q (i + 1) j →
      Low (Y p q) (Y q p) (X p q) (X q p) (y - 12 * j) (x - 12 * i) → 12 * i < x → Kind old X Y p x y
  | highRight (i j : Int) (q : P) : p ≠ q → old p (i + 1) j → old q i j →
      High (y - 12 * j) (x - 12 * i) → x < 12 * i + 12 → Kind old X Y p x y

theorem kind {p : P} {x y z : Int} (h : new old X Y p x y z) : Kind old X Y p x y := by
  obtain ⟨_, i, j, h⟩ := h
  rcases h with ⟨h, e, f⟩ | ⟨h, k, a, b, e⟩ | ⟨h, k, a, b, e⟩ | ⟨h, q, ne, k, a⟩ |
    ⟨h, q, ne, k, a⟩ | ⟨h, q, ne, k, a⟩ | ⟨h, q, ne, k, a⟩
  · exact .point i j h e f
  · by_cases c : x = 12 * i
    · exact .point i j h c e
    · by_cases d : x = 12 * i + 12
      · exact .point (i + 1) j k (by omega) e
      · exact .right i j h k (by omega) (by omega) e
  · by_cases c : y = 12 * j
    · exact .point i j h e c
    · by_cases d : y = 12 * j + 12
      · exact .point i (j + 1) k e (by omega)
      · exact .up i j h k (by omega) (by omega) e
  · have b := low_box a
    by_cases c : y = 12 * j
    · exact .point i j h (by omega) c
    · exact .lowUp i j q ne h k a (by omega)
  · have b := high_box a
    by_cases c : y = 12 * j + 12
    · exact .point i (j + 1) h (by omega) (by omega)
    · exact .highUp i j q ne h k a (by omega)
  · have b := low_box a
    by_cases c : x = 12 * i
    · exact .point i j h c (by omega)
    · exact .lowRight i j q ne h k a (by omega)
  · have b := high_box a
    by_cases c : x = 12 * i + 12
    · exact .point (i + 1) j h (by omega) (by omega)
    · exact .highRight i j q ne h k a (by omega)

/-- Two cells of different new parts that are equal or neighbours lie in the same clasp. -/
theorem compare (one : ∀ p q i j, old p i j → old q i j → p = q) {p q : P} (ne : p ≠ q)
    {x y x' y' : Int} (near : (x' = x ∧ y' = y) ∨ (x' = x + 1 ∧ y' = y) ∨ (x' = x ∧ y' = y + 1))
    (h : Kind old X Y p x y) (k : Kind old X Y q x' y') :
    ∃ i j, (Low (X p q) (X q p) (Y p q) (Y q p) (x - 12 * i) (y - 12 * j) ∧
        High (x' - 12 * i) (y' - 12 * j)) ∨
      (High (x - 12 * i) (y - 12 * j) ∧
        Low (X q p) (X p q) (Y q p) (Y p q) (x' - 12 * i) (y' - 12 * j)) ∨
      (Low (Y p q) (Y q p) (X p q) (X q p) (y - 12 * j) (x - 12 * i) ∧
        High (y' - 12 * j) (x' - 12 * i)) ∨
      (High (y - 12 * j) (x - 12 * i) ∧
        Low (Y q p) (Y p q) (X q p) (X p q) (y' - 12 * j) (x' - 12 * i)) := by
  have same : ∀ {i j i' j'}, old p i j → old q i' j' → i = i' → j = j' → False := by
    rintro i j _ _ a b rfl rfl
    exact ne (one p q i j a b)
  sorry

end

end FlatContacts
