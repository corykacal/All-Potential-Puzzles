-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Two arithmetic steps of research/universal/departure_dimension.md.

`flat_saddle`: three integers with sum zero, not all zero, make the determinant
`(x+z)(y+z) - z^2` negative. In the note x, y, z are the three terms of a wave on
a torus at a critical point of value zero, so that point is a saddle. The
statement is homogeneous, so it also covers rational numbers.

`source_closed`: the recursion for the dimension of the source depends only on the
number of steps and has the closed form `2 D + 1 = 9 * 5 ^ steps`.
-/

namespace DepartureSize

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem sq_pos {a : Int} (h : a ≠ 0) : 0 < a * a := by
  have h0 := sq_nonneg a
  have h1 : a * a ≠ 0 := Int.mul_ne_zero h h
  omega

theorem det_identity (x y z : Int) (h : x + y + z = 0) :
    2 * ((x + z) * (y + z) - z * z) = -(x * x + y * y + z * z) := by
  have hx : x + z = -y := by omega
  have hy : y + z = -x := by omega
  have hz : z = -(x + y) := by omega
  have e : z * z = x * x + 2 * (x * y) + y * y := by
    rw [hz, Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
    omega
  rw [hx, hy, Int.neg_mul_neg, Int.mul_comm y x]
  omega

/-- A critical point of value zero is a nondegenerate saddle unless all three terms vanish. -/
theorem flat_saddle (x y z : Int) (h : x + y + z = 0) (h0 : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    (x + z) * (y + z) - z * z < 0 := by
  have e := det_identity x y z h
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  have : 0 < x * x + y * y + z * z := by
    by_cases ax : x = 0
    · by_cases ay : y = 0
      · exact absurd ⟨ax, ay, by omega⟩ h0
      · have := sq_pos ay; omega
    · have := sq_pos ax; omega
  omega

/-- Dimension of the slice after `m` steps. One step adds a sphere of dimension `4 n + 1`
to a slice of dimension `n` and one direction of the base. -/
def slice : Nat → Nat
  | 0 => 4
  | m + 1 => slice m + (4 * slice m + 1) + 1

theorem source_closed (m : Nat) : 2 * slice m + 1 = 9 * 5 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : slice (m + 1) = slice m + (4 * slice m + 1) + 1 := rfl
    rw [e, Nat.pow_succ]
    omega

/-- Dimension of the source when the faces of dimension `i - 1` and more are done. -/
def source (d : Nat) : Nat → Nat
  | 0 => d + 2
  | m + 1 => source d m + (4 * slice m + 1)

/-- After `m` steps in dimension `d = m + r` the slice is the source minus the `r - 2`
directions of the base still present. At `r = 2` they agree. -/
theorem source_slice (d m : Nat) (h : m + 2 ≤ d) : source d m + m + 2 = slice m + d := by
  induction m with
  | zero => show d + 2 + 0 + 2 = 4 + d; omega
  | succ m ih =>
    have e : slice (m + 1) = slice m + (4 * slice m + 1) + 1 := rfl
    have e' : source d (m + 1) = source d m + (4 * slice m + 1) := rfl
    have := ih (by omega)
    omega

/-- The final source of a complex of dimension `m + 2` has dimension `(9 * 5 ^ m - 1) / 2`. -/
theorem source_size (m : Nat) : 2 * source (m + 2) m + 1 = 9 * 5 ^ m := by
  have a := source_slice (m + 2) m (Nat.le_refl _)
  have b := source_closed m
  omega

end DepartureSize
#print axioms DepartureSize.source_size
#print axioms DepartureSize.flat_saddle
