-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Counting core for the growth of the pose dimension

One step of the gluing in `research/universal/departure_criterion.md`, Section 4,
turns a slice of dimension `n` into a slice of dimension `n + k + 1`, where `k`
is the dimension of the sphere that the step adds. This file only solves that
recursion for the values of `k` discussed in
`research/universal/departure_growth.md`. It says nothing about manifolds,
paths or devices.
-/

namespace DepartureGrowth

/-- Slice dimension after `j` steps. Step number `i` adds a sphere of dimension
`k i n` when the current slice has dimension `n`. -/
def slice (k : Nat → Nat → Nat) (n0 : Nat) : Nat → Nat
  | 0 => n0
  | j + 1 => slice k n0 j + k j (slice k n0 j) + 1

/-- Spheres of dimension `4n + 1` give base five. -/
theorem base_five (n0 j : Nat) :
    2 * slice (fun _ n => 4 * n + 1) n0 j + 1 = 5 ^ j * (2 * n0 + 1) := by
  induction j with
  | zero => simp [slice]
  | succ j ih =>
    have h : 5 ^ (j + 1) * (2 * n0 + 1) = 5 * (5 ^ j * (2 * n0 + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (5 ^ j) 5, Nat.mul_assoc]
    rw [h, ← ih]
    simp only [slice]
    omega

/-- Spheres of dimension `2n` give base three. -/
theorem base_three (n0 j : Nat) :
    2 * slice (fun _ n => 2 * n) n0 j + 1 = 3 ^ j * (2 * n0 + 1) := by
  induction j with
  | zero => simp [slice]
  | succ j ih =>
    have h : 3 ^ (j + 1) * (2 * n0 + 1) = 3 * (3 ^ j * (2 * n0 + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ j) 3, Nat.mul_assoc]
    rw [h, ← ih]
    simp only [slice]
    omega

/-- If every added sphere has at least the dimension of the slice, the slice
dimension plus one at least doubles at every step. -/
theorem doubling_floor (k : Nat → Nat → Nat) (hk : ∀ i n, n ≤ k i n) (n0 j : Nat) :
    2 ^ j * (n0 + 1) ≤ slice k n0 j + 1 := by
  induction j with
  | zero => simp [slice]
  | succ j ih =>
    have h : 2 ^ (j + 1) * (n0 + 1) = 2 * (2 ^ j * (n0 + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    have hs := hk j (slice k n0 j)
    rw [h]
    simp only [slice]
    omega

/-- If the added spheres have dimension at most `b`, whatever the slice is, the
growth is linear in the number of steps. -/
theorem bounded_step (k : Nat → Nat → Nat) (b : Nat) (hk : ∀ i n, k i n ≤ b)
    (n0 j : Nat) : slice k n0 j ≤ n0 + j * (b + 1) := by
  induction j with
  | zero => simp [slice]
  | succ j ih =>
    have hs := hk j (slice k n0 j)
    have h : (j + 1) * (b + 1) = j * (b + 1) + (b + 1) := Nat.succ_mul j (b + 1)
    rw [h]
    simp only [slice]
    omega

/-- The full recursion for a complex of dimension `d = m + 2`: start at four and
take `m` steps. With spheres of dimension `2n` the result is `(3 ^ d - 1) / 2`. -/
theorem full_three (m : Nat) :
    2 * slice (fun _ n => 2 * n) 4 m + 1 = 3 ^ (m + 2) := by
  rw [base_three, Nat.pow_add]

/-- The floor of the scheme for `d = m + 2` is `5 * 2 ^ (d - 2) - 1`. -/
theorem full_floor (k : Nat → Nat → Nat) (hk : ∀ i n, n ≤ k i n) (m : Nat) :
    5 * 2 ^ m ≤ slice k 4 m + 1 := by
  have h := doubling_floor k hk 4 m
  omega

/-- Spheres of dimension `n + 2` give base two. -/
theorem base_two (n0 j : Nat) :
    slice (fun _ n => n + 2) n0 j + 3 = 2 ^ j * (n0 + 3) := by
  induction j with
  | zero => simp [slice]
  | succ j ih =>
    have h : 2 ^ (j + 1) * (n0 + 3) = 2 * (2 ^ j * (n0 + 3)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    rw [h, ← ih]
    simp only [slice]
    omega

/-- If step `i`, at faces of codimension `i + 3`, adds a sphere of dimension at
least `i + 2`, then the source for `d = m + 2` has dimension at least
`(d * d + d + 2) / 2`. Here `m * m + 5 * m + 8 = d * d + d + 2`. -/
theorem keep_floor (k : Nat → Nat → Nat) (hk : ∀ i n, i + 2 ≤ k i n) (m : Nat) :
    m * m + 5 * m + 8 ≤ 2 * slice k 4 m := by
  induction m with
  | zero => simp [slice]
  | succ m ih =>
    have hs := hk m (slice k 4 m)
    have h : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ]; omega
    rw [h]
    simp only [slice]
    omega

end DepartureGrowth
#print axioms DepartureGrowth.base_five
#print axioms DepartureGrowth.base_three
#print axioms DepartureGrowth.base_two
#print axioms DepartureGrowth.doubling_floor
#print axioms DepartureGrowth.bounded_step
#print axioms DepartureGrowth.full_three
#print axioms DepartureGrowth.full_floor
#print axioms DepartureGrowth.keep_floor
