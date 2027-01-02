-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
example (x y : Int) (A : Nat) (h : (x-y).natAbs < A) : x - y < A := by omega
example (x y : Int) (A : Nat) (h : x - y < A) (h' : y - x < A) : (x-y).natAbs < A := by omega
example (x q N : Int) (A : Nat) (h : (x-q*N).natAbs < A) (h' : q * N = 3) : x < 3 + A := by omega
example (x q : Int) (N A : Nat) (h : (x-q*N).natAbs < A) (h' : q * N = 3) : x < 3 + A := by omega
example (x q r : Int) (N : Nat) (h : x = (q + r) * N) (h' : q * N = 3) (h'' : r * N = 4) : x = 7 := by rw [Int.add_mul] at h; omega
example (a b : Int) (h : a % 6 = b) : b < 6 := by omega
def step (up : Bool) : Int := if up then 1 else -1
example (up : Bool) (x : Int) : (x + step up - x).natAbs ≤ 1 := by unfold step; split <;> omega
#check @Int.lt_of_mul_lt_mul_right
#check @Int.le_of_mul_le_mul_right
#check @Int.le_ediv_iff_mul_le
#check @Int.ediv_lt_iff_lt_mul
#check @List.length_erase_of_mem
#check @List.mem_erase_of_ne
#check @List.mem_filterMap
#check @Int.mul_le_mul_of_nonneg_right
#check @List.mem_map
#check @List.length_map
#check @List.length_range
#check @Int.emod_eq_of_lt
#check @Int.add_mul_emod_self
