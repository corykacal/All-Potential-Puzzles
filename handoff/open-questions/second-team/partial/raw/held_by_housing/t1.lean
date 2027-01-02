-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
example (x : Int) : (x.natAbs : Int) ≤ 5 → x ≤ 5 := by omega
example (x : Int) (h: max x (-x) ≤ 5) : x ≤ 5 := by omega
example (a b c N : Int) (h : a*(b*200 + c) = N*N) : 200*(a*b) + a*c = N*N := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg] at *
  trace_state
  omega
example (a b c N : Int) (h : a*(200*b + c)*N - c*N*a= 7) : 200*(N*b*a) = 7 := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.neg_mul, Int.mul_neg] at *
  trace_state
  omega
