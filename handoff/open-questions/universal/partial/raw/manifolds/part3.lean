-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## The frames -/

theorem all_range {n : Nat} {f : Nat → Bool} (h : (List.range n).all f = true) {i : Nat} (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem sum_congr {A : Type} [Ops A] {n : Nat} {f g : Nat → A} (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n k =>
    show add (sum n f) (f n) = add (sum n g) (g n)
    rw [k fun i hi => h i (by omega), h n (by omega)]

/-- At the point x of the unit sphere of A^N the N-1 fields are tangent, orthonormal, and every
tangent vector v is a combination of them in exactly one way. -/
structure Frame {A : Type} [Ring A] (N : Nat) (x : Nat → A) : Prop where
  tangent : ∀ a, a < N-1 → dot N x (field N a x) = zero
  unit : ∀ a, a < N-1 → dot N (field N a x) (field N a x) = one
  orthogonal : ∀ a b, a < N-1 → b < N-1 → a ≠ b → dot N (field N a x) (field N b x) = zero
  spans : ∀ v : Nat → A, dot N x v = zero →
    ∃ c : Nat → A, (∀ k, k < N → v k = comb N c x k) ∧
      ∀ c' : Nat → A, (∀ k, k < N → v k = comb N c' x k) → ∀ a, a < N-1 → c' a = c a

section frame
variable {A : Type} [Ring A]

theorem frame_of {N : Nat} (h1 : tangent N = true) (h2 : normal N = true) (h3 : reads N = true)
    (h4 : spans N = true) (x : Nat → A) (hx : dot N x x = one) : Frame N x := by
  have f3 : ∀ (c : Nat → A) a, a < N-1 → dot N (field N a x) (comb N c x) = c a := by
    intro c a ha
    have k := value_eq (point x x c) (all_range h3 ha)
    rw [value_dot] at k
    simp only [value_field, value_comb, point_x, point_c] at k
    rw [k]
    show mul (value _ (C a)) (value _ (dot N X X)) = _
    rw [value_dot, point_x, hx, mul_one]
    exact congrFun (point_c x x c) a
  have f2 : ∀ a b, a < N-1 → b < N-1 → dot N (field N a x) (field N b x) =
      value (point x x x) (match Nat.beq a b with | true => dot N X X | false => zero) := by
    intro a b ha hb
    have k := value_eq (point x x x) (all_range (all_range h2 ha) hb)
    rw [value_dot] at k
    simp only [value_field, point_x] at k
    exact k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have k := value_eq (point x x x) (all_range h1 ha)
    rw [value_dot] at k
    simp only [value_field, point_x] at k
    exact k
  · intro a ha
    rw [f2 a a ha ha, Nat.beq_refl]
    show value _ (dot N X X) = one
    rw [value_dot, point_x, hx]
  · intro a b ha hb ne
    rw [f2 a b ha hb]
    have e : Nat.beq a b = false := by
      cases h : Nat.beq a b with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) ne
    rw [e]; rfl
  · intro v hv
    refine ⟨fun a => dot N (field N a x) v, ?_, ?_⟩
    · intro k hk
      have e := value_eq (point x v v) (all_range h4 hk)
      have l : value (point x v v) (mul (dot N X X) (Y k)) = v k := by
        show mul (value _ (dot N X X)) (value _ (Y k)) = _
        rw [value_dot, point_x, hx, one_mul]
        exact congrFun (point_y x v v) k
      rw [l] at e
      rw [e]
      show add (mul (value _ (dot N X Y)) (value _ (X k))) (value _ (comb N _ X k)) = _
      rw [value_dot, point_x, point_y, hv, zero_mul, zero_add, value_comb, point_x]
      simp only [value_dot, value_field, point_x, point_y]
    · intro c hc a ha
      rw [← f3 c a ha]
      exact sum_congr fun k hk => by rw [hc k hk]

/-- The three quaternion fields frame the three-sphere over every commutative ring. -/
theorem quaternion_frame (x : Nat → A) (hx : dot 4 x x = one) : Frame 4 x :=
  frame_of tangent4 normal4 reads4 spans4 x hx

/-- The seven octonion fields frame the seven-sphere over every commutative ring. -/
theorem octonion_frame (x : Nat → A) (hx : dot 8 x x = one) : Frame 8 x :=
  frame_of tangent8 normal8 reads8 spans8 x hx

/-- Quaternion multiplication multiplies lengths. -/
theorem quaternion_lengths (x y : Nat → A) :
    dot 4 (times' 4 x y) (times' 4 x y) = mul (dot 4 x x) (dot 4 y y) := by
  have k := value_eq (point x y x) lengths4
  rw [value_dot] at k
  simp only [value_times, point_x, point_y] at k
  rw [k]
  show mul (value _ (dot 4 X X)) (value _ (dot 4 Y Y)) = _
  rw [value_dot, value_dot, point_x, point_y]

/-- Octonion multiplication multiplies lengths. -/
theorem octonion_lengths (x y : Nat → A) :
    dot 8 (times' 8 x y) (times' 8 x y) = mul (dot 8 x x) (dot 8 y y) := by
  have k := value_eq (point x y x) lengths8
  rw [value_dot] at k
  simp only [value_times, point_x, point_y] at k
  rw [k]
  show mul (value _ (dot 8 X X)) (value _ (dot 8 Y Y)) = _
  rw [value_dot, value_dot, point_x, point_y]

end frame

/-- A point of the seven-sphere with integer coordinates, so the hypothesis can be met. -/
example : Frame (A := Int) 8 (basis 3) := octonion_frame _ rfl
