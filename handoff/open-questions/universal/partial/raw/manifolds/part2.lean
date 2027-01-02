-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## The frame identities -/

def X (i : Nat) : Poly := .var (3*i)
def Y (i : Nat) : Poly := .var (3*i+1)
def C (i : Nat) : Poly := .var (3*i+2)

/-- Values of the variables. -/
def point {A : Type} (x y c : Nat → A) (j : Nat) : A :=
  if j % 3 = 0 then x (j/3) else if j % 3 = 1 then y (j/3) else c (j/3)

theorem point_x {A : Type} [Ops A] (x y c : Nat → A) : (fun i => value (point x y c) (X i)) = x := by
  funext i
  show point x y c (3*i) = x i
  unfold point
  rw [if_pos (by omega), show 3*i/3 = i by omega]

theorem point_y {A : Type} [Ops A] (x y c : Nat → A) : (fun i => value (point x y c) (Y i)) = y := by
  funext i
  show point x y c (3*i+1) = y i
  unfold point
  rw [if_neg (by omega), if_pos (by omega), show (3*i+1)/3 = i by omega]

theorem point_c {A : Type} [Ops A] (x y c : Nat → A) : (fun i => value (point x y c) (C i)) = c := by
  funext i
  show point x y c (3*i+2) = c i
  unfold point
  rw [if_neg (by omega), if_neg (by omega), show (3*i+2)/3 = i by omega]

/-- Product of field `a` with the vector itself is zero. -/
def tangent (N : Nat) : Bool := (List.range (N-1)).all fun a => same (dot N X (field N a X)) zero

/-- The fields are orthogonal, and each has the length of x. -/
def normal (N : Nat) : Bool := (List.range (N-1)).all fun a => (List.range (N-1)).all fun b =>
  same (dot N (field N a X) (field N b X)) (match Nat.beq a b with | true => dot N X X | false => zero)

/-- A combination of the fields shows its coefficients. -/
def reads (N : Nat) : Bool := (List.range (N-1)).all fun a =>
  same (dot N (field N a X) (comb N C X)) (mul (C a) (dot N X X))

/-- x and the fields together span everything. -/
def spans (N : Nat) : Bool := (List.range N).all fun k =>
  same (mul (dot N X X) (Y k))
    (add (mul (dot N X Y) (X k)) (comb N (fun a => dot N (field N a X) Y) X k))

/-- Lengths multiply. -/
def lengths (N : Nat) : Bool :=
  same (dot N (times' N X Y) (times' N X Y)) (mul (dot N X X) (dot N Y Y))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tangent4 : tangent 4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normal4 : normal 4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reads4 : reads 4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spans4 : spans 4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengths4 : lengths 4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tangent8 : tangent 8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normal8 : normal 8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reads8 : reads 8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spans8 : spans 8 = true := by decide
