-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Explicit frames on the three-sphere and the seven-sphere, and two screws that generate all free
motions of n bodies. Used by research/universal/body_readings.md.

Part 1 works over every commutative ring `A`, so it holds for real numbers and also for rings of
functions. `mul` is quaternion multiplication for N = 4 and octonion multiplication for N = 8.
The fields are V_a(x) = x * e_(a+1). On the sphere x.x = 1 they are tangent and orthonormal, and every
tangent vector is a unique combination of them (`quaternion_frame`, `octonion_frame`).

Part 2 treats the Lie algebra of the group of free motions of n bodies with integer coordinates.
Two screws generate a nonzero multiple of every basis motion of every body (`two_screws`).
-/

namespace SphereFrames

/-! ## Commutative rings, without a library -/

/-- The operations of a ring, without laws. -/
class Ops (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  neg : A → A

/-- A commutative ring with one. -/
class Ring (A : Type) extends Ops A where
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  neg_add : ∀ a : A, add (neg a) a = zero
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : A, mul a b = mul b a
  one_mul : ∀ a : A, mul one a = a
  mul_add : ∀ a b c : A, mul a (add b c) = add (mul a b) (mul a c)

instance : Ring Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add

open Ops Ring

section laws
variable {A : Type} [Ring A]

theorem add_zero (a : A) : add a zero = a := by rw [add_comm, zero_add]
theorem add_neg (a : A) : add a (neg a) = zero := by rw [add_comm, neg_add]

theorem add_left_cancel {a b c : A} (h : add a b = add a c) : b = c := by
  have h' := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h'
  exact h'

theorem mul_zero (a : A) : mul a zero = zero := by
  apply add_left_cancel (a := mul a zero)
  rw [← mul_add, zero_add, add_zero]

theorem zero_mul (a : A) : mul zero a = zero := by rw [mul_comm, mul_zero]
theorem mul_one (a : A) : mul a one = a := by rw [mul_comm, one_mul]
theorem add_mul (a b c : A) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : A) : mul a (neg b) = neg (mul a b) := by
  apply add_left_cancel (a := mul a b)
  rw [← mul_add, add_neg, add_neg, mul_zero]

theorem neg_mul (a b : A) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : A) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_neg, neg_add]

theorem neg_plus (a b : A) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_neg, add_assoc a b, ← add_assoc b, add_comm b (neg a), add_assoc (neg a), add_neg,
    add_zero, add_neg]

theorem neg_zero : neg (zero : A) = zero := by
  apply add_left_cancel (a := (zero : A)); rw [add_neg, zero_add]

theorem swap (a b c : A) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_swap (a b c : A) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

end laws

/-! ## Deciding polynomial identities -/

/-- Polynomial expressions in numbered variables. -/
inductive Poly where
  | zero | one
  | var (i : Nat)
  | add (p q : Poly)
  | mul (p q : Poly)
  | neg (p : Poly)

instance : Ops Poly := ⟨.zero, .one, .add, .mul, .neg⟩

/-- The value of an expression. -/
def value {A : Type} [Ops A] (r : Nat → A) : Poly → A
  | .zero => Ops.zero
  | .one => Ops.one
  | .var i => r i
  | .add p q => Ops.add (value r p) (value r q)
  | .mul p q => Ops.mul (value r p) (value r q)
  | .neg p => Ops.neg (value r p)

/-- A monomial with a sign. `true` means minus. -/
abbrev Mono := Bool × List Nat

def insert (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: l => match Nat.ble i j with
    | true => i :: j :: l
    | false => j :: insert i l

def merge : List Nat → List Nat → List Nat
  | [], m => m
  | i :: l, m => insert i (merge l m)

def times (a b : Mono) : Mono := (a.1 != b.1, merge a.2 b.2)

/-- The signed monomials of an expression. -/
def expand : Poly → List Mono
  | .zero => []
  | .one => [(false, [])]
  | .var i => [(false, [i])]
  | .add p q => expand p ++ expand q
  | .mul p q => (expand p).bind fun a => (expand q).map (times a)
  | .neg p => (expand p).map fun a => (!a.1, a.2)

def equal : List Nat → List Nat → Bool
  | [], [] => true
  | i :: l, j :: m => match Nat.beq i j with
    | true => equal l m
    | false => false
  | _, _ => false

def equal' (a b : Mono) : Bool :=
  match a.1, b.1 with
  | true, true | false, false => equal a.2 b.2
  | _, _ => false

/-- Remove one copy of `a`, if there is one. -/
def strike (a : Mono) : List Mono → Option (List Mono)
  | [] => none
  | b :: l => match equal' a b with
    | true => some l
    | false => match strike a l with
      | none => none
      | some m => some (b :: m)

/-- Cancel opposite monomials against each other. -/
def cancel : List Mono → List Mono
  | [] => []
  | a :: l =>
    match strike (!a.1, a.2) (cancel l) with
    | some l' => l'
    | none => a :: cancel l

/-- A check that proves two expressions equal in every commutative ring. -/
def same (p q : Poly) : Bool := (cancel (expand (.add p (.neg q)))).isEmpty

section sound
variable {A : Type} [Ring A] (r : Nat → A)

def prod : List Nat → A
  | [] => one
  | i :: l => mul (r i) (prod l)

def term (a : Mono) : A := if a.1 then neg (prod r a.2) else prod r a.2

def total : List Mono → A
  | [] => zero
  | a :: l => add (term r a) (total l)

theorem prod_insert (i : Nat) (l : List Nat) : prod r (insert i l) = mul (r i) (prod r l) := by
  induction l with
  | nil => rfl
  | cons j l h =>
    unfold insert
    split
    · rfl
    · show mul (r j) (prod r (insert i l)) = _
      rw [h]; exact mul_swap _ _ _

theorem prod_merge (l m : List Nat) : prod r (merge l m) = mul (prod r l) (prod r m) := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons i l h =>
    show prod r (insert i (merge l m)) = _
    rw [prod_insert, h]; exact (mul_assoc _ _ _).symm

theorem term_times (a b : Mono) : term r (times a b) = mul (term r a) (term r b) := by
  obtain ⟨s, l⟩ := a
  obtain ⟨t, m⟩ := b
  cases s <;> cases t <;> simp [term, times, prod_merge, neg_mul, mul_neg, neg_neg]

theorem term_flip (a : Mono) : term r (!a.1, a.2) = neg (term r a) := by
  obtain ⟨s, l⟩ := a
  cases s <;> simp [term, neg_neg]

theorem total_append (l m : List Mono) : total r (l ++ m) = add (total r l) (total r m) := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons a l h =>
    show add _ (total r (l ++ m)) = _
    rw [h]; exact (add_assoc _ _ _).symm

theorem total_map (a : Mono) (l : List Mono) :
    total r (l.map (times a)) = mul (term r a) (total r l) := by
  induction l with
  | nil => exact (mul_zero _).symm
  | cons b l h =>
    show add (term r (times a b)) (total r (l.map (times a))) = _
    rw [h, term_times]; exact (mul_add _ _ _).symm

theorem total_bind (l m : List Mono) :
    total r (l.bind fun a => m.map (times a)) = mul (total r l) (total r m) := by
  induction l with
  | nil => exact (zero_mul _).symm
  | cons a l h =>
    rw [List.bind_cons, total_append, h, total_map]; exact (add_mul _ _ _).symm

theorem total_flip (l : List Mono) :
    total r (l.map fun a => (!a.1, a.2)) = neg (total r l) := by
  induction l with
  | nil => exact neg_zero.symm
  | cons a l h =>
    show add (term r (!a.1, a.2)) (total r (l.map _)) = _
    rw [h, term_flip]; exact (neg_plus _ _).symm

theorem total_expand (p : Poly) : total r (expand p) = value r p := by
  induction p with
  | zero => rfl
  | one => exact add_zero _
  | var i => show add (mul (r i) one) zero = r i; rw [add_zero, mul_one]
  | add p q h k => show total r (expand p ++ expand q) = _; rw [total_append, h, k]; rfl
  | mul p q h k => show total r ((expand p).bind _) = _; rw [total_bind, h, k]; rfl
  | neg p h => show total r ((expand p).map _) = _; rw [total_flip, h]; rfl

theorem equal_eq {l m : List Nat} (h : equal l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons j m => cases h
  | cons i l k => cases m with
    | nil => cases h
    | cons j m =>
      unfold equal at h
      split at h
      · next e => rw [Nat.eq_of_beq_eq_true e, k h]
      · cases h

theorem equal'_eq {a b : Mono} (h : equal' a b = true) : a = b := by
  obtain ⟨s, l⟩ := a
  obtain ⟨t, m⟩ := b
  cases s <;> cases t
  · have e : l = m := equal_eq h
    rw [e]
  · cases h
  · cases h
  · have e : l = m := equal_eq h
    rw [e]

theorem strike_total {a : Mono} {l m : List Mono} (h : strike a l = some m) :
    total r l = add (term r a) (total r m) := by
  induction l generalizing m with
  | nil => cases h
  | cons b l k =>
    unfold strike at h
    split at h
    · next e => cases h; rw [equal'_eq e]; rfl
    · split at h
      · cases h
      · next m' h' =>
        cases h
        show add _ (total r l) = add _ (add _ (total r m'))
        rw [k h']; exact swap _ _ _

theorem total_cancel (l : List Mono) : total r (cancel l) = total r l := by
  induction l with
  | nil => rfl
  | cons a l h =>
    unfold cancel
    split
    · next l' e =>
      have k := strike_total r e
      show _ = add _ (total r l)
      rw [← h, k, ← add_assoc, term_flip, add_neg, zero_add]
    · show add _ (total r (cancel l)) = _
      rw [h]; rfl

/-- The check is sound. -/
theorem value_eq {p q : Poly} (h : same p q = true) : value r p = value r q := by
  have e : cancel (expand (.add p (.neg q))) = [] := List.isEmpty_iff.mp h
  have k := total_cancel r (expand (.add p (.neg q)))
  rw [e, total_expand] at k
  have k' : add (neg (value r q)) (value r p) = add (neg (value r q)) (value r q) := by
    rw [neg_add, add_comm]; exact k.symm
  exact add_left_cancel k'

end sound

/-! ## Quaternions and octonions -/

/-- Add up the first `n` values. -/
def sum {A : Type} [Ops A] : (n : Nat) → (Nat → A) → A
  | 0, _ => zero
  | n+1, f => add (sum n f) (f n)

/-- The signs of the products of two basis octonions, `true` for minus. In the Cayley-Dickson basis
e_i * e_j is plus or minus e_(i xor j). The upper left corner of size four is the table of the
quaternions 1, i, j, k. -/
def minus (i j : Nat) : Bool :=
  let rows : List (List Nat) :=
    [[0,0,0,0,0,0,0,0],
     [0,1,0,1,0,1,1,0],
     [0,1,1,0,0,0,1,1],
     [0,0,1,1,0,1,0,1],
     [0,1,1,1,1,0,0,0],
     [0,0,1,0,1,1,1,0],
     [0,0,0,1,1,0,1,1],
     [0,1,0,0,1,1,0,1]]
  (rows.getD i []).getD j 0 == 1

def signed {A : Type} [Ops A] (s : Bool) (a : A) : A := if s then neg a else a

/-- The product of x and y in the algebra of dimension `N`, for N = 1, 2, 4, 8. The coefficient of
e_k collects the products x_i y_j with i xor j = k. -/
def times' {A : Type} [Ops A] (N : Nat) (x y : Nat → A) (k : Nat) : A :=
  sum N fun i => signed (minus i (i ^^^ k)) (mul (x i) (y (i ^^^ k)))

def basis {A : Type} [Ops A] (a : Nat) (k : Nat) : A := if k = a then one else zero

def dot {A : Type} [Ops A] (N : Nat) (x y : Nat → A) : A := sum N fun i => mul (x i) (y i)

/-- The field number `a`, which is x times e_(a+1). -/
def field {A : Type} [Ops A] (N : Nat) (a : Nat) (x : Nat → A) : Nat → A :=
  times' N x (basis (a+1))

/-- The combination of the N-1 fields with coefficients `c`. -/
def comb {A : Type} [Ops A] (N : Nat) (c : Nat → A) (x : Nat → A) (k : Nat) : A :=
  sum (N-1) fun a => mul (c a) (field N a x k)

section transport
variable {A : Type} [Ring A] (r : Nat → A)

theorem value_sum (n : Nat) (f : Nat → Poly) : value r (sum n f) = sum n fun i => value r (f i) := by
  induction n with
  | zero => rfl
  | succ n h => show Ops.add (value r (sum n f)) _ = _; rw [h]; rfl

theorem value_signed (s : Bool) (p : Poly) : value r (signed s p) = signed s (value r p) := by
  cases s <;> rfl

theorem value_basis (a k : Nat) : value r (basis a k) = basis a k := by
  unfold basis; split <;> rfl

theorem value_times (N : Nat) (x y : Nat → Poly) (k : Nat) :
    value r (times' N x y k) = times' N (fun i => value r (x i)) (fun i => value r (y i)) k := by
  unfold times'; rw [value_sum]; congr; funext i; rw [value_signed]; rfl

theorem value_dot (N : Nat) (x y : Nat → Poly) :
    value r (dot N x y) = dot N (fun i => value r (x i)) (fun i => value r (y i)) := by
  unfold dot; rw [value_sum]; rfl

theorem value_field (N a : Nat) (x : Nat → Poly) (k : Nat) :
    value r (field N a x k) = field N a (fun i => value r (x i)) k := by
  unfold field; rw [value_times]; congr; funext i; exact value_basis r _ _

theorem value_comb (N : Nat) (c x : Nat → Poly) (k : Nat) :
    value r (comb N c x k) = comb N (fun i => value r (c i)) (fun i => value r (x i)) k := by
  unfold comb; rw [value_sum]; congr; funext i
  show Ops.mul _ (value r (field N i x k)) = _
  rw [value_field]

end transport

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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengths8 : lengths 8 = true := by decide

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

/-! ## Two screws generate the free motions of n bodies

A screw is an infinitesimal motion of one body, with turning part w and sliding part v. It stands for
the 4 by 4 matrix with upper left block the cross product with w and last column v. -/

@[ext] structure Screw where
  w1 : Int
  w2 : Int
  w3 : Int
  v1 : Int
  v2 : Int
  v3 : Int
deriving DecidableEq

namespace Screw

def plus (a b : Screw) : Screw :=
  ⟨a.w1+b.w1, a.w2+b.w2, a.w3+b.w3, a.v1+b.v1, a.v2+b.v2, a.v3+b.v3⟩

def scale (m : Int) (a : Screw) : Screw := ⟨m*a.w1, m*a.w2, m*a.w3, m*a.v1, m*a.v2, m*a.v3⟩

/-- The Lie bracket: w x w' and w x v' + v x w'. -/
def bracket (a b : Screw) : Screw :=
  ⟨a.w2*b.w3-a.w3*b.w2, a.w3*b.w1-a.w1*b.w3, a.w1*b.w2-a.w2*b.w1,
   (a.w2*b.v3-a.w3*b.v2)+(a.v2*b.w3-a.v3*b.w2),
   (a.w3*b.v1-a.w1*b.v3)+(a.v3*b.w1-a.v1*b.w3),
   (a.w1*b.v2-a.w2*b.v1)+(a.v1*b.w2-a.v2*b.w1)⟩

/-- The matrix of a screw, by rows. -/
def matrix (a : Screw) : Nat → Nat → Int
  | 0, 1 => -a.w3 | 0, 2 => a.w2 | 0, 3 => a.v1
  | 1, 0 => a.w3 | 1, 2 => -a.w1 | 1, 3 => a.v2
  | 2, 0 => -a.w2 | 2, 1 => a.w1 | 2, 3 => a.v3
  | _, _ => 0

def product (p q : Nat → Nat → Int) (i j : Nat) : Int :=
  p i 0 * q 0 j + p i 1 * q 1 j + p i 2 * q 2 j + p i 3 * q 3 j

/-- The bracket is the commutator of matrices, so it is the Lie bracket of the motion group. -/
theorem bracket_matrix (a b : Screw) (i j : Nat) (hi : i < 4) (hj : j < 4) :
    matrix (bracket a b) i j = product a.matrix b.matrix i j - product b.matrix a.matrix i j := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;>
    simp [matrix, product, bracket, Int.mul_comm] <;> omega

theorem bracket_scale (m q : Int) (a b : Screw) :
    bracket (scale m a) (scale q b) = scale (m*q) (bracket a b) := by
  have e : ∀ s t : Int, m*s*(q*t) = m*q*(s*t) := fun s t => by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm s q t]
  ext <;> simp only [bracket, scale, e, Int.mul_add, Int.mul_sub]

end Screw
open Screw

/-- A motion of n bodies gives a screw to each body. -/
abbrev Motion (n : Nat) := Fin n → Screw

/-- Everything that two motions x and y generate by sums, integer multiples and brackets. -/
inductive Made {n : Nat} (x y : Motion n) : Motion n → Prop
  | first : Made x y x
  | second : Made x y y
  | plus {a b} : Made x y a → Made x y b → Made x y fun k => (a k).plus (b k)
  | scale (m : Int) {a} : Made x y a → Made x y fun k => (a k).scale m
  | bracket {a b} : Made x y a → Made x y b → Made x y fun k => (a k).bracket (b k)

/-- Body i moves by a, every other body rests. -/
def alone {n : Nat} (i : Fin n) (a : Screw) : Motion n := fun k => if k = i then a else ⟨0,0,0,0,0,0⟩

/-- Body number k turns about the first axis at speed k+1. -/
def turns (n : Nat) : Motion n := fun k => ⟨k.val+1,0,0,0,0,0⟩

/-- Every body turns about the second axis and slides along it at the same speed. -/
def drills (n : Nat) : Motion n := fun _ => ⟨0,1,0,0,1,0⟩

section two
variable {n : Nat}

/-- Some nonzero multiple of the motion a of body i alone is generated. -/
def Has (i : Fin n) (a : Screw) : Prop :=
  ∃ m : Int, m ≠ 0 ∧ Made (turns n) (drills n) (alone i (a.scale m))

theorem Has.bracket {i : Fin n} {a b : Screw} (ha : Has i a) (hb : Has i b) : Has i (a.bracket b) := by
  obtain ⟨m, hm, ha⟩ := ha
  obtain ⟨q, hq, hb⟩ := hb
  refine ⟨m*q, Int.mul_ne_zero hm hq, ?_⟩
  have h := Made.bracket ha hb
  have e : (fun k => (alone i (a.scale m) k).bracket (alone i (b.scale q) k)) =
      alone i ((a.bracket b).scale (m*q)) := by
    funext k
    unfold alone
    by_cases h : k = i
    · simp only [if_pos h]; exact bracket_scale m q a b
    · simp only [if_neg h]; rfl
  rw [e] at h; exact h

theorem Has.sum {i : Fin n} {a b : Screw} (s t : Int) (ha : Has i a) (hb : Has i b) :
    Has i ((a.scale s).plus (b.scale t)) := by
  obtain ⟨m, hm, ha⟩ := ha
  obtain ⟨q, hq, hb⟩ := hb
  refine ⟨m*q, Int.mul_ne_zero hm hq, ?_⟩
  have h := Made.plus (Made.scale (q*s) ha) (Made.scale (m*t) hb)
  have e : (fun k => ((alone i (a.scale m) k).scale (q*s)).plus ((alone i (b.scale q) k).scale (m*t))) =
      alone i (((a.scale s).plus (b.scale t)).scale (m*q)) := by
    funext k
    unfold alone
    by_cases h : k = i
    · simp only [if_pos h]
      ext <;> simp only [Screw.plus, Screw.scale, Int.mul_add] <;>
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    · simp only [if_neg h]; ext <;> simp [Screw.plus, Screw.scale]
  rw [e] at h; exact h

theorem Has.divide {i : Fin n} {a : Screw} (s : Int) (hs : s ≠ 0) (h : Has i (a.scale s)) : Has i a := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m*s, Int.mul_ne_zero hm hs, ?_⟩
  have e : (a.scale s).scale m = a.scale (m*s) := by
    ext <;> simp only [Screw.scale, Int.mul_assoc]
  rw [e] at h; exact h

theorem Has.turn {i : Fin n} {a : Screw} (h : Has i a) : Has i (Screw.bracket ⟨1,0,0,0,0,0⟩ a) := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨((i.val:Int)+1)*m, Int.mul_ne_zero (by omega) hm, ?_⟩
  have h := Made.bracket Made.first h
  have e : (fun k => (turns n k).bracket (alone i (a.scale m) k)) =
      alone i ((Screw.bracket ⟨1,0,0,0,0,0⟩ a).scale (((i.val:Int)+1)*m)) := by
    funext k
    unfold alone
    by_cases h : k = i
    · subst h
      simp only [if_pos]
      rw [← bracket_scale]
      congr 1
      ext <;> simp [turns, Screw.scale]
    · simp only [if_neg h]; ext <;> simp [turns, Screw.bracket]
  rw [e] at h; exact h

theorem Has.as {i : Fin n} {a b : Screw} (h : Has i a) (e : a = b) : Has i b := e ▸ h

/-- The product of (j+1)^2 - (k+1)^2 over the numbers j in a list. -/
def gap : List Nat → Nat → Int
  | [], _ => 1
  | j :: l, k => (((j:Int)+1)*((j:Int)+1) - ((k:Int)+1)*((k:Int)+1)) * gap l k

theorem gap_zero {l : List Nat} {k : Nat} (h : k ∈ l) : gap l k = 0 := by
  induction l with
  | nil => cases h
  | cons j l r =>
    unfold gap
    cases h with
    | head => rw [Int.sub_self, Int.zero_mul]
    | tail _ h => rw [r h, Int.mul_zero]

theorem gap_ne {l : List Nat} {k : Nat} (h : k ∉ l) : gap l k ≠ 0 := by
  induction l with
  | nil => exact (by decide : (1:Int) ≠ 0)
  | cons j l r =>
    unfold gap
    refine Int.mul_ne_zero ?_ (r fun h' => h (List.mem_cons_of_mem _ h'))
    intro e
    have ne : j ≠ k := fun e => h (e ▸ List.mem_cons_self _ _)
    have q : ((j:Int)+1)*((j:Int)+1) = ((k:Int)+1)*((k:Int)+1) := by omega
    have q' : (j+1)*(j+1) = (k+1)*(k+1) := by exact_mod_cast q
    rcases Nat.lt_or_gt_of_ne ne with o | o
    · have := Nat.mul_lt_mul_of_lt_of_lt (show j+1 < k+1 by omega) (show j+1 < k+1 by omega)
      omega
    · have := Nat.mul_lt_mul_of_lt_of_lt (show k+1 < j+1 by omega) (show k+1 < j+1 by omega)
      omega

/-- Bracketing twice with the turns multiplies body k by -(k+1)^2, so bodies can be separated. -/
theorem separate (l : List Nat) :
    Made (turns n) (drills n) fun k => (drills n k).scale (gap l k.val) := by
  induction l with
  | nil =>
    have h : Made (turns n) (drills n) (drills n) := Made.second
    have e : (fun k : Fin n => (drills n k).scale (gap [] k.val)) = drills n := by
      funext k; ext <;> simp [drills, gap, Screw.scale]
    rw [e]; exact h
  | cons j l h =>
    have k2 := Made.bracket Made.first (Made.bracket Made.first h)
    have s := Made.plus (Made.scale (((j:Int)+1)*((j:Int)+1)) h) k2
    have e : (fun k : Fin n => (drills n k).scale (gap (j :: l) k.val)) = fun k =>
        (((drills n k).scale (gap l k.val)).scale (((j:Int)+1)*((j:Int)+1))).plus
          ((turns n k).bracket ((turns n k).bracket ((drills n k).scale (gap l k.val)))) := by
      funext k
      ext <;> simp [drills, turns, gap, Screw.scale, Screw.plus, Screw.bracket, Int.sub_mul,
        Int.mul_assoc, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.neg_add]
    rw [e]; exact s

theorem has_drill (i : Fin n) : Has i ⟨0,1,0,0,1,0⟩ := by
  let l := (List.range n).filter (· ≠ i.val)
  have hi : i.val ∉ l := by simp [l]
  refine ⟨gap l i.val, gap_ne hi, ?_⟩
  have h := separate (n := n) l
  have e : (fun k : Fin n => (drills n k).scale (gap l k.val)) =
      alone i (scale (gap l i.val) ⟨0,1,0,0,1,0⟩) := by
    funext k
    unfold alone
    by_cases h : k = i
    · rw [if_pos h, h]; rfl
    · rw [if_neg h]
      have : k.val ∈ l := by
        simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨k.isLt, fun e => h (Fin.ext e)⟩
      rw [gap_zero this]
      ext <;> simp [drills, Screw.scale]
  rw [e] at h; exact h

/-- The two motions `turns` and `drills` generate a nonzero multiple of each of the six basis motions
of each of the n bodies. So no proper subalgebra of the Lie algebra of free motions contains both. -/
theorem two_screws (i : Fin n) :
    Has i ⟨1,0,0,0,0,0⟩ ∧ Has i ⟨0,1,0,0,0,0⟩ ∧ Has i ⟨0,0,1,0,0,0⟩ ∧
    Has i ⟨0,0,0,1,0,0⟩ ∧ Has i ⟨0,0,0,0,1,0⟩ ∧ Has i ⟨0,0,0,0,0,1⟩ := by
  have s2 := has_drill i
  have s3 : Has i ⟨0,0,1,0,0,1⟩ := s2.turn
  have s1 : Has i ⟨1,0,0,2,0,0⟩ := s2.bracket s3
  have u3 : Has i ⟨0,0,1,0,0,3⟩ := s1.bracket s2
  have t3 : Has i ⟨0,0,0,0,0,1⟩ := Has.divide 2 (by decide) ((u3.sum 1 (-1) s3).as (by decide))
  have t2 : Has i ⟨0,0,0,0,1,0⟩ := Has.divide (-1) (by decide) (t3.turn.as (by decide))
  have t1 : Has i ⟨0,0,0,1,0,0⟩ := s2.bracket t3
  exact ⟨(s1.sum 1 (-2) t1).as (by decide), (s2.sum 1 (-1) t2).as (by decide),
    (s3.sum 1 (-1) t3).as (by decide), t1, t2, t3⟩

end two
end SphereFrames

#print axioms SphereFrames.quaternion_frame
#print axioms SphereFrames.octonion_frame
#print axioms SphereFrames.octonion_lengths
#print axioms SphereFrames.two_screws
#print axioms SphereFrames.Screw.bracket_matrix
