/-!
Requires ThreePass.lean. One pair of controls X, Y in a finite group returns every element of the
product of two quaternion groups of order eight. The element at length t is X^t Y^t (XY)^(-t).
The host consists of pairs of invertible two by two matrices, the first modulo 23, the second
modulo 53. The 64 readouts are evaluated by a fast power that is proved equal to the repeated product.
-/
namespace TwoQuaternions
open ThreePass ThreePass.Group

/-- The group element returned at length t. -/
def readout {G : Type} [Group G] (x y : G) (t : Nat) : G :=
  power x t * power y t * power (inv (x*y)) t

/-! ### Matrices modulo p, in row order -/

abbrev Mat := Nat × Nat × Nat × Nat

def mul (p : Nat) (a b : Mat) : Mat :=
  ((a.1*b.1 + a.2.1*b.2.2.1) % p, (a.1*b.2.1 + a.2.1*b.2.2.2) % p,
   (a.2.2.1*b.1 + a.2.2.2*b.2.2.1) % p, (a.2.2.1*b.2.1 + a.2.2.2*b.2.2.2) % p)

def one (p : Nat) : Mat := (1 % p, 0, 0, 1 % p)

theorem entry_left (p x y c d : Nat) : (x % p * c + y % p * d) % p = (x*c + y*d) % p := by
  simp [Nat.add_mod, Nat.mul_mod]

theorem entry_right (p x y c d : Nat) : (c * (x % p) + d * (y % p)) % p = (c*x + d*y) % p := by
  simp [Nat.add_mod, Nat.mul_mod]

theorem rearrange (a b c d e f g h : Nat) :
    (a*b + c*d)*e + (a*f + c*g)*h = a*(b*e + f*h) + c*(d*e + g*h) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm]

theorem mul_assoc (p : Nat) (a b c : Mat) : mul p (mul p a b) c = mul p a (mul p b c) := by
  simp only [mul, entry_left, entry_right, rearrange]

theorem one_mul_one (p : Nat) : mul p (one p) (one p) = one p := by
  simp [mul, one, ← Nat.mul_mod]

/-! ### The finite host group -/

/-- An invertible reduced matrix together with its inverse. -/
structure Host (p : Nat) where
  val : Mat
  back : Mat
  front_back : mul p val back = one p
  back_front : mul p back val = one p
  val_left : mul p (one p) val = val
  val_right : mul p val (one p) = val
  back_left : mul p (one p) back = back
  back_right : mul p back (one p) = back

theorem Host.ext {p : Nat} {x y : Host p} (h : x.val = y.val) : x = y := by
  have b : x.back = y.back := by
    rw [← x.back_right, ← y.front_back, ← h, ← mul_assoc, x.back_front, y.back_left]
  cases x; cases y; cases h; cases b; rfl

/-- Entries are remainders, so there are finitely many elements. -/
theorem Host.bounded {p : Nat} (hp : 0 < p) (x : Host p) :
    x.val.1 < p ∧ x.val.2.1 < p ∧ x.val.2.2.1 < p ∧ x.val.2.2.2 < p := by
  rw [← x.val_right]
  exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

def Host.times {p : Nat} (x y : Host p) : Host p where
  val := mul p x.val y.val
  back := mul p y.back x.back
  front_back := by
    rw [mul_assoc, ← mul_assoc p y.val, y.front_back, x.back_left, x.front_back]
  back_front := by
    rw [mul_assoc, ← mul_assoc p x.back, x.back_front, y.val_left, y.back_front]
  val_left := by rw [← mul_assoc, x.val_left]
  val_right := by rw [mul_assoc, y.val_right]
  back_left := by rw [← mul_assoc, y.back_left]
  back_right := by rw [mul_assoc, x.back_right]

instance (p : Nat) : Group (Host p) where
  mul := Host.times
  ofNat := ⟨one p, one p, one_mul_one p, one_mul_one p, one_mul_one p, one_mul_one p,
    one_mul_one p, one_mul_one p⟩
  inv x := ⟨x.back, x.val, x.back_front, x.front_back, x.back_left, x.back_right,
    x.val_left, x.val_right⟩
  assoc x y z := Host.ext (mul_assoc p x.val y.val z.val)
  left x := Host.ext x.val_left
  right x := Host.ext x.val_right
  linv x := Host.ext x.back_front
  rinv x := Host.ext x.front_back

instance pair {G H : Type} [Group G] [Group H] : Group (G × H) where
  mul x y := (x.1*y.1, x.2*y.2)
  ofNat := (1, 1)
  inv x := (inv x.1, inv x.2)
  assoc x y z := Prod.ext (assoc x.1 y.1 z.1) (assoc x.2 y.2 z.2)
  left x := Prod.ext (left x.1) (left x.2)
  right x := Prod.ext (right x.1) (right x.2)
  linv x := Prod.ext (linv x.1) (linv x.2)
  rinv x := Prod.ext (rinv x.1) (rinv x.2)

theorem power_pair {G H : Type} [Group G] [Group H] (x : G × H) (n : Nat) :
    power x n = (power x.1 n, power x.2 n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih]; rfl

/-- The same length drives both blocks, each block by its own controls. -/
theorem readout_pair {G H : Type} [Group G] [Group H] (x y : G × H) (t : Nat) :
    readout x y t = (readout x.1 y.1 t, readout x.2 y.2 t) := by
  simp only [readout, power_pair]; rfl

/-! ### A fast power -/

def quick (p : Nat) (a : Mat) : Nat → Nat → Mat
  | 0, _ => one p
  | k+1, n => if n % 2 = 1 then mul p (quick p (mul p a a) k (n/2)) a
              else quick p (mul p a a) k (n/2)

theorem power_double {G : Type} [Group G] (x : G) (n : Nat) :
    power (x*x) n = power x (2*n) := by
  rw [power_mul]; simp only [power, left]

theorem quick_power {p : Nat} (x : Host p) (k n : Nat) (h : n < 2^k) :
    quick p x.val k n = (power x n).val := by
  induction k generalizing x n with
  | zero => have small : n < 1 := h
            have : n = 0 := by omega
            subst this; rfl
  | succ k ih =>
    have small : n/2 < 2^k := by
      rw [Nat.pow_succ] at h; omega
    have step : quick p (mul p x.val x.val) k (n/2) = (power x (2*(n/2))).val := by
      rw [← power_double]; exact ih (x*x) (n/2) small
    rw [quick]
    split
    · have e : n = 2*(n/2)+1 := by omega
      rw [step]; conv => rhs; rw [e]
      rfl
    · have e : n = 2*(n/2) := by omega
      rw [step]; conv => rhs; rw [e]

def fast (p : Nat) (x y z : Mat) (t : Nat) : Mat :=
  mul p (mul p (quick p x 24 t) (quick p y 24 t)) (quick p z 24 t)

theorem fast_readout {p : Nat} (x y : Host p) (t : Nat) (h : t < 2^24) :
    (readout x y t).val = fast p x.val y.val (inv (x*y)).val t := by
  simp only [fast, quick_power _ _ _ h]; rfl

/-! ### The quaternion group, with 0..7 for 1, i, j, k, -1, -i, -j, -k -/

structure Quat where
  code : Fin 8
deriving DecidableEq

def sign : Fin 8 → Fin 8 → Nat := fun a b =>
  (a.val/4 + b.val/4 + (if (a.val%4, b.val%4) ∈
    [(1,1),(2,2),(3,3),(2,1),(3,2),(1,3)] then 1 else 0)) % 2

def times (a b : Fin 8) : Fin 8 :=
  ⟨(4*sign a b + Nat.xor (a.val%4) (b.val%4)) % 8, Nat.mod_lt _ (by decide)⟩

def reverse (a : Fin 8) : Fin 8 := if a.val % 4 = 0 then a else ⟨(a.val+4) % 8, Nat.mod_lt _ (by decide)⟩

instance : Group Quat where
  mul a b := ⟨times a.code b.code⟩
  ofNat := ⟨0⟩
  inv a := ⟨reverse a.code⟩
  assoc x y z := congrArg Quat.mk ((by decide : ∀ a b c, times (times a b) c = times a (times b c)) _ _ _)
  left x := congrArg Quat.mk ((by decide : ∀ a, times 0 a = a) _)
  right x := congrArg Quat.mk ((by decide : ∀ a, times a 0 = a) _)
  linv x := congrArg Quat.mk ((by decide : ∀ a, times (reverse a) a = 0) _)
  rinv x := congrArg Quat.mk ((by decide : ∀ a, times a (reverse a) = 0) _)

/-- These are Hamilton's relations, and minus one differs from one. -/
theorem hamilton : let i : Quat := ⟨1⟩; let j : Quat := ⟨2⟩; let k : Quat := ⟨3⟩; let m : Quat := ⟨4⟩
    i*i = m ∧ j*j = m ∧ k*k = m ∧ i*j*k = m ∧ m*m = 1 ∧ m ≠ 1 := by decide

/-! ### The table -/

def first : Fin 8 → Mat := fun a =>
  [(1,0,0,1),(11,21,15,12),(16,17,16,7),(6,12,18,17),
   (22,0,0,22),(12,2,8,11),(7,6,7,16),(17,11,5,6)].getD a.val (1,0,0,1)

def second : Fin 8 → Mat := fun a =>
  [(1,0,0,1),(19,37,16,34),(50,40,13,3),(0,23,23,0),
   (52,0,0,52),(34,16,37,19),(3,13,40,50),(0,30,30,0)].getD a.val (1,0,0,1)

/-- Half of an address modulo 1012, respectively modulo 6201. -/
def half₁ : Fin 8 → Nat := fun a => [0,19,272,253,506,525,778,759].getD a.val 0
def half₂ : Fin 8 → Nat := fun a => [0,372,3737,3365,3101,662,636,3075].getD a.val 0

def address (a : Quat × Quat) : Nat :=
  2*((half₁ a.1.code * 3453957 + half₂ a.2.code * 2821456) % 6275412)

theorem address_small (a : Quat × Quat) : address a < 2^24 := by
  unfold address; omega

set_option maxRecDepth 100000 in
/-- All 64 requests, evaluated in the block modulo 23. -/
theorem table₁ : ∀ a b : Fin 8,
    fast 23 (6,7,22,22) (1,22,0,1) (0,22,1,6) (address (⟨a⟩, ⟨b⟩)) = first a := by decide

set_option maxRecDepth 100000 in
/-- All 64 requests, evaluated in the block modulo 53. -/
theorem table₂ : ∀ a b : Fin 8,
    fast 53 (27,39,52,30) (1,30,0,1) (0,52,1,27) (address (⟨a⟩, ⟨b⟩)) = second b := by decide

theorem first_mul : ∀ a b, mul 23 (first a) (first b) = first (times a b) := by decide
theorem second_mul : ∀ a b, mul 53 (second a) (second b) = second (times a b) := by decide
theorem first_injective : ∀ a b, first a = first b → a = b := by decide
theorem second_injective : ∀ a b, second a = second b → a = b := by decide

/-! ### The two controls -/

def x₁ : Host 23 := ⟨(6,7,22,22), (22,16,1,6),
  by decide, by decide, by decide, by decide, by decide, by decide⟩
def y₁ : Host 23 := ⟨(1,22,0,1), (1,1,0,1),
  by decide, by decide, by decide, by decide, by decide, by decide⟩
def x₂ : Host 53 := ⟨(27,39,52,30), (30,14,1,27),
  by decide, by decide, by decide, by decide, by decide, by decide⟩
def y₂ : Host 53 := ⟨(1,30,0,1), (1,23,0,1),
  by decide, by decide, by decide, by decide, by decide, by decide⟩

abbrev Machine := Host 23 × Host 53
def X : Machine := (x₁, x₂)
def Y : Machine := (y₁, y₂)

/-- What the machine returns for the request a. -/
def answer (a : Quat × Quat) : Machine := readout X Y (address a)

theorem answer_first (a : Quat × Quat) : (answer a).1.val = first a.1.code := by
  rw [answer, readout_pair]
  show (readout x₁ y₁ (address a)).val = _
  rw [fast_readout _ _ _ (address_small a)]
  exact table₁ a.1.code a.2.code

theorem answer_second (a : Quat × Quat) : (answer a).2.val = second a.2.code := by
  rw [answer, readout_pair]
  show (readout x₂ y₂ (address a)).val = _
  rw [fast_readout _ _ _ (address_small a)]
  exact table₂ a.1.code a.2.code

/-- The answers multiply exactly as the requested elements do. -/
theorem answer_mul (a b : Quat × Quat) : answer a * answer b = answer (a*b) := by
  apply Prod.ext
  · apply Host.ext
    show mul 23 (answer a).1.val (answer b).1.val = _
    rw [answer_first, answer_first, answer_first, first_mul]; rfl
  · apply Host.ext
    show mul 53 (answer a).2.val (answer b).2.val = _
    rw [answer_second, answer_second, answer_second, second_mul]; rfl

/-- Different requests give different answers. -/
theorem answer_injective (a b : Quat × Quat) (h : answer a = answer b) : a = b := by
  have h₁ : first a.1.code = first b.1.code := by rw [← answer_first, ← answer_first, h]
  have h₂ : second a.2.code = second b.2.code := by rw [← answer_second, ← answer_second, h]
  have e₁ := first_injective _ _ h₁
  have e₂ := second_injective _ _ h₂
  rcases a with ⟨⟨a₁⟩, ⟨a₂⟩⟩; rcases b with ⟨⟨b₁⟩, ⟨b₂⟩⟩
  cases e₁; cases e₂; rfl

/-- The machine has finitely many elements. -/
def label (x : Machine) : Nat :=
  ((((((x.1.val.1*23 + x.1.val.2.1)*23 + x.1.val.2.2.1)*23 + x.1.val.2.2.2)*53
    + x.2.val.1)*53 + x.2.val.2.1)*53 + x.2.val.2.2.1)*53 + x.2.val.2.2.2

theorem label_bounded (x : Machine) : label x < 23^4*53^4 := by
  have a := x.1.bounded (by decide); have b := x.2.bounded (by decide)
  unfold label; omega

theorem label_injective (x y : Machine) (h : label x = label y) : x = y := by
  have a := x.1.bounded (by decide); have b := x.2.bounded (by decide)
  have c := y.1.bounded (by decide); have d := y.2.bounded (by decide)
  unfold label at h
  apply Prod.ext <;> apply Host.ext <;>
    (apply Prod.ext; omega; apply Prod.ext; omega; apply Prod.ext <;> omega)

/-- One finite group and one pair of controls return the product of two quaternion groups of order
eight: every pair of elements has a length, different pairs have different answers, and the answers
multiply as the pairs do. -/
theorem one_pass : ∃ (G : Type) (_ : Group G) (X Y : G) (length : Quat × Quat → Nat),
    (∃ (n : Nat) (label : G → Nat), (∀ x, label x < n) ∧ ∀ x y, label x = label y → x = y) ∧
    (∀ a b, readout X Y (length a) * readout X Y (length b) = readout X Y (length (a*b))) ∧
    (∀ a b, readout X Y (length a) = readout X Y (length b) → a = b) :=
  ⟨Machine, inferInstance, X, Y, address, ⟨_, label, label_bounded, label_injective⟩,
    answer_mul, answer_injective⟩

end TwoQuaternions
