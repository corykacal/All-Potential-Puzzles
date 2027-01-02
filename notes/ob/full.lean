-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import Lean

/-!
# The loops of one loose part

WORK IN PROGRESS. The goal is a proof that one loose rigid part can carry every finitely
presented group. The file `OneBody.lean` gives an explicit list of contacts and proves which
positions they leave free. This file studies the closed plays in that free set.

A play is a list of positions. Every step moves along a straight segment of free positions. One
play deforms into another by cutting a corner across a filled triangle of free positions.

What is proved so far:

* `total_deforms`. Give every step a label in a group so that the labels multiply along every
  filled triangle. Then deformed plays have the same product of labels.
* `split_good`. A label that is good on both sides of a flat wall becomes good everywhere once
  every step is cut at the wall.
* `cells_good`. The same for a space that is covered by finitely many flat cells. A label that
  is good inside each cell gives one that is good everywhere.
* `stepLoop_good` and `total_closed`. The closed plays up to deformation form a group. Its
  elements are the products of one particular good label.
* `free_pt`, `free_low`, `free_full` and `free_sheet` list the free positions. `in_cell` describes a
  convex cell on one page by linear readings.

What is still missing, and the plan for each part:

* A good label that counts rooms. Take a group with an element `x p` for each room `p` such that
  the product over the open rooms of every page is `1`. There should be a good label on the free
  positions that reads `x p` along the loop around room `p`. Plan: cut every page at height `1/2`,
  give each piece of wall a constant on each page, and join the pieces with `cells_good`.
* Every closed play deforms into a product of loops around rooms, and the product over the open
  rooms of a page deforms into nothing. Plan: use `stepLoop` as the label. Raise a wall point to
  the floor of its page, or lower it where a window is in the way. Show that two such readings of
  one point differ by a product of room loops, and carry this along every step with `cells_seg`.
* With `total_closed` and `total_deforms` these two parts give the group with one generator for
  each room and one relation for each page.
* Every finite presentation can be brought into this form. Plan: two rooms for each generator,
  one room for each letter of a relation, and one page for each relation between them.
-/

namespace OneBodyLoops

/-! ## Numbers

`Num` is an ordered commutative ring. Whole numbers, fractions and real numbers are
examples. `ring` proves identities and `lin` proves linear
inequalities from the facts in view. Both only search for a certificate. The
kernel then checks the certificate against `ring_sound` and `lin_sound`. -/

/-- An ordered commutative ring. -/
class Num (R : Type) extends Add R, Mul R, Neg R, Sub R, LE R where
  zero : R
  one : R
  add_assoc' : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm' : ∀ a b : R, a + b = b + a
  add_zero' : ∀ a : R, a + zero = a
  add_neg' : ∀ a : R, a + -a = zero
  sub_eq' : ∀ a b : R, a - b = a + -b
  mul_assoc' : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm' : ∀ a b : R, a * b = b * a
  mul_one' : ∀ a : R, a * one = a
  mul_add' : ∀ a b c : R, a * (b + c) = a * b + a * c
  le_total' : ∀ a b : R, a ≤ b ∨ b ≤ a
  le_trans' : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c
  le_antisymm' : ∀ a b : R, a ≤ b → b ≤ a → a = b
  add_le' : ∀ a b c : R, a ≤ b → a + c ≤ b + c
  mul_pos' : ∀ a b : R, ¬ a ≤ zero → ¬ b ≤ zero → ¬ a * b ≤ zero
  zero_ne_one' : zero ≠ one

variable {R : Type} [Num R]

/-- Whole numbers inside the ring. -/
def nat : Nat → R
  | 0 => Num.zero
  | n+1 => nat n + Num.one

instance (n : Nat) : OfNat R n := ⟨nat n⟩
instance : LT R := ⟨fun a b => ¬ b ≤ a⟩
instance : Std.Associative (α := R) (· + ·) := ⟨Num.add_assoc'⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨Num.add_comm'⟩
instance : Std.Associative (α := R) (· * ·) := ⟨Num.mul_assoc'⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨Num.mul_comm'⟩

theorem add_zero (a : R) : a + 0 = a := Num.add_zero' a
theorem zero_add (a : R) : 0 + a = a := by rw [Num.add_comm', add_zero]
theorem add_neg (a : R) : a + -a = 0 := Num.add_neg' a
theorem one_eq : (1 : R) = Num.one := zero_add (R := R) Num.one
theorem mul_one (a : R) : a * 1 = a := by rw [one_eq, Num.mul_one']
theorem one_mul (a : R) : 1 * a = a := by rw [Num.mul_comm', mul_one]
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [Num.mul_comm', Num.mul_add', Num.mul_comm' c a, Num.mul_comm' c b]

theorem add_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  have e : a + c + -c = b + c + -c := by rw [h]
  rwa [Num.add_assoc', Num.add_assoc', add_neg, add_zero, add_zero] at e

theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_cancel (c := a * 0)
  rw [← Num.mul_add', add_zero, zero_add]

theorem zero_mul (a : R) : 0 * a = 0 := by rw [Num.mul_comm', mul_zero]

theorem neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  apply add_cancel (c := a)
  rw [Num.add_comm' b a, h, Num.add_comm' (-a) a, add_neg]

theorem neg_zero : -(0 : R) = 0 := (neg_unique (add_zero 0)).symm
theorem neg_neg (a : R) : - -a = a := (neg_unique (by rw [Num.add_comm', add_neg])).symm
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  refine (neg_unique ?_).symm
  have e : a + b + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
  rw [e, add_neg, add_neg, add_zero]
theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  apply neg_unique
  rw [← Num.mul_add', add_neg, mul_zero]
theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  rw [Num.mul_comm', mul_neg, Num.mul_comm']

theorem nat_add (m n : Nat) : (nat (m + n) : R) = nat m + nat n := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih =>
    show nat (m + n) + Num.one = nat m + (nat n + Num.one)
    rw [ih, Num.add_assoc']

theorem nat_mul (m n : Nat) : (nat (m * n) : R) = nat m * nat n := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih =>
    show nat (m * n + m) = nat m * (nat n + Num.one)
    rw [nat_add, ih, Num.mul_add', Num.mul_one']

theorem le_refl (a : R) : a ≤ a := (Num.le_total' a a).elim id id
theorem le_of_eq {a b : R} (h : a = b) : a ≤ b := h ▸ le_refl a
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (Num.le_total' a b).elim id fun g => absurd g h
theorem lt_irrefl (a : R) : ¬ a < a := fun h => h (le_refl a)
theorem not_lt {a b : R} (h : ¬ a < b) : b ≤ a := Classical.byContradiction h
theorem not_le {a b : R} (h : ¬ a ≤ b) : b < a := h
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := fun e => h (le_of_eq e.symm)
theorem lt_of_le_of_lt {a b c : R} (h : a ≤ b) (g : b < c) : a < c := fun k => g (Num.le_trans' _ _ _ k h)
theorem lt_of_lt_of_le {a b c : R} (h : a < b) (g : b ≤ c) : a < c := fun k => h (Num.le_trans' _ _ _ g k)
theorem lt_or_ge (a b : R) : a < b ∨ b ≤ a := (Classical.em (b ≤ a)).symm

theorem add_le {a b c d : R} (h : a ≤ b) (g : c ≤ d) : a + c ≤ b + d := by
  refine Num.le_trans' _ _ _ (Num.add_le' a b c h) ?_
  rw [Num.add_comm' b c, Num.add_comm' b d]
  exact Num.add_le' c d b g

theorem le_cancel {a b c : R} (h : a + c ≤ b + c) : a ≤ b := by
  have e := Num.add_le' _ _ (-c) h
  rwa [Num.add_assoc', Num.add_assoc', add_neg, add_zero, add_zero] at e

theorem add_lt {a b c d : R} (h : a < b) (g : c ≤ d) : a + c < b + d := by
  intro k
  apply h
  apply le_cancel (c := d)
  refine Num.le_trans' _ _ _ k ?_
  exact add_le (le_refl a) g

theorem sub_nonneg {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have e := Num.add_le' _ _ (-a) h
  rwa [add_neg, ← Num.sub_eq'] at e

theorem le_of_sub {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have e := Num.add_le' _ _ a h
  rwa [zero_add, Num.sub_eq', Num.add_assoc', Num.add_comm' (-a) a, add_neg, add_zero] at e

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Num.mul_pos' a b ha hb

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases Classical.em (a ≤ 0) with h | h
  · rw [Num.le_antisymm' _ _ h ha, zero_mul]; exact le_refl _
  · rcases Classical.em (b ≤ 0) with g | g
    · rw [Num.le_antisymm' _ _ g hb, mul_zero]; exact le_refl _
    · exact le_of_lt (mul_pos h g)

theorem zero_le_one : (0 : R) ≤ 1 := by
  rcases Num.le_total' (0 : R) 1 with h | h
  · exact h
  · have g := sub_nonneg h
    have k := mul_nonneg g g
    rw [Num.sub_eq', zero_add, mul_neg, mul_one, neg_neg] at k
    exact k

theorem zero_lt_one : (0 : R) < 1 := by
  intro h
  have e := Num.le_antisymm' _ _ h zero_le_one
  rw [one_eq] at e
  exact Num.zero_ne_one' e.symm

theorem nat_nonneg (n : Nat) : (0 : R) ≤ nat n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have e := add_le ih (zero_le_one (R := R))
    rw [add_zero, one_eq] at e
    exact e

theorem nat_pos (n : Nat) : (0 : R) < nat (n+1) := by
  have e := add_lt (zero_lt_one (R := R)) (nat_nonneg n)
  rw [add_zero, Num.add_comm', one_eq] at e
  exact e

theorem mul_le_left {a b c : R} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  apply le_of_sub
  have e := mul_nonneg hc (sub_nonneg h)
  rwa [Num.sub_eq', Num.mul_add', mul_neg, ← Num.sub_eq'] at e

theorem mul_lt_left {a b c : R} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  intro k
  have g : 0 < b - a := by
    intro e
    have f := Num.add_le' _ _ a e
    rw [zero_add, Num.sub_eq', Num.add_assoc', Num.add_comm' (-a) a, add_neg, add_zero] at f
    exact h f
  have e := Num.add_le' _ _ (-(c * a)) k
  rw [add_neg, ← mul_neg, ← Num.mul_add', ← Num.sub_eq'] at e
  exact mul_pos hc g e

/-! ### Polynomials with whole coefficients -/

/-- Expressions read by `ring` and `lin`. -/
inductive Ex
  | v (i : Nat)
  | n (k : Nat)
  | add (a b : Ex)
  | mul (a b : Ex)
  | sub (a b : Ex)
  | neg (a : Ex)

def look : List R → Nat → R
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i+1 => look l i

def Ex.den (l : List R) : Ex → R
  | .v i => look l i
  | .n k => nat k
  | .add a b => a.den l + b.den l
  | .mul a b => a.den l * b.den l
  | .sub a b => a.den l - b.den l
  | .neg a => - a.den l

def cmpM : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .gt
  | _ :: _, [] => .lt
  | a :: as, b :: bs => bif Nat.blt a b then .lt else bif Nat.blt b a then .gt else cmpM as bs

def putM (a : Nat) (k : List Nat → List Nat) : List Nat → List Nat
  | [] => a :: k []
  | b :: bs => bif Nat.ble a b then a :: k (b :: bs) else b :: putM a k bs

def mulM : List Nat → List Nat → List Nat
  | [] => id
  | a :: as => putM a (mulM as)

def putP (t : List Nat × Nat) (k : List (List Nat × Nat) → List (List Nat × Nat)) :
    List (List Nat × Nat) → List (List Nat × Nat)
  | [] => t :: k []
  | u :: q => match cmpM t.1 u.1 with
    | .lt => t :: k (u :: q)
    | .eq => (t.1, t.2 + u.2) :: k q
    | .gt => u :: putP t k q

def addP : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [] => id
  | t :: p => putP t (addP p)

def timesP (t : List Nat × Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | u :: q => (mulM t.1 u.1, t.2 * u.2) :: timesP t q

def mulP : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)
  | [], _ => []
  | t :: p, q => addP (timesP t q) (mulP p q)

/-- An expression as a difference of two sorted sums. -/
def Ex.norm : Ex → List (List Nat × Nat) × List (List Nat × Nat)
  | .v i => ([([i], 1)], [])
  | .n 0 => ([], [])
  | .n (k+1) => ([([], k+1)], [])
  | .add a b => match a.norm, b.norm with | (p, q), (r, s) => (addP p r, addP q s)
  | .mul a b => match a.norm, b.norm with
    | (p, q), (r, s) => (addP (mulP p r) (mulP q s), addP (mulP p s) (mulP q r))
  | .sub a b => match a.norm, b.norm with | (p, q), (r, s) => (addP p s, addP q r)
  | .neg a => match a.norm with | (p, q) => (q, p)

def mval (l : List R) : List Nat → R
  | [] => 1
  | i :: m => look l i * mval l m

def val (l : List R) : List (List Nat × Nat) → R
  | [] => 0
  | t :: p => nat t.2 * mval l t.1 + val l p

theorem cmpM_eq : ∀ {a b : List Nat}, cmpM a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: as, b :: bs, h => by
    unfold cmpM at h
    cases e : Nat.blt a b <;> rw [e] at h
    · cases f : Nat.blt b a <;> rw [f] at h
      · have g := cmpM_eq (a := as) (b := bs) h
        have i : ¬ a < b := fun k => by
          have := Nat.ble_eq.mpr k
          unfold Nat.blt at e
          rw [this] at e
          exact nomatch e
        have j : ¬ b < a := fun k => by
          have := Nat.ble_eq.mpr k
          unfold Nat.blt at f
          rw [this] at f
          exact nomatch f
        rw [g, Nat.le_antisymm (Nat.le_of_not_lt j) (Nat.le_of_not_lt i)]
      · exact nomatch h
    · exact nomatch h

theorem mval_put (l : List R) (a : Nat) (k : List Nat → List Nat) (P : R)
    (hk : ∀ m, mval l (k m) = P * mval l m) :
    ∀ m, mval l (putM a k m) = look l a * P * mval l m
  | [] => by
    show look l a * mval l (k []) = _
    rw [hk, Num.mul_assoc']
  | b :: bs => by
    unfold putM
    cases Nat.ble a b
    · show look l b * mval l (putM a k bs) = look l a * P * (look l b * mval l bs)
      rw [mval_put l a k P hk bs]
      ac_rfl
    · show look l a * mval l (k (b :: bs)) = look l a * P * mval l (b :: bs)
      rw [hk, Num.mul_assoc']

theorem mval_mul (l : List R) : ∀ a b, mval l (mulM a b) = mval l a * mval l b
  | [], _ => (one_mul _).symm
  | a :: as, b => mval_put l a _ _ (mval_mul l as) b

theorem val_put (l : List R) (t : List Nat × Nat) (k : List (List Nat × Nat) → List (List Nat × Nat))
    (P : R) (hk : ∀ q, val l (k q) = P + val l q) :
    ∀ q, val l (putP t k q) = nat t.2 * mval l t.1 + P + val l q
  | [] => by
    show nat t.2 * mval l t.1 + val l (k []) = _
    rw [hk, Num.add_assoc']
  | u :: q => by
    unfold putP
    cases e : cmpM t.1 u.1
    · show nat t.2 * mval l t.1 + val l (k (u :: q)) = _
      rw [hk, Num.add_assoc']
    · show nat (t.2 + u.2) * mval l t.1 + val l (k q) =
        nat t.2 * mval l t.1 + P + (nat u.2 * mval l u.1 + val l q)
      rw [hk, nat_add, add_mul, cmpM_eq e]
      ac_rfl
    · show nat u.2 * mval l u.1 + val l (putP t k q) =
        nat t.2 * mval l t.1 + P + (nat u.2 * mval l u.1 + val l q)
      rw [val_put l t k P hk q]
      ac_rfl

theorem val_add (l : List R) : ∀ p q, val l (addP p q) = val l p + val l q
  | [], _ => (zero_add _).symm
  | t :: p, q => val_put l t _ _ (val_add l p) q

theorem val_times (l : List R) (t : List Nat × Nat) :
    ∀ q, val l (timesP t q) = nat t.2 * mval l t.1 * val l q
  | [] => (mul_zero _).symm
  | u :: q => by
    show nat (t.2 * u.2) * mval l (mulM t.1 u.1) + val l (timesP t q) =
      nat t.2 * mval l t.1 * (nat u.2 * mval l u.1 + val l q)
    rw [val_times l t q, mval_mul, nat_mul, Num.mul_add']
    ac_rfl

theorem val_mul (l : List R) : ∀ p q, val l (mulP p q) = val l p * val l q
  | [], _ => (zero_mul _).symm
  | t :: p, q => by
    show val l (addP (timesP t q) (mulP p q)) = (nat t.2 * mval l t.1 + val l p) * val l q
    rw [val_add, val_times, val_mul l p q, add_mul]

theorem den_norm (l : List R) : ∀ e : Ex, e.den l = val l e.norm.1 - val l e.norm.2
  | .v i => by
    show look l i = nat 1 * (look l i * 1) + 0 - 0
    rw [Num.sub_eq', neg_zero, add_zero, add_zero, mul_one]
    exact (one_mul _).symm
  | .n 0 => by
    show (0 : R) = 0 - 0
    rw [Num.sub_eq', add_neg]
  | .n (k+1) => by
    show (nat (k+1) : R) = nat (k+1) * 1 + 0 - 0
    rw [Num.sub_eq', neg_zero, add_zero, add_zero, mul_one]
  | .add a b => by
    show a.den l + b.den l = val l (addP a.norm.1 b.norm.1) - val l (addP a.norm.2 b.norm.2)
    rw [den_norm l a, den_norm l b, val_add, val_add]
    simp only [Num.sub_eq', neg_add]
    ac_rfl
  | .mul a b => by
    show a.den l * b.den l = val l (addP (mulP a.norm.1 b.norm.1) (mulP a.norm.2 b.norm.2)) -
      val l (addP (mulP a.norm.1 b.norm.2) (mulP a.norm.2 b.norm.1))
    rw [den_norm l a, den_norm l b, val_add, val_add, val_mul, val_mul, val_mul, val_mul]
    simp only [Num.sub_eq', neg_add, add_mul, Num.mul_add', mul_neg, neg_mul, neg_neg]
    ac_rfl
  | .sub a b => by
    show a.den l - b.den l = val l (addP a.norm.1 b.norm.2) - val l (addP a.norm.2 b.norm.1)
    rw [den_norm l a, den_norm l b, val_add, val_add]
    simp only [Num.sub_eq', neg_add, neg_neg]
    ac_rfl
  | .neg a => by
    show - a.den l = val l a.norm.2 - val l a.norm.1
    rw [den_norm l a]
    simp only [Num.sub_eq', neg_add, neg_neg]
    ac_rfl

def Ex.same (a b : Ex) : Bool := addP a.norm.1 b.norm.2 == addP b.norm.1 a.norm.2

theorem ring_sound (l : List R) (a b : Ex) (h : a.same b = true) : a.den l = b.den l := by
  have e := congrArg (val l) (eq_of_beq h)
  rw [val_add, val_add] at e
  rw [den_norm l a, den_norm l b]
  apply add_cancel (c := val l b.norm.2 + val l a.norm.2)
  simp only [Num.sub_eq']
  have f : val l a.norm.1 + -val l a.norm.2 + (val l b.norm.2 + val l a.norm.2) =
      (val l a.norm.1 + val l b.norm.2) + (val l a.norm.2 + -val l a.norm.2) := by ac_rfl
  have g : val l b.norm.1 + -val l b.norm.2 + (val l b.norm.2 + val l a.norm.2) =
      (val l b.norm.1 + val l a.norm.2) + (val l b.norm.2 + -val l b.norm.2) := by ac_rfl
  rw [f, g, e, add_neg, add_neg]

/-! ### Sums of inequalities -/

def Holds (l : List R) : List (Nat × Bool × Ex × Ex) → Prop
  | [] => True
  | (_, st, a, b) :: fs => cond st (a.den l < b.den l) (a.den l ≤ b.den l) ∧ Holds l fs

def sumL : List (Nat × Bool × Ex × Ex) → Ex
  | [] => .n 0
  | (c, _, a, _) :: fs => .add (.mul (.n c) a) (sumL fs)

def sumR : List (Nat × Bool × Ex × Ex) → Ex
  | [] => .n 0
  | (c, _, _, b) :: fs => .add (.mul (.n c) b) (sumR fs)

def hasS : List (Nat × Bool × Ex × Ex) → Bool
  | [] => false
  | (0, _, _, _) :: fs => hasS fs
  | (_+1, st, _, _) :: fs => st || hasS fs

theorem sum_le (l : List R) : ∀ fs, Holds l fs →
    (sumL fs).den l ≤ (sumR fs).den l ∧ (hasS fs = true → (sumL fs).den l < (sumR fs).den l)
  | [], _ => ⟨le_refl _, fun h => nomatch h⟩
  | (c, st, a, b) :: fs, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨i1, i2⟩ := sum_le l fs h2
    have w : a.den l ≤ b.den l := by
      cases st
      · exact h1
      · exact le_of_lt h1
    refine ⟨add_le (mul_le_left (nat_nonneg c) w) i1, ?_⟩
    intro s
    cases c with
    | zero =>
      have k := add_lt (i2 s) (mul_le_left (nat_nonneg 0) w)
      rw [Num.add_comm', Num.add_comm' ((sumR fs).den l)] at k
      exact k
    | succ c =>
      cases st
      · have k := add_lt (i2 s) (mul_le_left (nat_nonneg (c+1)) w)
        rw [Num.add_comm', Num.add_comm' ((sumR fs).den l)] at k
        exact k
      · exact add_lt (mul_lt_left (nat_pos c) h1) i1

def linCheck (fs : List (Nat × Bool × Ex × Ex)) (k : Nat) : Bool :=
  (sumL fs).same (.add (sumR fs) (.n k)) && (hasS fs || Nat.blt 0 k)

theorem lin_sound (l : List R) (fs : List (Nat × Bool × Ex × Ex)) (k : Nat)
    (hc : linCheck fs k = true) (h : Holds l fs) : False := by
  unfold linCheck at hc
  rw [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨e, s⟩ := hc
  have e := ring_sound l _ _ e
  obtain ⟨i1, i2⟩ := sum_le l fs h
  have g : (sumR fs).den l ≤ (sumL fs).den l := by
    rw [e]
    have := add_le (le_refl ((sumR fs).den l)) (nat_nonneg (R := R) k)
    rwa [add_zero] at this
  rcases s with s | s
  · exact i2 s g
  · cases k with
    | zero => exact nomatch s
    | succ k =>
      have := add_lt (nat_pos (R := R) k) (le_refl ((sumR fs).den l))
      rw [zero_add, Num.add_comm'] at this
      apply this
      show (sumR fs).den l + nat (k+1) ≤ _
      have e' : (sumL fs).den l = (sumR fs).den l + nat (k+1) := e
      rw [← e']
      exact i1

theorem holds_nil (l : List R) : Holds l [] := trivial
theorem holds_le (l : List R) (c : Nat) (a b : Ex) (fs : List (Nat × Bool × Ex × Ex))
    (h : a.den l ≤ b.den l) (t : Holds l fs) : Holds l ((c, false, a, b) :: fs) := ⟨h, t⟩
theorem holds_lt (l : List R) (c : Nat) (a b : Ex) (fs : List (Nat × Bool × Ex × Ex))
    (h : a.den l < b.den l) (t : Holds l fs) : Holds l ((c, true, a, b) :: fs) := ⟨h, t⟩

/-! ### The two tactics -/

section Tactics
open Lean Meta Elab Tactic

private def Ex.quote : Ex → Expr
  | .v i => mkApp (mkConst ``Ex.v) (mkRawNatLit i)
  | .n k => mkApp (mkConst ``Ex.n) (mkRawNatLit k)
  | .add a b => mkApp2 (mkConst ``Ex.add) a.quote b.quote
  | .mul a b => mkApp2 (mkConst ``Ex.mul) a.quote b.quote
  | .sub a b => mkApp2 (mkConst ``Ex.sub) a.quote b.quote
  | .neg a => mkApp (mkConst ``Ex.neg) a.quote

private partial def reify (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Ex := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reify atoms a) (← reify atoms b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reify atoms a) (← reify atoms b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← reify atoms a) (← reify atoms b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← reify atoms a)
  | (``OfNat.ofNat, #[_, n, _]) => match n.rawNatLit? with
    | some k => return .n k
    | none => atom e
  | _ => atom e
where
  atom (e : Expr) : MetaM Ex := do
    let as ← atoms.get
    for i in [0:as.size] do
      if ← withReducible (isDefEq as[i]! e) then return .v i
    atoms.modify (·.push e)
    return .v as.size

private def quoteList (T : Expr) (as : Array Expr) : Expr :=
  as.foldr (fun a l => mkApp3 (mkConst ``List.cons [levelZero]) T a l) (mkApp (mkConst ``List.nil [levelZero]) T)

private def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``true)

/-- Proves an identity between polynomials. -/
elab "ring" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (T, a, b) := t.consumeMData.eq? | throwError "ring: the goal is not an equation"
  let inst ← synthInstance (mkApp (mkConst ``Num) T)
  let atoms ← IO.mkRef #[]
  let ea ← reify atoms a
  let eb ← reify atoms b
  unless ea.same eb do throwError "ring: the two sides differ"
  let l := quoteList T (← atoms.get)
  g.assign (mkAppN (mkConst ``ring_sound) #[T, inst, l, ea.quote, eb.quote, rflTrue])

/-- Nonnegative `x` with `rows * x = rhs`, by the simplex method with Bland's rule. -/
private def simplex (rows : Array (Array Rat)) (rhs : Array Rat) (n : Nat) : Option (Array Rat) := Id.run do
  let m := rows.size
  let mut T := rows
  let mut B := rhs
  let mut basis : Array Nat := mkArray m 0      -- 0 is artificial, j+1 is column j
  for _ in [0:5000] do
    let mut ent : Option Nat := none
    for j in [0:n] do
      let mut s : Rat := 0
      for i in [0:m] do
        if basis[i]! == 0 then s := s + (T[i]!)[j]!
      if (0 : Rat) < s then
        ent := some j
        break
    match ent with
    | none =>
      let mut x : Array Rat := mkArray n 0
      for i in [0:m] do
        if basis[i]! == 0 then
          if !(B[i]! == (0 : Rat)) then return none
        else x := x.set! (basis[i]! - 1) B[i]!
      return some x
    | some j =>
      let mut best : Option (Nat × Rat) := none
      for i in [0:m] do
        let a := (T[i]!)[j]!
        if (0 : Rat) < a then
          let q := B[i]! / a
          match best with
          | none => best := some (i, q)
          | some (i0, q0) =>
            if q < q0 || (q == q0 && basis[i]! < basis[i0]!) then best := some (i, q)
      match best with
      | none => return none
      | some (i, _) =>
        let p := (T[i]!)[j]!
        let row := (T[i]!).map (fun x => if x == (0 : Rat) then x else x / p)
        let bi := B[i]! / p
        for k in [0:m] do
          if k != i then
            let f := (T[k]!)[j]!
            if !(f == (0 : Rat)) then
              T := T.set! k ((T[k]!).zipWith row (fun x y => if y == (0 : Rat) then x else x - f * y))
              B := B.set! k (B[k]! - f * bi)
        T := T.set! i row
        B := B.set! i bi
        basis := basis.set! i (j+1)
  return none

private structure Fact where
  proof : Expr
  strict : Bool
  lhs : Ex
  rhs : Ex
  row : List (List Nat × Int)

private instance : Inhabited Fact := ⟨⟨mkConst ``True, false, .n 0, .n 0, []⟩⟩

private def rowOf (a b : Ex) : List (List Nat × Int) :=
  let p := addP b.norm.1 a.norm.2
  let q := addP a.norm.1 b.norm.2
  go (p.length + q.length + 1) p q
where
  go : Nat → List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Int)
    | 0, _, _ => []
    | _+1, p, [] => p.map fun t => (t.1, (t.2 : Int))
    | _+1, [], q => q.map fun t => (t.1, -(t.2 : Int))
    | f+1, t :: p, u :: q => match cmpM t.1 u.1 with
      | .lt => (t.1, (t.2 : Int)) :: go f p (u :: q)
      | .gt => (u.1, -(u.2 : Int)) :: go f (t :: p) q
      | .eq => let c := (t.2 : Int) - (u.2 : Int)
        if c == 0 then go f p q else (t.1, c) :: go f p q

/-- Reads an equation or an inequality, or a conjunction of them. -/
private partial def factsOf (T : Expr) (atoms : IO.Ref (Array Expr)) (p t : Expr) : MetaM (Array Fact) := do
  let t := (← instantiateMVars t).consumeMData.headBeta
  let mk (p : Expr) (st : Bool) (a b : Expr) : MetaM (Array Fact) := do
    let a ← reify atoms a
    let b ← reify atoms b
    return #[⟨p, st, a, b, rowOf a b⟩]
  let ok (S : Expr) : MetaM Bool := withReducible (isDefEq S T)
  match t.getAppFnArgs with
  | (``LE.le, #[S, _, a, b]) => if ← ok S then mk p false a b else return #[]
  | (``LT.lt, #[S, _, a, b]) => if ← ok S then mk p true a b else return #[]
  | (``Eq, #[S, a, b]) =>
    if ← ok S then
      return (← mk (← mkAppM ``le_of_eq #[p]) false a b) ++ (← mk (← mkAppM ``le_of_eq #[← mkEqSymm p]) false b a)
    else return #[]
  | (``And, #[A, B]) =>
    return (← factsOf T atoms (mkApp3 (mkConst ``And.left) A B p) A) ++ (← factsOf T atoms (mkApp3 (mkConst ``And.right) A B p) B)
  | (``Not, #[A]) =>
    match (← instantiateMVars A).consumeMData.getAppFnArgs with
    | (``LE.le, #[S, _, a, b]) => if ← ok S then mk p true b a else return #[]
    | (``LT.lt, #[S, _, a, b]) => if ← ok S then mk (← mkAppM ``not_lt #[p]) false b a else return #[]
    | _ => return #[]
  | _ => return #[]

/-- Drops facts that contain a term which nothing else can cancel. -/
private def prune (fs : Array Fact) : Array Fact := Id.run do
  let mut fs := fs
  for _ in [0:200] do
    let mut sign : Std.HashMap (List Nat) (Bool × Bool) := {}
    for f in fs do
      for (m, c) in f.row do
        if m != [] then
          let (p, n) := sign.getD m (false, false)
          sign := sign.insert m (p || decide (c > 0), n || decide (c < 0))
    let gs := fs.filter fun f => f.row.all fun (m, _) =>
      m == [] || (let (p, n) := sign.getD m (false, false); p && n)
    if gs.size == fs.size then return fs
    fs := gs
  return fs

private def certificate (fs : Array Fact) : Option (Array Nat × Nat) := Id.run do
  let n := fs.size
  let mut monos : Array (List Nat) := #[]
  for f in fs do
    for (m, _) in f.row do
      if m != [] && !monos.contains m then monos := monos.push m
  let coef (f : Fact) (m : List Nat) : Rat := match f.row.find? (·.1 == m) with
    | some (_, c) => (c : Rat)
    | none => 0
  let mut rows : Array (Array Rat) := monos.map fun m => (fs.map fun f => coef f m).push 0
  rows := rows.push ((fs.map fun f => coef f []).push 1)
  rows := rows.push ((fs.map fun f => if f.strict then (1 : Rat) else 0).push 1)
  let rhs : Array Rat := (mkArray (monos.size + 1) 0).push 1
  match simplex rows rhs (n + 1) with
  | none => return none
  | some x =>
    let d := x.foldl (fun d q => Nat.lcm d q.den) 1
    let c := x.map fun q => (q.num * Int.ofNat (d / q.den)).toNat
    return some (c.extract 0 n, c[n]!)

private def findField (g : MVarId) : MetaM Expr := g.withContext do
  let good (T : Expr) : MetaM Bool := do
    try
      let _ ← synthInstance (mkApp (mkConst ``Num) T)
      return true
    catch _ => return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    let t := match t.getAppFnArgs with
      | (``Not, #[A]) => A.consumeMData
      | (``And, #[A, _]) => A.consumeMData
      | _ => t
    match t.getAppFnArgs with
    | (``LE.le, #[S, _, _, _]) | (``LT.lt, #[S, _, _, _]) | (``Eq, #[S, _, _]) => if ← good S then return S
    | _ => pure ()
  throwError "lin: no inequality in view"

/-- Closes the goal `False`. -/
private def linFalse (g : MVarId) (T : Expr) (useCtx : Bool) (neg : Option FVarId) (hints : Array Expr) : MetaM Unit := g.withContext do
  let atoms ← IO.mkRef #[]
  let mut fs : Array Fact := #[]
  for h in hints do
    fs := fs ++ (← factsOf T atoms h (← inferType h))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if useCtx || some d.fvarId == neg then
      fs := fs ++ (← factsOf T atoms d.toExpr d.type)
  fs := prune fs
  let some (c, k) := certificate fs | throwError "lin: no certificate found"
  let inst ← synthInstance (mkApp (mkConst ``Num) T)
  let l := quoteList T (← atoms.get)
  let prodT (A B : Expr) := mkApp2 (mkConst ``Prod [levelZero, levelZero]) A B
  let tup := prodT (mkConst ``Ex) (mkConst ``Ex)
  let tup2 := prodT (mkConst ``Bool) tup
  let tup3 := prodT (mkConst ``Nat) tup2
  let pair (A B a b : Expr) := mkApp4 (mkConst ``Prod.mk [levelZero, levelZero]) A B a b
  let mut lst := mkApp (mkConst ``List.nil [levelZero]) tup3
  let mut prf := mkApp3 (mkConst ``holds_nil) T inst l
  let mut plain : List (Nat × Bool × Ex × Ex) := []
  for i in (List.range fs.size).reverse do
    let f := fs[i]!
    let ci := c[i]!
    if ci != 0 then
      let a := f.lhs.quote
      let b := f.rhs.quote
      let st := mkConst (if f.strict then ``true else ``false)
      prf := mkAppN (mkConst (if f.strict then ``holds_lt else ``holds_le)) #[T, inst, l, mkRawNatLit ci, a, b, lst, f.proof, prf]
      lst := mkApp3 (mkConst ``List.cons [levelZero]) tup3
        (pair (mkConst ``Nat) tup2 (mkRawNatLit ci) (pair (mkConst ``Bool) tup st (pair (mkConst ``Ex) (mkConst ``Ex) a b))) lst
      plain := (ci, f.strict, f.lhs, f.rhs) :: plain
  unless linCheck plain k do throwError "lin: the certificate does not check"
  g.assign (mkAppN (mkConst ``lin_sound) #[T, inst, l, lst, mkRawNatLit k, rflTrue, prf])

private def byContra (g : MVarId) : MetaM (FVarId × MVarId) := do
  let [g'] ← g.applyConst ``Classical.byContradiction | throwError "lin: failed"
  g'.intro1

syntax "lin" (&" only")? (" [" term,* "]")? : tactic

/-- Proves an equation or inequality by adding multiples of the facts in view and of the hints. -/
elab_rules : tactic
  | `(tactic| lin $[only%$o]? $[[$ts,*]]?) => withMainContext do
    let hints ← match ts with
      | some ts => ts.getElems.mapM fun t => do
        let e ← Tactic.elabTerm t none
        instantiateMVars e
      | none => pure #[]
    let g ← getMainGoal
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let run (g : MVarId) (T : Expr) (neg : Option FVarId) := linFalse g T o.isNone neg hints
    match t.getAppFnArgs with
    | (``LE.le, #[T, _, _, _]) | (``LT.lt, #[T, _, _, _]) =>
      let (h, g') ← byContra g
      run g' T (some h)
    | (``Eq, #[T, _, _]) =>
      let [g1, g2] ← g.applyConst ``Num.le_antisymm' | throwError "lin: failed"
      for g in [g1, g2] do
        let (h, g') ← byContra g
        run g' T (some h)
    | (``False, _) => run g (← findField g) none
    | (``Not, #[_]) | (``Ne, #[_, _, _]) =>
      let (h, g') ← g.intro1
      run g' (← findField g') (some h)
    | _ => throwError "lin: the goal is not an equation or inequality"
    replaceMainGoal []

end Tactics

/-! ### Products -/

theorem mulLE {a b c d : R} (h : a ≤ b) (g : c ≤ d) : 0 ≤ (b - a) * (d - c) :=
  mul_nonneg (sub_nonneg h) (sub_nonneg g)

theorem pos_sub {a b : R} (h : a < b) : 0 < b - a := by lin

theorem mulLT {a b c d : R} (h : a < b) (g : c < d) : 0 < (b - a) * (d - c) := by
  have e := mul_lt_left (pos_sub h) (pos_sub g)
  rwa [mul_zero] at e

theorem mulEQ {a b : R} (h : a = b) (c : R) : a * c = b * c := by rw [h]
/-! ## Ordered fields -/

/-- An ordered field. The real numbers and the fractions are examples. -/
class Fld (R : Type) extends Num R where
  inv : R → R
  mul_inv' : ∀ a : R, a ≠ 0 → a * inv a = 1

section Plays

variable {R : Type} [Fld R] {ι : Type}

theorem inv_pos {a : R} (h : 0 < a) : 0 < Fld.inv a := by
  have e := Fld.mul_inv' a (fun k => ne_of_lt h k.symm)
  intro k
  have f := mulLE (le_of_lt h) k
  lin [zero_lt_one (R := R)]

theorem inv_neg {a : R} (h : a < 0) : Fld.inv a < 0 := by
  have e := Fld.mul_inv' a (ne_of_lt h)
  intro k
  have f := mulLE (le_of_lt h) k
  lin [zero_lt_one (R := R)]

/-- Half of a number. -/
def half (a : R) : R := a * Fld.inv 2

theorem two_half (a : R) : 2 * half a = a := by
  have e := Fld.mul_inv' (2 : R) (fun k => ne_of_lt (nat_pos 1) k.symm)
  show 2 * (a * Fld.inv 2) = a
  have f := mulEQ e a
  lin only [f]

/-! ## Plays

A position is a list of coordinates, one number for each index `i : ι`. A play is a
list of positions. Every step moves along the straight segment to the next position. -/

/-- The position `a P + b Q`. -/
def mix (a b : R) (P Q : ι → R) : ι → R := fun i => a * P i + b * Q i

/-- The position `a P + b Q + c T`. -/
def mix3 (a b c : R) (P Q T : ι → R) : ι → R := fun i => a * P i + b * Q i + c * T i

/-- The whole segment from `P` to `Q` is allowed. -/
def Seg (A : (ι → R) → Prop) (P Q : ι → R) : Prop :=
  ∀ a b : R, 0 ≤ a → 0 ≤ b → a + b = 1 → A (mix a b P Q)

/-- The whole filled triangle `P Q T` is allowed. -/
def Tri (A : (ι → R) → Prop) (P Q T : ι → R) : Prop :=
  ∀ a b c : R, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → A (mix3 a b c P Q T)

/-- The list `L` is a play from `P` to `Q`. -/
def Walk (A : (ι → R) → Prop) : (ι → R) → List (ι → R) → (ι → R) → Prop
  | P, [], Q => P = Q
  | P, X :: L, Q => Seg A P X ∧ Walk A X L Q

/-- One play from `P` deforms into another. A corner may be cut across an allowed
filled triangle, a stop may be dropped, and both may be undone. -/
inductive Deforms (A : (ι → R) → Prop) : (ι → R) → List (ι → R) → List (ι → R) → Prop
  | refl (P : ι → R) (L : List (ι → R)) : Deforms A P L L
  | symm {P : ι → R} {L M : List (ι → R)} : Deforms A P L M → Deforms A P M L
  | trans {P : ι → R} {L M N : List (ι → R)} : Deforms A P L M → Deforms A P M N → Deforms A P L N
  | cut {P Q T : ι → R} (L : List (ι → R)) : Tri A P Q T → Deforms A P (Q :: T :: L) (T :: L)
  | stay {P : ι → R} (L : List (ι → R)) : A P → Deforms A P (P :: L) L
  | step {P X : ι → R} {L M : List (ι → R)} : Deforms A X L M → Deforms A P (X :: L) (X :: M)

/-- The same play backwards. -/
def back : (ι → R) → List (ι → R) → List (ι → R)
  | _, [] => []
  | P, X :: L => back X L ++ [P]

/-- `X` lies in the filled triangle `P Q T`. -/
def In3 (P Q T X : ι → R) : Prop :=
  ∃ a b c : R, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ X = mix3 a b c P Q T

theorem mix_eq (a b : R) (P Q : ι → R) : mix a b P Q = mix3 a b 0 P Q Q := by
  funext i; simp only [mix, mix3]; ring

theorem in3_fst (P Q T : ι → R) : In3 P Q T P :=
  ⟨1, 0, 0, zero_le_one, le_refl _, le_refl _, by ring, by funext i; simp only [mix3]; ring⟩
theorem in3_snd (P Q T : ι → R) : In3 P Q T Q :=
  ⟨0, 1, 0, le_refl _, zero_le_one, le_refl _, by ring, by funext i; simp only [mix3]; ring⟩
theorem in3_thd (P Q T : ι → R) : In3 P Q T T :=
  ⟨0, 0, 1, le_refl _, le_refl _, zero_le_one, by ring, by funext i; simp only [mix3]; ring⟩
theorem in3_12 {a b : R} (P Q T : ι → R) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : In3 P Q T (mix a b P Q) :=
  ⟨a, b, 0, ha, hb, le_refl _, by lin, by funext i; simp only [mix, mix3]; ring⟩
theorem in3_23 {a b : R} (P Q T : ι → R) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : In3 P Q T (mix a b Q T) :=
  ⟨0, a, b, le_refl _, ha, hb, by lin, by funext i; simp only [mix, mix3]; ring⟩
theorem in3_13 {a b : R} (P Q T : ι → R) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : In3 P Q T (mix a b P T) :=
  ⟨a, 0, b, ha, le_refl _, hb, by lin, by funext i; simp only [mix, mix3]; ring⟩

theorem add3_nonneg {a b c : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a + b + c := by lin

theorem tri_sub {A : (ι → R) → Prop} {P Q T X Y Z : ι → R} (h : Tri A P Q T)
    (hX : In3 P Q T X) (hY : In3 P Q T Y) (hZ : In3 P Q T Z) : Tri A X Y Z := by
  obtain ⟨a1, b1, c1, ha1, hb1, hc1, e1, rfl⟩ := hX
  obtain ⟨a2, b2, c2, ha2, hb2, hc2, e2, rfl⟩ := hY
  obtain ⟨a3, b3, c3, ha3, hb3, hc3, e3, rfl⟩ := hZ
  intro a b c ha hb hc e
  have k := h (a * a1 + b * a2 + c * a3) (a * b1 + b * b2 + c * b3) (a * c1 + b * c2 + c * c3)
    (add3_nonneg (mul_nonneg ha ha1) (mul_nonneg hb ha2) (mul_nonneg hc ha3))
    (add3_nonneg (mul_nonneg ha hb1) (mul_nonneg hb hb2) (mul_nonneg hc hb3))
    (add3_nonneg (mul_nonneg ha hc1) (mul_nonneg hb hc2) (mul_nonneg hc hc3))
    (by lin only [mulEQ e1 a, mulEQ e2 b, mulEQ e3 c, e])
  have f : mix3 a b c (mix3 a1 b1 c1 P Q T) (mix3 a2 b2 c2 P Q T) (mix3 a3 b3 c3 P Q T) =
      mix3 (a * a1 + b * a2 + c * a3) (a * b1 + b * b2 + c * b3) (a * c1 + b * c2 + c * c3) P Q T := by
    funext i; simp only [mix3]; ring
  rw [f]; exact k

theorem seg_iff {A : (ι → R) → Prop} {P Q : ι → R} : Seg A P Q ↔ Tri A P Q Q := by
  constructor
  · intro h a b c ha hb hc e
    have k := h a (b + c) ha (by lin) (by lin)
    have f : mix3 a b c P Q Q = mix a (b + c) P Q := by funext i; simp only [mix, mix3]; ring
    rw [f]; exact k
  · intro h a b ha hb e
    rw [mix_eq]
    exact h a b 0 ha hb (le_refl _) (by lin)

theorem tri_seg {A : (ι → R) → Prop} {P Q T X Y : ι → R} (h : Tri A P Q T)
    (hX : In3 P Q T X) (hY : In3 P Q T Y) : Seg A X Y := seg_iff.2 (tri_sub h hX hY hY)

theorem seg_tri {A : (ι → R) → Prop} {P Q X Y Z : ι → R} (h : Seg A P Q)
    (hX : In3 P Q Q X) (hY : In3 P Q Q Y) (hZ : In3 P Q Q Z) : Tri A X Y Z := tri_sub (seg_iff.1 h) hX hY hZ

theorem seg_symm {A : (ι → R) → Prop} {P Q : ι → R} (h : Seg A P Q) : Seg A Q P :=
  seg_iff.2 (seg_tri h (in3_snd _ _ _) (in3_fst _ _ _) (in3_fst _ _ _))

theorem tri_self {A : (ι → R) → Prop} {P : ι → R} (h : A P) : Tri A P P P := by
  intro a b c _ _ _ e
  have f : mix3 a b c P P P = P := by
    funext i; simp only [mix3]
    lin only [mulEQ e (P i)]
  rw [f]; exact h

theorem tri_mem {A : (ι → R) → Prop} {P Q T X : ι → R} (h : Tri A P Q T) (hX : In3 P Q T X) : A X := by
  obtain ⟨a, b, c, ha, hb, hc, e, rfl⟩ := hX
  exact h a b c ha hb hc e

theorem seg_left {A : (ι → R) → Prop} {P Q : ι → R} (h : Seg A P Q) : A P := tri_mem (seg_iff.1 h) (in3_fst _ _ _)
theorem seg_right {A : (ι → R) → Prop} {P Q : ι → R} (h : Seg A P Q) : A Q := tri_mem (seg_iff.1 h) (in3_snd _ _ _)
theorem seg_self {A : (ι → R) → Prop} {P : ι → R} (h : A P) : Seg A P P := seg_iff.2 (tri_self h)

theorem tri_mono {A B : (ι → R) → Prop} {P Q T : ι → R} (h : ∀ X, A X → B X) (t : Tri A P Q T) : Tri B P Q T :=
  fun a b c ha hb hc e => h _ (t a b c ha hb hc e)

end Plays

/-! ## Groups -/

/-- A group. Some of the laws follow from the others. -/
class Grp (G : Type) extends Mul G where
  one : G
  inv : G → G
  mul_assoc' : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul' : ∀ a : G, one * a = a
  mul_one' : ∀ a : G, a * one = a
  inv_mul' : ∀ a : G, inv a * a = one
  mul_inv' : ∀ a : G, a * inv a = one

instance (G : Type) [Grp G] : OfNat G 1 := ⟨Grp.one⟩
postfix:max "⁻¹" => Grp.inv

namespace Grp
variable {G : Type} [Grp G]
theorem mul_assoc (a b c : G) : a * b * c = a * (b * c) := Grp.mul_assoc' a b c
theorem one_mul (a : G) : 1 * a = a := Grp.one_mul' a
theorem mul_one (a : G) : a * 1 = a := Grp.mul_one' a
theorem inv_mul (a : G) : a⁻¹ * a = 1 := Grp.inv_mul' a
theorem mul_inv (a : G) : a * a⁻¹ = 1 := Grp.mul_inv' a
theorem inv_mul_left (a b : G) : a⁻¹ * (a * b) = b := by rw [← mul_assoc, inv_mul, one_mul]
theorem mul_inv_left (a b : G) : a * (a⁻¹ * b) = b := by rw [← mul_assoc, mul_inv, one_mul]
theorem left_cancel {a b c : G} (h : a * b = a * c) : b = c := by rw [← inv_mul_left a b, h, inv_mul_left]
theorem right_cancel {a b c : G} (h : b * a = c * a) : b = c := by
  have e : b * a * a⁻¹ = c * a * a⁻¹ := by rw [h]
  rwa [mul_assoc, mul_assoc, mul_inv, mul_one, mul_one] at e
theorem eq_inv {a b : G} (h : a * b = 1) : b = a⁻¹ := left_cancel (a := a) (by rw [h, mul_inv])
theorem inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  (eq_inv (by rw [mul_assoc, mul_inv_left, mul_inv])).symm
theorem inv_inv (a : G) : a⁻¹⁻¹ = a := (eq_inv (inv_mul a)).symm
theorem inv_one : (1 : G)⁻¹ = 1 := (eq_inv (mul_one 1)).symm
theorem self_one {a : G} (h : a * a = a) : a = 1 := left_cancel (a := a) (by rw [h, mul_one])
end Grp

/-- Puts a product of letters and inverse letters into shortest form. -/
macro "grp" : tactic => `(tactic| simp only [Grp.mul_assoc, Grp.one_mul, Grp.mul_one, Grp.inv_mul,
  Grp.mul_inv, Grp.inv_mul_left, Grp.mul_inv_left, Grp.inv_rev, Grp.inv_inv, Grp.inv_one])

/-! ## Labels

A label gives every ordered pair of positions an element of a group. It is good on `A` if the
labels multiply along every filled triangle in `A`. Then deformed plays have equal products. -/

section Labels

variable {R : Type} [Fld R] {ι : Type} {G : Type} [Grp G]

/-- The labels multiply along every filled triangle in `A`. -/
def Good (A : (ι → R) → Prop) (l : (ι → R) → (ι → R) → G) : Prop :=
  ∀ P Q T, Tri A P Q T → l P Q * l Q T = l P T

/-- The product of the labels along a play. -/
def total (l : (ι → R) → (ι → R) → G) : (ι → R) → List (ι → R) → G
  | _, [] => 1
  | P, X :: L => l P X * total l X L

theorem good_self {A : (ι → R) → Prop} {l : (ι → R) → (ι → R) → G} (h : Good A l) {P : ι → R} (p : A P) :
    l P P = 1 := Grp.self_one (h P P P (tri_self p))

theorem good_back {A : (ι → R) → Prop} {l : (ι → R) → (ι → R) → G} (h : Good A l) {P Q : ι → R} (s : Seg A P Q) :
    l P Q * l Q P = 1 := by
  rw [h P Q P (seg_tri s (in3_fst _ _ _) (in3_snd _ _ _) (in3_fst _ _ _)), good_self h (seg_left s)]

theorem total_deforms {A : (ι → R) → Prop} {l : (ι → R) → (ι → R) → G} (h : Good A l) {P : ι → R}
    {L M : List (ι → R)} (d : Deforms A P L M) : total l P L = total l P M := by
  induction d with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cut L t =>
    show l _ _ * (l _ _ * _) = l _ _ * _
    rw [← Grp.mul_assoc, h _ _ _ t]
  | stay L p =>
    show l _ _ * _ = _
    rw [good_self h p, Grp.one_mul]
  | step _ ih =>
    show l _ _ * _ = l _ _ * _
    rw [ih]

theorem total_append (l : (ι → R) → (ι → R) → G) {A : (ι → R) → Prop} {Q : ι → R} (M : List (ι → R)) :
    ∀ (L : List (ι → R)) (P : ι → R), Walk A P L Q → total l P (L ++ M) = total l P L * total l Q M
  | [], P, h => by
    have e : P = Q := h
    subst e; exact (Grp.one_mul _).symm
  | X :: L, P, h => by
    show l P X * total l X (L ++ M) = l P X * total l X L * total l Q M
    rw [total_append l M L X h.2, Grp.mul_assoc]

theorem walk_append {A : (ι → R) → Prop} {Q T : ι → R} {M : List (ι → R)} (g : Walk A Q M T) :
    ∀ (L : List (ι → R)) (P : ι → R), Walk A P L Q → Walk A P (L ++ M) T
  | [], P, h => by
    have e : P = Q := h
    subst e; exact g
  | X :: L, P, h => ⟨h.1, walk_append g L X h.2⟩

theorem walk_back {A : (ι → R) → Prop} {Q : ι → R} :
    ∀ (L : List (ι → R)) (P : ι → R), Walk A P L Q → Walk A Q (back P L) P
  | [], P, h => (show P = Q from h).symm
  | X :: L, P, h => walk_append (A := A) (M := [P]) ⟨seg_symm h.1, rfl⟩ _ _ (walk_back L X h.2)

theorem back_append {A : (ι → R) → Prop} {Q : ι → R} (M : List (ι → R)) :
    ∀ (L : List (ι → R)) (P : ι → R), Walk A P L Q → back P (L ++ M) = back Q M ++ back P L
  | [], P, h => by
    have e : P = Q := h
    subst e; exact (List.append_nil _).symm
  | X :: L, P, h => by
    show back X (L ++ M) ++ [P] = back Q M ++ (back X L ++ [P])
    rw [back_append M L X h.2, List.append_assoc]

theorem back_back {A : (ι → R) → Prop} {Q : ι → R} :
    ∀ (L : List (ι → R)) (P : ι → R), Walk A P L Q → back Q (back P L) = L
  | [], _, _ => rfl
  | X :: L, P, h => by
    show back Q (back X L ++ [P]) = X :: L
    rw [back_append [P] _ _ (walk_back L X h.2), back_back L X h.2]
    rfl

theorem deforms_left {A : (ι → R) → Prop} {Q : ι → R} {M N : List (ι → R)} (d : Deforms A Q M N) :
    ∀ (L : List (ι → R)) (P : ι → R), Walk A P L Q → Deforms A P (L ++ M) (L ++ N)
  | [], P, h => by
    have e : P = Q := h
    subst e; exact d
  | X :: L, P, h => .step (deforms_left d L X h.2)

theorem deforms_right {A : (ι → R) → Prop} {P : ι → R} {L M : List (ι → R)} (N : List (ι → R))
    (d : Deforms A P L M) : Deforms A P (L ++ N) (M ++ N) := by
  induction d with
  | refl => exact .refl _ _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | cut L t => exact .cut _ t
  | stay L p => exact .stay _ p
  | step _ ih => exact .step ih

/-- A play followed by the same play backwards deforms to rest. -/
theorem deforms_back {A : (ι → R) → Prop} {Q : ι → R} :
    ∀ (L : List (ι → R)) (P : ι → R), Walk A P L Q → Deforms A P (L ++ back P L) []
  | [], _, _ => .refl _ _
  | X :: L, P, h => by
    have e : (X :: L) ++ back P (X :: L) = X :: ((L ++ back X L) ++ [P]) := by
      show X :: (L ++ (back X L ++ [P])) = _
      rw [List.append_assoc]
    rw [e]
    have t : Tri A P X P := seg_tri h.1 (in3_fst _ _ _) (in3_snd _ _ _) (in3_fst _ _ _)
    exact .trans (.step (deforms_right [P] (deforms_back L X h.2))) (.trans (.cut [] t) (.stay [] (seg_left h.1)))

end Labels

/-! ## Cutting a label along a wall

A number that depends on the position in a straight way is called affine here. Its zero set is
a flat wall. A label that is good on both sides of the wall gives one that is good everywhere.
Every step that crosses the wall is first cut at the crossing point. -/

section Cells

variable {R : Type} [Fld R] {ι : Type} {G : Type} [Grp G]

/-- `φ` depends on the position in a straight way. -/
def Affine (φ : (ι → R) → R) : Prop :=
  ∀ a b c P Q T, a + b + c = 1 → φ (mix3 a b c P Q T) = a * φ P + b * φ Q + c * φ T

theorem affine_mix {φ : (ι → R) → R} (h : Affine φ) {a b : R} (e : a + b = 1) (P Q : ι → R) :
    φ (mix a b P Q) = a * φ P + b * φ Q := by
  rw [mix_eq, h a b 0 P Q Q (by lin)]; ring

/-- `P` and `Q` lie strictly on different sides of the wall of `φ`. -/
def Opp (φ : (ι → R) → R) (P Q : ι → R) : Prop := (0 < φ P ∧ φ Q < 0) ∨ (φ P < 0 ∧ 0 < φ Q)

/-- The point where the segment from `P` to `Q` crosses the wall of `φ`. -/
def cross (φ : (ι → R) → R) (P Q : ι → R) : ι → R :=
  mix (-(φ Q) * Fld.inv (φ P - φ Q)) (φ P * Fld.inv (φ P - φ Q)) P Q

theorem cross_spec {φ : (ι → R) → R} (h : Affine φ) {P Q : ι → R} (o : Opp φ P Q) :
    ∃ a b : R, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ cross φ P Q = mix a b P Q ∧ φ (cross φ P Q) = 0 := by
  have ne : φ P - φ Q ≠ 0 := by
    intro k
    rcases o with ⟨p, q⟩ | ⟨p, q⟩
    · exact (show False by lin)
    · exact (show False by lin)
  have e := Fld.mul_inv' _ ne
  have s : 0 ≤ -(φ Q) * Fld.inv (φ P - φ Q) ∧ 0 ≤ φ P * Fld.inv (φ P - φ Q) := by
    rcases o with ⟨p, q⟩ | ⟨p, q⟩
    · have i := le_of_lt (inv_pos (a := φ P - φ Q) (by lin))
      exact ⟨mul_nonneg (by lin) i, mul_nonneg (by lin) i⟩
    · have i := le_of_lt (inv_neg (a := φ P - φ Q) (by lin))
      have j : 0 ≤ -Fld.inv (φ P - φ Q) := by lin
      have k1 := mul_nonneg (a := φ Q) (by lin) j
      have k2 := mul_nonneg (a := -φ P) (by lin) j
      exact ⟨by lin only [k1], by lin only [k2]⟩
  have t : -(φ Q) * Fld.inv (φ P - φ Q) + φ P * Fld.inv (φ P - φ Q) = 1 := by lin only [e]
  refine ⟨_, _, s.1, s.2, t, rfl, ?_⟩
  show φ (mix _ _ P Q) = 0
  rw [affine_mix h t]; ring

open Classical in
/-- Cut a step where it crosses the wall of `φ`. -/
noncomputable def split (φ : (ι → R) → R) (l : (ι → R) → (ι → R) → G) (P Q : ι → R) : G :=
  if Opp φ P Q then l P (cross φ P Q) * l (cross φ P Q) Q else l P Q

theorem split_yes {φ : (ι → R) → R} {P Q : ι → R} (h : Opp φ P Q) (l : (ι → R) → (ι → R) → G) :
    split φ l P Q = l P (cross φ P Q) * l (cross φ P Q) Q := if_pos h
theorem split_no {φ : (ι → R) → R} {P Q : ι → R} (h : ¬ Opp φ P Q) (l : (ι → R) → (ι → R) → G) :
    split φ l P Q = l P Q := if_neg h

/-- `P` is on the side `s` of the wall of `φ` or on the wall. -/
def On (s : Bool) (φ : (ι → R) → R) (P : ι → R) : Prop := if s then 0 ≤ φ P else φ P ≤ 0

/-- `P` is strictly on the side `s` of the wall of `φ`. -/
def Str (s : Bool) (φ : (ι → R) → R) (P : ι → R) : Prop := if s then 0 < φ P else φ P < 0

/-- The part of `A` on one side of the wall. -/
def Side (s : Bool) (φ : (ι → R) → R) (A : (ι → R) → Prop) (P : ι → R) : Prop := A P ∧ On s φ P

theorem str_on {s : Bool} {φ : (ι → R) → R} {P : ι → R} (h : Str s φ P) : On s φ P := by
  cases s
  · exact le_of_lt (show φ P < 0 from h)
  · exact le_of_lt (show 0 < φ P from h)

theorem zero_on (s : Bool) {φ : (ι → R) → R} {P : ι → R} (h : φ P = 0) : On s φ P := by
  cases s
  · exact le_of_eq h
  · exact le_of_eq h.symm

theorem opp_str {φ : (ι → R) → R} {P Q : ι → R} (o : Opp φ P Q) : ∃ s, Str s φ P ∧ Str (!s) φ Q := by
  rcases o with ⟨p, q⟩ | ⟨p, q⟩
  · exact ⟨true, p, q⟩
  · exact ⟨false, p, q⟩

theorem str_opp {s : Bool} {φ : (ι → R) → R} {P Q : ι → R} (h : Str s φ P) (k : Str (!s) φ Q) : Opp φ P Q := by
  cases s
  · exact .inr ⟨h, k⟩
  · exact .inl ⟨h, k⟩

theorem on_or {φ : (ι → R) → R} (s : Bool) (P : ι → R) : On s φ P ∨ Str (!s) φ P := by
  cases s
  · rcases lt_or_ge (0 : R) (φ P) with k | k
    · exact .inr k
    · exact .inl k
  · rcases lt_or_ge (φ P) (0 : R) with k | k
    · exact .inr k
    · exact .inl k

theorem opp_symm {φ : (ι → R) → R} {P Q : ι → R} (o : Opp φ P Q) : Opp φ Q P := by
  rcases o with ⟨p, q⟩ | ⟨p, q⟩
  · exact .inr ⟨q, p⟩
  · exact .inl ⟨q, p⟩

theorem str_unique {s s' : Bool} {φ : (ι → R) → R} {P : ι → R} (h : Str s φ P) (k : Str s' φ P) : s = s' := by
  cases s <;> cases s'
  · rfl
  · exact absurd (lt_of_le_of_lt (le_of_lt (show φ P < 0 from h)) (show 0 < φ P from k)) (lt_irrefl _)
  · exact absurd (lt_of_le_of_lt (le_of_lt (show φ P < 0 from k)) (show 0 < φ P from h)) (lt_irrefl _)
  · rfl

theorem not_opp_on {s : Bool} {φ : (ι → R) → R} {P Q : ι → R} (h : Str s φ P) (k : ¬ Opp φ P Q) : On s φ Q :=
  (on_or s Q).elim id fun q => absurd (str_opp h q) k

theorem side_tri {φ : (ι → R) → R} (h : Affine φ) {A : (ι → R) → Prop} {P Q T X Y Z : ι → R} (t : Tri A P Q T)
    (hX : In3 P Q T X) (hY : In3 P Q T Y) (hZ : In3 P Q T Z) (s : Bool)
    (sX : On s φ X) (sY : On s φ Y) (sZ : On s φ Z) : Tri (Side s φ A) X Y Z := by
  intro a b c ha hb hc e
  refine ⟨tri_sub t hX hY hZ a b c ha hb hc e, ?_⟩
  unfold On at *
  rw [h a b c X Y Z e]
  cases s
  · simp only [Bool.false_eq_true, if_false] at *
    have f1 := mul_nonneg ha (show 0 ≤ -φ X by lin)
    have f2 := mul_nonneg hb (show 0 ≤ -φ Y by lin)
    have f3 := mul_nonneg hc (show 0 ≤ -φ Z by lin)
    lin only [f1, f2, f3]
  · simp only [if_true] at *
    exact add3_nonneg (mul_nonneg ha sX) (mul_nonneg hb sY) (mul_nonneg hc sZ)

/-- Three positions in a triangle have a common weak side if no two of them are opposite. -/
theorem same_side {φ : (ι → R) → R} {P Q T : ι → R} (h1 : ¬ Opp φ P Q) (h2 : ¬ Opp φ Q T) (h3 : ¬ Opp φ P T) :
    ∃ s, On s φ P ∧ On s φ Q ∧ On s φ T := by
  rcases on_or (φ := φ) true P with p | p
  · rcases on_or (φ := φ) true Q with q | q
    · rcases on_or (φ := φ) true T with t | t
      · exact ⟨true, p, q, t⟩
      · exact ⟨false, not_opp_on t (fun o => h3 (opp_symm o)), not_opp_on t (fun o => h2 (opp_symm o)), str_on t⟩
    · exact ⟨false, not_opp_on q (fun o => h1 (opp_symm o)), str_on q, not_opp_on q h2⟩
  · exact ⟨false, str_on p, not_opp_on p h1, not_opp_on p h3⟩

theorem cross_in {φ : (ι → R) → R} (h : Affine φ) {P Q : ι → R} (o : Opp φ P Q) {A B C : ι → R}
    (k : ∀ a b : R, 0 ≤ a → 0 ≤ b → a + b = 1 → In3 A B C (mix a b P Q)) :
    In3 A B C (cross φ P Q) ∧ ∀ s, On s φ (cross φ P Q) := by
  obtain ⟨a, b, ha, hb, e, f, z⟩ := cross_spec h o
  exact ⟨f ▸ k a b ha hb e, fun s => zero_on s z⟩

/-- A label that is good on both sides of a wall becomes good everywhere once every step is
cut at the wall. -/
theorem split_good {φ : (ι → R) → R} (h : Affine φ) {A : (ι → R) → Prop} {l : (ι → R) → (ι → R) → G}
    (g : ∀ s, Good (Side s φ A) l) : Good A (split φ l) := by
  intro P Q T t
  have iP := in3_fst P Q T
  have iQ := in3_snd P Q T
  have iT := in3_thd P Q T
  have m : ∀ (s : Bool) {X Y Z : ι → R}, In3 P Q T X → In3 P Q T Y → In3 P Q T Z → On s φ X → On s φ Y → On s φ Z →
      l X Y * l Y Z = l X Z := fun s _ _ _ a b c d e f => g s _ _ _ (side_tri h t a b c s d e f)
  have c12 := fun o : Opp φ P Q => cross_in h o (A := P) (B := Q) (C := T) (fun _ _ ha hb e => in3_12 P Q T ha hb e)
  have c23 := fun o : Opp φ Q T => cross_in h o (A := P) (B := Q) (C := T) (fun _ _ ha hb e => in3_23 P Q T ha hb e)
  have c13 := fun o : Opp φ P T => cross_in h o (A := P) (B := Q) (C := T) (fun _ _ ha hb e => in3_13 P Q T ha hb e)
  by_cases h1 : Opp φ P Q <;> by_cases h2 : Opp φ Q T <;> by_cases h3 : Opp φ P T
  · obtain ⟨s, p, q⟩ := opp_str h1
    obtain ⟨s', q', t1⟩ := opp_str h2
    obtain ⟨s'', p', t2⟩ := opp_str h3
    have e1 := str_unique q q'
    have e2 := str_unique p p'
    have e3 := str_unique t1 t2
    subst e1; subst e2
    cases s <;> exact absurd e3 (by decide)
  · obtain ⟨s, p, q⟩ := opp_str h1
    have t1 := not_opp_on p h3
    have hX := c12 h1
    have hY := c23 h2
    rw [split_yes h1, split_yes h2, split_no h3]
    generalize cross φ P Q = X at *
    generalize cross φ Q T = Y at *
    have a1 := m (!s) hX.1 iQ hY.1 (hX.2 _) (str_on q) (hY.2 _)
    have a2 := m s hX.1 hY.1 iT (hX.2 _) (hY.2 _) t1
    have a3 := m s iP hX.1 iT (str_on p) (hX.2 _) t1
    rw [← a3, ← a2, ← a1]; grp
  · obtain ⟨s, p, q⟩ := opp_str h1
    have t1 := not_opp_on q h2
    have hX := c12 h1
    have hY := c13 h3
    rw [split_yes h1, split_no h2, split_yes h3]
    generalize cross φ P Q = X at *
    generalize cross φ P T = Y at *
    have a1 := m (!s) hX.1 iQ iT (hX.2 _) (str_on q) t1
    have a2 := m s iP hX.1 hY.1 (str_on p) (hX.2 _) (hY.2 _)
    have a3 := m (!s) hX.1 hY.1 iT (hX.2 _) (hY.2 _) t1
    rw [← a2, Grp.mul_assoc, a1, ← a3]; grp
  · obtain ⟨s, p, q⟩ := opp_str h1
    have t1 := not_opp_on p h3
    have t2 := not_opp_on q h2
    have hX := c12 h1
    rw [split_yes h1, split_no h2, split_no h3]
    generalize cross φ P Q = X at *
    have a1 := m (!s) hX.1 iQ iT (hX.2 _) (str_on q) t2
    have a2 := m s iP hX.1 iT (str_on p) (hX.2 _) t1
    rw [Grp.mul_assoc, a1, a2]
  · obtain ⟨s, q, t1⟩ := opp_str h2
    have p := not_opp_on q (fun o => h1 (opp_symm o))
    have hX := c23 h2
    have hY := c13 h3
    rw [split_no h1, split_yes h2, split_yes h3]
    generalize cross φ Q T = X at *
    generalize cross φ P T = Y at *
    have a1 := m s iP iQ hX.1 p (str_on q) (hX.2 _)
    have a2 := m s iP hY.1 hX.1 p (hY.2 _) (hX.2 _)
    have a3 := m (!s) hY.1 hX.1 iT (hY.2 _) (hX.2 _) (str_on t1)
    rw [← Grp.mul_assoc, a1, ← a2, ← a3]; grp
  · obtain ⟨s, q, t1⟩ := opp_str h2
    have p := not_opp_on q (fun o => h1 (opp_symm o))
    have p' := not_opp_on t1 (fun o => h3 (opp_symm o))
    have hX := c23 h2
    rw [split_no h1, split_yes h2, split_no h3]
    generalize cross φ Q T = X at *
    have a1 := m s iP iQ hX.1 p (str_on q) (hX.2 _)
    have a2 := m (!s) iP hX.1 iT p' (hX.2 _) (str_on t1)
    rw [← Grp.mul_assoc, a1, a2]
  · obtain ⟨s, p, t1⟩ := opp_str h3
    have q := not_opp_on p h1
    have q' := not_opp_on t1 (fun o => h2 (opp_symm o))
    have hY := c13 h3
    rw [split_no h1, split_no h2, split_yes h3]
    generalize cross φ P T = Y at *
    have a1 := m s iP iQ hY.1 (str_on p) q (hY.2 _)
    have a2 := m (!s) iQ hY.1 iT q' (hY.2 _) (str_on t1)
    rw [← a1, ← a2]; grp
  · obtain ⟨s, p, q, t1⟩ := same_side h1 h2 h3
    rw [split_no h1, split_no h2, split_no h3]
    exact m s iP iQ iT p q t1

end Cells

/-! ## Spaces made of cells

A cell is the set of positions where finitely many affine numbers are not negative. Suppose
that finitely many cells cover the space `A`. A label that is good inside each cell then gives
a label that is good on all of `A`. This is what makes the loops of `A` computable. -/

section Cover

variable {R : Type} [Fld R] {ι : Type} {G : Type} [Grp G] {κ : Type}

/-- The position `P` lies in the cell given by the list `C`. -/
def In (C : List ((ι → R) → R)) (P : ι → R) : Prop := ∀ φ ∈ C, 0 ≤ φ P

theorem in_tri {C : List ((ι → R) → R)} (aff : ∀ φ ∈ C, Affine φ) {P Q T : ι → R}
    (hP : In C P) (hQ : In C Q) (hT : In C T) : Tri (In C) P Q T := by
  intro a b c ha hb hc e φ hφ
  rw [aff φ hφ a b c P Q T e]
  exact add3_nonneg (mul_nonneg ha (hP φ hφ)) (mul_nonneg hb (hQ φ hφ)) (mul_nonneg hc (hT φ hφ))

theorem in_seg {C : List ((ι → R) → R)} (aff : ∀ φ ∈ C, Affine φ) {P Q : ι → R}
    (hP : In C P) (hQ : In C Q) : Seg (In C) P Q := seg_iff.2 (in_tri aff hP hQ hQ)

theorem third : ∃ t : R, 0 < t ∧ t + t + t = 1 := by
  have e := Fld.mul_inv' (3 : R) (fun k => ne_of_lt (nat_pos 2) k.symm)
  exact ⟨Fld.inv 3, inv_pos (nat_pos 2), by lin only [e]⟩

/-- The part of `A` in one cell. -/
def Part (A : (ι → R) → Prop) (C : List ((ι → R) → R)) (P : ι → R) : Prop := A P ∧ In C P

theorem part_tri {A : (ι → R) → Prop} {C : List ((ι → R) → R)} (aff : ∀ φ ∈ C, Affine φ) {P Q T : ι → R}
    (t : Tri A P Q T) (hP : In C P) (hQ : In C Q) (hT : In C T) : Tri (Part A C) P Q T :=
  fun a b c ha hb hc e => ⟨t a b c ha hb hc e, in_tri aff hP hQ hT a b c ha hb hc e⟩

/-- If no number of the cells changes its sign on `B`, then a filled triangle in `B` lies in
one cell. -/
theorem in_one_cell {C : κ → List ((ι → R) → R)} {N : κ → Prop} (aff : ∀ k, ∀ φ ∈ C k, Affine φ)
    {B : (ι → R) → Prop} (cov : ∀ P, B P → ∃ k, N k ∧ In (C k) P)
    (con : ∀ k, N k → ∀ φ ∈ C k, ∃ s, ∀ P, B P → On s φ P) {P Q T : ι → R} (t : Tri B P Q T) :
    ∃ k, N k ∧ In (C k) P ∧ In (C k) Q ∧ In (C k) T := by
  obtain ⟨r, r0, r1⟩ := third (R := R)
  have rr := le_of_lt r0
  obtain ⟨k, hk, hX⟩ := cov _ (t r r r rr rr rr r1)
  have key : ∀ φ ∈ C k, 0 ≤ φ P ∧ 0 ≤ φ Q ∧ 0 ≤ φ T := by
    intro φ hφ
    obtain ⟨s, hs⟩ := con k hk φ hφ
    have p := hs P (tri_mem t (in3_fst _ _ _))
    have q := hs Q (tri_mem t (in3_snd _ _ _))
    have u := hs T (tri_mem t (in3_thd _ _ _))
    have x := hX φ hφ
    rw [aff k φ hφ r r r P Q T r1] at x
    cases s
    · have p' : φ P ≤ 0 := p
      have q' : φ Q ≤ 0 := q
      have u' : φ T ≤ 0 := u
      have sum : 0 ≤ φ P + φ Q + φ T := by
        rcases lt_or_ge (φ P + φ Q + φ T) 0 with w | w
        · have z := mul_lt_left r0 w
          exact (show False by lin only [z, x]).elim
        · exact w
      exact ⟨by lin, by lin, by lin⟩
    · exact ⟨p, q, u⟩
  exact ⟨k, hk, fun φ h => (key φ h).1, fun φ h => (key φ h).2.1, fun φ h => (key φ h).2.2⟩

/-- Cut a label along a list of walls. -/
noncomputable def lift (Φ : List ((ι → R) → R)) (l : (ι → R) → (ι → R) → G) : (ι → R) → (ι → R) → G := Φ.foldr split l

theorem side_con {C : κ → List ((ι → R) → R)} {N : κ → Prop} {φ : (ι → R) → R} {Φ : List ((ι → R) → R)}
    {B : (ι → R) → Prop} (con : ∀ k, N k → ∀ ψ ∈ C k, ψ ∈ φ :: Φ ∨ ∃ s, ∀ P, B P → On s ψ P) (s : Bool) :
    ∀ k, N k → ∀ ψ ∈ C k, ψ ∈ Φ ∨ ∃ s', ∀ P, Side s φ B P → On s' ψ P := by
  intro k hk ψ hψ
  rcases con k hk ψ hψ with e | ⟨s', h⟩
  · rcases List.mem_cons.1 e with e | e
    · subst e; exact .inr ⟨s, fun P h => h.2⟩
    · exact .inl e
  · exact .inr ⟨s', fun P q => h P q.1⟩

theorem lift_good {C : κ → List ((ι → R) → R)} {N : κ → Prop} (aff : ∀ k, ∀ φ ∈ C k, Affine φ)
    {A : (ι → R) → Prop} (cov : ∀ P, A P → ∃ k, N k ∧ In (C k) P)
    {l : (ι → R) → (ι → R) → G} (g : ∀ k, N k → Good (Part A (C k)) l) :
    ∀ (Φ : List ((ι → R) → R)) (B : (ι → R) → Prop), (∀ φ ∈ Φ, Affine φ) → (∀ P, B P → A P) →
      (∀ k, N k → ∀ φ ∈ C k, φ ∈ Φ ∨ ∃ s, ∀ P, B P → On s φ P) → Good B (lift Φ l)
  | [], B, _, sub, con => by
    intro P Q T t
    obtain ⟨k, hk, p, q, u⟩ := in_one_cell aff (fun P h => cov P (sub P h))
      (fun k hk φ hφ => (con k hk φ hφ).resolve_left (List.not_mem_nil φ)) t
    exact g k hk P Q T (part_tri (aff k) (tri_mono sub t) p q u)
  | φ :: Φ, B, a, sub, con =>
    split_good (a φ (.head _)) fun s =>
      lift_good aff cov g Φ (Side s φ B) (fun ψ h => a ψ (.tail _ h)) (fun P h => sub P h.1) (side_con con s)

theorem lift_eq {A : (ι → R) → Prop} {C : List ((ι → R) → R)} (aff : ∀ φ ∈ C, Affine φ) {l : (ι → R) → (ι → R) → G}
    (g : Good (Part A C) l) : ∀ (Φ : List ((ι → R) → R)) (P Q : ι → R), (∀ φ ∈ Φ, Affine φ) → Seg A P Q →
      In C P → In C Q → lift Φ l P Q = l P Q
  | [], _, _, _, _, _, _ => rfl
  | φ :: Φ, P, Q, a, s, hP, hQ => by
    have ih := fun X Y => lift_eq aff g Φ X Y (fun ψ h => a ψ (.tail _ h))
    show split φ (lift Φ l) P Q = l P Q
    by_cases o : Opp φ P Q
    · obtain ⟨u, v, hu, hv, e, f, _⟩ := cross_spec (a φ (.head _)) o
      have t := seg_iff.1 s
      have iX : In3 P Q Q (cross φ P Q) := f ▸ in3_12 _ _ _ hu hv e
      have hX : In C (cross φ P Q) := f ▸ in_seg aff hP hQ u v hu hv e
      have i1 := in3_fst P Q Q
      have i2 := in3_snd P Q Q
      rw [split_yes o, ih _ _ (tri_seg t i1 iX) hP hX, ih _ _ (tri_seg t iX i2) hX hQ]
      exact g _ _ _ (part_tri aff (tri_sub t i1 iX i2) hP hX hQ)
    · rw [split_no o, ih _ _ s hP hQ]

/-- **The cell theorem.** A label that is good inside each of finitely many cells agrees inside
the cells with one that is good on everything that they cover. -/
theorem cells_good {C : κ → List ((ι → R) → R)} {N : κ → Prop} (aff : ∀ k, ∀ φ ∈ C k, Affine φ)
    {names : List κ} (fin : ∀ k, N k → k ∈ names)
    {A : (ι → R) → Prop} (cov : ∀ P, A P → ∃ k, N k ∧ In (C k) P) {l : (ι → R) → (ι → R) → G}
    (g : ∀ k, N k → Good (Part A (C k)) l) :
    ∃ L : (ι → R) → (ι → R) → G, Good A L ∧
      ∀ k, N k → ∀ P Q, Seg A P Q → In (C k) P → In (C k) Q → L P Q = l P Q := by
  have a : ∀ φ ∈ names.bind C, Affine φ := by
    intro φ h
    obtain ⟨k, _, hφ⟩ := List.mem_bind.1 h
    exact aff k φ hφ
  exact ⟨lift (names.bind C) l,
    lift_good aff cov g _ A a (fun _ h => h) (fun k hk φ hφ => .inl (List.mem_bind.2 ⟨k, fin k hk, hφ⟩)),
    fun k hk P Q s hP hQ => lift_eq (aff k) (g k hk) _ P Q a s hP hQ⟩

/-- A relation that holds inside the cells and that can be put together at a point of a
segment holds for every segment. -/
theorem cells_seg {C : κ → List ((ι → R) → R)} {N : κ → Prop} (aff : ∀ k, ∀ φ ∈ C k, Affine φ)
    {names : List κ} (fin : ∀ k, N k → k ∈ names)
    {A : (ι → R) → Prop} (cov : ∀ P, A P → ∃ k, N k ∧ In (C k) P) {D : (ι → R) → (ι → R) → Prop}
    (one : ∀ k, N k → ∀ P Q, Seg A P Q → In (C k) P → In (C k) Q → D P Q)
    (two : ∀ P X Q, Seg A P Q → In3 P Q Q X → D P X → D X Q → D P Q) {P Q : ι → R} (h : Seg A P Q) : D P Q := by
  have main : ∀ (Φ : List ((ι → R) → R)) (B : (ι → R) → Prop), (∀ P, B P → A P) → (∀ φ ∈ Φ, Affine φ) →
      (∀ k, N k → ∀ φ ∈ C k, φ ∈ Φ ∨ ∃ s, ∀ P, B P → On s φ P) → ∀ P Q, Seg B P Q → D P Q := by
    intro Φ
    induction Φ with
    | nil =>
      intro B sub _ con P Q h
      obtain ⟨k, hk, p, q, _⟩ := in_one_cell aff (fun P h => cov P (sub P h))
        (fun k hk φ hφ => (con k hk φ hφ).resolve_left (List.not_mem_nil φ)) (seg_iff.1 h)
      exact one k hk P Q (fun u v hu hv e => sub _ (h u v hu hv e)) p q
    | cons φ Φ ih =>
      intro B sub a con P Q h
      have ih' := fun s => ih (Side s φ B) (fun P h => sub P h.1) (fun ψ h => a ψ (.tail _ h)) (side_con con s)
      have af := a φ (.head _)
      have t := seg_iff.1 h
      by_cases o : Opp φ P Q
      · obtain ⟨s, p, q⟩ := opp_str o
        have hX := cross_in af o (A := P) (B := Q) (C := Q) (fun _ _ ha hb e => in3_12 P Q Q ha hb e)
        refine two P _ Q (fun u v hu hv e => sub _ (h u v hu hv e)) hX.1 (ih' s _ _ ?_) (ih' (!s) _ _ ?_)
        · exact seg_iff.2 (side_tri af t (in3_fst _ _ _) hX.1 hX.1 s (str_on p) (hX.2 _) (hX.2 _))
        · exact seg_iff.2 (side_tri af t hX.1 (in3_snd _ _ _) (in3_snd _ _ _) (!s) (hX.2 _) (str_on q) (str_on q))
      · obtain ⟨s, p, q, _⟩ := same_side o (fun o' => by rcases o' with ⟨x, y⟩ | ⟨x, y⟩ <;> exact lt_irrefl _ (lt_of_lt_of_le x (le_of_lt y))) o
        exact ih' s _ _ (seg_iff.2 (side_tri af t (in3_fst _ _ _) (in3_snd _ _ _) (in3_snd _ _ _) s p q q))
  refine main (names.bind C) A (fun _ h => h) ?_ (fun k hk φ hφ => .inl (List.mem_bind.2 ⟨k, fin k hk, hφ⟩)) P Q h
  intro φ h
  obtain ⟨k, _, hφ⟩ := List.mem_bind.1 h
  exact aff k φ hφ

end Cover

/-! ## The group of closed plays -/

section Loops

variable {R : Type} [Fld R] {ι : Type}

/-- The closed plays at `b`. -/
def Closed (A : (ι → R) → Prop) (b : ι → R) : Type := { L : List (ι → R) // Walk A b L b }

instance closedSetoid (A : (ι → R) → Prop) (b : ι → R) : Setoid (Closed A b) :=
  ⟨fun L M => Deforms A b L.1 M.1, fun _ => .refl _ _, .symm, .trans⟩

/-- The closed plays at `b` up to deformation. -/
def Loops (A : (ι → R) → Prop) (b : ι → R) : Type := Quotient (closedSetoid A b)

variable {A : (ι → R) → Prop} {b : ι → R}

/-- The class of a closed play. -/
def cls (L : List (ι → R)) (h : Walk A b L b) : Loops A b := Quotient.mk (closedSetoid A b) ⟨L, h⟩

theorem cls_eq {L M : List (ι → R)} {h : Walk A b L b} {k : Walk A b M b} (d : Deforms A b L M) :
    cls L h = cls M k := Quotient.sound (s := closedSetoid A b) d

theorem eq_of_cls {L M : List (ι → R)} {h : Walk A b L b} {k : Walk A b M b} (e : cls L h = cls M k) :
    Deforms A b L M := Quotient.exact (s := closedSetoid A b) e

theorem deforms_back' {P Q : ι → R} {L : List (ι → R)} (h : Walk A P L Q) : Deforms A Q (back P L ++ L) [] := by
  have k := deforms_back _ _ (walk_back L P h)
  rwa [back_back L P h] at k

theorem deforms_append {P Q : ι → R} {L M L' M' : List (ι → R)} (h : Walk A P L Q)
    (d : Deforms A P L L') (e : Deforms A Q M M') : Deforms A P (L ++ M) (L' ++ M') :=
  .trans (deforms_left e L P h) (deforms_right M' d)

theorem deforms_backs {P Q : ι → R} {L M : List (ι → R)} (h : Walk A P L Q) (k : Walk A P M Q) (d : Deforms A P L M) :
    Deforms A Q (back P L) (back P M) := by
  have hb := walk_back L P h
  have s1 : Deforms A Q (back P L ++ (M ++ back P M)) (back P L ++ []) := deforms_left (deforms_back M P k) _ _ hb
  have s2 : Deforms A Q (back P L ++ (L ++ back P M)) (back P L ++ (M ++ back P M)) :=
    deforms_left (deforms_right _ d) _ _ hb
  have s3 : Deforms A Q ((back P L ++ L) ++ back P M) ([] ++ back P M) := deforms_right _ (deforms_back' h)
  rw [List.append_nil] at s1
  rw [List.append_assoc] at s3
  exact .trans (.symm s1) (.trans (.symm s2) s3)

def loopMul : Loops A b → Loops A b → Loops A b :=
  Quotient.lift₂ (s₁ := closedSetoid A b) (s₂ := closedSetoid A b)
    (fun L M => cls (L.1 ++ M.1) (walk_append M.2 L.1 b L.2))
    (fun L _ _ _ h k => cls_eq (deforms_append L.2 h k))

def loopInv : Loops A b → Loops A b :=
  Quotient.lift (s := closedSetoid A b) (fun L => cls (back b L.1) (walk_back L.1 b L.2))
    (fun L M h => cls_eq (deforms_backs L.2 M.2 h))

/-- The closed plays form a group. One play is followed by the other. -/
instance : Grp (Loops A b) where
  mul := loopMul
  one := cls [] rfl
  inv := loopInv
  mul_assoc' := by
    intro x y z
    induction x using Quotient.inductionOn; induction y using Quotient.inductionOn; induction z using Quotient.inductionOn
    refine cls_eq ?_
    rw [List.append_assoc]; exact .refl _ _
  one_mul' := by
    intro x
    induction x using Quotient.inductionOn
    exact cls_eq (.refl _ _)
  mul_one' := by
    intro x
    induction x using Quotient.inductionOn
    refine cls_eq ?_
    rw [List.append_nil]; exact .refl _ _
  inv_mul' := by
    intro x
    induction x using Quotient.inductionOn with | h L => ?_
    exact cls_eq (deforms_back' L.2)
  mul_inv' := by
    intro x
    induction x using Quotient.inductionOn with | h L => ?_
    exact cls_eq (deforms_back L.1 b L.2)

theorem cls_mul {L M : List (ι → R)} (h : Walk A b L b) (k : Walk A b M b) :
    cls L h * cls M k = cls (L ++ M) (walk_append k L b h) := rfl

theorem cls_nil : cls (A := A) (b := b) [] rfl = 1 := rfl

open Classical in
/-- A fixed play from `b` to each position that can be reached. -/
noncomputable def home (A : (ι → R) → Prop) (b P : ι → R) : List (ι → R) :=
  if h : ∃ L, Walk A b L P then Classical.choose h else []

theorem home_walk {P : ι → R} (h : ∃ L, Walk A b L P) : Walk A b (home A b P) P := by
  unfold home
  rw [dif_pos h]
  exact Classical.choose_spec h

open Classical in
/-- The label of a step is the closed play that goes to its start, takes it and comes back. -/
noncomputable def stepLoop (A : (ι → R) → Prop) (b P Q : ι → R) : Loops A b :=
  if h : (∃ L, Walk A b L P) ∧ Seg A P Q then
    cls (home A b P ++ Q :: back b (home A b Q))
      (walk_append (M := Q :: back b (home A b Q))
        ⟨h.2, walk_back _ _ (home_walk (h.1.elim fun L k => ⟨L ++ [Q], walk_append (M := [Q]) ⟨h.2, rfl⟩ L b k⟩))⟩ _ b (home_walk h.1))
  else 1

theorem reach_step {P Q : ι → R} (h : ∃ L, Walk A b L P) (s : Seg A P Q) : ∃ L, Walk A b L Q :=
  h.elim fun L k => ⟨L ++ [Q], walk_append (M := [Q]) ⟨s, rfl⟩ L b k⟩

theorem stepLoop_good : Good A (stepLoop A b) := by
  intro P Q T t
  have sPQ := tri_seg t (in3_fst _ _ _) (in3_snd _ _ _)
  have sQT := tri_seg t (in3_snd _ _ _) (in3_thd _ _ _)
  have sPT := tri_seg t (in3_fst _ _ _) (in3_thd _ _ _)
  by_cases h : ∃ L, Walk A b L P
  · have hQ := reach_step h sPQ
    unfold stepLoop
    rw [dif_pos ⟨h, sPQ⟩, dif_pos ⟨hQ, sQT⟩, dif_pos ⟨h, sPT⟩, cls_mul]
    refine cls_eq ?_
    have e1 : Deforms A Q (back b (home A b Q) ++ (home A b Q ++ T :: back b (home A b T))) (T :: back b (home A b T)) := by
      rw [← List.append_assoc]
      exact deforms_right _ (deforms_back' (home_walk hQ))
    have e2 : Deforms A P (Q :: (back b (home A b Q) ++ (home A b Q ++ T :: back b (home A b T)))) (T :: back b (home A b T)) :=
      .trans (.step e1) (.cut _ t)
    rw [List.append_assoc]
    exact deforms_left e2 _ _ (home_walk h)
  · have hQ : ¬ ∃ L, Walk A b L Q := fun k => h (reach_step k (seg_symm sPQ))
    unfold stepLoop
    rw [dif_neg (fun k => h k.1), dif_neg (fun k => hQ k.1), dif_neg (fun k => h k.1)]
    exact Grp.one_mul _

theorem total_stepLoop {Q : ι → R} (r : ∃ L, Walk A b L Q) : ∀ (L : List (ι → R)) (P : ι → R) (h : Walk A P L Q) (k : ∃ L, Walk A b L P),
    total (stepLoop A b) P L = cls (home A b P ++ (L ++ back b (home A b Q)))
      (walk_append (walk_append (walk_back _ _ (home_walk r)) L P h) _ b (home_walk k))
  | [], P, h, k => by
    have e : P = Q := h
    subst e
    exact (cls_eq (deforms_back _ _ (home_walk k))).symm
  | X :: L, P, h, k => by
    have kX := reach_step k h.1
    show stepLoop A b P X * total (stepLoop A b) X L = _
    rw [total_stepLoop r L X h.2 kX]
    unfold stepLoop
    rw [dif_pos ⟨k, h.1⟩, cls_mul]
    refine cls_eq ?_
    rw [List.append_assoc]
    refine deforms_left ?_ _ _ (home_walk k)
    refine .step ?_
    show Deforms A X (back b (home A b X) ++ (home A b X ++ (L ++ back b (home A b Q)))) (L ++ back b (home A b Q))
    rw [← List.append_assoc]
    exact deforms_right _ (deforms_back' (home_walk kX))

/-- The product of the step labels along a closed play is conjugate to the play itself. -/
theorem total_closed {L M : List (ι → R)} (h : Walk A b L b) (k : Walk A b M b)
    (e : total (stepLoop A b) b L = total (stepLoop A b) b M) : Deforms A b L M := by
  have r : ∃ L, Walk A b L b := ⟨[], rfl⟩
  have hb := home_walk r
  rw [total_stepLoop r L b h r, total_stepLoop r M b k r] at e
  have d := eq_of_cls e
  have cut : ∀ {N : List (ι → R)}, Walk A b N b →
      Deforms A b (back b (home A b b) ++ ((home A b b ++ (N ++ back b (home A b b))) ++ home A b b)) N := by
    intro N w
    have a1 : Deforms A b ((back b (home A b b) ++ home A b b) ++ (N ++ (back b (home A b b) ++ home A b b))) ([] ++ (N ++ [])) :=
      deforms_append (walk_append hb _ _ (walk_back _ _ hb)) (deforms_back' hb) (deforms_left (deforms_back' hb) _ _ w)
    rw [List.append_nil] at a1
    simp only [List.append_assoc] at a1 ⊢
    exact a1
  exact .trans (.symm (cut h)) (.trans (deforms_left (deforms_right _ d) _ _ (walk_back _ _ hb)) (cut k))

end Loops


/-! ## The free positions of the loose part

These definitions are the ones of `OneBody.lean`. The theorem `free_iff` there says that the
explicit list of contacts leaves exactly the positions in `Space` free. -/

section Plan

variable {R : Type} [Num R]

/-- A position of the loose body close to its setup position. The body is shifted by
`(x, y, d) / N` and turned by the small vector `(w1, w2, w3) / N`. The number `N` is a
common denominator. -/
structure Pose (R : Type) where
  x : R
  y : R
  d : R
  w1 : R
  w2 : R
  w3 : R

/-- Column `c` lies under a room. -/
def isRoom (m c : Nat) : Bool := c % (m+2) != 0

/-- The room above column `c`, counted from zero. -/
def roomOf (m c : Nat) : Nat := (c-1) / (m+2)

/-- The column that carries step `j` of room `p`. -/
def col (m j p : Nat) : Nat := p * (m+2) + 1 + j

/-- Page `j` opens the room above column `c`. -/
def isOpen (m : Nat) (S : Nat → Nat → Bool) (j c : Nat) : Bool := isRoom m c && S j (roomOf m c)

/-- Height of the top side of the hall at the line `x = c`. -/
def top (m c : Nat) : R := -(nat ((c-1) % (m+2)) * (nat ((c-1) % (m+2)) - 1))

/-- Height of the bottom side of the hall. -/
def bottom (m : Nat) : R := -(nat m * (nat m + 1)) - 2

/-- Height of the top side over column `c`, times `N`. It is straight between the values
`T c` and `T (c+1)`. -/
def height (T : Nat → R) (N : R) (c : Nat) (x : R) : R := T c * N + (T (c+1) - T c) * (x - nat c * N)

/-- The point `(x, y) / N` lies in the closed union of the hall and the open rooms. The
columns are `0, ..., K`. -/
def Inside (K : Nat) (T : Nat → R) (bot : R) (op : Nat → Bool) (N x y : R) : Prop :=
  bot * N ≤ y ∧ ∃ c, c ≤ K ∧ nat c * N ≤ x ∧ x ≤ (nat c + 1) * N ∧
    (y ≤ height T N c x ∨ (op c = true ∧ y ≤ N))

/-- The point `(x, y) / N` lies on a wall. The walls are the bottom, the top side of the
hall, the tops of the rooms, the two ends of the hall, and the sides of the rooms. -/
def Wall (K : Nat) (T : Nat → R) (bot : R) (room : Nat → Bool) (N x y : R) : Prop :=
  (∃ c, c ≤ K ∧ nat c * N ≤ x ∧ x ≤ (nat c + 1) * N ∧
    (y = bot * N ∨ y = height T N c x ∨ (room c = true ∧ y = N))) ∨
  ((x = 0 ∨ x = (nat K + 1) * N) ∧ bot * N ≤ y ∧ y ≤ 0) ∨
  (∃ c, c < K ∧ room c ≠ room (c+1) ∧ x = (nat c + 1) * N ∧ T (c+1) * N ≤ y ∧ y ≤ N)

/-- The point is in the hall or in a room that page `j` opens. -/
def InPage (n m : Nat) (S : Nat → Nat → Bool) (j : Nat) (N x y : R) : Prop :=
  Inside (n * (m+2)) (top m) (bottom m) (isOpen m S j) N x y

/-- The point is on a wall of the plan. -/
def OnWall (n m : Nat) (N x y : R) : Prop := Wall (n * (m+2)) (top m) (bottom m) (isRoom m) N x y

/-- The tilt of the body shows page `j`. The reading `(x + w2, y - w1)` is the height
times the page point `(j, 1 - j^2)`. -/
def OnPage (j : Nat) (P : Pose R) : Prop :=
  P.x + P.w2 = nat j * P.d ∧ P.y - P.w1 = (1 - nat j * nat j) * P.d

/-- The patch that one window takes out of step `j` of room `p`. With `c` the column of this
step, the center of the patch is `x = c + 1/2`, `y = -j^2`, `d = 1/2`. -/
def Hole (m j p : Nat) (N : R) (P : Pose R) : Prop :=
  let E : R := 8 * ((nat m + 1) * (nat m + 1))
  let q : R := 4 * (nat m + 1)
  let c : Nat := col m j p
  let a1 : R := E * (2 * P.x - (2 * nat c + 1) * N) + 2 * nat j * (N - 2 * P.d)
  let a2 : R := 2 * E * (P.y + nat j * nat j * N) + N - 2 * P.d
  nat c * N ≤ P.x ∧ P.x ≤ (nat c + 1) * N ∧ P.y = height (top m) N c P.x ∧
  q * a1 < 2 * N ∧ -(2 * N) < q * a1 ∧ q * a2 < 2 * N ∧ -(2 * N) < q * a2 ∧
  2 * E * q * P.d < (E * q + 2) * N

/-- The positions that should stay free. At height `0` the point is on a wall. Above that
the tilt shows one page `j`, and the point stays in the hall and the rooms which this page
opens. At full height it may be anywhere there. Below that it is on a wall, and not in a
hole that this page cuts into the wall. -/
def Space (n m : Nat) (S : Nat → Nat → Bool) (N : R) (P : Pose R) : Prop :=
  P.y + 2 * P.w3 = 0 ∧
  ((P.d = 0 ∧ P.x + P.w2 = 0 ∧ P.y - P.w1 = 0 ∧ OnWall n m N P.x P.y) ∨
   ∃ j, j ≤ m ∧ 0 < P.d ∧ P.d ≤ N ∧ OnPage j P ∧ InPage n m S j N P.x P.y ∧
     (P.d = N ∨ (OnWall n m N P.x P.y ∧ ∀ p, p < n → S j p = true → ¬ Hole m j p N P)))

theorem all_nil {α : Type} {p : α → Prop} : (∀ x ∈ ([] : List α), p x) ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => absurd h (List.not_mem_nil _)⟩

theorem le_trans {a b c : R} (h : a ≤ b) (g : b ≤ c) : a ≤ c := Num.le_trans' _ _ _ h g

theorem nat_succ (n : Nat) : (nat (n+1) : R) = nat n + 1 := by rw [one_eq]; rfl

theorem nat_le {a b : Nat} (h : a ≤ b) : (nat a : R) ≤ nat b := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  have e := nat_nonneg (R := R) k
  rw [nat_add]
  lin

theorem nat_lt {a b : Nat} (h : a < b) : (nat a : R) + 1 ≤ nat b := by
  have e := nat_le (R := R) (Nat.succ_le_of_lt h)
  rw [nat_succ] at e
  exact e

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases Num.le_total' (0 : R) a with h | h
  · exact mul_nonneg h h
  · have g : 0 ≤ -a := by lin
    lin [mul_nonneg g g]


theorem nat_zero : (nat 0 : R) = 0 := rfl

/-- The top side of the hall stays between the bottom and height zero. -/
theorem top_bounds (m c : Nat) : (bottom m : R) + 1 ≤ top m c ∧ (top m c : R) ≤ 0 := by
  have h : (c-1) % (m+2) ≤ m + 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  unfold top bottom
  generalize (c-1) % (m+2) = i at h
  have h1 := nat_le (R := R) h
  rw [nat_succ] at h1
  have h0 := nat_nonneg (R := R) i
  have m0 := nat_nonneg (R := R) m
  constructor
  · have p := mul_nonneg (sub_nonneg h1) (show (0 : R) ≤ nat m + nat i by lin only [h0, m0])
    lin only [p]
  · rcases Nat.eq_zero_or_pos i with z | z
    · subst z
      rw [nat_zero]
      lin
    · have g := nat_lt (R := R) z
      rw [nat_zero] at g
      have p := mul_nonneg h0 (show (0 : R) ≤ nat i - 1 by lin only [g])
      lin only [p]

theorem isRoom_zero (m : Nat) : isRoom m 0 = false := by simp [isRoom]
theorem isRoom_last (n m : Nat) : isRoom m (n * (m+2)) = false := by simp [isRoom]
theorem isOpen_zero (m : Nat) (S : Nat → Nat → Bool) (j : Nat) : isOpen m S j 0 = false := by
  simp [isOpen, isRoom_zero]
theorem isOpen_last (n m : Nat) (S : Nat → Nat → Bool) (j : Nat) :
    isOpen m S j (n * (m+2)) = false := by
  simp [isOpen, isRoom_last]

theorem col_mod {m j p : Nat} (hj : j ≤ m) : (col m j p - 1) % (m+2) = j := by
  have e : col m j p - 1 = j + p * (m+2) := by unfold col; omega
  rw [e, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem col_mod' {m j p : Nat} (hj : j ≤ m) : col m j p % (m+2) = j + 1 := by
  have e : col m j p = (j + 1) + p * (m+2) := by unfold col; omega
  rw [e, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem col_lt {n m j p : Nat} (hj : j ≤ m) (hp : p < n) : col m j p < n * (m+2) := by
  have e := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at e
  unfold col
  omega

/-- Over step `j` the top side of the hall is the line with normal `(2j, 1)` through the
middle point `(c + 1/2, -j^2)`. -/
theorem step_height {m j p : Nat} (hj : j ≤ m) (N x : R) :
    height (top m) N (col m j p) x =
      -(nat j * nat j * N) - nat j * (2 * x - (2 * nat (col m j p) + 1) * N) := by
  have e1 : (top m (col m j p) : R) = -(nat j * (nat j - 1)) := by
    unfold top; rw [col_mod hj]
  have e2 : (top m (col m j p + 1) : R) = -((nat j + 1) * nat j) := by
    unfold top
    rw [Nat.add_sub_cancel, col_mod' hj, nat_succ]
    ring
  unfold height
  rw [e1, e2]
  ring

end Plan

section Points

variable {R : Type} [Fld R] {n m : Nat} {S : Nat → Nat → Bool}

/-- The six coordinates of a position. -/
inductive Co
  | x | y | d | w1 | w2 | w3

def pose (P : Co → R) : Pose R := ⟨P .x, P .y, P .d, P .w1, P .w2, P .w3⟩

/-- The free positions. The common denominator is `1`, since `R` has fractions. -/
def Free (n m : Nat) (S : Nat → Nat → Bool) (P : Co → R) : Prop := Space n m S 1 (pose P)

/-- The position on page `j` with the point `(x, y)` at height `d`. -/
def pt (j : Nat) (x y d : R) : Co → R
  | .x => x
  | .y => y
  | .d => d
  | .w1 => y - (1 - nat j * nat j) * d
  | .w2 => nat j * d - x
  | .w3 => -half y

theorem pt_low (i j : Nat) (x y : R) : pt i x y 0 = pt j x y 0 := by
  funext k; cases k <;> first | rfl | exact (by ring : _ = _) | skip
  · show y - (1 - nat i * nat i) * 0 = y - (1 - nat j * nat j) * 0; ring
  · show nat i * 0 - x = nat j * 0 - x; ring

/-- The top side of the hall over column `c`. -/
def ceil (m c : Nat) (x : R) : R := height (top m) 1 c x

theorem ceil_eq (m c : Nat) (x : R) : ceil m c x = (top m (c+1) - top m c) * x + (top m c - (top m (c+1) - top m c) * nat c) := by
  unfold ceil height; ring

theorem ceil_left (m c : Nat) : ceil m c (nat c : R) = top m c := by unfold ceil height; ring
theorem ceil_right (m c : Nat) : ceil m c (nat c + 1 : R) = top m (c+1) := by unfold ceil height; ring

theorem ceil_bounds (m c : Nat) {x : R} (h1 : nat c ≤ x) (h2 : x ≤ nat c + 1) :
    bottom m + 1 ≤ ceil m c x ∧ ceil m c x ≤ 0 := by
  have a := top_bounds (R := R) m c
  have b := top_bounds (R := R) m (c+1)
  have s1 := sub_nonneg h1
  have s2 := sub_nonneg h2
  have e := ceil_eq m c x
  constructor
  · lin only [e, mul_nonneg (sub_nonneg a.1) s2, mul_nonneg (sub_nonneg b.1) s1]
  · lin only [e, mul_nonneg (sub_nonneg a.2) s2, mul_nonneg (sub_nonneg b.2) s1]

theorem tie_half (y : R) : y + 2 * -half y = 0 := by lin only [two_half y]

theorem free_low {x y : R} (w : OnWall n m 1 x y) (j : Nat) : Free n m S (pt j x y 0) := by
  refine ⟨tie_half y, .inl ⟨rfl, ?_, ?_, w⟩⟩
  · show x + (nat j * 0 - x) = 0; ring
  · show y - (y - (1 - nat j * nat j) * 0) = 0; ring

theorem on_page (j : Nat) (x y d : R) : OnPage j (pose (pt j x y d)) := by
  constructor
  · show x + (nat j * d - x) = nat j * d; ring
  · show y - (y - (1 - nat j * nat j) * d) = (1 - nat j * nat j) * d; ring

theorem free_full {j : Nat} (hj : j ≤ m) {x y : R} (h : InPage n m S j 1 x y) : Free n m S (pt j x y 1) :=
  ⟨tie_half y, .inr ⟨j, hj, zero_lt_one, le_refl _, on_page j x y 1, h, .inl rfl⟩⟩

theorem free_sheet {j : Nat} (hj : j ≤ m) {x y d : R} (h : InPage n m S j 1 x y) (w : OnWall n m 1 x y) (d0 : 0 ≤ d)
    (d1 : d ≤ 1) (nh : ∀ p, p < n → S j p = true → ¬ Hole m j p 1 (pose (pt j x y d))) : Free n m S (pt j x y d) := by
  rcases lt_or_ge 0 d with a | a
  · exact ⟨tie_half y, .inr ⟨j, hj, a, d1, on_page j x y d, h, .inr ⟨w, nh⟩⟩⟩
  · have e : d = 0 := Num.le_antisymm' _ _ a d0
    subst e; exact free_low w j

/-- The coordinates of a free position. -/
theorem free_pt {P : Co → R} (h : Free n m S P) :
    (∃ x y, (∀ j, P = pt j x y 0) ∧ OnWall n m 1 x y) ∨
    ∃ j x y d, j ≤ m ∧ 0 < d ∧ d ≤ 1 ∧ P = pt j x y d ∧ InPage n m S j 1 x y ∧
      (d = 1 ∨ (OnWall n m 1 x y ∧ ∀ p, p < n → S j p = true → ¬ Hole m j p 1 (pose (pt j x y d)))) := by
  obtain ⟨t, h⟩ := h
  have t' : P .y + 2 * P .w3 = 0 := t
  have e3 : P .w3 = -half (P .y) := by
    have a := two_half (P .y)
    have b : 2 * P .w3 = 2 * -half (P .y) := by lin only [a, t']
    have i := Fld.mul_inv' (2 : R) (fun k => ne_of_lt (nat_pos 1) k.symm)
    lin only [mulEQ b (Fld.inv 2), mulEQ i (P .w3), mulEQ i (half (P .y))]
  rcases h with ⟨d0, a, b, w⟩ | ⟨j, hj, d0, d1, ⟨a, b⟩, h, r⟩
  · refine .inl ⟨P .x, P .y, fun j => ?_, w⟩
    have a' : P .x + P .w2 = 0 := a
    have b' : P .y - P .w1 = 0 := b
    funext k
    cases k
    · rfl
    · rfl
    · exact d0
    · show P .w1 = P .y - (1 - nat j * nat j) * 0; lin only [b']
    · show P .w2 = nat j * 0 - P .x; lin only [a']
    · exact e3
  · have a' : P .x + P .w2 = nat j * P .d := a
    have b' : P .y - P .w1 = (1 - nat j * nat j) * P .d := b
    have e : P = pt j (P .x) (P .y) (P .d) := by
      funext k
      cases k
      · rfl
      · rfl
      · rfl
      · show P .w1 = P .y - (1 - nat j * nat j) * P .d; lin only [b']
      · show P .w2 = nat j * P .d - P .x; lin only [a']
      · exact e3
    exact .inr ⟨j, P .x, P .y, P .d, hj, d0, d1, e, h, r.imp id fun r => ⟨r.1, fun p hp hs => e ▸ r.2 p hp hs⟩⟩

end Points


/-! ## Columns -/

section Columns

variable {R : Type} [Fld R]

theorem cast_lt {a b : Nat} (h : (nat a : R) < nat b) : a < b := by
  rcases Nat.lt_or_ge a b with g | g
  · exact g
  · exact (h (nat_le g)).elim

theorem cast_le {a b : Nat} (h : (nat a : R) ≤ nat b) : a ≤ b := by
  rcases Nat.lt_or_ge b a with g | g
  · have e := nat_lt (R := R) g
    have z := zero_lt_one (R := R)
    exact (show False by lin only [e, h, z]).elim
  · exact g

theorem cast_eq {a b : Nat} (h : (nat a : R) = nat b) : a = b :=
  Nat.le_antisymm (cast_le (le_of_eq h)) (cast_le (le_of_eq h.symm))

/-- Every number in an interval of whole length lies in one of its columns. -/
theorem find_column (a : Nat) (x : R) : ∀ K : Nat, nat a ≤ x → x ≤ nat (a+K) + 1 →
    ∃ i, i ≤ K ∧ nat (a+i) ≤ x ∧ x ≤ nat (a+i) + 1
  | 0, h, g => ⟨0, Nat.le_refl _, h, g⟩
  | K+1, h, g => by
    rcases lt_or_ge x (nat (a+K) + 1) with q | q
    · obtain ⟨i, hi, r⟩ := find_column a x K h (le_of_lt q)
      exact ⟨i, Nat.le_succ_of_le hi, r⟩
    · exact ⟨K+1, Nat.le_refl _, by rw [← Nat.add_assoc, nat_succ]; exact q, g⟩

/-- A whole number in a column is one of its two ends. -/
theorem whole_end {a c : Nat} (h1 : (nat c : R) ≤ nat a) (h2 : (nat a : R) ≤ nat c + 1) : a = c ∨ a = c + 1 := by
  have p := cast_le h1
  rw [← nat_succ] at h2
  have q := cast_le h2
  omega

/-- A point strictly inside a column lies in no other column. -/
theorem one_column {x : R} {a c : Nat} (h1 : nat c ≤ x) (h2 : x ≤ nat c + 1) (g1 : nat a < x) (g2 : x < nat a + 1) : c = a := by
  have p : c < a + 1 := cast_lt (R := R) (by rw [nat_succ]; exact lt_of_le_of_lt h1 g2)
  have q : a < c + 1 := cast_lt (R := R) (by rw [nat_succ]; exact lt_of_lt_of_le g1 h2)
  omega

theorem top_col {m i : Nat} (p : Nat) (hi : i ≤ m + 1) : (top m (col m i p) : R) = -(nat i * (nat i - 1)) := by
  have e : (col m i p - 1) % (m+2) = i := by
    have e : col m i p - 1 = i + p * (m+2) := by unfold col; omega
    rw [e, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  unfold top; rw [e]

theorem top_zero (m : Nat) : (top m 0 : R) = 0 := by
  have e : (0 - 1) % (m+2) = 0 := by rw [Nat.zero_sub]; exact Nat.zero_mod _
  unfold top; rw [e, nat_zero]; ring

theorem top_end (n m : Nat) : (top m (n * (m+2) + 1) : R) = 0 := by
  have e := top_col (R := R) (m := m) (i := 0) n (Nat.zero_le _)
  have f : col m 0 n = n * (m+2) + 1 := rfl
  rw [f] at e
  rw [e, nat_zero]; ring

theorem col_room {m i : Nat} (p : Nat) (hi : i ≤ m) : isRoom m (col m i p) = true ∧ roomOf m (col m i p) = p := by
  have e : col m i p = (i + 1) + p * (m+2) := by unfold col; omega
  constructor
  · unfold isRoom
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rfl
  · unfold roomOf
    have f : col m i p - 1 = i + p * (m+2) := by omega
    rw [f, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega)]
    omega

theorem col_last {n m p : Nat} (hp : p < n) : col m (m+1) p ≤ n * (m+2) := by
  have e := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at e
  unfold col
  omega

/-- Every column belongs to a room or to the hall alone. -/
theorem which_column {n m c : Nat} (hc : c ≤ n * (m+2)) :
    (∃ p i, p < n ∧ i ≤ m ∧ c = col m i p) ∨ (isRoom m c = false ∧ ∃ p, p ≤ n ∧ c = p * (m+2)) := by
  have e := Nat.div_add_mod c (m+2)
  have l : c % (m+2) < m + 2 := Nat.mod_lt _ (by omega)
  have f : (m+2) * (c / (m+2)) = c / (m+2) * (m+2) := Nat.mul_comm _ _
  rcases Nat.eq_zero_or_pos (c % (m+2)) with z | z
  · refine .inr ⟨by unfold isRoom; rw [z]; rfl, c / (m+2), ?_, by omega⟩
    rcases Nat.lt_or_ge n (c / (m+2)) with g | g
    · have w := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt g)
      rw [Nat.succ_mul] at w
      omega
    · exact g
  · refine .inl ⟨c / (m+2), c % (m+2) - 1, ?_, by omega, by unfold col; omega⟩
    exact Nat.lt_of_mul_lt_mul_right (by omega : c / (m+2) * (m+2) < n * (m+2))

/-- Two rooms have no common column, not even at their ends. -/
theorem room_apart {m p q i k : Nat} (hi : i ≤ m + 1) (hk : k ≤ m + 1) (e : col m i p = col m k q) : p = q ∧ i = k := by
  unfold col at e
  rcases Nat.lt_trichotomy p q with h | h | h
  · have l := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at l
    omega
  · subst h; exact ⟨rfl, by omega⟩
  · have l := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at l
    omega

theorem room_lt {m p q i k : Nat} (hk : k ≤ m + 1) (h : q < p) : col m k q < col m i p := by
  have l := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at l
  unfold col
  omega

end Columns


/-! ## Convex cells on one page -/

section Cells

variable {R : Type} [Fld R]

/-- A linear reading of a position. -/
def lf (a b c e f g k : R) (P : Co → R) : R :=
  a * P .x + b * P .y + c * P .d + e * P .w1 + f * P .w2 + g * P .w3 + k

theorem lf_affine (a b c e f g k : R) : Affine (lf a b c e f g k) := by
  intro s t u P Q T h
  show a * (s * P .x + t * Q .x + u * T .x) + b * (s * P .y + t * Q .y + u * T .y)
    + c * (s * P .d + t * Q .d + u * T .d) + e * (s * P .w1 + t * Q .w1 + u * T .w1)
    + f * (s * P .w2 + t * Q .w2 + u * T .w2) + g * (s * P .w3 + t * Q .w3 + u * T .w3) + k = _
  unfold lf
  lin only [mulEQ h k]

/-- The position `P` lies on page `j`. -/
def OfPage (j : Nat) (P : Co → R) : Prop := P = pt j (P .x) (P .y) (P .d)

theorem ofPage_pt (j : Nat) (x y d : R) : OfPage j (pt j x y d) := rfl

theorem ofPage_zero {i : Nat} {P : Co → R} (h : OfPage i P) (d : P .d = 0) (j : Nat) : OfPage j P := by
  unfold OfPage at *
  rw [d] at h ⊢
  exact h.trans (pt_low i j _ _)

theorem ofPage_one {i j : Nat} {P : Co → R} (h : OfPage i P) (g : OfPage j P) (d : 0 < P .d) : i = j := by
  have e1 : P .w2 = nat i * P .d - P .x := congrFun h .w2
  have e2 : P .w2 = nat j * P .d - P .x := congrFun g .w2
  have i' := Fld.mul_inv' (P .d) (fun k => ne_of_lt d k.symm)
  apply cast_eq (R := R)
  have e3 : nat i * P .d = nat j * P .d := by lin only [e1, e2]
  lin only [mulEQ e3 (Fld.inv (P .d)), mulEQ i' (nat i), mulEQ i' (nat j)]

/-- A convex cell on one page. It has two ends, a lower and an upper side, two heights and
one more half plane. -/
structure Cell (R : Type) where
  j : Nat
  x0 : R
  x1 : R
  s0 : R
  k0 : R
  s1 : R
  k1 : R
  d0 : R
  d1 : R
  e1 : R
  e2 : R
  e3 : R

def Cell.Says (k : Cell R) (x y d : R) : Prop :=
  k.x0 ≤ x ∧ x ≤ k.x1 ∧ k.s0 * x + k.k0 ≤ y ∧ y ≤ k.s1 * x + k.k1 ∧ k.d0 ≤ d ∧ d ≤ k.d1 ∧
    0 ≤ k.e1 * x + k.e2 * d + k.e3

def Cell.list (k : Cell R) : List ((Co → R) → R) :=
  [lf 0 1 0 0 0 2 0, lf 0 (-1) 0 0 0 (-2) 0,
   lf 1 0 (-nat k.j) 0 1 0 0, lf (-1) 0 (nat k.j) 0 (-1) 0 0,
   lf 0 1 (-(1 - nat k.j * nat k.j)) (-1) 0 0 0, lf 0 (-1) (1 - nat k.j * nat k.j) 1 0 0 0,
   lf 1 0 0 0 0 0 (-k.x0), lf (-1) 0 0 0 0 0 k.x1,
   lf (-k.s0) 1 0 0 0 0 (-k.k0), lf k.s1 (-1) 0 0 0 0 k.k1,
   lf 0 0 1 0 0 0 (-k.d0), lf 0 0 (-1) 0 0 0 k.d1,
   lf k.e1 0 k.e2 0 0 0 k.e3]

theorem cell_affine (k : Cell R) : ∀ φ ∈ k.list, Affine φ := by
  intro φ h
  simp only [Cell.list, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; exact lf_affine _ _ _ _ _ _ _)

theorem half_of_tie {y w : R} (t : y + 2 * w = 0) : w = -half y := by
  have a := two_half y
  have b : 2 * w = 2 * -half y := by lin only [a, t]
  have i := Fld.mul_inv' (2 : R) (fun k => ne_of_lt (nat_pos 1) k.symm)
  lin only [mulEQ b (Fld.inv 2), mulEQ i w, mulEQ i (half y)]

theorem in_cell (k : Cell R) (P : Co → R) :
    In k.list P ↔ OfPage k.j P ∧ k.Says (P .x) (P .y) (P .d) := by
  unfold In Cell.list
  simp only [List.forall_mem_cons]
  unfold lf Cell.Says
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, b7, _⟩
    refine ⟨?_, by lin only [b1], by lin only [b2], by lin only [b3], by lin only [b4], by lin only [b5],
      by lin only [b6], by lin only [b7]⟩
    funext c
    cases c
    · rfl
    · rfl
    · rfl
    · show P .w1 = P .y - (1 - nat k.j * nat k.j) * P .d
      exact Num.le_antisymm' _ _ (by lin only [a5]) (by lin only [a6])
    · show P .w2 = nat k.j * P .d - P .x
      exact Num.le_antisymm' _ _ (by lin only [a4]) (by lin only [a3])
    · exact half_of_tie (Num.le_antisymm' _ _ (by lin only [a2]) (by lin only [a1]))
  · rintro ⟨e, b1, b2, b3, b4, b5, b6, b7⟩
    have c1 : P .w1 = P .y - (1 - nat k.j * nat k.j) * P .d := congrFun e .w1
    have c2 : P .w2 = nat k.j * P .d - P .x := congrFun e .w2
    have c3 : P .w3 = -half (P .y) := congrFun e .w3
    have c4 := two_half (P .y)
    refine ⟨by lin only [c3, c4], by lin only [c3, c4], by lin only [c2], by lin only [c2], by lin only [c1],
      by lin only [c1], by lin only [b1], by lin only [b2], by lin only [b3], by lin only [b4], by lin only [b5],
      by lin only [b6], by lin only [b7], fun _ h => (List.not_mem_nil _ h).elim⟩

theorem cell_pt {k : Cell R} {x y d : R} (h : k.Says x y d) : In k.list (pt k.j x y d) :=
  (in_cell k _).mpr ⟨rfl, h⟩

end Cells


/-! ## The pieces of the wall -/

section Pieces

variable {R : Type} [Fld R] {n m : Nat} {S : Nat → Nat → Bool}

theorem ceil_at {m a c : Nat} (h1 : (nat c : R) ≤ nat a) (h2 : (nat a : R) ≤ nat c + 1) : ceil m c (nat a) = (top m a : R) := by
  rcases whole_end h1 h2 with e | e
  · subst e; exact ceil_left m a
  · subst e; rw [nat_succ]; exact ceil_right m c

theorem under_one {y : R} (h : y ≤ 0) : y < 1 := lt_of_le_of_lt h zero_lt_one

/-- A wall point is on the bottom, on an end, on the top side of the hall, or on the wall of a room. -/
theorem wall_cases {x y : R} (w : OnWall n m 1 x y) :
    (0 ≤ x ∧ x ≤ nat (n*(m+2)) + 1 ∧ y = bottom m) ∨
    ((x = 0 ∨ x = nat (n*(m+2)) + 1) ∧ bottom m ≤ y ∧ y ≤ 0) ∨
    (∃ c, c ≤ n*(m+2) ∧ nat c ≤ x ∧ x ≤ nat c + 1 ∧ y = ceil m c x) ∨
    (∃ p, p < n ∧ nat (col m 0 p) ≤ x ∧ x ≤ nat (col m (m+1) p) ∧
      (∀ c, nat c ≤ x → x ≤ nat c + 1 → ceil m c x < y) ∧ y ≤ 1 ∧
      (x = nat (col m 0 p) ∨ x = nat (col m (m+1) p) ∨ y = 1)) := by
  rcases w with ⟨c, hc, a, b, r⟩ | ⟨e, a, b⟩ | ⟨c, hc, ne, e, a, b⟩
  · have a' : nat c ≤ x := by lin only [a]
    have b' : x ≤ nat c + 1 := by lin only [b]
    have k : (nat c : R) ≤ nat (n*(m+2)) := nat_le hc
    rcases r with r | r | ⟨r, s⟩
    · exact .inl ⟨by lin only [a', nat_nonneg (R := R) c], by lin only [b', k], by lin only [r]⟩
    · exact .inr (.inr (.inl ⟨c, hc, a', b', r⟩))
    · rcases which_column hc with ⟨p, i, hp, hi, f⟩ | ⟨f, _⟩
      · have l1 : (nat (col m 0 p) : R) ≤ nat c := nat_le (by rw [f]; unfold col; omega)
        have l2 : (nat (c+1) : R) ≤ nat (col m (m+1) p) := nat_le (by rw [f]; unfold col; omega)
        rw [nat_succ] at l2
        exact .inr (.inr (.inr ⟨p, hp, le_trans l1 a', le_trans b' l2,
          fun k h g => by rw [s]; exact under_one (ceil_bounds m k h g).2, le_of_eq s, .inr (.inr s)⟩))
      · rw [f] at r; cases r
  · refine .inr (.inl ⟨e.imp id fun e => by lin only [e], by lin only [a], b⟩)
  · have e' : x = nat (c+1) := by rw [nat_succ]; lin only [e]
    have a' : top m (c+1) ≤ y := by lin only [a]
    rcases lt_or_ge (top m (c+1)) y with q | q
    · have u : ∀ k, nat k ≤ x → x ≤ nat k + 1 → ceil m k x < y := by
        intro k h g
        subst e'
        rw [ceil_at h g]; exact q
      rcases which_column (Nat.le_of_lt hc) with ⟨p, i, hp, hi, f⟩ | ⟨_, p, hp, g⟩
      · have j : i = m := by
          apply Classical.byContradiction
          intro z
          have t := (col_room (m := m) (i := i+1) p (by omega)).1
          have t' := (col_room (m := m) (i := i) p hi).1
          have s : c + 1 = col m (i+1) p := by rw [f]; rfl
          exact ne (by rw [s, t, f, t'])
        have s : c + 1 = col m (m+1) p := by rw [f, j]; rfl
        rw [s] at e'
        exact .inr (.inr (.inr ⟨p, hp, by rw [e']; exact nat_le (by unfold col; omega), le_of_eq e', u, b, .inr (.inl e')⟩))
      · have hp' : p < n := Nat.lt_of_mul_lt_mul_right (by omega : p * (m+2) < n * (m+2))
        have s : c + 1 = col m 0 p := by rw [g]; rfl
        rw [s] at e'
        exact .inr (.inr (.inr ⟨p, hp', le_of_eq e'.symm, by rw [e']; exact nat_le (by unfold col; omega), u, b, .inl e'⟩))
    · refine .inr (.inr (.inl ⟨c, Nat.le_of_lt hc, ?_, ?_, ?_⟩))
      · lin only [e, zero_lt_one (R := R)]
      · lin only [e]
      · have z : x = nat c + 1 := by lin only [e]
        rw [z, ceil_right]; exact Num.le_antisymm' _ _ q a'

/-- A page shows every room that holds one of its points above the hall. -/
theorem open_room {j p : Nat} {x y : R} (h : InPage n m S j 1 x y) (u : ∀ c, nat c ≤ x → x ≤ nat c + 1 → ceil m c x < y)
    (a : nat (col m 0 p) ≤ x) (b : x ≤ nat (col m (m+1) p)) : S j p = true := by
  obtain ⟨_, c, hc, l, r, s⟩ := h
  have l' : nat c ≤ x := by lin only [l]
  have r' : x ≤ nat c + 1 := by lin only [r]
  rcases s with s | ⟨s, _⟩
  · exact (u c l' r' s).elim
  · rcases which_column hc with ⟨q, i, hq, hi, f⟩ | ⟨f, _⟩
    · have k := col_room (m := m) (i := i) q hi
      have v : q = p := by
        rcases Nat.lt_trichotomy q p with g | g | g
        · have t := nat_lt (R := R) (room_lt (m := m) (i := 0) (k := m+1) (Nat.le_refl _) g)
          have t' : (nat (c+1) : R) ≤ nat (col m (m+1) q) := nat_le (by rw [f]; unfold col; omega)
          rw [nat_succ] at t'
          exact (show False by lin only [t, t', r', a]).elim
        · exact g
        · have t := nat_lt (R := R) (room_lt (m := m) (i := 0) (k := m+1) (Nat.le_refl _) g)
          have t' : (nat (col m 0 q) : R) ≤ nat c := nat_le (by rw [f]; unfold col; omega)
          exact (show False by lin only [t, t', l', b]).elim
      unfold isOpen at s
      rw [f, k.1, k.2, v] at s
      exact s
    · unfold isOpen at s
      rw [f] at s; cases s

end Pieces


/-! ## A label that counts rooms -/

section Counting

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

open Classical in
/-- The product of the elements `x q` over the rooms `q < k` picked by `c`, from left to right. -/
noncomputable def pr (x : Nat → G) (c : Nat → Prop) : Nat → G
  | 0 => 1
  | k+1 => pr x c k * (if c k then x k else 1)

theorem pr_congr {x : Nat → G} {c e : Nat → Prop} : ∀ k, (∀ q, q < k → (c q ↔ e q)) → pr x c k = pr x e k
  | 0, _ => rfl
  | k+1, h => by
    have a := pr_congr (x := x) k fun q hq => h q (Nat.lt_succ_of_lt hq)
    have b : c k = e k := propext (h k (Nat.lt_succ_self k))
    unfold pr; rw [a, b]

theorem pr_none {x : Nat → G} {c : Nat → Prop} : ∀ k, (∀ q, q < k → ¬ c q) → pr x c k = 1
  | 0, _ => rfl
  | k+1, h => by
    unfold pr
    rw [pr_none k fun q hq => h q (Nat.lt_succ_of_lt hq), if_neg (h k (Nat.lt_succ_self k))]
    exact Grp.mul_one 1

open Classical in
theorem pr_cut {x : Nat → G} {c : Nat → Prop} {p : Nat} : ∀ k, p < k → (∀ q, p < q → q < k → ¬ c q) →
    pr x c k = pr x c p * (if c p then x p else 1)
  | 0, h, _ => (Nat.not_lt_zero _ h).elim
  | k+1, h, g => by
    rcases Nat.lt_or_ge p k with a | a
    · have b := pr_cut (x := x) k a fun q h1 h2 => g q h1 (Nat.lt_succ_of_lt h2)
      have e : pr x c (k+1) = pr x c k * (if c k then x k else 1) := rfl
      rw [e, if_neg (g k a (Nat.lt_succ_self k)), b]; exact Grp.mul_one _
    · have e : p = k := by omega
      subst e; rfl

/-- The position is in the lower half of its page. -/
def Low (P : Co → R) : Prop := ¬ half 1 ≤ P .d

/-- On the roofs the count goes up by `x q` at the left corner of room `q`. -/
noncomputable def roofs (n m : Nat) (x : Nat → G) (P : Co → R) : G := pr x (fun q => nat (col m 0 q) < P .x) n

/-- The count at the low position `P`, read on the page of the high position `Q`. -/
noncomputable def count (n m : Nat) (S : Nat → Nat → Bool) (x : Nat → G) (P Q : Co → R) : G :=
  pr x (fun q => ∃ j, j ≤ m ∧ OfPage j Q ∧ S j q = true ∧ ¬ P .y = bottom m ∧
    ((P .y = 1 ∧ nat (col m 0 q) < P .x) ∨ (¬ P .y = 1 ∧ 2 * nat (col m j q) + 1 < 2 * Q .x))) n

open Classical in
/-- The label of a step that stays in one half of a page. -/
noncomputable def rough (n m : Nat) (S : Nat → Nat → Bool) (x : Nat → G) (P Q : Co → R) : G :=
  if Low P then
    if Low Q then (if P .y = 1 ∧ Q .y = 1 then (roofs n m x P)⁻¹ * roofs n m x Q else 1) else (count n m S x P Q)⁻¹
  else if Low Q then count n m S x Q P else 1

theorem half_pos : (0 : R) < half 1 := by
  have a := two_half (1 : R)
  have b := zero_lt_one (R := R)
  lin only [a, b]

theorem high_pos {Q : Co → R} (h : ¬ Low Q) : 0 < Q .d := lt_of_lt_of_le half_pos (Classical.byContradiction h)

/-- Only the page of the high position counts. -/
theorem count_page {x : Nat → G} {j : Nat} (hj : j ≤ m) {P Q : Co → R} (h : OfPage j Q) (d : ¬ Low Q) :
    count n m S x P Q = pr x (fun q => S j q = true ∧ ¬ P .y = bottom m ∧
      ((P .y = 1 ∧ nat (col m 0 q) < P .x) ∨ (¬ P .y = 1 ∧ 2 * nat (col m j q) + 1 < 2 * Q .x))) n := by
  apply pr_congr
  intro q _
  constructor
  · rintro ⟨i, _, h', r⟩
    have e := ofPage_one h' h (high_pos d)
    subst e; exact r
  · intro r; exact ⟨j, hj, h, r⟩

open Classical in
/-- A count that fits the two rules makes the rough label good. -/
theorem rough_good {x : Nat → G} {A : (Co → R) → Prop} (f : (Co → R) → G)
    (one : ∀ P Q, A P → A Q → Low P → Low Q →
      (f P)⁻¹ * f Q = if P .y = 1 ∧ Q .y = 1 then (roofs n m x P)⁻¹ * roofs n m x Q else 1)
    (two : ∀ P Q, A P → A Q → Low P → ¬ Low Q → count n m S x P Q = f P) : Good A (rough n m S x) := by
  have key : ∀ P Q, A P → A Q → rough n m S x P Q = (if Low P then f P else 1)⁻¹ * (if Low Q then f Q else 1) := by
    intro P Q hP hQ
    unfold rough
    by_cases p : Low P
    · by_cases q : Low Q
      · rw [if_pos p, if_pos q, if_pos p, if_pos q, one P Q hP hQ p q]
      · rw [if_pos p, if_neg q, if_pos p, if_neg q, two P Q hP hQ p q]; exact (Grp.mul_one _).symm
    · by_cases q : Low Q
      · rw [if_neg p, if_pos q, if_neg p, if_pos q, two Q P hQ hP q p]; grp
      · rw [if_neg p, if_neg q, if_neg p, if_neg q]; grp
  intro P Q T t
  have hP := tri_mem t (in3_fst P Q T)
  have hQ := tri_mem t (in3_snd P Q T)
  have hT := tri_mem t (in3_thd P Q T)
  rw [key P Q hP hQ, key Q T hQ hT, key P T hP hT]; grp

end Counting


/-! ## The count is good on each piece -/

section LowCells

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

/-- A box on page `j`. -/
def box (j : Nat) (x0 x1 y0 y1 d0 d1 : R) : Cell R := ⟨j, x0, x1, 0, y0, 0, y1, d0, d1, 0, 0, 0⟩

theorem in_box {j : Nat} {x0 x1 y0 y1 d0 d1 : R} {P : Co → R} : In (box j x0 x1 y0 y1 d0 d1).list P ↔
    OfPage j P ∧ x0 ≤ P .x ∧ P .x ≤ x1 ∧ y0 ≤ P .y ∧ P .y ≤ y1 ∧ d0 ≤ P .d ∧ P .d ≤ d1 := by
  rw [in_cell]
  show OfPage j P ∧ (x0 ≤ P .x ∧ P .x ≤ x1 ∧ 0 * P .x + y0 ≤ P .y ∧ P .y ≤ 0 * P .x + y1 ∧ d0 ≤ P .d ∧ P .d ≤ d1 ∧
    (0 : R) ≤ 0 * P .x + 0 * P .d + 0) ↔ _
  constructor
  · rintro ⟨h, a, b, c, d, e, f, _⟩
    exact ⟨h, a, b, by lin only [c], by lin only [d], e, f⟩
  · rintro ⟨h, a, b, c, d, e, f⟩
    exact ⟨h, a, b, by lin only [c], by lin only [d], e, f, by lin only []⟩

open Classical in
/-- On a piece where roof points do not differ in `x`, one constant is enough. -/
theorem flat_good {x : Nat → G} {A : (Co → R) → Prop} (v : G)
    (one : ∀ P Q, A P → A Q → P .y = 1 → Q .y = 1 → P .x = Q .x)
    (two : ∀ P Q, A P → A Q → Low P → ¬ Low Q → count n m S x P Q = v) : Good A (rough n m S x) := by
  refine rough_good (fun _ => v) (fun P Q hP hQ _ _ => ?_) two
  by_cases h : P .y = 1 ∧ Q .y = 1
  · rw [if_pos h]
    have e : roofs n m x P = roofs n m x Q := by unfold roofs; rw [one P Q hP hQ h.1 h.2]
    rw [e]; grp
  · rw [if_neg h]; grp

theorem bottom_low (m : Nat) : (bottom m : R) ≤ -2 := by
  have a := mul_nonneg (nat_nonneg (R := R) m) (nat_nonneg (R := R) (m+1))
  rw [nat_succ] at a
  unfold bottom
  lin only [a]

theorem half_half : half 1 + half 1 = (1 : R) := by lin only [two_half (1 : R)]

theorem up_good {x : Nat → G} {C : List ((Co → R) → R)} {A : (Co → R) → Prop} (h : ∀ P, In C P → ¬ Low P) :
    Good (Part A C) (rough n m S x) :=
  rough_good (fun _ => 1) (fun P _ hP _ p _ => (h P hP.2 p).elim) fun P _ hP _ p _ => (h P hP.2 p).elim

theorem bot_good {x : Nat → G} {A : (Co → R) → Prop} {j : Nat} (hj : j ≤ m) (x0 x1 d0 d1 : R) :
    Good (Part A (box j x0 x1 (bottom m) (bottom m) d0 d1).list) (rough n m S x) := by
  have low : ∀ P, In (box j x0 x1 (bottom m) (bottom m) d0 d1).list P → P .y = bottom m := fun P h =>
    have h := in_box.mp h
    Num.le_antisymm' _ _ h.2.2.2.2.1 h.2.2.2.1
  refine flat_good 1 (fun P Q hP _ a _ => ?_) fun P Q hP hQ _ q => ?_
  · have b := low P hP.2
    exact (show False by lin only [a, b, bottom_low (R := R) m, zero_lt_one (R := R)]).elim
  · rw [count_page hj (in_box.mp hQ.2).1 q]
    exact pr_none _ fun _ _ h => h.2.1 (low P hP.2)

theorem left_good {x : Nat → G} {A : (Co → R) → Prop} {j : Nat} (hj : j ≤ m) (y0 y1 d0 d1 : R) :
    Good (Part A (box j 0 0 y0 y1 d0 d1).list) (rough n m S x) := by
  have low : ∀ P, In (box j 0 0 y0 y1 d0 d1).list P → P .x = 0 := fun P h =>
    have h := in_box.mp h
    Num.le_antisymm' _ _ h.2.2.1 h.2.1
  refine flat_good 1 (fun P Q hP hQ _ _ => (low P hP.2).trans (low Q hQ.2).symm) fun P Q hP hQ _ q => ?_
  rw [count_page hj (in_box.mp hQ.2).1 q]
  refine pr_none _ fun k _ h => ?_
  rcases h.2.2 with ⟨_, h⟩ | ⟨_, h⟩
  · rw [low P hP.2] at h
    exact h (nat_nonneg _)
  · rw [low Q hQ.2] at h
    exact (show False by lin only [h, nat_nonneg (R := R) (col m j k), zero_lt_one (R := R)]).elim

theorem right_good {x : Nat → G} {A : (Co → R) → Prop} {j : Nat} (hj : j ≤ m) (rel : pr x (fun q => S j q = true) n = 1)
    (y0 y1 d0 d1 : R) :
    Good (Part A (box j (nat (n*(m+2)) + 1) (nat (n*(m+2)) + 1) y0 y1 d0 d1).list) (rough n m S x) := by
  have low : ∀ P, In (box j (nat (n*(m+2)) + 1) (nat (n*(m+2)) + 1) y0 y1 d0 d1).list P → P .x = nat (n*(m+2)) + 1 := fun P h =>
    have h := in_box.mp h
    Num.le_antisymm' _ _ h.2.2.1 h.2.1
  refine flat_good 1 (fun P Q hP hQ _ _ => (low P hP.2).trans (low Q hQ.2).symm) fun P Q hP hQ _ q => ?_
  rw [count_page hj (in_box.mp hQ.2).1 q]
  by_cases b : P .y = bottom m
  · exact pr_none _ fun _ _ h => h.2.1 b
  · rw [← rel]
    refine pr_congr _ fun k hk => ⟨fun h => h.1, fun h => ⟨h, b, ?_⟩⟩
    rw [low P hP.2, low Q hQ.2]
    by_cases u : P .y = 1
    · refine .inl ⟨u, ?_⟩
      have t : (nat (col m 0 k) : R) ≤ nat (n*(m+2)) := nat_le (Nat.le_trans (by unfold col; omega) (col_last (m := m) hk))
      lin only [t, zero_lt_one (R := R)]
    · refine .inr ⟨u, ?_⟩
      have t : (nat (col m j k) : R) ≤ nat (n*(m+2)) := nat_le (Nat.le_trans (by unfold col; omega) (col_last (m := m) hk))
      lin only [t, zero_lt_one (R := R)]

end LowCells


section Strips

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

theorem odd_even {a b : Nat} (h : 2 * (nat a : R) + 1 = 2 * nat b) : False := by
  have e : (nat (2*a+1) : R) = nat (2*b) := by
    rw [nat_succ, nat_mul, nat_mul]; exact h
  have := cast_eq e
  omega

/-- The middle of an open window is not free. -/
theorem no_center {j q : Nat} (hj : j ≤ m) (hq : q < n) (hS : S j q = true) {Q : Co → R} (f : Free n m S Q) (h : OfPage j Q)
    (d : Q .d = half 1) (y0 : Q .y ≤ 0) (y1 : bottom m + 1 ≤ Q .y) : ¬ 2 * Q .x = 2 * nat (col m j q) + 1 := by
  intro c
  have hh := half_half (R := R)
  have hp := half_pos (R := R)
  have z := zero_lt_one (R := R)
  rcases free_pt f with ⟨x, y, e, _⟩ | ⟨i, x, y, t, _, t0, _, e, _, r⟩
  · have e' : Q .d = 0 := congrFun (e j) .d
    rw [d] at e'
    exact ne_of_lt hp e'.symm
  · have e1 : Q .x = x := congrFun e .x
    have e2 : Q .y = y := congrFun e .y
    have e3 : Q .d = t := congrFun e .d
    have k : i = j := ofPage_one (by rw [e]; rfl) h (by rw [e3]; exact t0)
    subst k
    rw [e1] at c; rw [e2] at y0 y1
    have t' : t = half 1 := by rw [← e3, d]
    rcases r with r | ⟨w, nh⟩
    · rw [t'] at r
      exact (show False by lin only [r, hh, z]).elim
    · have cl : nat (col m i q) < x := by lin only [c, z]
      have cr : x < nat (col m i q) + 1 := by lin only [c, z]
      have u : y = ceil m (col m i q) x := by
        rcases wall_cases w with ⟨_, _, b⟩ | ⟨b | b, _, _⟩ | ⟨a, _, l, r, b⟩ | ⟨p, _, _, _, _, _, b | b | b⟩
        · exact (show False by lin only [b, y1, z]).elim
        · rw [b] at c
          exact (show False by lin only [c, nat_nonneg (R := R) (col m i q), z]).elim
        · exact (odd_even (R := R) (a := col m i q) (b := n*(m+2)+1) (by rw [nat_succ]; lin only [c, b])).elim
        · rw [← one_column l r cl cr]; exact b
        · exact (odd_even (R := R) (a := col m i q) (b := col m 0 p) (by lin only [c, b])).elim
        · exact (odd_even (R := R) (a := col m i q) (b := col m (m+1) p) (by lin only [c, b])).elim
        · exact (show False by lin only [b, y0, z]).elim
      have st := step_height (R := R) (m := m) (p := q) hj 1 x
      have u' : y + nat i * nat i = 0 := by
        rw [u]; unfold ceil; rw [st]
        have v : 2 * x - (2 * nat (col m i q) + 1) * 1 = 0 := by lin only [c]
        rw [v]; ring
      refine nh q hq hS ?_
      have v1 : 2 * x - (2 * nat (col m i q) + 1) * 1 = 0 := by lin only [c]
      have v2 : 1 - 2 * t = 0 := by rw [t']; lin only [two_half (1 : R)]
      have v3 : y + nat i * nat i * 1 = 0 := by lin only [u']
      have a1 : 8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t) = 0 := by
        rw [v1, v2]; ring
      have a2 : 2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t = 0 := by
        rw [v3]; lin only [v2]
      refine ⟨?_, ?_, u, ?_, ?_, ?_, ?_, ?_⟩
      · show nat (col m i q) * 1 ≤ x; lin only [le_of_lt cl]
      · show x ≤ (nat (col m i q) + 1) * 1; lin only [le_of_lt cr]
      · show 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t)) < 2 * 1
        rw [a1]; lin only [z]
      · show -(2 * 1) < 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t))
        rw [a1]; lin only [z]
      · show 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t) < 2 * 1
        rw [a2]; lin only [z]
      · show -(2 * 1) < 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t)
        rw [a2]; lin only [z]
      · show 2 * (8 * ((nat m + 1) * (nat m + 1))) * (4 * (nat m + 1)) * t < (8 * ((nat m + 1) * (nat m + 1)) * (4 * (nat m + 1)) + 2) * 1
        have v4 : 2 * t = 1 := by lin only [v2]
        lin only [mulEQ v4 (8 * ((nat m + 1) * (nat m + 1)) * (4 * (nat m + 1))), z]

end Strips


section Walls

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

theorem cast_lt' {a b : Nat} (h : a < b) : (nat a : R) < nat b := by
  have t := nat_lt (R := R) h
  lin only [t, zero_lt_one (R := R)]

theorem strip_good {x : Nat → G} {j : Nat} (hj : j ≤ m) (e : Nat) :
    Good (Part (Free n m S) (box j (half (nat e)) (half (nat e) + half 1) (bottom m + 1) 0 0 (half 1)).list)
      (rough n m S (R := R) x) := by
  have z := zero_lt_one (R := R)
  have two (P Q : Co → R) (hP : Part (Free n m S) (box j (half (nat e)) (half (nat e) + half 1) (bottom m + 1) 0 0 (half 1)).list P)
      (hQ : Part (Free n m S) (box j (half (nat e)) (half (nat e) + half 1) (bottom m + 1) 0 0 (half 1)).list Q)
      (_ : Low P) (q : ¬ Low Q) : count n m S x P Q = pr x (fun k => S j k = true ∧ 2 * col m j k + 1 ≤ e) n := by
    have a := in_box.mp hP.2
    have b := in_box.mp hQ.2
    rw [count_page hj b.1 q]
    have hd : Q .d = half 1 := Num.le_antisymm' _ _ b.2.2.2.2.2.2 (Classical.byContradiction q)
    have t1 := two_half (nat e : R)
    have t2 := two_half (1 : R)
    have b1 := b.2.1
    have b2 := b.2.2.1
    have b3 := b.2.2.2.1
    have b4 := b.2.2.2.2.1
    have a3 := a.2.2.2.1
    have a4 := a.2.2.2.2.1
    have c (k : Nat) : (nat (2 * col m j k + 1) : R) = 2 * nat (col m j k) + 1 := by rw [nat_succ, nat_mul]; rfl
    refine pr_congr _ fun k hk => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_, .inr ⟨?_, ?_⟩⟩⟩
    · rcases h.2.2 with ⟨u, _⟩ | ⟨_, u⟩
      · exact (show False by lin only [u, a4, z]).elim
      · apply Nat.le_of_lt_succ
        apply cast_lt (R := R)
        rw [c, show (nat e.succ : R) = nat e + 1 from nat_succ e]
        lin only [u, b2, t1, t2]
    · intro u; exact (show False by lin only [u, a3, z]).elim
    · intro u; exact (show False by lin only [u, a4, z]).elim
    · have u := nat_le (R := R) h.2
      rw [c] at u
      rcases lt_or_ge (2 * nat (col m j k) + 1) (2 * Q .x) with v | v
      · exact v
      · exact (no_center hj hk h.1 hQ.1 b.1 hd b4 b3 (Num.le_antisymm' _ _ v (by lin only [u, b1, t1]))).elim
  refine flat_good _ (fun P Q hP _ u _ => ?_) two
  have a4 := (in_box.mp hP.2).2.2.2.2.1
  exact (show False by lin only [u, a4, z]).elim

theorem side_good {x : Nat → G} {A : (Co → R) → Prop} {j a : Nat} (hj : j ≤ m) (c : Nat → Prop)
    (h1 : ∀ q, q < n → (col m 0 q < a ↔ c q)) (h2 : ∀ q, q < n → (col m j q < a ↔ c q)) (d0 d1 : R) :
    Good (Part A (box j (nat a) (nat a) (bottom m + 1) 1 d0 d1).list) (rough n m S x) := by
  have z := zero_lt_one (R := R)
  have low : ∀ P, In (box j (nat a) (nat a) (bottom m + 1) 1 d0 d1).list P → P .x = nat a := fun P h =>
    have h := in_box.mp h
    Num.le_antisymm' _ _ h.2.2.1 h.2.1
  refine flat_good (pr x (fun k => S j k = true ∧ c k) n) (fun P Q hP hQ _ _ => (low P hP.2).trans (low Q hQ.2).symm)
    fun P Q hP hQ _ q => ?_
  rw [count_page hj (in_box.mp hQ.2).1 q]
  have a3 := (in_box.mp hP.2).2.2.2.1
  refine pr_congr _ fun k hk => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_, ?_⟩⟩
  · rcases h.2.2 with ⟨_, u⟩ | ⟨_, u⟩
    · rw [low P hP.2] at u
      exact (h1 k hk).mp (cast_lt u)
    · rw [low Q hQ.2] at u
      refine (h2 k hk).mp (cast_lt (R := R) ?_)
      exact lt_or_ge (nat (col m j k) : R) (nat a) |>.elim id fun v => (show False by lin only [u, v, z]).elim
  · intro u; exact (show False by lin only [u, a3, z]).elim
  · rw [low P hP.2, low Q hQ.2]
    by_cases u : P .y = 1
    · exact .inl ⟨u, cast_lt' ((h1 k hk).mpr h.2)⟩
    · refine .inr ⟨u, ?_⟩
      have v := nat_le (R := R) (Nat.succ_le_of_lt ((h2 k hk).mpr h.2))
      rw [nat_succ] at v
      lin only [v, z]

end Walls


section Roofs

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

theorem room_order {p q : Nat} {t : R} (a : nat (col m 0 p) ≤ t) (b : t ≤ nat (col m (m+1) p)) :
    (q < p → nat (col m 0 q) < t) ∧ (p < q → ¬ nat (col m 0 q) < t) := by
  constructor
  · intro h
    exact lt_of_lt_of_le (cast_lt' (room_lt (m := m) (i := 0) (k := 0) (Nat.zero_le _) h)) a
  · intro h u
    have v := cast_lt' (R := R) (room_lt (m := m) (i := 0) (k := m+1) (Nat.le_refl _) h)
    exact (show False by lin only [u, v, b]).elim

open Classical in
theorem roof_good {x : Nat → G} {A : (Co → R) → Prop} {j p : Nat} (hj : j ≤ m) (hp : p < n) (hS : S j p = true) (d0 d1 : R) :
    Good (Part A (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 d0 d1).list) (rough n m S x) := by
  have z := zero_lt_one (R := R)
  have low : ∀ P, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 d0 d1).list P →
      P .y = 1 ∧ nat (col m 0 p) ≤ P .x ∧ P .x ≤ nat (col m (m+1) p) := fun P h =>
    have h := in_box.mp h
    ⟨Num.le_antisymm' _ _ h.2.2.2.2.1 h.2.2.2.1, h.2.1, h.2.2.1⟩
  have cut : ∀ (P : Co → R) (c : Nat → Prop), c p → nat (col m 0 p) ≤ P .x → P .x ≤ nat (col m (m+1) p) →
      pr x (fun q => c q ∧ nat (col m 0 q) < P .x) n = pr x c p * (if nat (col m 0 p) < P .x then x p else 1) := by
    intro P c hc a b
    have o (q : Nat) := room_order (m := m) (q := q) a b
    rw [pr_cut n hp fun q h _ u => (o q).2 h u.2]
    have e1 : pr x (fun q => c q ∧ nat (col m 0 q) < P .x) p = pr x c p :=
      pr_congr _ fun q h => ⟨fun u => u.1, fun u => ⟨u, (o q).1 h⟩⟩
    have e2 : (c p ∧ nat (col m 0 p) < P .x) = (nat (col m 0 p) < P .x) := propext ⟨fun u => u.2, fun u => ⟨hc, u⟩⟩
    rw [e1, e2]
  have all : ∀ P : Co → R, roofs n m x P = pr x (fun q => True ∧ nat (col m 0 q) < P .x) n := fun P =>
    pr_congr _ fun q _ => ⟨fun u => ⟨trivial, u⟩, fun u => u.2⟩
  refine rough_good (fun P => pr x (fun q => S j q = true ∧ nat (col m 0 q) < P .x) n)
    (fun P Q hP hQ _ _ => ?_) fun P Q hP hQ _ q => ?_
  · have a := low P hP.2
    have b := low Q hQ.2
    have e1 := cut P (fun q => S j q = true) hS a.2.1 a.2.2
    have e2 := cut Q (fun q => S j q = true) hS b.2.1 b.2.2
    have e3 := cut P (fun _ => True) trivial a.2.1 a.2.2
    have e4 := cut Q (fun _ => True) trivial b.2.1 b.2.2
    show (pr x (fun q => S j q = true ∧ nat (col m 0 q) < P .x) n)⁻¹ *
      pr x (fun q => S j q = true ∧ nat (col m 0 q) < Q .x) n = _
    rw [if_pos ⟨a.1, b.1⟩, all P, all Q, e1, e2, e3, e4]
    grp
  · have a := low P hP.2
    rw [count_page hj (in_box.mp hQ.2).1 q]
    refine pr_congr _ fun k _ => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_, .inl ⟨a.1, h.2⟩⟩⟩
    · rcases h.2.2 with ⟨_, u⟩ | ⟨u, _⟩
      · exact u
      · exact (u a.1).elim
    · intro u
      rw [a.1] at u
      exact (show False by lin only [u, bottom_low (R := R) m, z]).elim

end Roofs


/-! ## One label for the whole space -/

section Label

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

/-- The kinds of pieces on one page. -/
inductive Kind
  | up | bot | lend | rend
  | strip (e : Nat)
  | sideL (p : Nat) | sideR (p : Nat) | roof (p : Nat)

def lowCell (n m : Nat) (j : Nat) : Kind → Cell R
  | .up => box j 0 (nat (n*(m+2)) + 1) (bottom m) 1 (half 1) 1
  | .bot => box j 0 (nat (n*(m+2)) + 1) (bottom m) (bottom m) 0 (half 1)
  | .lend => box j 0 0 (bottom m) 1 0 (half 1)
  | .rend => box j (nat (n*(m+2)) + 1) (nat (n*(m+2)) + 1) (bottom m) 1 0 (half 1)
  | .strip e => box j (half (nat e)) (half (nat e) + half 1) (bottom m + 1) 0 0 (half 1)
  | .sideL p => box j (nat (col m 0 p)) (nat (col m 0 p)) (bottom m + 1) 1 0 (half 1)
  | .sideR p => box j (nat (col m (m+1) p)) (nat (col m (m+1) p)) (bottom m + 1) 1 0 (half 1)
  | .roof p => box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)

def Valid (n m : Nat) (S : Nat → Nat → Bool) (j : Nat) : Kind → Prop
  | .strip e => j ≤ m ∧ e < 2 * (n*(m+2) + 1)
  | .sideL p => j ≤ m ∧ p < n
  | .sideR p => j ≤ m ∧ p < n
  | .roof p => j ≤ m ∧ p < n ∧ S j p = true
  | _ => j ≤ m

def lowNames (n m : Nat) : List (Nat × Kind) :=
  (List.range (m+1)).bind fun j => [(j, .up), (j, .bot), (j, .lend), (j, .rend)] ++
    ((List.range (2 * (n*(m+2) + 1))).map (fun e => (j, .strip e)) ++
      (List.range n).bind fun p => [(j, .sideL p), (j, .sideR p), (j, .roof p)])

theorem lowNames_all (k : Nat × Kind) (h : Valid n m S k.1 k.2) : k ∈ lowNames n m := by
  obtain ⟨j, k⟩ := k
  have a (h : j ≤ m) : j ∈ List.range (m+1) := List.mem_range.mpr (Nat.lt_succ_of_le h)
  unfold lowNames
  apply List.mem_bind.mpr
  cases k with
  | up => exact ⟨j, a h, by simp⟩
  | bot => exact ⟨j, a h, by simp⟩
  | lend => exact ⟨j, a h, by simp⟩
  | rend => exact ⟨j, a h, by simp⟩
  | strip e =>
    refine ⟨j, a h.1, List.mem_append_of_mem_right _ (List.mem_append_of_mem_left _ ?_)⟩
    exact List.mem_map.mpr ⟨e, List.mem_range.mpr h.2, rfl⟩
  | sideL p =>
    refine ⟨j, a h.1, List.mem_append_of_mem_right _ (List.mem_append_of_mem_right _ ?_)⟩
    exact List.mem_bind.mpr ⟨p, List.mem_range.mpr h.2, by simp⟩
  | sideR p =>
    refine ⟨j, a h.1, List.mem_append_of_mem_right _ (List.mem_append_of_mem_right _ ?_)⟩
    exact List.mem_bind.mpr ⟨p, List.mem_range.mpr h.2, by simp⟩
  | roof p =>
    refine ⟨j, a h.1, List.mem_append_of_mem_right _ (List.mem_append_of_mem_right _ ?_)⟩
    exact List.mem_bind.mpr ⟨p, List.mem_range.mpr h.2.1, by simp⟩

theorem half_even (k : Nat) : half (nat (2*k)) = (nat k : R) := by
  have i := Fld.mul_inv' (2 : R) (fun k => ne_of_lt (nat_pos 1) k.symm)
  have e : (nat (2*k) : R) = 2 * nat k := nat_mul 2 k
  unfold half; rw [e]
  lin only [mulEQ i (nat k)]

theorem half_odd (k : Nat) : half (nat (2*k+1)) = nat k + half (1 : R) := by
  have h := half_even (R := R) k
  unfold half at h ⊢
  rw [nat_succ]
  lin only [h]

/-- A wall point in the lower half of a page lies on one of the pieces. -/
theorem wall_cover {j : Nat} (hj : j ≤ m) {x y d : R} (w : OnWall n m 1 x y) (d0 : 0 ≤ d) (d1 : d ≤ half 1)
    (top : ∀ p, p < n → nat (col m 0 p) ≤ x → x ≤ nat (col m (m+1) p) → y = 1 → S j p = true) :
    ∃ k, Valid n m S j k ∧ In (lowCell n m j k).list (pt j x y d) := by
  have z := zero_lt_one (R := R)
  have t2 := two_half (1 : R)
  rcases wall_cases w with ⟨a, b, c⟩ | ⟨a | a, b, c⟩ | ⟨k, hk, a, b, c⟩ | ⟨p, hp, a, b, u, c, r⟩
  · exact ⟨.bot, hj, in_box.mpr ⟨rfl, a, b, le_of_eq c.symm, le_of_eq c, d0, d1⟩⟩
  · exact ⟨.lend, hj, in_box.mpr ⟨rfl, le_of_eq a.symm, le_of_eq a, b, le_of_lt (under_one c), d0, d1⟩⟩
  · exact ⟨.rend, hj, in_box.mpr ⟨rfl, le_of_eq a.symm, le_of_eq a, b, le_of_lt (under_one c), d0, d1⟩⟩
  · have l := ceil_bounds (R := R) m k a b
    rw [← c] at l
    rcases lt_or_ge (nat k + half 1) x with v | v
    · refine ⟨.strip (2*k+1), ⟨hj, by omega⟩, in_box.mpr ⟨rfl, ?_, ?_, l.1, l.2, d0, d1⟩⟩
      · rw [half_odd]; exact le_of_lt v
      · rw [half_odd]; show x ≤ _; lin only [b, t2]
    · refine ⟨.strip (2*k), ⟨hj, by omega⟩, in_box.mpr ⟨rfl, ?_, ?_, l.1, l.2, d0, d1⟩⟩
      · rw [half_even]; exact a
      · rw [half_even]; exact v
  · have low : ∀ q : Nat, x = nat q → bottom m + 1 ≤ y := fun q e => by
      have f : (nat q : R) ≤ nat q + 1 := by lin only [z]
      have g := u q (le_of_eq e.symm) (by rw [e]; exact f)
      have g' := (ceil_bounds (R := R) m q (le_refl _) f).1
      rw [e] at g
      lin only [g, g']
    rcases r with r | r | r
    · exact ⟨.sideL p, ⟨hj, hp⟩, in_box.mpr ⟨rfl, le_of_eq r.symm, le_of_eq r, low _ r, c, d0, d1⟩⟩
    · exact ⟨.sideR p, ⟨hj, hp⟩, in_box.mpr ⟨rfl, le_of_eq r.symm, le_of_eq r, low _ r, c, d0, d1⟩⟩
    · exact ⟨.roof p, ⟨hj, hp, top p hp a b r⟩, in_box.mpr ⟨rfl, a, b, le_of_eq r.symm, c, d0, d1⟩⟩

end Label


section Label

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

/-- Two rooms do not share a line `x = t`. -/
theorem same_room {p q : Nat} {t : R} (a : nat (col m 0 p) ≤ t) (b : t ≤ nat (col m (m+1) p))
    (c : nat (col m 0 q) ≤ t) (d : t ≤ nat (col m (m+1) q)) : p = q := by
  have z := zero_lt_one (R := R)
  rcases Nat.lt_trichotomy p q with h | h | h
  · have v := nat_lt (R := R) (room_lt (m := m) (i := 0) (k := m+1) (Nat.le_refl _) h)
    exact (show False by lin only [v, b, c, z]).elim
  · exact h
  · have v := nat_lt (R := R) (room_lt (m := m) (i := 0) (k := m+1) (Nat.le_refl _) h)
    exact (show False by lin only [v, d, a, z]).elim

theorem free_cover (hS : ∀ p, p < n → ∃ j, j ≤ m ∧ S j p = true) {P : Co → R} (f : Free n m S P) :
    ∃ k : Nat × Kind, Valid n m S k.1 k.2 ∧ In (lowCell n m k.1 k.2).list P := by
  have hh := half_half (R := R)
  rcases free_pt f with ⟨x, y, e, w⟩ | ⟨j, x, y, d, hj, d0, d1, e, h, r⟩
  · have pick : ∃ j, j ≤ m ∧ ∀ p, p < n → nat (col m 0 p) ≤ x → x ≤ nat (col m (m+1) p) → y = 1 → S j p = true := by
      by_cases u : ∃ p, p < n ∧ nat (col m 0 p) ≤ x ∧ x ≤ nat (col m (m+1) p)
      · obtain ⟨p, hp, a, b⟩ := u
        obtain ⟨j, hj, s⟩ := hS p hp
        exact ⟨j, hj, fun q _ c d _ => by rw [← same_room a b c d]; exact s⟩
      · exact ⟨0, Nat.zero_le _, fun p hp a b _ => (u ⟨p, hp, a, b⟩).elim⟩
    obtain ⟨j, hj, t⟩ := pick
    obtain ⟨k, v, i⟩ := wall_cover hj w (le_refl 0) (le_of_lt half_pos) t
    exact ⟨(j, k), v, by rw [e j]; exact i⟩
  · rcases lt_or_ge d (half 1) with u | u
    · rcases r with r | ⟨w, _⟩
      · rw [r] at u
        exact (show False by lin only [u, hh, half_pos (R := R)]).elim
      · obtain ⟨k, v, i⟩ := wall_cover (S := S) hj w (le_of_lt d0) (le_of_lt u) fun p _ a b c =>
          open_room h (fun k l l' => by rw [c]; exact under_one (ceil_bounds m k l l').2) a b
        exact ⟨(j, k), v, by rw [e]; exact i⟩
    · refine ⟨(j, .up), hj, ?_⟩
      rw [e]
      obtain ⟨b, k, hk, l, l', s⟩ := h
      have a1 := nat_nonneg (R := R) k
      have a2 := nat_le (R := R) hk
      refine in_box.mpr ⟨rfl, ?_, ?_, ?_, ?_, u, d1⟩
      · show (0 : R) ≤ x; lin only [a1, l]
      · show x ≤ nat (n*(m+2)) + 1; lin only [a2, l']
      · show bottom m ≤ y; lin only [b]
      · show y ≤ 1
        rcases s with s | ⟨_, s⟩
        · exact le_of_lt (under_one (le_trans s (ceil_bounds m k (by lin only [l]) (by lin only [l'])).2))
        · exact s

theorem left_of {i k p q : Nat} (hi : i ≤ m+1) (hk : k ≤ m+1) : col m k q < col m i p ↔ q < p ∨ (q = p ∧ k < i) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy q p with u | u | u
    · exact .inl u
    · subst u; unfold col at h; exact .inr ⟨rfl, by omega⟩
    · have v := room_lt (m := m) (i := k) (k := i) hi u
      omega
  · rintro (h | ⟨h, l⟩)
    · exact room_lt hk h
    · subst h; unfold col; omega

/-- Give every room a group element such that the product over the open rooms of each page
is `1`. Then there is a good label on all free positions that is the rough label on each piece. -/
theorem count_label {x : Nat → G} (rel : ∀ j, j ≤ m → pr x (fun q => S j q = true) n = 1)
    (hS : ∀ p, p < n → ∃ j, j ≤ m ∧ S j p = true) :
    ∃ L : (Co → R) → (Co → R) → G, Good (Free n m S) L ∧ ∀ k : Nat × Kind, Valid n m S k.1 k.2 →
      ∀ P Q, Seg (Free n m S) P Q → In (lowCell n m k.1 k.2).list P → In (lowCell n m k.1 k.2).list Q →
        L P Q = rough n m S x P Q := by
  refine cells_good (fun k => cell_affine _) lowNames_all (fun P f => free_cover hS f) ?_
  rintro ⟨j, k⟩ v
  cases k with
  | up => exact up_good fun P h p => p (in_box.mp h).2.2.2.2.2.1
  | bot => exact bot_good v _ _ _ _
  | lend => exact left_good v _ _ _ _
  | rend => exact right_good v (rel j v) _ _ _ _
  | strip e => exact strip_good v.1 e
  | sideL p =>
    have hj : j ≤ m := v.1
    refine side_good hj (fun q => q < p) (fun q _ => ?_) (fun q _ => ?_) _ _
    · rw [left_of (by omega) (by omega)]; omega
    · rw [left_of (by omega) (by omega)]; omega
  | sideR p =>
    have hj : j ≤ m := v.1
    refine side_good hj (fun q => q ≤ p) (fun q _ => ?_) (fun q _ => ?_) _ _
    · rw [left_of (by omega) (by omega)]; omega
    · rw [left_of (by omega) (by omega)]; omega
  | roof p => exact roof_good v.1 v.2.1 v.2.2 _ _

end Label


/-! ## The five pieces around a window

On the top side of the hall over column `c` a point is given by `x` and its height `d`. A window of
page `j` is the patch where `read1` and `read2` stay between `-2` and `2` and `d` is not too large.
So its outside is covered by five half planes. -/

section Cuts

variable {R : Type} [Fld R]

def big (m : Nat) : R := 8 * ((nat m + 1) * (nat m + 1))
def read1 (m j c : Nat) (x d : R) : R :=
  4 * (nat m + 1) * (big m * (2 * x - (2 * nat c + 1)) + 2 * nat j * (1 - 2 * d))
def read2 (m j c : Nat) (x d : R) : R :=
  4 * (nat m + 1) * (1 - 2 * d - 2 * nat j * big m * (2 * x - (2 * nat c + 1)))

/-- The five half planes. -/
def cut (i m j c : Nat) (x d : R) : R :=
  match i with
  | 0 => read1 m j c x d - 2
  | 1 => -2 - read1 m j c x d
  | 2 => read2 m j c x d - 2
  | 3 => -2 - read2 m j c x d
  | _ => 2 * big m * (4 * (nat m + 1)) * d - (big m * (4 * (nat m + 1)) + 2)

theorem cut_affine (i m j c : Nat) (x d : R) : cut i m j c x d =
    (cut i m j c 1 0 - cut i m j c 0 0) * x + (cut i m j c 0 1 - cut i m j c 0 0) * d + cut i m j c 0 0 := by
  unfold cut; split <;> (try unfold read1) <;> (try unfold read2) <;> ring

variable {m j c : Nat} {x d : R}

theorem read1_mono {d' : R} (h : d ≤ d') : read1 m j c x d' ≤ read1 m j c x d := by
  have a := mul_nonneg (nat_nonneg (R := R) j) (sub_nonneg h)
  have b := mul_nonneg (nat_nonneg (R := R) m) a
  unfold read1; lin only [a, b]

theorem read2_mono {d' : R} (h : d ≤ d') : read2 m j c x d' ≤ read2 m j c x d := by
  have b := mul_nonneg (nat_nonneg (R := R) m) (sub_nonneg h)
  unfold read2; lin only [b, h]

theorem read1_left (hj : j ≤ m) (d0 : 0 ≤ d) : read1 m j c (nat c) d ≤ -2 := by
  have z := zero_lt_one (R := R)
  have a := nat_nonneg (R := R) m
  have b := nat_nonneg (R := R) j
  have e := sub_nonneg (nat_le (R := R) hj)
  have h1 := mul_nonneg b d0
  have h2 := mul_nonneg a h1
  have h3 := mul_nonneg a e
  have h4 := mul_nonneg a a
  have h5 := mul_nonneg a h4
  unfold read1 big; lin only [z, a, b, e, h1, h2, h3, h4, h5]

theorem read1_right (hj : j ≤ m) (d1 : d ≤ 1) : 2 ≤ read1 m j c (nat c + 1) d := by
  have z := zero_lt_one (R := R)
  have a := nat_nonneg (R := R) m
  have b := nat_nonneg (R := R) j
  have e := sub_nonneg (nat_le (R := R) hj)
  have h1 := mul_nonneg b (sub_nonneg d1)
  have h2 := mul_nonneg a h1
  have h3 := mul_nonneg a e
  have h4 := mul_nonneg a a
  have h5 := mul_nonneg a h4
  unfold read1 big; lin only [z, a, b, e, h1, h2, h3, h4, h5]

theorem read2_left (hj : 1 ≤ j) (d1 : d ≤ 1) : 2 ≤ read2 m j c (nat c) d := by
  have z := zero_lt_one (R := R)
  have a := nat_nonneg (R := R) m
  have b : (1 : R) ≤ nat j := by have t := nat_lt (R := R) hj; rw [nat_zero] at t; lin only [t]
  have b := sub_nonneg b
  have h1 := mul_nonneg a (sub_nonneg d1)
  have h4 := mul_nonneg a a
  have h5 := mul_nonneg a h4
  have k1 := mul_nonneg b a
  have k2 := mul_nonneg b h4
  have k3 := mul_nonneg b h5
  unfold read2 big; lin only [z, a, b, d1, h1, h4, h5, k1, k2, k3]

theorem read2_right (hj : 1 ≤ j) (d0 : 0 ≤ d) : read2 m j c (nat c + 1) d ≤ -2 := by
  have z := zero_lt_one (R := R)
  have a := nat_nonneg (R := R) m
  have b : (1 : R) ≤ nat j := by have t := nat_lt (R := R) hj; rw [nat_zero] at t; lin only [t]
  have b := sub_nonneg b
  have h1 := mul_nonneg a d0
  have h4 := mul_nonneg a a
  have h5 := mul_nonneg a h4
  have k1 := mul_nonneg b a
  have k2 := mul_nonneg b h4
  have k3 := mul_nonneg b h5
  unfold read2 big; lin only [z, a, b, d0, h1, h4, h5, k1, k2, k3]

/-- At height zero one of the two lower pieces contains the point. -/
theorem low_pick (hj : 1 ≤ j) : 0 ≤ cut 0 m j c x 0 ∨ 0 ≤ cut 2 m j c x 0 := by
  have z := zero_lt_one (R := R)
  have a := nat_nonneg (R := R) m
  have b : (1 : R) ≤ nat j := by have t := nat_lt (R := R) hj; rw [nat_zero] at t; lin only [t]
  have b := sub_nonneg b
  have h4 := mul_nonneg a a
  have h5 := mul_nonneg a h4
  rcases Num.le_total' 0 (2 * x - (2 * nat c + 1)) with h | h
  · left
    have u0 := h
    have u1 := mul_nonneg h a
    have u2 := mul_nonneg h h4
    have u3 := mul_nonneg h h5
    have k1 := mul_nonneg b a
    show 0 ≤ read1 m j c x 0 - 2
    unfold read1 big; lin only [z, a, b, k1, u0, u1, u2, u3]
  · right
    have h' : 0 ≤ -(2 * x - (2 * nat c + 1)) := by lin only [h]
    have b' := nat_nonneg (R := R) j
    have u0 := mul_nonneg b' h'
    have u1 := mul_nonneg u0 a
    have u2 := mul_nonneg u0 h4
    have u3 := mul_nonneg u0 h5
    show 0 ≤ read2 m j c x 0 - 2
    unfold read2 big; lin only [z, a, u0, u1, u2, u3]

theorem cut4_one (h : d = 1) : 0 ≤ cut 4 m j c x d := by
  have a := nat_nonneg (R := R) m
  have h4 := mul_nonneg a a
  have h5 := mul_nonneg a h4
  have z := zero_lt_one (R := R)
  subst h
  show 0 ≤ 2 * big m * (4 * (nat m + 1)) * 1 - (big m * (4 * (nat m + 1)) + 2)
  unfold big; lin only [z, a, h4, h5]

theorem cut4_zero (h : 0 ≤ cut 4 m j c x d) : 0 < d := by
  have a := nat_nonneg (R := R) m
  have h4 := mul_nonneg a a
  have h5 := mul_nonneg a h4
  have z := zero_lt_one (R := R)
  have h : 0 ≤ 2 * big m * (4 * (nat m + 1)) * d - (big m * (4 * (nat m + 1)) + 2) := h
  intro g
  have g : 0 ≤ -d := by lin only [g]
  have k1 := mul_nonneg g a
  have k2 := mul_nonneg g h4
  have k3 := mul_nonneg g h5
  unfold big at h; lin only [h, z, a, h4, h5, g, k1, k2, k3]

end Cuts


/-! ## Pieces that carry a play up to the floor of a page or down to height zero -/

section Pieces2

variable {R : Type} [Fld R] {n m : Nat} {S : Nat → Nat → Bool}

/-- Column `c` carries a window of page `j`. -/
def Win (n m : Nat) (S : Nat → Nat → Bool) (j c : Nat) : Prop := ∃ p, p < n ∧ S j p = true ∧ c = col m j p

theorem mk_page {j c : Nat} {x y : R} (b : bottom m ≤ y) (hc : c ≤ n*(m+2)) (h1 : nat c ≤ x) (h2 : x ≤ nat c + 1)
    (h : y ≤ ceil m c x ∨ (isOpen m S j c = true ∧ y ≤ 1)) : InPage n m S j 1 x y :=
  ⟨by rw [mul_one]; exact b, c, hc, by rw [mul_one]; exact h1, by rw [mul_one]; exact h2, h⟩

theorem mk_top {c : Nat} {x y : R} (hc : c ≤ n*(m+2)) (h1 : nat c ≤ x) (h2 : x ≤ nat c + 1)
    (h : y = bottom m ∨ y = ceil m c x ∨ (isRoom m c = true ∧ y = 1)) : OnWall n m 1 x y :=
  .inl ⟨c, hc, by rw [mul_one]; exact h1, by rw [mul_one]; exact h2, by rw [mul_one]; exact h⟩

theorem mk_end {x y : R} (h : x = 0 ∨ x = nat (n*(m+2)) + 1) (h1 : bottom m ≤ y) (h2 : y ≤ 0) : OnWall n m 1 x y :=
  .inr (.inl ⟨by rw [mul_one]; exact h, by rw [mul_one]; exact h1, h2⟩)

theorem mk_side {c : Nat} {x y : R} (hc : c < n*(m+2)) (r : isRoom m c ≠ isRoom m (c+1)) (h : x = nat (c+1))
    (h1 : top m (c+1) ≤ y) (h2 : y ≤ 1) : OnWall n m 1 x y :=
  .inr (.inr ⟨c, hc, r, by rw [mul_one, h, nat_succ], by rw [mul_one]; exact h1, h2⟩)

/-- What a window says about a point, in terms of the two readings. -/
theorem hole_reads {j p : Nat} (hj : j ≤ m) {x y d : R} (h : Hole m j p 1 (pose (pt j x y d))) :
    nat (col m j p) ≤ x ∧ x ≤ nat (col m j p) + 1 ∧ y = ceil m (col m j p) x ∧ ∀ i, ¬ 0 ≤ cut i m j (col m j p) x d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h1 : nat (col m j p) * 1 ≤ x := h1
  have h2 : x ≤ (nat (col m j p) + 1) * 1 := h2
  have h3 : y = ceil m (col m j p) x := h3
  have s : ceil m (col m j p) x = _ := step_height hj 1 x
  have e1 : 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) = read1 m j (col m j p) x d := by unfold read1 big; ring
  have e2 : 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) =
      read2 m j (col m j p) x d := by rw [h3, s]; unfold read2 big; ring
  have h4 : 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) < 2 * 1 := h4
  have h5 : -(2 * 1) < 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) := h5
  have h6 : 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) < 2 * 1 := h6
  have h7 : -(2 * 1) < 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) := h7
  have h8 : 2 * (8 * ((nat m + 1) * (nat m + 1))) * (4 * (nat m + 1)) * d <
      (8 * ((nat m + 1) * (nat m + 1)) * (4 * (nat m + 1)) + 2) * 1 := h8
  rw [e1] at h4 h5
  rw [e2] at h6 h7
  refine ⟨by lin only [h1], by lin only [h2], h3, fun i => ?_⟩
  unfold cut big
  split <;> intro g
  · lin only [h4, g]
  · lin only [h5, g]
  · lin only [h6, g]
  · lin only [h7, g]
  · lin only [h8, g]

theorem hole_inside {j p : Nat} (hj : j ≤ m) {x y d : R} (d0 : 0 ≤ d) (d1 : d ≤ 1) (h : Hole m j p 1 (pose (pt j x y d))) :
    nat (col m j p) < x ∧ x < nat (col m j p) + 1 := by
  obtain ⟨h1, h2, _, h⟩ := hole_reads hj h
  constructor
  · intro g
    have e := Num.le_antisymm' _ _ h1 g
    refine h 1 ?_
    rw [← e]
    exact sub_nonneg (read1_left hj d0)
  · intro g
    have e := Num.le_antisymm' _ _ g h2
    refine h 0 ?_
    rw [← e]
    exact sub_nonneg (read1_right hj d1)

/-- A point that is in no window piece of its page lies in the window or on one of the five pieces. -/
theorem cut_or_hole {j p : Nat} (hj : j ≤ m) {x y d : R} (h1 : nat (col m j p) ≤ x) (h2 : x ≤ nat (col m j p) + 1)
    (h3 : y = ceil m (col m j p) x) (h : ¬ Hole m j p 1 (pose (pt j x y d))) : ∃ i, i ≤ 4 ∧ 0 ≤ cut i m j (col m j p) x d := by
  apply Classical.byContradiction
  intro g
  have c (i : Nat) (hi : i ≤ 4) : ¬ 0 ≤ cut i m j (col m j p) x d := fun k => g ⟨i, hi, k⟩
  have c0 : ¬ 0 ≤ read1 m j (col m j p) x d - 2 := c 0 (by omega)
  have c1 : ¬ 0 ≤ -2 - read1 m j (col m j p) x d := c 1 (by omega)
  have c2 : ¬ 0 ≤ read2 m j (col m j p) x d - 2 := c 2 (by omega)
  have c3 : ¬ 0 ≤ -2 - read2 m j (col m j p) x d := c 3 (by omega)
  have c4 : ¬ 0 ≤ 2 * big m * (4 * (nat m + 1)) * d - (big m * (4 * (nat m + 1)) + 2) := c 4 (by omega)
  have s : ceil m (col m j p) x = _ := step_height hj 1 x
  have e1 : 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) = read1 m j (col m j p) x d := by unfold read1 big; ring
  have e2 : 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) =
      read2 m j (col m j p) x d := by rw [h3, s]; unfold read2 big; ring
  unfold big at c4
  refine h ⟨show nat (col m j p) * 1 ≤ x by lin only [h1], show x ≤ (nat (col m j p) + 1) * 1 by lin only [h2], h3, ?_, ?_, ?_, ?_, ?_⟩
  · show 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d)) < 2 * 1
    rw [e1]; lin only [c0]
  · show -(2 * 1) < 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m j p) + 1) * 1) +
      2 * nat j * (1 - 2 * d))
    rw [e1]; lin only [c1]
  · show 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d) < 2 * 1
    rw [e2]; lin only [c2]
  · show -(2 * 1) < 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat j * nat j * 1) + 1 - 2 * d)
    rw [e2]; lin only [c3]
  · show 2 * (8 * ((nat m + 1) * (nat m + 1))) * (4 * (nat m + 1)) * d <
      (8 * ((nat m + 1) * (nat m + 1)) * (4 * (nat m + 1)) + 2) * 1
    lin only [c4]

end Pieces2


/-! ## The free positions as a list of convex pieces -/

section AllPieces

variable {R : Type} [Fld R] {n m : Nat} {S : Nat → Nat → Bool}

/-- A strip along the ceiling of column `c`, cut by one more half plane. -/
def line (m j c : Nat) (e1 e2 e3 : R) : Cell R :=
  ⟨j, nat c, nat c + 1, top m (c+1) - top m c, top m c - (top m (c+1) - top m c) * nat c,
    top m (c+1) - top m c, top m c - (top m (c+1) - top m c) * nat c, 0, 1, e1, e2, e3⟩

theorem in_line {j c : Nat} {e1 e2 e3 : R} {P : Co → R} : In (line m j c e1 e2 e3).list P ↔
    OfPage j P ∧ nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ P .y = ceil m c (P .x) ∧ 0 ≤ P .d ∧ P .d ≤ 1 ∧
      0 ≤ e1 * P .x + e2 * P .d + e3 := by
  rw [in_cell, ceil_eq]
  constructor
  · rintro ⟨h, a, b, c, d, e, f, g⟩
    exact ⟨h, a, b, Num.le_antisymm' _ _ d c, e, f, g⟩
  · rintro ⟨h, a, b, c, e, f, g⟩
    exact ⟨h, a, b, le_of_eq c.symm, le_of_eq c, e, f, g⟩

inductive Piece
  | bot | lend | rend
  | wall (c : Nat) | hole (i c : Nat)
  | sideL (p : Nat) | sideT (p : Nat) | sideR (p : Nat)
  | hall (c : Nat) | room (p : Nat)

/-- The pieces of page `j`. The first eight kinds are upright sheets over the walls and the
last two kinds lie on the floor of the page, at height one. -/
def piece (n m j : Nat) : Piece → Cell R
  | .bot => box j 0 (nat (n*(m+2)) + 1) (bottom m) (bottom m) 0 1
  | .lend => box j 0 0 (bottom m) 0 0 1
  | .rend => box j (nat (n*(m+2)) + 1) (nat (n*(m+2)) + 1) (bottom m) 0 0 1
  | .wall c => line m j c 0 0 0
  | .hole i c => line m j c (cut i m j c 1 0 - cut i m j c 0 0) (cut i m j c 0 1 - cut i m j c 0 0) (cut i m j c 0 0)
  | .sideL p => box j (nat (col m 0 p)) (nat (col m 0 p)) 0 1 0 1
  | .sideT p => box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 1
  | .sideR p => box j (nat (col m (m+1) p)) (nat (col m (m+1) p)) (top m (col m (m+1) p)) 1 0 1
  | .hall c => ⟨j, nat c, nat c + 1, 0, bottom m, top m (c+1) - top m c,
      top m c - (top m (c+1) - top m c) * nat c, 1, 1, 0, 0, 0⟩
  | .room p => box j (nat (col m 0 p)) (nat (col m (m+1) p)) (bottom m) 1 1 1

/-- The pieces that occur on page `j`. -/
def Has (n m : Nat) (S : Nat → Nat → Bool) (j : Nat) : Piece → Prop
  | .wall c => j ≤ m ∧ c ≤ n*(m+2) ∧ ¬ Win n m S j c
  | .hole i c => j ≤ m ∧ i ≤ 4 ∧ Win n m S j c
  | .sideL p => j ≤ m ∧ p < n ∧ S j p = true
  | .sideT p => j ≤ m ∧ p < n ∧ S j p = true
  | .sideR p => j ≤ m ∧ p < n ∧ S j p = true
  | .hall c => j ≤ m ∧ c ≤ n*(m+2)
  | .room p => j ≤ m ∧ p < n ∧ S j p = true
  | _ => j ≤ m

theorem in_wall {j c : Nat} {P : Co → R} : In (piece n m j (.wall c)).list P ↔
    OfPage j P ∧ nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ P .y = ceil m c (P .x) ∧ 0 ≤ P .d ∧ P .d ≤ 1 := by
  show In (line m j c 0 0 0).list P ↔ _
  rw [in_line]
  constructor
  · rintro ⟨h, a, b, c, d, e, _⟩; exact ⟨h, a, b, c, d, e⟩
  · rintro ⟨h, a, b, c, d, e⟩; exact ⟨h, a, b, c, d, e, by lin only []⟩

theorem in_hole {j i c : Nat} {P : Co → R} : In (piece n m j (.hole i c)).list P ↔
    OfPage j P ∧ nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ P .y = ceil m c (P .x) ∧ 0 ≤ P .d ∧ P .d ≤ 1 ∧
      0 ≤ cut i m j c (P .x) (P .d) := by
  show In (line m j c _ _ _).list P ↔ _
  rw [in_line, cut_affine i m j c (P .x) (P .d)]

theorem in_hall {j c : Nat} {P : Co → R} : In (piece n m j (.hall c)).list P ↔
    OfPage j P ∧ nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ bottom m ≤ P .y ∧ P .y ≤ ceil m c (P .x) ∧ P .d = 1 := by
  rw [in_cell, ceil_eq]
  show OfPage j P ∧ (nat c ≤ P .x ∧ P .x ≤ nat c + 1 ∧ 0 * P .x + bottom m ≤ P .y ∧
    P .y ≤ (top m (c+1) - top m c) * P .x + (top m c - (top m (c+1) - top m c) * nat c) ∧ 1 ≤ P .d ∧ P .d ≤ 1 ∧
    (0 : R) ≤ 0 * P .x + 0 * P .d + 0) ↔ _
  constructor
  · rintro ⟨h, a, b, c, d, e, f, _⟩
    exact ⟨h, a, b, by lin only [c], d, Num.le_antisymm' _ _ f e⟩
  · rintro ⟨h, a, b, c, d, e⟩
    exact ⟨h, a, b, by lin only [c], d, le_of_eq e.symm, le_of_eq e, by lin only []⟩

/-- A whole number in the range of the plan lies in no window. -/
theorem whole_hole {j a : Nat} (hj : j ≤ m) {y d : R} (d0 : 0 ≤ d) (d1 : d ≤ 1) (p : Nat) :
    ¬ Hole m j p 1 (pose (pt j (nat a) y d)) := fun h => by
  obtain ⟨g1, g2⟩ := hole_inside hj d0 d1 h
  rw [← nat_succ] at g2
  have a1 := cast_lt g1
  have a2 := cast_lt g2
  omega

theorem room_col {j p c : Nat} (h1 : col m 0 p ≤ c) (h2 : c < col m (m+1) p) (s : S j p = true) :
    isRoom m c = true ∧ isOpen m S j c = true := by
  have e : c = col m (c - col m 0 p) p := by unfold col at *; omega
  have f := col_room (m := m) (i := c - col m 0 p) p (by unfold col at *; omega)
  rw [← e] at f
  refine ⟨f.1, ?_⟩
  unfold isOpen; rw [f.1, f.2, s]; rfl

theorem left_wall (m p : Nat) : isRoom m (p*(m+2)) = false ∧ p*(m+2) + 1 = col m 0 p := ⟨isRoom_last p m, rfl⟩

theorem right_wall (m p : Nat) : isRoom m (col m (m+1) p) = false ∧ col m m p + 1 = col m (m+1) p := by
  have e : col m (m+1) p = (p+1)*(m+2) := by rw [Nat.succ_mul]; unfold col; omega
  exact ⟨by rw [e]; exact isRoom_last (p+1) m, by unfold col; omega⟩

/-- Inside a room, a point of the plan lies in one of the columns of that room. -/
theorem room_find {p : Nat} {x : R} (h1 : nat (col m 0 p) ≤ x) (h2 : x ≤ nat (col m (m+1) p)) :
    ∃ c, col m 0 p ≤ c ∧ c < col m (m+1) p ∧ nat c ≤ x ∧ x ≤ nat c + 1 := by
  obtain ⟨i, hi, a, b⟩ := find_column (col m 0 p) x m h1 (by
    rw [← nat_succ]
    have e : col m 0 p + m + 1 = col m (m+1) p := by unfold col; omega
    exact e ▸ h2)
  exact ⟨col m 0 p + i, by omega, by unfold col; omega, a, b⟩

/-- Every position in a piece is free. -/
theorem piece_free {j : Nat} {k : Piece} (v : Has n m S j k) {P : Co → R} (h : In (piece n m j k).list P) : Free n m S P := by
  have z := zero_lt_one (R := R)
  have bl := bottom_low (R := R) m
  cases k with
  | bot =>
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have y := Num.le_antisymm' _ _ d c
    obtain ⟨i, hi, g1, g2⟩ := find_column 0 (P .x) (n*(m+2)) (by rw [nat_zero]; exact a) (by rw [Nat.zero_add]; exact b)
    rw [Nat.zero_add] at g1 g2
    have u := (ceil_bounds m i g1 g2).1
    rw [e, y]
    refine free_sheet v (mk_page (le_refl _) hi g1 g2 (.inl (by lin only [u, z]))) (mk_top hi g1 g2 (.inl rfl)) d0 d1 fun p _ _ k => ?_
    obtain ⟨t1, t2, t3, _⟩ := hole_reads v k
    have t := (ceil_bounds m _ t1 t2).1
    lin only [t, t3, z]
  | lend =>
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have x : P .x = nat 0 := by rw [nat_zero]; exact Num.le_antisymm' _ _ b a
    have g : (nat 0 : R) ≤ nat 0 + 1 := by lin only [z]
    rw [e, x]
    refine free_sheet v (mk_page c (Nat.zero_le _) (le_refl _) g (.inl ?_)) (mk_end (.inl nat_zero) c d) d0 d1 fun p _ _ => whole_hole v d0 d1 p
    rw [ceil_left, top_zero]; exact d
  | rend =>
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have x : P .x = nat (n*(m+2)+1) := by rw [nat_succ]; exact Num.le_antisymm' _ _ b a
    have g : (nat (n*(m+2)) : R) ≤ nat (n*(m+2)+1) := nat_le (Nat.le_succ _)
    rw [e, x]
    refine free_sheet v (mk_page c (Nat.le_refl _) g (le_of_eq (nat_succ _)) (.inl ?_)) (mk_end (.inr (nat_succ _)) c d) d0 d1 fun p _ _ => whole_hole v d0 d1 p
    rw [nat_succ, ceil_right, top_end]; exact d
  | wall c =>
    obtain ⟨hj, hc, nw⟩ := v
    obtain ⟨e, a, b, y, d0, d1⟩ := in_wall.mp h
    have u := (ceil_bounds m c a b).1
    rw [e]
    refine free_sheet hj (mk_page (by lin only [u, y, z]) hc a b (.inl (le_of_eq y))) (mk_top hc a b (.inr (.inl y))) d0 d1 fun p hp s k => ?_
    obtain ⟨t1, t2⟩ := hole_inside hj d0 d1 k
    exact nw ⟨p, hp, s, one_column a b t1 t2⟩
  | hole i c =>
    obtain ⟨hj, _, q, hq, _, cq⟩ := v
    obtain ⟨e, a, b, y, d0, d1, g⟩ := in_hole.mp h
    have u := (ceil_bounds m c a b).1
    have hc : c ≤ n*(m+2) := by rw [cq]; exact Nat.le_of_lt (col_lt hj hq)
    rw [e]
    refine free_sheet hj (mk_page (by lin only [u, y, z]) hc a b (.inl (le_of_eq y))) (mk_top hc a b (.inr (.inl y))) d0 d1 fun p hp s k => ?_
    obtain ⟨t1, t2⟩ := hole_inside hj d0 d1 k
    have f := one_column a b t1 t2
    rw [f] at g
    exact (hole_reads hj k).2.2.2 i g
  | sideL p =>
    obtain ⟨hj, hp, s⟩ := v
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have x := Num.le_antisymm' _ _ b a
    have w := left_wall m p
    have r := room_col (S := S) (j := j) (p := p) (c := col m 0 p) (Nat.le_refl _) (by unfold col; omega) s
    have g : (nat (col m 0 p) : R) ≤ nat (col m 0 p) + 1 := by lin only [z]
    have l := col_lt (n := n) (Nat.zero_le m) hp
    rw [e, x]
    refine free_sheet hj (mk_page (by lin only [bl, c, z]) (Nat.le_of_lt l) (le_refl _) g (.inr ⟨r.2, d⟩))
      (mk_side (c := p*(m+2)) (by rw [← w.2] at l; omega) (by rw [w.1, w.2, r.1]; decide) (by rw [w.2]) ?_ d) d0 d1 fun p _ _ => whole_hole hj d0 d1 p
    rw [w.2, top_col p (Nat.zero_le _), nat_zero]; lin only [c]
  | sideT p =>
    obtain ⟨hj, hp, s⟩ := v
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have y := Num.le_antisymm' _ _ d c
    obtain ⟨i, i1, i2, g1, g2⟩ := room_find a b
    have r := room_col (S := S) (j := j) i1 i2 s
    have hi : i ≤ n*(m+2) := Nat.le_trans (Nat.le_of_lt i2) (col_last hp)
    rw [e, y]
    refine free_sheet hj (mk_page (by lin only [bl, z]) hi g1 g2 (.inr ⟨r.2, le_refl _⟩)) (mk_top hi g1 g2 (.inr (.inr ⟨r.1, rfl⟩))) d0 d1 fun p _ _ k => ?_
    obtain ⟨t1, t2, t3, _⟩ := hole_reads hj k
    have t := (ceil_bounds m _ t1 t2).2
    rw [← t3] at t
    exact zero_lt_one (R := R) t
  | sideR p =>
    obtain ⟨hj, hp, s⟩ := v
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    have x := Num.le_antisymm' _ _ b a
    have w := right_wall m p
    have r := room_col (S := S) (j := j) (p := p) (c := col m m p) (Nat.add_le_add_left (Nat.zero_le m) _) (Nat.lt_succ_self _) s
    have g : (nat (col m m p) : R) ≤ nat (col m (m+1) p) := nat_le (by rw [← w.2]; exact Nat.le_succ _)
    have l := col_lt (n := n) (Nat.le_refl m) hp
    have u := (top_bounds (R := R) m (col m (m+1) p)).1
    rw [e, x]
    exact free_sheet hj (mk_page (by lin only [u, c, z]) (Nat.le_of_lt l) g (by rw [← nat_succ, w.2]; exact le_refl _) (.inr ⟨r.2, d⟩))
      (mk_side l (by rw [w.2, w.1, r.1]; decide) (by rw [w.2]) (by rw [w.2]; exact c) d) d0 d1 fun p _ _ => whole_hole hj d0 d1 p
  | hall c =>
    obtain ⟨e, a, b, c, d, f⟩ := in_hall.mp h
    rw [e, f]
    exact free_full v.1 (mk_page c v.2 a b (.inl d))
  | room p =>
    obtain ⟨hj, hp, s⟩ := v
    obtain ⟨e, a, b, c, d, d0, d1⟩ := in_box.mp h
    obtain ⟨i, i1, i2, g1, g2⟩ := room_find a b
    have r := room_col (S := S) (j := j) i1 i2 s
    rw [e, Num.le_antisymm' _ _ d1 d0]
    exact free_full hj (mk_page c (Nat.le_trans (Nat.le_of_lt i2) (col_last hp)) g1 g2 (.inr ⟨r.2, d⟩))

end AllPieces


/-! ## Carrying the home position to a point over the floor of a page -/

section Carry

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}
  {L : (Co → R) → (Co → R) → G}

/-- The home position. It lies on the lower edge of the plan at height zero. -/
def start (m : Nat) : Co → R := pt 0 0 (bottom m) 0
/-- The point of the floor of page `j` under `P`, moved to the lower edge of the plan. -/
def base (m j : Nat) (P : Co → R) : Co → R := pt j (P .x) (bottom m) 1
/-- The point of the floor of page `j` over `P`. -/
def over (j : Nat) (P : Co → R) : Co → R := pt j (P .x) (P .y) 1
/-- The point at height zero under `P`. -/
def drop (P : Co → R) : Co → R := pt 0 (P .x) (P .y) 0

theorem piece_add (g : Good (Free n m S) L) {j : Nat} {k : Piece} (v : Has n m S j k) {P Q T : Co → R}
    (hP : In (piece n m j k).list P) (hQ : In (piece n m j k).list Q) (hT : In (piece n m j k).list T) :
    L P Q * L Q T = L P T :=
  g P Q T (tri_mono (fun _ h => piece_free v h) (in_tri (cell_affine _) hP hQ hT))

theorem piece_self (g : Good (Free n m S) L) {j : Nat} {k : Piece} (v : Has n m S j k) {P : Co → R}
    (hP : In (piece n m j k).list P) : L P P = 1 := good_self g (piece_free v hP)

/-- The piece of the floor over a piece. -/
def flr (n m : Nat) : Piece → Piece
  | .bot => .bot
  | .lend => .hall 0
  | .rend => .hall (n*(m+2))
  | .wall c => .hall c
  | .hole _ c => .hall c
  | .hall c => .hall c
  | .sideL p => .room p
  | .sideT p => .room p
  | .sideR p => .room p
  | .room p => .room p

theorem win_le {j c : Nat} (hj : j ≤ m) (w : Win n m S j c) : c ≤ n*(m+2) := by
  obtain ⟨p, hp, _, e⟩ := w
  rw [e]; exact Nat.le_of_lt (col_lt hj hp)

theorem flr_has {j : Nat} {k : Piece} (v : Has n m S j k) : Has n m S j (flr n m k) := by
  cases k with
  | bot => exact v
  | lend => exact ⟨v, Nat.zero_le _⟩
  | rend => exact ⟨v, Nat.le_refl _⟩
  | wall c => exact ⟨v.1, v.2.1⟩
  | hole i c => exact ⟨v.1, win_le v.1 v.2.2⟩
  | hall c => exact v
  | sideL p => exact v
  | sideT p => exact v
  | sideR p => exact v
  | room p => exact v

theorem flr_in {j : Nat} {k : Piece} {P : Co → R} (h : In (piece n m j k).list P) :
    In (piece n m j (flr n m k)).list (base m j P) ∧ In (piece n m j (flr n m k)).list (over j P) := by
  have z := zero_lt_one (R := R)
  have bl := bottom_low (R := R) m
  have one : (0 : R) ≤ 1 := le_of_lt z
  cases k with
  | bot =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    exact ⟨in_box.mpr ⟨rfl, a, b, le_refl _, le_refl _, one, le_refl _⟩, in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩⟩
  | lend =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    have x : P .x = nat 0 := by rw [nat_zero]; exact Num.le_antisymm' _ _ b a
    have g : (nat 0 : R) ≤ nat 0 + 1 := by lin only [z]
    have e : ceil m 0 (nat 0 : R) = 0 := by rw [ceil_left, top_zero]
    unfold base over
    rw [x]
    exact ⟨in_hall.mpr ⟨rfl, le_refl _, g, le_refl _, by show bottom m ≤ ceil m 0 (nat 0); rw [e]; lin only [bl, z], rfl⟩,
      in_hall.mpr ⟨rfl, le_refl _, g, c, by show P .y ≤ ceil m 0 (nat 0); rw [e]; exact d, rfl⟩⟩
  | rend =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    have x : P .x = nat (n*(m+2)) + 1 := Num.le_antisymm' _ _ b a
    have g : (nat (n*(m+2)) : R) ≤ nat (n*(m+2)) + 1 := by lin only [z]
    have e : ceil m (n*(m+2)) (nat (n*(m+2)) + 1 : R) = 0 := by rw [ceil_right, top_end]
    unfold base over
    rw [x]
    exact ⟨in_hall.mpr ⟨rfl, g, le_refl _, le_refl _, by show bottom m ≤ ceil m _ (nat _ + 1); rw [e]; lin only [bl, z], rfl⟩,
      in_hall.mpr ⟨rfl, g, le_refl _, c, by show P .y ≤ ceil m _ (nat _ + 1); rw [e]; exact d, rfl⟩⟩
  | wall c =>
    obtain ⟨_, a, b, y, _, _⟩ := in_wall.mp h
    have u := (ceil_bounds m c a b).1
    exact ⟨in_hall.mpr ⟨rfl, a, b, le_refl _, by show bottom m ≤ ceil m c (P .x); lin only [u, z], rfl⟩,
      in_hall.mpr ⟨rfl, a, b, by show bottom m ≤ P .y; lin only [u, y, z], le_of_eq y, rfl⟩⟩
  | hole i c =>
    obtain ⟨_, a, b, y, _, _, _⟩ := in_hole.mp h
    have u := (ceil_bounds m c a b).1
    exact ⟨in_hall.mpr ⟨rfl, a, b, le_refl _, by show bottom m ≤ ceil m c (P .x); lin only [u, z], rfl⟩,
      in_hall.mpr ⟨rfl, a, b, by show bottom m ≤ P .y; lin only [u, y, z], le_of_eq y, rfl⟩⟩
  | hall c =>
    obtain ⟨_, a, b, y, y', _⟩ := in_hall.mp h
    exact ⟨in_hall.mpr ⟨rfl, a, b, le_refl _, le_trans y y', rfl⟩, in_hall.mpr ⟨rfl, a, b, y, y', rfl⟩⟩
  | sideL p =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    have w : (nat (col m 0 p) : R) ≤ nat (col m (m+1) p) := nat_le (by unfold col; omega)
    exact ⟨in_box.mpr ⟨rfl, a, le_trans b w, le_refl _, by show bottom m ≤ 1; lin only [bl, z], le_refl _, le_refl _⟩,
      in_box.mpr ⟨rfl, a, le_trans b w, by show bottom m ≤ P .y; lin only [bl, c, z], d, le_refl _, le_refl _⟩⟩
  | sideT p =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    exact ⟨in_box.mpr ⟨rfl, a, b, le_refl _, by show bottom m ≤ 1; lin only [bl, z], le_refl _, le_refl _⟩,
      in_box.mpr ⟨rfl, a, b, by show bottom m ≤ P .y; lin only [bl, c, z], d, le_refl _, le_refl _⟩⟩
  | sideR p =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    have w : (nat (col m 0 p) : R) ≤ nat (col m (m+1) p) := nat_le (by unfold col; omega)
    have u := (top_bounds (R := R) m (col m (m+1) p)).1
    exact ⟨in_box.mpr ⟨rfl, le_trans w a, b, le_refl _, by show bottom m ≤ 1; lin only [bl, z], le_refl _, le_refl _⟩,
      in_box.mpr ⟨rfl, le_trans w a, b, by show bottom m ≤ P .y; lin only [u, c, z], d, le_refl _, le_refl _⟩⟩
  | room p =>
    obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h
    exact ⟨in_box.mpr ⟨rfl, a, b, le_refl _, le_trans c d, le_refl _, le_refl _⟩,
      in_box.mpr ⟨rfl, a, b, c, d, le_refl _, le_refl _⟩⟩

/-- A piece that contains with each point the points over it. -/
def Up : Piece → Prop
  | .hole i _ => i = 1 ∨ i = 3 ∨ i = 4
  | _ => True

theorem over_in {j : Nat} {k : Piece} (u : Up k) {P : Co → R} (h : In (piece n m j k).list P) :
    In (piece n m j k).list (over j P) := by
  have one : (0 : R) ≤ 1 := le_of_lt zero_lt_one
  cases k with
  | bot => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | lend => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | rend => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | wall c => obtain ⟨_, a, b, c, _, _⟩ := in_wall.mp h; exact in_wall.mpr ⟨rfl, a, b, c, one, le_refl _⟩
  | hole i c =>
    obtain ⟨_, a, b, y, _, d1, g⟩ := in_hole.mp h
    refine in_hole.mpr ⟨rfl, a, b, y, one, le_refl _, ?_⟩
    show 0 ≤ cut i m j c (P .x) 1
    rcases u with e | e | e <;> subst e
    · have g' : 0 ≤ -2 - read1 m j c (P .x) (P .d) := g
      have r := read1_mono (m := m) (j := j) (c := c) (x := P .x) d1
      show 0 ≤ -2 - read1 m j c (P .x) 1
      lin only [g', r]
    · have g' : 0 ≤ -2 - read2 m j c (P .x) (P .d) := g
      have r := read2_mono (m := m) (j := j) (c := c) (x := P .x) d1
      show 0 ≤ -2 - read2 m j c (P .x) 1
      lin only [g', r]
    · exact cut4_one rfl
  | sideL p => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | sideT p => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | sideR p => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, one, le_refl _⟩
  | hall c => obtain ⟨_, a, b, c, d, _⟩ := in_hall.mp h; exact in_hall.mpr ⟨rfl, a, b, c, d, rfl⟩
  | room p => obtain ⟨_, a, b, c, d, _, _⟩ := in_box.mp h; exact in_box.mpr ⟨rfl, a, b, c, d, le_refl _, le_refl _⟩

theorem piece_range {j : Nat} {k : Piece} (v : Has n m S j k) {P : Co → R} (h : In (piece n m j k).list P) :
    0 ≤ P .x ∧ P .x ≤ nat (n*(m+2)) + 1 := by
  have z := zero_lt_one (R := R)
  have cl (c : Nat) (hc : c ≤ n*(m+2)) (a : nat c ≤ P .x) (b : P .x ≤ nat c + 1) : 0 ≤ P .x ∧ P .x ≤ nat (n*(m+2)) + 1 := by
    have t := nat_le (R := R) hc
    exact ⟨le_trans (nat_nonneg c) a, by lin only [b, t]⟩
  have rm (p : Nat) (hp : p < n) (a : nat (col m 0 p) ≤ P .x) (b : P .x ≤ nat (col m (m+1) p)) :
      0 ≤ P .x ∧ P .x ≤ nat (n*(m+2)) + 1 := by
    have t := nat_le (R := R) (col_last (m := m) hp)
    exact ⟨le_trans (nat_nonneg _) a, by lin only [b, t, z]⟩
  have w (p : Nat) : (nat (col m 0 p) : R) ≤ nat (col m (m+1) p) := nat_le (by unfold col; omega)
  have t := nat_nonneg (R := R) (n*(m+2))
  cases k with
  | bot => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact ⟨a, b⟩
  | lend => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact ⟨a, by lin only [b, t, z]⟩
  | rend => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact ⟨by lin only [a, t, z], b⟩
  | wall c => obtain ⟨_, a, b, _⟩ := in_wall.mp h; exact cl c v.2.1 a b
  | hole i c => obtain ⟨_, a, b, _⟩ := in_hole.mp h; exact cl c (win_le v.1 v.2.2) a b
  | sideL p => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact rm p v.2.1 a (le_trans b (w p))
  | sideT p => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact rm p v.2.1 a b
  | sideR p => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact rm p v.2.1 (le_trans (w p) a) b
  | hall c => obtain ⟨_, a, b, _⟩ := in_hall.mp h; exact cl c v.2 a b
  | room p => obtain ⟨_, a, b, _⟩ := in_box.mp h; exact rm p v.2.1 a b

/-- The product of labels along home, lower edge of the floor, floor over `P`, `P`. -/
def vu (m : Nat) (L : (Co → R) → (Co → R) → G) (j : Nat) (P : Co → R) : G :=
  L (start m) (base m j P) * L (base m j P) (over j P) * L (over j P) P

theorem start_bot (n j : Nat) : In (piece n m j .bot).list (start (R := R) m) := by
  have t := nat_nonneg (R := R) (n*(m+2))
  have z := zero_lt_one (R := R)
  exact in_box.mpr ⟨pt_low 0 j _ _, le_refl _, by show (0 : R) ≤ _; lin only [t, z], le_refl _, le_refl _, le_refl _, le_of_lt z⟩

theorem base_bot {j : Nat} {k : Piece} (v : Has n m S j k) {P : Co → R} (h : In (piece n m j k).list P) :
    In (piece n m j .bot).list (base m j P) := by
  obtain ⟨a, b⟩ := piece_range v h
  exact in_box.mpr ⟨rfl, a, b, le_refl _, le_refl _, le_of_lt zero_lt_one, le_refl _⟩

theorem has_page {j : Nat} {k : Piece} (v : Has n m S j k) : j ≤ m := by
  cases k <;> first | exact v | exact v.1

/-- Within one piece that contains the points over its points, the carried product grows
exactly by the label of the step. -/
theorem sweep (g : Good (Free n m S) L) {j : Nat} {k : Piece} (v : Has n m S j k) (u : Up k) {P Q : Co → R}
    (hP : In (piece n m j k).list P) (hQ : In (piece n m j k).list Q) : vu m L j P * L P Q = vu m L j Q := by
  have b : Has n m S j .bot := has_page v
  have f := flr_has v
  have a1 := piece_add g v (over_in u hP) hP hQ
  have a2 := piece_add g v (over_in u hP) (over_in u hQ) hQ
  have a3 := piece_add g f (flr_in hP).1 (flr_in hP).2 (flr_in hQ).2
  have a4 := piece_add g f (flr_in hP).1 (flr_in hQ).1 (flr_in hQ).2
  have a5 := piece_add g b (start_bot n j) (base_bot v hP) (base_bot v hQ)
  unfold vu
  rw [Grp.mul_assoc, a1, ← a2, ← Grp.mul_assoc, Grp.mul_assoc (L (start m) (base m j P)), a3, ← a4, ← Grp.mul_assoc, a5]

end Carry

end OneBodyLoops
