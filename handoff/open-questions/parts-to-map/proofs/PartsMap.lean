-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Lean


set_option linter.unusedVariables false

namespace PartsMap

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

section

variable {R : Type} [Fld R]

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

end

/-! ## Real numbers -/

/-- A line of real numbers: an ordered field without gaps. Every set of numbers that has a member
and an upper bound has a least upper bound. -/
class RealField (R : Type) extends Fld R where
  sup : ∀ S : R → Prop, (∃ t, S t) → (∃ u, ∀ t, S t → t ≤ u) →
    ∃ m, (∀ t, S t → t ≤ m) ∧ ∀ u, (∀ t, S t → t ≤ u) → m ≤ u

/-- A type with finitely many members, all in one list. -/
class Listed (K : Type) where
  all : List K
  mem : ∀ k, k ∈ all

section
variable {R : Type} [Fld R]

theorem le_trans {a b c : R} (h : a ≤ b) (g : b ≤ c) : a ≤ c := Num.le_trans' _ _ _ h g
theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := Num.le_total' a b

theorem half_pos {a : R} (h : 0 < a) : 0 < half a := by
  have e := two_half a
  lin

theorem half_lt {a : R} (h : 0 < a) : half a < a := by
  have e := two_half a
  lin

theorem half_le {a : R} (h : 0 < a) : half a ≤ a := le_of_lt (half_lt h)

theorem one_pos : (0 : R) < 1 := zero_lt_one

/-- The smaller of two positive numbers, again positive. -/
theorem both_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : ∃ d : R, 0 < d ∧ d ≤ a ∧ d ≤ b :=
  (le_total a b).elim (fun h => ⟨a, ha, le_refl _, h⟩) fun h => ⟨b, hb, h, le_refl _⟩

/-- Finitely many positive numbers have a positive number below them all. -/
theorem all_pos {I : Type} (d : I → R) (l : List I) (pos : ∀ i, i ∈ l → 0 < d i) :
    ∃ e : R, 0 < e ∧ ∀ i, i ∈ l → e ≤ d i := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ h => nomatch h⟩
  | cons i l ih =>
    obtain ⟨e, he, h⟩ := ih fun j m => pos j (List.mem_cons_of_mem _ m)
    obtain ⟨c, hc, a, b⟩ := both_pos (pos i (List.mem_cons_self _ _)) he
    exact ⟨c, hc, fun j m => (List.mem_cons.1 m).elim (fun q => q ▸ a) fun m => le_trans b (h j m)⟩

/-- Finitely many statements that hold below some positive number hold below a common one. -/
theorem all_small {I : Type} {Q : I → R → Prop} (l : List I)
    (mono : ∀ i d e, Q i e → d ≤ e → Q i d) (some : ∀ i, i ∈ l → ∃ d : R, 0 < d ∧ Q i d) :
    ∃ d : R, 0 < d ∧ ∀ i, i ∈ l → Q i d := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ h => nomatch h⟩
  | cons i l ih =>
    obtain ⟨e, he, h⟩ := ih fun j m => some j (List.mem_cons_of_mem _ m)
    obtain ⟨d, hd, g⟩ := some i (List.mem_cons_self _ _)
    obtain ⟨c, hc, a, b⟩ := both_pos hd he
    exact ⟨c, hc, fun j m => (List.mem_cons.1 m).elim (fun q => q ▸ mono _ _ _ g a)
      fun m => mono _ _ _ (h j m) b⟩

/-! ## Positions, closed sets and motions

A position gives one number for every coordinate. For a puzzle whose parts slide, the coordinates
are the three shifts of every part. For a puzzle whose parts can also tilt, there are more. -/

/-- The numbers `a` and `b` differ by less than `e`. -/
def Near (e a b : R) : Prop := a < b + e ∧ b < a + e

variable {K : Type}

/-- The positions `x` and `y` differ by less than `e` in every coordinate. -/
def Close (e : R) (x y : K → R) : Prop := ∀ k, Near e (x k) (y k)

/-- A set of positions is closed if every position outside it has a whole neighbourhood outside. -/
def Closed (C : (K → R) → Prop) : Prop :=
  ∀ x, ¬ C x → ∃ e : R, 0 < e ∧ ∀ y, Close e x y → ¬ C y

/-- The position `x` is inside the set `C` together with a whole neighbourhood. -/
def Interior (C : (K → R) → Prop) (x : K → R) : Prop :=
  ∃ e : R, 0 < e ∧ ∀ y, Close e x y → C y

/-- A set is convex if it contains the straight segment between any two of its positions. -/
def Convex (C : (K → R) → Prop) : Prop :=
  ∀ x y, C x → C y → ∀ a b : R, 0 ≤ a → 0 ≤ b → a + b = 1 → C fun k => a * x k + b * y k

/-- A number that depends continuously on the position. -/
def ContinuousSize (s : (K → R) → R) : Prop :=
  ∀ x, ∀ e : R, 0 < e → ∃ d : R, 0 < d ∧ ∀ y, Close d x y → Near e (s x) (s y)

/-- `path` is continuous on the time interval from 0 to 1. This is the usual definition with
epsilon and delta. -/
def ContinuousPath (path : R → K → R) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → ∀ e : R, 0 < e → ∃ d : R, 0 < d ∧
    ∀ s, 0 ≤ s → s ≤ 1 → Near d t s → Close e (path t) (path s)

/-- **A legal motion from `x` to `y`.** A continuous path during the time from 0 to 1 that starts at
`x`, ends at `y` and is legal at every time. All coordinates may change at once. -/
def Joined (Legal : (K → R) → Prop) (x y : K → R) : Prop :=
  ∃ path : R → K → R, ContinuousPath path ∧ path 0 = x ∧ path 1 = y ∧
    ∀ t, 0 ≤ t → t ≤ 1 → Legal (path t)

theorem Near.refl {e : R} (h : 0 < e) (a : R) : Near e a a := ⟨by lin, by lin⟩
theorem Near.symm {e a b : R} (h : Near e a b) : Near e b a := ⟨h.2, h.1⟩
theorem Near.mono {d e a b : R} (h : Near d a b) (g : d ≤ e) : Near e a b := by
  obtain ⟨u, v⟩ := h
  exact ⟨by lin, by lin⟩

theorem Close.refl {e : R} (h : 0 < e) (x : K → R) : Close e x x := fun _ => .refl h _
theorem Close.symm {e : R} {x y : K → R} (h : Close e x y) : Close e y x := fun k => (h k).symm
theorem Close.mono {d e : R} {x y : K → R} (h : Close d x y) (g : d ≤ e) : Close e x y :=
  fun k => (h k).mono g

theorem Interior.self {C : (K → R) → Prop} {x : K → R} (h : Interior C x) : C x :=
  let ⟨_, he, g⟩ := h
  g x (.refl he x)

theorem Interior.mono {C D : (K → R) → Prop} (sub : ∀ x, C x → D x) {x : K → R}
    (h : Interior C x) : Interior D x :=
  let ⟨e, he, g⟩ := h
  ⟨e, he, fun y c => sub y (g y c)⟩

theorem Closed.and {C D : (K → R) → Prop} (hc : Closed C) (hd : Closed D) :
    Closed fun x => C x ∧ D x := fun x h => by
  by_cases c : C x
  · obtain ⟨e, he, g⟩ := hd x fun d => h ⟨c, d⟩
    exact ⟨e, he, fun y n k => g y n k.2⟩
  · obtain ⟨e, he, g⟩ := hc x c
    exact ⟨e, he, fun y n k => g y n k.1⟩

theorem Closed.all {I : Type} {C : I → (K → R) → Prop} (h : ∀ i, Closed (C i)) :
    Closed fun x => ∀ i, C i x := fun x n => by
  obtain ⟨i, hi⟩ := Classical.not_forall.1 n
  obtain ⟨e, he, g⟩ := h i x hi
  exact ⟨e, he, fun y c k => g y c (k i)⟩

theorem Closed.any {I : Type} {C : I → (K → R) → Prop} (l : List I) (h : ∀ i, i ∈ l → Closed (C i)) :
    Closed fun x => ∃ i, i ∈ l ∧ C i x := fun x n => by
  obtain ⟨e, he, g⟩ := all_small (Q := fun i e => ∀ y, Close e x y → ¬ C i y) l
    (fun _ _ _ q de y c => q y (c.mono de)) fun i m => h i m x fun c => n ⟨i, m, c⟩
  exact ⟨e, he, fun y c ⟨i, m, k⟩ => g i m y c k⟩

theorem Convex.all {I : Type} {C : I → (K → R) → Prop} (h : ∀ i, Convex (C i)) :
    Convex fun x => ∀ i, C i x := fun x y hx hy a b ha hb e i => h i x y (hx i) (hy i) a b ha hb e

theorem Joined.mono {L M : (K → R) → Prop} (sub : ∀ x, L x → M x) {x y : K → R}
    (h : Joined L x y) : Joined M x y :=
  let ⟨path, c, s, e, ok⟩ := h
  ⟨path, c, s, e, fun t a b => sub _ (ok t a b)⟩

theorem Joined.start {L : (K → R) → Prop} {x y : K → R} (h : Joined L x y) : L x :=
  let ⟨_, _, s, _, ok⟩ := h
  s ▸ ok 0 (le_refl _) zero_le_one

theorem Joined.stop {L : (K → R) → Prop} {x y : K → R} (h : Joined L x y) : L y :=
  let ⟨_, _, _, e, ok⟩ := h
  e ▸ ok 1 zero_le_one (le_refl _)

theorem Joined.stay {L : (K → R) → Prop} {x : K → R} (h : L x) : Joined L x x :=
  ⟨fun _ => x, fun _ _ _ e he => ⟨1, one_pos, fun _ _ _ _ => .refl he x⟩, rfl, rfl, fun _ _ _ => h⟩

theorem Joined.symm {L : (K → R) → Prop} {x y : K → R} (h : Joined L x y) : Joined L y x := by
  obtain ⟨path, c, s, e, ok⟩ := h
  refine ⟨fun t => path (1 - t), fun t a b d hd => ?_, ?_, ?_, fun t a b => ok _ (by lin) (by lin)⟩
  · obtain ⟨r, hr, g⟩ := c (1 - t) (by lin) (by lin) d hd
    refine ⟨r, hr, fun u a b n => g _ (by lin) (by lin) ?_⟩
    obtain ⟨n, m⟩ := n
    exact ⟨by lin, by lin⟩
  · show path (1 - 0) = y
    rw [show (1 : R) - 0 = 1 by ring, e]
  · show path (1 - 1) = x
    rw [show (1 : R) - 1 = 0 by ring, s]

open Classical in
/-- One motion after the other. -/
theorem Joined.trans {L : (K → R) → Prop} {x y z : K → R} (h : Joined L x y) (g : Joined L y z) :
    Joined L x z := by
  obtain ⟨f, cf, sf, ef, okf⟩ := h
  obtain ⟨g, cg, sg, eg, okg⟩ := g
  have h2 := two_half (1 : R)
  have hp := half_pos (one_pos (R := R))
  -- the first motion runs during the first half of the time
  refine ⟨fun t => if t ≤ half 1 then f (2 * t) else g (2 * t - 1), fun t a b e he => ?_, ?_, ?_,
    fun t a b => ?_⟩
  · rcases lt_or_ge t (half 1) with lo | hi
    · obtain ⟨d, hd, k⟩ := cf (2 * t) (by lin) (by lin) e he
      obtain ⟨r, hr, r1, r2⟩ := both_pos (half_pos hd) (pos_sub lo)
      have hd2 := two_half d
      refine ⟨r, hr, fun s a' b' n => ?_⟩
      obtain ⟨n, m⟩ := n
      dsimp only
      rw [if_pos (le_of_lt lo), if_pos (by lin : s ≤ half 1)]
      exact k _ (by lin) (by lin) ⟨by lin, by lin⟩
    · by_cases mid : t ≤ half 1
      · have t2 : 2 * t = 1 := by lin
        obtain ⟨d, hd, k⟩ := cf (2 * t) (by lin) (by lin) e he
        obtain ⟨d', hd', k'⟩ := cg (2 * t - 1) (by lin) (by lin) e he
        obtain ⟨r, hr, r1, r2⟩ := both_pos (half_pos hd) (half_pos hd')
        have hd2 := two_half d
        have hd3 := two_half d'
        refine ⟨r, hr, fun s a' b' n => ?_⟩
        obtain ⟨n, m⟩ := n
        dsimp only
        rw [if_pos mid]
        by_cases c : s ≤ half 1
        · rw [if_pos c]
          exact k _ (by lin) (by lin) ⟨by lin, by lin⟩
        · rw [if_neg c]
          have q : f (2 * t) = g (2 * t - 1) := by
            rw [t2, ef, show (1 : R) - 1 = 0 by ring, sg]
          rw [q]
          have c' := not_le c
          exact k' _ (by lin) (by lin) ⟨by lin, by lin⟩
      · have mid' := not_le mid
        obtain ⟨d, hd, k⟩ := cg (2 * t - 1) (by lin) (by lin) e he
        obtain ⟨r, hr, r1, r2⟩ := both_pos (half_pos hd) (pos_sub mid')
        have hd2 := two_half d
        refine ⟨r, hr, fun s a' b' n => ?_⟩
        obtain ⟨n, m⟩ := n
        dsimp only
        have c : half 1 < s := by lin
        rw [if_neg mid, if_neg c]
        exact k _ (by lin) (by lin) ⟨by lin, by lin⟩
  · dsimp only
    rw [if_pos (le_of_lt hp), show (2 : R) * 0 = 0 by ring, sf]
  · dsimp only
    rw [if_neg (half_lt one_pos), show (2 : R) * 1 - 1 = 1 by ring, eg]
  · dsimp only
    by_cases c : t ≤ half 1
    · rw [if_pos c]
      exact okf _ (by lin) (by lin)
    · rw [if_neg c]
      have c' := not_le c
      exact okg _ (by lin) (by lin)

/-- A positive factor above the size of a number. -/
theorem above (a : R) : ∃ m : R, 0 < m ∧ a ≤ m ∧ -a ≤ m := by
  have o := one_pos (R := R)
  rcases le_total 0 a with h | h
  · exact ⟨a + 1, by lin, by lin, by lin⟩
  · exact ⟨1 - a, by lin, by lin, by lin⟩

/-- A product `c * t` changes little when `t` changes little. -/
theorem scale_near (c : R) {e : R} (he : 0 < e) :
    ∃ d : R, 0 < d ∧ ∀ s t, Near d s t → Near e (c * s) (c * t) := by
  obtain ⟨m, hm, u, v⟩ := above c
  have i := Fld.mul_inv' m fun k => ne_of_lt hm k.symm
  have j := inv_pos hm
  refine ⟨e * Fld.inv m, mul_pos he j, fun s t n => ?_⟩
  have big : m * (e * Fld.inv m) = e := by lin only [mulEQ i e]
  have key : ∀ s t : R, s < t + e * Fld.inv m → t < s + e * Fld.inv m →
      c * s < c * t + e := by
    intro s t a b
    rcases le_total s t with h | h
    · have p := mul_lt_left hm b
      have q := mul_nonneg (sub_nonneg h) (sub_nonneg v)
      lin
    · have p := mul_lt_left hm a
      have q := mul_nonneg (sub_nonneg h) (sub_nonneg u)
      lin
  exact ⟨key s t n.1 n.2, key t s n.2 n.1⟩

/-- The straight segment between two positions of a convex legal set is a legal motion. -/
theorem segment [Listed K] {C : (K → R) → Prop} (conv : Convex C) {x y : K → R}
    (hx : C x) (hy : C y) : Joined C x y := by
  refine ⟨fun t k => (1 - t) * x k + t * y k, fun t _ _ e he => ?_, ?_, ?_, fun t a b => ?_⟩
  · obtain ⟨d, hd, g⟩ := all_small
      (Q := fun k d => ∀ s t, Near d s t → Near e ((y k - x k) * s) ((y k - x k) * t))
      (Listed.all : List K) (fun _ _ _ q de s t n => q s t (n.mono de))
      fun k _ => scale_near (y k - x k) he
    refine ⟨d, hd, fun s _ _ n k => ?_⟩
    obtain ⟨u, v⟩ := g k (Listed.mem k) t s n
    exact ⟨by lin, by lin⟩
  · funext k
    dsimp only
    ring
  · funext k
    dsimp only
    ring
  · exact conv x y hx hy (1 - t) t (by lin) a (by ring)

end

/-! ## Time has no gaps

The abstract form first. `Shut` says which sets of times count as closed. Time cannot be split if
two closed sets that cover it, with a member each, always have a common member. -/

/-- Time cannot be split into two closed parts. -/
def Unsplit {T : Type} (Shut : (T → Prop) → Prop) : Prop :=
  ∀ A B : T → Prop, Shut A → Shut B → (∀ t, A t ∨ B t) → (∃ t, A t) → (∃ t, B t) → ∃ t, A t ∧ B t

/-- A chain of steps of the kind `E` from one member of `I` to another. -/
inductive Chain {I : Type} (E : I → I → Prop) (i : I) : I → Prop
  | stay : Chain E i i
  | step {j k : I} : Chain E i j → E j k → Chain E i k

theorem Chain.trans {I : Type} {E : I → I → Prop} {i j k : I} (h : Chain E i j)
    (g : Chain E j k) : Chain E i k := by
  induction g with
  | stay => exact h
  | step _ e ih => exact .step ih e

theorem Chain.mono {I : Type} {E F : I → I → Prop} (sub : ∀ i j, E i j → F i j) {i j : I}
    (h : Chain E i j) : Chain F i j := by
  induction h with
  | stay => exact .stay
  | step _ e ih => exact .step ih (sub _ _ e)

/-- **The chain theorem for abstract time.** Take any notion of closed sets of times such that the
empty set is closed, two closed sets together are closed and time cannot be split. If finitely many
rooms cover everything that a moving point passes, and each room holds the point during a closed set
of times, then a chain of rooms leads from any room that holds the start to any room that holds the
end. Neighbours in the chain hold the moving point at a common time. -/
theorem chain_of_time {T I X : Type} {Shut : (T → Prop) → Prop} (unsplit : Unsplit Shut)
    (empty : Shut fun _ => False) (union : ∀ A B, Shut A → Shut B → Shut fun t => A t ∨ B t)
    (rooms : List I) (room : I → X → Prop) (path : T → X)
    (shut : ∀ i, i ∈ rooms → Shut fun t => room i (path t))
    (cover : ∀ t, ∃ i, i ∈ rooms ∧ room i (path t))
    {i j : I} (hi : i ∈ rooms) (hj : j ∈ rooms) {s e : T} (start : room i (path s))
    (stop : room j (path e)) :
    Chain (fun i j => i ∈ rooms ∧ j ∈ rooms ∧ ∃ t, room i (path t) ∧ room j (path t)) i j := by
  let E := fun i j => i ∈ rooms ∧ j ∈ rooms ∧ ∃ t, room i (path t) ∧ room j (path t)
  have unions : ∀ (Q : I → Prop) (l : List I), (∀ i, i ∈ l → i ∈ rooms) →
      Shut fun t => ∃ i, i ∈ l ∧ Q i ∧ room i (path t) := by
    intro Q l
    induction l with
    | nil =>
      intro _
      have : (fun t => ∃ i, i ∈ ([] : List I) ∧ Q i ∧ room i (path t)) = fun _ => False := by
        funext t
        exact propext (Iff.intro (fun h => h.elim fun _ m => nomatch m.1) False.elim)
      rw [this]
      exact empty
    | cons a l ih =>
      intro sub
      have rest := ih fun i m => sub i (List.mem_cons_of_mem _ m)
      by_cases q : Q a
      · have : (fun t => ∃ i, i ∈ a :: l ∧ Q i ∧ room i (path t)) =
            fun t => room a (path t) ∨ ∃ i, i ∈ l ∧ Q i ∧ room i (path t) := by
          funext t
          refine propext ⟨fun ⟨i, m, q, r⟩ => ?_, fun h => ?_⟩
          · exact (List.mem_cons.1 m).elim (fun c => Or.inl (c ▸ r)) fun m => Or.inr ⟨i, m, q, r⟩
          · exact h.elim (fun r => ⟨a, List.mem_cons_self _ _, q, r⟩)
              fun ⟨i, m, q, r⟩ => ⟨i, List.mem_cons_of_mem _ m, q, r⟩
        rw [this]
        exact union _ _ (shut a (sub a (List.mem_cons_self _ _))) rest
      · have : (fun t => ∃ i, i ∈ a :: l ∧ Q i ∧ room i (path t)) =
            fun t => ∃ i, i ∈ l ∧ Q i ∧ room i (path t) := by
          funext t
          refine propext ⟨fun ⟨i, m, q', r⟩ => ?_, fun ⟨i, m, q, r⟩ =>
            ⟨i, List.mem_cons_of_mem _ m, q, r⟩⟩
          exact (List.mem_cons.1 m).elim (fun c => absurd (c ▸ q') q) fun m => ⟨i, m, q', r⟩
        rw [this]
        exact rest
  refine Classical.byContradiction fun no => ?_
  obtain ⟨t, ⟨a, ha, ca, ra⟩, b, hb, cb, rb⟩ := unsplit _ _
    (unions (fun k => Chain E i k) rooms fun _ m => m)
    (unions (fun k => ¬ Chain E i k) rooms fun _ m => m)
    (fun t => by
      obtain ⟨k, hk, r⟩ := cover t
      by_cases c : Chain E i k
      · exact Or.inl ⟨k, hk, c, r⟩
      · exact Or.inr ⟨k, hk, c, r⟩)
    ⟨s, i, hi, .stay, start⟩ ⟨e, j, hj, no, stop⟩
  exact cb (.step ca ⟨ha, hb, t, ra, rb⟩)

section
variable {R : Type} [Fld R] {K : Type}

/-- The time from 0 to 1. -/
def Unit (R : Type) [Fld R] : Type := { t : R // 0 ≤ t ∧ t ≤ 1 }

/-- A closed set of times between 0 and 1. -/
def ShutUnit (A : Unit R → Prop) : Prop :=
  ∀ t : Unit R, ¬ A t → ∃ e : R, 0 < e ∧ ∀ s : Unit R, Near e t.1 s.1 → ¬ A s

theorem shut_empty : ShutUnit (R := R) fun _ => False :=
  fun _ _ => ⟨1, one_pos, fun _ _ h => h⟩

theorem shut_or (A B : Unit R → Prop) (ha : ShutUnit A) (hb : ShutUnit B) :
    ShutUnit fun t => A t ∨ B t := fun t n => by
  obtain ⟨d, hd, g⟩ := ha t fun h => n (Or.inl h)
  obtain ⟨e, he, h⟩ := hb t fun h => n (Or.inr h)
  obtain ⟨c, hc, a, b⟩ := both_pos hd he
  exact ⟨c, hc, fun s m k => k.elim (g s (m.mono a)) (h s (m.mono b))⟩

/-- A continuous path is in a closed set of positions during a closed set of times. -/
theorem ContinuousPath.shut {path : R → K → R} (c : ContinuousPath path) {C : (K → R) → Prop}
    (h : Closed C) : ShutUnit fun t : Unit R => C (path t.1) := fun t n => by
  obtain ⟨e, he, g⟩ := h _ n
  obtain ⟨d, hd, k⟩ := c t.1 t.2.1 t.2.2 e he
  exact ⟨d, hd, fun s m => g _ (k s.1 s.2.1 s.2.2 m)⟩

end

section
variable {R : Type} [RealField R] {K : Type}

/-- **Real time has no gaps.** -/
theorem unit_unsplit : Unsplit (ShutUnit (R := R)) := by
  -- if the time 0 lies in `A`, then the first time outside `A` lies in both
  have key : ∀ A B : Unit R → Prop, ShutUnit A → ShutUnit B → (∀ t, A t ∨ B t) →
      A ⟨0, le_refl _, zero_le_one⟩ → (∃ t, B t) → ∃ t, A t ∧ B t := by
    intro A B ha hb cover zero ⟨w, hw⟩
    refine Classical.byContradiction fun no => ?_
    have no : ∀ t, A t → ¬ B t := fun t a b => no ⟨t, a, b⟩
    have cover' : ∀ t, ¬ B t → A t := fun t n => (cover t).resolve_right n
    let S : R → Prop := fun t => 0 ≤ t ∧ t ≤ w.1 ∧ ∀ u : Unit R, u.1 ≤ t → A u
    have first : S 0 := ⟨le_refl _, w.2.1, fun u h => by
      have : u = ⟨0, le_refl _, zero_le_one⟩ := Subtype.ext (Num.le_antisymm' _ _ h u.2.1)
      rwa [this]⟩
    obtain ⟨m, up, least⟩ := RealField.sup S ⟨0, first⟩ ⟨w.1, fun t h => h.2.1⟩
    have m0 := up 0 first
    have mw := least w.1 fun t h => h.2.1
    have m1 := le_trans mw w.2.2
    -- everything before `m` lies in `A`
    have before : ∀ u : Unit R, u.1 < m → A u := fun u h => by
      refine Classical.byContradiction fun c => h (least _ fun t ht => ?_)
      exact (le_total t u.1).elim id fun g => absurd (ht.2.2 u g) c
    have am : A ⟨m, m0, m1⟩ := by
      refine Classical.byContradiction fun c => ?_
      obtain ⟨e, he, g⟩ := ha _ c
      have pos : 0 < m := fun h => c (by
        have : (⟨m, m0, m1⟩ : Unit R) = ⟨0, le_refl _, zero_le_one⟩ :=
          Subtype.ext (Num.le_antisymm' _ _ h m0)
        rwa [this])
      obtain ⟨d, hd, d1, d2⟩ := both_pos he pos
      have h2 := two_half d
      have hp := half_pos hd
      have q := g ⟨m - half d, by lin, by lin⟩ ⟨by dsimp only; lin, by dsimp only; lin⟩
      exact q (before _ (by dsimp only; lin))
    obtain ⟨e, he, g⟩ := hb _ (no _ am)
    have wm : w.1 ≠ m := fun h => no _ am (by
      have : (⟨m, m0, m1⟩ : Unit R) = w := Subtype.ext h.symm
      rwa [this])
    have lt : m < w.1 := fun h => wm (Num.le_antisymm' _ _ h mw)
    obtain ⟨d, hd, d1, d2⟩ := both_pos he (pos_sub lt)
    have h2 := two_half d
    have hp := half_pos hd
    have more : S (m + half d) := by
      refine ⟨by lin, by lin, fun u h => ?_⟩
      by_cases c : u.1 < m
      · exact before u c
      · have c := not_lt c
        exact cover' u (g u ⟨by dsimp only; lin, by dsimp only; lin⟩)
    have := up _ more
    lin
  intro A B ha hb cover hA hB
  rcases cover ⟨0, le_refl _, zero_le_one⟩ with z | z
  · exact key A B ha hb cover z hB
  · obtain ⟨t, b, a⟩ := key B A hb ha (fun t => (cover t).symm) z hA
    exact ⟨t, a, b⟩

/-! ## Rooms and chains -/

/-- Two rooms share a position. -/
def Share {X I : Type} (room : I → X → Prop) (i j : I) : Prop := ∃ x, room i x ∧ room j x

/-- **The chain theorem.** Finitely many closed rooms cover the legal space. Then every continuous
legal motion gives a chain of rooms from any room that holds its start to any room that holds its
end. Neighbours in the chain share a legal position. Rooms need not be convex. -/
theorem chain_of_motion {I : Type} {Legal : (K → R) → Prop} (rooms : List I)
    (room : I → (K → R) → Prop) (closed : ∀ i, i ∈ rooms → Closed (room i))
    (cover : ∀ x, Legal x → ∃ i, i ∈ rooms ∧ room i x) {x y : K → R} (h : Joined Legal x y)
    {i j : I} (hi : i ∈ rooms) (hj : j ∈ rooms) (hx : room i x) (hy : room j y) :
    Chain (fun i j => i ∈ rooms ∧ j ∈ rooms ∧ ∃ z, Legal z ∧ room i z ∧ room j z) i j := by
  obtain ⟨path, c, s, e, ok⟩ := h
  refine (chain_of_time unit_unsplit shut_empty shut_or rooms room
    (fun t : Unit R => path t.1) (fun i m => c.shut (closed i m))
    (fun t => cover _ (ok t.1 t.2.1 t.2.2)) hi hj (s := ⟨0, le_refl _, zero_le_one⟩)
    (e := ⟨1, zero_le_one, le_refl _⟩) 
    (by show room i (path 0); rwa [s]) (by show room j (path 1); rwa [e])).mono ?_
  exact fun i j ⟨a, b, t, p, q⟩ => ⟨a, b, _, ok t.1 t.2.1 t.2.2, p, q⟩

end

section
variable {R : Type} [Fld R] {K : Type} [Listed K]

/-- **The converse for convex rooms.** A chain of convex rooms inside the legal space with shared
positions gives a legal motion, along one straight segment in each room. -/
theorem motion_of_chain {I : Type} {Legal : (K → R) → Prop} {room : I → (K → R) → Prop}
    {E : I → I → Prop} (convex : ∀ i, Convex (room i)) {i j : I}
    (share : ∀ i j, E i j → Share room i j) (legal : ∀ k, Chain E i k → ∀ x, room k x → Legal x)
    (h : Chain E i j) {x y : K → R} (hx : room i x) (hy : room j y) : Joined Legal x y := by
  induction h generalizing y with
  | stay => exact (segment (convex i) hx hy).mono (legal i .stay)
  | step c e ih =>
    obtain ⟨z, hz, hz'⟩ := share _ _ e
    exact (ih hz).trans ((segment (convex _) hz' hy).mono (legal _ (.step c e)))

end

/-- **Legal motion exists exactly when a chain exists.** The legal space is the union of finitely
many closed convex rooms. Then two legal positions are joined by a continuous legal motion exactly
when a chain of rooms with shared positions leads from a room of the first to a room of the second. -/
theorem joined_iff_chain {R : Type} [RealField R] {K : Type} [Listed K] {I : Type}
    {Legal : (K → R) → Prop} (rooms : List I) (room : I → (K → R) → Prop)
    (closed : ∀ i, i ∈ rooms → Closed (room i)) (convex : ∀ i, i ∈ rooms → Convex (room i))
    (union : ∀ x, Legal x ↔ ∃ i, i ∈ rooms ∧ room i x) {x y : K → R} {i j : I}
    (hi : i ∈ rooms) (hj : j ∈ rooms) (hx : room i x) (hy : room j y) :
    Joined Legal x y ↔
      Chain (fun i j => i ∈ rooms ∧ j ∈ rooms ∧ Share room i j) i j := by
  constructor
  · intro h
    exact (chain_of_motion rooms room closed (fun x => (union x).1) h hi hj hx hy).mono
      fun _ _ ⟨a, b, z, _, p, q⟩ => ⟨a, b, z, p, q⟩
  · intro h
    let room' : I → (K → R) → Prop := fun i x => i ∈ rooms ∧ room i x
    refine motion_of_chain (room := room') (fun i x y hx hy a b ha hb e =>
      ⟨hx.1, convex i hx.1 x y hx.2 hy.2 a b ha hb e⟩) ?_ ?_ h ⟨hi, hx⟩ ⟨hj, hy⟩
    · exact fun i j ⟨a, b, z, p, q⟩ => ⟨z, ⟨a, p⟩, b, q⟩
    · exact fun k _ x r => (union x).2 ⟨k, r⟩

/-! ## Labels: one cell for every pair

`Q` lists the pairs of parts. `C` names the cells, and `cells q` is the finite list of cells that
the pair `q` may use. `cell q c x` says that the position `x` puts the pair `q` into its cell `c`.
Nothing here depends on what a pair or a cell is. -/

section
variable {Q C X : Type}

/-- A label chooses one of the listed cells for every pair. -/
def Label (cells : Q → List C) (a : Q → C) : Prop := ∀ q, a q ∈ cells q

/-- The room of a label: every pair is in its chosen cell. -/
def Room (cell : Q → C → X → Prop) (a : Q → C) (x : X) : Prop := ∀ q, cell q (a q) x

/-- The space of the map: every pair is in one of its cells. -/
def Space (cells : Q → List C) (cell : Q → C → X → Prop) (x : X) : Prop :=
  ∀ q, ∃ c, c ∈ cells q ∧ cell q c x

/-- The space is the union of the rooms of all labels. -/
theorem space_iff_room {cells : Q → List C} {cell : Q → C → X → Prop} {x : X} :
    Space cells cell x ↔ ∃ a, Label cells a ∧ Room cell a x :=
  ⟨fun h => ⟨fun q => Classical.choose (h q), fun q => (Classical.choose_spec (h q)).1,
    fun q => (Classical.choose_spec (h q)).2⟩, fun ⟨a, l, r⟩ q => ⟨a q, l q, r q⟩⟩

/-- At most one pair changes its cell. -/
def Flip (a b : Q → C) : Prop := ∃ q, ∀ r, r ≠ q → b r = a r

/-- An open flip: one pair changes its cell, and the two rooms share a position. So both rooms are
nonempty, and the parts can change cells at that position. -/
def Open (cells : Q → List C) (cell : Q → C → X → Prop) (a b : Q → C) : Prop :=
  Label cells b ∧ Flip a b ∧ Share (Room cell) a b

open Classical in
/-- **Single flips are enough.** If two rooms share the position `x`, then changing one pair at a
time leads from one label to the other, and every room on the way holds `x`. So all rooms on the way
are nonempty and neighbours share a position. -/
theorem single_flips [Listed Q] {cells : Q → List C} {cell : Q → C → X → Prop} {a b : Q → C}
    (la : Label cells a) (lb : Label cells b) {x : X} (ra : Room cell a x) (rb : Room cell b x) :
    Chain (fun c d => Label cells d ∧ Flip c d ∧ Room cell c x ∧ Room cell d x) a b := by
  -- `m l` has changed the pairs in the list `l`
  let m : List Q → Q → C := fun l q => if q ∈ l then b q else a q
  have lab : ∀ l, Label cells (m l) := fun l q => by
    show (if q ∈ l then b q else a q) ∈ _
    by_cases h : q ∈ l
    · rw [if_pos h]; exact lb q
    · rw [if_neg h]; exact la q
  have rm : ∀ l, Room cell (m l) x := fun l q => by
    show cell q (if q ∈ l then b q else a q) x
    by_cases h : q ∈ l
    · rw [if_pos h]; exact rb q
    · rw [if_neg h]; exact ra q
  have go : ∀ l, Chain (fun c d => Label cells d ∧ Flip c d ∧ Room cell c x ∧ Room cell d x) a (m l) := by
    intro l
    induction l with
    | nil =>
      have : m [] = a := by funext q; exact if_neg fun h => nomatch h
      rw [this]
      exact .stay
    | cons p l ih =>
      refine .step ih ⟨lab _, ⟨p, fun r n => ?_⟩, rm _, rm _⟩
      show (if r ∈ p :: l then b r else a r) = if r ∈ l then b r else a r
      by_cases h : r ∈ l
      · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
      · rw [if_neg h, if_neg fun c => (List.mem_cons.1 c).elim n h]
  have : m Listed.all = b := by funext q; exact if_pos (Listed.mem q)
  exact this ▸ go Listed.all

/-- Two rooms that share a position are joined by open flips. -/
theorem open_flips [Listed Q] {cells : Q → List C} {cell : Q → C → X → Prop} {a b : Q → C}
    (la : Label cells a) (lb : Label cells b) (h : Share (Room cell) a b) :
    Chain (Open cells cell) a b :=
  let ⟨x, ra, rb⟩ := h
  (single_flips la lb ra rb).mono fun _ _ ⟨l, f, r, s⟩ => ⟨l, f, x, r, s⟩

/-- Labels that a search collects. It begins with the start label and adds a label only when an
open flip leads to it from a label that it already has. -/
inductive Collected (cells : Q → List C) (cell : Q → C → X → Prop) (a : Q → C) :
    List (Q → C) → Prop
  | start : Collected cells cell a [a]
  | add {S : List (Q → C)} {b c : Q → C} : Collected cells cell a S → b ∈ S →
      Open cells cell b c → Collected cells cell a (c :: S)

/-- No open flip leads out of the list. -/
def Finished (cells : Q → List C) (cell : Q → C → X → Prop) (S : List (Q → C)) : Prop :=
  ∀ b, b ∈ S → ∀ c, Open cells cell b c → c ∈ S

theorem Collected.start_mem {cells : Q → List C} {cell : Q → C → X → Prop} {a : Q → C}
    {S : List (Q → C)} (h : Collected cells cell a S) : a ∈ S := by
  induction h with
  | start => exact List.mem_cons_self _ _
  | add _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Collected.chain {cells : Q → List C} {cell : Q → C → X → Prop} {a : Q → C}
    {S : List (Q → C)} (h : Collected cells cell a S) : ∀ b, b ∈ S → Chain (Open cells cell) a b := by
  induction h with
  | start => exact fun b m => (List.mem_cons.1 m).elim (fun e => e ▸ .stay) fun m => nomatch m
  | add _ hb o ih => exact fun c m => (List.mem_cons.1 m).elim (fun e => e ▸ .step (ih _ hb) o) (ih c)

/-- A finished list with the start label holds every label that open flips can reach. -/
theorem Finished.chain {cells : Q → List C} {cell : Q → C → X → Prop} {S : List (Q → C)}
    (f : Finished cells cell S) {a : Q → C} (ha : a ∈ S) {b : Q → C}
    (c : Chain (Open cells cell) a b) : b ∈ S := by
  induction c with
  | stay => exact ha
  | step _ o ih => exact f _ ih _ o

theorem Chain.label {cells : Q → List C} {cell : Q → C → X → Prop} {a b : Q → C}
    (la : Label cells a) (c : Chain (Open cells cell) a b) : Label cells b := by
  cases c with
  | stay => exact la
  | step _ o => exact o.1

/-- The label `a` with the cell of the pair `q` changed to `c`. -/
def change [DecidableEq Q] (a : Q → C) (q : Q) (c : C) : Q → C := fun r => if r = q then c else a r

/-- All labels that one flip can reach, as a list for a program. -/
def flips [DecidableEq Q] (cells : Q → List C) (pairs : List Q) (a : Q → C) : List (Q → C) :=
  pairs.bind fun q => (cells q).map (change a q)

theorem mem_flips [DecidableEq Q] [Listed Q] {cells : Q → List C} {a b : Q → C}
    (lb : Label cells b) (f : Flip a b) : b ∈ flips cells Listed.all a := by
  obtain ⟨q, h⟩ := f
  refine List.mem_bind.2 ⟨q, Listed.mem q, List.mem_map.2 ⟨b q, lb q, ?_⟩⟩
  funext r
  unfold change
  by_cases e : r = q
  · rw [if_pos e, e]
  · rw [if_neg e, h r e]

/-- All labels. -/
def labels [DecidableEq Q] (cells : Q → List C) (a : Q → C) : List Q → List (Q → C)
  | [] => [a]
  | q :: l => (labels cells a l).bind fun b => (cells q).map (change b q)

theorem mem_labels [DecidableEq Q] {cells : Q → List C} (a : Q → C) {b : Q → C} (lb : Label cells b) :
    ∀ l : List Q, ∃ c, c ∈ labels cells a l ∧ (∀ q, q ∈ l → c q = b q) ∧ ∀ q, ¬ q ∈ l → c q = a q
  | [] => ⟨a, List.mem_cons_self _ _, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | p :: l => by
    obtain ⟨c, m, h, g⟩ := mem_labels a lb l
    refine ⟨change c p (b p), List.mem_bind.2 ⟨c, m, List.mem_map.2 ⟨_, lb p, rfl⟩⟩,
      fun q hq => ?_, fun q hq => ?_⟩
    · unfold change
      by_cases e : q = p
      · rw [if_pos e, e]
      · rw [if_neg e]
        exact h q ((List.mem_cons.1 hq).resolve_left e)
    · unfold change
      rw [if_neg fun e : q = p => hq (e ▸ List.mem_cons_self _ _)]
      exact g q fun k => hq (List.mem_cons_of_mem _ k)

theorem mem_labels_all [DecidableEq Q] [Listed Q] {cells : Q → List C} (a : Q → C) {b : Q → C}
    (lb : Label cells b) : b ∈ labels cells a Listed.all := by
  obtain ⟨c, m, h, _⟩ := mem_labels a lb Listed.all
  have : c = b := by funext q; exact h q (Listed.mem q)
  exact this ▸ m

/-- The search. `test b c` is the answer of a linear program: do the rooms of `b` and `c` share a
position? In each round the search looks for a flip of a collected label that passes the test and
gives a label it does not have, and adds it. -/
def search [DecidableEq Q] [DecidableEq (Q → C)] (cells : Q → List C) (pairs : List Q)
    (test : (Q → C) → (Q → C) → Bool) : Nat → List (Q → C) → List (Q → C)
  | 0, S => S
  | n + 1, S => match S.findSome? fun b =>
      (flips cells pairs b).find? fun c => !decide (c ∈ S) && test b c with
    | none => S
    | some c => search cells pairs test n (c :: S)

theorem findSome_none {α β : Type} {f : α → Option β} : ∀ {l : List α}, l.findSome? f = none →
    ∀ a, a ∈ l → f a = none
  | [], _, _, m => nomatch m
  | b :: l, h, a, m => by
    unfold List.findSome? at h
    cases e : f b with
    | none =>
      rw [e] at h
      exact (List.mem_cons.1 m).elim (fun c => c ▸ e) (findSome_none h a)
    | some c =>
      rw [e] at h
      exact nomatch h

theorem findSome_some {α β : Type} {f : α → Option β} {c : β} : ∀ {l : List α},
    l.findSome? f = some c → ∃ a, a ∈ l ∧ f a = some c
  | [], h => nomatch h
  | b :: l, h => by
    unfold List.findSome? at h
    cases e : f b with
    | none =>
      rw [e] at h
      obtain ⟨a, m, g⟩ := findSome_some h
      exact ⟨a, List.mem_cons_of_mem _ m, g⟩
    | some d =>
      rw [e] at h
      exact ⟨b, List.mem_cons_self _ _, e.trans h⟩

theorem flips_open [DecidableEq Q] {cells : Q → List C} {cell : Q → C → X → Prop} {pairs : List Q}
    {a b : Q → C} (la : Label cells a) (m : b ∈ flips cells pairs a) (h : Share (Room cell) a b) :
    Open cells cell a b := by
  obtain ⟨q, _, m⟩ := List.mem_bind.1 m
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 m
  refine ⟨fun r => ?_, ⟨q, fun r n => if_neg n⟩, h⟩
  show (if r = q then c else a r) ∈ cells r
  by_cases e : r = q
  · rw [if_pos e, e]; exact hc
  · rw [if_neg e]; exact la r

/-- **The search stops with the whole answer.** With an exact test, and with at least as many rounds
as there are labels, the search ends with a list that is collected from the start and finished. -/
theorem search_finishes [DecidableEq Q] [Listed Q] [DecidableEq (Q → C)] {cells : Q → List C}
    {cell : Q → C → X → Prop} {test : (Q → C) → (Q → C) → Bool}
    (exact_test : ∀ b c, test b c = true ↔ Share (Room cell) b c) {a : Q → C} (la : Label cells a)
    {n : Nat} (rounds : (labels cells a Listed.all).length ≤ n) :
    Collected cells cell a (search cells Listed.all test n [a]) ∧
      Finished cells cell (search cells Listed.all test n [a]) := by
  let U := labels cells a Listed.all
  let left : List (Q → C) → Nat := fun S => (U.filter fun c => !decide (c ∈ S)).length
  have step : ∀ S c, c ∈ U → ¬ c ∈ S → left (c :: S) < left S := by
    intro S c hc hn
    have gen : ∀ V : List (Q → C), (V.filter fun d => !decide (d ∈ c :: S)).length ≤
        (V.filter fun d => !decide (d ∈ S)).length ∧ (c ∈ V →
        (V.filter fun d => !decide (d ∈ c :: S)).length <
          (V.filter fun d => !decide (d ∈ S)).length) := by
      intro V
      induction V with
      | nil => exact ⟨Nat.le_refl _, fun h => nomatch h⟩
      | cons d V ih =>
        obtain ⟨i, j⟩ := ih
        by_cases e : d = c
        · subst e
          rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simpa using hn)]
          exact ⟨Nat.le_succ_of_le i, fun _ => Nat.lt_succ_of_le i⟩
        · by_cases m : d ∈ S
          · rw [List.filter_cons_of_neg (by simp [m]), List.filter_cons_of_neg (by simp [m])]
            exact ⟨i, fun h => j ((List.mem_cons.1 h).resolve_left fun q => e q.symm)⟩
          · rw [List.filter_cons_of_pos (by simp [m, e]), List.filter_cons_of_pos (by simp [m])]
            exact ⟨Nat.succ_le_succ i, fun h =>
              Nat.succ_lt_succ (j ((List.mem_cons.1 h).resolve_left fun q => e q.symm))⟩
    exact (gen U).2 hc
  have run : ∀ n S, left S ≤ n → Collected cells cell a S → (∀ b, b ∈ S → Label cells b) →
      Collected cells cell a (search cells Listed.all test n S) ∧
        Finished cells cell (search cells Listed.all test n S) := by
    intro n
    induction n with
    | zero =>
      intro S h c l
      refine ⟨c, fun b hb d o => Classical.byContradiction fun m => ?_⟩
      have := step S d (mem_labels_all a o.1) m
      omega
    | succ n ih =>
      intro S h c l
      unfold search
      cases e : S.findSome? fun b =>
          (flips cells Listed.all b).find? fun c => !decide (c ∈ S) && test b c with
      | none =>
        refine ⟨c, fun b hb d o => Classical.byContradiction fun m => ?_⟩
        have g := List.find?_eq_none.1 (findSome_none e b hb) d (mem_flips o.1 o.2.1)
        have t := (exact_test b d).2 o.2.2
        simp [m, t] at g
      | some d =>
        obtain ⟨b, hb, g⟩ := findSome_some e
        have mem := List.mem_of_find?_eq_some g
        have pr := List.find?_some g
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at pr
        have o := flips_open (l b hb) mem ((exact_test b d).1 pr.2)
        have := step S d (mem_labels_all a o.1) pr.1
        exact ih (d :: S) (by omega) (.add c hb o)
          fun c m => (List.mem_cons.1 m).elim (fun q => q ▸ o.1) (l c)
  refine run n [a] (Nat.le_trans ?_ rounds) .start
    fun b m => (List.mem_cons.1 m).elim (fun q => q ▸ la) fun m => nomatch m
  exact List.length_filter_le _ _

end

/-! ## The map is exact -/

section
variable {Q C : Type} {R : Type} {K : Type}

theorem closed_room [Fld R] {cell : Q → C → (K → R) → Prop} (closed : ∀ q c, Closed (cell q c))
    (a : Q → C) : Closed (Room cell a) := .all fun q => closed q (a q)

theorem convex_room [Fld R] {cell : Q → C → (K → R) → Prop} (convex : ∀ q c, Convex (cell q c))
    (a : Q → C) : Convex (Room cell a) := .all fun q => convex q (a q)

open Classical in
/-- Every legal motion passes through rooms that open flips join. -/
theorem flips_of_motion [RealField R] [Listed Q] {cells : Q → List C} {cell : Q → C → (K → R) → Prop}
    (closed : ∀ q c, Closed (cell q c)) {x y : K → R} (h : Joined (Space cells cell) x y)
    {a b : Q → C} (la : Label cells a) (lb : Label cells b) (ra : Room cell a x)
    (rb : Room cell b y) : Chain (Open cells cell) a b := by
  let rooms := (labels cells a Listed.all).filter fun b => decide (Label cells b)
  have mem : ∀ b, b ∈ rooms ↔ Label cells b := fun b =>
    ⟨fun m => of_decide_eq_true (List.mem_filter.1 m).2, fun l =>
      List.mem_filter.2 ⟨mem_labels_all a l, decide_eq_true l⟩⟩
  have c := chain_of_motion rooms (Room cell) (fun i _ => closed_room closed i)
    (fun x s => let ⟨b, l, r⟩ := space_iff_room.1 s; ⟨b, (mem b).2 l, r⟩) h
    ((mem a).2 la) ((mem b).2 lb) ra rb
  clear h rb lb
  induction c with
  | stay => exact .stay
  | step _ e ih =>
    obtain ⟨i, j, z, _, p, q⟩ := e
    exact ih.trans (open_flips ((mem _).1 i) ((mem _).1 j) ⟨z, p, q⟩)

/-- A chain of open flips between convex rooms is a legal motion. -/
theorem motion_of_flips [Fld R] [Listed K] {cells : Q → List C} {cell : Q → C → (K → R) → Prop}
    (convex : ∀ q c, Convex (cell q c)) {a b : Q → C} (la : Label cells a)
    (h : Chain (Open cells cell) a b) {x y : K → R} (ra : Room cell a x) (rb : Room cell b y) :
    Joined (Space cells cell) x y :=
  motion_of_chain (convex_room convex) (fun _ _ o => o.2.2)
    (fun k c x r => space_iff_room.2 ⟨k, c.label la, r⟩) h ra rb

/-- **The search finds exactly what can be reached.** Every pair of parts has finitely many closed
convex cells. The search begins with a label whose room holds the start position `x`. It adds labels
by open flips of one pair, and it ends when no open flip leads out of its list `S`. Then a position
can be reached from `x` by a continuous legal motion exactly when it lies in a room of `S`. And a
label can be reached by open flips exactly when it is in `S`. -/
theorem search_exact [RealField R] [Listed K] [Listed Q] {cells : Q → List C}
    {cell : Q → C → (K → R) → Prop} (closed : ∀ q c, Closed (cell q c))
    (convex : ∀ q c, Convex (cell q c)) {a : Q → C} (la : Label cells a) {x : K → R}
    (ra : Room cell a x) {S : List (Q → C)} (collected : Collected cells cell a S)
    (finished : Finished cells cell S) :
    (∀ y, Joined (Space cells cell) x y ↔ ∃ b, b ∈ S ∧ Room cell b y) ∧
      ∀ b, b ∈ S ↔ Chain (Open cells cell) a b := by
  refine ⟨fun y => ⟨fun h => ?_, fun ⟨b, hb, rb⟩ => ?_⟩, fun b => ⟨collected.chain b, fun c => ?_⟩⟩
  · obtain ⟨b, lb, rb⟩ := space_iff_room.1 h.stop
    exact ⟨b, finished.chain collected.start_mem (flips_of_motion closed h la lb ra rb), rb⟩
  · exact motion_of_flips convex la (collected.chain b hb) ra rb
  · exact finished.chain collected.start_mem c

/-! ## Sandwich and trust region -/

/-- **A finished list without the goal proves that no motion exists.** The real legal space lies
inside the outer map. A list `S` of outer labels holds the start label and no open flip leads out
of it. Then every real motion from `x` ends in a room of `S`. So if no room of `S` meets the goal,
no real motion reaches the goal. The list need not be the smallest one. -/
theorem outer_blocks [RealField R] [Listed Q] {cells : Q → List C} {cell : Q → C → (K → R) → Prop}
    (closed : ∀ q c, Closed (cell q c)) {Real : (K → R) → Prop}
    (outer : ∀ x, Real x → Space cells cell x) {a : Q → C} (la : Label cells a) {x : K → R}
    (ra : Room cell a x) {S : List (Q → C)} (start : a ∈ S) (finished : Finished cells cell S)
    {Goal : (K → R) → Prop} (apart : ∀ b, b ∈ S → ∀ y, Room cell b y → ¬ Goal y) :
    ¬ ∃ y, Goal y ∧ Joined Real x y := fun ⟨y, g, h⟩ => by
  have h := h.mono outer
  obtain ⟨b, lb, rb⟩ := space_iff_room.1 h.stop
  exact apart b (finished.chain start (flips_of_motion closed h la lb ra rb)) y rb g

/-- **A chain in the inner map is a real motion.** Every position of the inner map is really legal. -/
theorem inner_solves [Fld R] [Listed K] {cells : Q → List C} {cell : Q → C → (K → R) → Prop}
    (convex : ∀ q c, Convex (cell q c)) {Real : (K → R) → Prop}
    (inner : ∀ x, Space cells cell x → Real x) {a b : Q → C} (la : Label cells a)
    (h : Chain (Open cells cell) a b) {x y : K → R} (ra : Room cell a x) (rb : Room cell b y) :
    Joined Real x y := (motion_of_flips convex la h ra rb).mono inner

/-- **The sandwich.** Joined inside implies really joined, and really joined implies joined
outside. -/
theorem sandwich [Fld R] {Inner Real Outer : (K → R) → Prop} (lower : ∀ x, Inner x → Real x)
    (upper : ∀ x, Real x → Outer x) (x y : K → R) :
    (Joined Inner x y → Joined Real x y) ∧ (Joined Real x y → Joined Outer x y) :=
  ⟨.mono lower, .mono upper⟩

theorem closed_above [Fld R] {s : (K → R) → R} (cont : ContinuousSize s) (W : R) :
    Closed fun x => W ≤ s x := fun x h => by
  have h := not_le h
  obtain ⟨d, hd, g⟩ := cont x (W - s x) (pos_sub h)
  refine ⟨d, hd, fun y c k => ?_⟩
  have := (g y c).2
  lin

open Classical in
/-- **The trust region.** The outer map is only known to hold real legal positions whose size `s`,
for example the size of the tilt, is at most `W`. The finished list `S` holds the start label, and
all its rooms keep `s` strictly below `W`. Then every real motion from `x`, whatever it does, keeps
`s` strictly below `W` at all times and never leaves the rooms of `S`. So the limit `W` was not an
assumption about the motion. -/
theorem trust_region [RealField R] [Listed Q] {cells : Q → List C} {cell : Q → C → (K → R) → Prop}
    (closed : ∀ q c, Closed (cell q c)) {Real : (K → R) → Prop} {s : (K → R) → R}
    (cont : ContinuousSize s) {W : R} (outer : ∀ x, Real x → s x ≤ W → Space cells cell x)
    {a : Q → C} (la : Label cells a) {x : K → R} (ra : Room cell a x) {S : List (Q → C)}
    (start : a ∈ S) (finished : Finished cells cell S)
    (strict : ∀ b, b ∈ S → ∀ y, Room cell b y → s y < W)
    {path : R → K → R} (continuous : ContinuousPath path) (begins : path 0 = x)
    (legal : ∀ t, 0 ≤ t → t ≤ 1 → Real (path t)) :
    ∀ t, 0 ≤ t → t ≤ 1 → s (path t) < W ∧ ∃ b, b ∈ S ∧ Room cell b (path t) := by
  -- one more room: everything of size at least `W`
  let rooms : List (Option (Q → C)) := none ::
    ((labels cells a Listed.all).filter fun b => decide (Label cells b)).map some
  let room : Option (Q → C) → (K → R) → Prop
    | none => fun x => W ≤ s x
    | some b => Room cell b
  have mem : ∀ b, some b ∈ rooms ↔ Label cells b := fun b => by
    constructor
    · intro m
      obtain ⟨c, hc, e⟩ := List.mem_map.1 ((List.mem_cons.1 m).resolve_left fun h => nomatch h)
      cases e
      exact of_decide_eq_true (List.mem_filter.1 hc).2
    · exact fun l => List.mem_cons_of_mem _ (List.mem_map.2
        ⟨b, List.mem_filter.2 ⟨mem_labels_all a l, decide_eq_true l⟩, rfl⟩)
  have shut : ∀ i, i ∈ rooms → ShutUnit fun t : Unit R => room i (path t.1) := fun i _ =>
    match i with
    | none => continuous.shut (closed_above cont W)
    | some b => continuous.shut (closed_room closed b)
  have cover : ∀ t : Unit R, ∃ i, i ∈ rooms ∧ room i (path t.1) := fun t => by
    by_cases h : W ≤ s (path t.1)
    · exact ⟨none, List.mem_cons_self _ _, h⟩
    · obtain ⟨b, lb, rb⟩ := space_iff_room.1 (outer _ (legal _ t.2.1 t.2.2) (le_of_lt (not_le h)))
      exact ⟨some b, (mem b).2 lb, rb⟩
  have inside : ∀ i, Chain (fun i j => i ∈ rooms ∧ j ∈ rooms ∧
      ∃ t : Unit R, room i (path t.1) ∧ room j (path t.1)) (some a) i → ∃ b, i = some b ∧ b ∈ S := by
    intro i c
    induction c with
    | stay => exact ⟨a, rfl, start⟩
    | @step j k _ e ih =>
      obtain ⟨b, rfl, hb⟩ := ih
      obtain ⟨m, m', t, p, q⟩ := e
      cases k with
      | none => exact absurd q (strict b hb _ p)
      | some d => exact ⟨d, rfl, finished.chain hb (open_flips ((mem b).1 m) ((mem d).1 m') ⟨_, p, q⟩)⟩
  intro t t0 t1
  obtain ⟨i, hi, ri⟩ := cover ⟨t, t0, t1⟩
  obtain ⟨b, rfl, hb⟩ := inside i (chain_of_time unit_unsplit shut_empty shut_or rooms room
    (fun t : Unit R => path t.1) shut cover ((mem a).2 la) hi (s := ⟨0, le_refl _, zero_le_one⟩)
    (e := ⟨t, t0, t1⟩) (by show Room cell a (path 0); rwa [begins]) ri)
  exact ⟨strict b hb _ ri, b, hb, ri⟩

/-- So a finished list of small outer rooms without the goal proves that no real motion reaches the
goal, however far the motion might try to tilt. -/
theorem trust_blocks [RealField R] [Listed Q] {cells : Q → List C} {cell : Q → C → (K → R) → Prop}
    (closed : ∀ q c, Closed (cell q c)) {Real : (K → R) → Prop} {s : (K → R) → R}
    (cont : ContinuousSize s) {W : R} (outer : ∀ x, Real x → s x ≤ W → Space cells cell x)
    {a : Q → C} (la : Label cells a) {x : K → R} (ra : Room cell a x) {S : List (Q → C)}
    (start : a ∈ S) (finished : Finished cells cell S)
    (strict : ∀ b, b ∈ S → ∀ y, Room cell b y → s y < W)
    {Goal : (K → R) → Prop} (apart : ∀ b, b ∈ S → ∀ y, Room cell b y → ¬ Goal y) :
    ¬ ∃ y, Goal y ∧ Joined Real x y := fun ⟨y, g, path, c, s0, e, ok⟩ => by
  obtain ⟨_, b, hb, rb⟩ := trust_region closed cont outer la ra start finished strict c s0 ok 1
    zero_le_one (le_refl _)
  exact apart b hb y (e ▸ rb) g

end

end PartsMap
