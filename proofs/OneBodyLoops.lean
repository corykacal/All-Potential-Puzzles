import Lean

/-!
# The loops of one loose part

WORK IN PROGRESS. The goal is a proof that one loose rigid part can carry every finitely
presented group. The file `OneBody.lean` gives an explicit list of contacts and proves which
positions they leave free. This file studies the closed plays in that free set.

A play is a list of positions. Every step moves along a straight segment of free positions. One
play deforms into another by cutting a corner across a filled triangle of free positions.

What is proved so far:

* Basic facts about segments, triangles and plays over every ordered field.

What is still missing:

* The closed plays up to deformation form the group with one generator for each room and one
  relation for each page.
* Every finite presentation can be brought into this form.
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

end OneBodyLoops
