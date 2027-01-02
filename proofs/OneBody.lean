import Lean

/-!
# One loose part that follows a floor plan

One rigid part sits loosely in a room. It can shift and turn a little in every direction. Rods
on the part and rods on the room meet at finitely many places. Each of these contacts forbids
some positions. This file gives one explicit list of contacts that makes the part behave like
a point in the following puzzle.

* The point moves on a floor plan. The plan has one hall and `n` rooms along its top side.
* The part has a height between zero and one. At height zero the point must be on a wall.
* Above height zero the tilt of the part shows one of the pages `0, ..., m`. Every page shows
  the hall. The list `S` says which rooms it shows as well. The page can only change at height
  zero.
* At full height the point may be anywhere on the page. Below that it must be on a wall of the
  page.
* Each wall between the hall and a room of the page has one small patch that the point cannot
  enter.

What is proved:

* `free_iff`. The contacts leave free exactly these positions. This holds for every number of
  rooms, every number of pages and every list `S`.
* `few_contacts`. With `K = n (m+2)` the list has at most
  `3 m + 20 + 6 K + (m+1) (2 K + 7) + (m+1) n` contacts.
* `window_only` and `windows_apart`. Each patch lies on one step of one wall of one page,
  strictly between height zero and one. No two patches meet.
* `window_needed`. No patch can be left out. Without its contact some further position is free.
* `contacts_escape`. The forbidden set of every contact is open in one direction. Two opposing
  rods need this.

Positions are fractions with the common denominator `N`. The proofs only use the laws of an
ordered commutative ring. So they also hold for real numbers with `N = 1`.

The contacts form five groups. The first ties the third turn of the part to the position of the
point. The second keeps the tilt on a page. The third is the floor plan. The fourth closes the
rooms that a page does not show. The fifth makes the patches.

What is not covered. A contact at the place `s` is taken to see the exact motion `q + w × s`,
where `q` is the shift and `w` is the turn. Real contacts come as close to this as desired when
their levers are long. Rods of finite size, true rotations and the shape of the free space as a
whole are not in this file. They are in the written proof that one loose part can carry every
finite pattern of loops and patches. See the entry `one_body` in index/theorems.md and
research/universal/one_body_review.md. The explicit sizes used here come from that review.

Jürgen Sellen proved an earlier theorem about the loops of such spaces (On the topological
structure of configuration spaces, 1993, https://doi.org/10.1007/3-540-57322-4_3).
-/

namespace OneBody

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

/-! ## The body and its contacts -/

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

/-- The half space `a V1 + b V2 + c V3 < k N`. -/
structure Cut (R : Type) where
  a : R
  b : R
  c : R
  k : R

/-- One contact. It sits far away in the direction `(s1, s2, s3) / s0`. The cuts bound an
open convex set of readings which the body may not enter. The vector `(e1, e2, e3)`
points to the open side of that set. -/
structure Field (R : Type) where
  s0 : R
  s1 : R
  s2 : R
  s3 : R
  cuts : List (Cut R)
  e1 : R
  e2 : R
  e3 : R

/-- A contact at the place `s` sees the body move by `q + w × s`, where `q` is the shift
and `w` is the turn. These are the three parts of that motion, times `s0 N`. -/
def Field.v1 (F : Field R) (P : Pose R) : R := F.s0 * P.x + P.w2 * F.s3 - P.w3 * F.s2
def Field.v2 (F : Field R) (P : Pose R) : R := F.s0 * P.y + P.w3 * F.s1 - P.w1 * F.s3
def Field.v3 (F : Field R) (P : Pose R) : R := F.s0 * P.d + P.w1 * F.s2 - P.w2 * F.s1

/-- The contact stops the body in this position. -/
def Field.blocks (N : R) (F : Field R) (P : Pose R) : Prop :=
  ∀ c ∈ F.cuts, c.a * F.v1 P + c.b * F.v2 P + c.c * F.v3 P < c.k * N

/-- The forbidden set goes on forever in the direction `e`. This is what two opposing
rods need. -/
def Field.Escapes (F : Field R) : Prop :=
  0 < F.s0 ∧ ¬ (F.e1 = 0 ∧ F.e2 = 0 ∧ F.e3 = 0) ∧
  ∀ c ∈ F.cuts, c.a * F.e1 + c.b * F.e2 + c.c * F.e3 ≤ 0

/-! ## The floor plan

The plan has `n` rooms along the top side of one hall, and pages `0, ..., m`. Column `c`
is the strip between the lines `x = c` and `x = c+1`. The columns `0, m+2, 2(m+2), ...`
belong to the hall alone. Every other column lies under a room, and each room covers
`m+1` columns, one step for each page. The list `S j p` says whether page `j` opens
room `p`. -/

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

/-- The point is in the hall or in any room. -/
def InPlan (n m : Nat) (N x y : R) : Prop := Inside (n * (m+2)) (top m) (bottom m) (isRoom m) N x y

/-- The point is in the hall or in a room that page `j` opens. -/
def InPage (n m : Nat) (S : Nat → Nat → Bool) (j : Nat) (N x y : R) : Prop :=
  Inside (n * (m+2)) (top m) (bottom m) (isOpen m S j) N x y

/-- The point is on a wall of the plan. -/
def OnWall (n m : Nat) (N x y : R) : Prop := Wall (n * (m+2)) (top m) (bottom m) (isRoom m) N x y

/-- The tilt of the body shows page `j`. The reading `(x + w2, y - w1)` is the height
times the page point `(j, 1 - j^2)`. -/
def OnPage (j : Nat) (P : Pose R) : Prop :=
  P.x + P.w2 = nat j * P.d ∧ P.y - P.w1 = (1 - nat j * nat j) * P.d

/-! ## The list of contacts -/

/-- The half plane `a x + b y < k N`. -/
structure Half (R : Type) where
  a : R
  b : R
  k : R

def Half.has (N x y : R) (h : Half R) : Prop := h.a * x + h.b * y < h.k * N

/-- An open convex region, given by the half planes around it. -/
def Has (N x y : R) (t : List (Half R)) : Prop := ∀ h ∈ t, h.has N x y

def leftOf (k : R) : Half R := ⟨1, 0, k⟩
def rightOf (k : R) : Half R := ⟨-1, 0, -k⟩
def below (k : R) : Half R := ⟨0, 1, k⟩
def above (k : R) : Half R := ⟨0, -1, -k⟩
/-- Below and above the line that carries the top side of the hall over column `c`. -/
def under (T : Nat → R) (c : Nat) : Half R := ⟨-(T (c+1) - T c), 1, T c - (T (c+1) - T c) * nat c⟩
def over (T : Nat → R) (c : Nat) : Half R := ⟨T (c+1) - T c, -1, -(T c - (T (c+1) - T c) * nat c)⟩

/-- Convex regions that cover everything outside the hall and the open rooms. -/
def outside (K : Nat) (T : Nat → R) (bot : R) (op : Nat → Bool) : List (List (Half R)) :=
  [[leftOf 0], [rightOf (nat K + 1)], [below bot], [above 1],
   [leftOf 1, over T 0], [rightOf (nat K), over T K]] ++
  ((List.range (K+1)).filter fun c => !op c).map
    (fun c => [rightOf (nat c), leftOf (nat c + 1), over T c]) ++
  ((List.range K).filter fun c => !op c && !op (c+1)).map
    (fun c => [rightOf (nat c), leftOf (nat c + 2), over T c, over T (c+1)])

/-- Convex regions that cover the floor of the hall and of the rooms, without the walls. -/
def floors (K : Nat) (T : Nat → R) (bot : R) (room : Nat → Bool) : List (List (Half R)) :=
  (List.range (K+1)).map (fun c => [rightOf (nat c), leftOf (nat c + 1), above bot, under T c]) ++
  (List.range K).map
    (fun c => [rightOf (nat c), leftOf (nat c + 2), above bot, under T c, under T (c+1)]) ++
  ((List.range (K+1)).filter room).map
    (fun c => [rightOf (nat c), leftOf (nat c + 1), over T c, below 1]) ++
  ((List.range K).filter fun c => room c && room (c+1)).map
    (fun c => [rightOf (nat c), leftOf (nat c + 2), over T c, over T (c+1), below 1])

/-- Group 1 at `(2, 0, 0)`. It ties the third turn to `y`. -/
def tie : List (Field R) :=
  [⟨1, 2, 0, 0, [⟨0, 1, 0, 0⟩], 0, -1, 0⟩, ⟨1, 2, 0, 0, [⟨0, -1, 0, 0⟩], 0, 1, 0⟩]

/-- A contact at `(0, 0, 1)`. -/
def atTop (cuts : List (Cut R)) (e1 e2 e3 : R) : Field R := ⟨1, 0, 0, 1, cuts, e1, e2, e3⟩

/-- Group 2 at `(0, 0, 1)`. It keeps the height between `0` and `N` and the tilt on a page. -/
def pages (m : Nat) : List (Field R) :=
  [atTop [⟨0, 0, 1, 0⟩] 0 0 (-1), atTop [⟨0, 0, -1, -1⟩] 0 0 1,
   atTop [⟨-1, 0, (nat m + 1) * (nat m + 1) + 1, 0⟩] 1 0 0,
   atTop [⟨1, -1, (nat m + 1) * (nat m + 1) + 1, 0⟩] (-1) 1 0,
   atTop [⟨1, 1, (nat m + 1) * (nat m + 1) + 1, 0⟩] (-1) (-1) 0,
   atTop [⟨0, 0, -1, 0⟩, ⟨1, 0, 0, 0⟩] (-1) 0 1,
   atTop [⟨0, 0, -1, 0⟩, ⟨-1, 0, nat m, 0⟩] (nat m + 1) 0 1] ++
  (List.range m).map (fun i =>
    atTop [⟨0, 0, -1, 0⟩, ⟨-1, 0, nat i, 0⟩, ⟨1, 0, -(nat i + 1), 0⟩] (2 * nat i + 1) 0 2) ++
  (List.range (m+1)).map (fun j =>
    atTop [⟨0, 0, -1, 0⟩, ⟨-(2 * nat j), -1, 1 + nat j * nat j, 0⟩] (nat j) (2 - nat j * nat j) 1) ++
  (List.range (m+1)).map (fun j =>
    atTop [⟨0, 0, -1, 0⟩, ⟨-1, 0, nat j - 1, 0⟩, ⟨1, 0, -(nat j + 1), 0⟩,
      ⟨2 * nat j, 1, -(1 + nat j * nat j), 0⟩] (nat j) (-(nat j * nat j)) 1)

/-- Group 3 at the origin. It keeps `(x, y)` in the plan, and on a wall below full height. -/
def ground (n m : Nat) : List (Field R) :=
  (outside (n * (m+2)) (top m) (bottom m) (isRoom m)).map
    (fun t => ⟨1, 0, 0, 0, t.map (fun h => ⟨h.a, h.b, 0, h.k⟩), 0, 0, -1⟩) ++
  (floors (n * (m+2)) (top m) (bottom m) (isRoom m)).map
    (fun t => ⟨1, 0, 0, 0, ⟨0, 0, 1, 1⟩ :: t.map (fun h => ⟨h.a, h.b, 0, h.k⟩), 0, 0, -1⟩)

/-- Group 4 for page `j` at `(4j, 2, 0) / (2j^2+1)`. It keeps `(x, y)` in the hall and the
rooms that page `j` opens. -/
def disc (n m : Nat) (S : Nat → Nat → Bool) (j : Nat) : List (Field R) :=
  (outside (n * (m+2)) (top m) (bottom m) (isOpen m S j)).map (fun t =>
    let s : R := 2 * (nat j * nat j) + 1
    let k : R := 2 * (nat j * nat j) - 2 * nat j + 1
    ⟨s, 4 * nat j, 2, 0,
      ⟨-(4 * nat j * k), 4 * nat j - 2 * s, s * k, 0⟩ ::
        t.map (fun h => ⟨h.a * k, h.b * s - h.a, 0, h.k * s * k⟩), 0, 0, -1⟩)

/-- Group 5 for page `j` and room `p` at `(0, 0, -1) / (E-1)` with `E = 8(m+1)^2`. It opens
the wall between the hall and the room, on step `j` of that room. -/
def window (m j p : Nat) : Field R :=
  let E : R := 8 * ((nat m + 1) * (nat m + 1))
  let q : R := 4 * (nat m + 1)
  let c : R := nat (col m j p)
  let k1 : R := q * (4 * ((nat m + 1) * (nat m + 1))) * (2 * c + 1) - q * nat j
  let k2 : R := -(q * E * (nat j * nat j)) - 2 * (nat m + 1)
  ⟨E - 1, 0, 0, -1,
    [⟨q * (E - 1), 0, -(q * nat j), (E - 1) * (1 + k1)⟩,
     ⟨-(q * (E - 1)), 0, q * nat j, (E - 1) * (1 - k1)⟩,
     ⟨0, q * (E - 1), -(q * (nat j * nat j)), (E - 1) * (1 + k2)⟩,
     ⟨0, -(q * (E - 1)), q * (nat j * nat j), (E - 1) * (1 - k2)⟩,
     ⟨0, 0, 2 * E * q, (E - 1) * (E * q + 2)⟩],
    -(nat j), -(nat j * nat j), -(E - 1)⟩

/-- All contacts. -/
def contacts (n m : Nat) (S : Nat → Nat → Bool) : List (Field R) :=
  tie ++ pages m ++ ground n m ++ (List.range (m+1)).bind (disc n m S) ++
  (List.range (m+1)).bind (fun j => ((List.range n).filter (S j)).map (window m j))

/-! ## The space that should remain -/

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

/-! ## Small facts about products -/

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

/-- The page point `b k = (k, 1 - k^2)` seen along the normal `(2j, 1)` of step `j`. The
value is largest exactly at `k = j`. -/
theorem normal_page (j k : R) : 2 * j * k + (1 - k * k) = 1 + j * j - (k - j) * (k - j) := by ring

/-! ## Group 1, the tie -/

theorem tie_free (N : R) (P : Pose R) :
    (∀ F ∈ (tie : List (Field R)), ¬ F.blocks N P) ↔ P.y + 2 * P.w3 = 0 := by
  simp only [tie, List.forall_mem_cons, all_nil, and_true, Field.blocks, Field.v1, Field.v2, Field.v3]
  constructor
  · rintro ⟨h1, h2⟩
    lin
  · intro h
    constructor <;> lin

/-! ## Group 2, the pages -/

theorem atTop_blocks (N : R) (P : Pose R) (cuts : List (Cut R)) (e1 e2 e3 : R) :
    (atTop cuts e1 e2 e3).blocks N P ↔
      ∀ c ∈ cuts, c.a * (P.x + P.w2) + c.b * (P.y - P.w1) + c.c * P.d < c.k * N := by
  have h1 : (atTop cuts e1 e2 e3).v1 P = P.x + P.w2 := by
    show 1 * P.x + P.w2 * 1 - P.w3 * 0 = P.x + P.w2
    ring
  have h2 : (atTop cuts e1 e2 e3).v2 P = P.y - P.w1 := by
    show 1 * P.y + P.w3 * 0 - P.w1 * 1 = P.y - P.w1
    ring
  have h3 : (atTop cuts e1 e2 e3).v3 P = P.d := by
    show 1 * P.d + P.w1 * 0 - P.w2 * 0 = P.d
    ring
  unfold Field.blocks
  rw [h1, h2, h3]
  exact Iff.rfl

/-- A number between `0` and `m d` that avoids the gaps between multiples of `d` is a
multiple of `d`. -/
theorem multiple {u d : R} : ∀ m : Nat, 0 ≤ u → u ≤ nat m * d →
    (∀ i, i < m → ¬ (nat i * d < u ∧ u < (nat i + 1) * d)) → ∃ j, j ≤ m ∧ u = nat j * d
  | 0, h, g, _ => ⟨0, Nat.le_refl 0, by
      have e : (nat 0 : R) * d = 0 := zero_mul d
      lin⟩
  | m+1, h, g, k => by
    rcases lt_or_ge (nat m * d) u with a | a
    · refine ⟨m+1, Nat.le_refl _, ?_⟩
      have b := k m (Nat.lt_succ_self m)
      rw [nat_succ] at g ⊢
      have c : ¬ u < (nat m + 1) * d := fun c => b ⟨a, c⟩
      lin
    · obtain ⟨j, hj, e⟩ := multiple m h a fun i hi => k i (Nat.lt_succ_of_lt hi)
      exact ⟨j, Nat.le_succ_of_le hj, e⟩

/-- The contacts of group 2 leave free exactly the positions whose height is between `0`
and `N` and whose tilt shows one of the pages `0, ..., m`. -/
theorem pages_free (N : R) (m : Nat) (P : Pose R) :
    (∀ F ∈ (pages m : List (Field R)), ¬ F.blocks N P) ↔
      0 ≤ P.d ∧ P.d ≤ N ∧ ∃ j, j ≤ m ∧ OnPage j P := by
  simp only [pages, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, all_nil,
    and_true, atTop_blocks, List.mem_range, OnPage]
  generalize P.x + P.w2 = u
  generalize P.y - P.w1 = v
  generalize P.d = d
  constructor
  · rintro ⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩, h9⟩, h10⟩
    have d0 : 0 ≤ d := by lin only [h1]
    have d1 : d ≤ N := by lin only [h2]
    refine ⟨d0, d1, ?_⟩
    rcases lt_or_ge 0 d with hd | hd
    · have u0 : 0 ≤ u := Classical.byContradiction fun k => h6 ⟨by lin only [hd], by lin only [k]⟩
      have u1 : u ≤ nat m * d := Classical.byContradiction fun k => h7 ⟨by lin only [hd], by lin only [k]⟩
      obtain ⟨j, hj, e⟩ := multiple m u0 u1 fun i hi k =>
        h8 i hi ⟨by lin only [hd], by lin only [k.1], by lin only [k.2]⟩
      refine ⟨j, hj, e, ?_⟩
      have e2 := mulEQ e (nat j)
      have g1 : ¬ (1 + nat j * nat j) * d < 2 * nat j * u + v := fun k =>
        h9 j (Nat.lt_succ_of_le hj) ⟨by lin only [hd], by lin only [k]⟩
      have g2 : ¬ 2 * nat j * u + v < (1 + nat j * nat j) * d := fun k =>
        h10 j (Nat.lt_succ_of_le hj) ⟨by lin only [hd], by lin only [hd, e], by lin only [hd, e], by lin only [k]⟩
      lin only [g1, g2, e2]
    · have e : d = 0 := by lin only [hd, d0]
      refine ⟨0, Nat.zero_le m, ?_⟩
      have e1 := mulEQ e ((nat m + 1) * (nat m + 1) + 1)
      have n0 : (nat 0 : R) = 0 := rfl
      rw [n0, e]
      constructor
      · lin only [e1, h3, h4, h5]
      · lin only [e1, h3, h4, h5]
  · rintro ⟨d0, d1, j, hj, e, f⟩
    have j0 := nat_nonneg (R := R) j
    have m0 := nat_nonneg (R := R) m
    have j1 := nat_le (R := R) hj
    have s0 : (0 : R) ≤ nat j + nat m := by lin only [j0, m0]
    have p0 := mul_nonneg j0 d0
    have p1 := mul_nonneg (sub_nonneg j1) d0
    have p2 := mul_nonneg (mul_nonneg (sub_nonneg j1) s0) d0
    have p3 := mul_nonneg m0 d0
    have p4 := mul_nonneg (mul_nonneg m0 m0) d0
    have p5 := mul_nonneg (mul_nonneg j0 j0) d0
    refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro k; lin only [k, d0]
    · intro k; lin only [k, d1]
    · intro k; lin only [k, e, p1, p3, p4, d0]
    · intro k; lin only [k, e, f, p0, p5, p3, p4, d0]
    · intro k; lin only [k, e, f, p0, p2, p3, d0]
    · intro k; lin only [k.2, e, p0]
    · intro k; lin only [k.2, e, p1]
    · rintro i _ ⟨_, a, b⟩
      rcases Nat.lt_or_ge i j with h | h
      · have g := mul_nonneg (sub_nonneg (nat_lt (R := R) h)) d0
        lin only [b, e, g]
      · have g := mul_nonneg (sub_nonneg (nat_le (R := R) h)) d0
        lin only [a, e, g]
    · rintro i _ ⟨_, a⟩
      have g := mul_nonneg (sq_nonneg (nat i - nat j : R)) d0
      have e2 := mulEQ e (nat i)
      lin only [a, e2, f, g]
    · rintro i _ ⟨_, a, b, c⟩
      rcases Nat.lt_trichotomy i j with h | h | h
      · have g := mul_nonneg (sub_nonneg (nat_lt (R := R) h)) d0
        lin only [b, e, g]
      · subst h
        have e2 := mulEQ e (nat i)
        lin only [c, e2, f]
      · have g := mul_nonneg (sub_nonneg (nat_lt (R := R) h)) d0
        lin only [a, e, g]

/-! ## Columns -/

section Columns

variable {K : Nat} {T : Nat → R} {bot : R} {op room : Nat → Bool} {N x y : R}

theorem cast_lt (hN : 0 < N) {a b : Nat} (h : (nat a : R) * N < nat b * N) : a < b := by
  rcases Nat.lt_or_ge a b with g | g
  · exact g
  · have e := mul_nonneg (sub_nonneg (nat_le (R := R) g)) (le_of_lt hN)
    exact (h (by lin only [e])).elim

/-- A point between `0` and `K N` is on a dividing line or strictly inside a column. -/
theorem column (x N : R) : ∀ K : Nat, 0 ≤ x → x ≤ nat K * N →
    (∃ c, c ≤ K ∧ x = nat c * N) ∨ (∃ c, c < K ∧ nat c * N < x ∧ x < (nat c + 1) * N)
  | 0, h, g => Or.inl ⟨0, Nat.le_refl 0, by
      have e : (nat 0 : R) * N = 0 := zero_mul N
      lin⟩
  | K+1, h, g => by
    rcases lt_or_ge (nat K * N) x with a | a
    · rcases lt_or_ge x (nat (K+1) * N) with b | b
      · rw [nat_succ] at b
        exact Or.inr ⟨K, Nat.lt_succ_self K, a, b⟩
      · exact Or.inl ⟨K+1, Nat.le_refl _, by lin⟩
    · rcases column x N K h a with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · exact Or.inl ⟨c, Nat.le_succ_of_le hc, e⟩
      · exact Or.inr ⟨c, Nat.lt_succ_of_lt hc, e⟩

/-- Only one column has the point strictly inside. -/
theorem same_column (hN : 0 < N) {a c : Nat} (h1 : nat c * N ≤ x) (h2 : x ≤ (nat c + 1) * N)
    (g1 : nat a * N < x) (g2 : x < (nat a + 1) * N) : c = a := by
  have p : c < a + 1 := cast_lt hN (by rw [nat_succ]; lin only [h1, g2])
  have q : a < c + 1 := cast_lt hN (by rw [nat_succ]; lin only [h2, g1])
  omega

/-- A point strictly inside two neighboring columns lies in one of them only. -/
theorem pair_column (hN : 0 < N) {a c : Nat} (h1 : nat c * N ≤ x) (h2 : x ≤ (nat c + 1) * N)
    (g1 : nat a * N < x) (g2 : x < (nat a + 2) * N) : c = a ∨ c = a + 1 := by
  have p : c < a + 1 + 1 := cast_lt hN (by rw [nat_succ, nat_succ]; lin only [h1, g2])
  have q : a < c + 1 := cast_lt hN (by rw [nat_succ]; lin only [h2, g1])
  omega

theorem height_left {c : Nat} (e : x = nat c * N) : height T N c x = T c * N := by
  subst e; unfold height; ring

theorem height_right {c : Nat} (e : x = (nat c + 1) * N) : height T N c x = T (c+1) * N := by
  subst e; unfold height; ring

theorem height_bounds (hT : ∀ c, bot + 1 ≤ T c ∧ T c ≤ 0) {c : Nat} (h1 : nat c * N ≤ x)
    (h2 : x ≤ (nat c + 1) * N) : (bot + 1) * N ≤ height T N c x ∧ height T N c x ≤ 0 := by
  have a := hT c
  have b := hT (c+1)
  have s1 := sub_nonneg h1
  have s2 := sub_nonneg h2
  have p1 := mul_nonneg (sub_nonneg a.1) s2
  have p2 := mul_nonneg (sub_nonneg b.1) s1
  have p3 := mul_nonneg (sub_nonneg a.2) s2
  have p4 := mul_nonneg (sub_nonneg b.2) s1
  unfold height
  constructor
  · lin only [p1, p2]
  · lin only [p3, p4]

theorem has_nil : Has N x y [] ↔ True := all_nil
theorem has_cons (h : Half R) (t : List (Half R)) :
    Has N x y (h :: t) ↔ h.has N x y ∧ Has N x y t := List.forall_mem_cons

theorem has_leftOf (k : R) : (leftOf k).has N x y ↔ x < k * N := by
  show 1 * x + 0 * y < k * N ↔ _
  constructor <;> intro h <;> lin only [h]
theorem has_rightOf (k : R) : (rightOf k).has N x y ↔ k * N < x := by
  show -1 * x + 0 * y < -k * N ↔ _
  constructor <;> intro h <;> lin only [h]
theorem has_below (k : R) : (below k).has N x y ↔ y < k * N := by
  show 0 * x + 1 * y < k * N ↔ _
  constructor <;> intro h <;> lin only [h]
theorem has_above (k : R) : (above k).has N x y ↔ k * N < y := by
  show 0 * x + -1 * y < -k * N ↔ _
  constructor <;> intro h <;> lin only [h]
theorem has_under (c : Nat) : (under T c).has N x y ↔ y < height T N c x := by
  show -(T (c+1) - T c) * x + 1 * y < (T c - (T (c+1) - T c) * nat c) * N ↔ _
  unfold height
  constructor <;> intro h <;> lin only [h]
theorem has_over (c : Nat) : (over T c).has N x y ↔ height T N c x < y := by
  show (T (c+1) - T c) * x + -1 * y < -(T c - (T (c+1) - T c) * nat c) * N ↔ _
  unfold height
  constructor <;> intro h <;> lin only [h]

/-- The regions in `outside` cover exactly the points that are not in the hall or in an open
room. They need the two end columns to be closed. -/
theorem outside_free (hN : 0 < N) (hT : ∀ c, bot + 1 ≤ T c ∧ T c ≤ 0) (h0 : op 0 = false)
    (hK : op K = false) :
    (∀ t ∈ outside K T bot op, ¬ Has N x y t) ↔ Inside K T bot op N x y := by
  simp only [outside, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, all_nil,
    and_true, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', has_cons, has_nil,
    has_leftOf, has_rightOf, has_below, has_above, has_over]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩, h8⟩
    have x0 : 0 ≤ x := by lin only [h1]
    have x1 : x ≤ nat (K+1) * N := by rw [nat_succ]; lin only [h2]
    have y1 : y ≤ N := by lin only [h4]
    refine ⟨not_lt h3, ?_⟩
    rcases column x N (K+1) x0 x1 with ⟨c, hc, e⟩ | ⟨c, hc, a, b⟩
    · rcases Nat.eq_zero_or_pos c with c0 | c0
      · subst c0
        have z : (nat 0 : R) = 0 := rfl
        rw [z] at e
        refine ⟨0, Nat.zero_le K, by rw [z]; lin only [e], by rw [z]; lin only [e, hN], Or.inl ?_⟩
        exact not_lt fun k => h5 ⟨by lin only [e, hN], k⟩
      · obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c-1, by omega⟩
        rw [nat_succ] at e
        rcases Nat.lt_or_ge a K with g | g
        · cases o1 : op a with
          | true => exact ⟨a, Nat.le_of_lt g, by lin only [e, hN], by lin only [e], Or.inr ⟨o1, y1⟩⟩
          | false =>
            cases o2 : op (a+1) with
            | true =>
              exact ⟨a+1, g, by rw [nat_succ]; lin only [e], by rw [nat_succ]; lin only [e, hN],
                Or.inr ⟨o2, y1⟩⟩
            | false =>
              rcases lt_or_ge (height T N a x) y with q | q
              · rcases lt_or_ge (height T N (a+1) x) y with r | r
                · exact (h8 a ⟨g, o1, o2⟩ ⟨by lin only [e, hN], by lin only [e, hN], q, r⟩).elim
                · exact ⟨a+1, g, by rw [nat_succ]; lin only [e], by rw [nat_succ]; lin only [e, hN],
                    Or.inl r⟩
              · exact ⟨a, Nat.le_of_lt g, by lin only [e, hN], by lin only [e], Or.inl q⟩
        · have g' : a = K := by omega
          subst g'
          refine ⟨a, Nat.le_refl a, by lin only [e, hN], by lin only [e], Or.inl ?_⟩
          exact not_lt fun k => h6 ⟨by lin only [e, hN], k⟩
    · refine ⟨c, Nat.le_of_lt_succ hc, le_of_lt a, le_of_lt b, ?_⟩
      cases o : op c with
      | true => exact Or.inr ⟨rfl, y1⟩
      | false => exact Or.inl (not_lt fun k => h7 c ⟨hc, o⟩ ⟨a, b, k⟩)
  · rintro ⟨hy, c, hc, x0, x1, h⟩
    have hb := height_bounds hT x0 x1
    have c0 := mul_nonneg (nat_nonneg (R := R) c) (le_of_lt hN)
    have c1 := mul_nonneg (sub_nonneg (nat_le (R := R) hc)) (le_of_lt hN)
    have y1 : y ≤ N := by
      rcases h with h | h
      · lin only [h, hb.2, hN]
      · exact h.2
    have low : op c = false → ¬ height T N c x < y := by
      intro o k
      rcases h with h | h
      · exact k h
      · rw [o] at h; exact Bool.noConfusion h.1
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro k; lin only [k, x0, c0]
    · intro k; lin only [k, x1, c1]
    · intro k; lin only [k, hy]
    · intro k; lin only [k, y1]
    · rintro ⟨k1, k2⟩
      have e : c < 1 := cast_lt hN (by rw [nat_succ]; have z : (nat 0 : R) = 0 := rfl; rw [z]; lin only [x0, k1])
      have e' : c = 0 := by omega
      subst e'
      exact low h0 k2
    · rintro ⟨k1, k2⟩
      have e : K < c + 1 := cast_lt hN (by rw [nat_succ]; lin only [x1, k1])
      have e' : c = K := by omega
      subst e'
      exact low hK k2
    · rintro a ⟨_, o⟩ ⟨k1, k2, k3⟩
      have e := same_column hN x0 x1 k1 k2
      subst e
      exact low o k3
    · rintro a ⟨_, o1, o2⟩ ⟨k1, k2, k3, k4⟩
      rcases pair_column hN x0 x1 k1 k2 with e | e
      · subst e; exact low o1 k3
      · subst e; exact low o2 k4

/-- The regions in `floors` cover exactly the points of the hall and the rooms that are on
no wall. -/
theorem floors_free (hN : 0 < N) (hT : ∀ c, bot + 1 ≤ T c ∧ T c ≤ 0) (h0 : room 0 = false)
    (hK : room K = false) (hin : Inside K T bot room N x y) :
    (∀ t ∈ floors K T bot room, ¬ Has N x y t) ↔ Wall K T bot room N x y := by
  simp only [floors, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, all_nil,
    and_true, List.mem_filter, List.mem_range, Bool.and_eq_true, has_cons, has_nil,
    has_leftOf, has_rightOf, has_below, has_above, has_under, has_over]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    obtain ⟨hy, i, hi, x0, x1, h⟩ := hin
    have hb := height_bounds hT x0 x1
    have i0 := mul_nonneg (nat_nonneg (R := R) i) (le_of_lt hN)
    have i1 := mul_nonneg (sub_nonneg (nat_le (R := R) hi)) (le_of_lt hN)
    have y1 : y ≤ N := by
      rcases h with h | h
      · lin only [h, hb.2, hN]
      · exact h.2
    have low : room i = false → y ≤ height T N i x := by
      intro o
      rcases h with h | h
      · exact h
      · rw [o] at h; exact Bool.noConfusion h.1
    have X1 : x ≤ nat (K+1) * N := by rw [nat_succ]; lin only [x1, i1]
    rcases column x N (K+1) (by lin only [x0, i0]) X1 with ⟨c, hc, e⟩ | ⟨c, hc, a, b⟩
    · rcases Nat.eq_zero_or_pos c with c0 | c0
      · subst c0
        have z : (nat 0 : R) = 0 := rfl
        rw [z] at e
        have i2 : i < 1 := cast_lt hN (by rw [nat_succ, z]; lin only [x0, e, hN])
        have i3 : i = 0 := by omega
        subst i3
        exact Or.inr (Or.inl ⟨Or.inl (by lin only [e]), hy, le_trans (low h0) hb.2⟩)
      · obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c-1, by omega⟩
        rw [nat_succ] at e
        rcases Nat.lt_or_ge a K with g | g
        · have e1 : height T N a x = T (a+1) * N := height_right e
          have e2 : height T N (a+1) x = T (a+1) * N := height_left (by rw [nat_succ]; exact e)
          rcases lt_or_ge (bot * N) y with q | q
          · have r : T (a+1) * N ≤ y := by
              refine not_lt fun k => h2 a g ⟨by lin only [e, hN], by lin only [e, hN], q, ?_, ?_⟩
              · rw [e1]; exact k
              · rw [e2]; exact k
            by_cases o : room a = room (a+1)
            · refine Or.inl ⟨a, Nat.le_of_lt g, by lin only [e, hN], by lin only [e], Or.inr ?_⟩
              cases o1 : room a with
              | true =>
                rcases lt_or_ge (T (a+1) * N) y with s | s
                · rcases lt_or_ge y N with s2 | s2
                  · refine (h4 a ⟨g, o1, o.symm.trans o1⟩ ⟨by lin only [e, hN], by lin only [e, hN],
                      ?_, ?_, by lin only [s2]⟩).elim
                    · rw [e1]; exact s
                    · rw [e2]; exact s
                  · exact Or.inr ⟨rfl, by lin only [s2, y1]⟩
                · exact Or.inl (by rw [e1]; lin only [s, r])
              | false =>
                have i2 : i < a + 1 + 1 := cast_lt hN (by rw [nat_succ, nat_succ]; lin only [x0, e, hN])
                have i3 : a < i + 1 := cast_lt hN (by rw [nat_succ]; lin only [x1, e, hN])
                refine Or.inl ?_
                rcases (show i = a ∨ i = a + 1 by omega) with k | k
                · subst k
                  have l := low o1
                  rw [e1] at l ⊢
                  lin only [l, r]
                · subst k
                  have l := low (o.symm.trans o1)
                  rw [e2] at l
                  rw [e1]
                  lin only [l, r]
            · exact Or.inr (Or.inr ⟨a, g, o, e, r, y1⟩)
          · exact Or.inl ⟨a, Nat.le_of_lt g, by lin only [e, hN], by lin only [e],
              Or.inl (by lin only [q, hy])⟩
        · have g' : a = K := by omega
          subst g'
          have i2 : a < i + 1 := cast_lt hN (by rw [nat_succ]; lin only [x1, e, hN])
          have i3 : i = a := by omega
          subst i3
          exact Or.inr (Or.inl ⟨Or.inr e, hy, le_trans (low hK) hb.2⟩)
    · have ic := same_column hN x0 x1 a b
      subst ic
      refine Or.inl ⟨i, hi, x0, x1, ?_⟩
      rcases lt_or_ge (bot * N) y with q | q
      · have r : height T N i x ≤ y := not_lt fun k => h1 i hc ⟨a, b, q, k⟩
        cases o : room i with
        | true =>
          rcases lt_or_ge (height T N i x) y with s | s
          · rcases lt_or_ge y N with s2 | s2
            · exact (h3 i ⟨hc, o⟩ ⟨a, b, s, by lin only [s2]⟩).elim
            · exact Or.inr (Or.inr ⟨rfl, by lin only [s2, y1]⟩)
          · exact Or.inr (Or.inl (by lin only [s, r]))
        | false => exact Or.inr (Or.inl (by have l := low o; lin only [l, r]))
      · exact Or.inl (by lin only [q, hy])
  · rintro (⟨c, hc, x0, x1, h⟩ | ⟨hx, _, _⟩ | ⟨c, _, o, e, l, _⟩)
    · have hb := height_bounds hT x0 x1
      have flat : ¬ (bot * N < y ∧ y < height T N c x) := by
        rintro ⟨p, q⟩
        rcases h with h | h | h
        · lin only [h, p]
        · lin only [h, q]
        · lin only [h.2, q, hb.2, hN]
      have high : ¬ (height T N c x < y ∧ y < 1 * N) := by
        rintro ⟨p, q⟩
        rcases h with h | h | h
        · lin only [h, p, hb.1, hN]
        · lin only [h, p]
        · lin only [h.2, q]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rintro a _ ⟨k1, k2, k3, k4⟩
        have e := same_column hN x0 x1 k1 k2
        subst e
        exact flat ⟨k3, k4⟩
      · rintro a _ ⟨k1, k2, k3, k4, k5⟩
        rcases pair_column hN x0 x1 k1 k2 with e | e
        · subst e; exact flat ⟨k3, k4⟩
        · subst e; exact flat ⟨k3, k5⟩
      · rintro a _ ⟨k1, k2, k3, k4⟩
        have e := same_column hN x0 x1 k1 k2
        subst e
        exact high ⟨k3, k4⟩
      · rintro a _ ⟨k1, k2, k3, k4, k5⟩
        rcases pair_column hN x0 x1 k1 k2 with e | e
        · subst e; exact high ⟨k3, k5⟩
        · subst e; exact high ⟨k4, k5⟩
    · have out1 : ∀ a, a < K + 1 → ¬ (nat a * N < x ∧ x < (nat a + 1) * N) := by
        rintro a ha ⟨k1, k2⟩
        rcases hx with e | e
        · have g := mul_nonneg (nat_nonneg (R := R) a) (le_of_lt hN)
          lin only [e, k1, g]
        · have g := mul_nonneg (sub_nonneg (nat_le (R := R) (Nat.le_of_lt_succ ha))) (le_of_lt hN)
          lin only [e, k2, g]
      have out2 : ∀ a, a < K → ¬ (nat a * N < x ∧ x < (nat a + 2) * N) := by
        rintro a ha ⟨k1, k2⟩
        rcases hx with e | e
        · have g := mul_nonneg (nat_nonneg (R := R) a) (le_of_lt hN)
          lin only [e, k1, g]
        · have g := mul_nonneg (sub_nonneg (nat_lt (R := R) ha)) (le_of_lt hN)
          lin only [e, k2, g]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rintro a ha ⟨k1, k2, _⟩; exact out1 a ha ⟨k1, k2⟩
      · rintro a ha ⟨k1, k2, _⟩; exact out2 a ha ⟨k1, k2⟩
      · rintro a ha ⟨k1, k2, _⟩; exact out1 a ha.1 ⟨k1, k2⟩
      · rintro a ha ⟨k1, k2, _⟩; exact out2 a ha.1 ⟨k1, k2⟩
    · have x0 : nat c * N ≤ x := by lin only [e, hN]
      have x1 : x ≤ (nat c + 1) * N := by lin only [e]
      have x2 : nat (c+1) * N ≤ x := by rw [nat_succ]; lin only [e]
      have x3 : x ≤ (nat (c+1) + 1) * N := by rw [nat_succ]; lin only [e, hN]
      have out1 : ∀ a, ¬ (nat a * N < x ∧ x < (nat a + 1) * N) := by
        rintro a ⟨k1, k2⟩
        have p := same_column hN x0 x1 k1 k2
        have q := same_column hN x2 x3 k1 k2
        omega
      have out2 : ∀ a, nat a * N < x ∧ x < (nat a + 2) * N → a = c := by
        rintro a ⟨k1, k2⟩
        have p := pair_column hN x0 x1 k1 k2
        have q := pair_column hN x2 x3 k1 k2
        omega
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rintro a _ ⟨k1, k2, _⟩; exact out1 a ⟨k1, k2⟩
      · rintro a _ ⟨k1, k2, _, k4, _⟩
        have p := out2 a ⟨k1, k2⟩
        subst p
        rw [height_right e] at k4
        exact k4 l
      · rintro a _ ⟨k1, k2, _⟩; exact out1 a ⟨k1, k2⟩
      · rintro a ⟨_, p1, p2⟩ ⟨k1, k2, _⟩
        have p := out2 a ⟨k1, k2⟩
        subst p
        exact o (p1.trans p2.symm)

end Columns

/-! ## Group 3, the floor plan -/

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

theorem flat_blocks (N : R) (P : Pose R) (t : List (Half R)) :
    (⟨1, 0, 0, 0, t.map (fun h => ⟨h.a, h.b, 0, h.k⟩), 0, 0, -1⟩ : Field R).blocks N P ↔
      Has N P.x P.y t := by
  have h1 : (⟨1, 0, 0, 0, t.map (fun h => ⟨h.a, h.b, 0, h.k⟩), 0, 0, -1⟩ : Field R).v1 P = P.x := by
    show 1 * P.x + P.w2 * 0 - P.w3 * 0 = P.x
    ring
  have h2 : (⟨1, 0, 0, 0, t.map (fun h => ⟨h.a, h.b, 0, h.k⟩), 0, 0, -1⟩ : Field R).v2 P = P.y := by
    show 1 * P.y + P.w3 * 0 - P.w1 * 0 = P.y
    ring
  unfold Field.blocks Has Half.has
  rw [h1, h2]
  simp only [List.forall_mem_map]
  constructor
  · intro h a ha
    have g := h a ha
    lin only [g]
  · intro h a ha
    have g := h a ha
    lin only [g]

theorem low_blocks (N : R) (P : Pose R) (t : List (Half R)) :
    (⟨1, 0, 0, 0, ⟨0, 0, 1, 1⟩ :: t.map (fun h => ⟨h.a, h.b, 0, h.k⟩), 0, 0, -1⟩ : Field R).blocks N P ↔
      P.d < N ∧ Has N P.x P.y t := by
  rw [← flat_blocks]
  unfold Field.blocks
  simp only [List.forall_mem_cons]
  refine and_congr ?_ Iff.rfl
  show 0 * (1 * P.x + P.w2 * 0 - P.w3 * 0) + 0 * (1 * P.y + P.w3 * 0 - P.w1 * 0) +
    1 * (1 * P.d + P.w1 * 0 - P.w2 * 0) < 1 * N ↔ _
  constructor <;> intro h <;> lin only [h]

/-- The contacts of group 3 leave free exactly the positions in the plan that are at full
height or on a wall. -/
theorem ground_free {N : R} (hN : 0 < N) (n m : Nat) (P : Pose R) :
    (∀ F ∈ (ground n m : List (Field R)), ¬ F.blocks N P) ↔
      InPlan n m N P.x P.y ∧ (P.d < N → OnWall n m N P.x P.y) := by
  have a := outside_free (K := n * (m+2)) (x := P.x) (y := P.y) hN (top_bounds (R := R) m)
    (isRoom_zero m) (isRoom_last n m)
  simp only [ground, List.forall_mem_append, List.forall_mem_map, flat_blocks, low_blocks]
  constructor
  · rintro ⟨h1, h2⟩
    have i := a.mp h1
    refine ⟨i, fun k => ?_⟩
    exact (floors_free hN (top_bounds (R := R) m) (isRoom_zero m) (isRoom_last n m) i).mp
      fun t ht g => h2 t ht ⟨k, g⟩
  · rintro ⟨i, h⟩
    refine ⟨a.mpr i, fun t ht g => ?_⟩
    exact (floors_free hN (top_bounds (R := R) m) (isRoom_zero m) (isRoom_last n m) i).mpr
      (h g.1) t ht g.2

/-! ## Group 4, the discs -/

theorem scale_lt {a b c : R} (hc : 0 < c) : c * a < c * b ↔ a < b := by
  constructor
  · intro h k
    exact h (mul_le_left (le_of_lt hc) k)
  · exact mul_lt_left hc

/-- Two different whole numbers are at least one apart. -/
theorem apart {i j : Nat} (h : i ≠ j) : (1 : R) ≤ (nat i - nat j) * (nat i - nat j) := by
  rcases Nat.lt_or_gt_of_ne h with g | g
  · have a := nat_lt (R := R) g
    have b := mul_nonneg (sub_nonneg a) (show (0 : R) ≤ nat j - nat i + 1 by lin only [a, zero_lt_one (R := R)])
    lin only [b]
  · have a := nat_lt (R := R) g
    have b := mul_nonneg (sub_nonneg a) (show (0 : R) ≤ nat i - nat j + 1 by lin only [a, zero_lt_one (R := R)])
    lin only [b]

/-- Under the tie, a contact for page `j` sees `s x + y` and `k y`, where `s` and `k` are
positive. So it can hold any region of the plan. Its first half space adds the condition
that the body shows page `j` and is above height zero. -/
theorem disc_blocks {N s k : R} (j i : Nat) (P : Pose R) (t : List (Half R))
    (hs : s = 2 * (nat j * nat j) + 1) (hk : k = 2 * (nat j * nat j) - 2 * nat j + 1)
    (tied : P.y + 2 * P.w3 = 0) (d0 : 0 ≤ P.d) (page : OnPage i P) :
    (⟨s, 4 * nat j, 2, 0,
      ⟨-(4 * nat j * k), 4 * nat j - 2 * s, s * k, 0⟩ ::
        t.map (fun h => ⟨h.a * k, h.b * s - h.a, 0, h.k * s * k⟩), 0, 0, -1⟩ : Field R).blocks N P ↔
      (i = j ∧ 0 < P.d) ∧ Has N P.x P.y t := by
  have j0 := nat_nonneg (R := R) j
  have jj := mul_nonneg j0 j0
  have sp : 0 < s := by lin only [hs, jj, zero_lt_one (R := R)]
  have kp : 0 < k := by
    rcases Nat.eq_zero_or_pos j with z | z
    · subst z; rw [hk, nat_zero]; lin only [zero_lt_one (R := R)]
    · have g := nat_lt (R := R) z
      rw [nat_zero] at g
      have p := mul_nonneg j0 (show (0 : R) ≤ nat j - 1 by lin only [g])
      lin only [hk, p, zero_lt_one (R := R)]
  have sk := mul_pos sp kp
  have e1 : P.w1 = P.y - (1 - nat i * nat i) * P.d := by lin only [page.2]
  have e2 : P.w2 = nat i * P.d - P.x := by lin only [page.1]
  have tj := mulEQ tied (nat j)
  unfold Field.blocks Has Half.has
  simp only [List.forall_mem_cons, List.forall_mem_map, Field.v1, Field.v2, Field.v3]
  have f1 : s * P.x + P.w2 * 0 - P.w3 * 2 = s * P.x + P.y := by lin only [tied]
  have f2 : s * P.y + P.w3 * (4 * nat j) - P.w1 * 0 = k * P.y := by rw [hs, hk]; lin only [tj]
  rw [f1, f2]
  refine and_congr ?_ ?_
  · have e : -(4 * nat j * k) * (s * P.x + P.y) + (4 * nat j - 2 * s) * (k * P.y) +
        s * k * (s * P.d + P.w1 * 2 - P.w2 * (4 * nat j)) =
        (s * k) * ((2 * ((nat i - nat j) * (nat i - nat j)) - 1) * P.d) := by
      rw [e1, e2, hs]; ring
    rw [e]
    constructor
    · intro h
      by_cases ij : i = j
      · refine ⟨ij, fun d1 => h ?_⟩
        have d2 : P.d = 0 := by lin only [d0, d1]
        rw [d2]
        lin
      · have a := mul_nonneg (sub_nonneg (apart (R := R) ij)) d0
        have b := mul_nonneg (le_of_lt sk)
          (show 0 ≤ (2 * ((nat i - nat j) * (nat i - nat j)) - 1) * P.d by lin only [a, d0])
        exact absurd h fun k => by lin only [k, b]
    · rintro ⟨ij, d1⟩
      subst ij
      have a := mul_pos sk d1
      lin only [a]
  · constructor
    · intro h a ha
      refine (scale_lt sk).mp ?_
      have g := h a ha
      lin only [g]
    · intro h a ha
      have g := (scale_lt sk).mpr (h a ha)
      lin only [g]

/-- On page `i`, the contacts of group 4 ask for one thing. Above height zero the point is
in the hall or in a room that page `i` opens. -/
theorem discs_free {N : R} (hN : 0 < N) (n m : Nat) (S : Nat → Nat → Bool) (P : Pose R) (i : Nat)
    (hi : i ≤ m) (tied : P.y + 2 * P.w3 = 0) (d0 : 0 ≤ P.d) (page : OnPage i P) :
    (∀ F ∈ (List.range (m+1)).bind (disc n m S), ¬ F.blocks N P) ↔
      (0 < P.d → InPage n m S i N P.x P.y) := by
  have a := outside_free (K := n * (m+2)) (x := P.x) (y := P.y) hN (top_bounds (R := R) m)
    (isOpen_zero m S i) (isOpen_last n m S i)
  constructor
  · intro h d1
    refine a.mp fun t ht g => ?_
    exact h _ (List.mem_bind.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
      List.mem_map.mpr ⟨t, ht, rfl⟩⟩) ((disc_blocks i i P t rfl rfl tied d0 page).mpr ⟨⟨rfl, d1⟩, g⟩)
  · intro h F hF b
    obtain ⟨j, _, hj⟩ := List.mem_bind.mp hF
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
    obtain ⟨⟨ij, d1⟩, g⟩ := (disc_blocks j i P t rfl rfl tied d0 page).mp b
    subst ij
    exact a.mpr (h d1) t ht g

/-! ## Group 5, the windows -/

/-- Two comparisons are the same when their gaps differ by positive factors. -/
theorem same_gap {a b A B e k : R} (hk : 0 < k) (he : 0 < e) (h : k * a - k * b = e * A - e * B) :
    a < b ↔ A < B := by
  constructor
  · intro g
    refine (scale_lt he).mp ?_
    have g := (scale_lt hk).mpr g
    lin only [g, h]
  · intro g
    refine (scale_lt hk).mp ?_
    have g := (scale_lt he).mpr g
    lin only [g, h]

/-- The five half spaces of a window, written out. -/
theorem window_blocks {N E q c : R} (m j p : Nat) (P : Pose R)
    (hE : E = 8 * ((nat m + 1) * (nat m + 1))) (hq : q = 4 * (nat m + 1))
    (hc : c = nat (col m j p)) :
    (window m j p : Field R).blocks N P ↔
      q * (E * (2 * P.x - (2 * c + 1) * N) - 2 * (P.x + P.w2) + 2 * nat j * (N - P.d)) < 2 * N ∧
      -(2 * N) < q * (E * (2 * P.x - (2 * c + 1) * N) - 2 * (P.x + P.w2) + 2 * nat j * (N - P.d)) ∧
      q * (2 * E * (P.y + nat j * nat j * N) - 2 * (P.y - P.w1) - 2 * (nat j * nat j) * P.d + N) < 2 * N ∧
      -(2 * N) < q * (2 * E * (P.y + nat j * nat j * N) - 2 * (P.y - P.w1) - 2 * (nat j * nat j) * P.d + N) ∧
      2 * E * q * P.d < (E * q + 2) * N := by
  have m0 := nat_nonneg (R := R) m
  have m2 := mul_nonneg m0 m0
  have e1 : 0 < E - 1 := by lin only [hE, m0, m2, zero_lt_one (R := R)]
  have f1 : (E - 1) * P.x + P.w2 * (-1) - P.w3 * 0 = E * P.x - (P.x + P.w2) := by ring
  have f2 : (E - 1) * P.y + P.w3 * 0 - P.w1 * (-1) = E * P.y - (P.y - P.w1) := by ring
  have f3 : (E - 1) * P.d + P.w1 * 0 - P.w2 * 0 = (E - 1) * P.d := by ring
  have hE2 : 2 * (4 * (((nat m : R) + 1) * (nat m + 1))) = E := by rw [hE]; ring
  have hq2 : 2 * (2 * ((nat m : R) + 1)) = q := by rw [hq]; ring
  unfold Field.blocks window
  simp only [List.forall_mem_cons, all_nil, and_true, Field.v1, Field.v2, Field.v3]
  rw [← hE, ← hq, ← hc, f1, f2, f3]
  generalize 4 * (((nat m : R) + 1) * (nat m + 1)) = E2 at hE2 ⊢
  generalize 2 * ((nat m : R) + 1) = q2 at hq2 ⊢
  subst hE2
  subst hq2
  have two : (0 : R) < 2 := by lin only [zero_lt_one (R := R)]
  have one : (0 : R) < 1 := zero_lt_one
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · exact same_gap two e1 (by ring)
  · exact same_gap two e1 (by ring)
  · exact same_gap two e1 (by ring)
  · exact same_gap two e1 (by ring)
  · exact same_gap one e1 (by ring)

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

section Near

variable {N M d X Y : R}

/-- A window sees only points whose `x` is close to the middle of its step. Here `X` is
`2x - (2c+1) N`. -/
theorem near_x {i j : R} (hN : 0 < N) (i0 : 0 ≤ i) (iM : i ≤ M) (j0 : 0 ≤ j) (jM : j ≤ M)
    (d0 : 0 ≤ d) (d1 : d ≤ N)
    (h1 : 4 * (M+1) * (8 * ((M+1) * (M+1)) * X - 2 * (i * d) + 2 * j * (N - d)) < 2 * N)
    (h2 : -(2 * N) < 4 * (M+1) * (8 * ((M+1) * (M+1)) * X - 2 * (i * d) + 2 * j * (N - d))) :
    -N < X ∧ X < N := by
  have n0 := le_of_lt hN
  have M0 : 0 ≤ M := le_trans i0 iM
  have H0 : 0 ≤ M + 1 := by lin only [M0, zero_lt_one (R := R)]
  have H3 := mul_nonneg H0 (mul_nonneg H0 H0)
  have m1 := mul_nonneg M0 n0
  have m2 := mul_nonneg M0 m1
  have m3 := mul_nonneg M0 m2
  constructor
  · intro k
    have a := mul_nonneg H3 (sub_nonneg k)
    have b := mul_nonneg H0 (mul_nonneg i0 d0)
    have c := mul_nonneg H0 (mul_nonneg (sub_nonneg jM) n0)
    have e := mul_nonneg H0 (mul_nonneg j0 d0)
    lin only [h2, a, b, c, e, m1, m2, m3, hN]
  · intro k
    have a := mul_nonneg H3 (sub_nonneg k)
    have b := mul_nonneg H0 (mul_nonneg (sub_nonneg iM) n0)
    have c := mul_nonneg H0 (mul_nonneg i0 (sub_nonneg d1))
    have e := mul_nonneg H0 (mul_nonneg j0 (sub_nonneg d1))
    lin only [h1, a, b, c, e, m1, m2, m3, hN]

/-- A window sees only points whose `y` is close to the middle of its step. Here `Y` is
`y + j^2 N`. -/
theorem near_y {i j : R} (hN : 0 < N) (i0 : 0 ≤ i) (iM : i ≤ M) (j0 : 0 ≤ j) (jM : j ≤ M)
    (d0 : 0 ≤ d) (d1 : d ≤ N)
    (h1 : 4 * (M+1) * (2 * (8 * ((M+1) * (M+1))) * Y - 2 * ((1 - i * i) * d) - 2 * (j * j) * d + N) < 2 * N)
    (h2 : -(2 * N) <
      4 * (M+1) * (2 * (8 * ((M+1) * (M+1))) * Y - 2 * ((1 - i * i) * d) - 2 * (j * j) * d + N)) :
    -N < Y ∧ Y < N := by
  have n0 := le_of_lt hN
  have M0 : 0 ≤ M := le_trans i0 iM
  have H0 : 0 ≤ M + 1 := by lin only [M0, zero_lt_one (R := R)]
  have H3 := mul_nonneg H0 (mul_nonneg H0 H0)
  have m1 := mul_nonneg M0 n0
  have m2 := mul_nonneg M0 m1
  have m3 := mul_nonneg M0 m2
  constructor
  · intro k
    have a := mul_nonneg H3 (sub_nonneg k)
    have b := mul_nonneg H0 d0
    have c := mul_nonneg H0 (mul_nonneg (mul_nonneg j0 j0) d0)
    have e := mul_nonneg H0 (mul_nonneg (mul_nonneg i0 i0) (sub_nonneg d1))
    have f := mul_nonneg H0 (mul_nonneg (mul_nonneg (sub_nonneg iM) (show 0 ≤ M + i by lin only [M0, i0])) n0)
    lin only [h2, a, b, c, e, f, m1, m2, m3, hN]
  · intro k
    have a := mul_nonneg H3 (sub_nonneg k)
    have b := mul_nonneg H0 (sub_nonneg d1)
    have c := mul_nonneg H0 (mul_nonneg (mul_nonneg i0 i0) d0)
    have e := mul_nonneg H0 (mul_nonneg (mul_nonneg j0 j0) (sub_nonneg d1))
    have f := mul_nonneg H0 (mul_nonneg (mul_nonneg (sub_nonneg jM) (show 0 ≤ M + j by lin only [M0, j0])) n0)
    lin only [h1, a, b, c, e, f, m1, m2, m3, hN]

/-- On the top side of its own step, a window only meets its own page, strictly between the
two end heights. -/
theorem own_page {i j : Nat} (hN : 0 < N) (jM : nat j ≤ M) (d0 : 0 ≤ d)
    (h1 : 4 * (M+1) * (8 * ((M+1) * (M+1)) * X - 2 * (nat i * d) + 2 * nat j * (N - d)) < 2 * N)
    (h3 : 4 * (M+1) * (2 * (8 * ((M+1) * (M+1))) * -(nat j * X) - 2 * ((1 - nat i * nat i) * d) -
      2 * (nat j * nat j) * d + N) < 2 * N)
    (h5 : 2 * (8 * ((M+1) * (M+1))) * (4 * (M+1)) * d < (8 * ((M+1) * (M+1)) * (4 * (M+1)) + 2) * N) :
    i = j ∧ 0 < d ∧ d < N := by
  have n0 := le_of_lt hN
  have j0 := nat_nonneg (R := R) j
  have M0 : 0 ≤ M := le_trans j0 jM
  have H0 : 0 ≤ M + 1 := by lin only [M0, zero_lt_one (R := R)]
  have H2 := mul_nonneg H0 H0
  have H3 := mul_nonneg H0 H2
  have m1 := mul_nonneg M0 n0
  have m2 := mul_nonneg M0 m1
  have m3 := mul_nonneg M0 m2
  have star : 4 * (M+1) * (2 * ((nat i - nat j) * (nat i - nat j) * d) +
      (4 * (nat j * nat j) + 1) * (N - 2 * d)) < (4 * nat j + 2) * N := by
    have a := mul_nonneg j0 (le_of_lt (pos_sub h1))
    lin only [a, h3]
  have dN : d < N := by
    intro k
    have a := mul_nonneg H3 (sub_nonneg k)
    lin only [h5, a, m1, m2, m3, hN]
  have dpos : 0 < d := by
    intro k
    have z : d = 0 := by lin only [d0, k]
    rw [z] at star
    have a := mul_nonneg (sq_nonneg (2 * nat j - 1 : R)) n0
    have b := mul_nonneg (mul_nonneg j0 j0) n0
    have c := mul_nonneg (mul_nonneg j0 j0) m1
    lin only [star, a, b, c, m1, hN]
  refine ⟨Classical.byContradiction fun ij => ?_, dpos, dN⟩
  have a1 := mul_nonneg H0 (mul_nonneg (sub_nonneg (apart (R := R) ij)) d0)
  have g : 4 * (nat j * nat j) * (4 * (M+1)) * (2 * d - N) < N := by
    intro k
    have a := mul_nonneg H2 (sub_nonneg k)
    have b := mul_nonneg (mul_nonneg j0 j0) (le_of_lt (pos_sub h5))
    have c := mul_nonneg (mul_nonneg (sub_nonneg jM) (show 0 ≤ M + nat j by lin only [M0, j0])) n0
    lin only [a, b, c, m1, m2, hN]
  have c := mul_nonneg (sub_nonneg jM) n0
  lin only [star, a1, g, c, hN]

end Near

/-- No window reaches full height. -/
theorem window_full {N : R} (hN : 0 < N) (m j p : Nat) (P : Pose R) (full : P.d = N) :
    ¬ (window m j p : Field R).blocks N P := by
  intro h
  have h5 := ((window_blocks m j p P rfl rfl rfl).mp h).2.2.2.2
  rw [full] at h5
  have M0 := nat_nonneg (R := R) m
  have m1 := mul_nonneg M0 (le_of_lt hN)
  have m2 := mul_nonneg M0 m1
  have m3 := mul_nonneg M0 m2
  lin only [h5, m1, m2, m3, hN]

/-- On its own page a window stops every position in its hole. -/
theorem hole_blocks {N : R} (m j p : Nat) (P : Pose R) (page : OnPage j P) (h : Hole m j p N P) :
    (window m j p : Field R).blocks N P := by
  refine (window_blocks m j p P rfl rfl rfl).mpr ?_
  obtain ⟨_, _, _, h1, h2, h3, h4, h5⟩ := h
  rw [page.1, page.2]
  exact ⟨by lin only [h1], by lin only [h2], by lin only [h3], by lin only [h4], h5⟩

/-- A window removes only points of its own wall. If the window for page `j` and room `p`
stops a position on a wall that shows page `i`, then `i = j`, the height is strictly between
`0` and `N`, the point is strictly inside step `j` of room `p`, and it is in the hole. -/
theorem window_only {N : R} (hN : 0 < N) {n m j p i : Nat} (hj : j ≤ m) (hp : p < n) (hi : i ≤ m)
    (P : Pose R) (d0 : 0 ≤ P.d) (d1 : P.d ≤ N) (page : OnPage i P) (wall : OnWall n m N P.x P.y)
    (h : (window m j p : Field R).blocks N P) :
    i = j ∧ 0 < P.d ∧ P.d < N ∧ nat (col m j p) * N < P.x ∧ P.x < (nat (col m j p) + 1) * N ∧
      Hole m j p N P := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (window_blocks (c := nat (col m j p)) m j p P rfl rfl rfl).mp h
  rw [page.1] at h1 h2
  rw [page.2] at h3 h4
  have i0 := nat_nonneg (R := R) i
  have iM := nat_le (R := R) hi
  have j0 := nat_nonneg (R := R) j
  have jM := nat_le (R := R) hj
  obtain ⟨a, b⟩ := near_x hN i0 iM j0 jM d0 d1 h1 h2
  obtain ⟨a', b'⟩ := near_y hN i0 iM j0 jM d0 d1 h3 h4
  have x0 : nat (col m j p) * N < P.x := by lin only [a]
  have x1 : P.x < (nat (col m j p) + 1) * N := by lin only [b]
  have cK := col_lt hj hp
  have jj := mul_nonneg (mul_nonneg j0 j0) (le_of_lt hN)
  have hy : P.y = height (top m) N (col m j p) P.x := by
    rcases wall with ⟨c, hc, g0, g1, g⟩ | ⟨hx, _, _⟩ | ⟨c, _, _, e, _, _⟩
    · have e := same_column hN g0 g1 x0 x1
      subst e
      rcases g with g | g | g
      · have f := mul_nonneg (mul_nonneg (sub_nonneg jM) (show (0 : R) ≤ nat m + nat j by
          lin only [j0, jM])) (le_of_lt hN)
        have f2 := mul_nonneg (nat_nonneg (R := R) m) (le_of_lt hN)
        unfold bottom at g
        lin only [g, a', f, f2, hN]
      · exact g
      · lin only [g.2, b', jj]
    · rcases hx with e | e
      · have f := mul_nonneg (nat_nonneg (R := R) (col m j p)) (le_of_lt hN)
        lin only [e, x0, f]
      · have f := mul_nonneg (sub_nonneg (nat_lt (R := R) cK)) (le_of_lt hN)
        lin only [e, x1, f, hN]
    · have e1 := same_column (c := c) hN (by lin only [e, hN]) (by lin only [e]) x0 x1
      have e2 := same_column (c := c+1) hN (by rw [nat_succ]; lin only [e])
        (by rw [nat_succ]; lin only [e, hN]) x0 x1
      omega
  have hY : P.y + nat j * nat j * N = -(nat j * (2 * P.x - (2 * nat (col m j p) + 1) * N)) := by
    rw [hy, step_height hj]; ring
  rw [hY] at h3
  obtain ⟨ij, dp, dN⟩ := own_page hN jM d0 h1 h3 h5
  subst ij
  rw [← hY] at h3
  exact ⟨rfl, dp, dN, x0, x1, le_of_lt x0, le_of_lt x1, hy, by lin only [h1], by lin only [h2],
    by lin only [h3], by lin only [h4], h5⟩

/-! ## All contacts together -/

theorem top_left (m : Nat) : (top m 0 : R) = 0 := by
  have e : (0 - 1) % (m+2) = 0 := by simp
  unfold top
  rw [e, nat_zero]
  ring

theorem top_right (n m : Nat) : (top m (n * (m+2) + 1) : R) = 0 := by
  have e : (n * (m+2) + 1 - 1) % (m+2) = 0 := by simp
  unfold top
  rw [e, nat_zero]
  ring

/-- Opening more rooms only adds points. -/
theorem inside_mono {K : Nat} {T : Nat → R} {bot N x y : R} {op room : Nat → Bool}
    (h : ∀ c, op c = true → room c = true) (i : Inside K T bot op N x y) : Inside K T bot room N x y := by
  obtain ⟨hy, c, hc, x0, x1, g⟩ := i
  exact ⟨hy, c, hc, x0, x1, g.imp id fun k => ⟨h c k.1, k.2⟩⟩

/-- Every wall belongs to the plan. -/
theorem wall_in_plan {N x y : R} (hN : 0 < N) (n m : Nat) (w : OnWall n m N x y) : InPlan n m N x y := by
  have bt : ∀ c, (bottom m : R) * N ≤ top m c * N := fun c => by
    have g := mul_nonneg (sub_nonneg (top_bounds (R := R) m c).1) (le_of_lt hN)
    lin only [g, hN]
  rcases w with ⟨c, hc, x0, x1, h⟩ | ⟨hx, hy, y0⟩ | ⟨c, hc, o, e, l, y1⟩
  · have hb := height_bounds (top_bounds (R := R) m) x0 x1
    rcases h with h | h | h
    · exact ⟨by lin only [h], c, hc, x0, x1, Or.inl (by lin only [h, hb.1, hN])⟩
    · exact ⟨by lin only [h, hb.1, hN], c, hc, x0, x1, Or.inl (by lin only [h])⟩
    · exact ⟨by lin only [h.2, hb.1, hb.2, hN], c, hc, x0, x1, Or.inr ⟨h.1, by lin only [h.2]⟩⟩
  · rcases hx with e | e
    · refine ⟨hy, 0, Nat.zero_le _, by rw [nat_zero]; lin only [e], by rw [nat_zero]; lin only [e, hN],
        Or.inl ?_⟩
      rw [height_left (by rw [nat_zero]; lin only [e]), top_left]
      lin only [y0]
    · refine ⟨hy, _, Nat.le_refl _, by lin only [e, hN], by lin only [e], Or.inl ?_⟩
      rw [height_right e, top_right]
      lin only [y0]
  · have b := bt (c+1)
    cases o1 : isRoom m c with
    | true =>
      exact ⟨by lin only [b, l], c, Nat.le_of_lt hc, by lin only [e, hN], by lin only [e], Or.inr ⟨o1, y1⟩⟩
    | false =>
      have o2 : isRoom m (c+1) = true := by
        cases q : isRoom m (c+1) with
        | true => rfl
        | false => exact (o (o1.trans q.symm)).elim
      exact ⟨by lin only [b, l], c+1, hc, by rw [nat_succ]; lin only [e],
        by rw [nat_succ]; lin only [e, hN], Or.inr ⟨o2, y1⟩⟩

/-- The main statement. For every number of rooms `n`, every number of pages and every
choice of open rooms `S`, the contacts leave a position free exactly when it is in `Space`. -/
theorem free_iff {N : R} (hN : 0 < N) (n m : Nat) (S : Nat → Nat → Bool) (P : Pose R) :
    (∀ F ∈ contacts n m S, ¬ F.blocks N P) ↔ Space n m S N P := by
  unfold contacts Space
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
    tie_free, pages_free, ground_free hN]
  constructor
  · rintro ⟨⟨⟨⟨tied, d0, d1, i, hi, page⟩, _, wall⟩, discs⟩, win⟩
    refine ⟨tied, ?_⟩
    rcases lt_or_ge 0 P.d with dp | dz
    · refine Or.inr ⟨i, hi, dp, d1, page, (discs_free hN n m S P i hi tied d0 page).mp discs dp, ?_⟩
      rcases lt_or_ge P.d N with a | a
      · refine Or.inr ⟨wall a, fun p hp hS hole => ?_⟩
        exact win _ (List.mem_bind.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
          List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hp, hS⟩, rfl⟩⟩)
          (hole_blocks m i p P page hole)
      · exact Or.inl (by lin only [a, d1])
    · have z : P.d = 0 := by lin only [d0, dz]
      have e1 := page.1
      have e2 := page.2
      rw [z] at e1 e2
      exact Or.inl ⟨z, by lin only [e1], by lin only [e2], wall (by rw [z]; exact hN)⟩
  · rintro ⟨tied, h⟩
    rcases h with ⟨z, u, v, wall⟩ | ⟨i, hi, dp, d1, page, inp, h⟩
    · have page : OnPage 0 P := ⟨by rw [z, nat_zero]; lin only [u], by rw [z, nat_zero]; lin only [v]⟩
      have d0 : 0 ≤ P.d := by lin only [z]
      have d1 : P.d ≤ N := by lin only [z, hN]
      refine ⟨⟨⟨⟨tied, d0, d1, 0, Nat.zero_le m, page⟩, wall_in_plan hN n m wall, fun _ => wall⟩, ?_⟩, ?_⟩
      · exact (discs_free hN n m S P 0 (Nat.zero_le m) tied d0 page).mpr fun k =>
          (show False by lin only [k, z]).elim
      · intro F hF b
        obtain ⟨j, hj, hF⟩ := List.mem_bind.mp hF
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hF
        have g := window_only hN (Nat.le_of_lt_succ (List.mem_range.mp hj))
          (List.mem_range.mp (List.mem_filter.mp hp).1) (Nat.zero_le m) P d0 d1 page wall b
        have k := g.2.1
        lin only [k, z]
    · have d0 := le_of_lt dp
      have plan : InPlan n m N P.x P.y := inside_mono (fun c hc => by
        unfold isOpen at hc
        rw [Bool.and_eq_true] at hc
        exact hc.1) inp
      refine ⟨⟨⟨⟨tied, d0, d1, i, hi, page⟩, plan, fun k => ?_⟩, ?_⟩, ?_⟩
      · rcases h with h | h
        · exact (show False by lin only [h, k]).elim
        · exact h.1
      · exact (discs_free hN n m S P i hi tied d0 page).mpr fun _ => inp
      · intro F hF b
        obtain ⟨j, hj, hF⟩ := List.mem_bind.mp hF
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hF
        rcases h with h | ⟨wall, h⟩
        · exact window_full hN m j p P h b
        · have g := window_only hN (Nat.le_of_lt_succ (List.mem_range.mp hj))
            (List.mem_range.mp (List.mem_filter.mp hp).1) hi P d0 d1 page wall b
          have ij := g.1
          subst ij
          exact h p (List.mem_range.mp (List.mem_filter.mp hp).1) (List.mem_filter.mp hp).2 g.2.2.2.2.2

/-! ## Escape directions -/

/-- A region that is only bounded sideways goes on forever downwards. -/
theorem flat_escapes (s0 s1 s2 s3 : R) (h0 : 0 < s0) (first : List (Cut R)) (rest : List (Half R))
    (f g : Half R → R) (k : Half R → R) (h : ∀ c ∈ first, 0 ≤ c.c) :
    (⟨s0, s1, s2, s3, first ++ rest.map (fun h => ⟨f h, g h, 0, k h⟩), 0, 0, -1⟩ : Field R).Escapes := by
  refine ⟨h0, fun e => ?_, ?_⟩
  · have e3 : (-1 : R) = 0 := e.2.2
    have o := zero_lt_one (R := R)
    lin only [e3, o]
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · have g := h c hc
      show c.a * 0 + c.b * 0 + c.c * (-1) ≤ 0
      lin only [g]
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
      show f t * 0 + g t * 0 + 0 * (-1) ≤ (0 : R)
      lin only []

theorem tie_escapes : ∀ F ∈ (tie : List (Field R)), F.Escapes := by
  have o := zero_lt_one (R := R)
  unfold tie
  simp only [List.forall_mem_cons, all_nil, and_true]
  refine ⟨⟨o, fun e => ?_, ?_⟩, ⟨o, fun e => ?_, ?_⟩⟩
  · have g : (-1 : R) = 0 := e.2.1
    lin only [g, o]
  · simp only [List.forall_mem_cons, all_nil, and_true]
    lin only [o]
  · have g : (1 : R) = 0 := e.2.1
    lin only [g, o]
  · simp only [List.forall_mem_cons, all_nil, and_true]
    lin only [o]

theorem pages_escape (m : Nat) : ∀ F ∈ (pages m : List (Field R)), F.Escapes := by
  have o := zero_lt_one (R := R)
  unfold pages atTop
  simp only [List.forall_mem_append, List.forall_mem_cons, all_nil, and_true, List.forall_mem_map]
  refine ⟨⟨⟨⟨⟨o, fun e => ?_, ?_⟩, ⟨o, fun e => ?_, ?_⟩, ⟨o, fun e => ?_, ?_⟩, ⟨o, fun e => ?_, ?_⟩,
    ⟨o, fun e => ?_, ?_⟩, ⟨o, fun e => ?_, ?_⟩, ⟨o, fun e => ?_, ?_⟩⟩, fun i _ => ⟨o, fun e => ?_, ?_⟩⟩,
    fun j _ => ⟨o, fun e => ?_, ?_⟩⟩, fun j _ => ⟨o, fun e => ?_, ?_⟩⟩
  all_goals first
    | (have g := e.2.2; simp only at g; exact (show False by lin only [g, o]).elim)
    | (have g := e.1; simp only at g; exact (show False by lin only [g, o]).elim)
    | simp only [List.forall_mem_cons, all_nil, and_true]
  all_goals repeat' refine And.intro ?_ ?_
  all_goals lin only [o]

theorem ground_escapes (n m : Nat) : ∀ F ∈ (ground n m : List (Field R)), F.Escapes := by
  intro F hF
  have o := zero_lt_one (R := R)
  rcases List.mem_append.mp hF with h | h
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact flat_escapes 1 0 0 0 o [] t _ _ _ (all_nil.mpr trivial)
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact flat_escapes 1 0 0 0 o [⟨0, 0, 1, 1⟩] t _ _ _
      (List.forall_mem_cons.mpr ⟨le_of_lt o, all_nil.mpr trivial⟩)

theorem disc_escapes (n m : Nat) (S : Nat → Nat → Bool) (j : Nat) :
    ∀ F ∈ (disc n m S j : List (Field R)), F.Escapes := by
  intro F hF
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hF
  have o := zero_lt_one (R := R)
  have a := sq_nonneg (nat j : R)
  have b := sq_nonneg (nat j - 1 : R)
  have hs : 0 < 2 * (nat j * nat j) + (1 : R) := by lin only [a, o]
  have hk : 0 ≤ 2 * (nat j * nat j) - 2 * nat j + (1 : R) := by lin only [a, b]
  exact flat_escapes _ _ _ _ hs [⟨_, _, _, _⟩] t _ _ _
    (List.forall_mem_cons.mpr ⟨mul_nonneg (le_of_lt hs) hk, all_nil.mpr trivial⟩)

theorem window_escapes (m j p : Nat) : (window m j p : Field R).Escapes := by
  have o := zero_lt_one (R := R)
  have M0 := nat_nonneg (R := R) m
  have M2 := mul_nonneg M0 M0
  have M3 := mul_nonneg M0 M2
  have M4 := mul_nonneg M0 M3
  have M5 := mul_nonneg M0 M4
  refine ⟨?_, fun e => ?_, ?_⟩
  · show 0 < 8 * ((nat m + 1) * (nat m + 1)) - (1 : R)
    lin only [M0, M2, o]
  · have g : -(8 * ((nat m + 1) * (nat m + 1)) - (1 : R)) = 0 := e.2.2
    lin only [g, M0, M2, o]
  · unfold window
    simp only [List.forall_mem_cons, all_nil, and_true]
    repeat' refine And.intro ?_ ?_
    all_goals lin only [M0, M2, M3, M4, M5, o]

/-- Every contact is open in its escape direction. Two opposing rods can carry it out. -/
theorem contacts_escape (n m : Nat) (S : Nat → Nat → Bool) :
    ∀ F ∈ (contacts n m S : List (Field R)), F.Escapes := by
  unfold contacts
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨tie_escapes, pages_escape m⟩, ground_escapes n m⟩, fun F hF => ?_⟩, fun F hF => ?_⟩
  · obtain ⟨j, _, hF⟩ := List.mem_bind.mp hF
    exact disc_escapes n m S j F hF
  · obtain ⟨j, _, hF⟩ := List.mem_bind.mp hF
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact window_escapes m j p

/-! ## Every window removes something, and no two remove the same position -/

/-- Two different windows never stop the same position on a wall. -/
theorem windows_apart {N : R} (hN : 0 < N) {n m i j p j' p' : Nat} (hj : j ≤ m) (hp : p < n)
    (hj' : j' ≤ m) (hp' : p' < n) (hi : i ≤ m) (P : Pose R) (d0 : 0 ≤ P.d) (d1 : P.d ≤ N)
    (page : OnPage i P) (wall : OnWall n m N P.x P.y)
    (h : (window m j p : Field R).blocks N P) (h' : (window m j' p' : Field R).blocks N P) :
    j = j' ∧ p = p' := by
  obtain ⟨e, _, _, a, b, _⟩ := window_only hN hj hp hi P d0 d1 page wall h
  obtain ⟨e', _, _, a', b', _⟩ := window_only hN hj' hp' hi P d0 d1 page wall h'
  subst e
  subst e'
  have c := same_column hN (le_of_lt a) (le_of_lt b) a' b'
  have f : p * (m+2) = p' * (m+2) := by
    unfold col at c
    omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) f⟩

/-- Every window is needed. Some position is stopped by this window and by no other contact.
It is the center of the hole. With the common denominator `2` all its numbers are whole. -/
theorem window_needed (n m : Nat) (S : Nat → Nat → Bool) {j p : Nat} (hj : j ≤ m) (hp : p < n)
    (hS : S j p = true) : (window m j p : Field R) ∈ contacts n m S ∧
      ∃ P : Pose R, (window m j p : Field R).blocks 2 P ∧
        ∀ F ∈ contacts n m S, F.blocks 2 P → F = window m j p := by
  refine ⟨List.mem_append_right _ (List.mem_bind.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj),
    List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hp, hS⟩, rfl⟩⟩), ?_⟩
  have o := zero_lt_one (R := R)
  have hN : 0 < (2 : R) := by lin only [o]
  have M0 := nat_nonneg (R := R) m
  have M2 := mul_nonneg M0 M0
  have M3 := mul_nonneg M0 M2
  let P : Pose R := ⟨2 * nat (col m j p) + 1, -(2 * (nat j * nat j)), 1, -(nat j * nat j) - 1,
    nat j - (2 * nat (col m j p) + 1), nat j * nat j⟩
  have tied : P.y + 2 * P.w3 = 0 := by
    show -(2 * (nat j * nat j)) + 2 * (nat j * nat j) = (0 : R)
    ring
  have page : OnPage j P := by
    constructor
    · show 2 * nat (col m j p) + 1 + (nat j - (2 * nat (col m j p) + 1)) = nat j * (1 : R)
      ring
    · show -(2 * (nat j * nat j)) - (-(nat j * nat j) - 1) = (1 - nat j * nat j) * (1 : R)
      ring
  have hy : P.y = height (top m) 2 (col m j p) P.x := by
    rw [step_height hj]
    show -(2 * (nat j * nat j)) = -(nat j * nat j * 2) -
      nat j * (2 * (2 * nat (col m j p) + 1) - (2 * nat (col m j p) + 1) * (2 : R))
    ring
  have x0 : nat (col m j p) * 2 ≤ P.x := by
    show nat (col m j p) * 2 ≤ 2 * nat (col m j p) + (1 : R)
    lin only [o]
  have x1 : P.x ≤ (nat (col m j p) + 1) * 2 := by
    show 2 * nat (col m j p) + 1 ≤ (nat (col m j p) + 1) * (2 : R)
    lin only [o]
  have hole : Hole m j p 2 P := by
    refine ⟨x0, x1, hy, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [P]
    all_goals lin only [M0, M2, M3, o]
  have wall : OnWall n m 2 P.x P.y :=
    Or.inl ⟨col m j p, Nat.le_of_lt (col_lt hj hp), x0, x1, Or.inr (Or.inl hy)⟩
  have b := hole_blocks m j p P page hole
  refine ⟨P, b, fun F hF k => ?_⟩
  have d0 : 0 ≤ P.d := le_of_lt o
  have d1 : P.d ≤ 2 := by show (1 : R) ≤ 2; lin only [o]
  have inp : InPage n m S j 2 P.x P.y := by
    have hb := height_bounds (top_bounds (R := R) m) x0 x1
    exact ⟨by lin only [hy, hb.1, hN], _, Nat.le_of_lt (col_lt hj hp), x0, x1, Or.inl (by lin only [hy])⟩
  unfold contacts at hF
  rcases List.mem_append.mp hF with hF | hF
  · rcases List.mem_append.mp hF with hF | hF
    · rcases List.mem_append.mp hF with hF | hF
      · rcases List.mem_append.mp hF with hF | hF
        · exact ((tie_free 2 P).mpr tied F hF k).elim
        · exact ((pages_free 2 m P).mpr ⟨d0, d1, j, hj, page⟩ F hF k).elim
      · exact ((ground_free hN n m P).mpr ⟨wall_in_plan hN n m wall, fun _ => wall⟩ F hF k).elim
    · exact ((discs_free hN n m S P j hj tied d0 page).mpr (fun _ => inp) F hF k).elim
  · obtain ⟨j', hj', hF⟩ := List.mem_bind.mp hF
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hF
    obtain ⟨e, e'⟩ := windows_apart hN hj hp (Nat.le_of_lt_succ (List.mem_range.mp hj'))
      (List.mem_range.mp (List.mem_filter.mp hp').1) hj P d0 d1 page wall b k
    rw [e, e']

/-! ## The number of contacts -/

theorem bind_length {α β : Type} (f : α → List β) (b : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length ≤ b) → (l.bind f).length ≤ l.length * b
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (List.mem_cons_self a l)
    have h2 := bind_length f b l fun c hc => h c (List.mem_cons_of_mem a hc)
    rw [List.bind_cons, List.length_append, List.length_cons, Nat.add_mul]
    omega

theorem outside_length (K : Nat) (T : Nat → R) (bot : R) (op : Nat → Bool) :
    (outside K T bot op).length ≤ 2 * K + 7 := by
  have a := List.length_filter_le (fun c => !op c) (List.range (K+1))
  have b := List.length_filter_le (fun c => !op c && !op (c+1)) (List.range K)
  rw [List.length_range] at a b
  simp only [outside, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

theorem floors_length (K : Nat) (T : Nat → R) (bot : R) (room : Nat → Bool) :
    (floors K T bot room).length ≤ 4 * K + 2 := by
  have a := List.length_filter_le room (List.range (K+1))
  have b := List.length_filter_le (fun c => room c && room (c+1)) (List.range K)
  rw [List.length_range] at a b
  simp only [floors, List.length_append, List.length_map, List.length_range]
  omega

/-- The number of contacts grows at most like the number of rooms times the square of the
number of pages. -/
theorem few_contacts (n m : Nat) (S : Nat → Nat → Bool) :
    (contacts n m S : List (Field R)).length ≤
      3 * m + 20 + 6 * (n * (m+2)) + (m+1) * (2 * (n * (m+2)) + 7) + (m+1) * n := by
  have a := outside_length (n * (m+2)) (top m : Nat → R) (bottom m) (isRoom m)
  have b := floors_length (n * (m+2)) (top m : Nat → R) (bottom m) (isRoom m)
  have c := bind_length (disc n m S : Nat → List (Field R)) (2 * (n * (m+2)) + 7) (List.range (m+1))
    fun j _ => by
      unfold disc
      rw [List.length_map]
      exact outside_length _ _ _ _
  have d := bind_length (fun j => ((List.range n).filter (S j)).map (window (R := R) m j)) n
    (List.range (m+1)) fun j _ => by
      have e := List.length_filter_le (S j) (List.range n)
      rw [List.length_range] at e
      rwa [List.length_map]
  rw [List.length_range] at c d
  simp only [contacts, tie, pages, ground, List.length_append, List.length_map, List.length_cons,
    List.length_nil, List.length_range]
  omega

/-! ## Whole numbers are an example -/

instance : Num Int where
  zero := 0
  one := 1
  add_assoc' := Int.add_assoc
  add_comm' := Int.add_comm
  add_zero' := Int.add_zero
  add_neg' := Int.add_right_neg
  sub_eq' := fun _ _ => Int.sub_eq_add_neg
  mul_assoc' := Int.mul_assoc
  mul_comm' := Int.mul_comm
  mul_one' := Int.mul_one
  mul_add' := Int.mul_add
  le_total' := Int.le_total
  le_trans' := fun _ _ _ => Int.le_trans
  le_antisymm' := fun _ _ => Int.le_antisymm
  add_le' := fun _ _ c h => Int.add_le_add_right h c
  mul_pos' := fun _ _ h g => Int.not_le.mpr (Int.mul_pos (Int.not_le.mp h) (Int.not_le.mp g))
  zero_ne_one' := by decide

/-- Three rooms with the pages "hall alone", AB, BC and AC need 182 contacts. -/
example : (contacts (R := Int) 3 3 fun j p => j != 0 && (p != (j+1) % 3)).length = 182 := by rfl

#print axioms free_iff
#print axioms few_contacts
#print axioms window_only
#print axioms window_needed
#print axioms windows_apart
#print axioms contacts_escape

end OneBody
