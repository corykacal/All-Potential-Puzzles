-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Lean

/-!
# The map of a puzzle is exact

A puzzle is a set of solid parts. The parts can move continuously, many at once and in any
direction. This file proves when a finite map answers the question "can this position be reached from
that one?" without any sampling and without missing a narrow gap.

The map. For every pair of parts (or of pieces of parts) the legal positions are cut into finitely
many closed convex cells. A label picks one cell for every pair. Its room is the set of positions
that lie in all the picked cells. The legal space is the union of the rooms.

What is proved:

* `chain_of_time` and `chain_of_motion`: if finitely many closed rooms cover the legal space, every
  continuous legal motion gives a chain of rooms in which neighbours share a legal position. The first
  form needs only a time that cannot be split into two closed parts. `unit_unsplit` proves that the
  real interval from 0 to 1 is such a time.
* `joined_iff_chain`: if the rooms are also convex, a legal motion exists exactly when a chain exists.
  The motion follows one straight segment in each room.
* `single_flips`: if two rooms share a position, changing one pair at a time leads from one label to
  the other, and all rooms on the way hold that position.
* `search_exact`: a search that changes one pair at a time finds exactly the positions that can be
  reached. `search_finishes`: the search stops.
* `outer_blocks`, `inner_solves` and `sandwich`: if the map is only known to contain the legal space,
  a finished list of rooms without the goal still proves that the goal cannot be reached. If the map is
  only known to lie inside the legal space, a chain in it is still a real motion.
* `trust_region` and `trust_blocks`: the outer map may even be known only for small tilts. If every
  room that the search finds keeps the tilt strictly below the limit, no real motion ever reaches the
  limit.
* `union_apart`, `brick_apart` and `solids_apart`: two solids made of closed pieces overlap exactly
  when two of their pieces do. Two boxes are apart exactly when on some axis one ends before the other
  begins. `solids_outer`, `solids_inner` and `plane_apart` are the matching tools for pieces of any
  shape that may also tilt.
* `legal_iff_map`: for parts made of boxes that slide, the legal space is exactly the union of the
  rooms of finitely many systems of difference constraints.
* `box_puzzle_decided`: for such puzzles with whole sizes, a program that is written in this file
  answers exactly whether a continuous motion leads from the start to the goal.
* `joined_more`, `joined_same`, `critical_gap` and `box_critical_gap`: when the gap grows, ways only
  open. This happens at finitely many gaps, and each of them comes from a cycle of constraints
  (`steps_are_cycles`). So there is an exact smallest gap. `worn_down` says when moving the faces of
  the boxes is the same as wearing down the whole part.
* `Real`: the real numbers are constructed here from whole numbers, with products and least upper
  bounds. So none of this is about an empty case. `narrow_stays` and `square_trades` are two small
  puzzles that the program decides inside Lean.

How the proof works. A continuous path lies in a closed room during a closed set of times. Take all
rooms that a chain from the start can reach, and all other rooms. If the path met both kinds, the
interval would be covered by two closed sets, so they would have a common time, and at that time a
room of one kind and a room of the other kind share a position. That contradicts the choice. The
trust region uses one more closed set: the times at which the tilt is at least the limit.

A system of difference constraints is solved by removing one coordinate after the other. Two
constraints that meet at the removed coordinate are added. What remains in the end are numbers, one
for each cycle that appeared, and the system has a solution exactly when all of them pass.

A warning for programs. A flip of one pair has to be tested on the common part of the two rooms. Two
rooms can both be nonempty and differ in one pair without touching each other.

What is not covered. Cells for tilted or turned parts have to be supplied from outside, with a reason
why they contain the legal space or lie in it. Only positions in one system of coordinates are
treated, so large turns need several maps that are glued. The program for boxes is correct but slow.
It is a reference, not a tool for large puzzles. The goal is a system of difference constraints, and
"out of the box" has to be stated as such a system.

Earlier work. That the free positions form finitely many cells and that motion is a walk in the graph
of cells goes back to Schwartz and Sharir, "On the piano movers' problem II" (1983),
https://www.math.tau.ac.il/~michas/ss2.pdf. The nearest formal proof that was found is Bertot and
Portet, "Formally Verifying a Vertical Cell Decomposition Algorithm" (2025),
https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2025.24. It treats a point among
segments in the plane and proves that the cells are safe. It names the covering of the space as not
yet proved. Here the covering and both directions for motions are proved.

The ordered ring `Num` with its tactics `ring` and `lin` is copied from `OneBodyLoops.lean`. The form
of the statement about continuous motion follows `GridMotion.lean`, and `greatest` is copied from it.
Core Lean 4.12.0, no Mathlib. Check with: lean proofs/PartsMap.lean
-/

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

/-! ## Cells given by linear inequalities -/

section
variable {R : Type} [Fld R] {K : Type}

/-- The sum of `c * x k` over a list of pairs `(k, c)`. -/
def weigh : List (K × R) → (K → R) → R
  | [], _ => 0
  | (k, c) :: l, x => c * x k + weigh l x

/-- A linear inequality: the weighted sum of some coordinates is at most `bound`. Seen in space this
is a half-space. -/
structure Half (K R : Type) where
  weights : List (K × R)
  bound : R

def Half.Holds (h : Half K R) (x : K → R) : Prop := weigh h.weights x ≤ h.bound

/-- A convex piece or cell given by finitely many half-spaces. -/
def Poly (hs : List (Half K R)) (x : K → R) : Prop := ∀ h, h ∈ hs → h.Holds x

theorem continuous_weigh : ∀ l : List (K × R), ContinuousSize (weigh l)
  | [] => fun _ e he => ⟨1, one_pos, fun _ _ => .refl he _⟩
  | (k, c) :: l => fun x e he => by
    obtain ⟨d, hd, g⟩ := scale_near c (half_pos he)
    obtain ⟨d', hd', g'⟩ := continuous_weigh l x (half e) (half_pos he)
    obtain ⟨m, hm, a, b⟩ := both_pos hd hd'
    have h2 := two_half e
    refine ⟨m, hm, fun y n => ?_⟩
    obtain ⟨u, v⟩ := g _ _ ((n k).mono a)
    obtain ⟨u', v'⟩ := g' y (n.mono b)
    exact ⟨by show c * x k + weigh l x < c * y k + weigh l y + e; lin,
      by show c * y k + weigh l y < c * x k + weigh l x + e; lin⟩

theorem weigh_mix (a b : R) (x y : K → R) : ∀ l : List (K × R),
    weigh l (fun k => a * x k + b * y k) = a * weigh l x + b * weigh l y
  | [] => by show (0 : R) = a * 0 + b * 0; ring
  | (k, c) :: l => by
    show c * (a * x k + b * y k) + weigh l (fun k => a * x k + b * y k) =
      a * (c * x k + weigh l x) + b * (c * y k + weigh l y)
    rw [weigh_mix a b x y l]
    ring

theorem closed_below {s : (K → R) → R} (cont : ContinuousSize s) (W : R) :
    Closed fun x => s x ≤ W := fun x h => by
  have h := not_le h
  obtain ⟨d, hd, g⟩ := cont x (s x - W) (pos_sub h)
  refine ⟨d, hd, fun y c k => ?_⟩
  have := (g y c).1
  lin

theorem Closed.of_list {I : Type} {C : I → (K → R) → Prop} (l : List I)
    (h : ∀ i, i ∈ l → Closed (C i)) : Closed fun x => ∀ i, i ∈ l → C i x := fun x n => by
  obtain ⟨i, hi⟩ := Classical.not_forall.1 n
  obtain ⟨m, hi⟩ := Classical.not_forall.1 hi
  obtain ⟨e, he, g⟩ := h i m x hi
  exact ⟨e, he, fun y c k => g y c (k i m)⟩

/-- **Every cell given by finitely many linear inequalities is closed and convex.** -/
theorem poly_closed (hs : List (Half K R)) : Closed (Poly hs) :=
  .of_list hs fun h _ => closed_below (continuous_weigh h.weights) h.bound

theorem poly_convex (hs : List (Half K R)) : Convex (Poly hs) := by
  intro x y hx hy a b ha hb e h m
  show weigh h.weights _ ≤ h.bound
  rw [weigh_mix]
  have u := mul_le_left ha (hx h m)
  have v := mul_le_left hb (hy h m)
  have w := mulEQ e h.bound
  lin

/-! ## Solids

A part is a union of finitely many closed pieces in space. Two parts may touch but not overlap:
the interiors of the two whole unions have no common point. -/

/-- The union of some pieces. -/
def Union {I : Type} (piece : I → (K → R) → Prop) (l : List I) (z : K → R) : Prop :=
  ∃ i, i ∈ l ∧ piece i z

/-- The interiors of two solids have no common point. Faces may touch. -/
def Apart (B C : (K → R) → Prop) : Prop := ¬ ∃ z, Interior B z ∧ Interior C z

/-- A point close to `x` has room around it that is also close to `x`. -/
theorem Close.room [Listed K] {e : R} {x y : K → R} (h : Close e x y) :
    ∃ d : R, 0 < d ∧ ∀ z, Close d y z → Close e x z := by
  obtain ⟨d, hd, g⟩ := all_small (Q := fun k d => ∀ z : R, Near d (y k) z → Near e (x k) z)
    (Listed.all : List K) (fun _ _ _ q de z n => q z (n.mono de)) fun k _ => by
      obtain ⟨u, v⟩ := h k
      obtain ⟨d, hd, a, b⟩ := both_pos (a := y k + e - x k) (b := x k + e - y k) (by lin) (by lin)
      exact ⟨d, hd, fun z ⟨p, q⟩ => ⟨by lin, by lin⟩⟩
  exact ⟨d, hd, fun z n k => g k (Listed.mem k) (z k) (n k)⟩

/-- If finitely many closed pieces fill a neighbourhood together, one of them fills a smaller
neighbourhood inside it. -/
theorem one_is_thick [Listed K] {I : Type} {piece : I → (K → R) → Prop} : ∀ (l : List I),
    (∀ i, i ∈ l → Closed (piece i)) → ∀ (x : K → R) (e : R), 0 < e →
    (∀ y, Close e x y → Union piece l y) →
    ∃ i, i ∈ l ∧ ∃ (y : K → R) (d : R), 0 < d ∧ ∀ z, Close d y z → Close e x z ∧ piece i z
  | [], _, x, e, he, fill => let ⟨_, m, _⟩ := fill x (.refl he x); nomatch m
  | i :: l, closed, x, e, he, fill => by
    by_cases c : ∀ y, Close e x y → piece i y
    · exact ⟨i, List.mem_cons_self _ _, x, e, he, fun z n => ⟨n, c z n⟩⟩
    · obtain ⟨y, c⟩ := Classical.not_forall.1 c
      obtain ⟨n, c⟩ := Classical.not_forall.1 c
      obtain ⟨d, hd, g⟩ := closed i (List.mem_cons_self _ _) y c
      obtain ⟨d', hd', g'⟩ := n.room
      obtain ⟨m, hm, a, b⟩ := both_pos hd hd'
      obtain ⟨j, hj, z, r, hr, h⟩ := one_is_thick l (fun j k => closed j (List.mem_cons_of_mem _ k))
        y m hm fun z k => by
          obtain ⟨j, hj, p⟩ := fill z (g' z (k.mono b))
          exact (List.mem_cons.1 hj).elim (fun q => absurd (q ▸ p) (g z (k.mono a))) fun hj => ⟨j, hj, p⟩
      exact ⟨j, List.mem_cons_of_mem _ hj, z, r, hr, fun w k => ⟨g' w ((h w k).1.mono b), (h w k).2⟩⟩

/-- **Two parts overlap exactly when two of their pieces do.** The interior of a union can be larger
than the union of the interiors, for example where two pieces share a face. This makes no difference
here. Pieces only have to be closed, so this holds for pieces given by half-spaces. -/
theorem union_apart [Listed K] {I J : Type} {piece : I → (K → R) → Prop} {piece' : J → (K → R) → Prop}
    {l : List I} {m : List J} (closed : ∀ i, i ∈ l → Closed (piece i))
    (closed' : ∀ j, j ∈ m → Closed (piece' j)) :
    Apart (Union piece l) (Union piece' m) ↔
      ∀ i, i ∈ l → ∀ j, j ∈ m → Apart (piece i) (piece' j) := by
  constructor
  · exact fun h i hi j hj ⟨z, a, b⟩ =>
      h ⟨z, a.mono fun x p => ⟨i, hi, p⟩, b.mono fun x p => ⟨j, hj, p⟩⟩
  · rintro h ⟨z, a, b⟩
    obtain ⟨d, hd, g⟩ := a
    obtain ⟨d', hd', g'⟩ := b
    obtain ⟨e, he, p, q⟩ := both_pos hd hd'
    obtain ⟨i, hi, y, r, hr, k⟩ := one_is_thick l closed z e he fun x n => g x (n.mono p)
    obtain ⟨j, hj, w, s, hs, k'⟩ := one_is_thick m closed' y r hr
      fun x n => g' x ((k x n).1.mono q)
    exact h i hi j hj ⟨w, ⟨s, hs, fun x n => (k x (k' x n).1).2⟩, ⟨s, hs, fun x n => (k' x n).2⟩⟩

/-- A box with faces parallel to the axes. -/
def Brick (lo hi : K → R) (z : K → R) : Prop := ∀ a, lo a ≤ z a ∧ z a ≤ hi a

theorem brick_inside {lo hi z : K → R} (h : Interior (Brick lo hi) z) (a : K) :
    lo a < z a ∧ z a < hi a := by
  obtain ⟨e, he, g⟩ := h
  have h2 := two_half e
  have hp := half_pos he
  have u := (g (fun k => z k + half e) fun k => ⟨by lin, by lin⟩ : Brick lo hi _) a
  have v := (g (fun k => z k - half e) fun k => ⟨by lin, by lin⟩ : Brick lo hi _) a
  obtain ⟨_, u⟩ := u
  obtain ⟨v, _⟩ := v
  exact ⟨by lin, by lin⟩

/-- **Two boxes are apart exactly when on some axis one ends before the other begins.** They may
touch there. Both boxes need a positive size along every axis. -/
theorem brick_apart [Listed K] {lo hi lo' hi' : K → R} (thick : ∀ a, lo a < hi a)
    (thick' : ∀ a, lo' a < hi' a) :
    Apart (Brick lo hi) (Brick lo' hi') ↔ ∃ a, hi a ≤ lo' a ∨ hi' a ≤ lo a := by
  constructor
  · intro h
    refine Classical.byContradiction fun no => h ?_
    have mid : ∀ a, ∃ z d : R, 0 < d ∧ ∀ w, Near d z w →
        (lo a ≤ w ∧ w ≤ hi a) ∧ lo' a ≤ w ∧ w ≤ hi' a := by
      intro a
      have p : lo' a < hi a := not_le fun c => no ⟨a, .inl c⟩
      have q : lo a < hi' a := not_le fun c => no ⟨a, .inr c⟩
      have t := thick a
      have t' := thick' a
      obtain ⟨l, l1, l2, hl⟩ : ∃ l, lo a ≤ l ∧ lo' a ≤ l ∧ (l < hi a ∧ l < hi' a) :=
        (le_total (lo a) (lo' a)).elim (fun c => ⟨lo' a, c, le_refl _, p, t'⟩)
          fun c => ⟨lo a, le_refl _, c, t, q⟩
      obtain ⟨d, hd, d1, d2⟩ := both_pos (pos_sub hl.1) (pos_sub hl.2)
      have h2 := two_half d
      have hp := half_pos hd
      exact ⟨l + half d, half d, hp, fun w ⟨u, v⟩ => ⟨⟨by lin, by lin⟩, by lin, by lin⟩⟩
    let z : K → R := fun a => Classical.choose (mid a)
    have hz : ∀ a, ∃ d : R, 0 < d ∧ ∀ w, Near d (z a) w →
        (lo a ≤ w ∧ w ≤ hi a) ∧ lo' a ≤ w ∧ w ≤ hi' a := fun a => Classical.choose_spec (mid a)
    obtain ⟨d, hd, g⟩ := all_small (Q := fun a d => ∀ w, Near d (z a) w →
        (lo a ≤ w ∧ w ≤ hi a) ∧ lo' a ≤ w ∧ w ≤ hi' a) (Listed.all : List K)
      (fun _ _ _ q de w n => q w (n.mono de)) fun a _ => hz a
    exact ⟨z, ⟨d, hd, fun y n a => (g a (Listed.mem a) _ (n a)).1⟩,
      ⟨d, hd, fun y n a => (g a (Listed.mem a) _ (n a)).2⟩⟩
  · rintro ⟨a, h⟩ ⟨z, u, v⟩
    obtain ⟨u1, u2⟩ := brick_inside u a
    obtain ⟨v1, v2⟩ := brick_inside v a
    rcases h with h | h <;> lin

theorem closed_coord (a : K) (c : R) : Closed (fun z : K → R => c ≤ z a) := fun z h => by
  have h := not_le h
  exact ⟨c - z a, pos_sub h, fun y n k => by
    obtain ⟨_, v⟩ := n a
    lin⟩

theorem closed_coord' (a : K) (c : R) : Closed (fun z : K → R => z a ≤ c) := fun z h => by
  have h := not_le h
  exact ⟨z a - c, pos_sub h, fun y n k => by
    obtain ⟨v, _⟩ := n a
    lin⟩

theorem brick_closed (lo hi : K → R) : Closed (Brick lo hi) :=
  .all fun a => (closed_coord a (lo a)).and (closed_coord' a (hi a))

/-- **The legal positions of solid parts, piece by piece.** The parts may slide, turn or even bend:
`piece x i` is the piece `i` in the position `x`, any closed set. The parts in the position `x` are
pairwise apart exactly when every two pieces of different parts are. -/
theorem solids_apart [Listed K] {P I X : Type} (pieces : P → List I) (piece : X → I → (K → R) → Prop)
    (closed : ∀ x i, Closed (piece x i)) (x : X) :
    (∀ p q, p ≠ q → Apart (Union (piece x) (pieces p)) (Union (piece x) (pieces q))) ↔
      ∀ p q, p ≠ q → ∀ i, i ∈ pieces p → ∀ j, j ∈ pieces q → Apart (piece x i) (piece x j) :=
  ⟨fun h p q n => (union_apart (fun i _ => closed x i) fun j _ => closed x j).1 (h p q n),
    fun h p q n => (union_apart (fun i _ => closed x i) fun j _ => closed x j).2 (h p q n)⟩

/-! ## Whole numbers inside the real line -/

/-- The whole number `n` on the line. -/
def num : Int → R
  | .ofNat n => nat n
  | .negSucc n => -nat (n + 1)

theorem num_split (m n : Nat) : ∀ a : Int, a = m - n → (num a : R) = nat m - nat n
  | .ofNat k, h => by
    have h : ((k : Nat) : Int) = m - n := h
    have : m = k + n := by omega
    show (nat k : R) = _
    rw [this, nat_add]
    ring
  | .negSucc k, h => by
    have h : -((k + 1 : Nat) : Int) = m - n := h
    have : n = m + (k + 1) := by omega
    show -(nat (k + 1) : R) = _
    rw [this, nat_add m (k + 1)]
    lin

theorem split_int : ∀ a : Int, ∃ m n : Nat, a = m - n
  | .ofNat k => ⟨k, 0, by show (k : Int) = k - (0 : Nat); omega⟩
  | .negSucc k => ⟨0, k + 1, by show -((k + 1 : Nat) : Int) = (0 : Nat) - ((k + 1 : Nat) : Int); omega⟩

theorem num_zero : (num 0 : R) = 0 := rfl

theorem num_add (a b : Int) : (num (a + b) : R) = num a + num b := by
  obtain ⟨m, n, h⟩ := split_int a
  obtain ⟨p, q, g⟩ := split_int b
  rw [num_split (m + p) (n + q) (a + b) (by omega), num_split m n a h, num_split p q b g, nat_add,
    nat_add]
  ring

theorem num_neg (a : Int) : (num (-a) : R) = -num a := by
  have h := num_add (R := R) a (-a)
  rw [Int.add_right_neg, num_zero] at h
  lin

theorem num_sub (a b : Int) : (num (a - b) : R) = num a - num b := by
  rw [Int.sub_eq_add_neg, num_add, num_neg]
  ring

theorem num_nonneg {a : Int} (h : 0 ≤ a) : (0 : R) ≤ num a := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact nat_nonneg n

theorem num_pos {a : Int} (h : 0 < a) : (0 : R) < num a := by
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a - 1)
  obtain rfl : a = (n + 1 : Nat) := by omega
  exact nat_pos n

theorem num_le {a b : Int} : (num a : R) ≤ num b ↔ a ≤ b := by
  constructor
  · intro h
    refine Int.not_lt.1 fun c => ?_
    have := num_pos (R := R) (by omega : 0 < a - b)
    rw [num_sub] at this
    lin
  · intro h
    have := num_nonneg (R := R) (by omega : 0 ≤ b - a)
    rw [num_sub] at this
    lin

theorem num_lt {a b : Int} : (num a : R) < num b ↔ a < b :=
  ⟨fun h => Int.not_le.1 fun c => h (num_le.2 c), fun h c => Int.not_le.2 h (num_le.1 c)⟩

end

/-! ## Difference constraints

For boxes that slide, every cell is a list of inequalities of one kind: one coordinate is at most
another coordinate plus a whole number. One side may be the fixed frame, which stays at zero. The
gap `e` enters with a whole factor, the slack, because every face gives way by a multiple of `e`. -/

/-- `front ≤ back + gap + slack * e`. Here `none` is the fixed frame at zero. -/
structure Diff (K : Type) where
  front : Option K
  back : Option K
  gap : Int
  slack : Nat
deriving DecidableEq

/-- The place of a coordinate or of the frame. -/
def spot {R K : Type} [Fld R] (t : K → R) : Option K → R
  | none => 0
  | some k => t k

section
variable {R : Type} [Fld R] {K : Type}

def Diff.Holds (e : R) (t : K → R) (d : Diff K) : Prop :=
  spot t d.front ≤ spot t d.back + num d.gap + nat d.slack * e

/-- All inequalities of a list hold. -/
def Meets (e : R) (c : List (Diff K)) (t : K → R) : Prop := ∀ d, d ∈ c → d.Holds e t

theorem spot_mix (a b : R) (x y : K → R) : ∀ k : Option K,
    spot (fun k => a * x k + b * y k) k = a * spot x k + b * spot y k
  | none => by show (0 : R) = a * 0 + b * 0; ring
  | some k => rfl

theorem closed_diff (e : R) (d : Diff K) : Closed fun t : K → R => d.Holds e t := fun t h => by
  have h := not_le h
  have p := pos_sub h
  have hp := half_pos p
  have h2 := two_half (spot t d.front - (spot t d.back + num d.gap + nat d.slack * e))
  refine ⟨_, hp, fun y n k => ?_⟩
  have near : ∀ k : Option K, Near (half (spot t d.front -
      (spot t d.back + num d.gap + nat d.slack * e))) (spot t k) (spot y k) := fun k =>
    match k with
    | none => .refl hp _
    | some k => n k
  obtain ⟨u, _⟩ := near d.front
  obtain ⟨_, v⟩ := near d.back
  have k : spot y d.front ≤ spot y d.back + num d.gap + nat d.slack * e := k
  lin

theorem convex_diff (e : R) (d : Diff K) : Convex fun t : K → R => d.Holds e t := by
  intro x y hx hy a b ha hb s
  show spot _ d.front ≤ spot _ d.back + num d.gap + nat d.slack * e
  rw [spot_mix, spot_mix]
  have u := mul_le_left ha (show spot x d.front ≤ _ from hx)
  have v := mul_le_left hb (show spot y d.front ≤ _ from hy)
  have w := mulEQ s (num d.gap + nat d.slack * e)
  lin

theorem closed_meets (e : R) (c : List (Diff K)) : Closed (Meets e c) :=
  .of_list c fun d _ => closed_diff e d

theorem convex_meets (e : R) (c : List (Diff K)) : Convex (Meets e c) :=
  fun x y hx hy a b ha hb s d m => convex_diff e d x y (hx d m) (hy d m) a b ha hb s

/-- More gap makes every inequality easier. -/
theorem Meets.more {e e' : R} (h : e ≤ e') {c : List (Diff K)} {t : K → R} (m : Meets e c t) :
    Meets e' c t := fun d k => by
  have u : spot t d.front ≤ spot t d.back + num d.gap + nat d.slack * e := m d k
  have v := mul_le_left (nat_nonneg (R := R) d.slack) h
  show spot t d.front ≤ spot t d.back + num d.gap + nat d.slack * e'
  lin

/-! ### Cycles decide whether a system has a solution

A cycle of inequalities returns to the coordinate where it began. Its gaps and slacks add up to an
inequality `0 ≤ gap + slack * e` between numbers. The system has a solution exactly when a finite
list of cycles passes this test. The list comes from removing one coordinate after the other. -/

/-- A walk along the inequalities of `L` adds them up. -/
inductive Path (L : List (Diff K)) : Option K → Option K → Int → Nat → Prop
  | one {d : Diff K} : d ∈ L → Path L d.front d.back d.gap d.slack
  | join {i j k : Option K} {c c' : Int} {m m' : Nat} : Path L i j c m → Path L j k c' m' →
      Path L i k (c + c') (m + m')

variable [DecidableEq K]

/-- Removes the coordinate `v`. Every inequality with `v` behind is joined to every one with `v` in
front. -/
def remove (v : Option K) (L : List (Diff K)) : List (Diff K) :=
  (L.filter fun d => decide (d.front ≠ v) && decide (d.back ≠ v)) ++
    (L.filter fun d => decide (d.front ≠ v) && decide (d.back = v)).bind fun d =>
      (L.filter fun f => decide (f.front = v) && decide (f.back ≠ v)).map fun f =>
        ⟨d.front, f.back, d.gap + f.gap, d.slack + f.slack⟩

/-- The sums of the inequalities that compare `v` with itself. -/
def loops (v : Option K) (L : List (Diff K)) : List (Int × Nat) :=
  (L.filter fun d => decide (d.front = v) && decide (d.back = v)).map fun d => (d.gap, d.slack)

/-- The cycles that appear while the coordinates in the list are removed one after the other. -/
def cycles : List (Option K) → List (Diff K) → List (Int × Nat)
  | [], _ => []
  | v :: vs, L => loops v L ++ cycles vs (remove v L)

theorem mem_remove {v : Option K} {L : List (Diff K)} {d : Diff K} : d ∈ remove v L ↔
    (d ∈ L ∧ d.front ≠ v ∧ d.back ≠ v) ∨ ∃ f, (f ∈ L ∧ f.front ≠ v ∧ f.back = v) ∧
      ∃ g, (g ∈ L ∧ g.front = v ∧ g.back ≠ v) ∧
        (⟨f.front, g.back, f.gap + g.gap, f.slack + g.slack⟩ : Diff K) = d := by
  unfold remove
  simp only [List.mem_append, List.mem_filter, List.mem_bind, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq]

theorem mem_loops {v : Option K} {L : List (Diff K)} {c : Int × Nat} : c ∈ loops v L ↔
    ∃ d, (d ∈ L ∧ d.front = v ∧ d.back = v) ∧ (d.gap, d.slack) = c := by
  unfold loops
  simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]

theorem Path.of_remove {v : Option K} {L : List (Diff K)} {i j : Option K} {c : Int} {m : Nat}
    (h : Path (remove v L) i j c m) : Path L i j c m := by
  induction h with
  | one h =>
    rcases mem_remove.1 h with ⟨h, _⟩ | ⟨f, ⟨hf, _, e⟩, g, ⟨hg, e', _⟩, rfl⟩
    · exact .one h
    · have p := Path.one hf
      rw [e, ← e'] at p
      exact p.join (.one hg)
  | join _ _ h g => exact h.join g

/-- Every number that decides about a system is the sum along a cycle of its inequalities. -/
theorem cycles_are_cycles : ∀ (vs : List (Option K)) (L : List (Diff K)) (c : Int) (m : Nat),
    (c, m) ∈ cycles vs L → ∃ i, Path L i i c m
  | [], _, _, _, h => nomatch h
  | v :: vs, L, c, m, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, ⟨hd, e, e'⟩, q⟩ := mem_loops.1 h
      cases q
      have p := Path.one hd
      rw [e, e'] at p
      exact ⟨v, p⟩
    · obtain ⟨i, p⟩ := cycles_are_cycles vs (remove v L) c m h
      exact ⟨i, p.of_remove⟩

/-- All inequalities hold for the places `s`, where the frame may be anywhere. -/
def Fits (e : R) (L : List (Diff K)) (s : Option K → R) : Prop :=
  ∀ d, d ∈ L → s d.front ≤ s d.back + num d.gap + nat d.slack * e

/-- A cycle passes the test at the gap `e`. -/
def Passes (e : R) (c : Int × Nat) : Prop := 0 ≤ num c.1 + nat c.2 * e

omit [DecidableEq K] in
theorem Fits.path {e : R} {L : List (Diff K)} {s : Option K → R} (h : Fits e L s) {i j : Option K}
    {c : Int} {m : Nat} (p : Path L i j c m) : s i ≤ s j + num c + nat m * e := by
  induction p with
  | one m => exact h _ m
  | join _ _ u v => rw [num_add, nat_add]; lin

/-- Finitely many lower bounds and finitely many upper bounds leave room for a number if every lower
bound is at most every upper bound. -/
theorem between (l u : List R) (h : ∀ a, a ∈ l → ∀ b, b ∈ u → a ≤ b) :
    ∃ x : R, (∀ a, a ∈ l → a ≤ x) ∧ ∀ b, b ∈ u → x ≤ b := by
  induction l with
  | nil =>
    clear h
    induction u with
    | nil => exact ⟨0, (fun _ m => nomatch m), fun _ m => nomatch m⟩
    | cons b u ih =>
      obtain ⟨x, _, h⟩ := ih
      rcases le_total x b with c | c
      · exact ⟨x, (fun _ m => nomatch m), fun a m =>
          (List.mem_cons.1 m).elim (fun e => e ▸ c) (h a)⟩
      · exact ⟨b, (fun _ m => nomatch m), fun a m =>
          (List.mem_cons.1 m).elim (fun e => e ▸ le_refl _) fun m => le_trans c (h a m)⟩
  | cons a l ih =>
    obtain ⟨x, p, q⟩ := ih fun a m => h a (List.mem_cons_of_mem _ m)
    rcases le_total a x with c | c
    · exact ⟨x, fun b m => (List.mem_cons.1 m).elim (fun e => e ▸ c) (p b), q⟩
    · exact ⟨a, fun b m => (List.mem_cons.1 m).elim (fun e => e ▸ le_refl _)
        fun m => le_trans (p b m) c, h a (List.mem_cons_self _ _)⟩

theorem fits_remove (e : R) (v : Option K) (L : List (Diff K)) :
    (∃ s, Fits e L s) ↔ (∀ c, c ∈ loops v L → Passes e c) ∧ ∃ s, Fits e (remove v L) s := by
  constructor
  · rintro ⟨s, h⟩
    refine ⟨fun c m => ?_, s, fun d m => h.path (Path.one m).of_remove⟩
    obtain ⟨d, ⟨hd, p, q⟩, rfl⟩ := mem_loops.1 m
    have := h d hd
    rw [p, q] at this
    show 0 ≤ num d.gap + nat d.slack * e
    lin
  · rintro ⟨h, s, g⟩
    obtain ⟨x, lo, hi⟩ := between
      ((L.filter fun d => decide (d.front ≠ v) && decide (d.back = v)).map fun d =>
        s d.front - num d.gap - nat d.slack * e)
      ((L.filter fun d => decide (d.front = v) && decide (d.back ≠ v)).map fun d =>
        s d.back + num d.gap + nat d.slack * e) (by
      intro a ha b hb
      simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      obtain ⟨d, hd, rfl⟩ := ha
      obtain ⟨f, hf, rfl⟩ := hb
      have := g _ (mem_remove.2 (.inr ⟨d, hd, f, hf, rfl⟩))
      simp only [num_add, nat_add] at this
      lin)
    refine ⟨fun k => if k = v then x else s k, fun d m => ?_⟩
    dsimp only
    by_cases p : d.front = v
    · by_cases q : d.back = v
      · have : Passes e (d.gap, d.slack) := h _ (mem_loops.2 ⟨d, ⟨m, p, q⟩, rfl⟩)
        have : 0 ≤ num d.gap + nat d.slack * e := this
        rw [if_pos p, if_pos q]
        lin
      · rw [if_pos p, if_neg q]
        refine hi _ (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨m, ?_⟩, rfl⟩)
        simp [p, q]
    · by_cases q : d.back = v
      · rw [if_neg p, if_pos q]
        have := lo _ (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨m, by simp [p, q]⟩, rfl⟩)
        lin
      · rw [if_neg p, if_neg q]
        exact g d (mem_remove.2 (.inl ⟨m, p, q⟩))

theorem fits_iff (e : R) : ∀ (vs : List (Option K)) (L : List (Diff K)),
    (∀ d, d ∈ L → d.front ∈ vs ∧ d.back ∈ vs) →
    ((∃ s, Fits e L s) ↔ ∀ c, c ∈ cycles vs L → Passes e c)
  | [], L, h => ⟨(fun _ _ m => nomatch m), fun _ => ⟨fun _ => 0, fun d m => nomatch (h d m).1⟩⟩
  | v :: vs, L, h => by
    have ih := fits_iff e vs (remove v L) fun d m => by
      rcases mem_remove.1 m with ⟨m, p, q⟩ | ⟨f, ⟨hf, p, _⟩, g, ⟨hg, _, q⟩, rfl⟩
      · exact ⟨(List.mem_cons.1 (h d m).1).resolve_left p, (List.mem_cons.1 (h d m).2).resolve_left q⟩
      · exact ⟨(List.mem_cons.1 (h f hf).1).resolve_left p, (List.mem_cons.1 (h g hg).2).resolve_left q⟩
    rw [fits_remove e v L, ih]
    exact ⟨fun ⟨a, b⟩ c m => (List.mem_append.1 m).elim (a c) (b c), fun a =>
      ⟨fun c m => a c (List.mem_append.2 (.inl m)), fun c m => a c (List.mem_append.2 (.inr m))⟩⟩

instance [Listed K] : Listed (Option K) where
  all := none :: Listed.all.map some
  mem
    | none => List.mem_cons_self _ _
    | some k => List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, Listed.mem k, rfl⟩)

/-- **A system of difference constraints has a solution exactly when its cycles pass.** -/
theorem meets_iff [Listed K] (e : R) (L : List (Diff K)) :
    (∃ t, Meets e L t) ↔ ∀ c, c ∈ cycles Listed.all L → Passes e c := by
  rw [← fits_iff e Listed.all L fun d _ => ⟨Listed.mem _, Listed.mem _⟩]
  constructor
  · exact fun ⟨t, h⟩ => ⟨spot t, h⟩
  · rintro ⟨s, h⟩
    refine ⟨fun k => s (some k) - s none, fun d m => ?_⟩
    have at' : ∀ k, spot (fun k => s (some k) - s none) k = s k - s none := fun k =>
      match k with
      | none => by show (0 : R) = _; ring
      | some k => rfl
    have := h d m
    show spot _ d.front ≤ spot _ d.back + num d.gap + nat d.slack * e
    rw [at', at']
    lin

/-! ### Whole gaps are decided by whole numbers -/

omit [DecidableEq K] in
theorem nat_num (m : Nat) (E : Int) : (nat m * num E : R) = num (m * E) := by
  induction m with
  | zero =>
    have : ((0 : Nat) : Int) * E = 0 := by omega
    rw [this]
    exact zero_mul _
  | succ m ih =>
    have : ((m + 1 : Nat) : Int) * E = m * E + E := by
      rw [Int.natCast_add, Int.add_mul]
      omega
    rw [this, num_add, ← ih, nat_add]
    show (nat m + nat 1) * num E = _
    rw [show (nat 1 : R) = 1 from rfl]
    ring

/-- The bound of a constraint at the whole gap `E`. -/
def Diff.at (E : Int) (d : Diff K) : Int := d.gap + d.slack * E

/-- Adds a constraint and keeps only the tightest one between the same two coordinates. -/
def put (E : Int) (d : Diff K) : List (Diff K) → List (Diff K)
  | [] => [d]
  | f :: l => if d.front = f.front ∧ d.back = f.back then
      (if d.at E ≤ f.at E then d :: l else f :: l) else f :: put E d l

/-- Keeps only the tightest constraint between any two coordinates. -/
def tidy (E : Int) : List (Diff K) → List (Diff K)
  | [] => []
  | d :: l => put E d (tidy E l)

theorem mem_put {E : Int} {d g : Diff K} : ∀ {l : List (Diff K)}, g ∈ put E d l → g = d ∨ g ∈ l
  | [], h => (List.mem_cons.1 h).imp id id
  | f :: l, h => by
    unfold put at h
    split at h
    · split at h
      · exact (List.mem_cons.1 h).imp id (List.mem_cons_of_mem _)
      · exact .inr h
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (List.mem_cons.2 (.inl h))
      · exact (mem_put h).imp id (List.mem_cons_of_mem _)

theorem mem_tidy {E : Int} {g : Diff K} : ∀ {l : List (Diff K)}, g ∈ tidy E l → g ∈ l
  | [], h => h
  | d :: l, h => (mem_put h).elim (fun e => List.mem_cons.2 (.inl e))
      fun h => List.mem_cons_of_mem _ (mem_tidy h)

omit [DecidableEq K] in
theorem fits_cons {e : R} {d : Diff K} {l : List (Diff K)} {s : Option K → R} :
    Fits e (d :: l) s ↔ (s d.front ≤ s d.back + num d.gap + nat d.slack * e) ∧ Fits e l s :=
  ⟨fun h => ⟨h d (List.mem_cons_self _ _), fun f m => h f (List.mem_cons_of_mem _ m)⟩,
    fun ⟨h, g⟩ f m => (List.mem_cons.1 m).elim (fun e => e ▸ h) (g f)⟩

omit [DecidableEq K] in
theorem at_num (E : Int) (d : Diff K) : (num d.gap + nat d.slack * num E : R) = num (d.at E) := by
  rw [nat_num, ← num_add]
  rfl

theorem fits_put {E : Int} {d : Diff K} {s : Option K → R} : ∀ {l : List (Diff K)},
    Fits (num E) (put E d l) s ↔ Fits (num E) (d :: l) s
  | [] => Iff.rfl
  | f :: l => by
    have hd := at_num (R := R) E d
    have hf := at_num (R := R) E f
    unfold put
    split
    · rename_i same
      obtain ⟨p, q⟩ := same
      split
      · rename_i c
        have c := (num_le (R := R)).2 c
        rw [fits_cons, fits_cons, fits_cons]
        exact ⟨fun ⟨u, v⟩ => ⟨u, by rw [← p, ← q]; lin, v⟩, fun ⟨u, _, v⟩ => ⟨u, v⟩⟩
      · rename_i c
        have c := (num_le (R := R)).2 (Int.le_of_lt (Int.not_le.1 c))
        rw [fits_cons, fits_cons, fits_cons]
        exact ⟨fun ⟨u, v⟩ => ⟨by rw [p, q]; lin, u, v⟩, fun ⟨_, u, v⟩ => ⟨u, v⟩⟩
    · rw [fits_cons, fits_put, fits_cons, fits_cons, fits_cons]
      exact ⟨fun ⟨u, v, w⟩ => ⟨v, u, w⟩, fun ⟨u, v, w⟩ => ⟨v, u, w⟩⟩

theorem fits_tidy {E : Int} {s : Option K → R} : ∀ {l : List (Diff K)},
    Fits (num E) (tidy E l) s ↔ Fits (num E) l s
  | [] => Iff.rfl
  | d :: l => by
    show Fits (num E) (put E d (tidy E l)) s ↔ _
    rw [fits_put, fits_cons, fits_cons, fits_tidy]

/-- Removes the coordinates one after the other and tests every cycle that appears. -/
def passes (E : Int) : List (Option K) → List (Diff K) → Bool
  | [], _ => true
  | v :: vs, L => ((loops v L).all fun c => decide (0 ≤ c.1 + c.2 * E)) &&
      passes E vs (tidy E (remove v L))

theorem passes_iff (E : Int) : ∀ (vs : List (Option K)) (L : List (Diff K)),
    (∀ d, d ∈ L → d.front ∈ vs ∧ d.back ∈ vs) →
    (passes E vs L = true ↔ ∃ s : Option K → R, Fits (num E) L s)
  | [], L, h => ⟨fun _ => ⟨fun _ => 0, fun d m => nomatch (h d m).1⟩, fun _ => rfl⟩
  | v :: vs, L, h => by
    have ih := passes_iff E vs (tidy E (remove v L)) fun d m => by
      rcases mem_remove.1 (mem_tidy m) with ⟨m, p, q⟩ | ⟨f, ⟨hf, p, _⟩, g, ⟨hg, _, q⟩, rfl⟩
      · exact ⟨(List.mem_cons.1 (h d m).1).resolve_left p, (List.mem_cons.1 (h d m).2).resolve_left q⟩
      · exact ⟨(List.mem_cons.1 (h f hf).1).resolve_left p, (List.mem_cons.1 (h g hg).2).resolve_left q⟩
    unfold passes
    rw [fits_remove (num E) v L, Bool.and_eq_true, List.all_eq_true, ih]
    refine and_congr (forall_congr' fun c => forall_congr' fun _ => ?_) (exists_congr fun s => fits_tidy)
    rw [decide_eq_true_eq]
    show _ ↔ (0 : R) ≤ num c.1 + nat c.2 * num E
    rw [nat_num, ← num_add, ← num_zero, num_le]

/-- Does the system have a solution at the whole gap `E`? -/
def solvable [Listed K] (E : Int) (L : List (Diff K)) : Bool := passes E Listed.all (tidy E L)

theorem solvable_iff [Listed K] (E : Int) (L : List (Diff K)) :
    solvable E L = true ↔ ∃ t : K → R, Meets (num E) L t := by
  rw [meets_iff, ← fits_iff (num E) Listed.all L fun d _ => ⟨Listed.mem _, Listed.mem _⟩]
  unfold solvable
  rw [passes_iff (R := R) E _ _ fun d _ => ⟨Listed.mem _, Listed.mem _⟩]
  exact exists_congr fun s => fits_tidy

end

/-! ## Maps made of difference constraints

Such a map is a list of demands. A demand is a list of cells, and a cell is a list of difference
constraints. In a legal position every demand has a cell whose constraints all hold. The demands play
the part of the pairs of parts. -/

/-- The numbers below `n`. -/
def below : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (below n).map Fin.succ

theorem mem_below : ∀ {n : Nat} (i : Fin n), i ∈ below n
  | 0, i => i.elim0
  | n + 1, ⟨0, _⟩ => List.mem_cons_self _ _
  | n + 1, ⟨i + 1, h⟩ => List.mem_cons_of_mem _
      (List.mem_map.2 ⟨⟨i, Nat.lt_of_succ_lt_succ h⟩, mem_below _, rfl⟩)

instance (n : Nat) : Listed (Fin n) := ⟨below n, mem_below⟩

instance (P A : Type) [Listed P] [Listed A] : Listed (P × A) where
  all := (Listed.all : List P).bind fun p => (Listed.all : List A).map fun a => (p, a)
  mem | (p, a) => List.mem_bind.2 ⟨p, Listed.mem p, List.mem_map.2 ⟨a, Listed.mem a, rfl⟩⟩

instance {Q C : Type} [Listed Q] [DecidableEq C] : DecidableEq (Q → C) := fun f g =>
  if h : ∀ q, q ∈ (Listed.all : List Q) → f q = g q then
    isTrue (funext fun q => h q (Listed.mem q))
  else isFalse fun e => h fun q _ => e ▸ rfl

section
variable {R : Type} [Fld R] {K : Type}

abbrev Demands (K : Type) := List (List (List (Diff K)))

/-- The cells of the demand number `q`. -/
def cellsOf (D : Demands K) (q : Fin D.length) : List (List (Diff K)) := D.get q

/-- A cell holds the positions that meet all its constraints at the gap `e`. -/
def cellAt (D : Demands K) (e : R) (_ : Fin D.length) (c : List (Diff K)) (t : K → R) : Prop :=
  Meets e c t

/-- The legal positions of the map at the gap `e`. -/
def MapSpace (D : Demands K) (e : R) : (K → R) → Prop := Space (cellsOf D) (cellAt D e)

theorem mapSpace_iff {D : Demands K} {e : R} {t : K → R} :
    MapSpace D e t ↔ ∀ d, d ∈ D → ∃ c, c ∈ d ∧ Meets e c t := by
  constructor
  · intro h d m
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 m
    exact h ⟨n, hn⟩
  · exact fun h q => h _ (List.getElem_mem _ _ _)

/-- All constraints of a label. -/
def wallsOf {D : Demands K} (a : Fin D.length → List (Diff K)) : List (Diff K) :=
  (Listed.all : List (Fin D.length)).bind a

theorem room_iff {D : Demands K} {e : R} {a : Fin D.length → List (Diff K)} {t : K → R} :
    Room (cellAt D e) a t ↔ Meets e (wallsOf a) t :=
  ⟨fun h d m => let ⟨q, _, m⟩ := List.mem_bind.1 m; h q d m,
    fun h q d m => h d (List.mem_bind.2 ⟨q, Listed.mem q, m⟩)⟩

theorem meets_append {e : R} {c c' : List (Diff K)} {t : K → R} :
    Meets e (c ++ c') t ↔ Meets e c t ∧ Meets e c' t :=
  ⟨fun h => ⟨fun d m => h d (List.mem_append.2 (.inl m)), fun d m => h d (List.mem_append.2 (.inr m))⟩,
    fun ⟨h, g⟩ d m => (List.mem_append.1 m).elim (h d) (g d)⟩

/-- Two rooms share a position exactly when their constraints together have a solution. -/
theorem share_iff {D : Demands K} {e : R} {a b : Fin D.length → List (Diff K)} :
    Share (Room (cellAt D e)) a b ↔ ∃ t : K → R, Meets e (wallsOf a ++ wallsOf b) t :=
  exists_congr fun t => by rw [room_iff, room_iff, meets_append]

/-! ### A program that decides -/

variable [DecidableEq K] [Listed K]

/-- Do the rooms of two labels share a position at the whole gap `E`? -/
def touch {D : Demands K} (E : Int) (a b : Fin D.length → List (Diff K)) : Bool :=
  solvable E (wallsOf a ++ wallsOf b)

/-- The number of labels. -/
def count (D : Demands K) : List (Fin D.length) → Nat
  | [] => 1
  | q :: l => count D l * (cellsOf D q).length

theorem length_bind_same {α β : Type} {f : α → List β} {m : Nat} : ∀ {l : List α},
    (∀ a, a ∈ l → (f a).length = m) → (l.bind f).length = l.length * m
  | [], _ => by simp
  | a :: l, h => by
    rw [List.bind_cons, List.length_append, h a (List.mem_cons_self _ _),
      length_bind_same fun b k => h b (List.mem_cons_of_mem _ k), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

omit [DecidableEq K] [Listed K] in
theorem labels_length (D : Demands K) (a : Fin D.length → List (Diff K)) :
    ∀ l, (labels (cellsOf D) a l).length = count D l
  | [] => rfl
  | q :: l => by
    unfold labels count
    rw [length_bind_same fun b _ => List.length_map _ _, labels_length D a l]

/-- All labels that can be reached from `a` at the whole gap `E`. -/
def reach (D : Demands K) (E : Int) (a : Fin D.length → List (Diff K)) :
    List (Fin D.length → List (Diff K)) :=
  search (cellsOf D) Listed.all (touch E) (count D Listed.all) [a]

/-- A whole position meets a constraint at the whole gap `E`. -/
def Diff.ok (E : Int) (t : K → Int) (d : Diff K) : Bool :=
  decide (d.front.elim 0 t ≤ d.back.elim 0 t + d.gap + d.slack * E)

/-- For every demand the first cell that holds the whole position `t`. -/
def labelAt (D : Demands K) (E : Int) (t : K → Int) : Option (Fin D.length → List (Diff K)) :=
  if (Listed.all : List (Fin D.length)).all fun q => (cellsOf D q).any fun c => c.all (Diff.ok E t) then
    some fun q => ((cellsOf D q).find? fun c => c.all (Diff.ok E t)).getD []
  else none

/-- **The whole program.** Starting at the whole position `t`, can a position be reached that meets
all constraints of the goal? -/
def decideGoal (D : Demands K) (E : Int) (t : K → Int) (goal : List (Diff K)) : Bool :=
  match labelAt D E t with
  | none => false
  | some a => (reach D E a).any fun b => solvable E (wallsOf b ++ goal)

omit [DecidableEq K] [Listed K] in
theorem ok_iff {E : Int} {t : K → Int} {d : Diff K} :
    d.ok E t = true ↔ d.Holds (num E : R) fun k => num (t k) := by
  have s : ∀ k : Option K, spot (fun k => (num (t k) : R)) k = num (k.elim 0 t) := fun k =>
    match k with
    | none => num_zero.symm
    | some _ => rfl
  unfold Diff.ok Diff.Holds
  rw [decide_eq_true_eq, s, s, nat_num, ← num_add, ← num_add, num_le]

omit [DecidableEq K] [Listed K] in
theorem all_ok {E : Int} {t : K → Int} {c : List (Diff K)} :
    c.all (Diff.ok E t) = true ↔ Meets (num E : R) c fun k => num (t k) := by
  rw [List.all_eq_true]
  exact forall_congr' fun d => forall_congr' fun _ => ok_iff

omit [DecidableEq K] [Listed K] in
theorem labelAt_spec {D : Demands K} {E : Int} {t : K → Int} :
    match labelAt D E t with
    | none => ¬ MapSpace D (num E : R) fun k => num (t k)
    | some a => Label (cellsOf D) a ∧ Room (cellAt D (num E : R)) a fun k => num (t k) := by
  unfold labelAt
  by_cases h : ((Listed.all : List (Fin D.length)).all fun q =>
      (cellsOf D q).any fun c => c.all (Diff.ok E t)) = true
  · rw [if_pos h]
    have each : ∀ q, ∃ c, ((cellsOf D q).find? fun c => c.all (Diff.ok E t)) = some c := by
      intro q
      obtain ⟨c, m, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 h q (Listed.mem q))
      cases e : (cellsOf D q).find? fun c => c.all (Diff.ok E t) with
      | none => exact absurd k (List.find?_eq_none.1 e c m)
      | some c => exact ⟨c, rfl⟩
    refine ⟨fun q => ?_, fun q => ?_⟩
    · obtain ⟨c, e⟩ := each q
      dsimp only
      rw [e]
      exact List.mem_of_find?_eq_some e
    · obtain ⟨c, e⟩ := each q
      dsimp only
      rw [e]
      have k : c.all (Diff.ok E t) = true := List.find?_some (p := fun c : List (Diff K) => c.all (Diff.ok E t)) e
      exact all_ok.1 k
  · rw [if_neg h]
    intro s
    refine h (List.all_eq_true.2 fun q _ => ?_)
    obtain ⟨c, m, k⟩ := s q
    exact List.any_eq_true.2 ⟨c, m, all_ok.2 k⟩

end

/-- **The program is right.** For every map made of difference constraints, every whole gap, every
whole start and every goal given by difference constraints, the program answers `true` exactly when a
continuous legal motion leads from the start to a position in the goal. -/
theorem decideGoal_iff {R : Type} [RealField R] {K : Type} [DecidableEq K] [Listed K]
    (D : Demands K) (E : Int) (t : K → Int) (goal : List (Diff K)) :
    decideGoal D E t goal = true ↔
      ∃ y : K → R, Meets (num E) goal y ∧ Joined (MapSpace D (num E)) (fun k => num (t k)) y := by
  have spec := labelAt_spec (R := R) (D := D) (E := E) (t := t)
  unfold decideGoal
  cases e : labelAt D E t with
  | none =>
    rw [e] at spec
    exact ⟨(fun h => nomatch h), fun ⟨y, _, h⟩ => absurd h.start spec⟩
  | some a =>
    rw [e] at spec
    obtain ⟨la, ra⟩ := spec
    obtain ⟨col, fin⟩ := search_finishes (cells := cellsOf D) (cell := cellAt D (num E : R))
      (test := touch E) (fun b c => by rw [share_iff]; exact solvable_iff E _) la
      (Nat.le_of_eq (labels_length D a _))
    have exact := (search_exact (fun _ c => closed_meets _ c) (fun _ c => convex_meets _ c) la ra
      col fin).1
    dsimp only
    rw [List.any_eq_true]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨y, h⟩ := (solvable_iff (R := R) E _).1 h
      obtain ⟨h, g⟩ := meets_append.1 h
      exact ⟨y, g, (exact y).2 ⟨b, hb, room_iff.2 h⟩⟩
    · rintro ⟨y, g, h⟩
      obtain ⟨b, hb, rb⟩ := (exact y).1 h
      exact ⟨b, hb, (solvable_iff (R := R) E _).2 ⟨y, meets_append.2 ⟨room_iff.1 rb, g⟩⟩⟩

/-! ## Puzzles made of boxes -/

/-- A box with whole corners and a positive size along every axis. -/
structure Box (A : Type) where
  lo : A → Int
  hi : A → Int
  thick : ∀ a, lo a < hi a

/-- A puzzle of parts that slide. Every part is a union of boxes, drawn in a common frame. Some parts
are fixed. At the gap `e` every face of every box of the part `p` is moved inward by
`shave p * e`. -/
structure BoxPuzzle (P A : Type) where
  boxes : P → List (Box A)
  fixed : P → Bool
  shave : P → Nat

section
variable {R : Type} [Fld R] {P A : Type}

/-- The solid body of the part `p` at the gap `e`. The number `t (p, a)` is the shift of the part `p`
along the axis `a`. -/
def BoxPuzzle.Body (B : BoxPuzzle P A) (e : R) (t : P × A → R) (p : P) : (A → R) → Prop :=
  Union (fun b : Box A => Brick (fun a => num (b.lo a) + nat (B.shave p) * e + t (p, a))
    (fun a => num (b.hi a) - nat (B.shave p) * e + t (p, a))) (B.boxes p)

/-- **What legal means.** Fixed parts do not move, and no two parts overlap: the interiors of their
whole bodies have no common point. Parts may touch. -/
def BoxPuzzle.Legal (B : BoxPuzzle P A) (e : R) (t : P × A → R) : Prop :=
  (∀ p a, B.fixed p = true → t (p, a) = 0) ∧
    ∀ p q, p ≠ q → Apart (B.Body e t p) (B.Body e t q)

/-- Every box keeps a positive size at the gap `e`. -/
def BoxPuzzle.Thick (B : BoxPuzzle P A) (e : R) : Prop :=
  ∀ p b, b ∈ B.boxes p → ∀ a, num (b.lo a) + nat (B.shave p) * e < num (b.hi a) - nat (B.shave p) * e

theorem BoxPuzzle.thick_zero (B : BoxPuzzle P A) : B.Thick (0 : R) := fun p b _ a => by
  have := num_lt (R := R).2 (b.thick a)
  have z := mul_zero (nat (B.shave p) : R)
  lin

/-- Every two members of a list, each pair once. -/
def twos {I : Type} : List I → List (I × I)
  | [] => []
  | i :: l => l.map (fun j => (i, j)) ++ twos l

theorem mem_twos {I : Type} {i j : I} : ∀ {l : List I}, i ∈ l → j ∈ l → i ≠ j →
    (i, j) ∈ twos l ∨ (j, i) ∈ twos l
  | [], h, _, _ => nomatch h
  | k :: l, hi, hj, n => by
    rcases List.mem_cons.1 hi with rfl | hi'
    · have := (List.mem_cons.1 hj).resolve_left n.symm
      exact .inl (List.mem_append.2 (.inl (List.mem_map.2 ⟨j, this, rfl⟩)))
    · rcases List.mem_cons.1 hj with rfl | hj'
      · exact .inr (List.mem_append.2 (.inl (List.mem_map.2 ⟨i, hi', rfl⟩)))
      · exact (mem_twos hi' hj' n).imp (fun m => List.mem_append.2 (.inr m))
          fun m => List.mem_append.2 (.inr m)

variable [Listed P] [Listed A]

/-- Fixed parts have the shift zero. -/
def BoxPuzzle.pins (B : BoxPuzzle P A) : List (Diff (P × A)) :=
  (Listed.all : List (P × A)).bind fun k =>
    if B.fixed k.1 then [⟨some k, none, 0, 0⟩, ⟨none, some k, 0, 0⟩] else []

/-- The ways in which the box `b` of `p` and the box `c` of `q` can be apart: on some axis one ends
before the other begins. Each way is one difference constraint. -/
def BoxPuzzle.sides (B : BoxPuzzle P A) (p : P) (b : Box A) (q : P) (c : Box A) :
    List (List (Diff (P × A))) :=
  (Listed.all : List A).bind fun a =>
    [[⟨some (p, a), some (q, a), c.lo a - b.hi a, B.shave p + B.shave q⟩],
      [⟨some (q, a), some (p, a), b.lo a - c.hi a, B.shave p + B.shave q⟩]]

/-- The map of a box puzzle: one demand for the fixed parts, and one for every two boxes of different
parts. -/
def BoxPuzzle.demands [DecidableEq P] (B : BoxPuzzle P A) : Demands (P × A) :=
  [B.pins] :: (((twos Listed.all).filter fun u => decide (u.1 ≠ u.2)).bind fun u =>
    (B.boxes u.1).bind fun b => (B.boxes u.2).map fun c => B.sides u.1 b u.2 c)

omit [Listed P] in
theorem sides_iff {B : BoxPuzzle P A} {e : R} {t : P × A → R} {p q : P} {b c : Box A} :
    (∃ s, s ∈ B.sides p b q c ∧ Meets e s t) ↔
      ∃ a, num (b.hi a) - nat (B.shave p) * e + t (p, a) ≤
          num (c.lo a) + nat (B.shave q) * e + t (q, a) ∨
        num (c.hi a) - nat (B.shave q) * e + t (q, a) ≤
          num (b.lo a) + nat (B.shave p) * e + t (p, a) := by
  have one : ∀ (d : Diff (P × A)), Meets e [d] t ↔ d.Holds e t := fun d =>
    ⟨fun h => h d (List.mem_cons_self _ _), fun h f m =>
      (List.mem_cons.1 m).elim (fun e => e ▸ h) fun m => nomatch m⟩
  unfold BoxPuzzle.sides
  constructor
  · rintro ⟨s, m, h⟩
    obtain ⟨a, _, m⟩ := List.mem_bind.1 m
    refine ⟨a, ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · have h : t (p, a) ≤ t (q, a) + num (c.lo a - b.hi a) + nat (B.shave p + B.shave q) * e :=
        (one _).1 h
      rw [num_sub, nat_add] at h
      exact .inl (by lin)
    · obtain rfl := (List.mem_cons.1 m).resolve_right fun m => nomatch m
      have h : t (q, a) ≤ t (p, a) + num (b.lo a - c.hi a) + nat (B.shave p + B.shave q) * e :=
        (one _).1 h
      rw [num_sub, nat_add] at h
      exact .inr (by lin)
  · rintro ⟨a, h | h⟩
    · refine ⟨_, List.mem_bind.2 ⟨a, Listed.mem a, List.mem_cons_self _ _⟩, (one _).2 ?_⟩
      show t (p, a) ≤ t (q, a) + num (c.lo a - b.hi a) + nat (B.shave p + B.shave q) * e
      rw [num_sub, nat_add]
      lin
    · refine ⟨_, List.mem_bind.2 ⟨a, Listed.mem a, List.mem_cons_of_mem _ (List.mem_cons_self _ _)⟩,
        (one _).2 ?_⟩
      show t (q, a) ≤ t (p, a) + num (b.lo a - c.hi a) + nat (B.shave p + B.shave q) * e
      rw [num_sub, nat_add]
      lin

theorem pins_iff {B : BoxPuzzle P A} {e : R} {t : P × A → R} :
    Meets e B.pins t ↔ ∀ p a, B.fixed p = true → t (p, a) = 0 := by
  unfold BoxPuzzle.pins
  have z : (num 0 : R) = 0 := rfl
  have z' : (nat 0 : R) = 0 := rfl
  have y := zero_mul e
  constructor
  · intro h p a f
    have u := h ⟨some (p, a), none, 0, 0⟩ (List.mem_bind.2 ⟨(p, a), Listed.mem _, by
      rw [if_pos f]; exact List.mem_cons_self _ _⟩)
    have v := h ⟨none, some (p, a), 0, 0⟩ (List.mem_bind.2 ⟨(p, a), Listed.mem _, by
      rw [if_pos f]; exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)⟩)
    have u : t (p, a) ≤ 0 + num 0 + nat 0 * e := u
    have v : (0 : R) ≤ t (p, a) + num 0 + nat 0 * e := v
    rw [z, z'] at u v
    lin
  · intro h d m
    obtain ⟨⟨p, a⟩, _, m⟩ := List.mem_bind.1 m
    dsimp only at m
    by_cases f : B.fixed p = true
    · rw [if_pos f] at m
      have h := h p a f
      rcases List.mem_cons.1 m with rfl | m
      · show t (p, a) ≤ 0 + num 0 + nat 0 * e
        rw [z, z']
        lin
      · obtain rfl := (List.mem_cons.1 m).resolve_right fun m => nomatch m
        show (0 : R) ≤ t (p, a) + num 0 + nat 0 * e
        rw [z, z']
        lin
    · rw [if_neg f] at m
      exact nomatch m

/-- **The legal space of a box puzzle is exactly the space of its map.** So it is the union of the
rooms of finitely many systems of difference constraints. -/
theorem legal_iff_map [DecidableEq P] {B : BoxPuzzle P A} {e : R} (thick : B.Thick e)
    (t : P × A → R) : B.Legal e t ↔ MapSpace B.demands e t := by
  have pair : ∀ p q, Apart (B.Body e t p) (B.Body e t q) ↔
      ∀ b, b ∈ B.boxes p → ∀ c, c ∈ B.boxes q → ∃ s, s ∈ B.sides p b q c ∧ Meets e s t := by
    intro p q
    refine (union_apart (fun _ _ => brick_closed _ _) fun _ _ => brick_closed _ _).trans ?_
    refine forall_congr' fun b => forall_congr' fun hb => forall_congr' fun c =>
      forall_congr' fun hc => ?_
    rw [sides_iff]
    exact brick_apart (fun a => by have := thick p b hb a; lin) fun a => by
      have := thick q c hc a
      lin
  have flip : ∀ {p q}, Apart (B.Body e t p) (B.Body e t q) → Apart (B.Body e t q) (B.Body e t p) :=
    fun h ⟨z, a, b⟩ => h ⟨z, b, a⟩
  rw [mapSpace_iff]
  unfold BoxPuzzle.Legal BoxPuzzle.demands
  constructor
  · rintro ⟨f, h⟩ d m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self _ _, pins_iff.2 f⟩
    · obtain ⟨⟨p, q⟩, w, k⟩ := List.mem_bind.1 m
      obtain ⟨b, hb, k⟩ := List.mem_bind.1 k
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 k
      have n : p ≠ q := of_decide_eq_true (List.mem_filter.1 w).2
      exact (pair p q).1 (h p q n) b hb c hc
  · intro h
    refine ⟨?_, fun p q n => ?_⟩
    · obtain ⟨s, m, k⟩ := h _ (List.mem_cons_self _ _)
      obtain rfl := (List.mem_cons.1 m).resolve_right fun m => nomatch m
      exact pins_iff.1 k
    · have go : ∀ {p q : P}, p ≠ q → (p, q) ∈ twos Listed.all → Apart (B.Body e t p) (B.Body e t q) :=
        fun {p q} n m => (pair p q).2 fun b hb c hc => h _ (List.mem_cons_of_mem _ (List.mem_bind.2
          ⟨(p, q), List.mem_filter.2 ⟨m, by exact decide_eq_true (p := p ≠ q) n⟩, List.mem_bind.2
            ⟨b, hb, List.mem_map.2 ⟨c, hc, rfl⟩⟩⟩))
      exact (mem_twos (Listed.mem p) (Listed.mem q) n).elim (go n) fun m => flip (go n.symm m)

end

theorem Joined.congr {R K : Type} [Fld R] {L M : (K → R) → Prop} (h : ∀ x, L x ↔ M x) {x y : K → R} :
    Joined L x y ↔ Joined M x y := ⟨.mono fun x => (h x).1, .mono fun x => (h x).2⟩

/-- **Box puzzles are decided.** Take any finite number of parts, each a union of boxes with whole
corners, in any finite number of axes, with any parts fixed. They slide continuously, all at once,
in any directions. The program answers `true` exactly when such a motion leads from the whole start
`t` to a position in the goal. Nothing is sampled, and no gap is too small to be seen. -/
theorem box_puzzle_decided {R : Type} [RealField R] {P A : Type} [Listed P] [Listed A]
    [DecidableEq P] [DecidableEq A] (B : BoxPuzzle P A) (E : Int) (thick : B.Thick (num E : R))
    (t : P × A → Int) (goal : List (Diff (P × A))) :
    decideGoal B.demands E t goal = true ↔
      ∃ y : P × A → R, Meets (num E) goal y ∧ Joined (B.Legal (num E)) (fun k => num (t k)) y := by
  rw [decideGoal_iff (R := R)]
  exact exists_congr fun y => and_congr Iff.rfl (Joined.congr fun x => (legal_iff_map thick x).symm)

/-! ## The gap ladder

Let the gap `e` grow. Rooms and passages only open, and each of them opens when its last cycle
passes the test `0 ≤ gap + slack * e`. So the answer changes only at finitely many gaps, and each of
them is the solution of one equation that belongs to a cycle of constraints. -/

section
variable {R : Type} [Fld R] {K : Type}

/-- The gap at which a cycle with a positive slack begins to pass. -/
def opening (c : Int × Nat) : R := -num c.1 * Fld.inv (nat c.2)

theorem opening_spec (c : Int) (k : Nat) :
    num c + nat (k + 1) * (opening (c, k + 1) : R) = 0 := by
  have i := Fld.mul_inv' (nat (k + 1) : R) fun h => ne_of_lt (nat_pos k) h.symm
  show num c + nat (k + 1) * (-num c * Fld.inv (nat (k + 1))) = 0
  have := mulEQ i (num c)
  lin only [this]

theorem passes_same {c : Int × Nat} {e e' : R}
    (no : 0 < c.2 → ¬ (e < opening c ∧ opening c ≤ e')) (h : Passes e' c) : Passes e c := by
  obtain ⟨c, k⟩ := c
  cases k with
  | zero =>
    have h : 0 ≤ num c + nat 0 * e' := h
    show 0 ≤ num c + nat 0 * e
    have u : (nat 0 : R) * e' = 0 := zero_mul _
    have v : (nat 0 : R) * e = 0 := zero_mul _
    rw [v]
    rwa [u] at h
  | succ k =>
    have h : 0 ≤ num c + nat (k + 1) * e' := h
    refine Classical.byContradiction fun n => no (Nat.succ_pos k) ?_
    have n : num c + nat (k + 1) * e < 0 := n
    have s := opening_spec (R := R) c k
    have p := nat_pos (R := R) k
    constructor
    · intro g
      have := mul_le_left (le_of_lt p) g
      lin
    · refine Classical.byContradiction fun g => ?_
      have := mul_lt_left p (not_le g)
      lin

theorem passes_more {c : Int × Nat} {e e' : R} (h : e ≤ e') (p : Passes e c) : Passes e' c := by
  have p : 0 ≤ num c.1 + nat c.2 * e := p
  have := mul_le_left (nat_nonneg (R := R) c.2) h
  show 0 ≤ num c.1 + nat c.2 * e'
  lin

variable [DecidableEq K] [Listed K]

/-- All cycles of all pairs of rooms. A room paired with itself gives the cycles of that room. -/
def allCycles (D : Demands K) : List (Int × Nat) :=
  let all := labels (cellsOf D) (fun _ => []) Listed.all
  all.bind fun a => all.bind fun b => cycles Listed.all (wallsOf a ++ wallsOf b)

/-- The gaps at which something can change. -/
def steps (D : Demands K) : List R :=
  ((allCycles D).filter fun c => decide (0 < c.2)).map opening

/-- **Every step of the ladder comes from a cycle.** It is the gap `v` with `gap + slack * v = 0`,
where `gap` and `slack` are the sums along a cycle of constraints of at most two rooms. -/
theorem steps_are_cycles {D : Demands K} {v : R} (h : v ∈ steps D) :
    ∃ (a b : Fin D.length → List (Diff K)) (i : Option K) (c : Int) (k : Nat),
      Path (wallsOf a ++ wallsOf b) i i c (k + 1) ∧ num c + nat (k + 1) * v = 0 := by
  obtain ⟨⟨c, k⟩, m, rfl⟩ := List.mem_map.1 h
  obtain ⟨m, p⟩ := List.mem_filter.1 m
  obtain ⟨a, _, m⟩ := List.mem_bind.1 m
  obtain ⟨b, _, m⟩ := List.mem_bind.1 m
  obtain ⟨i, w⟩ := cycles_are_cycles _ _ _ _ m
  cases k with
  | zero => exact absurd (of_decide_eq_true p) (Nat.lt_irrefl 0)
  | succ k => exact ⟨a, b, i, c, k, w, opening_spec c k⟩

theorem mem_allCycles {D : Demands K} {a b : Fin D.length → List (Diff K)}
    (la : Label (cellsOf D) a) (lb : Label (cellsOf D) b) {c : Int × Nat}
    (m : c ∈ cycles Listed.all (wallsOf a ++ wallsOf b)) : c ∈ allCycles D :=
  List.mem_bind.2 ⟨a, mem_labels_all _ la, List.mem_bind.2 ⟨b, mem_labels_all _ lb, m⟩⟩

theorem share_same {D : Demands K} {e e' : R} (no : ∀ v, v ∈ steps D → ¬ (e < v ∧ v ≤ e'))
    {a b : Fin D.length → List (Diff K)} (la : Label (cellsOf D) a) (lb : Label (cellsOf D) b)
    (h : Share (Room (cellAt D e')) a b) : Share (Room (cellAt D e)) a b := by
  rw [share_iff, meets_iff] at h ⊢
  exact fun c m => passes_same (fun p => no _ (List.mem_map.2
    ⟨c, List.mem_filter.2 ⟨mem_allCycles la lb m, by exact decide_eq_true p⟩, rfl⟩)) (h c m)

omit [DecidableEq K] [Listed K] in
theorem space_more {D : Demands K} {e e' : R} (h : e ≤ e') (x : K → R) (s : MapSpace D e x) :
    MapSpace D e' x := fun q => let ⟨c, m, k⟩ := s q; ⟨c, m, k.more h⟩

omit [DecidableEq K] [Listed K] in
/-- **More gap never closes a way.** -/
theorem joined_more {D : Demands K} {e e' : R} (h : e ≤ e') {x y : K → R}
    (j : Joined (MapSpace D e) x y) : Joined (MapSpace D e') x y := j.mono (space_more h)

end

section
variable {R : Type} [RealField R] {K : Type} [DecidableEq K] [Listed K]

/-- **Between two steps nothing changes.** If no step lies above `e` and at most at `e'`, then two
positions that are legal at the gap `e` are joined at the gap `e` exactly when they are joined at the
gap `e'`. -/
theorem joined_same {D : Demands K} {e e' : R} (h : e ≤ e')
    (no : ∀ v, v ∈ steps D → ¬ (e < v ∧ v ≤ e')) {x y : K → R} (hx : MapSpace D e x)
    (hy : MapSpace D e y) : Joined (MapSpace D e) x y ↔ Joined (MapSpace D e') x y := by
  refine ⟨joined_more h, fun j => ?_⟩
  obtain ⟨a, la, ra⟩ := space_iff_room.1 hx
  obtain ⟨b, lb, rb⟩ := space_iff_room.1 hy
  have c := flips_of_motion (fun _ c => closed_meets e' c) j la lb (fun q => (ra q).more h)
    fun q => (rb q).more h
  have c' : Chain (Open (cellsOf D) (cellAt D e)) a b := by
    clear rb lb hy j
    induction c with
    | stay => exact .stay
    | step c o ih => exact .step ih ⟨o.1, o.2.1, share_same no (c.label la) o.1 o.2.2⟩
  exact motion_of_flips (fun _ c => convex_meets e c) la c' ra rb

/-- **The critical gap.** Two positions are legal at the gap `e₀` but not joined there, and they are
joined at the larger gap `e₁`. Then there is an exact smallest gap `v` at which they are joined. It is
one of the finitely many steps, so a cycle of constraints gives it. -/
theorem critical_gap {D : Demands K} {e₀ e₁ : R} (h : e₀ ≤ e₁) {x y : K → R}
    (hx : MapSpace D e₀ x) (hy : MapSpace D e₀ y) (not : ¬ Joined (MapSpace D e₀) x y)
    (yes : Joined (MapSpace D e₁) x y) :
    ∃ v, v ∈ steps D ∧ e₀ < v ∧ v ≤ e₁ ∧ Joined (MapSpace D v) x y ∧
      ∀ e, e₀ ≤ e → e < v → ¬ Joined (MapSpace D e) x y := by
  -- whenever they are joined at `e`, they are joined at some step up to `e`
  have some_step : ∀ e, e₀ ≤ e → Joined (MapSpace D e) x y →
      ∃ v, v ∈ steps D ∧ e₀ < v ∧ v ≤ e ∧ Joined (MapSpace D v) x y := by
    intro e he j
    -- the greatest step between
    have greatest : ∀ l : List R, (∀ v, v ∈ l → ¬ (e₀ < v ∧ v ≤ e)) ∨
        ∃ v, v ∈ l ∧ e₀ < v ∧ v ≤ e ∧ ∀ w, w ∈ l → ¬ (v < w ∧ w ≤ e) := by
      intro l
      induction l with
      | nil => exact .inl fun _ m => nomatch m
      | cons w l ih =>
        by_cases c : e₀ < w ∧ w ≤ e
        · rcases ih with ih | ⟨v, m, a, b, g⟩
          · refine .inr ⟨w, List.mem_cons_self _ _, c.1, c.2, fun u m k => ?_⟩
            rcases List.mem_cons.1 m with rfl | m
            · exact lt_irrefl _ k.1
            · exact ih u m ⟨lt_of_lt_of_le c.1 (le_of_lt k.1), k.2⟩
          · rcases le_total v w with d | d
            · refine .inr ⟨w, List.mem_cons_self _ _, c.1, c.2, fun u m k => ?_⟩
              rcases List.mem_cons.1 m with rfl | m
              · exact lt_irrefl _ k.1
              · exact g u m ⟨lt_of_le_of_lt d k.1, k.2⟩
            · refine .inr ⟨v, List.mem_cons_of_mem _ m, a, b, fun u m k => ?_⟩
              rcases List.mem_cons.1 m with rfl | m
              · exact k.1 d
              · exact g u m k
        · rcases ih with ih | ⟨v, m, a, b, g⟩
          · refine .inl fun u m => ?_
            rcases List.mem_cons.1 m with rfl | m
            · exact c
            · exact ih u m
          · refine .inr ⟨v, List.mem_cons_of_mem _ m, a, b, fun u m k => ?_⟩
            rcases List.mem_cons.1 m with rfl | m
            · exact c ⟨lt_of_lt_of_le a (le_of_lt k.1), k.2⟩
            · exact g u m k
    rcases greatest (steps D) with g | ⟨v, m, a, b, g⟩
    · exact absurd ((joined_same he g hx hy).2 j) not
    · exact ⟨v, m, a, b, (joined_same b g (space_more (le_of_lt a) x hx)
        (space_more (le_of_lt a) y hy)).2 j⟩
  let Good : R → Prop := fun v => e₀ < v ∧ Joined (MapSpace D v) x y
  have least : ∀ l : List R, (∀ v, v ∈ l → ¬ Good v) ∨
      ∃ v, v ∈ l ∧ Good v ∧ ∀ w, w ∈ l → Good w → v ≤ w := by
    intro l
    induction l with
    | nil => exact .inl fun _ m => nomatch m
    | cons w l ih =>
      by_cases c : Good w
      · rcases ih with ih | ⟨v, m, a, g⟩
        · refine .inr ⟨w, List.mem_cons_self _ _, c, fun u m k => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          · exact le_refl _
          · exact absurd k (ih u m)
        · rcases le_total v w with d | d
          · refine .inr ⟨v, List.mem_cons_of_mem _ m, a, fun u m k => ?_⟩
            rcases List.mem_cons.1 m with rfl | m
            · exact d
            · exact g u m k
          · refine .inr ⟨w, List.mem_cons_self _ _, c, fun u m k => ?_⟩
            rcases List.mem_cons.1 m with rfl | m
            · exact le_refl _
            · exact le_trans d (g u m k)
      · rcases ih with ih | ⟨v, m, a, g⟩
        · refine .inl fun u m => ?_
          rcases List.mem_cons.1 m with rfl | m
          · exact c
          · exact ih u m
        · refine .inr ⟨v, List.mem_cons_of_mem _ m, a, fun u m k => ?_⟩
          rcases List.mem_cons.1 m with rfl | m
          · exact absurd k c
          · exact g u m k
  obtain ⟨u, mu, au, bu, ju⟩ := some_step e₁ h yes
  rcases least (steps D) with g | ⟨v, m, a, g⟩
  · exact absurd ⟨au, ju⟩ (g u mu)
  · refine ⟨v, m, a.1, le_trans (g u mu ⟨au, ju⟩) bu, a.2, fun e he ev j => ?_⟩
    obtain ⟨w, mw, aw, bw, jw⟩ := some_step e he j
    exact ev (le_trans (g w mw ⟨aw, jw⟩) bw)

end

/-! ### The gap in a box puzzle -/

section
variable {R : Type} [Fld R] {P A : Type}

theorem BoxPuzzle.Thick.less {B : BoxPuzzle P A} {e e' : R} (h : e ≤ e') (t : B.Thick e') :
    B.Thick e := fun p b m a => by
  have := t p b m a
  have := mul_le_left (nat_nonneg (R := R) (B.shave p)) h
  lin

/-- **What moving the faces means.** Suppose the list of boxes of a part is full: every box inside
the part lies in a listed box. Then moving every face of every listed box inward by `w` is the same
as wearing the whole part down by `w`: a point stays exactly when the cube of half width `w` around it
lies in the part. Without this condition, an edge where two listed boxes meet would wear down too. -/
theorem worn_down {B : BoxPuzzle P A} {p : P} {e : R} (pos : 0 ≤ nat (B.shave p) * e)
    (full : ∀ lo hi : A → R, (∀ a, lo a ≤ hi a) →
      (∀ z, Brick lo hi z → B.Body 0 (fun _ => 0) p z) →
      ∃ b, b ∈ B.boxes p ∧ ∀ a, num (b.lo a) ≤ lo a ∧ hi a ≤ num (b.hi a))
    (t : P × A → R) (z : A → R) :
    B.Body e t p z ↔ ∀ y, (∀ a, z a - nat (B.shave p) * e ≤ y a ∧ y a ≤ z a + nat (B.shave p) * e) →
      B.Body 0 t p y := by
  have o := mul_zero (nat (B.shave p) : R)
  constructor
  · rintro ⟨b, m, h⟩ y n
    refine ⟨b, m, fun a => ?_⟩
    obtain ⟨u, v⟩ := h a
    obtain ⟨u', v'⟩ := n a
    exact ⟨by lin, by lin⟩
  · intro h
    obtain ⟨b, m, k⟩ := full (fun a => z a - nat (B.shave p) * e - t (p, a))
      (fun a => z a + nat (B.shave p) * e - t (p, a)) (fun a => by lin) fun w n => by
        obtain ⟨b, m, k⟩ := h (fun a => w a + t (p, a)) fun a => by
          obtain ⟨u, v⟩ := n a
          exact ⟨by lin, by lin⟩
        refine ⟨b, m, fun a => ?_⟩
        obtain ⟨u, v⟩ := k a
        exact ⟨by lin, by lin⟩
    refine ⟨b, m, fun a => ?_⟩
    obtain ⟨u, v⟩ := k a
    exact ⟨by lin, by lin⟩

end

/-- **The critical gap of a box puzzle is exact.** Two positions are legal at the gap `e₀` and not
joined there, and they are joined at a larger gap `e₁` that leaves every box a positive size. Then
there is a smallest gap at which a continuous motion joins them, and it is one of finitely many
numbers that cycles of constraints give (`steps_are_cycles`). -/
theorem box_critical_gap {R : Type} [RealField R] {P A : Type} [Listed P] [Listed A]
    [DecidableEq P] [DecidableEq A] (B : BoxPuzzle P A) {e₀ e₁ : R} (h : e₀ ≤ e₁)
    (thick : B.Thick e₁) {x y : P × A → R} (hx : B.Legal e₀ x) (hy : B.Legal e₀ y)
    (not : ¬ Joined (B.Legal e₀) x y) (yes : Joined (B.Legal e₁) x y) :
    ∃ v, v ∈ steps B.demands ∧ e₀ < v ∧ v ≤ e₁ ∧ Joined (B.Legal v) x y ∧
      ∀ e, e₀ ≤ e → e < v → ¬ Joined (B.Legal e) x y := by
  have same : ∀ e, e ≤ e₁ → ∀ x, B.Legal e x ↔ MapSpace B.demands e x :=
    fun e k x => legal_iff_map (thick.less k) x
  obtain ⟨v, m, a, b, j, k⟩ := critical_gap h ((same _ h x).1 hx) ((same _ h y).1 hy)
    (fun j => not ((Joined.congr (same _ h)).2 j)) ((Joined.congr (same _ (le_refl _))).1 yes)
  exact ⟨v, m, a, b, (Joined.congr (same _ b)).2 j, fun e he ev j =>
    k e he ev ((Joined.congr (same _ (le_trans (le_of_lt ev) b))).1 j)⟩

/-! ## The real numbers exist

Nothing above is about an empty case. Here is a `RealField`, built from whole numbers. A real number
is given by a sequence of whole numbers that are its multiples by 1, 2, 4, 8 and so on, each up to an
error that stays bounded. Two sequences give the same number if they differ by a bounded amount. -/

/-- The whole numbers as an ordered ring. It is only switched on inside proofs. -/
def intNum : Num Int where
  add := (· + ·)
  mul := (· * ·)
  neg := fun a => -a
  sub := (· - ·)
  le := (· ≤ ·)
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
  mul_pos' := fun a b ha hb => Int.not_le.2 (Int.mul_pos (Int.not_le.1 ha) (Int.not_le.1 hb))
  zero_ne_one' := by decide

local macro "zlin" : tactic => `(tactic| (letI := intNum; lin))

/-- The powers of two. -/
def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_add (m : Nat) : ∀ n, pow2 (m + n) = pow2 m * pow2 n
  | 0 => (Int.mul_one _).symm
  | n + 1 => by
    show 2 * pow2 (m + n) = pow2 m * (2 * pow2 n)
    rw [pow2_add m n]
    exact Int.mul_left_comm _ _ _

theorem pow2_big : ∀ n : Nat, (n : Int) + 1 ≤ pow2 n
  | 0 => by decide
  | n + 1 => by
    have := pow2_big n
    show ((n + 1 : Nat) : Int) + 1 ≤ 2 * pow2 n
    omega

theorem pow2_pos (n : Nat) : 1 ≤ pow2 n := by
  have := pow2_big n
  omega

theorem pow2_unbounded (C : Int) (N : Nat) : ∃ n, N ≤ n ∧ C < pow2 n := by
  refine ⟨N + C.toNat, by omega, ?_⟩
  have := pow2_big (N + C.toNat)
  have := Int.self_le_toNat C
  omega

theorem pow2_mono {m n : Nat} (h : m ≤ n) : pow2 m ≤ pow2 n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [pow2_add]
  have a := pow2_pos m
  have b := pow2_pos k
  have := Int.mul_le_mul_of_nonneg_left b (by omega : 0 ≤ pow2 m)
  omega

/-- `f` stays below `g` up to a bounded error. -/
def Below (f g : Nat → Int) : Prop := ∃ C : Int, 0 ≤ C ∧ ∀ n, f n ≤ g n + C

theorem Below.refl (f : Nat → Int) : Below f f := ⟨0, by omega, fun n => by omega⟩

theorem Below.trans {f g h : Nat → Int} : Below f g → Below g h → Below f h
  | ⟨C, hC, a⟩, ⟨D, hD, b⟩ => ⟨C + D, by omega, fun n => by
    have := a n
    have := b n
    omega⟩

/-- A sequence that doubles in every step up to a bounded error. -/
structure Seq where
  f : Nat → Int
  doubles : ∃ C : Int, 0 ≤ C ∧ ∀ n, f (n + 1) ≤ 2 * f n + C ∧ 2 * f n ≤ f (n + 1) + C

/-- The size of a sequence grows at most like a multiple of the powers of two. -/
theorem Seq.size (s : Seq) : ∃ K : Int, 0 ≤ K ∧ ∀ n, -(K * pow2 n) ≤ s.f n ∧ s.f n ≤ K * pow2 n := by
  obtain ⟨C, hC, h⟩ := s.doubles
  obtain ⟨A, a, b⟩ : ∃ A : Int, s.f 0 ≤ A ∧ -A ≤ s.f 0 := ⟨(s.f 0).natAbs, by omega, by omega⟩
  have go : ∀ n, -((A + C) * pow2 n) + C ≤ s.f n ∧ s.f n ≤ (A + C) * pow2 n - C := by
    intro n
    induction n with
    | zero =>
      show -((A + C) * 1) + C ≤ _ ∧ _ ≤ (A + C) * 1 - C
      omega
    | succ n ih =>
      obtain ⟨u, v⟩ := ih
      obtain ⟨p, q⟩ := h n
      show -((A + C) * (2 * pow2 n)) + C ≤ _ ∧ _ ≤ (A + C) * (2 * pow2 n) - C
      rw [Int.mul_left_comm]
      omega
  exact ⟨A + C, by omega, fun n => by have := go n; omega⟩

/-- From some place on, a sequence moves by at most its error when it is scaled. -/
theorem Seq.ahead (s : Seq) : ∃ C : Int, 0 ≤ C ∧ ∀ n k,
    (s.f n - C) * pow2 k + C ≤ s.f (n + k) ∧ s.f (n + k) ≤ (s.f n + C) * pow2 k - C := by
  obtain ⟨C, hC, h⟩ := s.doubles
  refine ⟨C, hC, fun n k => ?_⟩
  induction k with
  | zero =>
    show (s.f n - C) * 1 + C ≤ s.f n ∧ s.f n ≤ (s.f n + C) * 1 - C
    omega
  | succ k ih =>
    obtain ⟨u, v⟩ := ih
    obtain ⟨p, q⟩ := h (n + k)
    show (s.f n - C) * (2 * pow2 k) + C ≤ s.f (n + k + 1) ∧
      s.f (n + k + 1) ≤ (s.f n + C) * (2 * pow2 k) - C
    rw [Int.mul_left_comm, Int.mul_left_comm (s.f n + C)]
    omega

theorem below_total (s t : Seq) : Below s.f t.f ∨ Below t.f s.f := by
  refine Classical.or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨C, hC, h⟩ := s.ahead
  obtain ⟨D, hD, g⟩ := t.ahead
  obtain ⟨N, big⟩ : ∃ N, t.f N + (C + D) < s.f N := Classical.byContradiction fun c =>
    no ⟨C + D, by omega, fun n => Int.not_lt.1 fun k => c ⟨n, k⟩⟩
  have late : ∀ k, t.f (N + k) ≤ s.f (N + k) := fun k => by
    obtain ⟨u, _⟩ := h N k
    obtain ⟨_, v⟩ := g N k
    have := Int.mul_le_mul_of_nonneg_right (by omega : t.f N + D ≤ s.f N - C)
      (by have := pow2_pos k; omega : 0 ≤ pow2 k)
    omega
  have early : ∀ N, ∃ E : Int, 0 ≤ E ∧ ∀ n, n < N → t.f n ≤ s.f n + E := by
    intro N
    induction N with
    | zero => exact ⟨0, by omega, fun n h => nomatch h⟩
    | succ N ih =>
      obtain ⟨E, hE, h⟩ := ih
      refine ⟨E + (t.f N - s.f N).natAbs, by omega, fun n k => ?_⟩
      by_cases e : n = N
      · subst e; omega
      · have := h n (by omega); omega
  obtain ⟨E, hE, k⟩ := early N
  refine ⟨E, hE, fun n => ?_⟩
  by_cases c : n < N
  · exact k n c
  · obtain ⟨m, rfl⟩ := Nat.le.dest (Nat.not_lt.1 c)
    have := late m
    omega

/-- A sequence that is not below zero grows at least like a multiple of the powers of two. -/
theorem Seq.grows {s : Seq} (no : ¬ Below s.f fun _ => 0) :
    ∃ (N : Nat) (S : Int), 1 ≤ S ∧ ∀ n, N ≤ n → pow2 n ≤ S * s.f n ∧ 1 ≤ s.f n := by
  obtain ⟨C, hC, h⟩ := s.ahead
  obtain ⟨N, big⟩ : ∃ N, C < s.f N := Classical.byContradiction fun c =>
    no ⟨C, hC, fun n => by have := Int.not_lt.1 fun k => c ⟨n, k⟩; dsimp only; omega⟩
  refine ⟨N, pow2 N, pow2_pos N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.le.dest hn
  have p := pow2_pos k
  have q := pow2_pos N
  have a := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ s.f N - C) (by omega : 0 ≤ pow2 k)
  have u := (h N k).1
  have b : pow2 k ≤ s.f (N + k) := by omega
  rw [pow2_add]
  exact ⟨Int.mul_le_mul_of_nonneg_left b (by omega), by omega⟩

theorem cancel {a b T : Int} (h : a * T ≤ b * T) (hT : 1 ≤ T) : a ≤ b :=
  Int.le_of_mul_le_mul_right h (by omega)

theorem mul_size {x y X Y : Int} (a : -X ≤ x) (b : x ≤ X) (c : -Y ≤ y) (d : y ≤ Y) :
    x * y ≤ X * Y ∧ -(X * Y) ≤ x * y := by
  have p := Int.mul_nonneg (by omega : 0 ≤ X - x) (by omega : 0 ≤ Y + y)
  have q := Int.mul_nonneg (by omega : 0 ≤ X + x) (by omega : 0 ≤ Y - y)
  have r := Int.mul_nonneg (by omega : 0 ≤ X - x) (by omega : 0 ≤ Y - y)
  have s := Int.mul_nonneg (by omega : 0 ≤ X + x) (by omega : 0 ≤ Y + y)
  constructor
  · zlin
  · zlin

/-- `h` is the product of `f` and `g` up to a bounded error. -/
def Times (f g h : Nat → Int) : Prop := ∃ C : Int, 0 ≤ C ∧ ∀ n,
  h n * pow2 n ≤ f n * g n + C * pow2 n ∧ f n * g n ≤ h n * pow2 n + C * pow2 n

theorem Times.symm {f g h : Nat → Int} : Times f g h → Times g f h
  | ⟨C, hC, k⟩ => ⟨C, hC, fun n => by rw [Int.mul_comm (g n)]; exact k n⟩

theorem Times.below {s t s' t' : Seq} {h h' : Nat → Int} (a : Times s.f t.f h)
    (b : Times s'.f t'.f h') (p : Below s.f s'.f) (p' : Below s'.f s.f) (q : Below t.f t'.f)
    (q' : Below t'.f t.f) : Below h h' := by
  obtain ⟨A, hA, a⟩ := a
  obtain ⟨B, hB, b⟩ := b
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨P', hP', p'⟩ := p'
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨Q', hQ', q'⟩ := q'
  obtain ⟨K, hK, k⟩ := s.size
  obtain ⟨L, hL, l⟩ := t'.size
  have n1 := Int.mul_nonneg hK (by omega : 0 ≤ Q + Q')
  have n2 := Int.mul_nonneg hL (by omega : 0 ≤ P + P')
  refine ⟨A + B + K * (Q + Q') + L * (P + P'), by omega, fun n => cancel ?_ (pow2_pos n)⟩
  have a := (a n).1
  have b := (b n).2
  have k := k n
  have l := l n
  have u := (mul_size k.1 k.2 (y := t.f n - t'.f n) (Y := Q + Q') (by have := q' n; omega)
    (by have := q n; omega)).1
  have v := (mul_size l.1 l.2 (y := s.f n - s'.f n) (Y := P + P') (by have := p' n; omega)
    (by have := p n; omega)).1
  zlin

theorem Times.doubles {s t : Seq} {h : Nat → Int} (a : Times s.f t.f h) :
    ∃ C : Int, 0 ≤ C ∧ ∀ n, h (n + 1) ≤ 2 * h n + C ∧ 2 * h n ≤ h (n + 1) + C := by
  obtain ⟨A, hA, a⟩ := a
  obtain ⟨P, hP, p⟩ := s.doubles
  obtain ⟨Q, hQ, q⟩ := t.doubles
  obtain ⟨K, hK, k⟩ := s.size
  obtain ⟨L, hL, l⟩ := t.size
  have n1 := Int.mul_nonneg hK hQ
  have n2 := Int.mul_nonneg hL hP
  refine ⟨3 * A + K * Q + L * P, by omega, fun n => ?_⟩
  have T := pow2_pos n
  have k := k n
  have l := l (n + 1)
  have p := p n
  have q := q n
  have a0 := a n
  have a1 := a (n + 1)
  have e : pow2 (n + 1) = 2 * pow2 n := rfl
  rw [e] at l a1
  have u := mul_size k.1 k.2 (y := t.f (n + 1) - 2 * t.f n) (Y := Q) (by omega) (by omega)
  have v := mul_size l.1 l.2 (y := s.f (n + 1) - 2 * s.f n) (Y := P) (by omega) (by omega)
  exact ⟨cancel (by zlin) T, cancel (by zlin) T⟩

/-- The product of two sequences. -/
def Seq.mul (s t : Seq) : Nat → Int := fun n => s.f n * t.f n / pow2 n

theorem Seq.times (s t : Seq) : Times s.f t.f (s.mul t) := by
  refine ⟨1, by omega, fun n => ?_⟩
  have T := pow2_pos n
  have a := Int.ediv_add_emod (s.f n * t.f n) (pow2 n)
  have b := Int.emod_nonneg (s.f n * t.f n) (by omega : pow2 n ≠ 0)
  have c := Int.emod_lt_of_pos (s.f n * t.f n) (by omega : 0 < pow2 n)
  show s.f n * t.f n / pow2 n * pow2 n ≤ _ ∧ _ ≤ s.f n * t.f n / pow2 n * pow2 n + _
  rw [Int.mul_comm _ (pow2 n)]
  omega

theorem Times.assoc {s t u p r : Seq} {q v : Nat → Int} (a : Times s.f t.f p.f) (b : Times p.f u.f q)
    (c : Times t.f u.f r.f) (d : Times s.f r.f v) : Below q v ∧ Below v q := by
  obtain ⟨A, hA, a⟩ := a
  obtain ⟨B, hB, b⟩ := b
  obtain ⟨C, hC, c⟩ := c
  obtain ⟨D, hD, d⟩ := d
  obtain ⟨K, hK, k⟩ := u.size
  obtain ⟨L, hL, l⟩ := s.size
  have n1 := Int.mul_nonneg hK hA
  have n2 := Int.mul_nonneg hL hC
  have both : ∀ n, q n ≤ v n + (B + D + K * A + L * C) ∧ v n ≤ q n + (B + D + K * A + L * C) := by
    intro n
    have T := pow2_pos n
    have a := a n
    have b := b n
    have c := c n
    have d := d n
    have k := k n
    have l := l n
    have x := mul_size k.1 k.2 (y := p.f n * pow2 n - s.f n * t.f n) (Y := A * pow2 n) (by omega)
      (by omega)
    have y := mul_size l.1 l.2 (y := r.f n * pow2 n - t.f n * u.f n) (Y := C * pow2 n) (by omega)
      (by omega)
    have b1 := Int.mul_le_mul_of_nonneg_right b.1 (by omega : 0 ≤ pow2 n)
    have b2 := Int.mul_le_mul_of_nonneg_right b.2 (by omega : 0 ≤ pow2 n)
    have d1 := Int.mul_le_mul_of_nonneg_right d.1 (by omega : 0 ≤ pow2 n)
    have d2 := Int.mul_le_mul_of_nonneg_right d.2 (by omega : 0 ≤ pow2 n)
    exact ⟨cancel (cancel (by zlin) T) T, cancel (cancel (by zlin) T) T⟩
  exact ⟨⟨_, by omega, fun n => (both n).1⟩, ⟨_, by omega, fun n => (both n).2⟩⟩

instance seqSetoid : Setoid Seq where
  r s t := Below s.f t.f ∧ Below t.f s.f
  iseqv := ⟨fun s => ⟨.refl _, .refl _⟩, fun h => ⟨h.2, h.1⟩, fun h g =>
    ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

/-- **The real numbers.** -/
def Real : Type := Quotient seqSetoid

namespace Real

def mk (s : Seq) : Real := Quotient.mk seqSetoid s

theorem eq {s t : Seq} (h : Below s.f t.f) (g : Below t.f s.f) : mk s = mk t := Quotient.sound ⟨h, g⟩

theorem out (r : Real) : ∃ s, mk s = r := Quotient.exists_rep r

def le : Real → Real → Prop := Quotient.lift₂ (fun s t => Below s.f t.f) fun _ _ _ _ p q =>
  propext ⟨fun h => (p.2.trans h).trans q.1, fun h => (p.1.trans h).trans q.2⟩

def addSeq (s t : Seq) : Seq := ⟨fun n => s.f n + t.f n, by
  obtain ⟨C, hC, h⟩ := s.doubles
  obtain ⟨D, hD, g⟩ := t.doubles
  exact ⟨C + D, by omega, fun n => by have := h n; have := g n; dsimp only; omega⟩⟩

def negSeq (s : Seq) : Seq := ⟨fun n => -s.f n, by
  obtain ⟨C, hC, h⟩ := s.doubles
  exact ⟨C, hC, fun n => by have := h n; dsimp only; omega⟩⟩

def zeroSeq : Seq := ⟨fun _ => 0, 0, by omega, fun _ => by dsimp only; omega⟩

def oneSeq : Seq := ⟨pow2, 0, by omega, fun n => by show 2 * pow2 n ≤ _ ∧ _ ≤ 2 * pow2 n + 0; omega⟩

def mulSeq (s t : Seq) : Seq := ⟨s.mul t, (s.times t).doubles⟩

theorem below_add {f g f' g' : Nat → Int} (h : Below f f') (k : Below g g') :
    Below (fun n => f n + g n) fun n => f' n + g' n := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, k⟩ := k
  exact ⟨C + D, by omega, fun n => by have := h n; have := k n; dsimp only; omega⟩

theorem below_neg {f g : Nat → Int} (h : Below f g) : Below (fun n => -g n) fun n => -f n := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun n => by have := h n; dsimp only; omega⟩

theorem below_eq {f g : Nat → Int} (h : ∀ n, f n = g n) : Below f g :=
  ⟨0, by omega, fun n => by have := h n; omega⟩

def add : Real → Real → Real := Quotient.lift₂ (fun s t => mk (addSeq s t)) fun _ _ _ _ p q =>
  eq (below_add p.1 q.1) (below_add p.2 q.2)

def neg : Real → Real := Quotient.lift (fun s => mk (negSeq s)) fun _ _ p =>
  eq (below_neg p.2) (below_neg p.1)

def mul : Real → Real → Real := Quotient.lift₂ (fun s t => mk (mulSeq s t)) fun s t s' t' p q =>
  eq ((s.times t).below (s'.times t') p.1 p.2 q.1 q.2)
    ((s'.times t').below (s.times t) p.2 p.1 q.2 q.1)

theorem mul_eq {s t u : Seq} (h : Times s.f t.f u.f) : mul (mk s) (mk t) = mk u :=
  eq ((s.times t).below h (.refl _) (.refl _) (.refl _) (.refl _))
    (h.below (s.times t) (.refl _) (.refl _) (.refl _) (.refl _))

instance : Num Real where
  add := add
  mul := mul
  neg := neg
  sub a b := add a (neg b)
  le := le
  zero := mk zeroSeq
  one := mk oneSeq
  add_assoc' a b c := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b; obtain ⟨c, rfl⟩ := out c
    exact eq (below_eq fun n => Int.add_assoc _ _ _) (below_eq fun n => (Int.add_assoc _ _ _).symm)
  add_comm' a b := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b
    exact eq (below_eq fun n => Int.add_comm _ _) (below_eq fun n => Int.add_comm _ _)
  add_zero' a := by
    obtain ⟨a, rfl⟩ := out a
    exact eq (below_eq fun n => Int.add_zero _) (below_eq fun n => (Int.add_zero _).symm)
  add_neg' a := by
    obtain ⟨a, rfl⟩ := out a
    exact eq (below_eq fun n => Int.add_right_neg _) (below_eq fun n => (Int.add_right_neg _).symm)
  sub_eq' _ _ := rfl
  mul_assoc' a b c := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b; obtain ⟨c, rfl⟩ := out c
    have h := Times.assoc (p := mulSeq a b) (r := mulSeq b c) (a.times b) ((mulSeq a b).times c)
      (b.times c) (a.times (mulSeq b c))
    exact eq h.1 h.2
  mul_comm' a b := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b
    exact mul_eq (u := mulSeq b a) (b.times a).symm
  mul_one' a := by
    obtain ⟨a, rfl⟩ := out a
    refine mul_eq ⟨0, by omega, fun n => ?_⟩
    show a.f n * pow2 n ≤ a.f n * pow2 n + 0 * pow2 n ∧ a.f n * pow2 n ≤ a.f n * pow2 n + 0 * pow2 n
    omega
  mul_add' a b c := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b; obtain ⟨c, rfl⟩ := out c
    refine mul_eq (u := addSeq (mulSeq a b) (mulSeq a c)) ?_
    obtain ⟨C, hC, h⟩ := a.times b
    obtain ⟨D, hD, g⟩ := a.times c
    refine ⟨C + D, by omega, fun n => ?_⟩
    have h := h n
    have g := g n
    show (a.mul b n + a.mul c n) * pow2 n ≤ a.f n * (b.f n + c.f n) + (C + D) * pow2 n ∧
      a.f n * (b.f n + c.f n) ≤ (a.mul b n + a.mul c n) * pow2 n + (C + D) * pow2 n
    rw [Int.add_mul, Int.add_mul, Int.mul_add]
    omega
  le_total' a b := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b
    exact below_total a b
  le_trans' a b c := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b; obtain ⟨c, rfl⟩ := out c
    exact Below.trans
  le_antisymm' a b := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b
    exact eq
  add_le' a b c := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b; obtain ⟨c, rfl⟩ := out c
    exact fun h => below_add h (.refl _)
  mul_pos' a b := by
    obtain ⟨a, rfl⟩ := out a; obtain ⟨b, rfl⟩ := out b
    intro ha hb h
    obtain ⟨N, S, hS, p⟩ := Seq.grows ha
    obtain ⟨M, U, hU, q⟩ := Seq.grows hb
    obtain ⟨C, hC, h⟩ : Below (a.mul b) fun _ => 0 := h
    obtain ⟨D, hD, t⟩ := a.times b
    obtain ⟨n, hn, big⟩ := pow2_unbounded (S * U * (C + D)) (N + M)
    have p := p n (by omega)
    have q := q n (by omega)
    have t := (t n).2
    have h := h n
    dsimp only at h
    have T := pow2_pos n
    have x := Int.mul_le_mul p.1 q.1 (by omega) (by omega)
    have SU := Int.mul_nonneg (by omega : 0 ≤ S) (by omega : 0 ≤ U)
    have y := Int.mul_le_mul_of_nonneg_left t SU
    have z := Int.mul_le_mul_of_nonneg_right (by omega : a.mul b n ≤ C) (by omega : 0 ≤ pow2 n)
    have z := Int.mul_le_mul_of_nonneg_left z SU
    exact Int.not_le.2 big (cancel (by zlin) T)
  zero_ne_one' h := by
    obtain ⟨C, hC, h⟩ : Below pow2 fun _ => 0 := (Quotient.exact h).2
    obtain ⟨n, _, big⟩ := pow2_unbounded C 0
    have := h n
    dsimp only at this
    omega

open Classical in
/-- Positive numbers have an inverse. -/
theorem inverse_pos {a : Real} (h : ¬ a ≤ 0) : ∃ b : Real, a * b = 1 := by
  obtain ⟨a, rfl⟩ := out a
  have h : ¬ Below a.f fun _ => 0 := h
  obtain ⟨N, S, hS, p⟩ := Seq.grows h
  obtain ⟨K, hK, k⟩ := a.size
  obtain ⟨C, hC, c⟩ := a.doubles
  let g : Nat → Int := fun n => if N ≤ n then pow2 n * pow2 n / a.f n else 0
  have late : ∀ n, N ≤ n → g n * a.f n ≤ pow2 n * pow2 n ∧ pow2 n * pow2 n ≤ g n * a.f n + a.f n ∧
      0 ≤ g n ∧ g n ≤ S * pow2 n := by
    intro n hn
    have q := p n hn
    have T := pow2_pos n
    have e : g n = pow2 n * pow2 n / a.f n := if_pos hn
    have x := Int.ediv_add_emod (pow2 n * pow2 n) (a.f n)
    have y := Int.emod_nonneg (pow2 n * pow2 n) (by omega : a.f n ≠ 0)
    have z := Int.emod_lt_of_pos (pow2 n * pow2 n) (by omega : 0 < a.f n)
    rw [← e, Int.mul_comm (a.f n)] at x
    have TT := Int.mul_nonneg (by omega : 0 ≤ pow2 n) (by omega : 0 ≤ pow2 n)
    have pos : 0 ≤ g n := by
      rw [e]
      exact Int.ediv_nonneg TT (by omega)
    refine ⟨by omega, by omega, pos, cancel (T := a.f n) ?_ q.2⟩
    have w := Int.mul_le_mul_of_nonneg_right q.1 (by omega : 0 ≤ pow2 n)
    have v : g n * a.f n ≤ pow2 n * pow2 n := by omega
    zlin
  have early : ∀ n, ¬ N ≤ n → g n = 0 := fun n hn => if_neg hn
  have doubles : ∃ C : Int, 0 ≤ C ∧ ∀ n, g (n + 1) ≤ 2 * g n + C ∧ 2 * g n ≤ g (n + 1) + C := by
    have n1 := Int.mul_nonneg hC (by omega : 0 ≤ S)
    have n2 := Int.mul_nonneg (by omega : 0 ≤ 2 * K + C * S) (by omega : 0 ≤ S)
    have n3 := Int.mul_nonneg (by omega : 0 ≤ S) (by have := pow2_pos N; omega : 0 ≤ pow2 N)
    refine ⟨(2 * K + C * S) * S + S * pow2 N, by omega, fun n => ?_⟩
    have T := pow2_pos n
    by_cases hn : N ≤ n
    · obtain ⟨u1, u2, u3, u4⟩ := late n hn
      obtain ⟨v1, v2, v3, v4⟩ := late (n + 1) (by omega)
      have q := p n hn
      have k0 := k n
      have k1 := k (n + 1)
      have c := c n
      have e : pow2 (n + 1) = 2 * pow2 n := rfl
      rw [e] at v1 v2 v4 k1
      have w := mul_size (by omega : -(S * (2 * pow2 n)) ≤ g (n + 1)) v4
        (y := a.f (n + 1) - 2 * a.f n) (Y := C) (by omega) (by omega)
      have r := Int.mul_le_mul_of_nonneg_left q.1 (by omega : 0 ≤ 2 * K + C * S)
      have key : (g (n + 1) - 2 * g n) * a.f n ≤ ((2 * K + C * S) * S) * a.f n ∧
          (2 * g n - g (n + 1)) * a.f n ≤ ((2 * K + C * S) * S) * a.f n := by
        constructor
        · zlin
        · zlin
      have k1 := cancel key.1 q.2
      have k2 := cancel key.2 q.2
      omega
    · rw [early n hn]
      by_cases hm : N ≤ n + 1
      · obtain ⟨_, _, v3, v4⟩ := late (n + 1) hm
        have : n + 1 = N := by omega
        rw [this] at v3 v4 ⊢
        omega
      · rw [early _ hm]
        omega
  refine ⟨mk ⟨g, doubles⟩, ?_⟩
  have one : (1 : Real) = mk oneSeq := one_eq
  rw [one]
  refine mul_eq (s := a) (t := ⟨g, doubles⟩) (u := oneSeq) ⟨K + pow2 N, by have := pow2_pos N; omega,
    fun n => ?_⟩
  have T := pow2_pos n
  have TN := pow2_pos N
  have n1 := Int.mul_nonneg hK (by omega : 0 ≤ pow2 n)
  have n2 := Int.mul_nonneg (by omega : 0 ≤ pow2 N) (by omega : 0 ≤ pow2 n)
  show pow2 n * pow2 n ≤ a.f n * g n + (K + pow2 N) * pow2 n ∧
    a.f n * g n ≤ pow2 n * pow2 n + (K + pow2 N) * pow2 n
  rw [Int.mul_comm (a.f n), Int.add_mul]
  by_cases hn : N ≤ n
  · obtain ⟨u1, u2, u3, u4⟩ := late n hn
    have k := k n
    omega
  · rw [early n hn]
    have := Int.mul_le_mul_of_nonneg_right (pow2_mono (by omega : n ≤ N)) (by omega : 0 ≤ pow2 n)
    have TT := Int.mul_nonneg (by omega : 0 ≤ pow2 n) (by omega : 0 ≤ pow2 n)
    omega

theorem inverse {a : Real} (h : a ≠ 0) : ∃ b : Real, a * b = 1 := by
  by_cases p : a ≤ 0
  · have q : ¬ -a ≤ 0 := fun q => h (by lin)
    obtain ⟨b, e⟩ := inverse_pos q
    exact ⟨-b, by rw [← e]; ring⟩
  · exact inverse_pos p

open Classical in
noncomputable instance : Fld Real where
  inv a := if h : ∃ b : Real, a * b = 1 then choose h else 0
  mul_inv' a h := by
    dsimp only
    rw [dif_pos (inverse h)]
    exact choose_spec (inverse h)

/-- The fraction `m / 2 ^ n` is not above `s`. -/
def Under (m : Int) (n : Nat) (f : Nat → Int) : Prop :=
  ∃ C : Int, ∀ k, m * pow2 k ≤ f (n + k) + C

theorem Under.mono {m : Int} {n : Nat} {f g : Nat → Int} (h : Under m n f) (b : Below f g) :
    Under m n g := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, _, b⟩ := b
  exact ⟨C + D, fun k => by have := h k; have := b (n + k); omega⟩

theorem Under.bound (u : Seq) : ∃ C : Int, 0 ≤ C ∧ ∀ m n, Under m n u.f → m ≤ u.f n + C := by
  obtain ⟨C, hC, h⟩ := u.ahead
  refine ⟨C, hC, fun m n ⟨D, d⟩ => Int.not_lt.1 fun c => ?_⟩
  obtain ⟨k, _, big⟩ := pow2_unbounded D 0
  have a := d k
  have b := (h n k).2
  have := Int.mul_le_mul_of_nonneg_right (by omega : u.f n + C + 1 ≤ m)
    (by have := pow2_pos k; omega : 0 ≤ pow2 k)
  rw [Int.add_mul (u.f n + C)] at this
  omega

theorem under_self (s : Seq) : ∃ C : Int, 0 ≤ C ∧ ∀ n, Under (s.f n - C) n s.f := by
  obtain ⟨C, hC, h⟩ := s.ahead
  exact ⟨C, hC, fun n => ⟨0, fun k => by have := (h n k).1; omega⟩⟩

theorem Under.finer {m : Int} {n : Nat} {f : Nat → Int} (h : Under m n f) : Under (2 * m) (n + 1) f := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun k => ?_⟩
  have := h (k + 1)
  have e : m * pow2 (k + 1) = 2 * m * pow2 k := by
    show m * (2 * pow2 k) = _
    rw [Int.mul_left_comm, Int.mul_assoc]
  rw [e, (by omega : n + (k + 1) = n + 1 + k)] at this
  exact this

theorem Under.coarser {x : Int} {n : Nat} {f : Nat → Int} (h : Under x (n + 1) f) :
    Under (x / 2) n f := by
  obtain ⟨C, h⟩ := h
  refine ⟨C.natAbs + (x / 2 - f n).natAbs, fun k => ?_⟩
  cases k with
  | zero =>
    show x / 2 * 1 ≤ f n + _
    omega
  | succ k =>
    have a := h k
    rw [(by omega : n + 1 + k = n + (k + 1))] at a
    have b := Int.mul_le_mul_of_nonneg_right (by omega : 2 * (x / 2) ≤ x)
      (by have := pow2_pos k; omega : 0 ≤ pow2 k)
    show x / 2 * (2 * pow2 k) ≤ _
    rw [Int.mul_left_comm, ← Int.mul_assoc]
    omega

/-- A set of whole numbers with a member and an upper bound has a greatest member. This lemma is
copied from `GridMotion.lean`. -/
theorem greatest {Q : Int → Prop} (some : ∃ n, Q n) (bound : ∃ b, ∀ n, Q n → n ≤ b) :
    ∃ n, Q n ∧ ∀ m, Q m → m ≤ n := by
  obtain ⟨n, hn⟩ := some
  obtain ⟨b, hb⟩ := bound
  have climb : ∀ (k : Nat) (n : Int), Q n → b ≤ n + k → ∃ n, Q n ∧ ∀ m, Q m → m ≤ n := by
    intro k
    induction k with
    | zero => exact fun n hn h => ⟨n, hn, fun m hm => by have := hb m hm; omega⟩
    | succ k ih =>
      intro n hn h
      by_cases c : ∃ m, Q m ∧ n < m
      · obtain ⟨m, hm, nm⟩ := c
        exact ih m hm (by omega)
      · exact ⟨n, hn, fun m hm => Int.not_lt.1 fun i => c ⟨m, hm, i⟩⟩
  exact climb (b - n).toNat n hn (by have := Int.self_le_toNat (b - n); omega)

theorem has_sup (S : Real → Prop) (some : ∃ t, S t) (bound : ∃ u, ∀ t, S t → t ≤ u) :
    ∃ m, (∀ t, S t → t ≤ m) ∧ ∀ u, (∀ t, S t → t ≤ u) → m ≤ u := by
  let Q : Nat → Int → Prop := fun n x => ∃ s, S (mk s) ∧ Under x n s.f
  have cap : ∀ u : Seq, (∀ t, S t → t ≤ mk u) → ∃ C : Int, 0 ≤ C ∧ ∀ n x, Q n x → x ≤ u.f n + C := by
    intro u hu
    obtain ⟨C, hC, h⟩ := Under.bound u
    exact ⟨C, hC, fun n x ⟨s, hs, k⟩ => h x n (k.mono (hu _ hs))⟩
  have top : ∀ n, ∃ x, Q n x ∧ ∀ y, Q n y → y ≤ x := by
    intro n
    obtain ⟨t, ht⟩ := some
    obtain ⟨s, rfl⟩ := out t
    obtain ⟨u, hu⟩ := bound
    obtain ⟨u, rfl⟩ := out u
    obtain ⟨C, _, h⟩ := under_self s
    obtain ⟨D, _, d⟩ := cap u hu
    exact greatest ⟨_, s, ht, h n⟩ ⟨_, d n⟩
  let m : Nat → Int := fun n => Classical.choose (top n)
  have hm : ∀ n, Q n (m n) ∧ ∀ y, Q n y → y ≤ m n := fun n => Classical.choose_spec (top n)
  let M : Seq := ⟨m, 1, by omega, fun n => by
    obtain ⟨⟨s, hs, h⟩, _⟩ := hm n
    obtain ⟨⟨t, ht, g⟩, _⟩ := hm (n + 1)
    have a := (hm (n + 1)).2 _ ⟨s, hs, h.finer⟩
    have b := (hm n).2 _ ⟨t, ht, g.coarser⟩
    omega⟩
  refine ⟨mk M, fun t ht => ?_, fun u hu => ?_⟩
  · obtain ⟨s, rfl⟩ := out t
    obtain ⟨C, hC, h⟩ := under_self s
    exact ⟨C, hC, fun n => by
      have := (hm n).2 _ ⟨s, ht, h n⟩
      show s.f n ≤ m n + C
      omega⟩
  · obtain ⟨u, rfl⟩ := out u
    obtain ⟨C, hC, h⟩ := cap u hu
    exact ⟨C, hC, fun n => h n _ (hm n).1⟩

/-- **The real numbers are an ordered field without gaps.** -/
noncomputable instance : RealField Real where
  sup := has_sup

end Real

/-! ## From solids to cells

These two lemmas are for parts of any shape that slide, tilt or turn. A list `name` of pairs of
pieces is given, and every pair has finitely many cells. If the cells of a pair hold every position in
which its pieces are apart, the map holds every legal position. If the pieces are apart in every cell,
every position of the map is legal. With both, the map is the legal space. -/

section
variable {R : Type} [Fld R] {A P I X Q C : Type} [Listed A] {pieces : P → List I}
  {piece : X → I → (A → R) → Prop} {cells : Q → List C} {cell : Q → C → X → Prop}
  {name : Q → (P × I) × (P × I)}

theorem solids_outer (closed : ∀ x i, Closed (piece x i))
    (only : ∀ k, (name k).1.1 ≠ (name k).2.1 ∧ (name k).1.2 ∈ pieces (name k).1.1 ∧
      (name k).2.2 ∈ pieces (name k).2.1)
    (cut : ∀ k x, Apart (piece x (name k).1.2) (piece x (name k).2.2) → ∃ c, c ∈ cells k ∧ cell k c x)
    (x : X) (legal : ∀ p q, p ≠ q → Apart (Union (piece x) (pieces p)) (Union (piece x) (pieces q))) :
    Space cells cell x := fun k =>
  cut k x ((solids_apart pieces piece closed x).1 legal _ _ (only k).1 _ (only k).2.1 _ (only k).2.2)

theorem solids_inner (closed : ∀ x i, Closed (piece x i))
    (every : ∀ p q, p ≠ q → ∀ i, i ∈ pieces p → ∀ j, j ∈ pieces q →
      ∃ k, name k = ((p, i), (q, j)) ∨ name k = ((q, j), (p, i)))
    (cut : ∀ k x c, c ∈ cells k → cell k c x → Apart (piece x (name k).1.2) (piece x (name k).2.2))
    (x : X) (h : Space cells cell x) :
    ∀ p q, p ≠ q → Apart (Union (piece x) (pieces p)) (Union (piece x) (pieces q)) := by
  refine (solids_apart pieces piece closed x).2 fun p q n i hi j hj => ?_
  obtain ⟨k, e | e⟩ := every p q n i hi j hj
  · obtain ⟨c, m, r⟩ := h k
    have := cut k x c m r
    rwa [e] at this
  · obtain ⟨c, m, r⟩ := h k
    have := cut k x c m r
    rw [e] at this
    exact fun ⟨z, a, b⟩ => this ⟨z, b, a⟩

/-- **A separating plane keeps two pieces apart.** One piece lies on one side of a plane and the other
piece on the other side. The direction `v` shows that the plane is a real plane, with a weight that
is not zero. This is how a cell for two convex pieces is checked, also when they are tilted. -/
theorem plane_apart {B C : (A → R) → Prop} (w : List (A × R)) (c : R) {v : A → R}
    (real : 0 < weigh w v) (one : ∀ z, B z → weigh w z ≤ c) (other : ∀ z, C z → c ≤ weigh w z) :
    Apart B C := by
  rintro ⟨z, ⟨e, he, g⟩, ⟨e', he', g'⟩⟩
  have shift : ∀ e : R, 0 < e → ∃ d : R, 0 < d ∧ ∀ a, Near e (v a * 0) (v a * d) ∧
      Near e (v a * 0) (v a * -d) := by
    intro e he
    obtain ⟨d, hd, h⟩ := all_small
      (Q := fun a d => ∀ s t, Near d s t → Near e (v a * s) (v a * t)) (Listed.all : List A)
      (fun _ _ _ q de s t n => q s t (n.mono de)) fun a _ => scale_near (v a) he
    have h2 := two_half d
    have hp := half_pos hd
    exact ⟨half d, hp, fun a => ⟨h a (Listed.mem a) _ _ ⟨by lin, by lin⟩,
      h a (Listed.mem a) _ _ ⟨by lin, by lin⟩⟩⟩
  obtain ⟨d, hd, h⟩ := shift e he
  obtain ⟨d', hd', h'⟩ := shift e' he'
  have move : ∀ t : R, weigh w (fun a => 1 * z a + t * v a) = weigh w z + t * weigh w v := fun t => by
    rw [weigh_mix]
    ring
  have p := one _ (g (fun a => 1 * z a + d * v a) fun a => by
    obtain ⟨⟨x, y⟩, _⟩ := h a
    exact ⟨by lin, by lin⟩)
  have q := other _ (g' (fun a => 1 * z a + -d' * v a) fun a => by
    obtain ⟨_, x, y⟩ := h' a
    exact ⟨by lin, by lin⟩)
  rw [move] at p q
  have u := mul_pos hd real
  have u' := mul_pos hd' real
  lin

end

/-! ## Two small puzzles, checked by the kernel

The program runs inside Lean here. A tray holds two square blocks of side 1. In a tray of length 3
and width 1 they cannot change their order. In a tray of length 2 and width 2 they can trade places. The
statements are about continuous motion with real numbers. -/

section Examples

open Lean Elab Tactic in
/-- Proves `t = true` or `t = false` by asking the kernel to compute `t`. -/
elab "compute" : tactic => do
  let goal ← getMainGoal
  let some (_, _, b) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "compute"
  goal.assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) b)
  replaceMainGoal []

/-- A box in the plane from `(a, c)` to `(b, d)`. -/
def flat (a b c d : Int) (h : a < b ∧ c < d := by decide) : Box Bool :=
  ⟨fun i => cond i c a, fun i => cond i d b, fun i => match i with | false => h.1 | true => h.2⟩

/-- The names of the parts: the tray and two blocks. -/
inductive Piece
  | tray
  | red
  | blue
deriving DecidableEq

instance : Listed Piece := ⟨[.tray, .red, .blue], fun p => by cases p <;> simp⟩
instance : Listed Bool := ⟨[false, true], fun p => by cases p <;> simp⟩

/-- A tray of inner length `l` and inner width `w` with two unit squares. -/
def twoBlocks (walls : List (Box Bool)) : BoxPuzzle Piece Bool where
  boxes | .tray => walls | _ => [flat 0 1 0 1]
  fixed | .tray => true | _ => false
  shave _ := 0

def narrow : BoxPuzzle Piece Bool :=
  twoBlocks [flat (-1) 0 (-1) 2, flat 3 4 (-1) 2, flat (-1) 4 (-1) 0, flat (-1) 4 1 2]

def square : BoxPuzzle Piece Bool :=
  twoBlocks [flat (-1) 0 (-1) 3, flat 2 3 (-1) 3, flat (-1) 3 (-1) 0, flat (-1) 3 2 3]

/-- Red at the left end, blue one unit to the right. -/
def seat : Piece × Bool → Int
  | (.blue, false) => 1
  | _ => 0

/-- Blue is at least one unit to the left of red. -/
def traded : List (Diff (Piece × Bool)) := [⟨some (.blue, false), some (.red, false), -1, 0⟩]

theorem narrow_program : decideGoal narrow.demands 0 seat traded = false := by compute

theorem square_program : decideGoal square.demands 0 seat traded = true := by compute

/-- In the narrow tray no continuous motion trades the blocks. -/
theorem narrow_stays : ¬ ∃ y : Piece × Bool → Real, Meets (num 0) traded y ∧
    Joined (narrow.Legal (num 0)) (fun k => num (seat k)) y := fun h => by
  have := (box_puzzle_decided narrow 0 narrow.thick_zero seat traded).2 h
  rw [narrow_program] at this
  exact nomatch this

/-- In the square tray a continuous motion trades them. There is no room to spare. -/
theorem square_trades : ∃ y : Piece × Bool → Real, Meets (num 0) traded y ∧
    Joined (square.Legal (num 0)) (fun k => num (seat k)) y :=
  (box_puzzle_decided square 0 square.thick_zero seat traded).1 square_program

end Examples

end PartsMap

#print axioms PartsMap.chain_of_time
#print axioms PartsMap.unit_unsplit
#print axioms PartsMap.chain_of_motion
#print axioms PartsMap.joined_iff_chain
#print axioms PartsMap.single_flips
#print axioms PartsMap.search_finishes
#print axioms PartsMap.search_exact
#print axioms PartsMap.outer_blocks
#print axioms PartsMap.inner_solves
#print axioms PartsMap.trust_region
#print axioms PartsMap.trust_blocks
#print axioms PartsMap.union_apart
#print axioms PartsMap.brick_apart
#print axioms PartsMap.solids_outer
#print axioms PartsMap.solids_inner
#print axioms PartsMap.plane_apart
#print axioms PartsMap.legal_iff_map
#print axioms PartsMap.box_puzzle_decided
#print axioms PartsMap.joined_same
#print axioms PartsMap.critical_gap
#print axioms PartsMap.box_critical_gap
#print axioms PartsMap.steps_are_cycles
#print axioms PartsMap.worn_down
#print axioms PartsMap.Real.instRealField
#print axioms PartsMap.narrow_stays
#print axioms PartsMap.square_trades
