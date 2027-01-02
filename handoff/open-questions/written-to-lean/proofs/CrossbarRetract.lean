-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import CrossbarGrid
import PlatePaths
/-!
The space of all sliding poses shrinks onto the grid cells with legal corners.

Take bars on straight tracks with places one pitch apart, as in CrossbarGrid.lean. Two bars may not
both be closer than `r` to two places that the rules forbid together. All positions between the
places are allowed as long as this does not happen. For `1/2 < r <= 1` this space of poses is thicker
than the grid. This file gives a motion of the whole space into itself that ends in the grid. It
takes every pose into a grid cell all of whose corners are legal, it never leaves the allowed poses,
and it does not move any pose that is already in such a cell. By the usual theory the two spaces then
have the same pieces, the same loops and the same holes. For pieces and loops the proof is here.

Everything is about real numbers. `Real` is the line of GridMotion.lean. `Fits` and `Turning` are the
allowed poses of CrossbarGrid.lean, without and with wheels. Convergence along a `Filter` is that of
PlateHomotopy.lean, and `Path` and `Same` are those of PlatePaths.lean. `Same` says that one path can
be deformed continuously into the other while both ends stay fixed.

What is proved:

* `grid_retract`: for `1/2 < r <= 1` the allowed poses for the radius `r` have a strong deformation
  retraction onto the allowed poses for the radius 1.
* `corners_legal`: the allowed poses for the radius 1 are exactly the grid cells with legal corners.
* `wheel_retract`, `cells_legal`: the same when some bars are wheels. A wheel is measured with its
  full turns. The deformation treats two poses that differ by full turns alike, so it is also one of
  the poses without the turns.
* `Retraction.every_path`, `Retraction.same_paths`: every path between two poses of the cells can be
  deformed into the cells with fixed ends. Two paths in the cells can be deformed into each other
  among all allowed poses exactly when this is possible inside the cells. With equal ends this is a
  statement about loops.

How the proof works. The overlap of a bar with a place is one minus their distance, and zero if this
is negative. The depth of a pose is the largest number `d` such that in some forbidden pair both bars
have an overlap of at least `d`. A pose is in a grid cell with legal corners exactly when its depth is
zero, and an allowed pose has a depth of at most `1 - r`, which is less than one half. Now push every
bar toward its nearest place. A bar that is at most `d` away arrives there, and a bar in the middle
of a cell does not move. In every forbidden pair one of the two bars has an overlap of at most `d`.
It is at most `d` away from the other end of its cell, so it arrives there and its overlap becomes
zero. On the way the strength of the push grows from 0 to `d`. The push needs differences and
multiples of real numbers, and these are built here from fractions (`minus`, `times`).

What is not covered. The radius is the same at all places. For bumps of unequal width and for
collision sets of other shapes CrossbarGrid.lean says which poses can be reached, and the retraction
has a written proof only. Parts are ideal and move separately. The retraction can change distances.
The file does not translate paths in the cells into lists of steps.

See research/universal/crossbar_retract.md.
-/
namespace CrossbarRetract
open GridMotion GridMotion.Line GridMotion.Continuum PlateHomotopy
open CrossbarGrid (lt_trans shift_lt mark_lt le_mark below_next lt_mark InRange Close Reads Turning
  Fits close_back neg_mark_le)
open PlatePaths (Region Path Same)
open SlidingPlates (Stroke)
open PairGates (Machine)
noncomputable section

section
variable {I J K S : Type}

/-! ### Differences and multiples of real numbers -/

/-- The fraction `n / D` is below `r`, for a positive whole number `D`. -/
def At (r : Real) (n : Int) (D : Nat) : Prop := r.below n (D - 1)

theorem At.down {r : Real} {m n : Int} {C D : Nat} (hC : 0 < C) (hD : 0 < D) (i : At r n D)
    (h : m * D ≤ n * C) : At r m C := by
  refine r.down ?_ i
  rw [(by omega : ((D - 1 : Nat) : Int) + 1 = D), (by omega : ((C - 1 : Nat) : Int) + 1 = C)]
  exact h

theorem at_below {r : Real} {n : Int} {d : Nat} : At r n (d + 1) ↔ r.below n d := Iff.rfl

theorem At.up {r : Real} {n : Int} {D : Nat} (hD : 0 < D) (h : At r n D) :
    ∃ (m : Int) (C : Nat), 0 < C ∧ n * C < m * D ∧ At r m C := by
  obtain ⟨m, c, i, j⟩ := r.up h
  rw [(by omega : ((D - 1 : Nat) : Int) + 1 = D)] at i
  exact ⟨m, c + 1, by omega, i, j⟩

theorem two_cast : ((2 : Nat) : Int) = 2 := rfl

/-- Products of fractions are compared after the factors are put in one order. -/
macro "order" : tactic => `(tactic| simp only [Int.ofNat_mul, Int.ofNat_add, Int.mul_add, Int.add_mul,
  Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.one_mul, Int.mul_one,
  Int.ofNat_one, two_cast] at *)

/-- Two sides agree after multiplying out. -/
macro "expand" : tactic => `(tactic| (order <;> omega))

theorem eq_le {a b : Int} (h : a = b) : a ≤ b := h ▸ Int.le_refl a

theorem scale {a b : Int} {k : Nat} (h : a ≤ b) : a * k ≤ b * k :=
  Int.mul_le_mul_of_nonneg_right h (by omega)

theorem scale_lt {a b : Int} {k : Nat} (pos : 0 < k) (h : a < b) : a * k < b * k :=
  Int.mul_lt_mul_of_pos_right h (by omega)

/-- The difference `a - b`. A fraction `q` is below it when some fraction `p` that is not below `b`
has `q + p` below `a`. -/
def minus (a b : Real) : Real where
  below n d := ∃ (k : Nat) (m : Int), 0 < k ∧ ¬ At b m (k * (d + 1)) ∧ At a (n * k + m) (k * (d + 1))
  down {m n c d} h i := by
    obtain ⟨k, p, pos, u, v⟩ := i
    have P : 0 < k * (d + 1) := Nat.mul_pos pos (by omega)
    have P' : 0 < k * (d + 1) * (c + 1) := Nat.mul_pos P (by omega)
    refine ⟨k * (d + 1), p * (c + 1), P, fun w => u (w.down P P' ?_), v.down P' P ?_⟩
    · apply eq_le
      expand
    · have := scale (k := k) h
      have : m * ((k * (d + 1) : Nat) : Int) + p * (c + 1) ≤ (n * k + p) * (c + 1) := by
        order
        omega
      have := scale (k := k * (d + 1)) this
      refine Int.le_trans this (eq_le ?_)
      expand
  up {n d} h := by
    obtain ⟨k, p, pos, u, v⟩ := h
    have P : 0 < k * (d + 1) := Nat.mul_pos pos (by omega)
    obtain ⟨m, C, hC, i, j⟩ := v.up P
    have P' : 0 < k * (d + 1) * C := Nat.mul_pos P hC
    refine ⟨m * ((k * (d + 1) : Nat) : Int) - p * C, k * (d + 1) * C - 1, ?_, 1, p * C, by omega, ?_, ?_⟩
    · rw [(by omega : ((k * (d + 1) * C - 1 : Nat) : Int) + 1 = (k * (d + 1) * C : Nat))]
      have : n * ((k : Int) * C) < m * ((k * (d + 1) : Nat) : Int) - p * C := by
        rw [Int.add_mul, Int.mul_assoc] at i
        omega
      have := scale_lt (k := d + 1) (by omega) this
      refine Int.lt_of_le_of_lt (eq_le ?_) this
      expand
    · rw [(by omega : 1 * (k * (d + 1) * C - 1 + 1) = k * (d + 1) * C)]
      intro w
      refine u (w.down P P' (eq_le ?_))
      expand
    · rw [(by omega : 1 * (k * (d + 1) * C - 1 + 1) = k * (d + 1) * C)]
      refine j.down P' hC (eq_le ?_)
      rw [Int.ofNat_one, Int.mul_one, Int.sub_add_cancel]
      expand
  some := by
    obtain ⟨n, d, h⟩ := a.some
    obtain ⟨m, c, i⟩ := b.bound
    have P : 0 < (d + 1) * (c + 1) := Nat.mul_pos (by omega) (by omega)
    refine ⟨n * (c + 1 : Nat) - m * (d + 1 : Nat), (d + 1) * (c + 1) - 1, 1, m * (d + 1 : Nat),
      by omega, fun w => i (w.down (r := b) (C := c + 1) (by omega) ?_ ?_), At.down (D := d + 1) ?_ (by omega) h ?_⟩
    · omega
    · rw [(by omega : 1 * ((d + 1) * (c + 1) - 1 + 1) = (d + 1) * (c + 1))]
      apply eq_le
      expand
    · omega
    · rw [(by omega : 1 * ((d + 1) * (c + 1) - 1 + 1) = (d + 1) * (c + 1)), Int.ofNat_one,
        Int.mul_one, Int.sub_add_cancel]
      apply eq_le
      expand
  bound := by
    obtain ⟨n, d, h⟩ := a.bound
    obtain ⟨m, c, i⟩ := b.some
    have P : 0 < (d + 1) * (c + 1) := Nat.mul_pos (by omega) (by omega)
    refine ⟨n * (c + 1 : Nat) - m * (d + 1 : Nat), (d + 1) * (c + 1) - 1, ?_⟩
    rintro ⟨k, p, pos, u, v⟩
    have e : (d + 1) * (c + 1) - 1 + 1 = (d + 1) * (c + 1) := by omega
    rw [e] at u v
    have P' : 0 < k * ((d + 1) * (c + 1)) := Nat.mul_pos pos P
    have big : m * ((k * (d + 1) : Nat) : Int) < p := by
      refine Int.not_le.1 fun w => u (At.down (D := c + 1) P' (by omega) i ?_)
      have := scale (k := c + 1) w
      refine Int.le_trans this (eq_le ?_)
      expand
    refine h (v.down (C := d + 1) (by omega) P' ?_)
    have : n * ((k * (c + 1) : Nat) : Int) ≤
        (n * (c + 1 : Nat) - m * (d + 1 : Nat)) * k + p := by
      order
      omega
    have := scale (k := d + 1) this
    refine Int.le_trans (eq_le ?_) this
    expand

end

section
variable {I J K S : Type}

theorem not_at_zero {D : Nat} : ¬ At (zero : Real) 0 D := fun h => by
  have h : (0 : Int) * ((0 : Nat) + 1) < 0 * (((D - 1 : Nat) : Int) + 1) := h
  omega

theorem at_zero {n : Int} {D : Nat} : At (zero : Real) n D ↔ n < 0 := by
  constructor
  · intro h
    have h : n * ((0 : Nat) + 1) < 0 * (((D - 1 : Nat) : Int) + 1) := h
    omega
  · intro h
    show n * ((0 : Nat) + 1) < 0 * (((D - 1 : Nat) : Int) + 1)
    omega

theorem at_mono {a b : Real} (h : le a b) {n : Int} {D : Nat} (i : At a n D) : At b n D := h n _ i

theorem minus_mono {a a' b b' : Real} (h : le a a') (i : le b' b) :
    le (minus a b) (minus a' b') := fun _ _ ⟨k, p, pos, u, v⟩ =>
  ⟨k, p, pos, fun w => u (at_mono i w), at_mono h v⟩

theorem le_minus_zero (a : Real) : le a (minus a zero) := fun n d h =>
  ⟨1, 0, by omega, not_at_zero, by
    rw [Nat.one_mul, Int.ofNat_one, Int.mul_one, Int.add_zero]
    exact h⟩

/-- A difference is at most zero when nothing is left. -/
theorem minus_le_zero {a b : Real} (h : le a b) : le (minus a b) zero := by
  rintro n d ⟨k, p, pos, u, v⟩
  have P : 0 < k * (d + 1) := Nat.mul_pos pos (by omega)
  refine (at_zero (D := d + 1)).2 (Int.not_le.1 fun w => u ((at_mono h v).down P P ?_))
  refine scale ?_
  have := Int.mul_nonneg w (by omega : (0 : Int) ≤ k)
  omega

/-- A difference is positive when something is left. -/
theorem minus_pos {a b : Real} (h : lt b a) : lt zero (minus a b) := fun no => by
  obtain ⟨n, d, i, j⟩ : ∃ n d, a.below n d ∧ ¬ b.below n d := Classical.byContradiction fun c =>
    h fun n d i => Classical.byContradiction fun j => c ⟨n, d, i, j⟩
  have : (minus a b).below 0 d := ⟨1, n, by omega, by rw [Nat.one_mul]; exact j, by
    rw [Nat.one_mul, Int.zero_mul, Int.zero_add]
    exact i⟩
  exact not_at_zero (D := d + 1) (no 0 d this)

/-- Every real number lies between two neighboring fractions with the denominator `D`. -/
theorem grid_near (r : Real) {D : Nat} (hD : 0 < D) : ∃ m : Int, At r m D ∧ ¬ At r (m + 1) D := by
  obtain ⟨m, hm, top⟩ := Real.greatest (Q := fun m => At r m D) (by
    obtain ⟨n, d, h⟩ := r.some
    have h : At r n (d + 1) := h
    refine ⟨n.natAbs * -D, h.down hD (by omega) ?_⟩
    have a : -(n.natAbs : Int) ≤ n := by omega
    have b : -(n.natAbs : Int) * (d + 1) ≤ -(n.natAbs : Int) := by
      have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ d + 1)
        (by omega : (0 : Int) ≤ n.natAbs)
      rw [Int.neg_mul]
      omega
    have := scale (k := D) (Int.le_trans b a)
    refine Int.le_trans (eq_le ?_) this
    rw [Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.ofNat_add, Int.mul_right_comm]
    rfl) (by
    obtain ⟨n, d, h⟩ := r.bound
    refine ⟨n.natAbs * D, fun m hm => Int.not_lt.1 fun c => h (hm.down (C := d + 1) (by omega) hD ?_)⟩
    have a : n * D ≤ n.natAbs * D := scale (by omega)
    have nn : (0 : Int) ≤ n.natAbs * D := Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ ((d + 1 : Nat) : Int))
      (by omega : 0 ≤ m)
    omega)
  exact ⟨m, hm, fun c => by have := top _ c; omega⟩

theorem lt_cut {a b : Real} (h : lt b a) : ∃ (n : Int) (D : Nat), 0 < D ∧ At a n D ∧ ¬ At b n D :=
  Classical.byContradiction fun c => h fun n d i => Classical.byContradiction fun j =>
    c ⟨n, d + 1, by omega, i, j⟩

theorem cut_lt {a b : Real} {n : Int} {D : Nat} (i : At a n D) (j : ¬ At b n D) : lt b a :=
  fun c => j (c _ _ i)

/-- The fraction `n / D` as a real number. -/
def fracAt (n : Int) (D : Nat) : Real := .frac n (D - 1)

theorem at_frac {n m : Int} {C D : Nat} (hC : 0 < C) (hD : 0 < D) :
    At (fracAt n D) m C ↔ m * D < n * C := by
  unfold At fracAt
  show m * (((D - 1 : Nat) : Int) + 1) < n * (((C - 1 : Nat) : Int) + 1) ↔ _
  rw [(by omega : ((D - 1 : Nat) : Int) + 1 = D), (by omega : ((C - 1 : Nat) : Int) + 1 = C)]

theorem frac_below {r : Real} {n : Int} {D : Nat} (hD : 0 < D) (h : At r n D) :
    lt (fracAt n D) r :=
  cut_lt h fun c => Int.lt_irrefl _ ((at_frac hD hD).1 c)

theorem below_frac {r : Real} {m n : Int} {D : Nat} (hD : 0 < D) (h : ¬ At r m D) (l : m < n) :
    lt r (fracAt n D) :=
  cut_lt ((at_frac hD hD).2 (scale_lt hD l)) h

theorem at_of_lt {r : Real} {n : Int} {D : Nat} (hD : 0 < D) (h : lt (fracAt n D) r) : At r n D := by
  obtain ⟨m, C, hC, i, j⟩ := lt_cut h
  exact i.down hD hC (Int.not_lt.1 fun c => j ((at_frac hC hD).2 c))

theorem not_at_of_lt {r : Real} {n : Int} {D : Nat} (hD : 0 < D) (h : lt r (fracAt n D)) :
    ¬ At r n D := fun c => h (le_of_lt (frac_below hD c))

variable {D : Filter J} {x y : J → Real} {a b : Real}

/-- Subtraction is continuous. -/
theorem tend_minus (ha : Tend D x a) (hb : Tend D y b) :
    Tend D (fun j => minus (x j) (y j)) (minus a b) := by
  intro c
  constructor
  · intro h
    obtain ⟨n, E, hE, i, j⟩ := lt_cut h
    obtain ⟨k, p, pos, u, v⟩ := i
    rw [(by omega : E - 1 + 1 = E)] at u v
    have P : 0 < k * E := Nat.mul_pos pos hE
    obtain ⟨m, C, hC, s, t⟩ := v.up P
    -- leave a little room between the two fractions
    have PC : 0 < k * E * C * 2 := Nat.mul_pos (Nat.mul_pos P hC) (by omega)
    have near : lt (fracAt m C) a := frac_below hC t
    have far : lt b (fracAt (p * (C * 2 : Nat) + 1) (k * E * C * 2)) := by
      refine below_frac PC (m := p * (C * 2 : Nat)) (fun w => u (w.down P PC (eq_le ?_))) (by omega)
      expand
    refine D.mono (D.both ((ha _).1 near) ((hb _).2 far)) fun l ⟨hx, hy⟩ => ?_
    refine cut_lt (n := n) (D := E) ⟨k * C * 2, p * (C * 2 : Nat) + 1, by
      have := Nat.mul_pos pos hC
      omega, ?_, ?_⟩ j
    · rw [(by omega : E - 1 + 1 = E)]
      have e : k * C * 2 * E = k * E * C * 2 := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [e]
      exact not_at_of_lt PC hy
    · rw [(by omega : E - 1 + 1 = E)]
      have e : k * C * 2 * E = k * E * C * 2 := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [e]
      refine (at_of_lt hC hx).down PC hC ?_
      have w : (n * k + p) * (C * 2 : Nat) + 1 ≤ m * (k * E * 2 : Nat) := by
        have : (n * k + p) * (C * 2 : Nat) = ((n * k + p) * C) * 2 := by expand
        have : m * (k * E * 2 : Nat) = (m * (k * E : Nat)) * 2 := by expand
        omega
      have := scale (k := C) w
      refine Int.le_trans (eq_le ?_) (Int.le_trans this (eq_le ?_)) <;> expand
  · intro h
    obtain ⟨n, E, hE, i, j⟩ := lt_cut h
    obtain ⟨m, C, hC, s, t⟩ := i.up hE
    -- a common denominator
    have P : 0 < E * C * 2 := Nat.mul_pos (Nat.mul_pos hE hC) (by omega)
    obtain ⟨p, u, v⟩ := grid_near b P
    have top : ¬ At a (n * (C * 2 : Nat) + (p + 1)) (E * C * 2) := fun w => j
      ⟨C * 2, p + 1, by omega, by
        rw [(by omega : E - 1 + 1 = E), Nat.mul_comm (C * 2) E, ← Nat.mul_assoc]
        exact v, by
        rw [(by omega : E - 1 + 1 = E), Nat.mul_comm (C * 2) E, ← Nat.mul_assoc]
        exact w⟩
    have gap : n * (C * 2 : Nat) + (p + 1) < m * (E * 2 : Nat) + p := by
      have : n * (C * 2 : Nat) = (n * C) * 2 := by expand
      have : m * (E * 2 : Nat) = (m * E) * 2 := by expand
      omega
    refine D.mono (D.both ((ha _).2 (below_frac P top gap)) ((hb _).1 (frac_below P u)))
      fun l ⟨hx, hy⟩ => cut_lt t ?_
    rintro ⟨k, q, pos, u', v'⟩
    rw [(by omega : C - 1 + 1 = C)] at u' v'
    have Q : 0 < k * C := Nat.mul_pos pos hC
    have big : p * ((k * C : Nat) : Int) < q * ((E * C * 2 : Nat) : Int) :=
      Int.not_le.1 fun w => u' ((at_of_lt P hy).down Q P w)
    refine not_at_of_lt P hx (v'.down P Q ?_)
    have : (m * (E * 2 : Nat)) * ((k * C : Nat) : Int) = (m * k) * ((E * C * 2 : Nat) : Int) := by
      expand
    rw [Int.add_mul, Int.add_mul]
    omega

end

section
variable {I J K S : Type} {D : Filter J} {x y : J → Real} {a b : Real}

/-- The real number `r` taken `c + 1` times. -/
def times (c : Nat) (r : Real) : Real where
  below n d := At r n ((c + 1) * (d + 1))
  down {m n u d} h i := i.down (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) (by
    have := scale (k := c + 1) h
    refine Int.le_trans (eq_le ?_) (Int.le_trans this (eq_le ?_)) <;> expand)
  up {n d} h := by
    have P : 0 < (c + 1) * (d + 1) := Nat.mul_pos (by omega) (by omega)
    obtain ⟨m, C, hC, i, j⟩ := h.up P
    refine ⟨m * (c + 1 : Nat), C - 1, ?_, j.down (Nat.mul_pos (by omega) (by omega)) hC ?_⟩
    · rw [(by omega : ((C - 1 : Nat) : Int) + 1 = C)]
      refine Int.lt_of_lt_of_le i (eq_le ?_)
      expand
    · rw [(by omega : C - 1 + 1 = C)]
      apply eq_le
      expand
  some := by
    obtain ⟨n, d, h⟩ := r.some
    have h : At r n (d + 1) := h
    refine ⟨n * (c + 1 : Nat), d, h.down (Nat.mul_pos (by omega) (by omega)) (by omega) (eq_le ?_)⟩
    expand
  bound := by
    obtain ⟨n, d, h⟩ := r.bound
    refine ⟨n * (c + 1 : Nat), d, fun w => h (At.down (D := (c + 1) * (d + 1)) (C := d + 1) (by omega)
      (Nat.mul_pos (by omega) (by omega)) w (eq_le ?_))⟩
    expand

theorem at_times {c : Nat} {r : Real} {n : Int} {D : Nat} (hD : 0 < D) :
    At (times c r) n D ↔ At r n ((c + 1) * D) := by
  show At r n ((c + 1) * (D - 1 + 1)) ↔ _
  rw [(by omega : D - 1 + 1 = D)]

theorem times_mono {c : Nat} (h : le a b) : le (times c a) (times c b) := fun _ _ i => at_mono h i

theorem times_le_zero {c : Nat} (h : le a zero) : le (times c a) zero := fun _ d i =>
  (at_zero (D := d + 1)).2 ((at_zero (D := (c + 1) * (d + 1))).1 (at_mono h i))

theorem le_times {c : Nat} (h : le zero a) : le a (times c a) := fun n d i => by
  have P : 0 < (c + 1) * (d + 1) := Nat.mul_pos (by omega) (by omega)
  by_cases s : n < 0
  · exact at_mono h (at_zero.2 s)
  · refine At.down (r := a) (D := d + 1) P (by omega) i ?_
    have : (d + 1 : Nat) ≤ (c + 1) * (d + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.2 this) (by omega)

theorem tend_times (c : Nat) (h : Tend D x a) :
    Tend D (fun j => times c (x j)) (times c a) := by
  intro u
  constructor
  · intro w
    obtain ⟨n, E, hE, i, j⟩ := lt_cut w
    have P : 0 < (c + 1) * E := Nat.mul_pos (by omega) hE
    exact D.mono ((h _).1 (frac_below P ((at_times hE).1 i))) fun l q =>
      cut_lt ((at_times hE).2 (at_of_lt P q)) j
  · intro w
    obtain ⟨n, E, hE, i, j⟩ := lt_cut w
    obtain ⟨m, C, hC, s, t⟩ := i.up hE
    have P : 0 < (c + 1) * E := Nat.mul_pos (by omega) hE
    have Q : 0 < (c + 1) * E * C := Nat.mul_pos P hC
    have R : 0 < (c + 1) * C := Nat.mul_pos (by omega) hC
    have far : ¬ At a (n * C) ((c + 1) * E * C) := fun q =>
      j ((at_times hE).2 (q.down P Q (eq_le (by expand))))
    refine D.mono ((h _).2 (below_frac Q far s)) fun l q => cut_lt t fun v => ?_
    exact not_at_of_lt Q q (((at_times hC).1 v).down Q R (eq_le (by expand)))

theorem at_mark {k n : Int} {D : Nat} (hD : 0 < D) : At (mark k : Real) n D ↔ n < k * D := by
  show (n - k * (((D - 1 : Nat) : Int) + 1)) * ((0 : Nat) + 1) < 0 * (((D - 1 : Nat) : Int) + 1) ↔ _
  rw [(by omega : ((D - 1 : Nat) : Int) + 1 = D)]
  omega

/-- A positive number taken often enough is at least one. -/
theorem often (h : lt zero a) : ∃ c, le (mark 1) (times c a) := by
  obtain ⟨n, E, hE, i, j⟩ := lt_cut h
  obtain ⟨m, C, hC, s, t⟩ := i.up hE
  have n0 : 0 ≤ n := Int.not_lt.1 fun w => j (at_zero.2 w)
  have m0 : 0 < m := by
    have : 0 ≤ n * C := Int.mul_nonneg n0 (by omega)
    refine Int.not_le.1 fun w => ?_
    have := Int.mul_le_mul_of_nonneg_right w (by omega : (0 : Int) ≤ E)
    omega
  refine ⟨C - 1, fun u d w => ?_⟩
  have w : u < 1 * ((d + 1 : Nat) : Int) := (at_mark (k := 1) (D := d + 1) (by omega)).1 w
  show At a u ((C - 1 + 1) * (d + 1))
  rw [(by omega : C - 1 + 1 = C)]
  refine t.down (Nat.mul_pos hC (by omega)) hC ?_
  have a1 : u * C ≤ ((d + 1 : Nat) : Int) * C := scale (by omega)
  have a2 : ((d + 1 : Nat) : Int) * C * 1 ≤ ((d + 1 : Nat) : Int) * C * m :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
  refine Int.le_trans a1 (Int.le_trans (eq_le (Int.mul_one _).symm) (Int.le_trans a2 (eq_le ?_)))
  expand

/-! ### Pushing a point to the next place -/

theorem zero_mark : (zero : Real) = mark 0 := mark_zero.symm

theorem le_high_left (a b : Real) : le a (high a b) := by
  rcases total a b with e | e
  · rwa [high_right e]
  · rw [high_left e]; exact le_self _

theorem le_high_right (a b : Real) : le b (high a b) := by
  rcases total a b with e | e
  · rw [high_right e]; exact le_self _
  · rwa [high_left e]

theorem le_low {r : Real} (h : le r a) (k : le r b) : le r (lower a b) := by
  rcases total a b with e | e
  · rwa [low_left e]
  · rwa [low_right e]

/-- The distance `t` to a place after a push of strength `e`. A distance of at most `e` becomes
zero. -/
def gain (c : Nat) (e t : Real) : Real := high zero (lower t (times c (minus t e)))

theorem tend_gain {c : Nat} (he : Tend D x a) (ht : Tend D y b) :
    Tend D (fun j => gain c (x j) (y j)) (gain c a b) :=
  (tend_const _).top (ht.low (tend_times c (tend_minus ht he)))

variable {c : Nat} {e t : Real}

theorem gain_nonneg : le zero (gain c e t) := le_high_left _ _

theorem gain_le (h : le zero t) : le (gain c e t) t := high_below h (low_le_left _ _)

theorem gain_zero (h : le zero t) : gain c zero t = t := by
  refine antisymm (gain_le h) (le_trans (le_low (le_self _) ?_) (le_high_right _ _))
  exact le_trans (le_minus_zero t) (le_times (le_trans h (le_minus_zero t)))

theorem gain_low (h : le t e) : gain c e t = zero :=
  antisymm (high_below (le_self _) (le_trans (low_le_right _ _) (times_le_zero (minus_le_zero h))))
    gain_nonneg

/-- A place stays where it is. -/
theorem gain_at_zero : gain c e zero = zero :=
  antisymm (gain_le (le_self _)) gain_nonneg

/-- One half. -/
def half : Real := .frac 1 1

theorem half_pos : lt zero half := fun h => by
  have h : ∀ (n : Int) (d : Nat), n * ((1 : Nat) + 1) < 1 * (d + 1) → n * ((0 : Nat) + 1) < 0 * (d + 1) := h
  have := h 0 0 (by decide)
  omega

theorem half_one : le half (mark 1) := by
  rw [CrossbarGrid.frac_one 1]
  exact CrossbarGrid.frac_le_frac.2 (by decide)

theorem half_half : shift (neg half) 1 = half := CrossbarGrid.one_sub_frac 1 1

theorem half_flip (k : Int) : shift (neg half) (k + 1) = shift half k := by
  rw [Int.add_comm, ← shift_shift, half_half]

/-- The strength `e` does not reach the middle of a cell. -/
def Mild (c : Nat) (e : Real) : Prop := gain c e half = half

theorem mild_of {d : Real} (h : le (mark 1) (times c (minus half d))) (le' : le e d) : Mild c e := by
  refine antisymm (gain_le (le_of_lt half_pos)) (le_trans (le_low (le_self _) ?_) (le_high_right _ _))
  exact le_trans half_one (le_trans h (times_mono (minus_mono (le_self _) le')))

open Classical in
/-- The point `x` of the cell from `k` to `k + 1` after a push of strength `e` toward its nearest
place. -/
def cellPush (c : Nat) (e : Real) (k : Int) (x : Real) : Real :=
  if le (shift x (-k)) half then shift (gain c e (shift x (-k))) k
  else neg (shift (gain c e (shift (neg x) (k + 1))) (-(k + 1)))

/-- The point `x` after a push of strength `e`. -/
def push (c : Nat) (e x : Real) : Real := cellPush c e (whole x) x

/-- `x` lies in the cell from `k` to `k + 1`, ends included. -/
def In (k : Int) (x : Real) : Prop := le (mark k) x ∧ le x (mark (k + 1))

theorem in_whole (x : Real) : In (whole x) x := ⟨floor_le x, le_of_lt (below_next x)⟩

theorem in_close {k k' : Int} {x : Real} (h : In k x) (h' : In k' x) : k' ≤ k + 1 :=
  le_mark.1 (le_trans h'.1 h.2)

/-- A formula for every cell gives one continuous function if the formulas agree where cells meet. -/
theorem tend_glue {F : J → Int → Real} {F0 : Int → Real} {y : J → Real} {y0 : Real}
    (hy : Tend D y y0) (hF : ∀ k, In k y0 → Tend D (fun j => F j k) (F0 k))
    (agree : ∀ k, In k y0 → F0 k = F0 (whole y0)) :
    Tend D (fun j => F j (whole (y j))) (F0 (whole y0)) := by
  have near : D.ev fun j => whole (y j) = whole y0 ∨
      (whole (y j) = whole y0 - 1 ∧ In (whole y0 - 1) y0) := by
    have up := (hy _).2 (below_next y0)
    by_cases h : lt (mark (whole y0)) y0
    · refine D.mono (D.both up ((hy _).1 h)) fun j ⟨u, l⟩ => .inl ?_
      have a := whole_mono (le_of_lt l)
      rw [whole_mark] at a
      have b := mark_lt.1 (lt_of_le_lt (floor_le (y j)) u)
      omega
    · have e : y0 = mark (whole y0) := antisymm (Classical.byContradiction h) (floor_le y0)
      have low : lt (mark (whole y0 - 1)) y0 := by
        rw [e, whole_mark]
        exact lt_mark (by omega)
      have inn : In (whole y0 - 1) y0 := ⟨le_of_lt low, by
        rw [Int.sub_add_cancel]
        exact Classical.byContradiction h⟩
      refine D.mono (D.both up ((hy _).1 low)) fun j ⟨u, l⟩ => ?_
      have a := whole_mono (le_of_lt l)
      rw [whole_mark] at a
      have b := mark_lt.1 (lt_of_le_lt (floor_le (y j)) u)
      by_cases s : whole (y j) = whole y0
      · exact .inl s
      · exact .inr ⟨by omega, inn⟩
  have first := hF _ (in_whole y0)
  by_cases h : In (whole y0 - 1) y0
  · have second := hF _ h
    rw [agree _ h] at second
    intro b
    refine ⟨fun w => D.mono (D.both near (D.both ((first b).1 w) ((second b).1 w))) ?_,
      fun w => D.mono (D.both near (D.both ((first b).2 w) ((second b).2 w))) ?_⟩ <;>
    · rintro j ⟨e | ⟨e, _⟩, u, v⟩
      · dsimp only
        rw [e]
        exact u
      · dsimp only
        rw [e]
        exact v
  · intro b
    refine ⟨fun w => D.mono (D.both near ((first b).1 w)) ?_,
      fun w => D.mono (D.both near ((first b).2 w)) ?_⟩ <;>
    · rintro j ⟨e | ⟨_, e⟩, u⟩
      · dsimp only
        rw [e]
        exact u
      · exact absurd e h

end

section
variable {I J K S : Type} {D : Filter J} {x y : J → Real} {a b : Real}
variable {c : Nat} {e t : Real}

theorem shift_back (x : Real) (k : Int) : shift (shift x (-k)) k = x := by
  rw [shift_shift, Int.add_left_neg, shift_zero]

theorem shift_le_iff {x y : Real} {k : Int} : le (shift x k) (shift y k) ↔ le x y := by
  refine ⟨fun h => ?_, fun h => shift_mono k h⟩
  have := shift_mono (-k) h
  rwa [shift_shift, shift_shift, Int.add_right_neg, shift_zero, shift_zero] at this

theorem flip_le {x y : Real} (h : le (neg x) y) : le (neg y) x := by
  have := neg_le h
  rwa [neg_neg] at this

/-- On the far half of a cell the distance to the upper end is at most one half. -/
theorem far_half {k : Int} {x : Real} (h : le half (shift x (-k))) :
    le (shift (neg x) (k + 1)) half := by
  have := shift_mono 1 (neg_le h)
  rwa [half_half, neg_shift, shift_shift, Int.neg_neg] at this

/-- Moving a point up to `b` behind a distance kept from `b`. -/
theorem neg_back (u : Real) (k : Int) : neg (shift u (-k)) = shift (neg u) k := by
  rw [neg_shift, Int.neg_neg]

/-- What a push does in the cell from `k` to `k + 1`. In the near half the point only moves toward
`k`, and it arrives there if it was at most `e` away. In the far half the same is true for
`k + 1`. -/
def Pushed (e x z : Real) (k : Int) : Prop :=
  (le (mark k) z ∧ le z x ∧ le x (shift half k) ∧ (le (shift x (-k)) e → z = mark k)) ∨
  (le x z ∧ le z (mark (k + 1)) ∧ le (shift half k) x ∧
    (le (shift (neg x) (k + 1)) e → z = mark (k + 1)))

theorem cell_pushed {k : Int} {x : Real} (h : In k x) : Pushed e x (cellPush c e k x) k := by
  by_cases s : le (shift x (-k)) half
  · refine .inl ⟨?_, ?_, ?_, fun w => ?_⟩
    · rw [cellPush, if_pos s]
      exact shift_mono k (gain_nonneg (c := c) (e := e))
    · rw [cellPush, if_pos s]
      have pos : le zero (shift x (-k)) := by
        have := shift_mono (-k) h.1
        rwa [shift_mark, Int.add_right_neg, mark_zero] at this
      have := shift_mono k (gain_le (c := c) (e := e) pos)
      rwa [shift_back] at this
    · have := shift_mono k s
      rwa [shift_back] at this
    · rw [cellPush, if_pos s, gain_low w]
      rfl
  · have s' : le half (shift x (-k)) := (total _ _).resolve_left s
    have pos : le zero (shift (neg x) (k + 1)) := by
      have := shift_mono (k + 1) (neg_le h.2)
      rwa [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this
    refine .inr ⟨?_, ?_, ?_, fun w => ?_⟩
    · rw [cellPush, if_neg s, neg_back]
      have := shift_mono (k + 1) (neg_le (gain_le (c := c) (e := e) pos))
      rwa [neg_shift, neg_neg, shift_shift, Int.add_left_neg, shift_zero] at this
    · rw [cellPush, if_neg s, neg_back]
      have := shift_mono (k + 1) (neg_le (gain_nonneg (c := c) (e := e) (t := shift (neg x) (k + 1))))
      rwa [neg_zero] at this
    · have := shift_mono k s'
      rwa [shift_back] at this
    · rw [cellPush, if_neg s, gain_low w, neg_back, neg_zero]
      rfl

theorem cell_still {k : Int} {x : Real} (h : In k x) : cellPush c zero k x = x := by
  unfold cellPush
  split
  · have pos : le zero (shift x (-k)) := by
      have := shift_mono (-k) h.1
      rwa [shift_mark, Int.add_right_neg, mark_zero] at this
    rw [gain_zero pos, shift_back]
  · have pos : le zero (shift (neg x) (k + 1)) := by
      have := shift_mono (k + 1) (neg_le h.2)
      rwa [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this
    rw [gain_zero pos, neg_back, neg_shift, neg_neg, shift_shift, Int.add_left_neg, shift_zero]

/-- At a place the formulas of the two cells agree. -/
theorem cell_place {k p : Int} (h : In k (mark p)) : cellPush c e k (mark p) = mark p := by
  have l := le_mark.1 h.1
  have u := le_mark.1 h.2
  rcases (by omega : p = k ∨ p = k + 1) with rfl | rfl
  · have s : shift (mark p : Real) (-p) = zero := by
      rw [shift_mark, Int.add_right_neg, mark_zero]
    rw [cellPush, s, if_pos (le_of_lt half_pos), gain_at_zero]
    rfl
  · have s : shift (mark (k + 1) : Real) (-k) = mark 1 := by
      rw [shift_mark]; congr 1; omega
    have no : ¬ le (mark 1 : Real) half := fun w => by
      rw [CrossbarGrid.frac_one 1] at w
      exact absurd (CrossbarGrid.frac_le_frac.1 w) (by decide)
    have s' : shift (neg (mark (k + 1)) : Real) (k + 1) = zero := by
      rw [neg_mark, shift_mark, Int.add_left_neg, mark_zero]
    rw [cellPush, s, if_neg no, s', gain_at_zero, neg_back, neg_zero]
    rfl

theorem cell_agree {k : Int} {x : Real} (h : In k x) : cellPush c e k x = push c e x := by
  have w := in_whole x
  by_cases s : k = whole x
  · rw [s]; rfl
  · have a := in_close h w
    have b := in_close w h
    -- the point is the place where the two cells meet
    have : ∃ p, x = mark p := by
      rcases (by omega : k = whole x + 1 ∨ whole x = k + 1) with q | q
      · exact ⟨k, antisymm (by rw [q]; exact w.2) h.1⟩
      · exact ⟨k + 1, antisymm h.2 (by rw [← q]; exact w.1)⟩
    obtain ⟨p, rfl⟩ := this
    rw [push, cell_place h, cell_place w]

theorem tend_cell {u : J → Real} (he : Tend D u e) (hx : Tend D x a) (mild : Mild c e) (k : Int) :
    Tend D (fun j => cellPush c (u j) k (x j)) (cellPush c e k a) := by
  have A := (tend_gain (c := c) he (hx.shifted (-k))).shifted k
  have B := ((tend_gain (c := c) he (hx.negative.shifted (k + 1))).shifted (-(k + 1))).negative
  by_cases s : le (shift a (-k)) half
  · have v : cellPush c e k a = _ := if_pos s
    by_cases s' : le half (shift a (-k))
    · -- the point sits in the middle of the cell
      have eq := antisymm s s'
      have v' : cellPush c e k a = neg (shift (gain c e (shift (neg a) (k + 1))) (-(k + 1))) := by
        have f : shift (neg a) (k + 1) = half := by
          have : a = shift half k := by rw [← eq, shift_back]
          rw [this, neg_shift, shift_shift, (by omega : -k + (k + 1) = 1), half_half]
        rw [v, eq, f, mild, neg_back, half_flip]
      intro b
      rw [← v] at A
      rw [← v'] at B
      refine ⟨fun w => D.mono (D.both ((A b).1 w) ((B b).1 w)) ?_,
        fun w => D.mono (D.both ((A b).2 w) ((B b).2 w)) ?_⟩ <;>
      · rintro j ⟨p, q⟩
        dsimp only
        unfold cellPush
        split
        · exact p
        · exact q
    · rw [v]
      have near := (hx.shifted (-k) half).2 s'
      exact fun b => ⟨fun w => D.mono (D.both near ((A b).1 w)) fun j ⟨p, q⟩ => by
          dsimp only
          rw [cellPush, if_pos (le_of_lt p)]
          exact q,
        fun w => D.mono (D.both near ((A b).2 w)) fun j ⟨p, q⟩ => by
          dsimp only
          rw [cellPush, if_pos (le_of_lt p)]
          exact q⟩
  · have v : cellPush c e k a = _ := if_neg s
    rw [v]
    have near := (hx.shifted (-k) half).1 s
    exact fun b => ⟨fun w => D.mono (D.both near ((B b).1 w)) fun j ⟨p, q⟩ => by
        dsimp only
        rw [cellPush, if_neg p]
        exact q,
      fun w => D.mono (D.both near ((B b).2 w)) fun j ⟨p, q⟩ => by
        dsimp only
        rw [cellPush, if_neg p]
        exact q⟩

/-- Pushing is continuous in the strength and in the point together. -/
theorem tend_push {u : J → Real} (he : Tend D u e) (hx : Tend D x a) (mild : Mild c e) :
    Tend D (fun j => push c (u j) (x j)) (push c e a) :=
  tend_glue (F := fun j k => cellPush c (u j) k (x j)) (F0 := fun k => cellPush c e k a) hx
    (fun k _ => tend_cell he hx mild k) fun _ h => cell_agree h

theorem push_still (x : Real) : push c zero x = x := cell_still (in_whole x)

theorem push_pushed (x : Real) : Pushed e x (push c e x) (whole x) :=
  cell_pushed (in_whole x)

/-- Full turns do not matter. -/
theorem push_turn (x : Real) (n : Int) : push c e (shift x n) = shift (push c e x) n := by
  have h1 : shift (shift x n) (-(whole x + n)) = shift x (-whole x) := by
    rw [shift_shift]; congr 1; omega
  have h2 : shift (neg (shift x n)) (whole x + n + 1) = shift (neg x) (whole x + 1) := by
    rw [neg_shift, shift_shift]; congr 1; omega
  unfold push cellPush
  rw [whole_shift, h1, h2]
  split
  · rw [shift_shift]
  · rw [neg_back, neg_back, shift_shift]
    congr 1
    omega

end

section
variable {I J K S : Type} {D : Filter J} {a b r : Real} {c : Nat} {e : Real}

/-! ### How deep a pose is inside the collisions -/

variable {M : Machine I} {wheel : I → Prop}

open Classical in
/-- The overlap of bar `i` with its place `a`, seen in the cell from `k` to `k + 1`. -/
def cellHat (M : Machine I) (wheel : I → Prop) (i : I) (a : Nat) (k : Int) (x : Real) : Real :=
  high (if Reads M wheel i k a then shift (neg x) (k + 1) else zero)
    (if Reads M wheel i (k + 1) a then shift x (-k) else zero)

/-- One minus the distance to the place `a`, and zero if this is negative. -/
def hat (M : Machine I) (wheel : I → Prop) (i : I) (a : Nat) (x : Real) : Real :=
  cellHat M wheel i a (whole x) x

section
variable {i : I} {n : Nat} {x : Real}

theorem one_pos : le (zero : Real) (mark 1) := le_trans (le_of_lt half_pos) half_one

theorem hat_place {k p : Int} (h : In k (mark p)) :
    cellHat M wheel i n k (mark p) = cellHat M wheel i n p (mark p) := by
  have l := le_mark.1 h.1
  have u := le_mark.1 h.2
  rcases (by omega : p = k ∨ p = k + 1) with rfl | rfl
  · rfl
  · have s : shift (mark (k + 1) : Real) (-k) = mark 1 := by
      rw [shift_mark]; congr 1; omega
    have s' : shift (neg (mark (k + 1)) : Real) (k + 1) = zero := by
      rw [neg_mark, shift_mark, Int.add_left_neg, mark_zero]
    have t : shift (mark (k + 1) : Real) (-(k + 1)) = zero := by
      rw [shift_mark, Int.add_right_neg, mark_zero]
    have t' : shift (neg (mark (k + 1)) : Real) (k + 1 + 1) = mark 1 := by
      rw [neg_mark, shift_mark]; congr 1; omega
    unfold cellHat
    rw [s, s', t, t', ite_self, ite_self, high_right (by split <;> first | exact one_pos | exact le_self _),
      high_left (by split <;> first | exact one_pos | exact le_self _)]

theorem hat_agree {k : Int} (h : In k x) : cellHat M wheel i n k x = hat M wheel i n x := by
  have w := in_whole x
  by_cases s : k = whole x
  · rw [s]; rfl
  · have a := in_close h w
    have b := in_close w h
    have : ∃ p, x = mark p := by
      rcases (by omega : k = whole x + 1 ∨ whole x = k + 1) with q | q
      · exact ⟨k, antisymm (by rw [q]; exact w.2) h.1⟩
      · exact ⟨k + 1, antisymm h.2 (by rw [← q]; exact w.1)⟩
    obtain ⟨p, rfl⟩ := this
    rw [hat, hat_place h, hat_place w]

open Classical in
theorem tend_hat {u : J → Real} (h : Tend D u x) :
    Tend D (fun j => hat M wheel i n (u j)) (hat M wheel i n x) := by
  refine tend_glue (F := fun j k => cellHat M wheel i n k (u j))
    (F0 := fun k => cellHat M wheel i n k x) h (fun k _ => ?_) fun _ h => hat_agree h
  have A : Tend D (fun j => if Reads M wheel i k n then shift (neg (u j)) (k + 1) else zero)
      (if Reads M wheel i k n then shift (neg x) (k + 1) else zero) := by
    split
    · exact h.negative.shifted _
    · exact tend_const _
  have B : Tend D (fun j => if Reads M wheel i (k + 1) n then shift (u j) (-k) else zero)
      (if Reads M wheel i (k + 1) n then shift x (-k) else zero) := by
    split
    · exact h.shifted _
    · exact tend_const _
  exact A.top B

theorem high_cases {u : Real} (h : lt u (high a b)) : lt u a ∨ lt u b := by
  rcases total a b with e | e
  · rw [high_right e] at h; exact .inr h
  · rw [high_left e] at h; exact .inl h

/-- A large overlap means that the bar is close to the place. -/
theorem hat_close (pos : lt zero r) (one : le r (mark 1))
    (h : lt (shift (neg r) 1) (hat M wheel i n x)) : ∃ m, Reads M wheel i m n ∧ Close r x m := by
  have w := in_whole x
  have base : le zero (shift (neg r) 1) := by
    have := shift_mono 1 (neg_mark_le one)
    rwa [shift_mark, Int.add_left_neg, mark_zero] at this
  have neg0 : lt (neg r) zero := fun q => pos (by
    have := neg_le q
    rwa [neg_neg, neg_zero] at this)
  rcases high_cases h with u | u
  · by_cases q : Reads M wheel i (whole x) n
    · rw [if_pos q] at u
      refine ⟨_, q, lt_of_lt_le (shift_lt _ neg0) w.1, fun v => u ?_⟩
      -- from `whole x + r <= x`
      have := shift_mono (whole x + 1) (neg_le v)
      rwa [neg_shift, shift_shift, (by omega : -whole x + (whole x + 1) = 1)] at this
    · rw [if_neg q] at u
      exact absurd base u
  · by_cases q : Reads M wheel i (whole x + 1) n
    · rw [if_pos q] at u
      refine ⟨_, q, fun v => u ?_, lt_of_le_lt w.2 (shift_lt _ pos)⟩
      have := shift_mono (-whole x) v
      rwa [shift_shift, (by omega : whole x + 1 + -whole x = 1)] at this
    · rw [if_neg q] at u
      exact absurd base u

/-- A bar less than one place away from a place has at least the overlap that the distance gives. -/
theorem hat_large {m : Int} (q : Reads M wheel i m n) (h : Close (mark 1) x m) :
    (m = whole x ∧ le (shift (neg x) (whole x + 1)) (hat M wheel i n x)) ∨
    (m = whole x + 1 ∧ le (shift x (-whole x)) (hat M wheel i n x)) := by
  have w := in_whole x
  have a := lt_of_lt_le h.1 w.2
  have b := lt_of_le_lt w.1 h.2
  rw [neg_mark, shift_mark] at a
  rw [shift_mark] at b
  have a := mark_lt.1 a
  have b := mark_lt.1 b
  rcases (by omega : m = whole x ∨ m = whole x + 1) with e | e
  · refine .inl ⟨e, ?_⟩
    rw [e] at q
    exact le_trans (by rw [if_pos q]; exact le_self _) (le_high_left _ _)
  · refine .inr ⟨e, ?_⟩
    rw [e] at q
    exact le_trans (by rw [if_pos q]; exact le_self _) (le_high_right _ _)

theorem half_far {k : Int} (h : le x (shift half k)) : le half (shift (neg x) (k + 1)) := by
  have := shift_mono (k + 1) (neg_le h)
  rwa [neg_shift, shift_shift, (by omega : -k + (k + 1) = 1), half_half] at this

theorem half_near {k : Int} (h : le (shift half k) x) : le half (shift x (-k)) := by
  have := shift_mono (-k) h
  rwa [shift_shift, Int.add_right_neg, shift_zero] at this

/-- **After a push of strength `e` a bar with an overlap of at most `e` has left the place.** -/
theorem landed {m : Int} (small : lt e half) (q : Reads M wheel i m n)
    (h : le (hat M wheel i n x) e) : ¬ Close (mark 1) (push c e x) m := by
  intro near
  have w := in_whole x
  have moved := push_pushed (c := c) (e := e) x
  have one : le (mark 1 : Real) (mark 1) := le_self _
  have lt_half : ∀ k : Int, lt (shift half k) (mark (k + 1)) := fun k => by
    have : lt half (mark 1) := fun u => by
      rw [CrossbarGrid.frac_one 1] at u
      exact absurd (CrossbarGrid.frac_le_frac.1 u) (by decide)
    have := shift_lt k this
    rwa [shift_mark, Int.add_comm] at this
  have half_lt : ∀ k : Int, lt (mark k) (shift half k) := fun k => shift_lt k half_pos
  have back : Close (mark 1) x m := by
    rcases moved with ⟨u, v, s, _⟩ | ⟨u, v, s, _⟩
    · refine close_back one (p := whole x) ⟨?_, ?_⟩ (.inr ⟨u, v⟩) near
      · rw [neg_mark, shift_mark]
        exact lt_of_lt_le (lt_mark (by omega)) w.1
      · rw [shift_mark, Int.add_comm]
        exact lt_of_le_lt s (lt_half _)
    · refine close_back one (p := whole x + 1) ⟨?_, ?_⟩ (.inl ⟨u, v⟩) near
      · rw [neg_mark, shift_mark, (by omega : -1 + (whole x + 1) = whole x)]
        exact lt_of_lt_le (half_lt _) s
      · rw [shift_mark]
        exact lt_of_le_lt w.2 (lt_mark (by omega))
  rcases hat_large q back with ⟨rfl, u⟩ | ⟨rfl, u⟩
  · rcases moved with ⟨_, _, s, _⟩ | ⟨_, _, _, s⟩
    · exact lt_of_lt_le small (half_far s) (le_trans u h)
    · have := near.2
      rw [s (le_trans u h), shift_mark, Int.add_comm] at this
      exact this (le_self _)
  · rcases moved with ⟨_, _, _, s⟩ | ⟨_, _, s, _⟩
    · have := near.1
      rw [s (le_trans u h), neg_mark, shift_mark, (by omega : -1 + (whole x + 1) = whole x)] at this
      exact this (le_self _)
    · exact lt_of_lt_le small (half_near s) (le_trans u h)

end

/-- The largest value in a list. An empty list counts as zero. -/
def peak {P : Type} (f : P → Real) : List P → Real
  | [] => zero
  | p :: l => high (f p) (peak f l)

section
variable {P : Type} {f : P → Real}

theorem peak_ge {p : P} : ∀ {l : List P}, p ∈ l → le (f p) (peak f l)
  | q :: l, h => by
    rcases List.mem_cons.1 h with e | e
    · rw [e]; exact le_high_left _ _
    · exact le_trans (peak_ge e) (le_high_right _ _)

theorem peak_le {u : Real} (h0 : le zero u) : ∀ {l : List P}, (∀ p, p ∈ l → le (f p) u) →
    le (peak f l) u
  | [], _ => h0
  | q :: l, h => high_below (h q (List.mem_cons_self q l))
      (peak_le h0 fun p m => h p (List.mem_cons_of_mem q m))

theorem peak_nonneg : ∀ {l : List P}, le zero (peak f l)
  | [] => le_self _
  | _ :: _ => le_trans peak_nonneg (le_high_right _ _)

theorem tend_peak {F : J → P → Real} : ∀ l : List P, (∀ p, Tend D (fun j => F j p) (f p)) →
    Tend D (fun j => peak (F j) l) (peak f l)
  | [], _ => tend_const _
  | q :: l, h => (h q).top (tend_peak l h)

end

/-- A list of all forbidden pairs of places. -/
structure Lists (M : Machine I) (l : List (I × I × Nat × Nat)) : Prop where
  only : ∀ i j a b, (i, j, a, b) ∈ l → i ≠ j ∧ a ≤ M.top i ∧ b ≤ M.top j ∧ ¬ M.ok i j a b
  all : ∀ i j a b, i ≠ j → a ≤ M.top i → b ≤ M.top j → ¬ M.ok i j a b → (i, j, a, b) ∈ l

open Classical in
theorem lists_exist (M : Machine I) {bars : List I} (all : ∀ i, i ∈ bars) : ∃ l, Lists M l := by
  refine ⟨(bars.bind fun i => bars.bind fun j => (List.range (M.top i + 1)).bind fun a =>
    (List.range (M.top j + 1)).map fun b => (i, j, a, b)).filter
      fun p => decide (p.1 ≠ p.2.1 ∧ ¬ M.ok p.1 p.2.1 p.2.2.1 p.2.2.2), ?_, ?_⟩
  · intro i j a b h
    obtain ⟨h, d⟩ := List.mem_filter.1 h
    have d := of_decide_eq_true d
    simp only [List.mem_bind, List.mem_map, List.mem_range] at h
    obtain ⟨i', _, j', _, a', ha, b', hb, e⟩ := h
    cases e
    exact ⟨d.1, by omega, by omega, d.2⟩
  · intro i j a b ne ha hb bad
    refine List.mem_filter.2 ⟨?_, decide_eq_true ⟨ne, bad⟩⟩
    simp only [List.mem_bind, List.mem_map, List.mem_range]
    exact ⟨i, all i, j, all j, a, by omega, b, by omega, rfl⟩

/-- The depth of a pose. For each forbidden pair take the smaller of the two overlaps, and then take
the largest over all pairs. -/
def depth (M : Machine I) (wheel : I → Prop) (l : List (I × I × Nat × Nat)) (x : I → Real) : Real :=
  peak (fun p => lower (hat M wheel p.1 p.2.2.1 (x p.1)) (hat M wheel p.2.1 p.2.2.2 (x p.2.1))) l

/-- The deformation. At the time `s` every bar is pushed with the strength `s`, but at most with the
depth of the pose. -/
def shrink (M : Machine I) (wheel : I → Prop) (c : Nat) (l : List (I × I × Nat × Nat)) (s : Real)
    (x : I → Real) : I → Real := fun i => push c (lower s (depth M wheel l x)) (x i)

end

section
variable {I J K S : Type} {D : Filter J} {a b r : Real} {c : Nat} {e : Real}

/-! ### The retraction -/

/-- `H` is a strong deformation retraction of `X` onto `A`. Time runs from 0 to 1. At the start every
pose of `X` is where it was, and at the end it is in `A`. The poses of `A` never move, and no pose
leaves `X`. The motion is continuous in the time and in all coordinates together. -/
structure Retraction (X A : (I → Real) → Prop) (H : Real → (I → Real) → I → Real) : Prop where
  sub : ∀ x, A x → X x
  start : ∀ x, X x → H (mark 0) x = x
  finish : ∀ x, X x → A (H (mark 1) x)
  still : ∀ x, A x → ∀ s, Stroke s → H s x = x
  inside : ∀ x, X x → ∀ s, Stroke s → X (H s x)
  cont : ∀ {J : Type} {D : Filter J} {u : J → Real} {x : J → I → Real} {s : Real} {z : I → Real},
    X z → Tend D u s → BitsTend D x z → BitsTend D (fun j => H (u j) (x j)) (H s z)

variable {M : Machine I} {wheel : I → Prop} {l : List (I × I × Nat × Nat)} {x : I → Real}

theorem depth_nonneg : le zero (depth M wheel l x) := peak_nonneg

theorem tend_depth {u : J → I → Real} (h : BitsTend D u x) :
    Tend D (fun j => depth M wheel l (u j)) (depth M wheel l x) :=
  tend_peak l fun p => (tend_hat (h p.1)).low (tend_hat (h p.2.1))

/-- An allowed pose is at most `1 - r` deep. -/
theorem depth_small (L : Lists M l) (pos : lt zero r) (one : le r (mark 1))
    (ok : Turning M wheel r x) : le (depth M wheel l x) (shift (neg r) 1) := by
  have base : le zero (shift (neg r) 1) := by
    have := shift_mono 1 (neg_mark_le one)
    rwa [shift_mark, Int.add_left_neg, mark_zero] at this
  refine peak_le base fun p hp => Classical.byContradiction fun deep => ?_
  obtain ⟨i, j, a, b⟩ := p
  obtain ⟨ne, la, lb, bad⟩ := L.only i j a b hp
  have deep : lt (shift (neg r) 1)
    (lower (hat M wheel i a (x i)) (hat M wheel j b (x j))) := deep
  obtain ⟨m, rm, cm⟩ := hat_close pos one (lt_of_lt_le deep (low_le_left _ _))
  obtain ⟨n, rn, cn⟩ := hat_close pos one (lt_of_lt_le deep (low_le_right _ _))
  exact ok.apart i j ne a b la lb bad m n rm rn ⟨cm, cn⟩

theorem one_range : lt zero (mark 1 : Real) := by
  rw [← mark_zero]
  exact lt_mark (by omega)

/-- A pose of the grid cells with legal corners has the depth zero. -/
theorem depth_zero (L : Lists M l) (ok : Turning M wheel (mark 1) x) :
    depth M wheel l x = zero := by
  refine antisymm ?_ depth_nonneg
  have := depth_small L one_range (le_self _) ok
  rwa [neg_mark, shift_mark, Int.add_left_neg, mark_zero] at this

theorem range_half (ok : InRange r) : lt (shift (neg r) 1) half ∧ lt half r := by
  have key : ∀ {u v : Real}, le u v → le (shift (neg v) 1) (shift (neg u) 1) :=
    fun h => shift_mono 1 (neg_le h)
  constructor
  · intro h
    have := key h
    rw [half_half, neg_shift, shift_shift, neg_neg, Int.add_left_neg, shift_zero] at this
    exact ok.1 (le_trans this h)
  · intro h
    have := key h
    rw [half_half] at this
    exact ok.1 (le_trans h this)

/-- A bar that is pushed stays close to no place that it was not close to before. -/
theorem push_close (ok : InRange r) {x : Real} {m : Int} (h : Close r (push c e x) m) :
    Close r x m := by
  have w := in_whole x
  obtain ⟨_, big⟩ := range_half ok
  have pos : lt zero r := lt_trans half_pos big
  have neg0 : lt (neg r) zero := fun q => pos (by
    have := neg_le q
    rwa [neg_neg, neg_zero] at this)
  rcases push_pushed (c := c) (e := e) x with ⟨u, v, s, _⟩ | ⟨u, v, s, _⟩
  · exact close_back ok.2 (p := whole x) ⟨lt_of_lt_le (shift_lt _ neg0) w.1,
      lt_of_le_lt s (shift_lt _ big)⟩ (.inr ⟨u, v⟩) h
  · refine close_back ok.2 (p := whole x + 1) ⟨lt_of_lt_le ?_ s, lt_of_le_lt w.2 (shift_lt _ pos)⟩
      (.inl ⟨u, v⟩) h
    rw [← half_flip]
    exact shift_lt _ fun q => big (by
      have := neg_le q
      rwa [neg_neg, neg_neg] at this)

theorem push_track {x : Real} {m : Nat} (h : le zero x ∧ le x (mark m)) :
    le zero (push c e x) ∧ le (push c e x) (mark m) := by
  have low : 0 ≤ whole x := by
    have := whole_mono h.1
    rwa [whole_zero] at this
  have z : le (zero : Real) (mark (whole x)) := by
    rw [← mark_zero]
    exact mark_le low
  rcases push_pushed (c := c) (e := e) x with ⟨u, v, _, _⟩ | ⟨u, v, s, _⟩
  · exact ⟨le_trans z u, le_trans v h.2⟩
  · refine ⟨le_trans h.1 u, le_trans v (mark_le ?_)⟩
    have := mark_lt.1 (lt_of_lt_le (shift_lt (whole x) half_pos) (le_trans s h.2) :
      lt (mark (whole x)) (mark m))
    omega

theorem push_turning (ok : InRange r) (h : Turning M wheel r x) (e : Real) :
    Turning M wheel r fun i => push c e (x i) :=
  ⟨fun i w => push_track (h.track i w), fun i j ne a b la lb bad m n rm rn near =>
    h.apart i j ne a b la lb bad m n rm rn ⟨push_close ok near.1, push_close ok near.2⟩⟩

/-- **The continuous legal space shrinks onto the grid cells with legal corners.** Let `1/2 < r <= 1`.
The allowed poses for the radius `r` have a strong deformation retraction onto the allowed poses for
the radius 1. These are the grid cells all of whose corners are legal, see `cells_legal`. Some bars
can be wheels, and full turns of the wheels do not matter for the deformation. -/
theorem wheel_retract (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars) :
    ∃ H, Retraction (Turning M wheel r) (Turning M wheel (mark 1)) H ∧
      ∀ s x (n : I → Int), (∀ i, ¬ wheel i → n i = 0) →
        H s (fun i => shift (x i) ((M.top i + 1) * n i)) =
          fun i => shift (H s x i) ((M.top i + 1) * n i) := by
  obtain ⟨l, L⟩ := lists_exist M all
  obtain ⟨small, big⟩ := range_half ok
  have pos : lt zero r := lt_trans half_pos big
  obtain ⟨c, hc⟩ := often (minus_pos small)
  have mild : ∀ {x : I → Real} (s : Real), Turning M wheel r x →
      Mild c (lower s (depth M wheel l x)) := fun s h =>
    mild_of hc (le_trans (low_le_right _ _) (depth_small L pos ok.2 h))
  refine ⟨shrink M wheel c l, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- a smaller radius allows more
    intro x h
    refine ⟨h.track, fun i j ne a b la lb bad m n rm rn near =>
      h.apart i j ne a b la lb bad m n rm rn ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · exact lt_of_le_lt (shift_mono _ (neg_le ok.2)) near.1.1
    · exact lt_of_lt_le near.1.2 (shift_mono _ ok.2)
    · exact lt_of_le_lt (shift_mono _ (neg_le ok.2)) near.2.1
    · exact lt_of_lt_le near.2.2 (shift_mono _ ok.2)
  · intro x _
    funext i
    show push c (lower (mark 0) _) _ = _
    rw [mark_zero, low_left depth_nonneg, push_still]
  · intro x h
    have d := depth_small L pos ok.2 h
    have e : lower (mark 1) (depth M wheel l x) = depth M wheel l x :=
      low_right (le_trans d (le_trans (le_of_lt small) half_one))
    have under := lt_of_le_lt d small
    refine ⟨fun i w => push_track (h.track i w), fun i j ne a b la lb bad m n rm rn near => ?_⟩
    have near : Close (mark 1) (push c (lower (mark 1) (depth M wheel l x)) (x i)) m ∧
      Close (mark 1) (push c (lower (mark 1) (depth M wheel l x)) (x j)) n := near
    rw [e] at near
    have deep := peak_ge (f := fun p : I × I × Nat × Nat => lower (hat M wheel p.1 p.2.2.1 (x p.1))
      (hat M wheel p.2.1 p.2.2.2 (x p.2.1))) (L.all i j a b ne la lb bad)
    have deep : le (lower (hat M wheel i a (x i)) (hat M wheel j b (x j)))
      (depth M wheel l x) := deep
    rcases total (hat M wheel i a (x i)) (hat M wheel j b (x j)) with t | t
    · rw [low_left t] at deep
      exact landed under rm deep near.1
    · rw [low_right t] at deep
      exact landed under rn deep near.2
  · intro x h s hs
    funext i
    show push c (lower s _) _ = _
    rw [depth_zero L h, low_right (by rw [← mark_zero]; exact hs.1), push_still]
  · exact fun x h s _ => push_turning ok h _
  · exact fun hz hu hx i => tend_push (hu.low (tend_depth hx)) (hx i) (mild _ hz)
  · intro s x n flat
    have turn : ∀ i a, hat M wheel i a (shift (x i) ((M.top i + 1) * n i)) = hat M wheel i a (x i) := by
      intro i a
      by_cases w : wheel i
      · have reads : ∀ k : Int, Reads M wheel i (k + (M.top i + 1) * n i) a = Reads M wheel i k a := by
          intro k
          refine propext ⟨fun h => ?_, fun h => ?_⟩
          · refine .inr ⟨w, ?_⟩
            rcases h with h | ⟨_, m, h⟩
            · exact ⟨-n i, by rw [Int.mul_neg]; omega⟩
            · exact ⟨m - n i, by rw [Int.mul_sub]; omega⟩
          · refine .inr ⟨w, ?_⟩
            rcases h with h | ⟨_, m, h⟩
            · exact ⟨n i, by omega⟩
            · exact ⟨m + n i, by rw [Int.mul_add]; omega⟩
        generalize (M.top i + 1 : Int) * n i = t at *
        unfold hat cellHat
        rw [whole_shift, reads, (by omega : whole (x i) + t + 1 = whole (x i) + 1 + t), reads,
          neg_shift, shift_shift, shift_shift, (by omega : -t + (whole (x i) + 1 + t) = whole (x i) + 1),
          (by omega : t + -(whole (x i) + t) = -whole (x i))]
      · rw [flat i w, Int.mul_zero, shift_zero]
    have same : depth M wheel l (fun i => shift (x i) ((M.top i + 1) * n i)) = depth M wheel l x := by
      unfold depth
      congr 1
      funext p
      rw [turn, turn]
    funext i
    show push c (lower s (depth M wheel l _)) _ = shift (push c (lower s (depth M wheel l x)) (x i)) _
    rw [same, push_turn]

/-- The corners of the smallest grid cell that contains the pose `x`. -/
def Corner (x : I → Real) (v : I → Int) : Prop := ∀ i, Close (mark 1) (x i) (v i)

open Classical in
/-- **The radius 1 gives the grid cells with legal corners.** A pose is allowed for the radius 1
exactly when its sliders are on their tracks and every corner of its smallest grid cell is legal. -/
theorem cells_legal : Turning M wheel (mark 1) x ↔
    (∀ i, ¬ wheel i → le zero (x i) ∧ le (x i) (mark (M.top i))) ∧
      ∀ v, Corner x v → M.Legal (CrossbarGrid.res M v) := by
  constructor
  · intro h
    refine ⟨h.track, fun v corner => ⟨fun i => CrossbarGrid.res_low v i, fun i j ne =>
      Classical.byContradiction fun bad => ?_⟩⟩
    have on : ∀ i, ¬ wheel i → 0 ≤ v i ∧ v i ≤ M.top i := fun i w =>
      CrossbarGrid.close_nat (le_self _) (h.track i w) (corner i)
    exact h.apart i j ne _ _ (CrossbarGrid.res_low v i) (CrossbarGrid.res_low v j) bad (v i) (v j)
      (CrossbarGrid.res_reads (on i)) (CrossbarGrid.res_reads (on j)) ⟨corner i, corner j⟩
  · rintro ⟨track, legal⟩
    refine ⟨track, fun i j ne a b la lb bad m n rm rn near => bad ?_⟩
    let v : I → Int := fun k => if k = i then m else if k = j then n else whole (x k)
    have vi : v i = m := if_pos rfl
    have vj : v j = n := (if_neg (Ne.symm ne)).trans (if_pos rfl)
    have corner : Corner x v := by
      intro k
      by_cases ki : k = i
      · rw [ki, vi]; exact near.1
      · by_cases kj : k = j
        · rw [kj, vj]; exact near.2
        · have : v k = whole (x k) := (if_neg ki).trans (if_neg kj)
          rw [this]
          have w := in_whole (x k)
          refine ⟨lt_of_lt_le ?_ w.1, ?_⟩
          · rw [neg_mark, shift_mark]
            exact lt_mark (by omega)
          · rw [shift_mark, Int.add_comm]
            exact below_next _
    have := (legal v corner).fit i j ne
    rwa [CrossbarGrid.res_eq la (by rw [vi]; exact rm),
      CrossbarGrid.res_eq lb (by rw [vj]; exact rn)] at this

end

section
variable {I J K S : Type} {D : Filter J} {a b r : Real} {c : Nat} {e : Real}
variable {M : Machine I} {wheel : I → Prop} {x : I → Real}

/-! ### Machines without wheels -/

/-- Without wheels `Turning` is the same as `Fits` of CrossbarGrid.lean. -/
theorem turning_fits (one : le r (mark 1)) : Turning M (fun _ => False) r x ↔ Fits M r x := by
  have read : ∀ {i m n}, Reads M (fun _ => False) i m n ↔ m = (n : Int) := fun {i m n} =>
    ⟨fun h => h.elim id fun h => h.1.elim, .inl⟩
  constructor
  · intro h
    refine ⟨fun i => h.track i id, fun i j ne a b bad near => ?_⟩
    have la := (CrossbarGrid.close_nat one (h.track i id) near.1).2
    have lb := (CrossbarGrid.close_nat one (h.track j id) near.2).2
    exact h.apart i j ne a b (by omega) (by omega) bad a b (read.2 rfl) (read.2 rfl) near
  · intro h
    refine ⟨fun i _ => h.track i, fun i j ne a b _ _ bad m n rm rn near => ?_⟩
    rw [read.1 rm, read.1 rn] at near
    exact h.apart i j ne a b bad near

/-- **The same for the machines of PairGates.lean.** -/
theorem grid_retract (ok : InRange r) {bars : List I} (all : ∀ i, i ∈ bars) :
    ∃ H, Retraction (Fits M r) (Fits M (mark 1)) H := by
  obtain ⟨H, h, _⟩ := wheel_retract (M := M) (wheel := fun _ => False) ok all
  have e : ∀ {r : Real}, le r (mark 1) → Turning M (fun _ => False) r = Fits M r :=
    fun one => funext fun x => propext (turning_fits one)
  rw [e ok.2, e (le_self _)] at h
  exact ⟨H, h⟩

/-- A pose is allowed for the radius 1 exactly when its bars are on their tracks and every corner of
its smallest grid cell is a legal grid pose. -/
theorem corners_legal : Fits M (mark 1) x ↔
    (∀ i, le zero (x i) ∧ le (x i) (mark (M.top i))) ∧
      ∀ p : I → Nat, CrossbarGrid.Seated (mark 1) x p → M.Legal p := by
  constructor
  · exact fun h => ⟨h.track, fun p near => (CrossbarGrid.slide_home (le_self _) h near).1⟩
  · rintro ⟨track, legal⟩
    refine (turning_fits (le_self _)).1 (cells_legal.2 ⟨fun i _ => track i, fun v corner => ?_⟩)
    refine legal _ fun i => ?_
    have n := CrossbarGrid.close_nat (le_self _) (track i) (corner i)
    have : (CrossbarGrid.res M v i : Int) = v i := by
      rw [CrossbarGrid.res_cast, Int.emod_eq_of_lt n.1 (by omega)]
    rw [this]
    exact corner i

/-! ### Paths and loops -/

/-- A set of poses as a region with coordinatewise convergence. -/
def region (X : (I → Real) → Prop) : Region (I → Real) := ⟨X, BitsTend⟩

theorem stroke_zero : Stroke (mark 0 : Real) := PlatePaths.first
theorem stroke_one : Stroke (mark 1 : Real) := PlatePaths.last

variable {X A : (I → Real) → Prop} {H : Real → (I → Real) → I → Real} {u v : I → Real}
  {p q : Real → I → Real}

theorem clip_same {t : Real} (h : Stroke t) : clip t = t := by
  rw [clip, low_left h.2, high_right h.1]

/-- **Every path can be deformed into the cells.** The path runs in `X` between two poses of `A`, and
both ends stay fixed. -/
theorem Retraction.every_path (R : Retraction X A H) (hu : A u) (hv : A v)
    (path : Path (region X) u v p) :
    Path (region A) u v (fun t => H (mark 1) (p (clip t))) ∧
      Same (region X) u v p (fun t => H (mark 1) (p (clip t))) := by
  have legal : ∀ t, X (p (clip t)) := fun t => path.legal _ (clip_stroke t)
  have move : ∀ {J : Type} {D : Filter J} {x y : J → Real} {s t : Real}, Tend D x s →
      Tend D y t → BitsTend D (fun j => H (x j) (p (clip (y j)))) (H s (p (clip t))) :=
    fun hx hy => R.cont (legal _) hx (path.cont hy.clipped)
  have first : p (clip (mark 0)) = u := by rw [clip_same stroke_zero, path.start]
  have last : p (clip (mark 1)) = v := by rw [clip_same stroke_one, path.finish]
  refine ⟨⟨?_, ?_, fun t _ => R.finish _ (legal t), fun h => move (tend_const _) h⟩,
    fun s t => H s (p (clip t)), fun s hs => ⟨?_, ?_⟩, fun t ht => ⟨?_, rfl⟩,
    fun s t hs _ => R.inside _ (legal t) s hs, fun hx hy => move hx hy⟩
  · show H (mark 1) (p (clip (mark 0))) = u
    rw [first, R.still u hu _ stroke_one]
  · show H (mark 1) (p (clip (mark 1))) = v
    rw [last, R.still v hv _ stroke_one]
  · show H s (p (clip (mark 0))) = u
    rw [first, R.still u hu s hs]
  · show H s (p (clip (mark 1))) = v
    rw [last, R.still v hv s hs]
  · show H (mark 0) (p (clip t)) = p t
    rw [clip_same ht, R.start _ (path.legal t ht)]

/-- **The cells keep apart what is apart.** Two paths in the cells can be deformed into each other
through all allowed poses exactly when this is possible inside the cells. -/
theorem Retraction.same_paths (R : Retraction X A H) (hp : Path (region A) u v p)
    (hq : Path (region A) u v q) : Same (region X) u v p q ↔ Same (region A) u v p q := by
  constructor
  · rintro ⟨h, ends, sides, legal, cont⟩
    have inn : ∀ s t, X (h (clip s) (clip t)) := fun s t => legal _ _ (clip_stroke s) (clip_stroke t)
    have hu : A u := hp.start ▸ hp.legal _ stroke_zero
    have hv : A v := hp.finish ▸ hp.legal _ stroke_one
    refine ⟨fun s t => H (mark 1) (h (clip s) (clip t)), fun s hs => ⟨?_, ?_⟩,
      fun t ht => ⟨?_, ?_⟩, fun s t _ _ => R.finish _ (inn s t),
      fun hx hy => R.cont (inn _ _) (tend_const _) (cont hx.clipped hy.clipped)⟩
    · show H _ (h (clip s) (clip (mark 0))) = u
      rw [clip_same hs, clip_same stroke_zero, (ends s hs).1, R.still u hu _ stroke_one]
    · show H _ (h (clip s) (clip (mark 1))) = v
      rw [clip_same hs, clip_same stroke_one, (ends s hs).2, R.still v hv _ stroke_one]
    · show H _ (h (clip (mark 0)) (clip t)) = p t
      rw [clip_same stroke_zero, clip_same ht, (sides t ht).1,
        R.still _ (hp.legal t ht) _ stroke_one]
    · show H _ (h (clip (mark 1)) (clip t)) = q t
      rw [clip_same stroke_one, clip_same ht, (sides t ht).2,
        R.still _ (hq.legal t ht) _ stroke_one]
  · rintro ⟨h, ends, sides, legal, cont⟩
    exact ⟨h, ends, sides, fun s t hs ht => R.sub _ (legal s t hs ht), cont⟩

end

end
end CrossbarRetract
