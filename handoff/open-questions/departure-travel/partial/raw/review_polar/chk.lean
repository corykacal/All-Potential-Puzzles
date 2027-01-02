-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The counting step of research/travel/polar_average.md.

Labels live in any type with a distance in whole units. Going once around a
closed loop replaces a label by its opposite, at distance `half`. Then the
steps of every labelled loop add up to at least `half`. If a family of copies
of the loop has the same total on each of `m` equal steps, that common total
times `m`, plus the total of one remainder step, is at least `half` per copy.
Real distances, circles, quaternions and the limit are not covered here.
-/
namespace HalfTurnLoop

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

theorem sum_add (f g : Nat → Nat) (n : Nat) :
    sum (fun i => f i + g i) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_mono {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem sum_const (c n : Nat) : sum (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Nat.succ_mul]

theorem sum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sum f n = sum g n :=
  Nat.le_antisymm (sum_mono fun i hi => Nat.le_of_eq (h i hi))
    (sum_mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem sum_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sum (fun i => sum (f i) n) m = sum (fun j => sum (fun i => f i j) m) n := by
  induction m with
  | zero => simp [sum, sum_const]
  | succ m ih => simp only [sum, ih, sum_add]

structure Labels (K : Type) where
  dist : K → K → Nat
  opp : K → K
  half : Nat
  same : ∀ a, dist a a = 0
  tri : ∀ a b c, dist a c ≤ dist a b + dist b c
  far : ∀ a, dist a (opp a) = half

variable {K : Type} (L : Labels K)

theorem path (k : Nat → K) (n : Nat) :
    L.dist (k 0) (k n) ≤ sum (fun i => L.dist (k i) (k (i+1))) n := by
  induction n with
  | zero => exact Nat.le_of_eq (L.same _)
  | succ n ih => exact Nat.le_trans (L.tri _ (k n) _) (Nat.add_le_add_right ih _)

/-- A loop that returns to the opposite label costs at least half a turn. -/
theorem loop (k : Nat → K) (n : Nat) (turn : k n = L.opp (k 0)) :
    L.half ≤ sum (fun i => L.dist (k i) (k (i+1))) n := by
  have h := path L k n
  rwa [turn, L.far] at h

/-- `copies` loops, `m` steps with a common total `step` and one remainder step. -/
theorem average (k : Nat → Nat → K) (copies m step rest : Nat)
    (turn : ∀ c, c < copies → k c (m+1) = L.opp (k c 0))
    (equal : ∀ i, i < m → sum (fun c => L.dist (k c i) (k c (i+1))) copies = step)
    (last : sum (fun c => L.dist (k c m) (k c (m+1))) copies = rest) :
    copies * L.half ≤ m * step + rest := by
  have h := sum_mono fun c hc => loop L (k c) (m+1) (turn c hc)
  rw [sum_const, sum_swap] at h
  have e := sum_congr equal
  rw [sum_const] at e
  simpa only [sum, e, last] using h

end HalfTurnLoop
#print axioms HalfTurnLoop.loop
#print axioms HalfTurnLoop.average
