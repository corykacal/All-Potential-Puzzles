prelude
import Init

/-!
Uniform loss and whole-number budget tests for research/gates/two_integer.md.

Each input clears denominators separately. With unit d, u_i is d*M/8^i,
x_i and p_i are the scaled coordinate sums, l_i the slack x_i/8-p_i,
and e_i,f_i the two scaled positive-part mismatch sums at switch i.
Only the start needs a nonnegative deficit. Later x_i may exceed u_i.

A piecewise linear potential replaces the backwards geometric weights.
It gives the uniform coefficient 9/(224 M) on the unscaled half-bill,
or 9/M on the full bill after multiplying by 224. The final comparison
requires a separately supplied positive lower bound on a failed prefix.
It does not prove compactness, cone encoding, or the path reduction.
-/

namespace IntegerPenalty

structure Visit where
  u : Int
  x : Int
  p : Int
  l : Int
  e : Int
  f : Int

def delta (a : Visit) := a.u - a.x
def mismatch (a : Visit) := a.l + a.f + a.e

structure Valid (a : Visit) : Prop where
  slack : 8*(a.p+a.l) = a.x
  nl : 0 ≤ a.l
  ne : 0 ≤ a.e
  nf : 0 ≤ a.f

structure Link (a b : Visit) : Prop where
  ideal : 8*b.u = a.u
  balance : b.x + a.f = a.p + a.e

structure Trace (t : Nat → Visit) (r : Nat) : Prop where
  start : (t 0).x ≤ (t 0).u
  valid : ∀ i, i ≤ r → Valid (t i)
  step : ∀ i, i < r → Link (t i) (t (i+1))

variable {a b : Visit} {M d q : Int} {t : Nat → Visit} {k r : Nat}

theorem recurrence (ok : Valid a) (step : Link a b) :
    8*delta b = delta a + 8*(a.l + a.f - a.e) := by
  have := ok.slack
  have := step.ideal
  have := step.balance
  unfold delta
  omega

def beta (M : Int) := 504*M+63

/-- Small slope for deficits, large slope for excess mass. -/
def potential (M v : Int) := min (144*v) (beta M*v)

theorem positive_branch (hm : 1 ≤ M) {v : Int} (h : 0 ≤ v) :
    potential M v = 144*v := by
  have le := Int.mul_le_mul_of_nonneg_right (show 144 ≤ beta M by unfold beta; omega) h
  simp [potential, Int.min_def, le]

theorem negative_branch (hm : 1 ≤ M) {v : Int} (h : v ≤ 0) :
    potential M v = beta M*v := by
  have le := Int.mul_le_mul_of_nonpos_right (show 144 ≤ beta M by unfold beta; omega) h
  unfold potential
  rw [Int.min_def]
  split <;> omega

/-- The slope 144 is chosen so that 126 + 144/8 = 144.
    The second slope is the coefficient of the final visit. -/
theorem local_bound (hm : 1 ≤ M) (ok : Valid a) (step : Link a b) :
    potential M (delta a) + 144*mismatch a ≤
      126*delta a + 896*M*a.e + potential M (delta b) := by
  have recu := recurrence ok step
  have l := ok.nl
  have f := ok.nf
  have e := ok.ne
  have low : 144 ≤ beta M := by unfold beta; omega
  have loss := Int.mul_le_mul_of_nonneg_right
    (show beta M+144 ≤ 896*M by unfold beta; omega) e
  rw [Int.add_mul] at loss
  unfold mismatch
  have upper := Int.min_le_left (144*delta a) (beta M*delta a)
  change potential M (delta a) ≤ _ at upper
  by_cases h : 0 ≤ delta b
  · rw [positive_branch hm h]
    have spare := Int.mul_le_mul_of_nonneg_right low e
    omega
  · rw [negative_branch hm (show delta b ≤ 0 by omega)]
    have jump := congrArg (fun z => beta M * z) recu
    change beta M*(8*delta b) = beta M*(delta a+8*(a.l+a.f-a.e)) at jump
    rw [Int.mul_left_comm, Int.mul_add, Int.mul_left_comm (beta M) 8,
        Int.mul_sub, Int.mul_add (beta M)] at jump
    have priceL := Int.mul_le_mul_of_nonneg_right low l
    have priceF := Int.mul_le_mul_of_nonneg_right low f
    by_cases first : 0 ≤ delta a
    · have priceA := Int.mul_le_mul_of_nonneg_right low first
      omega
    · rw [negative_branch hm (show delta a ≤ 0 by omega)]
      have priceA := Int.mul_le_mul_of_nonpos_right low (show delta a ≤ 0 by omega)
      omega

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, g => total n g + g n

def mistakes (t : Nat → Visit) (n : Nat) := total n (fun i => mismatch (t i))

def slacks (t : Nat → Visit) (n : Nat) := total n (fun i => (t i).l)

def defect (t : Nat → Visit) (n : Nat) := delta (t 0) + mistakes t n

theorem mistakes_mono (ok : Trace t r) (h : k ≤ r) :
    mistakes t k ≤ mistakes t r := by
  induction r with
  | zero => rw [show k = 0 by omega]; exact Int.le_refl _
  | succ n ih =>
    by_cases eq : k = n+1
    · rw [eq]; exact Int.le_refl _
    have small := ih ⟨ok.start, fun i hi => ok.valid i (by omega),
      fun i hi => ok.step i (by omega)⟩ (by omega)
    obtain ⟨_,l,e,f⟩ := ok.valid n (by omega)
    simp only [mistakes, total, mismatch] at small ⊢
    omega

theorem slacks_mono (ok : Trace t r) (h : k ≤ r) :
    slacks t k ≤ slacks t r := by
  induction r with
  | zero => rw [show k = 0 by omega]; exact Int.le_refl _
  | succ n ih =>
    by_cases eq : k = n+1
    · rw [eq]; exact Int.le_refl _
    have small := ih ⟨ok.start, fun i hi => ok.valid i (by omega),
      fun i hi => ok.step i (by omega)⟩ (by omega)
    have := (ok.valid n (by omega)).nl
    simp only [slacks, total] at small ⊢
    omega

theorem defect_mono (ok : Trace t r) (h : k ≤ r) :
    defect t k ≤ defect t r :=
  Int.add_le_add_left (mistakes_mono ok h) _

theorem defect_nonneg (ok : Trace t r) : 0 ≤ defect t r := by
  have h := defect_mono ok (Nat.zero_le _)
  have := ok.start
  simp only [defect, delta, mistakes, total] at h ⊢
  omega

/-- Contributions to the discount in units of 1/(448*M*d) on the
    half-bill. The e term is subtracted since it increases travel. -/
def reward (M : Int) (a : Visit) := 112*(a.x+a.p) - 896*M*a.e
def finalReward (M : Int) (a : Visit) := 56*(8*M+1)*(a.x+a.p)

theorem telescope (hm : 1 ≤ M) (ok : Trace t r) :
    potential M (delta (t 0)) + 144*mistakes t r + 112*slacks t r ≤
      144*((t 0).u - (t r).u) - total r (fun i => reward M (t i)) +
        potential M (delta (t r)) := by
  induction r with
  | zero => simp [mistakes, slacks, total]
  | succ n ih =>
    have prev := ih ⟨ok.start, fun i hi => ok.valid i (by omega),
      fun i hi => ok.step i (by omega)⟩
    have step := ok.step n (by omega)
    have jump := local_bound hm (ok.valid n (by omega)) step
    have := step.ideal
    obtain ⟨slack,_,_,_⟩ := ok.valid n (by omega)
    have balance : 126*delta (t n) + 112*(t n).l =
        126*(t n).u - 112*((t n).x+(t n).p) := by unfold delta; omega
    simp only [mistakes, slacks, total, reward] at prev ⊢
    omega

theorem terminal (hm : 1 ≤ M) (ok : Valid a) :
    potential M (delta a) ≤ beta M*a.u - finalReward M a := by
  have above := Int.min_le_right (144*delta a) (beta M*delta a)
  change potential M (delta a) ≤ _ at above
  have slack := ok.slack
  have l := ok.nl
  have base : 56*(a.x+a.p) ≤ 63*a.x := by omega
  have scaled := Int.mul_le_mul_of_nonneg_left base (show 0 ≤ 8*M+1 by omega)
  rw [Int.mul_left_comm, Int.mul_left_comm _ 63, ← Int.mul_assoc,
      ← Int.mul_assoc 63, show 63*(8*M+1) = beta M by unfold beta; omega] at scaled
  rw [show delta a = a.u-a.x from rfl, Int.mul_sub] at above
  unfold finalReward delta
  omega

/-- For A the starting discount vanishes. For B it is an ordinary
    interior discount. The last visit always has its own weight. -/
def gain (M : Int) (startB : Bool) (t : Nat → Visit) (r : Nat) :=
  total r (fun i => reward M (t i)) + finalReward M (t r) -
    (if startB then 0 else 112*((t 0).x+(t 0).p))

def target (M : Int) (startB : Bool) (t : Nat → Visit) (r : Nat) :=
  (if startB then 144 else 18)*(t 0).u + (beta M-144)*(t r).u

/-- A stronger certificate retains every interior slack payment and
    separates the initial deficit from the transfer mismatches. -/
def weighted (t : Nat → Visit) (k : Nat) :=
  18*delta (t 0) + 144*mistakes t k + 112*(slacks t k - (t 0).l)

theorem weighted_prefix (hm : 1 ≤ M) (ok : Trace t r)
    (hk : k ≤ r) (startB : Bool) :
    gain M startB t r + weighted t k ≤ target M startB t r := by
  have walk := telescope hm ok
  have last := terminal hm (ok.valid r (Nat.le_refl _))
  have init : 0 ≤ delta (t 0) := by unfold delta; have := ok.start; omega
  rw [positive_branch hm init] at walk
  have := mistakes_mono ok hk
  have := slacks_mono ok hk
  obtain ⟨slack,l,_,_⟩ := ok.valid 0 (Nat.zero_le _)
  unfold target gain weighted
  rw [Int.sub_mul]
  unfold delta at init walk last ⊢
  cases startB <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

theorem uniform (hm : 1 ≤ M) (ok : Trace t r) (hr : 0 < r) (startB : Bool) :
    gain M startB t r + 18*defect t r ≤ target M startB t r := by
  have first := slacks_mono ok (show 1 ≤ r by omega)
  change 0 + (t 0).l ≤ slacks t r at first
  have pos := mistakes_mono ok (Nat.zero_le _)
  change 0 ≤ mistakes t r at pos
  have loss := weighted_prefix hm ok (Nat.le_refl _) startB
  unfold weighted at loss
  unfold defect
  omega

theorem prefix_loss (hm : 1 ≤ M) (ok : Trace t r) (hr : 0 < r)
    (hk : k ≤ r) (startB : Bool) :
    gain M startB t r + 18*defect t k ≤ target M startB t r := by
  have := uniform hm ok hr startB
  have := defect_mono ok hk
  omega

/-- A zero defect forces exact transfer at each step of the prefix. -/
theorem exact_prefix (ok : Trace t r) (hk : k ≤ r) (zero : defect t k = 0) :
    (t 0).u = (t 0).x ∧
    ∀ i, i < k → (t i).l = 0 ∧ (t i).e = 0 ∧ (t i).f = 0 ∧
      (t (i+1)).x = (t i).p := by
  have trace : ∀ n, n ≤ r → Trace t n := fun n hn =>
    ⟨ok.start, fun i hi => ok.valid i (by omega), fun i hi => ok.step i (by omega)⟩
  have h := mistakes_mono (trace k hk) (Nat.zero_le _)
  change 0 ≤ mistakes t k at h
  have := ok.start
  unfold defect delta at zero
  refine ⟨by omega, ?_⟩
  intro i hi
  have small := mistakes_mono (trace k hk) (show i+1 ≤ k by omega)
  have pos := mistakes_mono (trace i (by omega)) (Nat.zero_le _)
  change 0 ≤ mistakes t i at pos
  change mistakes t i + mismatch (t i) ≤ mistakes t k at small
  unfold mismatch at small
  obtain ⟨_,l,e,f⟩ := ok.valid i (by omega)
  have := (ok.step i (by omega)).balance
  omega

def Perfect (t : Nat → Visit) (r : Nat) :=
  ∀ i, i ≤ r → (t i).x = (t i).u ∧ (t i).l = 0 ∧ (t i).e = 0

theorem perfect_sum (M : Int) (ok : Trace t r) (clean : Perfect t r) :
    total r (fun i => reward M (t i)) = 144*((t 0).u-(t r).u) := by
  induction r with
  | zero => simp [total]
  | succ n ih =>
    have prev := ih ⟨ok.start, fun i hi => ok.valid i (by omega),
      fun i hi => ok.step i (by omega)⟩ (fun i hi => clean i (by omega))
    obtain ⟨x,l,e⟩ := clean n (by omega)
    have := (ok.valid n (by omega)).slack
    have := (ok.step n (by omega)).ideal
    rw [total, prev, reward, e, Int.mul_zero]
    omega

theorem perfect_attains (M : Int) (ok : Trace t r) (clean : Perfect t r)
    (startB : Bool) : gain M startB t r = target M startB t r := by
  have identity : ∀ i, i ≤ r → 56*((t i).x+(t i).p) = 63*(t i).u := by
    intro i hi
    obtain ⟨x,l,_⟩ := clean i hi
    have := (ok.valid i hi).slack
    omega
  have last : finalReward M (t r) = beta M*(t r).u := by
    unfold finalReward
    rw [Int.mul_assoc, Int.mul_left_comm, identity r (Nat.le_refl _),
      ← Int.mul_assoc, Int.mul_comm (8*M+1), show 63*(8*M+1) = beta M by unfold beta; omega]
  have first := identity 0 (Nat.zero_le _)
  unfold gain target
  rw [perfect_sum M ok clean, last, Int.sub_mul]
  cases startB <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

theorem decay (ok : Trace t r) : (8:Int)^r * (t r).u = (t 0).u := by
  induction r with
  | zero => simp
  | succ n ih =>
    have prev := ih ⟨ok.start, fun i hi => ok.valid i (by omega),
      fun i hi => ok.step i (by omega)⟩
    rw [Int.pow_succ, Int.mul_assoc, (ok.step n (by omega)).ideal, prev]

theorem growth (r : Nat) : (r : Int)+1 ≤ (8:Int)^r := by
  induction r with
  | zero => exact Int.le_refl _
  | succ n ih => rw [Int.pow_succ, Int.ofNat_succ]; omega

/-- The complete bill has scale 2*M*d, including the unscaled rail. -/
def scale (M d : Int) := 2*(M*d)

def gross (m : Nat) (startB : Bool) (r : Nat) : Int :=
  2*(r : Int)+3 + 224*(6*(m : Int) + (if startB then 3 else 1) + 2*(r : Int))

def cutoff (m : Nat) (startB : Bool) (r : Nat) :=
  gross m startB r - (if startB then 72 else 9)

def plain (M d : Int) (m : Nat) (startB : Bool) (t : Nat → Visit) (r : Nat) :=
  scale M d*gross m startB r - target M startB t r

def lower (M d : Int) (m : Nat) (startB : Bool) (t : Nat → Visit) (r : Nat) :=
  scale M d*gross m startB r - gain M startB t r

theorem plain_formula (start : (t 0).u = M*d) (m : Nat) (startB : Bool) (r : Nat) :
    plain M d m startB t r =
      scale M d * cutoff m startB r - (504*M-81)*(t r).u := by
  unfold plain target cutoff beta
  rw [start, Int.mul_sub, show 504*M+63-144 = 504*M-81 by omega]
  unfold scale
  cases startB <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

theorem plain_fits (hm : 1 ≤ M) (hd : 0 < d) (ok : Trace t r)
    (start : (t 0).u = M*d) (m : Nat) (startB : Bool) :
    plain M d m startB t r < scale M d * cutoff m startB r := by
  rw [plain_formula start]
  have pos : 0 < (t r).u := by
    have eq := decay ok
    rw [start] at eq
    by_cases h : (t r).u ≤ 0
    · have bad := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (8:Int)^r by
        have := growth r; omega)
      rw [eq, Int.mul_zero] at bad
      have := Int.mul_pos (show 0 < M by omega) hd
      omega
    · omega
  have := Int.mul_pos (show 0 < 504*M-81 by omega) pos
  omega

/-- A prefix with defect at least 1/q in unscaled units beats the
    residual geometric discount whenever the displayed comparison holds. -/
theorem beats_tail (hd : 0 < d) (hq : 0 < q) (ok : Trace t r)
    (start : (t 0).u = M*d) (cert : d ≤ q * defect t k)
    (far : q*(504*M-81)*M < 18*(8:Int)^r) :
    (504*M-81)*(t r).u < 18*defect t k := by
  have pos : 0 < (8:Int)^r := by have := growth r; omega
  have a := Int.mul_lt_mul_of_pos_right far hd
  rw [Int.mul_assoc _ M, ← start, ← decay ok, Int.mul_left_comm _ ((8:Int)^r),
      Int.mul_assoc q, ← Int.mul_assoc ((8:Int)^r)] at a
  have b := Int.mul_le_mul_of_nonneg_left cert (show 0 ≤ 18*(8:Int)^r by omega)
  have strict := Int.lt_of_lt_of_le a b
  rw [Int.mul_assoc 18, ← Int.mul_assoc ((8:Int)^r) q, Int.mul_left_comm 18] at strict
  exact Int.lt_of_mul_lt_mul_left strict (Int.mul_nonneg (by omega) (by omega))

theorem integer_split (hm : 1 ≤ M) (hd : 0 < d) (hq : 0 < q)
    (ok : Trace t r) (hr : 0 < r) (start : (t 0).u = M*d)
    (hk : k ≤ r) (cert : d ≤ q * defect t k)
    (far : q*(504*M-81)*M < 18*(8:Int)^r) (m : Nat) (startB : Bool) :
    plain M d m startB t r < scale M d * cutoff m startB r ∧
    scale M d * cutoff m startB r < lower M d m startB t r := by
  refine ⟨plain_fits hm hd ok start m startB, ?_⟩
  have win := beats_tail hd hq ok start cert far
  have diff := prefix_loss hm ok hr hk startB
  have exactPrice := plain_formula start m startB r
  unfold plain at exactPrice
  unfold lower
  omega

/-- For a sufficiently long list the previous whole-number budget
    cannot pay even the plain bill. -/
theorem previous_fails (hm : 1 ≤ M) (hd : 0 < d) (ok : Trace t r)
    (start : (t 0).u = M*d) (far : 504*M-81 < 2*(8:Int)^r)
    (m : Nat) (startB : Bool) :
    scale M d * (cutoff m startB r - 1) < plain M d m startB t r := by
  have pos : 0 < (8:Int)^r := by have := growth r; omega
  have md := Int.mul_pos (show 0 < M by omega) hd
  have h := Int.mul_lt_mul_of_pos_right far md
  have rem : (504*M-81)*(t r).u < 2*(M*d) := by
    have a : (8:Int)^r*((504*M-81)*(t r).u) < (8:Int)^r*(2*(M*d)) := by
      rw [Int.mul_left_comm, decay ok, start, Int.mul_left_comm _ 2,
          ← Int.mul_assoc 2]
      exact h
    exact Int.lt_of_mul_lt_mul_left a (by omega)
  rw [plain_formula start, Int.mul_sub, Int.mul_one]
  unfold scale
  omega

theorem grows (m : Nat) (startB : Bool) (r : Nat) :
    (r : Int) < cutoff m startB r ∧ cutoff m startB (r+1) = cutoff m startB r + 450 := by
  cases startB <;> simp [cutoff, gross, Int.ofNat_succ] <;> omega

/-- Once a prefix lower bound 1/q is fixed, the onset is independent
    of the denominator d used to represent any particular route. -/
def onset (M q : Int) (k : Nat) :=
  k + 1 + (504*M-81).toNat + (q*(504*M-81)*M).toNat

theorem eventually (hm : 1 ≤ M) (hq : 0 < q) (late : onset M q k ≤ r)
    (hd : 0 < d) (ok : Trace t r) (start : (t 0).u = M*d)
    (cert : d ≤ q * defect t k) (m : Nat) (startB : Bool) :
    scale M d * (cutoff m startB r - 1) < plain M d m startB t r ∧
    plain M d m startB t r < scale M d * cutoff m startB r ∧
    scale M d * cutoff m startB r < lower M d m startB t r := by
  have := growth r
  have := Int.self_le_toNat (504*M-81)
  have := Int.self_le_toNat (q*(504*M-81)*M)
  unfold onset at late
  exact ⟨previous_fails hm hd ok start (by omega) m startB,
    integer_split hm hd hq ok (by omega) start (by omega) cert (by omega) m startB⟩

/-! From movement charges to the weighted expression. A tag has
    scaled reading d + width at A and 3d - width at B. Remove the
    constant setup 6m+z_X and two units per switch. After this removal
    the switch term below is a lower bound, since dropping the second
    positive excess from the swapped blocks can only decrease cost.
    Widths need not maximize the discount, even at the initial A. -/

def size (a : Visit) := a.x + a.p

def Wide (M : Int) (t : Nat → Visit) (w : Nat → Int) (r : Nat) :=
  ∀ i, i ≤ r → 8*M*w i ≤ size (t i)

def movement (startB : Bool) (t : Nat → Visit) (w : Nat → Int) (r : Nat) :=
  -size (t 0) + (if startB then -w 0 else w 0) +
    total r (fun i => size (t i) - size (t (i+1)) + 2*(t i).e - w i - w (i+1))

def credit (startB : Bool) (t : Nat → Visit) (w : Nat → Int) (r : Nat) :=
  total r (fun i => w i - (t i).e) - (if startB then 0 else w 0)

theorem movement_identity (startB : Bool) (t : Nat → Visit) (w : Nat → Int) (r : Nat) :
    movement startB t w r = -size (t r) - w r - 2*credit startB t w r := by
  induction r with
  | zero => cases startB <;> simp [movement, credit, total] <;> omega
  | succ n ih =>
    simp only [movement, credit, total] at ih ⊢
    omega

variable {w : Nat → Int}

private theorem width_charge (hm : 8*M*w r ≤ size (t r)) :
    896*M*w r ≤ 112*((t r).x+(t r).p) := by
  unfold size at hm
  rw [Int.mul_assoc] at hm ⊢
  omega

theorem credit_bound (wide : Wide M t w r) (hr : 0 < r) (startB : Bool) :
    896*M * credit startB t w r ≤
      total r (fun i => reward M (t i)) -
        (if startB then 0 else 112*((t 0).x+(t 0).p)) := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases first : n = 0
    · subst n
      have := width_charge (wide 0 (by omega))
      cases startB <;> simp [credit, total, reward, Int.mul_sub] <;> omega
    have prev := ih (fun i hi => wide i (by omega)) (by omega)
    have localWidth := width_charge (wide n (by omega))
    simp only [credit, total, Int.mul_sub, Int.mul_add, reward] at prev ⊢
    omega

theorem gain_bound (wide : Wide M t w r) (hr : 0 < r) (startB : Bool) :
    -gain M startB t r ≤ 448*M * movement startB t w r := by
  have last : 448*M * (size (t r) + w r) ≤ finalReward M (t r) := by
    have hi := wide r (Nat.le_refl _)
    unfold finalReward size at *
    rw [Int.mul_add 56, ← Int.mul_assoc 56, Int.mul_one, Int.add_mul, Int.mul_add (448*M)]
    rw [Int.mul_assoc] at hi
    rw [Int.mul_assoc 448 M (w r), show (56:Int)*8 = 448 by decide]
    omega
  have earlier := credit_bound wide hr startB
  rw [movement_identity, show -size (t r) - w r = -(size (t r)+w r) by omega,
      Int.mul_sub, Int.mul_neg, ← Int.mul_assoc, Int.mul_right_comm 448 M 2, show (448:Int)*2 = 896 by decide]
  unfold gain
  omega

/-- At the preferred ends of both tag intervals the movement ledger
    equals the weighted ledger, with no slack in the tag bound. -/
theorem full_width (full : ∀ i, i ≤ r → 8*M*w i = size (t i))
    (startB : Bool) :
    -gain M startB t r = 448*M * movement startB t w r := by
  have equal : ∀ i, i ≤ r → 896*M*w i = 112*((t i).x+(t i).p) := by
    intro i hi
    have h := full i hi
    unfold size at h
    rw [Int.mul_assoc] at h ⊢
    omega
  have sums : ∀ n, n ≤ r → 896*M*total n (fun i => w i - (t i).e) =
      total n (fun i => reward M (t i)) := by
    intro n hn
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total, Int.mul_add, ih (by omega), Int.mul_sub, equal n (by omega)]
      rfl
  have last : 448*M*(size (t r) + w r) = finalReward M (t r) := by
    have h := full r (Nat.le_refl _)
    unfold finalReward size at *
    rw [Int.mul_add 56, ← Int.mul_assoc 56, Int.mul_one, Int.add_mul, Int.mul_add (448*M)]
    rw [Int.mul_assoc] at h
    rw [Int.mul_assoc 448 M (w r), show (56:Int)*8 = 448 by decide]
    omega
  rw [movement_identity, show -size (t r) - w r = -(size (t r)+w r) by omega,
      Int.mul_sub, Int.mul_neg, ← Int.mul_assoc, Int.mul_right_comm 448 M 2,
      show (448:Int)*2 = 896 by decide, last, credit, Int.mul_sub, sums r (Nat.le_refl _)]
  unfold gain
  have h := equal 0 (Nat.zero_le _)
  cases startB <;> simp <;> omega

/-- Combine the actual tag choices with the eventual cutoff. The
    rightmost term is the full folded bill after omitting the second
    positive excess on each switch. Any larger bill fails too. -/
theorem movement_split (hm : 1 ≤ M) (hq : 0 < q) (late : onset M q k ≤ r)
    (hd : 0 < d) (ok : Trace t r) (start : (t 0).u = M*d)
    (cert : d ≤ q * defect t k) (wide : Wide M t w r) (m : Nat) (startB : Bool) :
    scale M d * (cutoff m startB r - 1) < plain M d m startB t r ∧
    plain M d m startB t r < scale M d * cutoff m startB r ∧
    scale M d * cutoff m startB r <
      scale M d*gross m startB r + 448*M*movement startB t w r := by
  obtain ⟨a,b,c⟩ := eventually hm hq late hd ok start cert m startB
  have h := gain_bound wide (show 0 < r by unfold onset at late; omega) startB
  unfold lower at c
  exact ⟨a,b,by omega⟩

/-- The origin at every actual visit is a sharpness witness for the
    uniform constant when A starts. Use d=8^r to clear denominators. -/
def zeroRoute (M : Int) (r i : Nat) : Visit :=
  ⟨(8:Int)^(r-i)*M, 0, 0, 0, 0, 0⟩

theorem zero_valid (hm : 1 ≤ M) (r : Nat) : Trace (zeroRoute M r) r := by
  constructor
  · simp only [zeroRoute, Nat.sub_zero]
    exact Int.mul_nonneg (by have := growth r; omega) (by omega)
  · intro i _
    exact ⟨by simp [zeroRoute], Int.le_refl _, Int.le_refl _, Int.le_refl _⟩
  · intro i hi
    constructor
    · simp only [zeroRoute]
      rw [show r-i = (r-(i+1))+1 by omega, Int.pow_succ, Int.mul_comm _ 8,
          Int.mul_assoc]
    · rfl

theorem sharp (hm : 1 ≤ M) (hq : 0 < q) :
    ∃ r : Nat, 0 < r ∧ Trace (zeroRoute M r) r ∧
      q*(target M false (zeroRoute M r) r - gain M false (zeroRoute M r) r) <
        (18*q+1)*defect (zeroRoute M r) r := by
  let n := (q*(beta M-144)).toNat + q.toNat
  have small : q*(beta M-144) < (8:Int)^n := by
    have := Int.self_le_toNat (q*(beta M-144))
    have := growth n
    omega
  have := Int.self_le_toNat q
  refine ⟨n, by omega, zero_valid hm _, ?_⟩
  have vanish : ∀ j, total j (fun i => reward M (zeroRoute M n i)) = 0 ∧
      mistakes (zeroRoute M n) j = 0 := by
    intro j
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      obtain ⟨a,b⟩ := ih
      unfold mistakes at b ⊢
      rw [total, total, a, b]
      simp [reward, mismatch, zeroRoute]
  obtain ⟨a,b⟩ := vanish n
  unfold target gain defect
  rw [a,b]
  simp [zeroRoute, finalReward, delta]
  have h := Int.mul_lt_mul_of_pos_right small (show 0 < M by omega)
  rw [Int.mul_assoc] at h
  rw [Int.mul_add, Int.add_mul, Int.mul_left_comm q 18, Int.mul_assoc 18, Int.one_mul]
  omega

end IntegerPenalty
