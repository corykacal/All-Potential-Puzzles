prelude
import Init

/-!
Signed two-variable rounding for sliding windows.

A fine position x encodes x/D in physical units. At sample t in 1,...,D,
the integer R D t x encodes the output in half units. The same t must be
used for all coordinates at all visits. All lemmas here use Int and Nat.
No geometric or continuity assertions are assumed.
-/

namespace SignedRounding

/-- Doubled half-grid position, written using two integer floors. -/
def R (d t x : Int) := (x + (t - 1)) / d - (-x + (t - 1)) / d

variable {d : Int}

theorem zero (d t : Int) : R d t 0 = 0 := by
  simp [R]

theorem negate (d t x : Int) : R d t (-x) = -(R d t x) := by
  simp only [R, Int.neg_neg]
  omega

theorem monotone (hd : 0 < d) (t : Int) {x y : Int} (le : x ≤ y) :
    R d t x ≤ R d t y := by
  have h := Int.ediv_le_ediv hd (show x + (t-1) ≤ y + (t-1) by omega)
  have k := Int.ediv_le_ediv hd (show -y + (t-1) ≤ -x + (t-1) by omega)
  unfold R
  omega

theorem translate (hd : 0 < d) (t x k : Int) :
    R d t (x + d*k) = R d t x + 2*k := by
  have ne : d ≠ 0 := by omega
  unfold R
  rw [show x + d*k + (t-1) = x + (t-1) + d*k by omega,
      show -(x + d*k) + (t-1) = -x + (t-1) + d*(-k) by rw [Int.mul_neg]; omega,
      Int.add_mul_ediv_left _ k ne, Int.add_mul_ediv_left _ (-k) ne]
  omega

theorem exact_integer (hd : 0 < d) (t k : Int) : R d t (d*k) = 2*k := by
  simpa [zero] using translate hd t 0 k

/-- For 0 ≤ r < d, these are the two reflected thresholds. -/
private theorem remainder (hd : 0 < d) (t r : Int)
    (ht : 1 ≤ t) (th : t ≤ d) (hr : 0 ≤ r) (rh : r < d) :
    R d t r = (if d+1-t ≤ r then 1 else 0) + (if t ≤ r then 1 else 0) := by
  have ne : d ≠ 0 := by omega
  have p : (r+(t-1)) / d = (if d+1-t ≤ r then 1 else 0) := by
    split
    · have z := Int.ediv_eq_zero_of_lt (a := r+(t-1)-d) (b := d) (by omega) (by omega)
      have a := Int.add_mul_ediv_left (r+(t-1)-d) 1 ne
      rw [Int.mul_one, show r+(t-1)-d+d = r+(t-1) by omega, z] at a
      exact a
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have q : (-r+(t-1)) / d = -(if t ≤ r then 1 else 0) := by
    split
    · have z := Int.ediv_eq_zero_of_lt (a := -r+(t-1)+d) (b := d) (by omega) (by omega)
      have a := Int.add_mul_ediv_left (-r+(t-1)) 1 ne
      rw [Int.mul_one, z] at a
      omega
    · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      rfl
  unfold R
  rw [p, q]
  omega

theorem threshold (hd : 0 < d) (t x : Int) (ht : 1 ≤ t) (th : t ≤ d) :
    R d t x = 2*(x/d) + (if t ≤ x%d then 1 else 0) +
      (if d+1-t ≤ x%d then 1 else 0) := by
  have lo := Int.emod_nonneg x (show d ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x hd
  have h := translate hd t (x%d) (x/d)
  rw [Int.emod_add_ediv, remainder hd _ _ ht th lo hi] at h
  omega

/-- Uniform quantization error at most one half unit. -/
theorem error_bound (hd : 0 < d) (t x : Int) (ht : 1 ≤ t) (th : t ≤ d) :
    2*x-d ≤ d*R d t x ∧ d*R d t x ≤ 2*x+d := by
  rw [threshold hd t x ht th]
  have lo := Int.emod_nonneg x (show d ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x hd
  have h := Int.ediv_add_emod x d
  split <;> split <;>
    simp only [Int.mul_add, Int.mul_one, Int.mul_zero, Int.mul_left_comm d 2] <;> omega

/-- In particular, assigning a half-integral pose cannot change it. -/
theorem exact_half (hd : 0 < d) (t x k : Int) (h : 2*x = d*k) :
    R d t x = k := by
  have e := translate hd t (-x) k
  rw [negate, show -x + d*k = x by omega] at e
  omega

/-- A true sign gives the positive literal. -/
def signed (positive : Bool) (x : Int) := if positive then x else -x

theorem commute (d t x : Int) (s : Bool) :
    R d t (signed s x) = signed s (R d t x) := by
  cases s <;> simp [signed, negate]

theorem unary (hd : 0 < d) (t x k : Int) (le : x ≤ d*k) : R d t x ≤ 2*k := by
  have h := monotone hd t le
  rwa [exact_integer hd] at h

/-- The same variable may occur twice, including with equal signs. -/
theorem signed_bound (hd : 0 < d) (t x y k : Int) (s u : Bool)
    (le : signed s x + signed u y ≤ d*k) :
    signed s (R d t x) + signed u (R d t y) ≤ 2*k := by
  have h := monotone hd t (show signed s x ≤ -signed u y + d*k by omega)
  rw [translate hd, negate, commute, commute] at h
  omega

theorem signed_eq (hd : 0 < d) (t x y k : Int) (s u : Bool)
    (eq : signed s x + signed u y = d*k) :
    signed s (R d t x) + signed u (R d t y) = 2*k := by
  have h := translate hd t (-signed u y) k
  rw [negate, commute, show -signed u y + d*k = signed s x by omega, commute] at h
  omega

/-- A row can refer to two arbitrary coordinates of one tuple. A tuple
    may include all visits, so the threshold is shared across time. -/
structure Row (I : Type) where
  left : I
  right : I
  posLeft : Bool
  posRight : Bool
  limit : Int

variable {I : Type}

def Row.holds (r : Row I) (scale : Int) (x : I → Int) :=
  signed r.posLeft (x r.left) + signed r.posRight (x r.right) ≤ scale*r.limit

def feasible (rs : List (Row I)) (scale : Int) (x : I → Int) :=
  ∀ r ∈ rs, r.holds scale x

def rounded (d t : Int) (x : I → Int) (i : I) := R d t (x i)

theorem preserve (hd : 0 < d) (t : Int) {rs : List (Row I)} {x : I → Int}
    (ok : feasible rs d x) : feasible rs 2 (rounded d t x) := by
  intro r hr
  exact signed_bound hd t _ _ _ _ _ (ok r hr)

/-- Sum over the sample points 1 through n. -/
def total : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f (↑n+1)

theorem total_congr (n : Nat) (f g : Int → Int)
    (eq : ∀ t : Int, 1 ≤ t → t ≤ n → f t = g t) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun t l u => eq t l (by omega)), eq _ (by omega) (by omega)]

theorem total_add (n : Nat) (f g : Int → Int) :
    total n (fun t => f t + g t) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_sub (n : Nat) (f g : Int → Int) :
    total n (fun t => f t - g t) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_mul (n : Nat) (p : Int) (f : Int → Int) :
    total n (fun t => p * f t) = p * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Int.mul_add]

theorem total_const (n : Nat) (v : Int) :
    total n (fun _ => v) = ↑n*v := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Int.ofNat_succ, Int.add_mul, Int.one_mul]

private theorem direct_count (n : Nat) (r : Int) (hr : 0 ≤ r) :
    total n (fun t => if t ≤ r then 1 else 0) = min (n : Int) r := by
  induction n with
  | zero => rw [total]; omega
  | succ n ih =>
    rw [total, ih]
    split <;> omega

private theorem reflected_count (n : Nat) (r d : Int) (hr : r ≤ d) :
    total n (fun t => if d+1-t ≤ r then 1 else 0) = max 0 (↑n + r - d) := by
  induction n with
  | zero => rw [total]; omega
  | succ n ih =>
    rw [total, ih]
    split <;> omega

variable {n : Nat}

/-- Each x/n contributes total doubled sample value 2x. -/
theorem unbiased (pos : 0 < n) (x : Int) :
    total n (fun t => R n t x) = 2*x := by
  have p : 0 < (n : Int) := by omega
  have lo := Int.emod_nonneg x (show (n : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x p
  have eq := total_congr n _ _ (fun t l u => threshold p t x l u)
  rw [eq, total_add, total_add, total_const, direct_count _ _ lo,
      reflected_count _ _ _ (by omega), Int.mul_left_comm (n : Int) 2]
  have h := Int.ediv_add_emod x n
  omega

def gap (x y : Int) : Int := ↑(x-y).natAbs

private theorem forward (pos : 0 < n) {x y : Int} (le : x ≤ y) :
    total n (fun t => gap (R n t y) (R n t x)) = 2*gap y x := by
  have p : 0 < (n : Int) := by omega
  have eq : ∀ t : Int, 1 ≤ t → t ≤ n →
      gap (R n t y) (R n t x) = R n t y - R n t x := by
    intro t _ _
    have h := monotone p t le
    exact Int.natAbs_of_nonneg (by omega)
  rw [total_congr n _ _ eq, total_sub, unbiased pos, unbiased pos]
  unfold gap
  rw [Int.natAbs_of_nonneg (by omega), Int.mul_sub]

theorem expected_gap (pos : 0 < n) (x y : Int) :
    total n (fun t => gap (R n t x) (R n t y)) = 2*gap x y := by
  rcases Int.le_total y x with le | le
  · exact forward pos le
  have symm (a b : Int) : gap a b = gap b a := by
    unfold gap
    rw [← Int.neg_sub b a, Int.natAbs_neg]
  simpa only [symm y x, symm (R n _ y) (R n _ x)] using forward pos le

/-- A movement term is the weighted absolute difference of two entries.
    Each endpoint can refer to a different visit. A constant zero entry
    supplies the start and reset. -/
structure Step (I : Type) where
  src : I
  dst : I
  price : Int

def cost (x : I → Int) : List (Step I) → Int
  | [] => 0
  | s :: ss => s.price * gap (x s.src) (x s.dst) + cost x ss

/-- All meters can be evaluated on the same n samples. Each price vector
    has the correct average, including the cost of a constant rail term. -/
theorem expected_cost (pos : 0 < n) (x : I → Int) (ss : List (Step I)) :
    total n (fun t => cost (rounded n t x) ss) = 2*cost x ss := by
  induction ss with
  | nil => simp [cost, total_const]
  | cons s ss ih =>
    simp only [cost]
    rw [total_add, total_mul, ih]
    unfold rounded
    rw [expected_gap pos, Int.mul_left_comm s.price 2, Int.mul_add]

theorem rail_cost (pos : 0 < n) (x : I → Int) (ss : List (Step I)) (rail : Int) :
    total n (fun t => 2*rail + cost (rounded n t x) ss) =
      2*(↑n*rail + cost x ss) := by
  rw [total_add, total_const, expected_cost pos, Int.mul_left_comm (n : Int) 2, Int.mul_add]

private theorem floor_bound (n : Nat) (f : Int → Int) (bound : Int)
    (lo : ∀ t : Int, 1 ≤ t → t ≤ n → bound ≤ f t) :
    ↑n*bound ≤ total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Int.ofNat_succ, Int.add_mul, Int.one_mul]
    have earlier := ih (fun t l u => lo t l (by omega))
    have last := lo (↑n+1) (by omega) (by omega)
    omega

private theorem attain (pos : 0 < n) (f : Int → Int) :
    ∃ t : Int, 1 ≤ t ∧ t ≤ n ∧ ↑n*f t ≤ total n f := by
  have best : ∀ k : Nat, 0 < k →
      ∃ t : Int, 1 ≤ t ∧ t ≤ k ∧ ∀ s : Int, 1 ≤ s → s ≤ k → f t ≤ f s := by
    intro k
    induction k with
    | zero => intro; contradiction
    | succ k ih =>
      intro _
      by_cases first : k = 0
      · subst k
        refine ⟨1, by omega, by omega, ?_⟩
        intro s l u
        rw [show s = 1 by omega]; omega
      obtain ⟨t, l, u, best⟩ := ih (by omega)
      by_cases improves : f (↑k+1) ≤ f t
      · refine ⟨↑k+1, by omega, by omega, ?_⟩
        intro s ls us
        by_cases last : s = ↑k+1
        · rw [last]; omega
        exact Int.le_trans improves (best s ls (by omega))
      · refine ⟨t, l, by omega, ?_⟩
        intro s ls us
        by_cases last : s = ↑k+1
        · rw [last]; omega
        exact best s ls (by omega)
  obtain ⟨t, l, u, h⟩ := best n pos
  exact ⟨t, l, u, floor_bound n f (f t) h⟩

/-- For any one weighted objective there is a half-grid feasible sample
    no more expensive than the input pose, in the same physical units. -/
theorem no_increase (pos : 0 < n) (x : I → Int) (ss : List (Step I))
    {rs : List (Row I)} (ok : feasible rs n x) :
    ∃ t : Int, 1 ≤ t ∧ t ≤ n ∧ feasible rs 2 (rounded n t x) ∧
      ↑n*cost (rounded n t x) ss ≤ 2*cost x ss := by
  obtain ⟨t,l,u,h⟩ := attain pos (fun s => cost (rounded n s x) ss)
  rw [expected_cost pos] at h
  exact ⟨t,l,u,preserve (by omega) _ ok,h⟩

/-! Exact decomposition of a pose on the grid of spacing 1/(2n).
    The first n samples already have the desired total. -/

theorem half_sum (pos : 0 < n) (x : Int) :
    total n (fun t => R (2*↑n) t x) = x := by
  have p : 0 < 2*(n : Int) := by omega
  have lo := Int.emod_nonneg x (show 2*(n : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x p
  have eq := total_congr n _ _ (fun t l u => threshold p t x l (by omega))
  rw [eq, total_add, total_add, total_const, direct_count _ _ lo,
      reflected_count _ _ _ (by omega), Int.mul_left_comm (n : Int) 2]
  have h := Int.ediv_add_emod x (2*(n : Int))
  rw [Int.mul_assoc] at h
  omega

private theorem half_forward (pos : 0 < n) {x y : Int} (le : x ≤ y) :
    total n (fun t => gap (R (2*↑n) t y) (R (2*↑n) t x)) = gap y x := by
  have p : 0 < 2*(n : Int) := by omega
  have eq : ∀ t : Int, 1 ≤ t → t ≤ n →
      gap (R (2*↑n) t y) (R (2*↑n) t x) = R (2*↑n) t y - R (2*↑n) t x := by
    intro t _ _
    have h := monotone p t le
    exact Int.natAbs_of_nonneg (by omega)
  rw [total_congr n _ _ eq, total_sub, half_sum pos, half_sum pos]
  exact (Int.natAbs_of_nonneg (by omega)).symm

theorem half_gap (pos : 0 < n) (x y : Int) :
    total n (fun t => gap (R (2*↑n) t x) (R (2*↑n) t y)) = gap x y := by
  rcases Int.le_total y x with le | le
  · exact half_forward pos le
  have symm (a b : Int) : gap a b = gap b a := by
    unfold gap
    rw [← Int.neg_sub b a, Int.natAbs_neg]
  simpa only [symm y x, symm (R (2*↑n) _ y) (R (2*↑n) _ x)] using half_forward pos le

theorem half_cost (pos : 0 < n) (x : I → Int) (ss : List (Step I)) :
    total n (fun t => cost (rounded (2*↑n) t x) ss) = cost x ss := by
  induction ss with
  | nil => simp [cost, total_const]
  | cons s ss ih =>
    simp only [cost]
    rw [total_add, total_mul, ih]
    unfold rounded
    rw [half_gap pos]

theorem total_mono (n : Nat) (f g : Int → Int)
    (le : ∀ t : Int, 1 ≤ t → t ≤ n → f t ≤ g t) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Int.add_le_add (ih (fun t l u => le t l (by omega))) (le _ (by omega) (by omega))

private theorem total_signed (n : Nat) (s : Bool) (f : Int → Int) :
    total n (fun t => signed s (f t)) = signed s (total n f) := by
  induction n with
  | zero => cases s <;> simp [signed, total]
  | succ n ih =>
    rw [total, total, ih]
    cases s <;> simp [signed] <;> omega

def combined (n : Nat) (y : Int → I → Int) (i : I) := total n (fun t => y t i)

theorem combine_rows (n : Nat) (rs : List (Row I)) (y : Int → I → Int)
    (ok : ∀ t : Int, 1 ≤ t → t ≤ n → feasible rs 2 (y t)) :
    feasible rs (2*↑n) (combined n y) := by
  intro r hr
  have le := total_mono n
    (fun t => signed r.posLeft (y t r.left) + signed r.posRight (y t r.right))
    (fun _ => 2*r.limit) (fun t l u => ok t l u r hr)
  rw [total_add, total_signed, total_signed, total_const, Int.mul_left_comm (n : Int) 2,
      ← Int.mul_assoc] at le
  exact le

private theorem sum_gap (n : Nat) (f g : Int → Int) :
    gap (total n f) (total n g) ≤ total n (fun t => gap (f t) (g t)) := by
  have a := total_mono n (fun t => f t - g t) (fun t => gap (f t) (g t))
    (fun t _ _ => by dsimp only [gap]; omega)
  have b := total_mono n (fun t => g t - f t) (fun t => gap (f t) (g t))
    (fun t _ _ => by dsimp only [gap]; omega)
  rw [total_sub] at a b
  unfold gap at *
  omega

theorem combine_cost (n : Nat) (ss : List (Step I)) (y : Int → I → Int)
    (prices : ∀ s ∈ ss, 0 ≤ s.price) :
    cost (combined n y) ss ≤ total n (fun t => cost (y t) ss) := by
  induction ss with
  | nil => simp [cost, total_const]
  | cons s ss ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp prices
    simp only [cost]
    rw [total_add, total_mul]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left
      (sum_gap n (fun t => y t s.src) (fun t => y t s.dst)) head) (ih tail)

/-- An exact integer decomposition for a whole family of travel meters.
    A pose on the 1/(2n) grid fits a vector of budgets iff it is the mean
    of n legal half-grid poses whose aggregate cost fits the same caps.
    Each cap in B is in fine-grid units (the fixed rail cost can first be
    subtracted). Individual samples need not satisfy those budget caps. -/
theorem grid_iff {J : Type} (pos : 0 < n) (rs : List (Row I))
    (meters : J → List (Step I)) (prices : ∀ j, ∀ s ∈ meters j, 0 ≤ s.price)
    (x : I → Int) (B : J → Int) :
    (feasible rs (2*↑n) x ∧ ∀ j, cost x (meters j) ≤ B j) ↔
    ∃ y : Int → I → Int, combined n y = x ∧
      (∀ t : Int, 1 ≤ t → t ≤ n → feasible rs 2 (y t)) ∧
      ∀ j, total n (fun t => cost (y t) (meters j)) ≤ B j := by
  constructor
  · rintro ⟨ok, caps⟩
    refine ⟨fun t => rounded (2*↑n) t x, ?_, ?_, ?_⟩
    · funext i
      exact half_sum pos (x i)
    · intro t _ _
      exact preserve (by omega) t ok
    · intro j
      rw [half_cost pos]
      exact caps j
  · rintro ⟨y, rfl, ok, caps⟩
    exact ⟨combine_rows n rs y ok, fun j =>
      Int.le_trans (combine_cost n (meters j) y (prices j)) (caps j)⟩

/-- One visit from the origin to x+y=1 with two integer-priced meters.
    Use prices (d+1,1), (1,d+1) and budgets 2, d for the outbound trip.
    For a return trip double both budgets. With scale m, these conditions
    on the coordinate numerators a,b force a/m = 1/d. -/
def meetsBoth (d m a b : Int) : Prop :=
  a+b = m ∧ (d+1)*gap a 0 + gap b 0 ≤ 2*m ∧
            gap a 0 + (d+1)*gap b 0 ≤ d*m

theorem sharp_witness {d : Int} (hd : 1 < d) : meetsBoth d d 1 (d-1) := by
  have e : gap (d-1) 0 = d-1 := by unfold gap; omega
  have unit : gap 1 0 = 1 := by decide
  unfold meetsBoth
  rw [e, unit, Int.mul_one, Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  omega

theorem sharp_denominator {d m a b : Int} (hd : 1 < d) (h : meetsBoth d m a b) :
    d*a = m ∧ d ∣ m := by
  obtain ⟨eq,first,second⟩ := h
  have ha : a ≤ gap a 0 := by unfold gap; omega
  have hb : b ≤ gap b 0 := by unfold gap; omega
  have l := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ d+1 by omega)
  have r := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ d+1 by omega)
  have s := congrArg (fun z => d*z) eq
  change d*(a+b) = d*m at s
  rw [Int.mul_add] at s
  rw [Int.add_mul, Int.one_mul] at l r
  have forced : d*a = m := by omega
  exact ⟨forced, a, forced.symm⟩

/-- A fixed finite mesh can miss a feasible pose even when the row,
    prices and caps are integral. In this family the admissible mesh
    denominators are exactly the positive multiples of d. -/
theorem sharp_iff {d m : Int} (hd : 1 < d) (hm : 0 < m) :
    (∃ a b, meetsBoth d m a b) ↔ d ∣ m := by
  constructor
  · rintro ⟨a,b,h⟩
    exact (sharp_denominator hd h).2
  · rintro ⟨a, ha⟩
    have lo : 0 ≤ a := by
      by_cases hneg : a < 0
      case neg => omega
      have e := Int.mul_le_mul_of_nonneg_left (show a ≤ 0 by omega) (show 0 ≤ d by omega)
      rw [Int.mul_zero] at e
      omega
    have hi : a ≤ m := by
      have e := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) lo
      rw [Int.one_mul] at e
      omega
    refine ⟨a, m-a, ?_⟩
    have e : gap (m-a) 0 = m-a := by unfold gap; omega
    have f : gap a 0 = a := by unfold gap; omega
    unfold meetsBoth
    rw [e, f, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul, Int.mul_sub]
    omega

end SignedRounding
