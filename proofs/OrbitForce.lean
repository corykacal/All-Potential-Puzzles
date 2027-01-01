prelude
import Init

/-!
Local estimates for a gate visit in the automaton construction.

All vectors and bills use integer units. Clear denominators in a finite
rational instance before applying these lemmas. The input v is the incoming
message in the same units as x. For a missing input use the zero vector.
A transition with common denominator C is given by its numerator matrix.
Outgoing messages and test rewards are discounted by 1/8. Multiplying the
local bill by 8*C permits the use of integers throughout.

The proofs concern the local estimates. They do not formalize the geometry,
reduction to a path of visits, or the undecidability theorem.
-/

namespace OrbitForce

abbrev Vec (n : Nat) := Fin n → Int
abbrev Matrix (m n : Nat) := Fin m → Fin n → Int

variable {n m : Nat}

def total : {n : Nat} → Vec n → Int
  | 0, _ => 0
  | _+1, x => x 0 + total (fun i => x i.succ)

def overlap (x y : Vec n) := total (fun i => min (x i) (y i))

def dist (x y : Vec n) := total (fun i => max (x i-y i) (y i-x i))

def push (a : Matrix m n) (x : Vec n) : Vec m :=
  fun i => total (fun j => a i j * x j)

theorem total_mono {x y : Vec n} (h : ∀ i, x i ≤ y i) :
    total x ≤ total y := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    exact Int.add_le_add (h 0) (ih (fun i => h i.succ))

theorem total_zero : total (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem total_add (x y : Vec n) :
    total (fun i => x i + y i) = total x + total y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem total_sub (x y : Vec n) :
    total (fun i => x i - y i) = total x - total y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem total_scale (x : Vec n) (c : Int) :
    total (fun i => c * x i) = c * total x := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Int.mul_add]

theorem exchange (a : Matrix m n) :
    total (fun i => total (a i)) =
      total (fun j => total (fun i => a i j)) := by
  induction m with
  | zero => simp [total, total_zero]
  | succ m ih =>
    simp only [total, total_add]
    rw [ih (fun i => a i.succ)]

theorem dist_nonneg (x y : Vec n) : 0 ≤ dist x y := by
  rw [← total_zero (n:=n)]
  exact total_mono (fun i => by omega)

theorem dist_zero (x y : Vec n) : dist x y = 0 ↔ x = y := by
  induction n with
  | zero =>
    constructor
    · intro _
      funext i
      exact Fin.elim0 i
    · intro _
      rfl
  | succ n ih =>
    let u : Vec n := fun i => x i.succ
    let v : Vec n := fun i => y i.succ
    change max (x 0-y 0) (y 0-x 0) + dist u v = 0 ↔ x = y
    constructor
    · intro h
      have h0 := dist_nonneg u v
      have eq := (ih u v).mp (by omega)
      funext i
      exact Fin.cases (motive:=fun j => x j = y j) (by omega) (congrFun eq) i
    · intro h
      subst y
      have h0 := (ih u u).mpr rfl
      change max (x 0-x 0) (x 0-x 0) + dist u u = 0
      omega

theorem overlap_identity (x y : Vec n) :
    2 * overlap x y + dist x y = total x + total y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ)
    unfold dist overlap at *
    simp only [total] at *
    omega

theorem overlap_change (x y v : Vec n) :
    overlap x v - overlap y v ≤ dist x y := by
  unfold overlap dist
  rw [← total_sub]
  exact total_mono (fun i => by omega)

/-- The transition matrix has nonnegative entries and constant column sum.
    C scales the matrix to integer entries. -/
structure Columns (a : Matrix m n) (C : Int) : Prop where
  nonneg : ∀ i j, 0 ≤ a i j
  sums : ∀ j, total (fun i => a i j) = C

theorem push_mass {a : Matrix m n} {C : Int} (h : Columns a C) (x : Vec n) :
    total (push a x) = C * total x := by
  unfold push
  rw [exchange (fun i j => a i j * x j)]
  rw [← total_scale]
  apply congrArg total
  funext j
  have h1 : (fun i => a i j * x j) = (fun i => x j * a i j) := by
    funext i
    exact Int.mul_comm _ _
  rw [h1, total_scale, h.sums, Int.mul_comm]

theorem push_nonneg {a : Matrix m n} {C : Int} (h : Columns a C) {x : Vec n}
    (hx : ∀ i, 0 ≤ x i) (i : Fin m) : 0 ≤ push a x i := by
  rw [← total_zero (n:=n)]
  exact total_mono (fun j => Int.mul_nonneg (h.nonneg i j) (hx j))

theorem push_dist {a : Matrix m n} {C : Int} (h : Columns a C) (x y : Vec n) :
    dist (push a x) (push a y) ≤ C * dist x y := by
  let d : Vec n := fun j => max (x j - y j) (y j - x j)
  change _ ≤ C * total d
  rw [← push_mass h]
  apply total_mono
  intro i
  unfold push
  rw [← total_sub, ← total_sub]
  have f : total (fun j => a i j * x j - a i j * y j) ≤
      total (fun j => a i j * d j) := by
    apply total_mono
    intro j
    rw [← Int.mul_sub]
    exact Int.mul_le_mul_of_nonneg_left (by dsimp [d]; omega) (h.nonneg i j)
  have b : total (fun j => a i j * y j - a i j * x j) ≤
      total (fun j => a i j * d j) := by
    apply total_mono
    intro j
    rw [← Int.mul_sub]
    exact Int.mul_le_mul_of_nonneg_left (by dsimp [d]; omega) (h.nonneg i j)
  omega

/-- One outgoing transfer port can save at most C times the displayed
    distance, in the 8*C accounting units. -/
theorem port_change {a : Matrix m n} {C : Int} (h : Columns a C)
    (x y : Vec n) (target : Vec m) :
    overlap (push a x) target - overlap (push a y) target ≤ C * dist x y :=
  Int.le_trans (overlap_change _ _ _) (push_dist h x y)

def score (b : Vec n) (x : Vec n) := total (fun j => b j * x j)

/-- A signed linear test with coefficients scaled to [-C,C]. -/
theorem score_change {C : Int} {b : Vec n}
    (h : ∀ j, -C ≤ b j ∧ b j ≤ C) (x y : Vec n) :
    score b x - score b y ≤ C * dist x y := by
  unfold score dist
  rw [← total_sub, ← total_scale]
  apply total_mono
  intro j
  rw [← Int.mul_sub]
  have v := h j
  by_cases sign : 0 ≤ x j - y j
  · have e : max (x j - y j) (y j - x j) = x j - y j := by omega
    rw [e]
    exact Int.mul_le_mul_of_nonneg_right v.2 sign
  · have e : max (x j - y j) (y j - x j) = -(x j - y j) := by omega
    rw [e, Int.mul_neg]
    have t := Int.mul_le_mul_of_nonneg_right v.1 (show 0 ≤ -(x j - y j) by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.mul_neg] at t
    omega

theorem test_change {C : Int} (hc : 0 ≤ C) {b : Vec n}
    (h : ∀ j, -C ≤ b j ∧ b j ≤ C) (base cap : Int) (x y : Vec n) :
    min cap (base + score b x) - min cap (base + score b y) ≤ C * dist x y := by
  have h0 := Int.mul_nonneg hc (dist_nonneg x y)
  have h1 := score_change h x y
  omega

/-- A neighbor contributes either a constant, a transfer overlap, or a
    clipped linear test. The incoming port being optimized is separate. -/
inductive Reward (n : Nat) (C : Int) : (Vec n → Int) → Prop
  | flat (k : Int) : Reward n C (fun _ => k)
  | port {m : Nat} {a : Matrix m n} (columns : Columns a C) (t : Vec m) :
      Reward n C (fun x => overlap (push a x) t)
  | test {b : Vec n} (bounded : ∀ i, -C ≤ b i ∧ b i ≤ C) (base cap : Int) :
      Reward n C (fun x => min cap (base + score b x))

theorem Reward.change {C : Int} (hc : 0 ≤ C) {f : Vec n → Int}
    (h : Reward n C f) (x v : Vec n) : f x - f v ≤ C * dist x v := by
  cases h with
  | flat k => simpa using Int.mul_nonneg hc (dist_nonneg x v)
  | port h t => exact port_change h x v t
  | test h base cap => exact test_change hc h base cap x v

/-- Local bill times 8*C. Extra rewards have already absorbed the discount. -/
def bill (C : Int) (v : Vec n) (f g : Vec n → Int) (x : Vec n) : Int :=
  C * (4 * total x - 8 * overlap x v) - f x - g x

theorem difference (C : Int) (x v : Vec n) (f g : Vec n → Int) :
    bill C v f g x - bill C v f g v =
    4 * (C * dist x v) - (f x - f v) - (g x - g v) := by
  have h := overlap_identity x v
  have t := overlap_identity v v
  have d := (dist_zero v v).mpr rfl
  have a : 4 * total x - 8 * overlap x v =
      (4 * total v - 8 * overlap v v) + 4 * dist x v := by omega
  unfold bill
  rw [a, Int.mul_add, ← Int.mul_assoc C 4, Int.mul_comm C 4, Int.mul_assoc 4 C]
  omega

theorem margin {C : Int} (x v : Vec n) (f g : Vec n → Int)
    (hf : f x - f v ≤ C * dist x v)
    (hg : g x - g v ≤ C * dist x v) :
    2 * (C * dist x v) ≤ bill C v f g x - bill C v f g v := by
  rw [difference]
  omega

/-- If v is an allowed replacement, any optimum chooses exactly v. -/
theorem forced {C : Int} (hc : 0 < C) (x v : Vec n)
    {f g : Vec n → Int} (hf : Reward n C f) (hg : Reward n C g) :
    bill C v f g x ≤ bill C v f g v ↔ x = v := by
  constructor
  · intro hx
    have h0 : 0 ≤ C := by omega
    have ht := margin x v f g (hf.change h0 x v) (hg.change h0 x v)
    apply (dist_zero x v).mp
    have hp := dist_nonneg x v
    by_cases hz : dist x v = 0
    · exact hz
    · have hm := Int.mul_pos hc (show 0 < dist x v by omega)
      omega
  · intro h
    rw [h]
    exact Int.le_refl _

/-- The signed test value z is in units already multiplied by the
    discount. The gap between the two caps is its positive part. -/
theorem clamp (base ε z : Int) (he : 0 ≤ ε) (hz : z ≤ ε) :
    min (base + ε) (base + z) - min base (base + z) = max 0 z := by
  omega

theorem clamp_active (base ε z : Int) (he : 0 < ε) :
    min base (base + z) < min (base + ε) (base + z) ↔ 0 < z := by
  omega

end OrbitForce
