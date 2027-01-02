prelude
import Init

/-!
Sharp tolerance for one shared comparison in research/universal/universal_axes.md.

The label indices run backwards. Index 0 is the largest label, n the
smallest. Thus n = m-1 in the paper. The b slots have indices j < b.
All charges lie between 0 and U, the chosen unit. Actual travel is twice
their sum. A margin e is expressed in the same travel units as the cap.

The proof uses ordered additive arithmetic, with no rounding or division.
For a dense scale it also proves the equivalence with robustness at every
strictly smaller perturbation. For integer ticks the closed inequalities
are the certificate, not a claim about rounding a perturbed cap.
-/

namespace SharedPrecision

class Scale (D : Type) [LE D] [Add D] [Sub D] [OfNat D 0] : Prop where
  assoc : ∀ x y z : D, x+y+z=x+(y+z)
  comm : ∀ x y : D, x+y=y+x
  total : ∀ x y : D, x ≤ y ∨ y ≤ x
  chain : ∀ {x y z : D}, x ≤ y → y ≤ z → x ≤ z
  anti : ∀ {x y : D}, x ≤ y → y ≤ x → x = y
  add_zero : ∀ x : D, x + 0 = x
  sub_add : ∀ x y : D, x - y + y = x
  cancel : ∀ {x y : D} (z : D), x+z ≤ y+z ↔ x ≤ y

variable {D : Type} [LE D] [Add D] [Sub D] [OfNat D 0] [Scale D]

open Scale

local instance : Std.Associative (α := D) (· + ·) := ⟨Scale.assoc⟩
local instance : Std.Commutative (α := D) (· + ·) := ⟨Scale.comm⟩

theorem refl (x : D) : x ≤ x := (total x x).elim id id

theorem zero_add (x : D) : 0 + x = x := by rw [comm,add_zero]

theorem cancel_left {x y : D} (z : D) : z+x ≤ z+y ↔ x ≤ y := by
  rw [comm z x,comm z y,cancel]

theorem plus {x y u v : D} (a : x ≤ u) (b : y ≤ v) : x+y ≤ u+v :=
  chain ((cancel y).mpr a) ((cancel_left u).mpr b)

theorem grow {x : D} (a : D) (pos : 0 ≤ x) : a ≤ a+x := by
  have h := plus (refl a) pos
  rw [add_zero] at h
  exact h

theorem sum_nonneg {x y : D} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x+y :=
  chain hx (grow x hy)

def twice (a : D) := a+a

theorem double_le {x y : D} : twice x ≤ twice y ↔ x ≤ y := by
  refine ⟨?_,fun h => plus h h⟩
  intro h
  rcases total x y with le | back
  · exact le
  exact (cancel_left y).mp (chain ((cancel x).mpr back) h)

theorem double_add (x y : D) : twice (x+y) = twice x + twice y := by
  unfold twice
  ac_rfl

def sum (f : Nat → D) : Nat → D
  | 0 => 0
  | n+1 => sum f n + f n

def times : Nat → D → D
  | 0, _ => 0
  | n+1, x => times n x + x

omit [LE D] [Sub D] [Scale D] in
theorem sum_const (n : Nat) (x : D) : sum (fun _ => x) n = times n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,times,ih]

theorem sum_mono {f g : Nat → D} {n : Nat} (h : ∀ j, j < n → f j ≤ g j) :
    sum f n ≤ sum g n := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact plus (ih (fun j lt => h j (by omega))) (h n (by omega))

theorem sum_zero (n : Nat) : sum (fun _ => (0 : D)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,add_zero,ih]

theorem sum_nonnegative {f : Nat → D} {n : Nat} (h : ∀ j, j < n → 0 ≤ f j) :
    0 ≤ sum f n := by
  have a := sum_mono (f := fun _ => 0) h
  rw [sum_zero] at a
  exact a

theorem in_sum {f : Nat → D} {n k : Nat} (h : ∀ j, j < n → 0 ≤ f j) (hk : k < n) :
    f k ≤ sum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have init : ∀ j, j < n → 0 ≤ f j := fun j lt => h j (by omega)
    rw [sum]
    by_cases last : k = n
    · rw [last,comm]
      exact grow _ (sum_nonnegative init)
    exact chain (ih init (by omega)) (grow _ (h _ (by omega)))

theorem sum_twice (f : Nat → D) (n : Nat) :
    sum (fun i => twice (f i)) n = twice (sum f n) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [sum,sum,ih,double_add]

theorem times_add (n : Nat) (x y : D) : times n (x+y) = times n x + times n y := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => simp only [times,ih]; ac_rfl

theorem times_plus (a b : Nat) (x : D) :
    times (a+b) x = times a x + times b x := by
  induction b with
  | zero => exact (add_zero _).symm
  | succ b ih => rw [Nat.add_succ,times,ih,assoc]; rfl

theorem times_mul (a b : Nat) (x : D) :
    times (a*b) x = times a (times b x) := by
  induction a with
  | zero => simp [times]
  | succ a ih => rw [Nat.succ_mul,times_plus,ih]; rfl

theorem times_nonneg {x : D} (n : Nat) (pos : 0 ≤ x) : 0 ≤ times n x := by
  rw [← sum_const]
  exact sum_nonnegative (fun _ _ => pos)

theorem times_le {a b : Nat} {x : D} (le : a ≤ b) (pos : 0 ≤ x) :
    times a x ≤ times b x := by
  have h := grow (times a x) (times_nonneg (b-a) pos)
  rw [← times_plus,Nat.add_sub_of_le le] at h
  exact h

theorem enough {x : D} {n : Nat} (big : 1 ≤ n) (pos : 0 ≤ x) : x ≤ times n x := by
  have h := times_le big pos
  rw [times,times,zero_add] at h
  exact h

/-- Level b i is 1 + b + ... + b^(i-1), with empty sum zero. -/
def level (b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => b * level b i + 1

def factor (b n : Nat) := b * level b n

structure Row (D : Type) where
  low : Nat → D
  high : Nat → Nat → D
  cap : D

namespace Row

variable (R : Row D)

def upper (b i : Nat) := sum (R.high i) b
def matchBill (b i : Nat) := twice (R.low i + R.upper b i)
def pairBill (i j : Nat) := twice (R.low i + R.high (i+1) j)
def residual (e : D) (i : Nat) := R.cap - (twice (R.low i) + e)

structure UnitBox (b n : Nat) (U : D) : Prop where
  lows : ∀ i, i ≤ n → 0 ≤ R.low i ∧ R.low i ≤ U
  highs : ∀ i, i ≤ n → ∀ j, j < b → 0 ≤ R.high i j ∧ R.high i j ≤ U

structure Margins (b n : Nat) (e : D) : Prop where
  pass : ∀ i, i ≤ n → R.matchBill b i + e ≤ R.cap
  reject : ∀ i, i < n → ∀ j, j < b → R.cap + e ≤ R.pairBill i j

theorem residual_eq (e : D) (i : Nat) :
    R.residual e i + (twice (R.low i) + e) = R.cap := sub_add _ _

theorem pass_residual (b i : Nat) (e : D) :
    R.matchBill b i + e ≤ R.cap ↔ twice (R.upper b i) ≤ R.residual e i := by
  rw [← cancel (twice (R.low i) + e) (x := twice (R.upper b i)),R.residual_eq]
  unfold matchBill
  rw [double_add,comm (twice (R.low i)),assoc]

theorem reject_residual (i j : Nat) (e : D) :
    R.cap + e ≤ R.pairBill i j ↔ R.residual e i + twice e ≤ twice (R.high (i+1) j) := by
  rw [← cancel (twice (R.low i)) (x := R.residual e i + twice e)]
  unfold pairBill
  rw [double_add,comm (twice (R.high (i+1) j))]
  have eq : R.residual e i + twice e + twice (R.low i) =
      R.residual e i + (twice (R.low i) + e) + e := by unfold twice; ac_rfl
  rw [eq,R.residual_eq]

variable {R} {b n : Nat} {U e : D}

/-- The b upper charges need not agree with one another. Each must
    pay the preceding residual, plus twice the tolerance. -/
theorem step (row : R.Margins b n e) {i : Nat} (lt : i < n) :
    times b (R.residual e i + twice e) ≤ R.residual e (i+1) := by
  have high : ∀ j, j < b → R.residual e i + twice e ≤ twice (R.high (i+1) j) :=
    fun j yes => (R.reject_residual i j e).mp (row.reject i lt j yes)
  have h := sum_mono (f := fun _ => R.residual e i + twice e)
    (g := fun j => twice (R.high (i+1) j)) high
  rw [sum_const,sum_twice] at h
  exact chain h ((R.pass_residual b (i+1) e).mp (row.pass _ lt))

theorem residual_nonneg (box : R.UnitBox b n U) (row : R.Margins b n e)
    {i : Nat} (le : i ≤ n) : 0 ≤ R.residual e i := by
  have pos : 0 ≤ R.upper b i := sum_nonnegative (fun j h => (box.highs i le j h).1)
  exact chain (sum_nonneg pos pos) ((R.pass_residual b i e).mp (row.pass i le))

theorem iterate (big : 1 ≤ b) (box : R.UnitBox b n U) (row : R.Margins b n e)
    {i : Nat} (le : i ≤ n) :
    R.residual e 0 + times (factor b i) (twice e) ≤ R.residual e i := by
  induction i with
  | zero =>
    rw [factor,level,Nat.mul_zero,times,add_zero]
    exact refl _
  | succ i ih =>
    have first := enough big (residual_nonneg box row (Nat.zero_le _))
    have add := plus (ih (by omega)) (refl (twice e))
    have many := sum_mono (n := b) (f := fun _ => R.residual e 0 +
        times (factor b i) (twice e) + twice e)
      (g := fun _ => R.residual e i + twice e) (fun _ _ => add)
    rw [sum_const,sum_const,assoc,times_add] at many
    have iden : times (factor b (i+1)) (twice e) =
        times b (times (factor b i) (twice e) + twice e) := by
      rw [factor,level,times_mul]
      rfl
    rw [iden]
    exact chain (plus first (refl _)) (chain many (step row le))

/-- Stronger than the unit bound. The occupied span of the lower
    charges alone must pay the whole factor. -/
theorem spread (big : 1 ≤ b) (box : R.UnitBox b n U) (row : R.Margins b n e)
    {i : Nat} (le : i ≤ n) :
    R.low i + times (factor b i) e ≤ R.low 0 := by
  have h := (cancel (twice (R.low i) + e)).mpr (iterate big box row le)
  rw [R.residual_eq,← R.residual_eq e 0] at h
  apply double_le.mp
  apply (cancel e).mp
  apply (cancel_left (R.residual e 0)).mp
  have eq : times (factor b i) (twice e) = twice (times (factor b i) e) :=
    times_add _ _ _
  rw [eq] at h
  rw [double_add,comm (twice (R.low i)),assoc,← assoc (R.residual e 0)]
  exact h

theorem necessary (big : 1 ≤ b) (box : R.UnitBox b n U) (row : R.Margins b n e) :
    times (factor b n) e ≤ U := by
  have h := grow (times (factor b n) e) (box.lows n (Nat.le_refl _)).1
  rw [comm] at h
  exact chain h (chain (spread big box row (Nat.le_refl _)) (box.lows 0 (Nat.zero_le _)).2)

end Row

theorem level_le {b i j : Nat} (big : 1 ≤ b) (le : i ≤ j) : level b i ≤ level b j := by
  induction j with
  | zero => exact Nat.le_of_eq (congrArg (level b) (show i = 0 by omega))
  | succ j ih =>
    by_cases eq : i = j+1
    · exact Nat.le_of_eq (congrArg (level b) eq)
    have h := Nat.mul_le_mul_right (level b j) big
    rw [Nat.one_mul] at h
    rw [level]
    exact Nat.le_succ_of_le (Nat.le_trans (ih (by omega)) h)

theorem factor_le {b i j : Nat} (big : 1 ≤ b) (le : i ≤ j) :
    factor b i ≤ factor b j := Nat.mul_le_mul_left _ (level_le big le)

theorem factor_pos {b n : Nat} (big : 1 ≤ b) (many : 1 ≤ n) : 1 ≤ factor b n := by
  have le := factor_le big many
  simp [factor,level] at le
  exact Nat.le_trans big le

/-- The same construction works at any scale, with slack permitted
    in the unit bound. Every matching collection costs exactly 2U. -/
def design (b : Nat) (U e : D) : Row D where
  low i := U - times (factor b i) e
  high i _ := times (level b i) e
  cap := twice U + e

variable {b n i j : Nat} {U e : D}

theorem design_box (big : 1 ≤ b) (pos : 0 ≤ e) (limit : times (factor b n) e ≤ U) :
    (design b U e).UnitBox b n U := by
  have each (k : Nat) (h : k ≤ n) : times (factor b k) e ≤ U :=
    chain (times_le (factor_le big h) pos) limit
  constructor
  · intro k h
    simp only [design]
    constructor
    · rw [← cancel (times (factor b k) e),zero_add,sub_add]
      exact each k h
    have le := grow (U - times (factor b k) e) (times_nonneg (factor b k) pos)
    rw [sub_add] at le
    exact le
  intro k h _ _
  refine ⟨times_nonneg _ pos,?_⟩
  have growLevel : level b k ≤ factor b k := by
    have le := Nat.mul_le_mul_right (level b k) big
    rw [Nat.one_mul] at le
    exact le
  exact chain (times_le growLevel pos) (each k h)

theorem residual_filled (b i : Nat) (U e : D) :
    (design b U e).low i + (design b U e).upper b i = U := by
  simp only [design,Row.upper,sum_const,factor,times_mul,sub_add]

theorem match_eq (b i : Nat) (U e : D) : (design b U e).matchBill b i = twice U := by
  rw [Row.matchBill,residual_filled]

theorem pair_eq (b i j : Nat) (U e : D) :
    (design b U e).pairBill i j = twice U + e + e := by
  unfold Row.pairBill
  have eq : (design b U e).low i + (design b U e).high (i+1) j = U + e := by
    change U - times (factor b i) e + times (level b (i+1)) e = U + e
    rw [level,times,← assoc,factor,sub_add]
  rw [eq,double_add,assoc]
  rfl

theorem design_margins (b n : Nat) (U e : D) : (design b U e).Margins b n e := by
  constructor
  · intro i _
    rw [match_eq]
    exact refl _
  intro i _ j _
  rw [pair_eq]
  exact refl _

def Feasible (b n : Nat) (U e : D) := ∃ R : Row D, R.UnitBox b n U ∧ R.Margins b n e

theorem sharp (big : 1 ≤ b) (pos : 0 ≤ e) :
    Feasible b n U e ↔ times (factor b n) e ≤ U := by
  constructor
  · rintro ⟨R,box,margin⟩
    exact Row.necessary big box margin
  intro limit
  exact ⟨_,design_box big pos limit,design_margins _ _ _ _⟩

/-- Each slot can be omitted or occupied by one label. -/
abbrev Selection := Nat → Option Nat

def chosen (R : Row D) (s : Selection) (j : Nat) :=
  match s j with
  | none => 0
  | some k => R.high k j

def allowed (b i : Nat) (s : Selection) :=
  ∀ j, j < b → ∀ k, s j = some k → k ≤ i

def bill (R : Row D) (b i : Nat) (s : Selection) :=
  twice (R.low i + sum (chosen R s) b)

theorem chosen_nonneg (s : Selection) (j : Nat) (pos : 0 ≤ e) :
    0 ≤ chosen (design b U e) s j := by
  unfold chosen
  cases s j with
  | none => exact refl _
  | some => exact times_nonneg _ pos

theorem allowed_sum {s : Selection} (big : 1 ≤ b) (pos : 0 ≤ e)
    (ok : allowed b i s) :
    sum (chosen (design b U e) s) b ≤ times (factor b i) e := by
  rw [factor,times_mul,← sum_const]
  apply sum_mono
  intro j h
  unfold chosen
  cases eq : s j with
  | none => exact times_nonneg _ pos
  | some k => exact times_le (level_le big (ok j h k eq)) pos

theorem subset_pass {s : Selection} (big : 1 ≤ b) (pos : 0 ≤ e)
    (ok : allowed b i s) : bill (design b U e) b i s ≤ twice U := by
  apply double_le.mpr
  apply chain (plus (refl _) (allowed_sum (U := U) big pos ok))
  simp only [design,sub_add]
  exact refl _

theorem upper_only {s : Selection} (big : 1 ≤ b) (pos : 0 ≤ e)
    (limit : times (factor b n) e ≤ U) (ok : allowed b n s) :
    twice (sum (chosen (design b U e) s) b) ≤ twice U :=
  double_le.mpr (chain (allowed_sum big pos ok) limit)

theorem subset_fail {s : Selection} (big : 1 ≤ b) (pos : 0 ≤ e)
    (bad : ¬ allowed b i s) :
    twice U + e + e ≤ bill (design b U e) b i s := by
  have offender : ∃ j, j < b ∧ ∃ k, s j = some k ∧ i < k := by
    apply Classical.byContradiction
    intro none
    apply bad
    intro j h k eq
    exact Nat.le_of_not_lt (fun lt => none ⟨j,h,k,eq,lt⟩)
  obtain ⟨j,h,k,eq,lt⟩ := offender
  have le := in_sum (n := b) (f := chosen (design b U e) s)
    (fun j _ => chosen_nonneg s j pos) h
  have cost : chosen (design b U e) s j = times (level b k) e := by
    simp [chosen,eq,design]
  rw [cost] at le
  rw [← pair_eq b i j]
  exact double_le.mpr (plus (refl _) (chain (times_le (level_le big lt) pos) le))

/-- Open tolerance means cap - e < t < cap + e. -/
def Nearby (cap e t : D) := (¬ t ≤ cap - e) ∧ (¬ cap + e ≤ t)

theorem shifted {x y z : D} : x ≤ y-z ↔ x+z ≤ y := by
  rw [← cancel z (x := x) (y := y-z),sub_add]

theorem pass_open {c t x : D} (pass : x+e ≤ c) (near : Nearby c e t) : x ≤ t :=
  chain (shifted.mpr pass) ((total t _).resolve_left near.1)

theorem fail_open {c t x : D} (fail : c+e ≤ x) (near : Nearby c e t) : ¬ x ≤ t :=
  fun h => near.2 (chain fail h)

theorem subset_iff {s : Selection} {t : D} (big : 1 ≤ b) (pos : 0 ≤ e)
    (near : Nearby (twice U + e) e t) :
    bill (design b U e) b i s ≤ t ↔ allowed b i s := by
  constructor
  · intro pass
    exact Classical.byContradiction (fun bad => fail_open (subset_fail big pos bad) near pass)
  intro ok
  exact pass_open (plus (subset_pass big pos ok) (refl _)) near

def Robust (R : Row D) (b n : Nat) (e : D) :=
  ∀ t, Nearby R.cap e t →
    (∀ i, i ≤ n → R.matchBill b i ≤ t) ∧
    ∀ i, i < n → ∀ j, j < b → ¬ R.pairBill i j ≤ t

theorem stable {R : Row D} (m : R.Margins b n e) : Robust R b n e := by
  intro t near
  exact ⟨fun i h => pass_open (m.pass i h) near,
    fun i h j jh => fail_open (m.reject i h j jh) near⟩

def Dense (D : Type) [LE D] :=
  ∀ x y : D, ¬ y ≤ x → ∃ z, (¬ z ≤ x) ∧ ¬ y ≤ z

theorem center {c : D} (pos : ¬ e ≤ 0) : Nearby c e c := by
  have more : ¬ c+e ≤ c := by
    intro h
    have le : c+e ≤ c+0 := by rw [add_zero]; exact h
    exact pos ((cancel_left c).mp le)
  exact ⟨fun h => more (shifted.mp h),more⟩

theorem closed_margins {R : Row D} (dense : Dense D) (pos : ¬ e ≤ 0)
    (h : Robust R b n e) : R.Margins b n e := by
  have here := center (c := R.cap) pos
  obtain ⟨fits,miss⟩ := h _ here
  constructor
  · intro i le
    apply shifted.mp
    apply Classical.byContradiction
    intro no
    obtain ⟨t,lower,upper⟩ := dense _ _ no
    have nearby : Nearby R.cap e t := ⟨lower,fun huge =>
      upper (chain (fits i le) (chain ((total _ _).resolve_right here.2) huge))⟩
    exact upper ((h _ nearby).1 i le)
  intro i lt j hj
  apply Classical.byContradiction
  intro no
  have nearby : Nearby R.cap e (R.pairBill i j) :=
    ⟨fun small => miss i lt j hj (chain small ((total _ _).resolve_right here.1)),no⟩
  exact (h _ nearby).2 i lt j hj (refl _)

theorem robust_iff (big : 1 ≤ b) (dense : Dense D) (pos : ¬ e ≤ 0) :
    (∃ R : Row D, R.UnitBox b n U ∧ Robust R b n e) ↔ times (factor b n) e ≤ U := by
  constructor
  · rintro ⟨R,box,h⟩
    exact Row.necessary big box (closed_margins dense pos h)
  intro hi
  exact ⟨_,design_box big ((total _ _).resolve_right pos) hi,stable (design_margins _ _ _ _)⟩

theorem times_mono {x y : D} (k : Nat) (le : x ≤ y) : times k x ≤ times k y := by
  induction k with
  | zero => exact refl _
  | succ k ih => exact plus ih le

theorem times_cancel {x y : D} {k : Nat} (pos : 1 ≤ k)
    (h : times k x ≤ times k y) : x ≤ y := by
  cases k with
  | zero => omega
  | succ k =>
    rcases total x y with yes | back
    · exact yes
    exact (cancel_left (times k y)).mp (chain (plus (times_mono k back) (refl x)) h)

/-- When U is exactly factor times e, the exhibited e is the largest
    margin obtainable at that unit, over every row and every cap. -/
theorem maximum (big : 1 ≤ b) (many : 1 ≤ n) (pos : 0 ≤ e)
    (exactUnit : times (factor b n) e = U) :
    Feasible b n U e ∧ ∀ t, Feasible b n U t → t ≤ e := by
  refine ⟨(sharp big pos).mpr ?_,?_⟩
  · rw [exactUnit]; exact refl _
  rintro t ⟨R,box,h⟩
  apply times_cancel (factor_pos big many)
  rw [exactUnit]
  exact Row.necessary big box h

theorem saturated {R : Row D} (big : 1 ≤ b) (box : R.UnitBox b n U)
    (h : R.Margins b n e) (exactUnit : times (factor b n) e = U) :
    R.low 0 = U ∧ R.low n = 0 := by
  have span := Row.spread big box h (Nat.le_refl _)
  rw [exactUnit] at span
  have last := (box.lows n (Nat.le_refl _)).1
  have first := (box.lows 0 (Nat.zero_le _)).2
  have low := plus last (refl U)
  rw [zero_add] at low
  refine ⟨anti first (chain low span),anti ?_ last⟩
  apply (cancel U).mp
  rw [zero_add]
  exact chain span first

/-- Saturating the span forces the nominal cap as well, even when
    upper ranks are allowed to use different codes. -/
theorem forced_cap {R : Row D} (big : 1 ≤ b) (many : 1 ≤ n)
    (box : R.UnitBox b n U) (h : R.Margins b n e)
    (exactUnit : times (factor b n) e = U) : R.cap = twice U + e := by
  cases n with
  | zero => omega
  | succ i =>
    let z := R.residual e 0
    let x := times (level b (i+1)) (twice e)
    have pos : 0 ≤ z := Row.residual_nonneg box h (Nat.zero_le _)
    have equal : times b x = twice U := by
      dsimp only [x]
      rw [← times_mul,← exactUnit]
      exact times_add _ _ _
    have each (j : Nat) (lt : j < b) : z + x ≤ twice (R.high (i+1) j) := by
      have req := (R.reject_residual i j e).mp (h.reject i (by omega) j lt)
      have it := Row.iterate big box h (i := i) (by omega)
      have go := chain (plus it (refl (twice e))) req
      rw [assoc] at go
      exact go
    obtain ⟨first,last⟩ := saturated big box h exactUnit
    have top := R.residual_eq e 0
    rw [first] at top
    have zero : z ≤ 0 := by
      by_cases single : b = 1
      · have same : x = twice U := by
          have t := equal
          rw [single,times,times,zero_add] at t
          exact t
        have le := chain (each 0 big)
          (double_le.mpr (box.highs (i+1) (Nat.le_refl _) 0 big).2)
        rw [same] at le
        apply (cancel (twice U)).mp
        rw [zero_add]
        exact le
      have all := sum_mono (n := b) (f := fun _ => z+x)
        (g := fun j => twice (R.high (i+1) j)) each
      rw [sum_const,times_add,equal,sum_twice] at all
      have twiceZ : z+z ≤ times b z := by
        have t := times_le (a := 2) (b := b) (by omega) pos
        simpa [times,zero_add] using t
      have pay := chain (plus twiceZ (refl (twice U))) all
      have endCap := h.pass (i+1) (Nat.le_refl _)
      rw [Row.matchBill,last,zero_add,← top] at endCap
      have le := chain (plus pay (refl e)) endCap
      change z+z+twice U+e ≤ z+(twice U+e) at le
      rw [assoc (z+z),cancel] at le
      apply (cancel z).mp
      rw [zero_add]
      exact le
    change z+(twice U+e) = R.cap at top
    rw [anti zero pos,zero_add] at top
    exact top.symm

instance : Scale Int where
  assoc := Int.add_assoc
  comm := Int.add_comm
  total := Int.le_total
  chain := Int.le_trans
  anti := Int.le_antisymm
  add_zero := Int.add_zero
  sub_add := Int.sub_add_cancel
  cancel := Int.add_le_add_iff_right

theorem int_times (k : Nat) (x : Int) : times k x = (k : Int) * x := by
  induction k with
  | zero => simp [times]
  | succ k ih => rw [times,ih,Int.ofNat_succ,Int.add_mul,Int.one_mul]

/-- For m = n+1 labels, use U ticks per unit of charge and e ticks
    of travel tolerance. This is the cross-multiplied rational test. -/
theorem integer_test {U e : Int} (big : 1 ≤ b) (pos : 0 ≤ e) :
    Feasible b n U e ↔ (factor b n : Int) * e ≤ U := by
  rw [sharp big pos,int_times]

theorem one_tick (big : 1 ≤ b) (many : 1 ≤ n) :
    Feasible b n (factor b n : Int) 1 ∧
    ∀ t, Feasible b n (factor b n : Int) t → t ≤ 1 :=
  maximum big many (by decide) (by rw [int_times,Int.mul_one])

theorem four_labels :
    Feasible 2 3 (14 : Int) 1 ∧ ¬ Feasible 2 3 (13 : Int) 1 ∧
    (design 2 (14 : Int) 1).cap = 29 ∧
    (design 2 (14 : Int) 1).matchBill 2 3 = 28 ∧
    (design 2 (14 : Int) 1).pairBill 2 1 = 30 := by
  rw [integer_test (by decide) (by decide),integer_test (by decide) (by decide)]
  decide

end SharedPrecision
