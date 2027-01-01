prelude
import Init

/-!
Grid teeth and intersections of rank comparisons, for a fixed lane type.
The inclusive cutoffs are inputs. No real-error or geometric assumptions
are discharged by the discrete proof.
-/

namespace CombFit

universe u v w

variable {I : Type u} {J : Type v} {H : Type w}
variable {ℓ upper a b i j : Nat}

/-- Number of available levels, including rank zero. -/
def levels (ℓ upper : Nat) := (ℓ - 2) / (upper - ℓ) + 1

def leftBin (ℓ upper a : Nat) := (a - 1) / (upper - ℓ)
def rightBin (ℓ upper b : Nat) := (ℓ - b - 1) / (upper - ℓ)

def leftTooth (ℓ upper i : Nat) := 1 + i * (upper - ℓ)
def rightTooth (ℓ upper j : Nat) := ℓ - 1 - j * (upper - ℓ)

theorem divide {m n d : Nat} (pos : 0 < d) (le : m ≤ n) : m/d ≤ n/d :=
  (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self m d) le)

theorem bin_fit (gap : ℓ < upper) (ok : a + b ≤ ℓ) :
    leftBin ℓ upper a ≤ rightBin ℓ upper b :=
  divide (by omega) (by omega)

theorem bin_reject (gap : ℓ < upper) (room : b < ℓ)
    (bad : upper ≤ a + b) : rightBin ℓ upper b < leftBin ℓ upper a := by
  have pos : 0 < upper - ℓ := by omega
  have shifted : ℓ - b - 1 + (upper - ℓ) ≤ a - 1 := by omega
  have step := divide pos shifted
  rw [Nat.add_div_right _ pos] at step
  exact step

theorem tooth_positive (space : 2 ≤ ℓ) (gap : ℓ < upper)
    (small : j < levels ℓ upper) : 0 < rightTooth ℓ upper j := by
  have h := (Nat.le_div_iff_mul_le (k := upper - ℓ) (by omega)).mp
    (show j ≤ (ℓ-2)/(upper-ℓ) from Nat.le_of_lt_succ small)
  unfold rightTooth
  omega

theorem tooth_fit (space : 2 ≤ ℓ) (gap : ℓ < upper)
    (small : j < levels ℓ upper) (ok : i ≤ j) :
    leftTooth ℓ upper i + rightTooth ℓ upper j ≤ ℓ := by
  have pos := tooth_positive space gap small
  have rel := Nat.mul_le_mul_right (upper-ℓ) ok
  unfold leftTooth rightTooth
  unfold rightTooth at pos
  omega

theorem tooth_reject (gap : ℓ < upper) (bad : j < i) :
    upper ≤ leftTooth ℓ upper i + rightTooth ℓ upper j := by
  have rel := Nat.mul_le_mul_right (upper-ℓ) (show j+1 ≤ i from bad)
  rw [Nat.succ_mul] at rel
  unfold leftTooth rightTooth
  omega

/-- Every desired entry fits in every lane. Every forbidden entry has at
least one rejecting lane. Other lanes may be in the undecided gap. -/
def Fits (M : I → J → Prop) (H : Type w) (ℓ upper : Nat) : Prop :=
  ∃ (left : I → H → Nat) (right : J → H → Nat),
    (∀ x h, 0 < left x h) ∧ (∀ y h, 0 < right y h) ∧
    (∀ x y, M x y → ∀ h, left x h + right y h ≤ ℓ) ∧
    (∀ x y, ¬ M x y → ∃ h, upper ≤ left x h + right y h)

/-- In one lane a row rank passes exactly the columns with threshold at
least that rank. The table is the intersection of these comparisons. -/
def Ranked (M : I → J → Prop) (H : Type w) (R : Nat) : Prop :=
  ∃ (row : I → H → Nat) (col : J → H → Nat),
    (∀ x h, row x h < R) ∧ (∀ y h, col y h < R) ∧
    (∀ x y, M x y ↔ ∀ h, row x h ≤ col y h)

variable {M : I → J → Prop}

theorem bins (gap : ℓ < upper)
    (rows : ∀ x, ∃ y, M x y) (cols : ∀ y, ∃ x, M x y)
    (fit : Fits M H ℓ upper) : Ranked M H (levels ℓ upper) := by
  obtain ⟨left,right,pl,pr,yes,no⟩ := fit
  have pos : 0 < upper - ℓ := by omega
  refine ⟨fun x h => leftBin ℓ upper (left x h),
    fun y h => rightBin ℓ upper (right y h),?_,?_,?_⟩
  · intro x h
    obtain ⟨y,m⟩ := rows x
    have small := yes x y m h
    have bp := pr y h
    exact Nat.lt_succ_of_le (divide pos (by omega))
  · intro y h
    have bp := pr y h
    exact Nat.lt_succ_of_le (divide pos (by omega))
  · intro x y
    constructor
    · exact fun m h => bin_fit gap (yes x y m h)
    · intro tests
      by_cases m : M x y
      · exact m
      · obtain ⟨h,rejected⟩ := no x y m
        obtain ⟨z,ok⟩ := cols y
        have small := yes z y ok h
        have ap := pl z h
        have room : right y h < ℓ := by omega
        exact False.elim (Nat.not_lt_of_ge (tests h) (bin_reject gap room rejected))

theorem teeth (space : 2 ≤ ℓ) (gap : ℓ < upper)
    (code : Ranked M H (levels ℓ upper)) : Fits M H ℓ upper := by
  obtain ⟨row,col,_,bounded,tests⟩ := code
  refine ⟨fun x h => leftTooth ℓ upper (row x h),
    fun y h => rightTooth ℓ upper (col y h),?_,?_,?_,?_⟩
  · intro x h
    exact Nat.le_add_right 1 (row x h * (upper-ℓ))
  · exact fun y h => tooth_positive space gap (bounded y h)
  · exact fun x y m h => tooth_fit space gap (bounded y h) ((tests x y).mp m h)
  · intro x y m
    obtain ⟨h,bad⟩ := Classical.not_forall.mp (fun all => m ((tests x y).mpr all))
    exact ⟨h,tooth_reject gap (Nat.lt_of_not_ge bad)⟩

theorem grid_iff (space : 2 ≤ ℓ) (gap : ℓ < upper)
    (rows : ∀ x, ∃ y, M x y) (cols : ∀ y, ∃ x, M x y) :
    Fits M H ℓ upper ↔ Ranked M H (levels ℓ upper) :=
  ⟨bins gap rows cols,teeth space gap⟩

/-- With a desired pair and at least one lane, the lower cutoff of two
ticks is necessary, since each of the two teeth must be positive. -/
theorem two_ticks (fit : Fits M H ℓ upper) (h : H) {x : I} {y : J} (pair : M x y) :
    2 ≤ ℓ := by
  obtain ⟨left,right,pl,pr,yes,_⟩ := fit
  exact Nat.le_trans (Nat.add_le_add (pl x h) (pr y h)) (yes x y pair h)

/-- Exclusive matching is equivalent to assigning mutually incomparable
rank vectors. The converse uses the same vector for the partner threshold. -/
theorem exclusive (space : 2 ≤ ℓ) (gap : ℓ < upper) :
    Fits (Eq : I → I → Prop) H ℓ upper ↔
    ∃ code : I → H → Nat,
      (∀ x h, code x h < levels ℓ upper) ∧
      (∀ x y, (∀ h, code x h ≤ code y h) → x = y) := by
  have self : ∀ x : I, ∃ y : I, x = y := fun x => ⟨x,rfl⟩
  rw [grid_iff space gap self (fun y => ⟨y,rfl⟩)]
  constructor
  · intro ranked
    obtain ⟨row,col,limit,_,tests⟩ := ranked
    exact ⟨row,limit,fun x y le =>
      (tests x y).mpr (fun h => Nat.le_trans (le h) ((tests y y).mp rfl h))⟩
  · intro codes
    obtain ⟨code,limit,apart⟩ := codes
    refine ⟨code,code,limit,limit,fun x y => ⟨?_,apart x y⟩⟩
    intro eq h
    rw [eq]
    exact Nat.le_refl _

end CombFit
