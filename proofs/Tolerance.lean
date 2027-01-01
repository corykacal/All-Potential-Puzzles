prelude
import Init

/- Nested two-row price blocks with a prescribed guard band.
   The last index d represents a positive height R = d + 1.
   All nominal prices and caps are integers. -/
namespace Tolerance

def first (d g : Nat) : Nat := ((d+1)*g + 1) / 2
def optimum (d g : Nat) : Nat := first d g + d*g + 1
def entry (d g i : Nat) : Nat := first d g + i*g
def exit (d g j : Nat) : Nat := 1 + (d-j)*g

/-- Just the necessary local inequalities. -/
structure Local (d g G : Nat) (a b : Nat → Nat) : Prop where
  diag : ∀ i, i ≤ d → a i + b i ≤ G
  near : ∀ i, i < d → G + g ≤ a (i+1) + b i
  loop : G + g ≤ 3 * a 0 + b d
  pos : 1 ≤ b d

/-- A return crosses three entry rows and one exit row. Any additional
    row charges are nonnegative. -/
structure Block (d g G : Nat) (a b : Nat → Nat) : Prop where
  positive : ∀ i, i ≤ d → 1 ≤ a i ∧ 1 ≤ b i
  allowed : ∀ i j, i ≤ j → j ≤ d → a i + b j ≤ G
  forbidden : ∀ i j, j < i → i ≤ d → G + g ≤ a i + b j
  back : ∀ i j k l, i ≤ d → j ≤ d → k ≤ d → l ≤ d →
    G + g ≤ a i + a j + a k + b l

variable {d g G : Nat} {a b : Nat → Nat}

theorem Block.localTests (h : Block d g G a b) : Local d g G a b := by
  refine ⟨fun i hi => h.allowed i i (Nat.le_refl _) hi,
    fun i hi => h.forbidden (i+1) i (Nat.lt_succ_self _) hi,
    ?_, (h.positive d (Nat.le_refl _)).2⟩
  have k := h.back 0 0 0 d (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
  omega

theorem Local.growth (h : Local d g G a b) {i j} (ij : i ≤ j) (jd : j ≤ d) :
    a i + j*g ≤ a j + i*g ∧ b j + j*g ≤ b i + i*g := by
  induction j with
  | zero =>
    have z : i = 0 := by omega
    subst i
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ j ih =>
    by_cases same : i = j+1
    · subst i
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    have earlier := ih (by omega) (by omega)
    have left := h.diag j (by omega)
    have right := h.diag (j+1) jd
    have gap := h.near j jd
    rw [Nat.succ_mul]
    omega

theorem Local.firstPrice (h : Local d g G a b) : first d g ≤ a 0 := by
  have inc := (h.growth (Nat.zero_le _) (Nat.le_refl d)).1
  rw [Nat.zero_mul] at inc
  have diag := h.diag d (Nat.le_refl _)
  have ret := h.loop
  unfold first
  rw [Nat.succ_mul]
  omega

theorem Local.lower (h : Local d g G a b) : optimum d g ≤ G := by
  have inc := (h.growth (Nat.zero_le _) (Nat.le_refl d)).1
  rw [Nat.zero_mul] at inc
  have diag := h.diag d (Nat.le_refl _)
  have pos := h.pos
  have left := h.firstPrice
  unfold optimum
  omega

theorem complement {i : Nat} (hi : i ≤ d) (g : Nat) : (d-i)*g + i*g = d*g := by
  rw [← Nat.add_mul,Nat.sub_add_cancel hi]

/-- At the least possible G, every price is forced, including for odd R*g. -/
theorem Local.rigid (h : Local d g (optimum d g) a b) {i} (hi : i ≤ d) :
    a i = entry d g i ∧ b i = exit d g i := by
  have left := (h.growth (Nat.zero_le _) hi).1
  rw [Nat.zero_mul] at left
  have right := (h.growth hi (Nat.le_refl _)).2
  have start := h.firstPrice
  have pos := h.pos
  have diag := h.diag i hi
  have split := complement hi g
  unfold optimum at diag
  unfold entry exit
  omega

theorem Local.cheaperEntry (h : Local d g G a b) {i j} (ij : i ≤ j) (jd : j ≤ d) :
    a i ≤ a j := by
  have inc := (h.growth ij jd).1
  have prod := Nat.mul_le_mul_right g ij
  omega

theorem Local.cheaperExit (h : Local d g G a b) {i j} (ij : i ≤ j) (jd : j ≤ d) :
    b j ≤ b i := by
  have dec := (h.growth ij jd).2
  have prod := Nat.mul_le_mul_right g ij
  omega

theorem Local.sufficient (h : Local d g G a b) (gap : 1 ≤ g) : Block d g G a b := by
  constructor
  · intro i hi
    have floor := h.firstPrice
    unfold first at floor
    rw [Nat.succ_mul] at floor
    have left := h.cheaperEntry (Nat.zero_le _) hi
    have right := h.cheaperExit hi (Nat.le_refl _)
    have pos := h.pos
    omega
  · intro i j ij jd
    have left := h.cheaperEntry ij jd
    have good := h.diag j jd
    omega
  · intro i j ji id
    have left := h.cheaperEntry (i := j+1) ji id
    have bad := h.near j (by omega)
    omega
  · intro i j k l hi hj hk hl
    have p := h.cheaperEntry (Nat.zero_le _) hi
    have q := h.cheaperEntry (Nat.zero_le _) hj
    have r := h.cheaperEntry (Nat.zero_le _) hk
    have s := h.cheaperExit hl (Nat.le_refl _)
    have ret := h.loop
    omega

theorem local_iff (gap : 1 ≤ g) : Local d g G a b ↔ Block d g G a b :=
  ⟨fun h => h.sufficient gap, Block.localTests⟩

theorem attain (d : Nat) (gap : 1 ≤ g) :
    Block d g (optimum d g) (entry d g) (exit d g) := by
  apply Local.sufficient _ gap
  constructor
  · intro i hi
    have split := complement hi g
    unfold entry exit optimum
    omega
  · intro i hi
    have split := complement (Nat.le_of_lt hi) g
    unfold entry exit optimum
    rw [Nat.succ_mul]
    omega
  · unfold optimum entry exit first
    rw [Nat.succ_mul,Nat.zero_mul,Nat.sub_self,Nat.zero_mul]
    omega
  · unfold exit
    omega

/-- Any larger cap can be met exactly by adding its slack to each exit. -/
theorem feasible (gap : 1 ≤ g) :
    (∃ a b, Block d g G a b) ↔ optimum d g ≤ G := by
  constructor
  · rintro ⟨a,b,h⟩
    exact h.localTests.lower
  · intro enough
    have h := (attain d gap).localTests
    refine ⟨entry d g,fun i => exit d g i + (G - optimum d g),?_⟩
    apply Local.sufficient _ gap
    constructor
    · intro i hi
      have bound := h.diag i hi
      omega
    · intro i hi
      have bound := h.near i hi
      omega
    · have bound := h.loop
      omega
    · have pos := h.pos
      omega

/- Relative error p/q. The cap is unchanged across all perturbations.
   A good walk can cost (1+p/q)G. A forbidden walk can be as cheap as
   (1-p/q)(G+g). The right inequality at the cap must be strict. -/

def Separated (p q G g : Nat) : Prop := (q+p)*G < (q-p)*(G+g)

def Robust (d p q : Nat) : Prop :=
  ∃ G g a b C, 1 ≤ g ∧ Block d g G a b ∧
    (q+p)*G ≤ q*C ∧ q*C < (q-p)*(G+g)

variable {p q : Nat}

theorem separated_iff : Separated p q G g ↔ p*(2*G+g) < q*g := by
  unfold Separated
  by_cases le : p ≤ q
  · have parts : (q-p)*(G+g) + p*(G+g) = q*(G+g) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel le]
    rw [Nat.mul_add p,Nat.mul_add q] at parts
    rw [Nat.add_mul,Nat.mul_add p,Nat.mul_left_comm p 2 G]
    omega
  · have z : q-p = 0 := by omega
    have h := Nat.mul_le_mul_right g (show q ≤ p by omega)
    have k := Nat.mul_le_mul_left p (show g ≤ 2*G+g by omega)
    rw [z,Nat.zero_mul]
    omega

theorem denominator (h : Local d g G a b) : (3*d+2)*g + 2 ≤ 2*G+g := by
  have least := h.lower
  unfold optimum first at least
  rw [Nat.succ_mul] at least
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem evenDenominator (d k : Nat) :
    2 * optimum d (2*k) + 2*k = (3*d+2)*(2*k) + 2 := by
  unfold optimum first
  rw [Nat.succ_mul d, Nat.add_mul (3*d) 2, Nat.mul_assoc 3 d, Nat.mul_left_comm d 2 k]
  omega

theorem strict (h : Local d g G a b) (sep : Separated p q G g) :
    p*(3*d+2) < q := by
  have lo := Nat.mul_le_mul_left p (denominator h)
  rw [Nat.mul_add,← Nat.mul_assoc p (3*d+2)] at lo
  have hi := separated_iff.mp sep
  exact Nat.lt_of_mul_lt_mul_right (a := g) (by omega)

/-- An even gap suffices for every ratio strictly below the limit. -/
theorem margin (h : p*(3*d+2) < q) :
    Separated p q (optimum d (2*(p+1))) (2*(p+1)) := by
  rw [separated_iff,evenDenominator,Nat.mul_add,← Nat.mul_assoc p (3*d+2)]
  have lo := Nat.mul_le_mul_right (2*(p+1)) (show p*(3*d+2)+1 ≤ q from h)
  rw [Nat.add_mul,Nat.one_mul] at lo
  omega

theorem Local.scale (h : Local d g G a b) (pos : 1 ≤ q) :
    Local d (q*g) (q*G) (fun i => q*a i) (fun i => q*b i) := by
  constructor
  · intro i hi
    have k := Nat.mul_le_mul_left q (h.diag i hi)
    rw [Nat.mul_add] at k
    exact k
  · intro i hi
    have k := Nat.mul_le_mul_left q (h.near i hi)
    rw [Nat.mul_add,Nat.mul_add] at k
    exact k
  · have k := Nat.mul_le_mul_left q h.loop
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q 3] at k
    exact k
  · exact Nat.mul_pos pos h.pos

/-- Multiply the nominal prices by q so one fixed integer cap suffices. -/
theorem scaleCap (h : Block d g G a b) (gap : 1 ≤ g)
    (pos : 1 ≤ q) (sep : Separated p q G g) : Robust d p q := by
  have wide : 1 ≤ q*g := Nat.mul_pos pos gap
  refine ⟨q*G,q*g,_,_,(q+p)*G,wide,(h.localTests.scale pos).sufficient wide,?_,?_⟩
  · rw [Nat.mul_left_comm q]
    exact Nat.le_refl _
  · rw [← Nat.mul_add q G g,Nat.mul_left_comm (q-p) q]
    exact Nat.mul_lt_mul_of_pos_left sep pos

/-- For R = d+1 the exact supremum is 1/(3R-1), never attained.
    The existential quantifiers include a single fixed integer cap. -/
theorem robust_iff (d p q : Nat) : Robust d p q ↔ p*(3*d+2) < q := by
  constructor
  · rintro ⟨G,g,a,b,C,_,ok,good,bad⟩
    exact strict ok.localTests (Nat.lt_of_le_of_lt good bad)
  · intro limit
    have gap : 1 ≤ 2*(p+1) := by omega
    exact scaleCap (attain d gap) gap (by omega) (margin limit)

/-- Direct worst-case tests on the physical prices. No nominal G or g is
    provided. The exact cap C stays the same for every perturbation. -/
structure Rated (d p q C : Nat) (a b : Nat → Nat) : Prop where
  positive : ∀ i, i ≤ d → 1 ≤ a i ∧ 1 ≤ b i
  allowed : ∀ i j, i ≤ j → j ≤ d → (q+p)*(a i + b j) ≤ q*C
  forbidden : ∀ i j, j < i → i ≤ d → q*C < (q-p)*(a i + b j)
  back : ∀ i j k l, i ≤ d → j ≤ d → k ≤ d → l ≤ d →
    q*C < (q-p)*(a i + a j + a k + b l)

/-- Extract a separated integer block by clearing denominators in both
    extreme price tests at once. -/
theorem Rated.limit {C} (h : Rated d p q C a b) : p*(3*d+2) < q := by
  have loop := h.back 0 0 0 d (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
  have v : 1 ≤ q-p := by
    by_cases z : q-p = 0
    · rw [z,Nat.zero_mul] at loop
      omega
    · omega
  have u : 1 ≤ q+p := by omega
  let G := (q-p)*(q*C)
  let B := (q+p)*(q*C + 1)
  let k := (q-p)*(q+p)
  have gb : G ≤ B := by
    have le := Nat.mul_le_mul_right (q*C) (show q-p ≤ q+p by omega)
    dsimp only [G,B]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have add : G + (B-G) = B := by omega
  have sep : Separated p q G (B-G) := by
    unfold Separated
    rw [add]
    dsimp only [G,B]
    rw [Nat.mul_left_comm (q-p) (q+p)]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) v) u
  have good : ∀ i, i ≤ d → k*a i + k*b i ≤ G := by
    intro i hi
    have z := Nat.mul_le_mul_left (q-p) (h.allowed i i (Nat.le_refl _) hi)
    rw [← Nat.mul_assoc,Nat.mul_add] at z
    exact z
  have bad : ∀ price, q*C < (q-p)*price → B ≤ k*price := by
    intro price z
    have zz := Nat.mul_le_mul_left (q+p) (show q*C+1 ≤ (q-p)*price from z)
    rw [← Nat.mul_assoc, Nat.mul_comm (q+p) (q-p)] at zz
    exact zz
  have scaled : Local d (B-G) G (fun i => k*a i) (fun j => k*b j) := by
    refine ⟨good,?_,?_,Nat.mul_pos (Nat.mul_pos v u) (h.positive d (Nat.le_refl _)).2⟩
    · intro i hi
      have z := bad _ (h.forbidden (i+1) i (Nat.lt_succ_self _) hi)
      rw [Nat.mul_add] at z
      rw [add]
      exact z
    · have z := bad _ loop
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at z
      rw [add]
      omega
  exact strict scaled sep

theorem rated_iff (d p q : Nat) :
    (∃ a b C, Rated d p q C a b) ↔ p*(3*d+2) < q := by
  constructor
  · rintro ⟨a,b,C,h⟩
    exact h.limit
  · intro limit
    obtain ⟨G,g,a,b,C,_,ok,good,bad⟩ := (robust_iff d p q).mpr limit
    refine ⟨a,b,C,ok.positive,?_,?_,?_⟩
    · intro i j ij jd
      exact Nat.le_trans (Nat.mul_le_mul_left _ (ok.allowed i j ij jd)) good
    · intro i j ji id
      exact Nat.lt_of_lt_of_le bad (Nat.mul_le_mul_left _ (ok.forbidden i j ji id))
    · intro i j k l hi hj hk hl
      exact Nat.lt_of_lt_of_le bad (Nat.mul_le_mul_left _ (ok.back i j k l hi hj hk hl))

end Tolerance
