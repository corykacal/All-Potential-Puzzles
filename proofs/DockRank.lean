prelude
import Init

/-!
Station memory at a two-sided join. Costs add and a product invariant
multiplies across each minimizing pose. These last equalities must hold on
every tie, not only on a chosen optimum. The file proves the algebraic
obstruction and a sharp abstract construction, without making assumptions
about the geometry used to produce such a factorization.
-/

namespace DockRank

universe u v w z

/-- The only algebra needed from the cost and invariant domains.
    Tightness says that equal sums leave no room for positive slack. -/
structure Laws (D : Type w) (W : Type z) [Add D] [LE D] [Mul W] : Prop where
  rearrange : ∀ a b c d : D, a + b + (c + d) = a + d + (c + b)
  monotone : ∀ a b c d : D, a ≤ c → b ≤ d → a + b ≤ c + d
  tight : ∀ a b c d : D, a ≤ c → b ≤ d → a + b = c + d → a = c ∧ b = d
  product : ∀ a b c d : W, a*b * (c*d) = a*d * (c*b)

/-- Integer prices and a natural-number invariant, for example a
    Poincaré polynomial evaluated at a fixed natural number. -/
theorem integer_laws : Laws Int Nat := by
  constructor
  · intro a b c d
    omega
  · intro a b c d h k
    omega
  · intro a b c d h k e
    omega
  · intro a b c d
    ac_rfl

theorem natural_laws : Laws Nat Nat := by
  constructor
  · intro a b c d
    omega
  · intro a b c d h k
    omega
  · intro a b c d h k e
    omega
  · intro a b c d
    ac_rfl

variable {I : Type u} {J : Type v} {D : Type w} {W : Type z}
variable [Add D] [LE D] [Mul W]
variable {n m : Nat} {C : I → J → D} {P : I → J → W}

/-- The bound and attainment fields spell out the min-plus minimum
    over the m poses. Each side can be unavailable. Feasible pairs at
    one pose are the product of the available approaches and exits. -/
structure Factor (C : I → J → D) (P : I → J → W) (m : Nat) where
  enter : I → Fin m → Prop
  leave : Fin m → J → Prop
  A : I → Fin m → D
  B : Fin m → J → D
  U : I → Fin m → W
  V : Fin m → J → W
  lower : ∀ i j r, enter i r → leave r j → C i j ≤ A i r + B r j
  attained : ∀ i j, ∃ r, enter i r ∧ leave r j ∧ C i j = A i r + B r j
  on_ties : ∀ i j r, enter i r → leave r j → C i j = A i r + B r j → P i j = U i r * V r j

def Wins (f : Factor C P m) (i : I) (j : J) (r : Fin m) : Prop :=
  f.enter i r ∧ f.leave r j ∧ C i j = f.A i r + f.B r j

variable {i k : I} {j l : J} {r : Fin m}

/-- Any two marked cells sharing a minimizing pose must satisfy the
    cross-sum inequality. No balance or invariant assumption is needed. -/
theorem cross_bound (law : Laws D W) (f : Factor C P m)
    (a : Wins f i j r) (b : Wins f k l r) :
    C i l + C k j ≤ C i j + C k l := by
  obtain ⟨ei,lj,a⟩ := a
  obtain ⟨ek,ll,b⟩ := b
  rw [a,b,law.rearrange]
  exact law.monotone _ _ _ _ (f.lower i l r ei ll) (f.lower k j r ek lj)

/-- Equality of observable cost sums forces two more ties at that same
    pose. Multiplication across the four ties forces the minor to vanish. -/
theorem rectangle (law : Laws D W) (f : Factor C P m)
    (a : Wins f i j r) (b : Wins f k l r)
    (balanced : C i j + C k l = C i l + C k j) :
    Wins f i l r ∧ Wins f k j r ∧ P i j * P k l = P i l * P k j := by
  obtain ⟨ei,lj,a⟩ := a
  obtain ⟨ek,ll,b⟩ := b
  have sum : C i l + C k j = f.A i r + f.B r l + (f.A k r + f.B r j) := by
    rw [← balanced, a, b]
    exact law.rearrange _ _ _ _
  obtain ⟨c,d⟩ := law.tight _ _ _ _ (f.lower i l r ei ll) (f.lower k j r ek lj) sum
  refine ⟨⟨ei,ll,c⟩,⟨ek,lj,d⟩,?_⟩
  rw [f.on_ties _ _ _ ei lj a, f.on_ties _ _ _ ek ll b,
      f.on_ties _ _ _ ei ll c, f.on_ties _ _ _ ek lj d]
  exact law.product _ _ _ _

/-- Each demand has a winner and no two demands have the same winner.
    Remove one pose from the available list per demand. -/
theorem count_poses (R : Fin n → Fin m → Prop)
    (has : ∀ i, ∃ r, R i r)
    (exclusive : ∀ i j r, i ≠ j → R i r → R j r → False) : n ≤ m := by
  have enough : ∀ k, k ≤ n → ∀ xs : List Nat,
      (∀ i : Fin n, i.val < k → ∀ r : Fin m, R i r → r.val ∈ xs) →
      k ≤ xs.length := by
    intro k
    induction k with
    | zero => intro _ xs _; exact Nat.zero_le _
    | succ k ih =>
      intro h xs covered
      let j : Fin n := ⟨k,h⟩
      obtain ⟨r,win⟩ := has j
      have mem : r.val ∈ xs := covered j (Nat.lt_succ_self k) r win
      have rest : k ≤ (xs.erase r.val).length := by
        apply ih (by omega)
        intro i hi s hs
        have distinct : s.val ≠ r.val := by
          intro eq
          have ne : i ≠ j := fun e =>
            Nat.lt_irrefl k (by rw [e] at hi; exact hi)
          exact exclusive i j r ne ((Fin.ext eq : s = r) ▸ hs) win
        exact (List.mem_erase_of_ne distinct).mpr (covered i (by omega) s hs)
      rw [List.length_erase_of_mem mem] at rest
      have pos := List.length_pos_of_mem mem
      omega
  have bound := enough n (Nat.le_refl _) (List.range m)
    (fun _ _ r _ => List.mem_range.mpr r.isLt)
  rw [List.length_range] at bound
  exact bound

/-- Either the costs already exclude a common winning pose, or the
    costs balance and the product invariants exclude it. -/
def Conflict (C : I → J → D) (P : I → J → W) (i : I) (j : J) (k : I) (l : J) : Prop :=
  (¬ C i l + C k j ≤ C i j + C k l) ∨
  (C i j + C k l = C i l + C k j ∧ P i j * P k l ≠ P i l * P k j)

/-- The marked cells need not lie on a literal diagonal, or even
    in a square matrix. Distinct pairs may use different obstructions. -/
theorem marked_bound (law : Laws D W) (f : Factor C P m)
    (row : Fin n → I) (col : Fin n → J)
    (bad : ∀ s t, s ≠ t → Conflict C P (row s) (col s) (row t) (col t)) :
    n ≤ m := by
  apply count_poses (fun s r => Wins f (row s) (col s) r)
  · exact fun s => f.attained (row s) (col s)
  · intro s t r ne a b
    cases bad s t ne with
    | inl blocked => exact blocked (cross_bound law f a b)
    | inr tests => exact tests.2 (rectangle law f a b tests.1).2.2

theorem diagonal_bound {C : Fin n → Fin n → D} {P : Fin n → Fin n → W}
    (law : Laws D W) (f : Factor C P m)
    (costs : ∀ i j, i ≠ j → C i i + C j j = C i j + C j i)
    (weights : ∀ i j, i ≠ j → P i i * P j j ≠ P i j * P j i) :
    n ≤ m := by
  exact marked_bound law f (fun i => i) (fun i => i)
    (fun i j ne => Or.inr ⟨costs i j ne,weights i j ne⟩)

theorem sq_lt {a b : Nat} (h : a < b) : a*a < b*b := by
  have le := Nat.mul_le_mul_left a (Nat.le_of_lt h)
  have lt := Nat.mul_lt_mul_of_pos_right h (by omega : b > 0)
  omega

theorem sq_ne {a b : Nat} (h : a ≠ b) : a*a ≠ b*b := by
  by_cases lt : a < b
  · exact Nat.ne_of_lt (sq_lt lt)
  exact Ne.symm (Nat.ne_of_lt (sq_lt (by omega : b < a)))

def flat (n : Nat) (c : Int) : Fin n → Fin n → Int := fun _ _ => c

def colors (n a b : Nat) : Fin n → Fin n → Nat :=
  fun i j => if i = j then a else b

theorem constant_bound {c : Int} {a b : Nat}
    (f : Factor (flat n c) (colors n a b) m) (ne : a ≠ b) : n ≤ m := by
  apply diagonal_bound integer_laws f
  · intro i j _
    rfl
  · intro i j diff
    simpa [colors,diff,Ne.symm diff] using sq_ne ne

/-- A pose for each row suffices algebraically, even for arbitrary
    natural weights and bounded integer costs. A mismatched row pays
    more than the full cost range, so every cell has only one winner.
    This gives no physical realization or symmetry guarantee. -/
def row_model (C : Fin n → J → Int) (P : Fin n → J → Nat)
    (lo hi : Int) (bounded : ∀ i j, lo ≤ C i j ∧ C i j ≤ hi)
    (many : n ≤ m) : Factor C P m where
  enter := fun _ _ => True
  leave := fun _ _ => True
  A := fun i r => if i.val = r.val then 0 else hi-lo+1
  B := fun r j => if h : r.val < n then C ⟨r.val,h⟩ j else lo
  U := fun _ _ => 1
  V := fun r j => if h : r.val < n then P ⟨r.val,h⟩ j else 0
  lower := by
    intro i j r _ _
    have high := (bounded i j).2
    dsimp only
    split
    next eq =>
      have h : r.val < n := by omega
      rw [dif_pos h,Int.zero_add]
      have same : (⟨r.val,h⟩ : Fin n) = i := Fin.ext eq.symm
      rw [same]
      exact Int.le_refl _
    next _ =>
      split
      next h =>
        have low := (bounded ⟨r.val,h⟩ j).1
        omega
      next _ => omega
  attained := by
    intro i j
    refine ⟨⟨i.val,Nat.lt_of_lt_of_le i.isLt many⟩,?_⟩
    simp [i.isLt]
  on_ties := by
    intro i j r _ _ win
    have high := (bounded i j).2
    dsimp only at win ⊢
    split at win
    next eq =>
      have h : r.val < n := by omega
      rw [dif_pos h,Nat.one_mul]
      have same : (⟨r.val,h⟩ : Fin n) = i := Fin.ext eq.symm
      rw [same]
    next _ =>
      split at win
      next h =>
        have low := (bounded ⟨r.val,h⟩ j).1
        omega
      next _ => omega

theorem sharp (n m : Nat) (c : Int) (a b : Nat) (ne : a ≠ b) :
    Nonempty (Factor (flat n c) (colors n a b) m) ↔ n ≤ m := by
  constructor
  · intro model
    obtain ⟨f⟩ := model
    exact constant_bound f ne
  · intro many
    exact ⟨row_model _ _ c c (by intro i j; exact ⟨Int.le_refl _,Int.le_refl _⟩) many⟩

theorem five_three (n m : Nat) (c : Int) :
    Nonempty (Factor (flat n c) (colors n 5 3) m) ↔ n ≤ m :=
  sharp n m c 5 3 (by decide)

/-- A weakened interpretation in which one may pick a correct tie
    per cell admits two poses for any n. Both poses attain every
    price. Each cell can choose a pose that has the desired weight. -/
theorem selected_only (n a b : Nat) (c : Int) :
    ∃ (A : Fin n → Fin 2 → Int) (B : Fin 2 → Fin n → Int)
      (U : Fin n → Fin 2 → Nat) (V : Fin 2 → Fin n → Nat),
      (∀ i j r, flat n c i j = A i r + B r j) ∧
      (∀ i j, ∃ r, colors n a b i j = U i r * V r j) := by
  refine ⟨fun _ _ => 0, fun _ _ => c, fun _ _ => 1,
          fun r _ => if r.val = 0 then a else b, ?_, ?_⟩
  · intro _ _ _
    exact (Int.zero_add c).symm
  · intro i j
    by_cases h : i = j
    · exact ⟨0,by simp [colors,h]⟩
    · exact ⟨1,by simp [colors,h]⟩

end DockRank
