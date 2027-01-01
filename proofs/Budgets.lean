prelude
import Init

/- Two-resource reachability. Price thresholds quantify over all nonnegative
   integer weights. No attainment, boundedness or finiteness of a profile is
   required for the general transfer theorem. -/
namespace Budgets

abbrev Profile := Nat → Nat → Prop
abbrev Utility := Nat → Nat → Nat

def fits (P : Profile) (a b : Nat) : Prop :=
  ∃ x y, P x y ∧ x ≤ a ∧ y ≤ b

def within (P : Profile) (u : Utility) (cap : Nat) : Prop :=
  ∃ x y, P x y ∧ u x y ≤ cap

def covers (P Q : Profile) : Prop :=
  ∀ x y, Q x y → fits P x y

def monotone (u : Utility) : Prop :=
  ∀ x y a b, x ≤ a → y ≤ b → u x y ≤ u a b

def allows (P Q : Profile) (A B : Nat) : Prop :=
  ∀ a b, fits Q a b → fits P (a+A) (b+B)

def sameBudgets (P Q : Profile) : Prop :=
  ∀ a b, fits P a b ↔ fits Q a b

def sameMonotone (P Q : Profile) : Prop :=
  ∀ u, monotone u → ∀ cap, within P u cap ↔ within Q u cap

def price (p q : Nat) : Utility := fun x y => p*x + q*y

def sameLinear (P Q : Profile) : Prop :=
  ∀ p q cap, within P (price p q) cap ↔ within Q (price p q) cap

/-- Charge one penalty greater than the entire first allowance on a breach. -/
def surcharge (a b : Nat) : Utility :=
  fun x y => if y ≤ b then x else x + a + 1

theorem surcharge_mono (a b : Nat) : monotone (surcharge a b) := by
  intro x y X Y hx hy
  unfold surcharge
  split <;> split <;> omega

theorem price_mono (p q : Nat) : monotone (price p q) := by
  intro x y a b hx hy
  exact Nat.add_le_add (Nat.mul_le_mul_left p hx) (Nat.mul_le_mul_left q hy)

theorem exact_surcharge (P : Profile) (a b : Nat) :
    within P (surcharge a b) a ↔ fits P a b := by
  constructor
  · rintro ⟨x,y,h,c⟩
    refine ⟨x,y,h, ?_⟩
    unfold surcharge at c
    split at c <;> omega
  · rintro ⟨x,y,h,hx,hy⟩
    exact ⟨x,y,h,by simpa [surcharge,hy]⟩

variable {P Q : Profile}

theorem transfer (h : covers P Q) {u : Utility} (hu : monotone u) {c : Nat} :
    within Q u c → within P u c := by
  rintro ⟨x,y,hq,t⟩
  obtain ⟨a,b,hp,ha,hb⟩ := h x y hq
  exact ⟨a,b,hp,Nat.le_trans (hu _ _ _ _ ha hb) t⟩

theorem budget_criterion : sameBudgets P Q ↔ covers P Q ∧ covers Q P := by
  constructor
  · intro h
    exact ⟨fun x y q => (h x y).mpr ⟨x,y,q,Nat.le_refl _,Nat.le_refl _⟩,
           fun x y p => (h x y).mp ⟨x,y,p,Nat.le_refl _,Nat.le_refl _⟩⟩
  · rintro ⟨h,k⟩ a b
    rw [← exact_surcharge, ← exact_surcharge]
    exact ⟨transfer k (surcharge_mono _ _), transfer h (surcharge_mono _ _)⟩

theorem utility_criterion : sameBudgets P Q ↔ sameMonotone P Q := by
  constructor
  · intro h u m c
    obtain ⟨p,q⟩ := budget_criterion.mp h
    exact ⟨transfer q m, transfer p m⟩
  · intro h a b
    rw [← exact_surcharge, ← exact_surcharge]
    exact h _ (surcharge_mono a b) a

theorem linear_of_budgets (h : sameBudgets P Q) : sameLinear P Q :=
  fun p q cap => utility_criterion.mp h _ (price_mono p q) cap

/-- Resource addition for independent complete stages. -/
def serial (P Q : Profile) : Profile :=
  fun x y => ∃ a b c d, P a b ∧ Q c d ∧ x = a+c ∧ y = b+d

/-- The sum of stagewise allowances always works. It can be far from minimal. -/
theorem serial_allows {U V : Profile} {A B C D : Nat}
    (p : allows P Q A B) (u : allows U V C D) :
    allows (serial P U) (serial Q V) (A+C) (B+D) := by
  rintro _ _ ⟨_,_,⟨a,b,c,d,hq,hv,rfl,rfl⟩,hx,hy⟩
  obtain ⟨i,j,hp,pi,pj⟩ := p a b ⟨_,_,hq,Nat.le_refl _,Nat.le_refl _⟩
  obtain ⟨l,m,hu,ul,um⟩ := u c d ⟨_,_,hv,Nat.le_refl _,Nat.le_refl _⟩
  exact ⟨i+l,j+m,⟨i,j,l,m,hp,hu,rfl,rfl⟩,by omega,by omega⟩

namespace Soundings

/-- A stage picks an integer i from 0 through N. Interior indices other
    than 1 and N-1 incur one fee, worth 2d units of the second resource. -/
def fee (N i : Nat) :=
  if i = 0 ∨ i = 1 ∨ i = N-1 ∨ i = N then 0 else 1

inductive Totals (N : Nat) : Nat → Nat → Nat → Prop where
  | nil : Totals N 0 0 0
  | add {k t b} (prior : Totals N k t b) (i : Nat) (ok : i ≤ N) :
      Totals N (k+1) (t+i) (b+fee N i)

def X (k t : Nat) := k + 2*t
def Y (N k t b : Nat) := k + 2*(k*N-t+b)

def full (N k d : Nat) : Profile :=
  fun x y => ∃ t b, Totals N k t b ∧ x = X k t ∧ y = Y N k t (d*b)

def sparse (N k : Nat) : Profile :=
  fun x y => ∃ t, Totals N k t 0 ∧ x = X k t ∧ y = Y N k t 0

variable {N k t b d : Nat}

theorem bounds (h : Totals N k t b) : b ≤ t ∧ t ≤ k*N := by
  induction h with
  | nil => simp
  | @add k t b _ i ok ih =>
    have hf : fee N i ≤ i := by unfold fee; split <;> omega
    rw [Nat.succ_mul]
    omega

theorem contains : covers (full N k d) (sparse N k) := by
  rintro _ _ ⟨t,h,rfl,rfl⟩
  exact ⟨_,_,⟨t,0,h,rfl,by rw [Nat.mul_zero]⟩,Nat.le_refl _,Nat.le_refl _⟩

/-- All sparse sums are j(N−1)+a for two independently chosen counts. -/
theorem rectangle (hN : 1 ≤ N) :
    Totals N k t 0 ↔ ∃ j a, j ≤ k ∧ a ≤ k ∧ t = j*(N-1)+a := by
  constructor
  · intro h
    generalize hz : 0 = z at h
    induction h with
    | nil => exact ⟨0,0,by simp⟩
    | @add k t b _ i _ ih =>
      have hf : fee N i = 0 := by omega
      obtain ⟨j,a,hj,ha,ht⟩ := ih (by omega)
      unfold fee at hf
      split at hf
      · rename_i ci
        rcases ci with h|h|h|h
        · exact ⟨j,a,by omega,by omega,by omega⟩
        · exact ⟨j,a+1,by omega,by omega,by omega⟩
        · exact ⟨j+1,a,by omega,by omega,by rw [Nat.succ_mul]; omega⟩
        · exact ⟨j+1,a+1,by omega,by omega,by rw [Nat.succ_mul]; omega⟩
      · contradiction
  · rintro ⟨j,a,hj,ha,rfl⟩
    induction k generalizing j a with
    | zero =>
      have hj' : j = 0 := by omega
      have ha' : a = 0 := by omega
      simpa [hj',ha'] using (Totals.nil (N := N))
    | succ k ih =>
      cases j with
      | zero =>
        cases a with
        | zero => simpa [fee] using
            (ih 0 0 (by omega) (by omega)).add 0 (by omega)
        | succ a => simpa [fee] using
            (ih 0 a (by omega) (by omega)).add 1 (by omega)
      | succ j =>
        cases a with
        | zero => simpa [Nat.succ_mul,fee] using
            (ih j 0 (by omega) (by omega)).add (N-1) (by omega)
        | succ a =>
          have h := (ih j a (by omega) (by omega)).add N (by omega)
          have eq : (j+1)*(N-1)+(a+1) = j*(N-1)+a+N := by
            rw [Nat.succ_mul]
            omega
          simpa [fee,eq] using h

theorem span (hN : 1 ≤ N) : k*N = k*(N-1)+k := by
  calc
    k*N = k*((N-1)+1) := by rw [Nat.sub_add_cancel hN]
    _ = _ := Nat.mul_succ _ _

theorem left (hN : 1 ≤ N) : Totals N k 0 0 :=
  (rectangle hN).mpr ⟨0,0,by simp⟩

theorem right (hN : 1 ≤ N) : Totals N k (k*N) 0 :=
  (rectangle hN).mpr ⟨k,k,Nat.le_refl _,Nat.le_refl _,span hN⟩

/-- Intervals of integer length k give complete one-sided coverage
    with error d as soon as each gap has at most d missing integers. -/
theorem near {m : Nat} (gap : m ≤ k+d+1) (j t : Nat) (ht : t ≤ j*m+k+d) :
    ∃ i a, i ≤ j ∧ a ≤ k ∧ i*m+a ≤ t ∧ t ≤ i*m+a+d := by
  induction j with
  | zero =>
    rw [Nat.zero_mul] at ht
    exact ⟨0,min t k,by simp,by omega,by rw [Nat.zero_mul]; omega,
      by rw [Nat.zero_mul]; omega⟩
  | succ j ih =>
    by_cases prior : t ≤ j*m+k+d
    · obtain ⟨i,a,hi,ha,u,v⟩ := ih prior
      exact ⟨i,a,by omega,ha,u,v⟩
    · rw [Nat.succ_mul] at ht
      refine ⟨j+1,min (t-(j*m+m)) k,Nat.le_refl _,by omega, ?_, ?_⟩ <;>
        rw [Nat.succ_mul] <;> omega

variable {A B : Nat}

/-- A unit of slack cannot bridge a two-unit lattice step. Pool full pairs of
    units across the two allowances, even when the costs themselves are odd. -/
theorem round_to_sparse (hN : 1 ≤ N) (size : N ≤ k+d+2+A/2+B/2) :
    allows (sparse N k) (full N k d) A B := by
  rintro _ _ ⟨_,_,⟨t,b,h,rfl,rfl⟩,hx,hy⟩
  by_cases free : b = 0
  · subst b
    rw [Nat.mul_zero] at hy
    exact ⟨_,_,⟨t,h,rfl,rfl⟩,by omega,by omega⟩
  · have ht := (bounds h).2
    have eq := span (k := k) hN
    obtain ⟨i,a,hi,ha,l,r⟩ :=
      near (m := N-1) (k := k) (d := d + A/2 + B/2) (by omega) k (t+A/2) (by omega)
    have hfee : d ≤ d*b := by
      have t' := Nat.mul_le_mul_left d (show 1 ≤ b by omega)
      simpa using t'
    refine ⟨_,_,⟨_,(rectangle hN).mpr ⟨i,a,hi,ha,rfl⟩,rfl,rfl⟩,?_,?_⟩
    · unfold X at *
      omega
    · unfold Y at *
      omega

/-- A single hidden choice defeats a proposed budget transfer below threshold. -/
theorem gap_witness (hk : 1 ≤ k) (hd : 1 ≤ d) (size : k+d+2+A/2+B/2 < N) :
    let T := k+d+1+B/2
    fits (full N k d) (X k T) (Y N k T d) ∧
    ¬ fits (sparse N k) (X k T + A) (Y N k T d + B) := by
  have hN : 1 ≤ N := by omega
  have hf : fee N (k+d+1+B/2) = 1 := by unfold fee; split <;> omega
  have r := (left (k := k-1) hN).add (k+d+1+B/2) (by omega)
  rw [Nat.sub_add_cancel hk, Nat.zero_add, Nat.zero_add, hf] at r
  dsimp only
  constructor
  · exact ⟨_,_,⟨_,1,r,rfl,by rw [Nat.mul_one]⟩,Nat.le_refl _,Nat.le_refl _⟩
  · rintro ⟨_,_,⟨u,w,rfl,rfl⟩,hx,hy⟩
    have ht := (bounds r).2
    unfold X at hx
    unfold Y at hy
    obtain ⟨j,a,_,ha,hu⟩ := (rectangle hN).mp w
    by_cases empty : j = 0
    · rw [empty,Nat.zero_mul] at hu
      omega
    · have bot := Nat.mul_le_mul_right (N-1) (show 1 ≤ j by omega)
      rw [Nat.one_mul] at bot
      omega

theorem tolerance (hk : 1 ≤ k) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    allows (sparse N k) (full N k d) A B ↔ N ≤ k+d+2+A/2+B/2 := by
  constructor
  · intro ok
    by_cases h : N ≤ k+d+2+A/2+B/2
    · exact h
    · have z := gap_witness (N := N) (A := A) (B := B) hk hd (by omega)
      exact False.elim (z.2 (ok _ _ z.1))
  · exact round_to_sparse hN

theorem threshold (hk : 1 ≤ k) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    sameBudgets (sparse N k) (full N k d) ↔ N ≤ k+d+2 := by
  have h := tolerance (A := 0) (B := 0) hk hd hN
  constructor
  · intro eq
    exact h.mp (fun a b => (eq a b).mpr)
  · intro size a b
    exact ⟨fun f => by
      obtain ⟨_,_,⟨t,w,rfl,rfl⟩,hx,hy⟩ := f
      exact ⟨_,_,⟨t,0,w,rfl,by rw [Nat.mul_zero]⟩,hx,hy⟩,
      h.mpr size a b⟩

/-- If the more expensive coordinate and the total both drop strictly,
    a nonzero nonnegative price must improve. -/
theorem prefer {p q x y u v : Nat} (hp : 0 < p) (hq : q ≤ p)
    (better : u < x) (total : u + v < x + y) :
    p*u+q*v < p*x+q*y := by
  let a := x-u-1
  have bound : v ≤ y+a := by omega
  have h := Nat.mul_le_mul_left q bound
  rw [Nat.mul_add] at h
  have k := Nat.mul_le_mul_right a hq
  have eq : p*x = p*u+p+p*a := by
    calc
      p*x = p*(u+1+a) := congrArg (fun n => p*n) (by omega)
      _ = _ := by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

theorem excluded {p q : Nat} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (h : Totals N k t b) (hidden : 0 < b) (nonzero : 0 < p+q) :
    ∃ u, Totals N k u 0 ∧
      price p q (X k u) (Y N k u 0) < price p q (X k t) (Y N k t (d*b)) := by
  obtain ⟨hb,ht⟩ := bounds h
  have pos : 0 < d*b := Nat.mul_pos hd hidden
  by_cases hq : q ≤ p
  · refine ⟨0,left hN,prefer (by omega) hq ?_ ?_⟩
    · unfold X
      omega
    · unfold X Y
      omega
  · refine ⟨k*N,right hN,?_⟩
    unfold price
    rw [Nat.add_comm (p*_) (q*_), Nat.add_comm (p*_) (q*_)]
    apply prefer (by omega) (by omega)
    · unfold Y
      omega
    · unfold X Y
      omega

theorem indistinguishable (hN : 1 ≤ N) (hd : 1 ≤ d) :
    sameLinear (sparse N k) (full N k d) := by
  intro p q cap
  constructor
  · exact transfer contains (price_mono p q)
  · rintro ⟨_,_,⟨t,b,h,rfl,rfl⟩,hi⟩
    by_cases z : b = 0
    · subst b
      rw [Nat.mul_zero] at hi
      exact ⟨_,_,⟨_,h,rfl,rfl⟩,hi⟩
    · by_cases nz : 0 < p+q
      · obtain ⟨u,hu,strict⟩ := excluded hN hd h (by omega) nz
        exact ⟨_,_,⟨u,hu,rfl,rfl⟩,Nat.le_trans (Nat.le_of_lt strict) hi⟩
      · have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        exact ⟨_,_,⟨0,left hN,rfl,rfl⟩,by simp [price,hp,hq]⟩

/-- A single stage already breaks the converse of linear_of_budgets.
    A second stage makes the same two systems budget-equivalent. -/
theorem five :
    sameLinear (sparse 5 1) (full 5 1 1) ∧
    fits (full 5 1 1) 7 7 ∧ ¬ fits (sparse 5 1) 7 7 ∧
    sameBudgets (sparse 5 2) (full 5 2 1) := by
  have h := gap_witness (A := 0) (B := 0) (N := 5) (k := 1) (d := 1) (by decide) (by decide) (by decide)
  exact ⟨indistinguishable (by decide) (by decide), h.1, h.2, (threshold (by decide) (by decide) (by decide)).mpr (by decide)⟩

/-- Odd allowances cannot pool their spare units across different coordinates. -/
theorem indivisible :
    ¬ allows (sparse 5 1) (full 5 1 1) 1 1 ∧
      allows (sparse 5 1) (full 5 1 1) 2 0 ∧
      allows (sparse 5 1) (full 5 1 1) 0 2 := by
  have h : ∀ a b, allows (sparse 5 1) (full 5 1 1) a b ↔ 5 ≤ 1+1+2+a/2+b/2 :=
    fun _ _ => tolerance (by decide) (by decide) (by decide)
  exact ⟨fun e => (by decide : ¬ 5 ≤ 1+1+2+1/2+1/2)
               ((h 1 1).mp e),
         (h 2 0).mpr (by decide),
         (h 0 2).mpr (by decide)⟩

end Soundings
end Budgets
