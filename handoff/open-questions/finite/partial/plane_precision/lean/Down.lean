-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PlaneBase
namespace PlanePrecision
open PlaneRows (Label Legal Within score sum labels fin3 mem_labels labels_nodup score_le le_score
  within_le triangle local_check tri_eq)

/-- There are r rows with natural prices of at most W. A set of labels that is allowed
costs at most the cap in every row. A set that is not allowed costs at least g more than
the cap in some row. Divide a row by W and put its cap in the middle of the gap. Then the
prices are at most one and the margin on both sides is g/(2W). -/
structure Sharp (p r W g : Nat) (w : Fin r → Label p → Nat) (cap : Fin r → Nat) : Prop where
  small : ∀ j x, w j x ≤ W
  pass : ∀ S, Legal S → ∀ j, score (w j) S (labels p) ≤ cap j
  fail : ∀ S, ¬ Legal S → ∃ j, cap j + g ≤ score (w j) S (labels p)

/-! ## Rows from levels -/

/-- An anchor row. Its cap is five. -/
def wide {p : Nat} (i : Fin 3) : Label p → Nat
  | .s j => if j = i then 2 else 1
  | .u _ j => if j = i then 3 else 0

/-- A free row with heavy label i. Plane h has level l h and the cap is 4*L+4. -/
def free {p : Nat} (L : Nat) (i : Fin 3) (l : Nat → Nat) : Label p → Nat
  | .s j => if j = i+1 then 1 else 0
  | .u h j => if j = i then 4*L+4 - (2*l h.val+2) else if j = i+1 then 2*l h.val+1 else 2*l h.val+2

theorem wide_le {p : Nat} (i : Fin 3) (x : Label p) : wide i x ≤ 3 := by
  cases x <;> simp only [wide] <;> split <;> omega

theorem free_le {p L : Nat} (i : Fin 3) (l : Nat → Nat) (b : ∀ h, l h ≤ L) (x : Label p) :
    free L i l x ≤ 4*L+4 := by
  cases x with
  | s j => simp only [free]; split <;> omega
  | u h j => have := b h.val; simp only [free]; split <;> (try split) <;> omega

theorem wide_pass {p : Nat} {S : Label p → Bool} (h : Legal S) (j : Fin 3) :
    score (wide j) S (labels p) ≤ 5 := by
  rcases h with h|⟨c,i,h|h|h⟩ <;> refine Nat.le_trans (within_le h _) ?_
  all_goals try rcases fin3 i with rfl|rfl|rfl
  all_goals rcases fin3 j with rfl|rfl|rfl <;> simp [sum,wide]

theorem free_pass {p L : Nat} {S : Label p → Bool} (h : Legal S) (j : Fin 3) (l : Nat → Nat)
    (b : ∀ h, l h ≤ L) : score (free L j l) S (labels p) ≤ 4*L+4 := by
  rcases h with h|⟨c,i,h|h|h⟩ <;> refine Nat.le_trans (within_le h _) ?_
  all_goals
    try have := b c.val
    try rcases fin3 i with rfl|rfl|rfl
  all_goals rcases fin3 j with rfl|rfl|rfl <;> simp [sum,free] <;> omega

/-- What the free rows have to do. For two planes and two different labels some row with
the first label goes up or some row with the second label goes down. -/
structure Good (p f L : Nat) (lab : Nat → Fin 3) (lev : Nat → Nat → Nat) : Prop where
  low : ∀ j h, lev j h ≤ L
  all : ∀ i, ∃ j, j < f ∧ lab j = i
  pair : ∀ c d, c < p → d < p → c ≠ d → ∀ i k, i ≠ k → ∃ j, j < f ∧
    (lab j = i ∧ lev j c < lev j d ∨ lab j = k ∧ lev j d < lev j c)

section Build
variable {p f L : Nat} {lab : Nat → Fin 3} {lev : Nat → Nat → Nat}

def rows (L : Nat) (lab : Nat → Fin 3) (lev : Nat → Nat → Nat) (j : Fin (f+3)) : Label p → Nat :=
  if h : j.val < 3 then wide ⟨j.val,h⟩ else free L (lab (j.val-3)) (lev (j.val-3))

def caps (L : Nat) (j : Fin (f+3)) : Nat := if j.val < 3 then 5 else 4*L+4

/-- A set that stays within every cap. -/
def Fits (f L : Nat) (lab : Nat → Fin 3) (lev : Nat → Nat → Nat) (S : Label p → Bool) : Prop :=
  (∀ i, score (wide i) S (labels p) ≤ 5) ∧
    ∀ j, j < f → score (free L (lab j) (lev j)) S (labels p) ≤ 4*L+4

section Back
variable {S : Label p → Bool} (good : Good p f L lab lev) (h : Fits f L lab lev S)
include h

theorem wide_list (i : Fin 3) (m : List (Label p)) (nd : m.Nodup) (on : ∀ x ∈ m, S x = true) :
    sum (wide i) m ≤ 5 :=
  Nat.le_trans (le_score _ S _ m nd fun x hx => ⟨on x hx,mem_labels x⟩) (h.1 i)

theorem free_list {j : Nat} (lt : j < f) (m : List (Label p)) (nd : m.Nodup)
    (on : ∀ x ∈ m, S x = true) : sum (free L (lab j) (lev j)) m ≤ 4*L+4 :=
  Nat.le_trans (le_score _ S _ m nd fun x hx => ⟨on x hx,mem_labels x⟩) (h.2 j lt)

include good

theorem up {a b : Fin p} {k : Fin 3} {j : Nat} (ne : a ≠ b) (lt : j < f)
    (less : lev j a.val < lev j b.val) (x : S (.u a (lab j)) = true) (y : S (.u b k) = true)
    (other : lab j ≠ k) : False := by
  have := free_list h lt [.u a (lab j),.u b k] (by simp [ne]) (by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact x
    exact y)
  have := good.low j a.val
  have := good.low j b.val
  simp only [sum,free,if_neg other.symm,if_true] at *
  split at * <;> omega

/-- A set that fits has private labels of one plane only. -/
theorem single {a b : Fin p} {i k : Fin 3} (x : S (.u a i) = true) (y : S (.u b k) = true) :
    a = b := by
  refine Classical.byContradiction fun ne => ?_
  by_cases e : i = k
  · subst e
    have := wide_list h i [.u a i,.u b i] (by simp [ne]) (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact x
      exact y)
    simp [sum,wide] at this
  obtain ⟨j,lt,⟨rfl,less⟩|⟨rfl,less⟩⟩ := good.pair a.val b.val a.isLt b.isLt
    (fun q => ne (Fin.ext q)) i k e
  · exact up good h ne lt less x y e
  exact up good h (Ne.symm ne) lt less y x (Ne.symm e)

/-- A set that fits contains no forbidden triple of one plane. -/
theorem miss (c : Fin p) (i : Fin 3) :
    ¬ (S (.s i) = true ∧ S (.s (i+1)) = true ∧ S (.u c i) = true) ∧
    ¬ (S (.s i) = true ∧ S (.s (i+1)) = true ∧ S (.u c (i+1)) = true) ∧
    ¬ (S (.s i) = true ∧ S (.u c (i+1)) = true ∧ S (.u c (i+2)) = true) ∧
    ¬ (S (.u c 0) = true ∧ S (.u c 1) = true ∧ S (.u c 2) = true) := by
  have mem : ∀ {x y z : Label p}, S x = true ∧ S y = true ∧ S z = true →
      ∀ v ∈ [x,y,z], S v = true := by
    intro x y z on v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact on.1
    · exact on.2.1
    exact on.2.2
  refine ⟨fun on => ?_,fun on => ?_,fun on => ?_,fun on => ?_⟩
  · have := wide_list h i _ (by rcases fin3 i with rfl|rfl|rfl <;> simp) (mem on)
    rcases fin3 i with rfl|rfl|rfl <;> simp [sum,wide] at this
  · have := wide_list h (i+1) _ (by rcases fin3 i with rfl|rfl|rfl <;> simp) (mem on)
    rcases fin3 i with rfl|rfl|rfl <;> simp [sum,wide] at this
  · obtain ⟨j,lt,e⟩ := good.all (i+2)
    have := free_list h lt _ (by rcases fin3 i with rfl|rfl|rfl <;> simp) (mem on)
    have := good.low j c.val
    rw [e] at *
    rcases fin3 i with rfl|rfl|rfl <;> simp [sum,free] at * <;> omega
  obtain ⟨j,lt,e⟩ := good.all 0
  have := free_list h lt _ (by simp) (mem on)
  have := good.low j c.val
  rw [e] at *
  simp [sum,free] at *
  omega

theorem fits_legal : Legal S := by
  by_cases any : ∃ c i, S (.u c i) = true
  · obtain ⟨c,i,on⟩ := any
    have others : ∀ b j, b ≠ c → S (.u b j) = false := by
      intro b j ne
      cases e : S (.u b j) with
      | false => rfl
      | true => exact (ne (single good h e on)).elim
    have check := local_check (S (.s 0)) (S (.s 1)) (S (.s 2)) (S (.u c 0)) (S (.u c 1)) (S (.u c 2))
    simp only [tri_eq (fun i => S (.s i)),tri_eq (fun i => S (.u c i))] at check
    obtain ⟨i,_,hh⟩ := check (by rcases fin3 i with rfl|rfl|rfl <;> simp [on])
      fun i => miss good h c i
    obtain ⟨x,y,z⟩ := triangle S c others i
    exact .inr ⟨c,i,hh.imp x.mpr fun h => h.imp y.mpr z.mpr⟩
  refine .inl ?_
  intro v hv
  cases v with
  | s j => rcases fin3 j with rfl|rfl|rfl <;> simp
  | u b j => exact (any ⟨b,j,hv⟩).elim

end Back

/-- Levels with the pair property give rows with gap one and prices of at most 4*L+4. -/
theorem rows_sharp (good : Good p f L lab lev) :
    Sharp p (f+3) (4*L+4) 1 (rows L lab lev) (caps L) where
  small j x := by
    unfold rows
    split
    · exact Nat.le_trans (wide_le _ x) (by omega)
    exact free_le _ _ (good.low _) x
  pass S hS j := by
    unfold rows caps
    split
    · exact wide_pass hS _
    exact free_pass hS _ _ (good.low _)
  fail S hS := by
    refine Classical.byContradiction fun none => hS (fits_legal good ⟨fun i => ?_,fun j lt => ?_⟩)
    · refine Nat.le_of_not_lt fun more => none ⟨⟨i.val,by omega⟩,?_⟩
      have lt : i.val < 3 := i.isLt
      simp only [rows,caps,lt,dif_pos,if_pos]
      exact more
    refine Nat.le_of_not_lt fun more => none ⟨⟨j+3,by omega⟩,?_⟩
    have no : ¬ j+3 < 3 := by omega
    simp only [rows,caps,no,dif_neg,if_neg,Nat.add_sub_cancel,not_false_eq_true]
    exact more

end Build
end PlanePrecision
