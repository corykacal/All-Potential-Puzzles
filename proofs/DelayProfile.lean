/-!
Several letters share slots. A source available at time t may take
any destination released at or before t. A slot at distance d adds a
source of availability d+1 and a destination of release d to each
letter. The minimum is the sum, over layers, of the largest positive
deficit in that layer. All counts include repeated times.

The matching proof works on arbitrary labelled items. The slot theorem
uses lists of their times. Extraction of these times from a language
or a partial automaton is outside the arithmetic model.
-/
namespace DelayProfile

variable {X Y L : Type}

def count (p : X → Nat) (i : Nat) : List X → Nat
  | [] => 0
  | x::xs => (if p x ≤ i then 1 else 0) + count p i xs

theorem count_append (p : X → Nat) (i : Nat) (xs ys : List X) :
    count p i (xs ++ ys) = count p i xs + count p i ys := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => rw [List.cons_append,count,count,ih,Nat.add_assoc]

theorem count_perm (p : X → Nat) (i : Nat) {xs ys : List X} (h : xs.Perm ys) :
    count p i xs = count p i ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [count,count,ih]
  | swap => simp only [count]; omega
  | trans _ _ a b => exact a.trans b

theorem none_before {p : X → Nat} {i : Nat} {xs : List X}
    (late : ∀ x ∈ xs, i < p x) : count p i xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count,if_neg (Nat.not_le.mpr (late x (by simp))),
      ih (fun y hy => late y (List.Mem.tail _ hy))]

theorem all_before {p : X → Nat} {i : Nat} {xs : List X}
    (early : ∀ x ∈ xs, p x ≤ i) : count p i xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count,if_pos (early x (by simp)),ih (fun y hy => early y (List.Mem.tail _ hy)),
      List.length_cons,Nat.add_comm]

theorem count_cap (p : X → Nat) (i : Nat) (xs : List X) :
    count p i xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [count,List.length_cons]; split <;> omega

def insert (p : X → Nat) (x : X) : List X → List X
  | [] => [x]
  | y::ys => if p x ≤ p y then x::y::ys else y::insert p x ys

def sort (p : X → Nat) : List X → List X
  | [] => []
  | x::xs => insert p x (sort p xs)

abbrev Sorted (p : X → Nat) (xs : List X) := xs.Pairwise (fun x y => p x ≤ p y)

theorem insert_perm (p : X → Nat) (x : X) (xs : List X) :
    (insert p x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [insert]
    split
    · exact .refl _
    exact (.trans (.cons y ih) (.swap x y ys))

theorem sort_perm (p : X → Nat) (xs : List X) : (sort p xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (insert_perm p x _).trans (.cons x ih)

theorem insert_sorted {p : X → Nat} {xs : List X} (x : X) (h : Sorted p xs) :
    Sorted p (insert p x xs) := by
  induction xs with
  | nil => simp [insert,Sorted]
  | cons y ys ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp h
    rw [insert]
    split
    · rename_i le
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact le
      exact Nat.le_trans le (lo z mem)
    rename_i gt
    refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
    intro z hz
    rcases List.mem_cons.mp ((insert_perm p x ys).mem_iff.mp hz) with rfl | mem
    · exact Nat.le_of_not_le gt
    exact lo z mem

theorem sorted (p : X → Nat) (xs : List X) : Sorted p (sort p xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact insert_sorted x ih

def Fits (p : X → Nat) (q : Y → Nat) : List X → List Y → Prop
  | [], [] => True
  | x::xs, y::ys => q y ≤ p x ∧ Fits p q xs ys
  | _, _ => False

def Matching (p : X → Nat) (q : Y → Nat) (xs : List X) (ys : List Y) :=
  ∃ u v, u.Perm xs ∧ v.Perm ys ∧ Fits p q u v

variable {p : X → Nat} {q : Y → Nat} {xs : List X} {ys : List Y}

theorem necessary (fit : Fits p q xs ys) (i : Nat) : count p i xs ≤ count q i ys := by
  induction xs generalizing ys with
  | nil => simp [count]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨le,tail⟩ := fit
      have := ih tail
      rw [count,count]
      split <;> split <;> omega

/-- Sorted releases pair with sorted availabilities in rank order. -/
theorem ranking (a : Sorted p xs) (b : Sorted q ys) (len : xs.length = ys.length)
    (dom : ∀ i, count p i xs ≤ count q i ys) : Fits p q xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Fits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨lo,as⟩ := List.pairwise_cons.mp a
      obtain ⟨_,bs⟩ := List.pairwise_cons.mp b
      have first : q y ≤ p x := by
        apply Classical.byContradiction
        intro no
        have zero : count q (p x) (y::ys) = 0 := by
          apply none_before
          intro z mem
          rcases List.mem_cons.mp mem with rfl | tail
          · omega
          have := (List.pairwise_cons.mp b).1 z tail
          omega
        have bound := dom (p x)
        rw [zero,count,if_pos (Nat.le_refl _)] at bound
        omega
      refine ⟨first,ih as bs (by simpa using len) ?_⟩
      intro i
      by_cases le : p x ≤ i
      · have bound := dom i
        rw [count,count,if_pos le,if_pos (Nat.le_trans first le)] at bound
        omega
      rw [none_before (fun z mem => Nat.lt_of_lt_of_le (Nat.lt_of_not_le le) (lo z mem))]
      exact Nat.zero_le _

theorem matching_iff (len : xs.length = ys.length) :
    Matching p q xs ys ↔ ∀ i, count p i xs ≤ count q i ys := by
  constructor
  · rintro ⟨u,v,ax,by',fit⟩ i
    rw [← count_perm p i ax,← count_perm q i by']
    exact necessary fit i
  intro dom
  refine ⟨_,_,sort_perm p xs,sort_perm q ys,ranking (sorted _ _) (sorted _ _) ?_ ?_⟩
  · rw [(sort_perm p xs).length_eq,(sort_perm q ys).length_eq,len]
  intro i
  rw [count_perm p i (sort_perm p xs),count_perm q i (sort_perm q ys)]
  exact dom i

theorem count_map (p : X → Nat) (xs : List X) (i : Nat) :
    count id i (xs.map p) = count p i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [count,ih]

/-- Forgetting vertex labels does not change existence of a matching.
    Equal times on distinct vertices still count with multiplicity. -/
theorem forget_labels (len : xs.length = ys.length) :
    Matching p q xs ys ↔ Matching id id (xs.map p) (ys.map q) := by
  rw [matching_iff len,matching_iff (by simp [len])]
  simp only [count_map]

/-! Independent lower bounds on each increment. -/

def peak (f : L → Nat) : List L → Nat
  | [] => 0
  | a::as => max (f a) (peak f as)

theorem peak_le (f : L → Nat) (letters : List L) (b : Nat) :
    peak f letters ≤ b ↔ ∀ a ∈ letters, f a ≤ b := by
  induction letters with
  | nil => simp [peak]
  | cons a as ih => simp [peak,Nat.max_le,ih]

theorem peak_witness (f : L → Nat) (letters : List L) (pos : 0 < peak f letters) :
    ∃ a ∈ letters, f a = peak f letters := by
  induction letters with
  | nil => simp [peak] at pos
  | cons a as ih =>
    rw [peak] at pos ⊢
    by_cases le : peak f as ≤ f a
    · exact ⟨a,by simp,(Nat.max_eq_left le).symm⟩
    rw [Nat.max_eq_right (by omega : f a ≤ peak f as)] at pos ⊢
    obtain ⟨x,hx,eq⟩ := ih pos
    exact ⟨x,List.Mem.tail _ hx,eq⟩

variable (letters : List L) (A B : L → Nat → Nat)

def need (i : Nat) := peak (fun a => A a i - B a i) letters

def cost : Nat → Nat
  | 0 => 0
  | n+1 => cost n + need letters A B (n+1)

def Valid (N : Nat) (C : Nat → Nat) :=
  C 0 = 0 ∧ ∀ i < N, C i ≤ C (i+1) ∧
    ∀ a ∈ letters, A a (i+1) + C i ≤ B a (i+1) + C (i+1)

theorem increment (C : Nat → Nat) (i : Nat) :
    (C i ≤ C (i+1) ∧ ∀ a ∈ letters, A a (i+1) + C i ≤ B a (i+1) + C (i+1)) ↔
    C i + need letters A B (i+1) ≤ C (i+1) := by
  constructor
  · rintro ⟨growth,all⟩
    have bound : need letters A B (i+1) ≤ C (i+1) - C i := by
      apply (peak_le _ _ _).mpr
      intro a ha
      have := all a ha
      omega
    omega
  intro bound
  have fit : need letters A B (i+1) ≤ C (i+1) - C i := by omega
  refine ⟨by omega,?_⟩
  intro a ha
  have := (peak_le (fun a => A a (i+1) - B a (i+1)) letters _).mp fit a ha
  omega

theorem attainable (N : Nat) : Valid letters A B N (cost letters A B) := by
  refine ⟨rfl,fun i _ => (increment letters A B _ i).mpr ?_⟩
  exact Nat.le_refl _

theorem least {C : Nat → Nat} {N : Nat} (h : Valid letters A B N C) :
    ∀ i ≤ N, cost letters A B i ≤ C i := by
  intro i
  induction i with
  | zero => intro; rw [cost]; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have step := (increment letters A B C i).mp (h.2 i hi)
    have prev := ih (by omega)
    rw [cost]
    omega

/-- No layer can exceed its lower bound in a minimum-size solution. -/
theorem unique_profile {C : Nat → Nat} {N : Nat}
    (h : Valid letters A B N C) (tight : C N = cost letters A B N) :
    ∀ i ≤ N, C i = cost letters A B i := by
  induction N with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact tight
  | succ n ih =>
    have low := least letters A B h n (by omega)
    have step := (increment letters A B C n).mp (h.2 n (by omega))
    rw [cost] at tight
    have eq : C n = cost letters A B n := by omega
    intro i hi
    by_cases le : i ≤ n
    · exact ih ⟨h.1,fun j hj => h.2 j (by omega)⟩ eq i le
    have : i = n+1 := by omega
    subst i
    exact tight

/-! Realizing cumulative profiles by lists of distances. -/
def expand (C : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => expand C n ++ List.replicate (C (n+1) - C n) (n+1)

theorem legal_distances (C : Nat → Nat) (N : Nat) :
    ∀ d ∈ expand C N, 1 ≤ d ∧ d ≤ N := by
  induction N with
  | zero => simp [expand]
  | succ n ih =>
    intro d hd
    rw [expand] at hd
    rcases List.mem_append.mp hd with prev | last
    · have := ih d prev
      omega
    have := (List.mem_replicate.mp last).2
    omega

theorem monotone (xs : List Nat) {i j : Nat} (le : i ≤ j) :
    count id i xs ≤ count id j xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [count,count]; split <;> split <;> omega

theorem expansion {C : Nat → Nat} (zero : C 0 = 0) (N : Nat)
    (growth : ∀ i < N, C i ≤ C (i+1)) :
    (expand C N).length = C N ∧ ∀ i ≤ N, count id i (expand C N) = C i := by
  induction N with
  | zero =>
    constructor
    · exact zero.symm
    intro i hi
    have : i = 0 := by omega
    subst i
    exact zero.symm
  | succ n ih =>
    obtain ⟨len,all⟩ := ih (fun j hj => growth j (by omega))
    have step := growth n (by omega)
    constructor
    · rw [expand,List.length_append,List.length_replicate,len]
      omega
    intro i hi
    rw [expand,count_append]
    by_cases le : i ≤ n
    · rw [all i le,none_before,Nat.add_zero]
      intro x hx
      have := (List.mem_replicate.mp hx).2
      simp only [id]
      omega
    have eq : i = n+1 := by omega
    have prior : count id i (expand C n) = C n := by
      have prev := monotone (expand C n) (by omega : n ≤ i)
      rw [all n (by omega)] at prev
      have cap := count_cap id i (expand C n)
      omega
    rw [prior,all_before,List.length_replicate]
    · rw [eq]; omega
    intro x hx
    exact Nat.le_of_eq ((List.mem_replicate.mp hx).2.trans eq.symm)

/-! Actual matching under one shared list of slot distances. -/
theorem shifted (slots : List Nat) (i : Nat) :
    count id (i+1) (slots.map Nat.succ) = count id i slots := by
  induction slots with
  | nil => rfl
  | cons d ds ih => simp [count,ih]

def cumulative (slots : List Nat) (i : Nat) := count id i slots

def totals (times : L → List Nat) (a : L) (i : Nat) := count id i (times a)

variable (src dst : L → List Nat) (N : Nat)

def DataOK := ∀ a ∈ letters, (src a).length = (dst a).length ∧
    (∀ d ∈ src a, 0 < d) ∧ (∀ d ∈ dst a, d ≤ N+1)

def Realizes (slots : List Nat) := cumulative slots 0 = 0 ∧
    ∀ a ∈ letters, Matching id id (src a ++ slots.map Nat.succ) (dst a ++ slots)

theorem realize_iff (data : DataOK letters src dst N) (slots : List Nat) :
    Realizes letters src dst slots ↔
    Valid letters (totals src) (totals dst) N (cumulative slots) := by
  have len (a : L) (ha : a ∈ letters) :
      (src a ++ slots.map Nat.succ).length = (dst a ++ slots).length := by
    simp only [List.length_append,List.length_map,(data a ha).1]
  constructor
  · rintro ⟨zero,all⟩
    refine ⟨zero,fun i _ => ⟨monotone slots (Nat.le_succ i),?_⟩⟩
    intro a ha
    have hit := (matching_iff (len a ha)).mp (all a ha) (i+1)
    rw [count_append,count_append,shifted] at hit
    exact hit
  rintro ⟨zero,valid⟩
  refine ⟨zero,?_⟩
  intro a ha
  apply (matching_iff (len a ha)).mpr
  intro t
  rw [count_append,count_append]
  cases t with
  | zero =>
    have old : count id 0 (src a) = 0 := none_before (data a ha).2.1
    have extra : count id 0 (slots.map Nat.succ) = 0 := by
      apply none_before
      intro d hd
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hd
      exact Nat.succ_pos _
    rw [old,extra]
    exact Nat.zero_le _
  | succ i =>
    rw [shifted]
    by_cases before : i < N
    · exact (valid i before).2 a ha
    have released : count id (i+1) (dst a) = (dst a).length := by
      apply all_before
      intro d hd
      exact Nat.le_trans ((data a ha).2.2 d hd) (by omega)
    rw [released,← (data a ha).1]
    exact Nat.add_le_add (count_cap _ _ _) (monotone slots (Nat.le_succ i))

theorem build {C : Nat → Nat} (data : DataOK letters src dst N)
    (ok : Valid letters (totals src) (totals dst) N C) :
    Realizes letters src dst (expand C N) ∧ (expand C N).length = C N := by
  obtain ⟨size,profile⟩ := expansion ok.1 N (fun i hi => (ok.2 i hi).1)
  refine ⟨(realize_iff letters src dst N data _).mpr ?_,size⟩
  unfold cumulative
  refine ⟨(profile 0 (Nat.zero_le _)).trans ok.1,?_⟩
  intro i hi
  simp only [profile i (by omega),profile (i+1) hi]
  exact ok.2 i hi

/-- Explicit optimum, attained by placing exactly the peak deficit
    at each layer. Competitors may even have slots beyond the horizon. -/
theorem optimum (data : DataOK letters src dst N) :
    let C := cost letters (totals src) (totals dst)
    Realizes letters src dst (expand C N) ∧ (expand C N).length = C N ∧
    ∀ slots, Realizes letters src dst slots → C N ≤ slots.length := by
  intro C
  obtain ⟨built,size⟩ := build letters src dst N data (attainable _ _ _ N)
  refine ⟨built,size,?_⟩
  intro slots matchable
  have ok := (realize_iff letters src dst N data slots).mp matchable
  exact Nat.le_trans (least _ _ _ ok N (Nat.le_refl _)) (count_cap id N slots)

theorem minimum_profile (data : DataOK letters src dst N) (slots : List Nat)
    (ok : Realizes letters src dst slots)
    (tight : slots.length = cost letters (totals src) (totals dst) N) :
    ∀ i ≤ N, cumulative slots i = cost letters (totals src) (totals dst) i := by
  have valid := (realize_iff letters src dst N data slots).mp ok
  apply unique_profile _ _ _ valid
  exact Nat.le_antisymm (Nat.le_trans (count_cap id N slots) (Nat.le_of_eq tight))
    (least _ _ _ valid N (Nat.le_refl _))

end DelayProfile
