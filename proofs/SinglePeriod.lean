/-!
Single three-scan readouts with finite range.

Check after ThreePass.lean. The output group itself need not be finite.
No multiplication closure of the listed readings is required.

For the stronger one-hole theorem, the list is a subgroup of size
N > 2 and the least period is N²−1. Then both the subgroup and a
canonical product of size N² are elementary abelian of the same
prime exponent. This file does not exclude period N² in general
or prove the finite field classification or its converse.
-/

namespace SinglePeriod
open ThreePass ThreePass.Group

variable {A G : Type} [Group G]

def pair (f : Nat → A) (n : Nat) := (f n, f (n+1))

/-- Equality of any two pair states persists in both time directions. -/
def Reversible (f : Nat → A) : Prop :=
  ∀ i j, pair f (i+1) = pair f (j+1) ↔ pair f i = pair f j

theorem pull (a b : G) : a * (inv a * b) = b := by rw [← assoc,rinv,left]

theorem push (a b : G) : inv a * (a * b) = b := by rw [← assoc,linv,left]

theorem invert {a b : G} (h : a * b = 1) : inv a = b := by
  apply cancel_left (z := a)
  rw [rinv,h]

theorem twice (a : G) : inv (inv a) = a := invert (linv a)

theorem flip_mul (a b : G) : inv (a*b) = inv b * inv a := by
  apply invert
  rw [assoc,pull,rinv]

theorem inj_inv {a b : G} (h : inv a = inv b) : a = b := by rw [← twice a,h,twice]

theorem inj_conj (g : G) {a b : G} (h : conjugate g a = conjugate g b) : a = b :=
  cancel_left (cancel_right h)

def F (X Y Z : G) (n : Nat) := power X n * power Y n * power Z n
def R (X a : G) := conjugate X a
def S (Z a : G) := inv Z * a * Z
def defect (X Z : G) := X * inv Z * inv X * Z

def U (Z a b : G) := b * S Z (inv a)
def affine (X Z u : G) := R X u * defect X Z

theorem U_formula (X Y Z : G) (n : Nat) :
    U Z (F X Y Z n) (F X Y Z (n+1)) =
      power X (n+1) * Y * inv (power X n) * Z := by
  unfold U S
  rw [← assoc,← assoc]
  apply congrArg (fun w => w * Z)
  apply cancel_right (z := F X Y Z n)
  rw [assoc _ (inv _) (F X Y Z n),linv,right]
  have moveY : power Y (n+1) = Y * power Y n :=
    commute_power (x := Y) (y := Y) rfl n
  unfold F
  rw [show power Z (n+1) = power Z n * Z from rfl,moveY,assoc _ (power Z n * Z),assoc (power Z n),rinv,right]
  simp only [assoc,push]

theorem U_step (X Y Z : G) (n : Nat) :
    U Z (F X Y Z (n+1)) (F X Y Z (n+2)) =
      affine X Z (U Z (F X Y Z n) (F X Y Z (n+1))) := by
  rw [U_formula,U_formula]
  have first : power X (n+2) = X * power X (n+1) :=
    commute_power (x := X) (y := X) rfl (n+1)
  rw [first,show power X (n+1) = X * power X n from commute_power (x := X) (y := X) rfl n,flip_mul]
  simp only [affine,R,conjugate,defect,assoc,push,pull]

theorem U_solve (Z b c : G) : U Z b c * S Z b = c := by
  simp only [U,S,assoc,pull,push,linv,right]

theorem interchange (X Z a b : G) :
    affine X Z (U Z a b) = R X b * defect X Z * S Z (R X (inv a)) := by
  simp only [affine,R,S,conjugate,U,defect,assoc,pull,push]

def step (X Z : G) (q : G × G) :=
  (q.2, R X q.2 * defect X Z * S Z (R X (inv q.1)) * S Z q.2)

/-- Equation (1), valid for independent X,Y,Z. -/
theorem recurrence (X Y Z : G) (n : Nat) :
    pair (F X Y Z) (n+1) = step X Z (pair (F X Y Z) n) := by
  apply Prod.ext
  · rfl
  change F X Y Z (n+2) = R X (F X Y Z (n+1)) * defect X Z *
    S Z (R X (inv (F X Y Z n))) * S Z (F X Y Z (n+1))
  rw [← interchange,← U_step,U_solve]

theorem step_inj (X Z : G) {p q : G × G} (h : step X Z p = step X Z q) : p = q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,e⟩ := q
  have be : b = e := congrArg Prod.fst h
  subst e
  have diff := cancel_left (cancel_right (congrArg Prod.snd h))
  have eq : a = c := inj_inv (inj_conj X (cancel_left (cancel_right diff)))
  rw [eq]

theorem F_reversible (X Y Z : G) : Reversible (F X Y Z) := by
  intro i j
  rw [recurrence,recurrence]
  exact ⟨step_inj X Z,congrArg _⟩

theorem test_reversible (T : Test G) : Reversible T.eval := by
  let f := F (conjugate T.c₀ T.a) (conjugate (T.c₀*T.c₁) T.b)
    (conjugate (T.c₀*T.c₁*T.c₂) T.d)
  have eq (n : Nat) : T.eval n = f n * T.eval 0 := T.normalize n
  have same (i j : Nat) : T.eval i = T.eval j ↔ f i = f j := by
    rw [eq i,eq j]
    exact ⟨cancel_right, fun h => congrArg (fun w => w * T.eval 0) h⟩
  intro i j
  simpa only [pair, Prod.mk.injEq,same] using
    (show Reversible f from F_reversible _ _ _) i j

def unstep (X Z : G) (q : G × G) :=
  (inv (S X (R Z (inv (R X q.1 * defect X Z) * (q.2 * inv (S Z q.1))))), q.1)

theorem step_unstep (X Z : G) (q : G × G) : step X Z (unstep X Z q) = q := by
  have rs (x y : G) : R x (S x y) = y := by
    simp only [R,S,conjugate,assoc,pull,rinv,right]
  have sr (x y : G) : S x (R x y) = y := by
    simp only [R,S,conjugate,assoc,push,linv,right]
  obtain ⟨b,c⟩ := q
  simp only [step,unstep,twice,rs,sr,pull,assoc c,linv,right]

theorem unstep_step (X Z : G) (q : G × G) : unstep X Z (step X Z q) = q :=
  step_inj X Z (step_unstep X Z _)

theorem normalized (X Y : G) :
    let Z := inv (X*Y)
    F X Y Z 0 = 1 ∧ F X Y Z 1 = 1 ∧ F X Y Z 2 = defect X Z := by
  dsimp only
  have eq := congrArg Prod.snd (recurrence X Y (inv (X*Y)) 0)
  have one : F X Y (inv (X*Y)) 1 = 1 := by simp only [F,power,left,rinv]
  have zero : F X Y (inv (X*Y)) 0 = 1 := by simp only [F,power,left]
  refine ⟨zero,one,?_⟩
  have i : inv (1 : G) = 1 := invert (left 1)
  simpa only [pair,step,zero,one,i,R,S,conjugate,left,right,rinv,linv] using eq

/-! The rest of the counting argument only needs pair reversibility. -/

def Period (f : Nat → A) (p : Nat) := ∀ n, f (n+p) = f n

def Least (f : Nat → A) (p : Nat) :=
  0 < p ∧ Period f p ∧ ∀ q, 0 < q → Period f q → p ≤ q

variable {f : Nat → A} {p i j : Nat}

theorem repeat_iff (h : Reversible f) (i p : Nat) :
    pair f (i+p) = pair f i ↔ Period f p := by
  have base (n : Nat) : pair f (n+p) = pair f n ↔ pair f p = pair f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,h,ih]
  constructor
  · exact fun eq n => congrArg Prod.fst ((base n).mpr ((base i).mp eq))
  intro per
  unfold Period at per
  simp only [pair,Nat.add_right_comm i p 1,per]

theorem period_multiple (h : Period f p) (n : Nat) : Period f (p*n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro k
    rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

theorem period_iff_dvd (best : Least f p) (q : Nat) : Period f q ↔ p ∣ q := by
  constructor
  · induction q using Nat.strongRecOn with
    | ind q ih =>
      intro same
      by_cases z : q = 0
      · rw [z]
        exact Nat.dvd_zero p
      have le := best.2.2 q (by omega) same
      have smaller : Period f (q-p) := by
        intro k
        rw [← best.2.1 (k + (q-p)),Nat.add_assoc,Nat.sub_add_cancel le,same]
      have pos := best.1
      have div := ih (q-p) (by omega) smaller
      simpa only [Nat.sub_add_cancel le] using Nat.dvd_add div (Nat.dvd_refl p)
  rintro ⟨n,rfl⟩
  exact period_multiple best.2.1 n

theorem phase_iff (h : Reversible f) (best : Least f p) (le : i ≤ j) :
    pair f j = pair f i ↔ p ∣ (j-i) := by
  rw [← period_iff_dvd best,← repeat_iff h i,Nat.add_sub_of_le le]

theorem distinct (h : Reversible f) (best : Least f p) (lt : i < j) (top : j < p) :
    pair f j ≠ pair f i := by
  intro same
  have per := (repeat_iff h i (j-i)).mp (by rw [Nat.add_sub_of_le (Nat.le_of_lt lt),same])
  have := best.2.2 _ (by omega) per
  omega

def grid (xs ys : List A) : List (A × A) :=
  match xs with
  | [] => []
  | x::tail => ys.map (Prod.mk x) ++ grid tail ys

theorem grid_size (xs ys : List A) : (grid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    rw [grid,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem in_grid {xs ys : List A} (a b : A) :
    (a,b) ∈ grid xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    simp only [grid,List.mem_append,List.mem_map,Prod.mk.injEq,ih,List.mem_cons]
    constructor
    · rintro (⟨_,mem,rfl,rfl⟩ | ⟨ha,hb⟩)
      · exact ⟨Or.inl rfl,mem⟩
      exact ⟨Or.inr ha,hb⟩
    rintro ⟨rfl | ha,hb⟩
    · exact Or.inl ⟨b,hb,rfl,rfl⟩
    exact Or.inr ⟨ha,hb⟩

/-- Adjacent pairs, most recent first. -/
def block (f : Nat → A) : Nat → List (A × A)
  | 0 => []
  | n+1 => pair f n :: block f n

theorem block_size (f : Nat → A) (n : Nat) : (block f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [block,List.length_cons,ih]

theorem in_block {n : Nat} {q : A × A} :
    q ∈ block f n ↔ ∃ i, i < n ∧ pair f i = q := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨i,lt,eq⟩)
      · exact ⟨n,by omega,rfl⟩
      exact ⟨i,by omega,eq⟩
    rintro ⟨i,lt,rfl⟩
    by_cases eq : i = n
    · exact Or.inl (by rw [eq])
    exact Or.inr ⟨i,by omega,rfl⟩

theorem take_one {a : A} {pool : List A} (mem : a ∈ pool) :
    ∃ rest, pool.Perm (a :: rest) ∧ ∀ b, b ≠ a → b ∈ pool → b ∈ rest := by
  letI : DecidableEq A := Classical.typeDecidableEq _
  exact ⟨pool.erase a,List.perm_cons_erase mem,
    fun _ ne ok => (List.mem_erase_of_ne ne).mpr ok⟩

theorem pack {n : Nat} (pool : List (A × A))
    (mem : ∀ i, i < n → pair f i ∈ pool)
    (unique : ∀ i j, i < j → j < n → pair f j ≠ pair f i) :
    ∃ spare, pool.Perm (block f n ++ spare) := by
  induction n generalizing pool with
  | zero => exact ⟨pool,List.Perm.refl _⟩
  | succ n ih =>
    obtain ⟨pool',cut,other⟩ := take_one (mem n (by omega))
    have rest : ∀ i, i < n → pair f i ∈ pool' :=
      fun i lt => other _ (Ne.symm (unique i n lt (by omega))) (mem i (by omega))
    obtain ⟨spare,eq⟩ := ih _ rest (fun i j lt top => unique i j lt (by omega))
    exact ⟨spare,cut.trans (List.Perm.cons _ eq)⟩

theorem first_period {q : Nat} (pos : 0 < q) (per : Period f q) :
    ∃ p, Least f p ∧ p ≤ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases minimal : ∀ k, 0 < k → Period f k → q ≤ k
    · exact ⟨q,⟨pos,per,minimal⟩,Nat.le_refl _⟩
    apply Classical.byContradiction
    intro impossible
    apply minimal
    intro k kp ok
    by_cases lt : k < q
    · obtain ⟨p,best,le⟩ := ih k lt kp ok
      exact False.elim (impossible ⟨p,best,by omega⟩)
    omega

theorem finite_pairs (h : Reversible f) (pool : List (A × A))
    (listed : ∀ n, pair f n ∈ pool) :
    ∃ p, Least f p ∧ p ≤ pool.length := by
  apply Classical.byContradiction
  intro bad
  have unique : ∀ i j, i < j → j < pool.length + 1 → pair f j ≠ pair f i := by
    intro i j lt top same
    have per := (repeat_iff h i (j-i)).mp (by rw [Nat.add_sub_of_le (Nat.le_of_lt lt),same])
    obtain ⟨p,best,le⟩ := first_period (by omega) per
    exact bad ⟨p,best,by omega⟩
  obtain ⟨spare,eq⟩ := pack pool (fun i _ => listed i) unique
  have count := eq.length_eq
  rw [List.length_append,block_size] at count
  omega

theorem finite_range (h : Reversible f) (xs : List A) (listed : ∀ n, f n ∈ xs) :
    ∃ p, Least f p ∧ p ≤ xs.length * xs.length := by
  rw [← grid_size]
  exact finite_pairs h _ (fun n => (in_grid _ _).mpr ⟨listed n,listed (n+1)⟩)

theorem F_bound (X Y Z : G) (xs : List G) (listed : ∀ n, F X Y Z n ∈ xs) :
    ∃ p, Least (F X Y Z) p ∧ p ≤ xs.length * xs.length :=
  finite_range (F_reversible X Y Z) xs listed

theorem test_bound (T : Test G) (xs : List G) (listed : ∀ n, T.eval n ∈ xs) :
    ∃ p, Least T.eval p ∧ p ≤ xs.length * xs.length :=
  finite_range (test_reversible T) xs listed

theorem contextual_bound {B : Type} (a b d : Scan B G) (c₀ c₁ c₂ c₃ : G)
    (u v w : List B) (xs : List G) :
    let g := fun n => readout a b d c₀ c₁ c₂ c₃ (u ++ copies v n ++ w)
    (∀ n, g n ∈ xs) → ∃ p, Least g p ∧ p ≤ xs.length * xs.length := by
  obtain ⟨T,eq⟩ := contextual a b d c₀ c₁ c₂ c₃ u v w
  dsimp only
  simp only [eq]
  exact test_bound T xs

/-! Every unused pair belongs to a balanced directed multigraph.
    In particular, a single missing pair must be diagonal. -/

def Balanced (edges : List (A × A)) :=
  (edges.map Prod.fst).Perm (edges.map Prod.snd)

theorem constant_count [DecidableEq A] (a x : A) (ys : List A) :
    (ys.map (fun _ => x)).count a = if x == a then ys.length else 0 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.count_cons,ih,List.length_cons]
    split <;> rfl

theorem grid_counts [DecidableEq A] (a : A) (xs ys : List A) :
    ((grid xs ys).map Prod.fst).count a = xs.count a * ys.length ∧
    ((grid xs ys).map Prod.snd).count a = xs.length * ys.count a := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    have fst : (ys.map (Prod.mk x)).map Prod.fst = ys.map (fun _ => x) := by
      rw [List.map_map]
      rfl
    have snd : (ys.map (Prod.mk x)).map Prod.snd = ys := by
      rw [List.map_map]
      exact List.map_id ys
    rw [grid,List.map_append,List.map_append,fst,snd,List.count_append,List.count_append,
      ih.1,ih.2,constant_count,List.count_cons,List.length_cons,Nat.succ_mul]
    split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,
      Nat.add_comm,true_and]

theorem grid_balanced (xs : List A) : Balanced (grid xs xs) := by
  letI : DecidableEq A := Classical.typeDecidableEq _
  apply List.perm_iff_count.mpr
  intro a
  have eq := grid_counts a xs xs
  rw [eq.1,eq.2,Nat.mul_comm]

theorem block_balanced (per : Period f p) : Balanced (block f p) := by
  letI : DecidableEq A := Classical.typeDecidableEq _
  apply List.perm_iff_count.mpr
  intro a
  have counts (n : Nat) :
      ((block f n).map Prod.fst).count a + (if f n == a then 1 else 0) =
      ((block f n).map Prod.snd).count a + (if f 0 == a then 1 else 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [block,pair,List.map_cons,List.count_cons]
      omega
  have eq := counts p
  rw [show f p = f 0 by simpa using per 0] at eq
  omega

theorem balanced_rest {pool used rest : List (A × A)} (h : pool.Perm (used ++ rest))
    (all : Balanced pool) (part : Balanced used) : Balanced rest := by
  letI : DecidableEq A := Classical.typeDecidableEq _
  apply List.perm_iff_count.mpr
  intro a
  have same := (show (pool.map Prod.fst).Perm (pool.map Prod.snd) from all).count_eq a
  rw [(h.map Prod.fst).count_eq,(h.map Prod.snd).count_eq,
    List.map_append,List.map_append,List.count_append,List.count_append] at same
  have := (show (used.map Prod.fst).Perm (used.map Prod.snd) from part).count_eq a
  omega

theorem defect_graph (h : Reversible f) (best : Least f p) (xs : List A)
    (listed : ∀ n, f n ∈ xs) :
    ∃ rest, (grid xs xs).Perm (block f p ++ rest) ∧
      p + rest.length = xs.length * xs.length ∧ Balanced rest := by
  have all (n : Nat) (_ : n < p) : pair f n ∈ grid xs xs :=
    (in_grid _ _).mpr ⟨listed n,listed (n+1)⟩
  obtain ⟨rest,eq⟩ := pack _ all (fun _ _ lt top => distinct h best lt top)
  have len := eq.length_eq.symm
  rw [List.length_append,block_size,grid_size] at len
  exact ⟨rest,eq,len,balanced_rest eq (grid_balanced xs) (block_balanced best.2.1)⟩

theorem complete (h : Reversible f) (best : Least f p) (xs : List A)
    (listed : ∀ n, f n ∈ xs) (full : p = xs.length * xs.length) :
    (grid xs xs).Perm (block f p) := by
  obtain ⟨rest,eq,len,_⟩ := defect_graph h best xs listed
  rw [List.eq_nil_of_length_eq_zero (by omega : rest.length = 0),List.append_nil] at eq
  exact eq

theorem one_missing (h : Reversible f) (best : Least f p) (xs : List A)
    (listed : ∀ n, f n ∈ xs) (top : p+1 = xs.length * xs.length) :
    ∃ a, a ∈ xs ∧ (grid xs xs).Perm ((a,a) :: block f p) := by
  obtain ⟨rest,eq,len,bal⟩ := defect_graph h best xs listed
  obtain ⟨⟨a,b⟩,rfl⟩ := List.length_eq_one.mp (by omega : rest.length = 1)
  have ab : a = b := by
    have same : [a].Perm [b] := bal
    simpa using (same.mem_iff (a := a)).mp (List.mem_cons_self _ _)
  subst b
  have perm := eq.trans List.perm_append_comm
  exact ⟨a,((in_grid a a).mp (perm.mem_iff.mpr (List.mem_cons_self _ _))).1,perm⟩

/-! A direct proof that one missed pair forbids a nontrivial fiber
    of U. No structural assumption about the generated group is needed. -/

theorem disjoint_nodup {xs ys : List A} (hx : xs.Nodup) (hy : ys.Nodup)
    (disjoint : ∀ x, x ∈ xs → x ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.cons_append,List.nodup_cons,List.mem_append]
    exact ⟨fun m => m.elim hx.1 (disjoint _ (List.mem_cons_self _ _)),
      ih hx.2 (fun _ mem => disjoint _ (List.mem_cons_of_mem _ mem))⟩

theorem image_nodup {B : Type} {xs : List A} (hx : xs.Nodup)
    (g : A → B) (inj : ∀ a b, g a = g b → a = b) : (xs.map g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.map_cons,List.nodup_cons,List.mem_map]
    refine ⟨?_,ih hx.2⟩
    rintro ⟨a,mem,eq⟩
    exact hx.1 ((inj a x eq) ▸ mem)

theorem grid_nodup {xs ys : List A} (hx : xs.Nodup) (hy : ys.Nodup) :
    (grid xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [grid]
    refine disjoint_nodup (image_nodup hy _ (fun _ _ eq => congrArg Prod.snd eq)) (ih hx.2) ?_
    intro q inrow
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp inrow
    exact fun h => hx.1 ((in_grid x b).mp h).1

theorem equal_pool {xs ys : List A} (hx : xs.Nodup) (size : xs.length = ys.length)
    (all : ∀ x, x ∈ xs → x ∈ ys) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys = [] := List.eq_nil_of_length_eq_zero size.symm
    rw [eq]
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    obtain ⟨rest,cut,other⟩ := take_one (all x (List.mem_cons_self _ _))
    have len := cut.length_eq
    rw [List.length_cons] at size len
    refine cut.trans (List.Perm.cons x (ih hx.2 (by omega) ?_))
    intro b mem
    exact other b (fun eq => hx.1 (eq ▸ mem)) (all b (List.mem_cons_of_mem _ mem))

theorem permute {xs : List A} (hx : xs.Nodup) (g : A → A)
    (inj : ∀ a b, g a = g b → a = b) (pres : ∀ x, x ∈ xs → g x ∈ xs) :
    xs.Perm (xs.map g) := by
  refine equal_pool (image_nodup hx g inj) (List.length_map ..) ?_
  intro _ mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  exact pres b hb

theorem another {xs : List A} (hx : xs.Nodup) (many : 1 < xs.length) (a : A) :
    ∃ b, b ∈ xs ∧ b ≠ a := by
  match xs with
  | [] => simp at many
  | [_] => simp at many
  | b::c::xs =>
    by_cases same : b = a
    · subst a
      have ne := (List.nodup_cons.mp hx).1
      exact ⟨c,by simp,fun eq => ne (eq ▸ List.mem_cons_self c xs)⟩
    exact ⟨b,List.mem_cons_self _ _,same⟩

structure Closed (H : List G) : Prop where
  unique : H.Nodup
  one : 1 ∈ H
  mul : ∀ {a b}, a ∈ H → b ∈ H → a*b ∈ H
  inverse : ∀ {a}, a ∈ H → inv a ∈ H

variable {H : List G}

def phi (Z : G) (x : G × G) := U Z x.1 x.2

def shift (a b : G) (x : G × G) := (a*x.1,b*x.2)

theorem shift_grid (closed : Closed H) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (grid H H).Perm ((grid H H).map (shift a b)) := by
  apply permute (grid_nodup closed.unique closed.unique)
  · exact fun _ _ eq => Prod.ext (cancel_left (congrArg Prod.fst eq))
      (cancel_left (congrArg Prod.snd eq))
  rintro ⟨x,y⟩ mem
  have xy := (in_grid _ _).mp mem
  exact (in_grid _ _).mpr ⟨closed.mul ha xy.1,closed.mul hb xy.2⟩

theorem shift_phi (Z a b : G) (q : G × G) :
    phi Z (shift a b q) = b * phi Z q * S Z (inv a) := by
  simp only [phi,U,shift,S,flip_mul,assoc,pull]

variable {B : Type}

def mass [DecidableEq B] (g : A → B) (u : B) (xs : List A) : Nat :=
  xs.countP (fun x => decide (g x = u))

theorem mass_perm [DecidableEq B] (g : A → B) (u : B) {xs ys : List A} (eq : xs.Perm ys) :
    mass g u xs = mass g u ys := eq.countP_eq _

theorem mass_cons [DecidableEq B] (g : A → B) (u : B) (x : A) (xs : List A) :
    mass g u (x::xs) = mass g u xs + if g x = u then 1 else 0 := by
  simp only [mass,List.countP_cons,decide_eq_true_eq]

theorem transport [DecidableEq B] (g : A → B) (f : A → A) (u v : B) {xs : List A}
    (perm : xs.Perm (xs.map f)) (exactly : ∀ x, g (f x) = v ↔ g x = u) :
    mass g v xs = mass g u xs := by
  rw [mass_perm g v perm,mass,mass,List.countP_map]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply,decide_eq_true_eq,exactly]

theorem uniform_grid [DecidableEq G] (closed : Closed H) (Z : G) {q r : G × G}
    (hq : q ∈ grid H H) (hr : r ∈ grid H H) :
    mass (phi Z) (phi Z q) (grid H H) = mass (phi Z) (phi Z r) (grid H H) := by
  obtain ⟨a,b⟩ := q
  obtain ⟨c,d⟩ := r
  have ab := (in_grid _ _).mp hq
  have cd := (in_grid _ _).mp hr
  have perm := shift_grid closed (closed.mul ab.1 (closed.inverse cd.1))
    (closed.mul ab.2 (closed.inverse cd.2))
  refine transport _ _ _ _ perm ?_
  intro x
  have eq : (a,b) = shift (a*inv c) (b*inv d) (c,d) := by
    simp only [shift,assoc,linv,right]
  rw [eq,shift_phi,shift_phi]
  exact ⟨fun h => cancel_left (cancel_right h), fun h => by rw [h]⟩

theorem permute_block (per : Period f p) (T : A × A → A × A)
    (move : ∀ n, pair f (n+1) = T (pair f n)) :
    (block f p).Perm ((block f p).map T) := by
  have linear (n : Nat) : pair f n :: block f n = (block f n).map T ++ [pair f 0] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [block,List.map_cons,List.cons_append,move,ih]
  have start : pair f p = pair f 0 := by
    unfold Period at per
    rw [pair,pair,show p+1 = 1+p by omega,per,show f p = f 0 by simpa using per 0]
  have eq := linear p
  rw [start] at eq
  apply List.Perm.cons_inv (a := pair f 0)
  rw [eq]
  exact List.perm_append_comm

theorem uniform_cycle [DecidableEq B] (per : Period f p) (T : A × A → A × A)
    (move : ∀ n, pair f (n+1) = T (pair f n)) (g : A × A → B) (r : B → B)
    (inj : ∀ a b, r a = r b → a = b) (comm : ∀ x, g (T x) = r (g x))
    {x y : A × A} (hx : x ∈ block f p) (hy : y ∈ block f p) :
    mass g (g x) (block f p) = mass g (g y) (block f p) := by
  have perm := permute_block per T move
  have same (n : Nat) : mass g (g (pair f n)) (block f p) =
      mass g (g (pair f 0)) (block f p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [move,comm]
      refine Eq.trans (transport g T _ _ perm ?_) ih
      intro q
      rw [comm]
      exact ⟨inj _ _,congrArg _⟩
  obtain ⟨i,_,rfl⟩ := in_block.mp hx
  obtain ⟨j,_,rfl⟩ := in_block.mp hy
  exact (same i).trans (same j).symm

theorem phi_step (X Z : G) (q : G × G) :
    phi Z (step X Z q) = affine X Z (phi Z q) := by
  unfold phi
  rw [interchange]
  simp only [step,U,S,assoc,pull,push,rinv,right]

theorem affine_inj (X Z : G) (a b : G) (eq : affine X Z a = affine X Z b) : a = b :=
  inj_conj X (cancel_right eq)

theorem mass_one_inj [DecidableEq B] (g : A → B) {xs : List A} {x y : A}
    (one : mass g (g x) xs = 1) (hx : x ∈ xs) (hy : y ∈ xs) (eq : g y = g x) :
    y = x := by
  obtain ⟨rest,cut,other⟩ := take_one hx
  rw [mass_perm _ _ cut,mass_cons,if_pos rfl] at one
  apply Classical.byContradiction
  intro ne
  have pos : 0 < mass g (g x) rest :=
    (List.countP_pos _).mpr ⟨y,other _ ne hy,decide_eq_true eq⟩
  omega

/-- Delete a single item from a collection with equally large fibers.
    If surviving fibers all have the same size, and another fiber exists,
    the deleted item must have been alone in its fiber. -/
theorem deleted [DecidableEq B] (g : A → B) {pool rest : List A} {x : A}
    (cut : pool.Perm (x::rest))
    (before : ∀ {a b}, a ∈ pool → b ∈ pool → mass g (g a) pool = mass g (g b) pool)
    (after : ∀ {a b}, a ∈ rest → b ∈ rest → mass g (g a) rest = mass g (g b) rest)
    (other : ∃ y, y ∈ pool ∧ g y ≠ g x) :
    ∀ a, a ∈ pool → mass g (g a) pool = 1 := by
  obtain ⟨y,hy,diff⟩ := other
  have hx := cut.mem_iff.mpr (List.mem_cons_self _ _)
  have yr : y ∈ rest := (List.mem_cons.mp (cut.mem_iff.mp hy)).resolve_left
    (fun e => diff (congrArg g e))
  have balance := before hx hy
  rw [mass_perm _ _ cut,mass_perm _ (g y) cut,mass_cons,mass_cons,
    if_pos rfl,if_neg (Ne.symm diff)] at balance
  have empty : mass g (g x) rest = 0 := by
    by_cases pos : 0 < mass g (g x) rest
    · obtain ⟨z,hz,ok⟩ := (List.countP_pos _).mp pos
      have eq := after hz yr
      have same : g z = g x := of_decide_eq_true ok
      rw [same] at eq
      omega
    omega
  intro a ha
  rw [before ha hx,mass_perm _ _ cut,mass_cons,empty,if_pos rfl]

variable {X Y Z : G}

/-- At period N²−1, every element b S(a⁻¹) identifies its ordered
    source pair. This works even without Z = (XY)⁻¹. -/
theorem phi_unique (closed : Closed H) (listed : ∀ n, F X Y Z n ∈ H)
    (best : Least (F X Y Z) p) (top : p+1 = H.length * H.length)
    {x y : G × G} (hx : x ∈ grid H H) (hy : y ∈ grid H H) (eq : phi Z x = phi Z y) :
    x = y := by
  letI : DecidableEq G := Classical.typeDecidableEq _
  obtain ⟨a,ha,cut⟩ := one_missing (F_reversible _ _ _) best H listed top
  have many : 1 < H.length := by
    have pos := best.1
    by_cases small : H.length ≤ 1
    · have := Nat.mul_le_mul small small
      omega
    omega
  obtain ⟨b,hb,ne⟩ := another closed.unique many a
  have diff : phi Z (a,b) ≠ phi Z (a,a) := fun e => ne (cancel_right e)
  have masses := deleted (phi Z) cut (uniform_grid closed Z)
    (uniform_cycle best.2.1 (step X Z) (recurrence X Y Z) (phi Z) (affine X Z)
      (affine_inj X Z) (phi_step X Z))
    ⟨(a,b),(in_grid _ _).mpr ⟨ha,hb⟩,diff⟩
  exact mass_one_inj _ (masses _ hy) hy hx eq

theorem trivial_intersection (closed : Closed H) (listed : ∀ n, F X Y Z n ∈ H)
    (best : Least (F X Y Z) p) (top : p+1 = H.length * H.length)
    {a : G} (ha : a ∈ H) (sa : S Z a ∈ H) : a = 1 := by
  have eq : phi Z (a,S Z a) = phi Z (1,1) := by
    have i : inv (1 : G) = 1 := invert (left 1)
    simp only [phi,U,S,i,assoc,pull,push,left,right,linv,rinv]
  exact congrArg Prod.fst (phi_unique closed listed best top
    ((in_grid _ _).mpr ⟨ha,sa⟩) ((in_grid _ _).mpr ⟨closed.one,closed.one⟩) eq)

theorem phi_period (closed : Closed H) (listed : ∀ n, F X Y Z n ∈ H)
    (best : Least (F X Y Z) p) (top : p+1 = H.length * H.length) :
    Least (fun n => phi Z (pair (F X Y Z) n)) p := by
  have per := best.2.1
  unfold Period at per
  refine ⟨best.1,?_,?_⟩
  · intro n
    simp only [pair,Nat.add_right_comm n p 1,per]
  intro q pos repeatU
  apply best.2.2 q pos
  intro n
  exact congrArg Prod.fst (phi_unique closed listed best top
    ((in_grid _ _).mpr ⟨listed (n+q),listed (n+q+1)⟩)
    ((in_grid _ _).mpr ⟨listed n,listed (n+1)⟩) (repeatU n))

/-! Completing the missing entry. Write W(a,b) for the third output
    after a,b. Ratios in a column transfer by conjugating with R(t)
    when the second input b is multiplied by t on the left. -/

def W (X Z a b : G) := (step X Z (a,b)).2

theorem ratio (X Z a c b t : G) :
    W X Z a (t*b) * inv (W X Z c (t*b)) =
    R X t * (W X Z a b * inv (W X Z c b)) * inv (R X t) := by
  have form (u v y : G) : (u*y) * inv (v*y) = u * inv v := by
    rw [flip_mul,assoc,pull]
  have shiftR : R X (t*b) = R X t * R X b := by
    simp only [R,conjugate,assoc,push]
  unfold W step
  dsimp only
  rw [form,form _ _ (S Z b),shiftR]
  simp only [flip_mul,assoc]

theorem shifted_ratio (X Z a c b e : G) :
    W X Z a e * inv (W X Z c e) =
    R X (e*inv b) * (W X Z a b * inv (W X Z c b)) * inv (R X (e*inv b)) := by
  simpa only [assoc e,linv b,right e] using ratio X Z a c b (e*inv b)

theorem W_inj (X Z b : G) (a c : G) (eq : W X Z a b = W X Z c b) : a = c :=
  congrArg Prod.fst (step_inj X Z (p := (a,b)) (q := (c,b)) (Prod.ext rfl eq))

theorem complete_column (closed : Closed H) {m : G} (hm : m ∈ H) (many : 2 < H.length)
    (available : ∀ {a b}, a ∈ H → b ∈ H → (a,b) ≠ (m,m) → W X Z a b ∈ H) :
    W X Z m m ∈ H := by
  obtain ⟨tail,cut,_⟩ := take_one hm
  have len := cut.length_eq
  rw [List.length_cons] at len
  have good := List.nodup_cons.mp (cut.nodup closed.unique)
  have toH {x : G} (h : x ∈ tail) : x ∈ H :=
    cut.mem_iff.mpr (List.mem_cons_of_mem _ h)
  have safe {x : G} (h : x ∈ tail) : x ≠ m := fun eq => good.1 (eq ▸ h)
  obtain ⟨b,bt,_⟩ := another good.2 (by omega) m
  obtain ⟨v,vt,different⟩ := another good.2 (by omega) b
  let t := m * inv v
  let u := t * b
  have hu : u ∈ H := closed.mul (closed.mul hm (closed.inverse (toH vt))) (toH bt)
  have avoid : u ≠ m := by
    intro eq
    have ev : t * v = m := by simp only [t,assoc,linv,right]
    exact different (cancel_left (ev.trans eq.symm))
  have full : H.Perm (H.map (fun a => W X Z a b)) :=
    permute closed.unique _ (W_inj _ _ _)
      (fun _ ha => available ha (toH bt) (fun eq => safe bt (congrArg Prod.snd eq)))
  have find (a : G) (ha : a ∈ H) : ∃ c, c ∈ H ∧ W X Z c b = W X Z a v :=
    List.mem_map.mp (full.mem_iff.mp
      (available ha (toH vt) (fun eq => safe vt (congrArg Prod.snd eq))))
  obtain ⟨r,hr,er⟩ := find m hm
  obtain ⟨s,hs,es⟩ := find b (toH bt)
  have eq : W X Z m m * inv (W X Z b m) = W X Z r u * inv (W X Z s u) := by
    rw [shifted_ratio X Z m b v m,show u = t*b from rfl,ratio,er,es]
  have ok := closed.mul (available hr hu (fun e => avoid (congrArg Prod.snd e)))
      (closed.inverse (available hs hu (fun e => avoid (congrArg Prod.snd e))))
  rw [← eq] at ok
  have also := available (toH bt) hm (fun e => safe bt (congrArg Prod.fst e))
  simpa only [assoc,linv,right] using closed.mul ok also

theorem hole_fixed (closed : Closed H) (many : 2 < H.length)
    (listed : ∀ n, F X Y Z n ∈ H) (best : Least (F X Y Z) p)
    {m : G} (hm : m ∈ H)
    (cut : (grid H H).Perm ((m,m) :: block (F X Y Z) p)) :
    step X Z (m,m) = (m,m) := by
  have perm := permute_block best.2.1 (step X Z) (recurrence X Y Z)
  have available : ∀ {a b}, a ∈ H → b ∈ H → (a,b) ≠ (m,m) → W X Z a b ∈ H := by
    intro a b ha hb ne
    have hit := cut.mem_iff.mp ((in_grid a b).mpr ⟨ha,hb⟩)
    obtain ⟨i,_,eq⟩ := in_block.mp ((List.mem_cons.mp hit).resolve_left ne)
    rw [W,← eq,← recurrence]
    exact listed (i+2)
  have done := complete_column closed hm many available
  have mem : step X Z (m,m) ∈ grid H H := (in_grid m _).mpr ⟨hm,done⟩
  rcases List.mem_cons.mp (cut.mem_iff.mp mem) with eq | hit
  · exact eq
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp (perm.mem_iff.mp hit)
  have ne := (List.nodup_cons.mp (cut.nodup (grid_nodup closed.unique closed.unique))).1
  exact False.elim (ne ((step_inj _ _ eq) ▸ hq))

/-! Shift by the omitted image. The resulting set contains H and is
    stable under left multiplication by H. As R now acts transitively
    off the identity, all of its elements preserve this set on the left. -/

def center (Z m : G) (q : G × G) := phi Z q * inv (phi Z (m,m))
def carrier (H : List G) (Z m : G) := (grid H H).map (center Z m)

theorem center_hole (Z m : G) : center Z m (m,m) = 1 := rinv _

theorem center_step {m : G} (fixed : step X Z (m,m) = (m,m)) (q : G × G) :
    center Z m (step X Z q) = R X (center Z m q) := by
  have hole : phi Z (m,m) = affine X Z (phi Z (m,m)) := by
    rw [← phi_step,fixed]
  unfold center
  conv => lhs; rw [phi_step,hole]
  simp only [affine,R,conjugate,flip_mul,twice,assoc,pull,push]

theorem center_left (Z m h : G) (q : G × G) :
    center Z m (q.1,h*q.2) = h * center Z m q := by
  simp only [center,phi,U,assoc]

theorem left_stable (closed : Closed H) {m h x : G}
    (hh : h ∈ H) (hx : x ∈ carrier H Z m) : h*x ∈ carrier H Z m := by
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := List.mem_map.mp hx
  have ab := (in_grid _ _).mp mem
  exact List.mem_map.mpr ⟨(a,h*b),(in_grid _ _).mpr ⟨ab.1,closed.mul hh ab.2⟩,
    center_left _ _ h (a,b)⟩

theorem contains (closed : Closed H) {m h : G} (hm : m ∈ H) (hh : h ∈ H) :
    h ∈ carrier H Z m := by
  have one : (1 : G) ∈ carrier H Z m :=
    List.mem_map.mpr ⟨(m,m),(in_grid _ _).mpr ⟨hm,hm⟩,center_hole _ _⟩
  simpa only [right] using left_stable closed hh one

def orbit (X h : G) : Nat → G
  | 0 => h
  | n+1 => R X (orbit X h n)

theorem orbit_formula (X h : G) (n : Nat) : orbit X h n = conjugate (power X n) h := by
  induction n with
  | zero =>
    have i : inv (1 : G) = 1 := invert (left 1)
    simp only [orbit,power,conjugate,left,right,i]
  | succ n ih =>
    have alt : power X (n+1) = X * power X n := commute_power (x := X) (y := X) rfl n
    rw [orbit,ih,alt]
    simp only [R,conjugate,flip_mul,assoc]

theorem orbit_shift {m : G} (fixed : step X Z (m,m) = (m,m)) (Y : G) (i n : Nat) :
    orbit X (center Z m (pair (F X Y Z) i)) n = center Z m (pair (F X Y Z) (i+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit,ih,Nat.add_succ,recurrence X Y Z (i+n),center_step fixed]

theorem center_transitive {m : G} (fixed : step X Z (m,m) = (m,m))
    (per : Period (F X Y Z) p)
    (cut : (grid H H).Perm ((m,m) :: block (F X Y Z) p))
    {x y : G} (hx : x ∈ carrier H Z m) (hy : y ∈ carrier H Z m) (nx : x ≠ 1) (ny : y ≠ 1) :
    ∃ n, orbit X x n = y := by
  have hit (z : G) (hz : z ∈ carrier H Z m) (ne : z ≠ 1) :
      ∃ i, i < p ∧ center Z m (pair (F X Y Z) i) = z := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    have yes := List.mem_cons.mp (cut.mem_iff.mp hq)
    have outside : q ≠ (m,m) := fun eq => ne (by rw [eq,center_hole])
    obtain ⟨i,lt,rfl⟩ := in_block.mp (yes.resolve_left outside)
    exact ⟨i,lt,rfl⟩
  obtain ⟨i,lt,rfl⟩ := hit x hx nx
  obtain ⟨j,_,rfl⟩ := hit y hy ny
  refine ⟨(j+p)-i,?_⟩
  rw [orbit_shift fixed,Nat.add_sub_of_le (by omega : i ≤ j+p)]
  unfold Period at per
  simp only [pair,Nat.add_right_comm j p 1,per]

theorem center_perm {m : G} (fixed : step X Z (m,m) = (m,m))
    (per : Period (F X Y Z) p)
    (cut : (grid H H).Perm ((m,m) :: block (F X Y Z) p)) :
    (carrier H Z m).Perm ((carrier H Z m).map (R X)) := by
  have stepPerm : (grid H H).Perm ((grid H H).map (step X Z)) := by
    refine cut.trans (List.Perm.trans ?_ (cut.map _).symm)
    rw [List.map_cons,fixed]
    exact List.Perm.cons _ (permute_block per _ (recurrence _ _ _))
  have eq : center Z m ∘ step X Z = R X ∘ center Z m := funext (center_step fixed)
  unfold carrier
  have same := stepPerm.map (center Z m)
  rw [List.map_map,eq,← List.map_map] at same
  exact same

theorem image_local {xs : List A} (hx : xs.Nodup) (g : A → B)
    (inj : ∀ {a b}, a ∈ xs → b ∈ xs → g a = g b → a = b) : (xs.map g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.map_cons,List.nodup_cons,List.mem_map]
    refine ⟨?_,ih hx.2 (fun ha hb => inj (List.mem_cons_of_mem _ ha)
      (List.mem_cons_of_mem _ hb))⟩
    rintro ⟨a,mem,eq⟩
    have e := inj (List.mem_cons_of_mem _ mem) (List.mem_cons_self _ _) eq
    exact hx.1 (e ▸ mem)

theorem orbit_mul (X a b : G) (n : Nat) :
    orbit X (a*b) n = orbit X a n * orbit X b n := by
  simp only [orbit_formula,conjugate,assoc,push]

theorem orbit_inv (X a : G) (n : Nat) : orbit X (inv a) n = inv (orbit X a n) := by
  simp only [orbit_formula,conjugate,flip_mul,twice,assoc]

theorem orbit_commute (X a : G) (n k : Nat) :
    orbit X (orbit X a n) k = orbit X (orbit X a k) n := by
  have join (i j : Nat) : orbit X (orbit X a i) j = orbit X a (i+j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [orbit,ih,Nat.add_succ,orbit]
  rw [join,join,Nat.add_comm]

def TransitiveOn (X : G) (L : List G) :=
  ∀ {x y}, x ∈ L → y ∈ L → x ≠ 1 → y ≠ 1 → ∃ n, orbit X x n = y

theorem transitive_closure {L : List G} (unique : L.Nodup) (one : 1 ∈ L)
    (perm : L.Perm (L.map (R X))) (trans : TransitiveOn X L)
    {h : G} (hh : h ∈ L) (ne : h ≠ 1) (stable : ∀ x, x ∈ L → h*x ∈ L) : Closed L := by
  have powers (n : Nat) (x : G) (hx : x ∈ L) : orbit X h n * x ∈ L := by
    induction n generalizing x with
    | zero => exact stable x hx
    | succ n ih =>
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
      apply perm.mem_iff.mpr
      refine List.mem_map.mpr ⟨_,ih v hv,?_⟩
      simp only [orbit,R,conjugate,assoc,push]
  have mul {x y : G} (hx : x ∈ L) (hy : y ∈ L) : x*y ∈ L := by
    by_cases unit : x = 1
    · rw [unit,left]
      exact hy
    obtain ⟨n,rfl⟩ := trans hh hx ne unit
    exact powers n y hy
  refine ⟨unique,one,mul,?_⟩
  intro x hx
  have leftPerm := permute unique (fun y => x*y) (fun _ _ eq => cancel_left eq)
      (fun _ hy => mul hx hy)
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp (leftPerm.mem_iff.mp one)
  rw [invert eq]
  exact hv

/-- Inversion commutes with the transitive cyclic action and fixes
    identity. Thus it equals a single power of the action everywhere. -/
theorem inversion_power {L : List G} (closed : Closed L) (trans : TransitiveOn X L)
    {h : G} (hh : h ∈ L) (ne : h ≠ 1) :
    ∃ k, ∀ a, a ∈ L → orbit X a k = inv a := by
  have i : inv (1 : G) = 1 := invert (left 1)
  have ni : inv h ≠ 1 := fun eq => ne (inj_inv (eq.trans i.symm))
  obtain ⟨k,hk⟩ := trans hh (closed.inverse hh) ne ni
  refine ⟨k,?_⟩
  intro a ha
  by_cases unit : a = 1
  · simp only [unit,orbit_formula,conjugate,right,rinv,i]
  obtain ⟨n,rfl⟩ := trans hh ha ne unit
  rw [orbit_commute,hk,orbit_inv]

theorem transitive_abelian {L : List G} (closed : Closed L) (trans : TransitiveOn X L)
    {h : G} (hh : h ∈ L) (ne : h ≠ 1) {a b : G} (ha : a ∈ L) (hb : b ∈ L) :
    a*b = b*a := by
  obtain ⟨k,e⟩ := inversion_power closed trans hh ne
  apply inj_inv
  rw [← e _ (closed.mul ha hb),orbit_mul,e a ha,e b hb,flip_mul]

theorem centered_group (closed : Closed H) (many : 2 < H.length)
    (listed : ∀ n, F X Y Z n ∈ H) (best : Least (F X Y Z) p)
    (top : p + 1 = H.length * H.length) :
    ∃ m, m ∈ H ∧ step X Z (m,m) = (m,m) ∧
      (carrier H Z m).length = H.length * H.length ∧ Closed (carrier H Z m) ∧
      TransitiveOn X (carrier H Z m) ∧
      ∀ a b, a ∈ carrier H Z m → b ∈ carrier H Z m → a*b = b*a := by
  obtain ⟨m,hm,cut⟩ := one_missing (F_reversible _ _ _) best H listed top
  have fixed := hole_fixed closed many listed best hm cut
  have size : (carrier H Z m).length = H.length * H.length := by
    rw [carrier,List.length_map,grid_size]
  have unique : (carrier H Z m).Nodup :=
    image_local (grid_nodup closed.unique closed.unique) _
      (fun ha hb eq => phi_unique closed listed best top ha hb (cancel_right eq))
  have trans : TransitiveOn X (carrier H Z m) := center_transitive fixed best.2.1 cut
  obtain ⟨h,hh,ne⟩ := another closed.unique (by omega) 1
  have member : h ∈ carrier H Z m := contains closed hm hh
  have group := transitive_closure unique (contains closed hm closed.one)
    (center_perm fixed best.2.1 cut) trans member ne (fun _ hx => left_stable closed hh hx)
  exact ⟨m,hm,fixed,size,group,trans,fun _ _ ha hb =>
    transitive_abelian group trans member ne ha hb⟩

def IsPrime (q : Nat) := 1 < q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

def Elementary (L : List G) (q : Nat) :=
  Closed L ∧ IsPrime q ∧ (∀ a b, a ∈ L → b ∈ L → a*b = b*a) ∧
    ∀ a, a ∈ L → a ≠ 1 → ∀ n, power a n = 1 ↔ q ∣ n

theorem power_reversible (a : G) : Reversible (power a) := by
  intro i j
  constructor
  · intro eq
    have h : power a i = power a j := cancel_right (congrArg Prod.fst eq)
    exact Prod.ext h (congrArg Prod.fst eq)
  intro eq
  have h : power a (i+1) = power a (j+1) := congrArg Prod.snd eq
  exact Prod.ext h (congrArg (fun v => v*a) h)

theorem power_closed (closed : Closed H) {a : G} (ha : a ∈ H) (n : Nat) :
    power a n ∈ H := by
  induction n with
  | zero => exact closed.one
  | succ n ih => exact closed.mul ih ha

theorem order_exists (closed : Closed H) {a : G} (ha : a ∈ H) :
    ∃ q, 0 < q ∧ ∀ n, power a n = 1 ↔ q ∣ n := by
  obtain ⟨q,best,_⟩ := finite_range (power_reversible a) H (power_closed closed ha)
  refine ⟨q,best.1,?_⟩
  intro n
  rw [← period_iff_dvd best]
  constructor
  · intro eq k
    rw [power_add,eq,right]
  intro per
  simpa only [Nat.zero_add,show power a 0 = 1 from rfl] using per 0

theorem orbit_order (X a : G) (k n : Nat) :
    power (orbit X a k) n = 1 ↔ power a n = 1 := by
  let c := power X k
  rw [orbit_formula]
  have e : c * power a n = power (conjugate c a) n * c := move _ _ _
  constructor
  · intro eq
    rw [show power (conjugate c a) n = 1 from eq,left] at e
    exact cancel_left (e.trans (right c).symm)
  intro eq
  rw [eq,right] at e
  exact cancel_right (e.symm.trans (left c).symm)

theorem orbit_prime {L : List G} (closed : Closed L) (trans : TransitiveOn X L)
    {h : G} (hh : h ∈ L) (ne : h ≠ 1) : ∃ q, Elementary L q := by
  obtain ⟨q,pos,order⟩ := order_exists closed hh
  have same (a : G) (ha : a ∈ L) (na : a ≠ 1) (n : Nat) :
      power a n = 1 ↔ q ∣ n := by
    obtain ⟨k,rfl⟩ := trans hh ha ne na
    rw [orbit_order,order]
  refine ⟨q,closed,?_,fun _ _ ha hb => transitive_abelian closed trans hh ne ha hb,same⟩
  constructor
  · have no : q ≠ 1 := by
      intro eq
      have id := (order 1).mpr (by rw [eq]; exact Nat.dvd_refl _)
      exact ne (by simpa only [power,left] using id)
    omega
  intro d div
  by_cases one : d = 1
  · exact Or.inl one
  right
  by_cases full : power h d = 1
  · exact Nat.dvd_antisymm div ((order d).mp full)
  obtain ⟨e,eq⟩ := div
  have back : power (power h d) e = 1 := by
    rw [← power_mul,← eq]
    exact (order q).mpr (Nat.dvd_refl _)
  have dpos : 0 < d := by
    by_cases z : d = 0
    · rw [z,Nat.zero_mul] at eq
      omega
    omega
  have epos : 0 < e := by
    by_cases z : e = 0
    · rw [z,Nat.mul_zero] at eq
      omega
    omega
  have le := Nat.le_of_dvd epos ((same _ (power_closed closed hh d) full e).mp back)
  have lt := Nat.mul_lt_mul_of_pos_right (show 1 < d from by omega) epos
  rw [Nat.one_mul] at lt
  omega


def productSet (H : List G) (Z : G) := (grid H H).map (phi Z)

theorem carrier_product (closed : Closed H) {m : G} (hm : m ∈ H)
    (group : Closed (carrier H Z m)) : (carrier H Z m).Perm (productSet H Z) := by
  have mem : center Z m (m*m,m) ∈ carrier H Z m :=
    List.mem_map.mpr ⟨_,(in_grid _ _).mpr ⟨closed.mul hm hm,hm⟩,rfl⟩
  have mul : center Z m (m*m,m) * m = phi Z (m,m) := by
    simp only [center,phi,U,S,flip_mul,twice,assoc,push,pull,linv,rinv,right]
  have hole : phi Z (m,m) ∈ carrier H Z m := mul ▸ group.mul mem (contains closed hm hm)
  have perm := permute group.unique (fun a => a * phi Z (m,m))
    (fun _ _ h => cancel_right h) (fun _ h => group.mul h hole)
  unfold carrier at perm
  rw [List.map_map] at perm
  have eq : (fun a => a * phi Z (m,m)) ∘ center Z m = phi Z := by
    funext q
    simp only [Function.comp_apply,center,assoc,linv,right]
  rw [eq] at perm
  exact perm

/-- The range subgroup itself is elementary abelian at the one-hole
    period. The proof has no assumption on the size of the host group,
    on the relation between the bases or on any ambient normalizer. -/
theorem one_hole_elementary (closed : Closed H) (many : 2 < H.length)
    (listed : ∀ n, F X Y Z n ∈ H) (best : Least (F X Y Z) p)
    (top : p + 1 = H.length * H.length) :
    ∃ q m, Elementary H q ∧ Elementary (carrier H Z m) q ∧
      (carrier H Z m).length = H.length * H.length ∧ TransitiveOn X (carrier H Z m) ∧
      m ∈ H ∧ step X Z (m,m) = (m,m) ∧ (carrier H Z m).Perm (productSet H Z) := by
  obtain ⟨m,hm,fixed,size,grp,trans,abel⟩ := centered_group closed many listed best top
  obtain ⟨h,hh,ne⟩ := another closed.unique (by omega) 1
  have incl {a : G} (ha : a ∈ H) : a ∈ carrier H Z m := contains closed hm ha
  obtain ⟨q,large⟩ := orbit_prime grp trans (incl hh) ne
  exact ⟨q,m,⟨closed,large.2.1,fun _ _ ha hb => abel _ _ (incl ha) (incl hb),
    fun _ ha => large.2.2.2 _ (incl ha)⟩,large,size,trans,hm,fixed,carrier_product closed hm grp⟩
/-- Right-translation of a readout by a fixed constant preserves the
    least period and allows the same test for intervening constants. -/
theorem right_translate {f g : Nat → G} {c : G} (eq : ∀ n, f n = g n * c)
    (best : Least f p) : Least g p := by
  have same (q : Nat) : Period f q ↔ Period g q := by
    constructor
    · intro h n
      have e := h n
      rw [eq,eq n] at e
      exact cancel_right e
    intro h n
    rw [eq,eq n,h]
  exact ⟨best.1,(same p).mp best.2.1,fun q pos h => best.2.2 q pos ((same q).mpr h)⟩

theorem test_elementary (T : Test G) (closed : Closed H) (many : 2 < H.length)
    (listed : ∀ n, T.eval n ∈ H) (best : Least T.eval p)
    (top : p + 1 = H.length * H.length) : ∃ q, Elementary H q := by
  let X := conjugate T.c₀ T.a
  let Y := conjugate (T.c₀*T.c₁) T.b
  let Z := conjugate (T.c₀*T.c₁*T.c₂) T.d
  have eq (n : Nat) : T.eval n = F X Y Z n * T.eval 0 := T.normalize n
  have pure (n : Nat) : F X Y Z n ∈ H := by
    have mem := closed.mul (listed n) (closed.inverse (listed 0))
    rw [eq n,assoc,rinv,right] at mem
    exact mem
  obtain ⟨q,_,proof,_⟩ :=
    one_hole_elementary closed many pure (right_translate eq best) top
  exact ⟨q,proof⟩

theorem contextual_elementary {B : Type} (a b d : Scan B G) (c₀ c₁ c₂ c₃ : G)
    (u v w : List B) (closed : Closed H) (many : 2 < H.length) :
    let g := fun n => readout a b d c₀ c₁ c₂ c₃ (u ++ copies v n ++ w)
    (∀ n, g n ∈ H) → Least g p → p+1 = H.length * H.length → ∃ q, Elementary H q := by
  obtain ⟨T,eq⟩ := contextual a b d c₀ c₁ c₂ c₃ u v w
  dsimp only
  simp only [eq]
  exact test_elementary T closed many

end SinglePeriod
