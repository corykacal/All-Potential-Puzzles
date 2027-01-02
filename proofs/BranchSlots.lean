/-!
Worst-case multiplicities for the capacity model of research/boards/branch_slots.md.
Indices below n are readings, indices below k are commands. The numerical
width sequence is positive and sorted. Transfers to out-of-range indices
are ignored, so in the upper bounds even partial tables are allowed.
-/
namespace BranchSlots

local instance : BEq Nat := instBEqOfDecidableEq

abbrev Vec := Nat → Nat
abbrev Table := Nat → Nat → Option Nat

def sum : List Nat → Vec → Nat
  | [],_ => 0
  | x :: xs,f => f x + sum xs f

variable {xs ys : List Nat} {f g : Vec} {a b n k i j S D : Nat}

theorem sum_add (xs : List Nat) (f g : Vec) :
    sum xs (fun x => f x + g x) = sum xs f + sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sum,ih]; omega

theorem sum_scale (xs : List Nat) (f : Vec) (b : Nat) :
    sum xs (fun x => f x * b) = sum xs f * b := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp only [sum,ih,Nat.add_mul]

theorem sum_const (xs : List Nat) (b : Nat) :
    sum xs (fun _ => b) = xs.length*b := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp only [sum,ih,List.length_cons,Nat.succ_mul]; omega

theorem sum_le (h : ∀ x ∈ xs, f x ≤ g x) : sum xs f ≤ sum xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sum_eq (h : ∀ x ∈ xs, f x = g x) : sum xs f = sum xs g :=
  Nat.le_antisymm (sum_le fun x hx => Nat.le_of_eq (h x hx)) (sum_le fun x hx => Nat.le_of_eq (h x hx).symm)

theorem sum_perm (p : xs.Perm ys) (f : Vec) : sum xs f = sum ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sum,ih]
  | swap => simp only [sum]; omega
  | trans _ _ h k => exact h.trans k

theorem sum_erase (h : i ∈ xs) (f : Vec) :
    sum xs f = f i + sum (xs.erase i) f :=
  by simpa only [sum] using sum_perm (List.perm_cons_erase h) f

theorem sum_swap (xs ys : List Nat) (v : Nat → Nat → Nat) :
    sum ys (fun y => sum xs (fun x => v x y)) =
      sum xs (fun x => sum ys (v x)) := by
  induction xs with
  | nil => simp [sum,sum_const]
  | cons x xs ih => simp only [sum,sum_add,ih]

theorem sum_append (xs ys : List Nat) (f : Vec) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [List.cons_append,sum,sum,ih,Nat.add_assoc]

def total (n : Nat) (f : Vec) := sum (List.range n) f

theorem total_succ (n : Nat) (f : Vec) : total (n+1) f = total n f + f n := by
  simp only [total,List.range_succ,sum_append,sum,Nat.add_zero]

theorem total_shift (n : Nat) (f : Vec) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => rw [total_succ]; simp [total,sum]
  | succ n ih => rw [total_succ,ih,total_succ n]; omega

theorem total_const (n b : Nat) : total n (fun _ => b) = n*b := by
  simp only [total,sum_const,List.length_range]

theorem total_le (h : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g :=
  sum_le fun i hi => h i (List.mem_range.mp hi)

theorem total_eq (h : ∀ i, i < n → f i = g i) : total n f = total n g :=
  sum_eq fun i hi => h i (List.mem_range.mp hi)

theorem eq_of_total (h : ∀ i, i < n → f i ≤ g i) (eq : total n f = total n g) :
    ∀ i, i < n → f i = g i := by
  intro i hi
  have mem := List.mem_range.mpr hi
  unfold total at eq
  rw [sum_erase mem f,sum_erase mem g] at eq
  have tail : sum ((List.range n).erase i) f ≤ sum ((List.range n).erase i) g :=
    sum_le fun j hj => h j (List.mem_range.mp (List.mem_of_mem_erase hj))
  have := h i hi
  omega

structure Widths where
  get : Vec
  pos : ∀ i, 0 < get i
  sorted : ∀ i j, i ≤ j → get i ≤ get j

def cost (b S : Nat) := (S-1)/b

theorem cost_mul (b S : Nat) : cost b S * b ≤ S-1 := Nat.div_mul_le_self _ _

theorem cost_mono (bp : 0 < b) (h : i ≤ j) : cost b i ≤ cost b j :=
  (Nat.le_div_iff_mul_le bp).mpr (Nat.le_trans (cost_mul b i) (Nat.sub_le_sub_right h 1))

theorem cost_anti (ap : 0 < a) (h : a ≤ b) : cost b S ≤ cost a S :=
  (Nat.le_div_iff_mul_le ap).mpr
    (Nat.le_trans (Nat.mul_le_mul_left _ h) (cost_mul b S))

theorem ceiling (bp : 0 < b) (ip : 0 < i) :
    1 + cost b S ≤ i ↔ S ≤ i*b := by
  have h := Nat.div_lt_iff_lt_mul (x := S-1) (y := i) bp
  have := Nat.mul_pos ip bp
  unfold cost
  omega

def load (T : Table) (n : Nat) (m : Vec) (a w : Nat) :=
  total n (fun v => if T a v = some w then m v else 0)

theorem disjoint (T : Table) (n : Nat) (m : Vec) (a : Nat) (nd : ys.Nodup) :
    sum ys (load T n m a) ≤ total n m := by
  unfold load total
  rw [sum_swap _ _ (fun v w => if T a v = some w then m v else 0)]
  apply sum_le
  intro v _
  induction ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨out,dup⟩ := List.nodup_cons.mp nd
    rw [sum]
    by_cases hit : T a v = some x
    · have z : sum xs (fun w => if T a v = some w then m v else 0) =
          sum xs (fun _ => 0) := by
        apply sum_eq
        intro w hw
        exact if_neg (fun e => out ((Option.some.inj (hit.symm.trans e)).symm ▸ hw))
      simp only [if_pos hit,z,sum_const,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
    rw [if_neg hit,Nat.zero_add]
    exact ih dup

theorem rounded_sum (xs : List Nat) (f : Vec) (b : Nat) :
    sum xs (fun i => cost b (f i)) * b ≤ sum xs f - 1 := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    rw [sum,sum,Nat.add_mul]
    have := cost_mul b (f x)
    omega

theorem one_command (T : Table) (n : Nat) (m : Vec) (a : Nat) (bp : 0 < b)
    (nd : ys.Nodup) :
    sum ys (fun w => cost b (load T n m a w)) ≤ cost b (total n m) :=
  (Nat.le_div_iff_mul_le bp).mpr (Nat.le_trans (rounded_sum _ _ _)
    (Nat.sub_le_sub_right (disjoint T n m a nd) 1))

variable (B : Widths) (T : Table)

def quota (a k l S : Nat) :=
  total (min k l) (fun i => cost (B.get (a+i)) S)

theorem quota_succ (a k l S : Nat) :
    quota B a (k+1) (l+1) S = cost (B.get a) S + quota B (a+1) k l S := by
  unfold quota
  rw [show min (k+1) (l+1) = min k l + 1 by omega,total_shift,Nat.add_zero]
  congr 1
  apply total_eq
  intro i _
  rw [show a+(i+1) = a+1+i by omega]

theorem total_longer (f : Vec) (h : i ≤ j) : total i f ≤ total j f := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total_succ]; omega

theorem quota_tail (a k l S : Nat) :
    quota B (a+1) k l S ≤ quota B a (k+1) l S := by
  refine Nat.le_trans ?_ (total_longer _ (show min k l ≤ min (k+1) l by omega))
  exact total_le (fun i _ => cost_anti (B.pos _) (B.sorted _ _ (by omega)))

theorem quota_mono (a k l : Nat) (h : i ≤ j) : quota B a k l i ≤ quota B a k l j :=
  total_le fun _ _ => cost_mono (B.pos _) h

def inc (n : Nat) (m : Vec) (a : Nat) : Nat → Vec
  | 0 => fun _ => 0
  | k+1 => fun w => max (cost (B.get a) (load T n m a w)) (inc n m (a+1) k w)

def step (n k : Nat) (m : Vec) : Vec := fun w => 1 + inc B T n m 0 k w

def bound (k l S : Nat) := l + quota B 0 k l S

/-- A command that improves at least one selected output pays for that
    output and all its other contributions, removing one index from the
    tail bound. Otherwise it can be skipped. -/
theorem inc_bound (n : Nat) (m : Vec) (a k : Nat) (nd : ys.Nodup) :
    sum ys (inc B T n m a k) ≤ quota B a k ys.length (total n m) := by
  induction k generalizing a ys with
  | zero =>
    have eq : inc B T n m a 0 = fun _ => 0 := rfl
    rw [eq,sum_const,Nat.mul_zero]
    exact Nat.zero_le _
  | succ k ih =>
    let first := fun w => cost (B.get a) (load T n m a w)
    let rest := inc B T n m (a+1) k
    by_cases someWin : ∃ x ∈ ys, rest x < first x
    · obtain ⟨x,hx,win⟩ := someWin
      have onRest : sum (ys.erase x) (inc B T n m a (k+1)) ≤
          sum (ys.erase x) first + sum (ys.erase x) rest := by
        rw [← sum_add]
        apply sum_le
        intro w _
        change max (first w) (rest w) ≤ first w + rest w
        omega
      have part : sum ys (inc B T n m a (k+1)) ≤ sum ys first + sum (ys.erase x) rest := by
        rw [sum_erase hx,sum_erase hx first]
        have eq : inc B T n m a (k+1) x = first x := Nat.max_eq_left (Nat.le_of_lt win)
        rw [eq]
        omega
      have len : ys.length = (ys.erase x).length+1 :=
        (List.perm_cons_erase hx).length_eq
      rw [len,quota_succ]
      exact Nat.le_trans part (Nat.add_le_add
        (one_command T n m a (B.pos a) nd) (ih (a+1) (nd.erase x)))
    refine Nat.le_trans ?_ (quota_tail B a k ys.length (total n m))
    refine Nat.le_trans ?_ (ih (a+1) nd)
    apply sum_le
    intro w hw
    change max (first w) (rest w) ≤ rest w
    have := Nat.le_of_not_gt (fun lt => someWin ⟨w,hw,lt⟩)
    omega

theorem top_bound (n k : Nat) (m : Vec) (nd : ys.Nodup) :
    sum ys (step B T n k m) ≤ bound B k ys.length (total n m) := by
  unfold step bound
  rw [sum_add,sum_const,Nat.mul_one]
  exact Nat.add_le_add_left (inc_bound B T n m 0 k nd) _

theorem total_bound (n k : Nat) (m : Vec) :
    total n (step B T n k m) ≤ bound B k n (total n m) := by
  simpa only [List.length_range] using top_bound B T n k m (List.nodup_range n)

/-! The capacity inequalities and their monotone iteration. -/

def Feasible (n k : Nat) (m : Vec) :=
  ∀ w, w < n → 0 < m w ∧ ∀ a, a < k → load T n m a w ≤ m w * B.get a

theorem inc_le_iff (n : Nat) (m : Vec) (a k w t : Nat) (pos : 0 < t) :
    1 + inc B T n m a k w ≤ t ↔
      ∀ i, a ≤ i → i < a+k → load T n m i w ≤ t * B.get i := by
  induction k generalizing a with
  | zero =>
    simp only [inc]
    constructor
    · intro _ i lo hi; omega
    · intro _; omega
  | succ k ih =>
    simp only [inc]
    have head := ceiling (S := load T n m a w) (B.pos a) pos
    have tail := ih (a+1)
    constructor
    · intro h i lo hi
      by_cases eq : i = a
      · subst i; exact head.mp (by omega)
      exact tail.mp (by omega) i (by omega) (by omega)
    intro h
    have := head.mpr (h a (by omega) (by omega))
    have := tail.mpr (fun i lo hi => h i (by omega) (by omega))
    omega

theorem feasible_iff (n k : Nat) (m : Vec) :
    Feasible B T n k m ↔ ∀ w, w < n → step B T n k m w ≤ m w := by
  constructor
  · intro h w hw
    obtain ⟨pos,cap⟩ := h w hw
    exact (inc_le_iff B T n m 0 k w (m w) pos).mpr (fun i _ hi => cap i (by omega))
  intro h w hw
  have s := h w hw
  unfold step at s
  have pos : 0 < m w := by omega
  exact ⟨pos,fun i hi => (inc_le_iff B T n m 0 k w (m w) pos).mp s i
    (Nat.zero_le _) (by omega)⟩

theorem load_mono (a w : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    load T n f a w ≤ load T n g a w := by
  apply total_le
  intro i hi
  split
  · exact h i hi
  exact Nat.le_refl _

theorem inc_mono (a k w : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    inc B T n f a k w ≤ inc B T n g a k w := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [inc]
    have := cost_mono (B.pos a) (load_mono T a w h)
    have := ih (a+1)
    omega

theorem step_mono (k w : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    step B T n k f w ≤ step B T n k g w :=
  Nat.add_le_add_left (inc_mono B T 0 k w h) _

def iterate (n k : Nat) : Nat → Vec
  | 0 => fun _ => 1
  | j+1 => step B T n k (iterate n k j)

theorem increasing (n k j : Nat) :
    ∀ w, w < n → iterate B T n k j w ≤ iterate B T n k (j+1) w := by
  induction j with
  | zero => intro w _; exact Nat.le_add_right _ _
  | succ j ih => exact fun w _ => step_mono B T k w ih

theorem below (ok : Feasible B T n k f) (j : Nat) :
    ∀ w, w < n → iterate B T n k j w ≤ f w := by
  induction j with
  | zero => exact fun w hw => (ok w hw).1
  | succ j ih =>
    exact fun w hw => Nat.le_trans (step_mono B T k w ih) ((feasible_iff B T n k f).mp ok w hw)

def Least (n k : Nat) (m : Vec) :=
  Feasible B T n k m ∧ ∀ f, Feasible B T n k f → ∀ i, i < n → m i ≤ f i

theorem stabilizes (n k S : Nat) (bounded : ∀ j, total n (iterate B T n k j) ≤ S) :
    ∃ j, Least B T n k (iterate B T n k j) := by
  have equal : ∃ j, total n (iterate B T n k j) = total n (iterate B T n k (j+1)) := by
    apply Classical.byContradiction
    intro no
    have growth (j : Nat) : j ≤ total n (iterate B T n k j) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have inc := total_le (increasing B T n k j)
        have ne : total n (iterate B T n k j) ≠ total n (iterate B T n k (j+1)) :=
          fun eq => no ⟨j,eq⟩
        omega
    have := growth (S+1)
    have := bounded (S+1)
    omega
  obtain ⟨j,eq⟩ := equal
  refine ⟨j,(feasible_iff B T n k _).mpr ?_,fun f hf => below B T hf j⟩
  exact fun w hw => Nat.le_of_eq (eq_of_total (increasing B T n k j) eq w hw).symm

theorem least_iff (n k : Nat) :
    (∃ m, Feasible B T n k m) ↔ ∃ j, Least B T n k (iterate B T n k j) := by
  constructor
  · rintro ⟨m,ok⟩
    exact stabilizes B T n k (total n m) (fun j => total_le (below B T ok j))
  rintro ⟨j,ok⟩
  exact ⟨_,ok.1⟩

/-! Constant commands attain all top sums simultaneously. -/

def reset (n : Nat) : Table := fun a _ => some (if a < n then a else 0)

theorem reset_load (m : Vec) (hi : i < n) :
    load (reset n) n m i i = total n m := by simp [load,reset,hi]

theorem inc_ge (n : Nat) (m : Vec) (w : Nat) (lo : a ≤ i) (hi : i < a+k) :
    cost (B.get i) (load T n m i w) ≤ inc B T n m a k w := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [inc]
    by_cases eq : i = a
    · subst i; omega
    have := ih (a := a+1) (by omega) (by omega)
    omega

theorem reset_exact (n k l : Nat) (m : Vec) (hl : l ≤ n) :
    total l (step B (reset n) n k m) = bound B k l (total n m) := by
  apply Nat.le_antisymm
  · simpa only [List.length_range] using
      top_bound B (reset n) n k m (List.nodup_range l)
  unfold step bound total
  rw [sum_add,sum_const,List.length_range,Nat.mul_one]
  apply Nat.add_le_add_left
  refine Nat.le_trans ?_ (total_longer _ (show min k l ≤ l by omega))
  unfold quota
  apply total_le
  intro i hi
  change cost (B.get (0+i)) (total n m) ≤ _
  rw [Nat.zero_add,← reset_load m (show i < n by omega)]
  exact inc_ge B (reset n) n m i (Nat.zero_le i) (by omega)

theorem majorizes (n k j : Nat) (nd : ys.Nodup) (size : ys.length ≤ n) :
    sum ys (iterate B T n k j) ≤ total ys.length (iterate B (reset n) n k j) := by
  induction j generalizing ys with
  | zero => simp only [iterate,sum_const,total_const,Nat.le_refl]
  | succ j ih =>
    have h := ih (List.nodup_range n) (by simp)
    rw [List.length_range] at h
    simp only [iterate,reset_exact B n k _ _ size]
    exact Nat.le_trans (top_bound B T n k _ nd)
      (Nat.add_le_add_left (quota_mono B 0 k ys.length h) _)

theorem majorizes_least (ok : Feasible B (reset n) n k f) :
    ∃ m, Least B T n k m ∧ ∀ ys : List Nat, ys.Nodup → ys.length ≤ n →
      (∀ w ∈ ys, w < n) → sum ys m ≤ total ys.length f := by
  have top (j : Nat) (xs : List Nat) (nd : xs.Nodup) (size : xs.length ≤ n) :
      sum xs (iterate B T n k j) ≤ total xs.length f :=
    Nat.le_trans (majorizes B T n k j nd size)
      (total_le (fun i hi => below B (reset n) ok j i (Nat.lt_of_lt_of_le hi size)))
  have all (j : Nat) : total n (iterate B T n k j) ≤ total n f := by
    simpa only [List.length_range] using top j (List.range n) (List.nodup_range n) (by simp)
  obtain ⟨j,h⟩ := stabilizes B T n k _ all
  exact ⟨_,h,fun xs nd size _ => top j xs nd size⟩

/-- A scalar upper bound and a feasible reset vector describe
    the same family of budgets. -/
def Fits (k n S : Nat) := bound B k n S ≤ S

theorem fit_of_reset (ok : Feasible B (reset n) n k f) : Fits B k n (total n f) := by
  unfold Fits
  rw [← reset_exact B n k n f (Nat.le_refl _)]
  exact total_le ((feasible_iff B _ _ _ _).mp ok)

theorem fit_suffices (h : Fits B k n S) :
    ∃ m, Least B T n k m ∧ total n m ≤ S := by
  have all (j : Nat) : total n (iterate B T n k j) ≤ S := by
    induction j with
    | zero =>
      rw [iterate,total_const,Nat.mul_one]
      exact Nat.le_trans (Nat.le_add_right _ _) h
    | succ j ih =>
      exact Nat.le_trans (total_bound B T n k (iterate B T n k j))
        (Nat.le_trans (Nat.add_le_add_left (quota_mono B 0 k n ih) _) h)
  obtain ⟨j,ok⟩ := stabilizes B T n k S all
  exact ⟨_,ok,all j⟩

def Valid (T : Table) (n k : Nat) := ∀ a, a < k → ∀ v, v < n →
  ∀ w, T a v = some w → w < n

theorem valid_reset (n k : Nat) : Valid (reset n) n k := by
  intro a _ v hv w eq
  have := Option.some.inj eq
  split at this <;> omega

def Budget (n k D : Nat) :=
  ∀ T : Table, Valid T n k → ∃ m, Feasible B T n k m ∧ total n m ≤ D

theorem budget_iff (n k D : Nat) :
    Budget B n k D ↔ ∃ S, S ≤ D ∧ Fits B k n S := by
  constructor
  · intro h
    obtain ⟨_,ok,le⟩ := h _ (valid_reset n k)
    exact ⟨_,le,fit_of_reset B ok⟩
  rintro ⟨S,le,fit⟩ T _
  obtain ⟨_,ok,lim⟩ := fit_suffices B T fit
  exact ⟨_,ok.1,Nat.le_trans lim le⟩

def Universal (n k : Nat) := ∀ T : Table, Valid T n k → ∃ m, Feasible B T n k m

theorem universal_iff (n k : Nat) :
    Universal B n k ↔ ∃ S, Fits B k n S := by
  constructor
  · intro h
    obtain ⟨_,ok⟩ := h _ (valid_reset n k)
    exact ⟨_,fit_of_reset B ok⟩
  rintro ⟨S,fit⟩ T _
  obtain ⟨_,ok,_⟩ := fit_suffices B T fit
  exact ⟨_,ok.1⟩

/-! Sum of reciprocals, written over any positive common denominator.
    Only the first min k n commands enter. -/

def Common (r D : Nat) := 0 < D ∧ ∀ i, i < r → B.get i ∣ D

def slope (r D : Nat) := total r (fun i => D / B.get i)

theorem common_exists (r : Nat) : ∃ D, Common B r D := by
  induction r with
  | zero => exact ⟨1,by decide,by intro i hi; omega⟩
  | succ r ih =>
    obtain ⟨d,pos,div⟩ := ih
    refine ⟨d*B.get r,Nat.mul_pos pos (B.pos r),?_⟩
    intro i hi
    by_cases eq : i = r
    · subst i; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (div i (by omega)) (Nat.dvd_mul_right _ _)

theorem quota_zero (k n S : Nat) :
    quota B 0 k n S = total (min k n) (fun i => cost (B.get i) S) := by
  simp only [quota,Nat.zero_add]

theorem scaled_cost (bp : 0 < b) (div : b ∣ D) (S : Nat) :
    (D/b)*S ≤ D + cost b S * D := by
  have hi : S ≤ (1+cost b S)*b := (ceiling bp (by omega)).mp (Nat.le_refl _)
  have h := Nat.mul_le_mul_left (D/b) hi
  rw [Nat.mul_left_comm, Nat.div_mul_cancel div,Nat.add_mul,Nat.one_mul] at h
  exact h

theorem scaled_bound (cd : Common B (min k n) D) (S : Nat) :
    slope B (min k n) D * S + n*D ≤ (min k n)*D + bound B k n S * D := by
  have h : total (min k n) (fun i => (D / B.get i)*S) ≤
      total (min k n) (fun i => D + cost (B.get i) S * D) :=
    total_le fun i hi => scaled_cost (B.pos i) (cd.2 i hi) S
  unfold bound slope
  rw [quota_zero,Nat.add_mul]
  unfold total at *
  rw [sum_scale,sum_add,sum_const,List.length_range,sum_scale] at h
  omega

theorem cancel_mul {u v d : Nat} (h : u*d ≤ v*d) (pos : 0 < d) : u ≤ v := by
  rw [Nat.mul_comm u,Nat.mul_comm v] at h
  exact Nat.le_of_mul_le_mul_left h pos

theorem slope_necessary (hn : 0 < n) (cd : Common B (min k n) D) (fit : Fits B k n S) :
    slope B (min k n) D < D ∨ (slope B (min k n) D = D ∧ min k n = n) := by
  have scaled := scaled_bound B cd S
  have maxS : bound B k n S * D ≤ S*D := Nat.mul_le_mul_right D fit
  have sorted : min k n * D ≤ n*D := Nat.mul_le_mul_right D (by omega)
  have pos : 0 < S := Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_add_right _ _) fit)
  have le : slope B (min k n) D ≤ D := by
    apply cancel_mul _ pos
    rw [Nat.mul_comm D S]
    omega
  by_cases eq : slope B (min k n) D = D
  · refine .inr ⟨eq,?_⟩
    rw [eq,Nat.mul_comm D S] at scaled
    have := cancel_mul (show n*D ≤ min k n * D by omega) cd.1
    omega
  exact .inl (by omega)

theorem exact_cost (bp : 0 < b) (sp : 0 < S) (div : b ∣ S) :
    1 + cost b S = S/b := by
  have eq := Nat.div_mul_cancel div
  have pos : 0 < S/b := by
    by_cases z : S/b = 0
    · rw [z,Nat.zero_mul] at eq; omega
    exact Nat.pos_of_ne_zero z
  apply Nat.le_antisymm
  · exact (ceiling bp pos).mpr (Nat.le_of_eq eq.symm)
  have hi : S ≤ (1+cost b S)*b := (ceiling bp (by omega)).mp (Nat.le_refl _)
  exact cancel_mul (Nat.le_trans (Nat.le_of_eq eq) hi) bp

theorem divisible_bound (cd : Common B (min k n) S) :
    bound B k n S + min k n = n + slope B (min k n) S := by
  have eq : total (min k n) (fun i => 1 + cost (B.get i) S) = slope B (min k n) S :=
    total_eq fun i hi => exact_cost (B.pos i) cd.1 (cd.2 i hi)
  unfold bound
  rw [quota_zero]
  unfold total at *
  rw [sum_add,sum_const,List.length_range,Nat.mul_one] at eq
  omega

theorem slope_sufficient (cd : Common B (min k n) D)
    (h : slope B (min k n) D < D ∨ (slope B (min k n) D = D ∧ min k n = n)) :
    ∃ S, Fits B k n S := by
  rcases h with lt | ⟨eq,all⟩
  · refine ⟨n*D,?_⟩
    have lim : quota B 0 k n (n*D) ≤ slope B (min k n) D * n := by
      rw [quota_zero]
      unfold slope total
      rw [← sum_scale]
      apply sum_le
      intro i hi
      have div := cd.2 i (List.mem_range.mp hi)
      apply cancel_mul _ (B.pos i)
      rw [Nat.mul_right_comm (D/B.get i),Nat.div_mul_cancel div,Nat.mul_comm D]
      exact Nat.le_trans (cost_mul _ _) (Nat.sub_le _ _)
    have gap := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul,Nat.mul_comm D n] at gap
    unfold Fits bound
    omega
  refine ⟨D,?_⟩
  have := divisible_bound B cd
  unfold Fits
  omega

theorem width_criterion (hn : 0 < n) (cd : Common B (min k n) D) :
    Universal B n k ↔
      slope B (min k n) D < D ∨ (slope B (min k n) D = D ∧ min k n = n) := by
  rw [universal_iff]
  exact ⟨fun ⟨_,fit⟩ => slope_necessary B hn cd fit,slope_sufficient B cd⟩

theorem boundary_divides (hn : 0 < n) (cd : Common B (min k n) D)
    (eq : slope B (min k n) D = D) (all : min k n = n) (fit : Fits B k n S) :
    Common B (min k n) S := by
  have sp : 0 < S := Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_add_right _ _) fit)
  have tight : total (min k n) (fun i => (D/B.get i)*S) =
      total (min k n) (fun i => D + cost (B.get i) S * D) := by
    have le := scaled_bound B cd S
    have hi := Nat.mul_le_mul_right D (show bound B k n S ≤ S from fit)
    rw [eq,Nat.mul_comm D S] at le
    unfold bound at *
    rw [quota_zero,Nat.add_mul] at le hi
    unfold slope total at *
    rw [sum_scale,sum_add,sum_const,List.length_range,sum_scale]
    rw [eq,Nat.mul_comm D S]
    have := congrArg (fun x => x*D) all
    dsimp only at this
    omega
  refine ⟨sp,?_⟩
  intro i hi
  have row := eq_of_total
    (fun i h => scaled_cost (B.pos i) (cd.2 i h) S) tight i hi
  have div := cd.2 i hi
  have pos : 0 < D/B.get i := by
    apply Nat.pos_of_ne_zero
    intro z
    have h := Nat.div_mul_cancel div
    rw [z,Nat.zero_mul] at h
    exact (Nat.ne_of_gt cd.1) h.symm
  refine ⟨1+cost (B.get i) S,?_⟩
  apply Nat.le_antisymm
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [row,← Nat.mul_assoc,Nat.div_mul_cancel div,Nat.mul_add,Nat.mul_one,
      Nat.mul_comm D (cost _ _)]
    <;> exact Nat.le_refl _
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [row,← Nat.mul_assoc,Nat.div_mul_cancel div,Nat.mul_add,Nat.mul_one,
    Nat.mul_comm D (cost _ _)]
    <;> exact Nat.le_refl _

theorem boundary_budget (hn : 0 < n) (cd : Common B (min k n) D)
    (eq : slope B (min k n) D = D) (all : min k n = n) (M : Nat) :
    Budget B n k M ↔ ∃ S, S ≤ M ∧ Common B (min k n) S := by
  rw [budget_iff]
  constructor
  · rintro ⟨S,le,fit⟩
    exact ⟨S,le,boundary_divides B hn cd eq all fit⟩
  rintro ⟨S,le,div⟩
  refine ⟨S,le,?_⟩
  have line := divisible_bound B div
  have cross : slope B (min k n) S * D = slope B (min k n) D * S := by
    unfold slope total
    rw [← sum_scale,← sum_scale]
    apply sum_eq
    intro i hi
    have c := cd.2 i (List.mem_range.mp hi)
    have d := div.2 i (List.mem_range.mp hi)
    calc
      _ = (S / B.get i) * (B.get i * (D / B.get i)) := by rw [Nat.mul_div_cancel' c]
      _ = _ := by rw [← Nat.mul_assoc,Nat.div_mul_cancel d,Nat.mul_comm]
  rw [eq,Nat.mul_comm D] at cross
  have cap := cancel_mul (Nat.le_of_eq cross) cd.1
  unfold Fits
  omega

/-! A common width gives a closed formula for the least worst-case cost. -/

def flat (bp : 0 < b) : Widths := ⟨fun _ => b,fun _ => bp,fun _ _ _ => Nat.le_refl _⟩

theorem flat_bound (bp : 0 < b) (n k S : Nat) :
    bound (flat bp) k n S = n + min k n * cost b S := by
  unfold bound
  rw [quota_zero]
  exact congrArg (n+·) (total_const (min k n) (cost b S))

theorem flat_threshold (bp : 0 < b) (hn : 0 < n) (k : Nat) :
    Universal (flat bp) n k ↔ min n (k+1) ≤ b := by
  have cd : Common (flat bp) (min k n) b := ⟨bp,fun _ _ => Nat.dvd_refl _⟩
  have eq : slope (flat bp) (min k n) b = min k n := by
    change total (min k n) (fun _ => b/b) = _
    rw [total_const,Nat.div_self bp,Nat.mul_one]
  rw [width_criterion _ hn cd,eq]
  omega

theorem no_extras (bp : 0 < b) (big : n ≤ b) (k M : Nat) :
    Budget (flat bp) n k M ↔ n ≤ M := by
  rw [budget_iff]
  constructor
  · rintro ⟨S,le,fit⟩
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) fit) le
  intro le
  refine ⟨n,le,?_⟩
  unfold Fits
  rw [flat_bound,cost,Nat.div_eq_of_lt (show n-1 < b by omega),Nat.mul_zero,Nat.add_zero]
  exact Nat.le_refl _

theorem flat_fit (bp : 0 < b) (kn : k < n) (kb : k < b) :
    Fits (flat bp) k n (n-k+k*(1+cost (b-k) (n-k))) := by
  let t := 1 + cost (b-k) (n-k)
  have pos : 0 < t := by dsimp [t]; omega
  have lt : n-k ≤ t*(b-k) := (ceiling (by omega) pos).mp (Nat.le_refl _)
  rw [Nat.mul_sub_left_distrib,Nat.mul_comm t k] at lt
  have lim := (ceiling (S := n-k+k*t) bp pos).mpr (by omega)
  have upper := Nat.mul_le_mul_left k lim
  rw [Nat.mul_add,Nat.mul_one] at upper
  unfold Fits
  rw [flat_bound,show min k n = k by omega]
  change n+k*cost b (n-k+k*t) ≤ n-k+k*t
  omega

theorem flat_lower (bp : 0 < b) (kn : k < n) (kb : k < b) (fit : Fits (flat bp) k n S) :
    n-k+k*(1+cost (b-k) (n-k)) ≤ S := by
  let u := 1 + cost b S
  have pos : 0 < u := by dsimp [u]; omega
  have le : S ≤ u*b := (ceiling bp pos).mp (Nat.le_refl _)
  unfold Fits at fit
  rw [flat_bound,show min k n = k by omega] at fit
  have ku : k*u = k + k*cost b S := by dsimp [u]; rw [Nat.mul_add,Nat.mul_one]
  have need : n-k ≤ u*(b-k) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_comm u k]
    omega
  have lower := Nat.mul_le_mul_left k ((ceiling (by omega) pos).mpr need)
  omega

theorem flat_budget (bp : 0 < b) (kn : k < n) (kb : k < b) (M : Nat) :
    Budget (flat bp) n k M ↔ n-k+k*(1+cost (b-k) (n-k)) ≤ M := by
  rw [budget_iff]
  constructor
  · rintro ⟨S,le,fit⟩
    exact Nat.le_trans (flat_lower bp kn kb fit) le
  intro le
  exact ⟨_,le,flat_fit bp kn kb⟩

end BranchSlots

/-!
Seat routing. Each branch is a partial function, returning the target
reading and its seat index. Both are zero-based. Invalid inputs must fail.
-/
namespace BranchSlots

local instance : BEq Nat := instBEqOfDecidableEq

abbrev Network := Nat → Nat → Nat → Nat → Option (Nat × Nat)

def Live (n k : Nat) (m : Vec) (a v i : Nat) := a < k ∧ v < n ∧ i < m v

structure Works (B : Widths) (T : Table) (n k : Nat) (m : Vec) (F : Network) : Prop where
  positive : ∀ w, w < n → 0 < m w
  sound : ∀ a u v i w j, F a u v i = some (w,j) →
    Live n k m a v i ∧ T a v = some w ∧ u < B.get a ∧ w < n ∧ j < m w
  enabled : ∀ a v i w, Live n k m a v i → T a v = some w →
    ∃ u j, F a u v i = some (w,j)
  unique : ∀ a u u' v i w w' j j',
    F a u v i = some (w,j) → F a u' v i = some (w',j') → u = u'
  reverse : ∀ a u v v' i i' w j,
    F a u v i = some (w,j) → F a u v' i' = some (w,j) → v = v' ∧ i = i'

variable {n k a v v' i i' w j u r : Nat} {m : Vec} {T : Table} {B : Widths} {F : Network}

/-- Zero-based index among all arrivals at w through command a. -/
def rank (T : Table) (m : Vec) (a w v i : Nat) := load T v m a w + i

theorem rank_lt (hv : v < n) (hi : i < m v) (hit : T a v = some w) :
    rank T m a w v i < load T n m a w := by
  have le : load T (v+1) m a w ≤ load T n m a w := total_longer _ hv
  unfold rank load at *
  rw [total_succ,if_pos hit] at le
  omega

theorem rank_injective (hi : i < m v) (hi' : i' < m v')
    (hit : T a v = some w) (hit' : T a v' = some w)
    (eq : rank T m a w v i = rank T m a w v' i') : v = v' ∧ i = i' := by
  have same : v = v' := by
    by_cases lt : v < v'
    · have := rank_lt lt hi hit
      unfold rank at *
      omega
    by_cases gt : v' < v
    · have := rank_lt gt hi' hit'
      unfold rank at *
      omega
    omega
  subst v'
  exact ⟨rfl,Nat.add_left_cancel eq⟩

theorem rank_onto (lt : r < load T n m a w) :
    ∃ v i, v < n ∧ i < m v ∧ T a v = some w ∧ rank T m a w v i = r := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ x ih =>
    by_cases first : r < load T x m a w
    · obtain ⟨v,i,hv,hi,hit,eq⟩ := ih first
      exact ⟨v,i,by omega,hi,hit,eq⟩
    have eq : load T (x+1) m a w =
        load T x m a w + if T a x = some w then m x else 0 :=
      total_succ _ _
    rw [eq] at lt
    split at lt
    · rename_i hit
      exact ⟨x,r-load T x m a w,by omega,by omega,hit,by unfold rank; omega⟩
    omega

def route (B : Widths) (T : Table) (n k : Nat) (m : Vec) : Network :=
  fun a u v i =>
    if a < k ∧ v < n ∧ i < m v then
      match T a v with
      | none => none
      | some w =>
        let r := rank T m a w v i
        if u = r % B.get a then some (w,r / B.get a) else none
    else none

theorem route_iff : route B T n k m a u v i = some (w,j) ↔
    Live n k m a v i ∧ T a v = some w ∧
      u = rank T m a w v i % B.get a ∧ j = rank T m a w v i / B.get a := by
  unfold route Live
  split
  · rename_i inside
    cases h : T a v with
    | none => simp
    | some x =>
      by_cases eq : x = w
      · subst x
        by_cases used : u = rank T m a w v i % B.get a
        · simp [inside,used,eq_comm]
        simp [inside,used]
      simp [eq]
  rename_i outside
  simp [outside]

theorem route_works (valid : Valid T n k) (ok : Feasible B T n k m) :
    Works B T n k m (route B T n k m) where
  positive w hw := (ok w hw).1
  sound := by
    intro a u v i w j fires
    obtain ⟨live,hit,rfl,rfl⟩ := route_iff.mp fires
    obtain ⟨ha,hv,hi⟩ := live
    have hw := valid a ha v hv w hit
    exact ⟨⟨ha,hv,hi⟩,hit,Nat.mod_lt _ (B.pos a),hw,
      (Nat.div_lt_iff_lt_mul (B.pos a)).mpr
        (Nat.lt_of_lt_of_le (rank_lt hv hi hit) ((ok w hw).2 a ha))⟩
  enabled := by
    intro a v i w live hit
    exact ⟨_,_,route_iff.mpr ⟨live,hit,rfl,rfl⟩⟩
  unique := by
    intro a u u' v i w w' j j' fg fg'
    obtain ⟨_,hit,rfl,_⟩ := route_iff.mp fg
    obtain ⟨_,hit',rfl,_⟩ := route_iff.mp fg'
    rw [Option.some.inj (hit.symm.trans hit')]
  reverse := by
    intro a u v v' i i' w j fg fg'
    obtain ⟨live,hit,rfl,rfl⟩ := route_iff.mp fg
    obtain ⟨live',hit',eu,ej⟩ := route_iff.mp fg'
    apply rank_injective live.2.2 live'.2.2 hit hit'
    calc
      _ = _ := (Nat.mod_add_div (rank T m a w v i) (B.get a)).symm
      _ = _ := by rw [eu,ej,Nat.mod_add_div]

/-- Count distinct finite outputs without a cardinality library. -/
theorem count_injection {xs ys : List Nat} {f : Vec} (nd : xs.Nodup)
    (out : ∀ i ∈ xs, f i ∈ ys)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    have hx := List.mem_cons_self x xs
    have inTail (i) (hi : i ∈ xs) := List.mem_cons_of_mem x hi
    have goes (i) (hi : i ∈ xs) : f i ∈ ys.erase (f x) := by
      have ne : f i ≠ f x := fun eq => miss ((inj i (inTail i hi) x hx eq) ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (out i (inTail i hi))
    have le := ih nd goes (fun i hi j hj => inj i (inTail i hi) j (inTail j hj))
    have len := (List.perm_cons_erase (out x hx)).length_eq
    simp only [List.length_cons] at len ⊢
    omega

/-- Pair the target seat with the chosen branch to give a distinct
    bounded output code for each incoming rank. -/
def Assigned (B : Widths) (T : Table) (m : Vec) (F : Network) (a w r z : Nat) :=
  ∃ v i u j, rank T m a w v i = r ∧ F a u v i = some (w,j) ∧ B.get a*j+u = z

theorem codes (ok : Works B T n k m F) (ha : a < k) (w : Nat) :
    ∃ f : Vec, ∀ r, r < load T n m a w → Assigned B T m F a w r (f r) := by
  refine (Classical.skolem (b := fun _ : Nat => Nat) (p := fun r z =>
    r < load T n m a w → Assigned B T m F a w r z)).mp ?_
  intro r
  by_cases low : r < load T n m a w
  · obtain ⟨v,i,hv,hi,hit,eq⟩ := rank_onto low
    obtain ⟨u,j,fires⟩ := ok.enabled _ _ _ _ ⟨ha,hv,hi⟩ hit
    exact ⟨_,fun _ => ⟨v,i,u,j,eq,fires,rfl⟩⟩
  exact ⟨0,fun h => (low h).elim⟩

theorem code_bounded (ok : Works B T n k m F) {z : Nat}
    (hit : Assigned B T m F a w r z) : z < m w * B.get a := by
  obtain ⟨v,i,u,j,_,fires,rfl⟩ := hit
  obtain ⟨_,_,hu,_,hj⟩ := ok.sound _ _ _ _ _ _ fires
  have le := Nat.mul_le_mul_right (B.get a) hj
  rw [Nat.succ_mul,Nat.mul_comm j] at le
  omega

theorem code_injective (ok : Works B T n k m F) {z r' : Nat}
    (x : Assigned B T m F a w r z) (y : Assigned B T m F a w r' z) : r = r' := by
  obtain ⟨v,i,u,j,rfl,fires,rfl⟩ := x
  obtain ⟨v',i',u',j',rfl,fires',eq⟩ := y
  have hu := (ok.sound _ _ _ _ _ _ fires).2.2.1
  have hu' := (ok.sound _ _ _ _ _ _ fires').2.2.1
  have branch := congrArg (fun z => z % B.get a) eq
  have seat := congrArg (fun z => z / B.get a) eq
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hu'] at branch
  simp only [Nat.mul_add_div (B.pos a),Nat.div_eq_of_lt hu,
    Nat.div_eq_of_lt hu',Nat.add_zero] at seat
  subst u'
  subst j'
  obtain ⟨rfl,rfl⟩ := ok.reverse _ _ _ _ _ _ _ _ fires fires'
  rfl

theorem capacity (ok : Works B T n k m F) : Feasible B T n k m := by
  intro w hw
  refine ⟨ok.positive _ hw,?_⟩
  intro a ha
  obtain ⟨f,assigned⟩ := codes ok ha w
  have distinct : (List.range (load T n m a w)).length ≤
      (List.range (m w * B.get a)).length := by
    refine count_injection (f := f) (List.nodup_range _) ?_ ?_
    · intro r hr
      exact List.mem_range.mpr (code_bounded ok (assigned _ (List.mem_range.mp hr)))
    intro i hi j hj eq
    have x := assigned i (List.mem_range.mp hi)
    rw [eq] at x
    exact code_injective ok x (assigned j (List.mem_range.mp hj))
  simpa only [List.length_range] using distinct

theorem works_iff (valid : Valid T n k) :
    (∃ F, Works B T n k m F) ↔ Feasible B T n k m :=
  ⟨fun ⟨_,ok⟩ => capacity ok,fun ok => ⟨_,route_works valid ok⟩⟩

def SeatBudget (B : Widths) (n k D : Nat) :=
  ∀ T, Valid T n k → ∃ m F, Works B T n k m F ∧ total n m ≤ D

def AllTables (B : Widths) (n k : Nat) :=
  ∀ T, Valid T n k → ∃ m F, Works B T n k m F

theorem seat_budget (B : Widths) (n k D : Nat) :
    SeatBudget B n k D ↔ Budget B n k D := by
  constructor
  · intro h T val
    obtain ⟨m,F,ok,le⟩ := h T val
    exact ⟨m,capacity ok,le⟩
  intro h T val
  obtain ⟨m,ok,le⟩ := h T val
  exact ⟨m,_,route_works val ok,le⟩

theorem all_tables (B : Widths) (n k : Nat) : AllTables B n k ↔ Universal B n k := by
  constructor
  · intro h T val
    obtain ⟨m,F,ok⟩ := h T val
    exact ⟨m,capacity ok⟩
  intro h T val
  obtain ⟨m,ok⟩ := h T val
  exact ⟨m,_,route_works val ok⟩

/-- One reset network bounds all valid tables, even when the objective is
    the sum of the l largest seat counts for any l at once. -/
theorem reset_dominates (rst : Works B (reset n) n k m F) (valid : Valid T n k) :
    ∃ j, let f := iterate B T n k j
         Works B T n k f (route B T n k f) ∧
         (∀ g G, Works B T n k g G → ∀ i, i < n → f i ≤ g i) ∧
         ∀ ys : List Nat, ys.Nodup → ys.length ≤ n →
           (∀ w ∈ ys, w < n) → sum ys f ≤ total ys.length m := by
  have ok := capacity rst
  obtain ⟨f,minimal,top⟩ := majorizes_least B T ok
  obtain ⟨j,least⟩ := (least_iff B T n k).mp ⟨f,minimal.1⟩
  refine ⟨j,route_works valid least.1,fun g G good => least.2 g (capacity good),?_⟩
  intro ys nd le inside
  exact Nat.le_trans (sum_le fun w hw => least.2 f minimal.1 w (inside w hw))
    (top _ nd le inside)

theorem sharp_budget (B : Widths) (n k D : Nat) :
    SeatBudget B n k D ↔ ∃ S, S ≤ D ∧ bound B k n S ≤ S := by
  rw [seat_budget,budget_iff]
  rfl

theorem sharp_width {D : Nat} (hn : 0 < n) (cd : Common B (min k n) D) :
    AllTables B n k ↔
      slope B (min k n) D < D ∨ (slope B (min k n) D = D ∧ min k n = n) :=
  (all_tables _ _ _).trans (width_criterion B hn cd)

theorem equal_width {b : Nat} (bp : 0 < b) (hn : 0 < n) (k : Nat) :
    AllTables (flat bp) n k ↔ min n (k+1) ≤ b :=
  (all_tables _ _ _).trans (flat_threshold bp hn k)

theorem equal_budget {b : Nat} (bp : 0 < b) (kn : k < n) (kb : k < b) (D : Nat) :
    SeatBudget (flat bp) n k D ↔ n-k+k*(1+cost (b-k) (n-k)) ≤ D :=
  (seat_budget _ _ _ _).trans (flat_budget bp kn kb D)

def twoThree : Widths where
  get i := if i = 0 then 2 else 3
  pos i := by dsimp only; split <;> decide
  sorted i j le := by dsimp only; split <;> split <;> omega

theorem four_readings (D : Nat) : SeatBudget twoThree 4 2 D ↔ 12 ≤ D := by
  rw [sharp_budget]
  constructor
  · rintro ⟨S,le,fit⟩
    change 4 + ((S-1)/2 + ((S-1)/3 + 0)) ≤ S at fit
    omega
  exact fun le => ⟨12,le,by decide⟩

end BranchSlots
