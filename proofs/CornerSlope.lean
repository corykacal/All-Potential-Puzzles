/-!
Signed scripts in any dimension. The list A consists of the distinct
positive commands. A corner has a deficit for each command in A. Only
that command can repair the deficit, and it is idle when no such deficit
is present. Scripts may use arbitrary other commands. All states are starts.

The lower bound does not require a rank or idempotence. The upper bound
uses a bounded natural rank that strictly decreases on positive moves.
-/

namespace CornerSlope

variable {S C : Type} {step : S → C → S} {goal x : S} {A u v w : List C}
variable {a c : C} {k n i j D : Nat}

def run (step : S → C → S) (x : S) : List C → S
  | [] => x
  | c :: w => run step (step x c) w

def Safe (step : S → C → S) (goal : S) (k : Nat) (x : S) (w : List C) :=
  ∀ v, v.Sublist w → w.length ≤ v.length + k → run step x v = goal

def Robust (step : S → C → S) (goal : S) (k : Nat) (w : List C) :=
  ∀ x, Safe step goal k x w

def Shortest (step : S → C → S) (goal : S) (k n : Nat) :=
  (∃ w, Robust step goal k w ∧ w.length = n) ∧
    ∀ w, Robust step goal k w → n ≤ w.length

structure Corner (step : S → C → S) (goal : S) (A : List C) where
  distinct : A.Nodup
  below : C → S → Prop
  witness : ∀ a ∈ A, ∃ x, below a x
  persist : ∀ a ∈ A, ∀ x c, c ≠ a → below a x → below a (step x c)
  idle : ∀ a ∈ A, ∀ x, ¬ below a x → step x a = x
  top : ∀ a ∈ A, ¬ below a goal

def Sink (step : S → C → S) (goal : S) (A : List C) :=
  ∃ x, x ≠ goal ∧ ∀ a ∈ A, step x a = x

theorem run_append (step : S → C → S) (x : S) (u v : List C) :
    run step x (u ++ v) = run step (run step x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem still_below (b : Corner step goal A) (ha : a ∈ A) (miss : a ∉ w)
    (low : b.below a x) : b.below a (run step x w) := by
  induction w generalizing x with
  | nil => exact low
  | cons c w ih =>
    have ne : c ≠ a := fun e => miss (List.mem_cons.mpr (.inl e.symm))
    exact ih (fun h => miss (List.mem_cons_of_mem _ h)) (b.persist a ha x c ne low)

theorem required (b : Corner step goal A) (h : Robust step goal k w) : A ⊆ w := by
  intro a ha
  by_cases mem : a ∈ w
  · exact mem
  obtain ⟨x,low⟩ := b.witness a ha
  have stuck := still_below b ha mem low
  rw [h x w (.refl _) (Nat.le_add_right _ _)] at stuck
  exact (b.top a ha stuck).elim

theorem keep (h : Safe step goal k x (c :: w)) :
    Safe step goal k (step x c) w :=
  fun v hv len => h (c :: v) (hv.cons₂ c) (by simp; omega)

theorem skip (h : Safe step goal (k+1) x (c :: w)) :
    Safe step goal k x w :=
  fun v hv len => h v (hv.cons c) (by simp; omega)

theorem prepend (hit : Safe step goal k (step x c) w)
    (miss : ∀ j, k = j+1 → Safe step goal j x w) :
    Safe step goal k x (c :: w) := by
  intro v sub len
  rw [List.length_cons] at len
  rcases List.sublist_cons_iff.mp sub with gone | ⟨r,rfl,kept⟩
  · have := gone.length_le
    exact miss (k-1) (by omega) v gone (by omega)
  rw [List.length_cons] at len
  exact hit _ kept (by omega)

/-- With one omission available, a final positive occurrence must be idle. -/
theorem last_idle (b : Corner step goal A) (h : Safe step goal (k+1) x (a :: w))
    (ha : a ∈ A) (last : a ∉ w) : step x a = x := by
  apply b.idle a ha x
  intro low
  have stuck := still_below b ha last low
  rw [skip h w (.refl _) (Nat.le_add_right _ _)] at stuck
  exact b.top a ha stuck

section Trim
variable [DecidableEq C]

def trim (A : List C) : List C → List C
  | [] => []
  | c :: w => if c ∈ A ∧ c ∉ w then trim A w else c :: trim A w

/-- Keep all other commands, even negative ones. The recursive proof tracks
every possible history, including omissions among the retained positions. -/
theorem trim_safe (b : Corner step goal A) (h : Safe step goal (k+1) x w) :
    Safe step goal k x (trim A w) := by
  induction w generalizing k x with
  | nil => exact fun v sub _ => h v sub (Nat.zero_le _)
  | cons c w ih =>
    rw [trim]
    have tail := ih (keep h)
    by_cases endHere : c ∈ A ∧ c ∉ w
    · rw [if_pos endHere]
      rw [last_idle b h endHere.1 endHere.2] at tail
      exact tail
    rw [if_neg endHere]
    apply prepend tail
    intro j e
    subst k
    exact ih (skip h)

theorem trim_robust (b : Corner step goal A) (h : Robust step goal (k+1) w) :
    Robust step goal k (trim A w) :=
  fun x => trim_safe b (h x)

def covered : List C → List C → Nat
  | [], _ => 0
  | a :: A, w => covered A w + if a ∈ w then 1 else 0

theorem covered_cons (nd : A.Nodup) (c : C) (w : List C) :
    covered A (c :: w) = covered A w + if c ∈ A ∧ c ∉ w then 1 else 0 := by
  induction A with
  | nil => simp [covered]
  | cons a A ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    rw [covered, covered, ih nd]
    by_cases eq : a = c
    · subst a
      by_cases h : c ∈ w <;> simp [notin,h]
    simp only [List.mem_cons,eq,Ne.symm eq, false_or]
    omega

theorem accounting (nd : A.Nodup) (w : List C) :
    (trim A w).length + covered A w = w.length := by
  induction w with
  | nil =>
    have eq : covered A [] = 0 := by
      clear nd
      induction A with
      | nil => rfl
      | cons a A ih => simp [covered,ih]
    simp [trim,eq]
  | cons c w ih =>
    rw [trim, covered_cons nd, List.length_cons]
    by_cases e : c ∈ A ∧ c ∉ w <;> simp [e] <;> omega

theorem trim_length (b : Corner step goal A) (h : Robust step goal k w) :
    (trim A w).length + A.length = w.length := by
  have all := required b h
  have eq : covered A w = A.length := by
    clear b
    induction A with
    | nil => rfl
    | cons a A ih =>
      have mem := all (List.mem_cons_self _ _)
      have sub : A ⊆ w := fun _ ha => all (List.mem_cons_of_mem _ ha)
      simp [covered,mem,ih sub]
  rw [← eq, accounting b.distinct]

def outside (A w : List C) := (w.filter fun c => !decide (c ∈ A)).length

theorem unchanged (A w : List C) : outside A (trim A w) = outside A w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    unfold outside at *
    by_cases mem : a ∈ A
    · by_cases later : a ∈ w <;> simp [trim,mem,later,ih]
    simp [trim,mem,ih]

/-- Stronger than the dimension quota. Every command outside A is paid
on top of all the individual positive quotas. -/
theorem bill (b : Corner step goal A) (h : Robust step goal k w) :
    outside A w + A.length * (k+1) ≤ w.length := by
  induction k generalizing w with
  | zero =>
    have x : outside A (trim A w) ≤ (trim A w).length := List.length_filter_le _ _
    rw [unchanged] at x
    have := trim_length b h
    rw [Nat.mul_one]
    omega
  | succ k ih =>
    have x := ih (trim_robust b h)
    rw [unchanged] at x
    have := trim_length b h
    rw [Nat.mul_succ]
    omega

theorem trim_sub (A w : List C) : (trim A w).Sublist w := by
  induction w with
  | nil => exact .slnil
  | cons c w ih =>
    rw [trim]
    split
    · exact ih.cons c
    exact ih.cons₂ c

/-- Simultaneous trimming can be repeated exactly k-j times. No occurrence
of an outside command is spent. -/
theorem cascade (b : Corner step goal A) (h : Robust step goal k w) (le : j ≤ k) :
    ∃ u, u.Sublist w ∧ Robust step goal j u ∧
      u.length + A.length*(k-j) = w.length ∧ outside A u = outside A w := by
  induction k generalizing w with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    exact ⟨w,.refl _,h,by simp,rfl⟩
  | succ k ih =>
    by_cases done : j = k+1
    · subst j
      exact ⟨w,.refl _,h,by simp,rfl⟩
    obtain ⟨u,sub,hu,len,bad⟩ := ih (trim_robust b h) (by omega)
    refine ⟨u,sub.trans (trim_sub A w),hu,?_,bad.trans (unchanged A w)⟩
    have := trim_length b h
    rw [show k+1-j = (k-j)+1 by omega,Nat.mul_succ]
    omega

theorem split (A w : List C) :
    (w.filter fun c => decide (c ∈ A)).length + outside A w = w.length := by
  unfold outside
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases mem : c ∈ A <;> simp [mem] <;> omega

omit [DecidableEq C] in
theorem fixed (all : ∀ a ∈ A, step x a = x) (sub : w ⊆ A) :
    run step x w = x := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [run, all c (sub (List.mem_cons_self _ _))]
    exact ih (fun _ h => sub (List.mem_cons_of_mem _ h))

theorem sink_outside (sink : Sink step goal A) (h : Robust step goal k w) :
    k+1 ≤ outside A w := by
  obtain ⟨x,off,all⟩ := sink
  by_cases le : outside A w ≤ k
  · have := split A w
    have win := h x _ (List.filter_sublist (p := fun c => decide (c ∈ A)) w) (by omega)
    rw [fixed all (fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2)] at win
    exact (off win).elim
  omega

end Trim

/-- A lower bound on ordinary solutions inherits the d*k increment
even within any class of scripts closed under taking sublists. -/
theorem inherited (b : Corner step goal A) (h : Robust step goal k w)
    (floor : ∀ u, u.Sublist w → Robust step goal 0 u → n ≤ u.length) :
    n + A.length*k ≤ w.length := by
  letI := Classical.typeDecidableEq C
  obtain ⟨u,sub,win,len,_⟩ := cascade b h (Nat.zero_le k)
  have := floor u sub win
  rw [Nat.sub_zero] at len
  omega

theorem positive_lower (b : Corner step goal A) (h : Robust step goal k w)
    (pos : w ⊆ A) (floor : ∀ u, u ⊆ A → Robust step goal 0 u → n ≤ u.length) :
    n + A.length*k ≤ w.length :=
  inherited b h (fun u sub => floor u (fun _ mem => pos (sub.subset mem)))

/-- With t outside commands and k ≥ t, simply losing them all leaves
a positive script safe against k-t further omissions. -/
theorem outside_price [DecidableEq C] (b : Corner step goal A)
    (h : Robust step goal k w) (le : outside A w ≤ k)
    (floor : ∀ u, u ⊆ A → Robust step goal 0 u → n ≤ u.length) :
    n + A.length*(k-outside A w) + outside A w ≤ w.length := by
  have sum := split A w
  let u := w.filter fun a => decide (a ∈ A)
  have eq : u.length + outside A w = w.length := sum
  have pos : u ⊆ A := fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2
  have keepPos : Robust step goal (k-outside A w) u := by
    intro x v sub len
    exact h x v (sub.trans (List.filter_sublist _)) (by omega)
  have := positive_lower b keepPos pos floor
  omega

theorem sink_lower (b : Corner step goal A) (sink : Sink step goal A)
    (h : Robust step goal k w) : (A.length+1)*(k+1) ≤ w.length := by
  letI := Classical.typeDecidableEq C
  have := sink_outside sink h
  have := bill b h
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem increment (b : Corner step goal A)
    (left : Shortest step goal k i) (right : Shortest step goal (k+1) j) :
    i + A.length ≤ j := by
  letI := Classical.typeDecidableEq C
  obtain ⟨w,h,rfl⟩ := right.1
  have := left.2 _ (trim_robust b h)
  have := trim_length b h
  omega

/- A positive script consists of alphabet rounds. A complete round moves
every non-goal start if there is no sink. A damaged round never increases
the rank. -/

structure Descent (step : S → C → S) (A : List C) (D : Nat) where
  rank : S → Nat
  bound : ∀ x, rank x ≤ D
  less : ∀ a ∈ A, ∀ x, step x a ≠ x → rank (step x a) < rank x

theorem decreases (r : Descent step A D) (sub : w ⊆ A) (x : S) :
    r.rank (run step x w) ≤ r.rank x := by
  induction w generalizing x with
  | nil => exact Nat.le_refl _
  | cons c w ih =>
    rw [run]
    refine Nat.le_trans (ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)) _) ?_
    by_cases eq : step x c = x
    · rw [eq]; exact Nat.le_refl _
    exact Nat.le_of_lt (r.less c (sub (List.mem_cons_self _ _)) x eq)

theorem flat (r : Descent step A D) (sub : w ⊆ A)
    (eq : r.rank x ≤ r.rank (run step x w)) : ∀ c ∈ w, step x c = x := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have tail : w ⊆ A := fun _ mem => sub (List.mem_cons_of_mem _ mem)
    rw [run] at eq
    have idle : step x c = x := by
      by_cases e : step x c = x
      · exact e
      have := r.less c (sub (List.mem_cons_self _ _)) x e
      have := decreases r tail (step x c)
      omega
    rw [idle] at eq
    intro a ha
    rcases List.mem_cons.mp ha with e | mem
    · rw [e]; exact idle
    exact ih tail eq _ mem

theorem progress (r : Descent step A D) (live : ¬ Sink step goal A)
    (off : x ≠ goal) : r.rank (run step x A) < r.rank x := by
  exact Nat.lt_of_not_ge (fun ge => live ⟨x,off,flat r (fun _ mem => mem) ge⟩)

def rounds (A : List C) : Nat → List C
  | 0 => []
  | n+1 => A ++ rounds A n

theorem rounds_length (A : List C) (n : Nat) :
    (rounds A n).length = A.length * n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem rounds_sub (A : List C) (n : Nat) : rounds A n ⊆ A := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    intro c mem
    rw [rounds] at mem
    exact (List.mem_append.mp mem).elim id (fun h => ih h)

theorem rounds_safe (b : Corner step goal A) (r : Descent step A D)
    (live : ¬ Sink step goal A) (allow : r.rank x + k ≤ n) :
    Safe step goal k x (rounds A n) := by
  induction n generalizing k x with
  | zero =>
    by_cases eq : x = goal
    · subst x
      intro v sub _
      cases sub
      rfl
    have := progress r live eq
    omega
  | succ n ih =>
    intro v sub len
    by_cases eq : x = goal
    · subst x
      exact fixed (fun a ha => b.idle a ha goal (b.top a ha))
        (fun _ mem => rounds_sub A _ (sub.subset mem))
    rw [rounds] at sub len
    obtain ⟨u,w,rfl,hu,hw⟩ := List.sublist_append_iff.mp sub
    rw [List.length_append,List.length_append] at len
    rw [run_append]
    by_cases intact : A.length ≤ u.length
    · have same := hu.eq_of_length_le intact
      subst u
      have := progress r live eq
      exact ih (k := k) (by omega) _ hw (by omega)
    have := decreases r hu.subset x
    have := hw.length_le
    exact ih (k := k-1) (by omega) _ hw (by omega)

theorem upper (b : Corner step goal A) (r : Descent step A D)
    (live : ¬ Sink step goal A) (k : Nat) :
    Robust step goal k (rounds A (D+k)) :=
  fun x => rounds_safe b r live (Nat.add_le_add_right (r.bound x) k)

theorem minimum (P : Nat → Prop) (mono : ∀ i j, i ≤ j → P i → P j) (N : Nat) (h : P N) :
    ∃ m, P m ∧ ∀ r, P r → m ≤ r := by
  induction N with
  | zero => exact ⟨0,h,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    by_cases prev : P n
    · exact ih prev
    exact ⟨n+1,h,fun r hr => Nat.lt_of_not_ge (fun le => prev (mono r n le hr))⟩

theorem attain_bound (f : Nat → Nat) (N : Nat) (bounded : ∀ k, f k ≤ N) :
    ∃ K, ∀ k, f k ≤ f K := by
  have mono : ∀ i j, i ≤ j → (∀ k, f k ≤ i) → ∀ k, f k ≤ j :=
    fun _ _ le h k => Nat.le_trans (h k) le
  obtain ⟨m,upper,best⟩ := minimum (fun i => ∀ k, f k ≤ i) mono N bounded
  by_cases eq : ∃ K, m ≤ f K
  · obtain ⟨K,hK⟩ := eq
    exact ⟨K,fun k => Nat.le_trans (upper k) hK⟩
  have lo : ∀ k, f k < m := fun k => Nat.lt_of_not_ge (fun le => eq ⟨k,le⟩)
  have := lo 0
  have := best (m-1) (fun k => by have := lo k; omega)
  omega

theorem shortest_exists (b : Corner step goal A) (r : Descent step A D)
    (live : ¬ Sink step goal A) (k : Nat) : ∃ n, Shortest step goal k n := by
  have h := upper b r live k
  let P := fun n => ∃ w, Robust step goal k w ∧ w.length ≤ n
  have mono : ∀ i j, i ≤ j → P i → P j := by
    rintro i j le ⟨w,hw,len⟩
    exact ⟨w,hw,Nat.le_trans len le⟩
  obtain ⟨n,⟨w,hw,len⟩,best⟩ := minimum P mono _ ⟨_,h,Nat.le_refl _⟩
  have := best w.length ⟨w,hw,Nat.le_refl _⟩
  exact ⟨n,⟨w,hw,by omega⟩,fun v hv => best v.length ⟨v,hv,Nat.le_refl _⟩⟩

variable {L : Nat → Nat}

theorem length_bounds (b : Corner step goal A) (r : Descent step A D)
    (live : ¬ Sink step goal A) (best : ∀ k, Shortest step goal k (L k)) (k : Nat) :
    L 0 + A.length * k ≤ L k ∧ L k ≤ A.length * D + A.length * k := by
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      have := increment b (best k) (best (k+1))
      rw [Nat.mul_succ]
      omega
  · have le := (best k).2 _ (upper b r live k)
    rwa [rounds_length,Nat.mul_add] at le

theorem defect_mono (b : Corner step goal A) (best : ∀ k, Shortest step goal k (L k))
    (le : i ≤ j) : L i - A.length * i ≤ L j - A.length * j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have := increment b (best j) (best j.succ)
    rw [Nat.mul_succ]
    omega

/-- Every finite optimum is bounded by d*k+B. Eventually every one meets
that bound. This proof gives no numerical cutoff for the first equality. -/
theorem eventual (b : Corner step goal A) (r : Descent step A D)
    (live : ¬ Sink step goal A) (best : ∀ k, Shortest step goal k (L k)) :
    ∃ K B, L 0 ≤ B ∧ B ≤ A.length * D ∧
      (∀ k, L k ≤ A.length * k + B) ∧
      ∀ k, K ≤ k → L k = A.length * k + B := by
  let f := fun k => L k - A.length * k
  have bound : ∀ k, L 0 ≤ f k ∧ f k ≤ A.length * D := by
    intro k
    obtain ⟨lo,hi⟩ := length_bounds b r live best k
    dsimp only [f]
    omega
  obtain ⟨K,bestK⟩ := attain_bound f _ (fun k => (bound k).2)
  refine ⟨K,f K,(bound K).1,(bound K).2,?_,?_⟩
  · intro k
    have : L k - A.length * k ≤ f K := bestK k
    omega
  intro k ge
  have lo := (length_bounds b r live best k).1
  have hi : L k - A.length * k ≤ f K := bestK k
  have : f K ≤ L k - A.length * k := defect_mono b best ge
  omega

/-- With d positive commands, a non-goal positive sink forces at least
(d+1)(k+1) commands. Without one, the exact price eventually has slope d. -/
theorem dichotomy (b : Corner step goal A) (r : Descent step A D) :
    (Sink step goal A ∧ ∀ k w, Robust step goal k w → (A.length+1)*(k+1) ≤ w.length) ∨
    (¬ Sink step goal A ∧ ∃ L : Nat → Nat, (∀ k, Shortest step goal k (L k)) ∧
      ∃ K B, L 0 ≤ B ∧ B ≤ A.length * D ∧
        (∀ k, L k ≤ A.length*k+B) ∧ ∀ k, K ≤ k → L k = A.length*k+B) := by
  by_cases sink : Sink step goal A
  · exact .inl ⟨sink, fun _ _ h => sink_lower b sink h⟩
  let L := fun k => Classical.choose (shortest_exists b r sink k)
  have best : ∀ k, Shortest step goal k (L k) :=
    fun k => Classical.choose_spec (shortest_exists b r sink k)
  exact .inr ⟨sink,L,best,eventual b r sink best⟩

/-- A single below-barrier script diagnoses the live case. Conversely, in
the live case d*D omissions already give a script below that barrier. -/
theorem diagnostic (b : Corner step goal A) (r : Descent step A D) :
    ¬ Sink step goal A ↔ ∃ k w, Robust step goal k w ∧ w.length < (A.length+1)*(k+1) := by
  constructor
  · intro live
    refine ⟨A.length*D,_,upper b r live _,?_⟩
    rw [rounds_length,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_succ]
    omega
  rintro ⟨k,w,h,lt⟩ sink
  exact Nat.not_le_of_gt lt (sink_lower b sink h)

end CornerSlope
