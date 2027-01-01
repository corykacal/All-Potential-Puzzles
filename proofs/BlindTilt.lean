/-!
Blind synchronization with silent command deletions, tilt_beacon.md.

A script is fixed before play. Commands are total maps, including the
blocked self-loop. A sublist keeps occurrences in order and discards
the rest. No finiteness, injectivity or monotonicity is required.
Idempotence is used only for the repetition and compression results.
-/
namespace BlindTilt

variable {S C A : Type}
variable (step : S → C → S) (start goal : S → Prop)
variable {x : S} {c : C} {u v w : List C} {k m n : Nat}

def run (x : S) : List C → S
  | [] => x
  | c :: w => run (step x c) w

def Solves (w : List C) := ∀ x, start x → goal (run step x w)

def Robust (k : Nat) (w : List C) :=
  ∀ v, v.Sublist w → w.length ≤ v.length + k → Solves step start goal v

def Shortest (k : Nat) (w : List C) := Robust step start goal k w ∧
  ∀ v, Robust step start goal k v → w.length ≤ v.length

theorem run_append (x : S) (u v : List C) :
    run step x (u ++ v) = run step (run step x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem zero : Robust step start goal 0 w ↔ Solves step start goal w := by
  constructor
  · exact fun h => h w (.refl w) (Nat.le_refl _)
  intro h v sub le
  rw [sub.eq_of_length (by have := sub.length_le; omega)]
  exact h

theorem spend (h : Robust step start goal k w) (sub : v.Sublist w)
    (cost : w.length + m ≤ v.length + k) : Robust step start goal m v := by
  intro u below le
  exact h u (below.trans sub) (by omega)

/-! Forward search stores the reachable states at *exactly* j losses.
Backward search stores the winning starts with *up to* j losses. -/

def Reach (w : List C) (j : Nat) (y : S) :=
  ∃ v, v.Sublist w ∧ w.length = v.length + j ∧
    ∃ x, start x ∧ run step x v = y

def image (p : S → Prop) (c : C) (y : S) := ∃ x, p x ∧ step x c = y

theorem initial (j : Nat) (y : S) : Reach step start [] j y ↔ j = 0 ∧ start y := by
  constructor
  · rintro ⟨v,sub,len,x,h,e⟩
    cases sub
    simp [run] at e
    subst y
    exact ⟨by simp at len; omega,h⟩
  rintro ⟨rfl,h⟩
  exact ⟨[],.slnil,rfl,y,h,rfl⟩

theorem forward (w : List C) (c : C) (j : Nat) (y : S) :
    Reach step start (w ++ [c]) j y ↔
    image step (Reach step start w j) c y ∨ (0 < j ∧ Reach step start w (j-1) y) := by
  constructor
  · rintro ⟨v,sub,len,x,h,e⟩
    obtain ⟨l,r,rfl,a,b⟩ := List.sublist_append_iff.mp sub
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    rcases List.sublist_cons_iff.mp b with z|⟨r,rfl,z⟩ <;> cases z
    · rw [List.append_nil] at e
      simp only [List.length_nil] at len
      have := a.length_le
      exact .inr ⟨by omega,l,a,by omega,x,h,e⟩
    rw [run_append] at e
    simp only [List.length_cons,List.length_nil] at len
    exact .inl ⟨_,⟨l,a,by omega,x,h,rfl⟩,e⟩
  rintro (⟨_,⟨v,sub,len,x,h,rfl⟩,rfl⟩|⟨pos,v,sub,len,x,h,rfl⟩)
  · exact ⟨v++[c],sub.append (.refl _),by simp [len]; omega,x,h,by rw [run_append]; rfl⟩
  exact ⟨v,sub.trans (List.sublist_append_left w [c]),by simp [len]; omega,x,h,rfl⟩

theorem forward_test : Robust step start goal k w ↔
    ∀ j, j ≤ k → ∀ y, Reach step start w j y → goal y := by
  constructor
  · rintro h j le _ ⟨v,a,b,x,hx,rfl⟩
    exact h v a (by omega) x hx
  intro h v sub len x hx
  exact h (w.length-v.length) (by omega) _ ⟨v,sub,by have := sub.length_le; omega,x,hx,rfl⟩

def Safe (w : List C) (j : Nat) (x : S) :=
  ∀ v, v.Sublist w → w.length ≤ v.length + j → goal (run step x v)

theorem finish (j : Nat) (x : S) : Safe step goal [] j x ↔ goal x := by
  constructor
  · exact fun h => h [] .slnil (Nat.zero_le _)
  intro h _ u _
  cases u
  exact h

theorem backward (c : C) (w : List C) (j : Nat) (x : S) :
    Safe step goal (c::w) j x ↔
    Safe step goal w j (step x c) ∧ (0 < j → Safe step goal w (j-1) x) := by
  simp only [Safe,List.length_cons]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro v sub le
      exact h (c::v) (sub.cons₂ c) (by simp; omega)
    intro pos v sub le
    exact h v (sub.cons c) (by omega)
  rintro ⟨move,skip⟩ v sub le
  rcases List.sublist_cons_iff.mp sub with h|⟨v,rfl,h⟩
  · have := h.length_le
    exact skip (by omega) v h (by omega)
  simp only [List.length_cons] at le
  exact move v h (by omega)

theorem backward_test : Robust step start goal k w ↔
    ∀ x, start x → Safe step goal w k x := by
  exact ⟨fun h x hx v sub le => h v sub le x hx,
    fun h v sub le x hx => h x hx v sub le⟩

/-! A block is identified by an arbitrary token a. Its command is cmd a
and its length is width a. Tokens allow different durations at different
occurrences of the same command. -/

def Idempotent := ∀ y c, step (step y c) c = step y c

def cost (width : A → Nat) : List A → Nat
  | [] => 0
  | a::w => width a + cost width w

def expand (cmd : A → C) (width : A → Nat) : List A → List C
  | [] => []
  | a::w => List.replicate (width a) (cmd a) ++ expand cmd width w

variable (cmd : A → C) (width : A → Nat)

theorem expand_length (b : List A) : (expand cmd width b).length = cost width b := by
  induction b with
  | nil => rfl
  | cons a b ih => rw [expand,List.length_append,List.length_replicate,ih,cost]

theorem expand_sub {b d : List A} (sub : d.Sublist b) :
    (expand cmd width d).Sublist (expand cmd width b) := by
  induction sub with
  | slnil => exact .slnil
  | cons a _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons₂ a _ ih => exact ih.append_left _

theorem stutter (idem : Idempotent step) (pos : 0 < n) (x : S) (c : C) :
    run step x (List.replicate n c) = step x c := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rw [List.replicate_succ,run]
    cases n with
    | zero => rfl
    | succ n => rw [ih (Nat.succ_pos _),idem]

theorem expand_run (idem : Idempotent step) (pos : ∀ a, 0 < width a) (b : List A) (x : S) :
    run step x (expand cmd width b) = run step x (b.map cmd) := by
  induction b generalizing x with
  | nil => rfl
  | cons a b ih =>
    rw [expand,run_append,stutter step idem (pos a),ih]
    rfl

/-- For any damaged script discard just the blocks hit in full.
Each intact or partially hit block acts as one command. -/
theorem survivors (idem : Idempotent step) (b : List A)
    (sub : v.Sublist (expand cmd width b)) :
    ∃ d, d.Sublist b ∧ v.length ≤ cost width d ∧
      ∀ x, run step x v = run step x (d.map cmd) := by
  induction b generalizing v with
  | nil =>
    change v.Sublist [] at sub
    cases sub
    exact ⟨[],.slnil,Nat.le_refl _,fun _ => rfl⟩
  | cons a b ih =>
    rw [expand] at sub
    obtain ⟨l,r,rfl,u,t⟩ := List.sublist_append_iff.mp sub
    obtain ⟨n,le,rfl⟩ := List.sublist_replicate_iff.mp u
    obtain ⟨d,h,len,e⟩ := ih t
    cases n with
    | zero => exact ⟨d,h.cons a,len,e⟩
    | succ n =>
      refine ⟨a::d,h.cons₂ a,?_,?_⟩
      · rw [List.length_append,List.length_replicate,cost]
        omega
      intro x
      rw [run_append,stutter step idem (Nat.succ_pos n),e]
      rfl

theorem weighted (idem : Idempotent step) (pos : ∀ a, 0 < width a) (b : List A) :
    Robust step start goal k (expand cmd width b) ↔
    ∀ d, d.Sublist b → cost width b ≤ cost width d + k → Solves step start goal (d.map cmd) := by
  constructor
  · intro h d sub le x hx
    rw [← expand_run step cmd width idem pos]
    exact h _ (expand_sub cmd width sub) (by rw [expand_length,expand_length]; exact le) x hx
  intro h v sub le x hx
  obtain ⟨d,a,len,e⟩ := survivors step cmd width idem b sub
  rw [e]
  rw [expand_length] at le
  exact h d a (by omega) x hx

/-- Durations above k+1 can be capped without changing the guarantee. -/
def cap (k : Nat) (width : A → Nat) (a : A) := min (width a) (k+1)

theorem cap_cost {d b : List A} (sub : d.Sublist b) :
    cost (cap k width) b ≤ cost (cap k width) d + k ↔
    cost width b ≤ cost width d + k := by
  have h : cost width d ≤ cost width b ∧
      min (cost width b - cost width d) (k+1) =
      min (cost (cap k width) b - cost (cap k width) d) (k+1) ∧
      cost (cap k width) d ≤ cost (cap k width) b := by
    induction sub with
    | slnil => simp [cost]
    | cons a _ ih =>
      simp only [cost]
      unfold cap at ih ⊢
      omega
    | cons₂ a _ ih => simp only [cost]; omega
  omega

theorem capped (idem : Idempotent step) (pos : ∀ a, 0 < width a) (b : List A) :
    Robust step start goal k (expand cmd (cap k width) b) ↔
    Robust step start goal k (expand cmd width b) := by
  have p : ∀ a, 0 < cap k width a := by intro a; have := pos a; unfold cap; omega
  rw [weighted step start goal cmd _ idem p,weighted step start goal cmd _ idem pos]
  constructor
  · exact fun h d sub le => h d sub ((cap_cost width sub).mpr le)
  exact fun h d sub le => h d sub ((cap_cost width sub).mp le)

def stretch (m : Nat) (w : List C) := expand id (fun _ => m) w

theorem constant_cost (m : Nat) (w : List C) :
    cost (fun _ => m) w = w.length*m := by
  induction w with
  | nil => simp [cost]
  | cons c w ih => rw [cost,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem stretch_length (m : Nat) (w : List C) : (stretch m w).length = w.length*m := by
  rw [stretch,expand_length,constant_cost]

theorem scaled (idem : Idempotent step) (pos : 0 < m) :
    Robust step start goal k (stretch m w) ↔ Robust step start goal (k/m) w := by
  rw [stretch,weighted step start goal _ _ idem (fun _ => pos)]
  simp only [constant_cost,List.map_id,Robust]
  have e (u : List C) : w.length ≤ u.length + k/m ↔ w.length*m ≤ u.length*m + k := by
    rw [← Nat.sub_le_iff_le_add',Nat.le_div_iff_mul_le pos,
      Nat.mul_sub_right_distrib,Nat.sub_le_iff_le_add']
  simp only [e]

theorem repeat_iff (idem : Idempotent step) :
    Robust step start goal k (stretch (k+1) w) ↔ Solves step start goal w := by
  rw [scaled step start goal idem (Nat.succ_pos _),Nat.div_eq_of_lt (Nat.lt_succ_self _),zero]

theorem amplify (idem : Idempotent step) (h : Robust step start goal k w)
    (pos : 0 < m) (le : n < (k+1)*m) :
    Robust step start goal n (stretch m w) := by
  rw [scaled step start goal idem pos]
  have := (Nat.div_lt_iff_lt_mul pos).mpr le
  exact spend step start goal h (.refl w) (by omega)

/-- Integer form of a rate bound. Dividing both sides by the
product of the thresholds shows the optimal length per threshold
approaches its infimum, with any fixed robust script as a comparator. -/
theorem comparison (idem : Idempotent step) (best : Shortest step start goal k w)
    (h : Robust step start goal m u) :
    w.length*(m+1) ≤ u.length*(k+m+1) := by
  let copies := k/(m+1)+1
  have pos := Nat.succ_pos m
  have le : k < copies*(m+1) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm] at le
  have safe := amplify step start goal idem h (m:=copies) (Nat.succ_pos _) le
  have shorter := best.2 _ safe
  rw [stretch_length] at shorter
  apply Nat.le_trans (Nat.mul_le_mul_right (m+1) shorter)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have div := (Nat.le_div_iff_mul_le pos).mp (Nat.le_refl (k/(m+1)))
  change k/(m+1)*(m+1) ≤ k at div
  rw [Nat.succ_mul]
  omega

/-! General necessary lengths. Removing a prefix of any allowed length
leaves a script robust to all remaining deletions. -/

def Nontrivial := ∃ y, start y ∧ ¬ goal y

theorem nonempty (nt : Nontrivial start goal)
    (h : Robust step start goal k w) : k < w.length := by
  by_cases bad : w.length ≤ k
  · obtain ⟨y,inStart,outGoal⟩ := nt
    exact (outGoal (h [] (List.nil_sublist _) (by simpa using bad) y inStart)).elim
  omega

theorem length_lower (nt : Nontrivial start goal) (best : Shortest step start goal m u)
    (h : Robust step start goal k w) (le : m ≤ k) :
    u.length + (k-m) ≤ w.length := by
  have n := nonempty step start goal nt h
  have tail := spend step start goal h (List.drop_sublist (k-m) w) (m:=m)
    (by rw [List.length_drop]; omega)
  have := best.2 _ tail
  rw [List.length_drop] at this
  omega

theorem length_bounds (idem : Idempotent step) (nt : Nontrivial start goal)
    (plain : Shortest step start goal 0 u) (safe : Shortest step start goal k w) :
    u.length + k ≤ w.length ∧ w.length ≤ u.length*(k+1) := by
  have h := (zero step start goal).mp plain.1
  refine ⟨length_lower step start goal nt plain safe.1 (Nat.zero_le _),?_⟩
  rw [← stretch_length]
  exact safe.2 _ ((repeat_iff step start goal idem).mpr h)

/-- Equality in the additive bound would force every deletion from
a prefix of length L+1 to give the very same optimal word. -/
theorem unique_strict (idem : Idempotent step) (plain : Shortest step start goal 0 u)
    (long : 2 ≤ u.length)
    (unique : ∀ v, Solves step start goal v → v.length = u.length → v = u)
    (pos : 0 < k) (h : Robust step start goal k w) : u.length + k < w.length := by
  have nt : Nontrivial start goal := by
    apply Classical.byContradiction
    intro no
    have trivial : Solves step start goal [] := by
      intro y s
      exact Classical.byContradiction fun g => no ⟨y,s,g⟩
    have := plain.2 _ ((zero step start goal).mpr trivial)
    simp only [List.length_nil] at this
    omega
  have low := length_lower step start goal nt plain h (Nat.zero_le k)
  by_cases enough : u.length + k < w.length
  · exact enough
  have one : Robust step start goal 1 (w.drop (k-1)) :=
    spend step start goal h (List.drop_sublist _ _) (by rw [List.length_drop]; omega)
  have len : (w.drop (k-1)).length = u.length+1 := by rw [List.length_drop]; omega
  generalize w.drop (k-1) = v at one len
  cases v with
  | nil => contradiction
  | cons a v =>
    cases v with
    | nil => simp only [List.length_cons,List.length_nil] at len; omega
    | cons b v =>
      simp only [List.length_cons] at len
      have left := one (b::v) ((List.Sublist.refl _).cons a) (Nat.le_refl _)
      have right := one (a::v) (((List.Sublist.refl _).cons b).cons₂ a) (Nat.le_refl _)
      have eq := (unique _ left (by simp; omega)).trans (unique _ right (by simp; omega)).symm
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      cases v with
      | nil => simp only [List.length_cons,List.length_nil] at len; omega
      | cons c v =>
        simp only [List.length_cons] at len
        have shorter : Solves step start goal (b::v) := by
          intro x hx
          have y := one (b::b::v) ((((List.Sublist.refl _).cons c).cons₂ b).cons₂ b)
            (Nat.le_refl _) x hx
          unfold Idempotent at idem
          simp only [run,idem] at y
          exact y
        have := plain.2 _ ((zero step start goal).mpr shorter)
        simp only [List.length_cons] at this
        omega

/-! Disjoint mandatory command classes give multiplicative lower
bounds without idempotence. Each class can be attacked separately. -/

def Required (p : C → Bool) :=
  ∀ u, Solves step start goal u → ∃ c ∈ u, p c = true

theorem partition (p : C → Bool) (w : List C) :
    (w.filter p).length + (w.filter fun c => !(p c)).length = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases e : p c <;> simp [e] <;> omega

theorem necessary (h : Robust step start goal k w) (p : C → Bool)
    (req : Required step start goal p) : k+1 ≤ (w.filter p).length := by
  have len := partition p w
  by_cases enough : k+1 ≤ (w.filter p).length
  · exact enough
  have works : Solves step start goal (w.filter fun c => !(p c)) :=
    h _ (List.filter_sublist _) (by omega)
  obtain ⟨c,mem,ok⟩ := req _ works
  simp [ok] at mem

theorem pack (classes : List A) (nd : classes.Nodup) (p : A → C → Bool)
    (sep : ∀ i j c, p i c = true → p j c = true → i = j)
    (counts : ∀ i ∈ classes, n ≤ (w.filter (p i)).length) :
    classes.length*n ≤ w.length := by
  induction classes generalizing w with
  | nil => simp
  | cons i classes ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have len := partition (p i) w
    have hi := counts i (List.mem_cons_self _ _)
    have rest : classes.length*n ≤ (w.filter fun c => !(p i c)).length := by
      apply ih nd
      intro j hj
      have eq : (w.filter fun c => !(p i c)).filter (p j) = w.filter (p j) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro c _
        by_cases ok : p j c = true
        · have ne : p i c ≠ true := fun a => fresh ((sep i j c a ok).symm ▸ hj)
          simp [ok,ne]
        simp [ok]
      rw [eq]
      exact counts _ (List.mem_cons_of_mem _ hj)
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem mandatory (h : Robust step start goal k w)
    (classes : List A) (nd : classes.Nodup) (p : A → C → Bool)
    (sep : ∀ i j c, p i c = true → p j c = true → i = j)
    (req : ∀ i ∈ classes, Required step start goal (p i)) :
    classes.length*(k+1) ≤ w.length :=
  pack classes nd p sep (fun i hi => necessary step start goal h _ (req i hi))

/-! Sharpness on a full box of side two. A signed tilt sets one
coordinate. Indices outside the dimension are harmless no-ops. -/

namespace Box

abbrev State (d : Nat) := Fin d → Bool
abbrev Move := Nat × Bool

def tilt {d : Nat} (x : State d) (cmd : Move) : State d :=
  fun j => if j.val = cmd.1 then cmd.2 else x j

def allOn (d : Nat) (x : State d) := ∀ i, x i = true

def plus (i : Nat) : Move := (i,true)
def sweep (d : Nat) : List Move := (List.range d).map plus

variable {d : Nat}

theorem idempotent : Idempotent (@tilt d) := by
  intro x cmd
  funext i
  unfold tilt
  split <;> simp [*]

theorem set_bit (is : List Nat) (x : State d) (j : Fin d) :
    run tilt x (is.map plus) j = true ↔ j.val ∈ is ∨ x j = true := by
  induction is generalizing x with
  | nil => simp [run]
  | cons i is ih =>
    rw [List.map_cons,run,ih]
    by_cases e : j.val = i
    · simp [tilt,plus,e]
    simp [tilt,plus,e]

theorem solves (d : Nat) : Solves tilt (fun _ => True) (allOn d) (sweep d) := by
  intro x _ j
  exact (set_bit _ _ _).mpr (.inl (List.mem_range.mpr j.isLt))

theorem unset (j : Fin d) (v : List Move) (absent : plus j.val ∉ v)
    (x : State d) (zero : x j = false) : run tilt x v j = false := by
  induction v generalizing x with
  | nil => exact zero
  | cons c v ih =>
    rw [run]
    apply ih (fun a => absent (List.mem_cons_of_mem _ a))
    unfold tilt
    split
    · rename_i e
      cases b : c.2
      · rfl
      have eq : plus j.val = c := by rw [plus,e,← b]
      exact (absent (List.mem_cons.mpr (.inl eq))).elim
    exact zero

def isPlus (i : Nat) (c : Move) := decide (plus i = c)

theorem required (j : Fin d) : Required tilt (fun _ => True) (allOn d) (isPlus j.val) := by
  intro v h
  by_cases a : plus j.val ∈ v
  · exact ⟨_,a,decide_eq_true rfl⟩
  have e := h (fun _ => false) True.intro j
  rw [unset j v a _ rfl] at e
  contradiction

theorem sharp (d k : Nat) :
    Shortest tilt (fun _ => True) (allOn d) k (stretch (k+1) (sweep d)) ∧
    (stretch (k+1) (sweep d)).length = d*(k+1) := by
  have len : (stretch (k+1) (sweep d)).length = d*(k+1) := by
    rw [stretch_length,sweep,List.length_map,List.length_range]
  refine ⟨⟨(repeat_iff _ _ _ idempotent).mpr (solves d),?_⟩,len⟩
  intro v h
  rw [len]
  have sep : ∀ i j c, isPlus i c = true → isPlus j c = true → i = j := by
    intro i j c a b
    exact congrArg Prod.fst ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)
  simpa only [List.length_range] using mandatory _ _ _ h (List.range d) (List.nodup_range _)
    isPlus sep (fun i hi => required ⟨i,List.mem_range.mp hi⟩)

end Box

end BlindTilt
