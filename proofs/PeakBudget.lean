/-!
Peak meters from research/universal/loose_path.md. Time may be any linear order.
There is no bound on the number of pauses, reversals or excursions.
A finite witness alternates high samples with intervening low samples.

The hypotheses below isolate metric and order facts about the tree
and its lift. No topology, geometric realization or continuity theorem
is assumed to follow from these purely order-theoretic statements.
-/
namespace PeakBudget

class Ordered (X : Type) [LE X] where
  total : ∀ x y : X, x ≤ y ∨ y ≤ x
  trans : ∀ {x y z : X}, x ≤ y → y ≤ z → x ≤ z
  anti : ∀ {x y : X}, x ≤ y → y ≤ x → x = y

instance : Ordered Nat := ⟨Nat.le_total,Nat.le_trans,Nat.le_antisymm⟩

variable {T D : Type} [LE T] [Ordered T] [LE D] [Ordered D]
  {s t u v : T} {n m k i j : Nat}

theorem refl (t : T) : t ≤ t := (Ordered.total t t).elim id id

/-- Strict order, with no extra typeclass assumptions. -/
def Before (s t : T) := ¬ t ≤ s

theorem Before.le (h : Before s t) : s ≤ t := (Ordered.total s t).resolve_right h

theorem Before.trans (a : Before s t) (b : Before t u) : Before s u :=
  fun back => a (Ordered.trans b.le back)

abbrev Tests (T : Type) := Bool → T → Prop

def Separate (P : Tests T) := ∀ b t, P b t → P (!b) t → False

def Witness (P : Tests T) (n : Nat) (p l : Nat → T) :=
  (∀ i, i < n → P true (p i)) ∧
  (∀ i, i+1 < n → Before (p i) (l i) ∧ P false (l i) ∧ Before (l i) (p (i+1)))

def AtLeast (P : Tests T) (n : Nat) := ∃ p l, Witness P n p l

def Cap (P : Tests T) (n : Nat) := ∀ k, AtLeast P k → k ≤ n

def NoGain (old new : Tests T) := ∀ k, AtLeast new k → AtLeast old k

variable {P Q R : Tests T}

omit [Ordered T] in
theorem NoGain.cap (h : NoGain P Q) (old : Cap P n) : Cap Q n :=
  fun k samples => old k (h k samples)

omit [Ordered T] in
theorem NoGain.trans (h : NoGain P Q) (g : NoGain Q R) : NoGain P R :=
  fun k samples => h k (g k samples)

omit [Ordered T] in
/-- Original times need only be ordered on successive opposite events. -/
theorem retime (f : Bool → T → T)
    (hit : ∀ b t, Q b t → P b (f b t))
    (order : ∀ b s t, Q b s → Q (!b) t → Before s t → Before (f b s) (f (!b) t)) :
    NoGain P Q := by
  rintro k ⟨p,l,h,g⟩
  refine ⟨fun i => f true (p i),fun i => f false (l i),fun i hi => hit _ _ (h i hi),?_⟩
  intro i hi
  obtain ⟨a,b,c⟩ := g i hi
  exact ⟨order true _ _ (h i (by omega)) b a,hit _ _ b,
    order false _ _ b (h (i+1) hi) c⟩

omit [Ordered T] in
theorem complements (closed : ∀ b t, ¬ P b t → ¬ Q b t) : NoGain P Q :=
  retime (fun _ t => t) (fun b t h =>
    Classical.byContradiction fun absent => closed b t absent h) (fun _ _ _ _ _ h => h)

/-- At a newly created sample move left to an old event. Throughout
    that interval the new trace has the same event. -/
def Restore (P Q : Tests T) :=
  ∀ b t, Q b t → ∃ u, u ≤ t ∧ P b u ∧ ∀ v, u ≤ v → v ≤ t → Q b v

theorem restored (apart : Separate Q) (h : Restore P Q) : NoGain P Q := by
  have choose (bt : Bool × T) : ∃ u, Q bt.1 bt.2 →
      u ≤ bt.2 ∧ P bt.1 u ∧ ∀ v, u ≤ v → v ≤ bt.2 → Q bt.1 v := by
    by_cases yes : Q bt.1 bt.2
    · obtain ⟨u,ok⟩ := h _ _ yes
      exact ⟨u,fun _ => ok⟩
    exact ⟨bt.2,fun bad => (yes bad).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp choose
  refine retime (fun b t => f (b,t)) (fun b t e => (hf (b,t) e).2.1) ?_
  intro b s t x y lt back
  have prior := (hf (b,s) x).1
  exact apart b s x ((hf (!b,t) y).2.2 s (Ordered.trans back prior) lt.le)

/-- An event on the small edge is a down-set or an up-set. This
    includes both open and closed endpoint cuts, empty and full edges. -/
def EndInterval (E : D → Prop) :=
  (∀ x y, y ≤ x → E x → E y) ∨ (∀ x y, x ≤ y → E x → E y)

/-- Local data at a point touched by a terminal-edge truncation. The
    left parent visit is u, and d is distance from that parent. -/
structure CutData (P Q : Tests T) (D : Type) [LE D] (t : T) where
  parent : T
  prior : parent ≤ t
  old : T → D
  now : T → D
  event : Tests D
  interval : ∀ b, EndInterval (event b)
  atParent : old parent ≤ now t
  shorten : now t ≤ old t
  parentHit : ∀ b, event b (old parent) → P b parent
  oldHit : ∀ b, event b (old t) → P b t
  along : ∀ v, parent ≤ v → v ≤ t → ∀ b, Q b v ↔ event b (now v)
  /-- If the sample moved strictly inward, it is at the cut radius.
      All points from the same excursion were clipped at that radius. -/
  bounded : ¬ old t ≤ now t → ∀ v, parent ≤ v → v ≤ t → now v ≤ now t

theorem CutData.replace (c : CutData P Q D t) {b : Bool} (e : Q b t) (new : ¬ P b t) :
    P b c.parent ∧ ∀ v, c.parent ≤ v → v ≤ t → Q b v := by
  have here := (c.along _ c.prior (refl _) b).mp e
  have strict : ¬ c.old t ≤ c.now t := by
    intro le
    exact new (c.oldHit _ ((Ordered.anti c.shorten le) ▸ here))
  rcases c.interval b with down | up
  · refine ⟨c.parentHit _ (down _ _ c.atParent here),?_⟩
    intro v hv vt
    exact (c.along _ hv vt b).mpr (down _ _ (c.bounded strict _ hv vt) here)
  exact (new (c.oldHit _ (up _ _ c.shorten here))).elim

theorem prune (D : Type) [LE D] [Ordered D] (apart : Separate Q)
    (localCut : ∀ t, (∀ b, Q b t → P b t) ∨ Nonempty (CutData P Q D t)) :
    NoGain P Q := by
  apply restored apart
  intro b t hit
  by_cases old : P b t
  · exact ⟨t,refl _,old,fun v lo hi => (Ordered.anti lo hi) ▸ hit⟩
  obtain ⟨c⟩ := (localCut t).resolve_left (fun h => old (h b hit))
  exact ⟨c.parent,c.prior,c.replace hit old⟩

omit [Ordered T] in
theorem many_cuts (P : Nat → Tests T) (n : Nat) (step : ∀ j, j < n → NoGain (P j) (P (j+1))) :
    NoGain (P 0) (P n) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact (ih (fun j hj => step j (by omega))).trans (step n (by omega))

/-- Actual clipping at a common radius, expressed by order to avoid
    requiring any particular numeric representation of the distances. -/
def Clipped (radius x y : D) := y ≤ radius ∧ y ≤ x ∧ (y = radius ∨ y = x)

theorem terminal (D : Type) [LE D] [Ordered D] (apart : Separate Q)
    (localCut : ∀ t, (∀ b, Q b t → P b t) ∨
      ∃ u : T, u ≤ t ∧ ∃ (depth now : T → D) (radius : D) (E : Tests D),
        (∀ b, EndInterval (E b)) ∧ depth u ≤ radius ∧
        (∀ v, u ≤ v → v ≤ t → depth u ≤ depth v ∧ Clipped radius (depth v) (now v) ∧
          ∀ b, (P b v ↔ E b (depth v)) ∧ (Q b v ↔ E b (now v)))) :
    NoGain P Q := by
  apply prune D apart
  intro t
  rcases localCut t with unchanged | ⟨u,ut,d,f,r,E,interval,base,along⟩
  · exact .inl unchanged
  have tip := along t ut (refl t)
  have parent := along u (refl u) ut
  refine .inr ⟨⟨u,ut,d,f,E,interval,?_,tip.2.1.2.1,
    fun b => (parent.2.2 b).1.mpr,fun b => (tip.2.2 b).1.mpr,
    fun v lo hi b => ((along v lo hi).2.2 b).2,?_⟩⟩
  · rcases tip.2.1.2.2 with cut | no
    · exact cut.symm ▸ base
    exact no.symm ▸ tip.1
  intro strict v lo hi
  rw [tip.2.1.2.2.resolve_right (fun eq => strict (eq ▸ refl _))]
  exact (along v lo hi).2.1.1

/-! Sliding maxima on arbitrary advancing windows. Even arbitrary
    choices among tied maxima preserve the strict order of opposite hits. -/

structure Sweep (T D : Type) [LE T] [LE D] where
  old : T → D
  now : T → D
  left : T → T
  right : T → T
  leftMono : ∀ s t, s ≤ t → left s ≤ left t
  rightMono : ∀ s t, s ≤ t → right s ≤ right t
  arg : T → T
  inside : ∀ t, left t ≤ arg t ∧ arg t ≤ right t
  value : ∀ t, old (arg t) = now t
  maximum : ∀ t u, left t ≤ u → u ≤ right t → old u ≤ now t

theorem Sweep.tie (w : Sweep T D) (st : s ≤ t) (back : w.arg t ≤ w.arg s) :
    w.now s = w.now t := by
  apply Ordered.anti
  · rw [← w.value s]
    exact w.maximum t _ (Ordered.trans (w.inside t).1 back)
      (Ordered.trans (w.inside s).2 (w.rightMono _ _ st))
  rw [← w.value t]
  exact w.maximum s _ (Ordered.trans (w.leftMono _ _ st) (w.inside t).1)
    (Ordered.trans back (w.inside s).2)

def read (E : Tests D) (h : T → D) : Tests T := fun b t => E b (h t)

theorem sliding (w : Sweep T D) (E : Tests D) (apart : Separate E) :
    NoGain (read E w.old) (read E w.now) := by
  refine retime (fun _ => w.arg) ?_ ?_
  · intro b t h
    change E b (w.old (w.arg t))
    rw [w.value]
    exact h
  intro b s t a c lt back
  exact apart b _ a ((w.tie lt.le back).symm ▸ (show E (!b) (w.now t) from c))

theorem collapse (stages : Nat → Tests T) (n : Nat)
    (closed : ∀ b t, ¬ P b t → ¬ stages 0 b t)
    (cuts : ∀ j, j < n → NoGain (stages j) (stages (j+1)))
    (w : Sweep T D) (E : Tests D) (apart : Separate E)
    (last : stages n = read E w.old) :
    NoGain P (read E w.now) := by
  have pre := (complements closed).trans (many_cuts stages n cuts)
  rw [last] at pre
  exact pre.trans (sliding w E apart)

/-! Signed walks. Each generator denotes a particular oriented edge.
    Prices and labels forget its orientation. -/
variable {A C : Type}

abbrev Step (A : Type) := A × Bool
abbrev Walk (A : Type) := List (Step A)

def names (w : Walk A) (test : A → Bool) (i : Nat) : Bool :=
  match w[i]? with
  | some (e,_) => test e
  | none => false

def rank (selected : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => rank selected i + if selected i then 1 else 0

def count (test : A → Bool) (w : Walk A) := rank (names w test) w.length

variable {f : Nat → Bool}

theorem rank_mono (f : Nat → Bool) (le : i ≤ j) : rank f i ≤ rank f j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; omega

theorem rank_lt (hi : i < j) (hit : f i = true) : rank f i < rank f j := by
  have h := rank_mono f hi
  rw [rank,if_pos hit] at h
  exact h

theorem rank_onto (h : j < rank f n) :
    ∃ i, i < n ∧ f i = true ∧ rank f i = j := by
  induction n with
  | zero => simp [rank] at h
  | succ n ih =>
    by_cases old : j < rank f n
    · obtain ⟨i,hi,hit,eq⟩ := ih old
      exact ⟨i,by omega,hit,eq⟩
    rw [rank] at h
    split at h
    · exact ⟨n,by omega,by assumption,by omega⟩
    omega

theorem select_indices (f : Nat → Bool) (n : Nat) :
    ∃ index : Nat → Nat,
      (∀ j, j < rank f n → index j < n ∧ f (index j) = true) ∧
      (∀ i j, i < j → j < rank f n → index i < index j) := by
  have choose (j : Nat) : ∃ i, j < rank f n →
      i < n ∧ f i = true ∧ rank f i = j := by
    by_cases h : j < rank f n
    · obtain ⟨i,hit⟩ := rank_onto h
      exact ⟨i,fun _ => hit⟩
    exact ⟨0,fun bad => (h bad).elim⟩
  obtain ⟨index,ok⟩ := Classical.skolem.mp choose
  refine ⟨index,fun j hj => ⟨(ok j hj).1,(ok j hj).2.1⟩,?_⟩
  intro i j ij hj
  apply Nat.lt_of_not_ge
  intro le
  have bad := rank_mono f le
  rw [(ok j hj).2.2,(ok i (by omega)).2.2] at bad
  omega

/-- Even positions represent low neighborhoods of the seats. Odd
    positions represent the intervening peaks. An arbitrary play need
    only visit these positions in order once. -/
structure Visits (P : Tests T) (f : Nat → Bool) (n : Nat) where
  atTime : Nat → T
  order : ∀ i j, i < j → j ≤ 2*n → Before (atTime i) (atTime j)
  peak : ∀ i, i < n → f i = true → P true (atTime (2*i+1))
  low : ∀ i, i ≤ n → P false (atTime (2*i))

omit [Ordered T] in
theorem forced (v : Visits P f n) : AtLeast P (rank f n) := by
  obtain ⟨ix,ok,asc⟩ := select_indices f n
  refine ⟨fun j => v.atTime (2*ix j+1),fun j => v.atTime (2*ix (j+1)),
    fun i hi => v.peak _ (ok i hi).1 (ok i hi).2,?_⟩
  intro i hi
  have := asc i (i+1) (by omega) hi
  have := (ok (i+1) hi).1
  exact ⟨v.order _ _ (by omega) (by omega),v.low _ (by omega),v.order _ _ (by omega) (by omega)⟩

/-- On a nondecreasing traversal the phase never decreases. It need
    only be defined consistently at event times. -/
structure Traversal (P : Tests T) (f : Nat → Bool) (n : Nat) where
  phase : T → Nat
  order : ∀ s t, s ≤ t → phase s ≤ phase t
  peak : ∀ t, P true t → ∃ i, i < n ∧ f i = true ∧ phase t = 2*i+1
  low : ∀ t, P false t → ∃ i, phase t = 2*i

theorem no_extra (v : Traversal P f n) : Cap P (rank f n) := by
  rintro k ⟨p,l,h,g⟩
  have bound (i : Nat) (hi : i < k) :
      ∃ a, a < n ∧ f a = true ∧ v.phase (p i) = 2*a+1 ∧ i ≤ rank f a := by
    induction i with
    | zero =>
      obtain ⟨a,ha,hit,eq⟩ := v.peak _ (h _ hi)
      exact ⟨a,ha,hit,eq,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨a,_,hit,eq,le⟩ := ih (by omega)
      obtain ⟨s,low,t⟩ := g i hi
      obtain ⟨u,lower⟩ := v.low _ low
      obtain ⟨b,hb,hb',eq'⟩ := v.peak _ (h _ hi)
      have := v.order _ _ s.le
      have := v.order _ _ t.le
      have asc : a < b := by omega
      have := rank_lt asc hit
      exact ⟨b,hb,hb',eq',by omega⟩
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨a,ha,hit,_,le⟩ := bound k (by omega)
    exact Nat.lt_of_le_of_lt le (rank_lt ha hit)

theorem exact_cap (vis : Visits P f n) (tr : Traversal P f n) (k : Nat) :
    Cap P k ↔ rank f n ≤ k :=
  ⟨fun cap => cap _ (forced vis),fun le j hit => Nat.le_trans (no_extra tr j hit) le⟩

/-- Meters can select single labels, unions of labels or all edges.
A budget may constrain any number of these counts simultaneously. -/
abbrev Budget (A : Type) := (A → Bool) → Nat → Prop

def Affordable (B : Budget A) (w : Walk A) :=
  ∀ test k, B test k → count test w ≤ k

def Within (B : Budget A) (obs : (A → Bool) → Tests T) :=
  ∀ test k, B test k → Cap (obs test) k

/-- Given just the ordered visits in a lifted endpoint class and one
    nondecreasing representative, test that whole class at all budgets.
    No finiteness of the family of plays or of the event times is needed. -/
theorem class_budget {X : Type} (w : Walk A) (obs : X → (A → Bool) → Tests T)
    (vis : ∀ x test, Nonempty (Visits (obs x test) (names w test) w.length))
    (canonical : ∃ x, ∀ test, Nonempty (Traversal (obs x test) (names w test) w.length))
    (B : Budget A) : (∃ x, Within B (obs x)) ↔ Affordable B w := by
  constructor
  · rintro ⟨x,ok⟩ test k meter
    obtain ⟨v⟩ := vis x test
    exact ok test k meter _ (forced v)
  intro ok
  obtain ⟨x,tr⟩ := canonical
  refine ⟨x,?_⟩
  intro test k meter j hit
  obtain ⟨v⟩ := tr test
  exact Nat.le_trans (no_extra v j hit) (ok test k meter)

/-! A discrete version with no assumptions on ordered visits:
arbitrary edge walks, their inverse cancellations and the exact
connectedness test for elementary changes under a simultaneous cap. -/

def flip (x : Step A) : Step A := (x.1,!x.2)

theorem involution (x : Step A) : flip (flip x) = x := by simp [flip]

theorem rank_shift (f : Nat → Bool) (n : Nat) :
    rank f (n+1) = (if f 0 then 1 else 0) + rank (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [rank,ih,rank]
    exact Nat.add_assoc _ _ _

theorem count_cons (test : A → Bool) (x : Step A) (w : Walk A) :
    count test (x::w) = (if test x.1 then 1 else 0) + count test w := by
  have shift : (fun i => names (x::w) test (i+1)) = names w test := by
    funext i
    simp only [names,List.getElem?_cons_succ]
  unfold count
  rw [List.length_cons,rank_shift,shift]
  simp [names]

theorem count_append (test : A → Bool) (u w : Walk A) :
    count test (u ++ w) = count test u + count test w := by
  induction u with
  | nil => change count test w = 0 + count test w; simp
  | cons x xs ih =>
    change count test (x::(xs ++ w)) = count test (x::xs) + count test w
    rw [count_cons,count_cons test x xs,ih,Nat.add_assoc]

theorem count_all (w : Walk A) : count (fun _ => true) w = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [count_cons,ih,Nat.add_comm]

inductive Erase : Walk A → Walk A → Prop
  | pair (u v : Walk A) (x : Step A) : Erase (u ++ x::flip x::v) (u ++ v)

variable {p q w : Walk A} {x : Step A} {B : Budget A}

theorem Erase.cons (h : Erase p q) (x : Step A) : Erase (x::p) (x::q) := by
  cases h with
  | pair u v a => exact .pair (x::u) v a

theorem Erase.decreases (h : Erase p q) (test : A → Bool) :
    count test p = count test q ∨ count test p = count test q + 2 := by
  cases h with
  | pair u v a =>
    rw [count_append,count_append]
    simp only [count_cons,flip]
    cases test a.1 <;> simp <;> omega

theorem Erase.cheaper (h : Erase p q) (ok : Affordable B p) : Affordable B q := by
  intro test k meter
  have := ok test k meter
  have := h.decreases test
  omega

inductive Shrink : Walk A → Walk A → Prop
  | same (p) : Shrink p p
  | step {p q w} : Erase p q → Shrink q w → Shrink p w

theorem Shrink.cons (h : Shrink p q) (x : Step A) : Shrink (x::p) (x::q) := by
  induction h with
  | same => exact .same _
  | step e _ ih => exact .step (e.cons x) ih

theorem Shrink.trans (h : Shrink p q) (g : Shrink q w) : Shrink p w := by
  induction h with
  | same => exact g
  | step e _ ih => exact .step e (ih g)

theorem Shrink.cheaper (h : Shrink p q) (ok : Affordable B p) : Affordable B q := by
  induction h with
  | same => exact ok
  | step e _ ih => exact ih (e.cheaper ok)

def Clear (x : Step A) : Walk A → Prop
  | [] => True
  | y::_ => flip x ≠ y

def Reduced : Walk A → Prop
  | [] => True
  | x::w => Clear x w ∧ Reduced w

section Normalization
variable [DecidableEq A]

def push (x : Step A) : Walk A → Walk A
  | [] => [x]
  | y::w => if flip x = y then w else x::y::w

def reduce : Walk A → Walk A
  | [] => []
  | x::w => push x (reduce w)

theorem pushed (x : Step A) (h : Reduced w) : Reduced (push x w) := by
  cases w with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons y w =>
    rw [push]
    split
    · exact h.2
    exact ⟨by assumption,h⟩

theorem normalized (w : Walk A) : Reduced (reduce w) := by
  induction w with
  | nil => exact True.intro
  | cons x w ih => exact pushed x ih

theorem fixed (h : Reduced w) : reduce w = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [reduce,ih h.2]
    cases w with
    | nil => rfl
    | cons y u => exact if_neg h.1

theorem push_flip (x : Step A) (h : Reduced w) : push x (push (flip x) w) = w := by
  cases w with
  | nil => simp [push]
  | cons y w =>
    by_cases eq : x = y
    · subst y
      simp only [push,involution,if_true]
      cases w with
      | nil => rfl
      | cons z w => exact if_neg h.1
    simp [push,involution,eq]

theorem prefix_eq (u : Walk A) (eq : reduce p = reduce q) :
    reduce (u ++ p) = reduce (u ++ q) := by
  induction u with
  | nil => exact eq
  | cons x u ih => exact congrArg (push x) ih

theorem unchanged (e : Erase p q) : reduce p = reduce q := by
  cases e with
  | pair u v x => exact prefix_eq u (push_flip x (normalized v))

theorem pushes (x : Step A) (w : Walk A) : Shrink (x::w) (push x w) := by
  cases w with
  | nil => exact .same _
  | cons y w =>
    rw [push]
    split
    · rename_i inv
      subst y
      exact .step (.pair [] w x) (.same _)
    exact .same _

theorem prune_walk (w : Walk A) : Shrink w (reduce w) := by
  induction w with
  | nil => exact .same _
  | cons x w ih => exact (ih.cons x).trans (pushes x _)

end Normalization

/-! Edge identities matter. A loop and its reversal have opposite signs.
    Different parallel edges are different elements of A. -/

variable {V : Type}

structure Graph (A V : Type) where
  src : A → V
  dst : A → V

namespace Graph

variable (G : Graph A V) (a b : V)

def beginAt (x : Step A) := if x.2 then G.src x.1 else G.dst x.1
def endAt (x : Step A) := if x.2 then G.dst x.1 else G.src x.1

def Path (a b : V) : Walk A → Prop
  | [] => a = b
  | x::p => G.beginAt x = a ∧ Path (G.endAt x) b p

theorem flip_begin (x : Step A) : G.beginAt (flip x) = G.endAt x := by
  cases x with | mk _ d => cases d <;> rfl

theorem flip_end (x : Step A) : G.endAt (flip x) = G.beginAt x := by
  cases x with | mk _ d => cases d <;> rfl

theorem erase_path (h : Erase p q) (path : G.Path a b p) : G.Path a b q := by
  cases h with
  | pair u v x =>
    induction u generalizing a with
    | nil =>
      change G.Path a b (x::flip x::v) at path
      have rest := path.2.2
      rw [flip_end,path.1] at rest
      exact rest
    | cons y u ih =>
      exact ⟨path.1,ih _ path.2⟩

theorem shrink_path (h : Shrink p q) (path : G.Path a b p) : G.Path a b q := by
  induction h with
  | same => exact path
  | step e _ ih => exact ih (G.erase_path a b e path)

def Allowed (B : Budget A) (w : Walk A) := G.Path a b w ∧ Affordable B w

variable {G : Graph A V} {a b : V}

theorem Allowed.down (ok : G.Allowed a b B p) (e : Erase p q) : G.Allowed a b B q :=
  ⟨G.erase_path _ _ e ok.1,e.cheaper ok.2⟩

theorem Allowed.relax {L : Budget A} (ok : G.Allowed a b B p)
    (weaker : ∀ test k, L test k → ∃ m, B test m ∧ m ≤ k) : G.Allowed a b L p := by
  refine ⟨ok.1,?_⟩
  intro test k new
  obtain ⟨m,old,le⟩ := weaker test k new
  exact Nat.le_trans (ok.2 test m old) le

/-- Discrete connectivity via elementary edits. Every walk, including
    both sides of each edit, must satisfy every budget and the endpoints. -/
inductive Connected (G : Graph A V) (a b : V) (B : Budget A) : Walk A → Walk A → Prop
  | stay {p} : G.Allowed a b B p → Connected G a b B p p
  | cancel {p q} : G.Allowed a b B p → Erase p q → Connected G a b B p q
  | symm {p q} : Connected G a b B p q → Connected G a b B q p
  | trans {p q w} : Connected G a b B p q → Connected G a b B q w → Connected G a b B p w

theorem connect_down (ok : G.Allowed a b B p) (h : Shrink p q) :
    G.Connected a b B p q := by
  induction h with
  | same => exact .stay ok
  | step e _ ih => exact .trans (.cancel ok e) (ih (ok.down e))

variable [DecidableEq A]

theorem reduced_path (ok : G.Allowed a b B p) : G.Allowed a b B (reduce p) :=
  ⟨G.shrink_path _ _ (prune_walk p) ok.1,(prune_walk p).cheaper ok.2⟩

theorem connected_iff : G.Connected a b B p q ↔
    G.Allowed a b B p ∧ G.Allowed a b B q ∧ reduce p = reduce q := by
  constructor
  · intro h
    induction h with
    | stay ok => exact ⟨ok,ok,rfl⟩
    | cancel ok e => exact ⟨ok,ok.down e,unchanged e⟩
    | symm _ ih => exact ⟨ih.2.1,ih.1,ih.2.2.symm⟩
    | trans _ _ left right => exact ⟨left.1,right.2.1,left.2.2.trans right.2.2⟩
  rintro ⟨hp,hq,eq⟩
  have l := connect_down hp (prune_walk p)
  rw [eq] at l
  exact .trans l (.symm (connect_down hq (prune_walk q)))

theorem canonical (ok : G.Allowed a b B p) :
    Reduced (reduce p) ∧ G.Connected a b B p (reduce p) ∧
    ∀ q, Reduced q → G.Connected a b B p q → q = reduce p := by
  refine ⟨normalized _,connect_down ok (prune_walk _),?_⟩
  intro q red h
  exact (fixed red).symm.trans ((connected_iff.mp h).2.2.symm)

/-- Loosening the caps neither deletes nor merges old components. -/
theorem persistent {L : Budget A} (hp : G.Allowed a b B p) (hq : G.Allowed a b B q)
    (weaker : ∀ test k, L test k → ∃ m, B test m ∧ m ≤ k) :
    G.Connected a b L p q ↔ G.Connected a b B p q := by
  rw [connected_iff,connected_iff]
  exact ⟨fun h => ⟨hp,hq,h.2.2⟩,fun h =>
    ⟨hp.relax weaker,hq.relax weaker,h.2.2⟩⟩

theorem affordable_class (path : G.Path a b p) :
    (∃ q, G.Allowed a b B q ∧ reduce q = reduce p) ↔ Affordable B (reduce p) := by
  constructor
  · rintro ⟨q,ok,eq⟩
    rw [← eq]
    exact (reduced_path ok).2
  intro fit
  exact ⟨reduce p,⟨G.shrink_path _ _ (prune_walk p) path,fit⟩,fixed (normalized p)⟩

end Graph

/-! The canonical peak trace of a walk and arbitrary pauses on that
trace. Even phases are seats, odd phases the marked peaks. An
unselected peak contributes to neither event for the chosen meter. -/

def samples (w : Walk A) (test : A → Bool) : Tests Nat
  | true,t => ∃ i, i < w.length ∧ names w test i = true ∧ t = 2*i+1
  | false,t => ∃ i, i ≤ w.length ∧ t = 2*i

theorem sample_separate (w : Walk A) (test : A → Bool) : Separate (samples w test) := by
  intro b t hit other
  cases b <;> simp only [Bool.not_false,Bool.not_true,samples] at hit other
  · obtain ⟨_,_,_⟩ := hit
    obtain ⟨_,_,_,_⟩ := other
    omega
  obtain ⟨_,_,_,_⟩ := hit
  obtain ⟨_,_,_⟩ := other
  omega

omit [Ordered T] in
/-- A play which visits every phase in order may have further
    reversals between these visits and even outside the sampled range. -/
theorem sample_visits (w : Walk A) (test : A → Bool) (phase : T → Nat)
    (visit : Nat → T) (asc : ∀ i j, i < j → j ≤ 2*w.length → Before (visit i) (visit j))
    (onto : ∀ i, i ≤ 2*w.length → phase (visit i) = i) :
    Nonempty (Visits (read (samples w test) phase) (names w test) w.length) := by
  refine ⟨⟨visit,asc,?_,?_⟩⟩
  · exact fun i hi hit => ⟨i,hi,hit,onto _ (by omega)⟩
  exact fun i hi => ⟨i,hi,onto _ (by omega)⟩

omit [Ordered T] in
theorem sample_traversal (w : Walk A) (test : A → Bool) (phase : T → Nat)
    (mono : ∀ s t, s ≤ t → phase s ≤ phase t) :
    Nonempty (Traversal (read (samples w test) phase) (names w test) w.length) := by
  refine ⟨⟨phase,mono,fun _ h => h,?_⟩⟩
  rintro t ⟨i,_,eq⟩
  exact ⟨i,eq⟩

theorem with_pauses (B : Budget A) (w : Walk A) (phase : T → Nat)
    (mono : ∀ s t, s ≤ t → phase s ≤ phase t)
    (onto : ∀ i, i ≤ 2*w.length → ∃ t, phase t = i) :
    Within B (fun test => read (samples w test) phase) ↔ Affordable B w := by
  have choose (i : Nat) : ∃ t, i ≤ 2*w.length → phase t = i := by
    by_cases le : i ≤ 2*w.length
    · obtain ⟨t,h⟩ := onto i le
      exact ⟨t,fun _ => h⟩
    obtain ⟨t,_⟩ := onto 0 (Nat.zero_le _)
    exact ⟨t,fun h => (le h).elim⟩
  obtain ⟨visit,eq⟩ := Classical.skolem.mp choose
  have order (i j) (lt : i < j) (hi : j ≤ 2*w.length) : Before (visit i) (visit j) := by
    intro back
    have := mono _ _ back
    rw [eq j hi,eq i (by omega)] at this
    omega
  have exactMeter (test : A → Bool) (k : Nat) :
      Cap (read (samples w test) phase) k ↔ count test w ≤ k := by
    obtain ⟨vis⟩ := sample_visits w test phase visit order eq
    obtain ⟨tr⟩ := sample_traversal w test phase mono
    exact exact_cap vis tr k
  exact ⟨fun h test k hk => (exactMeter test k).mp (h test k hk),
    fun h test k hk => (exactMeter test k).mpr (h test k hk)⟩

theorem sample_budget (B : Budget A) (w : Walk A) :
    Within B (samples w) ↔ Affordable B w :=
  with_pauses B w (fun i : Nat => i) (fun _ _ le => le) (fun i _ => ⟨i,rfl⟩)

theorem Shrink.even (h : Shrink p q) (test : A → Bool) :
    ∃ d, count test p = count test q + 2*d := by
  induction h with
  | same => exact ⟨0,by omega⟩
  | step e _ ih =>
    obtain ⟨d,eq⟩ := ih
    rcases e.decreases test with free | charged
    · exact ⟨d,by omega⟩
    exact ⟨d+1,by omega⟩

theorem reduced_scores [DecidableEq A] (w : Walk A) (test : A → Bool) :
    ∃ d, count test w = count test (reduce w) + 2*d :=
  (prune_walk w).even test

theorem discrete_class [DecidableEq A] {G : Graph A V} {a b : V}
    (path : G.Path a b p) (B : Budget A) :
    (∃ q, G.Path a b q ∧ Within B (samples q) ∧ reduce q = reduce p) ↔
      Within B (samples (reduce p)) := by
  simp only [sample_budget]
  rw [← Graph.affordable_class path]
  exact ⟨fun ⟨q,h,c,e⟩ => ⟨q,⟨h,c⟩,e⟩,fun ⟨q,h,e⟩ => ⟨q,h.1,h.2,e⟩⟩

/-- The clipped stages and the sliding stage together supply a lower
    bound without needing to choose visits on the uncorrected play.
    The last sweep traverses the geodesic, so each selected peak is
    witnessed, irrespective of how many reversals the raw play had. -/
theorem sweep_floor (w : Walk A) (test : A → Bool) (stages : Nat → Tests T) (n : Nat)
    (closed : ∀ b t, ¬ P b t → ¬ stages 0 b t)
    (cuts : ∀ j, j < n → NoGain (stages j) (stages (j+1)))
    (s : Sweep T Nat) (last : stages n = read (samples w test) s.old)
    (mono : ∀ a b, a ≤ b → s.now a ≤ s.now b)
    (full : ∀ i, i ≤ 2*w.length → ∃ t, s.now t = i)
    (limit : Cap P k) : count test w ≤ k := by
  have h := collapse stages n closed cuts s _ (sample_separate w test) last
  let B : Budget A := fun f d => f = test ∧ d = k
  have ok : Within B (fun f => read (samples w f) s.now) := by
    rintro f d ⟨rfl,rfl⟩
    exact h.cap limit
  exact (with_pauses B w s.now mono full).mp ok test k ⟨rfl,rfl⟩

/-! Two distinct directed transitions of the same command: from each
    Boolean seat to its opposite, each with its own formal inverse. -/
namespace Exchange

def graph : Graph Bool Bool := ⟨id,Bool.not⟩

def arrow (a d : Bool) : Step Bool := (if d then a else !a,d)

def drive (a d : Bool) : Nat → Walk Bool
  | 0 => []
  | n+1 => arrow a d :: drive (!a) d n

theorem begin_arrow (a d : Bool) : graph.beginAt (arrow a d) = a := by
  cases a <;> cases d <;> rfl

theorem end_arrow (a d : Bool) : graph.endAt (arrow a d) = !a := by
  cases a <;> cases d <;> rfl

theorem outgoing {x : Step Bool} {a : Bool} (h : graph.beginAt x = a) :
    x = arrow a x.2 := by
  subst a
  obtain ⟨i,d⟩ := x
  cases i <;> cases d <;> rfl

theorem length (a d : Bool) (n : Nat) : (drive a d n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [drive,ih]

theorem destination (a b d : Bool) (n : Nat) :
    graph.Path a b (drive a d n) ↔ b = if n%2 = 1 then !a else a := by
  induction n generalizing a with
  | zero => simp [drive,Graph.Path,eq_comm]
  | succ n ih =>
    simp only [drive,Graph.Path,begin_arrow,end_arrow,true_and,ih,Bool.not_not]
    split <;> split <;> first | rfl | omega

theorem clear_iff (a d e : Bool) (w : Walk Bool) :
    Clear (arrow a d) (arrow (!a) e::w) ↔ d = e := by
  cases a <;> cases d <;> cases e <;> simp [Clear,arrow,flip]

theorem reduced (a d : Bool) (n : Nat) : Reduced (drive a d n) := by
  induction n generalizing a with
  | zero => exact True.intro
  | succ n ih =>
    refine ⟨?_,ih _⟩
    cases n with
    | zero => exact True.intro
    | succ n => exact (clear_iff _ _ _ _).mpr rfl

theorem directions (a b : Bool) (w : Walk Bool) (h : graph.Path a b w) (r : Reduced w) :
    ∃ d, w = drive a d w.length := by
  induction w generalizing a with
  | nil => exact ⟨false,rfl⟩
  | cons x w ih =>
    have eq := outgoing h.1
    have rest := h.2
    rw [eq,end_arrow] at rest
    obtain ⟨d,tail⟩ := ih _ rest r.2
    refine ⟨x.2,?_⟩
    rw [List.length_cons,drive]
    rw [List.cons.injEq]
    refine ⟨eq,?_⟩
    cases w with
    | nil => rfl
    | cons y v =>
      have next := r.1
      rw [eq,tail,List.length_cons,drive] at next
      rw [(clear_iff _ _ _ _).mp next]
      exact tail

theorem distinct (a : Bool) (n : Nat) : drive a true (n+1) ≠ drive a false (n+1) := by
  simp [drive,arrow]

/-- Exactly two new reduced representatives at positive odd total
    counts, none at even counts. Earlier representatives persist. -/
theorem odd_classes (a : Bool) (w : Walk Bool) (n : Nat) :
    graph.Path a (!a) w ∧ Reduced w ∧ count (fun _ => true) w = n ↔
    n%2 = 1 ∧ ∃ d, w = drive a d n := by
  rw [count_all]
  constructor
  · rintro ⟨ok,r,rfl⟩
    obtain ⟨d,eq⟩ := directions _ _ w ok r
    refine ⟨?_,d,eq⟩
    have h := (destination a (!a) d w.length).mp (eq ▸ ok)
    split at h
    · assumption
    cases a <;> contradiction
  rintro ⟨odd,d,rfl⟩
  exact ⟨(destination _ _ _ _).mpr (by simp [odd]),reduced _ _ _,length _ _ _⟩

end Exchange
end PeakBudget
