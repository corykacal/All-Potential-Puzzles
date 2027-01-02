/-!
The exact number of slots for a finite move limit, research/boards/delay_slots.md.
Append to DelayProfile.lean.

A rule is a machine in which some moves are missing, and a missing move loses for
good. Buttons are permutations of slots, so nothing is ever missing. The puzzle has
one start and one winning slot, and only words of at most N presses are tried. How
many slots make the buttons win on the same words as the rule?

DelayProfile.lean settles the matter for given lists of times. Here those lists come
from the rule. Every button machine contains the whole rule, its further slots obey
the matching conditions, and a matching gives a button machine.
-/
namespace DelaySlots
open DelayProfile (count Fits Matching Realizes DataOK cost totals expand)

variable {A : Type}

/-- A machine in which moves may be missing. Equal letters never join two states. -/
structure Rule (A : Type) where
  State : Type
  all : List State
  nodup : all.Nodup
  every : ∀ q, q ∈ all
  start : State
  goal : State
  move : A → State → Option State
  single : ∀ a q q' j, move a q = some j → move a q' = some j → q = q'

def Rule.run (R : Rule A) : R.State → List A → Option R.State
  | q, [] => some q
  | q, a::w => match R.move a q with
    | some j => R.run j w
    | none => none

def Rule.Wins (R : Rule A) (w : List A) : Prop := R.run R.start w = some R.goal

/-- Slots and buttons. Every button is a permutation. -/
structure Buttons (A : Type) where
  Slot : Type
  all : List Slot
  nodup : all.Nodup
  every : ∀ x, x ∈ all
  start : Slot
  goal : Slot
  press : A → Slot → Slot
  undo : A → Slot → Slot
  undo_press : ∀ a x, undo a (press a x) = x
  press_undo : ∀ a x, press a (undo a x) = x

def Buttons.run (M : Buttons A) : M.Slot → List A → M.Slot
  | x, [] => x
  | x, a::w => M.run (M.press a x) w

def Buttons.Wins (M : Buttons A) (w : List A) : Prop := M.run M.start w = M.goal

/-- The buttons win on the same words of at most N letters. -/
def Agrees (M : Buttons A) (R : Rule A) (N : Nat) : Prop :=
  ∀ w : List A, w.length ≤ N → (M.Wins w ↔ R.Wins w)

/-- Every state and every move of the rule occurs on a winning word of at most N letters. -/
structure Trim (R : Rule A) (N : Nat) : Prop where
  states : ∀ q, ∃ u v, R.run R.start u = some q ∧ R.run q v = some R.goal ∧
    u.length + v.length ≤ N
  moves : ∀ a q j, R.move a q = some j → ∃ u v, R.run R.start u = some q ∧
    R.run j v = some R.goal ∧ u.length + 1 + v.length ≤ N

/-- Shortest distances from the start and to the goal, and the room that they leave. -/
structure Times (R : Rule A) (N : Nat) (p t : R.State → Nat) : Prop where
  reach : ∀ q, ∃ u, R.run R.start u = some q ∧ u.length = p q
  near : ∀ q u, R.run R.start u = some q → p q ≤ u.length
  leave : ∀ q, ∃ v, R.run q v = some R.goal ∧ v.length = t q
  last : ∀ q v, R.run q v = some R.goal → t q ≤ v.length
  states : ∀ q, p q + t q ≤ N
  moves : ∀ a q j, R.move a q = some j → p q + 1 + t j ≤ N

/-! ## Words -/

theorem Rule.run_append (R : Rule A) (q : R.State) (u v : List A) :
    R.run q (u ++ v) = (R.run q u).bind fun j => R.run j v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    show (match R.move a q with | some j => R.run j (u ++ v) | none => none) = _
    rw [Rule.run]
    cases R.move a q with
    | none => rfl
    | some j => exact ih j

theorem Rule.run_cons (R : Rule A) {a : A} {q j : R.State} (h : R.move a q = some j) (w : List A) :
    R.run q (a::w) = R.run j w := by rw [Rule.run,h]

theorem Rule.run_split (R : Rule A) {q g : R.State} {u v : List A}
    (h : R.run q (u ++ v) = some g) : ∃ j, R.run q u = some j ∧ R.run j v = some g := by
  rw [Rule.run_append] at h
  cases e : R.run q u with
  | none => rw [e] at h; exact nomatch h
  | some j => rw [e] at h; exact ⟨j,rfl,h⟩

theorem Rule.run_join (R : Rule A) {q j g : R.State} {u v : List A}
    (h : R.run q u = some j) (k : R.run j v = some g) : R.run q (u ++ v) = some g := by
  rw [Rule.run_append,h]
  exact k

/-- Words can be read backwards in one way only. -/
theorem Rule.back (R : Rule A) {q q' g : R.State} {v : List A}
    (h : R.run q v = some g) (k : R.run q' v = some g) : q = q' := by
  induction v generalizing q q' with
  | nil => exact Option.some.inj (h.trans k.symm)
  | cons a v ih =>
    rw [Rule.run] at h k
    cases e : R.move a q with
    | none => rw [e] at h; exact nomatch h
    | some j =>
      cases f : R.move a q' with
      | none => rw [f] at k; exact nomatch k
      | some j' =>
        rw [e] at h
        rw [f] at k
        cases ih h k
        exact R.single a q q' j e f

theorem Buttons.run_append (M : Buttons A) (x : M.Slot) (u v : List A) :
    M.run x (u ++ v) = M.run (M.run x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem Buttons.press_inj (M : Buttons A) {a : A} {x y : M.Slot} (h : M.press a x = M.press a y) :
    x = y := by rw [← M.undo_press a x,h,M.undo_press]

theorem Buttons.back (M : Buttons A) {x y : M.Slot} {v : List A} (h : M.run x v = M.run y v) :
    x = y := by
  induction v generalizing x y with
  | nil => exact h
  | cons a v ih => exact M.press_inj (ih h)

/-- A trimmed rule has shortest distances with the room that is needed. -/
theorem times {R : Rule A} {N : Nat} (trim : Trim R N) : ∃ p t, Times R N p t := by
  have least : ∀ {P : Nat → Prop}, (∃ n, P n) → ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
    intro P h
    obtain ⟨n,hn⟩ := h
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases y : ∃ m, m < n ∧ P m
      · obtain ⟨m,lt,hm⟩ := y
        exact ih m lt hm
      exact ⟨n,hn,fun m hm => Nat.le_of_not_lt fun lt => y ⟨m,lt,hm⟩⟩
  have one : ∀ q, ∃ n, (∃ u, R.run R.start u = some q ∧ u.length = n) ∧
      ∀ m, (∃ u, R.run R.start u = some q ∧ u.length = m) → n ≤ m := fun q => by
    obtain ⟨_,_,h,_⟩ := trim.states q
    exact least ⟨_,_,h,rfl⟩
  have two : ∀ q, ∃ n, (∃ v, R.run q v = some R.goal ∧ v.length = n) ∧
      ∀ m, (∃ v, R.run q v = some R.goal ∧ v.length = m) → n ≤ m := fun q => by
    obtain ⟨_,v,_,h,_⟩ := trim.states q
    exact least ⟨_,v,h,rfl⟩
  obtain ⟨p,hp⟩ := Classical.skolem.mp one
  obtain ⟨t,ht⟩ := Classical.skolem.mp two
  refine ⟨p,t,fun q => (hp q).1,fun q u h => (hp q).2 _ ⟨u,h,rfl⟩,fun q => (ht q).1,
    fun q v h => (ht q).2 _ ⟨v,h,rfl⟩,fun q => ?_,fun a q j h => ?_⟩
  · obtain ⟨u,v,hu,hv,le⟩ := trim.states q
    have := (hp q).2 _ ⟨u,hu,rfl⟩
    have := (ht q).2 _ ⟨v,hv,rfl⟩
    omega
  obtain ⟨u,v,hu,hv,le⟩ := trim.moves a q j h
  have := (hp q).2 _ ⟨u,hu,rfl⟩
  have := (ht j).2 _ ⟨v,hv,rfl⟩
  omega

/-! ## Lists -/

section Lists
variable {X Y : Type}

theorem perm_of_same {l m : List X} (a : l.Nodup) (b : m.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ m) :
    l.Perm m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact .nil
    | cons x m => exact nomatch (h x).mpr (List.mem_cons_self _ _)
  | cons x l ih =>
    obtain ⟨s,t,rfl⟩ := List.append_of_mem ((h x).mp (List.mem_cons_self _ _))
    obtain ⟨xl,nl⟩ := List.nodup_cons.mp a
    have b' : (x::(s ++ t)).Nodup := (List.perm_middle.nodup_iff).mp b
    obtain ⟨xm,nm⟩ := List.nodup_cons.mp b'
    refine (List.Perm.cons x (ih nl nm fun y => ?_)).trans List.perm_middle.symm
    have e := h y
    rw [List.mem_cons,List.perm_middle.mem_iff,List.mem_cons] at e
    constructor
    · intro hy
      rcases e.mp (.inr hy) with rfl|k
      · exact (xl hy).elim
      exact k
    intro hy
    rcases e.mpr (.inr hy) with rfl|k
    · exact (xm hy).elim
    exact k

theorem map_nodup {f : X → Y} (inj : ∀ x y, f x = f y → x = y) {l : List X} (h : l.Nodup) :
    (l.map f).Nodup := List.pairwise_map.mpr (h.imp fun ne e => ne (inj _ _ e))

theorem append_nodup {l m : List X} (a : l.Nodup) (b : m.Nodup) (h : ∀ x ∈ l, x ∉ m) :
    (l ++ m).Nodup := List.pairwise_append.mpr ⟨a,b,fun x hx _ hy e => h x hx (e ▸ hy)⟩

theorem fits_map {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, g x ≤ f x) :
    Fits id id (l.map f) (l.map g) := by
  induction l with
  | nil => exact True.intro
  | cons x l ih => exact ⟨h x (List.mem_cons_self _ _),ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- A matching of two duplicate-free lists is a map. -/
theorem assign {p q : X → Nat} {xs ys : List X} (fit : Fits p q xs ys) (a : xs.Nodup) (b : ys.Nodup) :
    ∃ f : X → X, (∀ x ∈ xs, f x ∈ ys ∧ q (f x) ≤ p x) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = y) ∧
      ∀ x ∈ xs, ∀ x' ∈ xs, f x = f x' → x = x' := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨id,fun _ h => (nomatch h),fun _ h => (nomatch h),fun _ h => (nomatch h)⟩
    | cons => exact fit.elim
  | cons x xs ih =>
    cases ys with
    | nil => exact fit.elim
    | cons y ys =>
      obtain ⟨xn,a⟩ := List.nodup_cons.mp a
      obtain ⟨yn,b⟩ := List.nodup_cons.mp b
      obtain ⟨f,into,onto,inj⟩ := ih fit.2 a b
      letI := Classical.typeDecidableEq X
      have new : ∀ z ∈ xs, (if z = x then y else f z) = f z := fun z hz =>
        if_neg fun (e : z = x) => xn (e ▸ hz)
      have now : (if x = x then y else f x) = y := if_pos rfl
      refine ⟨fun z => if z = x then y else f z,?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · dsimp only
          rw [now]
          exact ⟨List.mem_cons_self _ _,fit.1⟩
        dsimp only
        rw [new z hz]
        exact ⟨List.mem_cons_of_mem _ (into z hz).1,(into z hz).2⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨x,List.mem_cons_self _ _,now⟩
        obtain ⟨w,hw,e⟩ := onto z hz
        exact ⟨w,List.mem_cons_of_mem _ hw,(new w hw).trans e⟩
      intro z hz w hw e
      dsimp only at e
      rcases List.mem_cons.mp hz with ez|iz <;> rcases List.mem_cons.mp hw with ew|iw
      · exact ez.trans ew.symm
      · rw [if_pos ez,new w iw] at e
        exact (yn (e ▸ (into w iw).1)).elim
      · rw [if_pos ew,new z iz] at e
        exact (yn (e ▸ (into z iz).1)).elim
      rw [new z iz,new w iw] at e
      exact inj z iz w iw e

def either {C : Sort _} (f : X → C) (g : Y → C) : X ⊕ Y → C
  | .inl x => f x
  | .inr y => g y

def copies : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (copies n).map Fin.succ

theorem mem_copies : ∀ {n : Nat} (h : Fin n), h ∈ copies n
  | n+1,h => by
    cases h using Fin.cases with
    | zero => exact List.mem_cons_self _ _
    | succ h => exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (mem_copies h))

theorem copies_nodup : ∀ n, (copies n).Nodup
  | 0 => List.nodup_nil
  | n+1 => by
    refine List.nodup_cons.mpr ⟨fun h => ?_,map_nodup (fun _ _ => Fin.succ_inj.mp) (copies_nodup n)⟩
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero x e

theorem copies_get : ∀ l : List X, (copies l.length).map l.get = l
  | [] => rfl
  | x::l => by
    show x :: ((copies l.length).map Fin.succ).map (x::l).get = x::l
    rw [List.map_map]
    exact congrArg (x :: ·) (copies_get l)

theorem copies_length (l : List X) : (copies l.length).length = l.length := by
  have := congrArg List.length (copies_get l)
  rwa [List.length_map] at this

end Lists

/-! ## The lists of times -/

section Rules
variable {R : Rule A} {N : Nat} {p t : R.State → Nat}

open Classical in
/-- States without this move. -/
noncomputable def lacking (R : Rule A) (a : A) : List R.State :=
  R.all.filter fun q => decide (R.move a q = none)

open Classical in
/-- States that this move never reaches. -/
noncomputable def missed (R : Rule A) (a : A) : List R.State :=
  R.all.filter fun j => decide (∀ q, R.move a q ≠ some j)

theorem mem_lacking {a : A} {q : R.State} : q ∈ lacking R a ↔ R.move a q = none := by
  unfold lacking
  rw [List.mem_filter,decide_eq_true_iff]
  exact ⟨And.right,fun h => ⟨R.every q,h⟩⟩

theorem mem_missed {a : A} {j : R.State} : j ∈ missed R a ↔ ∀ q, R.move a q ≠ some j := by
  unfold missed
  rw [List.mem_filter,decide_eq_true_iff]
  exact ⟨And.right,fun h => ⟨R.every j,h⟩⟩

/-- As many states lack the move as are never reached by it. -/
theorem balanced (R : Rule A) (a : A) : (lacking R a).length = (missed R a).length := by
  have split : ∀ l : List R.State, (l.filterMap (R.move a)).length +
      (l.filter fun q => (R.move a q).isNone).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons q l ih =>
      cases e : R.move a q with
      | none =>
        rw [List.filterMap_cons_none e,List.filter_cons_of_pos (by rw [e]; rfl),List.length_cons,
          List.length_cons]
        omega
      | some j =>
        rw [List.filterMap_cons_some e,List.filter_cons_of_neg (by rw [e]; exact Bool.false_ne_true),
          List.length_cons,List.length_cons]
        omega
  have same : lacking R a = R.all.filter fun q => (R.move a q).isNone := by
    unfold lacking
    apply List.filter_congr
    intro q _
    cases R.move a q with
    | none => simp
    | some j => simp
  have images : (R.all.filterMap (R.move a)).Nodup := by
    have : ∀ l : List R.State, l.Nodup → (l.filterMap (R.move a)).Nodup := by
      intro l
      induction l with
      | nil => exact fun _ => List.nodup_nil
      | cons q l ih =>
        intro nd
        obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
        cases e : R.move a q with
        | none => rw [List.filterMap_cons_none e]; exact ih nd
        | some j =>
          rw [List.filterMap_cons_some e]
          refine List.nodup_cons.mpr ⟨fun h => ?_,ih nd⟩
          obtain ⟨q',hq,e'⟩ := List.mem_filterMap.mp h
          exact no (R.single a q q' j e e' ▸ hq)
    exact this _ R.nodup
  have whole : R.all.Perm (R.all.filterMap (R.move a) ++ missed R a) := by
    refine perm_of_same R.nodup (append_nodup images (R.nodup.filter _) fun j hj no => ?_) fun j => ?_
    · obtain ⟨q,_,e⟩ := List.mem_filterMap.mp hj
      exact mem_missed.mp no q e
    refine ⟨fun _ => ?_,fun _ => R.every j⟩
    by_cases h : ∃ q, R.move a q = some j
    · obtain ⟨q,e⟩ := h
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨q,R.every q,e⟩)
    exact List.mem_append_right _ (mem_missed.mpr fun q e => h ⟨q,e⟩)
  have a := split R.all
  have b := whole.length_eq
  rw [List.length_append] at b
  rw [same]
  omega

/-- A state without the move must be left one press after its distance. -/
noncomputable def src (R : Rule A) (p : R.State → Nat) (a : A) : List Nat :=
  (lacking R a).map fun q => p q + 1

/-- A new way into a state may open only when the word is then too long to win. -/
noncomputable def dst (R : Rule A) (N : Nat) (t : R.State → Nat) (a : A) : List Nat :=
  (missed R a).map fun j => N + 1 - t j

theorem data (R : Rule A) (N : Nat) (p t : R.State → Nat) (letters : List A) :
    DataOK letters (src R p) (dst R N t) N := by
  intro a _
  refine ⟨by rw [src,dst,List.length_map,List.length_map,balanced],fun d hd => ?_,fun d hd => ?_⟩
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hd
    exact Nat.succ_pos _
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
  exact Nat.sub_le _ _

theorem Times.start (h : Times R N p t) : p R.start = 0 := Nat.le_zero.mp (h.near R.start [] rfl)
theorem Times.goal (h : Times R N p t) : t R.goal = 0 := Nat.le_zero.mp (h.last R.goal [] rfl)

theorem Times.ahead (h : Times R N p t) {a : A} {q j : R.State} (m : R.move a q = some j) :
    p j ≤ p q + 1 := by
  obtain ⟨u,hu,e⟩ := h.reach q
  have := h.near j (u ++ [a]) (R.run_join hu (by rw [R.run_cons m]; rfl))
  rw [List.length_append,e] at this
  exact this

theorem Times.behind (h : Times R N p t) {a : A} {q j : R.State} (m : R.move a q = some j) :
    t q ≤ t j + 1 := by
  obtain ⟨v,hv,e⟩ := h.leave j
  have := h.last q (a::v) ((R.run_cons m v).trans hv)
  rw [List.length_cons,e] at this
  exact this

end Rules

/-! ## Every button machine contains the rule -/

section Pinned
variable {R : Rule A} {N : Nat} {p t : R.State → Nat} {M : Buttons A}

/-- Each state has its own slot. Moves, start and goal agree, and no slot is reached
before its time. -/
theorem pinned (h : Times R N p t) (agree : Agrees M R N) : ∃ place : R.State → M.Slot,
    (∀ q q', place q = place q' → q = q') ∧ place R.start = M.start ∧ place R.goal = M.goal ∧
    (∀ a q j, R.move a q = some j → M.press a (place q) = place j) ∧
    (∀ q w, M.run M.start w = place q → p q ≤ w.length) ∧
    (∀ q, ∃ w, M.run M.start w = place q ∧ w.length = p q) ∧
    ∀ q, ∃ v, R.run q v = some R.goal ∧ v.length = t q ∧ M.run (place q) v = M.goal := by
  obtain ⟨u,hu⟩ := Classical.skolem.mp h.reach
  obtain ⟨v,hv⟩ := Classical.skolem.mp h.leave
  have pin : ∀ q, M.run (M.run M.start (u q)) (v q) = M.goal := by
    intro q
    rw [← M.run_append]
    refine (agree _ ?_).mpr (R.run_join (hu q).1 (hv q).1)
    rw [List.length_append,(hu q).2,(hv q).2]
    exact h.states q
  -- a short word that wins after the suffix of q must lead to q
  have only : ∀ q w, w.length + t q ≤ N → M.run (M.run M.start w) (v q) = M.goal →
      R.run R.start w = some q := by
    intro q w short win
    rw [← M.run_append] at win
    have := (agree (w ++ v q) (by rw [List.length_append,(hv q).2]; exact short)).mp win
    obtain ⟨j,a,b⟩ := R.run_split this
    rw [a,R.back b (hv q).1]
  refine ⟨fun q => M.run M.start (u q),?_,?_,?_,?_,?_,fun q => ⟨u q,rfl,(hu q).2⟩,
    fun q => ⟨v q,(hv q).1,(hv q).2,pin q⟩⟩
  · intro q q' e
    have e : M.run M.start (u q) = M.run M.start (u q') := e
    have a := h.states q
    have b := h.states q'
    rcases Nat.le_total (p q + t q') N with le|le
    · have := only q' (u q) (by rw [(hu q).2]; exact le) (by rw [e]; exact pin q')
      exact Option.some.inj ((hu q).1.symm.trans this)
    have := only q (u q') (by rw [(hu q').2]; omega) (by rw [← e]; exact pin q)
    exact (Option.some.inj ((hu q').1.symm.trans this)).symm
  · have : u R.start = [] := List.eq_nil_of_length_eq_zero ((hu _).2.trans h.start)
    show M.run M.start (u R.start) = M.start
    rw [this]
    rfl
  · have e : v R.goal = [] := List.eq_nil_of_length_eq_zero ((hv _).2.trans h.goal)
    have := pin R.goal
    rw [e] at this
    exact this
  · intro a q j m
    have win : R.Wins (u q ++ a :: v j) := R.run_join (hu q).1 ((R.run_cons m _).trans (hv j).1)
    have := (agree _ (by
      rw [List.length_append,List.length_cons,(hu q).2,(hv j).2]
      have := h.moves a q j m
      omega)).mpr win
    have this : M.run M.start (u q ++ a :: v j) = M.goal := this
    rw [M.run_append] at this
    exact M.back (v := v j) (this.trans (pin j).symm)
  intro q w e
  apply Classical.byContradiction
  intro early
  have := only q w (by have := h.states q; omega) (by rw [e]; exact pin q)
  exact early (h.near q w this)

end Pinned

/-! ## At least this many slots -/

section Lower
variable {R : Rule A} {N : Nat} {p t : R.State → Nat} {M : Buttons A}

/-- Shortest distance from the start, cut off after the limit. -/
def Clock (M : Buttons A) (N : Nat) (d : M.Slot → Nat) : Prop := ∀ x, d x ≤ N+1 ∧
  (∀ w, M.run M.start w = x → d x ≤ w.length) ∧
  (d x ≤ N → ∃ w, M.run M.start w = x ∧ w.length = d x)

theorem clock (M : Buttons A) (N : Nat) : ∃ d, Clock M N d := by
  have one : ∀ x, ∃ d, d ≤ N+1 ∧ (∀ w, M.run M.start w = x → d ≤ w.length) ∧
      (d ≤ N → ∃ w, M.run M.start w = x ∧ w.length = d) := by
    intro x
    have up : ∀ d, d ≤ N+1 → (∀ w, M.run M.start w = x → d ≤ w.length) ∨
        ∃ e, e ≤ N ∧ (∀ w, M.run M.start w = x → e ≤ w.length) ∧
          ∃ w, M.run M.start w = x ∧ w.length = e := by
      intro d
      induction d with
      | zero => exact fun _ => .inl fun _ _ => Nat.zero_le _
      | succ d ih =>
        intro le
        rcases ih (by omega) with low|old
        · by_cases hit : ∃ w, M.run M.start w = x ∧ w.length = d
          · exact .inr ⟨d,by omega,low,hit⟩
          refine .inl fun w hw => ?_
          have := low w hw
          have : w.length ≠ d := fun e => hit ⟨w,hw,e⟩
          omega
        exact .inr old
    rcases up (N+1) (Nat.le_refl _) with low|⟨d,le,low,hit⟩
    · exact ⟨N+1,Nat.le_refl _,low,fun le => (Nat.not_succ_le_self _ le).elim⟩
    exact ⟨d,by omega,low,fun _ => hit⟩
  exact Classical.skolem.mp one

/-- Slots beside the rule, with their distances. Each button matches its free slots
with each other, and this is a matching of times. -/
theorem contains (letters : List A) (h : Times R N p t) (agree : Agrees M R N)
    {d : M.Slot → Nat} (hd : Clock M N d) :
    ∃ slots : List Nat, Realizes letters (src R p) (dst R N t) slots ∧
      M.all.length = R.all.length + slots.length ∧
      ∀ i, count d i M.all = count p i R.all + count id i slots := by
  obtain ⟨place,inj,atStart,_,moves,near,reach,leave⟩ := pinned h agree
  letI : ∀ x, Decidable (∃ q, place q = x) := fun _ => Classical.propDecidable _
  let extra := M.all.filter fun x => decide (¬ ∃ q, place q = x)
  have mem : ∀ x, x ∈ extra ↔ ¬ ∃ q, place q = x := by
    intro x
    show x ∈ M.all.filter _ ↔ _
    rw [List.mem_filter,decide_eq_true_iff]
    exact ⟨And.right,fun h => ⟨M.every x,h⟩⟩
  have whole : M.all.Perm (R.all.map place ++ extra) := by
    refine perm_of_same M.nodup (append_nodup (map_nodup inj R.nodup) (M.nodup.filter _)
      fun x hx no => ?_) fun x => ⟨fun _ => ?_,fun _ => M.every x⟩
    · obtain ⟨q,_,e⟩ := List.mem_map.mp hx
      exact (mem x).mp no ⟨q,e⟩
    by_cases old : ∃ q, place q = x
    · obtain ⟨q,e⟩ := old
      exact List.mem_append_left _ (List.mem_map.mpr ⟨q,R.every q,e⟩)
    exact List.mem_append_right _ ((mem x).mpr old)
  have time : ∀ q, d (place q) = p q := by
    intro q
    obtain ⟨w,hw,e⟩ := reach q
    have a := (hd (place q)).2.1 w hw
    have b := h.states q
    obtain ⟨w',hw',e'⟩ := (hd (place q)).2.2 (by omega)
    have := near q w' hw'
    omega
  refine ⟨extra.map d,⟨?_,fun a _ => ?_⟩,?_,fun i => ?_⟩
  · apply DelayProfile.none_before
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    apply Nat.pos_of_ne_zero
    intro (zero : d x = 0)
    obtain ⟨w,hw,e⟩ := (hd x).2.2 (by omega)
    have : w = [] := List.eq_nil_of_length_eq_zero (e.trans zero)
    subst this
    exact (mem x).mp hx ⟨R.start,atStart.trans hw⟩
  · -- the free slots of this button
    let free := (lacking R a).map place ++ extra
    let entries := (missed R a).map place ++ extra
    -- when a slot may be entered
    let gate : M.Slot → Nat := fun x => if h : ∃ q, place q = x then N + 1 - t (Classical.choose h)
      else d x
    have gate_old : ∀ q, gate (place q) = N + 1 - t q := by
      intro q
      have h : ∃ q', place q' = place q := ⟨q,rfl⟩
      show (if h : _ then _ else _) = _
      rw [dif_pos h,inj _ _ (Classical.choose_spec h)]
    have gate_new : ∀ x ∈ extra, gate x = d x := fun x hx => dif_neg ((mem x).mp hx)
    have left : free.map (fun x => d x + 1) = src R p a ++ (extra.map d).map Nat.succ := by
      show ((lacking R a).map place ++ extra).map _ = _
      rw [List.map_append,List.map_map,List.map_map]
      refine congrArg (· ++ _) (List.map_congr_left fun q _ => ?_)
      show d (place q) + 1 = p q + 1
      rw [time]
    have right : entries.map gate = dst R N t a ++ extra.map d := by
      show ((missed R a).map place ++ extra).map _ = _
      rw [List.map_append,List.map_map]
      have one : (missed R a).map (gate ∘ place) = dst R N t a :=
        List.map_congr_left fun q _ => gate_old q
      have two : extra.map gate = extra.map d := List.map_congr_left gate_new
      rw [one,two]
    have shift : (free.map (M.press a)).Perm entries := by
      have disjoint : ∀ l : List R.State, ∀ x ∈ l.map place, x ∉ extra := by
        intro l x hx no
        obtain ⟨q,_,e⟩ := List.mem_map.mp hx
        exact (mem x).mp no ⟨q,e⟩
      refine perm_of_same (map_nodup (fun _ _ => M.press_inj) (append_nodup
        (map_nodup inj (R.nodup.filter _)) (M.nodup.filter _) (disjoint _)))
        (append_nodup (map_nodup inj (R.nodup.filter _)) (M.nodup.filter _) (disjoint _)) fun y => ?_
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        by_cases old : ∃ j, place j = M.press a x
        · obtain ⟨j,e⟩ := old
          refine List.mem_append_left _ (List.mem_map.mpr ⟨j,mem_missed.mpr fun q m => ?_,e⟩)
          have same : place q = x := M.press_inj ((moves a q j m).trans e)
          rcases List.mem_append.mp hx with hx|hx
          · obtain ⟨q',hq,e'⟩ := List.mem_map.mp hx
            rw [inj q' q (e'.trans same.symm)] at hq
            exact nomatch (mem_lacking.mp hq).symm.trans m
          exact (mem x).mp hx ⟨q,same⟩
        exact List.mem_append_right _ ((mem _).mpr old)
      intro hy
      refine List.mem_map.mpr ⟨M.undo a y,?_,M.press_undo a y⟩
      by_cases old : ∃ q, place q = M.undo a y
      · obtain ⟨q,e⟩ := old
        refine List.mem_append_left _ (List.mem_map.mpr ⟨q,mem_lacking.mpr ?_,e⟩)
        cases m : R.move a q with
        | none => rfl
        | some j =>
          have same : place j = y := by rw [← moves a q j m,e,M.press_undo]
          rcases List.mem_append.mp hy with hy|hy
          · obtain ⟨j',hj,e'⟩ := List.mem_map.mp hy
            rw [inj j' j (e'.trans same.symm)] at hj
            exact (mem_missed.mp hj q m).elim
          exact ((mem y).mp hy ⟨j,same⟩).elim
      exact List.mem_append_right _ ((mem _).mpr old)
    refine ⟨free.map (fun x => d x + 1),(free.map (M.press a)).map gate,left ▸ .refl _,
      right ▸ shift.map gate,?_⟩
    rw [List.map_map]
    refine fits_map fun x hx => ?_
    show gate (M.press a x) ≤ d x + 1
    have new := shift.mem_iff.mp (List.mem_map_of_mem (M.press a) hx)
    have cut := (hd (M.press a x)).1
    rcases List.mem_append.mp new with old|new
    · obtain ⟨j,hj,e⟩ := List.mem_map.mp old
      rw [← e,gate_old]
      apply Classical.byContradiction
      intro early
      obtain ⟨w,hw,ew⟩ := (hd x).2.2 (by omega)
      obtain ⟨v,hv,ev,win⟩ := leave j
      have win : M.Wins (w ++ a::v) := by
        show M.run M.start (w ++ a::v) = M.goal
        rw [M.run_append,hw]
        show M.run (M.press a x) v = M.goal
        rw [← e,win]
      have := (agree _ (by rw [List.length_append,List.length_cons,ew,ev]; omega)).mp win
      obtain ⟨q,_,m⟩ := R.run_split this
      rw [Rule.run] at m
      cases k : R.move a q with
      | none => rw [k] at m; exact nomatch m
      | some j' =>
        rw [k] at m
        rw [R.back m hv] at k
        exact mem_missed.mp hj q k
    rw [gate_new _ new]
    by_cases late : N < d x
    · omega
    obtain ⟨w,hw,e⟩ := (hd x).2.2 (by omega)
    have := (hd (M.press a x)).2.1 (w ++ [a]) (by rw [M.run_append,hw]; rfl)
    rw [List.length_append,e] at this
    exact this
  · rw [whole.length_eq,List.length_append,List.length_map,List.length_map]
  have same : count d i (R.all.map place) = count p i R.all := by
    induction R.all with
    | nil => rfl
    | cons q l ih => rw [List.map_cons,count,count,time,ih]
  rw [DelayProfile.count_perm d i whole,DelayProfile.count_append,same,DelayProfile.count_map]

end Lower

/-! ## And this many are enough -/

section Upper
variable {R : Rule A} {N : Nat} {p t : R.State → Nat}

/-- One button. Old moves stay, and a free slot goes where it may arrive in time. -/
theorem button (slots : List Nat) (a : A)
    (fit : Matching id id (src R p a ++ slots.map Nat.succ) (dst R N t a ++ slots)) :
    ∃ f g : R.State ⊕ Fin slots.length → R.State ⊕ Fin slots.length,
      (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ q j, R.move a q = some j → f (.inl q) = .inl j) ∧
      ∀ x, (∀ q j, x = .inl q → R.move a q ≠ some j) →
        (∀ j, f x = .inl j → N + 1 - t j ≤ either p slots.get x + 1) ∧
        ∀ e, f x = .inr e → slots.get e ≤ either p slots.get x + 1 := by
  let leaves : R.State ⊕ Fin slots.length → Nat := fun x => either p slots.get x + 1
  let opens : R.State ⊕ Fin slots.length → Nat := either (fun j => N + 1 - t j) slots.get
  let sources : List (R.State ⊕ Fin slots.length) := (lacking R a).map .inl ++ (copies slots.length).map .inr
  let targets : List (R.State ⊕ Fin slots.length) := (missed R a).map .inl ++ (copies slots.length).map .inr
  have size : sources.length = targets.length := by
    show ((lacking R a).map _ ++ _).length = ((missed R a).map _ ++ _).length
    rw [List.length_append,List.length_append,List.length_map,List.length_map,List.length_map,balanced]
  have labelled : Matching leaves opens sources targets := by
    refine (DelayProfile.forget_labels size).mpr ?_
    have one : sources.map leaves = src R p a ++ slots.map Nat.succ := by
      show ((lacking R a).map _ ++ (copies slots.length).map _).map _ = _
      rw [List.map_append,List.map_map,List.map_map]
      refine congrArg (src R p a ++ ·) ?_
      show (copies slots.length).map (Nat.succ ∘ slots.get) = _
      rw [← List.map_map,copies_get]
    have two : targets.map opens = dst R N t a ++ slots := by
      show ((missed R a).map _ ++ (copies slots.length).map _).map _ = _
      rw [List.map_append,List.map_map,List.map_map]
      refine congrArg (dst R N t a ++ ·) ?_
      exact copies_get slots
    rw [one,two]
    exact fit
  have nodup : ∀ l : List R.State, l.Nodup →
      (l.map Sum.inl ++ (copies slots.length).map Sum.inr : List (R.State ⊕ Fin slots.length)).Nodup := by
    intro l nd
    refine append_nodup (map_nodup (fun _ _ => Sum.inl.inj) nd)
      (map_nodup (fun _ _ => Sum.inr.inj) (copies_nodup _)) fun x hx no => ?_
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,_,h⟩ := List.mem_map.mp no
    exact nomatch h
  obtain ⟨u,v,hu,hv,fits⟩ := labelled
  obtain ⟨f,into,onto,inj⟩ := assign fits (hu.nodup_iff.mpr (nodup _ (R.nodup.filter _)))
    (hv.nodup_iff.mpr (nodup _ (R.nodup.filter _)))
  have memu : ∀ x, x ∈ u ↔ ∀ q j, x = .inl q → R.move a q ≠ some j := by
    intro x
    rw [hu.mem_iff]
    show x ∈ (lacking R a).map _ ++ _ ↔ _
    rw [List.mem_append]
    constructor
    · rintro (h|h) q j rfl m
      · obtain ⟨q',hq,e⟩ := List.mem_map.mp h
        cases e
        exact nomatch (mem_lacking.mp hq).symm.trans m
      obtain ⟨e,_,h⟩ := List.mem_map.mp h
      exact nomatch h
    intro h
    match x,h with
    | .inl q,h =>
      refine .inl (List.mem_map.mpr ⟨q,mem_lacking.mpr ?_,rfl⟩)
      cases m : R.move a q with
      | none => rfl
      | some j => exact (h q j rfl m).elim
    | .inr e,_ => exact .inr (List.mem_map.mpr ⟨e,mem_copies e,rfl⟩)
  have memv : ∀ y, y ∈ v ↔ ∀ q j, y = .inl j → R.move a q ≠ some j := by
    intro y
    rw [hv.mem_iff]
    show y ∈ (missed R a).map _ ++ _ ↔ _
    rw [List.mem_append]
    constructor
    · rintro (h|h) q j rfl m
      · obtain ⟨j',hj,e⟩ := List.mem_map.mp h
        cases e
        exact mem_missed.mp hj q m
      obtain ⟨e,_,h⟩ := List.mem_map.mp h
      exact nomatch h
    intro h
    match y,h with
    | .inl j,h => exact .inl (List.mem_map.mpr ⟨j,mem_missed.mpr fun q => h q j rfl,rfl⟩)
    | .inr e,_ => exact .inr (List.mem_map.mpr ⟨e,mem_copies e,rfl⟩)
  letI : ∀ x, Decidable (x ∈ u) := fun _ => Classical.propDecidable _
  let go : R.State ⊕ Fin slots.length → R.State ⊕ Fin slots.length := fun x =>
    if x ∈ u then f x else match x with
      | .inl q => match R.move a q with
        | some j => .inl j
        | none => .inl q
      | .inr e => .inr e
  have free : ∀ x ∈ u, go x = f x := fun x h => if_pos h
  have old : ∀ q j, R.move a q = some j → go (.inl q) = .inl j := by
    intro q j m
    have no : (.inl q : R.State ⊕ Fin slots.length) ∉ u := fun h => (memu _).mp h q j rfl m
    show (if _ then _ else _) = _
    rw [if_neg no]
    show (match R.move a q with | some j => _ | none => _) = _
    rw [m]
  have known : ∀ x, x ∉ u → ∃ q j, x = .inl q ∧ R.move a q = some j := by
    intro x h
    apply Classical.byContradiction
    intro no
    exact h ((memu x).mpr fun q j e m => no ⟨q,j,e,m⟩)
  have inj' : ∀ x y, go x = go y → x = y := by
    intro x y e
    by_cases hx : x ∈ u
    · by_cases hy : y ∈ u
      · rw [free x hx,free y hy] at e
        exact inj x hx y hy e
      obtain ⟨q,j,rfl,m⟩ := known y hy
      rw [free x hx,old q j m] at e
      exact ((memv _).mp (into x hx).1 q j e m).elim
    obtain ⟨q,j,rfl,m⟩ := known x hx
    by_cases hy : y ∈ u
    · rw [free y hy,old q j m] at e
      exact ((memv _).mp (into y hy).1 q j e.symm m).elim
    obtain ⟨q',j',rfl,m'⟩ := known y hy
    rw [old q j m,old q' j' m'] at e
    cases e
    rw [R.single a q q' j m m']
  have onto' : ∀ y : R.State ⊕ Fin slots.length, ∃ x, go x = y := by
    intro y
    rcases Classical.em (y ∈ v) with hy|hy
    · obtain ⟨x,hx,e⟩ := onto y hy
      exact ⟨x,(free x hx).trans e⟩
    have : ∃ q j, y = .inl j ∧ R.move a q = some j := by
      apply Classical.byContradiction
      intro no
      exact hy ((memv y).mpr fun q j e m => no ⟨q,j,e,m⟩)
    obtain ⟨q,j,rfl,m⟩ := this
    exact ⟨.inl q,old q j m⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp onto'
  refine ⟨go,g,fun x => inj' _ _ (hg (go x)),hg,old,fun x hx => ?_⟩
  have hx := (memu x).mpr hx
  have bound := (into x hx).2
  rw [free x hx]
  constructor
  · intro j e
    rw [e] at bound
    exact bound
  intro e h
  rw [h] at bound
  exact bound

/-- Enough slots with fitting distances give buttons that agree with the rule. -/
theorem builds (letters : List A) (every : ∀ a, a ∈ letters) (h : Times R N p t) (slots : List Nat)
    (fit : Realizes letters (src R p) (dst R N t) slots) :
    ∃ M : Buttons A, Agrees M R N ∧ M.all.length = R.all.length + slots.length := by
  have one := fun a => button slots a (fit.2 a (every a))
  obtain ⟨f,one⟩ := Classical.skolem.mp one
  obtain ⟨g,one⟩ := Classical.skolem.mp one
  let M : Buttons A := {
    Slot := R.State ⊕ Fin slots.length
    all := R.all.map .inl ++ (copies slots.length).map .inr
    nodup := append_nodup (map_nodup (fun _ _ => Sum.inl.inj) R.nodup)
      (map_nodup (fun _ _ => Sum.inr.inj) (copies_nodup _)) fun x hx no => by
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨e,_,h⟩ := List.mem_map.mp no
        exact nomatch h
    every := fun x => match x with
      | .inl q => List.mem_append_left _ (List.mem_map_of_mem _ (R.every q))
      | .inr e => List.mem_append_right _ (List.mem_map_of_mem _ (mem_copies e))
    start := .inl R.start
    goal := .inl R.goal
    press := f
    undo := g
    undo_press := fun a => (one a).1
    press_undo := fun a => (one a).2.1 }
  have follow : ∀ w q j, R.run q w = some j → M.run (.inl q) w = .inl j := by
    intro w
    induction w with
    | nil => intro q j e; exact congrArg Sum.inl (Option.some.inj e)
    | cons a w ih =>
      intro q j e
      rw [Rule.run] at e
      cases m : R.move a q with
      | none => rw [m] at e; exact nomatch e
      | some k =>
        rw [m] at e
        show M.run (f a (.inl q)) w = _
        rw [(one a).2.2.1 q k m]
        exact ih k j e
  -- once a free slot has been left, the goal stays out of reach
  have late : ∀ w k (x : M.Slot), either (fun q => p q ≤ k ∧ N + 1 ≤ k + t q) (fun e => slots.get e ≤ k) x →
      M.run x w = M.goal → N + 1 ≤ k + w.length := by
    intro w
    induction w with
    | nil =>
      intro k x good e
      cases (show x = .inl R.goal from e)
      have := good.2
      rw [h.goal] at this
      exact this
    | cons a w ih =>
      intro k x good e
      have : N + 1 ≤ (k+1) + w.length := by
        refine ih (k+1) (f a x) ?_ e
        by_cases free : ∀ q j, x = .inl q → R.move a q ≠ some j
        · have time : either p slots.get x ≤ k := match x,good with
            | .inl _,good => good.1
            | .inr _,good => good
          obtain ⟨into,more⟩ := (one a).2.2.2 x free
          cases y : f a x with
          | inl j =>
            have := into j y
            have := h.states j
            show p j ≤ k+1 ∧ N + 1 ≤ k + 1 + t j
            omega
          | inr e =>
            have := more e y
            show slots.get e ≤ k+1
            omega
        have : ∃ q j, x = .inl q ∧ R.move a q = some j := by
          apply Classical.byContradiction
          intro no
          exact free fun q j e m => no ⟨q,j,e,m⟩
        obtain ⟨q,j,rfl,m⟩ := this
        rw [(one a).2.2.1 q j m]
        have := h.ahead m
        have := h.behind m
        have : p q ≤ k ∧ N + 1 ≤ k + t q := good
        show p j ≤ k+1 ∧ N + 1 ≤ k + 1 + t j
        omega
      rw [List.length_cons]
      omega
  have clean : ∀ w k q, p q ≤ k → k + w.length ≤ N → M.run (.inl q) w = M.goal →
      R.run q w = some R.goal := by
    intro w
    induction w with
    | nil => intro k q _ _ e; exact congrArg some (Sum.inl.inj e)
    | cons a w ih =>
      intro k q near short e
      rw [List.length_cons] at short
      cases m : R.move a q with
      | some j =>
        rw [R.run_cons m]
        have e : M.run (f a (.inl q)) w = M.goal := e
        rw [(one a).2.2.1 q j m] at e
        have := h.ahead m
        exact ih (k+1) j (by omega) (by omega) e
      | none =>
        obtain ⟨into,more⟩ := (one a).2.2.2 (.inl q) fun q' j e' m' => by
          cases e'
          exact nomatch m.symm.trans m'
        have := late w (k+1) (f a (.inl q)) (by
          cases y : f a (.inl q) with
          | inl j =>
            have : N + 1 - t j ≤ p q + 1 := into j y
            have := h.states j
            show p j ≤ k+1 ∧ N + 1 ≤ k + 1 + t j
            omega
          | inr e =>
            have : slots.get e ≤ p q + 1 := more e y
            show slots.get e ≤ k+1
            omega) e
        omega
  refine ⟨M,fun w short => ⟨fun win => ?_,fun win => follow w _ _ win⟩,?_⟩
  · exact clean w 0 R.start (by rw [h.start]; exact Nat.le_refl _) (by omega) win
  show (R.all.map _ ++ (copies slots.length).map _).length = _
  rw [List.length_append,List.length_map,List.length_map,copies_length]

/-- The least number of slots is the number of states and the worst deficit of each layer. -/
theorem exact (letters : List A) (every : ∀ a, a ∈ letters) (h : Times R N p t) :
    let need := R.all.length + cost letters (totals (src R p)) (totals (dst R N t)) N
    (∃ M : Buttons A, Agrees M R N ∧ M.all.length = need) ∧
      ∀ M : Buttons A, Agrees M R N → need ≤ M.all.length := by
  intro need
  obtain ⟨fit,size,least⟩ := DelayProfile.optimum letters (src R p) (dst R N t) N (data R N p t letters)
  constructor
  · obtain ⟨M,agree,e⟩ := builds letters every h _ fit
    exact ⟨M,agree,by rw [e,size]⟩
  intro M agree
  obtain ⟨d,hd⟩ := clock M N
  obtain ⟨slots,fit,e,_⟩ := contains letters h agree hd
  rw [e]
  exact Nat.add_le_add_left (least slots fit) _

/-- All smallest machines have the same number of slots within i presses of the start. -/
theorem profile (letters : List A) (h : Times R N p t) (M : Buttons A) (agree : Agrees M R N)
    (small : M.all.length = R.all.length + cost letters (totals (src R p)) (totals (dst R N t)) N)
    {d : M.Slot → Nat} (hd : Clock M N d) (i : Nat) (le : i ≤ N) :
    count d i M.all = count p i R.all + cost letters (totals (src R p)) (totals (dst R N t)) i := by
  obtain ⟨slots,fit,e,all⟩ := contains letters h agree hd
  rw [all]
  exact congrArg _ (DelayProfile.minimum_profile letters _ _ N (data R N p t letters) slots fit
    (by omega) i le)

theorem peak_congr {f g : A → Nat} {letters : List A} (h : ∀ a, f a = g a) :
    DelayProfile.peak f letters = DelayProfile.peak g letters := by rw [show f = g from funext h]

/-- Once the limit exceeds the longest way in plus the longest way out, every further
press costs the same number of slots, the largest number of missing moves of a letter. -/
theorem one_more (letters : List A) {P S : Nat} (hP : ∀ q, p q ≤ P) (hS : ∀ q, t q ≤ S)
    (wide : P + S ≤ N) :
    cost letters (totals (src R p)) (totals (dst R (N+1) t)) (N+1) =
      cost letters (totals (src R p)) (totals (dst R N t)) N +
        DelayProfile.peak (fun a => (lacking R a).length) letters := by
  have full : ∀ a i, P < i → totals (src R p) a i = (lacking R a).length := by
    intro a i lt
    unfold totals src
    rw [DelayProfile.all_before (fun d hd => ?_),List.length_map]
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hd
    exact Nat.le_trans (Nat.succ_le_succ (hP q)) lt
  have empty : ∀ L a i, i + S ≤ L → totals (dst R L t) a i = 0 := by
    intro L a i le
    unfold totals dst
    refine DelayProfile.none_before fun d hd => ?_
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    have := hS j
    show i < L + 1 - t j
    omega
  have moved : ∀ a i, totals (dst R (N+1) t) a (i+1) = totals (dst R N t) a i := by
    intro a i
    unfold totals dst
    induction missed R a with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons,List.map_cons,count,count,ih]
      have := hS j
      have : (id (N+1+1 - t j) ≤ i+1) = (id (N+1 - t j) ≤ i) := propext (by
        show N+1+1 - t j ≤ i+1 ↔ N+1 - t j ≤ i
        omega)
      simp only [this]
  have low : ∀ i, i ≤ P → cost letters (totals (src R p)) (totals (dst R (N+1) t)) i =
      cost letters (totals (src R p)) (totals (dst R N t)) i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro le
      rw [cost,cost,ih (by omega)]
      refine congrArg _ (peak_congr fun a => ?_)
      rw [empty _ a (i+1) (by omega),empty _ a (i+1) (by omega)]
  have high : ∀ k, cost letters (totals (src R p)) (totals (dst R (N+1) t)) (P+k+1) =
      cost letters (totals (src R p)) (totals (dst R N t)) (P+k) +
        DelayProfile.peak (fun a => (lacking R a).length) letters := by
    intro k
    induction k with
    | zero =>
      rw [cost,Nat.add_zero,low P (Nat.le_refl _)]
      refine congrArg _ (peak_congr fun a => ?_)
      rw [full a _ (by omega),empty _ a (P+1) (by omega)]
      rfl
    | succ k ih =>
      have same : DelayProfile.need letters (totals (src R p)) (totals (dst R (N+1) t)) (P+k+1+1) =
          DelayProfile.need letters (totals (src R p)) (totals (dst R N t)) (P+k+1) :=
        peak_congr fun a => by rw [moved,full a _ (by omega),full a _ (by omega)]
      have next : cost letters (totals (src R p)) (totals (dst R N t)) (P+k+1) =
          cost letters (totals (src R p)) (totals (dst R N t)) (P+k) +
            DelayProfile.need letters (totals (src R p)) (totals (dst R N t)) (P+k+1) := rfl
      show cost letters _ _ (P+k+1+1) = cost letters _ _ (P+k+1) + _
      rw [cost,ih,same,next]
      omega
  have := high (N-P)
  rw [show P + (N-P) = N by omega] at this
  exact this

theorem Times.later (h : Times R N p t) {L : Nat} (le : N ≤ L) : Times R L p t :=
  ⟨h.reach,h.near,h.leave,h.last,fun q => Nat.le_trans (h.states q) le,
    fun a q j m => Nat.le_trans (h.moves a q j m) le⟩

theorem bound (R : Rule A) (f : R.State → Nat) : ∃ B, ∀ q, f q ≤ B := by
  have : ∀ l : List R.State, ∃ B, ∀ q ∈ l, f q ≤ B := by
    intro l
    induction l with
    | nil => exact ⟨0,fun _ h => nomatch h⟩
    | cons q l ih =>
      obtain ⟨B,h⟩ := ih
      refine ⟨max (f q) B,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.le_max_left _ _
      exact Nat.le_trans (h x hx) (Nat.le_max_right _ _)
  obtain ⟨B,h⟩ := this R.all
  exact ⟨B,fun q => h q (R.every q)⟩

/-- When a move is missing, no finite set of slots works for words of every length. -/
theorem never (letters : List A) (every : ∀ a, a ∈ letters) (h : Times R N p t) {a : A} {q : R.State}
    (miss : R.move a q = none) : ¬ ∃ M : Buttons A, ∀ w, M.Wins w ↔ R.Wins w := by
  rintro ⟨M,same⟩
  obtain ⟨P,hP⟩ := bound R p
  obtain ⟨S,hS⟩ := bound R t
  have some : 1 ≤ DelayProfile.peak (fun a => (lacking R a).length) letters :=
    Nat.le_trans (List.length_pos_of_mem (mem_lacking.mpr miss))
      ((DelayProfile.peak_le (fun a => (lacking R a).length) letters _).mp (Nat.le_refl _) a (every a))
  have grows : ∀ k, k ≤ cost letters (totals (src R p)) (totals (dst R (N+P+S+k) t)) (N+P+S+k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := one_more letters hP hS (show P + S ≤ N+P+S+k by omega)
      show k+1 ≤ cost letters (totals (src R p)) (totals (dst R (N+P+S+k+1) t)) (N+P+S+k+1)
      omega
  have := (exact letters every (h.later (show N ≤ N+P+S+(M.all.length+1) by omega))).2 M
    fun w _ => same w
  have := grows (M.all.length+1)
  omega

end Upper

/-! ## Starting from the winning words -/

section Language
variable {N : Nat}

/-- A list of a part of a type, without repetitions. -/
theorem sub {X : Type} (P : X → Prop) (l : List X) (nd : l.Nodup) :
    ∃ m : List {x // P x}, m.Nodup ∧ ∀ x, x ∈ m ↔ x.val ∈ l := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,fun _ => ⟨fun h => (nomatch h),fun h => (nomatch h)⟩⟩
  | cons b l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨m,nm,h⟩ := ih nd
    by_cases yes : P b
    · refine ⟨⟨b,yes⟩::m,List.nodup_cons.mpr ⟨fun k => no ((h _).mp k),nm⟩,fun x => ?_⟩
      rw [List.mem_cons,List.mem_cons,h]
      exact or_congr_left ⟨fun e => e ▸ rfl,fun e => Subtype.ext e⟩
    refine ⟨m,nm,fun x => ?_⟩
    rw [h,List.mem_cons]
    exact ⟨.inr,fun k => k.resolve_left fun e => yes (e ▸ x.property)⟩

/-- The slot lies on a winning word of at most N letters. -/
def Live (M : Buttons A) (N : Nat) (x : M.Slot) : Prop :=
  ∃ u v, M.run M.start u = x ∧ M.run x v = M.goal ∧ u.length + v.length ≤ N

/-- So does this press. -/
def Crossed (M : Buttons A) (N : Nat) (a : A) (x : M.Slot) : Prop :=
  ∃ u v, M.run M.start u = x ∧ M.run (M.press a x) v = M.goal ∧ u.length + 1 + v.length ≤ N

theorem crossed_live {M : Buttons A} {a : A} {x : M.Slot} (h : Crossed M N a x) :
    Live M N (M.press a x) := by
  obtain ⟨u,v,hu,hv,le⟩ := h
  exact ⟨u ++ [a],v,by rw [M.run_append,hu]; rfl,hv,by rw [List.length_append]; exact le⟩

open Classical in
/-- Keep only the slots and presses of winning words. -/
noncomputable def core (M : Buttons A) (N : Nat) (win : ∃ w, w.length ≤ N ∧ M.Wins w) : Rule A where
  State := {x // Live M N x}
  all := Classical.choose (sub (Live M N) M.all M.nodup)
  nodup := (Classical.choose_spec (sub (Live M N) M.all M.nodup)).1
  every x := ((Classical.choose_spec (sub (Live M N) M.all M.nodup)).2 x).mpr (M.every _)
  start := ⟨M.start,by
    obtain ⟨w,le,h⟩ := win
    exact ⟨[],w,rfl,h,by rw [List.length_nil,Nat.zero_add]; exact le⟩⟩
  goal := ⟨M.goal,by
    obtain ⟨w,le,h⟩ := win
    exact ⟨w,[],h,rfl,le⟩⟩
  move a x := if h : Crossed M N a x.val then some ⟨M.press a x.val,crossed_live h⟩ else none
  single := by
    intro a q q' j h h'
    dsimp only at h h'
    by_cases c : Crossed M N a q.val
    · by_cases c' : Crossed M N a q'.val
      · rw [dif_pos c] at h
        rw [dif_pos c'] at h'
        have := congrArg Subtype.val (Option.some.inj (h.trans h'.symm))
        exact Subtype.ext (M.press_inj this)
      rw [dif_neg c'] at h'
      exact nomatch h'
    rw [dif_neg c] at h
    exact nomatch h

variable {M : Buttons A} {win : ∃ w, w.length ≤ N ∧ M.Wins w}

theorem core_move {a : A} {x : (core M N win).State} (h : Crossed M N a x.val) :
    (core M N win).move a x = some ⟨M.press a x.val,crossed_live h⟩ := dif_pos h

theorem core_press {a : A} {x y : (core M N win).State} (h : (core M N win).move a x = some y) :
    Crossed M N a x.val ∧ y.val = M.press a x.val := by
  by_cases c : Crossed M N a x.val
  · rw [core_move c] at h
    exact ⟨c,(congrArg Subtype.val (Option.some.inj h)).symm⟩
  have : (core M N win).move a x = none := dif_neg c
  exact nomatch this.symm.trans h

/-- A winning word stays inside the kept part. -/
theorem core_win (v : List A) : ∀ (u : List A) (x : (core M N win).State), M.run M.start u = x.val →
    M.run x.val v = M.goal → u.length + v.length ≤ N →
    (core M N win).run x v = some (core M N win).goal := by
  induction v with
  | nil => exact fun _ x _ e _ => congrArg some (Subtype.ext e)
  | cons a v ih =>
    intro u x hu hv le
    rw [List.length_cons] at le
    have c : Crossed M N a x.val := ⟨u,v,hu,hv,by omega⟩
    rw [(core M N win).run_cons (core_move c)]
    exact ih (u ++ [a]) _ (by rw [M.run_append,hu]; rfl) hv (by
      rw [List.length_append,List.length_singleton]; omega)

theorem core_follows : ∀ (v : List A) (x y : (core M N win).State),
    (core M N win).run x v = some y → M.run x.val v = y.val := by
  intro v
  induction v with
  | nil => exact fun x y e => congrArg Subtype.val (Option.some.inj e)
  | cons a v ih =>
    intro x y e
    rw [Rule.run] at e
    cases m : (core M N win).move a x with
    | none => rw [m] at e; exact nomatch e
    | some z =>
      rw [m] at e
      have := ih z y e
      rw [(core_press m).2] at this
      exact this

theorem core_agrees : Agrees M (core M N win) N := by
  intro w le
  constructor
  · intro h
    exact core_win w [] _ rfl h (by rw [List.length_nil,Nat.zero_add]; exact le)
  exact fun h => core_follows w _ _ h

theorem core_trim : Trim (core M N win) N := by
  constructor
  · rintro ⟨x,u,v,hu,hv,le⟩
    have whole := core_win (win := win) (u ++ v) [] (core M N win).start rfl
      (by rw [M.run_append]; exact (congrArg (M.run · v) hu).trans hv)
      (by rw [List.length_append,List.length_nil,Nat.zero_add]; exact le)
    obtain ⟨j,a,b⟩ := (core M N win).run_split whole
    have e : j = ⟨x,u,v,hu,hv,le⟩ := Subtype.ext ((core_follows u _ _ a).symm.trans hu)
    exact ⟨u,v,e ▸ a,e ▸ b,le⟩
  intro a q j m
  obtain ⟨⟨u,v,hu,hv,le⟩,e⟩ := core_press m
  have whole := core_win (win := win) (u ++ a::v) [] (core M N win).start rfl
    (by rw [M.run_append]; exact (congrArg (M.run · (a::v)) hu).trans hv)
    (by rw [List.length_append,List.length_cons,List.length_nil]; omega)
  obtain ⟨q',b,c⟩ := (core M N win).run_split whole
  have eq : q' = q := Subtype.ext ((core_follows u _ _ b).symm.trans hu)
  subst eq
  rw [(core M N win).run_cons m] at c
  exact ⟨u,v,b,c,le⟩

/-- The buttons win on exactly these words of at most N letters. -/
def Decides (M : Buttons A) (W : List A → Prop) (N : Nat) : Prop :=
  ∀ w : List A, w.length ≤ N → (M.Wins w ↔ W w)

/-- A nonempty list of wins is possible exactly when a trimmed rule has these wins. The
theorem exact then gives the least number of slots from any such rule. -/
theorem possible (letters : List A) (every : ∀ a, a ∈ letters) (W : List A → Prop)
    (some : ∃ w, w.length ≤ N ∧ W w) :
    (∃ M : Buttons A, Decides M W N) ↔
      ∃ R : Rule A, Trim R N ∧ ∀ w, w.length ≤ N → (R.Wins w ↔ W w) := by
  constructor
  · rintro ⟨M,dec⟩
    obtain ⟨w,le,h⟩ := some
    have win : ∃ w, w.length ≤ N ∧ M.Wins w := ⟨w,le,(dec w le).mpr h⟩
    exact ⟨core M N win,core_trim,fun w le => (core_agrees w le).symm.trans (dec w le)⟩
  rintro ⟨R,trim,same⟩
  obtain ⟨p,t,h⟩ := times trim
  obtain ⟨⟨M,agree,_⟩,_⟩ := exact letters every h
  exact ⟨M,fun w le => (agree w le).trans (same w le)⟩

/-- Without any win two slots are needed and enough. -/
theorem no_wins (N : Nat) : (∃ M : Buttons A, Decides M (fun _ => False) N ∧ M.all.length = 2) ∧
    ∀ M : Buttons A, Decides M (fun _ => False) N → 2 ≤ M.all.length := by
  constructor
  · let M : Buttons A := ⟨Bool,[false,true],by decide,by decide,false,true,fun _ x => x,fun _ x => x,
      fun _ _ => rfl,fun _ _ => rfl⟩
    have still : ∀ (w : List A) x, M.run x w = x := by
      intro w
      induction w with
      | nil => exact fun _ => rfl
      | cons _ _ ih => exact fun x => ih x
    exact ⟨M,fun w _ => ⟨fun h => Bool.noConfusion ((still w false).symm.trans h),False.elim⟩,rfl⟩
  intro M dec
  have ne : M.start ≠ M.goal := fun e => (dec [] (Nat.zero_le _)).mp e
  match h : M.all with
  | [] => exact nomatch h ▸ M.every M.start
  | [x] =>
    have a := M.every M.start
    have b := M.every M.goal
    rw [h] at a b
    exact (ne ((List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm)).elim
  | _::_::_ => exact Nat.le_add_left 2 _

end Language

/-! ## The five-slot challenge -/

/-- Letters a, b, c are 0, 1, 2. From 0 the letter a leads to the goal 1, and b leads to
2, from where c leads to the goal. -/
def two : Rule (Fin 3) where
  State := Fin 3
  all := [0,1,2]
  nodup := by decide
  every := by decide
  start := 0
  goal := 1
  move a q := if a = 0 ∧ q = 0 then some 1 else if a = 1 ∧ q = 0 then some 2 else
    if a = 2 ∧ q = 2 then some 1 else none
  single := by decide

instance (n : Nat) : OfNat two.State n := inferInstanceAs (OfNat (Fin 3) n)
instance : DecidableEq two.State := inferInstanceAs (DecidableEq (Fin 3))

def early : Fin 3 → Nat := fun q => if q = 0 then 0 else 1
def still : Fin 3 → Nat := fun q => if q = 1 then 0 else 1

theorem two_stuck (w : List (Fin 3)) (q : two.State) (h : two.run 1 w = some q) : w = [] ∧ q = 1 := by
  cases w with
  | nil => exact ⟨rfl,(Option.some.inj h).symm⟩
  | cons a w =>
    have none : ∀ a, two.move a 1 = none := by decide
    rw [Rule.run,none a] at h
    exact nomatch h

theorem two_late (w : List (Fin 3)) (q : two.State) (h : two.run 2 w = some q) :
    w = [] ∧ q = 2 ∨ w = [2] ∧ q = 1 := by
  cases w with
  | nil => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  | cons a w =>
    rw [Rule.run] at h
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact nomatch h
    · exact nomatch h
    obtain ⟨rfl,e⟩ := two_stuck w q h
    exact .inr ⟨rfl,e⟩

theorem two_start (w : List (Fin 3)) (q : two.State) (h : two.run 0 w = some q) :
    w = [] ∧ q = 0 ∨ w = [0] ∧ q = 1 ∨ w = [1] ∧ q = 2 ∨ w = [1,2] ∧ q = 1 := by
  cases w with
  | nil => exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  | cons a w =>
    rw [Rule.run] at h
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl|rfl|rfl
    · obtain ⟨rfl,e⟩ := two_stuck w q h
      exact .inr (.inl ⟨rfl,e⟩)
    · rcases two_late w q h with ⟨rfl,e⟩|⟨rfl,e⟩
      · exact .inr (.inr (.inl ⟨rfl,e⟩))
      exact .inr (.inr (.inr ⟨rfl,e⟩))
    exact nomatch h

theorem two_wins (w : List (Fin 3)) : two.Wins w ↔ w = [0] ∨ w = [1,2] := by
  constructor
  · intro h
    rcases two_start w 1 h with ⟨_,e⟩|⟨e,_⟩|⟨_,e⟩|⟨e,_⟩
    · exact nomatch e
    · exact .inl e
    · exact nomatch e
    exact .inr e
  rintro (rfl|rfl) <;> rfl

theorem two_times {N : Nat} (big : 2 ≤ N) : Times two N early still := by
  have all : ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2 := by decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro q
    rcases all q with rfl|rfl|rfl
    · exact ⟨[],rfl,rfl⟩
    · exact ⟨[0],rfl,rfl⟩
    exact ⟨[1],rfl,rfl⟩
  · intro q u h
    rcases two_start u q h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · intro q
    rcases all q with rfl|rfl|rfl
    · exact ⟨[0],rfl,rfl⟩
    · exact ⟨[],rfl,rfl⟩
    exact ⟨[2],rfl,rfl⟩
  · intro q v h
    rcases all q with rfl|rfl|rfl
    · rcases two_start v 1 h with ⟨_,e⟩|⟨rfl,_⟩|⟨_,e⟩|⟨rfl,_⟩
      · exact nomatch e
      · decide
      · exact nomatch e
      decide
    · exact Nat.zero_le _
    rcases two_late v 1 h with ⟨_,e⟩|⟨rfl,_⟩
    · exact nomatch e
    decide
  · have : ∀ q, early q + still q ≤ 2 := by decide
    exact fun q => Nat.le_trans (this q) big
  have : ∀ a q j : Fin 3, two.move a q = some j → early q + 1 + still j ≤ 2 := by decide
  exact fun a q j m => Nat.le_trans (this a q j m) big

theorem two_cost {N : Nat} (big : 2 ≤ N) :
    cost [0,1,2] (totals (src two early)) (totals (dst two N still)) N = 2*N-2 := by
  have need : ∀ i, DelayProfile.need [0,1,2] (totals (src two early)) (totals (dst two N still)) (i+1) =
      if i = 0 then 1 else if i+1 < N then 2 else if i+1 = N then 1 else 0 := by
    intro i
    have l0 : lacking two 0 = [1,2] := by unfold lacking; simp [two,List.filter]
    have l1 : lacking two 1 = [1,2] := by unfold lacking; simp [two,List.filter]
    have l2 : lacking two 2 = [0,1] := by unfold lacking; simp [two,List.filter]
    have m0 : missed two 0 = [0,2] := by unfold missed; simp [two,List.filter]
    have m1 : missed two 1 = [0,1] := by unfold missed; simp [two,List.filter]
    have m2 : missed two 2 = [0,2] := by unfold missed; simp [two,List.filter]
    have e0 : early (0 : two.State) = 0 := rfl
    have e1 : early (1 : two.State) = 1 := rfl
    have e2 : early (2 : two.State) = 1 := rfl
    have f0 : still (0 : two.State) = 1 := rfl
    have f1 : still (1 : two.State) = 0 := rfl
    have f2 : still (2 : two.State) = 1 := rfl
    simp only [DelayProfile.need,DelayProfile.peak,totals,src,dst,l0,l1,l2,m0,m1,m2,List.map,count,id,
      e0,e1,e2,f0,f1,f2]
    have a : (0+1 ≤ i+1) = True := eq_true (by omega)
    by_cases h : i = 0
    · have b : (1+1 ≤ i+1) = False := eq_false (by omega)
      have c : (N+1-1 ≤ i+1) = False := eq_false (by omega)
      have d : (N+1-0 ≤ i+1) = False := eq_false (by omega)
      rw [if_pos h]
      simp only [a,b,c,d,if_true,if_false]
      rfl
    have b : (1+1 ≤ i+1) = True := eq_true (by omega)
    by_cases k : i+1 < N
    · have c : (N+1-1 ≤ i+1) = False := eq_false (by omega)
      have d : (N+1-0 ≤ i+1) = False := eq_false (by omega)
      rw [if_neg h,if_pos k]
      simp only [a,b,c,d,if_true,if_false]
      rfl
    have c : (N+1-1 ≤ i+1) = True := eq_true (by omega)
    by_cases l : i+1 = N
    · have d : (N+1-0 ≤ i+1) = False := eq_false (by omega)
      rw [if_neg h,if_neg k,if_pos l]
      simp only [a,b,c,d,if_true,if_false]
      rfl
    have d : (N+1-0 ≤ i+1) = True := eq_true (by omega)
    rw [if_neg h,if_neg k,if_neg l]
    simp only [a,b,c,d,if_true,if_false]
    rfl
  have low : ∀ i, i+1 < N → cost [0,1,2] (totals (src two early)) (totals (dst two N still)) (i+1) = 2*i+1 := by
    intro i
    induction i with
    | zero => intro _; rw [cost,cost,need]; rfl
    | succ i ih =>
      intro lt
      rw [cost,ih (by omega),need,if_neg (by omega),if_pos lt]
      omega
  obtain ⟨m,rfl⟩ : ∃ m, N = m+2 := ⟨N-2,by omega⟩
  rw [cost,low m (by omega),need,if_neg (by omega),if_neg (by omega),if_pos rfl]
  omega

/-- The fewest slots on which a and bc are the only wins in at most N presses. -/
theorem challenge {N : Nat} (big : 2 ≤ N) :
    (∃ M : Buttons (Fin 3), Decides M (fun w => w = [0] ∨ w = [1,2]) N ∧ M.all.length = 2*N+1) ∧
    ∀ M : Buttons (Fin 3), Decides M (fun w => w = [0] ∨ w = [1,2]) N → 2*N+1 ≤ M.all.length := by
  have h := exact [0,1,2] (by decide) (two_times big)
  have size : two.all.length + cost [0,1,2] (totals (src two early)) (totals (dst two N still)) N =
      2*N+1 := by
    rw [two_cost big]
    show 3 + (2*N-2) = 2*N+1
    omega
  rw [size] at h
  constructor
  · obtain ⟨M,agree,e⟩ := h.1
    exact ⟨M,fun w le => (agree w le).trans (two_wins w),e⟩
  exact fun M dec => h.2 M fun w le => (dec w le).trans (two_wins w).symm

end DelaySlots
