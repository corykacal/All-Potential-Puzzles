-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
The fewest slots of every color for reversible buttons, research/boards/delay_colors.md.

One token stands on one of finitely many slots. Every button is a fixed permutation of the
slots, so every press can be taken back. Every slot shows one fixed color. A rule says which
color the player must see after each sequence of presses. The rule itself may be any machine
with finitely many states, also one that forgets. The buttons have to agree with the rule on
every sequence of at most H presses, the empty one included.

Theorem `exact`. Carry one number for each class of states that the remaining presses cannot
tell apart. Start with one for the class of the start. At each press replace the number of a
class by the largest of two things: what its parts carried before, and, for each button, what
the classes carried that this button sends there. After H presses the numbers of the colors
are the fewest slots of each color. No buttons have fewer slots of any color, and one set of
buttons attains all these minima at once. `region` says that every larger supply of colors
works too and nothing else does.

`last_button` is the standard expensive rule. To show which of two buttons was pressed last
through H presses takes exactly 2^(H-1) slots of each color for H at least one.

Not covered: the growth for large H, the closed formula for patterns, buttons that undo
themselves, the cost of the routes between slots, and any printed part. The player has no
other memory and the count H is kept by a referee.
-/
set_option autoImplicit false

namespace ButtonColors

/-! ## Rules and buttons -/

/-- A machine with finitely many states and one color for each state. Moves may merge. -/
structure Rule (A C : Type) where
  State : Type
  all : List State
  every : ∀ q, q ∈ all
  start : State
  step : State → A → State
  color : State → C

/-- Slots 0, 1, ... Every button is a permutation of the slots. -/
structure Buttons (A C : Type) where
  size : Nat
  start : Fin size
  press : A → Fin size → Fin size
  undo : A → Fin size → Fin size
  undo_press : ∀ a x, undo a (press a x) = x
  press_undo : ∀ a x, press a (undo a x) = x
  color : Fin size → C

variable {A C : Type}

def Rule.run (R : Rule A C) : R.State → List A → R.State
  | q, [] => q
  | q, a::w => R.run (R.step q a) w

def Buttons.run (M : Buttons A C) : Fin M.size → List A → Fin M.size
  | x, [] => x
  | x, a::w => M.run (M.press a x) w

/-- The buttons show what the rule asks for after every sequence of at most H presses. -/
def Buttons.Meets (M : Buttons A C) (R : Rule A C) (H : Nat) : Prop :=
  ∀ w : List A, w.length ≤ H → M.color (M.run M.start w) = R.color (R.run R.start w)

/-- All slots in order. -/
def slots : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (slots n).map Fin.succ

/-- The number of slots of one color. -/
def Buttons.count [DecidableEq C] (M : Buttons A C) (c : C) : Nat :=
  (slots M.size).countP fun x => decide (M.color x = c)

/-! ## The recurrence -/

section Recurrence
variable [DecidableEq C] (R : Rule A C) (letters : List A)

/-- No sequence of at most t presses tells the two states apart, see `same_iff`. -/
def same : Nat → R.State → R.State → Bool
  | 0, q, r => decide (R.color q = R.color r)
  | t+1, q, r => decide (R.color q = R.color r) &&
      letters.all fun a => same t (R.step q a) (R.step r a)

/-- One member of each class. -/
def keep {X : Type} (r : X → X → Bool) : List X → List X
  | [] => []
  | x::l => if (keep r l).any (r x) then keep r l else x :: keep r l

def total {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x::l => f x + total f l

def best {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x::l => max (f x) (best f l)

/-- The number carried by the class of u when n presses are made and t remain. -/
def need : Nat → Nat → R.State → Nat
  | 0, t, u => if same R letters t R.start u then 1 else 0
  | n+1, t, u => max
      (total (fun p => if same R letters t p u then need n (t+1) p else 0)
        (keep (same R letters (t+1)) R.all))
      (best (fun a => total (fun p => if same R letters t (R.step p a) u then need n (t+1) p else 0)
        (keep (same R letters (t+1)) R.all)) letters)

/-- The number carried by a color after H presses. -/
def cost (H : Nat) (c : C) : Nat :=
  total (fun p => if decide (R.color p = c) then need R letters H 0 p else 0)
    (keep (same R letters 0) R.all)

end Recurrence

/-! ## Lists -/

section Lists
variable {X Y : Type}

theorem total_congr {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, f x = g x) : total f l = total g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total,total,h x (List.mem_cons_self _ _),ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem total_add (f g : X → Nat) (l : List X) : total (fun x => f x + g x) l = total f l + total g l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [total,total,total,ih]; omega

theorem total_zero {f : X → Nat} {l : List X} (h : ∀ x ∈ l, f x = 0) : total f l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total,h x (List.mem_cons_self _ _),ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem le_best (f : X → Nat) {l : List X} {x : X} (h : x ∈ l) : f x ≤ best f l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [best]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem best_le {f : X → Nat} {l : List X} {b : Nat} (h : ∀ x ∈ l, f x ≤ b) : best f l ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    exact Nat.max_le.mpr ⟨h y (List.mem_cons_self _ _),ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem best_congr {f g : X → Nat} {l : List X} (h : ∀ x ∈ l, f x = g x) : best f l = best g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [best,best,h x (List.mem_cons_self _ _),ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Different entries of a list that lie in another list and pass a test are counted there. -/
theorem le_countP {L l : List X} (p : X → Bool) (nd : L.Nodup) (sub : ∀ x ∈ L, x ∈ l)
    (yes : ∀ x ∈ L, p x = true) : L.length ≤ l.countP p := by
  induction L generalizing l with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    obtain ⟨s,t,rfl⟩ := List.append_of_mem (sub x (List.mem_cons_self _ _))
    rw [List.perm_middle.countP_eq p,List.countP_cons,if_pos (yes x (List.mem_cons_self _ _))]
    have nd' := List.pairwise_cons.mp nd
    refine Nat.succ_le_succ (ih nd'.2 (fun y hy => ?_) fun y hy => yes y (List.mem_cons_of_mem _ hy))
    rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp (sub y (List.mem_cons_of_mem _ hy))) with e|h
    · exact (nd'.1 y hy e.symm).elim
    exact h

theorem nodup_length {L l : List X} (nd : L.Nodup) (sub : ∀ x ∈ L, x ∈ l) : L.length ≤ l.length := by
  have h := le_countP (fun _ => true) nd sub fun _ _ => rfl
  exact Nat.le_trans h (List.countP_le_length _)

theorem mem_slots : ∀ {n : Nat} (x : Fin n), x ∈ slots n
  | n+1, x => by
    cases x using Fin.cases with
    | zero => exact List.mem_cons_self _ _
    | succ i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,mem_slots i,rfl⟩)

theorem slots_nodup : ∀ n, (slots n).Nodup
  | 0 => .nil
  | n+1 => by
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_,List.pairwise_map.mpr
      ((slots_nodup n).imp fun h e => h (Fin.succ_inj.mp e))⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (Fin.succ_ne_zero i).symm

theorem slots_length : ∀ n, (slots n).length = n
  | 0 => rfl
  | n+1 => by rw [slots,List.length_cons,List.length_map,slots_length n]

end Lists

/-! ## Classes -/

section Classes
variable [DecidableEq C] {R : Rule A C} {letters : List A}

theorem same_refl : ∀ t q, same R letters t q q = true
  | 0, _ => decide_eq_true rfl
  | t+1, _ => by
    rw [same,decide_eq_true rfl,Bool.true_and]
    exact List.all_eq_true.mpr fun a _ => same_refl t _

theorem same_symm : ∀ {t q r}, same R letters t q r = true → same R letters t r q = true
  | 0, _, _, h => decide_eq_true (of_decide_eq_true h).symm
  | t+1, _, _, h => by
    rw [same,Bool.and_eq_true] at h ⊢
    exact ⟨decide_eq_true (of_decide_eq_true h.1).symm,
      List.all_eq_true.mpr fun a m => same_symm (List.all_eq_true.mp h.2 a m)⟩

theorem same_trans : ∀ {t q r s}, same R letters t q r = true → same R letters t r s = true →
    same R letters t q s = true
  | 0, _, _, _, h, k => decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k))
  | t+1, _, _, _, h, k => by
    rw [same,Bool.and_eq_true] at h k ⊢
    exact ⟨decide_eq_true ((of_decide_eq_true h.1).trans (of_decide_eq_true k.1)),
      List.all_eq_true.mpr fun a m =>
        same_trans (List.all_eq_true.mp h.2 a m) (List.all_eq_true.mp k.2 a m)⟩

theorem same_color : ∀ {t q r}, same R letters t q r = true → R.color q = R.color r
  | 0, _, _, h => of_decide_eq_true h
  | _+1, _, _, h => by
    rw [same,Bool.and_eq_true] at h
    exact of_decide_eq_true h.1

theorem same_step {t : Nat} {q r : R.State} {a : A} (h : same R letters (t+1) q r = true)
    (m : a ∈ letters) : same R letters t (R.step q a) (R.step r a) = true := by
  rw [same,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 a m

theorem same_less : ∀ {t q r}, same R letters (t+1) q r = true → same R letters t q r = true
  | 0, _, _, h => decide_eq_true (same_color h)
  | t+1, _, _, h => by
    rw [same,Bool.and_eq_true]
    exact ⟨decide_eq_true (same_color h),List.all_eq_true.mpr fun a m => same_less (same_step h m)⟩

theorem same_mono {t u : Nat} {q r : R.State} (le : t ≤ u) (h : same R letters u q r = true) :
    same R letters t q r = true := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (same_less h)

/-- The test says what it should: no sequence of at most t presses tells the states apart. -/
theorem same_iff (every : ∀ a, a ∈ letters) : ∀ {t q r}, same R letters t q r = true ↔
    ∀ w : List A, w.length ≤ t → R.color (R.run q w) = R.color (R.run r w)
  | 0, q, r => by
    constructor
    · intro h w l
      cases w with
      | nil => exact same_color h
      | cons _ _ => exact absurd l (Nat.not_succ_le_zero _)
    exact fun h => decide_eq_true (h [] (Nat.le_refl _))
  | t+1, q, r => by
    constructor
    · intro h w l
      cases w with
      | nil => exact same_color h
      | cons a w => exact (same_iff every).mp (same_step h (every a)) w (Nat.le_of_succ_le_succ l)
    intro h
    rw [same,Bool.and_eq_true]
    exact ⟨decide_eq_true (h [] (Nat.zero_le _)),List.all_eq_true.mpr fun a _ =>
      (same_iff every).mpr fun w l => h (a::w) (Nat.succ_le_succ l)⟩

/-- The classes of t remaining presses. -/
def classes (R : Rule A C) (letters : List A) (t : Nat) : List R.State := keep (same R letters t) R.all

theorem keep_sound {X : Type} {r : X → X → Bool} (refl : ∀ x, r x x = true) :
    ∀ {l : List X} {x : X}, x ∈ l → ∃ p ∈ keep r l, r x p = true
  | y::l, x, h => by
    rw [keep]
    by_cases k : (keep r l).any (r y) = true
    · rw [if_pos k]
      rcases List.mem_cons.mp h with rfl|h
      · obtain ⟨p,m,e⟩ := List.any_eq_true.mp k
        exact ⟨p,m,e⟩
      exact keep_sound refl h
    rw [if_neg k]
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨x,List.mem_cons_self _ _,refl x⟩
    obtain ⟨p,m,e⟩ := keep_sound refl h
    exact ⟨p,List.mem_cons_of_mem _ m,e⟩

theorem keep_apart {X : Type} (r : X → X → Bool) :
    ∀ l : List X, (keep r l).Pairwise fun x y => r x y = false
  | [] => .nil
  | y::l => by
    rw [keep]
    by_cases k : (keep r l).any (r y) = true
    · rw [if_pos k]; exact keep_apart r l
    rw [if_neg k]
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_,keep_apart r l⟩
    cases e : r y z with
    | false => rfl
    | true => exact (k (List.any_eq_true.mpr ⟨z,hz,e⟩)).elim

theorem class_of (t : Nat) (q : R.State) : ∃ p ∈ classes R letters t, same R letters t q p = true :=
  keep_sound (same_refl t) (R.every q)

/-- Exactly one class contains a given state. -/
theorem total_one {t : Nat} {q : R.State} (g : R.State → Nat)
    (resp : ∀ p, same R letters t q p = true → g p = g q) :
    total (fun p => if same R letters t q p then g p else 0) (classes R letters t) = g q := by
  have key : ∀ l : List R.State, l.Pairwise (fun x y => same R letters t x y = false) →
      (∃ p ∈ l, same R letters t q p = true) →
      total (fun p => if same R letters t q p then g p else 0) l = g q := by
    intro l
    induction l with
    | nil => intro _ h; obtain ⟨_,h,_⟩ := h; cases h
    | cons x l ih =>
      intro pw ex
      rw [total]
      obtain ⟨px,pl⟩ := List.pairwise_cons.mp pw
      by_cases h : same R letters t q x = true
      · rw [if_pos h,resp x h,total_zero fun y hy => ?_]
        rfl
        by_cases k : same R letters t q y = true
        · have := px y hy
          rw [same_trans (same_symm h) k] at this
          cases this
        exact if_neg k
      rw [if_neg h,ih pl ?_,Nat.zero_add]
      obtain ⟨p,m,e⟩ := ex
      rcases List.mem_cons.mp m with rfl|m
      · exact (h e).elim
      exact ⟨p,m,e⟩
  exact key _ (keep_apart _ _) (class_of t q)

/-- A list of states counted class by class. -/
theorem split {t : Nat} {P : R.State → Bool}
    (resp : ∀ x y, same R letters t x y = true → P x = P y) (l : List R.State) :
    l.countP P = total (fun p => if P p then l.countP (fun x => same R letters t x p) else 0)
      (classes R letters t) := by
  induction l with
  | nil =>
    rw [total_zero fun p _ => ?_]
    · rfl
    by_cases h : P p = true
    · rw [if_pos h]; rfl
    exact if_neg h
  | cons x l ih =>
    have e : ∀ p ∈ classes R letters t,
        (if P p then (x::l).countP (fun x => same R letters t x p) else 0) =
        (if P p then l.countP (fun x => same R letters t x p) else 0) +
        (if same R letters t x p then (if P p then 1 else 0) else 0) := by
      intro p _
      rw [List.countP_cons]
      by_cases h : P p = true
      · rw [if_pos h,if_pos h,if_pos h]
      rw [if_neg h,if_neg h,if_neg h]
      by_cases k : same R letters t x p = true
      · rw [if_pos k]
      rw [if_neg k]
    rw [total_congr e,total_add,← ih,total_one (fun p => if P p then 1 else 0) fun p h => by
      show (if P p then 1 else 0) = if P x then 1 else 0
      rw [resp x p h],List.countP_cons]

theorem need_same {n t : Nat} {u v : R.State} (h : same R letters t u v = true) :
    need R letters n t u = need R letters n t v := by
  have e : ∀ p, same R letters t p u = same R letters t p v := fun p => by
    cases k : same R letters t p u with
    | true => exact (same_trans k h).symm
    | false =>
      cases l : same R letters t p v with
      | false => rfl
      | true => rw [same_trans l (same_symm h)] at k; cases k
  cases n with
  | zero => rw [need,need,e]
  | succ n => simp only [need,e]

end Classes

/-! ## No buttons can do with fewer -/

theorem Rule.run_append (R : Rule A C) (q : R.State) (u v : List A) :
    R.run q (u ++ v) = R.run (R.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem Buttons.run_append (M : Buttons A C) (x : Fin M.size) (u v : List A) :
    M.run x (u ++ v) = M.run (M.run x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem Buttons.press_inj (M : Buttons A C) {a : A} {x y : Fin M.size}
    (h : M.press a x = M.press a y) : x = y := by
  rw [← M.undo_press a x,h,M.undo_press]

section Lower
variable [DecidableEq C] {R : Rule A C} {letters : List A}

/-- Slot x is reached by at most n presses in a state of the class of q. -/
def At (M : Buttons A C) (R : Rule A C) (letters : List A) (n t : Nat) (q : R.State)
    (x : Fin M.size) : Prop :=
  ∃ w : List A, w.length ≤ n ∧ M.run M.start w = x ∧ same R letters t (R.run R.start w) q = true

/-- Different classes use different slots. -/
theorem at_class {M : Buttons A C} {n t : Nat} (every : ∀ a, a ∈ letters) (ok : M.Meets R (n+t))
    {p q : R.State} {x : Fin M.size} (h : At M R letters n t p x) (k : At M R letters n t q x) :
    same R letters t p q = true := by
  obtain ⟨w,l,e,s⟩ := h
  obtain ⟨w',l',e',s'⟩ := k
  refine same_trans (same_symm s) (same_trans ((same_iff every).mpr fun v lv => ?_) s')
  rw [← R.run_append,← R.run_append,← ok (w ++ v) (by rw [List.length_append]; omega),
    ← ok (w' ++ v) (by rw [List.length_append]; omega),M.run_append,M.run_append,e,e']

/-- Lists of different slots for the classes that pass a test can be put together. -/
theorem gather {X Y : Type} {r : X → X → Bool} {S : X → Y → Prop} {f : X → Nat} (test : X → Bool)
    (meet : ∀ p q y, S p y → S q y → r p q = true) :
    ∀ l : List X, l.Pairwise (fun x y => r x y = false) →
      (∀ p ∈ l, ∃ L : List Y, L.Nodup ∧ (∀ y ∈ L, S p y) ∧ f p ≤ L.length) →
      ∃ L : List Y, L.Nodup ∧ (∀ y ∈ L, ∃ p ∈ l, test p = true ∧ S p y) ∧
        total (fun p => if test p then f p else 0) l ≤ L.length := by
  intro l
  induction l with
  | nil => exact fun _ _ => ⟨[],.nil,(fun _ h => nomatch h),Nat.le_refl _⟩
  | cons p l ih =>
    intro pw have_
    obtain ⟨pl,pw⟩ := List.pairwise_cons.mp pw
    obtain ⟨L,nd,mem,len⟩ := ih pw fun q hq => have_ q (List.mem_cons_of_mem _ hq)
    rw [total]
    by_cases h : test p = true
    · obtain ⟨K,ndK,memK,lenK⟩ := have_ p (List.mem_cons_self _ _)
      refine ⟨K ++ L,List.pairwise_append.mpr ⟨ndK,nd,fun x hx y hy e => ?_⟩,fun y hy => ?_,?_⟩
      · obtain ⟨q,hq,_,s⟩ := mem y hy
        have := meet p q x (memK x hx) (e ▸ s)
        rw [pl q hq] at this
        cases this
      · rcases List.mem_append.mp hy with hy|hy
        · exact ⟨p,List.mem_cons_self _ _,h,memK y hy⟩
        obtain ⟨q,hq,t,s⟩ := mem y hy
        exact ⟨q,List.mem_cons_of_mem _ hq,t,s⟩
      rw [if_pos h,List.length_append]
      omega
    refine ⟨L,nd,fun y hy => ?_,?_⟩
    · obtain ⟨q,hq,t,s⟩ := mem y hy
      exact ⟨q,List.mem_cons_of_mem _ hq,t,s⟩
    rw [if_neg h]
    omega

theorem best_ind {P : Nat → Prop} (zero : P 0) (both : ∀ x y, P x → P y → P (max x y))
    {X : Type} {f : X → Nat} {l : List X} (h : ∀ x ∈ l, P (f x)) : P (best f l) := by
  induction l with
  | nil => exact zero
  | cons x l ih =>
    exact both _ _ (h x (List.mem_cons_self _ _)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- After n presses the class of q holds at least its number of slots. -/
theorem holds {M : Buttons A C} (every : ∀ a, a ∈ letters) : ∀ (n t : Nat), M.Meets R (n+t) →
    ∀ q, ∃ L : List (Fin M.size), L.Nodup ∧ (∀ x ∈ L, At M R letters n t q x) ∧
      need R letters n t q ≤ L.length
  | 0, t, _, q => by
    rw [need]
    by_cases h : same R letters t R.start q = true
    · rw [if_pos h]
      refine ⟨[M.start],List.pairwise_singleton _ _,fun x hx => ?_,Nat.le_refl _⟩
      cases List.mem_singleton.mp hx
      exact ⟨[],Nat.le_refl _,rfl,h⟩
    rw [if_neg h]
    exact ⟨[],.nil,(fun _ h => nomatch h),Nat.le_refl _⟩
  | n+1, t, ok, q => by
    have ok' : M.Meets R (n+(t+1)) := by
      rw [show n+(t+1) = n+1+t by omega]; exact ok
    have old := holds every n (t+1) ok'
    have apart := keep_apart (same R letters (t+1)) R.all
    have meet := fun p q x (h : At M R letters n (t+1) p x) (k : At M R letters n (t+1) q x) => at_class every ok' h k
    have both : ∀ x y : Nat,
        (∃ L : List (Fin M.size), L.Nodup ∧ (∀ z ∈ L, At M R letters (n+1) t q z) ∧ x ≤ L.length) →
        (∃ L : List (Fin M.size), L.Nodup ∧ (∀ z ∈ L, At M R letters (n+1) t q z) ∧ y ≤ L.length) →
        ∃ L : List (Fin M.size), L.Nodup ∧ (∀ z ∈ L, At M R letters (n+1) t q z) ∧ max x y ≤ L.length := by
      intro x y h k
      rcases Nat.le_total x y with le | le
      · rw [Nat.max_eq_right le]; exact k
      rw [Nat.max_eq_left le]; exact h
    rw [need]
    apply both
    · obtain ⟨L,nd,mem,len⟩ := gather (fun p => same R letters t p q) meet _ apart fun p _ => old p
      refine ⟨L,nd,fun x hx => ?_,len⟩
      obtain ⟨p,_,s,w,lw,e,k⟩ := mem x hx
      exact ⟨w,Nat.le_succ_of_le lw,e,same_trans (same_less k) s⟩
    refine best_ind ⟨[],.nil,(fun _ h => nomatch h),Nat.le_refl _⟩ both fun a m => ?_
    obtain ⟨L,nd,mem,len⟩ := gather (fun p => same R letters t (R.step p a) q) meet _ apart
      fun p _ => old p
    refine ⟨L.map (M.press a),List.pairwise_map.mpr (nd.imp fun h e => h (M.press_inj e)),
      fun y hy => ?_,by rw [List.length_map]; exact len⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨p,_,s,w,lw,e,k⟩ := mem x hx
    refine ⟨w ++ [a],by rw [List.length_append]; exact Nat.succ_le_succ lw,?_,?_⟩
    · rw [M.run_append,e]; rfl
    rw [R.run_append]
    exact same_trans (same_step k m) s

/-- Every set of buttons that meets the rule has at least the computed number of each color. -/
theorem at_least {M : Buttons A C} {H : Nat} (every : ∀ a, a ∈ letters) (ok : M.Meets R H) (c : C) :
    cost R letters H c ≤ M.count c := by
  have meet := fun p q x (h : At M R letters H 0 p x) (k : At M R letters H 0 q x) => at_class (n := H) (t := 0) every ok h k
  obtain ⟨L,nd,mem,len⟩ := gather (fun p => decide (R.color p = c)) meet _
    (keep_apart (same R letters 0) R.all) fun p _ => holds (n := H) (t := 0) every ok p
  refine Nat.le_trans len (le_countP _ nd (fun x _ => mem_slots x) fun x hx => ?_)
  obtain ⟨p,_,s,w,lw,e,k⟩ := mem x hx
  exact decide_eq_true (by rw [← e,ok w lw,same_color k]; exact of_decide_eq_true s)

end Lower

/-! ## Buttons that attain all the minima -/

section Upper
variable [DecidableEq C] {R : Rule A C} {letters : List A}

/-- The states written on the slots that exist after n presses when t presses remain. -/
def pop (R : Rule A C) (letters : List A) : Nat → Nat → List R.State
  | 0, _ => [R.start]
  | n+1, t => pop R letters n (t+1) ++ (classes R letters t).bind fun u =>
      List.replicate (need R letters (n+1) t u -
        (pop R letters n (t+1)).countP fun x => same R letters t x u) u

theorem countP_bind {X Y : Type} (P : Y → Bool) (f : X → List Y) (l : List X) :
    (l.bind f).countP P = total (fun x => (f x).countP P) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.bind_cons,List.countP_append,ih,total]

theorem same_comm (t : Nat) (q r : R.State) : same R letters t q r = same R letters t r q := by
  cases h : same R letters t q r with
  | true => exact (same_symm h).symm
  | false =>
    cases k : same R letters t r q with
    | false => rfl
    | true => rw [same_symm k] at h; cases h

theorem same_resp {t : Nat} {x y u : R.State} (h : same R letters t x y = true) :
    same R letters t x u = same R letters t y u := by
  cases k : same R letters t x u with
  | true => exact (same_trans (same_symm h) k).symm
  | false =>
    cases l : same R letters t y u with
    | false => rfl
    | true => rw [same_trans h l] at k; cases k

theorem countP_copies {X : Type} (P : X → Bool) (x : X) : ∀ n,
    (List.replicate n x).countP P = if P x then n else 0
  | 0 => by rw [List.replicate_zero]; exact (ite_self _).symm
  | n+1 => by
    rw [List.replicate_succ,List.countP_cons,countP_copies P x n]
    by_cases h : P x = true
    · rw [if_pos h,if_pos h,if_pos h]
    rw [if_neg h,if_neg h,if_neg h]

/-- The slots that exist after n presses carry exactly the computed numbers. -/
theorem pop_count : ∀ (n t : Nat) (u : R.State),
    (pop R letters n t).countP (fun x => same R letters t x u) = need R letters n t u
  | 0, t, u => by rw [pop,need,List.countP_cons]; exact Nat.zero_add _
  | n+1, t, u => by
    have old : ∀ u, (pop R letters n (t+1)).countP (fun x => same R letters t x u) ≤
        need R letters (n+1) t u := fun u => by
      rw [split (t := t+1) (letters := letters) (P := fun x => same R letters t x u)
        fun x y h => same_resp (same_less h)]
      rw [total_congr fun p _ => by rw [pop_count n (t+1) p],need]
      exact Nat.le_max_left _ _
    rw [pop,List.countP_append,countP_bind,total_congr (g := fun v => if same R letters t u v then
      need R letters (n+1) t v - (pop R letters n (t+1)).countP (fun x => same R letters t x v) else 0)
      fun v _ => by rw [countP_copies,same_comm]]
    have := total_one (R := R) (letters := letters) (t := t) (q := u) (fun v =>
      need R letters (n+1) t v - (pop R letters n (t+1)).countP (fun x => same R letters t x v))
      fun p h => by
        have e : (fun x => same R letters t x p) = fun x => same R letters t x u :=
          funext fun x => by rw [same_comm t x p,same_comm t x u,same_resp h]
        show _ - _ = _ - _
        rw [need_same h,e]
    rw [classes] at this
    rw [classes,this]
    exact Nat.add_sub_cancel' (old u)

/-- The slots that a button must send into one class find room there. -/
theorem room {n t : Nat} {a : A} (m : a ∈ letters) (u : R.State) :
    (pop R letters n (t+1)).countP (fun x => same R letters t (R.step x a) u) ≤
      (pop R letters (n+1) t).countP (fun x => same R letters t x u) := by
  rw [pop_count,split (t := t+1) (letters := letters) (P := fun x => same R letters t (R.step x a) u)
    fun x y h => same_resp (same_step h m),total_congr fun p _ => by rw [pop_count n (t+1) p],need]
  exact Nat.le_trans (le_best (fun a => total (fun p => if same R letters t (R.step p a) u then
    need R letters n (t+1) p else 0) (keep (same R letters (t+1)) R.all)) m) (Nat.le_max_right _ _)

/-- The color count of the final slots. -/
theorem pop_color (H : Nat) (c : C) :
    (pop R letters H 0).countP (fun x => decide (R.color x = c)) = cost R letters H c := by
  rw [split (t := 0) (letters := letters) (P := fun x => decide (R.color x = c))
    fun x y h => by show decide _ = decide _; rw [same_color h],total_congr fun p _ => by rw [pop_count H 0 p]]
  rfl

/-- One more source finds a free target when fewer earlier sources sit in its target list. -/
theorem free {g : Nat → Nat} {i : Nat} {T : List Nat} (nd : T.Nodup)
    (few : ((List.range i).filter fun j => decide (g j ∈ T)).length < T.length) :
    ∃ y ∈ T, ∀ j < i, g j ≠ y := by
  apply Classical.byContradiction
  intro none
  have : ∀ y ∈ T, y ∈ ((List.range i).filter fun j => decide (g j ∈ T)).map g := by
    intro y hy
    apply Classical.byContradiction
    intro no
    refine none ⟨y,hy,fun j lt e => no (List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr lt,decide_eq_true (by rw [e]; exact hy)⟩,e⟩)⟩
  have := nodup_length nd this
  rw [List.length_map] at this
  omega


theorem countP_range {X : Type} (P : X → Bool) (d : X) : ∀ l : List X,
    l.countP P = (List.range l.length).countP fun i => P (l.getD i d)
  | [] => rfl
  | x::l => by
    rw [List.length_cons,List.range_succ_eq_map,List.countP_cons,List.countP_cons,List.countP_map,
      countP_range P d l]
    rfl

theorem countP_range_add (P : Nat → Bool) (m : Nat) : ∀ n, (List.range (m+n)).countP P =
    (List.range m).countP P + (List.range n).countP fun i => P (m+i)
  | 0 => rfl
  | n+1 => by
    rw [← Nat.add_assoc,List.range_succ,List.range_succ,List.countP_append,List.countP_append,
      countP_range_add P m n,Nat.add_assoc]
    rfl

theorem slots_range : ∀ n, (slots n).map Fin.val = List.range n
  | 0 => rfl
  | n+1 => by
    rw [slots,List.range_succ_eq_map,List.map_cons,List.map_map,← slots_range n,List.map_map]
    rfl

theorem countP_slots (P : Nat → Bool) (n : Nat) :
    (slots n).countP (fun x => P x.val) = (List.range n).countP P := by
  rw [← slots_range,List.countP_map]
  rfl

/-- The slots after n presses, and the state written on a slot. -/
def len (R : Rule A C) (letters : List A) (H n : Nat) : Nat := (pop R letters n (H-n)).length
def lab (R : Rule A C) (letters : List A) (H i : Nat) : R.State := (pop R letters H 0).getD i R.start

theorem pop_grows (n : Nat) : ∀ k t, ∃ l, pop R letters (n+k) t = pop R letters n (t+k) ++ l
  | 0, t => ⟨[],(List.append_nil _).symm⟩
  | k+1, t => by
    obtain ⟨l,e⟩ := pop_grows n k (t+1)
    obtain ⟨l',e'⟩ : ∃ l', pop R letters (n+(k+1)) t = pop R letters (n+k) (t+1) ++ l' := ⟨_,rfl⟩
    exact ⟨l ++ l',by rw [e',e,show t+1+k = t+(k+1) by omega,List.append_assoc]⟩

theorem pop_front {H n : Nat} (le : n ≤ H) : ∃ l, pop R letters H 0 = pop R letters n (H-n) ++ l := by
  obtain ⟨l,e⟩ := pop_grows (R := R) (letters := letters) n (H-n) 0
  rw [Nat.add_sub_cancel' le,Nat.zero_add] at e
  exact ⟨l,e⟩

theorem len_mono {H m n : Nat} (le : m ≤ n) (le' : n ≤ H) : len R letters H m ≤ len R letters H n := by
  obtain ⟨l,e⟩ := pop_grows (R := R) (letters := letters) m (n-m) (H-n)
  rw [Nat.add_sub_cancel' le,show H-n+(n-m) = H-m by omega] at e
  rw [len,len,e,List.length_append]
  exact Nat.le_add_right _ _

/-- Counting in the list of stage n is counting slots below its length. -/
theorem count_len {H n : Nat} (le : n ≤ H) (P : R.State → Bool) :
    (pop R letters n (H-n)).countP P =
      (List.range (len R letters H n)).countP fun i => P (lab R letters H i) := by
  rw [countP_range P R.start]
  refine List.countP_congr fun i hi => ?_
  obtain ⟨l,e⟩ := pop_front (R := R) (letters := letters) le
  have lt : i < (pop R letters n (H-n)).length := List.mem_range.mp hi
  show _ ↔ P ((pop R letters H 0).getD i R.start) = true
  rw [e,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left lt]

/-- What the partner of slot j under button a has to satisfy. -/
def Good (R : Rule A C) (letters : List A) (H : Nat) (a : A) (j y : Nat) : Prop :=
  ∀ n, n < H → j < len R letters H n → y < len R letters H (n+1) ∧
    same R letters (H-(n+1)) (lab R letters H y) (R.step (lab R letters H j) a) = true

theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases y : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,hm⟩ := y
      exact ih m lt hm
    exact ⟨n,hn,fun m hm => Nat.le_of_not_lt fun lt => y ⟨m,lt,hm⟩⟩

/-- One button, slot after slot. -/
theorem place {H N : Nat} {a : A} (m : a ∈ letters) (big : len R letters H H ≤ N) :
    ∀ i, i ≤ N → ∃ g : Nat → Nat, (∀ j, j < i → g j < N ∧ Good R letters H a j (g j)) ∧
      ∀ j k, j < i → k < i → g j = g k → j = k
  | 0, _ => ⟨fun _ => 0,fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | i+1, le => by
    obtain ⟨g,ok,inj⟩ := place m big i (Nat.le_of_succ_le le)
    have add : ∀ y, y < N → Good R letters H a i y → (∀ j < i, g j ≠ y) →
        ∃ g : Nat → Nat, (∀ j, j < i+1 → g j < N ∧ Good R letters H a j (g j)) ∧
          ∀ j k, j < i+1 → k < i+1 → g j = g k → j = k := by
      intro y lt good new
      refine ⟨fun j => if j = i then y else g j,fun j hj => ?_,fun j k hj hk e => ?_⟩
      · by_cases h : j = i
        · subst h
          simp only [if_true]
          exact ⟨lt,good⟩
        simp only [if_neg h]
        exact ok j (by omega)
      by_cases h : j = i
      · by_cases h' : k = i
        · rw [h,h']
        simp only [if_pos h,if_neg h'] at e
        exact (new k (by omega) e.symm).elim
      by_cases h' : k = i
      · simp only [if_neg h,if_pos h'] at e
        exact (new j (by omega) e).elim
      simp only [if_neg h,if_neg h'] at e
      exact inj j k (by omega) (by omega) e
    by_cases h : ∃ n, n < H ∧ i < len R letters H n
    · obtain ⟨n,⟨lt,hi⟩,first⟩ := least h
      let u := R.step (lab R letters H i) a
      let T := (List.range (len R letters H (n+1))).filter fun y =>
        same R letters (H-(n+1)) (lab R letters H y) u
      have size : (pop R letters (n+1) (H-(n+1))).countP (fun x => same R letters (H-(n+1)) x u) =
          T.length := by
        rw [count_len (show n+1 ≤ H from lt),List.countP_eq_length_filter]
      have rm := room (R := R) (n := n) (t := H-(n+1)) m u
      rw [size,show H-(n+1)+1 = H-n by omega,count_len (Nat.le_of_lt lt)] at rm
      obtain ⟨y,hy,new⟩ := free (g := g) (i := i) (T := T) (List.nodup_range _ |>.filter _) (by
        have nd : (i :: (List.range i).filter fun j => decide (g j ∈ T)).Nodup :=
          List.pairwise_cons.mpr ⟨fun j hj e => by
            have := List.mem_range.mp (List.mem_filter.mp hj).1
            omega,(List.nodup_range i).filter _⟩
        refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (le_countP _ nd
          (l := List.range (len R letters H n)) (fun j hj => ?_) fun j hj => ?_) rm)
        · rcases List.mem_cons.mp hj with rfl|hj
          · exact List.mem_range.mpr hi
          exact List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp (List.mem_filter.mp hj).1) hi)
        rcases List.mem_cons.mp hj with rfl|hj
        · exact same_refl _ _
        obtain ⟨hj,hT⟩ := List.mem_filter.mp hj
        have lj := List.mem_range.mp hj
        have gT := (List.mem_filter.mp (of_decide_eq_true hT)).2
        exact same_trans (same_symm ((ok j lj).2 n lt (Nat.lt_trans lj hi)).2) gT)
      obtain ⟨hy,sy⟩ := List.mem_filter.mp hy
      have ly := List.mem_range.mp hy
      refine add y (Nat.lt_of_lt_of_le ly (Nat.le_trans (len_mono lt (Nat.le_refl _)) big))
        (fun n' lt' hi' => ?_) new
      have le' := first n' ⟨lt',hi'⟩
      exact ⟨Nat.lt_of_lt_of_le ly (len_mono (Nat.succ_le_succ le') lt'),
        same_mono (by omega) sy⟩
    obtain ⟨y,hy,new⟩ := free (g := g) (i := i) (T := List.range N) (List.nodup_range _) (by
      refine Nat.lt_of_le_of_lt (List.length_filter_le _ _) ?_
      rw [List.length_range,List.length_range]
      exact le)
    exact add y (List.mem_range.mp hy) (fun n lt hi => (h ⟨n,lt,hi⟩).elim) new

/-- A map of finitely many slots that never merges two of them can be undone. -/
theorem undoable {N : Nat} (p : Fin N → Fin N) (inj : ∀ x y, p x = p y → x = y) :
    ∃ u : Fin N → Fin N, (∀ x, u (p x) = x) ∧ ∀ x, p (u x) = x := by
  have onto : ∀ y, ∃ x, p x = y := by
    intro y
    apply Classical.byContradiction
    intro no
    have nd : (y :: (slots N).map p).Nodup := List.pairwise_cons.mpr ⟨fun z hz e => by
      obtain ⟨x,_,h⟩ := List.mem_map.mp hz
      exact no ⟨x,h.trans e.symm⟩,List.pairwise_map.mpr ((slots_nodup N).imp fun h e => h (inj _ _ e))⟩
    have := nodup_length nd fun x _ => mem_slots x
    rw [List.length_cons,List.length_map] at this
    omega
  obtain ⟨u,hu⟩ := Classical.skolem.mp onto
  exact ⟨u,fun x => inj _ _ (hu (p x)),hu⟩

/-- Buttons with exactly the computed number of slots of each color, and any extra slots. -/
theorem attained (R : Rule A C) (letters : List A) (every : ∀ a, a ∈ letters) (H : Nat) (extra : List C) :
    ∃ M : Buttons A C, M.Meets R H ∧
      ∀ c, M.count c = cost R letters H c + extra.countP fun d => decide (d = c) := by
  let K := len R letters H H
  have one : ∀ n, n ≤ H → 0 < len R letters H n := fun n le =>
    Nat.lt_of_lt_of_le (by rw [len,pop]; exact Nat.zero_lt_one) (len_mono (Nat.zero_le n) le)
  have start : 0 < K + extra.length := Nat.add_pos_left (one H (Nat.le_refl _)) _
  have all : ∀ a, ∃ q : (Fin (K + extra.length) → Fin (K + extra.length)) ×
      (Fin (K + extra.length) → Fin (K + extra.length)), (∀ x, q.2 (q.1 x) = x) ∧ (∀ x, q.1 (q.2 x) = x) ∧
      ∀ x, Good R letters H a x.val (q.1 x).val := by
    intro a
    obtain ⟨g,ok,inj⟩ := place (R := R) (H := H) (every a) (Nat.le_add_right K extra.length) _ (Nat.le_refl _)
    obtain ⟨u,h,k⟩ := undoable (fun x : Fin (K + extra.length) => ⟨g x.val,(ok _ x.isLt).1⟩)
      fun x y e => Fin.ext (inj _ _ x.isLt y.isLt (Fin.mk.inj e))
    exact ⟨⟨_,u⟩,h,k,fun x => (ok _ x.isLt).2⟩
  obtain ⟨q,hq⟩ := Classical.skolem.mp all
  let M : Buttons A C := {
    size := K + extra.length
    start := ⟨0,start⟩
    press := fun a => (q a).1
    undo := fun a => (q a).2
    undo_press := fun a => (hq a).1
    press_undo := fun a => (hq a).2.1
    color := fun x => if x.val < K then R.color (lab R letters H x.val) else
      extra.getD (x.val-K) (R.color R.start) }
  have follow : ∀ (v : List A) (n : Nat) (x : Fin M.size) (s : R.State), n + v.length ≤ H →
      x.val < len R letters H n → same R letters (H-n) (lab R letters H x.val) s = true →
      (M.run x v).val < len R letters H (n+v.length) ∧
      same R letters (H-(n+v.length)) (lab R letters H (M.run x v).val) (R.run s v) = true := by
    intro v
    induction v with
    | nil => exact fun n x s _ h k => ⟨h,k⟩
    | cons a v ih =>
      intro n x s le h k
      rw [List.length_cons] at le
      have g := (hq a).2.2 x n (by omega) h
      have := ih (n+1) (M.press a x) (R.step s a) (by omega) g.1 (same_trans g.2
        (same_step (t := H-(n+1)) (by rw [show H-(n+1)+1 = H-n by omega]; exact k) (every a)))
      rw [show n+1+v.length = n+(v.length+1) by omega] at this
      exact this
  refine ⟨M,fun w le => ?_,fun c => ?_⟩
  · have := follow w 0 M.start R.start (by omega) (one 0 (Nat.zero_le _)) (by
      have e : lab R letters H 0 = R.start := by
        obtain ⟨l,e⟩ := pop_front (R := R) (letters := letters) (Nat.zero_le H)
        rw [lab,e,pop]; rfl
      show same R letters (H-0) (lab R letters H 0) R.start = true
      rw [e]; exact same_refl _ _)
    have lt : (M.run M.start w).val < K := Nat.lt_of_lt_of_le this.1 (len_mono (by omega) (Nat.le_refl _))
    show (if _ < K then _ else _) = _
    rw [if_pos lt,same_color this.2]
  refine (countP_slots (fun i => decide ((if i < K then R.color (lab R letters H i) else
    extra.getD (i-K) (R.color R.start)) = c)) _).trans ?_
  rw [countP_range_add,← pop_color (letters := letters),
    countP_range (fun d => decide (d = c)) (R.color R.start) extra]
  have e := count_len (R := R) (letters := letters) (Nat.le_refl H) fun x => decide (R.color x = c)
  rw [Nat.sub_self] at e
  rw [e]
  refine congr (congrArg HAdd.hAdd (List.countP_congr fun i hi => ?_)) (List.countP_congr fun i _ => ?_)
  · rw [if_pos (List.mem_range.mp hi)]
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

end Upper

/-! ## The theorem -/

/-- **Fewest slots of every color at once.** Any buttons that show what the rule asks for
through H presses have at least `cost R letters H c` slots of every color c, and one set of
buttons has exactly so many of each color. -/
theorem exact [DecidableEq C] (R : Rule A C) (letters : List A) (every : ∀ a, a ∈ letters) (H : Nat) :
    (∀ M : Buttons A C, M.Meets R H → ∀ c, cost R letters H c ≤ M.count c) ∧
    ∃ M : Buttons A C, M.Meets R H ∧ ∀ c, M.count c = cost R letters H c :=
  ⟨fun _ ok c => at_least every ok c,attained R letters every H []⟩

/-- **The whole region.** With finitely many colors, buttons with exactly `supply c` slots of
each color exist exactly when no color has fewer than its computed number. -/
theorem region [DecidableEq C] (R : Rule A C) (letters : List A) (every : ∀ a, a ∈ letters) (H : Nat)
    (colors : List C) (nodup : colors.Nodup) (all : ∀ c, c ∈ colors) (supply : C → Nat) :
    (∃ M : Buttons A C, M.Meets R H ∧ ∀ c, M.count c = supply c) ↔
      ∀ c, cost R letters H c ≤ supply c := by
  constructor
  · intro ⟨M,ok,e⟩ c
    rw [← e c]
    exact at_least every ok c
  intro le
  obtain ⟨M,ok,e⟩ := attained R letters every H
    (colors.bind fun c => List.replicate (supply c - cost R letters H c) c)
  refine ⟨M,ok,fun c => ?_⟩
  have sum : ∀ (f : C → Nat) (l : List C), l.Nodup → c ∈ l →
      total (fun d => if decide (d = c) then f d else 0) l = f c := by
    intro f l
    induction l with
    | nil => intro _ h; cases h
    | cons d l ih =>
      intro nd h
      obtain ⟨no,nd⟩ := List.pairwise_cons.mp nd
      rw [total]
      by_cases k : d = c
      · subst k
        rw [total_zero fun x hx => if_neg fun t => no x hx (of_decide_eq_true t).symm,
          if_pos (decide_eq_true rfl)]
        rfl
      rw [if_neg (fun t => k (of_decide_eq_true t)),Nat.zero_add]
      rcases List.mem_cons.mp h with rfl|h
      · exact (k rfl).elim
      exact ih nd h
  rw [e c,countP_bind,total_congr fun d _ => countP_copies (fun d => decide (d = c)) d _,
    sum (fun c => supply c - cost R letters H c) colors nodup (all c)]
  exact Nat.add_sub_cancel' (le c)

/-! ## Two rules -/

/-- Show the button that was pressed last, and false before the first press. -/
def lastRule : Rule Bool Bool where
  State := Bool
  all := [false,true]
  every := by decide
  start := false
  step := fun _ a => a
  color := id

theorem last_same : ∀ (t : Nat) (q r : Bool), same lastRule [false,true] t q r = decide (q = r)
  | 0, _, _ => rfl
  | t+1, q, r => by
    have h : ([false,true].all fun a => same lastRule [false,true] t a a) = true :=
      List.all_eq_true.mpr fun a _ => (last_same t a a).trans (decide_eq_true rfl)
    show (decide (q = r) && _) = _
    exact (congrArg _ h).trans (Bool.and_true _)

theorem last_need : ∀ (n t : Nat) (q : Bool), need lastRule [false,true] (n+1) t q = 2^n
  | 0, t, q => by
    rw [need,show same lastRule [false,true] (t+1) = fun (q r : Bool) => decide (q = r) from
      funext fun q => funext fun r => last_same _ q r]
    simp only [need,last_same]
    cases q <;> decide
  | n+1, t, q => by
    rw [need,show same lastRule [false,true] (t+1) = fun (q r : Bool) => decide (q = r) from
      funext fun q => funext fun r => last_same _ q r]
    simp only [last_need n (t+1),last_same]
    have : 0 < 2^n := Nat.pos_pow_of_pos n (by decide)
    rw [Nat.pow_succ]
    cases q
    · show max (2^n+(0+0)) (max (2^n+(2^n+0)) (max (0+(0+0)) 0)) = _
      omega
    show max (0+(2^n+0)) (max (0+(0+0)) (max (2^n+(2^n+0)) 0)) = _
    omega

/-- **To show the last of two buttons through H+1 presses takes 2^H slots of each color**, and
so many are enough. -/
theorem last_button (H : Nat) :
    (∀ M : Buttons Bool Bool, M.Meets lastRule (H+1) → ∀ c, 2^H ≤ M.count c) ∧
    ∃ M : Buttons Bool Bool, M.Meets lastRule (H+1) ∧ ∀ c, M.count c = 2^H := by
  have h := exact lastRule [false,true] (by decide) (H+1)
  have e : ∀ c, cost lastRule [false,true] (H+1) c = 2^H := by
    intro c
    rw [cost,show same lastRule [false,true] 0 = fun (q r : Bool) => decide (q = r) from
      funext fun q => funext fun r => last_same _ q r]
    simp only [last_need]
    cases c
    · exact Nat.add_zero _
    show 0+(2^H+0) = _
    omega
  simp only [e] at h
  exact h

/-- The opening puzzle of the note: green exactly when an a came before a b. State 0 waits for
a, state 1 waits for b, state 2 is green. Letter false is a, letter true is b. -/
def ordered : Rule Bool Bool where
  State := Fin 3
  all := [0,1,2]
  every := by decide
  start := 0
  step := fun q a => if q = 0 ∧ a = false then 1 else if q = 1 ∧ a = true then 2 else q
  color := fun q => decide (q = 2)

/-- Three red and three green slots are the fewest through three presses, four red and six
green through four. -/
theorem ordered_counts :
    cost ordered [false,true] 3 false = 3 ∧ cost ordered [false,true] 3 true = 3 ∧
    cost ordered [false,true] 4 false = 4 ∧ cost ordered [false,true] 4 true = 6 := by decide

/-- The six slots of the note, and a check of all fifteen sequences. -/
def six : Buttons Bool Bool where
  size := 6
  start := 0
  press := fun a x => if a then [0,3,5,4,1,2].getD x.val 0 else [1,2,0,5,3,4].getD x.val 0
  undo := fun a x => if a then [0,4,5,1,3,2].getD x.val 0 else [2,0,1,4,5,3].getD x.val 0
  undo_press := by decide
  press_undo := by decide
  color := fun x => decide (3 ≤ x.val)

theorem six_meets : ∀ w ∈ [[],[false],[true],[false,false],[false,true],[true,false],[true,true],
    [false,false,false],[false,false,true],[false,true,false],[false,true,true],[true,false,false],
    [true,false,true],[true,true,false],[true,true,true]],
    six.color (six.run six.start w) = ordered.color (ordered.run ordered.start w) := by decide

end ButtonColors

#print axioms ButtonColors.same_iff
#print axioms ButtonColors.exact
#print axioms ButtonColors.region
#print axioms ButtonColors.last_button
#print axioms ButtonColors.ordered_counts
#print axioms ButtonColors.six_meets
