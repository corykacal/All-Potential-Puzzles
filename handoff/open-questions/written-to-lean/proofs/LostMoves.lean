-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import CornerSlope

/-!
What k lost moves cost when a machine never returns to a position, and a ring of counters that
realizes every rational price.

A script is a fixed list of calls. A keeper may silently drop up to k of them. The script has to
bring every start to the goal all the same. How long is the shortest such script?

What is proved, for every finite machine with one goal that never returns to a state it has left.

* `lower`: give the calls whole-number weights a and a common denominator h, so that at every state
  except the goal the calls that change it weigh at least one together, and let the total weight
  A/h be the least possible. Then the script has at least (k+1) A/h calls.
* `blocks_win`: write every call c down a c times, in any order, and repeat this block. With
  (k+1)/h, rounded up, plus d-1 blocks the script survives k lost calls. Here d is the length of the
  longest route without idle calls. So one endless list serves every k.
* `optimal_exists`: a least total weight exists and is attained with whole numbers a and h. No
  theory of linear programs is used, only Dickson's lemma (`basis`).
* `bounds`: both bounds for the least length. `between`: it lies between (A/h)(k+1) and
  (A/h)(k+hd). `slope`: it is (A/h) k up to an error that does not depend on k. `price` says all of
  this in one statement, without any assumption beyond those on the machine.
* `state_lower`, `certificate`: weights on the states give lower bounds as well. If weights on the
  calls and weights on the states give the same price, this price is the least total weight.
* `one_for_each`: if every call is the only one that changes some state, the price of a lost call is
  the number of calls.

The ring. There are p counters in a circle, each 0 to r steps from home. A call places an arc over q
neighboring counters and moves each of them one step toward home. A counter at home stays there.

* `ring_price`: the shortest script has exactly p(r+k)/q calls, rounded up, for all 1 <= q <= p,
  r >= 1 and k. `tour_wins`: one endless list, in which each arc begins where the last one ended,
  serves every k. Every beginning of it that is long enough by this count wins.
* `own_losses`: the same list still wins if every counter misses up to k calls of its own.
* `ring_cover`: the weight 1/q for each call has the least total, p/q.
* `slopes`: the slopes of finite machines that never return, and have a state besides the goal, are
  exactly the fractions A/h >= 1. `every_slope`: rings with r = 1 realize all of them, and there a
  call given twice in a row does no more than a call given once (`ring_idempotent`).
* `seven_wins`, `seven_price`, `seven_without_loss`: the puzzle with seven counters.

Both conditions are needed.

* `return_costs`: a machine with two states that are exchanged has least total weight one, but needs
  2(k+1) calls.
* `starts_count`: if only some states can be the start, half the calls can be enough.

What the definitions mean. `run`, `Safe`, `Robust` and `Shortest` are those of CornerSlope.lean:
a script is robust if every list left after at most k calls are dropped leads from every state to
the goal. `Route` is a walk in which every call changes the state. `Machine` is a finite machine
without a closed route, whose goal has no changing call and whose other states have at least one.
`Cover` is a weighting of the calls as above. `Optimal` means least among all weightings with whole
numbers and any common denominator, that is, among all rational weightings.

Not covered: weights that are real numbers, how to compute the least weighting, the exact constant
of a given machine, and anything about built parts.

See research/tilt/arc_omissions.md.
-/

namespace LostMoves
open CornerSlope

/-! ## Sums over a list -/

section Sums
variable {A B : Type}

/-- The sum of f over a list. -/
def sum (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => f a + sum f l

theorem sum_add (f g : A → Nat) (l : List A) :
    sum (fun a => f a + g a) l = sum f l + sum g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sum,ih]; omega

theorem sum_mul (f : A → Nat) (m : Nat) (l : List A) :
    sum (fun a => f a * m) l = sum f l * m := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [sum,ih,Nat.add_mul]

theorem sum_le {f g : A → Nat} {l : List A} (le : ∀ a ∈ l, f a ≤ g a) : sum f l ≤ sum g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have := le a (List.mem_cons_self _ _)
    have := ih (fun b h => le b (List.mem_cons_of_mem _ h))
    simp only [sum]; omega

theorem sum_congr {f g : A → Nat} {l : List A} (eq : ∀ a ∈ l, f a = g a) : sum f l = sum g l :=
  Nat.le_antisymm (sum_le fun a h => Nat.le_of_eq (eq a h))
    (sum_le fun a h => Nat.le_of_eq (eq a h).symm)

theorem sum_zero (l : List A) : sum (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [sum,ih]

theorem sum_const (m : Nat) (l : List A) : sum (fun _ => m) l = l.length * m := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [sum,ih,List.length_cons,Nat.add_mul]; omega

theorem le_sum (f : A → Nat) {l : List A} {a : A} (mem : a ∈ l) : f a ≤ sum f l := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    simp only [sum]
    rcases List.mem_cons.mp mem with rfl|mem
    · omega
    have := ih mem
    omega

theorem sum_swap (f : A → B → Nat) (l : List A) (m : List B) :
    sum (fun a => sum (f a) m) l = sum (fun b => sum (fun a => f a b) l) m := by
  induction l with
  | nil => simp only [sum,sum_zero]
  | cons a l ih => simp only [sum,ih,sum_add]

theorem sum_single [DecidableEq A] {l : List A} (nd : l.Nodup) {b : A} (mem : b ∈ l) (t : Nat) :
    sum (fun a => if b = a then t else 0) l = t := by
  induction l with
  | nil => cases mem
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with e|mem
    · subst e
      have : sum (fun a => if b = a then t else 0) l = sum (fun _ => 0) l :=
        sum_congr fun c h => if_neg fun (e : b = c) => out (e ▸ h)
      simp [sum,this,sum_zero]
    have ne : b ≠ a := fun e => out (e ▸ mem)
    simp [sum,ih nd mem,ne]

/-- Summing the number of occurrences over the marked calls counts the marked places. -/
theorem sum_count [DecidableEq A] {l : List A} (nd : l.Nodup) (P : A → Bool) (w : List A)
    (sub : w ⊆ l) : sum (fun a => if P a then w.count a else 0) l = w.countP P := by
  induction w with
  | nil => simp [sum_zero]
  | cons b w ih =>
    have tail := ih fun _ h => sub (List.mem_cons_of_mem _ h)
    have one := sum_single nd (sub (List.mem_cons_self b w)) (if P b then 1 else 0)
    rw [List.countP_cons,← tail,← one,← sum_add]
    apply sum_congr
    intro a _
    rw [List.count_cons]
    by_cases e : b = a
    · subst e
      by_cases p : P b <;> simp [p]
    · simp [e]

theorem countP_sublist {P : A → Bool} {v w : List A} (sub : v.Sublist w) :
    v.length + w.countP P ≤ w.length + v.countP P := by
  induction sub with
  | slnil => simp
  | cons a _ ih =>
    rw [List.countP_cons,List.length_cons]
    split <;> omega
  | cons₂ a _ ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons,List.length_cons]
    omega
end Sums

/-! ## Machines that never return -/

section Machines
variable {S C : Type}

/-- Route step x n y: n calls lead from x to y and each of them changes the state. -/
inductive Route (step : S → C → S) : S → Nat → S → Prop
  | stop (x) : Route step x 0 x
  | move {x n y} (c : C) : step x c ≠ x → Route step (step x c) n y → Route step x (n+1) y

/-- A finite machine with one goal that never returns to a state it has left.
Every state except the goal has a call that changes it. The goal has none. -/
structure Machine (S C : Type) where
  step : S → C → S
  goal : S
  states : List S
  calls : List C
  all_states : ∀ x, x ∈ states
  all_calls : ∀ c, c ∈ calls
  once : calls.Nodup
  rest : ∀ c, step goal c = goal
  live : ∀ x, x ≠ goal → ∃ c, step x c ≠ x
  no_return : ∀ x n, Route step x n x → n = 0

/-- The longest route without idle calls has exactly d calls. -/
def Longest (step : S → C → S) (d : Nat) :=
  (∃ x y, Route step x d y) ∧ ∀ x n y, Route step x n y → n ≤ d

variable {step : S → C → S} {x y z : S} {m n : Nat}

theorem Route.join (a : Route step x m y) (b : Route step y n z) : Route step x (m+n) z := by
  induction a with
  | stop => simpa using b
  | move c h _ ih =>
    have := Route.move c h (ih b)
    rwa [Nat.add_right_comm] at this

theorem route_of_run (step : S → C → S) (x : S) (w : List C) :
    ∃ n, Route step x n (run step x w) ∧ (n = 0 → ∀ c ∈ w, step x c = x) := by
  induction w generalizing x with
  | nil => exact ⟨0,.stop x,by simp⟩
  | cons c w ih =>
    obtain ⟨n,h,idle⟩ := ih (step x c)
    by_cases e : step x c = x
    · rw [run]
      rw [e] at h idle ⊢
      refine ⟨n,h,fun z a mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl|mem
      · exact e
      exact idle z a mem
    · exact ⟨n+1,.move c e h,fun z => by omega⟩

/-- A list without repetition inside another list is not longer. -/
theorem crowd {A : Type} {l m : List A} (nd : l.Nodup) (sub : l ⊆ m) : l.length ≤ m.length := by
  letI := Classical.typeDecidableEq A
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have mem : a ∈ m := sub (List.mem_cons_self _ _)
    have := ih nd (m := m.erase a) fun b hb =>
      (List.mem_erase_of_ne (fun e : b = a => out (e ▸ hb))).mpr (sub (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem mem] at this
    have := List.length_pos_of_mem mem
    rw [List.length_cons]; omega

theorem route_trace (no : ∀ x n, Route step x n x → n = 0) (h : Route step x n y) :
    ∃ l : List S, l.Nodup ∧ l.length = n+1 ∧ ∀ z ∈ l, ∃ m, Route step x m z := by
  induction h with
  | stop x => exact ⟨[x],by simp,rfl,fun z hz => ⟨0,by rw [List.mem_singleton.mp hz]; exact .stop x⟩⟩
  | @move x n y c e _ ih =>
    obtain ⟨l,nd,len,all⟩ := ih
    refine ⟨x::l,List.nodup_cons.mpr ⟨fun mem => ?_,nd⟩,by simp [len],fun z hz => ?_⟩
    · obtain ⟨m,r⟩ := all x mem
      have := no x _ (.move c e r)
      omega
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨0,.stop _⟩
    obtain ⟨m,r⟩ := all z hz
    exact ⟨m+1,.move c e r⟩

/-- Among finitely many states a route without idle calls is shorter than their number. -/
theorem route_short (M : Machine S C) (h : Route M.step x n y) : n < M.states.length := by
  obtain ⟨l,nd,len,_⟩ := route_trace M.no_return h
  have := crowd nd (fun z _ => M.all_states z)
  omega

theorem longest_exists (M : Machine S C) : ∃ d, Longest M.step d := by
  have mono : ∀ i j, i ≤ j → (∀ x n y, Route M.step x n y → n ≤ i) →
      ∀ x n y, Route M.step x n y → n ≤ j := fun i j le h x n y r => Nat.le_trans (h x n y r) le
  obtain ⟨d,up,least⟩ := minimum (fun i => ∀ x n y, Route M.step x n y → n ≤ i) mono
    M.states.length fun x n y r => Nat.le_of_lt (route_short M r)
  refine ⟨d,Classical.byContradiction fun no => ?_,up⟩
  by_cases zero : d = 0
  · exact no ⟨M.goal,M.goal,by rw [zero]; exact .stop _⟩
  have := least (d-1) fun x n y r => by
    have := up x n y r
    by_cases e : n = d
    · exact (no ⟨x,y,e ▸ r⟩).elim
    omega
  omega
end Machines

/-! ## Covers -/

section Covers
variable {S C : Type} [DecidableEq S] {x y : S} {a b : C → Nat} {h g k n N : Nat} {w v : List C}

/-- The total weight of the calls that change the state x. -/
def load (M : Machine S C) (a : C → Nat) (x : S) : Nat :=
  sum (fun c => if M.step x c = x then 0 else a c) M.calls

/-- Call c has the weight a c / h. At every state except the goal the calls that change it weigh
at least one together. -/
def Cover (M : Machine S C) (a : C → Nat) (h : Nat) :=
  0 < h ∧ ∀ x, x ≠ M.goal → h ≤ load M a x

/-- The total weight (sum of a) / h of this cover is the least of all covers. -/
def Optimal (M : Machine S C) (a : C → Nat) (h : Nat) :=
  Cover M a h ∧ ∀ b g, Cover M b g → sum a M.calls * g ≤ sum b M.calls * h

/-! ## The lower bound -/

/-- Losing every call that changes x leaves the machine at x. -/
theorem trapped (M : Machine S C) (rob : Robust M.step M.goal k w) (off : x ≠ M.goal) :
    k+1 ≤ w.countP (fun c => !decide (M.step x c = x)) := by
  apply Nat.lt_of_not_le
  intro few
  have split := List.length_eq_countP_add_countP (fun c => decide (M.step x c = x)) w
  have len := List.countP_eq_length_filter (fun c => decide (M.step x c = x)) w
  have win := rob x (w.filter fun c => decide (M.step x c = x)) (List.filter_sublist _) (by
    simp only [decide_eq_true_eq] at split
    have : w.countP (fun c => decide ¬M.step x c = x)
        = w.countP (fun c => !decide (M.step x c = x)) := by
      apply List.countP_congr
      intro c _; simp
    omega)
  rw [fixed (A := w.filter fun c => decide (M.step x c = x))
    (fun c mem => of_decide_eq_true (List.mem_filter.mp mem).2) (fun _ h => h)] at win
  exact off win

theorem load_count [DecidableEq C] (M : Machine S C) (w : List C) (x : S) :
    load M (fun c => w.count c) x = w.countP (fun c => !decide (M.step x c = x)) := by
  rw [← sum_count M.once _ w fun c _ => M.all_calls c]
  apply sum_congr
  intro c _
  by_cases e : M.step x c = x <;> simp [e]

omit [DecidableEq S] in
theorem total_count [DecidableEq C] (M : Machine S C) (w : List C) :
    sum (fun c => w.count c) M.calls = w.length := by
  have := sum_count M.once (fun _ => true) w fun c _ => M.all_calls c
  rw [List.countP_true] at this
  rw [← this]
  exact sum_congr fun c _ => by simp

/-- The numbers of occurrences in a winning script, divided by k+1, are a cover. -/
theorem counts_cover [DecidableEq C] (M : Machine S C) (rob : Robust M.step M.goal k w) :
    Cover M (fun c => w.count c) (k+1) :=
  ⟨Nat.succ_pos _,fun x off => by rw [load_count]; exact trapped M rob off⟩

/-- Lower bound. If the total weight A/h is least, no script is shorter than (k+1) A/h. -/
theorem lower (M : Machine S C) (opt : Optimal M a h) (rob : Robust M.step M.goal k w) :
    sum a M.calls * (k+1) ≤ h * w.length := by
  letI := Classical.typeDecidableEq C
  have := opt.2 _ _ (counts_cover M rob)
  rwa [total_count,Nat.mul_comm _ h] at this

/-- The other way to a lower bound. Weigh the states so that no call changes states of more than
g together. Then the total weight of the states, divided by g, is a price per lost call. -/
theorem state_lower (M : Machine S C) (y : S → Nat) (goal : y M.goal = 0)
    (le : ∀ c, sum (fun x => if M.step x c = x then 0 else y x) M.states ≤ g)
    (rob : Robust M.step M.goal k w) : sum y M.states * (k+1) ≤ g * w.length := by
  letI := Classical.typeDecidableEq C
  have one : sum y M.states * (k+1) ≤
      sum (fun x => sum (fun c => (if M.step x c = x then 0 else y x) * w.count c) M.calls) M.states := by
    rw [← sum_mul]
    apply sum_le
    intro x _
    by_cases off : x = M.goal
    · rw [off,goal]; omega
    have t := (counts_cover M rob).2 x off
    have := Nat.mul_le_mul_left (y x) t
    rw [load,Nat.mul_comm _ (sum _ _),← sum_mul] at this
    refine Nat.le_trans this (Nat.le_of_eq (sum_congr fun c _ => ?_))
    by_cases e : M.step x c = x <;> simp [e,Nat.mul_comm]
  refine Nat.le_trans one ?_
  rw [sum_swap,← total_count M w,Nat.mul_comm g,← sum_mul]
  apply sum_le
  intro c _
  rw [sum_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (le c)

/-! ## The upper bound -/

omit [DecidableEq S] in
theorem home_stays (M : Machine S C) (w : List C) : run M.step M.goal w = M.goal :=
  fixed (A := w) (fun c _ => M.rest c) fun _ h => h

omit [DecidableEq S] in
/-- A script that wins keeps winning when more calls follow. -/
theorem more_calls (M : Machine S C) (rob : Robust M.step M.goal k w) (u : List C) :
    Robust M.step M.goal k (w++u) := by
  intro x v sub len
  obtain ⟨l,r,rfl,a,b⟩ := List.sublist_append_iff.mp sub
  have := b.length_le
  simp only [List.length_append] at len
  rw [run_append,rob x l a (by omega)]
  exact home_stays M r

/-- A block that leaves x unchanged has lost every call that changes x. -/
theorem idle_block [DecidableEq C] (M : Machine S C) {B : List C} (sub : v.Sublist B)
    (idle : ∀ c ∈ v, M.step x c = x) :
    v.length + load M (fun c => B.count c) x ≤ B.length := by
  rw [load_count]
  have := countP_sublist (P := fun c => !decide (M.step x c = x)) sub
  have : v.countP (fun c => !decide (M.step x c = x)) = 0 :=
    (List.countP_eq_zero _).mpr fun c mem => by simp [idle c mem]
  omega

theorem blocks_safe [DecidableEq C] (M : Machine S C) {B : List C}
    (cov : Cover M (fun c => B.count c) h) (x : S)
    (short : ∀ n y, Route M.step x n y → n ≤ m) (room : k < h*(N+1-m)) :
    Safe M.step M.goal k x (rounds B N) := by
  induction N generalizing x m k with
  | zero =>
    by_cases e : x = M.goal
    · intro v _ _; rw [e]; exact home_stays M v
    obtain ⟨c,hc⟩ := M.live x e
    have := short 1 _ (.move c hc (.stop _))
    rw [show 0+1-m = 0 by omega] at room
    omega
  | succ N ih =>
    by_cases e : x = M.goal
    · intro v _ _; rw [e]; exact home_stays M v
    obtain ⟨c,hc⟩ := M.live x e
    have pos := short 1 _ (.move c hc (.stop _))
    intro v sub len
    rw [rounds] at sub len
    obtain ⟨u,w,rfl,hu,hw⟩ := List.sublist_append_iff.mp sub
    rw [List.length_append,List.length_append] at len
    rw [run_append]
    have := hu.length_le
    have := hw.length_le
    obtain ⟨n,r,idle⟩ := route_of_run M.step x u
    by_cases z : n = 0
    · have all := idle z
      have cost := idle_block M hu all
      have big := cov.2 x e
      rw [fixed (A := u) all fun _ h => h]
      have step : h*(N+1+1-m) ≤ h*(N+1-m) + h := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      exact ih (k := k-h) x short (by omega) w hw (by omega)
    · refine ih (m := m-1) (k := k) _ (fun j y s => ?_) ?_ w hw (by omega)
      · have := short _ _ (r.join s)
        omega
      · rwa [show N+1-(m-1) = N+1+1-m by omega]

/-- The quotient k / h, rounded up. -/
def up (k h : Nat) : Nat := (k+h-1)/h

theorem up_spec (pos : 0 < h) (k n : Nat) : up k h ≤ n ↔ k ≤ h*n := by
  rw [up]
  constructor
  · intro le
    have := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le le)
    rw [Nat.succ_mul,Nat.mul_comm] at this
    omega
  · intro le
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,Nat.mul_comm]
    omega

theorem le_up (pos : 0 < h) (k : Nat) : k ≤ h * up k h := (up_spec pos k _).mp (Nat.le_refl _)

/-- Upper bound. Write every call down as often as its weight a says, in any order. Repeating this
block up((k+1)/h) + d - 1 times gives a script that survives k lost calls. -/
theorem blocks_win [DecidableEq C] (M : Machine S C) {B : List C} {d : Nat}
    (cov : Cover M a h) (same : ∀ c, B.count c = a c) (long : ∀ x n y, Route M.step x n y → n ≤ d)
    (many : up (k+1) h + d ≤ N+1) : Robust M.step M.goal k (rounds B N) := by
  intro x
  have e : (fun c => B.count c) = a := funext same
  apply blocks_safe M (B := B) (h := h) (m := d) (by rw [e]; exact cov) x (long x)
  have := le_up cov.1 (k+1)
  have : h * up (k+1) h ≤ h*(N+1-d) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A block with given numbers of occurrences. -/
def block (a : C → Nat) : List C → List C
  | [] => []
  | c :: l => List.replicate (a c) c ++ block a l

theorem block_count [DecidableEq C] (a : C → Nat) {l : List C} (nd : l.Nodup) (c : C) :
    (block a l).count c = if c ∈ l then a c else 0 := by
  induction l with
  | nil => simp [block]
  | cons b l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [block,List.count_append,ih nd,List.count_replicate]
    by_cases e : b = c
    · subst e; simp [out]
    have : ¬ c = b := fun e' => e e'.symm
    by_cases h : c ∈ l <;> simp [e,this,h]

theorem block_length (a : C → Nat) (l : List C) : (block a l).length = sum a l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [block,List.length_append,List.length_replicate,ih,sum]

omit [DecidableEq S] in
theorem shortest_of_robust {step : S → C → S} {goal : S} (rob : Robust step goal k w) :
    ∃ n, n ≤ w.length ∧ Shortest step goal k n := by
  obtain ⟨n,⟨m,le,v,hv,len⟩,least⟩ :=
    minimum (fun i => ∃ m, m ≤ i ∧ ∃ v, Robust step goal k v ∧ v.length = m)
      (fun i j le ⟨m,h,r⟩ => ⟨m,Nat.le_trans h le,r⟩) w.length ⟨_,Nat.le_refl _,w,rob,rfl⟩
  have e : m = n := Nat.le_antisymm le (least m ⟨m,Nat.le_refl _,v,hv,len⟩)
  exact ⟨n,least _ ⟨_,Nat.le_refl _,w,rob,rfl⟩,⟨v,hv,len.trans e⟩,
    fun u hu => least _ ⟨_,Nat.le_refl _,u,hu,rfl⟩⟩

/-- Both bounds for every budget. -/
theorem bounds (M : Machine S C) {d : Nat} (opt : Optimal M a h)
    (long : ∀ x n y, Route M.step x n y → n ≤ d) (k : Nat) : ∃ n, Shortest M.step M.goal k n ∧
      sum a M.calls * (k+1) ≤ h*n ∧ n ≤ sum a M.calls * (up (k+1) h + d - 1) := by
  letI := Classical.typeDecidableEq C
  have rob := blocks_win M (k := k) (N := up (k+1) h + d - 1) opt.1
    (fun c => by rw [block_count a M.once,if_pos (M.all_calls c)]) long (by omega)
  obtain ⟨n,le,short⟩ := shortest_of_robust rob
  rw [rounds_length,block_length] at le
  obtain ⟨w,hw,len⟩ := short.1
  exact ⟨n,short,len ▸ lower M opt hw,le⟩
end Covers

/-! ## A least cover exists -/

section Least

/-- Dickson's lemma. Of all objects with a property, finitely many lie below the rest, as far as
finitely many measures in whole numbers can tell. -/
theorem basis {X : Type} (fs : List (X → Nat)) : ∀ P : X → Prop,
    ∃ B : List X, (∀ b ∈ B, P b) ∧ ∀ x, P x → ∃ b ∈ B, ∀ f ∈ fs, f b ≤ f x := by
  induction fs with
  | nil =>
    intro P
    by_cases h : ∃ x, P x
    · obtain ⟨x,hx⟩ := h
      exact ⟨[x],fun b m => by rw [List.mem_singleton.mp m]; exact hx,
        fun y _ => ⟨x,List.mem_singleton.mpr rfl,fun _ m => by cases m⟩⟩
    · exact ⟨[],fun _ m => (by cases m),fun x hx => (h ⟨x,hx⟩).elim⟩
  | cons f fs ih =>
    intro P
    obtain ⟨B,hB,low⟩ := ih P
    have layers : ∀ T, ∃ D : List X, (∀ b ∈ D, P b) ∧
        ∀ x, P x → f x < T → ∃ b ∈ D, ∀ g ∈ f::fs, g b ≤ g x := by
      intro T
      induction T with
      | zero => exact ⟨[],fun _ m => (by cases m),fun _ _ h => by omega⟩
      | succ T iT =>
        obtain ⟨D,hD,lowD⟩ := iT
        obtain ⟨E,hE,lowE⟩ := ih fun x => P x ∧ f x = T
        refine ⟨D++E,fun b m => ?_,fun x hx lt => ?_⟩
        · exact (List.mem_append.mp m).elim (hD b) fun m => (hE b m).1
        by_cases e : f x = T
        · obtain ⟨b,m,le⟩ := lowE x ⟨hx,e⟩
          refine ⟨b,List.mem_append.mpr (.inr m),fun g hg => ?_⟩
          rcases List.mem_cons.mp hg with rfl|hg
          · rw [(hE b m).2,e]; exact Nat.le_refl _
          exact le g hg
        · obtain ⟨b,m,le⟩ := lowD x hx (by omega)
          exact ⟨b,List.mem_append.mpr (.inl m),le⟩
    obtain ⟨D,hD,lowD⟩ := layers (sum f B)
    refine ⟨B++D,fun b m => (List.mem_append.mp m).elim (hB b) (hD b),fun x hx => ?_⟩
    by_cases lt : f x < sum f B
    · obtain ⟨b,m,le⟩ := lowD x hx lt
      exact ⟨b,List.mem_append.mpr (.inr m),le⟩
    obtain ⟨b,m,le⟩ := low x hx
    refine ⟨b,List.mem_append.mpr (.inl m),fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl|hg
    · have := le_sum g m
      omega
    exact le g hg

/-- The member of a list with the least ratio p/q. -/
theorem least_ratio {X : Type} (p q : X → Nat) (B : List X) (some : ∃ b ∈ B, 0 < q b) :
    ∃ b ∈ B, 0 < q b ∧ ∀ c ∈ B, p b * q c ≤ p c * q b := by
  induction B with
  | nil => obtain ⟨b,m,_⟩ := some; cases m
  | cons a B ih =>
    by_cases rest : ∃ b ∈ B, 0 < q b
    · obtain ⟨b,m,pos,le⟩ := ih rest
      by_cases better : p b * q a ≤ p a * q b
      · refine ⟨b,List.mem_cons_of_mem _ m,pos,fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl|hc
        · exact better
        exact le c hc
      have posa : 0 < q a := Nat.pos_of_ne_zero fun z => better (by rw [z]; omega)
      refine ⟨a,List.mem_cons_self _ _,posa,fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl|hc
      · exact Nat.le_refl _
      refine Nat.le_of_mul_le_mul_left (c := q b) ?_ pos
      rw [Nat.mul_comm (q b),Nat.mul_comm (q b)]
      calc p a * q c * q b = p a * q b * q c := Nat.mul_right_comm _ _ _
        _ ≤ p b * q a * q c := Nat.mul_le_mul_right _ (by omega)
        _ = p b * q c * q a := Nat.mul_right_comm _ _ _
        _ ≤ p c * q b * q a := Nat.mul_le_mul_right _ (le c hc)
        _ = p c * q a * q b := Nat.mul_right_comm _ _ _
    · obtain ⟨b,m,pos⟩ := some
      rcases List.mem_cons.mp m with rfl|m
      · refine ⟨b,List.mem_cons_self _ _,pos,fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl|hc
        · exact Nat.le_refl _
        have : q c = 0 := Nat.eq_zero_of_not_pos fun h => rest ⟨c,hc,h⟩
        rw [this]; omega
      exact (rest ⟨b,m,pos⟩).elim

variable {S C : Type} [DecidableEq S]

theorem load_add (M : Machine S C) (a b : C → Nat) (x : S) :
    load M (fun c => a c + b c) x = load M a x + load M b x := by
  rw [load,load,load,← sum_add]
  apply sum_congr
  intro c _
  split <;> rfl

/-- Every machine has a cover of least total weight, with whole numbers a and h. -/
theorem optimal_exists (M : Machine S C) : ∃ a h, Optimal M a h := by
  let T : (C → Nat) × Nat → Nat := fun z => sum z.1 M.calls
  let good : (C → Nat) × Nat → Prop := fun z => ∀ x, x ≠ M.goal → z.2 ≤ load M z.1 x
  obtain ⟨B,hB,low⟩ := basis
    ((fun z => z.2) :: (M.calls.map (fun c z => z.1 c) ++
      M.states.map (fun x z => load M z.1 x - z.2)))
    (fun z : (C → Nat) × Nat => good z ∧ 0 < z.2 + T z)
  have split : ∀ z, good z → 0 < z.2 + T z → ∃ b ∈ B, ∃ y, good y ∧
      z.2 = b.2 + y.2 ∧ T z = T b + T y ∧ 0 < b.2 + T b := by
    intro z gz pos
    obtain ⟨b,m,le⟩ := low z ⟨gz,pos⟩
    have le2 : b.2 ≤ z.2 := le _ (List.mem_cons_self _ _)
    have le1 : ∀ c, b.1 c ≤ z.1 c := fun c =>
      le _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨c,M.all_calls c,rfl⟩))))
    have le3 : ∀ x, load M b.1 x - b.2 ≤ load M z.1 x - z.2 := fun x =>
      le _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨x,M.all_states x,rfl⟩))))
    have add : (fun c => b.1 c + (z.1 c - b.1 c)) = z.1 := by
      funext c; have := le1 c; omega
    refine ⟨b,m,(fun c => z.1 c - b.1 c,z.2-b.2),?_,by simp only; omega,?_,(hB b m).2⟩
    · intro x off
      have one := load_add M b.1 (fun c => z.1 c - b.1 c) x
      rw [add] at one
      have := (hB b m).1 x off
      have := gz x off
      have := le3 x
      simp only
      omega
    · show sum z.1 M.calls = sum b.1 M.calls + sum (fun c => z.1 c - b.1 c) M.calls
      rw [← sum_add,add]
  have ones : good (fun _ => 1,1) := by
    intro x off
    obtain ⟨c,hc⟩ := M.live x off
    have := le_sum (fun c => if M.step x c = x then 0 else 1) (M.all_calls c)
    simpa [hc,load] using this
  have some : ∃ b ∈ B, 0 < b.2 := by
    apply Classical.byContradiction
    intro no
    have zero : ∀ n z, good z → z.2 + T z ≤ n → z.2 = 0 := by
      intro n
      induction n with
      | zero => intro z _ le; omega
      | succ n ih =>
        intro z gz le
        by_cases pos : 0 < z.2 + T z
        · obtain ⟨b,m,y,gy,e2,e1,pb⟩ := split z gz pos
          have : b.2 = 0 := Nat.eq_zero_of_not_pos fun h => no ⟨b,m,h⟩
          have := ih y gy (by omega)
          omega
        omega
    have := zero _ _ ones (Nat.le_refl _)
    omega
  obtain ⟨b,m,pos,least⟩ := least_ratio T (fun z => z.2) B some
  have all : ∀ n z, good z → z.2 + T z ≤ n → T b * z.2 ≤ T z * b.2 := by
    intro n
    induction n with
    | zero => intro z _ le; rw [show z.2 = 0 by omega]; omega
    | succ n ih =>
      intro z gz le
      by_cases p : 0 < z.2 + T z
      · obtain ⟨c,mc,y,gy,e2,e1,pc⟩ := split z gz p
        have := ih y gy (by omega)
        have := least c mc
        rw [e2,e1,Nat.mul_add,Nat.add_mul]
        omega
      rw [show z.2 = 0 by omega]; omega
  exact ⟨b.1,b.2,⟨pos,(hB b m).1⟩,fun a h cov => all _ (a,h) cov.2 (Nat.le_refl _)⟩
end Least

/-! ## The slope -/

section Slopes
variable {S C : Type} {step : S → C → S} {goal : S} {A B g h k m n : Nat}

/-- The least length is (A/h) k up to an error that does not depend on k. In particular the
least length divided by k tends to A/h. -/
def Slope (step : S → C → S) (goal : S) (A h : Nat) :=
  0 < h ∧ ∃ e, ∀ k, ∃ n, Shortest step goal k n ∧ A*k ≤ h*n + e ∧ h*n ≤ A*k + e

theorem shortest_unique (a : Shortest step goal k m) (b : Shortest step goal k n) : m = n := by
  obtain ⟨⟨v,hv,rfl⟩,lv⟩ := a
  obtain ⟨⟨w,hw,rfl⟩,lw⟩ := b
  exact Nat.le_antisymm (lv w hw) (lw v hv)

theorem line_le {x y c : Nat} (le : ∀ k, x*k ≤ y*k + c) : x ≤ y := by
  apply Nat.le_of_not_lt
  intro lt
  have a := le (c+1)
  have b := Nat.mul_le_mul_right (c+1) lt
  rw [Nat.succ_mul] at b
  omega

theorem slope_le (a : Slope step goal A h) (b : Slope step goal B g) : A*g ≤ B*h := by
  obtain ⟨_,e,a⟩ := a
  obtain ⟨_,f,b⟩ := b
  apply line_le (c := f*h + e*g)
  intro k
  obtain ⟨n,sn,low,_⟩ := a k
  obtain ⟨m,sm,_,high⟩ := b k
  rw [shortest_unique sm sn] at high
  have one := Nat.mul_le_mul_right g low
  have two := Nat.mul_le_mul_right h high
  rw [Nat.add_mul] at one two
  rw [Nat.mul_right_comm A g k,Nat.mul_right_comm B h k]
  rw [Nat.mul_right_comm,Nat.mul_comm g h] at two
  rw [Nat.mul_right_comm h n g] at one
  omega

/-- A machine has at most one slope as a fraction. -/
theorem slope_unique (a : Slope step goal A h) (b : Slope step goal B g) : A*g = B*h :=
  Nat.le_antisymm (slope_le a b) (slope_le b a)

variable [DecidableEq S] {a : C → Nat}

/-- Both bounds without rounding: the least length lies between (A/h)(k+1) and (A/h)(k+hd). -/
theorem between (M : Machine S C) {d : Nat} (opt : Optimal M a h)
    (long : ∀ x n y, Route M.step x n y → n ≤ d) (short : Shortest M.step M.goal k n) :
    sum a M.calls * (k+1) ≤ h*n ∧ h*n ≤ sum a M.calls * (k+h*d) := by
  obtain ⟨m,sm,low,high⟩ := bounds M opt long k
  rw [shortest_unique sm short] at low high
  refine ⟨low,Nat.le_trans (Nat.mul_le_mul_left h high) ?_⟩
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  have one : h * up (k+1) h ≤ k+h := by
    rw [up,show k+1+h-1 = k+h by omega]
    exact Nat.mul_div_le _ _
  rw [Nat.mul_sub_left_distrib,Nat.mul_add]
  omega

/-- The least total weight is the slope. -/
theorem slope (M : Machine S C) (opt : Optimal M a h) :
    Slope M.step M.goal (sum a M.calls) h := by
  obtain ⟨d,long⟩ := longest_exists M
  refine ⟨opt.1.1,sum a M.calls * (h*d),fun k => ?_⟩
  obtain ⟨n,sn,_,_⟩ := bounds M opt long.2 k
  obtain ⟨low,high⟩ := between M opt long.2 sn
  rw [Nat.mul_add] at low high
  exact ⟨n,sn,by omega,high⟩

/-- If some state is not the goal, every lost call costs at least one. -/
theorem at_least_one (M : Machine S C) (cov : Cover M a h) {x : S} (off : x ≠ M.goal) :
    h ≤ sum a M.calls :=
  Nat.le_trans (cov.2 x off) (sum_le fun c _ => by split <;> omega)

/-- A certificate. If a weighting of the calls and a weighting of the states give the same price
A/h, this price is the least total weight, hence the slope. -/
theorem certificate (M : Machine S C) (cov : Cover M a h) (y : S → Nat) (goal : y M.goal = 0)
    (le : ∀ c, sum (fun x => if M.step x c = x then 0 else y x) M.states ≤ g) (pos : 0 < g)
    (same : sum a M.calls * g = sum y M.states * h) : Optimal M a h := by
  refine ⟨cov,fun b f other => ?_⟩
  have one : sum y M.states * f ≤ g * sum b M.calls := by
    have : sum y M.states * f ≤
        sum (fun x => sum (fun c => (if M.step x c = x then 0 else y x) * b c) M.calls) M.states := by
      rw [← sum_mul]
      apply sum_le
      intro x _
      by_cases off : x = M.goal
      · rw [off,goal]; omega
      have := Nat.mul_le_mul_left (y x) (other.2 x off)
      rw [load,Nat.mul_comm _ (sum _ _),← sum_mul] at this
      refine Nat.le_trans this (Nat.le_of_eq (sum_congr fun c _ => ?_))
      by_cases e : M.step x c = x <;> simp [e,Nat.mul_comm]
    refine Nat.le_trans this ?_
    rw [sum_swap,Nat.mul_comm g,← sum_mul]
    apply sum_le
    intro c _
    rw [sum_mul,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (le c)
  refine Nat.le_of_mul_le_mul_left (c := g) ?_ pos
  calc g * (sum a M.calls * f) = sum a M.calls * g * f := by
        rw [Nat.mul_comm,Nat.mul_right_comm]
    _ = sum y M.states * f * h := by rw [same,Nat.mul_right_comm]
    _ ≤ g * sum b M.calls * h := Nat.mul_le_mul_right _ one
    _ = g * (sum b M.calls * h) := Nat.mul_assoc _ _ _

/-- The price of lost calls for every finite machine that never returns. -/
theorem price (M : Machine S C) : ∃ (a : C → Nat) (h d : Nat), Optimal M a h ∧
    Longest M.step d ∧ Slope M.step M.goal (sum a M.calls) h ∧
    ∀ k, ∃ n, Shortest M.step M.goal k n ∧ sum a M.calls * (k+1) ≤ h*n ∧
      n ≤ sum a M.calls * (up (k+1) h + d - 1) := by
  obtain ⟨a,h,opt⟩ := optimal_exists M
  obtain ⟨d,long⟩ := longest_exists M
  exact ⟨a,h,d,opt,long,slope M opt,bounds M opt long.2⟩
end Slopes

/-! ## Counting around the ring -/

section Circle
variable {n m p q a b i j k N : Nat} {P Q : Nat → Bool}

/-- How many numbers below n have the property P. -/
def hits (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => hits P n + if P n then 1 else 0

theorem hits_add (P : Nat → Bool) (m n : Nat) :
    hits P (m+n) = hits P m + hits (fun t => P (m+t)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,hits,ih,hits]; omega

theorem hits_congr (eq : ∀ t, t < n → P t = Q t) : hits P n = hits Q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hits,hits,ih fun t h => eq t (by omega),eq n (by omega)]

theorem hits_mono (le : m ≤ n) : hits P m ≤ hits P n := by
  obtain ⟨d,rfl⟩ := Nat.le.dest le
  rw [hits_add]; omega

theorem hits_low (c q n : Nat) : hits (fun t => decide (t+c < q)) n = min n (q-c) := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [hits,ih]
    by_cases h : n+c < q <;> simp only [h,decide_True,decide_False,if_true] <;>
      first | omega | (rw [if_neg (by decide)]; omega)

theorem hits_high (c n : Nat) : hits (fun t => decide (c ≤ t)) n = n-c := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [hits,ih]
    by_cases h : c ≤ n <;> simp only [h,decide_True,decide_False,if_true] <;>
      first | omega | (rw [if_neg (by decide)]; omega)

/-- An arc of q places that begins at place a of a ring of p places lies over place i. -/
def over (p q a i : Nat) : Bool := decide ((i+p-a)%p < q)

theorem over_iff (ha : a < p) (hi : i < p) :
    over p q a i = true ↔ (a ≤ i ∧ i < a+q) ∨ (i < a ∧ i+p < a+q) := by
  rw [over,decide_eq_true_eq]
  by_cases le : a ≤ i
  · rw [show i+p-a = (i-a)+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Every arc lies over q places. -/
theorem arc_size (le : q ≤ p) (ha : a < p) : hits (fun i => over p q a i) p = q := by
  have one : hits (fun i => over p q a i) a = hits (fun i => decide (i+(p-a) < q)) a :=
    hits_congr fun t ht => by
      rw [Bool.eq_iff_iff,over_iff ha (by omega),decide_eq_true_eq]; omega
  have two : hits (fun t => over p q a (a+t)) (p-a) = hits (fun t => decide (t+0 < q)) (p-a) :=
    hits_congr fun t ht => by
      rw [Bool.eq_iff_iff,over_iff ha (by omega),decide_eq_true_eq]; omega
  have cut := hits_add (fun i => over p q a i) a (p-a)
  rw [show a+(p-a) = p by omega,one,two,hits_low,hits_low] at cut
  omega

/-- Every place lies under q arcs. -/
theorem arcs_over (le : q ≤ p) (hi : i < p) : hits (fun a => over p q a i) p = q := by
  have one : hits (fun a => over p q a i) (i+1) = hits (fun a => decide (i+1-q ≤ a)) (i+1) :=
    hits_congr fun t ht => by
      rw [Bool.eq_iff_iff,over_iff (by omega) hi,decide_eq_true_eq]; omega
  have two : hits (fun t => over p q (i+1+t) i) (p-(i+1)) =
      hits (fun t => decide (p-q ≤ t)) (p-(i+1)) :=
    hits_congr fun t ht => by
      rw [Bool.eq_iff_iff,over_iff (by omega) hi,decide_eq_true_eq]; omega
  have cut := hits_add (fun a => over p q a i) (i+1) (p-(i+1))
  rw [show i+1+(p-(i+1)) = p by omega,one,two,hits_high,hits_high] at cut
  omega

/-- Counting on around the ring from b, an arc of q ≤ p places meets place j once or not at all. -/
theorem window (le : q ≤ p) (hj : j < p) (b : Nat) :
    hits (fun t => decide ((b+t)%p = j)) q = if over p q (b%p) j then 1 else 0 := by
  have hb : b%p < p := Nat.mod_lt _ (by omega)
  have mod : ∀ t, t < p → (b+t)%p = if b%p+t < p then b%p+t else b%p+t-p := by
    intro t ht
    rw [Nat.add_mod,Nat.mod_eq_of_lt ht]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  induction q with
  | zero => simp [hits,over]
  | succ q ih =>
    have m := mod q (by omega)
    rw [hits,ih (by omega)]
    have o1 := over_iff (q := q) hb hj
    have o2 := over_iff (q := q+1) hb hj
    simp only [o1,o2,decide_eq_true_eq]
    generalize (b+q)%p = z at *
    generalize b%p = y at *
    clear mod ih o1 o2
    split at m <;> split <;> split <;> split <;> omega

/-- Counting to p m meets every place m times. -/
theorem turns (hj : j < p) (m : Nat) : hits (fun t => decide (t%p = j)) (p*m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,hits_add,ih,window (Nat.le_refl p) hj]
    have : over p p ((p*m)%p) j = true := by
      rw [over,decide_eq_true_eq]; exact Nat.mod_lt _ (by omega)
    rw [this]; rfl
end Circle

/-! ## The ring of counters -/

section Lists
variable {A B : Type}

/-- The numbers below n in order. -/
def every : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => (every n).map Fin.castSucc ++ [Fin.last n]

theorem mem_every {n : Nat} (i : Fin n) : i ∈ every n := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [every,List.mem_append]
    by_cases e : i.val = n
    · exact .inr (List.mem_singleton.mpr (Fin.ext e))
    · exact .inl (List.mem_map.mpr ⟨⟨i.val,by omega⟩,ih _,Fin.ext rfl⟩)

theorem every_nodup (n : Nat) : (every n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [every]
    have inj : ∀ {a b : Fin n}, a ≠ b → a.castSucc ≠ b.castSucc := by
      intro a b ne e
      have : a.castSucc.val = b.castSucc.val := by rw [e]
      exact ne (Fin.ext this)
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (List.Pairwise.imp inj ih),by simp,?_⟩
    intro a ha b hb e
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    rw [List.mem_singleton.mp hb] at e
    have := congrArg Fin.val e
    simp at this
    omega

theorem every_length (n : Nat) : (every n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [every,List.length_append,List.length_map,ih]; rfl

theorem sum_append (f : A → Nat) (l m : List A) : sum f (l++m) = sum f l + sum f m := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => rw [List.cons_append,sum,ih,sum]; omega

theorem sum_map (f : B → Nat) (g : A → B) (l : List A) : sum f (l.map g) = sum (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,sum,ih,sum]

theorem sum_every (P : Nat → Bool) (n : Nat) :
    sum (fun i : Fin n => if P i.val then 1 else 0) (every n) = hits P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every,sum_append,sum_map,hits,← ih]
    simp [sum]

theorem sum_countP (P : A → B → Bool) (l : List A) (w : List B) :
    sum (fun a => w.countP (P a)) l = sum (fun b => sum (fun a => if P a b then 1 else 0) l) w := by
  induction w with
  | nil => simp [sum,sum_zero]
  | cons b w ih =>
    rw [sum,← ih,← sum_add]
    apply sum_congr
    intro a _
    rw [List.countP_cons]; omega

/-- A keeper who may lose k calls can take k marked ones, or all if there are fewer. -/
theorem lose (P : A → Bool) (k : Nat) (w : List A) :
    ∃ v : List A, v.Sublist w ∧ w.length ≤ v.length + k ∧ v.countP P = w.countP P - k := by
  induction w generalizing k with
  | nil => exact ⟨[],.slnil,by simp,by simp⟩
  | cons a w ih =>
    by_cases h : P a = true ∧ 0 < k
    · obtain ⟨v,sub,len,c⟩ := ih (k-1)
      refine ⟨v,sub.cons a,by simp; omega,?_⟩
      rw [c,List.countP_cons,if_pos h.1]; omega
    · obtain ⟨v,sub,len,c⟩ := ih k
      refine ⟨a::v,sub.cons₂ a,by simp; omega,?_⟩
      rw [List.countP_cons,List.countP_cons,c]
      by_cases p : P a = true
      · have : k = 0 := Nat.eq_zero_of_not_pos fun pos => h ⟨p,pos⟩
        rw [this]; omega
      · simp [p]

/-- All functions from the numbers below n into a list. -/
def functions (l : List A) : (n : Nat) → List (Fin n → A)
  | 0 => [fun i => i.elim0]
  | n+1 => (functions l n).bind fun f => l.map fun a i =>
      if h : i.val < n then f ⟨i.val,h⟩ else a

theorem mem_functions {l : List A} (all : ∀ a, a ∈ l) {n : Nat} (f : Fin n → A) :
    f ∈ functions l n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ n ih =>
    refine List.mem_bind.mpr ⟨fun i => f i.castSucc,ih _,
      List.mem_map.mpr ⟨f (Fin.last n),all _,funext fun i => ?_⟩⟩
    by_cases h : i.val < n
    · rw [dif_pos h]; rfl
    · rw [dif_neg h]
      exact congrArg f (Fin.ext (by have := i.isLt; simp; omega))
end Lists

section Ring
variable {p q r k n : Nat}

/-- p counters, each 0 to r steps from home. -/
abbrev Dials (p r : Nat) := Fin p → Fin (r+1)

instance : DecidableEq (Dials p r) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨funext,fun h i => congrFun h i⟩

/-- All counters are home. -/
def home (p r : Nat) : Dials p r := fun _ => ⟨0,Nat.succ_pos r⟩

/-- All counters are r steps away. -/
def far (p r : Nat) : Dials p r := fun _ => ⟨r,Nat.lt_succ_self r⟩

/-- The arc of q places begins at place a. Every counter under it moves one step toward home.
A counter that is home stays there. -/
def press (p q r : Nat) (x : Dials p r) (a : Fin p) : Dials p r := fun i =>
  if over p q a.val i.val then ⟨(x i).val-1,by have := (x i).isLt; omega⟩ else x i

theorem press_val (x : Dials p r) (a i : Fin p) :
    (press p q r x a i).val = (x i).val - if over p q a.val i.val then 1 else 0 := by
  rw [press]; split <;> rfl

/-- How often the arc lies over place i. -/
def visits (p q : Nat) (i : Fin p) (w : List (Fin p)) : Nat :=
  w.countP fun a => over p q a.val i.val

theorem run_val (x : Dials p r) (w : List (Fin p)) (i : Fin p) :
    (run (press p q r) x w i).val = (x i).val - visits p q i w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [run,ih,press_val,visits,visits,List.countP_cons]; omega

theorem run_home (x : Dials p r) (w : List (Fin p)) :
    run (press p q r) x w = home p r ↔ ∀ i, (x i).val ≤ visits p q i w := by
  constructor
  · intro h i
    have := congrArg Fin.val (congrFun h i)
    rw [run_val] at this
    exact Nat.le_of_sub_eq_zero this
  · intro h
    funext i
    apply Fin.ext
    rw [run_val]
    exact Nat.sub_eq_zero_of_le (h i)

/-- A script survives k lost calls exactly if the arc lies over every place at least r+k times. -/
theorem robust_iff (pos : 0 < r) (w : List (Fin p)) :
    Robust (press p q r) (home p r) k w ↔ ∀ i, r+k ≤ visits p q i w := by
  constructor
  · intro rob i
    obtain ⟨v,sub,len,c⟩ := lose (fun a : Fin p => over p q a.val i.val) k w
    have : r ≤ visits p q i v := (run_home _ v).mp (rob (far p r) v sub len) i
    rw [visits] at this ⊢
    omega
  · intro h x v sub len
    refine (run_home x v).mpr fun i => ?_
    have := countP_sublist (P := fun a : Fin p => over p q a.val i.val) sub
    have := h i
    have := (x i).isLt
    rw [visits] at *
    omega

theorem all_visits (le : q ≤ p) (w : List (Fin p)) :
    sum (fun i => visits p q i w) (every p) = w.length * q := by
  have := sum_countP (fun (i a : Fin p) => over p q a.val i.val) (every p) w
  rw [← sum_const]
  refine this.trans (sum_congr fun a _ => ?_)
  rw [sum_every (fun i => over p q a.val i),arc_size le a.isLt]

/-- The endless list of calls: the next arc begins where the last one ended. -/
def call (pos : 0 < p) (q i : Nat) : Fin p := ⟨i*q%p,Nat.mod_lt _ pos⟩

/-- The first n calls of the endless list. -/
def tour (pos : 0 < p) (q n : Nat) : List (Fin p) := (List.range n).map (call pos q)

theorem tour_length (pos : 0 < p) : (tour pos q n).length = n := by
  rw [tour,List.length_map,List.length_range]

theorem tour_visits (pos : 0 < p) (le : q ≤ p) (i : Fin p) (n : Nat) :
    visits p q i (tour pos q n) = hits (fun t => decide (t%p = i.val)) (n*q) := by
  induction n with
  | zero => simp [tour,visits,hits]
  | succ n ih =>
    rw [tour,List.range_succ,List.map_append,visits,List.countP_append,Nat.succ_mul,hits_add,
      window le i.isLt,← ih,List.map_singleton,List.countP_cons,List.countP_nil,
      Nat.zero_add]
    rfl

/-- Every beginning of the list that is long enough survives k lost calls. -/
theorem tour_wins (pos : 0 < p) (le : q ≤ p) (r1 : 0 < r) (long : p*(r+k) ≤ n*q) :
    Robust (press p q r) (home p r) k (tour pos q n) := by
  refine (robust_iff r1 _).mpr fun i => ?_
  rw [tour_visits pos le]
  exact Nat.le_trans (Nat.le_of_eq (turns i.isLt _).symm) (hits_mono long)

/-- No script with fewer calls survives. -/
theorem ring_lower (le : q ≤ p) (r1 : 0 < r) {w : List (Fin p)}
    (rob : Robust (press p q r) (home p r) k w) : p*(r+k) ≤ q*w.length := by
  have := sum_le (l := every p) fun i _ => (robust_iff r1 w).mp rob i
  rw [sum_const,every_length,all_visits le,Nat.mul_comm w.length] at this
  exact this

/-- The exact price of the ring: p(r+k)/q, rounded up. -/
theorem ring_price (q1 : 0 < q) (le : q ≤ p) (r1 : 0 < r) (k : Nat) :
    Shortest (press p q r) (home p r) k (up (p*(r+k)) q) := by
  have pos : 0 < p := by omega
  refine ⟨⟨tour pos q _,tour_wins pos le r1 ?_,tour_length pos⟩,fun w rob => ?_⟩
  · rw [Nat.mul_comm _ q]; exact le_up q1 _
  · exact (up_spec q1 _ _).mpr (ring_lower le r1 rob)

/-- Every counter may miss up to k calls of its own. Counter i hears the list v i. -/
theorem own_losses (pos : 0 < p) (le : q ≤ p) (r1 : 0 < r) (long : p*(r+k) ≤ n*q)
    (x : Dials p r) (v : Fin p → List (Fin p)) (sub : ∀ i, (v i).Sublist (tour pos q n))
    (few : ∀ i, n ≤ (v i).length + k) (i : Fin p) :
    (run (press p q r) x (v i) i).val = 0 := by
  rw [tour_wins pos le r1 long x (v i) (sub i) (by rw [tour_length]; exact few i)]
  rfl

/-! ### The ring is a machine that never returns -/

def distance (x : Dials p r) : Nat := sum (fun i => (x i).val) (every p)

theorem sum_lt {A : Type} {f g : A → Nat} {l : List A} (le : ∀ a, f a ≤ g a) {a : A}
    (mem : a ∈ l) (lt : f a < g a) : sum f l < sum g l := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    have := le b
    rw [sum,sum]
    rcases List.mem_cons.mp mem with rfl|mem
    · have := sum_le (l := l) fun a _ => le a
      omega
    have := ih mem
    omega

theorem press_less (x : Dials p r) (a : Fin p) (e : press p q r x a ≠ x) :
    distance (press p q r x a) < distance x := by
  have : ∃ i, press p q r x a i ≠ x i := Classical.byContradiction fun no =>
    e (funext fun i => Classical.byContradiction fun h => no ⟨i,h⟩)
  obtain ⟨i,hi⟩ := this
  refine sum_lt (fun j => by rw [press_val]; omega) (mem_every i) ?_
  have ne : (press p q r x a i).val ≠ (x i).val := fun h => hi (Fin.ext h)
  have := press_val (q := q) x a i
  omega

theorem route_less {x y : Dials p r} (h : Route (press p q r) x n y) :
    distance y + n ≤ distance x := by
  induction h with
  | stop => exact Nat.le_refl _
  | move a e _ ih => have := press_less _ a e; omega

/-- The ring as a finite machine. -/
def ring (p q r : Nat) (q1 : 0 < q) : Machine (Dials p r) (Fin p) where
  step := press p q r
  goal := home p r
  states := functions (every (r+1)) p
  calls := every p
  all_states := mem_functions mem_every
  all_calls := mem_every
  once := every_nodup p
  rest a := by
    funext i
    apply Fin.ext
    rw [press_val]
    exact Nat.zero_sub _
  live x off := by
    have : ∃ i, x i ≠ home p r i := Classical.byContradiction fun no =>
      off (funext fun i => Classical.byContradiction fun h => no ⟨i,h⟩)
    obtain ⟨i,hi⟩ := this
    refine ⟨i,fun e => ?_⟩
    have ne : (x i).val ≠ 0 := fun h => hi (Fin.ext h)
    have val := press_val (q := q) x i i
    rw [e,(over_iff i.isLt i.isLt).mpr (.inl ⟨Nat.le_refl _,by omega⟩),if_pos rfl] at val
    omega
  no_return x n h := by have := route_less h; omega

/-- With one step per counter a call given twice does no more than a call given once. -/
theorem ring_idempotent (x : Dials p 1) (a : Fin p) :
    press p q 1 (press p q 1 x a) a = press p q 1 x a := by
  funext i
  apply Fin.ext
  have := (x i).isLt
  rw [press_val,press_val]
  split <;> omega

theorem ring_slope (q1 : 0 < q) (le : q ≤ p) (r1 : 0 < r) :
    Slope (press p q r) (home p r) p q := by
  refine ⟨q1,p*r+q,fun k => ⟨_,ring_price q1 le r1 k,?_,?_⟩⟩
  · have := le_up q1 (p*(r+k))
    rw [Nat.mul_add] at this ⊢
    omega
  · have : q * up (p*(r+k)) q ≤ p*(r+k)+q-1 := Nat.mul_div_le _ _
    rw [Nat.mul_add] at this ⊢
    omega

/-- The weight 1/q for every call is a least cover of the ring, with total weight p/q. -/
theorem ring_cover (q1 : 0 < q) (le : q ≤ p) (r1 : 0 < r) :
    Optimal (ring p q r q1) (fun _ => 1) q := by
  have total : sum (fun _ => 1) (ring p q r q1).calls = p := by
    rw [sum_const]; exact (Nat.mul_one _).trans (every_length p)
  have cov : Cover (ring p q r q1) (fun _ => 1) q := by
    refine ⟨q1,fun x off => ?_⟩
    have : ∃ i, x i ≠ home p r i := Classical.byContradiction fun no =>
      off (funext fun i => Classical.byContradiction fun h => no ⟨i,h⟩)
    obtain ⟨i,hi⟩ := this
    have ne : (x i).val ≠ 0 := fun h => hi (Fin.ext h)
    have count := sum_every (fun a => over p q a i.val) p
    rw [arcs_over le i.isLt] at count
    refine Nat.le_trans (Nat.le_of_eq count.symm) (sum_le fun a _ => ?_)
    by_cases o : over p q a.val i.val = true
    · have : (ring p q r q1).step x a ≠ x := fun e => by
        have val := press_val (q := q) x a i
        rw [show press p q r x a = x from e,o,if_pos rfl] at val
        omega
      rw [if_neg this,if_pos o]; exact Nat.le_refl _
    · rw [if_neg o]; exact Nat.zero_le _
  obtain ⟨b,g,opt⟩ := optimal_exists (ring p q r q1)
  have same := slope_unique (ring_slope q1 le r1) (slope _ opt)
  refine ⟨cov,fun c f other => ?_⟩
  rw [total]
  refine Nat.le_of_mul_le_mul_left (c := g) ?_ opt.1.1
  calc g*(p*f) = p*g*f := by rw [← Nat.mul_assoc,Nat.mul_comm g p]
    _ = sum b (ring p q r q1).calls * f * q := by rw [same,Nat.mul_right_comm]
    _ ≤ sum c (ring p q r q1).calls * g * q := Nat.mul_le_mul_right _ (opt.2 c f other)
    _ = g * (sum c (ring p q r q1).calls * q) := by rw [Nat.mul_comm _ g,Nat.mul_assoc]

end Ring

/-! ## Every rational slope -/

section Rational

/-- The possible slopes of finite machines that never return, apart from machines whose only
state is the goal, are exactly the fractions at least one. Calls that do nothing when they are
repeated are enough. -/
theorem slopes (A h : Nat) (pos : 0 < h) :
    (∃ (S C : Type) (M : Machine S C), (∃ x, x ≠ M.goal) ∧ Slope M.step M.goal A h) ↔ h ≤ A := by
  constructor
  · rintro ⟨S,C,M,⟨x,off⟩,s⟩
    letI := Classical.typeDecidableEq S
    obtain ⟨b,g,opt⟩ := optimal_exists M
    have same := slope_unique s (slope M opt)
    have one := at_least_one M opt.1 off
    refine Nat.le_of_mul_le_mul_left (c := g) ?_ opt.1.1
    rw [Nat.mul_comm g A,same]
    exact Nat.mul_le_mul_right _ one
  · intro le
    refine ⟨_,_,ring A h 1 pos,⟨far A 1,fun e => ?_⟩,ring_slope pos le (Nat.le_refl _)⟩
    have := congrArg Fin.val (congrFun e ⟨0,by omega⟩)
    exact absurd this (by decide : ¬ (1 = 0))

/-- The same with the exact price at every budget and with idempotent calls. -/
theorem every_slope {p q : Nat} (q1 : 0 < q) (le : q ≤ p) :
    ∃ (S C : Type) (M : Machine S C), (∀ x c, M.step (M.step x c) c = M.step x c) ∧
      Slope M.step M.goal p q ∧ ∀ k, Shortest M.step M.goal k (up (p*(1+k)) q) :=
  ⟨_,_,ring p q 1 q1,ring_idempotent,ring_slope q1 le (Nat.le_refl _),
    ring_price q1 le (Nat.le_refl _)⟩

/-- A longer beginning of the endless list continues a shorter one. -/
theorem tour_prefix {p q m n : Nat} (pos : 0 < p) (le : m ≤ n) :
    tour pos q m <+: tour pos q n := by
  obtain ⟨d,rfl⟩ := Nat.le.dest le
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    refine (ih (by omega)).trans ?_
    rw [← Nat.add_assoc,tour,tour,List.range_succ,List.map_append]
    exact List.prefix_append _ _

/-- Seven counters, an arc over three, two steps each: the seven calls of the puzzle. -/
theorem seven_list : tour (p := 7) (by decide) 3 7 = [0,3,6,2,5,1,4] := by decide

theorem seven_price : Shortest (press 7 3 2) (home 7 2) 1 7 :=
  ring_price (by decide) (by decide) (by decide) 1

theorem seven_wins : Robust (press 7 3 2) (home 7 2) 1 [0,3,6,2,5,1,4] := by
  rw [← seven_list]
  exact tour_wins _ (by decide) (by decide) (by decide)

theorem seven_without_loss : Shortest (press 7 3 2) (home 7 2) 0 5 :=
  ring_price (by decide) (by decide) (by decide) 0

/-- If every call is the only one that changes some state, every lost call costs as many calls
as there are. -/
theorem one_for_each {S C : Type} [DecidableEq S] (M : Machine S C)
    (alone : ∀ c, ∃ x, x ≠ M.goal ∧ ∀ b, M.step x b ≠ x → b = c) :
    Optimal M (fun _ => 1) 1 ∧ sum (fun _ => 1) M.calls = M.calls.length := by
  letI := Classical.typeDecidableEq C
  have total : sum (fun _ => 1) M.calls = M.calls.length := by rw [sum_const,Nat.mul_one]
  refine ⟨⟨⟨Nat.one_pos,fun x off => ?_⟩,fun b g other => ?_⟩,total⟩
  · obtain ⟨c,hc⟩ := M.live x off
    have := le_sum (fun c => if M.step x c = x then 0 else 1) (M.all_calls c)
    simpa [hc,load] using this
  · rw [total,← sum_const,Nat.mul_one]
    apply sum_le
    intro c mem
    obtain ⟨x,off,only⟩ := alone c
    refine Nat.le_trans (other.2 x off) (Nat.le_trans (sum_le (g := fun a =>
      if c = a then b c else 0) fun a _ => ?_) (Nat.le_of_eq (sum_single M.once mem (b c))))
    by_cases e : M.step x a = x
    · rw [if_pos e]; exact Nat.zero_le _
    · rw [if_neg e,only a e]; simp only [if_true]; exact Nat.le_refl _
end Rational

/-! ## Both conditions are needed -/

section Needed
variable {S C : Type} {k : Nat}

/-- If no script without c leads from x to the goal, c occurs more than k times. -/
theorem needs [DecidableEq C] {step : S → C → S} {goal x : S} {w : List C} (c : C)
    (safe : Safe step goal k x w) (stuck : ∀ v, c ∉ v → run step x v ≠ goal) :
    k+1 ≤ w.count c := by
  apply Nat.lt_of_not_le
  intro few
  have cut := List.length_eq_countP_add_countP (fun b => b == c) w
  have len := List.countP_eq_length_filter (fun b => !(b == c)) w
  refine stuck (w.filter fun b => !(b == c)) (fun mem => ?_)
    (safe _ (List.filter_sublist _) ?_)
  · simpa using (List.mem_filter.mp mem).2
  · have : w.countP (fun b => decide ¬(b == c) = true) = w.countP (fun b => !(b == c)) := by
      apply List.countP_congr
      intro b _; simp
    rw [List.count] at few
    omega

theorem two_counts (w : List Bool) : w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih] <;> omega

/-- States 0 and 1 are exchanged by the call true. The call false takes 0 to the goal 2. -/
def swap (x : Fin 3) (c : Bool) : Fin 3 :=
  if x = 2 then 2 else if c then (if x = 0 then 1 else 0) else if x = 0 then 2 else x

/-- A machine that returns can cost more. The call true alone changes both states 0 and 1, so the
least total weight is one. Yet no script wins with fewer than 2(k+1) calls. Three calls repeated
k+1 times win. -/
theorem return_costs (k : Nat) : (∀ x, x ≠ 2 → swap x true ≠ x) ∧
    (∀ w, Robust swap 2 k w → 2*(k+1) ≤ w.length) ∧
    Robust swap 2 k (rounds [false,true,false] (k+1)) := by
  refine ⟨by decide,fun w rob => ?_,?_⟩
  · have one := needs true (rob 1) fun v out => by
      rw [fixed (A := [false]) (by decide) fun c mem => ?_]
      · decide
      · cases c
        · simp
        · exact (out mem).elim
    have two := needs false (rob 0) fun v out => by
      have stay : ∀ v : List Bool, false ∉ v → ∀ x : Fin 3, x ≠ 2 → run swap x v ≠ 2 := by
        intro v
        induction v with
        | nil => exact fun _ _ h => h
        | cons c v ih =>
          intro out x off
          refine ih (fun m => out (List.mem_cons_of_mem _ m)) _ ?_
          cases c
          · exact (out (List.mem_cons_self _ _)).elim
          · revert x; decide
      exact stay v out 0 (by decide)
    have := two_counts w
    omega
  · have win : ∀ x, run swap x [false,true,false] = 2 := by decide
    have rest : ∀ v, run swap 2 v = 2 := fun v =>
      fixed (A := v) (fun c _ => by cases c <;> rfl) fun _ h => h
    induction k with
    | zero =>
      intro x v sub len
      rw [sub.eq_of_length_le (by omega)]
      revert x; decide
    | succ k ih =>
      intro x v sub len
      rw [rounds] at sub len
      obtain ⟨l,r,rfl,a,b⟩ := List.sublist_append_iff.mp sub
      rw [List.length_append,List.length_append] at len
      have := a.length_le
      have := b.length_le
      rw [run_append]
      by_cases whole : [false,true,false].length ≤ l.length
      · rw [a.eq_of_length_le whole,win,rest]
      · exact ih _ r b (by omega)

/-- State 0 needs the call false and state 1 the call true. -/
def doors (x : Fin 3) (c : Bool) : Fin 3 :=
  if x = 0 ∧ c = false ∨ x = 1 ∧ c = true then 2 else x

/-- Every state has to be a possible start. Here both calls are needed k+1 times, but from the
start 0 alone half as many calls are enough. -/
theorem starts_count (k : Nat) : Shortest doors 2 k (2*(k+1)) ∧
    Safe doors 2 k 0 (List.replicate (k+1) false) ∧
    ∀ w, Safe doors 2 k 0 w → k+1 ≤ w.length := by
  have rest : ∀ v, run doors 2 v = 2 := fun v =>
    fixed (A := v) (fun c _ => by cases c <;> rfl) fun _ h => h
  have hit : ∀ (c : Bool) (x : Fin 3), doors x c = 2 → ∀ v, c ∈ v → run doors x v = 2 := by
    intro c x e v
    induction v with
    | nil => intro m; cases m
    | cons b v ih =>
      intro m
      rw [run]
      by_cases s : doors x b = 2
      · rw [s]; exact rest v
      have stay : doors x b = x := by
        revert s; rw [doors]; split
        · exact fun h => (h rfl).elim
        · exact fun _ => rfl
      rw [stay]
      rcases List.mem_cons.mp m with rfl|m
      · exact (s e).elim
      · exact ih m
  have zero : ∀ w, Safe doors 2 k 0 w → k+1 ≤ w.count false := fun w safe =>
    needs false safe fun v out => by
      rw [fixed (A := [true]) (by decide) fun c mem => ?_]
      · decide
      · cases c
        · exact (out mem).elim
        · simp
  have one : ∀ w, Safe doors 2 k 1 w → k+1 ≤ w.count true := fun w safe =>
    needs true safe fun v out => by
      rw [fixed (A := [false]) (by decide) fun c mem => ?_]
      · decide
      · cases c
        · simp
        · exact (out mem).elim
  have enough : ∀ (c : Bool) (x : Fin 3) (w : List Bool), doors x c = 2 → k+1 ≤ w.count c →
      Safe doors 2 k x w := by
    intro c x w e many v sub len
    refine hit c x e v (List.count_pos_iff_mem.mp ?_)
    have := countP_sublist (P := fun b => b == c) sub
    rw [List.count] at *
    omega
  refine ⟨⟨⟨List.replicate (k+1) false ++ List.replicate (k+1) true,fun x => ?_,
    by simp; omega⟩,fun w rob => ?_⟩,
    enough false 0 _ rfl (by rw [List.count_replicate_self]; omega),fun w safe =>
      Nat.le_trans (zero w safe) (List.count_le_length _ _)⟩
  · match x with
    | 0 => exact enough false 0 _ rfl (by
        rw [List.count_append,List.count_replicate_self]; omega)
    | 1 => exact enough true 1 _ rfl (by
        rw [List.count_append,List.count_replicate_self]; omega)
    | 2 => exact fun v _ _ => rest v
  · have := zero w (rob 0)
    have := one w (rob 1)
    have := two_counts w
    omega
end Needed
end LostMoves
