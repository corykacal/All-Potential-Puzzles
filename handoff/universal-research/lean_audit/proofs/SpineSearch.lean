/-!
A search for the shortest tape that never lists the solutions, research/boards/spine.md.
Append to Prices.lean, StationBound.lean, PriceTheorem.lean and StationTheorem.lean.

Scan every solution against the tape written so far. Group the unfinished ones by
the place they wait for and keep only the cheapest way to get there. One number for
every place is enough to go on, and all groups are empty exactly when the tape
serves every solution.
-/
namespace SpineSearch
open Prices (cost)
open PriceTheorem StationTheorem

variable {V E : Type} [DecidableEq V]

/-! ## Scanning -/

/-- What remains of a word after one scan of the tape from the left. -/
def left : List V → List V → List V
  | [], w => w
  | _::_, [] => []
  | c::t, v::w => if c = v then left t w else left t (v::w)

theorem left_nil (t : List V) : left t [] = [] := by cases t <;> rfl

theorem left_length (t w : List V) : (left t w).length ≤ w.length := by
  induction t generalizing w with
  | nil => exact Nat.le_refl _
  | cons c t ih =>
    cases w with
    | nil => exact Nat.le_refl _
    | cons v w =>
      rw [left]
      split
      · exact Nat.le_trans (ih w) (Nat.le_succ _)
      exact ih _

/-- The scan takes the first copy of each letter, and this is never a mistake. -/
theorem left_done (t w : List V) : left t w = [] ↔ w.Sublist t := by
  induction t generalizing w with
  | nil => exact ⟨fun h => h ▸ .slnil,fun h => List.sublist_nil.mp h⟩
  | cons c t ih =>
    cases w with
    | nil => exact ⟨fun _ => List.nil_sublist _,fun _ => rfl⟩
    | cons v w =>
      rw [left]
      split
      · next e => rw [e,ih,List.cons_sublist_cons]
      next ne =>
        rw [ih]
        refine ⟨.cons _,fun h => ?_⟩
        cases h with
        | cons _ h => exact h
        | cons₂ => exact (ne rfl).elim

theorem left_suffix (t w : List V) : ∃ u, w = u ++ left t w := by
  induction t generalizing w with
  | nil => exact ⟨[],rfl⟩
  | cons c t ih =>
    cases w with
    | nil => exact ⟨[],rfl⟩
    | cons v w =>
      rw [left]
      split
      · obtain ⟨u,e⟩ := ih w
        exact ⟨v::u,congrArg (v :: ·) e⟩
      exact ih _

theorem left_append (s t w : List V) : left (s ++ t) w = left t (left s w) := by
  induction s generalizing w with
  | nil => rfl
  | cons c s ih =>
    cases w with
    | nil => rw [left_nil,left_nil,left_nil]
    | cons v w =>
      rw [List.cons_append,left,left]
      split
      · exact ih _
      exact ih _

/-- A scan that waits for a letter does not see what comes after it. -/
theorem waits (t u r r' : List V) (v : V) (h : left t (u ++ v::r) = v::r) :
    left t (u ++ v::r') = v::r' := by
  induction t generalizing u with
  | nil =>
    have : u.length = 0 := by
      have := congrArg List.length h
      simp only [left,List.length_append] at this
      omega
    rw [List.length_eq_zero.mp this]
    rfl
  | cons c t ih =>
    cases u with
    | nil =>
      have h : left (c::t) (v::r) = v::r := h
      show left (c::t) (v::r') = v::r'
      rw [left] at h ⊢
      split at h
      · have := left_length t r
        rw [h,List.length_cons] at this
        omega
      next ne =>
        rw [if_neg ne]
        exact ih [] h
    | cons x u =>
      have h : left (c::t) (x::(u ++ v::r)) = v::r := h
      show left (c::t) (x::(u ++ v::r')) = v::r'
      rw [left] at h ⊢
      split at h
      · next e =>
        rw [if_pos e]
        exact ih u h
      next ne =>
        rw [if_neg ne]
        exact ih (x::u) h

/-! ## Beginnings of solutions -/

variable {P : Source V E}

omit [DecidableEq V]

/-- The word of a beginning ends with the place that it has reached. -/
theorem ahead_ends {pre : List E} {v : V} (h : Ahead P pre v) : ∃ u, word P pre = u ++ [v] := by
  cases h with
  | here => exact ⟨[],rfl⟩
  | @more pre e _ _ =>
    refine ⟨word P pre,?_⟩
    unfold word
    rw [List.map_append]
    rfl

theorem word_append (pre post : List E) :
    word P (pre ++ post) = word P pre ++ post.map P.net.dst := by
  unfold word
  rw [List.map_append]
  rfl

/-! ## The cheapest way to finish -/

theorem rest_edge {f : V → Nat} (h : Rest P f) (e : E) (ne : P.net.src e ≠ P.finish)
    (near : f (P.net.dst e) ≤ P.budget) :
    f (P.net.src e) ≤ P.weight e + f (P.net.dst e) := by
  obtain ⟨es,r,eq⟩ := h.hit _ near
  rw [← eq]
  exact h.low _ _ (.step e ne r)

/-! ## The search state -/

variable [DecidableEq V]

/-- Some beginning of weight k waits for v after the tape has been scanned. -/
def Waiting (P : Source V E) (t : List V) (v : V) (k : Nat) : Prop :=
  ∃ pre, Ahead P pre v ∧ cost P.weight pre = k ∧ left t (word P pre) = [v]

/-- x holds the cheapest beginning in every group that can still succeed. -/
def Right (P : Source V E) (f : V → Nat) (t : List V) (x : V → Nat) : Prop :=
  ∀ v, (∀ k, Waiting P t v k → k + f v ≤ P.budget → x v ≤ k) ∧
    (x v ≤ P.budget → Waiting P t v (x v) ∧ x v + f v ≤ P.budget)

def initial (P : Source V E) (v : V) : Nat := if v = P.start then 0 else P.budget+1

/-- Append the letter u. The group of u is cleared and passes its number along the
arcs that leave u. -/
def step (P : Source V E) (arcs : List E) (f x : V → Nat) (u v : V) : Nat :=
  (arcs.filter fun e => decide (P.net.src e = u ∧ P.net.dst e = v ∧ u ≠ P.finish ∧
    x u + P.weight e + f v ≤ P.budget)).foldl (fun m e => min m (x u + P.weight e))
    (if v = u then P.budget+1 else x v)

theorem fold_min (g : E → Nat) (l : List E) (m : Nat) :
    (∀ n, n ≤ l.foldl (fun m e => min m (g e)) m ↔ n ≤ m ∧ ∀ e ∈ l, n ≤ g e) ∧
    (l.foldl (fun m e => min m (g e)) m = m ∨
      ∃ e ∈ l, l.foldl (fun m e => min m (g e)) m = g e) := by
  induction l generalizing m with
  | nil => exact ⟨fun n => ⟨fun h => ⟨h,fun _ m => nomatch m⟩,fun h => h.1⟩,.inl rfl⟩
  | cons a l ih =>
    obtain ⟨low,hit⟩ := ih (min m (g a))
    constructor
    · intro n
      rw [List.foldl_cons,low,Nat.le_min]
      constructor
      · rintro ⟨⟨p,q⟩,r⟩
        refine ⟨p,fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl|he
        · exact q
        exact r e he
      rintro ⟨p,q⟩
      exact ⟨⟨p,q a (List.mem_cons_self _ _)⟩,fun e he => q e (List.mem_cons_of_mem _ he)⟩
    rw [List.foldl_cons]
    rcases hit with h|⟨e,he,h⟩
    · rw [h]
      rcases Nat.le_total m (g a) with le|le
      · exact .inl (Nat.min_eq_left le)
      exact .inr ⟨a,List.mem_cons_self _ _,Nat.min_eq_right le⟩
    exact .inr ⟨e,List.mem_cons_of_mem _ he,h⟩

theorem right_initial {f : V → Nat} (h : Rest P f) (some : ∃ es, Solution P es) :
    Right P f [] (initial P) := by
  intro v
  unfold initial
  constructor
  · rintro k ⟨pre,_,_,e⟩ _
    have one : word P pre = [v] := e
    rw [if_pos (List.cons.inj one).1.symm]
    exact Nat.zero_le _
  split
  · next e =>
    intro _
    subst e
    obtain ⟨es,sol⟩ := some
    refine ⟨⟨[],.here,rfl,rfl⟩,?_⟩
    rw [Nat.zero_add]
    exact Nat.le_trans (h.low _ _ sol.1) sol.2
  exact fun le => (Nat.not_succ_le_self _ le).elim

theorem waiting_step {t : List V} {u v : V} {k : Nat} :
    Waiting P (t ++ [u]) v k ↔ (v ≠ u ∧ Waiting P t v k) ∨
      ∃ e j, P.net.src e = u ∧ P.net.dst e = v ∧ u ≠ P.finish ∧ Waiting P t u j ∧
        k = j + P.weight e := by
  constructor
  · rintro ⟨pre,go,rfl,h⟩
    rw [left_append] at h
    generalize hy : left t (word P pre) = y at h
    cases y with
    | nil => cases h
    | cons c y =>
      have g : (if u = c then y else c::y) = [v] := h
      clear h
      split at g
      · next e =>
        subst e g
        cases go with
        | here =>
          have := left_length t (word P ([] : List E))
          rw [hy] at this
          exact absurd this (by show ¬ 2 ≤ 1; decide)
        | @more pre e go ne =>
          obtain ⟨z,ez⟩ := ahead_ends go
          have full : word P (pre ++ [e]) = z ++ P.net.src e :: [P.net.dst e] := by
            rw [word_append,ez,List.append_assoc]
            rfl
          obtain ⟨s,es⟩ := left_suffix t (word P (pre ++ [e]))
          rw [hy,full] at es
          have same : P.net.src e = u := by
            have len := congrArg List.length es
            rw [List.length_append,List.length_append] at len
            have := (List.append_inj es (by simp only [List.length_cons,List.length_nil] at len; omega)).2
            exact (List.cons.inj this).1
          subst same
          rw [full] at hy
          refine .inr ⟨e,_,rfl,rfl,ne,⟨pre,go,rfl,?_⟩,?_⟩
          · rw [ez]
            exact waits t z _ [] _ hy
          rw [cost_append]
          rfl
      next ne =>
        cases g
        exact .inl ⟨fun e => ne e.symm,pre,go,rfl,hy⟩
  rintro (⟨ne,pre,go,rfl,h⟩|⟨e,j,rfl,rfl,ne,⟨pre,go,rfl,h⟩,rfl⟩)
  · refine ⟨pre,go,rfl,?_⟩
    rw [left_append,h]
    show (if u = v then left [] [] else left [] [v]) = [v]
    rw [if_neg fun e => ne e.symm]
    rfl
  refine ⟨pre ++ [e],go.more e ne,?_,?_⟩
  · rw [cost_append]
    rfl
  obtain ⟨z,ez⟩ := ahead_ends go
  rw [ez] at h
  rw [left_append,word_append,ez,List.append_assoc]
  have : left t (z ++ P.net.src e :: [P.net.dst e]) = P.net.src e :: [P.net.dst e] :=
    waits t z [] _ _ h
  show left [P.net.src e] (left t (z ++ P.net.src e :: [P.net.dst e])) = _
  rw [this]
  show (if P.net.src e = P.net.src e then _ else _) = _
  rw [if_pos rfl]
  rfl

/-- One number for every place is enough to go on. -/
theorem right_step {arcs : List E} (every : ∀ e, e ∈ arcs) {f : V → Nat} (rest : Rest P f)
    {t : List V} {x : V → Nat} (h : Right P f t x) (u : V) :
    Right P f (t ++ [u]) (step P arcs f x u) := by
  intro v
  let good := arcs.filter fun e => decide (P.net.src e = u ∧ P.net.dst e = v ∧ u ≠ P.finish ∧
    x u + P.weight e + f v ≤ P.budget)
  obtain ⟨low,hit⟩ : (∀ n, n ≤ step P arcs f x u v ↔
      n ≤ (if v = u then P.budget+1 else x v) ∧ ∀ e ∈ good, n ≤ x u + P.weight e) ∧
      (step P arcs f x u v = (if v = u then P.budget+1 else x v) ∨
        ∃ e ∈ good, step P arcs f x u v = x u + P.weight e) :=
    fold_min (fun e => x u + P.weight e) good (if v = u then P.budget+1 else x v)
  constructor
  · intro k wait good
    have all := (low (step P arcs f x u v)).mp (Nat.le_refl _)
    rcases waiting_step.mp wait with ⟨ne,old⟩|⟨e,j,rfl,rfl,ne,old,rfl⟩
    · have := all.1
      rw [if_neg ne] at this
      exact Nat.le_trans this ((h v).1 k old good)
    have near := rest_edge rest e ne (by omega)
    have small := (h (P.net.src e)).1 j old (by omega)
    have := all.2 e (List.mem_filter.mpr ⟨every e,decide_eq_true ⟨rfl,rfl,ne,by omega⟩⟩)
    exact Nat.le_trans this (Nat.add_le_add_right small _)
  intro le
  rcases hit with e|⟨e,mem,eq⟩
  · by_cases same : v = u
    · rw [if_pos same] at e
      omega
    rw [if_neg same] at e
    rw [e] at le ⊢
    obtain ⟨wait,good⟩ := (h v).2 le
    exact ⟨waiting_step.mpr (.inl ⟨same,wait⟩),good⟩
  obtain ⟨rfl,rfl,ne,good⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
  rw [eq]
  have small : x (P.net.src e) ≤ P.budget := by
    have := good
    omega
  exact ⟨waiting_step.mpr (.inr ⟨e,_,rfl,rfl,ne,((h _).2 small).1,rfl⟩),good⟩

/-- All groups are empty exactly when the tape serves every solution. -/
theorem empty_iff {f : V → Nat} (rest : Rest P f) {t : List V} {x : V → Nat}
    (h : Right P f t x) : (∀ v, P.budget < x v) ↔ Spine P t := by
  constructor
  · intro none es sol
    rw [← left_done]
    apply Classical.byContradiction
    intro more
    obtain ⟨z,ez⟩ := left_suffix t (word P es)
    cases hl : left t (word P es) with
    | nil => exact more hl
    | cons v r =>
      rw [hl] at ez
      -- the walk splits where the scan waits
      have cut : ∃ pre post, es = pre ++ post ∧ word P pre = z ++ [v] ∧
          r = post.map P.net.dst := by
        cases z with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj ez
          exact ⟨[],es,rfl,rfl,rfl⟩
        | cons a z =>
          obtain ⟨rfl,eq⟩ := List.cons.inj ez
          have eq : es.map P.net.dst = (z ++ [v]) ++ r := by
            rw [List.append_assoc]
            exact eq
          obtain ⟨pre,post,rfl,a,b⟩ := (List.map_eq_append _).mp eq
          exact ⟨pre,post,rfl,congrArg (P.start :: ·) a,b.symm⟩
      obtain ⟨pre,post,rfl,front,_⟩ := cut
      obtain ⟨u,go,route⟩ := Ahead.here.split sol.1 pre post rfl
      rw [List.nil_append] at go
      obtain ⟨z',ez'⟩ := ahead_ends go
      have same : u = v := by
        have := List.append_inj' (ez'.symm.trans front) rfl
        exact (List.cons.inj this.2).1
      subst same
      have wait : left t (word P pre) = [u] := by
        rw [front]
        refine waits t z r [] u ?_
        rw [← ez]
        exact hl
      have cheap := sol.2
      rw [cost_append] at cheap
      have := rest.low _ _ route
      have := (h u).1 _ ⟨pre,go,rfl,wait⟩ (by omega)
      have := none u
      omega
  intro spine v
  apply Nat.lt_of_not_le
  intro le
  obtain ⟨⟨pre,go,eq,wait⟩,good⟩ := (h v).2 le
  obtain ⟨post,route,least⟩ := rest.hit v (by omega)
  have sol : Solution P (pre ++ post) := ⟨go.join route,by rw [cost_append]; omega⟩
  have done := (left_done _ _).mpr (spine _ sol)
  obtain ⟨z,ez⟩ := ahead_ends go
  rw [ez] at wait
  rw [word_append,ez,List.append_assoc] at done
  have : left t (z ++ v :: post.map P.net.dst) = v :: post.map P.net.dst := waits t z [] _ v wait
  exact nomatch this.symm.trans done

/-- The search state after a tape. -/
def after (P : Source V E) (arcs : List E) (f : V → Nat) (t : List V) : V → Nat :=
  t.foldl (step P arcs f) (initial P)

/-- A tape serves every solution exactly when it leads the search to the empty state.
So a shortest path in the graph of states is a shortest tape. -/
theorem search {arcs : List E} (every : ∀ e, e ∈ arcs) {f : V → Nat} (rest : Rest P f)
    (some : ∃ es, Solution P es) (t : List V) :
    Spine P t ↔ ∀ v, P.budget < after P arcs f t v := by
  have right : ∀ (t s : List V) (x : V → Nat), Right P f s x →
      Right P f (s ++ t) (t.foldl (step P arcs f) x) := by
    intro t
    induction t with
    | nil => intro s x h; rw [List.append_nil]; exact h
    | cons u t ih =>
      intro s x h
      have := ih (s ++ [u]) _ (right_step every rest h u)
      rw [List.append_assoc] at this
      exact this
  exact (empty_iff rest (right t [] _ (right_initial rest some))).symm

/-- The search finds the fewest stations of any board. -/
theorem fewest {arcs : List E} (every : ∀ e, e ∈ arcs) {f : V → Nat} (rest : Rest P f)
    (some : ∃ es, Solution P es) (n : Nat) :
    (∃ b : Board P, Implements b ∧ Stations b n ∧
      ∀ b' : Board P, Implements b' → ∀ m, Stations b' m → n ≤ m) ↔
    (∃ t, (∀ v, P.budget < after P arcs f t v) ∧ t.length = n ∧
      ∀ t', (∀ v, P.budget < after P arcs f t' v) → n ≤ t'.length) := by
  rw [minimum P some n]
  simp only [search every rest some]

/-! ## The example with two orders -/

omit [DecidableEq V] in
theorem low_of {f : V → Nat} (edge : ∀ e, f (P.net.src e) ≤ P.weight e + f (P.net.dst e))
    (last : f P.finish = 0) {v : V} {es : List E} (r : Route P v es) :
    f v ≤ cost P.weight es := by
  induction r with
  | stop => rw [last]; exact Nat.zero_le _
  | step e _ _ ih => exact Nat.le_trans (edge e) (Nat.add_le_add_left ih _)

/-- From S one still needs two arcs, from A or B one, from T none. -/
def still : Fin 4 → Nat := ([2,1,1,0] : List Nat).get

theorem still_rest : Rest twoOrders still := by
  refine ⟨fun v es r => low_of (P := twoOrders) (by decide) (by decide) r,?_⟩
  have from1 : Route twoOrders 1 [4] := .step (P := twoOrders) 4 (by decide) .stop
  have from2 : Route twoOrders 2 [5] := .step (P := twoOrders) 5 (by decide) .stop
  have from0 : Route twoOrders 0 [0,4] := .step (P := twoOrders) 0 (by decide) from1
  have all : ∀ v : Fin 4, ∃ es, Route twoOrders v es ∧ cost twoOrders.weight es = still v
    | 0 => ⟨_,from0,rfl⟩
    | 1 => ⟨_,from1,rfl⟩
    | 2 => ⟨_,from2,rfl⟩
    | 3 => ⟨_,.stop,rfl⟩
  exact fun v _ => all v

/-- S A B A T leads to the empty state and no tape of four letters does. -/
theorem two_orders_search :
    (∀ v, 3 < after twoOrders [0,1,2,3,4,5] still [0,1,2,1,3] v) ∧
    ∀ a b c d : Fin 4, ¬ ∀ v, 3 < after twoOrders [0,1,2,3,4,5] still [a,b,c,d] v := by
  decide

end SpineSearch
