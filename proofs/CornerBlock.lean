/-!
Odd blocks in a two-axis blind tilt script. Each command records its axis
and whether it points toward the corner. The prefix selection argument
depends only on the commands, independently of the maze.
-/

namespace CornerBlock

abbrev Cmd := Bool × Bool
abbrev Word := List Cmd

def along (a : Bool) (w : Word) := w.filter fun c => c.1 == a
def neg (w : Word) := (w.filter fun c => !c.2).length

variable {w r u v : Word} {a : Bool} {c : Cmd} {i j m n k t H : Nat}

theorem neg_add (u v : Word) : neg (u ++ v) = neg u + neg v := by
  rw [neg, List.filter_append, List.length_append]
  rfl

theorem axes (w : Word) :
    (along false w).length + (along true w).length = w.length ∧
    neg (along false w) + neg (along true w) = neg w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons c w ih =>
    rcases c with ⟨a,p⟩
    cases a <;> cases p <;> simp [along, neg] at * <;> omega

theorem neg_le (sub : u.Sublist v) : neg u ≤ neg v :=
  (sub.filter _).length_le

def Slice (w : Word) (j : Nat) := w.take (2*j+1)

/-- A ticket identifies a retained script in a block of length 2j+1.
Its last command is c and its j earlier commands share c's axis. -/
def Ticket (w : Word) (j : Nat) (c : Cmd) :=
  ∃ r : Word, r.length = j ∧ (∀ d ∈ r, d.1 = c.1) ∧
    (r ++ [c]).Sublist (Slice w j)

def Good (w : Word) (j : Nat) := ∃ c, Ticket w j c ∧ c.2 = true

theorem majority (len : 2*j+1 ≤ w.length) :
    ∃ a, j < (along a (Slice w j)).length := by
  have eq := (axes (Slice w j)).1
  have count : (Slice w j).length = 2*j+1 := by
    rw [Slice,List.length_take,Nat.min_eq_left len]
  by_cases h : j < (along false (Slice w j)).length
  · exact ⟨false,h⟩
  exact ⟨true,by omega⟩

theorem attempt (len : 2*j+1 ≤ w.length) :
    ∃ a c, Ticket w j c ∧ (along a w)[j]? = some c := by
  obtain ⟨a,more⟩ := majority len
  let b := along a (Slice w j)
  have full : along a w = b ++ along a (w.drop (2*j+1)) := by
    dsimp only [b, Slice, along]
    rw [← List.filter_append, List.take_append_drop]
  let c := b[j]'more
  have hit : b[j]? = some c := List.getElem?_eq_getElem more
  have axis : ∀ d ∈ b, d.1 = a :=
    fun d hd => (beq_iff_eq _ _).mp (List.mem_filter.mp hd).2
  refine ⟨a,c,?_,by rw [full, List.getElem?_append_left more]; exact hit⟩
  refine ⟨b.take j, List.length_take _ _ |>.trans (Nat.min_eq_left (Nat.le_of_lt more)),
    fun d hd => (axis d ((List.take_sublist j b).subset hd)).trans
      (axis c (List.getElem?_mem hit)).symm,?_⟩
  have sub := List.take_sublist (j+1) b
  rw [List.take_succ, hit] at sub
  exact sub.trans (List.filter_sublist _)

/- The first j ranks on each axis can pay for j failed trials. Each failed
trial charges its own fresh rank, even when the majority axis changes. -/

def paid (w : Word) (j : Nat) :=
  neg ((along false w).take j) + neg ((along true w).take j)

theorem paid_le (w : Word) (j : Nat) : paid w j ≤ neg w := by
  have x := neg_le (List.take_sublist j (along false w))
  have y := neg_le (List.take_sublist j (along true w))
  have := (axes w).2
  unfold paid
  omega

theorem next_le (w : Word) (j : Nat) : neg (w.take j) ≤ neg (w.take (j+1)) := by
  rw [List.take_succ, neg_add]
  omega

theorem next_neg (hit : w[j]? = some c) (bad : c.2 = false) :
    neg (w.take (j+1)) = neg (w.take j) + 1 := by
  rw [List.take_succ, hit, neg_add]
  have eq : neg [c] = 1 := by simp [neg,bad]
  exact congrArg (fun x => neg (w.take j) + x) eq

theorem failed (len : 2*j+1 ≤ w.length) (miss : ¬ Good w j) :
    paid w j < paid w (j+1) := by
  obtain ⟨a,c,ticket,hit⟩ := attempt len
  have bad : c.2 = false := by
    cases eq : c.2 with
    | false => rfl
    | true => exact (miss ⟨c,ticket,eq⟩).elim
  have e := next_neg hit bad
  have x := next_le (along false w) j
  have y := next_le (along true w) j
  unfold paid
  cases a <;> omega

theorem charged (len : 2*j ≤ w.length+1) (miss : ∀ i, i < j → ¬ Good w i) :
    j ≤ paid w j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have lo := ih (by omega) (fun i lt => miss i (by omega))
    have hi := failed (by omega) (miss j (by omega))
    omega

theorem earliest (P : Nat → Prop) (n : Nat) (h : ∃ i, i ≤ n ∧ P i) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ i, i < j → ¬ P i := by
  induction n with
  | zero =>
    obtain ⟨i,le,hi⟩ := h
    exact ⟨i,le,hi,fun _ lt => by omega⟩
  | succ n ih =>
    by_cases prev : ∃ i, i ≤ n ∧ P i
    · obtain ⟨i,le,hi,miss⟩ := ih prev
      exact ⟨i,by omega,hi,miss⟩
    obtain ⟨i,le,hi⟩ := h
    exact ⟨i,le,hi,fun j lt hj => prev ⟨j,by omega,hj⟩⟩

/-- The earliest positive ticket spends t omissions but consumes at least t
negative commands in its prefix. This maintains the budget in the suffix. -/
theorem odd_block (len : 2*k+1 ≤ w.length) (budget : neg w ≤ k) :
    ∃ t, t ≤ k ∧ Good w t ∧ t ≤ neg (Slice w t) := by
  have found : ∃ i, i ≤ k ∧ Good w i := by
    by_cases h : ∃ i, i ≤ k ∧ Good w i
    · exact h
    have lo := charged (w := w) (j := k+1) (by omega)
      (fun i lt hi => h ⟨i,by omega,hi⟩)
    have hi := paid_le w (k+1)
    omega
  obtain ⟨t,le,good,prior⟩ := earliest (Good w) k found
  refine ⟨t,le,good, Nat.le_trans (charged ?_ ?_) (paid_le _ _)⟩
  · rw [Slice,List.length_take]; omega
  intro i lt
  have eq : Slice (Slice w t) i = Slice w i := by
    rw [Slice,Slice,List.take_take,Nat.min_eq_left (by omega)]
    rfl
  rintro ⟨c,⟨r,h,axis,sub⟩,pos⟩
  rw [eq] at sub
  exact prior i lt ⟨c,⟨r,h,axis,sub⟩,pos⟩

section Maze

variable {S : Type} {step : S → Cmd → S} {goal : S}

/-- Same-axis turns end at the stop selected by the last one. A negative
command cannot enter the goal from outside. -/
structure Stops (step : S → Cmd → S) (goal : S) : Prop where
  axis : ∀ x d c, d.1 = c.1 → step (step x d) c = step x c
  last : ∀ x c, c.2 = false → step x c = goal → x = goal

def run (step : S → Cmd → S) (x : S) : Word → S
  | [] => x
  | c :: w => run step (step x c) w

def Positive (w : Word) := ∀ c ∈ w, c.2 = true

def Solves (step : S → Cmd → S) (goal : S) (w : Word) :=
  ∀ x, run step x w = goal

def Robust (step : S → Cmd → S) (goal : S) (k : Nat) (w : Word) :=
  ∀ v, v.Sublist w → w.length ≤ v.length + k → Solves step goal v

theorem run_append (step : S → Cmd → S) (x : S) (u v : Word) :
    run step x (u ++ v) = run step (run step x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem same_axis (law : Stops step goal) (x : S)
    (axis : ∀ d ∈ r, d.1 = c.1) : run step x (r ++ [c]) = step x c := by
  induction r generalizing x with
  | nil => rfl
  | cons d r ih =>
    rw [List.cons_append,run, ih _ (fun a ha => axis a (List.mem_cons_of_mem _ ha))]
    exact law.axis _ _ _ (axis d (List.mem_cons_self _ _))

/-- A subsequence after exactly k deletions, followed by a compression
that preserves all wins simultaneously. The last block alone may end with
a negative command, in which case its effect can be dropped. -/
theorem compress (law : Stops step goal) (len : w.length = 2*k+m)
    (pos : 0 < m) (budget : neg w ≤ k) :
    ∃ v u, v.Sublist w ∧ w.length = v.length + k ∧ u.length ≤ m ∧ Positive u ∧
      ∀ x, run step x v = goal → run step x u = goal := by
  induction m generalizing w k with
  | zero => omega
  | succ m ih =>
    by_cases last : m = 0
    · subst m
      obtain ⟨_,c,⟨r,hr,axis,sub⟩,_⟩ := attempt (j := k) (w := w) (by omega)
      have sub' := sub.trans (List.take_sublist _ _)
      have bill : w.length = (r ++ [c]).length + k := by simp [hr]; omega
      cases sign : c.2 with
      | false =>
        refine ⟨r ++ [c],[],sub',bill,by simp,by simp [Positive],?_⟩
        intro x win
        rw [same_axis law x axis] at win
        exact law.last x c sign win
      | true =>
        refine ⟨r ++ [c],[c],sub',bill,by simp,by simp [Positive,sign],?_⟩
        intro x win
        rw [same_axis law x axis] at win
        exact win
    obtain ⟨t,le,⟨c,⟨r,hr,axis,sub⟩,sign⟩,cost⟩ :=
      odd_block (by omega) budget
    let tail := w.drop (2*t+1)
    have cut : Slice w t ++ tail = w := List.take_append_drop _ _
    have rem : tail.length = 2*(k-t)+m := by
      dsimp only [tail]
      rw [List.length_drop]
      omega
    have bal : neg tail ≤ k-t := by
      have eq := neg_add (Slice w t) tail
      rw [cut] at eq
      omega
    obtain ⟨v,u,sv,lv,lu,good,win⟩ := ih rem (by omega) bal
    refine ⟨(r ++ [c]) ++ v,c :: u,?_,?_,?_,?_,?_⟩
    · rw [← cut]
      exact sub.append sv
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [List.length_cons]; omega
    · intro d hd
      rcases List.mem_cons.mp hd with eq | mem
      · rw [eq]; exact sign
      exact good d mem
    intro x hx
    rw [run_append, same_axis law x axis] at hx
    exact win _ hx

/- Each axis has some starting cell below its maximum. The axes may have
different witnesses. Only the positive direction on that axis can clear a
deficit, and clearing both deficits characterizes the goal. -/
structure Corner (step : S → Cmd → S) (goal : S) where
  axis : ∀ x d c, d.1 = c.1 → step (step x d) c = step x c
  below : Bool → S → Prop
  witness : ∀ a, ∃ x, below a x
  persist : ∀ x a c, c ≠ (a,true) → below a x → below a (step x c)
  top : ∀ x, (∀ a, ¬ below a x) ↔ x = goal

theorem stop_law (b : Corner step goal) : Stops step goal := by
  refine ⟨b.axis,?_⟩
  intro x c sign eq
  apply (b.top x).mp
  intro a low
  have ne : c ≠ (a,true) := by
    intro e
    rw [e] at sign
    contradiction
  exact ((b.top _).mpr eq a) (b.persist x a c ne low)

theorem still_below (b : Corner step goal) (miss : (a,true) ∉ w)
    (x : S) (low : b.below a x) : b.below a (run step x w) := by
  induction w generalizing x with
  | nil => exact low
  | cons c w ih =>
    have ne : c ≠ (a,true) := fun e => miss (List.mem_cons.mpr (.inl e.symm))
    exact ih (fun h => miss (List.mem_cons_of_mem _ h)) _ (b.persist x a c ne low)

theorem required (b : Corner step goal) (win : Solves step goal w) (a : Bool) :
    (a,true) ∈ w := by
  by_cases h : (a,true) ∈ w
  · exact h
  obtain ⟨x,low⟩ := b.witness a
  exact (((b.top _).mpr (win x) a) (still_below b h x low)).elim

def visits (a : Bool) (w : Word) := (w.filter fun d => d == (a,true)).length

theorem counted (w : Word) :
    visits false w + visits true w + neg w = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rcases c with ⟨a,p⟩
    cases a <;> cases p <;> simp [visits,neg] at * <;> omega

theorem partition (a : Bool) (w : Word) :
    (w.filter fun d => d != (a,true)).length + visits a w = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases e : c = (a,true) <;> simp [visits,e] at * <;> omega

theorem quota (b : Corner step goal) (h : Robust step goal k w) (a : Bool) :
    k+1 ≤ visits a w := by
  by_cases le : visits a w ≤ k
  · have eq := partition a w
    have win := h _ (List.filter_sublist (p := fun d => d != (a,true)) w) (by omega)
    have impossible := (List.mem_filter.mp (required b win a)).2
    simp at impossible
  omega

/-- A short robust signed solution yields an ordinary positive solution. -/
theorem positive_witness (b : Corner step goal) (h : Robust step goal k w)
    (short : w.length < 3*(k+1)) :
    ∃ u, Positive u ∧ Solves step goal u ∧ u.length + 2*k ≤ w.length := by
  have x := quota b h false
  have y := quota b h true
  have count := counted w
  obtain ⟨v,u,sub,bill,len,pos,win⟩ :=
    compress (stop_law b) (w := w) (k := k) (m := w.length - 2*k)
      (by omega) (by omega) (by omega)
  exact ⟨u,pos,fun x => win x (h v sub (by omega) x), by omega⟩

/-- H can be the shortest positive length, or any valid lower bound on it. -/
theorem corner_lower (b : Corner step goal) (h : Robust step goal k w)
    (floor : ∀ u, Positive u → Solves step goal u → H ≤ u.length) :
    min (3*(k+1)) (H + 2*k) ≤ w.length := by
  by_cases short : w.length < 3*(k+1)
  · obtain ⟨u,pos,win,len⟩ := positive_witness b h short
    have := floor u pos win
    omega
  omega

theorem no_positive (b : Corner step goal) (h : Robust step goal k w)
    (none : ∀ u, Positive u → ¬ Solves step goal u) :
    3*(k+1) ≤ w.length := by
  by_cases short : w.length < 3*(k+1)
  · obtain ⟨u,pos,win,_⟩ := positive_witness b h short
    exact (none u pos win).elim
  omega

/- The positive upper bound needs one additional fact. Positive commands
hold the corner fixed. No monotonicity of the other states is required. -/

def Holds (step : S → Cmd → S) (goal : S) :=
  ∀ a, step goal (a,true) = goal

def alt (a : Bool) : Nat → Word
  | 0 => []
  | n+1 => (a,true) :: alt (!a) n

theorem alt_length (a : Bool) (n : Nat) : (alt a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [alt,List.length_cons,ih]

theorem alt_positive (a : Bool) (n : Nat) : Positive (alt a n) := by
  induction n generalizing a with
  | zero => simp [alt,Positive]
  | succ n ih =>
    intro c hc
    rw [alt] at hc
    rcases List.mem_cons.mp hc with e | mem
    · rw [e]
    exact ih _ _ mem

theorem extra (hold : Holds step goal) (x : S) (ok : run step x (alt a n) = goal) :
    run step x (alt a (n+1)) = goal := by
  induction n generalizing a x with
  | zero =>
    change x = goal at ok
    subst x
    exact hold a
  | succ n ih =>
    rw [alt,run] at ok ⊢
    exact ih _ ok

theorem complement (h : a ≠ c.1) (sign : c.2 = true) : c = (!a,true) := by
  rcases c with ⟨b,p⟩
  cases b <;> cases a <;> simp_all

/-- A known last axis is idempotent. Reading a duplicate from the model
solution costs nothing, and one more alternating step can pad at the goal. -/
theorem normalize_tail (law : Stops step goal) (hold : Holds step goal)
    (a : Bool) (x : S) (fixed : step x (!a,true) = x)
    (pos : Positive w) (win : run step x w = goal) :
    run step x (alt a w.length) = goal := by
  induction w generalizing a x with
  | nil => exact win
  | cons c w ih =>
    have sign := pos c (List.mem_cons_self _ _)
    have rest : Positive w := fun d hd => pos d (List.mem_cons_of_mem _ hd)
    rw [List.length_cons]
    rw [run] at win
    by_cases eq : a = c.1
    · have e : c = (a,true) := Prod.ext eq.symm sign
      subst c
      rw [alt,run]
      apply ih _ _ _ rest win
      rw [Bool.not_not]
      exact law.axis _ _ _ rfl
    rw [complement eq sign, fixed] at win
    exact extra hold x (ih a x fixed rest win)

theorem normalize (law : Stops step goal) (hold : Holds step goal)
    (pos : Positive w) (win : Solves step goal w) :
    ∃ a, Solves step goal (alt a w.length) := by
  cases w with
  | nil => exact ⟨false,win⟩
  | cons c w =>
    have sign := pos c (List.mem_cons_self _ _)
    have rest : Positive w := fun d hd => pos d (List.mem_cons_of_mem _ hd)
    refine ⟨c.1,fun x => ?_⟩
    have e : (c.1,true) = c := Prod.ext rfl sign.symm
    rw [List.length_cons,alt,run,e]
    exact normalize_tail law hold _ _ (by rw [Bool.not_not,e]; exact law.axis _ _ _ rfl)
      rest (win x)

theorem remains (hold : Holds step goal) (pos : Positive w) :
    run step goal w = goal := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have sign := pos c (List.mem_cons_self _ _)
    have e : c = (c.1,true) := Prod.ext rfl sign
    have stay : step goal c = goal := by rw [e]; exact hold _
    rw [run,stay]
    exact ih (fun d hd => pos d (List.mem_cons_of_mem _ hd))

/-- In a positive word, an alternating winning subsequence suffices.
The induction also tracks an initial duplicate of the opposite direction. -/
theorem embedded (law : Stops step goal) (hold : Holds step goal)
    (pos : Positive w) (sub : (alt a n).Sublist w)
    (x : S) (win : run step x (alt a n) = goal)
    (other : run step (step x (!a,true)) (alt a n) = goal) :
    run step x w = goal := by
  induction w generalizing a n x with
  | nil =>
    have := sub.length_le
    rw [alt_length,List.length_nil] at this
    have e : n = 0 := by omega
    rw [e] at win
    exact win
  | cons c w ih =>
    cases n with
    | zero =>
      change x = goal at win
      subst x
      exact remains hold pos
    | succ n =>
      have sign := pos c (List.mem_cons_self _ _)
      have rest : Positive w := fun d hd => pos d (List.mem_cons_of_mem _ hd)
      rw [run]
      by_cases eq : a = c.1
      · have e : c = (a,true) := Prod.ext eq.symm sign
        subst c
        rw [alt] at sub
        rw [alt,run] at win
        apply ih rest (List.cons_sublist_cons.mp sub) _ win
        rw [Bool.not_not, law.axis x _ _ rfl]
        exact win
      have e := complement eq sign
      have tail : (alt a (n+1)).Sublist w := by
        rcases List.sublist_cons_iff.mp sub with yes | ⟨_,h,_⟩
        · exact yes
        rw [alt] at h
        exact (eq (congrArg Prod.fst (List.cons.inj h).1)).elim
      rw [e]
      apply ih rest tail _ other
      rw [law.axis x _ _ rfl]
      exact other

/-- Omitting an alternating symbol can waste at most two positions when
looking for an alternating subsequence with a prescribed first axis. -/
theorem alt_survives (sub : v.Sublist (alt a (n+2*k)))
    (len : n+2*k ≤ v.length+k) : (alt a n).Sublist v := by
  suffices ∀ N n k a v, n+k < N → v.Sublist (alt a (n+2*k)) →
      n+2*k ≤ v.length+k → (alt a n).Sublist v from
    this (n+k+1) n k a v (by omega) sub len
  intro N
  induction N with
  | zero => intro n k a v lt; omega
  | succ N ih =>
    intro n k a v lt sub len
    cases n with
    | zero => exact List.nil_sublist _
    | succ n =>
      rw [show n+1+2*k = (n+2*k)+1 by omega,alt] at sub
      rw [alt]
      rcases List.sublist_cons_iff.mp sub with missed | ⟨r,rfl,kept⟩
      · have short := missed.length_le
        rw [alt_length] at short
        have pos : 0 < k := by omega
        rw [show n+2*k = (n+1+2*(k-1))+1 by omega,alt,Bool.not_not] at missed
        rcases List.sublist_cons_iff.mp missed with both | ⟨r,rfl,hit⟩
        · exact ih (n+1) (k-1) a v (by omega) both (by omega)
        rw [List.length_cons] at len
        exact (ih (n+1) (k-1) a r (by omega) hit (by omega)).cons _
      rw [List.length_cons] at len
      exact (ih n k (!a) r (by omega) kept (by omega)).cons₂ _

theorem alternating_upper (law : Stops step goal) (hold : Holds step goal)
    (win : Solves step goal (alt a n)) (k : Nat) :
    Robust step goal k (alt a (n+2*k)) := by
  intro v sub len x
  rw [alt_length] at len
  have pos : Positive v := fun c hc => alt_positive _ _ _ (sub.subset hc)
  exact embedded law hold pos (alt_survives sub len) x (win _) (win _)

theorem positive_upper (b : Corner step goal) (hold : Holds step goal)
    (pos : Positive w) (win : Solves step goal w) (k : Nat) :
    ∃ u, u.length = w.length + 2*k ∧ Robust step goal k u := by
  obtain ⟨a,altWin⟩ := normalize (stop_law b) hold pos win
  exact ⟨alt a (w.length+2*k),alt_length _ _,alternating_upper (stop_law b) hold altWin k⟩

/-- Once H+2k is no larger than 3(k+1), every shortest positive solution
of length H gives the exact robust optimum over all signed scripts. -/
theorem exact_late (b : Corner step goal) (hold : Holds step goal)
    (pos : Positive w) (win : Solves step goal w)
    (shortest : ∀ u, Positive u → Solves step goal u → w.length ≤ u.length)
    (late : w.length ≤ k+3) :
    ∃ v, v.length = w.length + 2*k ∧ Robust step goal k v ∧
      ∀ u, Robust step goal k u → v.length ≤ u.length := by
  obtain ⟨v,eq,safe⟩ := positive_upper b hold pos win k
  refine ⟨v,eq,safe,fun u h => ?_⟩
  have := corner_lower b h shortest
  omega


/-- A direct three-move specialization of the repetition law in BlindTilt. -/
theorem repeated (law : Stops step goal) (x : S) (c : Cmd) (pos : 0 < n) :
    run step x (List.replicate n c) = step x c := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,run]
    cases n with
    | zero => rfl
    | succ n =>
      rw [ih _ (by omega), law.axis _ _ _ rfl]

theorem triple_upper (law : Stops step goal) (d e f : Cmd)
    (win : Solves step goal [d,e,f]) (k : Nat) :
    ∃ u, u.length = 3*(k+1) ∧ Robust step goal k u := by
  refine ⟨List.replicate (k+1) d ++ List.replicate (k+1) e ++ List.replicate (k+1) f,
    by simp; omega,?_⟩
  intro v sub len x
  obtain ⟨y,z,rfl,hy,hz⟩ := List.sublist_append_iff.mp sub
  obtain ⟨p,q,rfl,hp,hq⟩ := List.sublist_append_iff.mp hy
  obtain ⟨i,li,rfl⟩ := List.sublist_replicate_iff.mp hp
  obtain ⟨j,lj,rfl⟩ := List.sublist_replicate_iff.mp hq
  obtain ⟨n,ln,rfl⟩ := List.sublist_replicate_iff.mp hz
  simp only [List.length_append,List.length_replicate] at len
  rw [run_append,run_append,repeated law _ _ (by omega),
    repeated law _ _ (by omega),repeated law _ _ (by omega)]
  exact win x

/-- When a three-command ordinary reset exists, the bound is exact at
every omission budget. The three commands need not be positive. -/
theorem exact_triple (b : Corner step goal) (hold : Holds step goal)
    (pos : Positive w) (win : Solves step goal w)
    (shortest : ∀ u, Positive u → Solves step goal u → w.length ≤ u.length)
    (d e f : Cmd) (triple : Solves step goal [d,e,f]) (k : Nat) :
    ∃ v, v.length = min (3*(k+1)) (w.length + 2*k) ∧ Robust step goal k v ∧
      ∀ u, Robust step goal k u → v.length ≤ u.length := by
  by_cases late : w.length ≤ k+3
  · rw [Nat.min_eq_right (by omega)]
    exact exact_late b hold pos win shortest late
  obtain ⟨v,len,safe⟩ := triple_upper (stop_law b) d e f triple k
  refine ⟨v,by omega,safe,fun u h => ?_⟩
  have := corner_lower b h shortest
  omega

theorem exact_without_positive (b : Corner step goal)
    (none : ∀ u, Positive u → ¬ Solves step goal u)
    (d e f : Cmd) (triple : Solves step goal [d,e,f]) (k : Nat) :
    ∃ v, v.length = 3*(k+1) ∧ Robust step goal k v ∧
      ∀ u, Robust step goal k u → v.length ≤ u.length := by
  obtain ⟨v,len,safe⟩ := triple_upper (stop_law b) d e f triple k
  exact ⟨v,len,safe,fun _ h => Nat.le_trans (Nat.le_of_eq len) (no_positive b h none)⟩

end Maze
end CornerBlock
