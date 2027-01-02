-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `HiddenDefs.lean`.

When can a puzzle be solved blind?

A puzzle has finitely many states. Its layout is known, but not its state, and nothing is seen or
felt. The player writes down one list of pushes. A blocked push does nothing. The list has to end at
the goal from every state. Passing through the goal is not enough.

What is proved:

* `blind_iff_bump`. The exact criterion for reversible puzzles. Call it a bump when a push leads
  from `p` to `q` and is blocked at `q`. A reversible puzzle can be solved blind exactly when the
  goal can be reached from everywhere and every two different states can be steered by one list of
  pushes to the two sides of a bump.
* `gather`. With `N` states at most `N (N * N + N)` pushes are then enough. Shorter bounds are
  published, see below.
* `single_stops`. Suppose each state can be reached from each, every push has an exact reverse, and
  every push has at most one bump. Then the puzzle can be solved blind exactly when it hides no
  wheel. A wheel is a picture of the state on which every push is a turn: never blocked, and
  different values stay different. By `single_stops_meet` the same picture decides which states can
  be brought together when only some starts are possible.
* `equal_shares`. Suppose each state can be reached from each and every push has an exact reverse.
  Let `k` be the largest number of states that one list can bring together. Then some list brings
  all states together in groups of exactly `k`, and `k` divides the number of states.
* `prime_states`. So if the number of states is a prime number, one bump anywhere is enough. Every
  such puzzle can be solved blind for every goal. Here a push may have any number of stops.
* `knob_one_stop` and `knob_two_stops`. A slider and a knob have four states together. With stops at
  one position of the knob five pushes set both blind. With stops at both positions no list does
  it, although no wheel is hidden. So `single_stops` needs its condition, and a second stop can
  spoil a good puzzle.

How the proofs work. Two states of a reversible puzzle become equal by one push only across a bump
(`first_contact`). Bring the states to the goal one after the other (`gather`). For
`single_stops`, take a list with the smallest number of ends, such that one of the ends lies at the
bump. A push into the stop and back shifts this end to the other side of the bump and leaves all other
ends alone. Any later list with the smallest number of ends fills the same places from both sets. So
it must bring the two sides of the bump together (`bump_stable`). For `equal_shares`, a push and
its reverse together lead to every set of states exactly twice as often as it has members
(`balance`).

What was known. That pairs are enough is the classical test for synchronizing automata of Cerny.
The idea of two smallest images that differ in one place is from the theory of road colorings (Trahtman).
Equal groups are due to Friedman, On the road coloring problem, 1990, and Kari, Synchronizing finite
automata on Eulerian digraphs, 2003, for automata in which as many arrows enter a state as leave it.
By `balance` a puzzle with exact reverses is of this kind. So Kari's bound holds: (N-1)(N-2)+1
pushes bring all states together. It is not proved here.

What is not covered: the length of the shortest list, one-way moves, solid parts, and puzzles in
which only some starts are possible, apart from `single_stops_meet`.
-/

namespace BlindLists
open HiddenPlay

variable {S M O : Type}

/-! ### Counting in lists -/

/-- A list without repetitions whose members all lie in another list is not longer. -/
theorem short_of_nodup {T : Type} : ∀ (l k : List T), l.Nodup → (∀ x, x ∈ l → x ∈ k) →
    l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, k, h, sub => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    obtain ⟨u, v, e⟩ := List.append_of_mem (sub a (List.mem_cons_self _ _))
    have ih := short_of_nodup l (u ++ v) h2 fun x hx => by
      have hk := sub x (List.mem_cons_of_mem _ hx)
      rw [e] at hk
      rcases List.mem_append.1 hk with c | c
      · exact List.mem_append.2 (Or.inl c)
      · rcases List.mem_cons.1 c with c | c
        · exact absurd (c ▸ hx) h1
        · exact List.mem_append.2 (Or.inr c)
    rw [e]
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

theorem nodup_map {T U : Type} (f : T → U) : ∀ l : List T, l.Nodup →
    (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, inj => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_map f l h2 fun x y hx hy =>
      inj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h1 (inj b a (List.mem_cons_of_mem _ hb) (List.mem_cons_self _ _) e ▸ hb)

open Classical in
/-- How many members of the list have the property. -/
noncomputable def count {T : Type} (l : List T) (K : T → Prop) : Nat :=
  (l.filter fun x => decide (K x)).length

section Count
variable {T : Type}

open Classical in
theorem count_mono {l : List T} (h : l.Nodup) {K L : T → Prop} (f : T → T)
    (into : ∀ x, x ∈ l → K x → f x ∈ l ∧ L (f x))
    (inj : ∀ x y, K x → K y → f x = f y → x = y) : count l K ≤ count l L := by
  unfold count
  rw [← List.length_map (l.filter fun x => decide (K x)) f]
  have mem : ∀ x, x ∈ l.filter (fun x => decide (K x)) ↔ x ∈ l ∧ K x := fun x => by
    rw [List.mem_filter, decide_eq_true_iff]
  refine short_of_nodup _ _ (nodup_map f _ (List.Pairwise.filter _ h) fun x y hx hy =>
    inj x y ((mem x).1 hx).2 ((mem y).1 hy).2) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := List.mem_map.1 hy
  have hx := (mem x).1 hx
  have := into x hx.1 hx.2
  rw [← e, List.mem_filter, decide_eq_true_iff]
  exact this

theorem count_le {l : List T} {K L : T → Prop} (h : ∀ x, K x → L x) : count l K ≤ count l L := by
  unfold count
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    by_cases k : K a
    · simp [List.filter_cons, k, h a k]; exact ih
    · by_cases j : L a
      · simp [List.filter_cons, k, j]; exact Nat.le_succ_of_le ih
      · simp [List.filter_cons, k, j]; exact ih

theorem count_lt {l : List T} {K L : T → Prop} (h : ∀ x, K x → L x) {p : T} (hp : p ∈ l)
    (k : ¬ K p) (j : L p) : count l K < count l L := by
  induction l with
  | nil => exact absurd hp (List.not_mem_nil _)
  | cons a l ih =>
    rcases List.mem_cons.1 hp with e | hp
    · subst e
      have := count_le (l := l) h
      unfold count at this ⊢
      simp [List.filter_cons, k, j]; omega
    · have := ih hp
      unfold count at this ⊢
      by_cases k : K a
      · simp [List.filter_cons, k, h a k]; exact this
      · by_cases j : L a
        · simp [List.filter_cons, k, j]; omega
        · simp [List.filter_cons, k, j]; exact this

theorem count_split (l : List T) (K L : T → Prop) :
    count l K = count l (fun x => K x ∧ L x) + count l (fun x => K x ∧ ¬ L x) := by
  unfold count
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only at ih
    by_cases k : K a <;> by_cases j : L a <;> simp [List.filter_cons, k, j] <;> omega

theorem count_length (l : List T) (K : T → Prop) : count l K ≤ l.length := by
  unfold count; exact List.length_filter_le _ _

theorem count_all {l : List T} {K : T → Prop} (h : count l K = l.length) :
    ∀ x, x ∈ l → K x := by
  intro x hx
  apply Classical.byContradiction
  intro k
  have := count_lt (l := l) (K := K) (L := fun _ => True) (fun _ _ => trivial) hx k trivial
  have := count_length l (fun _ => True)
  omega

theorem count_pos {l : List T} {K : T → Prop} (h : 0 < count l K) : ∃ x, x ∈ l ∧ K x := by
  unfold count at h
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos h
  rw [List.mem_filter, decide_eq_true_iff] at hx
  exact ⟨x, hx⟩

theorem count_pos_of {l : List T} {K : T → Prop} {x : T} (hx : x ∈ l) (k : K x) : 0 < count l K := by
  have := count_lt (l := l) (K := fun _ => False) (L := K) (fun _ h => h.elim) hx id k
  omega

open Classical in
/-- If every value of a picture is taken equally often, this number divides the length. -/
theorem equal_classes {U : Type} (f : T → U) {k : Nat} : ∀ (n : Nat) (l : List T), l.length ≤ n →
    (∀ x, x ∈ l → count l (fun y => f y = f x) = k) → k ∣ l.length
  | _, [], _, _ => Nat.dvd_zero _
  | 0, a :: l, hn, _ => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, a :: l, hn, h => by
    have ha := h a (List.mem_cons_self _ _)
    let rest := (a :: l).filter fun y => decide (¬ f y = f a)
    have len : (a :: l).length = k + rest.length := by
      have h1 := count_split (a :: l) (fun _ => True) (fun y => f y = f a)
      have h2 : count (a :: l) (fun _ => True) = (a :: l).length := by
        unfold count
        apply congrArg List.length
        apply List.filter_eq_self.2
        intro x _
        simp
      simp only [true_and] at h1
      rw [← h2, h1, ha]
      unfold count
      congr
      funext y
      exact decide_eq_decide.2 Iff.rfl
    have small : rest.length ≤ n := by
      have : 0 < k := by rw [← ha]; exact count_pos_of (List.mem_cons_self _ _) rfl
      omega
    have ih := equal_classes f (k := k) n rest small fun x hx => by
      obtain ⟨hx, no⟩ := List.mem_filter.1 hx
      have no := of_decide_eq_true no
      rw [← h x hx]
      unfold count
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro y _
      by_cases e : f y = f x
      · simp [e, no]
      · simp [e]
    rw [len]
    exact Nat.dvd_add (Nat.dvd_refl _) ih

end Count

/-! ### Runs -/

theorem run_append (B : Hidden S M O) : ∀ (u v : List M) (s : S),
    B.run (u ++ v) s = B.run v (B.run u s)
  | [], _, _ => rfl
  | m :: u, v, s => run_append B u v (B.step m s)

theorem step_free {B : Hidden S M O} {m : M} {s t : S} (h : B.go m s = some t) :
    B.step m s = t := by unfold Hidden.step; rw [h]; rfl

theorem step_blocked {B : Hidden S M O} {m : M} {s : S} (h : B.go m s = none) :
    B.step m s = s := by unfold Hidden.step; rw [h]; rfl

/-- `go m p` is `q`, and the same push is blocked at `q`. One push brings the two together. -/
def Bump (B : Hidden S M O) (p q : S) : Prop := ∃ m, B.go m p = some q ∧ B.go m q = none

/-- Two states can be brought together by one list of pushes. -/
def Meet (B : Hidden S M O) (s t : S) : Prop := ∃ w, B.run w s = B.run w t

/-- One fixed list ends at `goal` from every state. -/
def Blind (B : Hidden S M O) (goal : S) : Prop := ∃ w, ∀ s, B.run w s = goal

theorem bump_meets {B : Hidden S M O} {p q : S} (h : Bump B p q) :
    ∃ m, B.step m p = B.step m q := by
  obtain ⟨m, a, b⟩ := h
  exact ⟨m, by rw [step_free a, step_blocked b]⟩

/-- In a reversible puzzle two different states become equal by one push only if it leads from one
to the other and is blocked there. -/
theorem first_contact {B : Hidden S M O} (rev : B.Reversible) {m : M} {p q : S} (ne : p ≠ q)
    (h : B.step m p = B.step m q) :
    (B.go m p = some q ∧ B.go m q = none) ∨ (B.go m q = some p ∧ B.go m p = none) := by
  obtain ⟨back, hb⟩ := rev
  cases hp : B.go m p with
  | none =>
    cases hq : B.go m q with
    | none => rw [step_blocked hp, step_blocked hq] at h; exact absurd h ne
    | some b => rw [step_blocked hp, step_free hq] at h; subst h; exact Or.inr ⟨rfl, rfl⟩
  | some a =>
    cases hq : B.go m q with
    | none => rw [step_free hp, step_blocked hq] at h; subst h; exact Or.inl ⟨rfl, rfl⟩
    | some b =>
      rw [step_free hp, step_free hq] at h
      subst h
      have h1 := hb m p a hp
      have h2 := hb m q a hq
      rw [h1] at h2
      exact absurd (Option.some.inj h2) ne

/-- Two different states of a reversible puzzle can be brought together exactly when they can be
steered to a bump. -/
theorem meet_iff_bump {B : Hidden S M O} (rev : B.Reversible) {s t : S} (ne : s ≠ t) :
    Meet B s t ↔ ∃ w, Bump B (B.run w s) (B.run w t) ∨ Bump B (B.run w t) (B.run w s) := by
  constructor
  · rintro ⟨w, h⟩
    induction w generalizing s t with
    | nil => exact absurd h ne
    | cons m w ih =>
      by_cases e : B.step m s = B.step m t
      · exact ⟨[], (first_contact rev ne e).imp (fun h => ⟨m, h⟩) fun h => ⟨m, h⟩⟩
      · obtain ⟨u, hu⟩ := ih e h
        exact ⟨m :: u, hu⟩
  · rintro ⟨w, h⟩
    rcases h with h | h
    · obtain ⟨m, e⟩ := bump_meets h
      exact ⟨w ++ [m], by rw [run_append, run_append]; exact e⟩
    · obtain ⟨m, e⟩ := bump_meets h
      exact ⟨w ++ [m], by rw [run_append, run_append]; exact e.symm⟩

/-! ### Short lists -/

/-- All points on the way of a run. -/
def trail {T : Type} (act : M → T → T) : List M → T → List T
  | [], x => [x]
  | m :: w, x => x :: trail act w (act m x)

/-- The end of a run. -/
def walk {T : Type} (act : M → T → T) : List M → T → T
  | [], x => x
  | m :: w, x => walk act w (act m x)

theorem trail_length {T : Type} (act : M → T → T) : ∀ (w : List M) (x : T),
    (trail act w x).length = w.length + 1
  | [], _ => rfl
  | _ :: w, _ => congrArg (· + 1) (trail_length act w _)

/-- From every point of the trail the rest of the run leads to the end. -/
theorem trail_cut {T : Type} (act : M → T → T) : ∀ (w : List M) (x y : T), y ∈ trail act w x →
    ∃ v, v.length ≤ w.length ∧ walk act v y = walk act w x
  | [], x, y, h => ⟨[], Nat.le_refl _, by
      rcases List.mem_cons.1 h with e | h
      · rw [e]
      · exact absurd h (List.not_mem_nil _)⟩
  | m :: w, x, y, h => by
    rcases List.mem_cons.1 h with e | h
    · exact ⟨m :: w, Nat.le_refl _, by rw [e]⟩
    · obtain ⟨v, h1, h2⟩ := trail_cut act w _ y h
      exact ⟨v, Nat.le_succ_of_le h1, h2⟩

/-- A run can be shortened until it repeats no point. -/
theorem no_repeat {T : Type} (act : M → T → T) : ∀ (n : Nat) (w : List M) (x : T), w.length ≤ n →
    ∃ v, walk act v x = walk act w x ∧ (trail act v x).Nodup
  | _, [], x, _ => ⟨[], rfl, List.nodup_cons.2 ⟨List.not_mem_nil _, List.nodup_nil⟩⟩
  | 0, _ :: _, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m :: w, x, h => by
    have hw : w.length ≤ n := Nat.le_of_succ_le_succ h
    by_cases r : x ∈ trail act w (act m x)
    · obtain ⟨v, h1, h2⟩ := trail_cut act w _ x r
      obtain ⟨v', e, nd⟩ := no_repeat act n v x (Nat.le_trans h1 hw)
      exact ⟨v', e.trans h2, nd⟩
    · obtain ⟨v, e, nd⟩ := no_repeat act n w (act m x) hw
      by_cases r : x ∈ trail act v (act m x)
      · -- start again at the later visit
        obtain ⟨v1, h1, h2⟩ := trail_suffix act v _ x r nd
        exact ⟨v1, h1.trans e, h2⟩
      · exact ⟨m :: v, e, List.nodup_cons.2 ⟨r, nd⟩⟩
where
  trail_suffix {T : Type} (act : M → T → T) : ∀ (w : List M) (x y : T), y ∈ trail act w x →
      (trail act w x).Nodup → ∃ v, walk act v y = walk act w x ∧ (trail act v y).Nodup
    | [], x, y, h, _ => ⟨[], by
        rcases List.mem_cons.1 h with e | h
        · rw [e]
        · exact absurd h (List.not_mem_nil _),
        List.nodup_cons.2 ⟨List.not_mem_nil _, List.nodup_nil⟩⟩
    | m :: w, x, y, h, nd => by
      rcases List.mem_cons.1 h with e | h
      · exact ⟨m :: w, by rw [e], by rw [e]; exact nd⟩
      · exact trail_suffix act w _ y h (List.nodup_cons.1 nd).2

/-- In a set of `all.length` points fewer than that many pushes are enough. -/
theorem short_walk {T : Type} (act : M → T → T) (all : List T) (full : ∀ x, x ∈ all)
    (w : List M) (x : T) : ∃ v, v.length < all.length ∧ walk act v x = walk act w x := by
  obtain ⟨v, e, nd⟩ := no_repeat act w.length w x (Nat.le_refl _)
  refine ⟨v, ?_, e⟩
  have := short_of_nodup _ all nd fun y _ => full y
  rw [trail_length] at this
  exact this

theorem walk_step (B : Hidden S M O) : ∀ (w : List M) (s : S), walk B.step w s = B.run w s
  | [], _ => rfl
  | m :: w, s => walk_step B w (B.step m s)

theorem walk_pair (B : Hidden S M O) : ∀ (w : List M) (s t : S),
    walk (fun m (x : S × S) => (B.step m x.1, B.step m x.2)) w (s, t) = (B.run w s, B.run w t)
  | [], _, _ => rfl
  | m :: w, s, t => walk_pair B w (B.step m s) (B.step m t)

theorem short_run (B : Hidden S M O) (all : List S) (full : ∀ s, s ∈ all) (w : List M) (s : S) :
    ∃ v, v.length < all.length ∧ B.run v s = B.run w s := by
  obtain ⟨v, h, e⟩ := short_walk B.step all full w s
  exact ⟨v, h, by rw [← walk_step, ← walk_step]; exact e⟩

theorem short_meet (B : Hidden S M O) (all : List S) (full : ∀ s, s ∈ all) {s t : S}
    (h : Meet B s t) : ∃ v, v.length < all.length * all.length ∧ B.run v s = B.run v t := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, h, e⟩ := short_walk (fun m (x : S × S) => (B.step m x.1, B.step m x.2))
    (all.bind fun a => all.map fun b => (a, b))
    (fun x => List.mem_bind.2 ⟨x.1, full _, List.mem_map.2 ⟨x.2, full _, rfl⟩⟩) w (s, t)
  rw [walk_pair, walk_pair] at e
  have len : ∀ l : List S, (l.bind fun a => all.map fun b => (a, b)).length =
      l.length * all.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.bind_cons, List.length_append, ih, List.length_map,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [len] at h
  refine ⟨v, h, ?_⟩
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact e1.trans (hw.trans e2.symm)

/-- **Pairs are enough.** If every two states can be brought together and the goal can be reached
from everywhere, then one list ends at the goal from all `N` states, and it has at most
`N (N * N + N)` pushes. No push has to be reversible here. -/
theorem gather (B : Hidden S M O) (all : List S) (full : ∀ s, s ∈ all) {goal : S}
    (near : ∀ s, ∃ w, B.run w s = goal) (pairs : ∀ s t, Meet B s t) :
    ∃ w : List M, w.length ≤ all.length * (all.length * all.length + all.length) ∧
      ∀ s, B.run w s = goal := by
  have main : ∀ ss : List S, ∃ w : List M,
      w.length ≤ ss.length * (all.length * all.length + all.length) ∧
      ∀ s, s ∈ ss → B.run w s = goal := by
    intro ss
    induction ss with
    | nil => exact ⟨[], Nat.zero_le _, fun _ h => absurd h (List.not_mem_nil _)⟩
    | cons a ss ih =>
      obtain ⟨w, hw, e⟩ := ih
      obtain ⟨v, hv, ev⟩ := short_meet B all full (pairs (B.run w a) goal)
      obtain ⟨u0, e0⟩ := near (B.run v goal)
      obtain ⟨u, hu, eu⟩ := short_run B all full u0 (B.run v goal)
      refine ⟨w ++ (v ++ u), ?_, fun s hs => ?_⟩
      · rw [List.length_append, List.length_append, List.length_cons, Nat.succ_mul]
        omega
      · rw [run_append, run_append]
        rcases List.mem_cons.1 hs with c | hs
        · rw [c, ev, eu, e0]
        · rw [e s hs, eu, e0]
  obtain ⟨w, h, e⟩ := main all
  exact ⟨w, h, fun s => e s (full s)⟩

/-- **The exact criterion.** A reversible puzzle with finitely many states can be solved blind
exactly when the goal can be reached from everywhere and every two different states can be steered
to neighbours `p` and `q` such that some push leads from `p` to `q` and is blocked at `q`. -/
theorem blind_iff_bump (B : Hidden S M O) (rev : B.Reversible) (all : List S)
    (full : ∀ s, s ∈ all) (goal : S) :
    Blind B goal ↔ (∀ s, ∃ w, B.run w s = goal) ∧ ∀ s t, s ≠ t →
      ∃ w, Bump B (B.run w s) (B.run w t) ∨ Bump B (B.run w t) (B.run w s) := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨fun s => ⟨w, h s⟩, fun s t ne => (meet_iff_bump rev ne).1 ⟨w, by rw [h, h]⟩⟩
  · rintro ⟨near, h⟩
    obtain ⟨w, _, e⟩ := gather B all full near fun s t => by
      by_cases ne : s = t
      · exact ⟨[], ne⟩
      · exact (meet_iff_bump rev ne).2 (h s t ne)
    exact ⟨w, e⟩

/-! ### Hidden wheels and one stop -/

/-- A picture of the puzzle on which every push is a turn: it is never blocked and takes different
values to different values. -/
def Wheel {Y : Type} (B : Hidden S M O) (h : S → Y) : Prop :=
  ∀ m, ∃ turn : Y → Y, (∀ x y, turn x = turn y → x = y) ∧ ∀ s, h (B.step m s) = turn (h s)

/-- A wheel tells states apart for ever. -/
theorem wheel_keeps {Y : Type} {B : Hidden S M O} {h : S → Y} (W : Wheel B h) :
    ∀ (w : List M) {s t : S}, B.run w s = B.run w t → h s = h t
  | [], _, _, e => congrArg h e
  | m :: w, s, t, e => by
    obtain ⟨turn, inj, c⟩ := W m
    have := wheel_keeps W w e
    rw [c, c] at this
    exact inj _ _ this

/-- Every push has an exact reverse. The reverse works just where it takes the push back. -/
def Exact (B : Hidden S M O) : Prop :=
  ∃ back : M → M, ∀ m s t, B.go m s = some t ↔ B.go (back m) t = some s

theorem Exact.reversible {B : Hidden S M O} (h : Exact B) : B.Reversible := by
  obtain ⟨back, h⟩ := h
  exact ⟨back, fun m s t => (h m s t).1⟩

/-- Every push has at most one bump: at most one state where it is stopped after it has worked. -/
def SingleStops (B : Hidden S M O) : Prop := ∀ m p q p' q', B.go m p = some q → B.go m q = none →
  B.go m p' = some q' → B.go m q' = none → q = q'

/-- Two states that can still be brought together after any pushes. -/
def Stable (B : Hidden S M O) (s t : S) : Prop := ∀ u, Meet B (B.run u s) (B.run u t)

theorem stable_step {B : Hidden S M O} {s t : S} (h : Stable B s t) (m : M) :
    Stable B (B.step m s) (B.step m t) := fun u => h (m :: u)

theorem stable_run {B : Hidden S M O} {s t : S} (h : Stable B s t) (u : List M) :
    Stable B (B.run u s) (B.run u t) := fun v => by rw [← run_append, ← run_append]; exact h _

theorem stable_trans {B : Hidden S M O} {s t r : S} (h : Stable B s t) (k : Stable B t r) :
    Stable B s r := fun u => by
  obtain ⟨v, e⟩ := h u
  obtain ⟨x, f⟩ := k (u ++ v)
  rw [run_append, run_append] at f
  exact ⟨v ++ x, by rw [run_append, run_append, e, f]⟩

theorem stable_symm {B : Hidden S M O} {s t : S} (h : Stable B s t) : Stable B t s := fun u => by
  obtain ⟨v, e⟩ := h u
  exact ⟨v, e.symm⟩

theorem stable_refl (B : Hidden S M O) (s : S) : Stable B s s := fun _ => ⟨[], rfl⟩

open Classical in
/-- Every puzzle has a list whose set of end states is smallest: it has a list `R` of starts with
pairwise different ends that no later push can bring together and that represent all ends. -/
theorem smallest_image (B : Hidden S M O) (all : List S) (full : ∀ s, s ∈ all) :
    ∃ (v : List M) (R : List S), (R.map (B.run v)).Nodup ∧ (∀ s, ∃ r, r ∈ R ∧ B.run v s = B.run v r) ∧
      ∀ (x : List M) (Q : List S), (∀ s, ∃ r, r ∈ Q ∧ B.run x s = B.run x r) → R.length ≤ Q.length := by
  have reps : ∀ (v : List M) (l : List S), ∃ R : List S, (R.map (B.run v)).Nodup ∧
      (∀ s, s ∈ l → ∃ r, r ∈ R ∧ B.run v s = B.run v r) := by
    intro v l
    induction l with
    | nil => exact ⟨[], List.nodup_nil, fun _ h => absurd h (List.not_mem_nil _)⟩
    | cons a l ih =>
      obtain ⟨R, nd, h⟩ := ih
      by_cases c : ∃ r, r ∈ R ∧ B.run v a = B.run v r
      · refine ⟨R, nd, fun s hs => ?_⟩
        rcases List.mem_cons.1 hs with e | hs
        · rw [e]; exact c
        · exact h s hs
      · refine ⟨a :: R, List.nodup_cons.2 ⟨fun m => ?_, nd⟩, fun s hs => ?_⟩
        · obtain ⟨r, hr, e⟩ := List.mem_map.1 m
          exact c ⟨r, hr, e.symm⟩
        · rcases List.mem_cons.1 hs with e | hs
          · exact ⟨a, List.mem_cons_self _ _, by rw [e]⟩
          · obtain ⟨r, hr, e⟩ := h s hs
            exact ⟨r, List.mem_cons_of_mem _ hr, e⟩
  -- take the least length
  have least : ∀ (n : Nat) (x : List M) (Q : List S), Q.length ≤ n →
      (∀ s, ∃ r, r ∈ Q ∧ B.run x s = B.run x r) →
      ∃ (v : List M) (R : List S), (∀ s, ∃ r, r ∈ R ∧ B.run v s = B.run v r) ∧
        ∀ (x : List M) (Q : List S), (∀ s, ∃ r, r ∈ Q ∧ B.run x s = B.run x r) →
          R.length ≤ Q.length := by
    intro n
    induction n with
    | zero => exact fun x Q h c => ⟨x, Q, c, fun _ _ _ => by omega⟩
    | succ n ih =>
      intro x Q h c
      by_cases e : ∃ (y : List M) (P : List S), P.length ≤ n ∧ ∀ s, ∃ r, r ∈ P ∧ B.run y s = B.run y r
      · obtain ⟨y, P, h1, h2⟩ := e
        exact ih y P h1 h2
      · refine ⟨x, Q, c, fun y P h2 => ?_⟩
        have : ¬ P.length ≤ n := fun h1 => e ⟨y, P, h1, h2⟩
        omega
  obtain ⟨v, R0, c0, least⟩ := least all.length [] all (Nat.le_refl _) fun s => ⟨s, full s, rfl⟩
  obtain ⟨R, nd, c⟩ := reps v R0
  have cov : ∀ s, ∃ r, r ∈ R ∧ B.run v s = B.run v r := fun s => by
    obtain ⟨r, hr, e⟩ := c0 s
    obtain ⟨r', hr', e'⟩ := c r hr
    exact ⟨r', hr', e.trans e'⟩
  refine ⟨v, R, nd, cov, fun x Q h => ?_⟩
  exact Nat.le_trans (by
    have h1 := short_of_nodup (R.map (B.run v)) (R0.map (B.run v)) nd fun y hy => by
      obtain ⟨r, _, e⟩ := List.mem_map.1 hy
      obtain ⟨r0, h0, e0⟩ := c0 r
      exact List.mem_map.2 ⟨r0, h0, by rw [← e, e0]⟩
    rw [List.length_map, List.length_map] at h1
    exact h1) (least x Q h)

theorem onto_of_length {T : Type} {l k : List T} (nd : l.Nodup) (sub : ∀ x, x ∈ l → x ∈ k)
    (len : k.length ≤ l.length) {x : T} (hx : x ∈ k) : x ∈ l := by
  apply Classical.byContradiction
  intro no
  have := short_of_nodup (x :: l) k (List.nodup_cons.2 ⟨no, nd⟩) fun y hy => by
    rcases List.mem_cons.1 hy with e | hy
    · rw [e]; exact hx
    · exact sub y hy
  rw [List.length_cons] at this
  omega

theorem nodup_of_map {T U : Type} (f : T → U) : ∀ l : List T, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    exact List.nodup_cons.2 ⟨fun m => h1 (List.mem_map.2 ⟨a, m, rfl⟩), nodup_of_map f l h2⟩

/-- **The bump of a single stop stays curable.** If every push has at most one bump, and a push
leads from `p` to `q` and is blocked at `q`, then `p` and `q` can be brought together after any
pushes whatsoever. -/
theorem bump_stable {B : Hidden S M O} (ex : Exact B) (all : List S) (full : ∀ s, s ∈ all)
    (conn : ∀ s t, ∃ w, B.run w s = t)
    (single : SingleStops B) {p q : S} (h : Bump B p q) :
    Stable B p q := by
  obtain ⟨m, hp, hq⟩ := h
  obtain ⟨back, ex⟩ := ex
  have hb := fun m s t => (ex m s t).1
  obtain ⟨v, R, nd, cov, least⟩ := smallest_image B all full
  have ndR := nodup_of_map _ R nd
  -- No list of the form v, y, v brings two members of R together.
  have keep : ∀ (y : List M) (a b : S), a ∈ R → b ∈ R →
      B.run (v ++ y) a = B.run (v ++ y) b → a = b := by
    intro y a b ha hb e
    apply Classical.byContradiction
    intro ne
    obtain ⟨l, r, hR⟩ := List.append_of_mem hb
    have := least (v ++ y) (l ++ r) fun s => by
      obtain ⟨c, hc, ec⟩ := cov s
      have ec' : B.run (v ++ y) s = B.run (v ++ y) c := by rw [run_append, run_append, ec]
      have other : ∀ c, c ∈ R → c ≠ b → c ∈ l ++ r := fun c hc nb => by
        rw [hR] at hc
        rcases List.mem_append.1 hc with h | h
        · exact List.mem_append.2 (Or.inl h)
        · rcases List.mem_cons.1 h with h | h
          · exact absurd h nb
          · exact List.mem_append.2 (Or.inr h)
      by_cases cb : c = b
      · exact ⟨a, other a ha ne, by rw [ec', cb, e]⟩
      · exact ⟨c, other c hc cb, ec'⟩
    rw [hR, List.length_append, List.length_append, List.length_cons] at this
    omega
  intro u
  refine ⟨v, ?_⟩
  obtain ⟨r0, h0, _⟩ := cov q
  obtain ⟨c, hc⟩ := conn (B.run v r0) q
  let alpha : S → S := B.run (v ++ (c ++ (u ++ v)))
  let beta : S → S := B.run (v ++ (c ++ (m :: back m :: (u ++ v))))
  have a0 : alpha r0 = B.run v (B.run u q) := by
    show B.run _ _ = _
    rw [run_append, run_append, hc, run_append]
  have b0 : beta r0 = B.run v (B.run u p) := by
    show B.run _ _ = _
    rw [run_append, run_append, hc]
    show B.run (u ++ v) (B.step (back m) (B.step m q)) = _
    rw [step_blocked hq, step_free (hb m p q hp), run_append]
  have same : ∀ r, r ∈ R → r ≠ r0 → beta r = alpha r := by
    intro r hr ne
    show B.run _ _ = B.run _ _
    rw [run_append, run_append, run_append B v, run_append B c]
    show B.run (u ++ v) (B.step (back m) (B.step m (B.run c (B.run v r)))) = _
    cases g : B.go m (B.run c (B.run v r)) with
    | none =>
      cases k : B.go (back m) (B.run c (B.run v r)) with
      | none => rw [step_blocked g, step_blocked k]
      | some t =>
        have e := single m _ _ _ _ ((ex m _ _).2 k) g hp hq
        exact absurd (keep c r r0 hr h0 (by rw [run_append, run_append, e, hc])) ne
    | some t => rw [step_free g, step_free (hb m _ t g)]
  have onto : ∀ x, x ∈ R.map (B.run v) → x ∈ R.map beta := by
    intro x hx
    refine onto_of_length (nodup_map beta R ndR fun a b ha hb' e => keep _ a b ha hb' e) ?_
      (by rw [List.length_map, List.length_map]; exact Nat.le_refl _) hx
    intro y hy
    obtain ⟨r, _, e⟩ := List.mem_map.1 hy
    have e' : B.run v (B.run (c ++ (m :: back m :: u)) (B.run v r)) = y := by
      rw [← e]
      show _ = B.run _ _
      rw [run_append B v, run_append B c, run_append B c]
      show _ = B.run (u ++ v) _
      rw [run_append B u]
      rfl
    obtain ⟨r', h', e2⟩ := cov (B.run (c ++ (m :: back m :: u)) (B.run v r))
    exact List.mem_map.2 ⟨r', h', by rw [← e2, e']⟩
  have mem : alpha r0 ∈ R.map (B.run v) := by
    obtain ⟨r', h', e2⟩ := cov (B.run u q)
    exact List.mem_map.2 ⟨r', h', by rw [a0, e2]⟩
  obtain ⟨r1, h1, e1⟩ := List.mem_map.1 (onto _ mem)
  by_cases ne : r1 = r0
  · rw [← a0, ← b0, ← ne, e1, ne]
  · rw [same r1 h1 ne] at e1
    exact absurd (keep _ r1 r0 h1 h0 e1) ne

/-- With single stops a push never makes two curable states out of two incurable ones. -/
theorem stable_back {B : Hidden S M O} (ex : Exact B) (all : List S) (full : ∀ s, s ∈ all)
    (conn : ∀ s t, ∃ w, B.run w s = t) (single : SingleStops B) (m : M) {p q : S}
    (h : Stable B (B.step m p) (B.step m q)) : Stable B p q := by
  have bump := fun {p q : S} => bump_stable (p := p) (q := q) ex all full conn single
  obtain ⟨back, ex⟩ := ex
  have free : ∀ {p q a b : S}, B.go m p = some a → B.go m q = some b →
      Stable B (B.step m p) (B.step m q) → Stable B p q := by
    intro p q a b hp hq h
    have := stable_step h (back m)
    rw [step_free hp, step_free hq, step_free ((ex m p a).1 hp), step_free ((ex m q b).1 hq)] at this
    exact this
  have one : ∀ {p q a : S}, B.go m p = some a → B.go m q = none →
      Stable B (B.step m p) (B.step m q) → Stable B p q := by
    intro p q a hp hq h
    cases c : B.go (back m) q with
    | some r =>
      have hr := (ex m r q).2 c
      have h1 : Stable B (B.step m p) (B.step m r) := by
        rw [step_free hr]; rw [step_blocked hq] at h; exact h
      exact stable_trans (free hp hr h1) (bump ⟨m, hr, hq⟩)
    | none =>
      have := stable_step h (back m)
      rw [step_free hp, step_blocked hq, step_free ((ex m p a).1 hp), step_blocked c] at this
      exact this
  cases hp : B.go m p with
  | none =>
    cases hq : B.go m q with
    | none => rw [step_blocked hp, step_blocked hq] at h; exact h
    | some b => exact stable_symm (one hq hp (stable_symm h))
  | some a =>
    cases hq : B.go m q with
    | none => exact one hp hq h
    | some b => exact free hp hq h

/-- The picture that shows each state only up to curable differences. -/
def stableSetoid (B : Hidden S M O) : Setoid S :=
  ⟨Stable B, stable_refl B, stable_symm, stable_trans⟩

/-- With single stops this picture is a wheel. -/
theorem stable_wheel {B : Hidden S M O} (ex : Exact B) (all : List S) (full : ∀ s, s ∈ all)
    (conn : ∀ s t, ∃ w, B.run w s = t)
    (single : SingleStops B) :
    Wheel B (Quotient.mk (stableSetoid B)) := by
  intro m
  refine ⟨Quotient.lift (fun s => Quotient.mk (stableSetoid B) (B.step m s))
    (fun _ _ h => Quotient.sound (s := stableSetoid B) (stable_step h m)), ?_, fun _ => rfl⟩
  intro x y
  refine Quotient.inductionOn₂ x y fun p q h => ?_
  exact Quotient.sound (s := stableSetoid B)
    (stable_back ex all full conn single m (Quotient.exact (s := stableSetoid B) h))

/-- **Single stops.** A reversible puzzle has finitely many states, each can be reached from each,
every push has an exact reverse and at most one bump. Then it can be solved blind exactly when it hides
no wheel: every picture on which all pushes are turns shows always the same. -/
theorem single_stops (B : Hidden S M O) (ex : Exact B) (all : List S) (full : ∀ s, s ∈ all)
    (conn : ∀ s t, ∃ w, B.run w s = t)
    (single : SingleStops B) (goal : S) :
    Blind B goal ↔ ∀ (Y : Type) (h : S → Y), Wheel B h → ∀ s t, h s = h t := by
  constructor
  · rintro ⟨w, h⟩ Y f W s t
    exact wheel_keeps W w (by rw [h, h])
  · intro h
    obtain ⟨w, _, e⟩ := gather B all full (fun s => conn s goal) fun s t =>
      Quotient.exact (s := stableSetoid B)
        (h _ _ (stable_wheel ex all full conn single) s t) []
    exact ⟨w, e⟩

/-- With single stops two states that can be brought together at all stay so after any pushes. -/
theorem single_stops_meet (B : Hidden S M O) (ex : Exact B) (all : List S)
    (full : ∀ s, s ∈ all) (conn : ∀ s t, ∃ w, B.run w s = t)
    (single : SingleStops B) {s t : S} :
    Meet B s t ↔ Stable B s t :=
  ⟨fun ⟨w, h⟩ => Quotient.exact (s := stableSetoid B)
    (wheel_keeps (stable_wheel ex all full conn single) w h), fun h => h []⟩

/-! ### A prime number of states -/

/-- A push and its reverse together reach every set of states exactly twice as often as it has
members. -/
theorem balance {B : Hidden S M O} {all : List S} (full : ∀ s, s ∈ all) (nd : all.Nodup)
    {m m' : M} (ex : ∀ s t, B.go m s = some t ↔ B.go m' t = some s) (K : S → Prop) :
    count all (fun s => K (B.step m s)) + count all (fun s => K (B.step m' s)) =
      2 * count all K := by
  -- the part where the push works
  have works : ∀ {m m' : M}, (∀ s t, B.go m s = some t ↔ B.go m' t = some s) →
      count all (fun s => K (B.step m s) ∧ ¬ B.go m s = none) ≤
        count all (fun s => K s ∧ ¬ B.go m' s = none) := by
    intro m m' ex
    have get : ∀ x, ¬ B.go m x = none → B.go m' (B.step m x) = some x := fun x n => by
      cases g : B.go m x with
      | none => exact absurd g n
      | some t => rw [step_free g]; exact (ex x t).1 g
    refine count_mono nd (B.step m) (fun x _ h => ⟨full _, h.1, by rw [get x h.2]; simp⟩) ?_
    intro x y hx hy e
    have h1 := get x hx.2
    rw [e, get y hy.2] at h1
    exact (Option.some.inj h1).symm
  have stays : ∀ m, count all (fun s => K (B.step m s) ∧ B.go m s = none) =
      count all (fun s => K s ∧ B.go m s = none) := fun m => by
    apply Nat.le_antisymm
    · exact count_le fun x h => ⟨by have := h.1; rw [step_blocked h.2] at this; exact this, h.2⟩
    · exact count_le fun x h => ⟨by rw [step_blocked h.2]; exact h.1, h.2⟩
  have ex' : ∀ s t, B.go m' s = some t ↔ B.go m t = some s := fun s t => (ex t s).symm
  have back : ∀ {m m' : M}, (∀ s t, B.go m s = some t ↔ B.go m' t = some s) →
      count all (fun s => K s ∧ ¬ B.go m' s = none) ≤
        count all (fun s => K (B.step m s) ∧ ¬ B.go m s = none) := by
    intro m m' ex
    have get : ∀ x, ¬ B.go m' x = none → B.go m (B.step m' x) = some x := fun x n => by
      cases g : B.go m' x with
      | none => exact absurd g n
      | some t => rw [step_free g]; exact (ex t x).2 g
    refine count_mono nd (B.step m') (fun x _ h => ⟨full _, ?_, by rw [get x h.2]; simp⟩) ?_
    · rw [step_free (get x h.2)]; exact h.1
    · intro x y hx hy e
      have h1 := get x hx.2
      rw [e, get y hy.2] at h1
      exact (Option.some.inj h1).symm
  have a1 := count_split all (fun s => K (B.step m s)) (fun s => B.go m s = none)
  have a2 := count_split all (fun s => K (B.step m' s)) (fun s => B.go m' s = none)
  have b1 := count_split all K (fun s => B.go m s = none)
  have b2 := count_split all K (fun s => B.go m' s = none)
  have c1 := works ex
  have c2 := back ex
  have d1 := works ex'
  have d2 := back ex'
  have e1 := stays m
  have e2 := stays m'
  omega

/-- How many starts end at `g`. -/
noncomputable def ends (B : Hidden S M O) (all : List S) (w : List M) (g : S) : Nat :=
  count all fun s => B.run w s = g

/-- **Equal shares.** In a connected puzzle with exact reverses let `k` be the largest number of
states that some list brings together. Then some list brings all states together in groups of
exactly `k`. So `k` divides the number of states. -/
theorem equal_shares (B : Hidden S M O) (ex : Exact B) (all : List S) (full : ∀ s, s ∈ all)
    (nd : all.Nodup) (conn : ∀ s t, ∃ w, B.run w s = t) (some_state : S) :
    ∃ k, (∀ w g, ends B all w g ≤ k) ∧ (∃ w g, ends B all w g = k) ∧
      (∃ w, ∀ s, ends B all w (B.run w s) = k) ∧ k ∣ all.length := by
  obtain ⟨back, ex⟩ := ex
  -- the largest number
  have top : ∀ n, (∃ w g, all.length ≤ ends B all w g + n) →
      ∃ k, (∀ w g, ends B all w g ≤ k) ∧ ∃ w g, ends B all w g = k := by
    intro n
    induction n with
    | zero =>
      rintro ⟨w, g, h⟩
      exact ⟨all.length, fun _ _ => count_length _ _, w, g, Nat.le_antisymm (count_length _ _) h⟩
    | succ n ih =>
      rintro ⟨w, g, h⟩
      by_cases c : ∃ w' g', ends B all w g < ends B all w' g'
      · obtain ⟨w', g', h'⟩ := c
        exact ih ⟨w', g', by omega⟩
      · exact ⟨_, fun w' g' => Nat.le_of_not_lt fun h' => c ⟨w', g', h'⟩, w, g, rfl⟩
  obtain ⟨k, most, u, g, hk⟩ := top all.length ⟨[], some_state, Nat.le_add_left _ _⟩
  -- pushes before a best list keep it best
  have keep : ∀ x : List M, ends B all (x ++ u) g = k := by
    intro x
    induction x with
    | nil => exact hk
    | cons m x ih =>
      have h := balance full nd (ex m) fun s => B.run (x ++ u) s = g
      have h1 := most (m :: (x ++ u)) g
      have h2 := most (back m :: (x ++ u)) g
      unfold ends at ih h1 h2
      show count all (fun s => B.run (x ++ u) (B.step m s) = g) = k
      have h1' : count all (fun s => B.run (x ++ u) (B.step m s) = g) ≤ k := h1
      have h2' : count all (fun s => B.run (x ++ u) (B.step (back m) s) = g) ≤ k := h2
      omega
  have pos : 0 < k := by
    have h1 := most [] some_state
    have h2 : 0 < ends B all [] some_state := count_pos_of (full some_state) rfl
    omega
  -- make more and more groups full
  have all_full : ∀ (n : Nat) (w : List M),
      all.length ≤ count all (fun s => ends B all w (B.run w s) = k) + n →
      ∃ w, ∀ s, ends B all w (B.run w s) = k := by
    intro n
    induction n with
    | zero =>
      intro w h
      have h := Nat.le_antisymm (count_length all _) h
      exact ⟨w, fun s => count_all h s (full s)⟩
    | succ n ih =>
      intro w h
      by_cases c : ∀ s, ends B all w (B.run w s) = k
      · exact ⟨w, c⟩
      · obtain ⟨p, hp⟩ := Classical.not_forall.1 c
        obtain ⟨a, _, ha⟩ := count_pos (show 0 < count all fun s => B.run u s = g by
          have : count all (fun s => B.run u s = g) = k := hk
          omega)
        obtain ⟨y, hy⟩ := conn (B.run w p) a
        have hg : B.run (w ++ (y ++ u)) p = g := by rw [run_append, run_append, hy, ha]
        refine ih (w ++ (y ++ u)) ?_
        have more := count_lt (l := all) (K := fun s => ends B all w (B.run w s) = k)
          (L := fun s => ends B all (w ++ (y ++ u)) (B.run (w ++ (y ++ u)) s) = k)
          (fun s hs => by
            refine Nat.le_antisymm (most _ _) ?_
            rw [← hs]
            exact count_le fun t ht => by rw [run_append, run_append B w, ht])
          (full p) hp (by
            show ends B all (w ++ (y ++ u)) (B.run (w ++ (y ++ u)) p) = k
            rw [hg, ← List.append_assoc]
            exact keep _)
        omega
  obtain ⟨w, hw⟩ := all_full all.length [] (Nat.le_add_left _ _)
  exact ⟨k, most, ⟨u, g, hk⟩, ⟨w, hw⟩, equal_classes (B.run w) _ all (Nat.le_refl _) fun s _ => hw s⟩

/-- **A prime number of states.** A puzzle has `N` states, each can be reached from each, and every
push has an exact reverse. If `N` is a prime number and some push works in one state and is blocked
where it ends, then the puzzle can be solved blind, for every goal. -/
theorem prime_states (B : Hidden S M O) (ex : Exact B) (all : List S) (full : ∀ s, s ∈ all)
    (nd : all.Nodup) (conn : ∀ s t, ∃ w, B.run w s = t)
    (prime : ∀ k, k ∣ all.length → k = 1 ∨ k = all.length)
    {p q : S} (stop : Bump B p q) (goal : S) : Blind B goal := by
  obtain ⟨k, most, ⟨u, g, hk⟩, _, div⟩ := equal_shares B ex all full nd conn goal
  have ne : p ≠ q := by
    rintro rfl
    obtain ⟨m, h1, h2⟩ := stop
    rw [h1] at h2
    cases h2
  have two : 2 ≤ k := by
    obtain ⟨m, e⟩ := bump_meets stop
    have h1 := most [m] (B.step m q)
    have h2 : 1 < ends B all [m] (B.step m q) := by
      have a : 0 < count all (fun s => s = p) := count_pos_of (full p) rfl
      have b := count_lt (l := all) (K := fun s => s = p)
        (L := fun s => B.run [m] s = B.step m q) (fun s hs => by rw [hs]; exact e) (full q)
        (fun h => ne h.symm) rfl
      unfold ends
      omega
    omega
  rcases prime k div with h | h
  · omega
  · have hit := count_all (hk.trans h)
    obtain ⟨v, hv⟩ := conn g goal
    exact ⟨u ++ v, fun s => by rw [run_append, hit s (full s), hv]⟩

/-! ### A second stop can spoil everything -/

/-- A slider has the places `false` and `true`, a knob has two positions. Push 0 moves the slider
in and push 1 moves it out. Push 2 turns the knob, and only when the slider is in. With
`stops = false` the slider has its stops only at one position of the knob. At the other position the
pushes 0 and 1 both move it to its other place. -/
def knob (stops : Bool) : Hidden (Bool × Bool) (Fin 3) Unit where
  go m s := match m, s with
    | 0, (false, k) => some (true, k)
    | 0, (true, k) => if k || stops then none else some (false, k)
    | 1, (true, k) => some (false, k)
    | 1, (false, k) => if k || stops then none else some (true, k)
    | 2, (true, k) => some (true, !k)
    | 2, (false, _) => none
  see _ := ()

theorem knob_exact (stops : Bool) : Exact (knob stops) :=
  ⟨fun m => if m = 0 then 1 else if m = 1 then 0 else 2, by
    intro m ⟨a, b⟩ ⟨c, d⟩
    cases stops <;> revert m a b c d <;> decide⟩

/-- With stops at one position of the knob five pushes set the slider and the knob blind. -/
theorem knob_one_stop : ∀ s, (knob false).run [1, 2, 1, 2, 0] s = (true, true) := by
  rintro ⟨a, b⟩; revert a b; decide

/-- With a stop at both positions of the knob they cannot, although no wheel is hidden. -/
theorem knob_two_stops : (∀ goal, ¬ Blind (knob true) goal) ∧
    ∀ (Y : Type) (h : Bool × Bool → Y), Wheel (knob true) h → ∀ s t, h s = h t := by
  constructor
  · rintro goal ⟨w, h⟩
    have apart : ∀ (w : List (Fin 3)) (a k : Bool),
        ∃ b l, (knob true).run w (a, k) = (b, l) ∧ (knob true).run w (a, !k) = (b, !l) := by
      intro w
      induction w with
      | nil => exact fun a k => ⟨a, k, rfl, rfl⟩
      | cons m w ih =>
        intro a k
        have : ∃ b l, (knob true).step m (a, k) = (b, l) ∧ (knob true).step m (a, !k) = (b, !l) := by
          revert m a k; decide
        obtain ⟨b, l, h1, h2⟩ := this
        obtain ⟨c, n, e1, e2⟩ := ih b l
        exact ⟨c, n, by show (knob true).run w _ = _; rw [h1, e1],
          by show (knob true).run w _ = _; rw [h2, e2]⟩
    obtain ⟨b, l, h1, h2⟩ := apart w false false
    rw [h] at h1 h2
    rw [h1] at h2
    cases l <;> cases h2
  · intro Y h W
    have a : ∀ k, h (false, k) = h (true, k) := fun k =>
      wheel_keeps W [0] (by revert k; decide)
    have b : h (false, false) = h (true, true) := by
      obtain ⟨turn, _, c⟩ := W 2
      have h1 := c (false, false)
      have h2 := c (true, false)
      rw [a false] at h1
      rw [← h1] at h2
      have h2 : h (true, true) = h (false, false) := h2
      exact h2.symm
    have c : ∀ s, h s = h (true, true) := by
      rintro ⟨x, y⟩
      cases y
      · cases x
        · exact b
        · rw [← a false]; exact b
      · cases x
        · exact a true
        · rfl
    intro s t
    rw [c s, c t]

end BlindLists

#print axioms BlindLists.gather
#print axioms BlindLists.blind_iff_bump
#print axioms BlindLists.single_stops
#print axioms BlindLists.single_stops_meet
#print axioms BlindLists.equal_shares
#print axioms BlindLists.prime_states
#print axioms BlindLists.knob_one_stop
#print axioms BlindLists.knob_two_stops
