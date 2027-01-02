-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Solving methods in a black box

A player explores a puzzle by looks. A look at a position shows the moves out of
it (forward) or the moves into it (backward). Thinking is free and only looks are
counted. A puzzle is solved when the record shows a whole solution.

Results.
* `at_least_length`: no player needs fewer looks than the shortest solution has
  moves, whatever mixture of directions it uses.
* `one_for_a_list`, `one_for_all_listed`: any list of methods can be replaced by
  one method. For `m` methods it costs at most `m` times as much as the best of
  them, and for an endless list at most `2^(i+1)` times as much as method `i`.
* `plain_solves`: search that remembers where it has been solves every solvable
  puzzle within as many looks as there are positions to be reached.
* `one_end_cost`, `both_ends_cost`: on the puzzle made of two trees of depths `p`
  (at the start) and `q` (at the goal), search from the start costs exactly
  `2^(q+1) + p + 1` looks, search from the goal exactly `2^(p+1) + q + 1`, and
  search from both ends exactly `p + q + 3`, which is the length of the solution.
* `all_beaten`, `no_complete_list`: for every list of methods, even an endless
  one, there are a puzzle of each size and one more method that solves it in
  `2q + 1` looks, while the listed methods need about `2^q / (q + 1)` or more.

The positions carry their names openly, so the lower bounds hold for players that
know the whole family and lack only the hidden ends. Statements in words, the
meaning for real puzzles and what is known elsewhere are in
research/universal/solving_methods.md.
-/

namespace SolvingMethods

set_option linter.unusedSectionVars false

/-! ## Part 1. Puzzles, looks and players -/

/-- The two directions in which moves can be followed. -/
inductive Dir
  | fwd
  | bwd
  deriving DecidableEq

/-- The other direction. -/
def Dir.opp : Dir → Dir
  | .fwd => .bwd
  | .bwd => .fwd

theorem Dir.opp_opp (d : Dir) : d.opp.opp = d := by cases d <;> rfl
theorem Dir.opp_ne (d : Dir) : d.opp ≠ d := by cases d <;> exact fun h => nomatch h
theorem Dir.ne_opp (d : Dir) : d ≠ d.opp := by cases d <;> exact fun h => nomatch h
theorem Dir.eq_or (d e : Dir) : e = d ∨ e = d.opp := by cases d <;> cases e <;> simp [Dir.opp]

/-- A puzzle. `moves fwd a` lists the positions one move after `a` and
`moves bwd b` the positions one move before `b`. `home fwd` is the start and
`home bwd` is the goal. -/
structure Puzzle (V : Type) where
  moves : Dir → V → List V
  home : Dir → V
  agree : ∀ a b, b ∈ moves .fwd a ↔ a ∈ moves .bwd b

theorem Puzzle.agree' {V : Type} (X : Puzzle V) (d : Dir) (a b : V) :
    b ∈ X.moves d a ↔ a ∈ X.moves d.opp b := by
  cases d
  · exact X.agree a b
  · exact (X.agree b a).symm

/-- A look asks for the moves out of a position, or into it. -/
abbrev Look (V : Type) := V × Dir

/-- What the player has on paper: each look with its answer, in order. -/
abbrev Record (V : Type) := List (Look V × List V)

/-- A player chooses the next look from its record. Thinking is free. -/
abbrev Player (V : Type) := Record V → Look V

section Model

variable {V : Type}

def Puzzle.answer (X : Puzzle V) (q : Look V) : List V := X.moves q.2 q.1

/-- The record after `k` looks. -/
def run (P : Player V) (X : Puzzle V) : Nat → Record V
  | 0 => []
  | k + 1 => run P X k ++ [(P (run P X k), X.answer (P (run P X k)))]

/-- The looks made so far. -/
def asked (r : Record V) : List (Look V) := r.map Prod.fst

/-- The record shows the move from `a` to `b`. -/
def Shown (r : Record V) (a b : V) : Prop :=
  (∃ l, ((a, Dir.fwd), l) ∈ r ∧ b ∈ l) ∨ (∃ l, ((b, Dir.bwd), l) ∈ r ∧ a ∈ l)

/-- The record shows a sequence of moves from `a` to `b`. -/
inductive Route (r : Record V) : V → V → Prop
  | refl (a : V) : Route r a a
  | step {a b c : V} : Route r a b → Shown r b c → Route r a c

/-- The puzzle is solved when the record shows a whole solution. -/
def Solved (X : Puzzle V) (r : Record V) : Prop := Route r (X.home .fwd) (X.home .bwd)

/-- Search from one end: every look goes in direction `d`, at the home of `d`
or at a position already seen in an answer. -/
def OneEnd (d : Dir) (X : Puzzle V) (r : Record V) (q : Look V) : Prop :=
  q.2 = d ∧ (q.1 = X.home d ∨ ∃ e ∈ r, q.1 ∈ e.2)

/-- Search from both ends: looks go in either direction, at the start, at the
goal or at a position already seen in an answer. -/
def BothEnds (X : Puzzle V) (r : Record V) (q : Look V) : Prop :=
  q.1 = X.home .fwd ∨ q.1 = X.home .bwd ∨ ∃ e ∈ r, q.1 ∈ e.2

/-- The player obeys a rule of search on a puzzle. -/
def Obeys (rule : Puzzle V → Record V → Look V → Prop) (P : Player V) (X : Puzzle V) : Prop :=
  ∀ k, rule X (run P X k) (P (run P X k))

/-! ### First facts -/

theorem length_run (P : Player V) (X : Puzzle V) : ∀ k, (run P X k).length = k
  | 0 => rfl
  | k + 1 => by simp [run, length_run P X k]

theorem length_asked (P : Player V) (X : Puzzle V) (k : Nat) :
    (asked (run P X k)).length = k := by simp [asked, length_run]

theorem mem_run_succ (P : Player V) (X : Puzzle V) (k : Nat) (e : Look V × List V) :
    e ∈ run P X (k + 1) ↔ e ∈ run P X k ∨
      e = (P (run P X k), X.answer (P (run P X k))) := by
  simp [run]

theorem run_mono (P : Player V) (X : Puzzle V) (k : Nat) (e : Look V × List V)
    (h : e ∈ run P X k) : ∀ d, e ∈ run P X (k + d)
  | 0 => h
  | d + 1 => (mem_run_succ P X (k + d) e).2 (Or.inl (run_mono P X k e h d))

theorem run_mono' (P : Player V) (X : Puzzle V) {k K : Nat} (hk : k ≤ K)
    (e : Look V × List V) (h : e ∈ run P X k) : e ∈ run P X K := by
  have := run_mono P X k e h (K - k)
  rwa [show k + (K - k) = K by omega] at this

/-- Answers are true. -/
theorem answer_true (P : Player V) (X : Puzzle V) : ∀ k e, e ∈ run P X k → e.2 = X.answer e.1
  | 0, _, h => by simp [run] at h
  | k + 1, e, h => by
    rcases (mem_run_succ P X k e).1 h with h | h
    · exact answer_true P X k e h
    · rw [h]

/-- Each entry of a record was chosen from an earlier record. -/
theorem chosen (P : Player V) (X : Puzzle V) : ∀ K e, e ∈ run P X K →
    ∃ k, k < K ∧ e.1 = P (run P X k)
  | 0, _, h => by simp [run] at h
  | K + 1, e, h => by
    rcases (mem_run_succ P X K e).1 h with h | h
    · obtain ⟨k, hk, he⟩ := chosen P X K e h
      exact ⟨k, by omega, he⟩
    · exact ⟨K, by omega, by rw [h]⟩

theorem shown_true {P : Player V} {X : Puzzle V} {k : Nat} {a b : V}
    (h : Shown (run P X k) a b) : b ∈ X.moves .fwd a := by
  rcases h with ⟨l, he, hb⟩ | ⟨l, he, ha⟩
  · have := answer_true P X k _ he
    simp only at this
    rw [this] at hb
    exact hb
  · have := answer_true P X k _ he
    simp only at this
    rw [this] at ha
    exact (X.agree a b).2 ha

theorem shown_mono {r r' : Record V} (h : ∀ e ∈ r, e ∈ r') {a b : V}
    (s : Shown r a b) : Shown r' a b := by
  rcases s with ⟨l, he, hb⟩ | ⟨l, he, ha⟩
  · exact Or.inl ⟨l, h _ he, hb⟩
  · exact Or.inr ⟨l, h _ he, ha⟩

theorem route_mono {r r' : Record V} (h : ∀ e ∈ r, e ∈ r') {a b : V}
    (s : Route r a b) : Route r' a b := by
  induction s with
  | refl => exact Route.refl _
  | step _ s ih => exact Route.step ih (shown_mono h s)

theorem solved_mono {X : Puzzle V} {r r' : Record V} (h : ∀ e ∈ r, e ∈ r')
    (s : Solved X r) : Solved X r' := route_mono h s

/-- Two puzzles that answer alike every look made in one of them cannot be told
apart. -/
theorem run_agree (P : Player V) (X Y : Puzzle V) : ∀ k,
    (∀ q ∈ asked (run P Y k), X.answer q = Y.answer q) → run P X k = run P Y k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := run_agree P X Y k (fun q hq => h q (by
      simp only [asked, List.mem_map] at hq ⊢
      obtain ⟨e, he, rfl⟩ := hq
      exact ⟨e, (mem_run_succ P Y k e).2 (Or.inl he), rfl⟩))
    have hq := h (P (run P Y k)) (by
      simp only [asked, List.mem_map]
      exact ⟨_, (mem_run_succ P Y k _).2 (Or.inr rfl), rfl⟩)
    simp only [run, ih, hq]

/-- A list without repeats inside another list is no longer than it. -/
theorem length_le_of_subset {α : Type} [DecidableEq α] : ∀ (L M : List α), L.Nodup →
    (∀ x ∈ L, x ∈ M) → L.length ≤ M.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L, M, hN, hS => by
    have hN' := List.nodup_cons.1 hN
    have ha : a ∈ M := hS a (List.mem_cons_self a L)
    have hsub : ∀ x ∈ L, x ∈ M.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hN'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hS x (List.mem_cons_of_mem a hx))
    have ih := length_le_of_subset L (M.erase a) hN'.2 hsub
    rw [List.length_erase_of_mem ha] at ih
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-! ## Part 2. No search beats the length of the shortest solution -/

/-- **Every mixture of directions.** If a height rises by at most one in each
move, from 0 at the start to `e` at the goal, then every player needs at least
`e` looks, even one that may look anywhere. With the distance from the start as
height, `e` is the length of the shortest solution. -/
theorem at_least_length (X : Puzzle V) (height : V → Nat) (e : Nat)
    (h0 : height (X.home .fwd) = 0) (h1 : height (X.home .bwd) = e)
    (hm : ∀ a b, b ∈ X.moves .fwd a → height b ≤ height a + 1)
    (P : Player V) (K : Nat) (hs : Solved X (run P X K)) : e ≤ K := by
  let cross : Look V → Nat := fun q => match q.2 with
    | .fwd => height q.1
    | .bwd => height q.1 - 1
  have key : ∀ a b, Route (run P X K) a b → ∀ i, height a ≤ i → i < height b →
      i ∈ (asked (run P X K)).map cross := by
    intro a b hr
    induction hr with
    | refl => intro i h1 h2; omega
    | @step b c _ hs ih =>
      intro i hi hc
      by_cases hb : i < height b
      · exact ih i hi hb
      · have hup := hm b c (shown_true hs)
        rcases hs with ⟨l, he, _⟩ | ⟨l, he, _⟩
        · simp only [asked, List.map_map, List.mem_map]
          exact ⟨_, he, by simp [cross]; omega⟩
        · simp only [asked, List.map_map, List.mem_map]
          exact ⟨_, he, by simp [cross]; omega⟩
  have hsub : ∀ i ∈ List.range e, i ∈ (asked (run P X K)).map cross := by
    intro i hi
    rw [List.mem_range] at hi
    exact key _ _ hs i (by omega) (by omega)
  have := length_le_of_subset _ _ (List.nodup_range e) hsub
  simpa [asked, length_run] using this

end Model

/-! ## Part 3. One method is enough for a given list -/

section Combine

variable {V : Type}

/-- The entries made at the times at which `turn` gives `i`, counted from time `s`. -/
def part (turn : Nat → Nat) (i : Nat) : Nat → Record V → Record V
  | _, [] => []
  | s, e :: r => if turn s = i then e :: part turn i (s + 1) r else part turn i (s + 1) r

theorem part_append (turn : Nat → Nat) (i : Nat) : ∀ (r : Record V) (s : Nat) e,
    part turn i s (r ++ [e]) = part turn i s r ++ (if turn (s + r.length) = i then [e] else [])
  | [], s, e => by simp [part]
  | x :: r, s, e => by
    have ih := part_append turn i r (s + 1) e
    have hs : s + 1 + r.length = s + (r.length + 1) := by omega
    rw [hs] at ih
    simp only [List.cons_append, part, List.length_cons, List.append_eq]
    rw [ih]
    split <;> rfl

theorem part_sub (turn : Nat → Nat) (i : Nat) : ∀ (r : Record V) (s : Nat) e,
    e ∈ part turn i s r → e ∈ r
  | [], _, e, h => by simp [part] at h
  | x :: r, s, e, h => by
    simp only [part] at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact h ▸ List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (part_sub turn i r (s + 1) e h)
    · exact List.mem_cons_of_mem _ (part_sub turn i r (s + 1) e h)

/-- At time `t` the player lets method `turn t` make its next look, and shows it
only the answers to its own looks. -/
def combine (turn : Nat → Nat) (M : Nat → Player V) : Player V := fun r =>
  M (turn r.length) (part turn (turn r.length) 0 r)

/-- How often method `i` has its turn before time `t`. -/
def turns (turn : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => turns turn i t + (if turn t = i then 1 else 0)

/-- Inside the combined player every method plays exactly as it would alone. -/
theorem part_run (turn : Nat → Nat) (M : Nat → Player V) (X : Puzzle V) (i : Nat) :
    ∀ t, part turn i 0 (run (combine turn M) X t) = run (M i) X (turns turn i t)
  | 0 => rfl
  | t + 1 => by
    have ih := part_run turn M X i t
    simp only [run, part_append, Nat.zero_add, length_run, turns, ih]
    by_cases h : turn t = i
    · subst h
      simp only [if_true, combine, length_run, ih, run]
    · simp [h]

/-- The combined player solves what method `i` solves, as soon as method `i` has
had enough turns. -/
theorem combine_solves (turn : Nat → Nat) (M : Nat → Player V) (X : Puzzle V) (i k t : Nat)
    (hk : Solved X (run (M i) X k)) (ht : k ≤ turns turn i t) :
    Solved X (run (combine turn M) X t) := by
  apply solved_mono _ hk
  intro e he
  have := run_mono' (M i) X ht e he
  rw [← part_run turn M X i t] at this
  exact part_sub turn i _ _ e this

/-- A combination of searches from end `d` is a search from end `d`. -/
theorem combine_oneEnd (turn : Nat → Nat) (M : Nat → Player V) (X : Puzzle V) (d : Dir)
    (h : ∀ i, Obeys (OneEnd d) (M i) X) : Obeys (OneEnd d) (combine turn M) X := by
  intro t
  have := h (turn t) (turns turn (turn t) t)
  rw [← part_run turn M X (turn t) t] at this
  have e : combine turn M (run (combine turn M) X t) =
      M (turn t) (part turn (turn t) 0 (run (combine turn M) X t)) := by
    simp [combine, length_run]
  rw [e]
  refine ⟨this.1, this.2.imp id ?_⟩
  rintro ⟨x, hx, hm⟩
  exact ⟨x, part_sub _ _ _ _ _ hx, hm⟩

/-- Taking turns among `m` methods. -/
theorem turns_mod (m i : Nat) (hi : i < m) : ∀ k, turns (fun t => t % m) i (m * k) = k := by
  have aux : ∀ k j, j ≤ m → turns (fun t => t % m) i (m * k + j) =
      turns (fun t => t % m) i (m * k) + (if i < j then 1 else 0) := by
    intro k j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjm : (m * k + j) % m = j := by
        rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      rw [← Nat.add_assoc]
      simp only [turns, hjm, ih (by omega)]
      by_cases h1 : i < j
      · have : ¬ j = i := by omega
        have h2 : i < j + 1 := by omega
        simp [h1, this, h2]
      · by_cases h3 : j = i
        · subst h3; simp
        · have h2 : ¬ i < j + 1 := by omega
          simp [h1, h2, h3]
  intro k
  induction k with
  | zero => simp [turns]
  | succ k ih => rw [Nat.mul_succ, aux k m (Nat.le_refl _), ih]; simp [hi]

/-- The turn rule 0, 1, 0, 2, 0, 1, 0, 3, ... -/
def ruler (t : Nat) : Nat := if h : t % 2 = 0 then 0 else ruler (t / 2) + 1
termination_by t
decreasing_by omega

theorem ruler_even (t : Nat) : ruler (2 * t) = 0 := by rw [ruler]; simp
theorem ruler_odd (t : Nat) : ruler (2 * t + 1) = ruler t + 1 := by
  rw [ruler]
  have h1 : ¬ (2 * t + 1) % 2 = 0 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  simp [h1, h2]

theorem turns_ruler_zero : ∀ k, turns ruler 0 (2 * k) = k
  | 0 => rfl
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp [turns, turns_ruler_zero k, ruler_even, ruler_odd]

theorem turns_ruler_succ (i : Nat) : ∀ t, turns ruler (i + 1) (2 * t) = turns ruler i t
  | 0 => rfl
  | t + 1 => by
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega]
    simp [turns, turns_ruler_succ i t, ruler_even, ruler_odd]

theorem turns_ruler : ∀ i k, turns ruler i (2 ^ (i + 1) * k) = k
  | 0, k => turns_ruler_zero k
  | i + 1, k => by
    rw [show 2 ^ (i + 1 + 1) * k = 2 * (2 ^ (i + 1) * k) by
      rw [Nat.pow_succ 2 (i + 1), Nat.mul_comm (2 ^ (i + 1)) 2, Nat.mul_assoc]]
    rw [turns_ruler_succ, turns_ruler i k]

/-- **One method for a finite list.** For `m` methods there is one player that
solves every puzzle within `m` times the looks of the best of them. -/
theorem one_for_a_list (m : Nat) (M : Nat → Player V) :
    ∃ U : Player V, ∀ X : Puzzle V, ∀ i, i < m → ∀ k,
      Solved X (run (M i) X k) → Solved X (run U X (m * k)) :=
  ⟨combine (fun t => t % m) M, fun X i hi k hk =>
    combine_solves _ M X i k _ hk (by rw [turns_mod m i hi]; exact Nat.le_refl _)⟩

/-- **One method for an endless list.** The factor for method `i` is `2^(i+1)`,
whatever the puzzle. -/
theorem one_for_all_listed (M : Nat → Player V) :
    ∃ U : Player V, ∀ X : Puzzle V, ∀ i k,
      Solved X (run (M i) X k) → Solved X (run U X (2 ^ (i + 1) * k)) :=
  ⟨combine ruler M, fun X i k hk =>
    combine_solves _ M X i k _ hk (by rw [turns_ruler]; exact Nat.le_refl _)⟩

end Combine

/-! ## Part 4. Remembering where you have been, and knowing the way by heart -/

section Plain

variable {V : Type} [DecidableEq V]

/-- A chain of answers followed in direction `d`. -/
inductive Trail (r : Record V) (d : Dir) : V → V → Prop
  | refl (a : V) : Trail r d a a
  | step {a b c : V} {l : List V} : Trail r d a b → ((b, d), l) ∈ r → c ∈ l → Trail r d a c

theorem Route.head {r : Record V} {a b c : V} (h1 : Shown r a b) (h2 : Route r b c) :
    Route r a c := by
  induction h2 with
  | refl => exact Route.step (Route.refl _) h1
  | step _ s ih => exact Route.step ih s

theorem trail_solved (X : Puzzle V) (r : Record V) (d : Dir)
    (h : Trail r d (X.home d) (X.home d.opp)) : Solved X r := by
  cases d with
  | fwd =>
    have : ∀ a b, Trail r .fwd a b → Route r a b := by
      intro a b h
      induction h with
      | refl => exact Route.refl _
      | step _ he hc ih => exact Route.step ih (Or.inl ⟨_, he, hc⟩)
    exact this _ _ h
  | bwd =>
    have : ∀ a b, Trail r .bwd a b → Route r b a := by
      intro a b h
      induction h with
      | refl => exact Route.refl _
      | step _ he hc ih => exact Route.head (Or.inr ⟨_, he, hc⟩) ih
    exact this _ _ h

/-- A true sequence of moves followed in direction `d`. -/
inductive Reach (X : Puzzle V) (d : Dir) : V → V → Prop
  | refl (a : V) : Reach X d a a
  | step {a b c : V} : Reach X d a b → c ∈ X.moves d b → Reach X d a c

theorem Reach.trans {X : Puzzle V} {d : Dir} {a b c : V} (h1 : Reach X d a b)
    (h2 : Reach X d b c) : Reach X d a c := by
  induction h2 with
  | refl => exact h1
  | step _ s ih => exact Reach.step ih s

/-- Plain search from the end `s` toward `t`: look at the first position that
has been seen and not yet looked at. -/
def plain (d : Dir) (s t : V) : Player V := fun r =>
  match (s :: r.bind Prod.snd).find? (fun v => decide (v ≠ t ∧ (v, d) ∉ asked r)) with
  | some v => (v, d)
  | none => (s, d)

theorem mem_seen {s : V} {r : Record V} {v : V} :
    v ∈ s :: r.bind Prod.snd ↔ v = s ∨ ∃ e ∈ r, v ∈ e.2 := by
  simp [List.mem_bind]

theorem plain_cases (d : Dir) (s t : V) (r : Record V) :
    (∃ v, plain d s t r = (v, d) ∧ (v = s ∨ ∃ e ∈ r, v ∈ e.2) ∧ v ≠ t ∧ (v, d) ∉ asked r) ∨
    (plain d s t r = (s, d) ∧
      ∀ v, (v = s ∨ ∃ e ∈ r, v ∈ e.2) → v ≠ t → (v, d) ∈ asked r) := by
  unfold plain
  cases h : (s :: r.bind Prod.snd).find? (fun v => decide (v ≠ t ∧ (v, d) ∉ asked r)) with
  | some v =>
    left
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [decide_eq_true_eq] at h1
    exact ⟨v, rfl, mem_seen.1 h2, h1.1, h1.2⟩
  | none =>
    right
    refine ⟨rfl, ?_⟩
    intro v hv hne
    have := List.find?_eq_none.1 h v (mem_seen.2 hv)
    simp only [decide_eq_true_eq, not_and, Decidable.not_not] at this
    exact this hne

theorem plain_obeys (X : Puzzle V) (d : Dir) (t : V) :
    Obeys (OneEnd d) (plain d (X.home d) t) X := by
  intro k
  rcases plain_cases d (X.home d) t (run (plain d (X.home d) t) X k) with
    ⟨v, h, hv, _⟩ | ⟨h, _⟩
  · rw [h]; exact ⟨rfl, hv⟩
  · rw [h]; exact ⟨rfl, Or.inl rfl⟩

/-- If no position of `M` is missing from a repeat-free `L` of the same length. -/
theorem full_of_length {α : Type} [DecidableEq α] (L M : List α) (hN : L.Nodup)
    (hS : ∀ x ∈ L, x ∈ M) (hl : M.length ≤ L.length) : ∀ x ∈ M, x ∈ L := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have := length_le_of_subset (x :: L) M (List.nodup_cons.2 ⟨hn, hN⟩) (by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hS y hy)
  simp only [List.length_cons] at this
  omega

/-- **Plain search is never worse than the size of the puzzle.** If `R` contains
the end `d`, is closed under moves in direction `d` except for the other end,
and a solution exists, then plain search from that end solves the puzzle within
`R.length` looks. -/
theorem plain_solves (X : Puzzle V) (d : Dir) (R : List V) (hs : X.home d ∈ R)
    (ht : X.home d.opp ∉ R)
    (hc : ∀ v ∈ R, ∀ w ∈ X.moves d v, w = X.home d.opp ∨ w ∈ R)
    (hr : Reach X d (X.home d) (X.home d.opp)) :
    Solved X (run (plain d (X.home d) (X.home d.opp)) X R.length) := by
  generalize hP : plain d (X.home d) (X.home d.opp) = P
  have cases := fun k => plain_cases d (X.home d) (X.home d.opp) (run P X k)
  rw [hP] at cases
  have hst : X.home d ≠ X.home d.opp := fun h => ht (h ▸ hs)
  -- Everything looked at lies in `R`, and everything seen does too.
  have inR : ∀ k, (∀ q ∈ asked (run P X k), q.2 = d ∧ q.1 ∈ R) ∧
      (∀ v, (v = X.home d ∨ ∃ e ∈ run P X k, v ∈ e.2) → v ≠ X.home d.opp → v ∈ R) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [asked, run], ?_⟩
      rintro v (rfl | ⟨e, he, _⟩) _
      · exact hs
      · simp [run] at he
    | succ k ih =>
      have hq : (P (run P X k)).2 = d ∧ (P (run P X k)).1 ∈ R := by
        rcases cases k with ⟨v, h, hv, hne, _⟩ | ⟨h, _⟩
        · rw [h]; exact ⟨rfl, ih.2 v hv hne⟩
        · rw [h]; exact ⟨rfl, hs⟩
      constructor
      · intro q hq'
        simp only [asked, List.mem_map] at hq'
        obtain ⟨e, he, rfl⟩ := hq'
        rcases (mem_run_succ P X k e).1 he with he | he
        · exact ih.1 _ (by simp only [asked, List.mem_map]; exact ⟨e, he, rfl⟩)
        · rw [he]; exact hq
      · rintro v (rfl | ⟨e, he, hv⟩) hne
        · exact hs
        · rcases (mem_run_succ P X k e).1 he with he | he
          · exact ih.2 v (Or.inr ⟨e, he, hv⟩) hne
          · rw [he] at hv
            simp only [Puzzle.answer, hq.1] at hv
            exact (hc _ hq.2 v hv).resolve_left hne
  let Done : Nat → Prop := fun k => ∀ v, (v = X.home d ∨ ∃ e ∈ run P X k, v ∈ e.2) →
    v ≠ X.home d.opp → (v, d) ∈ asked (run P X k)
  have entry : ∀ k v, (v, d) ∈ asked (run P X k) → ((v, d), X.moves d v) ∈ run P X k := by
    intro k v h
    simp only [asked, List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    have := answer_true P X k e he
    have e' : e = ((v, d), X.moves d v) := by
      cases e; simp only at h this; subst h; simp [this, Puzzle.answer]
    exact e' ▸ he
  have step : ∀ k, Done k ∨ (asked (run P X k)).Nodup := by
    intro k
    induction k with
    | zero => right; simp [asked, run]
    | succ k ih =>
      have ask_succ : asked (run P X (k + 1)) = asked (run P X k) ++ [P (run P X k)] := by
        simp [asked, run]
      have done_step : Done k → Done (k + 1) := by
        intro hd
        rcases cases k with ⟨v, _, hv, hne, hn⟩ | ⟨h, _⟩
        · exact absurd (hd v hv hne) hn
        · intro v hv hne
          rw [ask_succ]
          apply List.mem_append.2 (Or.inl _)
          apply hd v _ hne
          rcases hv with hv | ⟨e, he, hv⟩
          · exact Or.inl hv
          · right
            rcases (mem_run_succ P X k e).1 he with he | he
            · exact ⟨e, he, hv⟩
            · rw [he, h] at hv
              exact ⟨_, entry k _ (hd _ (Or.inl rfl) hst), hv⟩
      rcases ih with hd | hn
      · exact Or.inl (done_step hd)
      · rcases cases k with ⟨v, h, _, _, hv⟩ | ⟨_, hd⟩
        · right
          rw [ask_succ, h]
          unfold List.Nodup at hn ⊢
          rw [List.pairwise_append]
          refine ⟨hn, by simp, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          subst hb; subst hab
          exact hv ha
        · exact Or.inl (done_step hd)
  have done : Done R.length := by
    rcases step R.length with h | h
    · exact h
    · intro v hv hne
      have hvR := (inR R.length).2 v hv hne
      have := full_of_length (asked (run P X R.length)) (R.map fun v => (v, d)) h
        (by
          intro q hq
          have := (inR R.length).1 q hq
          simp only [List.mem_map]
          exact ⟨q.1, this.2, by cases q; simp only at this; simp [this.1]⟩)
        (by simp [length_asked])
      exact this _ (by simp only [List.mem_map]; exact ⟨v, hvR, rfl⟩)
  apply trail_solved X _ d
  have key : ∀ b, Reach X d (X.home d) b →
      Trail (run P X R.length) d (X.home d) (X.home d.opp) ∨
      (Trail (run P X R.length) d (X.home d) b ∧
        (b = X.home d ∨ ∃ e ∈ run P X R.length, b ∈ e.2)) := by
    intro b hb
    induction hb with
    | refl => exact Or.inr ⟨Trail.refl _, Or.inl rfl⟩
    | @step b c _ hbc ih =>
      rcases ih with ih | ⟨h1, h2⟩
      · exact Or.inl ih
      · by_cases hbt : b = X.home d.opp
        · exact Or.inl (hbt ▸ h1)
        · have he := entry _ b (done b h2 hbt)
          exact Or.inr ⟨Trail.step h1 he hbc, Or.inr ⟨_, he, hbc⟩⟩
  rcases key _ hr with h | ⟨h, _⟩ <;> exact h

/-- The player that knows one solution by heart and looks along it. -/
def byHeart (v : Nat → V) : Player V := fun r => (v r.length, .fwd)

theorem byHeart_solves (X : Puzzle V) (v : Nat → V) (e : Nat) (h0 : v 0 = X.home .fwd)
    (he : v e = X.home .bwd) (hm : ∀ i, i < e → v (i + 1) ∈ X.moves .fwd (v i)) :
    Solved X (run (byHeart v) X e) := by
  have entry : ∀ K i, i < K → ((v i, Dir.fwd), X.moves .fwd (v i)) ∈ run (byHeart v) X K := by
    intro K i hi
    apply run_mono' (byHeart v) X (k := i + 1) hi
    exact (mem_run_succ _ X i _).2 (Or.inr (by simp [byHeart, length_run, Puzzle.answer]))
  have : ∀ i, i ≤ e → Route (run (byHeart v) X e) (v 0) (v i) := by
    intro i
    induction i with
    | zero => intro _; exact Route.refl _
    | succ i ih =>
      intro hi
      exact Route.step (ih (by omega)) (Or.inl ⟨_, entry e i (by omega), hm i (by omega)⟩)
  have h := this e (Nat.le_refl _)
  rw [h0, he] at h
  exact h

theorem byHeart_obeys (X : Puzzle V) (v : Nat → V) (e : Nat) (h0 : v 0 = X.home .fwd)
    (he : ∀ i, e ≤ i → v i = v e)
    (hm : ∀ i, i < e → v (i + 1) ∈ X.moves .fwd (v i)) :
    Obeys (OneEnd .fwd) (byHeart v) X := by
  intro k
  refine ⟨rfl, ?_⟩
  simp only [byHeart, length_run]
  have entry : ∀ K i, i < K → ((v i, Dir.fwd), X.moves .fwd (v i)) ∈ run (byHeart v) X K := by
    intro K i hi
    apply run_mono' (byHeart v) X (k := i + 1) hi
    exact (mem_run_succ _ X i _).2 (Or.inr (by simp [byHeart, length_run, Puzzle.answer]))
  have small : ∀ j, j ≤ e → j ≤ k → v j = X.home .fwd ∨
      ∃ x ∈ run (byHeart v) X k, v j ∈ x.2 := by
    intro j hj hjk
    cases j with
    | zero => exact Or.inl h0
    | succ j => exact Or.inr ⟨_, entry k j (by omega), hm j (by omega)⟩
  by_cases hk : k ≤ e
  · exact small k hk (Nat.le_refl _)
  · rw [he k (by omega)]
    exact small e (Nat.le_refl _) (by omega)

end Plain

/-! ## Part 5. The two-tree puzzle

From the start, forced moves lead down to the middle, and from the middle a tree
of wrong turns leads on. One unknown end of that tree drops into the goal. Seen
from the goal the picture is the same: forced moves lead back to the middle, and
behind the middle a tree of wrong turns leads back, one end of which is the
start. The two trees may have different depths.
-/

section Trees

/-- All lists of `n` bits. -/
def level : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (level k).map (List.cons false) ++ (level k).map (List.cons true)

theorem mem_level : ∀ k (v : List Bool), v ∈ level k ↔ v.length = k
  | 0, v => by cases v <;> simp [level]
  | k + 1, v => by
    cases v with
    | nil => simp [level]
    | cons b w =>
      cases b <;> simp [level, mem_level k w]

theorem length_level : ∀ k, (level k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp [level, length_level k, Nat.pow_succ]; omega

theorem nodup_level : ∀ k, (level k).Nodup
  | 0 => by simp [level, List.Nodup]
  | k + 1 => by
    have ih := nodup_level k
    unfold List.Nodup at ih ⊢
    simp only [level]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih
    · intro a ha b hb e
      simp only [List.mem_map] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      exact Bool.noConfusion (List.cons.inj e).1

/-- All lists of at most `n` bits. -/
def nodes : Nat → List (List Bool)
  | 0 => level 0
  | n + 1 => nodes n ++ level (n + 1)

theorem mem_nodes : ∀ n (v : List Bool), v ∈ nodes n ↔ v.length ≤ n
  | 0, v => by simp [nodes, mem_level]
  | n + 1, v => by
    simp only [nodes, List.mem_append, mem_nodes n v, mem_level]
    omega

theorem length_nodes : ∀ n, (nodes n).length + 1 = 2 ^ (n + 1)
  | 0 => rfl
  | n + 1 => by
    have ih := length_nodes n
    simp only [nodes, List.length_append, length_level, Nat.pow_succ] at ih ⊢
    omega

theorem nodup_nodes : ∀ n, (nodes n).Nodup
  | 0 => nodup_level 0
  | n + 1 => by
    have ih := nodup_nodes n
    unfold List.Nodup at ih ⊢
    simp only [nodes]
    rw [List.pairwise_append]
    refine ⟨ih, nodup_level (n + 1), ?_⟩
    intro a ha b hb e
    rw [mem_nodes] at ha
    rw [mem_level] at hb
    subst e
    omega

/-- Positions of the puzzles below: the two ends, and two trees. A tree position
is the list of turns from its root, last turn first. -/
inductive Pos
  | home (d : Dir)
  | node (d : Dir) (w : List Bool)
  deriving DecidableEq

/-- Moves away from the root of tree `e`. -/
def grow (deep : Dir → Nat) (hid : Dir → Option (List Bool)) (e : Dir) (w : List Bool) :
    List Pos :=
  (if w.length < deep e then [.node e (false :: w), .node e (true :: w)] else []) ++
  (if hid e = some w then [.home e] else [])

/-- The move toward the root of tree `d`, and from there into the other tree. -/
def shrink (deep : Dir → Nat) (d : Dir) : List Bool → List Pos
  | [] => [.node d.opp []]
  | _ :: w => if w.length < deep d then [.node d w] else []

def twoMoves (deep : Dir → Nat) (hid : Dir → Option (List Bool)) (d : Dir) : Pos → List Pos
  | .home e => if e = d then (match hid e with | some w => [.node e w] | none => []) else []
  | .node e w => if e = d then shrink deep d w else grow deep hid e w

theorem home_grow {deep hid e w x} :
    Pos.home x ∈ grow deep hid e w ↔ x = e ∧ hid e = some w := by
  unfold grow
  by_cases h1 : w.length < deep e <;> by_cases h2 : hid e = some w <;> simp [h1, h2]

theorem node_grow {deep hid e w x u} :
    Pos.node x u ∈ grow deep hid e w ↔ x = e ∧ w.length < deep e ∧ ∃ c, u = c :: w := by
  unfold grow
  by_cases h1 : w.length < deep e <;> by_cases h2 : hid e = some w <;> simp [h1, h2] <;>
  · constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · rintro ⟨rfl, rfl | rfl⟩ <;> simp

theorem home_shrink {deep d w x} : ¬ Pos.home x ∈ shrink deep d w := by
  cases w with
  | nil => simp [shrink]
  | cons c w => simp only [shrink]; split <;> simp

theorem node_shrink {deep d w x u} : Pos.node x u ∈ shrink deep d w ↔
    (w = [] ∧ x = d.opp ∧ u = []) ∨ (x = d ∧ u.length < deep d ∧ ∃ c, w = c :: u) := by
  cases w with
  | nil => simp [shrink]
  | cons c w =>
    simp only [shrink]
    by_cases h : w.length < deep d
    · simp only [h, if_true, List.mem_singleton, Pos.node.injEq, List.cons.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, h, c, rfl, rfl⟩
      · rintro (⟨h, _⟩ | ⟨rfl, _, _, _, rfl⟩)
        · exact absurd h (by simp)
        · exact ⟨rfl, rfl⟩
    · simp only [h, if_false, List.not_mem_nil, false_iff]
      rintro (⟨h', _⟩ | ⟨_, h', _, h2⟩)
      · exact absurd h' (by simp)
      · rw [(List.cons.inj h2).2] at h; exact h h'

theorem home_two_home {deep hid d e x} : ¬ Pos.home x ∈ twoMoves deep hid d (.home e) := by
  simp only [twoMoves]; split
  · cases hid e <;> simp
  · simp

theorem node_two_home {deep hid d e x u} :
    Pos.node x u ∈ twoMoves deep hid d (.home e) ↔ e = d ∧ x = e ∧ hid e = some u := by
  simp only [twoMoves]
  by_cases h : e = d
  · simp only [h, if_true, true_and]
    cases hid d with
    | none => simp
    | some w => simp [eq_comm]
  · simp [h]

theorem home_two_node {deep hid d e w x} :
    Pos.home x ∈ twoMoves deep hid d (.node e w) ↔ e ≠ d ∧ x = e ∧ hid e = some w := by
  simp only [twoMoves]
  by_cases h : e = d
  · simp [h, home_shrink]
  · simp [h, home_grow]

theorem node_two_node {deep hid d e w x u} :
    Pos.node x u ∈ twoMoves deep hid d (.node e w) ↔
      (e = d ∧ ((w = [] ∧ x = d.opp ∧ u = []) ∨
        (x = d ∧ u.length < deep d ∧ ∃ c, w = c :: u))) ∨
      (e ≠ d ∧ x = e ∧ w.length < deep e ∧ ∃ c, u = c :: w) := by
  simp only [twoMoves]
  by_cases h : e = d
  · simp [h, node_shrink]
  · simp [h, node_grow]

/-- The two-tree puzzle. `deep fwd` and `deep bwd` are the depths of the trees at
the start and at the goal. `hid fwd` is the end of the first tree that hangs at
the start and `hid bwd` the end of the second that drops into the goal. -/
def two (deep : Dir → Nat) (hid : Dir → Option (List Bool)) : Puzzle Pos where
  moves := twoMoves deep hid
  home := .home
  agree := by
    intro a b
    cases a with
    | home x =>
      cases b with
      | home y => simp [home_two_home]
      | node y w =>
        rw [node_two_home, home_two_node]
        cases x <;> cases y <;> simp
    | node x v =>
      cases b with
      | home y =>
        rw [node_two_home, home_two_node]
        cases x <;> cases y <;> simp
      | node y w =>
        rw [node_two_node, node_two_node]
        cases x <;> cases y <;> simp [Dir.opp, and_comm]



/-! ### Search from one end -/

/-- The end `d` is known to hang at `a`, the other tree drops at `b` (or nowhere). -/
def hidAt (d : Dir) (a : List Bool) (b : Option (List Bool)) : Dir → Option (List Bool) :=
  fun x => if x = d then some a else b

/-- In a record made only of looks in direction `d`, a solution shows the other
end in some answer. -/
theorem far_end_seen {V : Type} (X : Puzzle V) (r : Record V) (d : Dir)
    (hd : ∀ q ∈ asked r, q.2 = d) (hne : X.home .fwd ≠ X.home .bwd) (hs : Solved X r) :
    ∃ e ∈ r, X.home d.opp ∈ e.2 := by
  have ends : ∀ a b, Route r a b → a ≠ b → (∃ c, Shown r c b) ∧ (∃ c, Shown r a c) := by
    intro a b h
    induction h with
    | refl => intro h; exact absurd rfl h
    | @step b c _ hs ih =>
      intro _
      refine ⟨⟨b, hs⟩, ?_⟩
      by_cases hab : a = b
      · exact ⟨c, hab ▸ hs⟩
      · exact (ih hab).2
  obtain ⟨⟨c, h1⟩, ⟨c', h2⟩⟩ := ends _ _ hs hne
  have dir : ∀ q l, (q, l) ∈ r → q.2 = d := fun q l h =>
    hd q (by simp only [asked, List.mem_map]; exact ⟨_, h, rfl⟩)
  cases d with
  | fwd =>
    rcases h1 with ⟨l, h, hm⟩ | ⟨l, h, _⟩
    · exact ⟨_, h, hm⟩
    · exact absurd (dir _ _ h) (by simp)
  | bwd =>
    rcases h2 with ⟨l, h, _⟩ | ⟨l, h, hm⟩
    · exact absurd (dir _ _ h) (by simp)
    · exact ⟨_, h, hm⟩

/-- **Lower bound from one end.** A player that searches the two-tree puzzle from
end `d` and always succeeds within `K` looks needs the whole far tree and the
whole chain in front of it, even if it knows everything but the far drop. -/
theorem one_end_lower (deep : Dir → Nat) (d : Dir) (a : List Bool) (ha : a.length = deep d)
    (P : Player Pos) (K : Nat)
    (hP : ∀ b : Option (List Bool), (∀ w, b = some w → w.length = deep d.opp) →
      Obeys (OneEnd d) P (two deep (hidAt d a b)))
    (hK : ∀ b : List Bool, b.length = deep d.opp →
      Solved (two deep (hidAt d a (some b))) (run P (two deep (hidAt d a (some b))) K)) :
    2 ^ (deep d.opp + 1) + deep d + 1 ≤ K := by
  have hdo : ¬ d.opp = d := Dir.opp_ne d
  have hY := hP none (fun w h => by simp at h)
  generalize hYdef : two deep (hidAt d a none) = Y at hY
  have hmY : ∀ x v, Y.moves x v = twoMoves deep (hidAt d a none) x v := by
    intro x v; rw [← hYdef]; rfl
  have hhY : ∀ x, Y.home x = .home x := by intro x; rw [← hYdef]; rfl
  -- All looks go in direction `d`, and each is prepared by an earlier one.
  have prep : ∀ v x, (v, x) ∈ asked (run P Y K) → x = d ∧
      (v = .home d ∨ ∃ u, (u, d) ∈ asked (run P Y K) ∧ v ∈ twoMoves deep (hidAt d a none) d u) := by
    intro v x h
    simp only [asked, List.mem_map] at h
    obtain ⟨e, he, h⟩ := h
    obtain ⟨k, hk, hc⟩ := chosen P Y K e he
    have ho := hY k
    rw [← hc, h] at ho
    refine ⟨ho.1, ho.2.imp (fun h => by rw [← hhY]; exact h) ?_⟩
    rintro ⟨e', he', hv⟩
    have ht := answer_true P Y k e' he'
    obtain ⟨k', _, hc'⟩ := chosen P Y k e' he'
    have hd' : e'.1.2 = d := by rw [hc']; exact (hY k').1
    refine ⟨e'.1.1, ?_, ?_⟩
    · simp only [asked, List.mem_map]
      exact ⟨e', run_mono' P Y (by omega) e' he', by rw [← hd']⟩
    · rw [ht] at hv
      simp only [Puzzle.answer, hmY, hd'] at hv
      exact hv
  have dirs : ∀ q ∈ asked (run P Y K), q.2 = d := fun q h => (prep q.1 q.2 h).1
  -- Every possible drop is looked at.
  have drops : ∀ b : List Bool, b.length = deep d.opp →
      (Pos.node d.opp b, d) ∈ asked (run P Y K) := by
    intro b hb
    apply Classical.byContradiction
    intro hn
    have same := run_agree P (two deep (hidAt d a (some b))) Y K (by
      intro q hq
      have hqd := dirs q hq
      obtain ⟨v, x⟩ := q
      simp only at hqd
      subst hqd
      simp only [Puzzle.answer, hmY]
      show twoMoves deep (hidAt x a (some b)) x v = _
      cases v with
      | home y =>
        simp only [twoMoves]
        by_cases h : y = x
        · simp [h, hidAt]
        · simp [h]
      | node y w =>
        simp only [twoMoves]
        by_cases h : y = x
        · simp [h]
        · have hy : y = x.opp := (Dir.eq_or x y).resolve_left h
          have hbw : ¬ b = w := by
            rintro rfl; rw [hy] at hq; exact hn hq
          simp [h, grow, hidAt, hbw])
    have hs := hK b hb
    rw [same] at hs
    obtain ⟨e, he, hm⟩ := far_end_seen _ _ d dirs (by simp [two]) hs
    have ht := answer_true P Y K e he
    have hd' := dirs e.1 (by simp only [asked, List.mem_map]; exact ⟨e, he, rfl⟩)
    rw [ht] at hm
    simp only [Puzzle.answer, hmY, hd'] at hm
    have hm' : Pos.home d.opp ∈ twoMoves deep (hidAt d a none) d e.1.1 := hm
    cases hv : e.1.1 with
    | home y => rw [hv] at hm'; exact home_two_home hm'
    | node y w =>
      rw [hv, home_two_node] at hm'
      have := hm'.2.2
      rw [← hm'.2.1] at this
      simp [hidAt, hdo] at this
  -- So the whole far tree is looked at.
  have far : ∀ m (w : List Bool), w.length + m = deep d.opp →
      (Pos.node d.opp w, d) ∈ asked (run P Y K) := by
    intro m
    induction m with
    | zero => intro w h; exact drops w h
    | succ m ih =>
      intro w h
      have h1 := ih (false :: w) (by simp only [List.length_cons]; omega)
      rcases (prep _ _ h1).2 with h2 | ⟨u, hu, h2⟩
      · exact absurd h2 (by simp)
      · cases u with
        | home y => rw [node_two_home] at h2; exact absurd (h2.2.1.trans h2.1) hdo
        | node y v =>
          rw [node_two_node] at h2
          rcases h2 with ⟨_, ⟨_, _, h2⟩ | ⟨h2, _⟩⟩ | ⟨_, h2, _, c, h3⟩
          · exact absurd h2 (by simp)
          · exact absurd h2 hdo
          · rw [h2, (List.cons.inj h3).2]; exact hu
  -- And so is the chain that leads to it.
  have near : ∀ j, j ≤ deep d → ∃ w, w.length = j ∧ (Pos.node d w, d) ∈ asked (run P Y K) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 := far (deep d.opp) [] (by simp)
      rcases (prep _ _ h1).2 with h2 | ⟨u, hu, h2⟩
      · exact absurd h2 (by simp)
      · cases u with
        | home y => rw [node_two_home] at h2; exact absurd (h2.2.1.trans h2.1) hdo
        | node y v =>
          rw [node_two_node] at h2
          rcases h2 with ⟨h3, ⟨h4, _, _⟩ | ⟨h2, _⟩⟩ | ⟨_, _, _, c, h3⟩
          · exact ⟨[], rfl, by rw [h3, h4] at hu; exact hu⟩
          · exact absurd h2 hdo
          · exact absurd h3 (by simp)
    | succ j ih =>
      intro hj
      obtain ⟨w, hw, h1⟩ := ih (by omega)
      rcases (prep _ _ h1).2 with h2 | ⟨u, hu, h2⟩
      · exact absurd h2 (by simp)
      · cases u with
        | home y =>
          rw [node_two_home] at h2
          have := h2.2.2
          rw [h2.1] at this
          simp [hidAt] at this
          subst this; omega
        | node y v =>
          rw [node_two_node] at h2
          rcases h2 with ⟨h3, ⟨_, h4, _⟩ | ⟨_, _, c, h4⟩⟩ | ⟨h3, h4, _⟩
          · exact absurd h4.symm hdo
          · exact ⟨c :: w, by simp [hw], by rw [h3, h4] at hu; exact hu⟩
          · exact absurd h4.symm h3
  have first : (Pos.home d, d) ∈ asked (run P Y K) := by
    obtain ⟨w, hw, h1⟩ := near (deep d) (Nat.le_refl _)
    rcases (prep _ _ h1).2 with h2 | ⟨u, hu, h2⟩
    · exact absurd h2 (by simp)
    · cases u with
      | home y => rw [node_two_home] at h2; rw [h2.1] at hu; exact hu
      | node y v =>
        rw [node_two_node] at h2
        rcases h2 with ⟨_, ⟨_, h4, _⟩ | ⟨_, h5, _⟩⟩ | ⟨h3, h4, _⟩
        · exact absurd h4.symm hdo
        · omega
        · exact absurd h4.symm h3
  -- Count them.
  let code : Look Pos → Sum Nat (List Bool) := fun q => match q.1 with
    | .home _ => .inl (deep d + 1)
    | .node x w => if x = d then .inl w.length else .inr w
  have hsub : ∀ c ∈ (List.range (deep d + 2)).map Sum.inl ++ (nodes (deep d.opp)).map Sum.inr,
      c ∈ (asked (run P Y K)).map code := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      rw [List.mem_range] at hj
      by_cases h : j ≤ deep d
      · obtain ⟨w, hw, h1⟩ := near j h
        exact List.mem_map.2 ⟨_, h1, by simp [code, hw]⟩
      · exact List.mem_map.2 ⟨_, first, by simp [code]; omega⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
      rw [mem_nodes] at hw
      exact List.mem_map.2 ⟨_, far (deep d.opp - w.length) w (by omega), by simp [code, hdo]⟩
  have hnod : ((List.range (deep d + 2)).map Sum.inl ++
      (nodes (deep d.opp)).map (Sum.inr : List Bool → Sum Nat (List Bool))).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (Sum.inl.inj e)) (List.nodup_range _)
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (Sum.inr.inj e)) (nodup_nodes _)
    · intro x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact Sum.noConfusion e
  have h := length_le_of_subset _ _ hnod hsub
  have h2 := length_nodes (deep d.opp)
  simp only [List.length_append, List.length_map, List.length_range, length_asked] at h
  omega

/-- The puzzles of the family: both hidden ends lie at full depth. -/
def TwoTrees (deep : Dir → Nat) (X : Puzzle Pos) : Prop :=
  ∃ hid : Dir → List Bool, (∀ d, (hid d).length = deep d) ∧
    X = two deep (fun d => some (hid d))

/-- The player follows a rule of search on every puzzle with these two ends. -/
def Searches (rule : Puzzle Pos → Record Pos → Look Pos → Prop) (P : Player Pos) : Prop :=
  ∀ X : Puzzle Pos, X.home = Pos.home → Obeys rule P X

/-- A number of looks that always suffices under a rule of search. -/
def Enough (rule : Puzzle Pos → Record Pos → Look Pos → Prop) (F : Puzzle Pos → Prop)
    (K : Nat) : Prop :=
  ∃ P : Player Pos, Searches rule P ∧ ∀ X, F X → Solved X (run P X K)

theorem two_moves (deep hid d v) : (two deep hid).moves d v = twoMoves deep hid d v := rfl

theorem reach_down (deep hid d) : ∀ w : List Bool, w.length ≤ deep d →
    Reach (two deep hid) d (.node d w) (.node d [])
  | [], _ => Reach.refl _
  | c :: w, h => by
    simp only [List.length_cons] at h
    refine Reach.trans (Reach.step (Reach.refl _) ?_) (reach_down deep hid d w (by omega))
    rw [two_moves, node_two_node]
    exact Or.inl ⟨rfl, Or.inr ⟨rfl, by omega, c, rfl⟩⟩

theorem reach_up (deep hid d) : ∀ w : List Bool, w.length ≤ deep d.opp →
    Reach (two deep hid) d (.node d.opp []) (.node d.opp w)
  | [], _ => Reach.refl _
  | c :: w, h => by
    simp only [List.length_cons] at h
    refine Reach.step (reach_up deep hid d w (by omega)) ?_
    rw [two_moves, node_two_node]
    exact Or.inr ⟨Dir.opp_ne d, rfl, by omega, c, rfl⟩

/-- **Upper bound from one end**, met by plain search. -/
theorem one_end_upper (deep : Dir → Nat) (d : Dir) (X : Puzzle Pos) (hX : TwoTrees deep X) :
    Solved X (run (plain d (.home d) (.home d.opp)) X (2 ^ (deep d.opp + 1) + deep d + 1)) := by
  obtain ⟨hid, hl, rfl⟩ := hX
  have hdo : ¬ d.opp = d := Dir.opp_ne d
  let R : List Pos := .home d :: ((List.range (deep d + 1)).map (fun j => Pos.node d ((hid d).drop j)) ++
    (nodes (deep d.opp)).map (Pos.node d.opp))
  have hlen : R.length = 2 ^ (deep d.opp + 1) + deep d + 1 := by
    have := length_nodes (deep d.opp)
    simp only [R, List.length_cons, List.length_append, List.length_map, List.length_range]
    omega
  rw [← hlen]
  have inNear : ∀ u : List Bool, (∃ j, j ≤ deep d ∧ u = (hid d).drop j) → Pos.node d u ∈ R := by
    rintro u ⟨j, hj, rfl⟩
    refine List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨j, ?_, rfl⟩)))
    rw [List.mem_range]; omega
  have inFar : ∀ u : List Bool, u.length ≤ deep d.opp → Pos.node d.opp u ∈ R := by
    intro u hu
    exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨u, (mem_nodes _ _).2 hu, rfl⟩)))
  apply plain_solves (two deep fun d => some (hid d)) d R (List.mem_cons_self _ _)
  · show ¬ Pos.home d.opp ∈ R
    simp [R, hdo]
  · intro v hv w hw
    have hw : w ∈ twoMoves deep (fun d => some (hid d)) d v := hw
    show w = Pos.home d.opp ∨ w ∈ R
    rcases List.mem_cons.1 hv with rfl | hv
    · cases w with
      | home y => exact absurd hw home_two_home
      | node y u =>
        rw [node_two_home] at hw
        right
        rw [hw.2.1]
        exact inNear u ⟨0, by omega, by simpa using (Option.some.inj hw.2.2).symm⟩
    · rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
        rw [List.mem_range] at hj
        cases w with
        | home y => rw [home_two_node] at hw; exact absurd rfl hw.1
        | node y u =>
          right
          rw [node_two_node] at hw
          rcases hw with ⟨_, ⟨_, h1, h2⟩ | ⟨h1, _, c, h3⟩⟩ | ⟨h, _⟩
          · rw [h1, h2]; exact inFar [] (by simp)
          · rw [h1]
            have hj1 : j < (hid d).length := by
              have := congrArg List.length h3
              simp only [List.length_drop, List.length_cons] at this
              omega
            refine inNear u ⟨j + 1, by rw [← hl d]; omega, ?_⟩
            have : (hid d).drop (j + 1) = ((hid d).drop j).drop 1 := by rw [List.drop_drop, Nat.add_comm]
            rw [this, h3]; rfl
          · exact absurd rfl h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
        rw [mem_nodes] at hx
        cases w with
        | home y => left; rw [home_two_node] at hw; rw [hw.2.1]
        | node y u =>
          right
          rw [node_two_node] at hw
          rcases hw with ⟨h, _⟩ | ⟨_, h1, h2, c, h3⟩
          · exact absurd h hdo
          · rw [h1, h3]; exact inFar _ (by simp only [List.length_cons]; omega)
  · show Reach (two deep fun d => some (hid d)) d (.home d) (.home d.opp)
    have s1 : Reach (two deep fun d => some (hid d)) d (.home d) (.node d (hid d)) :=
      Reach.step (Reach.refl _) (by rw [two_moves, node_two_home]; exact ⟨rfl, rfl, rfl⟩)
    have s2 := reach_down deep (fun d => some (hid d)) d (hid d) (Nat.le_of_eq (hl d))
    have s3 : Reach (two deep fun d => some (hid d)) d (.node d []) (.node d.opp []) :=
      Reach.step (Reach.refl _) (by rw [two_moves, node_two_node]; exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    have s4 := reach_up deep (fun d => some (hid d)) d (hid d.opp) (Nat.le_of_eq (hl d.opp))
    have s5 : Reach (two deep fun d => some (hid d)) d (.node d.opp (hid d.opp)) (.home d.opp) :=
      Reach.step (Reach.refl _) (by rw [two_moves, home_two_node]; exact ⟨hdo, rfl, rfl⟩)
    exact (((s1.trans s2).trans s3).trans s4).trans s5

/-- **Exact cost from one end.** On two trees of depths `deep fwd` and
`deep bwd`, search from end `d` needs exactly `2^(far depth + 1) + near depth + 1`
looks in the worst case. -/
theorem one_end_cost (deep : Dir → Nat) (d : Dir) :
    Enough (OneEnd d) (TwoTrees deep) (2 ^ (deep d.opp + 1) + deep d + 1) ∧
    ∀ K, Enough (OneEnd d) (TwoTrees deep) K → 2 ^ (deep d.opp + 1) + deep d + 1 ≤ K := by
  constructor
  · refine ⟨plain d (.home d) (.home d.opp), ?_, one_end_upper deep d⟩
    intro X hX
    have := plain_obeys X d (.home d.opp)
    rw [hX] at this
    exact this
  · rintro K ⟨P, hP, hK⟩
    have hlen : (List.replicate (deep d) false).length = deep d := List.length_replicate _ _
    apply one_end_lower deep d (List.replicate (deep d) false) hlen P K
    · intro b _
      exact hP _ rfl
    · intro b hb
      apply hK
      refine ⟨fun x => if x = d then List.replicate (deep d) false else b, ?_, ?_⟩
      · intro x
        rcases Dir.eq_or d x with h | h
        · simp [h]
        · rw [h]; simp [Dir.opp_ne d, hb]
      · congr 1
        funext x
        simp only [hidAt]
        split <;> rfl

/-! ### Search from both ends -/

/-- The position shown by the latest answer. -/
def lastSeen (r : Record Pos) : Pos :=
  match r.getLast? with
  | some (_, x :: _) => x
  | _ => .home .fwd

theorem lastSeen_append (r : Record Pos) (q : Look Pos) (x : Pos) (l : List Pos) :
    lastSeen (r ++ [(q, x :: l)]) = x := by simp [lastSeen]

theorem lastSeen_ok (r : Record Pos) : lastSeen r = .home .fwd ∨ ∃ e ∈ r, lastSeen r ∈ e.2 := by
  unfold lastSeen
  split
  · next q x l h => exact Or.inr ⟨_, List.mem_of_getLast?_eq_some h, List.mem_cons_self _ _⟩
  · exact Or.inl rfl

/-- Follow the forced moves from the start to the middle and one step beyond, then
the forced moves from the goal back to the same place. -/
def meet (p : Nat) : Player Pos := fun r =>
  if r.length = 0 then (.home .fwd, .fwd)
  else if r.length < p + 2 then (lastSeen r, .fwd)
  else if r.length = p + 2 then (.home .bwd, .bwd)
  else (lastSeen r, .bwd)

theorem meet_searches (p : Nat) : Searches BothEnds (meet p) := by
  intro X hX k
  unfold BothEnds
  rw [hX]
  unfold meet
  split
  · exact Or.inl rfl
  · split
    · exact (lastSeen_ok _).imp id Or.inr
    · split
      · exact Or.inr (Or.inl rfl)
      · exact (lastSeen_ok _).imp id Or.inr

theorem drop_cons (w : List Bool) (j : Nat) (h : j < w.length) :
    ∃ c, w.drop j = c :: w.drop (j + 1) := ⟨w[j], (List.getElem_cons_drop w j h).symm⟩

theorem route_trans {V : Type} {r : Record V} {a b c : V} (h1 : Route r a b)
    (h2 : Route r b c) : Route r a c := by
  induction h2 with
  | refl => exact h1
  | step _ s ih => exact Route.step ih s

theorem meet_solves (deep : Dir → Nat) (X : Puzzle Pos) (hX : TwoTrees deep X) :
    Solved X (run (meet (deep .fwd)) X (deep .fwd + deep .bwd + 3)) := by
  obtain ⟨hid, hl, rfl⟩ := hX
  generalize hP : meet (deep .fwd) = P
  generalize hY : two deep (fun d => some (hid d)) = X
  have next : ∀ k q x, P (run P X k) = q → X.answer q = [x] →
      lastSeen (run P X (k + 1)) = x ∧ (q, [x]) ∈ run P X (k + 1) := by
    intro k q x h1 h2
    constructor
    · show lastSeen (run P X k ++ [_]) = x
      rw [h1, h2]; exact lastSeen_append _ _ _ _
    · exact (mem_run_succ P X k _).2 (Or.inr (by rw [h1, h2]))
  have up : ∀ k a b, Route (run P X k) a b → Route (run P X (k + 1)) a b := fun k a b h =>
    route_mono (fun e he => (mem_run_succ P X k e).2 (Or.inl he)) h
  have ask : ∀ k, P (run P X k) = if k = 0 then (.home .fwd, .fwd)
      else if k < deep .fwd + 2 then (lastSeen (run P X k), .fwd)
      else if k = deep .fwd + 2 then (.home .bwd, .bwd)
      else (lastSeen (run P X k), .bwd) := by
    intro k
    rw [← hP]
    simp only [meet, length_run]
  have ansHome : ∀ d, X.answer (.home d, d) = [.node d (hid d)] := by
    intro d; rw [← hY]; simp [Puzzle.answer, two, twoMoves]
  have ansNode : ∀ d c w, w.length < deep d → X.answer (.node d (c :: w), d) = [.node d w] := by
    intro d c w h; rw [← hY]; simp [Puzzle.answer, two, twoMoves, shrink, h]
  have ansRoot : ∀ d, X.answer (.node d [], d) = [.node d.opp []] := by
    intro d; rw [← hY]; simp [Puzzle.answer, two, twoMoves, shrink]
  have front : ∀ j, j ≤ deep .fwd →
      lastSeen (run P X (j + 1)) = .node .fwd ((hid .fwd).drop j) ∧
      Route (run P X (j + 1)) (.home .fwd) (.node .fwd ((hid .fwd).drop j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := next 0 _ _ (by rw [ask]; rfl) (ansHome .fwd)
      exact ⟨h.1, Route.step (Route.refl _) (Or.inl ⟨_, h.2, by simp⟩)⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨c, hc⟩ := drop_cons (hid .fwd) j (by rw [hl]; omega)
      rw [hc] at h1 h2
      have h := next (j + 1) (.node .fwd (c :: (hid .fwd).drop (j + 1)), .fwd) _
        (by rw [ask, h1]; simp; omega)
        (ansNode .fwd c _ (by rw [List.length_drop, hl]; omega))
      exact ⟨h.1, Route.step (up _ _ _ h2) (Or.inl ⟨_, h.2, by simp⟩)⟩
  have middle : Route (run P X (deep .fwd + 2)) (.home .fwd) (.node .bwd []) := by
    obtain ⟨h1, h2⟩ := front (deep .fwd) (Nat.le_refl _)
    rw [List.drop_of_length_le (by rw [hl]; exact Nat.le_refl _)] at h1 h2
    have h := next (deep .fwd + 1) (.node .fwd [], .fwd) _
      (by rw [ask, h1]; simp) (ansRoot .fwd)
    exact Route.step (up _ _ _ h2) (Or.inl ⟨_, h.2, by simp [Dir.opp]⟩)
  have back : ∀ j, j ≤ deep .bwd →
      lastSeen (run P X (deep .fwd + 2 + j + 1)) = .node .bwd ((hid .bwd).drop j) ∧
      Route (run P X (deep .fwd + 2 + j + 1)) (.node .bwd ((hid .bwd).drop j)) (.home .bwd) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := next (deep .fwd + 2) (.home .bwd, .bwd) _ (by rw [ask]; simp) (ansHome .bwd)
      exact ⟨h.1, Route.step (Route.refl _) (Or.inr ⟨_, h.2, by simp⟩)⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨c, hc⟩ := drop_cons (hid .bwd) j (by rw [hl]; omega)
      rw [hc] at h1 h2
      have h := next (deep .fwd + 2 + j + 1) (.node .bwd (c :: (hid .bwd).drop (j + 1)), .bwd) _
        (by
          rw [ask, h1]
          have h1 : ¬ deep .fwd + 2 + j + 1 = 0 := by omega
          have h2 : ¬ deep .fwd + 2 + j + 1 < deep .fwd + 2 := by omega
          have h3 : ¬ deep .fwd + 2 + j + 1 = deep .fwd + 2 := by omega
          simp only [h1, h2, h3, if_false])
        (ansNode .bwd c _ (by rw [List.length_drop, hl]; omega))
      exact ⟨h.1, Route.head (Or.inr ⟨_, h.2, by simp⟩) (up _ _ _ h2)⟩
  have h := (back (deep .bwd) (Nat.le_refl _)).2
  rw [List.drop_of_length_le (by rw [hl]; exact Nat.le_refl _)] at h
  have e : deep .fwd + 2 + deep .bwd + 1 = deep .fwd + deep .bwd + 3 := by omega
  rw [e] at h
  have hm : Route (run P X (deep .fwd + deep .bwd + 3)) (.home .fwd) (.node .bwd []) :=
    route_mono (run_mono' P X (by omega)) middle
  have hh : X.home = Pos.home := by rw [← hY]; rfl
  unfold Solved
  rw [hh]
  exact route_trans hm h

/-- Distance from the start in the two-tree puzzle. -/
def height (deep : Dir → Nat) : Pos → Nat
  | .home .fwd => 0
  | .node .fwd w => 1 + (deep .fwd - w.length)
  | .node .bwd w => deep .fwd + 2 + w.length
  | .home .bwd => deep .fwd + deep .bwd + 3

/-- **Exact cost from both ends**, and no player of any kind does better. -/
theorem both_ends_cost (deep : Dir → Nat) :
    Enough BothEnds (TwoTrees deep) (deep .fwd + deep .bwd + 3) ∧
    ∀ (P : Player Pos) (X : Puzzle Pos) (K : Nat), TwoTrees deep X →
      Solved X (run P X K) → deep .fwd + deep .bwd + 3 ≤ K := by
  refine ⟨⟨meet (deep .fwd), meet_searches _, meet_solves deep⟩, ?_⟩
  rintro P X K ⟨hid, hl, rfl⟩ hs
  refine at_least_length (two deep fun d => some (hid d)) (height deep) _ rfl rfl ?_ P K hs
  intro a b hb
  have hb : b ∈ twoMoves deep (fun d => some (hid d)) .fwd a := hb
  have h1 := hl .fwd
  have h2 := hl .bwd
  cases a with
  | home x =>
    cases b with
    | home y => exact absurd hb home_two_home
    | node y w =>
      rw [node_two_home] at hb
      obtain ⟨rfl, rfl, h⟩ := hb
      have := Option.some.inj h
      subst this
      simp only [height]; omega
  | node x v =>
    cases b with
    | home y =>
      rw [home_two_node] at hb
      obtain ⟨h, rfl, h'⟩ := hb
      have := Option.some.inj h'
      subst this
      cases y with
      | fwd => exact absurd rfl h
      | bwd => simp only [height]; omega
    | node y w =>
      rw [node_two_node] at hb
      rcases hb with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, h, c, rfl⟩⟩ | ⟨h, rfl, h', c, rfl⟩
      · simp [height, Dir.opp]; omega
      · simp only [height, List.length_cons]; omega
      · cases y with
        | fwd => exact absurd rfl h
        | bwd => simp only [height, List.length_cons]; omega
end Trees

/-! ## Part 6. No list of methods is complete

Two full trees of depth `q` stand root outward. The start is the root of the
first and the goal is the root of the second. One unknown end of the first tree
leads to one unknown end of the second.
-/

section Link

/-- Moves of the linked-trees puzzle in direction `d`. `none` has no link. -/
def linkMoves (q : Nat) (h : Option (Dir → List Bool)) (d : Dir) : Pos → List Pos
  | .home _ => []
  | .node e w =>
    if e = d then
      (if w.length < q then [.node d (false :: w), .node d (true :: w)] else []) ++
      (match h with
        | some g => if w = g d then [.node d.opp (g d.opp)] else []
        | none => [])
    else match w with
      | [] => []
      | _ :: u => if u.length < q then [.node e u] else []

theorem home_link {q h d e x} : ¬ Pos.home x ∈ linkMoves q h d (.node e w) := by
  simp only [linkMoves]
  by_cases h1 : e = d
  · simp only [h1, if_true, List.mem_append]
    rintro (h2 | h2)
    · split at h2 <;> simp at h2
    · cases h with
      | none => simp at h2
      | some g => simp only at h2; split at h2 <;> simp at h2
  · simp only [h1, if_false]
    cases w with
    | nil => simp
    | cons c u => simp only; split <;> simp

theorem node_link {q h d e w x u} : Pos.node x u ∈ linkMoves q h d (.node e w) ↔
    (e = d ∧ ((x = d ∧ w.length < q ∧ ∃ c, u = c :: w) ∨
      (x = d.opp ∧ ∃ g, h = some g ∧ w = g d ∧ u = g d.opp))) ∨
    (e ≠ d ∧ x = e ∧ u.length < q ∧ ∃ c, w = c :: u) := by
  simp only [linkMoves]
  by_cases h1 : e = d
  · simp only [h1, if_true, List.mem_append, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    apply or_congr
    · by_cases h2 : w.length < q
      · simp only [h2, if_true]
        constructor
        · intro h
          simp only [List.mem_cons, Pos.node.injEq, List.not_mem_nil, or_false] at h
          rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
          · exact ⟨h, trivial, _, h'⟩
          · exact ⟨h, trivial, _, h'⟩
        · rintro ⟨rfl, _, c, rfl⟩
          cases c <;> simp
      · simp [h2]
    · cases h with
      | none => simp
      | some g =>
        simp only [Option.some.injEq, exists_eq_left']
        by_cases h2 : w = g d
        · simp [h2]
        · simp [h2]
  · simp only [h1, if_false, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    cases w with
    | nil => simp
    | cons c v =>
      simp only
      by_cases h2 : v.length < q
      · simp only [h2, if_true, List.mem_singleton, Pos.node.injEq, List.cons.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, h2, c, rfl, rfl⟩
        · rintro ⟨rfl, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩
      · simp only [h2, if_false, List.not_mem_nil, false_iff]
        rintro ⟨_, h3, _, h4⟩
        rw [(List.cons.inj h4).2] at h2
        exact h2 h3

def link (q : Nat) (h : Option (Dir → List Bool)) : Puzzle Pos where
  moves := linkMoves q h
  home := fun d => .node d []
  agree := by
    intro a b
    cases a with
    | home x =>
      cases b with
      | home y => simp [linkMoves]
      | node y w =>
        constructor
        · intro h'; simp [linkMoves] at h'
        · intro h'; exact absurd h' home_link
    | node x v =>
      cases b with
      | home y =>
        constructor
        · intro h'; exact absurd h' home_link
        · intro h'; simp [linkMoves] at h'
      | node y w =>
        rw [node_link, node_link]
        cases x <;> cases y <;> simp [Dir.opp, and_comm]

theorem link_moves (q h d v) : (link q h).moves d v = linkMoves q h d v := rfl

/-- **Every finite list is beaten.** If the methods on a list together make fewer
than `2^q` looks, some linked-trees puzzle of depth `q` is solved by none of
them. They may look anywhere, in both directions, and think as long as they
like. -/
theorem all_beaten (q : Nat) (Ps : List (Player Pos)) (K : Nat) (h : Ps.length * K < 2 ^ q) :
    ∃ g : Dir → List Bool, (∀ d, (g d).length = q) ∧
      ∀ P ∈ Ps, ¬ Solved (link q (some g)) (run P (link q (some g)) K) := by
  let A : List Pos := Ps.bind fun P => (asked (run P (link q none) K)).map Prod.fst
  have hA : A.length = Ps.length * K := by
    have : ∀ L : List (Player Pos),
        (L.bind fun P => (asked (run P (link q none) K)).map Prod.fst).length = L.length * K := by
      intro L
      induction L with
      | nil => simp
      | cons P L ih =>
        rw [List.bind_cons, List.length_append, ih, List.length_map, length_asked,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact this Ps
  have free : ∀ d, ∃ w : List Bool, w.length = q ∧ Pos.node d w ∉ A := by
    intro d
    apply Classical.byContradiction
    intro hn
    have hsub : ∀ x ∈ (level q).map (Pos.node d), x ∈ A := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      apply Classical.byContradiction
      intro h'
      exact hn ⟨w, (mem_level q w).1 hw, h'⟩
    have hnod : ((level q).map (Pos.node d)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (Pos.node.inj e).2) (nodup_level q)
    have := length_le_of_subset _ A hnod hsub
    rw [List.length_map, length_level, hA] at this
    omega
  obtain ⟨b, hb, hb'⟩ := free .fwd
  obtain ⟨c, hc, hc'⟩ := free .bwd
  let g : Dir → List Bool := fun d => match d with | .fwd => b | .bwd => c
  have hg : ∀ d, Pos.node d (g d) ∉ A := by
    intro d; cases d
    · exact hb'
    · exact hc'
  have hlen : ∀ d, (g d).length = q := by
    intro d; cases d
    · exact hb
    · exact hc
  refine ⟨g, hlen, ?_⟩
  intro P hP hs
  have same := run_agree P (link q (some g)) (link q none) K (by
    intro x hx
    obtain ⟨v, d⟩ := x
    simp only [Puzzle.answer, link_moves]
    cases v with
    | home y => rfl
    | node e w =>
      simp only [linkMoves]
      by_cases h1 : e = d
      · have : ¬ w = g d := by
          intro h2
          apply hg d
          exact List.mem_bind.2 ⟨P, hP, List.mem_map.2 ⟨_, hx, by rw [h1, h2]⟩⟩
        simp [h1, this]
      · simp [h1])
  rw [same] at hs
  have stays : ∀ a z, Route (run P (link q none) K) a z → (∃ w, a = .node .fwd w) →
      ∃ w, z = .node .fwd w := by
    intro a z hr
    induction hr with
    | refl => exact id
    | @step y z _ hs ih =>
      intro ha
      obtain ⟨w, rfl⟩ := ih ha
      have hm := shown_true hs
      rw [link_moves] at hm
      cases z with
      | home x => exact absurd hm home_link
      | node x u =>
        rw [node_link] at hm
        rcases hm with ⟨_, ⟨h1, _⟩ | ⟨_, _, h1, _⟩⟩ | ⟨h1, _⟩
        · exact ⟨u, by rw [h1]⟩
        · exact absurd h1 (by simp)
        · exact absurd rfl h1
  obtain ⟨w, hw⟩ := stays _ _ hs ⟨[], rfl⟩
  exact absurd hw (by simp [link])

/-- The solution of the linked-trees puzzle. -/
def way (q : Nat) (g : Dir → List Bool) (i : Nat) : Pos :=
  if i ≤ q then .node .fwd ((g .fwd).drop (q - i)) else .node .bwd ((g .bwd).drop (i - q - 1))

theorem way_move (q : Nat) (g : Dir → List Bool) (hg : ∀ d, (g d).length = q) (i : Nat)
    (hi : i < 2 * q + 1) : way q g (i + 1) ∈ (link q (some g)).moves .fwd (way q g i) := by
  rw [link_moves]
  by_cases h1 : i + 1 ≤ q
  · have h2 : i ≤ q := by omega
    simp only [way, h1, h2, if_true]
    rw [node_link]
    obtain ⟨c, hc⟩ := drop_cons (g .fwd) (q - (i + 1)) (by rw [hg]; omega)
    rw [show q - (i + 1) + 1 = q - i by omega] at hc
    exact Or.inl ⟨rfl, Or.inl ⟨rfl, by rw [List.length_drop, hg]; omega, c, hc⟩⟩
  · by_cases h2 : i ≤ q
    · have h3 : i = q := by omega
      subst h3
      simp only [way, h1, h2, if_true, if_false]
      rw [node_link]
      exact Or.inl ⟨rfl, Or.inr ⟨rfl, g, rfl, by simp, by
        rw [show i + 1 - i - 1 = 0 by omega]; rfl⟩⟩
    · simp only [way, h1, h2, if_false]
      rw [node_link]
      obtain ⟨c, hc⟩ := drop_cons (g .bwd) (i - q - 1) (by rw [hg]; omega)
      rw [show i - q - 1 + 1 = i + 1 - q - 1 by omega] at hc
      exact Or.inr ⟨by simp, rfl, by rw [List.length_drop, hg]; omega, c, hc⟩

theorem way_start (q : Nat) (g : Dir → List Bool) (hg : ∀ d, (g d).length = q) :
    way q g 0 = .node .fwd [] := by
  simp only [way, Nat.zero_le, if_true, Nat.sub_zero]
  rw [List.drop_of_length_le (by rw [hg]; exact Nat.le_refl _)]

theorem way_goal (q : Nat) (g : Dir → List Bool) (hg : ∀ d, (g d).length = q) (i : Nat)
    (hi : 2 * q + 1 ≤ i) : way q g i = .node .bwd [] := by
  have : ¬ i ≤ q := by omega
  simp only [way, this, if_false]
  rw [List.drop_of_length_le (by rw [hg]; omega)]

/-- **No list of methods is complete.** Let `M 0, M 1, M 2, ...` be any endless
list of methods, where `M i q` is how method `i` plays puzzles of size `q`. There
are one further method `N`, which searches forward from the start, and one puzzle
`X q` of each size such that `N` solves `X q` in `2q + 1` looks, while for every
`i ≤ q` method `i` fails on `X q` with any number `K` of looks for which
`(q + 1) K < 2^q`. -/
theorem no_complete_list (M : Nat → Nat → Player Pos) :
    ∃ (N : Nat → Player Pos) (X : Nat → Puzzle Pos), ∀ q,
      Obeys (OneEnd .fwd) (N q) (X q) ∧
      Solved (X q) (run (N q) (X q) (2 * q + 1)) ∧
      ∀ i, i ≤ q → ∀ K, (q + 1) * K < 2 ^ q → ¬ Solved (X q) (run (M i q) (X q) K) := by
  have pick : ∀ q, ∃ g : Dir → List Bool, (∀ d, (g d).length = q) ∧
      ∀ P ∈ (List.range (q + 1)).map (fun i => M i q),
        ¬ Solved (link q (some g)) (run P (link q (some g)) ((2 ^ q - 1) / (q + 1))) := by
    intro q
    apply all_beaten
    rw [List.length_map, List.length_range]
    have h1 := Nat.mul_div_le (2 ^ q - 1) (q + 1)
    have h2 : 0 < 2 ^ q := Nat.pos_pow_of_pos q (by omega)
    omega
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice pick
  refine ⟨fun q => byHeart (way q (g q)), fun q => link q (some (g q)), ?_⟩
  intro q
  have hl := (hg q).1
  refine ⟨?_, ?_, ?_⟩
  · apply byHeart_obeys _ _ (2 * q + 1) (way_start q _ hl)
    · intro i hi
      rw [way_goal q _ hl i hi, way_goal q _ hl _ (Nat.le_refl _)]
    · exact fun i hi => way_move q _ hl i hi
  · exact byHeart_solves _ _ _ (way_start q _ hl) (way_goal q _ hl _ (Nat.le_refl _))
      (fun i hi => way_move q _ hl i hi)
  · intro i hi K hK hs
    apply (hg q).2 (M i q) (List.mem_map.2 ⟨i, by rw [List.mem_range]; omega, rfl⟩)
    apply solved_mono _ hs
    intro e he
    exact run_mono' _ _ ((Nat.le_div_iff_mul_le (by omega)).2 (by
      rw [Nat.mul_comm]; omega)) e he

/-- The solution of every linked-trees puzzle has `2q + 1` moves at least, so `N`
above is the best possible. -/
theorem link_length (q : Nat) (g : Dir → List Bool) (hg : ∀ d, (g d).length = q)
    (P : Player Pos) (K : Nat) (hs : Solved (link q (some g)) (run P (link q (some g)) K)) :
    2 * q + 1 ≤ K := by
  refine at_least_length (link q (some g)) (fun v => match v with
    | .node .fwd w => w.length
    | .node .bwd w => 2 * q + 1 - w.length
    | .home _ => 0) _ rfl rfl ?_ P K hs
  intro a b hb
  rw [link_moves] at hb
  have h1 := hg .fwd
  have h2 := hg .bwd
  cases a with
  | home x => simp [linkMoves] at hb
  | node x v =>
    cases b with
    | home y => exact absurd hb home_link
    | node y w =>
      rw [node_link] at hb
      rcases hb with ⟨rfl, ⟨rfl, _, c, rfl⟩ | ⟨rfl, g', hg', rfl, rfl⟩⟩ | ⟨h, rfl, _, c, rfl⟩
      · simp
      · have := Option.some.inj hg'
        subst this
        simp only [Dir.opp]; omega
      · cases y with
        | fwd => exact absurd rfl h
        | bwd => simp only [List.length_cons]; omega

end Link

#print axioms at_least_length
#print axioms one_for_a_list
#print axioms one_for_all_listed
#print axioms plain_solves
#print axioms one_end_cost
#print axioms both_ends_cost
#print axioms all_beaten
#print axioms no_complete_list
end SolvingMethods
