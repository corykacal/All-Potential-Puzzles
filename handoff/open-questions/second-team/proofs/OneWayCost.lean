-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# What one-way moves cost

A one-way puzzle has positions, moves between them (a move from p to q need not have a move from q
back to p), a start and a goal. A machine of solid parts alone can run every motion backwards, so
its moves form a symmetric relation on its configurations. This file compares the two.

What is proved here (all checked by Lean, core only):

* `no_trap`. In a system whose moves can all be run backwards, if the start reaches the goal then
  every configuration that the start reaches still reaches the goal. So such a system has no trap.
* `trap_lost`. Suppose a symmetric machine shows every position that a puzzle reaches, is solvable,
  and lets a configuration reach the goal only if its shown position can reach the goal in the
  puzzle. Then the puzzle has no trap. So a trap is something that solids alone cannot copy.
* The history machine `HStep`. Its configurations are recorded plays of at most `T` moves. A move
  records one more legal move or removes the newest one. `history_reach` and `history_lift`: the
  positions shown after `n` moves of the machine are exactly those that the puzzle reaches in some
  `k ≤ n`, `k ≤ T` moves, and every play of the puzzle with at most `T` moves is played by the
  machine with the same number of moves. So the reachable positions within `T` moves and the
  shortest solutions are those of the puzzle. `history_record` and `history_moves`: at every moment
  the record is a legal play of the puzzle, and each move adds one legal move or takes back the
  newest one.
* `layered_wrong`. The plain layered copy (position, time) with undirected moves is wrong: in the
  puzzle with moves s to a, b to a, b to c it reaches c, which the puzzle never reaches.
* `pruned_sound` and `pruned_complete`. If one keeps the copy (q, t) only when q is reached in
  exactly t moves, then a counter with values 0 to T is enough hidden memory for the same reachable
  positions and the same shortest solutions, and every play of at most T moves can be played.
* `sat_same`. Keep layers 0 to L - 1 exact and one top layer L for every reachable position, with L
  at least the largest distance from the start. Then a counter with values 0 to L is enough hidden
  memory for plays of every length: for every n the machine reaches a goal within n moves exactly
  when the puzzle does, and every play of the puzzle is played move for move (`sat_complete`).
* `faithful_needs_history`. Call a machine faithful if, for every play of the machine, cancelling
  each taken-back move against the same move made just before it leaves only moves made. In a
  faithful machine two different plays of the puzzle that are both played forward never end in the
  same configuration. So a faithful machine needs at least as many configurations as there are
  plays. `history_faithful`: the history machine is faithful, so it is the smallest faithful
  machine up to this count. `pruned_not_faithful`: the pruned layered machine is not.
* `apart`. If exact shortest lengths are kept, a configuration reached with n shown moves is never
  one move away from a configuration whose position needs more than n + 1 moves in the puzzle.
  This gives the lower bound on hidden memory in the note one_way_cost.md.
* `ratchet3_iff`, `ratchet3_project`, `ratchet3_lift`. One wheel with three stops that turns only
  forward, coupled so that every move of the puzzle turns it one stop forward and every reverse
  turns it one stop back, turns the symmetric solid machine into the puzzle itself, for all one-way
  moves at once. `ratchet2_fails`: a wheel with two stops cannot do this, because one stop forward
  and one stop back are the same.
* `falls_bounded`. If every solid move keeps a potential and every fall lowers it, a play has at
  most as many falls as the starting potential. A part that only falls gives only finitely many
  one-way events.

What is not proved here: the complexity statements (Reingold, Savitch, reversible simulation of
deterministic space), the count of plays as a number, and any geometry of parts. See the note.
-/

namespace OneWayCost

universe u v

/-! ## Walks -/

/-- `Walk R a n b`: a walk of `n` steps of the relation `R` from `a` to `b`. -/
inductive Walk {C : Type u} (R : C → C → Prop) : C → Nat → C → Prop
  | refl (a : C) : Walk R a 0 a
  | tail {a b c : C} {n : Nat} : Walk R a n b → R b c → Walk R a (n + 1) c

section walks

variable {C : Type u} {R : C → C → Prop}

theorem Walk.head {a b c : C} {n : Nat} (h : R a b) (w : Walk R b n c) :
    Walk R a (n + 1) c := by
  induction w with
  | refl => exact Walk.tail (Walk.refl a) h
  | tail _ r ih => exact Walk.tail ih r

theorem Walk.trans {a b c : C} {m n : Nat} (v : Walk R a m b) (w : Walk R b n c) :
    Walk R a (m + n) c := by
  induction w with
  | refl => exact v
  | tail _ r ih => exact Walk.tail ih r

theorem Walk.reverse (symm : ∀ x y, R x y → R y x) {a b : C} {n : Nat}
    (w : Walk R a n b) : Walk R b n a := by
  induction w with
  | refl => exact Walk.refl _
  | tail _ r ih => exact Walk.head (symm _ _ r) ih

/-- `SolvIn R a goal n`: some configuration satisfying `goal` is reached from `a` in at most `n`
steps. -/
def SolvIn (R : C → C → Prop) (a : C) (goal : C → Prop) (n : Nat) : Prop :=
  ∃ m b, m ≤ n ∧ Walk R a m b ∧ goal b

end walks

/-! ## No traps in symmetric systems -/

section traps

variable {C : Type u} {Q : Type v}

/-- In a system whose moves can all be run backwards, every configuration reached from the start
can still reach the goal, if the start can: go back to the start and then on to the goal. -/
theorem no_trap {H : C → C → Prop} (symm : ∀ x y, H x y → H y x) {s g x : C} {m n : Nat}
    (solve : Walk H s m g) (reach : Walk H s n x) : Walk H x (n + m) g :=
  (reach.reverse symm).trans solve

/-- A trap of a puzzle: a position reached from the start from which no goal can be reached. -/
def Trap (E : Q → Q → Prop) (s : Q) (goal : Q → Prop) (q : Q) : Prop :=
  (∃ n, Walk E s n q) ∧ ¬ ∃ g n, goal g ∧ Walk E q n g

/-- A symmetric machine that shows every reachable position of the puzzle, is solvable, and lets a
configuration reach a goal only when its shown position can reach a goal in the puzzle, belongs to
a puzzle without traps. -/
theorem trap_lost {H : C → C → Prop} (symm : ∀ x y, H x y → H y x)
    {E : Q → Q → Prop} {view : C → Q} {c0 : C} {s : Q} {goal : Q → Prop}
    (reflects : ∀ c, (∃ g n, goal (view g) ∧ Walk H c n g) → ∃ g n, goal g ∧ Walk E (view c) n g)
    (complete : ∀ q n, Walk E s n q → ∃ c m, Walk H c0 m c ∧ view c = q)
    (solvable : ∃ g n, goal (view g) ∧ Walk H c0 n g) :
    ¬ ∃ q, Trap E s goal q := by
  intro ⟨q, ⟨n, hq⟩, hno⟩
  obtain ⟨c, m, hc, hcq⟩ := complete q n hq
  obtain ⟨g, k, hg, hw⟩ := solvable
  have back := no_trap symm hw hc
  apply hno
  rw [← hcq]
  exact reflects c ⟨g, m + k, hg, back⟩

end traps

/-! ## The history machine -/

section history

variable {Q : Type u} (E : Q → Q → Prop) (s : Q) (T : Nat)

/-- The position at the end of a recorded play. A play is stored newest position first. -/
def top (s : Q) : List Q → Q
  | [] => s
  | q :: _ => q

/-- A legal play: each recorded position is reached by a legal move from the one before it. -/
inductive Play : List Q → Prop
  | nil : Play []
  | cons {h : List Q} {q : Q} : Play h → E (top s h) q → Play (q :: h)

/-- Record one more legal move, while fewer than `T` moves are recorded. -/
def Push (h h' : List Q) : Prop := ∃ q, h' = q :: h ∧ E (top s h) q ∧ h.length < T

/-- A move of the history machine: record one more move, or take back the newest one. -/
def HStep (h h' : List Q) : Prop := Push E s T h h' ∨ Push E s T h' h

variable {E s T}

theorem hstep_symm (h h' : List Q) : HStep E s T h h' → HStep E s T h' h
  | .inl p => .inr p
  | .inr p => .inl p

/-- Every record that the machine reaches is a legal play of at most `T` moves, and it is not longer
than the number of machine moves made. -/
theorem history_record {n : Nat} {h : List Q} (w : Walk (HStep E s T) [] n h) :
    Play E s h ∧ h.length ≤ T ∧ h.length ≤ n := by
  induction w with
  | refl => exact ⟨Play.nil, Nat.zero_le _, Nat.le_refl _⟩
  | @tail a b n _ st ih =>
    obtain ⟨pl, hT, hn⟩ := ih
    rcases st with ⟨q, rfl, e, lt⟩ | ⟨q, rfl, _, lt⟩
    · refine ⟨Play.cons pl e, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
    · cases pl with
      | cons pl' _ =>
        simp only [List.length_cons] at hn
        exact ⟨pl', Nat.le_of_lt lt, by omega⟩

/-- Every move of the machine either adds one legal move to the record or removes the newest one. -/
theorem history_moves {h h' : List Q} (st : HStep E s T h h') :
    (∃ q, h' = q :: h ∧ E (top s h) q) ∨ (∃ q, h = q :: h') := by
  rcases st with ⟨q, e, m, _⟩ | ⟨q, e, _, _⟩
  · exact .inl ⟨q, e, m⟩
  · exact .inr ⟨q, e⟩

/-- A legal play of the puzzle is a walk of the puzzle from the start to its last position. -/
theorem play_walk {h : List Q} (pl : Play E s h) : Walk E s h.length (top s h) := by
  induction pl with
  | nil => exact Walk.refl s
  | cons _ e ih => exact Walk.tail ih e

/-- Every walk of the puzzle from the start is recorded by a legal play. -/
theorem walk_play {n : Nat} {q : Q} (w : Walk E s n q) :
    ∃ h, Play E s h ∧ h.length = n ∧ top s h = q := by
  induction w with
  | refl => exact ⟨[], Play.nil, rfl, rfl⟩
  | @tail b c n _ e ih =>
    obtain ⟨h, pl, hl, ht⟩ := ih
    refine ⟨c :: h, Play.cons pl (ht ▸ e), ?_, rfl⟩
    simp only [List.length_cons, hl]

/-- A legal play of at most `T` moves is reached by the machine in exactly as many moves. -/
theorem play_reach {h : List Q} (pl : Play E s h) (hT : h.length ≤ T) :
    Walk (HStep E s T) [] h.length h := by
  induction pl with
  | nil => exact Walk.refl []
  | @cons h q _ e ih =>
    simp only [List.length_cons] at hT
    exact Walk.tail (ih (by omega)) (.inl ⟨q, rfl, e, by omega⟩)

/-- Soundness of the history machine: a position shown after `n` moves is reached by the puzzle in
some number `k` of moves with `k ≤ n` and `k ≤ T`. -/
theorem history_reach {n : Nat} {h : List Q} (w : Walk (HStep E s T) [] n h) :
    ∃ k, k ≤ n ∧ k ≤ T ∧ Walk E s k (top s h) := by
  obtain ⟨pl, hT, hn⟩ := history_record w
  exact ⟨h.length, hn, hT, play_walk pl⟩

/-- Completeness of the history machine: a position that the puzzle reaches in `k ≤ T` moves is
shown by the machine after exactly `k` moves. -/
theorem history_lift {k : Nat} {q : Q} (w : Walk E s k q) (hk : k ≤ T) :
    ∃ h, Walk (HStep E s T) [] k h ∧ top s h = q := by
  obtain ⟨h, pl, hl, ht⟩ := walk_play w
  refine ⟨h, ?_, ht⟩
  have r := play_reach (T := T) pl (by omega)
  rw [hl] at r
  exact r

/-- For every bound `n ≤ T` the history machine reaches a goal in at most `n` moves exactly when
the puzzle does. So solvability within `T` moves and the length of a shortest solution are the
same, and so is the set of positions reached within `T` moves (take `goal` to be one position). -/
theorem history_same (goal : Q → Prop) {n : Nat} (hn : n ≤ T) :
    SolvIn (HStep E s T) [] (fun h => goal (top s h)) n ↔ SolvIn E s goal n := by
  constructor
  · intro ⟨m, h, hm, w, hg⟩
    obtain ⟨k, hk, _, wk⟩ := history_reach w
    exact ⟨k, top s h, by omega, wk, hg⟩
  · intro ⟨m, q, hm, w, hg⟩
    obtain ⟨h, wh, ht⟩ := history_lift (T := T) w (by omega)
    exact ⟨m, h, hm, wh, show goal (top s h) from ht ▸ hg⟩

end history

/-! ## The plain layered copy is wrong -/

section layered

/-- Four positions: 0 is the start s, 1 is a, 2 is b, 3 is c. Moves: s to a, b to a, b to c. -/
def e4 : Fin 4 → Fin 4 → Bool
  | 0, 1 => true
  | 2, 1 => true
  | 2, 3 => true
  | _, _ => false

def E4 (p q : Fin 4) : Prop := e4 p q = true

/-- The plain layered copy: a move p to q joins (p, t) and (q, t + 1) in both directions. -/
def LStep {Q : Type u} (E : Q → Q → Prop) (x y : Q × Nat) : Prop :=
  (E x.1 y.1 ∧ y.2 = x.2 + 1) ∨ (E y.1 x.1 ∧ x.2 = y.2 + 1)

/-- The set {s, a} holds the start and is closed under moves. This is checked by `decide`. -/
theorem closed4 : ∀ b c : Fin 4, (b = 0 ∨ b = 1) → e4 b c = true → (c = 0 ∨ c = 1) := by
  decide

theorem e4_reach {n : Nat} {q : Fin 4} (w : Walk E4 0 n q) : q = 0 ∨ q = 1 := by
  induction w with
  | refl => exact .inl rfl
  | tail _ e ih => exact closed4 _ _ ih e

/-- The layered copy reaches c at time 1 along (s,0), (a,1), (b,0), (c,1), but the puzzle never
reaches c. -/
theorem layered_wrong :
    Walk (LStep E4) (0, 0) 3 (3, 1) ∧ ¬ ∃ n, Walk E4 0 n 3 := by
  constructor
  · have h1 : LStep E4 (0, 0) (1, 1) := .inl ⟨rfl, rfl⟩
    have h2 : LStep E4 (1, 1) (2, 0) := .inr ⟨rfl, rfl⟩
    have h3 : LStep E4 (2, 0) (3, 1) := .inl ⟨rfl, rfl⟩
    exact Walk.tail (Walk.tail (Walk.tail (Walk.refl _) h1) h2) h3
  · intro ⟨n, w⟩
    rcases e4_reach w with h | h <;> exact absurd h (by decide)

end layered

/-! ## Pruned layers: a counter is enough when the layers are exact -/

section pruned

variable {Q : Type u} (E : Q → Q → Prop) (s : Q) (T : Nat)

/-- Forward move of the pruned layered machine: from (p, t) to (q, t + 1) along a move p to q,
only where p is reached from the start in exactly t moves and t + 1 ≤ T. -/
def PFwd (x y : Q × Nat) : Prop :=
  E x.1 y.1 ∧ y.2 = x.2 + 1 ∧ Walk E s x.2 x.1 ∧ y.2 ≤ T

/-- The pruned layered machine: forward moves and their reverses. -/
def PStep (x y : Q × Nat) : Prop := PFwd E s T x y ∨ PFwd E s T y x

variable {E s T}

theorem pstep_symm (x y : Q × Nat) : PStep E s T x y → PStep E s T y x
  | .inl p => .inr p
  | .inr p => .inl p

/-- Every copy (q, t) that the pruned machine reaches has q reached by the puzzle in exactly t
moves, with t at most the number of machine moves and at most T. -/
theorem pruned_sound {n : Nat} {x : Q × Nat} (w : Walk (PStep E s T) (s, 0) n x) :
    Walk E s x.2 x.1 ∧ x.2 ≤ n ∧ x.2 ≤ T := by
  induction w with
  | refl => exact ⟨Walk.refl s, Nat.le_refl _, Nat.zero_le _⟩
  | @tail b c n _ st ih =>
    obtain ⟨_, hn, _⟩ := ih
    rcases st with ⟨e, ht, wb, hT⟩ | ⟨_, ht, wc, _⟩
    · refine ⟨?_, by omega, hT⟩
      rw [ht]
      exact Walk.tail wb e
    · exact ⟨wc, by omega, by omega⟩

/-- Every walk of the puzzle of at most T moves is played by the pruned machine move for move. -/
theorem pruned_complete {t : Nat} {q : Q} (w : Walk E s t q) (hT : t ≤ T) :
    Walk (PStep E s T) (s, 0) t (q, t) := by
  induction w with
  | refl => exact Walk.refl _
  | @tail b c n wb e ih =>
    exact Walk.tail (ih (by omega)) (.inl ⟨e, rfl, wb, hT⟩)

/-- For every bound `n ≤ T` the pruned machine reaches a goal in at most `n` moves exactly when the
puzzle does. -/
theorem pruned_same (goal : Q → Prop) {n : Nat} (hn : n ≤ T) :
    SolvIn (PStep E s T) (s, 0) (fun x => goal x.1) n ↔ SolvIn E s goal n := by
  constructor
  · intro ⟨m, x, hm, w, hg⟩
    obtain ⟨wx, hx, _⟩ := pruned_sound w
    exact ⟨x.2, x.1, by omega, wx, hg⟩
  · intro ⟨m, q, hm, w, hg⟩
    exact ⟨m, (q, m), hm, pruned_complete w (by omega), hg⟩

end pruned

/-! ## Saturated layers: a counter up to the largest distance serves plays of every length -/

section saturated

variable {Q : Type u} (E : Q → Q → Prop) (s : Q) (L : Nat)

/-- The copy (p, t) is allowed when t < L and p is reached in exactly t moves, or t = L and p is
reached at all. -/
def Ok (p : Q) (t : Nat) : Prop := (t < L ∧ Walk E s t p) ∨ (t = L ∧ ∃ m, Walk E s m p)

/-- Forward move of the saturated machine: along a move p to q from an allowed copy, one layer up,
but never above the top layer L. -/
def SFwd (x y : Q × Nat) : Prop := E x.1 y.1 ∧ y.2 = min (x.2 + 1) L ∧ Ok E s L x.1 x.2

/-- The saturated machine: forward moves and their reverses. -/
def SStep (x y : Q × Nat) : Prop := SFwd E s L x y ∨ SFwd E s L y x

variable {E s L}

theorem ok_start : Ok E s L s 0 := by
  by_cases h : 0 < L
  · exact .inl ⟨h, Walk.refl s⟩
  · exact .inr ⟨by omega, 0, Walk.refl s⟩

theorem ok_next {p q : Q} {t : Nat} (h : Ok E s L p t) (e : E p q) : Ok E s L q (min (t + 1) L) := by
  rcases h with ⟨lt, w⟩ | ⟨eq, m, w⟩
  · by_cases h2 : t + 1 < L
    · have : min (t + 1) L = t + 1 := by omega
      rw [this]
      exact .inl ⟨h2, Walk.tail w e⟩
    · exact .inr ⟨by omega, t + 1, Walk.tail w e⟩
  · exact .inr ⟨by omega, m + 1, Walk.tail w e⟩

/-- Everything the saturated machine reaches is an allowed copy, with layer at most the number of
moves made and at most L. -/
theorem sat_sound {n : Nat} {x : Q × Nat} (w : Walk (SStep E s L) (s, 0) n x) :
    Ok E s L x.1 x.2 ∧ x.2 ≤ n ∧ x.2 ≤ L := by
  induction w with
  | refl => exact ⟨ok_start, Nat.le_refl _, Nat.zero_le _⟩
  | @tail b c n _ st ih =>
    obtain ⟨ok, hn, hL⟩ := ih
    rcases st with ⟨e, ht, _⟩ | ⟨_, ht, okc⟩
    · refine ⟨?_, by omega, by omega⟩
      rw [ht]
      exact ok_next ok e
    · have hc : c.2 ≤ L := by
        rcases okc with ⟨lt, _⟩ | ⟨eq, _⟩ <;> omega
      exact ⟨okc, by omega, hc⟩

/-- If every position that the puzzle reaches is reached within L moves, then a position shown after
n moves of the saturated machine is reached by the puzzle in at most n moves. -/
theorem sat_reach (ecc : ∀ q m, Walk E s m q → ∃ k, k ≤ L ∧ Walk E s k q)
    {n : Nat} {x : Q × Nat} (w : Walk (SStep E s L) (s, 0) n x) :
    ∃ k, k ≤ n ∧ Walk E s k x.1 := by
  obtain ⟨ok, hn, _⟩ := sat_sound w
  rcases ok with ⟨_, wx⟩ | ⟨eq, m, wx⟩
  · exact ⟨x.2, hn, wx⟩
  · obtain ⟨k, hk, wk⟩ := ecc _ _ wx
    exact ⟨k, by omega, wk⟩

/-- Every walk of the puzzle, of any length m, is played by the saturated machine move for move;
it ends in layer min m L. -/
theorem sat_complete {m : Nat} {q : Q} (w : Walk E s m q) :
    Walk (SStep E s L) (s, 0) m (q, min m L) := by
  induction w with
  | refl =>
    have : min 0 L = 0 := by omega
    rw [this]
    exact Walk.refl _
  | @tail b c n _ e ih =>
    have ok := (sat_sound ih).1
    have h : min (n + 1) L = min (min n L + 1) L := by omega
    rw [h]
    exact Walk.tail ih (.inl ⟨e, rfl, ok⟩)

/-- With L at least the largest distance of the puzzle, for every n the saturated machine reaches a
goal in at most n moves exactly when the puzzle does. Its hidden memory is one counter with values
0 to L, and it plays every play of the puzzle, of any length. -/
theorem sat_same (ecc : ∀ q m, Walk E s m q → ∃ k, k ≤ L ∧ Walk E s k q)
    (goal : Q → Prop) (n : Nat) :
    SolvIn (SStep E s L) (s, 0) (fun x => goal x.1) n ↔ SolvIn E s goal n := by
  constructor
  · intro ⟨m, x, hm, w, hg⟩
    obtain ⟨k, hk, wk⟩ := sat_reach ecc w
    exact ⟨k, x.1, by omega, wk, hg⟩
  · intro ⟨m, q, hm, w, hg⟩
    exact ⟨m, (q, min m L), hm, sat_complete w, hg⟩

end saturated

/-! ## Faithful machines need the whole history -/

section faithful

/-- A letter records one visible move: `true` for a move made, `false` for a move taken back,
and the move as a pair (from, to) of positions of the puzzle. -/
abbrev Letter (Q : Type v) := Bool × (Q × Q)

variable {C : Type u} {Q : Type v} [DecidableEq Q]

/-- One step of cancelling, with the stack newest first: a taken-back move cancels the same move
made just before it. -/
def cancel (acc : List (Letter Q)) (x : Letter Q) : List (Letter Q) :=
  if x.1 = false then
    match acc with
    | y :: rest => if y.1 = true ∧ y.2 = x.2 then rest else x :: acc
    | [] => [x]
  else x :: acc

variable (F : C → C → Prop) (view : C → Q)

/-- Plays of a machine whose moves are the forward moves `F` and their reverses, with the word of
visible letters, oldest first. -/
inductive MW : C → List (Letter Q) → C → Prop
  | nil (a : C) : MW a [] a
  | fwd {a b c : C} {w : List (Letter Q)} : F a b → MW b w c → MW a ((true, (view a, view b)) :: w) c
  | bwd {a b c : C} {w : List (Letter Q)} : F b a → MW b w c → MW a ((false, (view b, view a)) :: w) c

/-- Plays with forward moves only, with the list of visible moves. -/
inductive FW : C → List (Q × Q) → C → Prop
  | nil (a : C) : FW a [] a
  | fwd {a b c : C} {P : List (Q × Q)} : F a b → FW b P c → FW a ((view a, view b) :: P) c

/-- The machine is faithful from `c0` when every play, after cancelling, leaves only moves made. -/
def Faithful (c0 : C) : Prop :=
  ∀ w c, MW F view c0 w c → ∀ x ∈ w.foldl cancel [], x.1 = true

variable {F view}

omit [DecidableEq Q] in
theorem MW.append {a b c : C} {u v : List (Letter Q)} (p : MW F view a u b) (q : MW F view b v c) :
    MW F view a (u ++ v) c := by
  induction p with
  | nil => exact q
  | fwd f _ ih => exact MW.fwd f (ih q)
  | bwd f _ ih => exact MW.bwd f (ih q)

omit [DecidableEq Q] in
theorem FW.toMW {a b : C} {P : List (Q × Q)} (p : FW F view a P b) :
    MW F view a (P.map (fun e => (true, e))) b := by
  induction p with
  | nil => exact MW.nil _
  | fwd f _ ih => exact MW.fwd f ih

omit [DecidableEq Q] in
theorem FW.back {a b : C} {P : List (Q × Q)} (p : FW F view a P b) :
    MW F view b (P.reverse.map (fun e => (false, e))) a := by
  induction p with
  | nil => exact MW.nil _
  | @fwd a b c P f _ ih =>
    have one : MW F view b [(false, (view a, view b))] a := MW.bwd f (MW.nil a)
    have := MW.append ih one
    simpa [List.reverse_cons, List.map_append] using this

theorem fold_made (P : List (Q × Q)) (acc : List (Letter Q)) :
    (P.map (fun e => (true, e))).foldl cancel acc
      = (P.reverse.map (fun e => (true, e))) ++ acc := by
  induction P generalizing acc with
  | nil => rfl
  | cons e P ih =>
    simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.map_append,
      List.map_nil, List.append_assoc, List.singleton_append]
    rw [← ih]
    rfl

theorem fold_stuck (L : List (Q × Q)) (e : Q × Q) (acc : List (Letter Q)) :
    ∃ x r, (L.map (fun f => (false, f))).foldl cancel ((false, e) :: acc) = (false, x) :: r := by
  induction L generalizing e acc with
  | nil => exact ⟨e, acc, rfl⟩
  | cons f L ih =>
    simp only [List.map_cons, List.foldl_cons]
    have : cancel ((false, e) :: acc) (false, f) = (false, f) :: (false, e) :: acc := by
      simp [cancel]
    rw [this]
    exact ih f _

/-- If taking back the moves `L`, newest first, from a stack of moves made `X`, newest first,
leaves only moves made, then `L` is the newest part of `X`. -/
theorem fold_taken (L X : List (Q × Q))
    (all : ∀ x ∈ (L.map (fun f => (false, f))).foldl cancel (X.map (fun e => (true, e))),
      x.1 = true) :
    ∃ R, X = L ++ R := by
  induction L generalizing X with
  | nil => exact ⟨X, rfl⟩
  | cons f L ih =>
    simp only [List.map_cons, List.foldl_cons] at all
    cases X with
    | nil =>
      have h : cancel ([] : List (Letter Q)) (false, f) = [(false, f)] := by simp [cancel]
      rw [List.map_nil, h] at all
      obtain ⟨x, r, hx⟩ := fold_stuck L f []
      rw [hx] at all
      exact absurd (all _ (List.Mem.head _)) (by simp)
    | cons y X =>
      by_cases hy : y = f
      · subst hy
        have h : cancel ((true, y) :: X.map (fun e => (true, e))) (false, y)
            = X.map (fun e => (true, e)) := by simp [cancel]
        rw [List.map_cons, h] at all
        obtain ⟨R, hR⟩ := ih X all
        exact ⟨R, by rw [hR]; rfl⟩
      · have h : cancel ((true, y) :: X.map (fun e => (true, e))) (false, f)
            = (false, f) :: (true, y) :: X.map (fun e => (true, e)) := by
          simp [cancel, hy]
        rw [List.map_cons, h] at all
        obtain ⟨x, r, hx⟩ := fold_stuck L f _
        rw [hx] at all
        exact absurd (all _ (List.Mem.head _)) (by simp)

omit [DecidableEq Q] in
theorem prefix_both {X Y : List (Q × Q)} (h1 : ∃ R, X = Y ++ R) (h2 : ∃ R, Y = X ++ R) : X = Y := by
  obtain ⟨R, hR⟩ := h1
  obtain ⟨R', hR'⟩ := h2
  have l1 := congrArg List.length hR
  have l2 := congrArg List.length hR'
  simp only [List.length_append] at l1 l2
  have : R.length = 0 := by omega
  rw [List.length_eq_zero] at this
  rw [hR, this, List.append_nil]

/-- In a faithful machine, two plays of the puzzle that the machine plays forward from `c0` and that
end in the same configuration are the same play. So the machine has at least as many
configurations as the puzzle has plays that it plays forward. -/
theorem faithful_needs_history {c0 c : C} (fa : Faithful F view c0) {P P' : List (Q × Q)}
    (p : FW F view c0 P c) (p' : FW F view c0 P' c) : P = P' := by
  have key : ∀ {A B : List (Q × Q)}, FW F view c0 A c → FW F view c0 B c →
      ∃ R, A.reverse = B.reverse ++ R := by
    intro A B a b
    have w := MW.append a.toMW b.back
    have all := fa _ _ w
    rw [List.foldl_append, fold_made, List.append_nil] at all
    exact fold_taken B.reverse A.reverse all
  have := prefix_both (key p p') (key p' p)
  have := congrArg List.reverse this
  simpa only [List.reverse_reverse] using this

end faithful

/-! ## The history machine is faithful -/

section history_faithful

variable {Q : Type u} [DecidableEq Q] {E : Q → Q → Prop} {s : Q} {T : Nat}

/-- The stack of moves made that a record stands for, newest first. -/
def stackOf (s : Q) : List Q → List (Letter Q)
  | [] => []
  | q :: h => (true, (top s h, q)) :: stackOf s h

omit [DecidableEq Q] in
theorem stack_made (h : List Q) : ∀ x ∈ stackOf s h, x.1 = true := by
  induction h with
  | nil => intro x hx; cases hx
  | cons q h ih =>
    intro x hx
    cases hx with
    | head => rfl
    | tail _ hx => exact ih x hx

theorem history_fold {h h' : List Q} {w : List (Letter Q)}
    (p : MW (Push E s T) (top s) h w h') : w.foldl cancel (stackOf s h) = stackOf s h' := by
  induction p with
  | nil => rfl
  | @fwd a b c w f _ ih =>
    obtain ⟨q, rfl, _, _⟩ := f
    simp only [List.foldl_cons]
    have : cancel (stackOf s a) (true, (top s a, top s (q :: a))) = stackOf s (q :: a) := by
      simp [cancel, stackOf, top]
    rw [this]
    exact ih
  | @bwd a b c w f _ ih =>
    obtain ⟨q, rfl, _, _⟩ := f
    simp only [List.foldl_cons]
    have : cancel (stackOf s (q :: b)) (false, (top s b, top s (q :: b))) = stackOf s b := by
      simp [cancel, stackOf, top]
    rw [this]
    exact ih

/-- The history machine is faithful: every play of it cancels down to moves made. -/
theorem history_faithful : Faithful (Push E s T) (top s) ([] : List Q) := by
  intro w c p x hx
  have h := history_fold p
  simp only [stackOf] at h
  rw [h] at hx
  exact stack_made c x hx

end history_faithful

/-! ## The pruned layered machine is not faithful -/

section pruned_example

/-- Four positions: 0 is s, 1 is a, 2 is b, 3 is c. Moves: s to a, s to b, a to c, b to c. -/
def d4 : Fin 4 → Fin 4 → Bool
  | 0, 1 => true
  | 0, 2 => true
  | 1, 3 => true
  | 2, 3 => true
  | _, _ => false

def D4 (p q : Fin 4) : Prop := d4 p q = true

/-- Play s to a to c and then take back the move b to c: the machine lands on (b, 1). The word
does not cancel to moves made. -/
theorem pruned_not_faithful : ¬ Faithful (PFwd D4 0 2) (fun x : Fin 4 × Nat => x.1) (0, 0) := by
  intro fa
  have w01 : Walk D4 0 1 1 := Walk.tail (Walk.refl 0) rfl
  have w02 : Walk D4 0 1 2 := Walk.tail (Walk.refl 0) rfl
  have f1 : PFwd D4 0 2 (0, 0) (1, 1) := ⟨rfl, rfl, Walk.refl 0, by decide⟩
  have f2 : PFwd D4 0 2 (1, 1) (3, 2) := ⟨rfl, rfl, w01, by decide⟩
  have f3 : PFwd D4 0 2 (2, 1) (3, 2) := ⟨rfl, rfl, w02, by decide⟩
  have p := MW.fwd (view := fun x : Fin 4 × Nat => x.1) f1
    (MW.fwd f2 (MW.bwd f3 (MW.nil (2, 1))))
  have all := fa _ _ p (false, (2, 3)) (by decide)
  exact absurd all (by decide)

end pruned_example

/-! ## Keeping shortest lengths spreads the hidden copies -/

section apart

variable {C : Type u} {Q : Type v}

/-- A play of a machine counted by shown moves: moves that change the shown position count one,
hidden moves count zero. -/
inductive CW (H : C → C → Prop) (view : C → Q) : C → Nat → C → Prop
  | refl (a : C) : CW H view a 0 a
  | hidden {a b c : C} {n : Nat} : CW H view a n b → H b c → view c = view b → CW H view a n c
  | shown {a b c : C} {n : Nat} : CW H view a n b → H b c → view c ≠ view b → CW H view a (n + 1) c

/-- If no configuration over a position q can be reached with fewer than `d q` shown moves, then a
configuration reached with n shown moves is never next to a configuration over a position q with
`d q > n + 1`. -/
theorem spread {H : C → C → Prop} {view : C → Q} {c0 c y : C} {n : Nat} (d : Q → Nat)
    (dge : ∀ c n, CW H view c0 n c → d (view c) ≤ n) (hc : CW H view c0 n c) (hy : H c y) :
    d (view y) ≤ n + 1 := by
  by_cases e : view y = view c
  · have := dge y n (CW.hidden hc hy e); omega
  · exact dge y (n + 1) (CW.shown hc hy e)

/-- Two configurations are different if the first is reached with n shown moves and the second is
next to a configuration over a position at distance more than n + 1. -/
theorem apart {H : C → C → Prop} {view : C → Q} {c0 ci cj y : C} {n : Nat} (d : Q → Nat)
    (dge : ∀ c n, CW H view c0 n c → d (view c) ≤ n) (hi : CW H view c0 n ci) (hy : H cj y)
    (far : n + 1 < d (view y)) : ci ≠ cj := by
  intro e
  subst e
  have := spread d dge hi hy
  omega

/-- The family behind the memory lower bound: if for each j the configuration `c j` is reached
with 3 j + 1 shown moves and lies next to a configuration `y j` over a position at distance 3 j,
then all `c j` are different. -/
theorem spread_family {H : C → C → Prop} {view : C → Q} {c0 : C} (d : Q → Nat)
    (dge : ∀ c n, CW H view c0 n c → d (view c) ≤ n) (c y : Nat → C)
    (hc : ∀ j, CW H view c0 (3 * j + 1) (c j)) (hy : ∀ j, H (c j) (y j))
    (hd : ∀ j, d (view (y j)) = 3 * j) : ∀ i j, c i = c j → i = j := by
  intro i j e
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd e (apart d dge (hc i) (hy j) (by rw [hd j]; omega))
  · exact h
  · exact absurd e.symm (apart d dge (hc j) (hy i) (by rw [hd i]; omega))

end apart

/-! ## One ratchet with three stops makes every move one-way -/

section ratchet

variable {Q : Type u} (E : Q → Q → Prop)

/-- The solid machine with a wheel of three stops: a move p to q turns the wheel one stop forward,
and the same motion run backwards turns it one stop back. -/
def Solid3 (x y : Q × Fin 3) : Prop :=
  (E x.1 y.1 ∧ y.2 = x.2 + 1) ∨ (E y.1 x.1 ∧ x.2 = y.2 + 1)

/-- The pawl lets the wheel turn only forward. -/
def Ratchet3 (x y : Q × Fin 3) : Prop := Solid3 E x y ∧ y.2 = x.2 + 1

theorem solid3_symm (x y : Q × Fin 3) : Solid3 E x y → Solid3 E y x
  | .inl h => .inr h
  | .inr h => .inl h

/-- The same machine with a wheel of two stops. -/
def Solid2 (x y : Q × Fin 2) : Prop :=
  (E x.1 y.1 ∧ y.2 = x.2 + 1) ∨ (E y.1 x.1 ∧ x.2 = y.2 + 1)

def Ratchet2 (x y : Q × Fin 2) : Prop := Solid2 E x y ∧ y.2 = x.2 + 1

theorem fin3_not_both : ∀ a b : Fin 3, a = b + 1 → b = a + 1 → False := by decide

variable {E}

/-- With the pawl the allowed moves are exactly the moves of the puzzle, each turning the wheel
one stop forward. -/
theorem ratchet3_iff (x y : Q × Fin 3) : Ratchet3 E x y ↔ E x.1 y.1 ∧ y.2 = x.2 + 1 := by
  constructor
  · intro ⟨h, hy⟩
    rcases h with h | h
    · exact h
    · exact absurd (fin3_not_both _ _ h.2 hy) id
  · intro h
    exact ⟨.inl h, h.2⟩

theorem ratchet3_project {x y : Q × Fin 3} {n : Nat} (w : Walk (Ratchet3 E) x n y) :
    Walk E x.1 n y.1 := by
  induction w with
  | refl => exact Walk.refl _
  | tail _ r ih => exact Walk.tail ih ((ratchet3_iff _ _).1 r).1

theorem ratchet3_lift {p q : Q} {n : Nat} (w : Walk E p n q) (i : Fin 3) :
    ∃ j, Walk (Ratchet3 E) (p, i) n (q, j) := by
  induction w with
  | refl => exact ⟨i, Walk.refl _⟩
  | @tail b c n _ e ih =>
    obtain ⟨j, wj⟩ := ih
    exact ⟨j + 1, Walk.tail wj ((ratchet3_iff _ _).2 ⟨e, rfl⟩)⟩

/-- With a wheel of two stops the pawl cannot tell forward from back: the take-back of a move s to
a passes. -/
theorem ratchet2_fails {s a : Q} (e : E s a) : Ratchet2 E (a, 1) (s, 0) :=
  ⟨.inr ⟨e, (by decide : (1 : Fin 2) = 0 + 1)⟩, (by decide : (0 : Fin 2) = 1 + 1)⟩

end ratchet

/-! ## A part that only falls gives finitely many one-way events -/

section falls

variable {C : Type u}

/-- Plays made of solid moves `S` and falls `D`, counting the falls. -/
inductive Fall (S D : C → C → Prop) : C → Nat → C → Prop
  | refl (a : C) : Fall S D a 0 a
  | slide {a b c : C} {k : Nat} : Fall S D a k b → S b c → Fall S D a k c
  | drop {a b c : C} {k : Nat} : Fall S D a k b → D b c → Fall S D a (k + 1) c

/-- If solid moves keep the potential `U` and every fall lowers it, then the number of falls plus
the final potential is at most the starting potential. -/
theorem falls_bounded {S D : C → C → Prop} (U : C → Nat) (hS : ∀ x y, S x y → U y = U x)
    (hD : ∀ x y, D x y → U y < U x) {a b : C} {k : Nat} (p : Fall S D a k b) : k + U b ≤ U a := by
  induction p with
  | refl => omega
  | slide _ st ih => have := hS _ _ st; omega
  | drop _ st ih => have := hD _ _ st; omega

end falls

end OneWayCost

#print axioms OneWayCost.trap_lost
#print axioms OneWayCost.history_lift
#print axioms OneWayCost.history_same
#print axioms OneWayCost.pruned_same
#print axioms OneWayCost.sat_same
#print axioms OneWayCost.layered_wrong
#print axioms OneWayCost.faithful_needs_history
#print axioms OneWayCost.history_faithful
#print axioms OneWayCost.pruned_not_faithful
#print axioms OneWayCost.spread_family
#print axioms OneWayCost.ratchet3_lift
#print axioms OneWayCost.falls_bounded
