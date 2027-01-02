/-!
A box that opens exactly when the puzzle is solved.

Prepend `PlatesOnRods.lean` and `OneLatch.lean`.

A puzzle has positions, moves between them, a start and some goals. A move may be one-way. This file
turns every such puzzle into a box of loose solid blocks with a door. The door opens when the puzzle
is solved and at no other time. So any goal can be made into a door, and no extra moves are needed.

For puzzle readers.

* A sequential discovery box or a trick box opens when its parts stand in the right arrangement. The
  box of this file is such a box for any puzzle we like.
* A take-apart puzzle or a burr is solved when its first piece comes out. Here this piece is the
  door, and it slides out through a slot in the lid.
* A maze with an exit is solved when we stand at the exit. Its places are the positions, and the
  place at the exit is the goal.
* So arrangement, taking apart and exit are one kind of goal. Each of them is a set of positions, and
  a solution is a walk from the start into this set.
* Collectors call the number of moves that take out the first piece the level of a puzzle. The level
  of our box is the length of the shortest solution of the puzzle, counted in changes of the shown
  position.

What is proved:

* `goal_door`. For every number N of positions, from 3 on, there is one closed box with
  3 N^2 + 6 N - 6 solid parts that can be put together. For every puzzle with at most N positions and
  every set of goals its switches can be set such that the box opens exactly when the puzzle is
  solved. `Solved` says what this means. The door can be open exactly while the shown position is a
  goal. From every full arrangement with a closed door, the door can be opened after exactly k
  changes of the shown position if and only if the puzzle has a solution with k moves from the shown
  position to a goal. As long as nobody touches the door, the box is the puzzle, with the same numbers
  of moves between any two arrangements. A free door changes nothing either.
* `Solved.reach`. The same count from every arrangement, also if the door is open at first.
* `every_goal` and `fewest_alike`. Every finite puzzle with a start and goals is such a box. The
  fewest moves are the same, and the box never opens if and only if the puzzle has no solution.
* `stays_solved`. Suppose the house rules forbid to close the door, as with a latch. Then the count is
  the same, and a solved box stays solved. Without this rule the door can be closed again.
* `take_apart` and `level_alike`. The same number of parts makes a box that comes apart. The door is
  a whole plate. While it is open it can be lifted out of the box through one slot, and while it is
  closed it can't be lifted at all. So the door can leave after exactly k changes of the shown
  position if and only if the puzzle has a solution with k moves. `Apart` says what this means.
* `every_door`, `apart_iff` and `exit_iff`. This works for every puzzle that is written with short
  rules, and any shown piece can be the door. The plate of this piece can leave the box within k
  changes if and only if the piece can be brought to its open place within k changes.
* `exit_opens`. The box with a slot can be put together. The door goes in last and stays whole.
* `goal_switches_least`. A machine that plays all puzzles with N positions and all sets of goals needs
  at least N^2 switches. The box has exactly this number, one for every ordered pair of positions and
  one for every position.

How the door works. The box is the one of `OneLatch.lean` with more plates and rods. New are one goal
switch for every position and the door. One rod for every position u allows the open door and the
plate u of the left row together only if the goal switch of u is on. One more rod allows the open door
only while the latch is out. While the latch is out the left row is the one that we read, and only one
of its plates is on. So an open door means that the shown position is a goal. While the door is open
the latch can't go in, and so the position can't change. The closed door is never in the way. From
every arrangement the other parts can be put in order without a change of the shown position, and
after that the door can be opened if the position is a goal.

How the door leaves. The lid gets a slot, one cube wide, over the layer in which the open door stands.
The closed door stands beside it under the solid lid. The rods run through all plates, so the door
has to come off the rods. Its holes are open from below like the gaps of a comb. A rod that names the
door would still hold it if it stood in one of its upper places. But these places belong to the third
choice of its rule, and the third choice is the closed door. So while the door is open the rod is
down, and the door goes up freely. The slot is too narrow for every other plate and for the rods.

What was known. Hearn and Demaine, PSPACE-completeness of sliding-block puzzles and other problems
through the nondeterministic constraint logic model of computation (2005,
https://arxiv.org/abs/cs/0205005), show that moving one given part and reaching one given arrangement
are equally hard questions, for their graphs (Theorem 5 and Corollary 6) and for sliding blocks
(Theorem 15 and Corollary 16). Chen, Wang, Song and Bickel, Computational Design of High-level
Interlocking Puzzles (2022,
https://infoscience.epfl.ch/record/296639/files/high-level_interlocking_puzzles.pdf), define the level
in Section 3, and their method looks for puzzles of a high level. A targeted search found no source
for a box that opens exactly when a given puzzle is solved and keeps the number of moves. That is not a
proof that none exists.

What is not covered. The switches rest and the latch works by house rules, as in `OneLatch.lean`. The
parts slide in whole steps and never turn. Slides that leave the shown position alone are not counted,
so the level in the sense of collectors, who count every slide, is larger. Outside the box only the
straight shaft over the slot is modelled. The file does not say how a hand reaches the plates, and
friction is not treated. The size follows the number of positions.
-/

namespace GoalDoor
open PlatesOnRods OneLatch

variable {P V W H : Type} {n k : Nat}

/-! ### The machine with a door -/

/-- The shown parts of a box with a door. The works are the parts of `OneLatch.lean`, which play the
puzzle. To them come the door and one goal switch for every position. -/
inductive Front (n : Nat)
  | door
  | goal (u : Fin (n + 3))
  | old (x : Shown n)

/-- What the works say. -/
def works (s : Front n → Bool) (x : Shown n) : Bool := s (.old x)

/-- The legal states. -/
structure Guarded (s : Front n → Bool) : Prop where
  /-- The works are in order. -/
  legal : Legal (works s)
  /-- While the door is open, every position that is on in the left row is a goal. -/
  goal : s .door = true → ∀ u, s (.old (.left u)) = true → s (.goal u) = true
  /-- The door is open only while the latch is out. Then the left row is the one that we read. -/
  out : s .door = true → s (.old .latch) = false

/-- While the door is open, the machine shows a goal. -/
theorem Guarded.at_goal {s : Front n → Bool} (h : Guarded s) (on : s .door = true) :
    s (.goal (seen (works s))) = true :=
  h.goal on _ (h.legal.left (h.out on))

/-- A rule for the moves of pieces with two places. -/
abbrev Law (I : Type) := (I → Bool) → (I → Bool) → Prop

/-- **The house rules.** The works obey `law`, the goal switches stay as they are, and the door
obeys `D`. The first argument of `D` tells whether the door is open before the move, and the second
one whether it is open after the move. -/
def Rules (law : Law (Shown n)) (D : Bool → Bool → Prop) (s t : Front n → Bool) : Prop :=
  law (works s) (works t) ∧ (∀ u, t (.goal u) = s (.goal u)) ∧ D (s .door) (t .door)

/-- The door may be opened and closed. -/
def Free (_ _ : Bool) : Prop := True

/-- Nobody touches the door. -/
def Rest (a b : Bool) : Prop := b = a

/-- The door may be opened, and then it stays open. -/
def Stays (a b : Bool) : Prop := a = true → b = true

/-- The position that the machine shows. -/
def sight (name : Fin (n + 3) → P) (s : Front n → Bool) : P := reading name (works s)

/-- A state put together from the goal switches, the door and the works. -/
def front (τ : Fin (n + 3) → Bool) (d : Bool) (x : Shown n → Bool) : Front n → Bool
  | .door => d
  | .goal u => τ u
  | .old y => x y

theorem front_eq {s : Front n → Bool} {τ : Fin (n + 3) → Bool} {d : Bool}
    (goals : ∀ u, s (.goal u) = τ u) (door : s .door = d) : s = front τ d (works s) := by
  funext x
  cases x with
  | door => exact door
  | goal u => exact goals u
  | old x => rfl

section machine

variable {law : Law (Shown n)} {D : Bool → Bool → Prop} {name : Fin (n + 3) → P}
  {s t : Front n → Bool} {τ : Fin (n + 3) → Bool} {x y : Shown n → Bool}

/-- A play of the machine with a door is a play of its works. -/
theorem forget (p : Run (Moves (Rules law D) Guarded) (sight name) s k t) :
    Run (Moves law Legal) (reading name) (works s) k (works t) := by
  have part : ∀ {b c : Front n → Bool}, Moves (Rules law D) Guarded b c →
      works c = works b ∨ Moves law Legal (works b) (works c) := by
    intro b c ⟨hb, hc, ⟨i, hi, rest⟩, rule⟩
    cases i with
    | old x =>
      exact .inr ⟨hb.legal, hc.legal,
        ⟨x, hi, fun y hy => rest (.old y) (by simpa using hy)⟩, rule.1⟩
    | _ => exact .inl (funext fun y => rest (.old y) (by simp))
  induction p with
  | stay => exact .stay
  | still _ h e ih =>
    rcases part h with same | step
    · rw [same]
      exact ih
    · exact .still ih step e
  | turn _ h e ih =>
    rcases part h with same | step
    · exact absurd (congrArg (reading name) same) e
    · exact .turn ih step e

/-- With the door closed the works are on their own. -/
theorem shut_guarded (τ : Fin (n + 3) → Bool) (h : Legal x) : Guarded (front τ false x) :=
  ⟨h, fun e => absurd e (by simp [front]), fun e => absurd e (by simp [front])⟩

/-- A play of the works is a play of the machine with its door closed all the time. -/
theorem keep_shut (rest : D false false) (τ : Fin (n + 3) → Bool)
    (p : Run (Moves law Legal) (reading name) x k y) :
    Run (Moves (Rules law D) Guarded) (sight name) (front τ false x) k (front τ false y) := by
  have step : ∀ {b c : Shown n → Bool}, Moves law Legal b c →
      Moves (Rules law D) Guarded (front τ false b) (front τ false c) := by
    intro b c ⟨hb, hc, ⟨i, hi, same⟩, ok⟩
    refine ⟨shut_guarded τ hb, shut_guarded τ hc, ⟨.old i, hi, fun j hj => ?_⟩, ok,
      fun _ => rfl, rest⟩
    cases j with
    | old j => exact same j fun e => hj (by rw [e])
    | _ => rfl
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih (step h) e
  | turn _ h e ih => exact .turn ih (step h) e

/-- The door can always be closed. -/
theorem closes (refl : ∀ x, law x x) (d : D true false) (h : Guarded (front τ true x)) :
    Moves (Rules law D) Guarded (front τ true x) (front τ false x) := by
  refine ⟨h, shut_guarded τ h.legal, ⟨.door, by simp [front], fun j hj => ?_⟩, refl _,
    fun _ => rfl, d⟩
  cases j <;> first | rfl | exact absurd rfl hj

/-- The door can be opened when the state with the open door is legal. -/
theorem opens (refl : ∀ x, law x x) (d : D false true) (h : Guarded (front τ true x)) :
    Moves (Rules law D) Guarded (front τ false x) (front τ true x) := by
  refine ⟨shut_guarded τ h.legal, h, ⟨.door, by simp [front], fun j hj => ?_⟩, refl _,
    fun _ => rfl, d⟩
  cases j <;> first | rfl | exact absurd rfl hj

/-- At a goal the works can be put in order, and then the door can be open. -/
theorem calm_open {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u : Fin (n + 3)} (on : τ u = true) :
    Guarded (front τ true (calm σ u)) := by
  refine ⟨calm_legal σ u, fun _ v hv => ?_, fun _ => rfl⟩
  have e : v = u := only_iff.1 hv
  rw [e]
  exact on

end machine

/-- The works with the rule `law` are the puzzle `Z` when their switches stand as `σ` says. By
`latch_plays` and `free_plays` this is so with the latch, and without it for the puzzle with every
move made reversible. -/
def Works (law : Law (Shown n)) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P)
    (Z : Puzzle P) : Prop :=
  ∀ {s t : Shown n → Bool}, Legal s → Legal t → Set σ s → Set σ t → ∀ k,
    (Run (Moves law Legal) (reading name) s k t ↔ Z.Route (reading name s) k (reading name t))

/-- All switches stand as `σ` and `τ` say. -/
def Tuned (σ : Fin (n + 3) → Fin (n + 2) → Bool) (τ : Fin (n + 3) → Bool) (s : Front n → Bool) :
    Prop :=
  Set σ (works s) ∧ ∀ u, s (.goal u) = τ u

open Classical in
/-- The goal switches for a set of goals. -/
noncomputable def marks (name : Fin (n + 3) → P) (goal : P → Prop) (u : Fin (n + 3)) : Bool :=
  decide (goal (name u))

open Classical in
theorem marks_iff {name : Fin (n + 3) → P} {goal : P → Prop} {u : Fin (n + 3)} :
    marks name goal u = true ↔ goal (name u) := decide_eq_true_iff _

section machine

variable {law : Law (Shown n)} {D : Bool → Bool → Prop} {σ : Fin (n + 3) → Fin (n + 2) → Bool}
  {τ : Fin (n + 3) → Bool} {name : Fin (n + 3) → P} {Z : Puzzle P} {goal : P → Prop}
  {s t : Front n → Bool}

/-- Every play is a solution, whatever the door does. -/
theorem play_route (plays : Works law σ name Z) (hs : Guarded s) (ht : Guarded t)
    (sσ : Tuned σ τ s) (tσ : Tuned σ τ t)
    (p : Run (Moves (Rules law D) Guarded) (sight name) s k t) :
    Z.Route (sight name s) k (sight name t) :=
  (plays hs.legal ht.legal sσ.1 tσ.1 k).1 (forget p)

/-- **With the door closed the machine is the puzzle.** The door is no help and no trouble. -/
theorem shut_plays (plays : Works law σ name Z) (rest : D false false) (hs : Guarded s)
    (ht : Guarded t) (sσ : Tuned σ τ s) (tσ : Tuned σ τ t) (sd : s .door = false)
    (td : t .door = false) (k : Nat) :
    Run (Moves (Rules law D) Guarded) (sight name) s k t ↔
      Z.Route (sight name s) k (sight name t) := by
  refine ⟨play_route plays hs ht sσ tσ, fun r => ?_⟩
  have p := keep_shut (D := D) rest τ ((plays hs.legal ht.legal sσ.1 tσ.1 k).2 r)
  rw [← front_eq sσ.2 sd, ← front_eq tσ.2 td] at p
  exact p

/-- **With a free door the machine is the puzzle**, from every state to every state. -/
theorem free_door (refl : ∀ x, law x x) (plays : Works law σ name Z) (hs : Guarded s)
    (ht : Guarded t) (sσ : Tuned σ τ s) (tσ : Tuned σ τ t) (k : Nat) :
    Run (Moves (Rules law Free) Guarded) (sight name) s k t ↔
      Z.Route (sight name s) k (sight name t) := by
  refine ⟨play_route plays hs ht sσ tσ, fun r => ?_⟩
  have p := keep_shut (D := Free) trivial τ ((plays hs.legal ht.legal sσ.1 tσ.1 k).2 r)
  have first : Run (Moves (Rules law Free) Guarded) (sight name) s 0
      (front τ false (works s)) := by
    cases d : s .door with
    | false =>
      have e := front_eq sσ.2 d
      exact cast (congrArg (Run _ _ s 0) e) (Run.stay (a := s))
    | true =>
      have e := front_eq sσ.2 d
      have q := closes (D := Free) refl trivial (e ▸ hs)
      rw [← e] at q
      exact .one q rfl
  have last : Run (Moves (Rules law Free) Guarded) (sight name) (front τ false (works t)) 0 t := by
    cases d : t .door with
    | false =>
      have e := front_eq tσ.2 d
      exact cast (congrArg (Run _ _ _ 0) e.symm) (Run.stay (a := front τ false (works t)))
    | true =>
      have e := front_eq tσ.2 d
      have q := opens (D := Free) refl trivial (e ▸ ht)
      rw [← e] at q
      exact .one q rfl
  have q := (first.trans p).trans last
  rwa [Nat.zero_add] at q


/-- The puzzle `Z` has a solution with exactly `k` moves from the position `p` to some goal. -/
def Solution (Z : Puzzle P) (goal : P → Prop) (p : P) (k : Nat) : Prop :=
  ∃ q, goal q ∧ Z.Route p k q

/-- While the door is open, the machine shows a goal. -/
theorem open_goal (hs : Guarded s) (sσ : Tuned σ (marks name goal) s) (on : s .door = true) :
    goal (sight name s) := by
  have h := hs.at_goal on
  rw [sσ.2] at h
  exact marks_iff.1 h

/-- From a state with a closed door every solution leads to a state in which the door can be
opened. Nobody touches the door before that. -/
theorem reach_door (onto : ∀ p, ∃ u, name u = p) (plays : Works law σ name Z) (hs : Guarded s)
    (sσ : Tuned σ (marks name goal) s) (sd : s .door = false) {q : P} (g : goal q)
    (r : Z.Route (sight name s) k q) : ∃ u, name u = q ∧
      Run (Moves (Rules law Rest) Guarded) (sight name) s k
        (front (marks name goal) false (calm σ u)) ∧
      Guarded (front (marks name goal) true (calm σ u)) := by
  obtain ⟨u, rfl⟩ := onto q
  have on : marks name goal u = true := marks_iff.2 g
  have e : sight name (front (marks name goal) false (calm σ u)) = name u :=
    congrArg name (calm_seen σ u)
  refine ⟨u, rfl, ?_, calm_open on⟩
  exact (shut_plays (D := Rest) plays rfl hs (shut_guarded _ (calm_legal σ u)) sσ
    ⟨fun _ _ => rfl, fun _ => rfl⟩ sd rfl k).2 (e.symm ▸ r)

/-- **The door opens when the puzzle is solved.** Start in any state with the door closed. The door
can be open after exactly `k` changes of the shown position if and only if the puzzle has a solution
with `k` moves from the shown position to a goal. -/
theorem opens_iff (refl : ∀ x, law x x) (onto : ∀ p, ∃ u, name u = p)
    (plays : Works law σ name Z) (rest : D false false) (d : D false true) (hs : Guarded s)
    (sσ : Tuned σ (marks name goal) s) (sd : s .door = false) (k : Nat) :
    (∃ t, Guarded t ∧ Tuned σ (marks name goal) t ∧ t .door = true ∧
      Run (Moves (Rules law D) Guarded) (sight name) s k t) ↔
      Solution Z goal (sight name s) k := by
  constructor
  · intro ⟨t, ht, tσ, td, p⟩
    exact ⟨_, open_goal ht tσ td, play_route plays hs ht sσ tσ p⟩
  · intro ⟨q, g, r⟩
    obtain ⟨u, rfl, _, h⟩ := reach_door onto plays hs sσ sd g r
    have e : sight name (front (marks name goal) false (calm σ u)) = name u :=
      congrArg name (calm_seen σ u)
    have p := (shut_plays (D := D) plays rest hs (shut_guarded _ (calm_legal σ u)) sσ
      ⟨fun _ _ => rfl, fun _ => rfl⟩ sd rfl k).2 (e.symm ▸ r)
    exact ⟨_, h, ⟨fun _ _ => rfl, fun _ => rfl⟩, rfl, .still p (opens refl d h) rfl⟩

/-- **A door that stays open.** When the house rule forbids to close the door, a solved machine
stays solved. The door stays open and the shown position never changes again. -/
theorem held_open (kept : ∀ x y, law x y → Kept x y) (held : ¬ D true false)
    (on : s .door = true) (p : Run (Moves (Rules law D) Guarded) (sight name) s k t) :
    k = 0 ∧ t .door = true ∧ sight name t = sight name s := by
  have part : ∀ {b c : Front n → Bool}, b .door = true → Moves (Rules law D) Guarded b c →
      c .door = true ∧ sight name c = sight name b := by
    intro b c hb ⟨gb, gc, move, ok⟩
    have hc : c .door = true := by
      have d := ok.2.2
      rw [hb] at d
      cases h : c .door with
      | true => rfl
      | false => exact absurd (h ▸ d) held
    refine ⟨hc, ?_⟩
    obtain ⟨i, hi, rest⟩ := move
    cases i with
    | old x =>
      have step : OneMove (works b) (works c) :=
        ⟨x, hi, fun y hy => rest (.old y) (by simpa using hy)⟩
      have lb : works b .latch = false := gb.out hb
      have lc : works c .latch = false := gc.out hc
      rcases seen_step gb.legal gc.legal step (kept _ _ ok.1) with h | ⟨_, h, _⟩ | ⟨h, _, _⟩
      · exact congrArg name h
      · exact absurd (lc.symm.trans h) (by simp)
      · exact absurd (lb.symm.trans h) (by simp)
    | _ =>
      have same : works c = works b := funext fun y => rest (.old y) (by simp)
      exact congrArg (reading name) same
  induction p with
  | stay => exact ⟨rfl, on, rfl⟩
  | still _ h _ ih =>
    obtain ⟨zero, d, e⟩ := ih
    obtain ⟨d', e'⟩ := part d h
    exact ⟨zero, d', e'.trans e⟩
  | turn _ h ne ih =>
    obtain ⟨_, d, _⟩ := ih
    exact absurd (part d h).2 ne

end machine

/-! ### Short rules for more shown parts -/

theorem route_end {R : (V → Bool) → Prop} {x y : V → Bool} (r : Route R x k y) : R y := by
  cases r <;> assumption

/-- **More shown parts.** The new parts obey a rule `E` that speaks of shown parts only. Then the
hidden helpers of the old parts are still free, and every solution keeps its number of moves. -/
theorem more_parts {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}
    (same : SamePuzzle R L) (old : V → W) (inj : ∀ u v, old u = old v → u = v)
    (E : (W → Bool) → Prop) :
    SamePuzzle (fun x => R (fun v => x (old v)) ∧ E x)
      (fun x h => L (fun v => x (old v)) h ∧ E x) := by
  have part : ∀ {x y : W → Bool}, OneMove x y → (fun v => y (old v)) = (fun v => x (old v)) ∨
      OneMove (fun v => x (old v)) fun v => y (old v) := by
    intro x y ⟨w, hw, rest⟩
    by_cases h : ∃ v, old v = w
    · obtain ⟨v, rfl⟩ := h
      exact .inr ⟨v, hw, fun u hu => rest _ fun e => hu (inj _ _ e)⟩
    · exact .inl (funext fun v => rest _ fun e => h ⟨v, e⟩)
  -- A play without visible moves is a play with more parts.
  have quiet : ∀ {x : W → Bool} {h g : H → Bool} {y : V → Bool} {k : Nat}, E x →
      Play L (fun v => x (old v)) h k y g → k = 0 → y = (fun v => x (old v)) ∧
      Play (fun (x : W → Bool) h => L (fun v => x (old v)) h ∧ E x) x h 0 x g := by
    intro x h g y k e p
    induction p with
    | stay a => exact fun _ => ⟨rfl, .stay ⟨a, e⟩⟩
    | hidden _ m ok ih =>
      intro zero
      obtain ⟨same, q⟩ := ih zero
      exact ⟨same, .hidden q m ⟨same ▸ ok, e⟩⟩
    | visible _ _ _ _ => exact fun zero => absurd zero (Nat.succ_ne_zero _)
  have joined : ∀ {x : W → Bool} {h g : H → Bool}, E x → L (fun v => x (old v)) h →
      L (fun v => x (old v)) g →
      Play (fun (x : W → Bool) h => L (fun v => x (old v)) h ∧ E x) x h 0 x g := by
    intro x h g e a b
    exact (quiet e ((same.solutions 0 _ h _ g a b).2 (.stay ((same.positions _).2 ⟨h, a⟩))) rfl).2
  have still : ∀ {x y : V → Bool} {h g : H → Bool} {k : Nat}, Play L x h k y g → k = 0 →
      y = x := by
    intro x y h g k p
    induction p with
    | stay _ => exact fun _ => rfl
    | hidden _ _ _ ih => exact ih
    | visible _ _ _ _ => exact fun zero => absurd zero (Nat.succ_ne_zero _)
  -- One and the same setting of the helpers fits before and after a move.
  have shared : ∀ {x y : V → Bool}, R x → R y → OneMove x y → ∃ f, L x f ∧ L y f := by
    intro x y a b m
    obtain ⟨h, hx⟩ := (same.positions x).1 a
    obtain ⟨g, hy⟩ := (same.positions y).1 b
    have find : ∀ {k : Nat} {z : V → Bool} {g : H → Bool}, Play L x h k z g → k = 1 →
        ∃ f, L x f ∧ L z f := by
      intro k z g p
      induction p with
      | stay _ => exact fun one => absurd one (by omega)
      | hidden _ _ _ ih => exact ih
      | visible before _ ok _ =>
        intro one
        have e := still before (by omega)
        exact ⟨_, e ▸ before.finish, ok⟩
    exact find ((same.solutions 1 x h y g hx hy).2 (.move (.stay a) m b)) rfl
  constructor
  · intro x
    exact ⟨fun ⟨a, e⟩ => ((same.positions _).1 a).imp fun _ b => ⟨b, e⟩,
      fun ⟨h, b, e⟩ => ⟨(same.positions _).2 ⟨h, b⟩, e⟩⟩
  · intro k x h y g a b
    constructor
    · intro p
      clear b
      induction p with
      | stay a => exact .stay ⟨(same.positions _).2 ⟨_, a.1⟩, a.2⟩
      | hidden _ _ _ ih => exact ih
      | visible _ m ok ih => exact .move ih m ⟨(same.positions _).2 ⟨_, ok.1⟩, ok.2⟩
    · intro r
      induction r generalizing g with
      | stay _ => exact joined a.2 a.1 b.1
      | @move k y z r m ok ih =>
        have good := route_end r
        have both : ∃ f, L (fun v => y (old v)) f ∧ L (fun v => z (old v)) f := by
          rcases part m with e | step
          · obtain ⟨f, hf⟩ := (same.positions _).1 good.1
            exact ⟨f, hf, e ▸ hf⟩
          · exact shared good.1 ok.1 step
        obtain ⟨f, fy, fz⟩ := both
        exact (Play.visible (ih f ⟨fy, good.2⟩) m ⟨fz, ok.2⟩).trans (joined ok.2 fz b.1)

/-! ### The list of rules -/

/-- The old pieces, shown and hidden, among the new ones. -/
def among : Shown n ⊕ Helper n → Front n ⊕ Helper n
  | .inl x => .inl (.old x)
  | .inr i => .inr i

/-- While the door is open, `u` is on in the left row only if its goal switch is on. -/
def goalRule (u : Fin (n + 3)) : Rule (Front n ⊕ Helper n) :=
  [(.inl (.old (.left u)), false), (.inl (.goal u), true), (.inl .door, false)]

/-- The door is open only while the latch is out. The rule says the first choice twice. So the door
is the third choice of every rule that names it, which is needed when the door leaves the box. -/
def outRule : Rule (Front n ⊕ Helper n) :=
  [(.inl (.old .latch), false), (.inl (.old .latch), false), (.inl .door, false)]

/-- All rules of the machine with a door. First come the rules of the works. -/
def doorRules (n : Nat) : List (Rule (Front n ⊕ Helper n)) :=
  (rules n).map (fun c => c.map fun l => (among l.1, l.2)) ++
    ((fins (n + 3)).map goalRule ++ [outRule])

theorem door_small : ∀ c, c ∈ doorRules n → c.length ≤ 3 := by
  intro c hc
  simp only [doorRules, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨c, hc, rfl⟩ | ⟨u, _, rfl⟩ | rfl
  · rw [List.length_map]
    exact rules_small c hc
  · exact Nat.le_refl 3
  · exact Nat.le_refl 3

theorem door_length : (doorRules n).length = 2 * ((n + 3) * (n + 2)) + 4 * n + 9 := by
  simp only [doorRules, List.length_append, List.length_map, fins_length, List.length_singleton,
    rules_length]
  omega

/-- The rules that name the door. -/
def Barred (s : Front n → Bool) : Prop :=
  s .door = true →
    (∀ u, s (.old (.left u)) = true → s (.goal u) = true) ∧ s (.old .latch) = false

theorem guarded_iff {s : Front n → Bool} : Guarded s ↔ Legal (works s) ∧ Barred s :=
  ⟨fun h => ⟨h.legal, fun on => ⟨h.goal on, h.out on⟩⟩,
    fun ⟨a, b⟩ => ⟨a, fun on => (b on).1, fun on => (b on).2⟩⟩

theorem door_written {s : Front n → Bool} {h : Helper n → Bool} :
    Written (doorRules n) s h ↔ Written (rules n) (works s) h ∧ Barred s := by
  have look : ∀ i, join s h (among i) = join (works s) h i := by
    intro i
    cases i <;> rfl
  have old : ∀ c : Rule (Shown n ⊕ Helper n),
      Holds (c.map fun l => (among l.1, l.2)) (join s h) ↔ Holds c (join (works s) h) := by
    intro c
    constructor
    · rintro ⟨l, hl, e⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      exact ⟨m, hm, (look m.1).symm.trans e⟩
    · rintro ⟨m, hm, e⟩
      exact ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, (look m.1).trans e⟩
  have goals : ∀ u, Holds (goalRule u) (join s h) ↔
      (s .door = true → s (.old (.left u)) = true → s (.goal u) = true) := by
    intro u
    have on : ∀ {a b d : Bool}, (a ≠ false → b ≠ true → d = false) ↔
        (d = true → a = true → b = true) := by decide
    rw [goalRule, holds_if]
    exact on
  have outs : Holds outRule (join s h) ↔ (s .door = true → s (.old .latch) = false) := by
    have on : ∀ {a d : Bool}, (a ≠ false → a ≠ false → d = false) ↔ (d = true → a = false) := by
      decide
    rw [outRule, holds_if]
    exact on
  constructor
  · intro all
    have mem : ∀ c, c ∈ doorRules n → Holds c (join s h) := all
    simp only [doorRules, List.mem_append, List.mem_map, List.mem_singleton] at mem
    exact ⟨fun c hc => (old c).1 (mem _ (.inl ⟨c, hc, rfl⟩)), fun on =>
      ⟨fun u => (goals u).1 (mem _ (.inr (.inl ⟨u, fins_complete _ u, rfl⟩))) on,
        outs.1 (mem _ (.inr (.inr rfl))) on⟩⟩
  · intro ⟨a, b⟩ c hc
    simp only [doorRules, List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ⟨c, hc, rfl⟩ | ⟨u, _, rfl⟩ | rfl
    · exact (old c).2 (a c hc)
    · exact (goals u).2 fun on => (b on).1 u
    · exact outs.2 fun on => (b on).2

/-- **The short rules say the same as the long ones.** -/
theorem door_same : SamePuzzle (Guarded (n := n)) (Written (doorRules n)) := by
  have h := more_parts (rules_same (n := n)) Front.old (fun _ _ e => Front.old.inj e) Barred
  have e1 : (fun x : Front n → Bool => Legal (fun v => x (.old v)) ∧ Barred x) = Guarded :=
    funext fun s => propext guarded_iff.symm
  have e2 : (fun (x : Front n → Bool) h => Written (rules n) (fun v => x (.old v)) h ∧ Barred x) =
      Written (doorRules n) := funext fun s => funext fun h => propext door_written.symm
  rw [e1, e2] at h
  exact h

/-! ### The box -/

/-- The list of the shown parts. The door comes first. -/
instance : Listed (Front n) :=
  ⟨.door :: ((fins (n + 3)).map .goal ++ (Listed.all : List (Shown n)).map .old), by
    intro x
    cases x with
    | door => exact List.mem_cons_self _ _
    | goal u =>
      exact List.mem_cons_of_mem _ (List.mem_append.2 (.inl (List.mem_map.2
        ⟨u, fins_complete _ u, rfl⟩)))
    | old x =>
      exact List.mem_cons_of_mem _ (List.mem_append.2 (.inr (List.mem_map.2
        ⟨x, Listed.complete x, rfl⟩)))⟩

theorem size_front : size (Front n) = size (Shown n) + n + 4 := by
  show (Front.door :: ((fins (n + 3)).map .goal ++ (Listed.all : List (Shown n)).map .old) :
    List (Front n)).length = (Listed.all : List (Shown n)).length + n + 4
  simp only [List.length_cons, List.length_append, List.length_map, fins_length]
  omega

/-- The number of parts of a box for these rules. -/
theorem door_parts : size (Front n) + size (Helper n) + (doorRules n).length =
    3 * ((n + 3) * (n + 3)) + 6 * n + 12 := by
  have h : (n + 3) * (n + 3) = (n + 3) * (n + 2) + (n + 3) := Nat.mul_succ _ _
  have h' : size (Helper n) = n + n := by rw [size_sum, size_fin]
  rw [size_front, size_shown, h', door_length, h]
  omega

section boxes

variable {B : Box V} {a b c : B.Part → Place}

/-- A play with one visible slide, cut right before and right after this slide. -/
theorem one_slide (p : B.Play a k b) (one : k = 1) : ∃ (v : V) (c d : B.Part → Place),
    B.Fits c ∧ B.Fits d ∧ Slide (B.shown v) c d ∧ B.look c = B.look a ∧ B.look d = B.look b := by
  induction p with
  | stay _ => exact absurd one (by omega)
  | hidden _ other move _ ih =>
    obtain ⟨v, c, d, fc, fd, slide, hc, hd⟩ := ih one
    exact ⟨v, c, d, fc, fd, slide, hc, hd.trans (look_same move other).symm⟩
  | @visible k b c v before move fits _ =>
    exact ⟨v, b, c, before.finish, fits, move, (play_still (fun x => x) before (by omega)).2, rfl⟩

end boxes

/-- The box is in order, and its switches stand as `σ` and `τ` say. -/
def Ready (B : Box (Front n)) (σ : Fin (n + 3) → Fin (n + 2) → Bool) (τ : Fin (n + 3) → Bool)
    (a : B.Part → Place) : Prop := B.Fits a ∧ Tuned σ τ (B.look a)

/-- The door is open. -/
def Ajar (B : Box (Front n)) (a : B.Part → Place) : Prop := B.look a .door = true

/-- The position that the box shows. -/
def shows (B : Box (Front n)) (name : Fin (n + 3) → P) (a : B.Part → Place) : P :=
  sight name (B.look a)

/-- Playing with the box. One part after the other slides by one cube, the works obey `law` and the
door obeys `D`. The number counts how often the shown position changes. -/
abbrev Hands (B : Box (Front n)) (law : Law (Shown n)) (D : Bool → Bool → Prop)
    (name : Fin (n + 3) → P) : (B.Part → Place) → Nat → (B.Part → Place) → Prop :=
  Run (Box.Slides B (Rules law D)) (shows B name)

/-- **The door can be opened after exactly `k` changes of the shown position.** Nobody touches the
door until then. After that one slide of the door opens it. -/
def OpensAfter (B : Box (Front n)) (law : Law (Shown n)) (σ : Fin (n + 3) → Fin (n + 2) → Bool)
    (τ : Fin (n + 3) → Bool) (name : Fin (n + 3) → P) (a : B.Part → Place) (k : Nat) : Prop :=
  ∃ b c, Ready B σ τ b ∧ Hands B law Rest name a k b ∧ Slide (B.shown .door) b c ∧
    Ready B σ τ c ∧ Ajar B c

/-- **The box opens exactly when the puzzle is solved.** The box `B` follows the house rule `law`,
and its switches stand as `σ` and `τ` say. -/
structure Solved (B : Box (Front n)) (law : Law (Shown n)) (σ : Fin (n + 3) → Fin (n + 2) → Bool)
    (τ : Fin (n + 3) → Bool) (name : Fin (n + 3) → P) (Z : Puzzle P) (goal : P → Prop) :
    Prop where
  /-- The box can show every position while its door is closed. -/
  positions : ∀ p, ∃ a, Ready B σ τ a ∧ ¬ Ajar B a ∧ shows B name a = p
  /-- The door can be open while the box shows a goal, and at no other time. -/
  door : ∀ p, (∃ a, Ready B σ τ a ∧ Ajar B a ∧ shows B name a = p) ↔ goal p
  /-- As long as nobody touches the closed door, the box is the puzzle. -/
  shut : ∀ k a b, Ready B σ τ a → Ready B σ τ b → ¬ Ajar B a → ¬ Ajar B b →
    (Hands B law Rest name a k b ↔ Z.Route (shows B name a) k (shows B name b))
  /-- With a free door it is the same puzzle, from every arrangement to every arrangement. -/
  free : ∀ k a b, Ready B σ τ a → Ready B σ τ b →
    (Hands B law Free name a k b ↔ Z.Route (shows B name a) k (shows B name b))
  /-- From every arrangement with a closed door, the door can be opened after exactly `k` changes
  of the shown position if and only if the puzzle has a solution with `k` moves. -/
  opens : ∀ k a, Ready B σ τ a → ¬ Ajar B a →
    (OpensAfter B law σ τ name a k ↔ Solution Z goal (shows B name a) k)

section boxes

variable {B : Box (Front n)} {law : Law (Shown n)} {D : Bool → Bool → Prop}
  {σ : Fin (n + 3) → Fin (n + 2) → Bool} {τ : Fin (n + 3) → Bool} {name : Fin (n + 3) → P}
  {Z : Puzzle P} {goal : P → Prop} {a b c : B.Part → Place}

/-- Playing with the box is playing with the machine. -/
theorem hands_iff (same : B.Same Guarded) (refl : ∀ x, law x x) (d : ∀ b, D b b)
    (fa : B.Fits a) (fb : B.Fits b) : Hands B law D name a k b ↔
      Run (Moves (Rules law D) Guarded) (sight name) (B.look a) k (B.look b) :=
  slides_iff (read := sight name) same (fun _ => ⟨refl _, fun _ => rfl, d _⟩) fa fb

/-- A slide of one shown part changes its piece and no other piece. -/
theorem shown_slide {B : Box V} {R : (V → Bool) → Prop} {a b : B.Part → Place} (same : B.Same R)
    (fa : B.Fits a) (fb : B.Fits b) {v : V} (slide : Slide (B.shown v) a b) :
    B.look b v ≠ B.look a v ∧ ∀ w, w ≠ v → B.look b w = B.look a w := by
  obtain ⟨⟨w, hw, rest⟩, _⟩ := route_one ((same.solutions 1 a b _ _ fa fb (look_legal same fa).1
    (look_legal same fb).1).1 (.visible (.stay fa) slide fb))
  have e : B.shown w = B.shown v := by
    refine Classical.byContradiction fun ne => hw ?_
    show decide ((b (B.shown w)).2.1 = 1) = decide ((a (B.shown w)).2.1 = 1)
    rw [slide.2 _ ne]
  have change : B.look b v ≠ B.look a v := by
    have h : decide ((b (B.shown w)).2.1 = 1) ≠ decide ((a (B.shown w)).2.1 = 1) := hw
    rw [e] at h
    exact h
  have i : w = v := Classical.byContradiction fun ne => change (rest v fun e => ne e.symm)
  exact ⟨change, fun u hu => rest u fun e => hu (e.trans i)⟩

/-- There is an arrangement for every legal state. -/
theorem arranged (same : B.Same Guarded) {s : Front n → Bool} (h : Guarded s) :
    ∃ a, B.Fits a ∧ B.look a = s := by
  obtain ⟨a, fits, reads⟩ := (same.positions s).1 h
  exact ⟨a, fits, look_of reads⟩

theorem not_ajar (h : ¬ Ajar B a) : B.look a .door = false := by
  cases e : B.look a .door with
  | false => rfl
  | true => exact absurd e h

/-- **From the rules to the box.** Every box that shows the machine with a door opens exactly when
the puzzle is solved. -/
theorem solved_of_same (same : B.Same Guarded) (refl : ∀ x, law x x)
    (onto : ∀ p, ∃ u, name u = p) (plays : Works law σ name Z) (goal : P → Prop) :
    Solved B law σ (marks name goal) name Z goal := by
  have tuned : ∀ (d : Bool) (u : Fin (n + 3)),
      Tuned σ (marks name goal) (front (marks name goal) d (calm σ u)) :=
    fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
  constructor
  · intro p
    obtain ⟨u, rfl⟩ := onto p
    obtain ⟨a, fits, look⟩ := arranged same (shut_guarded (marks name goal) (calm_legal σ u))
    refine ⟨a, ⟨fits, look ▸ tuned false u⟩, fun on => ?_, ?_⟩
    · have on : B.look a .door = true := on
      rw [look] at on
      exact absurd on (by simp [front])
    · show sight name (B.look a) = _
      rw [look]
      exact congrArg name (calm_seen σ u)
  · intro p
    constructor
    · rintro ⟨a, ha, on, rfl⟩
      exact open_goal (look_legal same ha.1).2 ha.2 on
    · intro g
      obtain ⟨u, rfl⟩ := onto p
      obtain ⟨a, fits, look⟩ := arranged same (calm_open (σ := σ) (marks_iff.2 g))
      refine ⟨a, ⟨fits, look ▸ tuned true u⟩, ?_, ?_⟩
      · show B.look a .door = true
        rw [look]
        rfl
      · show sight name (B.look a) = _
        rw [look]
        exact congrArg name (calm_seen σ u)
  · intro k a b ha hb sa sb
    exact (hands_iff (D := Rest) same refl (fun _ => rfl) ha.1 hb.1).trans
      (shut_plays (D := Rest) plays rfl (look_legal same ha.1).2 (look_legal same hb.1).2 ha.2 hb.2
        (not_ajar sa) (not_ajar sb) k)
  · intro k a b ha hb
    exact (hands_iff same refl (fun _ => trivial) ha.1 hb.1).trans
      (free_door refl plays (look_legal same ha.1).2 (look_legal same hb.1).2 ha.2 hb.2 k)
  · intro k a ha sa
    have ga := (look_legal same ha.1).2
    constructor
    · rintro ⟨b, c, hb, p, slide, hc, on⟩
      have r := play_route plays ga (look_legal same hb.1).2 ha.2 hb.2
        ((hands_iff (D := Rest) same refl (fun _ => rfl) ha.1 hb.1).1 p)
      have move := shown_slide same hb.1 hc.1 slide
      have e : works (B.look c) = works (B.look b) := funext fun x => move.2 (.old x) (by simp)
      have g := open_goal (look_legal same hc.1).2 hc.2 on
      have e' : sight name (B.look c) = sight name (B.look b) := congrArg (reading name) e
      exact ⟨_, e' ▸ g, r⟩
    · rintro ⟨q, g, r⟩
      obtain ⟨u, rfl, p, h⟩ := reach_door onto plays ga ha.2 (not_ajar sa) g r
      obtain ⟨b, fb, lb⟩ := arranged same (shut_guarded (marks name goal) (calm_legal σ u))
      obtain ⟨c, fc, lc⟩ := arranged same h
      have move := opens (law := law) (D := Free) refl trivial h
      have one : B.Play b 1 c := (same.solutions 1 b c _ _ fb fc (look_legal same fb).1
        (look_legal same fc).1).2 (by
          rw [lb, lc]
          exact .move (.stay move.1) move.2.2.1 move.2.1)
      obtain ⟨v, b', c', fb', fc', slide, hb, hc⟩ := one_slide one rfl
      rw [lb] at hb
      rw [lc] at hc
      have e : B.shown .door = B.shown v := by
        refine Classical.byContradiction fun ne => ?_
        have x : B.look c' .door = B.look b' .door := by
          show decide ((c' (B.shown .door)).2.1 = 1) = decide ((b' (B.shown .door)).2.1 = 1)
          rw [slide.2 _ ne]
        rw [hb, hc] at x
        exact absurd x (by simp [front])
      refine ⟨b', c', ⟨fb', hb ▸ tuned false u⟩, ?_, e ▸ slide, ⟨fc', hc ▸ tuned true u⟩, ?_⟩
      · refine (hands_iff (D := Rest) same refl (fun _ => rfl) ha.1 fb').2 ?_
        rw [hb]
        exact p
      · show B.look c' .door = true
        rw [hc]
        rfl

/-- The same count when the door obeys any rule that lets it open. -/
theorem opens_any (same : B.Same Guarded) (refl : ∀ x, law x x) (onto : ∀ p, ∃ u, name u = p)
    (plays : Works law σ name Z) (d : ∀ b, D b b) (up : D false true)
    (ha : Ready B σ (marks name goal) a) (sa : ¬ Ajar B a) (k : Nat) :
    (∃ b, Ready B σ (marks name goal) b ∧ Ajar B b ∧ Hands B law D name a k b) ↔
      Solution Z goal (shows B name a) k := by
  refine Iff.trans ?_ (opens_iff refl onto plays (d false) up (look_legal same ha.1).2 ha.2
    (not_ajar sa) k)
  constructor
  · intro ⟨b, hb, on, p⟩
    exact ⟨_, (look_legal same hb.1).2, hb.2, on, (hands_iff same refl d ha.1 hb.1).1 p⟩
  · intro ⟨t, ht, tσ, on, p⟩
    obtain ⟨b, fb, lb⟩ := arranged same ht
    refine ⟨b, ⟨fb, lb ▸ tσ⟩, ?_, (hands_iff same refl d ha.1 fb).2 (lb ▸ p)⟩
    show B.look b .door = true
    rw [lb]
    exact on

/-- A door that stays open, for every box that shows the machine with a door. The statement is
explained at `stays_solved`. -/
theorem stays_of_same (same : B.Same Guarded) (refl : ∀ x, law x x)
    (kept : ∀ x y, law x y → Kept x y) (onto : ∀ p, ∃ u, name u = p)
    (plays : Works law σ name Z) (goal : P → Prop) :
    (∀ k a, Ready B σ (marks name goal) a → ¬ Ajar B a →
      ((∃ b, Ready B σ (marks name goal) b ∧ Ajar B b ∧ Hands B law Stays name a k b) ↔
        Solution Z goal (shows B name a) k)) ∧
    (∀ k a b, B.Fits a → Ajar B a → Hands B law Stays name a k b →
      k = 0 ∧ Ajar B b ∧ shows B name b = shows B name a) ∧
    ∀ a, Ready B σ (marks name goal) a → Ajar B a →
      ∃ b, Ready B σ (marks name goal) b ∧ ¬ Ajar B b ∧ shows B name b = shows B name a ∧
        Hands B law Free name a 0 b := by
  refine ⟨fun k a ha sa => opens_any same refl onto plays (fun _ h => h) (fun _ => rfl) ha sa k,
    fun k a b fa on p => ?_, fun a ha on => ?_⟩
  · have fb : B.Fits b := by
      cases p with
      | stay => exact fa
      | still _ h _ => exact h.2.1
      | turn _ h _ => exact h.2.1
    exact held_open kept (fun h => absurd (h rfl) (by simp)) on
      ((hands_iff same refl (fun _ h => h) fa fb).1 p)
  · have ga := (look_legal same ha.1).2
    have e := front_eq ha.2.2 on
    have move := closes (law := law) (D := Free) refl trivial (e ▸ ga)
    obtain ⟨b, fb, lb⟩ := arranged same move.2.1
    have se : shows B name b = shows B name a := by
      show sight name (B.look b) = _
      rw [lb]
      rfl
    refine ⟨b, ⟨fb, ?_⟩, fun on => ?_, se, ?_⟩
    · rw [lb]
      exact ⟨ha.2.1, fun _ => rfl⟩
    · have on : B.look b .door = true := on
      rw [lb] at on
      exact absurd on (by simp [front])
    · refine (hands_iff same refl (fun _ => trivial) ha.1 fb).2 ?_
      rw [lb]
      rw [← e] at move
      exact .one move rfl

end boxes

/-! ### One box for all puzzles with `n + 3` positions and all goals -/

/-- The closed box with a door. It has one plate for every piece and one rod for every rule. -/
noncomputable abbrev doorBox (n : Nat) : Box (Front n) := box (doorRules n)

theorem doorBox_same : (doorBox n).Same Guarded := (rules_box (doorRules n) door_small door_same).1

theorem doorBox_parts : size (doorBox n).Part = 3 * ((n + 3) * (n + 3)) + 6 * n + 12 :=
  (rules_box (doorRules n) door_small door_same).2.2.2.trans door_parts

theorem onto_law {law : Law (Shown n)} (wheel : ∀ s t, Wheel s t → law s t) (s : Shown n → Bool) :
    law s s := wheel s s (wheel_refl s)

/-- With the latch the works are the puzzle. -/
theorem latch_works {law : Law (Shown n)} (wheel : ∀ s t, Wheel s t → law s t)
    (latch : ∀ s t, law s t → Latch s t) {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p)
    (Z : Puzzle P) : Works law (code name Z) name Z :=
  fun hs ht sσ tσ k => latch_plays wheel latch onto Z hs ht sσ tσ k

/-- Without the latch the works are the puzzle with every move made reversible. -/
theorem free_works {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    Works Kept (code name Z) name (both Z) :=
  fun hs ht sσ tσ k => free_plays onto Z hs ht sσ tσ k

/-- **One box opens exactly when the puzzle is solved, for every puzzle with `N = n + 3` positions
or fewer and for every set of goals.** The box has `3 N ^ 2 + 6 N - 6` solid parts, one connected
block each. It can be put together from above after one level cut. For every puzzle and every set of
goals there is a setting of the switch plates such that the box with its latch opens exactly when
the puzzle is solved (`Solved`). The exact rule for the latch does not matter. Without the latch the
same holds for the puzzle with every move made reversible. -/
theorem goal_door (n : Nat) :
    size (doorBox n).Part = 3 * ((n + 3) * (n + 3)) + 6 * n + 12 ∧
    (∃ lo hi : Place, (doorBox n).Made lo hi) ∧
    (∀ a, (doorBox n).Fits a →
      (∀ p, Whole (piece (doorRules n) a p)) ∧ Lifts (piece (doorRules n) a) Piece.turn) ∧
    ∀ (P : Type) (name : Fin (n + 3) → P), (∀ p, ∃ u, name u = p) →
      ∀ (Z : Puzzle P) (goal : P → Prop),
        ∃ (σ : Fin (n + 3) → Fin (n + 2) → Bool) (τ : Fin (n + 3) → Bool),
          (∀ law, (∀ s t, Wheel s t → law s t) → (∀ s t, law s t → Latch s t) →
            Solved (doorBox n) law σ τ name Z goal) ∧
          Solved (doorBox n) Kept σ τ name (both Z) goal :=
  ⟨doorBox_parts, ⟨_, _, (rules_box (doorRules n) door_small door_same).2.2.1⟩,
    fun _ fits => box_opens door_small fits, fun _ name onto Z goal =>
      ⟨code name Z, marks name goal,
        fun _ wheel latch => solved_of_same doorBox_same (onto_law wheel) onto
          (latch_works wheel latch onto Z) goal,
        solved_of_same doorBox_same kept_refl onto (free_works onto Z) goal⟩⟩

/-- **From every arrangement.** The door may be open or closed at the start, and it may be used on the
way. Some play with exactly `k` changes of the shown position ends with an open door if and only if
the puzzle has a solution with `k` moves. -/
theorem Solved.reach {B : Box (Front n)} {law : Law (Shown n)}
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {τ : Fin (n + 3) → Bool} {name : Fin (n + 3) → P}
    {Z : Puzzle P} {goal : P → Prop} (h : Solved B law σ τ name Z goal) {a : B.Part → Place}
    (ha : Ready B σ τ a) (k : Nat) :
    (∃ b, Ready B σ τ b ∧ Ajar B b ∧ Hands B law Free name a k b) ↔
      Solution Z goal (shows B name a) k := by
  constructor
  · rintro ⟨b, hb, on, p⟩
    exact ⟨_, (h.door _).1 ⟨b, hb, on, rfl⟩, (h.free k a b ha hb).1 p⟩
  · rintro ⟨q, g, r⟩
    obtain ⟨b, hb, on, e⟩ := (h.door q).2 g
    exact ⟨b, hb, on, (h.free k a b ha hb).2 (e.symm ▸ r)⟩

/-- **A door that stays open.** Give the door a latch of its own, so that the house rules forbid to
close it. Then it still takes the same number of moves to open the door, and after that the box
stays solved. The door stays open and the shown position never changes again. Without this rule the
door can be closed again at any time, the box shows the same position, and the puzzle goes on. -/
theorem stays_solved {law : Law (Shown n)} (wheel : ∀ s t, Wheel s t → law s t)
    (latch : ∀ s t, law s t → Latch s t) {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p)
    (Z : Puzzle P) (goal : P → Prop) :
    (∀ k a, Ready (doorBox n) (code name Z) (marks name goal) a → ¬ Ajar (doorBox n) a →
      ((∃ b, Ready (doorBox n) (code name Z) (marks name goal) b ∧ Ajar (doorBox n) b ∧
        Hands (doorBox n) law Stays name a k b) ↔
        Solution Z goal (shows (doorBox n) name a) k)) ∧
    (∀ k a b, (doorBox n).Fits a → Ajar (doorBox n) a → Hands (doorBox n) law Stays name a k b →
      k = 0 ∧ Ajar (doorBox n) b ∧ shows (doorBox n) name b = shows (doorBox n) name a) ∧
    ∀ a, Ready (doorBox n) (code name Z) (marks name goal) a → Ajar (doorBox n) a →
      ∃ b, Ready (doorBox n) (code name Z) (marks name goal) b ∧ ¬ Ajar (doorBox n) b ∧
        shows (doorBox n) name b = shows (doorBox n) name a ∧
        Hands (doorBox n) law Free name a 0 b :=
  stays_of_same doorBox_same (onto_law wheel) (fun s t h => (latch s t h).1) onto
    (latch_works wheel latch onto Z) goal

/-- Names for the positions of a finite puzzle. -/
theorem names_for [Listed P] (p : P) :
    ∃ name : Fin (size P + 3) → P, ∀ q, ∃ u, name u = q := by
  refine ⟨fun u => (Listed.all[u.val]?).getD p, fun q => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get?.mp (Listed.complete q)
  have lt : i < size P := (List.getElem?_eq_some.mp (by rw [← List.get?_eq_getElem?]; exact hi)).1
  refine ⟨⟨i, by omega⟩, ?_⟩
  show (Listed.all[i]?).getD p = q
  rw [← List.get?_eq_getElem?, hi]
  rfl

/-- **Every finite puzzle with a start and goals is a box that opens when it is solved.** There is
an arrangement with a closed door that shows the start. From every such arrangement the door can be
opened after exactly `k` changes of the shown position if and only if the puzzle has a solution with
`k` moves from the start to a goal. -/
theorem every_goal [Listed P] (Z : Puzzle P) (start : P) (goal : P → Prop) :
    ∃ (n : Nat) (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool)
      (τ : Fin (n + 3) → Bool), n = size P ∧ Solved (doorBox n) Latch σ τ name Z goal ∧
      (∃ a, Ready (doorBox n) σ τ a ∧ ¬ Ajar (doorBox n) a ∧ shows (doorBox n) name a = start) ∧
      ∀ a, Ready (doorBox n) σ τ a → ¬ Ajar (doorBox n) a → shows (doorBox n) name a = start →
        ∀ k, OpensAfter (doorBox n) Latch σ τ name a k ↔ Solution Z goal start k := by
  obtain ⟨name, onto⟩ := names_for start
  have h := solved_of_same (B := doorBox (size P)) doorBox_same
    (onto_law fun _ _ => wheel_latch) onto (latch_works (fun _ _ => wheel_latch) (fun _ _ h => h)
      onto Z) goal
  refine ⟨size P, name, _, _, rfl, h, h.positions start, fun a ha sa e k => ?_⟩
  rw [← e]
  exact h.opens k a ha sa

/-- `k` is the least number with the property `Q`. -/
def Least (Q : Nat → Prop) (k : Nat) : Prop := Q k ∧ ∀ j, Q j → k ≤ j

/-- Two counts that agree up to every bound have the same least number. -/
theorem least_same {Q R : Nat → Prop} (h : ∀ k, (∃ j, j ≤ k ∧ Q j) ↔ ∃ j, j ≤ k ∧ R j) (k : Nat) :
    Least Q k ↔ Least R k := by
  have one : ∀ {Q R : Nat → Prop}, (∀ k, (∃ j, j ≤ k ∧ Q j) ↔ ∃ j, j ≤ k ∧ R j) →
      Least Q k → Least R k := by
    intro Q R h ⟨a, b⟩
    have below : ∀ j, R j → k ≤ j := fun j r => by
      obtain ⟨i, le, q⟩ := (h j).2 ⟨j, Nat.le_refl j, r⟩
      exact Nat.le_trans (b i q) le
    obtain ⟨j, le, r⟩ := (h k).1 ⟨k, Nat.le_refl k, a⟩
    have e : j = k := Nat.le_antisymm le (below j r)
    exact ⟨e ▸ r, below⟩
  exact ⟨one h, one fun k => (h k).symm⟩

/-- **The fewest moves are the same.** The fewest changes of the shown position that open the box
are the fewest moves that solve the puzzle. The box can never be opened exactly when the puzzle has
no solution. -/
theorem fewest_alike {B : Box (Front n)} {law : Law (Shown n)}
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {τ : Fin (n + 3) → Bool} {name : Fin (n + 3) → P}
    {Z : Puzzle P} {goal : P → Prop} (h : Solved B law σ τ name Z goal) {a : B.Part → Place}
    (ha : Ready B σ τ a) (sa : ¬ Ajar B a) :
    (∀ k, Least (OpensAfter B law σ τ name a) k ↔ Least (Solution Z goal (shows B name a)) k) ∧
    ((¬ ∃ k, OpensAfter B law σ τ name a k) ↔ ¬ ∃ k, Solution Z goal (shows B name a) k) := by
  have e : OpensAfter B law σ τ name a = Solution Z goal (shows B name a) :=
    funext fun k => propext (h.opens k a ha sa)
  rw [e]
  exact ⟨fun _ => Iff.rfl, Iff.rfl⟩

/-! ### The number of switches -/

/-- **No machine has fewer switches.** Let `plays σ Z G` mean that some machine is the puzzle `Z`
with the goals `G` when its switches stand as `σ` says. The machine may be anything at all. Every
setting gives one puzzle with one set of goals at most. If all puzzles on `N = n + 3` positions are
played with all sets of goals, then there are at least `N ^ 2` switches. Our box has exactly this
number. So a puzzle with goals is a square table. An entry beside the diagonal allows the move from
its row to its column, and an entry on the diagonal makes its position a goal. -/
theorem goal_switches_least [Listed V]
    (plays : (V → Bool) → Puzzle (Fin (n + 3)) → (Fin (n + 3) → Prop) → Prop)
    (one : ∀ {σ Y Z G G'}, plays σ Y G → plays σ Z G' →
      (∀ p q, Y.move p q → Z.move p q) ∧ ∀ p, G p → G' p)
    (every : ∀ Z G, ∃ σ, plays σ Z G) : (n + 3) * (n + 3) ≤ size V := by
  have total : (n + 3) * (n + 3) = (n + 3) * (n + 2) + (n + 3) := Nat.mul_succ _ _
  rw [total]
  let moves : (Fin ((n + 3) * (n + 2) + (n + 3)) → Bool) → Fin ((n + 3) * (n + 2)) → Bool :=
    fun x i => x (Fin.castAdd _ i)
  let goals : (Fin ((n + 3) * (n + 2) + (n + 3)) → Bool) → Fin (n + 3) → Prop :=
    fun x u => x (Fin.natAdd _ u) = true
  have all := fun x => every (wired (moves x)) (goals x)
  refine switches_for_words (fun x => Classical.choose (all x)) fun x y e => ?_
  have hx := Classical.choose_spec (all x)
  have hy := Classical.choose_spec (all y)
  have e' : Classical.choose (all x) = Classical.choose (all y) := e
  rw [e'] at hx
  have m : moves x = moves y := wired_inj fun p q =>
    ⟨(one hx hy).1 p q, (one hy hx).1 p q⟩
  have g : ∀ u, goals x u ↔ goals y u := fun u => ⟨(one hx hy).2 u, (one hy hx).2 u⟩
  funext i
  by_cases lt : i.val < (n + 3) * (n + 2)
  · exact congrFun m ⟨i.val, lt⟩
  · have h := g ⟨i.val - (n + 3) * (n + 2), by omega⟩
    have e : Fin.natAdd ((n + 3) * (n + 2)) (⟨i.val - (n + 3) * (n + 2), by omega⟩ : Fin (n + 3)) =
        i := Fin.ext (by simp only [Fin.natAdd]; omega)
    have h : x (Fin.natAdd _ _) = true ↔ y (Fin.natAdd _ _) = true := h
    rw [e] at h
    exact Bool.eq_iff_iff.2 h

/-! ### A door that leaves the box -/

/-- The slot in the lid. It is one cube wide and lies over the layer in which the open door stands.
The straight shaft above it stands for the space outside the box. -/
def slot (N M : Nat) : Solid := fun x y z => y = 2 ∧ -1 ≤ x ∧ x ≤ 8 * M ∧ N + 4 ≤ z

/-- The hollow of the box with a slot. -/
def ported (D : Plan) : Solid := fun x y z => D.hollow x y z ∨ slot D.plates D.rods x y z

/-- The plates of the box with a slot. Plate number 0 is the door. Its lowest row is cut away
between the two ends. So its holes are open from below, and it can be lifted off the rods like a
comb. -/
def comb (D : Plan) (i : Int) : Solid := fun x y z =>
  D.plate i x y z ∧ (i = 0 → z = -1 → x < 0 ∨ x = 8 * D.rods)

/-- The door has one place where it is closed. Where it is open it can go straight up. -/
theorem comb_place (D : Plan) (some : 0 < D.plates) (d : Place)
    (h : ∀ x y z, Covers (comb D 0) d x y z → ported D x y z) :
    d.1 = 0 ∧ ((d.2.1 = 0 ∧ d.2.2 = 0) ∨ (d.2.1 = 1 ∧ 0 ≤ d.2.2)) := by
  obtain ⟨dx, dy, dz⟩ := d
  have a := h (-1 + dx) (1 + dy) (-1 + dz)
    ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩, fun _ _ => by simp only; omega⟩
  have b := h (8 * D.rods + dx) (1 + dy) (3 + D.plates + dz)
    ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩, fun _ _ => by simp only; omega⟩
  simp only [ported, slot, Plan.hollow, Plan.window] at a b ⊢
  omega

/-- The other plates are wider than the slot, so they have the same two places as before. -/
theorem wide_place (D : Plan) (i : Int) (i0 : 0 < i) (iN : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (comb D i) d x y z → ported D x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩, fun e => absurd e (by omega)⟩
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz)
    ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩, fun e => absurd e (by omega)⟩
  simp only [ported, slot, Plan.hollow, Plan.window] at a b ⊢
  omega

/-- A rod is longer than the slot is wide, so no part of it is ever in the slot. -/
theorem rod_inside (D : Plan) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z → ported D x y z) :
    ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z := by
  obtain ⟨dx, dy, dz⟩ := d
  have core : ∀ t, -1 - r ≤ t → t ≤ 3 * D.plates + D.rods - r →
      ported D (8 * r + 2 + dx) (t + dy) dz := fun t t0 t1 =>
    h _ _ _ ⟨by simp only; omega, .inl ⟨by simp only; omega, by simp only; omega,
      by simp only; omega⟩⟩
  have height : dz < D.plates + 4 := by
    have a := core (-1 - r) (by omega) (by omega)
    have b := core (-r) (by omega) (by omega)
    rcases a with a | a
    · exact (hollow_closed D a).2.2.2.2.2
    · rcases b with b | b
      · exact (hollow_closed D b).2.2.2.2.2
      · have a := a.1
        have b := b.1
        omega
  intro x y z c
  rcases h x y z c with g | g
  · exact g
  · have e : z - dz = 0 := c.1
    have g := g.2.2.2
    omega

/-- **The box with an exit.** It is the box of `PlatesOnRods.lean` with a slot in its lid, and its
first plate is a comb. This plate is the door. -/
noncomputable def exitBox [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Box V where
  Part := (V ⊕ H) ⊕ Fin F.length
  hollow := ported (plan number (size (V ⊕ H)) F)
  shape p := match p with
    | .inl i => comb (plan number (size (V ⊕ H)) F) (number i)
    | .inr r => (plan number (size (V ⊕ H)) F).rod (r.val : Int)
  shown v := .inl (.inl v)

open Classical in
/-- The door is lifted by `h` cubes and everything else stays. -/
noncomputable def lifted {m : Nat} (d : V) (a : (V ⊕ H) ⊕ Fin m → Place) (h : Int) :
    (V ⊕ H) ⊕ Fin m → Place := fun p =>
  if p = .inl (.inl d) then ((a p).1, (a p).2.1, (a p).2.2 + h) else a p

theorem lifted_door {m : Nat} (d : V) (a : (V ⊕ H) ⊕ Fin m → Place) (h : Int) :
    lifted d a h (.inl (.inl d)) =
      ((a (.inl (.inl d))).1, (a (.inl (.inl d))).2.1, (a (.inl (.inl d))).2.2 + h) := if_pos rfl

theorem lifted_rest {m : Nat} (d : V) (a : (V ⊕ H) ⊕ Fin m → Place) (h : Int)
    {p : (V ⊕ H) ⊕ Fin m} (ne : p ≠ .inl (.inl d)) : lifted d a h p = a p := if_neg ne

theorem lifted_zero {m : Nat} (d : V) (a : (V ⊕ H) ⊕ Fin m → Place) : lifted d a 0 = a := by
  funext p
  by_cases e : p = .inl (.inl d)
  · rw [e, lifted_door, Int.add_zero]
  · exact lifted_rest d a 0 e

/-- The next step on the way up. -/
theorem lifted_slide {m : Nat} (d : V) (a : (V ⊕ H) ⊕ Fin m → Place) (h : Nat) :
    Slide (.inl (.inl d)) (lifted d a h) (lifted d a (h + 1 : Nat)) := by
  constructor
  · rw [lifted_door, lifted_door]
    exact .inr (.inr ⟨rfl, rfl, .inl (by simp only; omega)⟩)
  · intro q ne
    rw [lifted_rest d a _ ne, lifted_rest d a _ ne]

section exit

variable [Listed V] [Listed H] {F : List (Rule (V ⊕ H))} {d : V}
  {a : (V ⊕ H) ⊕ Fin F.length → Place}

/-- The parts of the box with an exit are parts of the closed box, or a little less. -/
theorem thin {p : (V ⊕ H) ⊕ Fin F.length} {c : Place} {x y z : Int}
    (h : Covers ((exitBox F).shape p) c x y z) : Covers ((box F).shape p) c x y z := by
  cases p with
  | inl i => exact h.1
  | inr r => exact h

theorem some_plate (d : V) : 0 < (plan number (size (V ⊕ H)) F).plates :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (number_lt (.inl d : V ⊕ H))

/-- All places of all parts. -/
theorem exit_places (first : number (.inl d : V ⊕ H) = 0) (fits : (exitBox F).Fits a) :
    (∀ i : V ⊕ H, i ≠ .inl d →
      (a (.inl i)).1 = 0 ∧ ((a (.inl i)).2.1 = 0 ∨ (a (.inl i)).2.1 = 1) ∧ (a (.inl i)).2.2 = 0) ∧
    (∀ r : Fin F.length, ((a (.inr r)).1 = 0 ∨ (a (.inr r)).1 = 1) ∧ (a (.inr r)).2.1 = 0 ∧
      ((a (.inr r)).2.2 = 0 ∨ (a (.inr r)).2.2 = 1) ∧
      ¬ (plan number (size (V ⊕ H)) F).spoiled r.val) ∧
    (a (.inl (.inl d))).1 = 0 ∧
      (((a (.inl (.inl d))).2.1 = 0 ∧ (a (.inl (.inl d))).2.2 = 0) ∨
        ((a (.inl (.inl d))).2.1 = 1 ∧ 0 ≤ (a (.inl (.inl d))).2.2)) := by
  refine ⟨fun i ne => ?_, fun r => ?_, ?_⟩
  · have pos : number i ≠ 0 := fun e => ne (number_inj _ _ (e.trans first.symm))
    exact wide_place (plan number (size (V ⊕ H)) F) (number i) (by omega)
      (Int.ofNat_lt.mpr (number_lt i)) _ (fits.inside (.inl i))
  · exact rod_place (plan number (size (V ⊕ H)) F) r.val (by omega) (Int.ofNat_lt.mpr r.isLt) _
      (rod_inside (plan number (size (V ⊕ H)) F) r.val (by omega) (Int.ofNat_lt.mpr r.isLt) _
        (fits.inside (.inr r)))
  · refine comb_place (plan number (size (V ⊕ H)) F) (some_plate d) _ fun x y z h => ?_
    refine fits.inside (.inl (.inl d)) x y z ?_
    show Covers (comb (plan number (size (V ⊕ H)) F) (number (.inl d : V ⊕ H) : Nat)) _ x y z
    rw [first]
    exact h

/-- **While the door is in its chamber, the exit changes nothing.** The full arrangements are those
of the closed box. -/
theorem exit_home (first : number (.inl d : V ⊕ H) = 0) (home : (a (.inl (.inl d))).2.2 = 0) :
    (exitBox F).Fits a ↔ (box F).Fits a := by
  constructor
  · intro fits
    obtain ⟨plates, rods, door⟩ := exit_places first fits
    have hp : ∀ i, (a (.inl i)).1 = 0 ∧ ((a (.inl i)).2.1 = 0 ∨ (a (.inl i)).2.1 = 1) ∧
        (a (.inl i)).2.2 = 0 := by
      intro i
      by_cases e : i = .inl d
      · rw [e]
        exact ⟨door.1, door.2.imp And.left And.left, home⟩
      · exact plates i e
    have at_plate : ∀ i, a (.inl i) = (0, (a (.inl i)).2.1, 0) := fun i =>
      Prod.ext (hp i).1 (Prod.ext rfl (hp i).2.2)
    have at_rod : ∀ r : Fin F.length, a (.inr r) = ((a (.inr r)).1, 0, (a (.inr r)).2.2) := fun r =>
      Prod.ext rfl (Prod.ext (rods r).2.1 rfl)
    have touch : ∀ (r : Fin F.length) (i : V ⊕ H) (x y z : Int),
        Covers ((box F).shape (.inr r)) (a (.inr r)) x y z →
        Covers ((box F).shape (.inl i)) (a (.inl i)) x y z → False := by
      intro r i x y z h g
      have h' := h
      rw [at_rod r] at h'
      have cube := rod_cube (plan number (size (V ⊕ H)) F) r.val (rods r).2.2.2 _ _ (rods r).1
        x y z h'
      refine fits.apart (.inr r) (.inl i) (fun e => nomatch e) x y z h ⟨g, fun _ _ => ?_⟩
      have up := (rods r).2.2.1
      have flat := (hp i).2.2
      omega
    constructor
    · intro p x y z h
      cases p with
      | inl i =>
        have h : Covers ((plan number (size (V ⊕ H)) F).plate (number i)) (a (.inl i)) x y z := h
        rw [at_plate i] at h
        exact plate_fits (plan number (size (V ⊕ H)) F) (number i) (by omega)
          (Int.ofNat_lt.mpr (number_lt i)) _ (hp i).2.1 x y z h
      | inr r =>
        exact rod_inside (plan number (size (V ⊕ H)) F) r.val (by omega)
          (Int.ofNat_lt.mpr r.isLt) _ (fits.inside (.inr r)) x y z h
    · intro p q ne x y z h g
      cases p with
      | inl i =>
        cases q with
        | inl j =>
          have h : Covers ((plan number (size (V ⊕ H)) F).plate (number i)) (a (.inl i)) x y z := h
          have g : Covers ((plan number (size (V ⊕ H)) F).plate (number j)) (a (.inl j)) x y z := g
          rw [at_plate i] at h
          rw [at_plate j] at g
          exact plates_apart (plan number (size (V ⊕ H)) F) (number i) (number j)
            (fun e => ne (congrArg Sum.inl (number_inj _ _ (Int.ofNat.inj e)))) _ _
            (hp i).2.1 (hp j).2.1 x y z h g
        | inr r => exact touch r i x y z g h
      | inr r =>
        cases q with
        | inl j => exact touch r j x y z h g
        | inr t => exact fits.apart (.inr r) (.inr t) ne x y z h g
  · intro fits
    constructor
    · intro p x y z h
      exact .inl (fits.inside p x y z (thin h))
    · intro p q ne x y z h g
      exact fits.apart p q ne x y z (thin h) (thin g)

/-- The door is the third choice of every rule that forbids to open it. -/
def Third (F : List (Rule (V ⊕ H))) (d : V) : Prop :=
  ∀ c, c ∈ F → (.inl d, false) ∈ c → choice c 2 = some (.inl d, false)

/-- **An open door can be lifted straight out of the box.** It meets nothing on its way. -/
theorem exit_lift (small : ∀ c, c ∈ F → c.length ≤ 3) (first : number (.inl d : V ⊕ H) = 0)
    (third : Third F d) (fits : (box F).Fits a) (on : (box F).look a d = true) (h : Nat) :
    (exitBox F).Fits (lifted d a h) := by
  have home : (a (.inl (.inl d))).2.2 = 0 := by
    obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fits
    rfl
  by_cases zero : h = 0
  · rw [zero]
    show (exitBox F).Fits (lifted d a 0)
    rw [lifted_zero]
    exact (exit_home first home).2 fits
  obtain ⟨s, w, rfl, ok⟩ := (fits_iff number_inj number_lt small a).1 fits
  have up : s (.inl d) = true := by
    have on : decide (bit (s (.inl d)) = 1) = true := on
    cases e : s (.inl d) with
    | true => rfl
    | false =>
      rw [e] at on
      exact absurd on (by decide)
  have door : lifted d (PlatesOnRods.place s w) h (.inl (.inl d)) = (0, 1, (h : Int)) := by
    rw [lifted_door]
    show ((0, bit (s (.inl d)), 0 + (h : Int)) : Place) = _
    rw [up, Int.zero_add]
    rfl
  have plates := some_plate (F := F) d
  have shape : ∀ {x y z : Int}, Covers ((exitBox F).shape (.inl (.inl d))) (0, 1, (h : Int)) x y z →
      comb (plan number (size (V ⊕ H)) F) 0 x (y - 1) (z - h) := by
    intro x y z c
    have c : comb (plan number (size (V ⊕ H)) F) (number (.inl d : V ⊕ H) : Nat) (x - 0) (y - 1)
      (z - h) := c
    rw [first, Int.sub_zero] at c
    exact c
  have touch : ∀ (p : (V ⊕ H) ⊕ Fin F.length), p ≠ .inl (.inl d) → ∀ x y z,
      Covers ((exitBox F).shape (.inl (.inl d))) (0, 1, (h : Int)) x y z →
      Covers ((exitBox F).shape p) (PlatesOnRods.place s w p) x y z → False := by
    intro p ne x y z hd hp
    have c := shape hd
    obtain ⟨⟨hy, x0, xM, z0, _, holes⟩, teeth⟩ := c
    cases p with
    | inl i =>
      have hi : y - bit (s i) = 3 * (number i : Int) + 1 := hp.1.1
      have b := bit_or (s i)
      have e : number i = 0 := by omega
      exact ne (congrArg Sum.inl (number_inj _ _ (e.trans first.symm)))
    | inr r =>
      have good : ¬ (plan number (size (V ⊕ H)) F).spoiled r.val := fun empty =>
        (ok r).1 (nth_get F r ▸ empty)
      have rM : (r.val : Int) < (plan number (size (V ⊕ H)) F).rods := Int.ofNat_lt.mpr r.isLt
      obtain ⟨hz, hx, x5, cube⟩ := rod_cube (plan number (size (V ⊕ H)) F) r.val good _ _
        (bit_or _) x y z hp
      have b := bit_or (w r).2
      have inner : ¬ (x < 0 ∨ x = 8 * ((plan number (size (V ⊕ H)) F).rods : Int)) := by omega
      have high : z - h ≠ -1 := fun e => inner (teeth rfl e)
      have ground : z - h = 0 := by omega
      have upper : bit (w r).2 = 1 := by omega
      have side : x % 8 ≤ 1 ∨ 4 ≤ x % 8 := by omega
      rcases cube with cube | cube | ⟨⟨sharp, l, hl, layer⟩, -, -⟩
      · omega
      · omega
      · -- The rod has an arm in the layer of the open door, so its rule names the door.
        have e : number l.1 = 0 ∧ l.2 = false := by
          have layer : y = 3 * (number l.1 : Int) + (if l.2 then 1 else 2) := layer
          cases q : l.2 with
          | false =>
            rw [q] at layer
            simp only [Bool.false_eq_true, if_false] at layer
            exact ⟨by omega, rfl⟩
          | true =>
            rw [q] at layer
            simp only [if_true] at layer
            omega
        have name : l = (.inl d, false) :=
          Prod.ext (number_inj _ _ (e.1.trans first.symm)) e.2
        rw [nth_get] at hl sharp
        have last := third _ (List.get_mem F r.val r.isLt) (name ▸ hl)
        obtain ⟨m, hm, met⟩ := (ok r).2 sharp
        have two : use (w r) = 2 := by
          have t : (w r).2 = true := bit_inj upper
          unfold use
          rw [t]
          rfl
        rw [two] at hm
        have same : m = (.inl d, false) := Option.some.inj (hm.symm.trans last)
        rw [same] at met
        exact absurd (up.symm.trans met) (by simp)
  constructor
  · intro p x y z c
    by_cases e : p = .inl (.inl d)
    · subst e
      rw [door] at c
      obtain ⟨⟨hy, x0, xM, z0, -, -⟩, -⟩ := shape c
      by_cases below : z ≤ 3 + (plan number (size (V ⊕ H)) F).plates
      · exact .inl (.inl (by omega))
      · refine .inr ⟨by omega, by omega, by omega, by omega⟩
    · rw [lifted_rest d _ _ e] at c
      exact .inl (fits.inside p x y z (thin c))
  · intro p q ne x y z hp hq
    by_cases e : p = .inl (.inl d)
    · subst e
      rw [door] at hp
      rw [lifted_rest d _ _ fun e => ne e.symm] at hq
      exact touch q (fun e => ne e.symm) x y z hp hq
    · rw [lifted_rest d _ _ e] at hp
      by_cases f : q = .inl (.inl d)
      · subst f
        rw [door] at hq
        exact touch p e x y z hq hp
      · rw [lifted_rest d _ _ f] at hq
        exact fits.apart p q ne x y z (thin hp) (thin hq)

/-- Every cube of the door lies above the box. -/
def Outside (F : List (Rule (V ⊕ H))) (d : V) (a : (V ⊕ H) ⊕ Fin F.length → Place) : Prop :=
  ∀ x y z, Covers ((exitBox F).shape (.inl (.inl d))) (a (.inl (.inl d))) x y z →
    (high (size (V ⊕ H)) F.length).2.2 < z

/-- The door is in its chamber. -/
def Indoors {m : Nat} (d : V) (a : (V ⊕ H) ⊕ Fin m → Place) : Prop := (a (.inl (.inl d))).2.2 = 0

theorem fits_indoors (small : ∀ c, c ∈ F → c.length ≤ 3) (fits : (box F).Fits a) :
    Indoors d a := by
  obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fits
  rfl

/-- After it is lifted by the height of the box, the door is outside. -/
theorem lifted_outside (indoors : Indoors d a) {h : Nat} (far : size (V ⊕ H) + 6 ≤ h) :
    Outside F d (lifted d a h) := by
  intro x y z c
  rw [lifted_door] at c
  have low : -1 ≤ z - ((a (.inl (.inl d))).2.2 + h) := c.1.2.2.2.1
  have e : (a (.inl (.inl d))).2.2 = 0 := indoors
  show ((size (V ⊕ H) : Nat) : Int) + 4 < z
  omega

/-- A door outside the box is not in its chamber. -/
theorem outside_left (out : Outside F d a) : ¬ Indoors d a := by
  intro e
  have e : (a (.inl (.inl d))).2.2 = 0 := e
  have lt : (number (.inl d : V ⊕ H) : Int) < (plan number (size (V ⊕ H)) F).plates :=
    Int.ofNat_lt.mpr (number_lt _)
  have h := out (-1 + (a (.inl (.inl d))).1)
    (3 * (number (.inl d : V ⊕ H) : Int) + 1 + (a (.inl (.inl d))).2.1)
    (-1 + (a (.inl (.inl d))).2.2)
    ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, fun _ _ => by omega⟩
  have h : ((size (V ⊕ H) : Nat) : Int) + 4 < -1 + (a (.inl (.inl d))).2.2 := h
  omega

/-- **The door can leave exactly when it is open.** In a full arrangement with the door in its
chamber the door can be lifted to every height, and so out of the box, if and only if it is open. If
it is closed, it can't be lifted at all. -/
theorem exit_iff (small : ∀ c, c ∈ F → c.length ≤ 3) (first : number (.inl d : V ⊕ H) = 0)
    (third : Third F d) (fits : (box F).Fits a) :
    ((∀ h : Nat, (exitBox F).Fits (lifted d a h)) ↔ (box F).look a d = true) ∧
      ((∃ h : Nat, 0 < h ∧ (exitBox F).Fits (lifted d a h)) ↔ (box F).look a d = true) := by
  have only : ∀ h : Nat, 0 < h → (exitBox F).Fits (lifted d a h) → (box F).look a d = true := by
    intro h pos up
    have place := (exit_places first up).2.2.2
    rw [lifted_door] at place
    have e : (a (.inl (.inl d))).2.2 = 0 := fits_indoors small fits
    rcases place with ⟨_, z⟩ | ⟨y, _⟩
    · have z : (a (.inl (.inl d))).2.2 + (h : Int) = 0 := z
      omega
    · exact decide_eq_true y
  exact ⟨⟨fun h => only 1 Nat.one_pos (h 1), fun on h => exit_lift small first third fits on h⟩,
    fun ⟨h, pos, up⟩ => only h pos up,
    fun on => ⟨1, Nat.one_pos, exit_lift small first third fits on 1⟩⟩

/-- Lifting the door does not change what the box says. -/
theorem lifted_look (d : V) (a : (V ⊕ H) ⊕ Fin F.length → Place) (h : Int) :
    (exitBox F).look (lifted d a h) = (exitBox F).look a := by
  funext v
  show decide ((lifted d a h (.inl (.inl v))).2.1 = 1) = decide ((a (.inl (.inl v))).2.1 = 1)
  by_cases e : (Sum.inl (Sum.inl v) : (V ⊕ H) ⊕ Fin F.length) = .inl (.inl d)
  · rw [e, lifted_door]
  · rw [lifted_rest d a h e]

/-- A play of the closed box is a play of the box with an exit. -/
theorem exit_play {law : Law V} {read : (V → Bool) → P} {b : (V ⊕ H) ⊕ Fin F.length → Place}
    (small : ∀ c, c ∈ F → c.length ≤ 3) (first : number (.inl d : V ⊕ H) = 0)
    (p : Run (Box.Slides (box F) law) (fun a => read ((box F).look a)) a k b) :
    Run (Box.Slides (exitBox F) law) (fun a => read ((exitBox F).look a)) a k b := by
  have step : ∀ {b c}, Box.Slides (box F) law b c → Box.Slides (exitBox F) law b c :=
    fun ⟨fb, fc, move, ok⟩ => ⟨(exit_home first (fits_indoors small fb)).2 fb,
      (exit_home first (fits_indoors small fc)).2 fc, move, ok⟩
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih (step h) e
  | turn _ h e ih => exact .turn ih (step h) e

/-- From an arrangement with an open door, the door goes up step by step. -/
theorem goes_up {law : Law V} (refl : ∀ x, law x x) {read : (V → Bool) → P}
    (up : ∀ h : Nat, (exitBox F).Fits (lifted d a h)) :
    ∀ h : Nat, Run (Box.Slides (exitBox F) law) (fun a => read ((exitBox F).look a)) a 0
      (lifted d a h)
  | 0 => by
    have e : lifted d a ((0 : Nat) : Int) = a := lifted_zero d a
    rw [e]
    exact .stay
  | h + 1 => by
    refine .still (goes_up refl up h) ⟨up h, up (h + 1), ⟨_, lifted_slide d a h⟩, ?_⟩ ?_
    · rw [lifted_look, lifted_look]
      exact refl _
    · show read _ = read _
      rw [lifted_look, lifted_look]

/-- **Taking apart and opening are the same goal.** This holds for every house rule and for every
reading. The door can be taken out of the box with at most `k` changes of the reading if and only if
it can be opened in the closed box with at most `k` changes of the reading. By `every_door` the two
conditions on the list of rules are no restriction. -/
theorem apart_iff {law : Law V} (refl : ∀ x, law x x) {read : (V → Bool) → P}
    (small : ∀ c, c ∈ F → c.length ≤ 3) (first : number (.inl d : V ⊕ H) = 0) (third : Third F d)
    (fits : (box F).Fits a) (k : Nat) :
    (∃ b j, j ≤ k ∧ Outside F d b ∧
      Run (Box.Slides (exitBox F) law) (fun a => read ((exitBox F).look a)) a j b) ↔
    ∃ b j, j ≤ k ∧ (box F).look b d = true ∧
      Run (Box.Slides (box F) law) (fun a => read ((box F).look a)) a j b := by
  constructor
  · rintro ⟨b, j, le, out, p⟩
    -- Cut the play where the door leaves its chamber.
    have cut : ∀ {j b}, Run (Box.Slides (exitBox F) law) (fun a => read ((exitBox F).look a)) a j b →
        (Indoors d b ∧ Run (Box.Slides (box F) law) (fun a => read ((box F).look a)) a j b) ∨
        ∃ c i, i ≤ j ∧ (box F).look c d = true ∧
          Run (Box.Slides (box F) law) (fun a => read ((box F).look a)) a i c := by
      intro j b p
      have leave : ∀ {b c : (V ⊕ H) ⊕ Fin F.length → Place}, Box.Slides (exitBox F) law b c →
          Indoors d b → Box.Slides (box F) law b c ∨ (box F).look b d = true := by
        intro b c ⟨fb, fc, ⟨q, move⟩, ok⟩ ib
        by_cases ic : Indoors d c
        · exact .inl ⟨(exit_home first ib).1 fb, (exit_home first ic).1 fc, ⟨q, move⟩, ok⟩
        · have ib : (b (.inl (.inl d))).2.2 = 0 := ib
          have ic : (c (.inl (.inl d))).2.2 ≠ 0 := ic
          have e : (Sum.inl (Sum.inl d) : (V ⊕ H) ⊕ Fin F.length) = q :=
            Classical.byContradiction fun ne => ic (by rw [move.2 _ ne, ib])
          have near := move.1
          rw [← e] at near
          have pb := (exit_places first fb).2.2
          have pc := (exit_places first fc).2.2
          have h : (b (.inl (.inl d))).2.1 = 1 := by
            unfold Near at near
            omega
          exact .inr (decide_eq_true h)
      induction p with
      | stay => exact .inl ⟨fits_indoors small fits, .stay⟩
      | @still i b c _ h e ih =>
        rcases ih with ⟨ib, r⟩ | ih
        · by_cases ic : Indoors d c
          · exact .inl ⟨ic, .still r ⟨(exit_home first ib).1 h.1, (exit_home first ic).1 h.2.1,
              h.2.2⟩ e⟩
          · rcases leave h ib with s | on
            · exact absurd (fits_indoors small s.2.1) ic
            · exact .inr ⟨b, i, Nat.le_refl i, on, r⟩
        · exact .inr ih
      | @turn i b c _ h e ih =>
        rcases ih with ⟨ib, r⟩ | ⟨c', i', le, on, r⟩
        · by_cases ic : Indoors d c
          · exact .inl ⟨ic, .turn r ⟨(exit_home first ib).1 h.1, (exit_home first ic).1 h.2.1,
              h.2.2⟩ e⟩
          · rcases leave h ib with s | on
            · exact absurd (fits_indoors small s.2.1) ic
            · exact .inr ⟨b, i, Nat.le_succ i, on, r⟩
        · exact .inr ⟨c', i', Nat.le_succ_of_le le, on, r⟩
    rcases cut p with ⟨home, _⟩ | ⟨c, i, le', on, r⟩
    · exact absurd home (outside_left out)
    · exact ⟨c, i, Nat.le_trans le' le, on, r⟩
  · rintro ⟨b, j, le, on, p⟩
    have fb : (box F).Fits b := by
      cases p with
      | stay => exact fits
      | still _ h _ => exact h.2.1
      | turn _ h _ => exact h.2.1
    have up := (exit_iff small first third fb).1.2 on
    exact ⟨_, j, le, lifted_outside (fits_indoors small fb) (Nat.le_refl _),
      (exit_play small first p).trans (goes_up refl up _)⟩

/-- **After the door has left, the rest of the box is still in order.** If no rule asks for an open
door, then the door of any full arrangement can be put into its chamber and closed, and nothing else
changes. -/
theorem lowered (first : number (.inl d : V ⊕ H) = 0) (never : ∀ c, c ∈ F → (.inl d, true) ∉ c)
    (fits : (exitBox F).Fits a) : ∃ b : (V ⊕ H) ⊕ Fin F.length → Place, (box F).Fits b ∧
      (box F).look b d = false ∧ ∀ p, p ≠ .inl (.inl d) → b p = a p := by
  have plates := some_plate (F := F) d
  obtain ⟨wide, rods, -⟩ := exit_places first fits
  obtain ⟨b, hb, rest⟩ : ∃ b : (V ⊕ H) ⊕ Fin F.length → Place,
      b (.inl (.inl d)) = (0, 0, 0) ∧ ∀ p, p ≠ .inl (.inl d) → b p = a p := by
    open Classical in
    exact ⟨fun p => if p = .inl (.inl d) then (0, 0, 0) else a p, if_pos rfl, fun p ne => if_neg ne⟩
  have home : Indoors d b := by
    show (b (.inl (.inl d))).2.2 = 0
    rw [hb]
  have shape : ∀ {x y z : Int}, Covers ((exitBox F).shape (.inl (.inl d))) (0, 0, 0) x y z →
      Covers ((plan number (size (V ⊕ H)) F).plate 0) (0, 0, 0) x y z := by
    intro x y z c
    have c : Covers ((plan number (size (V ⊕ H)) F).plate (number (.inl d : V ⊕ H) : Nat))
      (0, 0, 0) x y z := c.1
    rw [first] at c
    exact c
  have touch : ∀ (p : (V ⊕ H) ⊕ Fin F.length), p ≠ .inl (.inl d) → ∀ x y z,
      Covers ((exitBox F).shape (.inl (.inl d))) (0, 0, 0) x y z →
      Covers ((exitBox F).shape p) (a p) x y z → False := by
    intro p ne x y z hd hp
    have c := shape hd
    cases p with
    | inl i =>
      have ni : i ≠ .inl d := fun e => ne (congrArg Sum.inl e)
      have hi : y - (a (.inl i)).2.1 = 3 * (number i : Int) + 1 := hp.1.1
      have hy : y - 0 = 3 * 0 + 1 := c.1
      have b := (wide i ni).2.1
      have e : number i = 0 := by omega
      exact ni (number_inj _ _ (e.trans first.symm))
    | inr r =>
      have at_rod : a (.inr r) = ((a (.inr r)).1, 0, (a (.inr r)).2.2) :=
        Prod.ext rfl (Prod.ext (rods r).2.1 rfl)
      rw [at_rod] at hp
      have nr := List.get_mem F r.val r.isLt
      have sound : (plan number (size (V ⊕ H)) F).arm r.val 1 → False := by
        rintro ⟨_, l, hl, layer⟩
        have layer : (1 : Int) = 3 * (number l.1 : Int) + (if l.2 then 1 else 2) := layer
        rw [nth_get] at hl
        cases q : l.2 with
        | false =>
          rw [q] at layer
          simp only [Bool.false_eq_true, if_false] at layer
          omega
        | true =>
          rw [q] at layer
          simp only [if_true] at layer
          have e : number l.1 = 0 := by omega
          have name : l = (.inl d, true) := Prod.ext (number_inj _ _ (e.trans first.symm)) q
          exact never _ nr (name ▸ hl)
      obtain ⟨hz, hx, x5, cube⟩ := rod_cube (plan number (size (V ⊕ H)) F) r.val (rods r).2.2.2
        _ _ (rods r).1 x y z hp
      have rM : (r.val : Int) < (plan number (size (V ⊕ H)) F).rods := Int.ofNat_lt.mpr r.isLt
      have high := (rods r).2.2.1
      have plate := plate_cube (plan number (size (V ⊕ H)) F) 0 0 x y z c (by omega) (by omega)
        (by omega) (by omega) x5
      rcases cube with cube | cube | ⟨arm, -, -⟩
      · omega
      · omega
      · have e : y = 1 := by omega
        exact sound (e ▸ arm)
  refine ⟨b, (exit_home first home).1 ⟨fun p x y z c => ?_, fun p q ne x y z hp hq => ?_⟩, ?_, rest⟩
  · by_cases e : p = .inl (.inl d)
    · subst e
      rw [hb] at c
      exact .inl (plate_fits (plan number (size (V ⊕ H)) F) 0 (Int.le_refl 0) (by omega) 0
        (.inl rfl) x y z (shape c))
    · rw [rest p e] at c
      exact fits.inside p x y z c
  · by_cases e : p = .inl (.inl d)
    · subst e
      rw [hb] at hp
      rw [rest q fun e => ne e.symm] at hq
      exact touch q (fun e => ne e.symm) x y z hp hq
    · rw [rest p e] at hp
      by_cases f : q = .inl (.inl d)
      · subst f
        rw [hb] at hq
        exact touch p e x y z hq hp
      · rw [rest q f] at hq
        exact fits.apart p q ne x y z hp hq
  · show decide ((b (.inl (.inl d))).2.1 = 1) = false
    rw [hb]
    rfl

end exit

/-! ### Putting the box with an exit together

All parts but the door go in as in `PlatesOnRods.lean`. The door goes in last, through its slot, and
it stays whole. -/

/-- A way in a part of a solid is a way in the solid. -/
theorem way_mono {s t : Solid} (sub : ∀ x y z, s x y z → t x y z) {a b : Place} (w : Way s a b) :
    Way t a b := by
  induction w with
  | stay h => exact .stay (sub _ _ _ h)
  | step _ near inside ih => exact .step ih near (sub _ _ _ inside)

/-- The door is one block. It holds together through everything above its holes. -/
theorem comb_whole (D : Plan) (some : 0 < D.plates) : Whole (comb D 0) := by
  have full : ∀ x z : Int, -1 ≤ x → x ≤ 8 * D.rods → 2 ≤ z → z ≤ 3 + D.plates → comb D 0 x 1 z :=
    fun x z h1 h2 h3 h4 => ⟨⟨by omega, by omega, h2, by omega, by omega,
      .inr (.inr (.inr (.inl h3)))⟩, fun _ _ => by omega⟩
  have teeth : ∀ x z : Int, -1 ≤ x → x ≤ 8 * D.rods → 0 ≤ z → z ≤ 3 + D.plates →
      x < 0 ∨ x = 8 * D.rods ∨ 6 ≤ x % 8 → comb D 0 x 1 z := by
    intro x z h1 h2 h3 h4 h
    refine ⟨⟨by omega, by omega, h2, by omega, by omega, ?_⟩, fun _ _ => by omega⟩
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
  refine whole_of_root (-1, 1, 2) (full (-1) 2 (by omega) (by omega) (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ h
  have cube : comb D 0 x y z := h
  obtain ⟨⟨hy, h1, h2, h3, h4, holes⟩, low⟩ := cube
  have hy : y = 1 := by omega
  subst hy
  have go : ∀ {a b c : Place}, At (comb D 0) a → Way (comb D 0) b c → Near a b →
      Way (comb D 0) a c := fun ha w near => (Way.step (.stay ha) near w.start).trans w
  have top : ∀ x z : Int, -1 ≤ x → x ≤ 8 * D.rods → 2 ≤ z → z ≤ 3 + D.plates →
      Way (comb D 0) (x, 1, z) (-1, 1, 2) := fun x z h1 h2 h3 h4 =>
    (way_x (a := x) (b := -1) fun t ht => full t z (by omega) (by omega) h3 h4).trans
      (way_z (a := z) (b := 2) fun t ht =>
        full (-1) t (by omega) (by omega) (by omega) (by omega))
  have tooth : ∀ x : Int, -1 ≤ x → x ≤ 8 * D.rods → x < 0 ∨ x = 8 * D.rods ∨ 6 ≤ x % 8 →
      Way (comb D 0) (x, 1, 0) (-1, 1, 2) := fun x h1 h2 h =>
    (way_z (a := 0) (b := 2) fun t ht =>
      teeth x t h1 h2 (by omega) (by omega) h).trans (top x 2 h1 h2 (by omega) (by omega))
  have one : ∀ x : Int, comb D 0 x 1 1 → -1 ≤ x → x ≤ 8 * D.rods →
      Way (comb D 0) (x, 1, 1) (-1, 1, 2) := fun x h h1 h2 =>
    go h (top x 2 h1 h2 (by omega) (by omega)) (.inr (.inr ⟨rfl, rfl, .inl rfl⟩))
  by_cases z2 : 2 ≤ z
  · exact top x z (by omega) h2 z2 (by omega)
  by_cases z1 : z = 1
  · subst z1
    exact one x h (by omega) h2
  by_cases z0 : z = 0
  · subst z0
    by_cases side : x < 0 ∨ x = 8 * D.rods ∨ 6 ≤ x % 8
    · exact tooth x (by omega) h2 side
    rcases holes with g | g | g | g | g | g | g | g | g
    · exact absurd (.inl g) side
    · exact absurd (.inr (.inl g)) side
    · omega
    · omega
    · exact absurd (.inr (.inr g)) side
    · have up : comb D 0 x 1 1 := ⟨⟨by omega, h1, h2, by omega, by omega,
        .inr (.inr (.inr (.inr (.inr (.inl g)))))⟩, fun _ e => absurd e (by omega)⟩
      exact go h (one x up (by omega) h2) (.inr (.inr ⟨rfl, rfl, .inl rfl⟩))
    · exact go h (tooth (x - 1) (by omega) (by omega) (by omega)) (.inl ⟨.inr rfl, rfl, rfl⟩)
    · exact go h (tooth (x + 1) (by omega) (by omega) (by omega)) (.inl ⟨.inl rfl, rfl, rfl⟩)
    · omega
  · have zl : z = -1 := by omega
    subst zl
    have ends := low rfl rfl
    have side : x < 0 ∨ x = 8 * D.rods ∨ 6 ≤ x % 8 := by omega
    exact go h (tooth x (by omega) h2 side) (.inr (.inr ⟨rfl, rfl, .inl rfl⟩))

/-- The walls of the box with an exit. -/
def shell (D : Plan) : Solid := fun x y z =>
  Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧ ¬ ported D x y z

/-- The lid with its slot is one block, and so is the tray. -/
theorem shell_halves (D : Plan) (some : 0 < D.plates) :
    Whole (over (shell D)) ∧ Whole (under (shell D)) := by
  have corner : ∀ x y z : Int, Inside (low D.plates D.rods) (high D.plates D.rods) x y z ↔
      -1 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  constructor
  · -- Beside the slot the upper layer of the lid is solid.
    have roof : ∀ x y : Int, -1 - D.plates ≤ x → x ≤ 8 * D.rods + 1 → -1 - D.rods ≤ y →
        y ≤ 3 * D.plates + D.rods + 1 → ¬ (y = 2 ∧ -1 ≤ x ∧ x ≤ 8 * D.rods) →
        over (shell D) x y (D.plates + 4) := by
      intro x y h1 h2 h3 h4 beside
      refine ⟨by omega, (corner _ _ _).2 (by omega), ?_⟩
      rintro (h | h)
      · have := hollow_closed D h
        omega
      · exact beside ⟨h.1, h.2.1, h.2.2.1⟩
    refine whole_of_root (-1 - D.plates, 0, D.plates + 4)
      (roof (-1 - D.plates) 0 (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    rintro ⟨x, y, z⟩ ⟨cut, inside, solid⟩
    have cut : 1 ≤ z := cut
    have b := (corner x y z).1 inside
    have beside : ¬ (y = 2 ∧ -1 ≤ x ∧ x ≤ 8 * D.rods) := by
      intro ⟨hy, h1, h2⟩
      refine solid ?_
      show ported D x y z
      by_cases below : z ≤ 3 + D.plates
      · exact .inl (.inl (by omega))
      · exact .inr ⟨by omega, by omega, by omega, by omega⟩
    have rise : Way (over (shell D)) (x, y, z) (x, y, D.plates + 4) :=
      way_z (a := z) (b := D.plates + 4) fun u hu => by
        have zu : z ≤ u := by omega
        refine ⟨by omega, (corner x y u).2 (by omega), ?_⟩
        rintro (h | h)
        · exact solid (.inl (hollow_between D (hollow_zero D h) h (by omega) zu))
        · exact beside ⟨h.1, h.2.1, h.2.2.1⟩
    -- In the layer of the slot go one step aside first.
    obtain ⟨y', hy', far, aside⟩ : ∃ y' : Int, y' ≠ 2 ∧
        (-1 - (D.rods : Int) ≤ y' ∧ y' ≤ 3 * D.plates + D.rods + 1) ∧
        Way (over (shell D)) (x, y, D.plates + 4) (x, y', D.plates + 4) := by
      by_cases e : y = 2
      · refine ⟨1, by omega, by omega, way_y (a := y) (b := 1) fun u hu => ?_⟩
        exact roof x u (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact ⟨y, e, by omega, .stay (roof x y (by omega) (by omega) (by omega) (by omega) beside)⟩
    refine ((rise.trans aside).trans
      (way_x (a := x) (b := -1 - D.plates) fun u hu => ?_)).trans
      (way_y (a := y') (b := 0) fun u hu => ?_)
    · exact roof u y' (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact roof _ u (by omega) (by omega) (by omega) (by omega) (by omega)
  · have same : under (shell D) = under fun x y z =>
        Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧ ¬ D.hollow x y z := by
      funext x y z
      refine propext ⟨fun ⟨cut, inside, solid⟩ => ⟨cut, inside, fun h => solid (.inl h)⟩,
        fun ⟨cut, inside, solid⟩ => ⟨cut, inside, ?_⟩⟩
      rintro (h | h)
      · exact solid h
      · have h := h.2.2.2
        omega
    rw [same]
    exact (walls_halves D).2

/-- The walls with the slot are one block. -/
theorem shell_whole (D : Plan) (some : 0 < D.plates) : Whole (shell D) := by
  obtain ⟨⟨_, up⟩, ⟨_, down⟩⟩ := shell_halves D some
  have side : ∀ z : Int, z = 0 ∨ z = 1 → shell D (-1 - D.plates) 0 z := by
    intro z hz
    refine ⟨show -1 - (D.plates : Int) ≤ -1 - D.plates ∧ -1 - (D.plates : Int) ≤ 8 * D.rods + 1 ∧
      -1 - (D.rods : Int) ≤ 0 ∧ (0 : Int) ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧
      z ≤ D.plates + 4 by omega, ?_⟩
    rintro (h | h)
    · have := hollow_closed D h
      omega
    · have h := h.1
      omega
  refine whole_of_root (-1 - D.plates, 0, 0) (side 0 (.inl rfl)) ?_
  rintro ⟨x, y, z⟩ h
  by_cases cut : 1 ≤ z
  · have first := way_mono (fun _ _ _ h => h.2) (up (x, y, z) (-1 - D.plates, 0, 1) ⟨cut, h⟩
      ⟨Int.le_refl 1, side 1 (.inr rfl)⟩)
    exact .step first (.inr (.inr ⟨rfl, rfl, .inr rfl⟩)) (side 0 (.inl rfl))
  · exact way_mono (fun _ _ _ h => h.2) (down (x, y, z) (-1 - D.plates, 0, 0)
      ⟨by show z ≤ 0; omega, h⟩ ⟨Int.le_refl 0, side 0 (.inl rfl)⟩)

section build

variable [Listed V] [Listed H]

/-- The pieces of the opened box. `none` is the door, which stays whole. -/
abbrev Exits (F : List (Rule (V ⊕ H))) (d : V) :=
  Option (Piece {i : V ⊕ H // i ≠ .inl d} (Fin F.length))

/-- The same piece of the closed box. -/
def Exits.old {F : List (Rule (V ⊕ H))} {d : V} :
    Piece {i : V ⊕ H // i ≠ .inl d} (Fin F.length) → Piece (V ⊕ H) (Fin F.length)
  | .lid => .lid
  | .top i => .top i.1
  | .rod r => .rod r
  | .base i => .base i.1
  | .tray => .tray

/-- The order in which the pieces come off. The door is the first one. -/
def Exits.turn {F : List (Rule (V ⊕ H))} {d : V} : Exits F d → Nat
  | none => 0
  | some p => p.turn + 1

/-- The cubes of every piece while the parts lie as in `a`. -/
def exitPiece (F : List (Rule (V ⊕ H))) (d : V) (a : (V ⊕ H) ⊕ Fin F.length → Place) :
    Exits F d → Solid
  | none => Covers ((exitBox F).shape (.inl (.inl d))) (a (.inl (.inl d)))
  | some .lid => over (shell (plan number (size (V ⊕ H)) F))
  | some (.top i) => piece F a (.top i.1)
  | some (.rod r) => piece F a (.rod r)
  | some (.base i) => piece F a (.base i.1)
  | some .tray => under (shell (plan number (size (V ⊕ H)) F))

/-- **The box with an exit can be put together.** Cut the walls and all plates but the door once, on
one level. Then every piece is one block. In every full arrangement with an open door the door, the
lid, the upper halves of the other plates, the rods and the lower halves can be lifted straight up in
this order. So the tray is filled from above in the opposite order, and the door goes in last. -/
theorem exit_opens {F : List (Rule (V ⊕ H))} {d : V} {a : (V ⊕ H) ⊕ Fin F.length → Place}
    (small : ∀ c, c ∈ F → c.length ≤ 3) (first : number (.inl d : V ⊕ H) = 0) (third : Third F d)
    (fits : (box F).Fits a) (on : (box F).look a d = true) :
    (∀ p, Whole (exitPiece F d a p)) ∧ Lifts (exitPiece F d a) Exits.turn := by
  obtain ⟨whole, lifts⟩ := box_opens small fits
  have plates := some_plate (F := F) d
  have halves := shell_halves (plan number (size (V ⊕ H)) F) plates
  constructor
  · rintro (_ | _ | i | r | i | _)
    · have h := comb_whole (plan number (size (V ⊕ H)) F) plates
      have h : Whole (comb (plan number (size (V ⊕ H)) F) (number (.inl d : V ⊕ H) : Nat)) := by
        rw [first]
        exact h
      exact whole_covers _ h
    · exact halves.1
    · exact whole (.top i.1)
    · exact whole (.rod r)
    · exact whole (.base i.1)
    · exact halves.2
  · -- Every piece is part of a piece of the closed box.
    have less : ∀ (p : Piece {i : V ⊕ H // i ≠ .inl d} (Fin F.length)) x y z,
        exitPiece F d a (some p) x y z → piece F a (Exits.old p) x y z := by
      intro p x y z h
      cases p with
      | lid => exact ⟨h.1, h.2.1, fun g => h.2.2 (.inl g)⟩
      | tray => exact ⟨h.1, h.2.1, fun g => h.2.2 (.inl g)⟩
      | _ => exact h
    have inj : ∀ p q : Piece {i : V ⊕ H // i ≠ .inl d} (Fin F.length),
        Exits.old p = Exits.old q → p = q := by
      intro p q e
      cases p <;> cases q <;> simp only [Exits.old, reduceCtorEq, Piece.top.injEq, Piece.rod.injEq,
        Piece.base.injEq] at e ⊢ <;> first | exact e | exact Subtype.ext e
    have same : ∀ p : Piece {i : V ⊕ H // i ≠ .inl d} (Fin F.length),
        (Exits.old p).turn = p.turn := by
      intro p
      cases p <;> rfl
    intro p q ne turn h x y z hp hq
    cases p with
    | some p =>
      cases q with
      | none => exact absurd turn (Nat.not_succ_le_zero _)
      | some q =>
        refine lifts (Exits.old p) (Exits.old q) (fun e => ne (congrArg some (inj _ _ e))) ?_ h x y z
          (less p _ _ _ hp) (less q x y z hq)
        rw [same, same]
        exact Nat.le_of_succ_le_succ turn
    | none =>
      cases q with
      | none => exact ne rfl
      | some q =>
        have up := exit_lift small first third fits on h
        have cube : Covers ((exitBox F).shape (.inl (.inl d))) (lifted d a h (.inl (.inl d)))
            x y z := by
          have hp := raised hp
          rw [lifted_door]
          have e : z - ((a (.inl (.inl d))).2.2 + (h : Int)) =
              z - (h : Int) - (a (.inl (.inl d))).2.2 := by omega
          show (exitBox F).shape (.inl (.inl d)) (x - (a (.inl (.inl d))).1)
            (y - (a (.inl (.inl d))).2.1) (z - ((a (.inl (.inl d))).2.2 + (h : Int)))
          rw [e]
          exact hp
        have inside := up.inside _ x y z cube
        have other : ∀ i : V ⊕ H, i ≠ .inl d →
            Covers ((box F).shape (.inl i)) (a (.inl i)) x y z → False := by
          intro i ni g
          have ne : (Sum.inl i : (V ⊕ H) ⊕ Fin F.length) ≠ .inl (.inl d) :=
            fun e => ni (Sum.inl.inj e)
          refine up.apart _ (.inl i) (fun e => ne e.symm) x y z cube ?_
          rw [lifted_rest d a h ne]
          exact ⟨g, fun e => absurd (number_inj _ _ ((Int.ofNat.inj e).trans first.symm)) ni⟩
        cases q with
        | lid => exact hq.2.2 inside
        | tray => exact hq.2.2 inside
        | top i => exact other i.1 i.2 hq.2
        | base i => exact other i.1 i.2 hq.2
        | rod r =>
          have ne : (Sum.inr r : (V ⊕ H) ⊕ Fin F.length) ≠ .inl (.inl d) := fun e => nomatch e
          refine up.apart _ (.inr r) (fun e => ne e.symm) x y z cube ?_
          rw [lifted_rest d a h ne]
          exact hq

end build

/-- The hollow is closed on all sides but for the slot. -/
theorem exit_closed [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) {x y z : Int}
    (h : (exitBox F).hollow x y z) :
    ((low (size (V ⊕ H)) F.length).1 < x ∧ x < (high (size (V ⊕ H)) F.length).1 ∧
      (low (size (V ⊕ H)) F.length).2.1 < y ∧ y < (high (size (V ⊕ H)) F.length).2.1 ∧
      (low (size (V ⊕ H)) F.length).2.2 < z ∧ z < (high (size (V ⊕ H)) F.length).2.2) ∨
    slot (size (V ⊕ H)) F.length x y z :=
  h.imp (hollow_closed (plan number (size (V ⊕ H)) F)) id

/-- The first piece of a list without copies has the number 0. -/
theorem number_head [Listed V] [Listed H] {d : V} {l : List V}
    (e : (Listed.all : List V) = d :: l) (no : d ∉ l) : number (.inl d : V ⊕ H) = 0 := by
  have h := number_get (.inl d : V ⊕ H)
  have all : (Listed.all : List (V ⊕ H)) =
      (Listed.all : List V).map .inl ++ (Listed.all : List H).map .inr := rfl
  rw [all, e] at h
  generalize number (.inl d : V ⊕ H) = i at h
  cases i with
  | zero => rfl
  | succ i =>
    have mem : (.inl d : V ⊕ H) ∈ l.map .inl ++ (Listed.all : List H).map .inr := List.get?_mem h
    rcases List.mem_append.1 mem with m | m
    · obtain ⟨v, hv, e⟩ := List.mem_map.1 m
      exact absurd (Sum.inl.inj e ▸ hv) no
    · obtain ⟨_, _, e⟩ := List.mem_map.1 m
      exact nomatch e

/-! ### Any piece of any puzzle can be the door -/

open Classical in
/-- The same rule with the choice `x` in the third place, if the rule has this choice. -/
noncomputable def last (x : V × Bool) (c : Rule V) : Rule V :=
  if x ∈ c then
    match c.filter (fun l => decide (l ≠ x)) with
    | [] => [x]
    | [a] => [a, a, x]
    | a :: b :: _ => [a, b, x]
  else c

open Classical in
theorem last_spec (x : V × Bool) {c : Rule V} (small : c.length ≤ 3) :
    (last x c).length ≤ 3 ∧ (∀ l, l ∈ last x c ↔ l ∈ c) ∧
      (x ∈ c → choice (last x c) 2 = some x) := by
  unfold last
  by_cases h : x ∈ c
  · rw [if_pos h]
    have mem : ∀ l, l ∈ c ↔ l ∈ c.filter (fun l => decide (l ≠ x)) ∨ l = x := by
      intro l
      rw [List.mem_filter]
      by_cases e : l = x
      · subst e
        exact ⟨fun _ => .inr rfl, fun _ => h⟩
      · exact ⟨fun m => .inl ⟨m, decide_eq_true e⟩, fun m => (m.resolve_right e).1⟩
    have short : (c.filter (fun l => decide (l ≠ x))).length < 3 := by
      have le := List.length_filter_le (fun l => decide (l ≠ x)) c
      have ne : (c.filter (fun l => decide (l ≠ x))).length ≠ c.length := by
        intro e
        have all := List.filter_length_eq_length.1 e x h
        exact absurd rfl (of_decide_eq_true all)
      omega
    generalize c.filter (fun l => decide (l ≠ x)) = r at mem short
    match r, short with
    | [], _ => exact ⟨by simp, fun l => by rw [mem]; simp, fun _ => rfl⟩
    | [a], _ => exact ⟨by simp, fun l => by rw [mem]; simp, fun _ => rfl⟩
    | [a, b], _ => exact ⟨by simp, fun l => by rw [mem]; simp [or_assoc], fun _ => rfl⟩
    | _ :: _ :: _ :: _, short =>
      simp only [List.length_cons] at short
      omega
  · rw [if_neg h]
    exact ⟨small, fun _ => Iff.rfl, fun m => absurd m h⟩

open Classical in
/-- **Any shown piece of any puzzle can be the door.** Take a puzzle `R` that is written with short
rules, and any shown piece `d`. Then there are two boxes with one plate for every piece and one rod
for every rule. The closed one is the puzzle `R`. In the other one the plate of `d` is
the door. It can be taken out of the box with at most `k` changes if and only if the piece `d` can be
brought to its open place in the closed box with at most `k` changes. The house rule and the reading
can be anything. -/
theorem every_door [I : Listed V] [Listed H] {R : (V → Bool) → Prop} (F : List (Rule (V ⊕ H)))
    (small : ∀ c, c ∈ F → c.length ≤ 3) (same : SamePuzzle R (Written F)) (d : V) :
    ∃ (_ : Listed V) (G : List (Rule (V ⊕ H))), (box G).Same R ∧
      G.length = F.length ∧ size V ≤ @size V I ∧
      ∀ (P : Type) (law : Law V) (read : (V → Bool) → P), (∀ x, law x x) →
        ∀ (a : (V ⊕ H) ⊕ Fin G.length → Place), (box G).Fits a → ∀ k,
          ((∃ b j, j ≤ k ∧ Outside G d b ∧
            Run (Box.Slides (exitBox G) law) (fun a => read ((exitBox G).look a)) a j b) ↔
          ∃ b j, j ≤ k ∧ (box G).look b d = true ∧
            Run (Box.Slides (box G) law) (fun a => read ((box G).look a)) a j b) := by
  have le := List.length_filter_le (fun v => decide (v ≠ d)) I.all
  have ne : (I.all.filter (fun v => decide (v ≠ d))).length ≠
      I.all.length := by
    intro e
    exact absurd rfl (of_decide_eq_true (List.filter_length_eq_length.1 e d (I.complete d)))
  have total : @size V I = I.all.length := rfl
  let L : Listed V := ⟨d :: I.all.filter (fun v => decide (v ≠ d)), fun v => by
    by_cases e : v = d
    · rw [e]
      exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨I.complete v, decide_eq_true e⟩)⟩
  have count : @size V L = (I.all.filter (fun v => decide (v ≠ d))).length + 1 := rfl
  let G := F.map (last ((.inl d : V ⊕ H), false))
  have short : ∀ c, c ∈ G → c.length ≤ 3 := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
    exact (last_spec _ (small c hc)).1
  have meets : ∀ s, Meets G s ↔ Meets F s := by
    intro s
    have one : ∀ c, c ∈ F → (Holds (last ((.inl d : V ⊕ H), false) c) s ↔ Holds c s) := by
      intro c hc
      have mem := (last_spec ((.inl d : V ⊕ H), false) (small c hc)).2.1
      exact exists_congr fun l => and_congr (mem l) Iff.rfl
    exact ⟨fun h c hc => (one c hc).1 (h _ (List.mem_map.2 ⟨c, hc, rfl⟩)), fun h g hg => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
      exact (one c hc).2 (h c hc)⟩
  have third : Third G d := by
    intro g hg h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
    have spec := last_spec ((.inl d : V ⊕ H), false) (small c hc)
    exact spec.2.2 ((spec.2.1 _).1 h)
  have written : Written G = Written F := funext fun x => funext fun h => propext (meets _)
  have len : G.length = F.length := List.length_map _ _
  have first : @number (V ⊕ H) inferInstance (.inl d) = 0 :=
    @number_head V H L _ d _ rfl (by simp)
  refine ⟨L, G, (rules_box G short (written ▸ same)).1, len, ?_,
    fun P law read refl a fits k => apart_iff refl short first third fits k⟩
  rw [count, total]
  omega

/-! ### Taking the box apart when the puzzle is solved -/

instance [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Listed (exitBox F).Part :=
  inferInstanceAs (Listed ((V ⊕ H) ⊕ Fin F.length))

/-- The door has the first chamber. -/
theorem door_first : number (.inl .door : Front n ⊕ Helper n) = 0 :=
  number_head (l := (fins (n + 3)).map .goal ++ (Listed.all : List (Shown n)).map .old) rfl (by simp)

theorem names_door {c : Rule (Front n ⊕ Helper n)} {b : Bool} (hc : c ∈ doorRules n)
    (h : (.inl .door, b) ∈ c) : b = false ∧ choice c 2 = some (.inl .door, false) := by
  simp only [doorRules, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨c, _, rfl⟩ | ⟨u, _, rfl⟩ | rfl
  · obtain ⟨l, _, e⟩ := List.mem_map.1 h
    have e := congrArg Prod.fst e
    cases l with
    | mk i b => cases i <;> simp [among] at e
  · simp [goalRule] at h
    exact ⟨h, rfl⟩
  · simp [outRule] at h
    exact ⟨h, rfl⟩

theorem door_third : Third (doorRules n) .door := fun _ hc h => (names_door hc h).2

theorem door_never : ∀ c, c ∈ doorRules n → (.inl .door, true) ∉ c :=
  fun _ hc h => absurd (names_door hc h).1 (by simp)

/-- **The box that can be taken apart.** It is the box with a door, and the door can leave it. -/
noncomputable abbrev apartBox (n : Nat) : Box (Front n) := exitBox (doorRules n)

section apart

variable {law : Law (Shown n)} {D : Bool → Bool → Prop} {σ : Fin (n + 3) → Fin (n + 2) → Bool}
  {τ : Fin (n + 3) → Bool} {name : Fin (n + 3) → P} {Z : Puzzle P} {goal : P → Prop}
  {a b : (apartBox n).Part → Place}

/-- The works are in order wherever the door is, in the box or outside. -/
theorem apart_legal (fits : (apartBox n).Fits a) : Legal (works ((apartBox n).look a)) := by
  obtain ⟨b, fb, _, rest⟩ := lowered door_first door_never fits
  have e : works ((doorBox n).look b) = works ((apartBox n).look a) := by
    funext x
    show decide ((b (.inl (.inl (.old x)))).2.1 = 1) = decide ((a (.inl (.inl (.old x)))).2.1 = 1)
    rw [rest _ (by simp)]
  exact e ▸ (look_legal doorBox_same fb).2.legal

/-- Every play is a play of the works, also after the door has left the box. -/
theorem apart_forget (p : Hands (apartBox n) law D name a k b) :
    Run (Moves law Legal) (reading name) (works ((apartBox n).look a)) k
      (works ((apartBox n).look b)) := by
  have part : ∀ {b c}, Box.Slides (apartBox n) (Rules law D) b c →
      works ((apartBox n).look c) = works ((apartBox n).look b) ∨
      Moves law Legal (works ((apartBox n).look b)) (works ((apartBox n).look c)) := by
    intro b c ⟨fb, fc, ⟨q, move⟩, ok⟩
    by_cases same : works ((apartBox n).look c) = works ((apartBox n).look b)
    · exact .inl same
    · obtain ⟨x, hx⟩ := Classical.not_forall.1 fun h => same (funext h)
      have stay : ∀ y, (Sum.inl (Sum.inl (.old y)) : (apartBox n).Part) ≠ q →
          works ((apartBox n).look c) y = works ((apartBox n).look b) y := by
        intro y ne
        show decide ((c (.inl (.inl (.old y)))).2.1 = 1) =
          decide ((b (.inl (.inl (.old y)))).2.1 = 1)
        rw [move.2 _ ne]
      have e : (Sum.inl (Sum.inl (.old x)) : (apartBox n).Part) = q :=
        Classical.byContradiction fun ne => hx (stay x ne)
      refine .inr ⟨apart_legal fb, apart_legal fc, ⟨x, hx, fun y hy => stay y fun e' => hy ?_⟩, ok.1⟩
      exact Front.old.inj (Sum.inl.inj (Sum.inl.inj (e'.trans e.symm)))
  induction p with
  | stay => exact .stay
  | still _ h e ih =>
    rcases part h with same | step
    · rw [same]
      exact ih
    · exact .still ih step e
  | turn _ h e ih =>
    rcases part h with same | step
    · exact absurd (congrArg (reading name) same) e
    · exact .turn ih step e

/-- The switches rest in every play. -/
theorem hands_tuned {B : Box (Front n)} {a b : B.Part → Place}
    (kept : ∀ x y, law x y → Kept x y) (p : Hands B law D name a k b) (h : Tuned σ τ (B.look a)) :
    Tuned σ τ (B.look b) := by
  have step : ∀ {b c}, Box.Slides B (Rules law D) b c → Tuned σ τ (B.look b) →
      Tuned σ τ (B.look c) := fun ⟨_, _, _, ok⟩ h =>
    ⟨fun u i => (kept _ _ ok.1 u i).trans (h.1 u i), fun u => (ok.2.1 u).trans (h.2 u)⟩
  induction p with
  | stay => exact h
  | still _ m _ ih => exact step m ih
  | turn _ m _ ih => exact step m ih

/-- **The door leaves the box after exactly `k` changes of the shown position.** Play until the
shown position has changed `k` times. Then the door is in its chamber and can be lifted to every
height. By `lifted_outside` it is outside after it is lifted by the height of the box. -/
def LeavesAfter (law : Law (Shown n)) (σ : Fin (n + 3) → Fin (n + 2) → Bool)
    (τ : Fin (n + 3) → Bool) (name : Fin (n + 3) → P) (a : (apartBox n).Part → Place) (k : Nat) :
    Prop :=
  ∃ b, Ready (apartBox n) σ τ b ∧ Indoors .door b ∧ Hands (apartBox n) law Free name a k b ∧
    ∀ h : Nat, (apartBox n).Fits (lifted .door b h)

/-- **The box can be taken apart exactly when the puzzle is solved.** The box follows the house rule
`law`, and its switches stand as `σ` and `τ` say. -/
structure Apart (law : Law (Shown n)) (σ : Fin (n + 3) → Fin (n + 2) → Bool)
    (τ : Fin (n + 3) → Bool) (name : Fin (n + 3) → P) (Z : Puzzle P) (goal : P → Prop) :
    Prop where
  /-- The box can show every position while its door is in its chamber and closed. -/
  positions : ∀ p, ∃ a, Ready (apartBox n) σ τ a ∧ Indoors .door a ∧ ¬ Ajar (apartBox n) a ∧
    shows (apartBox n) name a = p
  /-- While the door is in its chamber before and after the play, the box is the puzzle. -/
  puzzle : ∀ k a b, Ready (apartBox n) σ τ a → Ready (apartBox n) σ τ b → Indoors .door a →
    Indoors .door b → (Hands (apartBox n) law Free name a k b ↔
      Z.Route (shows (apartBox n) name a) k (shows (apartBox n) name b))
  /-- Every play is a solution, also after the door has left. -/
  after : ∀ k a b, Ready (apartBox n) σ τ a → Ready (apartBox n) σ τ b →
    Hands (apartBox n) law Free name a k b →
      Z.Route (shows (apartBox n) name a) k (shows (apartBox n) name b)
  /-- The door can leave after exactly `k` changes of the shown position if and only if the puzzle
  has a solution with `k` moves. -/
  leaves : ∀ k a, Ready (apartBox n) σ τ a → Indoors .door a →
    (LeavesAfter law σ τ name a k ↔ Solution Z goal (shows (apartBox n) name a) k)
  /-- Some play with at most `k` changes takes the door out of the box if and only if the puzzle has
  a solution with at most `k` moves. -/
  out : ∀ k a, Ready (apartBox n) σ τ a → Indoors .door a →
    ((∃ b j, j ≤ k ∧ Outside (doorRules n) .door b ∧ Hands (apartBox n) law Free name a j b) ↔
      ∃ j, j ≤ k ∧ Solution Z goal (shows (apartBox n) name a) j)

/-- From the closed box to the box that can be taken apart. -/
theorem apart_of_solved (refl : ∀ x, law x x) (kept : ∀ x y, law x y → Kept x y)
    (plays : Works law σ name Z) (h : Solved (doorBox n) law σ τ name Z goal) :
    Apart law σ τ name Z goal := by
  have inn : ∀ {a}, Ready (apartBox n) σ τ a → Indoors .door a → Ready (doorBox n) σ τ a :=
    fun ha ia => ⟨(exit_home door_first ia).1 ha.1, ha.2⟩
  have home : ∀ {a}, (doorBox n).Fits a → Indoors .door a := fun fa => fits_indoors door_small fa
  have off : ∀ {a}, Ready (doorBox n) σ τ a → Ready (apartBox n) σ τ a :=
    fun ha => ⟨(exit_home door_first (home ha.1)).2 ha.1, ha.2⟩
  have all : ∀ x, Rules law Free x x := fun _ => ⟨refl _, fun _ => rfl, trivial⟩
  have after : ∀ k a b, Ready (apartBox n) σ τ a → Ready (apartBox n) σ τ b →
      Hands (apartBox n) law Free name a k b →
      Z.Route (shows (apartBox n) name a) k (shows (apartBox n) name b) := fun k a b ha hb p =>
    (plays (apart_legal ha.1) (apart_legal hb.1) ha.2.1 hb.2.1 k).1 (apart_forget p)
  constructor
  · intro p
    obtain ⟨a, ha, sa, e⟩ := h.positions p
    exact ⟨a, off ha, home ha.1, sa, e⟩
  · intro k a b ha hb ia ib
    exact ⟨after k a b ha hb, fun r =>
      exit_play door_small door_first ((h.free k a b (inn ha ia) (inn hb ib)).2 r)⟩
  · exact after
  · intro k a ha ia
    constructor
    · rintro ⟨b, hb, ib, p, up⟩
      have on := (exit_iff door_small door_first door_third (inn hb ib).1).1.1 up
      exact ⟨_, (h.door _).1 ⟨b, inn hb ib, on, rfl⟩, after k a b ha hb p⟩
    · rintro ⟨q, g, r⟩
      obtain ⟨b, hb, on, e⟩ := (h.door q).2 g
      have p := (h.free k a b (inn ha ia) hb).2 (e.symm ▸ r)
      exact ⟨b, off hb, home hb.1, exit_play door_small door_first p,
        (exit_iff door_small door_first door_third hb.1).1.2 on⟩
  · intro k a ha ia
    refine (apart_iff (read := sight name) all door_small door_first door_third (inn ha ia).1
      k).trans ?_
    constructor
    · rintro ⟨b, j, le, on, p⟩
      have hb : Ready (doorBox n) σ τ b := by
        refine ⟨?_, hands_tuned (B := doorBox n) kept p ha.2⟩
        cases p with
        | stay => exact (inn ha ia).1
        | still _ m _ => exact m.2.1
        | turn _ m _ => exact m.2.1
      exact ⟨j, le, _, (h.door _).1 ⟨b, hb, on, rfl⟩, (h.free j a b (inn ha ia) hb).1 p⟩
    · rintro ⟨j, le, q, g, r⟩
      obtain ⟨b, hb, on, e⟩ := (h.door q).2 g
      exact ⟨b, j, le, on, (h.free j a b (inn ha ia) hb).2 (e.symm ▸ r)⟩

end apart

/-- **One box comes apart exactly when the puzzle is solved, for every puzzle with `N = n + 3`
positions or fewer and for every set of goals.** The box has `3 N ^ 2 + 6 N - 6` solid parts. Its
walls are one block, and its hollow is closed on all sides but for one slot. While the door is open
the box can be put together and opened from above, and the door goes in last and leaves first. For
every puzzle and every set of goals there is a setting of the switch plates such that the door can
leave exactly when the puzzle is solved (`Apart`). -/
theorem take_apart (n : Nat) :
    size (apartBox n).Part = 3 * ((n + 3) * (n + 3)) + 6 * n + 12 ∧
    Whole (shell (plan number (size (Front n ⊕ Helper n)) (doorRules n))) ∧
    (∀ a, (doorBox n).Fits a → Ajar (doorBox n) a →
      (∀ p, Whole (exitPiece (doorRules n) .door a p)) ∧
        Lifts (exitPiece (doorRules n) .door a) Exits.turn) ∧
    ∀ (P : Type) (name : Fin (n + 3) → P), (∀ p, ∃ u, name u = p) →
      ∀ (Z : Puzzle P) (goal : P → Prop),
        ∃ (σ : Fin (n + 3) → Fin (n + 2) → Bool) (τ : Fin (n + 3) → Bool),
          (∀ law, (∀ s t, Wheel s t → law s t) → (∀ s t, law s t → Latch s t) →
            Apart law σ τ name Z goal) ∧
          Apart Kept σ τ name (both Z) goal :=
  ⟨doorBox_parts, shell_whole _ (some_plate (F := doorRules n) .door),
    fun _ fits on => exit_opens door_small door_first door_third fits on,
    fun _ name onto Z goal => ⟨code name Z, marks name goal,
      fun _ wheel latch => apart_of_solved (onto_law wheel) (fun s t h => (latch s t h).1)
        (latch_works wheel latch onto Z)
        (solved_of_same doorBox_same (onto_law wheel) onto (latch_works wheel latch onto Z) goal),
      apart_of_solved kept_refl (fun _ _ h => h) (free_works onto Z)
        (solved_of_same doorBox_same kept_refl onto (free_works onto Z) goal)⟩⟩

/-- **Every finite puzzle with goals is a box that comes apart when it is solved.** -/
theorem every_apart [Listed P] (Z : Puzzle P) (start : P) (goal : P → Prop) :
    ∃ (n : Nat) (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool)
      (τ : Fin (n + 3) → Bool), n = size P ∧ Apart Latch σ τ name Z goal ∧
      ∃ a, Ready (apartBox n) σ τ a ∧ Indoors .door a ∧ shows (apartBox n) name a = start := by
  obtain ⟨name, onto⟩ := names_for start
  obtain ⟨σ, τ, h, _⟩ := (take_apart (size P)).2.2.2 P name onto Z goal
  have h := h Latch (fun _ _ => wheel_latch) fun _ _ h => h
  obtain ⟨a, ha, ia, _, e⟩ := h.positions start
  exact ⟨size P, name, σ, τ, rfl, h, a, ha, ia, e⟩

/-- **The level of the box is the length of the shortest solution.** Collectors call the number of
moves that take the first part out of a puzzle its level. Here the fewest changes of the shown
position in a play that takes the door out of the box are the fewest moves that solve the puzzle. The
door can never leave the box exactly when the puzzle has no solution. -/
theorem level_alike {law : Law (Shown n)} {σ : Fin (n + 3) → Fin (n + 2) → Bool}
    {τ : Fin (n + 3) → Bool} {name : Fin (n + 3) → P} {Z : Puzzle P} {goal : P → Prop}
    (h : Apart law σ τ name Z goal) {a : (apartBox n).Part → Place}
    (ha : Ready (apartBox n) σ τ a) (ia : Indoors .door a) :
    (∀ k, Least (fun j => ∃ b, Outside (doorRules n) .door b ∧
      Hands (apartBox n) law Free name a j b) k ↔
      Least (Solution Z goal (shows (apartBox n) name a)) k) ∧
    ((¬ ∃ k b, Outside (doorRules n) .door b ∧ Hands (apartBox n) law Free name a k b) ↔
      ¬ ∃ k, Solution Z goal (shows (apartBox n) name a) k) := by
  have out : ∀ k, (∃ j, j ≤ k ∧ ∃ b, Outside (doorRules n) .door b ∧
      Hands (apartBox n) law Free name a j b) ↔
      ∃ j, j ≤ k ∧ Solution Z goal (shows (apartBox n) name a) j := by
    intro k
    rw [← h.out k a ha ia]
    exact ⟨fun ⟨j, le, b, o, p⟩ => ⟨b, j, le, o, p⟩, fun ⟨b, j, le, o, p⟩ => ⟨j, le, b, o, p⟩⟩
  refine ⟨least_same out, not_congr ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · obtain ⟨j, _, s⟩ := (out k).1 ⟨k, Nat.le_refl k, hk⟩
    exact ⟨j, s⟩
  · obtain ⟨j, _, s⟩ := (out k).2 ⟨k, Nat.le_refl k, hk⟩
    exact ⟨j, s⟩

end GoalDoor

#print axioms GoalDoor.goal_door
#print axioms GoalDoor.Solved.reach
#print axioms GoalDoor.every_goal
#print axioms GoalDoor.fewest_alike
#print axioms GoalDoor.stays_solved
#print axioms GoalDoor.goal_switches_least
#print axioms GoalDoor.exit_iff
#print axioms GoalDoor.apart_iff
#print axioms GoalDoor.every_door
#print axioms GoalDoor.exit_opens
#print axioms GoalDoor.take_apart
#print axioms GoalDoor.every_apart
#print axioms GoalDoor.level_alike
