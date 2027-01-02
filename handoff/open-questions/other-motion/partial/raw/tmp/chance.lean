-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
What does a kind of motion add to a puzzle? The common language.

Check with `lean proofs/Motion.lean`. Lean 4.12.0, no other library.

A mechanism is anything that can be played with: states, steps from one state to the next, and what
the player sees. The states may be anything. They can be arrangements of blocks, shapes of a string,
places of a ball or folded papers, and there may be infinitely many of them. Nothing is said about
why a step is possible. So solid parts, strings, springs, gravity and magnets are all mechanisms,
and they can be compared.

Two mechanisms are `Alike` when whatever is done with one of them can be done with the other one.
The player sees the same and the number of changes of what is seen is the same. This also covers
what is still possible later, so hidden states count as soon as they matter.

`M.Small` says that `M` is like a mechanism with finitely many states. The states of `M` itself may
still be infinitely many, such as all places of a loose part. `M.Fair` says that every step can be
taken back.
-/

namespace Motion

variable {P : Type}

/-- Something that can be played with. -/
structure Mech (P : Type) where
  State : Type
  step : State → State → Prop
  look : State → P

/-- A play from `a`. The number counts how often the look changes. -/
inductive Mech.Play (M : Mech P) (a : M.State) : Nat → M.State → Prop
  | stay : M.Play a 0 a
  | still {k b c} : M.Play a k b → M.step b c → M.look c = M.look b → M.Play a k c
  | turn {k b c} : M.Play a k b → M.step b c → M.look c ≠ M.look b → M.Play a (k + 1) c

/-- Every step can be taken back. -/
def Mech.Fair (M : Mech P) : Prop := ∀ a b, M.step a b → M.step b a

section play

variable {M : Mech P} {a b c : M.State} {k m : Nat}

theorem Mech.Play.trans (p : M.Play a k b) (q : M.Play b m c) : M.Play a (k + m) c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

/-- A single step is a play with at most one change. -/
theorem Mech.Play.one (h : M.step a b) : ∃ k, M.Play a k b ∧
    ((k = 0 ∧ M.look b = M.look a) ∨ (k = 1 ∧ M.look b ≠ M.look a)) := by
  by_cases e : M.look b = M.look a
  · exact ⟨0, .still .stay h e, .inl ⟨rfl, e⟩⟩
  · exact ⟨1, .turn .stay h e, .inr ⟨rfl, e⟩⟩

/-- Where every step can be taken back, every play can be. -/
theorem Mech.Play.back (fair : M.Fair) (p : M.Play a k b) : M.Play b k a := by
  induction p with
  | stay => exact .stay
  | @still k b c _ h e ih =>
    have q := (Mech.Play.still (M := M) .stay (fair _ _ h) e.symm).trans ih
    rwa [Nat.zero_add] at q
  | @turn k b c _ h e ih =>
    have q := (Mech.Play.turn (M := M) .stay (fair _ _ h) fun x => e x.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at q

/-- A play without a change ends with the same look. -/
theorem Mech.Play.same (p : M.Play a k b) (zero : k = 0) : M.look b = M.look a := by
  induction p with
  | stay => rfl
  | still _ _ e ih => exact e.trans (ih zero)
  | turn => exact absurd zero (Nat.succ_ne_zero _)

end play

/-! ### Mechanisms that play alike -/

/-- `rel s t` says that the state `s` of `M` matches the state `t` of `N`. Matching states look the
same, and every play from one of them is answered by a play from the other one with the same number
of changes that ends in matching states again. -/
structure Match (M N : Mech P) (rel : M.State → N.State → Prop) : Prop where
  look : ∀ {s t}, rel s t → N.look t = M.look s
  forth : ∀ {s t k s'}, rel s t → M.Play s k s' → ∃ t', N.Play t k t' ∧ rel s' t'
  back : ∀ {s t k t'}, rel s t → N.Play t k t' → ∃ s', M.Play s k s' ∧ rel s' t'

/-- It is enough to answer single steps. -/
theorem Match.of_steps {M N : Mech P} {rel : M.State → N.State → Prop}
    (look : ∀ {s t}, rel s t → N.look t = M.look s)
    (forth : ∀ {s t s'}, rel s t → M.step s s' →
      ∃ k t', N.Play t k t' ∧ rel s' t' ∧ (M.look s' = M.look s → k = 0) ∧
        (M.look s' ≠ M.look s → k = 1))
    (back : ∀ {s t t'}, rel s t → N.step t t' →
      ∃ k s', M.Play s k s' ∧ rel s' t' ∧ (N.look t' = N.look t → k = 0) ∧
        (N.look t' ≠ N.look t → k = 1)) : Match M N rel := by
  refine ⟨look, ?_, ?_⟩
  · intro s t k s' r p
    induction p with
    | stay => exact ⟨t, .stay, r⟩
    | still _ h e ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨j, v, q', r', zero, _⟩ := forth r h
      cases zero e
      exact ⟨v, q.trans q', r'⟩
    | turn _ h e ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨j, v, q', r', _, one⟩ := forth r h
      cases one e
      exact ⟨v, q.trans q', r'⟩
  · intro s t k t' r p
    induction p with
    | stay => exact ⟨s, .stay, r⟩
    | still _ h e ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨j, v, q', r', zero, _⟩ := back r h
      cases zero e
      exact ⟨v, q.trans q', r'⟩
    | turn _ h e ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨j, v, q', r', _, one⟩ := back r h
      cases one e
      exact ⟨v, q.trans q', r'⟩

theorem Match.symm {M N : Mech P} {rel : M.State → N.State → Prop} (h : Match M N rel) :
    Match N M fun t s => rel s t :=
  ⟨fun r => (h.look r).symm, fun r p => h.back r p, fun r p => h.forth r p⟩

theorem Match.trans {L M N : Mech P} {r : L.State → M.State → Prop} {r' : M.State → N.State → Prop}
    (h : Match L M r) (h' : Match M N r') : Match L N fun s u => ∃ t, r s t ∧ r' t u := by
  refine ⟨?_, ?_, ?_⟩
  · intro s u ⟨t, a, b⟩
    exact (h'.look b).trans (h.look a)
  · intro s u k s' ⟨t, a, b⟩ p
    obtain ⟨t', q, a'⟩ := h.forth a p
    obtain ⟨u', q', b'⟩ := h'.forth b q
    exact ⟨u', q', t', a', b'⟩
  · intro s u k u' ⟨t, a, b⟩ p
    obtain ⟨t', q, b'⟩ := h'.back b p
    obtain ⟨s', q', a'⟩ := h.back a q
    exact ⟨s', q', t', a', b'⟩

/-- **Whatever is done with one can be done with the other.** Every state of each has a matching
state of the other. -/
def Alike (M N : Mech P) : Prop :=
  ∃ rel, Match M N rel ∧ (∀ s, ∃ t, rel s t) ∧ ∀ t, ∃ s, rel s t

theorem Alike.refl (M : Mech P) : Alike M M :=
  ⟨fun a b => a = b, ⟨fun r => by rw [r], fun r p => ⟨_, r ▸ p, rfl⟩, fun r p => ⟨_, r ▸ p, rfl⟩⟩,
    fun s => ⟨s, rfl⟩, fun s => ⟨s, rfl⟩⟩

theorem Alike.symm {M N : Mech P} : Alike M N → Alike N M
  | ⟨_, h, l, r⟩ => ⟨_, h.symm, r, l⟩

theorem Alike.trans {L M N : Mech P} : Alike L M → Alike M N → Alike L N
  | ⟨_, h, l, r⟩, ⟨_, h', l', r'⟩ =>
    ⟨_, h.trans h', fun s => let ⟨t, a⟩ := l s; let ⟨u, b⟩ := l' t; ⟨u, t, a, b⟩,
      fun u => let ⟨t, b⟩ := r' u; let ⟨s, a⟩ := r t; ⟨s, t, a, b⟩⟩

/-- Two states of one mechanism that no play can tell apart. -/
def Twins (M : Mech P) (s t : M.State) : Prop := ∃ rel, Match M M rel ∧ rel s t

/-! ### Puzzles -/

/-- A puzzle is a collection of positions with moves between them. A move may be one-way. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- A puzzle is a mechanism that shows everything. -/
def Puzzle.mech (Z : Puzzle P) : Mech P := ⟨P, Z.move, id⟩

/-- A solution with exactly `k` moves. -/
inductive Puzzle.Route (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Z.Route p 0 p
  | move {k q r} : Z.Route p k q → Z.move q r → Z.Route p (k + 1) r

theorem Puzzle.play_iff {Z : Puzzle P} {p q : P} {k : Nat} :
    Z.mech.Play p k q ↔ Z.Route p k q := by
  constructor <;> intro h
  · induction h with
    | stay => exact .stay
    | still _ m e => exact absurd (show Z.move _ _ from m) (by
        have e : _ = _ := e
        simp only [Puzzle.mech, id] at e
        rw [e]; exact Z.changes _)
    | turn _ m _ ih => exact .move ih m
  · induction h with
    | stay => exact .stay
    | @move k q r _ m ih =>
      exact .turn ih m fun e => Z.changes q (by
        have e : r = q := e
        rw [e] at m; exact m)

/-- The mechanism `M` is the puzzle `Z`. It shows every position, and from every state the plays
with `k` changes lead to the positions that the puzzle reaches with `k` moves. -/
structure Mech.Is (M : Mech P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ s, M.look s = p
  same : ∀ s k q, (∃ t, M.Play s k t ∧ M.look t = q) ↔ Z.Route (M.look s) k q

/-- Being a puzzle is the same as being like it. -/
theorem Mech.is_iff {M : Mech P} {Z : Puzzle P} : M.Is Z ↔ Alike M Z.mech := by
  constructor
  · intro h
    refine ⟨fun s p => p = M.look s, ⟨fun r => r, ?_, ?_⟩, fun s => ⟨_, rfl⟩, fun p => ?_⟩
    · intro s p k s' r p'
      refine ⟨M.look s', ?_, rfl⟩
      rw [r]
      exact Puzzle.play_iff.2 ((h.same s k _).1 ⟨s', p', rfl⟩)
    · intro s p k q r p'
      rw [r] at p'
      obtain ⟨t, a, b⟩ := (h.same s k q).2 (Puzzle.play_iff.1 p')
      exact ⟨t, a, b.symm⟩
    · obtain ⟨s, e⟩ := h.shows p
      exact ⟨s, e.symm⟩
  · intro ⟨rel, h, l, r⟩
    have see : ∀ {s p}, rel s p → p = M.look s := fun a => h.look a
    refine ⟨fun p => ?_, fun s k q => ⟨?_, ?_⟩⟩
    · obtain ⟨s, a⟩ := r p
      exact ⟨s, (see a).symm⟩
    · intro ⟨t, p, e⟩
      obtain ⟨u, a⟩ := l s
      obtain ⟨v, q', b⟩ := h.forth a p
      have q' := Puzzle.play_iff.1 q'
      rw [see a, see b, e] at q'
      exact q'
    · intro route
      obtain ⟨u, a⟩ := l s
      rw [← see a] at route
      obtain ⟨t, p, b⟩ := h.back a (Puzzle.play_iff.2 route)
      exact ⟨t, p, (see b).symm⟩

/-! ### Finitely many states -/

/-- A type with a list of all its members. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The length of the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

/-- The mechanism plays like one with finitely many states. -/
def Mech.Small (M : Mech P) : Prop := ∃ F : Mech P, Nonempty (Listed F.State) ∧ Alike M F

theorem Mech.Small.of_alike {M N : Mech P} (h : Alike M N) : N.Small → M.Small
  | ⟨F, l, a⟩ => ⟨F, l, h.trans a⟩

/-- Of more things than there are places, two share a place. -/
theorem two_share {α : Type} : ∀ (l : List α) (f : Nat → α), (∀ i, i ≤ l.length → f i ∈ l) →
    ∃ i j, i < j ∧ j ≤ l.length ∧ f i = f j
  | [], f, h => absurd (h 0 (Nat.le_refl _)) (List.not_mem_nil _)
  | a :: l, f, h => by
    by_cases last : ∃ i, i < l.length + 1 ∧ f i = f (l.length + 1)
    · obtain ⟨i, lt, e⟩ := last
      exact ⟨i, l.length + 1, lt, Nat.le_refl _, e⟩
    · obtain ⟨s, t, e⟩ := List.append_of_mem (h (l.length + 1) (Nat.le_refl _))
      have len : (s ++ t).length = l.length := by
        have := congrArg List.length e
        simp only [List.length_append, List.length_cons] at this ⊢
        omega
      obtain ⟨i, j, lt, le, same⟩ := two_share (s ++ t) f (by
        intro i hi
        have m := h i (by simp only [List.length_cons]; omega)
        rw [e] at m
        rcases List.mem_append.1 m with m | m
        · exact List.mem_append_left _ m
        · rcases List.mem_cons.1 m with m | m
          · exact absurd ⟨i, by omega, m⟩ last
          · exact List.mem_append_right _ m)
      exact ⟨i, j, lt, by simp only [List.length_cons]; omega, same⟩
  termination_by l => l.length
  decreasing_by
    simp only [List.length_append, List.length_cons] at len ⊢
    omega

/-- **How to show that no finite mechanism is enough.** In a small mechanism every infinite row of
states contains two that no play can tell apart. -/
theorem Mech.Small.twins {M : Mech P} (small : M.Small) (f : Nat → M.State) :
    ∃ i j, i < j ∧ Twins M (f i) (f j) := by
  obtain ⟨F, ⟨fin⟩, rel, h, l, _⟩ := small
  obtain ⟨i, j, lt, _, e⟩ := two_share fin.all (fun i => (l (f i)).choose) fun _ _ => fin.complete _
  refine ⟨i, j, lt, _, h.trans h.symm, (l (f i)).choose, (l (f i)).choose_spec, ?_⟩
  have e : (l (f i)).choose = (l (f j)).choose := e
  rw [e]
  exact (l (f j)).choose_spec

end Motion

#print axioms Motion.Mech.is_iff
#print axioms Motion.Mech.Small.twins
/-!
Moves that nobody chooses. One falling coin is enough for all of them.

Prepend `Motion.lean`.

In the other files the player chooses every step. Here an action of the player may have several
outcomes, and nobody chooses which one comes. A ball on a ridge falls left or right, a die shows
some side, a shaken part lands somewhere. `Game` is a mechanism with such actions. An action is a
collection of outcomes. Nothing is said about how likely they are.

A plan (`Game.Plan`) says what the player does next after everything that has happened, and it comes
to a stop whatever happens. Two games are alike (`Like`) when the plans of each are answered by
plans of the other one with the same numbers of visible changes. The answer can't end anywhere new.
With `Like True` it can also be lucky in the same ways. `Like False` leaves this out. It is the
right comparison for a player who never relies on luck. For ordinary mechanisms both are the same as
`Alike` in `Motion.lean` (`like_iff`).

What is proved:

* `every_outcome`. A game can't be told apart from an ordinary mechanism exactly when the player can
  have every outcome of every action for sure. `some_outcome`: for a player who never relies on luck
  it is enough that the player can have some outcome of every action for sure.
* `no_die`. So no ordinary mechanism is a die that is thrown once. This covers every box of solids
  with any number of latches.
* `shaking_no_die`. A coin that is shaken where it lies, and may come to lie as before, is no die
  either. The player shakes again until it suits. Latches elsewhere don't help.
* `one_coin`. Take a box with finitely many positions in which the hand can take back every step,
  and add one coin that stands on a ridge and falls to either side. These boxes are exactly the
  finite games. Nobody who finishes every move can tell the box from the game.
* `coin_as_latch`. The same box plays every finite puzzle with one-way moves. So no latch is needed
  beside the coin.
* `three_sides`. The words "who finishes every move" are needed. If the player may rest between two
  throws and see where the game stands, then actions with two outcomes never make one with three.
* `best_plan`. In a finite game one list of actions, one for each state, is best for the player and
  one list of outcomes is worst. Either the player surely reaches the goal, and the two lists agree
  on the number of actions, which is smaller than the number of states. Or the second list keeps
  every player away from the goal for ever. `must_iff` joins this to `Game.Must`.
* `may_not_must`. With luck one throw shows the wanted side. No plan is sure of it.
* `only_delay`. If after every outcome the player may, with luck, get back to where the action
  began, then a goal that can be reached with luck can be reached with patience. Luck decides
  something for good only where an outcome can't be taken back.

How the box works. The coin has three places. It stands on the ridge or lies left or right of it.
To throw among several outcomes the control goes to a place where the coin is free. The coin falls.
Left means the first outcome on the list. Right means one of the others, and then the control goes
on, lifts the coin and frees it once more with a shorter list. With one outcome left both sides
mean the same. Where the coin is free the hand can't lift it. So nobody can repeat a throw, although
every step of the hand can be taken back. The fall is the only step that can't.

What was known. Comparing systems in which one side chooses and the other side answers is
alternating refinement (Alur, Henzinger, Kupferman, Vardi 1998,
https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf). Plans that may, must or with patience
do reach a goal are the weak, strong and strong cyclic plans of Cimatti, Pistore, Roveri and
Traverso (2003, https://cris.fbk.eu/handle/11582/353). The backward collections in `best_plan` are
the standard way to solve games on graphs. `FallingLatch.lean` has a falling part that is a latch. A
targeted search found no earlier source for one coin in all. That is not a proof that none exists.

What is not covered. No part has a shape here. The steps of the hand form a finite puzzle that can
be reversed, and such a puzzle is a box of solids by `UniversalPuzzle.lean`. The joint between that
box and a real coin on a ridge is not built. That the coin really can fall both ways, and how often
it does, is a matter of making. Chances are not computed. The player sees everything, so outcomes
that stay hidden are not treated. The number of positions of the control is not small.
-/

namespace NobodyChooses
open Motion

variable {P : Type}

/-! ### Mechanisms in which something is left to chance -/

/-- A mechanism in which nobody picks the outcome. `act s A` says that the player can do something
in the state `s` after which the state is one of `A`. Nobody chooses which one. An action has at
least one outcome. -/
structure Game (P : Type) where
  State : Type
  act : State → (State → Prop) → Prop
  look : State → P
  outcome : ∀ {s A}, act s A → ∃ t, A t

/-- An ordinary mechanism. The player chooses every step. -/
def ordinary (M : Mech P) : Game P where
  State := M.State
  act s A := ∃ t, M.step s t ∧ A = fun u => u = t
  look := M.look
  outcome := by
    rintro s A ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩

open Classical in
/-- One when the look changes, otherwise zero. -/
noncomputable def Game.turns (G : Game P) (s t : G.State) : Nat :=
  if G.look t = G.look s then 0 else 1

/-- The one end `t` after `k` changes. -/
def point {S : Type} (k : Nat) (t : S) : Nat → S → Prop := fun j u => j = k ∧ u = t

/-- The ends of a single action. -/
def Game.One (G : Game P) (s : G.State) (A : G.State → Prop) : Nat → G.State → Prop :=
  fun k t => A t ∧ k = G.turns s t

/-- `G.Plan s X` says that the player has a plan for the play from `s` which comes to a stop
whatever happens, and `X` is the collection of its possible ends. `X k t` means that the play may
stop in the state `t` after `k` changes of the look. What the player does next may depend on
everything that has happened. -/
inductive Game.Plan (G : Game P) : G.State → (Nat → G.State → Prop) → Prop
  | stop (s) : G.Plan s (point 0 s)
  | act {s A} {X : G.State → Nat → G.State → Prop} : G.act s A → (∀ t, A t → G.Plan t (X t)) →
      G.Plan s fun n u => ∃ t j, A t ∧ X t j u ∧ n = G.turns s t + j

section plan

variable {G : Game P} {s : G.State} {X : Nat → G.State → Prop}

theorem Game.Plan.some_end (p : G.Plan s X) : ∃ k t, X k t := by
  induction p with
  | stop s => exact ⟨0, s, rfl, rfl⟩
  | act h _ ih =>
    obtain ⟨t, a⟩ := G.outcome h
    obtain ⟨k, u, x⟩ := ih t a
    exact ⟨_, u, t, k, a, x, rfl⟩

theorem Game.Plan.single {A : G.State → Prop} (h : G.act s A) : G.Plan s (G.One s A) := by
  have p := Game.Plan.act (X := fun t => point 0 t) h fun t _ => .stop t
  have e : (fun n u => ∃ t j, A t ∧ point 0 t j u ∧ n = G.turns s t + j) = G.One s A := by
    funext n u
    apply propext
    constructor
    · rintro ⟨t, j, a, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨u, 0, a, ⟨rfl, rfl⟩, rfl⟩
  rw [← e]
  exact p

/-- First one plan and then, at each of its ends, a further one. -/
theorem Game.Plan.bind (p : G.Plan s X) : ∀ (Y : Nat → G.State → Nat → G.State → Prop),
    (∀ k t, X k t → G.Plan t (Y k t)) →
    G.Plan s fun n u => ∃ k t j, X k t ∧ Y k t j u ∧ n = k + j := by
  induction p with
  | stop s =>
    intro Y h
    have e : (fun n u => ∃ k t j, point 0 s k t ∧ Y k t j u ∧ n = k + j) = Y 0 s := by
      funext n u
      apply propext
      constructor
      · rintro ⟨k, t, j, ⟨rfl, rfl⟩, y, rfl⟩
        rwa [Nat.zero_add]
      · intro y
        exact ⟨0, s, n, ⟨rfl, rfl⟩, y, (Nat.zero_add n).symm⟩
    rw [e]
    exact h 0 s ⟨rfl, rfl⟩
  | @act s A X a _ ih =>
    intro Y h
    have p := Game.Plan.act a fun t b => ih t b (fun k u => Y (G.turns s t + k) u)
      fun k u x => h _ u ⟨t, k, b, x, rfl⟩
    have e : (fun n u => ∃ t j, A t ∧
        (∃ k v i, X t k v ∧ Y (G.turns s t + k) v i u ∧ j = k + i) ∧ n = G.turns s t + j) =
        fun n u => ∃ k t j, (∃ v i, A v ∧ X v i t ∧ k = G.turns s v + i) ∧ Y k t j u ∧
          n = k + j := by
      funext n u
      apply propext
      constructor
      · rintro ⟨t, j, b, ⟨k, v, i, x, y, rfl⟩, rfl⟩
        exact ⟨_, v, i, ⟨t, k, b, x, rfl⟩, y, (Nat.add_assoc _ _ _).symm⟩
      · rintro ⟨_, v, i, ⟨t, k, b, x, rfl⟩, y, rfl⟩
        exact ⟨t, _, b, ⟨k, v, i, x, y, rfl⟩, Nat.add_assoc _ _ _⟩
    rw [← e]
    exact p

open Classical in
/-- The same when the further plans are only known to exist. -/
theorem Game.Plan.then (p : G.Plan s X)
    {R : Nat → G.State → (Nat → G.State → Prop) → Prop}
    (h : ∀ k t, X k t → ∃ Y, G.Plan t Y ∧ R k t Y) :
    ∃ Z, G.Plan s Z ∧
      (∀ n u, Z n u → ∃ k t j Y, X k t ∧ R k t Y ∧ Y j u ∧ n = k + j) ∧
      ∀ k t, X k t → ∃ Y, R k t Y ∧ ∀ j u, Y j u → Z (k + j) u := by
  let Y : Nat → G.State → Nat → G.State → Prop := fun k t =>
    if x : X k t then (h k t x).choose else fun _ _ => False
  have good : ∀ k t, X k t → G.Plan t (Y k t) ∧ R k t (Y k t) := by
    intro k t x
    have e : Y k t = (h k t x).choose := dif_pos x
    rw [e]
    exact (h k t x).choose_spec
  refine ⟨_, p.bind Y fun k t x => (good k t x).1, ?_, ?_⟩
  · rintro n u ⟨k, t, j, x, y, e⟩
    exact ⟨k, t, j, _, x, (good k t x).2, y, e⟩
  · intro k t x
    exact ⟨_, (good k t x).2, fun j u y => ⟨k, t, j, x, y, rfl⟩⟩

end plan

/-! ### Two games that nobody can tell apart -/

/-- Every end in `Y` has a partner in `X`. -/
def Inside {S T : Type} (rel : S → T → Prop) (X : Nat → S → Prop) (Y : Nat → T → Prop) : Prop :=
  ∀ k t, Y k t → ∃ s, X k s ∧ rel s t

/-- Every plan in `G` is answered by a plan in `H`. The answer can't end anywhere new. If `luck`
counts, then for each end that the first plan may have there is an answer that may have it too. -/
def Answers (luck : Prop) (G H : Game P) (rel : G.State → H.State → Prop) : Prop :=
  ∀ ⦃s t X k s'⦄, rel s t → G.Plan s X → X k s' →
    ∃ Y, H.Plan t Y ∧ Inside rel X Y ∧ (luck → ∃ t', Y k t' ∧ rel s' t')

/-- Matching states look the same and each side answers the plans of the other one. -/
structure Fit (luck : Prop) (G H : Game P) (rel : G.State → H.State → Prop) : Prop where
  look : ∀ {s t}, rel s t → H.look t = G.look s
  forth : Answers luck G H rel
  back : Answers luck H G fun t s => rel s t

/-- It is enough to answer single actions. -/
theorem Answers.of_steps {luck : Prop} {G H : Game P} {rel : G.State → H.State → Prop}
    (h : ∀ {s t A s'}, rel s t → G.act s A → A s' → ∃ Y, H.Plan t Y ∧
      Inside rel (G.One s A) Y ∧ (luck → ∃ t', Y (G.turns s s') t' ∧ rel s' t')) :
    Answers luck G H rel := by
  intro s t X k s' r p
  induction p generalizing t k s' with
  | stop s =>
    rintro ⟨rfl, rfl⟩
    exact ⟨_, .stop t, fun k u ⟨a, b⟩ => ⟨_, ⟨a, rfl⟩, b ▸ r⟩, fun _ => ⟨t, ⟨rfl, rfl⟩, r⟩⟩
  | @act s A X a _ ih =>
    rintro ⟨v, j, b, x, rfl⟩
    obtain ⟨Y, q, inside, lucky⟩ := h r a b
    obtain ⟨Z, q', all, one⟩ := q.then
      (R := fun k t' Y' => (∀ i w, Y' i w → ∃ v' w', A v' ∧ k = G.turns s v' ∧ X v' i w' ∧
        rel w' w) ∧ (luck → k = G.turns s v → rel v t' → ∃ w, Y' j w ∧ rel s' w)) (by
      intro k t' y0
      by_cases c : k = G.turns s v ∧ rel v t'
      · obtain ⟨Y', q', i', l'⟩ := ih v b c.2 x
        refine ⟨Y', q', ?_, fun l _ _ => l' l⟩
        intro i w y'
        obtain ⟨w', x', r'⟩ := i' i w y'
        exact ⟨v, w', b, c.1, x', r'⟩
      · obtain ⟨v', ⟨b', e'⟩, r'⟩ := inside k t' y0
        obtain ⟨i0, w0, x0⟩ := (by assumption : ∀ t, A t → G.Plan t (X t)) v' b' |>.some_end
        obtain ⟨Y', q', i', _⟩ := ih v' b' r' x0
        refine ⟨Y', q', ?_, fun _ e r => absurd ⟨e, r⟩ c⟩
        intro i w y'
        obtain ⟨w', x', r'⟩ := i' i w y'
        exact ⟨v', w', b', e', x', r'⟩)
    refine ⟨Z, q', ?_, ?_⟩
    · intro n u z
      obtain ⟨k, t', i, Y', _, ⟨all', _⟩, y', e⟩ := all n u z
      obtain ⟨v', w', b', e', x', r'⟩ := all' i u y'
      exact ⟨w', ⟨v', i, b', x', by rw [e, e']⟩, r'⟩
    · intro l
      obtain ⟨t', y, r'⟩ := lucky l
      obtain ⟨Y', ⟨_, l'⟩, z⟩ := one _ t' y
      obtain ⟨w, y', r''⟩ := l' l rfl r'
      exact ⟨w, z j w y', r''⟩

theorem Answers.trans {luck : Prop} {G H K : Game P} {r : G.State → H.State → Prop}
    {r' : H.State → K.State → Prop} (h : Answers luck G H r) (h' : Answers luck H K r') :
    Answers luck G K fun s u => ∃ t, r s t ∧ r' t u := by
  rintro s u X k s' ⟨t, a, b⟩ p x
  obtain ⟨Y, q, i, l⟩ := h a p x
  by_cases c : luck
  · obtain ⟨t', y, a'⟩ := l c
    obtain ⟨Z, q', i', l'⟩ := h' b q y
    refine ⟨Z, q', ?_, fun c => ?_⟩
    · intro k u' z
      obtain ⟨t'', y', b'⟩ := i' k u' z
      obtain ⟨s'', x', a''⟩ := i k t'' y'
      exact ⟨s'', x', t'', a'', b'⟩
    · obtain ⟨u', z, b'⟩ := l' c
      exact ⟨u', z, t', a', b'⟩
  · obtain ⟨_, _, y⟩ := q.some_end
    obtain ⟨Z, q', i', _⟩ := h' b q y
    refine ⟨Z, q', ?_, fun c' => absurd c' c⟩
    intro k u' z
    obtain ⟨t'', y', b'⟩ := i' k u' z
    obtain ⟨s'', x', a''⟩ := i k t'' y'
    exact ⟨s'', x', t'', a'', b'⟩

theorem Answers.less {luck : Prop} {G H : Game P} {r : G.State → H.State → Prop}
    (h : Answers True G H r) : Answers luck G H r := fun _ _ _ _ _ a p x =>
  let ⟨Y, q, i, l⟩ := h a p x
  ⟨Y, q, i, fun _ => l trivial⟩

section fit

variable {luck : Prop} {G H K : Game P}

theorem Fit.symm {r : G.State → H.State → Prop} (h : Fit luck G H r) :
    Fit luck H G fun t s => r s t := ⟨fun a => (h.look a).symm, h.back, h.forth⟩

theorem Fit.trans {r : G.State → H.State → Prop} {r' : H.State → K.State → Prop}
    (h : Fit luck G H r) (h' : Fit luck H K r') :
    Fit luck G K fun s u => ∃ t, r s t ∧ r' t u := by
  refine ⟨fun ⟨t, a, b⟩ => (h'.look b).trans (h.look a), Answers.trans h.forth h'.forth, ?_⟩
  have b := Answers.trans h'.back h.back
  intro s t X k s' ⟨v, x, y⟩ p q
  obtain ⟨Y, q, i, l⟩ := b ⟨v, y, x⟩ p q
  refine ⟨Y, q, ?_, ?_⟩
  · intro k t z
    obtain ⟨s, x, v, y, z⟩ := i k t z
    exact ⟨s, x, v, z, y⟩
  · intro c
    obtain ⟨t, x, v, y, z⟩ := l c
    exact ⟨t, x, v, z, y⟩

theorem Fit.refl (G : Game P) : Fit luck G G fun s t => s = t := by
  refine ⟨fun e => by rw [e], ?_, ?_⟩
  · intro s t X k s' e p x
    exact ⟨X, e ▸ p, fun k t x => ⟨t, x, rfl⟩, fun _ => ⟨s', x, rfl⟩⟩
  · intro s t X k s' e p x
    exact ⟨X, e ▸ p, fun k t x => ⟨t, x, rfl⟩, fun _ => ⟨s', x, rfl⟩⟩

/-- Every state of each game has a matching state of the other one. With `luck` the two can't be
told apart at all. Without it they are the same for a player who never relies on luck. -/
def Like (luck : Prop) (G H : Game P) : Prop :=
  ∃ rel, Fit luck G H rel ∧ (∀ s, ∃ t, rel s t) ∧ ∀ t, ∃ s, rel s t

theorem Like.refl (G : Game P) : Like luck G G := ⟨_, .refl G, fun s => ⟨s, rfl⟩, fun s => ⟨s, rfl⟩⟩

theorem Like.symm : Like luck G H → Like luck H G
  | ⟨_, h, l, r⟩ => ⟨_, h.symm, r, l⟩

theorem Like.trans : Like luck G H → Like luck H K → Like luck G K
  | ⟨_, h, l, r⟩, ⟨_, h', l', r'⟩ =>
    ⟨_, h.trans h', fun s => let ⟨t, a⟩ := l s; let ⟨u, b⟩ := l' t; ⟨u, t, a, b⟩,
      fun u => let ⟨t, b⟩ := r' u; let ⟨s, a⟩ := r t; ⟨s, t, a, b⟩⟩

theorem Like.less : Like True G H → Like luck G H
  | ⟨_, h, l, r⟩ => ⟨_, ⟨h.look, Answers.less h.forth, Answers.less h.back⟩, l, r⟩

/-- Two states of one game that no plan can tell apart. -/
def Twin (luck : Prop) (G : Game P) (s t : G.State) : Prop := ∃ rel, Fit luck G G rel ∧ rel s t

theorem Twin.refl (s : G.State) : Twin luck G s s := ⟨_, .refl G, rfl⟩

theorem Twin.symm {s t : G.State} : Twin luck G s t → Twin luck G t s
  | ⟨_, h, r⟩ => ⟨_, h.symm, r⟩

theorem Twin.trans {s t u : G.State} : Twin luck G s t → Twin luck G t u → Twin luck G s u
  | ⟨_, h, r⟩, ⟨_, h', r'⟩ => ⟨_, h.trans h', t, r, r'⟩

theorem Twin.fit (G : Game P) : Fit luck G G (Twin luck G) := by
  refine ⟨fun ⟨_, h, r⟩ => h.look r, ?_, ?_⟩
  · intro s t X k s' ⟨rel, h, r⟩ p x
    obtain ⟨Y, q, i, l⟩ := h.forth r p x
    exact ⟨Y, q, fun k t y => let ⟨s, x, a⟩ := i k t y; ⟨s, x, _, h, a⟩,
      fun c => let ⟨t, y, a⟩ := l c; ⟨t, y, _, h, a⟩⟩
  · intro s t X k s' ⟨rel, h, r⟩ p x
    obtain ⟨Y, q, i, l⟩ := h.back r p x
    exact ⟨Y, q, fun k t y => let ⟨s, x, a⟩ := i k t y; ⟨s, x, _, h, a⟩,
      fun c => let ⟨t, y, a⟩ := l c; ⟨t, y, _, h, a⟩⟩

end fit

/-! ### What may happen and what must happen -/

/-- With luck the player reaches the goal with exactly `k` changes. -/
def Game.May (G : Game P) (goal : P → Prop) (k : Nat) (s : G.State) : Prop :=
  ∃ X t, G.Plan s X ∧ X k t ∧ goal (G.look t)

/-- The player has a plan that ends in the goal after at most `n` changes whatever happens. -/
def Game.Must (G : Game P) (goal : P → Prop) (n : Nat) (s : G.State) : Prop :=
  ∃ X, G.Plan s X ∧ ∀ k t, X k t → k ≤ n ∧ goal (G.look t)

theorem Fit.must {luck : Prop} {G H : Game P} {rel : G.State → H.State → Prop}
    (h : Fit luck G H rel) {goal : P → Prop} {n : Nat} {s : G.State} {t : H.State} (r : rel s t) :
    G.Must goal n s ↔ H.Must goal n t := by
  constructor
  · rintro ⟨X, p, good⟩
    obtain ⟨_, _, x⟩ := p.some_end
    obtain ⟨Y, q, i, _⟩ := h.forth r p x
    refine ⟨Y, q, fun k t y => ?_⟩
    obtain ⟨s, x, a⟩ := i k t y
    rw [h.look a]
    exact good k s x
  · rintro ⟨X, p, good⟩
    obtain ⟨_, _, x⟩ := p.some_end
    obtain ⟨Y, q, i, _⟩ := h.back r p x
    refine ⟨Y, q, fun k t y => ?_⟩
    obtain ⟨s, x, a⟩ := i k t y
    rw [← h.look a]
    exact good k s x

theorem Fit.may {G H : Game P} {rel : G.State → H.State → Prop}
    (h : Fit True G H rel) {goal : P → Prop} {n : Nat} {s : G.State} {t : H.State} (r : rel s t) :
    G.May goal n s ↔ H.May goal n t := by
  constructor
  · rintro ⟨X, u, p, x, good⟩
    obtain ⟨Y, q, _, l⟩ := h.forth r p x
    obtain ⟨v, y, a⟩ := l trivial
    exact ⟨Y, v, q, y, by rw [h.look a]; exact good⟩
  · rintro ⟨X, u, p, x, good⟩
    obtain ⟨Y, q, _, l⟩ := h.back r p x
    obtain ⟨v, y, a⟩ := l trivial
    exact ⟨Y, v, q, y, by rw [← h.look a]; exact good⟩

/-! ### Ordinary mechanisms -/

section ordinary

variable {M N : Mech P}

theorem turns_play {a b : M.State} (h : M.step a b) : M.Play a ((ordinary M).turns a b) b := by
  unfold Game.turns
  by_cases e : (ordinary M).look b = (ordinary M).look a
  · rw [if_pos e]
    exact .still .stay h e
  · rw [if_neg e]
    exact .turn .stay h e

/-- A plan in an ordinary mechanism is a play. It has a single end. -/
theorem plan_play {s : M.State} {X : Nat → M.State → Prop} (p : (ordinary M).Plan s X) :
    ∃ k t, M.Play s k t ∧ X = point k t := by
  induction p with
  | stop s => exact ⟨0, s, .stay, rfl⟩
  | @act s A X a _ ih =>
    obtain ⟨t, h, rfl⟩ := a
    obtain ⟨k, u, p, e⟩ := ih t rfl
    refine ⟨_, u, (turns_play h).trans p, ?_⟩
    funext n v
    apply propext
    constructor
    · rintro ⟨_, j, rfl, x, rfl⟩
      rw [e] at x
      exact ⟨by rw [x.1], x.2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨t, k, rfl, by rw [e]; exact ⟨rfl, rfl⟩, rfl⟩

theorem play_plan {s t : M.State} {k : Nat} (p : M.Play s k t) :
    (ordinary M).Plan s (point k t) := by
  have more : ∀ {k b c}, (ordinary M).Plan s (point k b) → M.step b c →
      (ordinary M).Plan s (point (k + (ordinary M).turns b c) c) := by
    intro k b c p h
    have q := p.bind (fun _ _ => point ((ordinary M).turns b c) c) (by
      rintro _ t' ⟨_, same⟩
      have same : t' = b := same
      rw [same]
      have q := Game.Plan.single (G := ordinary M) (s := b) ⟨c, h, rfl⟩
      have e : (ordinary M).One b (fun u => u = c) = point ((ordinary M).turns b c) c := by
        funext n u
        apply propext
        constructor
        · rintro ⟨x, y⟩
          have x : u = c := x
          exact ⟨by rw [y, x], x⟩
        · rintro ⟨x, y⟩
          exact ⟨y, by rw [x, y]⟩
      exact (congrArg ((ordinary M).Plan b) e).mp q)
    have e : (fun n u => ∃ k' t j, point k b k' t ∧ point ((ordinary M).turns b c) c j u ∧
        n = k' + j) = point (k + (ordinary M).turns b c) c := by
      funext n u
      apply propext
      constructor
      · rintro ⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨k, b, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    rw [← e]
    exact q
  induction p with
  | stay => exact Game.Plan.stop (G := ordinary M) s
  | @still k b c _ h e ih =>
    have q := more ih h
    have z : (ordinary M).turns b c = 0 := if_pos e
    rwa [z] at q
  | @turn k b c _ h e ih =>
    have q := more ih h
    have z : (ordinary M).turns b c = 1 := if_neg e
    rwa [z] at q

/-- For ordinary mechanisms nothing changes. Being alike means what it means in `Motion.lean`,
whether luck counts or not. -/
theorem like_iff {luck : Prop} : Like luck (ordinary M) (ordinary N) ↔ Alike M N := by
  constructor
  · rintro ⟨rel, h, l, r⟩
    refine ⟨rel, ⟨h.look, ?_, ?_⟩, l, r⟩
    · intro s t k s' a p
      obtain ⟨Y, q, i, _⟩ := h.forth a (play_plan p) ⟨rfl, rfl⟩
      obtain ⟨j, t', q', rfl⟩ := plan_play q
      obtain ⟨_, ⟨rfl, rfl⟩, b⟩ := i j t' ⟨rfl, rfl⟩
      exact ⟨t', q', b⟩
    · intro s t k s' a p
      obtain ⟨Y, q, i, _⟩ := h.back a (play_plan p) ⟨rfl, rfl⟩
      obtain ⟨j, t', q', rfl⟩ := plan_play q
      obtain ⟨_, ⟨rfl, rfl⟩, b⟩ := i j t' ⟨rfl, rfl⟩
      exact ⟨t', q', b⟩
  · rintro ⟨rel, h, l, r⟩
    refine ⟨rel, ⟨h.look, ?_, ?_⟩, l, r⟩
    · intro s t X k s' a p x
      obtain ⟨j, u, q, rfl⟩ := plan_play p
      obtain ⟨rfl, rfl⟩ := x
      obtain ⟨t', q', b⟩ := h.forth a q
      exact ⟨_, play_plan q', fun _ _ ⟨e, f⟩ => ⟨_, ⟨e, rfl⟩, f ▸ b⟩, fun _ => ⟨t', ⟨rfl, rfl⟩, b⟩⟩
    · intro s t X k s' a p x
      obtain ⟨j, u, q, rfl⟩ := plan_play p
      obtain ⟨rfl, rfl⟩ := x
      obtain ⟨t', q', b⟩ := h.back a q
      exact ⟨_, play_plan q', fun _ _ ⟨e, f⟩ => ⟨_, ⟨e, rfl⟩, f ▸ b⟩, fun _ => ⟨t', ⟨rfl, rfl⟩, b⟩⟩

end ordinary

/-! ### When chance adds nothing -/

/-- The player can have `t` for sure, or a state that can't be told apart from it. -/
def Game.Can (luck : Prop) (G : Game P) (s t : G.State) : Prop :=
  ∃ Y, G.Plan s Y ∧ ∀ k u, Y k u → k = G.turns s t ∧ Twin luck G t u

theorem Twin.turns {luck : Prop} {G : Game P} {s s' t t' : G.State} (h : Twin luck G s s')
    (h' : Twin luck G t t') : G.turns s t = G.turns s' t' := by
  have a := (Twin.fit G).look h
  have b := (Twin.fit G).look h'
  unfold Game.turns
  rw [a, b]

/-- If the player can have outcomes for sure, then the game is like an ordinary mechanism with the
same states. -/
theorem ordinary_self {luck : Prop} {G : Game P}
    (h : ∀ s A t, G.act s A → A t → ∃ t', A t' ∧ G.Can luck s t' ∧ (luck → t' = t)) :
    ∃ step, Like luck G (ordinary ⟨G.State, step, G.look⟩) := by
  let M : Mech P := ⟨G.State, fun s t => ∃ A, G.act s A ∧ A t ∧ G.Can luck s t, G.look⟩
  have lead : ∀ {m Y k t}, G.Plan m Y → Y k t →
      ∃ k' t', M.Play m k' t' ∧ Y k' t' ∧ (luck → k' = k ∧ t' = t) := by
    intro m Y k t p
    induction p generalizing k t with
    | stop s =>
      rintro ⟨rfl, rfl⟩
      exact ⟨0, t, .stay, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
    | @act s A X a below ih =>
      rintro ⟨v, j, b, x, rfl⟩
      obtain ⟨v', b', can, e⟩ := h s A v a b
      obtain ⟨j', w, x'⟩ := (below v' b').some_end
      have first : M.Play s (G.turns s v') v' := turns_play (M := M) ⟨A, a, b', can⟩
      by_cases c : luck
      · have e := e c
        subst e
        obtain ⟨k', t', p', y, same⟩ := ih v' b' x
        refine ⟨_, t', first.trans p', ⟨v', k', b', y, rfl⟩, fun c => ?_⟩
        rw [(same c).1, (same c).2]
        exact ⟨rfl, rfl⟩
      · obtain ⟨k', t', p', y, _⟩ := ih v' b' x'
        exact ⟨_, t', first.trans p', ⟨v', k', b', y, rfl⟩, fun c' => absurd c' c⟩
  refine ⟨M.step, Twin luck G, ⟨fun r => (Twin.fit G).look r, ?_, ?_⟩,
    fun s => ⟨s, Twin.refl (G := G) s⟩, fun s => ⟨s, Twin.refl (G := G) s⟩⟩
  · intro s m X k s' r p x
    obtain ⟨Y, q, i, l⟩ := (Twin.fit G).forth r p x
    obtain ⟨k0, t0, y0, e0⟩ : ∃ k0 t0, Y k0 t0 ∧ (luck → k0 = k ∧ Twin luck G s' t0) := by
      by_cases c : luck
      · obtain ⟨t', y, a⟩ := l c
        exact ⟨k, t', y, fun _ => ⟨rfl, a⟩⟩
      · obtain ⟨k0, t0, y0⟩ := q.some_end
        exact ⟨k0, t0, y0, fun c' => absurd c' c⟩
    obtain ⟨k', t', p', y', same⟩ := lead q y0
    refine ⟨_, play_plan p', ?_, fun c => ?_⟩
    · rintro _ _ ⟨rfl, rfl⟩
      exact i _ _ y'
    · obtain ⟨rfl, rfl⟩ := same c
      exact ⟨t', ⟨(e0 c).1.symm, rfl⟩, (e0 c).2⟩
  · refine Answers.of_steps ?_
    rintro m s _ m' r ⟨m1, ⟨A, _, _, Y, q, all⟩, rfl⟩ rfl
    obtain ⟨_, _, y⟩ := q.some_end
    obtain ⟨Z, q', i, _⟩ := (Twin.fit G).back r q y
    have fine : ∀ j v, Z j v → j = G.turns m m' ∧ Twin luck G v m' := by
      intro j v z
      obtain ⟨u, y, a⟩ := i j v z
      obtain ⟨e, b⟩ := all j u y
      exact ⟨e, a.trans b.symm⟩
    refine ⟨Z, q', ?_, fun _ => ?_⟩
    · intro j v z
      exact ⟨m', ⟨rfl, (fine j v z).1⟩, (fine j v z).2⟩
    · obtain ⟨j, v, z⟩ := q'.some_end
      exact ⟨v, (fine j v z).1 ▸ z, (fine j v z).2⟩

/-- Both forms of the exact condition at once. -/
theorem ordinary_iff {luck : Prop} {G : Game P} : (∃ M : Mech P, Like luck G (ordinary M)) ↔
    ∀ s A t, G.act s A → A t → ∃ t', A t' ∧ G.Can luck s t' ∧ (luck → t' = t) := by
  constructor
  · rintro ⟨M, rel, h, l, _⟩ s A t a b
    obtain ⟨m, r⟩ := l s
    obtain ⟨Y, q, i, lucky⟩ := h.forth r (.single a) ⟨b, rfl⟩
    obtain ⟨k, m', q', rfl⟩ := plan_play q
    obtain ⟨t', b', e', r', same⟩ : ∃ t', A t' ∧ k = G.turns s t' ∧ rel t' m' ∧
        (luck → t' = t) := by
      by_cases c : luck
      · obtain ⟨_, ⟨rfl, rfl⟩, r'⟩ := lucky c
        exact ⟨t, b, rfl, r', fun _ => rfl⟩
      · obtain ⟨t', ⟨b', e'⟩, r'⟩ := i k m' ⟨rfl, rfl⟩
        exact ⟨t', b', e', r', fun c' => absurd c' c⟩
    obtain ⟨Z, p, i', _⟩ := h.back r q ⟨rfl, rfl⟩
    refine ⟨t', b', ⟨Z, p, fun j u z => ?_⟩, same⟩
    obtain ⟨_, ⟨rfl, rfl⟩, r''⟩ := i' j u z
    exact ⟨e', _, h.trans h.symm, _, r', r''⟩
  · exact fun h => let ⟨step, l⟩ := ordinary_self h; ⟨_, l⟩

/-! ### The two exact conditions -/

/-- **When chance can be left out.** A game can't be told apart from an ordinary mechanism exactly
when the player can have every outcome of every action for sure. -/
theorem every_outcome {G : Game P} : (∃ M : Mech P, Like True G (ordinary M)) ↔
    ∀ s A t, G.act s A → A t → G.Can True s t := by
  rw [ordinary_iff]
  constructor
  · intro h s A t a b
    obtain ⟨t', _, c, e⟩ := h s A t a b
    exact e trivial ▸ c
  · intro h s A t a b
    exact ⟨t, b, h s A t a b, fun _ => rfl⟩

/-- **When chance can be left out by a player who never relies on luck.** This is so exactly when
the player can have some outcome of every action for sure. -/
theorem some_outcome {G : Game P} : (∃ M : Mech P, Like False G (ordinary M)) ↔
    ∀ s A, G.act s A → ∃ t, A t ∧ G.Can False s t := by
  rw [ordinary_iff]
  constructor
  · intro h s A a
    obtain ⟨t, b⟩ := G.outcome a
    obtain ⟨t', b', c, _⟩ := h s A t a b
    exact ⟨t', b', c⟩
  · intro h s A _ a _
    obtain ⟨t, b, c⟩ := h s A a
    exact ⟨t, b, c, False.elim⟩

/-! ### One throw -/

/-- One throw of a die with `n + 1` sides. It can't be repeated. -/
def throw (n : Nat) : Game (Option (Fin (n + 1))) where
  State := Option (Fin (n + 1))
  act s A := s = none ∧ A = fun t => t ≠ none
  look := id
  outcome := by
    rintro s A ⟨_, rfl⟩
    exact ⟨some 0, Option.some_ne_none _⟩

theorem throw_plan {n : Nat} {s : Option (Fin (n + 1))} {X : Nat → Option (Fin (n + 1)) → Prop}
    (p : (throw n).Plan s X) : X 0 s ∨ (s = none ∧ ∀ i, ∃ k, X k (some i)) := by
  cases p with
  | stop => exact .inl ⟨rfl, rfl⟩
  | act a below =>
    obtain ⟨rfl, rfl⟩ := a
    refine .inr ⟨rfl, fun i => ?_⟩
    have c : ∀ t X', (throw n).Plan t X' → t = some i → X' 0 (some i) := by
      intro t X' p e
      cases p with
      | stop => exact ⟨rfl, e.symm⟩
      | act a _ => exact absurd (a.1.symm.trans e) (Option.some_ne_none i).symm
    exact ⟨_, some i, 0, Option.some_ne_none i, c _ _ (below _ (Option.some_ne_none i)) rfl, rfl⟩

/-- **No ordinary mechanism is a die.** This holds for a box of solids with any number of latches
and for any other mechanism in which the player chooses every step. -/
theorem no_die {n : Nat} : ¬ ∃ M, Like False (throw (n + 1)) (ordinary M) := by
  rw [some_outcome]
  intro h
  obtain ⟨t, b, Y, p, all⟩ := h none _ ⟨rfl, rfl⟩
  rcases throw_plan p with y | ⟨_, y⟩
  · exact b ((Twin.fit _).look (all _ _ y).2).symm
  · obtain ⟨j, y0⟩ := y 0
    obtain ⟨k, y1⟩ := y 1
    have e0 : some 0 = t := (Twin.fit _).look (all _ _ y0).2
    have e1 : some 1 = t := (Twin.fit _).look (all _ _ y1).2
    have e := Option.some.inj (e0.trans e1.symm)
    exact absurd (congrArg Fin.val e) (by simp)

/-- **Throws with two sides don't make a throw with three.** This holds as long as the player may
put the game down between two throws and see where it stands. -/
theorem three_sides {n : Nat} {H : Game (Option (Fin (n + 3)))}
    (two : ∀ s A, H.act s A → ∃ a b, ∀ t, A t → t = a ∨ t = b) :
    ¬ Like False (throw (n + 2)) H := by
  rintro ⟨rel, h, l, _⟩
  have stay : ∀ {t Y}, H.Plan t Y → rel none t → ∃ k u, Y k u ∧ rel none u := by
    intro t Y p
    induction p with
    | stop t => exact fun r => ⟨0, t, ⟨rfl, rfl⟩, r⟩
    | @act t A X a _ ih =>
      intro r
      obtain ⟨_, _, x⟩ := (Game.Plan.single a).some_end
      obtain ⟨Z, q, i, _⟩ := h.back r (.single a) x
      rcases throw_plan q with z | ⟨_, z⟩
      · obtain ⟨u, ⟨b, _⟩, r'⟩ := i _ _ z
        obtain ⟨k, v, x, r''⟩ := ih u b r'
        exact ⟨_, v, ⟨u, k, b, x, rfl⟩, r''⟩
      · obtain ⟨a', b', only⟩ := two t A a
        have see : ∀ j : Fin (n + 3), H.look a' = some j ∨ H.look b' = some j := by
          intro j
          obtain ⟨k, z⟩ := z j
          obtain ⟨u, ⟨b, _⟩, r'⟩ := i _ _ z
          have e : H.look u = some j := h.look r'
          rcases only u b with c | c
          · exact .inl (c ▸ e)
          · exact .inr (c ▸ e)
        have v : ∀ {x : Option (Fin (n + 3))} {i j : Fin (n + 3)}, x = some i → x = some j →
            i.val = j.val := fun a b => congrArg Fin.val (Option.some.inj (a.symm.trans b))
        have h0 := see ⟨0, by omega⟩
        have h1 := see ⟨1, by omega⟩
        have h2 := see ⟨2, by omega⟩
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          first
          | exact absurd (v h0 h1) (by simp)
          | exact absurd (v h0 h2) (by simp)
          | exact absurd (v h1 h2) (by simp)
  obtain ⟨t, r⟩ := l none
  obtain ⟨Y, q, i, _⟩ := h.forth r (.single ⟨rfl, rfl⟩)
    (⟨Option.some_ne_none 0, rfl⟩ : (throw (n + 2)).One none (fun t => t ≠ none) _ (some 0))
  obtain ⟨k, u, y, r'⟩ := stay q r
  obtain ⟨s, ⟨c, _⟩, r''⟩ := i k u y
  exact c ((h.look r'').symm.trans (h.look r'))

/-! ### Between two positions -/

/-- A move that has begun and has to be finished. It goes on through states in which no position is
shown and ends as soon as one is shown. The collection holds the states in which it may end. -/
inductive Game.Through (G : Game (Option P)) : G.State → (G.State → Prop) → Prop
  | rest {t} : (G.look t).isSome = true → G.Through t fun u => u = t
  | act {t A} {X : G.State → G.State → Prop} : G.look t = none → G.act t A →
      (∀ u, A u → G.Through u (X u)) → G.Through t fun v => ∃ u, A u ∧ X u v

/-- One action and then on to the next shown position. -/
def Game.Turn (G : Game (Option P)) (s : G.State) (Z : G.State → Prop) : Prop :=
  ∃ (A : G.State → Prop) (X : G.State → G.State → Prop), G.act s A ∧
    (∀ u, A u → G.Through u (X u)) ∧ Z = fun v => ∃ u, A u ∧ X u v

theorem Game.Through.ends {G : Game (Option P)} {t : G.State} {Z : G.State → Prop}
    (h : G.Through t Z) : (∃ v, Z v) ∧ ∀ v, Z v → (G.look v).isSome = true := by
  induction h with
  | rest h => exact ⟨⟨_, rfl⟩, fun v e => e ▸ h⟩
  | act _ a _ ih =>
    obtain ⟨u, b⟩ := G.outcome a
    obtain ⟨v, z⟩ := (ih u b).1
    exact ⟨⟨v, u, b, z⟩, fun v ⟨u, b, z⟩ => (ih u b).2 v z⟩

/-- The game as the player sees it who finishes every move. Its states are those in which a
position is shown. -/
def Game.settled (G : Game (Option P)) : Game P where
  State := { s : G.State // (G.look s).isSome = true }
  act s A := ∃ Z, G.Turn s.1 Z ∧ A = fun t => Z t.1
  look s := (G.look s.1).get s.2
  outcome := by
    rintro s A ⟨Z, ⟨A', X, a, below, rfl⟩, rfl⟩
    obtain ⟨u, b⟩ := G.outcome a
    obtain ⟨⟨v, z⟩, all⟩ := (below u b).ends
    exact ⟨⟨v, all v z⟩, u, b, z⟩

/-! ### A coin that is shaken where it lies -/

/-- **Shaking is no die.** Suppose that an action with more than one outcome may also leave
everything as it was, like a shake after which the coin may lie as before. Then chance adds nothing
for a player who never relies on luck. Hands may be one-way here, so latches don't help. -/
theorem shaking {H : Game (Option P)}
    (again : ∀ s A, H.act s A → A s ∨ ∃ t, A = fun u => u = t) :
    ∃ M : Mech P, Like False H.settled (ordinary M) := by
  have one : ∀ {t Z}, H.Through t Z → ∃ v, Z v ∧ H.Through t fun u => u = v := by
    intro t Z h
    induction h with
    | @rest t h => exact ⟨t, rfl, .rest h⟩
    | @act t A X n a _ ih =>
      rcases again t A a with b | ⟨u, rfl⟩
      · obtain ⟨v, z, h⟩ := ih t b
        exact ⟨v, ⟨t, b, z⟩, h⟩
      · obtain ⟨v, z, h⟩ := ih u rfl
        refine ⟨v, ⟨u, rfl, z⟩, ?_⟩
        have q := Game.Through.act (X := fun _ w => w = v) n a fun _ e => e ▸ h
        have e : (fun w => ∃ u', u' = u ∧ w = v) = fun w : H.State => w = v := by
          funext w
          exact propext ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨u, rfl, e⟩⟩
        rwa [e] at q
  rw [some_outcome]
  rintro ⟨s, hs⟩ _ ⟨_, ⟨A, X, a, below, rfl⟩, rfl⟩
  rcases again s A a with b | ⟨u, rfl⟩
  · have z : X s s := by
      have h := below s b
      generalize hZ : X s = Z at h
      cases h with
      | rest _ => rfl
      | act n => rw [n] at hs; exact absurd hs (by simp)
    refine ⟨⟨s, hs⟩, ⟨s, b, z⟩, _, .stop _, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨(if_pos rfl).symm, .refl _⟩
  · obtain ⟨v, z, h⟩ := one (below u rfl)
    have hv := (below u rfl).ends.2 v z
    refine ⟨⟨v, hv⟩, ⟨u, rfl, z⟩, _, .single ⟨_, ⟨_, fun _ w => w = v, a, ?_, rfl⟩, rfl⟩, ?_⟩
    · rintro _ rfl
      exact h
    · rintro k ⟨w, hw⟩ ⟨⟨_, _, e⟩, rfl⟩
      have e : w = v := e
      subst e
      exact ⟨rfl, .refl _⟩

/-- So no machine whose coin is shaken where it lies is a die. -/
theorem shaking_no_die {n : Nat} {H : Game (Option (Option (Fin (n + 2))))}
    (again : ∀ s A, H.act s A → A s ∨ ∃ t, A = fun u => u = t) :
    ¬ Like False (throw (n + 1)) H.settled := fun h =>
  let ⟨M, l⟩ := shaking again
  no_die ⟨M, h.trans l⟩

/-! ### A box with one coin -/

/-- The three places of the coin. It stands on a ridge, or it lies left or right of it. -/
inductive Side
  | up
  | left
  | right

/-- A box with one coin. Everything else is the `Control`. `hand a b` says that the player can go
from `a` to `b`. Some of these steps lift the coin or lay it down. Where the control leaves the
coin `free`, the coin on the ridge can fall, and nobody chooses the side. -/
structure CoinBox (Q : Type) where
  Control : Type
  hand : Control × Side → Control × Side → Prop
  free : Control → Prop
  look : Control × Side → Q

/-- The fall changes the coin and nothing else. -/
def CoinBox.game {Q : Type} (K : CoinBox Q) : Game Q where
  State := K.Control × Side
  act a A := (∃ b, K.hand a b ∧ A = fun u => u = b) ∨
    (K.free a.1 ∧ a.2 = .up ∧ A = fun u => u.1 = a.1 ∧ u.2 ≠ .up)
  look := K.look
  outcome := by
    rintro a A (⟨b, _, rfl⟩ | ⟨_, _, rfl⟩)
    · exact ⟨b, rfl⟩
    · exact ⟨(a.1, .left), rfl, nofun⟩

/-- What is asked of the box. The hand can take back every step. A step of the hand moves the
control or the coin and never both. Where the coin is free the hand can't move it. -/
structure CoinBox.Plain {Q : Type} (K : CoinBox Q) : Prop where
  fair : ∀ a b, K.hand a b → K.hand b a
  single : ∀ a b, K.hand a b → a.1 = b.1 ∨ a.2 = b.2
  away : ∀ c x y, K.hand (c, x) (c, y) → x ≠ y → ¬ K.free c

/-! #### Lists of outcomes -/

/-- All ways to leave out members of a list. -/
def subs {S : Type} : List S → List (List S)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem subs_tail {S : Type} {t : S} {r : List S} : ∀ {l : List S}, t :: r ∈ subs l → r ∈ subs l
  | [], h => by simp [subs] at h
  | a :: l, h => by
    simp only [subs, List.mem_append, List.mem_map] at h ⊢
    rcases h with h | ⟨m, h, e⟩
    · exact .inl (subs_tail h)
    · injection e with _ e
      exact .inl (e ▸ h)

theorem subs_filter {S : Type} (p : S → Bool) : ∀ l : List S, l.filter p ∈ subs l
  | [] => by simp [subs]
  | a :: l => by
    have ih := subs_filter p l
    simp only [subs, List.mem_append, List.mem_map]
    cases h : p a
    · rw [List.filter_cons_of_neg (by rw [h]; simp)]
      exact .inl ih
    · rw [List.filter_cons_of_pos h]
      exact .inr ⟨_, ih, rfl⟩

/-- A list of outcomes that are still possible. -/
abbrev Rest (S : Type) [Listed S] := { l : List S // l ∈ subs (Listed.all : List S) }

/-- The positions of the control. `at s` shows the position `s`, and the coin may be lifted. In
`drop o l` the coin is free, and the list says which outcomes are still possible. Here `o` is the
position from which the move began if nothing has fallen yet. In `held l` the coin may be lifted
again. -/
inductive Control (S : Type) [Listed S]
  | at (s : S)
  | held (l : Rest S)
  | drop (o : Option S) (l : Rest S)

/-- The steps of the hand in one direction. -/
inductive Hand (G : Game P) [Listed G.State] :
    Control G.State × Side → Control G.State × Side → Prop
  | lift (s x) : Hand G (.at s, x) (.at s, .up)
  | load {s A} {l : Rest G.State} : G.act s A → (∀ t, t ∈ l.1 ↔ A t) →
      Hand G (.at s, .up) (.drop (some s) l, .up)
  | hit {o t r} {l : Rest G.State} : l.1 = t :: r → Hand G (.drop o l, .left) (.at t, .left)
  | last {o t} {l : Rest G.State} : l.1 = [t] → Hand G (.drop o l, .right) (.at t, .right)
  | miss {o t} {l r : Rest G.State} : l.1 = t :: r.1 → r.1 ≠ [] →
      Hand G (.drop o l, .right) (.held r, .right)
  | again (r) : Hand G (.held r, .right) (.held r, .up)
  | go (r) : Hand G (.held r, .up) (.drop none r, .up)

/-- The box that plays the game `G`. -/
def coinBox (G : Game P) [Listed G.State] : CoinBox (Option P) where
  Control := Control G.State
  hand a b := Hand G a b ∨ Hand G b a
  free
    | .drop _ _ => True
    | _ => False
  look
    | (.at s, _) => some (G.look s)
    | _ => none

theorem coinBox_plain (G : Game P) [Listed G.State] : (coinBox G).Plain := by
  refine ⟨fun a b => Or.symm, ?_, ?_⟩
  · rintro a b (h | h) <;> cases h <;> first | exact .inl rfl | exact .inr rfl
  · rintro c x y (h | h) ne f <;> cases h <;> first | exact f | exact ne rfl

section box

variable {G : Game P} [Listed G.State]

/-- The outcomes that are still possible. -/
def left : Control G.State × Side → List G.State
  | (.at s, _) => [s]
  | (.held r, _) => r.1
  | (.drop _ l, .up) => l.1
  | (.drop _ l, .left) => l.1.take 1
  | (.drop _ l, .right) => match l.1 with
    | [] => []
    | [t] => [t]
    | _ :: r => r

/-- Before the first fall of a move. -/
def Fresh (a : Control G.State × Side) : Prop := ∃ s l, a = (.drop (some s) l, .up)

/-- The hand never changes what is still possible, except when it begins a move. -/
theorem hand_left {a b : Control G.State × Side} (h : Hand G a b) :
    (left a = left b ∧ ¬ Fresh a ∧ ¬ Fresh b) ∨
    ∃ s A l, a = (.at s, .up) ∧ b = (.drop (some s) l, .up) ∧ G.act s A ∧ ∀ t, t ∈ l.1 ↔ A t := by
  cases h with
  | lift s x => exact .inl ⟨rfl, nofun, nofun⟩
  | load a h => exact .inr ⟨_, _, _, rfl, rfl, a, h⟩
  | hit e => exact .inl ⟨by simp only [left, e]; rfl, nofun, nofun⟩
  | last e => exact .inl ⟨by simp only [left, e], nofun, nofun⟩
  | @miss o t l r e ne =>
    refine .inl ⟨?_, nofun, nofun⟩
    simp only [left, e]
  | again r => exact .inl ⟨rfl, nofun, nofun⟩
  | go r => exact .inl ⟨rfl, nofun, nofun⟩

/-- The ends are exactly the positions of a list, with the coin in some place. -/
def Exact (Z : Control G.State × Side → Prop) (l : List G.State) : Prop :=
  (∀ z, Z z → ∃ t, t ∈ l ∧ ∃ y, z = (.at t, y)) ∧ ∀ t, t ∈ l → ∃ y, Z (.at t, y)

theorem shown {a : Control G.State × Side} (h : ((coinBox G).look a).isSome = true) :
    ∃ s y, a = (.at s, y) := by
  rcases a with ⟨c | c | c, y⟩
  · exact ⟨_, _, rfl⟩
  · cases h
  · cases h

theorem not_shown {s : G.State} {y : Side} : (coinBox G).look (.at s, y) ≠ none := nofun

theorem left_falls (o : Option G.State) (l : Rest G.State) (t : G.State) :
    t ∈ l.1 ↔ t ∈ left (.drop o l, .left) ∨ t ∈ left (.drop o l, .right) := by
  rcases l with ⟨l, h⟩
  match l with
  | [] => simp [left]
  | [a] => simp [left]
  | a :: b :: r => simp [left]

/-- **What can come out.** From every point of a move the play ends in exactly the positions that
are still possible, whatever the player does on the way. Before the first fall the player may also
go back. -/
theorem through_exact {a : Control G.State × Side} {Z : Control G.State × Side → Prop}
    (h : (coinBox G).game.Through a Z) :
    Exact Z (left a) ∨ ∃ s l, a = (.drop (some s) l, .up) ∧ Exact Z [s] := by
  induction h with
  | @rest a h =>
    obtain ⟨s, y, rfl⟩ := shown h
    refine .inl ⟨fun z e => ⟨s, List.mem_singleton.2 rfl, y, e⟩, fun t m => ⟨y, ?_⟩⟩
    rw [List.mem_singleton.1 m]
  | @act a A X n act _ ih =>
    rcases act with ⟨b, h, rfl⟩ | ⟨f, e, rfl⟩
    · have same : (fun v => ∃ u, u = b ∧ X u v) = X b := by
        funext v
        exact propext ⟨fun ⟨_, e, x⟩ => e ▸ x, fun x => ⟨b, rfl, x⟩⟩
      have back : ∀ l, Exact (X b) l → Exact (fun v => ∃ u, u = b ∧ X u v) l :=
        fun l e => same.symm ▸ e
      suffices g : Exact (X b) (left a) ∨ ∃ s l, a = (.drop (some s) l, .up) ∧ Exact (X b) [s] from
        g.imp (back _) fun ⟨s, l, e, x⟩ => ⟨s, l, e, back _ x⟩
      have ih := ih b rfl
      rcases h with h | h
      · rcases hand_left h with ⟨e, _, no⟩ | ⟨s, _, _, rfl, _⟩
        · rcases ih with ih | ⟨s, l, rfl, _⟩
          · exact .inl (e ▸ ih)
          · exact absurd ⟨s, l, rfl⟩ no
        · exact absurd n (not_shown (y := .up))
      · rcases hand_left h with ⟨e, no, _⟩ | ⟨s, _, l, rfl, rfl, _⟩
        · rcases ih with ih | ⟨s, l, rfl, _⟩
          · exact .inl (e ▸ ih)
          · exact absurd ⟨s, l, rfl⟩ no
        · rcases ih with ih | ⟨_, _, e, _⟩
          · exact .inr ⟨s, l, rfl, ih⟩
          · cases e
    · obtain ⟨c, y⟩ := a
      have e : y = .up := e
      subst e
      cases c with
      | «at» => cases f
      | held => cases f
      | drop o l =>
        have hl := (ih (.drop o l, .left) ⟨rfl, nofun⟩).resolve_right nofun
        have hr := (ih (.drop o l, .right) ⟨rfl, nofun⟩).resolve_right nofun
        refine .inl ⟨?_, ?_⟩
        · rintro z ⟨⟨c, y⟩, ⟨e, ne⟩, x⟩
          have e : c = .drop o l := e
          subst e
          cases y with
          | up => exact absurd rfl ne
          | left =>
            obtain ⟨t, m, e⟩ := hl.1 z x
            exact ⟨t, (left_falls o l t).2 (.inl m), e⟩
          | right =>
            obtain ⟨t, m, e⟩ := hr.1 z x
            exact ⟨t, (left_falls o l t).2 (.inr m), e⟩
        · intro t m
          rcases (left_falls o l t).1 m with m | m
          · obtain ⟨y, x⟩ := hl.2 t m
            exact ⟨y, (.drop o l, .left), ⟨rfl, nofun⟩, x⟩
          · obtain ⟨y, x⟩ := hr.2 t m
            exact ⟨y, (.drop o l, .right), ⟨rfl, nofun⟩, x⟩

/-- One step of the hand in front. -/
theorem through_hand {a b : Control G.State × Side} {Z : Control G.State × Side → Prop}
    (n : (coinBox G).look a = none) (h : Hand G a b) (t : (coinBox G).game.Through b Z) :
    (coinBox G).game.Through a Z := by
  have q := Game.Through.act (G := (coinBox G).game) (t := a) (X := fun _ => Z) n
    (.inl ⟨b, .inl h, rfl⟩) fun u e => e ▸ t
  have same : (fun v => ∃ u, u = b ∧ Z v) = Z := by
    funext v
    exact propext ⟨fun ⟨_, _, x⟩ => x, fun x => ⟨b, rfl, x⟩⟩
  exact same ▸ q

/-- The coin can fall again and again until the move is finished. -/
theorem falls : ∀ (k : Nat) (o : Option G.State) (l : Rest G.State), l.1.length = k → l.1 ≠ [] →
    ∃ Z, (coinBox G).game.Through (.drop o l, .up) Z ∧ Exact Z l.1 := by
  intro k
  induction k with
  | zero => exact fun o l h ne => absurd (List.length_eq_zero.1 h) ne
  | succ k ih =>
    intro o l len ne
    obtain ⟨t, r, e⟩ := List.exists_cons_of_ne_nil ne
    have hl : (coinBox G).game.Through (.drop o l, .left) fun u => u = (.at t, .left) :=
      through_hand rfl (.hit e) (.rest rfl)
    have hr : ∃ Z, (coinBox G).game.Through (.drop o l, .right) Z := by
      by_cases c : r = []
      · rw [c] at e
        exact ⟨_, through_hand rfl (.last e) (.rest rfl)⟩
      · let r' : Rest G.State := ⟨r, subs_tail (t := t) (e ▸ l.2)⟩
        obtain ⟨Z, h, _⟩ := ih none r' (by
          have := len
          rw [e] at this
          exact Nat.succ.inj this) c
        exact ⟨Z, through_hand rfl (.miss (r := r') e c)
          (through_hand rfl (.again r') (through_hand rfl (.go r') h))⟩
    obtain ⟨Zr, hr⟩ := hr
    have q := Game.Through.act (G := (coinBox G).game) (t := (.drop o l, .up))
      (X := fun u v => (u.2 = .left ∧ v = (.at t, .left)) ∨ (u.2 = .right ∧ Zr v)) rfl
      (.inr ⟨trivial, rfl, rfl⟩) (by
        rintro ⟨c, y⟩ ⟨e, ne⟩
        have e : c = .drop o l := e
        subst e
        cases y with
        | up => exact absurd rfl ne
        | left =>
          have same : (fun v => ((Side.left = .left) ∧ v = (Control.at t, .left)) ∨
              (Side.left = .right ∧ Zr v)) = fun v => v = (.at t, .left) := by
            funext v
            exact propext ⟨fun h => h.elim And.right nofun, fun h => .inl ⟨rfl, h⟩⟩
          exact (congrArg ((coinBox G).game.Through _) same).mpr hl
        | right =>
          have same : (fun v => ((Side.right = .left) ∧ v = (Control.at t, .left)) ∨
              (Side.right = .right ∧ Zr v)) = Zr := by
            funext v
            exact propext ⟨fun h => h.elim nofun And.right, fun h => .inr ⟨rfl, h⟩⟩
          exact (congrArg ((coinBox G).game.Through _) same).mpr hr)
    refine ⟨_, q, ?_⟩
    have el := (through_exact hl).resolve_right nofun
    have er := (through_exact hr).resolve_right nofun
    constructor
    · rintro z ⟨⟨c, y⟩, _, ⟨_, x⟩ | ⟨_, x⟩⟩
      · obtain ⟨t, m, e⟩ := el.1 z x
        exact ⟨t, (left_falls o l t).2 (.inl m), e⟩
      · obtain ⟨t, m, e⟩ := er.1 z x
        exact ⟨t, (left_falls o l t).2 (.inr m), e⟩
    · intro u m
      rcases (left_falls o l u).1 m with m | m
      · obtain ⟨y, x⟩ := el.2 u m
        exact ⟨y, (.drop o l, .left), ⟨rfl, nofun⟩, .inl ⟨rfl, x⟩⟩
      · obtain ⟨y, x⟩ := er.2 u m
        exact ⟨y, (.drop o l, .right), ⟨rfl, nofun⟩, .inr ⟨rfl, x⟩⟩

/-- What one turn of the box does. -/
theorem turn_cases {s : G.State} {y : Side} {Z : Control G.State × Side → Prop}
    (h : (coinBox G).game.Turn (.at s, y) Z) :
    Exact Z [s] ∨ ∃ A l, G.act s A ∧ (∀ t, t ∈ l ↔ A t) ∧ Exact Z l := by
  obtain ⟨A, X, a, below, rfl⟩ := h
  rcases a with ⟨b, h, rfl⟩ | ⟨f, _⟩
  · have same : (fun v => ∃ u, u = b ∧ X u v) = X b := by
      funext v
      exact propext ⟨fun ⟨_, e, x⟩ => e ▸ x, fun x => ⟨b, rfl, x⟩⟩
    have back : ∀ l, Exact (X b) l → Exact (fun v => ∃ u, u = b ∧ X u v) l :=
      fun l e => same.symm ▸ e
    suffices g : Exact (X b) [s] ∨ ∃ A l, G.act s A ∧ (∀ t, t ∈ l ↔ A t) ∧ Exact (X b) l from
      g.imp (back _) fun ⟨A, l, a, m, x⟩ => ⟨A, l, a, m, back _ x⟩
    have t := through_exact (below b rfl)
    rcases h with h | h
    · rcases hand_left h with ⟨e, _, no⟩ | ⟨s', A, l, e, rfl, a, lists⟩
      · rcases t with t | ⟨s, l, rfl, _⟩
        · exact .inl (by rw [← e] at t; exact t)
        · exact absurd ⟨s, l, rfl⟩ no
      · cases e
        rcases t with t | ⟨_, _, e, t⟩
        · exact .inr ⟨A, l.1, a, lists, t⟩
        · cases e
          exact .inl t
    · rcases hand_left h with ⟨e, no, _⟩ | ⟨_, _, _, _, e, _⟩
      · rcases t with t | ⟨s, l, rfl, _⟩
        · exact .inl (by rw [e] at t; exact t)
        · exact absurd ⟨s, l, rfl⟩ no
      · cases e
  · cases f

/-- A turn that begins with a step of the hand. -/
theorem turn_hand {a b : Control G.State × Side} {Z : Control G.State × Side → Prop}
    (h : Hand G a b) (t : (coinBox G).game.Through b Z) : (coinBox G).game.Turn a Z := by
  refine ⟨fun u => u = b, fun _ => Z, .inl ⟨b, .inl h, rfl⟩, fun _ _ => by simp_all, ?_⟩
  funext v
  exact propext ⟨fun x => ⟨b, rfl, x⟩, fun ⟨_, _, x⟩ => x⟩

theorem turns_eq {G H : Game P} {s t : G.State} {s' t' : H.State} (h : H.look s' = G.look s)
    (h' : H.look t' = G.look t) : H.turns s' t' = G.turns s t := by
  unfold Game.turns
  rw [h, h']

/-- A state of the finished box that shows the position `s`. -/
def Shows (s : G.State) (q : (coinBox G).game.settled.State) : Prop := ∃ y, q.1 = (.at s, y)

theorem Shows.look {s : G.State} {q : (coinBox G).game.settled.State} (h : Shows s q) :
    (coinBox G).game.settled.look q = G.look s := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨y, e⟩ := h
  have e : q = (.at s, y) := e
  subst e
  rfl

open Classical in
/-- **The box is the game.** Nobody who finishes every move can tell them apart. -/
theorem coinBox_like (G : Game P) [Listed G.State] :
    Like True G (coinBox G).game.settled := by
  refine ⟨Shows, ⟨Shows.look, Answers.of_steps ?_, Answers.of_steps ?_⟩,
    fun s => ⟨⟨(.at s, .up), rfl⟩, .up, rfl⟩, fun ⟨q, h⟩ => shown h⟩
  · rintro s q A s' r a b
    let l : Rest G.State := ⟨Listed.all.filter fun t => decide (A t), subs_filter _ _⟩
    have hl : ∀ t, t ∈ l.1 ↔ A t := fun t => by
      simp only [l, List.mem_filter, Listed.complete, true_and, decide_eq_true_eq]
    obtain ⟨Z, th, ex⟩ := falls _ (some s) l rfl (List.ne_nil_of_mem ((hl s').2 b))
    let q1 : (coinBox G).game.settled.State := ⟨(.at s, .up), rfl⟩
    have r1 : Shows s q1 := ⟨.up, rfl⟩
    have a0 : (coinBox G).game.settled.act q fun u => u.1 = q1.1 := by
      obtain ⟨y, e⟩ := r
      exact ⟨fun u => u = q1.1, e ▸ turn_hand (.lift s y) (.rest rfl), rfl⟩
    have a1 : (coinBox G).game.settled.act q1 fun u => Z u.1 :=
      ⟨Z, turn_hand (.load a hl) th, rfl⟩
    have p := Game.Plan.act (X := fun _ => (coinBox G).game.settled.One q1 fun u => Z u.1) a0
      fun t e => by
        have e : t = q1 := Subtype.ext e
        rw [e]
        exact .single a1
    have zero : ∀ t, t.1 = q1.1 → (coinBox G).game.settled.turns q t = 0 := by
      intro t e
      have e : t = q1 := Subtype.ext e
      rw [e, turns_eq r.look r1.look]
      exact if_pos rfl
    refine ⟨_, p, ?_, fun _ => ?_⟩
    · rintro _ u ⟨t, _, e, ⟨z, rfl⟩, rfl⟩
      obtain ⟨t', m, r'⟩ := ex.1 u.1 z
      refine ⟨t', ⟨(hl t').1 m, ?_⟩, r'⟩
      rw [zero t e, Nat.zero_add, turns_eq r1.look (Shows.look r')]
    · obtain ⟨y, z⟩ := ex.2 s' ((hl s').2 b)
      have r' : Shows s' ⟨(.at s', y), rfl⟩ := ⟨y, rfl⟩
      refine ⟨_, ⟨q1, _, rfl, ⟨z, rfl⟩, ?_⟩, r'⟩
      rw [zero q1 rfl, Nat.zero_add, turns_eq r1.look r'.look]
  · rintro ⟨q, hq⟩ s _ q' r ⟨Z, turn, rfl⟩ z
    obtain ⟨y, e⟩ := id r
    have e : q = (.at s, y) := e
    subst e
    rcases turn_cases turn with e | ⟨A, l, a, same, e⟩
    · obtain ⟨t, m, r'⟩ := e.1 q'.1 z
      rw [List.mem_singleton.1 m] at r'
      have zero : (coinBox G).game.settled.turns ⟨(.at s, y), hq⟩ q' = 0 := by
        rw [turns_eq (Shows.look r) (Shows.look r')]
        exact if_pos rfl
      refine ⟨_, .stop s, ?_, fun _ => ⟨s, ⟨zero, rfl⟩, r'⟩⟩
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨q', ⟨z, zero.symm⟩, r'⟩
    · refine ⟨_, .single a, ?_, fun _ => ?_⟩
      · rintro _ t ⟨b, rfl⟩
        obtain ⟨y', z'⟩ := e.2 t ((same t).2 b)
        have r' : Shows t ⟨(.at t, y'), rfl⟩ := ⟨y', rfl⟩
        exact ⟨_, ⟨z', (turns_eq (Shows.look r) r'.look).symm⟩, r'⟩
      · obtain ⟨t, m, r'⟩ := e.1 q'.1 z
        exact ⟨t, ⟨(same t).1 m, turns_eq (Shows.look r) (Shows.look r')⟩, r'⟩

end box

/-! #### Exactly the finite games -/

instance [Listed S] : Listed (Option S) :=
  ⟨none :: Listed.all.map some, by
    rintro (_ | s)
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (Listed.complete s))⟩

instance [Listed S] : Listed (Control S) :=
  ⟨Listed.all.map .at ++ (subs Listed.all).attach.map .held ++
    (Listed.all : List (Option S)).bind fun o => (subs Listed.all).attach.map (.drop o), by
    rintro (s | l | ⟨o, l⟩)
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem _ (Listed.complete s)))
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem _ (List.mem_attach _ l)))
    · exact List.mem_append_right _ (List.mem_bind.2
        ⟨o, Listed.complete o, List.mem_map_of_mem _ (List.mem_attach _ l)⟩)⟩

/-- The states in which a position is shown are finitely many if all states are. -/
theorem settled_listed {K : CoinBox (Option P)} (l : Listed K.Control) :
    Nonempty (Listed K.game.settled.State) := by
  let all : List (K.Control × Side) :=
    (Listed.all : List K.Control).bind fun c => [(c, .up), (c, .left), (c, .right)]
  have full : ∀ a, a ∈ all := by
    rintro ⟨c, y⟩
    refine List.mem_bind.2 ⟨c, Listed.complete c, ?_⟩
    cases y <;> simp
  refine ⟨⟨all.filterMap fun a => if h : (K.look a).isSome = true then some ⟨a, h⟩ else none, ?_⟩⟩
  rintro ⟨a, h⟩
  exact List.mem_filterMap.2 ⟨a, full a, dif_pos h⟩

/-- The game is like one with finitely many states. -/
def Game.Small (G : Game P) : Prop := ∃ F : Game P, Nonempty (Listed F.State) ∧ Like True G F

/-- **One coin is enough.** The finite games are exactly the boxes with finitely many positions in
which the hand can take back every step and one coin can fall from a ridge. Nobody who finishes
every move can tell the box from the game. No latch is needed beside the coin. -/
theorem one_coin (G : Game P) : G.Small ↔ ∃ K : CoinBox (Option P),
    Nonempty (Listed K.Control) ∧ K.Plain ∧ Like True G K.game.settled := by
  constructor
  · rintro ⟨F, ⟨l⟩, h⟩
    exact ⟨coinBox F, ⟨inferInstanceAs (Listed (Control F.State))⟩, coinBox_plain F,
      h.trans (coinBox_like F)⟩
  · rintro ⟨K, ⟨l⟩, _, h⟩
    exact ⟨_, settled_listed l, h⟩

theorem small_ordinary {M : Mech P} : (ordinary M).Small ↔ M.Small := by
  constructor
  · rintro ⟨F, l, h⟩
    obtain ⟨step, h'⟩ := ordinary_self (ordinary_iff.1 ⟨M, h.symm⟩)
    exact ⟨⟨F.State, step, F.look⟩, l, like_iff.1 (h.trans h')⟩
  · rintro ⟨F, l, h⟩
    exact ⟨ordinary F, l, like_iff.2 h⟩

/-- **A falling coin is also a latch.** An ordinary mechanism with finitely many states may have
one-way moves. It too is a box with one coin in which the hand can take back every step. -/
theorem coin_as_latch (M : Mech P) : M.Small ↔ ∃ K : CoinBox (Option P),
    Nonempty (Listed K.Control) ∧ K.Plain ∧ Like True (ordinary M) K.game.settled :=
  small_ordinary.symm.trans (one_coin _)

/-! ### The best plan -/

theorem least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n, h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ m, m < n ∧ p m
    · obtain ⟨m, lt, h'⟩ := c
      exact ih m lt h'
    · exact ⟨n, h, fun m h' => Nat.le_of_not_lt fun lt => c ⟨m, lt, h'⟩⟩

section plans

variable {G : Game P} {goal : G.State → Prop}

/-- The goal can be reached with at most `n` actions whatever happens. The collections grow
backward from the goal. -/
inductive Win (G : Game P) (goal : G.State → Prop) : Nat → G.State → Prop
  | done {n s} : goal s → Win G goal n s
  | act {n s A} : G.act s A → (∀ t, A t → Win G goal n t) → Win G goal (n + 1) s

theorem Win.more {n m : Nat} {s : G.State} (h : Win G goal n s) (le : n ≤ m) :
    Win G goal m s := by
  induction h generalizing m with
  | done h => exact .done h
  | act a _ ih =>
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ m => exact .act a fun t b => ih t b (Nat.le_of_succ_le_succ le)

/-- The player follows the list `f`. In each state it names one action. Nothing has to be
remembered. Whatever happens the goal is reached with at most `n` actions. -/
inductive Within (G : Game P) (goal : G.State → Prop) (f : G.State → G.State → Prop) :
    Nat → G.State → Prop
  | done {n s} : goal s → Within G goal f n s
  | act {n s} : G.act s (f s) → (∀ t, f s t → Within G goal f n t) → Within G goal f (n + 1) s

/-- The player does anything, and every outcome is picked by the list `g`. -/
inductive Against (G : Game P) (g : G.State → (G.State → Prop) → G.State) :
    G.State → Nat → G.State → Prop
  | stay (s) : Against G g s 0 s
  | step {s A k t} : G.act s A → Against G g (g s A) k t → Against G g s (k + 1) t

/-- One list of actions serves for all states. -/
theorem one_plan (G : Game P) (goal : G.State → Prop) :
    ∃ f, ∀ n s, Win G goal n s → Within G goal f n s := by
  have pick : ∀ s, ∃ A : G.State → Prop, (∃ n, Win G goal n s) → ¬ goal s →
      G.act s A ∧ ∀ n, Win G goal n s → ∃ m, m < n ∧ ∀ t, A t → Win G goal m t := by
    intro s
    by_cases h : ∃ n, Win G goal n s
    · obtain ⟨n, w, low⟩ := least h
      cases w with
      | done d => exact ⟨fun _ => True, fun _ no => absurd d no⟩
      | @act m _ A a all => exact ⟨A, fun _ _ => ⟨a, fun n w => ⟨m, low n w, all⟩⟩⟩
    · exact ⟨fun _ => True, fun h' => absurd h' h⟩
  refine ⟨fun s => (pick s).choose, fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s w
    by_cases d : goal s
    · exact .done d
    · obtain ⟨a, all⟩ := (pick s).choose_spec ⟨n, w⟩ d
      obtain ⟨m, lt, all⟩ := all n w
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact .act a fun t b => ih n (Nat.lt_succ_self n) t ((all t b).more (Nat.le_of_lt_succ lt))

/-- Among the outcomes of an action in a finite game one is the worst. -/
theorem worst [Listed G.State] {A : G.State → Prop} (some : ∃ t, A t) :
    ∃ t, A t ∧ ∀ u, A u → ∀ n, Win G goal n t → Win G goal n u := by
  have go : ∀ l : List G.State,
      ∃ t, A t ∧ ∀ u, u ∈ l → A u → ∀ n, Win G goal n t → Win G goal n u := by
    intro l
    induction l with
    | nil =>
      obtain ⟨t, a⟩ := some
      exact ⟨t, a, fun u m => absurd m (List.not_mem_nil u)⟩
    | cons a l ih =>
      obtain ⟨t, b, all⟩ := ih
      by_cases c : A a ∧ ∃ n, Win G goal n t ∧ ¬ Win G goal n a
      · obtain ⟨ha, n, w, no⟩ := c
        have less : ∀ m, Win G goal m a → Win G goal m t := fun m w' =>
          w.more (Nat.le_of_not_lt fun lt => no (w'.more (Nat.le_of_lt lt)))
        refine ⟨a, ha, fun u m hu n w' => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact w'
        · exact all u m hu n (less n w')
      · refine ⟨t, b, fun u m hu n w => ?_⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact Classical.byContradiction fun no => c ⟨hu, n, w, no⟩
        · exact all u m hu n w
  obtain ⟨t, a, all⟩ := go Listed.all
  exact ⟨t, a, fun u => all u (Listed.complete u)⟩

/-- A longest wait needs a different state for every number below it. -/
theorem win_short [Listed G.State] {n : Nat} {s : G.State} (w : Win G goal n s)
    (low : ∀ m, Win G goal m s → n ≤ m) : n < size G.State := by
  have down : ∀ n s, Win G goal n s → (∀ m, Win G goal m s → n ≤ m) →
      ∀ i, i ≤ n → ∃ t, Win G goal i t ∧ ∀ m, Win G goal m t → i ≤ m := by
    intro n
    induction n with
    | zero =>
      intro s w low i le
      cases Nat.le_zero.1 le
      exact ⟨s, w, low⟩
    | succ n ih =>
      intro s w low i le
      by_cases e : i = n + 1
      · exact e ▸ ⟨s, w, low⟩
      · cases w with
        | done d => exact absurd (low 0 (.done d)) (Nat.not_succ_le_zero n)
        | @act _ _ A a all =>
          have : ∃ t, A t ∧ ∀ m, Win G goal m t → n ≤ m := by
            refine Classical.byContradiction fun no => ?_
            have quick : ∀ t, A t → ∃ m, Win G goal m t ∧ m < n := fun t b =>
              Classical.byContradiction fun c =>
                no ⟨t, b, fun m w => Nat.le_of_not_lt fun lt => c ⟨m, w, lt⟩⟩
            obtain ⟨t, b⟩ := G.outcome a
            obtain ⟨m, _, lt⟩ := quick t b
            have w' : Win G goal (n - 1 + 1) s := .act a fun t b =>
              let ⟨_, w, lt⟩ := quick t b
              w.more (by omega)
            have := low _ w'
            omega
          obtain ⟨t, b, low'⟩ := this
          exact ih t (all t b) low' i (by omega)
  refine Nat.lt_of_not_le fun big => ?_
  have h : ∀ i, ∃ t, i ≤ n → Win G goal i t ∧ ∀ m, Win G goal m t → i ≤ m := fun i => by
    by_cases le : i ≤ n
    · obtain ⟨t, h⟩ := down n s w low i le
      exact ⟨t, fun _ => h⟩
    · exact ⟨s, fun h => absurd h le⟩
  obtain ⟨i, j, lt, le, e⟩ := two_share (Listed.all : List G.State) (fun i => (h i).choose)
    fun _ _ => Listed.complete _
  have e : (h i).choose = (h j).choose := e
  have jn : j ≤ n := Nat.le_trans le big
  have a := (h i).choose_spec (by omega)
  have b := (h j).choose_spec jn
  have := b.2 i (e ▸ a.1)
  omega

/-- **The best plan.** In a finite game there is one list of actions `f` and one list of outcomes
`g` such that for every state one of two things holds. Either there is a number `n`, smaller than
the number of states, such that `f` reaches the goal with at most `n` actions whatever happens,
while against `g` nobody gets there with fewer. Or against `g` nobody ever gets there. -/
theorem best_plan (G : Game P) [Listed G.State] (goal : G.State → Prop) :
    ∃ f g, (∀ s A, G.act s A → A (g s A)) ∧ ∀ s,
      (∃ n, n < size G.State ∧ Within G goal f n s ∧
        ∀ k t, Against G g s k t → goal t → n ≤ k) ∨
      ∀ k t, Against G g s k t → ¬ goal t := by
  obtain ⟨f, hf⟩ := one_plan G goal
  have pick : ∀ s (A : G.State → Prop), ∃ t, G.act s A →
      A t ∧ ∀ u, A u → ∀ n, Win G goal n t → Win G goal n u := by
    intro s A
    by_cases a : G.act s A
    · obtain ⟨t, h⟩ := worst (goal := goal) (G.outcome a)
      exact ⟨t, fun _ => h⟩
    · exact ⟨s, fun h => absurd h a⟩
  refine ⟨f, fun s A => (pick s A).choose, fun s A a => ((pick s A).choose_spec a).1, ?_⟩
  have slow : ∀ s k t, Against G (fun s A => (pick s A).choose) s k t → goal t →
      Win G goal k s := by
    intro s k t h d
    induction h with
    | stay => exact .done d
    | @step s A k t a _ ih => exact .act a fun u b => ((pick s A).choose_spec a).2 u b _ (ih d)
  intro s
  by_cases h : ∃ n, Win G goal n s
  · obtain ⟨n, w, low⟩ := least h
    exact .inl ⟨n, win_short w low, hf n s w, fun k t a d => low k (slow s k t a d)⟩
  · exact .inr fun k t a d => h ⟨k, slow s k t a d⟩

end plans

/-- If every action changes what is seen, then actions and visible changes are the same. -/
theorem must_iff {G : Game P} {goal : P → Prop} {n : Nat} {s : G.State}
    (moves : ∀ s A t, G.act s A → A t → G.look t ≠ G.look s) :
    G.Must goal n s ↔ Win G (fun t => goal (G.look t)) n s := by
  constructor
  · rintro ⟨X, p, all⟩
    induction p generalizing n with
    | stop s => exact .done (all 0 s ⟨rfl, rfl⟩).2
    | @act s A X a below ih =>
      have one : ∀ t, A t → G.turns s t = 1 := fun t b => if_neg (moves s A t a b)
      obtain ⟨t, b⟩ := G.outcome a
      obtain ⟨j, u, x⟩ := (below t b).some_end
      have := (all _ u ⟨t, j, b, x, rfl⟩).1
      rw [one t b] at this
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine .act a fun t b => ih t b fun j u x => ?_
      have h := all _ u ⟨t, j, b, x, rfl⟩
      rw [one t b] at h
      exact ⟨by omega, h.2⟩
  · intro w
    induction w with
    | @done n s d =>
      refine ⟨_, .stop s, ?_⟩
      rintro _ _ ⟨rfl, rfl⟩
      exact ⟨Nat.zero_le _, d⟩
    | @act n s A a _ ih =>
      obtain ⟨Z, p, all, _⟩ := (Game.Plan.single a).then
        (R := fun _ _ Y => ∀ k u, Y k u → k ≤ n ∧ goal (G.look u)) fun k t x => ih t x.1
      refine ⟨Z, p, fun m u z => ?_⟩
      obtain ⟨k, t, j, Y, ⟨b, e⟩, good, y, rfl⟩ := all m u z
      have one : G.turns s t = 1 := if_neg (moves s A t a b)
      have := (good j u y).1
      exact ⟨by omega, (good j u y).2⟩

/-- **May is not must.** With luck one throw shows the wanted side. No plan is sure of it. -/
theorem may_not_must (n : Nat) (i : Fin (n + 2)) :
    (throw (n + 1)).May (fun x => x = some i) 1 none ∧
    ∀ k, ¬ (throw (n + 1)).Must (fun x => x = some i) k none := by
  constructor
  · exact ⟨_, some i, .single ⟨rfl, rfl⟩, ⟨Option.some_ne_none i,
      (if_neg (Option.some_ne_none i)).symm⟩, rfl⟩
  · rintro k ⟨X, p, all⟩
    rcases throw_plan p with x | ⟨_, x⟩
    · exact Option.some_ne_none i (all _ _ x).2.symm
    · obtain ⟨_, a⟩ := x 0
      obtain ⟨_, b⟩ := x 1
      have a : some 0 = some i := (all _ _ a).2
      have b : some 1 = some i := (all _ _ b).2
      exact absurd (congrArg Fin.val (Option.some.inj (a.trans b.symm))) (by simp)

/-! ### When luck only costs time -/

/-- A lucky play with `k` actions. -/
inductive Lucky (G : Game P) : G.State → Nat → G.State → Prop
  | stay (s) : Lucky G s 0 s
  | step {s A t k u} : G.act s A → A t → Lucky G t k u → Lucky G s (k + 1) u

/-- A lucky play of someone who follows the list `f`. -/
inductive Follow (G : Game P) (f : G.State → G.State → Prop) : G.State → Nat → G.State → Prop
  | stay (s) : Follow G f s 0 s
  | step {s t k u} : G.act s (f s) → f s t → Follow G f t k u → Follow G f s (k + 1) u

/-- A list of actions after which the goal is never lost. Whatever happens, the player either is at
the goal or can go on with the list, and the list may still lead to the goal. -/
def Patient (G : Game P) (goal : G.State → Prop) (s : G.State) : Prop :=
  ∃ (f : G.State → G.State → Prop) (W : G.State → Prop), W s ∧ ∀ w, W w →
    (goal w ∨ (G.act w (f w) ∧ ∀ t, f w t → W t)) ∧ ∃ k t, Follow G f w k t ∧ goal t

/-- **Without a loss that stays, luck only costs time.** Suppose that after every outcome the player
may, with luck, get back to where the action began. Then a goal that can be reached with luck can be
reached with patience. -/
theorem only_delay {G : Game P} {goal : G.State → Prop}
    (back : ∀ s A t, G.act s A → A t → ∃ k, Lucky G t k s) {s : G.State}
    (may : ∃ k t, Lucky G s k t ∧ goal t) : Patient G goal s := by
  have join : ∀ {a k b m c}, Lucky G a k b → Lucky G b m c → ∃ n, Lucky G a n c := by
    intro a k b m c h h'
    induction h with
    | stay => exact ⟨_, h'⟩
    | step a x _ ih =>
      obtain ⟨n, h⟩ := ih h'
      exact ⟨_, .step a x h⟩
  let far (w : G.State) (k : Nat) : Prop := ∃ t, Lucky G w k t ∧ goal t
  have pick : ∀ w, ∃ A : G.State → Prop, (∃ k, far w k) → ¬ goal w →
      G.act w A ∧ ∀ k, far w k → ∃ t m, A t ∧ m < k ∧ far t m := by
    intro w
    by_cases h : ∃ k, far w k
    · obtain ⟨k, ⟨t, l, d⟩, low⟩ := least h
      cases l with
      | stay => exact ⟨fun _ => True, fun _ no => absurd d no⟩
      | @step _ A u m _ a x l =>
        exact ⟨A, fun _ _ => ⟨a, fun k h => ⟨u, m, x, low k h, t, l, d⟩⟩⟩
    · exact ⟨fun _ => True, fun h' => absurd h' h⟩
  refine ⟨fun w => (pick w).choose, fun w => ∃ k, far w k, ?_, ?_⟩
  · obtain ⟨k, t, l, d⟩ := may
    exact ⟨k, t, l, d⟩
  · intro w hw
    constructor
    · by_cases d : goal w
      · exact .inl d
      · obtain ⟨a, _⟩ := (pick w).choose_spec hw d
        refine .inr ⟨a, fun t x => ?_⟩
        obtain ⟨_, b⟩ := back w _ t a x
        obtain ⟨_, u, l, d⟩ := hw
        obtain ⟨n, l⟩ := join b l
        exact ⟨n, u, l, d⟩
    · obtain ⟨k, h⟩ := hw
      induction k using Nat.strongRecOn generalizing w with
      | ind k ih =>
        by_cases d : goal w
        · exact ⟨0, w, .stay w, d⟩
        · obtain ⟨a, next⟩ := (pick w).choose_spec ⟨k, h⟩ d
          obtain ⟨t, m, x, lt, h'⟩ := next k h
          obtain ⟨n, u, l, d⟩ := ih m lt t h'
          exact ⟨n + 1, u, .step a x l, d⟩

end NobodyChooses

#print axioms NobodyChooses.like_iff
#print axioms NobodyChooses.every_outcome
#print axioms NobodyChooses.some_outcome
#print axioms NobodyChooses.no_die
#print axioms NobodyChooses.shaking_no_die
#print axioms NobodyChooses.three_sides
#print axioms NobodyChooses.one_coin
#print axioms NobodyChooses.coin_as_latch
#print axioms NobodyChooses.best_plan
#print axioms NobodyChooses.must_iff
#print axioms NobodyChooses.may_not_must
#print axioms NobodyChooses.only_delay
