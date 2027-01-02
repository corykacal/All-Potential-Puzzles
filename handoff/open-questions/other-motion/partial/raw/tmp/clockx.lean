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
Parts that move by themselves while the player acts.

Prepend `Motion.lean`.

In a box of solid blocks nothing happens unless the player acts, and he can always wait. A rolling
ball, a pendulum, a wound spring or running sand goes on by itself. Then waiting is a move too. This
file says what such a part adds.

The model (`Timed`). There are states, acts that the player may do, and a tick. The tick happens at
every beat, whether the player wants it or not, and its result is fixed by the state. Between two
ticks the player may act as often as he likes. `Timed.once` is the rule of at most one act for every
tick. The player sees the look and counts the ticks.

What is proved:

* `solutions_same`, `free_small`. What can be reached, and with how many changes, stays the same
  when the player turns the clock by hand. So a finite mechanism in time has the same solutions as
  one box with one latch. Only the power to wait is different.
* `box_iff`. A mechanism in time is like a box in which nothing moves by itself if and only if in
  every state the player can let a tick pass without loss, and can do at once what the tick does.
* `every_turn`, `hook_needed`, `one_clock`. Every mechanism in time is a box for its acts together
  with one shaft that turns by itself and pulls plates one after another. A pull needs at most one
  hook, which is a second plate that lets the pull take hold or not. One test plate and one note
  plate for every plate of the box are enough as hidden parts. Without hooks it does not work.
* `clock_for_latch`, `solids_and_clock`. A clock replaces the latch. Every puzzle, also with one-way
  moves, is played by acts that can all be taken back and one clock, with the same number of moves.
  Each move waits for a tick. `at_once_iff` says when a latch is needed beside the clock.
* `calm_iff`, `late_is_forever`, `no_hurry_iff`, `around_no_hurry`. A player who needs any amount of
  time to think before every act plays an ordinary box, whose steps are the acts that come again and
  again. What is still possible after as many ticks as there are states stays possible for ever. A
  clock that only runs around hurries nobody.
* `roll_iff`, `running_start`, `stops_inside`. Without friction a ball with the energy `e` and `r`
  pushes of size `F` gets exactly to the places that can be reached without going higher than
  `e + r F`. If it comes to rest after every push, then effort does not add up.
* `nested`, `filter_iff`. The regions that a ball reaches from rest lie one in the other or apart.
  The file says exactly which one-way relations between places a track makes.
* `counter_states`, `free_pushes`. The ball remembers pushes like a part with `H + 1` places. If
  pushes are free and not counted, then it adds nothing to a walk on a flat track.
* `sweep`. A free ball sweeps exactly its valley, and then it is back as it was.
* `slows_down`, `two_knocks`, `rhythm_no_box`. With friction there is a deadline. A cup with a rim
  tells two quick knocks from two slow ones, by an exact number of ticks. No box at rest does this.

What was known. Synchronous circuits with one clock are textbook material, and so is running any
table with two rows of memory. `every_turn` is a version for plates, hooks and a shaft.
Reif and Sharir, Motion planning in the presence of moving obstacles
(J. ACM 41, 1994), treat bodies that move on a given schedule. Demaine,
Hendrickson and Lynch and others, Trains, games, and complexity (https://arxiv.org/abs/2005.03192),
treat play without any player. Both ask how hard it is to decide what happens. Here the question is
what a self-moving part adds to a box. That a machine which counts to H needs more than H states is
the usual pigeonhole argument. No earlier result was found for the exact statements here, in the
repository and in a few web searches, some of which were cut off. That is not a proof
that none exists.

What is not covered. A tick takes no time, so the player can't act in the middle of it or hold a
plate against the shaft. The rods of the box have to let go while the shaft turns, which is a house
rule. The force of the spring and its running down are not treated. Ticks are whole beats of one
clock, without chance. Energy comes in whole units, and the ball is a point that passes a place when
its energy is at least the height. Real friction depends on the way the ball rolls.
-/

namespace SelfMovers
open Motion

variable {P : Type}

/-! ### Mechanisms in time -/

/-- A mechanism with a part that moves by itself. `act` is what the player may do. `tick` is what
happens at every beat of the clock, whether the player wants it or not. -/
structure Timed (P : Type) where
  State : Type
  act : State → State → Prop
  tick : State → State
  look : State → P

open Classical in
/-- One if the two states look different, and zero if they look the same. -/
noncomputable def Timed.change (T : Timed P) (a b : T.State) : Nat :=
  if T.look b = T.look a then 0 else 1

/-- A play from `a`. The first number counts the ticks that have passed. The second number counts
how often the look has changed. Between two ticks the player may act as often as he likes. -/
inductive Timed.Play (T : Timed P) (a : T.State) : Nat → Nat → T.State → Prop
  | stay : T.Play a 0 0 a
  | act {n k b c} : T.Play a n k b → T.act b c → T.Play a n (k + T.change b c) c
  | tick {n k b} : T.Play a n k b → T.Play a (n + 1) (k + T.change b (T.tick b)) (T.tick b)

section play

variable {T : Timed P} {a b c : T.State} {n m k l : Nat}

theorem Timed.change_zero (e : T.look b = T.look a) : T.change a b = 0 := if_pos e

theorem Timed.change_one (e : T.look b ≠ T.look a) : T.change a b = 1 := if_neg e

theorem Timed.change_self (a : T.State) : T.change a a = 0 := if_pos rfl

/-- The change only depends on what is seen. -/
theorem change_seen {U : Timed P} {s t : T.State} {u v : U.State} (h : U.look u = T.look s)
    (h' : U.look v = T.look t) : U.change u v = T.change s t := by
  unfold Timed.change
  rw [h, h']

theorem Timed.Play.trans (p : T.Play a n k b) (q : T.Play b m l c) :
    T.Play a (n + m) (k + l) c := by
  induction q with
  | stay => exact p
  | act _ h ih => rw [← Nat.add_assoc]; exact .act ih h
  | tick _ ih => rw [← Nat.add_assoc k]; exact .tick ih

theorem Timed.Play.one (h : T.act a b) : T.Play a 0 (T.change a b) b := by
  have p := Timed.Play.act .stay h
  rwa [Nat.zero_add] at p

theorem Timed.Play.beat (a : T.State) : T.Play a 1 (T.change a (T.tick a)) (T.tick a) := by
  have p := Timed.Play.tick (T := T) (a := a) .stay
  simpa only [Nat.zero_add] using p

end play

/-- The same mechanism when the player turns the clock by hand. Every tick is a step that he may
take or leave. -/
def Timed.free (T : Timed P) : Mech P := ⟨T.State, fun a b => T.act a b ∨ b = T.tick a, T.look⟩

/-- What the player alone can do, while the clock stands still. -/
def Timed.acts (T : Timed P) : Mech P := ⟨T.State, T.act, T.look⟩

/-- A box in which nothing moves by itself. Time passes, and the box stays as it is. -/
def atRest (M : Mech P) : Timed P := ⟨M.State, M.step, id, M.look⟩

theorem free_step {T : Timed P} {s a b : T.State} {k : Nat} (p : T.free.Play s k a)
    (h : T.free.step a b) : T.free.Play s (k + T.change a b) b := by
  by_cases e : T.look b = T.look a
  · rw [T.change_zero e]; exact .still p h e
  · rw [T.change_one e]; exact .turn p h e

/-- **Who turns the clock does not matter for what can be reached.** A state can be reached with
exactly `k` changes while the clock runs if and only if it can be reached with `k` changes when the
player turns the clock by hand. So a part that moves by itself adds no solution and takes none. -/
theorem solutions_same (T : Timed P) (s t : T.State) (k : Nat) :
    (∃ n, T.Play s n k t) ↔ T.free.Play s k t := by
  constructor
  · intro ⟨n, p⟩
    induction p with
    | stay => exact .stay
    | act _ h ih => exact free_step ih (.inl h)
    | tick _ ih => exact free_step ih (.inr rfl)
  · intro p
    induction p with
    | stay => exact ⟨0, .stay⟩
    | @still k b c _ h e ih =>
      obtain ⟨n, p⟩ := ih
      have z : T.change b c = 0 := T.change_zero e
      rcases h with h | h
      · have q := Timed.Play.act p h
        rw [z] at q
        exact ⟨n, q⟩
      · have q := Timed.Play.tick p
        rw [← h, z] at q
        exact ⟨n + 1, q⟩
    | @turn k b c _ h e ih =>
      obtain ⟨n, p⟩ := ih
      have z : T.change b c = 1 := T.change_one e
      rcases h with h | h
      · have q := Timed.Play.act p h
        rw [z] at q
        exact ⟨n, q⟩
      · have q := Timed.Play.tick p
        rw [← h, z] at q
        exact ⟨n + 1, q⟩

/-- A finite mechanism in time is, turned by hand, a small mechanism. So one box with one latch has
the same solutions. -/
theorem free_small (T : Timed P) [Listed T.State] : T.free.Small :=
  ⟨T.free, ⟨inferInstanceAs (Listed T.State)⟩, .refl _⟩

/-! ### Alike in time -/

/-- `rel s t` says that `s` and `t` look the same, and every play from one of them is answered by a
play from the other one with the same number of ticks and the same number of changes. -/
structure InStep (T U : Timed P) (rel : T.State → U.State → Prop) : Prop where
  look : ∀ {s t}, rel s t → U.look t = T.look s
  forth : ∀ {s t n k s'}, rel s t → T.Play s n k s' → ∃ t', U.Play t n k t' ∧ rel s' t'
  back : ∀ {s t n k t'}, rel s t → U.Play t n k t' → ∃ s', T.Play s n k s' ∧ rel s' t'

theorem InStep.symm {T U : Timed P} {rel : T.State → U.State → Prop} (h : InStep T U rel) :
    InStep U T fun t s => rel s t :=
  ⟨fun r => (h.look r).symm, fun r p => h.back r p, fun r p => h.forth r p⟩

theorem InStep.trans {S T U : Timed P} {r : S.State → T.State → Prop}
    {r' : T.State → U.State → Prop} (h : InStep S T r) (h' : InStep T U r') :
    InStep S U fun s u => ∃ t, r s t ∧ r' t u := by
  refine ⟨?_, ?_, ?_⟩
  · intro s u ⟨t, a, b⟩
    exact (h'.look b).trans (h.look a)
  · intro s u n k s' ⟨t, a, b⟩ p
    obtain ⟨t', q, a'⟩ := h.forth a p
    obtain ⟨u', q', b'⟩ := h'.forth b q
    exact ⟨u', q', t', a', b'⟩
  · intro s u n k u' ⟨t, a, b⟩ p
    obtain ⟨t', q, b'⟩ := h'.back b p
    obtain ⟨s', q', a'⟩ := h.back a q
    exact ⟨s', q', t', a', b'⟩

/-- It is enough to answer single acts and single ticks. -/
theorem InStep.of_steps {T U : Timed P} {rel : T.State → U.State → Prop}
    (look : ∀ {s t}, rel s t → U.look t = T.look s)
    (act : ∀ {s t s'}, rel s t → T.act s s' → ∃ t', U.Play t 0 (T.change s s') t' ∧ rel s' t')
    (tick : ∀ {s t}, rel s t → ∃ t', U.Play t 1 (T.change s (T.tick s)) t' ∧ rel (T.tick s) t')
    (act' : ∀ {s t t'}, rel s t → U.act t t' → ∃ s', T.Play s 0 (U.change t t') s' ∧ rel s' t')
    (tick' : ∀ {s t}, rel s t → ∃ s', T.Play s 1 (U.change t (U.tick t)) s' ∧ rel s' (U.tick t)) :
    InStep T U rel := by
  refine ⟨look, ?_, ?_⟩
  · intro s t n k s' r p
    induction p with
    | stay => exact ⟨t, .stay, r⟩
    | act _ h ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨v, q', r'⟩ := act r h
      exact ⟨v, q.trans q', r'⟩
    | tick _ ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨v, q', r'⟩ := tick r
      exact ⟨v, q.trans q', r'⟩
  · intro s t n k t' r p
    induction p with
    | stay => exact ⟨s, .stay, r⟩
    | act _ h ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨v, q', r'⟩ := act' r h
      exact ⟨v, q.trans q', r'⟩
    | tick _ ih =>
      obtain ⟨u, q, r⟩ := ih
      obtain ⟨v, q', r'⟩ := tick' r
      exact ⟨v, q.trans q', r'⟩

/-- **Whatever is done with one can be done with the other in the same time.** The player sees the
look, and he sees how many ticks have passed. -/
def AlikeInTime (T U : Timed P) : Prop :=
  ∃ rel, InStep T U rel ∧ (∀ s, ∃ t, rel s t) ∧ ∀ t, ∃ s, rel s t

/-- Two states that no play can tell apart, also not with a watch in hand. -/
def TwinsInTime (T : Timed P) (s t : T.State) : Prop := ∃ rel, InStep T T rel ∧ rel s t

theorem TwinsInTime.refl {T : Timed P} (s : T.State) : TwinsInTime T s s :=
  ⟨fun a b => a = b, ⟨fun r => by rw [r], fun r p => ⟨_, r ▸ p, rfl⟩, fun r p => ⟨_, r ▸ p, rfl⟩⟩,
    rfl⟩

theorem TwinsInTime.symm {T : Timed P} {s t : T.State} : TwinsInTime T s t → TwinsInTime T t s
  | ⟨_, h, r⟩ => ⟨_, h.symm, r⟩

theorem TwinsInTime.trans {T : Timed P} {s t u : T.State} :
    TwinsInTime T s t → TwinsInTime T t u → TwinsInTime T s u
  | ⟨_, h, r⟩, ⟨_, h', r'⟩ => ⟨_, h.trans h', _, r, r'⟩

theorem TwinsInTime.look {T : Timed P} {s t : T.State} :
    TwinsInTime T s t → T.look t = T.look s
  | ⟨_, h, r⟩ => h.look r

theorem TwinsInTime.forth {T : Timed P} {s t s' : T.State} {n k : Nat} :
    TwinsInTime T s t → T.Play s n k s' → ∃ t', T.Play t n k t' ∧ TwinsInTime T s' t'
  | ⟨_, h, r⟩, p => let ⟨t', q, r'⟩ := h.forth r p; ⟨t', q, _, h, r'⟩

/-! ### When is a part that moves by itself the same as a box at rest? -/

/-- The player can let a tick pass, and afterwards everything is as it was. -/
def Timed.Hold (T : Timed P) (s : T.State) : Prop := ∃ s', T.Play s 1 0 s' ∧ TwinsInTime T s s'

/-- What the next tick does, the player can also do at once. -/
def Timed.Hurry (T : Timed P) (s : T.State) : Prop :=
  ∃ s', T.Play s 0 (T.change s (T.tick s)) s' ∧ TwinsInTime T (T.tick s) s'

/-- In a box at rest a play in time is a play of the box, and any number of ticks fits to it. -/
theorem rest_play {M : Mech P} {s t : M.State} {n k : Nat} (p : (atRest M).Play s n k t) :
    (atRest M).Play s 0 k t := by
  induction p with
  | stay => exact .stay
  | act _ h ih => exact .act ih h
  | @tick _ k b _ ih =>
    have z : (atRest M).change b ((atRest M).tick b) = 0 := Timed.change_self (T := atRest M) b
    rw [z]
    exact ih

theorem rest_wait {M : Mech P} {s t : M.State} {k : Nat} (p : (atRest M).Play s 0 k t) :
    ∀ n, (atRest M).Play s n k t
  | 0 => p
  | n + 1 => by
    have q := Timed.Play.tick (rest_wait p n)
    rw [show (atRest M).tick t = t from rfl, Timed.change_self] at q
    exact q

theorem acts_rest {T : Timed P} {a b : T.State} {n k : Nat} (p : T.Play a n k b) :
    n = 0 → (atRest T.acts).Play a 0 k b := by
  induction p with
  | stay => exact fun _ => .stay
  | act _ h ih => exact fun z => Timed.Play.act (T := atRest T.acts) (ih z) h
  | tick => exact fun z => absurd z (Nat.succ_ne_zero _)

theorem rest_acts {T : Timed P} {a b : (atRest T.acts).State} {n k : Nat}
    (p : (atRest T.acts).Play a n k b) : T.Play a 0 k b := by
  have q := rest_play p
  clear p
  generalize z : 0 = m at q
  induction q with
  | stay => exact Timed.Play.stay
  | act _ h ih => exact Timed.Play.act (T := T) (ih z) h
  | tick => exact absurd z.symm (Nat.succ_ne_zero _)

/-- **Exactly when a part that moves by itself adds nothing.** A mechanism in time is like some box
in which nothing moves by itself if and only if two things hold in every state. The player can let a
tick pass without losing anything, and the player can do at once what the tick would do. Then the
box is what the player can do while the clock stands still. -/
theorem box_iff (T : Timed P) :
    (∃ M : Mech P, AlikeInTime T (atRest M)) ↔ ∀ s, T.Hold s ∧ T.Hurry s := by
  constructor
  · intro ⟨M, rel, h, l, _⟩ s
    obtain ⟨m, r⟩ := l s
    have twin : ∀ {a b : T.State} {m}, rel a m → rel b m → TwinsInTime T a b :=
      fun x y => ⟨_, h.trans h.symm, _, x, y⟩
    constructor
    · obtain ⟨s', p, r'⟩ := h.back r (rest_wait (M := M) .stay 1)
      exact ⟨s', p, twin r r'⟩
    · obtain ⟨m', q, r'⟩ := h.forth r (Timed.Play.beat s)
      obtain ⟨s', p, r''⟩ := h.back r (rest_play q)
      exact ⟨s', p, twin r' r''⟩
  · intro all
    -- every play in time is answered without time
    have quick : ∀ {a b : T.State} {n k}, T.Play a n k b →
        ∃ b', T.Play a 0 k b' ∧ TwinsInTime T b b' := by
      intro a b n k p
      induction p with
      | stay => exact ⟨a, .stay, .refl a⟩
      | act _ h ih =>
        obtain ⟨b', q, w⟩ := ih
        obtain ⟨c', q', w'⟩ := w.forth (.one h)
        exact ⟨c', q.trans q', w'⟩
      | @tick _ k b _ ih =>
        obtain ⟨b', q, w⟩ := ih
        obtain ⟨c, q', w'⟩ := (all b).2
        obtain ⟨c', q'', w''⟩ := w.forth q'
        exact ⟨c', q.trans q'', w'.trans w''⟩
    have slow : ∀ n (a : T.State), ∃ b, T.Play a n 0 b ∧ TwinsInTime T a b := by
      intro n
      induction n with
      | zero => exact fun a => ⟨a, .stay, .refl a⟩
      | succ n ih =>
        intro a
        obtain ⟨b, p, w⟩ := ih a
        obtain ⟨c, q, w'⟩ := (all b).1
        exact ⟨c, p.trans q, w.trans w'⟩
    refine ⟨T.acts, TwinsInTime T, ⟨fun w => w.look, ?_, ?_⟩,
      fun s => ⟨s, TwinsInTime.refl (T := T) s⟩,
      fun s => ⟨s, TwinsInTime.refl (T := T) s⟩⟩
    · intro s t n k s' w p
      obtain ⟨t', q, w'⟩ := w.forth p
      obtain ⟨t'', q', w''⟩ := quick q
      exact ⟨t'', rest_wait (acts_rest q' rfl) n, w'.trans w''⟩
    · intro s t n k t' w p
      obtain ⟨s', q, w'⟩ := slow n s
      obtain ⟨s'', q', w''⟩ := (w.symm.trans w').forth (rest_acts p)
      refine ⟨s'', ?_, w''.symm⟩
      have := q.trans q'
      rwa [Nat.add_zero, Nat.zero_add] at this

/-- **A deadline.** If from some state no play of `n` ticks keeps the look, then no box at rest is
like this mechanism. In a box the player can always wait. -/
theorem deadline_no_box (T : Timed P) (s : T.State) (n : Nat) (late : ∀ t, ¬ T.Play s n 0 t) :
    ¬ ∃ M : Mech P, AlikeInTime T (atRest M) := by
  intro h
  have all := (box_iff T).1 h
  have : ∀ n, ∃ t, T.Play s n 0 t ∧ TwinsInTime T s t := by
    intro n
    induction n with
    | zero => exact ⟨s, .stay, .refl s⟩
    | succ n ih =>
      obtain ⟨b, p, w⟩ := ih
      obtain ⟨c, q, w'⟩ := (all b).1
      exact ⟨c, p.trans q, w.trans w'⟩
  obtain ⟨t, p, _⟩ := this n
  exact late t p

/-! ### At most one act for every tick -/

/-- The same mechanism for a player who is slow with his hands. He can act at most once between two
ticks. The state remembers whether he has acted. -/
def Timed.once (T : Timed P) : Timed P where
  State := T.State × Bool
  act := fun a b => T.act a.1 b.1 ∧ a.2 = false ∧ b.2 = true
  tick := fun a => (T.tick a.1, false)
  look := fun a => T.look a.1

/-- **Slow hands only matter when something else moves.** For a box at rest the rule of at most one
act for every tick changes nothing that can be done. It only takes longer. -/
theorem once_at_rest (M : Mech P) : Alike (atRest M).once.free M := by
  refine ⟨fun a m => m = a.1, Match.of_steps ?_ ?_ ?_, fun s => ⟨_, rfl⟩,
    fun t => ⟨(t, false), rfl⟩⟩
  · intro s t r
    rw [r]; rfl
  · intro s t s' r h
    have r : t = s.1 := r
    subst r
    rcases h with h | h
    · obtain ⟨k, p, z | z⟩ := Mech.Play.one (M := M) h.1
      · exact ⟨k, _, p, rfl, fun _ => z.1, fun e => absurd z.2 e⟩
      · exact ⟨k, _, p, rfl, fun e => absurd e z.2, fun _ => z.1⟩
    · subst h
      exact ⟨0, _, .stay, rfl, fun _ => rfl, fun e => absurd rfl e⟩
  · intro s t t' r h
    have r : t = s.1 := r
    subst r
    have wait : (atRest M).once.free.Play s 0 (s.1, false) := .still .stay (.inr rfl) rfl
    have go : (atRest M).once.free.step (s.1, false) (t', true) := .inl ⟨h, rfl, rfl⟩
    by_cases e : M.look t' = M.look s.1
    · exact ⟨0, (t', true), .still wait go e, rfl, fun _ => rfl, fun x => absurd e x⟩
    · exact ⟨1, (t', true), .turn wait go e, rfl, fun x => absurd x e, fun _ => rfl⟩

/-- Mechanisms that are alike in time have the same solutions. -/
theorem AlikeInTime.free {T U : Timed P} : AlikeInTime T U → Alike T.free U.free
  | ⟨rel, h, l, r⟩ => by
    refine ⟨rel, ⟨fun x => h.look x, ?_, ?_⟩, l, r⟩
    · intro s t k s' x p
      obtain ⟨n, p⟩ := (solutions_same T s s' k).2 p
      obtain ⟨t', q, y⟩ := h.forth x p
      exact ⟨t', (solutions_same U t t' k).1 ⟨n, q⟩, y⟩
    · intro s t k t' x p
      obtain ⟨n, p⟩ := (solutions_same U t t' k).2 p
      obtain ⟨s', q, y⟩ := h.back x p
      exact ⟨s', (solutions_same T s s' k).1 ⟨n, q⟩, y⟩

end SelfMovers

namespace SelfMovers
open Motion

variable {P Q I H : Type}

/-! ### One clock is enough -/

/-- One pull of a turning shaft. It brings the plate `plate` to the place `to`. If there is a hook,
then the pull takes hold only while one other plate is in the given place. -/
structure Pull (I : Type) where
  plate : I
  to : Bool
  hook : Option (I × Bool)

/-- Does the pull take hold? -/
def Pull.holds (p : Pull I) (x : I → Bool) : Prop := ∀ j b, p.hook = some (j, b) → x j = b

open Classical in
noncomputable def Pull.run (p : Pull I) (x : I → Bool) : I → Bool :=
  fun i => if i = p.plate ∧ p.holds x then p.to else x i

/-- One turn of the shaft. Its pulls come one after another, always in the same order. -/
noncomputable def turn : List (Pull I) → (I → Bool) → I → Bool
  | [], x => x
  | p :: l, x => turn l (p.run x)

theorem turn_append : ∀ (l m : List (Pull I)) (x : I → Bool),
    turn (l ++ m) x = turn m (turn l x)
  | [], _, _ => rfl
  | p :: l, m, x => turn_append l m (p.run x)

theorem turn_keep : ∀ (l : List (Pull I)) (x : I → Bool) (i : I), (∀ p ∈ l, p.plate ≠ i) →
    turn l x i = x i
  | [], _, _, _ => rfl
  | p :: l, x, i, h => by
    rw [turn, turn_keep l _ i fun q m => h q (List.mem_cons_of_mem _ m), Pull.run,
      if_neg fun e => h p (List.mem_cons_self _ _) e.1.symm]

/-- The plates of the box, one test plate, and a note plate for every plate of the box. -/
abbrev More (I : Type) := I ⊕ Option I

/-- The test plate is set, and it is taken back if some plate of the box is not as in `w`. -/
def test (w : I → Bool) (is : List I) : List (Pull (More I)) :=
  is.map fun i => ⟨.inr none, false, some (.inl i, !w i)⟩

/-- If the test plate is set, then the notes take the values `v`. -/
def note (v : I → Bool) (is : List I) : List (Pull (More I)) :=
  is.map fun i => ⟨.inr (some i), v i, some (.inr none, true)⟩

/-- All arrangements are tried one after another. -/
def record (f : (I → Bool) → I → Bool) (is : List I) : List (I → Bool) → List (Pull (More I))
  | [] => []
  | w :: ws => (⟨.inr none, true, none⟩ :: test w is) ++ (note (f w) is ++ record f is ws)

/-- The plates of the box follow the notes. -/
def copy : List I → List (Pull (More I))
  | [] => []
  | i :: is => ⟨.inl i, true, some (.inr (some i), true)⟩ ::
      ⟨.inl i, false, some (.inr (some i), false)⟩ :: copy is

theorem test_value (w : I → Bool) : ∀ (is : List I) (x : More I → Bool),
    turn (test w is) x (.inr none) = true ↔
      x (.inr none) = true ∧ ∀ i ∈ is, x (.inl i) = w i
  | [], x => by simp [test, turn]
  | i :: is, x => by
    have keep : ∀ j, (Pull.run ⟨.inr none, false, some (.inl i, !w i)⟩ x) (.inl j) = x (.inl j) :=
      fun j => if_neg fun e => by cases e.1
    have ih := test_value w is (Pull.run ⟨.inr none, false, some (.inl i, !w i)⟩ x)
    simp only [keep] at ih
    rw [show test w (i :: is) = ⟨.inr none, false, some (.inl i, !w i)⟩ :: test w is from rfl, turn,
      ih]
    by_cases e : x (.inl i) = w i
    · have : (Pull.run ⟨.inr none, false, some (.inl i, !w i)⟩ x) (.inr none) = x (.inr none) :=
        if_neg fun h => by
          have := h.2 (.inl i) (!w i) rfl
          rw [e] at this
          cases hw : w i <;> simp [hw] at this
      rw [this]
      simp [e]
    · have : (Pull.run ⟨.inr none, false, some (.inl i, !w i)⟩ x) (.inr none) = false :=
        if_pos ⟨rfl, fun j b h => by
          cases h
          cases hw : w i <;> cases hx : x (.inl i) <;> simp_all⟩
      rw [this]
      simp [e]

theorem note_value (v : I → Bool) (i : I) : ∀ (is : List I) (x : More I → Bool),
    (x (.inr none) = true → i ∈ is → turn (note v is) x (.inr (some i)) = v i) ∧
    (x (.inr none) = false ∨ i ∉ is → turn (note v is) x (.inr (some i)) = x (.inr (some i)))
  | [], x => ⟨fun _ m => absurd m (List.not_mem_nil _), fun _ => rfl⟩
  | j :: is, x => by
    have keep : (Pull.run ⟨.inr (some j), v j, some (.inr none, true)⟩ x) (.inr none) =
        x (.inr none) := if_neg fun e => by cases e.1
    obtain ⟨ih, ih'⟩ := note_value v i is (Pull.run ⟨.inr (some j), v j, some (.inr none, true)⟩ x)
    rw [keep] at ih ih'
    rw [show note v (j :: is) = ⟨.inr (some j), v j, some (.inr none, true)⟩ :: note v is from rfl,
      turn]
    constructor
    · intro t m
      by_cases m' : i ∈ is
      · exact ih t m'
      · rcases List.mem_cons.1 m with e | m
        · subst e
          rw [ih' (.inr m')]
          exact if_pos ⟨rfl, fun a b h => by cases h; exact t⟩
        · exact absurd m m'
    · intro h
      rw [ih' (h.imp id fun m m' => m (List.mem_cons_of_mem _ m'))]
      refine if_neg fun e => ?_
      rcases h with h | h
      · have := e.2 (.inr none) true rfl
        rw [h] at this
        cases this
      · have := e.1
        simp only [Sum.inr.injEq, Option.some.injEq] at this
        exact h (this ▸ List.mem_cons_self _ _)

theorem record_keep (f : (I → Bool) → I → Bool) (is : List I) (i : I) :
    ∀ (ws : List (I → Bool)) (x : More I → Bool),
      turn (record f is ws) x (.inl i) = x (.inl i) := by
  intro ws x
  refine turn_keep _ _ _ ?_
  induction ws with
  | nil => intro p m; cases m
  | cons w ws ih =>
    intro p m e
    simp only [record, test, note, List.mem_append, List.mem_cons, List.mem_map] at m
    rcases m with (m | ⟨_, _, m⟩) | ⟨_, _, m⟩ | m
    · rw [m] at e; cases e
    · rw [← m] at e; cases e
    · rw [← m] at e; cases e
    · exact ih p m e

theorem record_value (f : (I → Bool) → I → Bool) (is : List I) (every : ∀ i, i ∈ is) (i : I) :
    ∀ (ws : List (I → Bool)) (x : More I → Bool),
    ((fun j => x (.inl j)) ∈ ws →
      turn (record f is ws) x (.inr (some i)) = f (fun j => x (.inl j)) i) ∧
    ((fun j => x (.inl j)) ∉ ws →
      turn (record f is ws) x (.inr (some i)) = x (.inr (some i)))
  | [], x => ⟨fun m => absurd m (List.not_mem_nil _), fun _ => rfl⟩
  | w :: ws, x => by
    have one := record_keep f is (ws := [w])
    have split : turn (record f is (w :: ws)) x =
        turn (record f is ws) (turn (record f is [w]) x) := by
      rw [← turn_append]
      simp only [record, List.append_assoc, List.append_nil]
    -- the value after the first arrangement has been tried
    have val : ((fun j => x (.inl j)) = w →
          turn (record f is [w]) x (.inr (some i)) = f w i) ∧
        ((fun j => x (.inl j)) ≠ w →
          turn (record f is [w]) x (.inr (some i)) = x (.inr (some i))) := by
      have e : record f is [w] = (⟨.inr none, true, none⟩ :: test w is) ++ note (f w) is := by
        simp only [record, List.append_nil]
      rw [e, turn_append]
      generalize hy : turn (⟨.inr none, true, none⟩ :: test w is) x = y
      have low : y (.inr (some i)) = x (.inr (some i)) := by
        rw [← hy]
        refine turn_keep _ _ _ ?_
        intro p m e
        simp only [test, List.mem_cons, List.mem_map] at m
        rcases m with m | ⟨_, _, m⟩
        · rw [m] at e; cases e
        · rw [← m] at e; cases e
      have tst : y (.inr none) = true ↔ ∀ j ∈ is, x (.inl j) = w j := by
        rw [← hy, turn, test_value]
        have a : (Pull.run ⟨.inr none, true, none⟩ x) (.inr none) = true :=
          if_pos ⟨rfl, fun _ _ h => by cases h⟩
        have b : ∀ j, (Pull.run ⟨.inr none, true, none⟩ x) (.inl j) = x (.inl j) :=
          fun j => if_neg fun e => by cases e.1
        simp only [a, b, true_and]
      have n := note_value (f w) i is y
      constructor
      · intro same
        exact n.1 (tst.2 fun j _ => congrFun same j) (every i)
      · intro ne
        rw [n.2 (.inl ?_), low]
        cases hh : y (.inr none) with
        | false => rfl
        | true => exact absurd (funext fun j => tst.1 hh j (every j)) ne
    have same : (fun j => turn (record f is [w]) x (.inl j)) = fun j => x (.inl j) :=
      funext fun j => one j x
    obtain ⟨ih, ih'⟩ := record_value f is every i ws (turn (record f is [w]) x)
    rw [same] at ih ih'
    rw [split]
    by_cases m : (fun j => x (.inl j)) ∈ ws
    · exact ⟨fun _ => ih m, fun h => absurd (List.mem_cons_of_mem _ m) h⟩
    · rw [ih' m]
      constructor
      · intro h
        rcases List.mem_cons.1 h with e | h
        · rw [val.1 e, e]
        · exact absurd h m
      · intro h
        exact val.2 fun e => h (e ▸ List.mem_cons_self _ _)

theorem copy_value (i : I) : ∀ (is : List I) (x : More I → Bool),
    (i ∈ is → turn (copy is) x (.inl i) = x (.inr (some i))) ∧
    (i ∉ is → turn (copy is) x (.inl i) = x (.inl i))
  | [], x => ⟨fun m => absurd m (List.not_mem_nil _), fun _ => rfl⟩
  | j :: is, x => by
    let p : Pull (More I) := ⟨.inl j, true, some (.inr (some j), true)⟩
    let q : Pull (More I) := ⟨.inl j, false, some (.inr (some j), false)⟩
    have keep : ∀ k, (q.run (p.run x)) (.inr (some k)) = x (.inr (some k)) := fun k =>
      (if_neg fun e => by cases e.1).trans (if_neg fun e => by cases e.1)
    have own : (q.run (p.run x)) (.inl j) = x (.inr (some j)) := by
      have k : p.run x (.inr (some j)) = x (.inr (some j)) := if_neg fun e => by cases e.1
      cases v : x (.inr (some j)) with
      | true =>
        refine (if_neg fun e => ?_).trans (if_pos ⟨rfl, fun a b h => by cases h; exact v⟩)
        have := e.2 (.inr (some j)) false rfl
        rw [k, v] at this
        cases this
      | false => exact if_pos ⟨rfl, fun a b h => by cases h; exact k.trans v⟩
    have far : i ≠ j → (q.run (p.run x)) (.inl i) = x (.inl i) := fun ne =>
      (if_neg fun e => ne (Sum.inl.inj e.1)).trans (if_neg fun e => ne (Sum.inl.inj e.1))
    obtain ⟨ih, ih'⟩ := copy_value i is (q.run (p.run x))
    rw [show copy (j :: is) = p :: q :: copy is from rfl, turn, turn]
    constructor
    · intro m
      by_cases m' : i ∈ is
      · rw [ih m', keep]
      · rcases List.mem_cons.1 m with e | m
        · rw [ih' m', e, own]
        · exact absurd m m'
    · intro m
      rw [ih' fun h => m (List.mem_cons_of_mem _ h), far fun e => m (e ▸ List.mem_cons_self _ _)]

/-- All ways to arrange the plates of a list, the others being out. -/
def arrangements [DecidableEq I] : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i :: is => arrangements is ++ (arrangements is).map fun x j => if j = i then true else x j

theorem arrangements_mem [DecidableEq I] (x : I → Bool) : ∀ is : List I,
    (fun j => x j && decide (j ∈ is)) ∈ arrangements is
  | [] => by simp [arrangements]
  | i :: is => by
    have ih := arrangements_mem x is
    rw [arrangements, List.mem_append]
    by_cases h : (fun j => x j && decide (j ∈ i :: is)) = fun j => x j && decide (j ∈ is)
    · rw [h]; exact .inl ih
    · right
      rw [List.mem_map]
      refine ⟨_, ih, funext fun j => ?_⟩
      have xi : x i = true := by
        cases v : x i with
        | true => rfl
        | false =>
          refine absurd (funext fun j => ?_) h
          by_cases e : j = i
          · rw [e, v]; rfl
          · simp [e]
      by_cases e : j = i
      · rw [e, xi]; simp
      · simp [e]

/-- **Every change of finitely many plates is one turn of a shaft.** Let `f` be any rule that says
where all plates should go. There is one fixed list of pulls that does it, whatever the arrangement
is. Every pull moves one plate and has at most one hook. The hidden plates are one test plate and
one note plate for every plate of the box, and it does not matter how they stand before. -/
theorem every_turn [Listed I] (f : (I → Bool) → I → Bool) :
    ∃ l : List (Pull (More I)), ∀ x i, turn l x (.inl i) = f (fun j => x (.inl j)) i := by
  have : DecidableEq I := fun a b => Classical.propDecidable (a = b)
  let is : List I := Listed.all
  have every : ∀ i, i ∈ is := Listed.complete
  have all : ∀ x : I → Bool, x ∈ arrangements is := by
    intro x
    have h := arrangements_mem x is
    have e : (fun j => x j && decide (j ∈ is)) = x := funext fun j => by simp [every j]
    rwa [e] at h
  refine ⟨record f is (arrangements is) ++ copy is, fun x i => ?_⟩
  rw [turn_append, (copy_value i is _).1 (every i)]
  exact (record_value f is every i _ x).1 (all _)

/-- **A shaft needs hooks.** If no pull has a hook, then a turn leaves a plate as it is or brings it
always to the same place. So it cannot even push one plate in and out by turns. -/
theorem hook_needed : ∀ (l : List (Pull I)), (∀ p ∈ l, p.hook = none) → ∀ i,
    (∀ x, turn l x i = x i) ∨ ∃ b, ∀ x, turn l x i = b
  | [], _, _ => .inl fun _ => rfl
  | p :: l, h, i => by
    have free : ∀ x, p.holds x := fun x j b e => by
      rw [h p (List.mem_cons_self _ _)] at e
      cases e
    rcases hook_needed l (fun q m => h q (List.mem_cons_of_mem _ m)) i with k | ⟨b, k⟩
    · by_cases e : i = p.plate
      · exact .inr ⟨p.to, fun x => by rw [turn, k]; exact if_pos ⟨e, free x⟩⟩
      · exact .inl fun x => by rw [turn, k]; exact if_neg fun h => e h.1
    · exact .inr ⟨b, fun x => by rw [turn, k]⟩

/-- A box of plates with two places each. `ok` says which arrangements the solid parts allow, and
`step` is what the player can do. It may be a box with a latch or without one. -/
structure Plates (I Q : Type) where
  ok : (I → Bool) → Prop
  step : (I → Bool) → (I → Bool) → Prop
  look : (I → Bool) → Q

def Plates.mech (B : Plates I Q) : Mech Q :=
  ⟨{ x // B.ok x }, fun a b => B.step a.1 b.1, fun a => B.look a.1⟩

/-- The plates of the box without the hidden ones. -/
def front (x : I ⊕ H → Bool) : I → Bool := fun i => x (.inl i)

/-- An arrangement of the box together with one of the hidden plates. -/
def both (x : I → Bool) (y : H → Bool) : I ⊕ H → Bool
  | .inl i => x i
  | .inr j => y j

/-- The box with a shaft that turns by itself. At every tick the shaft makes one turn and pulls. The
player can do what he could do before. The hidden plates are loose, so he may also shake them into
any arrangement. -/
noncomputable def Plates.driven (B : Plates I Q) (l : List (Pull (I ⊕ H)))
    (keeps : ∀ x, B.ok (front x) → B.ok (front (turn l x))) (see : Q → P) : Timed P where
  State := { x : I ⊕ H → Bool // B.ok (front x) }
  act := fun a b => B.step (front a.1) (front b.1) ∨ front a.1 = front b.1
  tick := fun a => ⟨turn l a.1, keeps a.1 a.2⟩
  look := fun a => see (B.look (front a.1))

/-- The acts of a mechanism as a puzzle. -/
def Timed.puzzle (T : Timed P) : Puzzle T.State :=
  ⟨fun a b => T.act a b ∧ a ≠ b, fun _ h => h.2 rfl⟩

/-- **One clock is enough.** Take any mechanism in time and any box of plates that plays its acts
while the clock stands still. Add one shaft that turns by itself, one test plate, and one note plate
for every plate of the box. With the right hooks this is the whole mechanism in time. -/
theorem one_clock [Listed I] (T : Timed P) (B : Plates I T.State) (h : B.mech.Is T.puzzle) :
    ∃ (l : List (Pull (More I))) (keeps : ∀ x, B.ok (front x) → B.ok (front (turn l x))),
      AlikeInTime T (B.driven l keeps T.look) := by
  -- after the turn the box shows the next state
  let f : (I → Bool) → I → Bool := fun x => (h.shows (T.tick (B.look x))).choose.1
  have good : ∀ x, B.ok (f x) := fun x => (h.shows (T.tick (B.look x))).choose.2
  have next : ∀ x, B.look (f x) = T.tick (B.look x) := fun x =>
    (h.shows (T.tick (B.look x))).choose_spec
  obtain ⟨l, hl⟩ := every_turn f
  have hl : ∀ x, front (turn l x) = f (front x) := fun x => funext fun i => hl x i
  have keeps : ∀ x, B.ok (front x) → B.ok (front (turn l x)) := fun x _ => by
    rw [hl]; exact good _
  refine ⟨l, keeps, ?_⟩
  let U := B.driven l keeps T.look
  -- plays of the box with at most one change
  have lift : ∀ {a b : B.mech.State} {k}, B.mech.Play a k b → k ≤ 1 → ∀ u : U.State,
      front u.1 = a.1 → ∃ v : U.State, front v.1 = b.1 ∧
        U.Play u 0 (T.change (B.look a.1) (B.look b.1)) v := by
    intro a b k p
    induction p with
    | stay =>
      intro _ u e
      refine ⟨u, e, ?_⟩
      rw [T.change_self]
      exact .stay
    | @still k b c _ st same ih =>
      intro le u e
      obtain ⟨v, e', p⟩ := ih le u e
      have ok : B.ok (front (both c.1 fun j => v.1 (.inr j))) := c.2
      let w : U.State := ⟨_, ok⟩
      refine ⟨w, rfl, ?_⟩
      have q := Timed.Play.act p (c := w) (.inl (by rw [e']; exact st))
      have z : U.change v w = 0 := U.change_zero (by
        show T.look (B.look c.1) = T.look (B.look (front v.1))
        rw [e']; exact congrArg T.look same)
      rw [z] at q
      rw [show B.look c.1 = B.look b.1 from same]
      exact q
    | @turn k b c p' st _ ih =>
      intro le u e
      obtain ⟨v, e', p⟩ := ih (by omega) u e
      have ok : B.ok (front (both c.1 fun j => v.1 (.inr j))) := c.2
      let w : U.State := ⟨_, ok⟩
      refine ⟨w, rfl, ?_⟩
      have q := Timed.Play.act p (c := w) (.inl (by rw [e']; exact st))
      have old : B.look b.1 = B.look a.1 := p'.same (by omega)
      rw [old, T.change_self, Nat.zero_add] at q
      have z : U.change v w = T.change (B.look a.1) (B.look c.1) :=
        change_seen (by
          show T.look (B.look (front v.1)) = _
          rw [e']; exact congrArg T.look old) rfl
      rwa [z] at q
  refine ⟨fun s u => B.look (front u.1) = s, InStep.of_steps ?_ ?_ ?_ ?_ ?_, ?_, fun u => ⟨_, rfl⟩⟩
  · intro s u r
    exact congrArg T.look r
  · intro s u s' r a
    by_cases e : s' = s
    · refine ⟨u, ?_, r.trans e.symm⟩
      rw [e, T.change_self]
      exact .stay
    · have route : T.puzzle.Route (B.look (front u.1)) 1 s' := by
        rw [r]
        exact .move .stay ⟨a, fun x => e x.symm⟩
      obtain ⟨b, p, e'⟩ := (h.same ⟨front u.1, u.2⟩ 1 s').2 route
      obtain ⟨v, ev, q⟩ := lift p (Nat.le_refl _) u rfl
      have e' : B.look b.1 = s' := e'
      rw [show B.look (front u.1) = s from r, e'] at q
      exact ⟨v, q, by rw [ev]; exact e'⟩
  · intro s u r
    have e : B.look (front (U.tick u).1) = T.tick s := by
      show B.look (front (turn l u.1)) = _
      rw [hl, next, r]
    refine ⟨U.tick u, ?_, e⟩
    have q := Timed.Play.beat (T := U) u
    have z : U.change u (U.tick u) = T.change s (T.tick s) :=
      change_seen (congrArg T.look r) (congrArg T.look e)
    rwa [z] at q
  · intro s u v r a
    have z : U.change u v = T.change s (B.look (front v.1)) := change_seen (congrArg T.look r) rfl
    rw [z]
    by_cases e : B.look (front v.1) = B.look (front u.1)
    · refine ⟨s, ?_, e.trans r⟩
      rw [e, r, T.change_self]
      exact .stay
    · rcases a with a | a
      · have p : B.mech.Play ⟨front u.1, u.2⟩ 1 ⟨front v.1, v.2⟩ := .turn .stay a e
        have route := (h.same _ 1 _).1 ⟨_, p, rfl⟩
        have route : T.puzzle.Route (B.look (front u.1)) 1 (B.look (front v.1)) := route
        rw [r] at route
        cases route with
        | move p m =>
          cases p
          exact ⟨_, .one m.1, rfl⟩
      · exact absurd (congrArg B.look a.symm) e
  · intro s u r
    have e : B.look (front (U.tick u).1) = T.tick s := by
      show B.look (front (turn l u.1)) = _
      rw [hl, next, r]
    have z : U.change u (U.tick u) = T.change s (T.tick s) :=
      change_seen (congrArg T.look r) (congrArg T.look e)
    rw [z]
    exact ⟨_, .beat s, e⟩
  · intro s
    obtain ⟨b, e⟩ := h.shows s
    exact ⟨⟨both b.1 fun _ => false, b.2⟩, e⟩

end SelfMovers

namespace SelfMovers
open Motion

variable {P I : Type}

/-! ### A clock in place of the latch -/

/-- Take back what was done since the last tick, where every act can be taken back. -/
theorem acts_back {U : Timed P} (fair : U.acts.Fair) {a b : U.State} {n k : Nat}
    (p : U.Play a n k b) : n = 0 → U.Play b 0 k a := by
  induction p with
  | stay => exact fun _ => .stay
  | @act n k b c _ h ih =>
    intro z
    have q := (Timed.Play.one (T := U) (fair _ _ h)).trans (ih z)
    have e : U.change c b = U.change b c := by
      by_cases e : U.look c = U.look b
      · rw [U.change_zero e, U.change_zero e.symm]
      · rw [U.change_one e, U.change_one fun h => e h.symm]
    rw [e, Nat.add_comm (U.change b c)] at q
    exact q
  | tick => exact fun z => absurd z (Nat.succ_ne_zero _)

/-- **When the latch stays necessary.** A mechanism in time is like one whose acts can all be taken
back if and only if every act can be taken back before the next tick. So a one-way move that happens
at once needs the latch also where there is a clock. -/
theorem at_once_iff (T : Timed P) :
    (∃ U : Timed P, U.acts.Fair ∧ AlikeInTime T U) ↔
      ∀ a b, T.act a b → ∃ a', T.Play b 0 (T.change a b) a' ∧ TwinsInTime T a a' := by
  constructor
  · intro ⟨U, fair, rel, h, l, _⟩ a b act
    obtain ⟨u, r⟩ := l a
    obtain ⟨v, p, r'⟩ := h.forth r (.one act)
    obtain ⟨a', q, r''⟩ := h.back r' (acts_back fair p rfl)
    exact ⟨a', q, _, h.trans h.symm, u, r, r''⟩
  · intro all
    let U : Timed P := ⟨T.State, fun a b => T.act a b ∨ T.act b a, T.tick, T.look⟩
    have see : ∀ a b : T.State, U.change a b = T.change a b := fun _ _ => rfl
    refine ⟨U, fun a b h => h.symm, TwinsInTime T, InStep.of_steps (fun w => w.look) ?_ ?_ ?_ ?_,
      fun s => ⟨s, TwinsInTime.refl (T := T) s⟩, fun s => ⟨s, TwinsInTime.refl (T := T) s⟩⟩
    all_goals
      have incl : ∀ {a b : T.State} {n k}, T.Play a n k b → U.Play a n k b := by
        intro a b n k p
        induction p with
        | stay => exact Timed.Play.stay
        | act _ h ih => exact Timed.Play.act (T := U) ih (.inl h)
        | tick _ ih => exact Timed.Play.tick (T := U) ih
    · intro s t s' w a
      obtain ⟨t', p, w'⟩ := w.forth (.one a)
      exact ⟨t', incl p, w'⟩
    · intro s t w
      obtain ⟨t', p, w'⟩ := w.forth (.beat s)
      exact ⟨t', incl p, w'⟩
    · intro s t t' w a
      have w : TwinsInTime T s t := w
      rcases a with a | a
      · obtain ⟨s', p, w'⟩ := w.symm.forth (.one a)
        exact ⟨s', p, w'.symm⟩
      · obtain ⟨x, p, w'⟩ := all _ _ a
        obtain ⟨s', q, w''⟩ := w.symm.forth p
        have e : U.change t t' = T.change t' t := by
          rw [see]
          by_cases e : T.look t = T.look t'
          · rw [T.change_zero e, T.change_zero e.symm]
          · rw [T.change_one e, T.change_one fun h => e h.symm]
        rw [e]
        exact ⟨s', q, (w'.trans w'').symm⟩
    · intro s t w
      have w : TwinsInTime T s t := w
      obtain ⟨s', p, w'⟩ := w.symm.forth (Timed.Play.beat (T := T) t)
      exact ⟨s', p, w'.symm⟩

open Classical in
/-- A puzzle that is played with a clock. The player sets a pointer to the next position, or to
none. He can change the pointer as he likes. At the tick the move is made if the puzzle has it. -/
noncomputable def wound (Z : Puzzle P) : Timed P where
  State := P × Option P
  act := fun a b => a.1 = b.1
  tick := fun a => match a.2 with
    | some q => if Z.move a.1 q then (q, none) else a
    | none => a
  look := Prod.fst

theorem wound_go {Z : Puzzle P} {p q : P} (h : Z.move p q) :
    (wound Z).tick (p, some q) = (q, none) := if_pos h

theorem wound_tick (Z : Puzzle P) (a : P × Option P) :
    (wound Z).tick a = a ∨ ∃ q, Z.move a.1 q ∧ (wound Z).tick a = (q, none) := by
  obtain ⟨p, _ | q⟩ := a
  · exact .inl rfl
  · by_cases h : Z.move p q
    · exact .inr ⟨q, h, wound_go h⟩
    · exact .inl (if_neg h)

/-- All that can be done in `n` ticks. A solution with `k` moves fits into `n` ticks exactly if `k`
is at most `n`. -/
theorem wound_play (Z : Puzzle P) (s : (wound Z).State) (n k : Nat) (q : P) :
    (∃ t, (wound Z).Play s n k t ∧ (wound Z).look t = q) ↔
      k ≤ n ∧ Z.Route ((wound Z).look s) k q := by
  constructor
  · intro ⟨t, p, e⟩
    subst e
    induction p with
    | stay => exact ⟨Nat.le_refl _, .stay⟩
    | @act n k b c _ h ih =>
      have h : b.1 = c.1 := h
      have z : (wound Z).change b c = 0 := (wound Z).change_zero h.symm
      rw [z, show (wound Z).look c = (wound Z).look b from h.symm]
      exact ih
    | @tick n k b _ ih =>
      obtain ⟨le, r⟩ := ih
      rcases wound_tick Z b with e | ⟨q, m, e⟩
      · rw [e, Timed.change_self]
        exact ⟨Nat.le_succ_of_le le, r⟩
      · have ne : (wound Z).look (q, none) ≠ (wound Z).look b := fun x => by
          have x : q = b.1 := x
          rw [x] at m
          exact Z.changes _ m
        rw [e, (wound Z).change_one ne]
        exact ⟨Nat.succ_le_succ le, .move r m⟩
  · intro ⟨le, r⟩
    have exact : ∃ t, (wound Z).Play s k k t ∧ (wound Z).look t = q := by
      clear le
      induction r with
      | stay => exact ⟨s, .stay, rfl⟩
      | @move k q r _ m ih =>
        obtain ⟨t, p, e⟩ := ih
        have a : (wound Z).act t (q, some r) := e
        have z : (wound Z).change t (q, some r) = 0 := (wound Z).change_zero e.symm
        have p := p.act a
        rw [z] at p
        have p := p.tick
        have ne : (wound Z).look (r, none) ≠ (wound Z).look (q, some r) := fun x => by
          have x : r = q := x
          rw [x] at m
          exact Z.changes _ m
        rw [wound_go m, (wound Z).change_one ne] at p
        exact ⟨_, p, rfl⟩
    obtain ⟨t, p, e⟩ := exact
    obtain ⟨d, rfl⟩ := Nat.le.dest le
    clear le
    have rest : ∀ d, (wound Z).Play s (k + d) k (q, none) := by
      intro d
      induction d with
      | zero =>
        have a : (wound Z).act t (q, none) := e
        have z : (wound Z).change t (q, none) = 0 := (wound Z).change_zero e.symm
        have p := p.act a
        rw [z] at p
        exact p
      | succ d ih =>
        have p := ih.tick
        rw [show (wound Z).tick (q, none) = (q, none) from rfl, Timed.change_self] at p
        exact p
    exact ⟨_, rest d, rfl⟩

/-- **A clock does the work of the latch.** Every puzzle, also one with one-way moves, is played by
a mechanism in which the player can take back all that he does. Only the tick of the clock can't be
taken back. Every position can be held as long as the player likes, so he is never in a hurry. The
number of moves is the same, and every move needs one tick. -/
theorem clock_for_latch (Z : Puzzle P) :
    (wound Z).acts.Fair ∧ (wound Z).free.Is Z ∧
      ∀ s n, ∃ t, (wound Z).Play s n 0 t ∧ (wound Z).look t = (wound Z).look s := by
  refine ⟨fun a b h => Eq.symm h, ⟨fun p => ⟨(p, none), rfl⟩, fun s k q => ?_⟩, fun s n => ?_⟩
  · constructor
    · intro ⟨t, p, e⟩
      obtain ⟨n, p⟩ := (solutions_same _ _ _ _).2 p
      exact ((wound_play Z s n k q).1 ⟨t, p, e⟩).2
    · intro r
      obtain ⟨t, p, e⟩ := (wound_play Z s k k q).2 ⟨Nat.le_refl _, r⟩
      exact ⟨t, (solutions_same _ _ _ _).1 ⟨k, p⟩, e⟩
  · exact (wound_play Z s n 0 _).2 ⟨Nat.zero_le _, .stay⟩

/-- **Solids and one clock play every puzzle.** Take a box of plates without a latch that lets the
player set the pointer of a puzzle. Add one shaft that turns by itself. With the right hooks this is
the puzzle, with its one-way moves and with the same number of moves. -/
theorem solids_and_clock [Listed I] (Z : Puzzle P) (B : Plates I (P × Option P))
    (h : B.mech.Is (wound Z).puzzle) :
    ∃ (l : List (Pull (More I))) (keeps : ∀ x, B.ok (front x) → B.ok (front (turn l x))),
      (B.driven l keeps (Prod.fst : P × Option P → P)).free.Is Z := by
  obtain ⟨l, keeps, alike⟩ := one_clock (wound Z) B h
  exact ⟨l, keeps, Mech.is_iff.2 (alike.free.symm.trans (Mech.is_iff.1 (clock_for_latch Z).2.1))⟩

end SelfMovers

namespace SelfMovers
open Motion

variable {P V : Type}

/-! ### A slow player -/

/-- The state after `n` ticks in which the player does nothing. -/
def Timed.after (T : Timed P) : Nat → T.State → T.State
  | 0, s => s
  | n + 1, s => T.after n (T.tick s)

section slow

variable {T : Timed P} {s t u : T.State} {n m : Nat}

theorem after_add (T : Timed P) : ∀ (n m : Nat) (s : T.State),
    T.after (n + m) s = T.after m (T.after n s)
  | 0, m, s => by rw [Nat.zero_add]; rfl
  | n + 1, m, s => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    exact after_add T n m (T.tick s)

theorem after_succ (T : Timed P) (n : Nat) (s : T.State) :
    T.after (n + 1) s = T.tick (T.after n s) := after_add T n 1 s

/-- A goal can be reached by a player who is as quick as he likes. -/
def Timed.Quick (T : Timed P) (G : T.State → Prop) (s : T.State) : Prop :=
  ∃ n k t, T.Play s n k t ∧ G t

/-- A goal can be reached by a player who needs time to think. Before every act he may need any
number `N` of ticks, and he can't say beforehand how many. After that he may still wait for the
right tick. The goal is reached when it shows up, be it by an act or by itself. -/
inductive Timed.Calm (T : Timed P) (G : T.State → Prop) : T.State → Prop
  | seen {s} (n : Nat) : G (T.after n s) → T.Calm G s
  | act {s} (time : Nat → Nat) (next : Nat → T.State) : (∀ N, N ≤ time N) →
      (∀ N, T.act (T.after (time N) s) (next N)) → (∀ N, T.Calm G (next N)) → T.Calm G s

/-- However long the player waits, the act that leads to `t` will be possible again. -/
def Timed.Again (T : Timed P) (s t : T.State) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ T.act (T.after n s) t

/-- A row of acts that all come again. This is a play in an ordinary box, in which nothing moves by
itself and in which `Again` is the step. -/
inductive Timed.Path (T : Timed P) : T.State → T.State → Prop
  | stop (s) : T.Path s s
  | go {s t u} : T.Again s t → T.Path t u → T.Path s u

theorem Timed.Path.trans (p : T.Path s t) (q : T.Path t u) : T.Path s u := by
  induction p with
  | stop => exact q
  | go a _ ih => exact .go a (ih q)

/-- Waiting first loses nothing of what comes again. -/
theorem again_later (T : Timed P) (m : Nat) (s t : T.State) :
    T.Again (T.after m s) t ↔ T.Again s t := by
  constructor
  · intro h N
    obtain ⟨n, le, a⟩ := h N
    exact ⟨m + n, by omega, by rw [after_add]; exact a⟩
  · intro h N
    obtain ⟨n, le, a⟩ := h (m + N)
    obtain ⟨d, rfl⟩ := Nat.le.dest le
    refine ⟨N + d, by omega, ?_⟩
    rw [← after_add, ← Nat.add_assoc]
    exact a

/-- In a finite mechanism the clock runs around after a while. -/
theorem runs_around (T : Timed P) [Listed T.State] (s : T.State) : ∃ i p, 0 < p ∧
    i + p ≤ size T.State ∧ ∀ n, i ≤ n → ∀ m, T.after (n + m * p) s = T.after n s := by
  obtain ⟨i, j, lt, le, e⟩ := two_share (Listed.all : List T.State) (fun n => T.after n s)
    fun _ _ => Listed.complete _
  obtain ⟨p, rfl⟩ := Nat.le.dest (Nat.le_of_lt lt)
  have once : ∀ n, i ≤ n → T.after (n + p) s = T.after n s := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.le.dest hn
    rw [show i + d + p = (i + p) + d by omega, after_add T (i + p) d, after_add T i d]
    exact congrArg _ e.symm
  refine ⟨i, p, by omega, le, fun n hn m => ?_⟩
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, once _ (by omega), ih]

/-- **Every deadline is short.** In a mechanism with `size` states, what the player can still do
after that many ticks he can do again and again, for ever. -/
theorem late_is_forever (T : Timed P) [Listed T.State] {s t : T.State} {n : Nat}
    (late : size T.State ≤ n) (a : T.act (T.after n s) t) : T.Again s t := by
  obtain ⟨i, p, pos, le, h⟩ := runs_around T s
  intro N
  refine ⟨n + N * p, ?_, ?_⟩
  · have := Nat.mul_le_mul_left N (show 1 ≤ p from pos)
    omega
  · rw [h n (by omega)]
    exact a

/-- **A slow player plays an ordinary box.** In a finite mechanism a player who needs time to think
reaches a goal exactly if a row of acts that all come again leads to a state from which the goal
shows up by itself. -/
theorem calm_iff (T : Timed P) [Listed T.State] (G : T.State → Prop) (s : T.State) :
    T.Calm G s ↔ ∃ u n, T.Path s u ∧ G (T.after n u) := by
  constructor
  · intro h
    induction h with
    | @seen s n g => exact ⟨s, n, .stop s, g⟩
    | @act s time next le a _ ih =>
      obtain ⟨u, n, p, g⟩ := ih (size T.State)
      exact ⟨u, n, .go (late_is_forever T (le _) (a _)) p, g⟩
  · intro ⟨u, n, p, g⟩
    induction p with
    | stop s => exact .seen n g
    | @go s t u a _ ih =>
      exact .act (fun N => (a N).choose) (fun _ => t) (fun N => (a N).choose_spec.1)
        (fun N => (a N).choose_spec.2) fun _ => ih g

/-- A path that starts after some ticks can also be played without these ticks. -/
theorem path_later (p : T.Path t u) : ∀ m s, t = T.after m s →
    ∃ v n, T.Path s v ∧ T.after n v = u := by
  cases p with
  | stop => exact fun m s e => ⟨s, m, .stop s, e.symm⟩
  | @go _ w _ a p =>
    intro m s e
    subst e
    exact ⟨u, 0, .go ((again_later T m s w).1 a) p, rfl⟩

/-- **When a puzzle needs no quickness.** In a finite mechanism a slow player reaches every goal
that a quick one can reach if and only if this holds for single acts. The result of every act that
is possible now can also be had by a player who thinks first. -/
theorem no_hurry_iff (T : Timed P) [Listed T.State] :
    (∀ G s, T.Quick G s → T.Calm G s) ↔ ∀ s t, T.act s t → T.Calm (fun u => u = t) s := by
  constructor
  · intro h s t a
    exact h _ s ⟨0, _, t, .one a, rfl⟩
  · intro h G s ⟨n, k, t, p, g⟩
    have all : ∃ u m, T.Path s u ∧ T.after m u = t := by
      clear g
      induction p with
      | stay => exact ⟨s, 0, .stop s, rfl⟩
      | @act _ _ b c _ a ih =>
        obtain ⟨u, m, p, e⟩ := ih
        obtain ⟨v, i, q, e'⟩ := (calm_iff T _ _).1 (h b c a)
        obtain ⟨w, j, q', e''⟩ := path_later q m u e.symm
        refine ⟨w, j + i, p.trans q', ?_⟩
        rw [after_add, e'']
        exact e'
      | tick _ ih =>
        obtain ⟨u, m, p, e⟩ := ih
        exact ⟨u, m + 1, p, by rw [after_succ, e]⟩
    obtain ⟨u, m, p, e⟩ := all
    exact (calm_iff T G s).2 ⟨u, m, p, by rw [e]; exact g⟩

/-- **A clock that only runs around hurries nobody.** If no two states have the same next tick, as
for a pendulum or a wheel without friction, then every act that is possible now comes again. -/
theorem around_no_hurry (T : Timed P) [Listed T.State]
    (apart : ∀ a b, T.tick a = T.tick b → a = b) : ∀ G s, T.Quick G s → T.Calm G s := by
  have apart' : ∀ n a b, T.after n a = T.after n b → a = b := by
    intro n
    induction n with
    | zero => exact fun _ _ e => e
    | succ n ih => exact fun a b e => apart _ _ (ih _ _ e)
  refine (no_hurry_iff T).2 fun s t a => ?_
  obtain ⟨i, p, pos, _, h⟩ := runs_around T s
  have back : ∀ m, T.after (m * p) s = s := by
    intro m
    apply apart' i
    rw [← after_add, ← h i (Nat.le_refl _) m, Nat.add_comm]
  have again : T.Again s t := fun N => ⟨N * p, by
    have := Nat.mul_le_mul_left N (show 1 ≤ p from pos)
    omega, by rw [back]; exact a⟩
  exact (calm_iff T _ s).2 ⟨t, 0, .go again (.stop t), rfl⟩

end slow

end SelfMovers

namespace SelfMovers
open Motion

variable {V : Type}

/-! ### Momentum -/

/-- A track. Its places are joined by links, and every place has a height in whole units. -/
structure Track (V : Type) where
  link : V → V → Prop
  both : ∀ {x y}, link x y → link y x
  height : V → Nat

/-- There is a way from `x` to `y` that never goes higher than `c`. -/
inductive Track.Under (K : Track V) (c : Nat) (x : V) : V → Prop
  | here : K.Under c x x
  | on {y z} : K.Under c x y → K.link y z → K.height z ≤ c → K.Under c x z

/-- What a ball can do that starts at `x` with the energy `e`. Height and speed together make up the
energy. Without friction it stays the same while the ball rolls, and the ball reaches a place
exactly when it has enough energy for its height. A push adds `F` units. The number counts the
pushes. At a junction and at a turning point the ball may take any way, so this is what it can get
to and not where it must go. -/
inductive Track.Roll (K : Track V) (F : Nat) (x : V) (e : Nat) : Nat → V → Nat → Prop
  | start : K.Roll F x e 0 x e
  | roll {r y z a} : K.Roll F x e r y a → K.link y z → K.height z ≤ a → K.Roll F x e r z a
  | push {r y a} : K.Roll F x e r y a → K.Roll F x e (r + 1) y (a + F)

section track

variable {K : Track V} {x y z : V} {c d : Nat}

theorem Track.Under.trans (p : K.Under c x y) (q : K.Under c y z) : K.Under c x z := by
  induction q with
  | here => exact p
  | on _ l h ih => exact .on ih l h

theorem Track.Under.up (le : c ≤ d) (p : K.Under c x y) : K.Under d x y := by
  induction p with
  | here => exact .here
  | on _ l h ih => exact .on ih l (Nat.le_trans h le)

theorem Track.Under.back (h : K.height x ≤ c) (p : K.Under c x y) : K.Under c y x := by
  have : K.height y ≤ c ∧ K.Under c y x := by
    induction p with
    | here => exact ⟨h, .here⟩
    | on _ l h' ih => exact ⟨h', (Track.Under.on .here (K.both l) ih.1).trans ih.2⟩
  exact this.2

theorem Track.Under.low (h : K.height x ≤ c) (p : K.Under c x y) : K.height y ≤ c := by
  cases p with
  | here => exact h
  | on _ _ h => exact h

/-- **Momentum adds up effort.** With `r` pushes of size `F` the ball gets exactly to the places
that can be reached without going higher than its first energy plus `r` times `F`. It does not
matter when and where the pushes come. From rest the first energy is the height of the start. -/
theorem roll_iff (K : Track V) (F : Nat) (x y : V) (e r : Nat) :
    (∃ a, K.Roll F x e r y a) ↔ K.Under (e + r * F) x y := by
  constructor
  · intro ⟨a, p⟩
    have : a = e + r * F ∧ K.Under (e + r * F) x y := by
      induction p with
      | start => exact ⟨by omega, .here⟩
      | roll _ l h ih => exact ⟨ih.1, .on ih.2 l (by rw [← ih.1]; exact h)⟩
      | @push r y a _ ih =>
        have e : (r + 1) * F = r * F + F := Nat.succ_mul r F
        exact ⟨by omega, ih.2.up (by omega)⟩
    exact this.2
  · intro p
    have first : ∀ r, K.Roll F x e r x (e + r * F) := by
      intro r
      induction r with
      | zero => rw [Nat.zero_mul]; exact .start
      | succ r ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact .push ih
    refine ⟨e + r * F, ?_⟩
    induction p with
    | here => exact first r
    | on _ l h ih => exact .roll ih l h

/-- The places that a ball can get to from rest at `x` without a push. -/
def Track.Falls (K : Track V) (x y : V) : Prop := K.Under (K.height x) x y

/-- **Nested regions.** If two starts share one place that both can get to, then the higher start
gets to everything that the lower one gets to, and also to the lower start. So the regions of two
starts lie one in the other, or they have nothing in common. -/
theorem nested (K : Track V) (hx : K.Falls x z) (hy : K.Falls y z)
    (le : K.height x ≤ K.height y) : K.Falls y x ∧ ∀ w, K.Falls x w → K.Falls y w := by
  have h : K.Falls y x := hy.trans ((hx.back (Nat.le_refl _)).up le)
  exact ⟨h, fun w p => h.trans (p.up le)⟩

end track

open Classical in
/-- How many members of the list have the property. -/
noncomputable def count (p : V → Prop) : List V → Nat
  | [] => 0
  | v :: l => count p l + if p v then 1 else 0

theorem count_le {p q : V → Prop} (h : ∀ v, p v → q v) : ∀ l : List V, count p l ≤ count q l
  | [] => Nat.le_refl _
  | v :: l => by
    have := count_le h l
    unfold count
    by_cases a : p v
    · rw [if_pos a, if_pos (h v a)]; omega
    · rw [if_neg a]; omega

theorem count_lt {p q : V → Prop} (h : ∀ v, p v → q v) {w : V} (no : ¬ p w) (yes : q w) :
    ∀ l : List V, w ∈ l → count p l < count q l
  | [], m => absurd m (List.not_mem_nil _)
  | v :: l, m => by
    have le := count_le h l
    unfold count
    rcases List.mem_cons.1 m with e | m
    · subst e
      rw [if_neg no, if_pos yes]
      omega
    · have lt := count_lt h no yes l m
      by_cases a : p v
      · rw [if_pos a, if_pos (h v a)]; omega
      · rw [if_neg a]; omega

/-- **Which one-way filters gravity makes.** A relation between finitely many places says which
place can be reached from rest at which other place on some track if and only if three things hold.
Every place reaches itself. What is reached from a reached place is reached. And of two places that
reach a common third one, one reaches the other. -/
theorem filter_iff [Listed V] (R : V → V → Prop) :
    (∃ K : Track V, ∀ x y, K.Falls x y ↔ R x y) ↔
      (∀ x, R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
      ∀ x y z, R x z → R y z → R x y ∨ R y x := by
  constructor
  · intro ⟨K, h⟩
    refine ⟨fun x => (h x x).1 .here, fun x y z a b => ?_, fun x y z a b => ?_⟩
    · have a := (h x y).2 a
      have b := (h y z).2 b
      exact (h x z).1 (a.trans (b.up (a.low (Nat.le_refl _))))
    · have a := (h x z).2 a
      have b := (h y z).2 b
      rcases Nat.le_total (K.height x) (K.height y) with le | le
      · exact .inr ((h y x).1 (nested K a b le).1)
      · exact .inl ((h x y).1 (nested K b a le).1)
  · intro ⟨refl, trans, comp⟩
    let K : Track V := ⟨fun x y => R x y ∨ R y x, fun h => h.symm, fun x => count (R x) Listed.all⟩
    have mono : ∀ x y, R x y → K.height y ≤ K.height x := fun x y h =>
      count_le (fun z => trans x y z h) _
    -- of two comparable places the one that is not higher is reached
    have down : ∀ x y, R y x → K.height y ≤ K.height x → R x y := by
      intro x y h le
      refine Classical.byContradiction fun no => ?_
      have := count_lt (fun z => trans y x z h) no (refl y) Listed.all (Listed.complete y)
      exact absurd le (Nat.not_le.2 this)
    refine ⟨K, fun x y => ⟨fun p => ?_, fun h => .on .here (.inl h) (mono x y h)⟩⟩
    have q : K.Under (K.height x) x y := p
    clear p
    induction q with
    | here => exact refl x
    | @on y z _ l le ih =>
      rcases l with l | l
      · exact trans x y z ih l
      · rcases comp x z y ih l with h | h
        · exact h
        · exact down x z h le

/-! ### With and without a running start -/

/-- The ball comes to rest after every push, and it may rest only at certain places. Then every
push starts from nothing. -/
inductive Track.Stops (K : Track V) (F : Nat) (rest : V → Prop) (x : V) : Nat → V → Prop
  | start : K.Stops F rest x 0 x
  | push {r y z} : K.Stops F rest x r y → K.Under (K.height y + F) y z → rest z →
      K.Stops F rest x (r + 1) z

/-- **Without momentum effort does not add up.** Let all resting places of a region lie at height
`c` or lower, and let every way out of the region lead over a place higher than `c + F`. Then a
ball that comes to rest after every push never leaves the region, however often it is pushed. -/
theorem stops_inside (K : Track V) (F c : Nat) (rest A : V → Prop) (x : V) (inside : A x)
    (low : K.height x ≤ c) (floor : ∀ y, A y → rest y → K.height y ≤ c)
    (wall : ∀ y z, A y → K.link y z → ¬ A z → c + F < K.height z) {n : Nat} {y : V}
    (p : K.Stops F rest x n y) : A y := by
  have : A y ∧ K.height y ≤ c := by
    induction p with
    | start => exact ⟨inside, low⟩
    | @push _ y z _ u h ih =>
      have : A z := by
        clear h
        induction u with
        | here => exact ih.1
        | @on a b _ l le ih' =>
          refine Classical.byContradiction fun no => ?_
          have := wall a b ih' l no
          have := ih.2
          omega
      exact ⟨this, floor z this h⟩
  exact this.1

/-- Two cups with a hump between them. -/
inductive Spot
  | cup
  | hump
  | far

/-- The cups are at height 0, and the hump is at height `H`. -/
def cups (H : Nat) : Track Spot where
  link := fun x y => (x = .hump ∧ y ≠ .hump) ∨ (x ≠ .hump ∧ y = .hump)
  both := fun h => h.symm.imp And.symm And.symm
  height := fun x => match x with
    | .hump => H
    | _ => 0

theorem cups_under (H c : Nat) : (cups H).Under c .cup .far ↔ H ≤ c := by
  constructor
  · intro p
    have all : ∀ y, (cups H).Under c .cup y → y = .cup ∨ H ≤ c := by
      intro y p
      induction p with
      | here => exact .inl rfl
      | @on y z _ l h ih =>
        rcases ih with e | h'
        · rcases l with l | l
          · rw [e] at l; cases l.1
          · rw [l.2] at h; exact .inr h
        · exact .inr h'
    rcases all _ p with e | h
    · cases e
    · exact h
  · intro h
    exact .on (.on .here (.inr ⟨fun e => (by cases e), rfl⟩) h) (.inl ⟨rfl, fun e => (by cases e)⟩)
      (Nat.zero_le _)

/-- **A running start.** A ball lies in a cup, and a hump of height `H` keeps it from the other cup.
With momentum it gets across with `r` pushes of size `F` exactly if `H` is at most `r` times `F`. If
it comes to rest in a cup after every push, then it gets across only if one push is enough. -/
theorem running_start (H F : Nat) :
    (∀ r, (∃ a, (cups H).Roll F .cup 0 r .far a) ↔ H ≤ r * F) ∧
    ((∃ r, (cups H).Stops F (fun y => y ≠ .hump) .cup r .far) ↔ H ≤ F) := by
  refine ⟨fun r => by rw [roll_iff, Nat.zero_add, cups_under], ⟨?_, fun h => ⟨1, ?_⟩⟩⟩
  · intro ⟨r, p⟩
    refine Classical.byContradiction fun no => ?_
    have := stops_inside (cups H) F 0 (fun y => y ≠ .hump) (fun y => y = .cup) .cup rfl
      (Nat.le_refl _) (fun y e _ => by rw [e]; exact Nat.le_refl _) (fun y z e l _ => by
        rcases l with l | l
        · rw [e] at l; cases l.1
        · rw [l.2]; show 0 + F < H; omega) p
    cases this
  · refine .push .start ?_ fun e => by cases e
    exact ((cups_under H _).2 (by show H ≤ 0 + F; omega))

/-- **What the speed remembers.** Take any machine that is pushed again and again and gives a sign
exactly from the `H`-th push on. It has more than `H` states. So the ball and its hump do the work
of a part with `H + 1` places. -/
theorem counter_states {S : Type} [Listed S] (s : Nat → S) (push : S → S) (sign : S → Prop)
    (H : Nat) (next : ∀ r, s (r + 1) = push (s r)) (exact : ∀ r, sign (s r) ↔ H ≤ r) :
    H < size S := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨i, j, lt, le, e⟩ := two_share (Listed.all : List S) s fun _ _ => Listed.complete _
  have shift : ∀ d, s (i + d) = s (j + d) := by
    intro d
    induction d with
    | zero => exact e
    | succ d ih => rw [← Nat.add_assoc, next, ih, ← next]; rfl
  have le : j ≤ size S := le
  have h := (exact (j + (H - j))).2 (by omega)
  rw [← shift] at h
  have := (exact _).1 h
  omega

/-- The ball as a mechanism when pushes are free and nobody counts them. What is seen is the place
of the ball. -/
def Track.ball (K : Track V) (F : Nat) : Mech V where
  State := { a : V × Nat // K.height a.1 ≤ a.2 }
  step := fun a b => (K.link a.1.1 b.1.1 ∧ b.1.2 = a.1.2) ∨ (b.1.1 = a.1.1 ∧ b.1.2 = a.1.2 + F)
  look := fun a => a.1.1

/-- **Free pushes make all humps vanish.** If pushes cost nothing and nobody counts them, then the
ball plays like a walker on the flat track. Then momentum adds nothing, and every step can be taken
back. -/
theorem free_pushes (K : Track V) (F : Nat) (pos : 0 < F) :
    Alike (K.ball F) ⟨V, K.link, id⟩ := by
  refine ⟨fun a v => v = a.1.1, Match.of_steps (fun r => r) ?_ ?_, fun a => ⟨_, rfl⟩,
    fun v => ⟨⟨(v, K.height v), Nat.le_refl _⟩, rfl⟩⟩
  · intro a v b r h
    have r : v = a.1.1 := r
    subst r
    rcases h with h | h
    · obtain ⟨k, p, z | z⟩ := Mech.Play.one (M := ⟨V, K.link, id⟩) h.1
      · exact ⟨k, _, p, rfl, fun _ => z.1, fun e => absurd z.2 e⟩
      · exact ⟨k, _, p, rfl, fun e => absurd e z.2, fun _ => z.1⟩
    · exact ⟨0, _, .stay, h.1.symm, fun _ => rfl, fun e => absurd h.1 e⟩
  · intro a v w r h
    have r : v = a.1.1 := r
    subst r
    have more : ∀ n, ∃ b : (K.ball F).State, (K.ball F).Play a 0 b ∧ b.1.1 = a.1.1 ∧
        b.1.2 = a.1.2 + n * F := by
      intro n
      induction n with
      | zero => exact ⟨a, .stay, rfl, by omega⟩
      | succ n ih =>
        obtain ⟨b, p, e, e'⟩ := ih
        refine ⟨⟨(b.1.1, b.1.2 + F), Nat.le_trans b.2 (Nat.le_add_right _ _)⟩,
          .still p (.inr ⟨rfl, rfl⟩) rfl, e, ?_⟩
        show b.1.2 + F = a.1.2 + (n + 1) * F
        rw [Nat.succ_mul, e', Nat.add_assoc]
    obtain ⟨b, p, e, e'⟩ := more (K.height w)
    have high : K.height w ≤ b.1.2 := by
      have := Nat.mul_le_mul_left (K.height w) (show 1 ≤ F from pos)
      omega
    have go : (K.ball F).step b ⟨(w, b.1.2), high⟩ := .inl ⟨by rw [e]; exact h, rfl⟩
    by_cases same : w = a.1.1
    · exact ⟨0, _, .still p go (same.trans e.symm), rfl, fun _ => rfl, fun x => absurd same x⟩
    · exact ⟨1, _, .turn p go fun x => same (Eq.trans x e), rfl, fun x => absurd x same,
        fun _ => rfl⟩

/-! ### A ball that rolls by itself -/

/-- A ball on a straight track of places with heights `h`. It has the energy `E`, and nobody touches
it. At every tick it goes one place on in its direction. If that place is too high, then it turns
round. -/
def roller (h : Int → Nat) (E : Nat) : Timed Int where
  State := Int × Bool
  act := fun _ _ => False
  tick := fun a =>
    if a.2 then if h (a.1 + 1) ≤ E then (a.1 + 1, true) else (a.1, false)
    else if h (a.1 - 1) ≤ E then (a.1 - 1, false) else (a.1, true)
  look := Prod.fst

theorem roll_right (h : Int → Nat) (E : Nat) (x : Int) : ∀ n : Nat,
    (∀ i : Nat, i < n → h (x + i + 1) ≤ E) → (roller h E).after n (x, true) = (x + n, true) := by
  intro n
  induction n with
  | zero => intro _; rw [Int.ofNat_zero, Int.add_zero]; rfl
  | succ n ih =>
    intro low
    rw [after_succ, ih fun i hi => low i (by omega)]
    show (if h (x + n + 1) ≤ E then (x + n + 1, true) else (x + n, false)) = _
    rw [if_pos (low n (by omega)), Int.add_assoc]
    rfl

theorem roll_left (h : Int → Nat) (E : Nat) (x : Int) : ∀ n : Nat,
    (∀ i : Nat, i < n → h (x - i - 1) ≤ E) → (roller h E).after n (x, false) = (x - n, false) := by
  intro n
  induction n with
  | zero => intro _; rw [Int.ofNat_zero, Int.sub_zero]; rfl
  | succ n ih =>
    intro low
    rw [after_succ, ih fun i hi => low i (by omega)]
    show (if h (x - n - 1) ≤ E then (x - n - 1, false) else (x - n, true)) = _
    rw [if_pos (low n (by omega))]
    congr 1
    omega

/-- **A free ball sweeps its valley.** Let the places from `a` to `a + w` be low enough for the
energy of the ball, and let the next place on each side be too high. Then the ball visits exactly
these places. After `2 w + 2` ticks it is again where it was, with the same direction. So without
friction every chance comes again. -/
theorem sweep (h : Int → Nat) (E w : Nat) (a : Int) (low : ∀ i : Nat, i ≤ w → h (a + i) ≤ E)
    (left : E < h (a - 1)) (right : E < h (a + w + 1)) (i : Nat) (hi : i ≤ w) (d : Bool) :
    (roller h E).after (2 * w + 2) (a + i, d) = (a + i, d) ∧
    ∀ y, (∃ n, ((roller h E).after n (a + i, d)).1 = y) ↔ a ≤ y ∧ y ≤ a + w := by
  have low' : ∀ y : Int, a ≤ y → y ≤ a + w → h y ≤ E := by
    intro y l r
    obtain ⟨j, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y - a by omega)
    have e : y = a + (j : Nat) := by omega
    rw [e]
    exact low _ (by omega)
  have up : ∀ (x : Int) (n : Nat), a ≤ x → x + n ≤ a + w →
      (roller h E).after n (x, true) = (x + n, true) := fun x n l r =>
    roll_right h E x n fun i hi => low' _ (by omega) (by omega)
  have down : ∀ (x : Int) (n : Nat), x ≤ a + w → a ≤ x - n →
      (roller h E).after n (x, false) = (x - n, false) := fun x n l r =>
    roll_left h E x n fun i hi => low' _ (by omega) (by omega)
  have top : (roller h E).tick (a + w, true) = (a + w, false) :=
    if_neg (Nat.not_le.2 right)
  have bottom : (roller h E).tick (a, false) = (a, true) := if_neg (Nat.not_le.2 left)
  -- once around from the low end
  have circle : (roller h E).after (2 * w + 2) (a, true) = (a, true) := by
    rw [show 2 * w + 2 = ((w + 1) + w) + 1 by omega, after_succ, after_add, after_succ,
      up a w (by omega) (by omega), top, down _ w (by omega) (by omega),
      show a + (w : Int) - w = a by omega, bottom]
  have from_low : ∀ m s, (roller h E).after m (a, true) = s →
      (roller h E).after (2 * w + 2) s = s := by
    intro m s e
    rw [← e, ← after_add, Nat.add_comm, after_add, circle]
  have on_way : ∃ m, (roller h E).after m (a, true) = (a + i, d) := by
    cases d with
    | true => exact ⟨i, up a i (by omega) (by omega)⟩
    | false =>
      refine ⟨(w + 1) + (w - i), ?_⟩
      rw [after_add, after_succ, up a w (by omega) (by omega), top,
        down _ _ (by omega) (by omega)]
      congr 1
      omega
  obtain ⟨m, hm⟩ := on_way
  refine ⟨from_low m _ hm, fun y => ⟨?_, ?_⟩⟩
  · intro ⟨n, e⟩
    subst e
    have all : ∀ n, a ≤ ((roller h E).after n (a + i, d)).1 ∧
        ((roller h E).after n (a + i, d)).1 ≤ a + w := by
      intro n
      induction n with
      | zero => exact ⟨show a ≤ a + i by omega, show a + i ≤ a + w by omega⟩
      | succ n ih =>
        rw [after_succ]
        generalize (roller h E).after n (a + i, d) = s at ih
        obtain ⟨x, b⟩ := s
        have ih : a ≤ x ∧ x ≤ a + w := ih
        cases b with
        | true =>
          show a ≤ (if h (x + 1) ≤ E then (x + 1, true) else (x, false)).1 ∧
            (if h (x + 1) ≤ E then (x + 1, true) else (x, false)).1 ≤ a + w
          by_cases e : h (x + 1) ≤ E
          · rw [if_pos e]
            have : x ≠ a + w := fun q => by rw [q] at e; omega
            exact ⟨show a ≤ x + 1 by omega, show x + 1 ≤ a + w by omega⟩
          · rw [if_neg e]; exact ih
        | false =>
          show a ≤ (if h (x - 1) ≤ E then (x - 1, false) else (x, true)).1 ∧
            (if h (x - 1) ≤ E then (x - 1, false) else (x, true)).1 ≤ a + w
          by_cases e : h (x - 1) ≤ E
          · rw [if_pos e]
            have : x ≠ a := fun q => by rw [q] at e; omega
            exact ⟨show a ≤ x - 1 by omega, show x - 1 ≤ a + w by omega⟩
          · rw [if_neg e]; exact ih
    exact all n
  · intro ⟨l, r⟩
    -- first to the low end, then up to the place
    have home : ∃ n, (roller h E).after n (a + i, d) = (a, true) := by
      cases d with
      | false =>
        refine ⟨i + 1, ?_⟩
        rw [after_succ, down _ i (by omega) (by omega), show a + (i : Int) - i = a by omega, bottom]
      | true =>
        refine ⟨((w - i) + 1 + w) + 1, ?_⟩
        rw [after_succ, after_add, after_succ, up _ (w - i) (by omega) (by omega),
          show a + (i : Int) + ((w - i : Nat) : Int) = a + w by omega, top,
          down _ w (by omega) (by omega), show a + (w : Int) - w = a by omega, bottom]
    obtain ⟨n, e⟩ := home
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y - a by omega)
    refine ⟨n + j, ?_⟩
    rw [after_add, e, up a _ (by omega) (by omega)]
    show a + (j : Int) = y
    omega

/-! ### Friction makes a deadline -/

/-- Rolling with friction. Every step costs one unit of energy. The number counts the steps. -/
inductive Track.Slows (K : Track V) (x : V) (e : Nat) : Nat → V → Nat → Prop
  | start : K.Slows x e 0 x e
  | roll {n y z a} : K.Slows x e n y (a + 1) → K.link y z → K.height z ≤ a → K.Slows x e (n + 1) z a

/-- **With friction everything comes to rest.** A ball with the energy `e` is at a place that is no
higher than `e` minus the number of its steps. So it makes at most `e` steps. -/
theorem slows_down (K : Track V) {x y : V} {e n a : Nat} (start : K.height x ≤ e)
    (p : K.Slows x e n y a) : a + n = e ∧ K.height y + n ≤ e := by
  have : a + n = e ∧ K.height y ≤ a := by
    induction p with
    | start => exact ⟨rfl, start⟩
    | roll _ _ h ih => exact ⟨by omega, h⟩
  omega

/-- A ball in a cup with friction. A hump of height `H` is at the rim. Every tick costs `c` units of
energy, and a push adds `F`. The state is the energy, or `none` when the ball is out. The player
sees only whether the ball is out. -/
def rhythm (F c H : Nat) : Timed Bool where
  State := Option Nat
  act := fun a b => ∃ e, a = some e ∧ b = if H ≤ e + F then none else some (e + F)
  tick := Option.map (· - c)
  look := Option.isNone

theorem rhythm_wait (F c H : Nat) : ∀ n e,
    (rhythm F c H).after n (some e) = some (e - n * c)
  | 0, e => by rw [Nat.zero_mul]; rfl
  | n + 1, e => by
    show (rhythm F c H).after n (some (e - c)) = _
    rw [rhythm_wait F c H n, Nat.succ_mul, Nat.sub_sub, Nat.add_comm c]

/-- **Two quick knocks.** One push is too weak for the hump, and two together are strong enough. The
second push brings the ball out exactly if at most `(2 F - H) / c` ticks lie between them. -/
theorem two_knocks (F c H g : Nat) (weak : F < H) (strong : H ≤ 2 * F) :
    (rhythm F c H).act (some 0) (some F) ∧
    ((rhythm F c H).act ((rhythm F c H).after g (some F)) none ↔ g * c ≤ 2 * F - H) := by
  refine ⟨⟨0, rfl, by rw [if_neg (by omega), Nat.zero_add]⟩, ?_⟩
  rw [rhythm_wait]
  constructor
  · intro ⟨e, h, h'⟩
    cases h
    by_cases le : H ≤ F - g * c + F
    · omega
    · rw [if_neg le] at h'
      cases h'
  · intro le
    exact ⟨_, rfl, by rw [if_pos (by omega)]⟩

/-- **No box feels a rhythm.** Let the player make at most one push for every tick. Then the cup
with friction is not like any box in which nothing moves by itself. -/
theorem rhythm_no_box (F c H : Nat) (loss : 0 < c) (weak : F < H) :
    ¬ ∃ M : Mech Bool, AlikeInTime (rhythm F c H).once (atRest M) := by
  intro h
  let T := (rhythm F c H).once
  -- with this energy one push is just enough
  obtain ⟨s, p, w⟩ := ((box_iff _).1 h (some (H - F), false)).1
  have inside : ∀ {n k} {t : T.State}, T.Play (some (H - F), false) n k t → k = 0 →
      (n = 0 → t = (some (H - F), false)) ∧ (n = 1 → ∃ e b, t = (some e, b) ∧
        ((b = false ∧ e = H - F - c) ∨ b = true)) ∧ (n ≤ 1 → ∃ e, t.1 = some e) := by
    intro n k t p
    induction p with
    | stay => exact fun _ => ⟨fun _ => rfl, fun h => absurd h (by omega), fun _ => ⟨_, rfl⟩⟩
    | @act n k b d _ a ih =>
      intro z
      have zb : k = 0 := by omega
      have zc : T.change b d = 0 := by omega
      obtain ⟨i0, _, i⟩ := ih zb
      obtain ⟨⟨e, he, hd⟩, hb, hd'⟩ := a
      have same : T.look d = T.look b := by
        refine Classical.byContradiction fun ne => ?_
        rw [T.change_one ne] at zc
        cases zc
      have same : d.1.isNone = b.1.isNone := same
      by_cases le : H ≤ e + F
      · rw [if_pos le] at hd
        rw [he, hd] at same
        cases same
      · rw [if_neg le] at hd
        refine ⟨fun n0 => ?_, fun _ => ⟨e + F, true, Prod.ext hd hd', .inr rfl⟩, fun _ => ⟨_, hd⟩⟩
        have := i0 n0
        rw [this] at he
        cases he
        omega
    | @tick n k b _ ih =>
      intro z
      have zb : k = 0 := by omega
      obtain ⟨i0, _, _⟩ := ih zb
      refine ⟨fun h => absurd h (by omega), fun n1 => ?_, fun n1 => ?_⟩
      · rw [i0 (by omega)]
        exact ⟨H - F - c, false, rfl, .inl ⟨rfl, rfl⟩⟩
      · rw [i0 (by omega)]
        exact ⟨_, rfl⟩
  have go : T.act (some (H - F), false) (none, true) :=
    ⟨⟨_, rfl, by rw [if_pos (by omega)]⟩, rfl, rfl⟩
  have out : T.Play (some (H - F), false) 0 1 (none, true) := by
    have p := Timed.Play.one (T := T) go
    rwa [T.change_one (by intro e; cases e)] at p
  obtain ⟨t, q, _⟩ := w.forth out
  obtain ⟨e, b, hs, kind⟩ := (inside p rfl).2.1 rfl
  rw [hs] at q
  -- from there no push brings the ball out before the next tick
  have stuck : ∀ {n k} {t : T.State}, T.Play (some e, b) n k t → n = 0 →
      k = 0 ∧ (t = (some e, b) ∨ t.2 = true) := by
    intro n k t q
    induction q with
    | stay => exact fun _ => ⟨rfl, .inl rfl⟩
    | @act n k x y _ a ih =>
      intro n0
      obtain ⟨k0, h | h⟩ := ih n0
      · obtain ⟨⟨e', he, hy⟩, hb, hy'⟩ := a
        rw [h] at he hb
        cases he
        have hb : b = false := hb
        rcases kind with ⟨_, ee⟩ | bt
        · rw [if_neg (by omega)] at hy
          refine ⟨?_, .inr hy'⟩
          rw [k0, Nat.zero_add]
          refine T.change_zero ?_
          show y.1.isNone = x.1.isNone
          rw [hy, h]; rfl
        · rw [bt] at hb; cases hb
      · obtain ⟨_, hb, _⟩ := a
        rw [h] at hb; cases hb
    | tick => exact fun h => absurd h (Nat.succ_ne_zero _)
  exact absurd (stuck q rfl).1 (by decide)

end SelfMovers

#print axioms SelfMovers.solutions_same
#print axioms SelfMovers.box_iff
#print axioms SelfMovers.once_at_rest
#print axioms SelfMovers.every_turn
#print axioms SelfMovers.hook_needed
#print axioms SelfMovers.one_clock
#print axioms SelfMovers.at_once_iff
#print axioms SelfMovers.clock_for_latch
#print axioms SelfMovers.solids_and_clock
#print axioms SelfMovers.calm_iff
#print axioms SelfMovers.late_is_forever
#print axioms SelfMovers.no_hurry_iff
#print axioms SelfMovers.around_no_hurry
#print axioms SelfMovers.roll_iff
#print axioms SelfMovers.nested
#print axioms SelfMovers.filter_iff
#print axioms SelfMovers.stops_inside
#print axioms SelfMovers.running_start
#print axioms SelfMovers.counter_states
#print axioms SelfMovers.free_pushes
#print axioms SelfMovers.sweep
#print axioms SelfMovers.slows_down
#print axioms SelfMovers.two_knocks
#print axioms SelfMovers.rhythm_no_box
