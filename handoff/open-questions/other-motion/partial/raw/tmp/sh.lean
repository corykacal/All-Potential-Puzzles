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
Return springs and the number of hands.

Prepend `Motion.lean`.

A plate with a return spring jumps out as soon as nobody holds it, unless a solid part keeps it
in. The player has some number of hands. One hand holds one sprung plate. So the same box can be a
different puzzle for a player with more hands. This file tells exactly which puzzles arise.

The box (`Kit`). It has solid parts and `n` sprung plates with two places each. `slide` says how
the parts without a spring can go from one arrangement to the next, one part at a time and with
one hand. `fits` says which places of the sprung plates the solids allow. In a state every hand is
free or laid on a sprung plate. A hand can be laid on a plate, it can let go, it can move its
plate, and a free hand can slide another part. A spring is faster than a hand. So while a sprung
plate can jump out, nothing else happens. `Solid` says that every slide of the other parts can be
taken back. This is what solid parts alone do.

What is proved:

* `hands_and_springs`. A player with `h` hands, a box of solid parts with `n` sprung plates that
  the hands can touch, and no other latch. Which puzzles can be played?
  - Fewer springs than hands: exactly those in which every move can be reversed (`few_springs`).
  - One hand: exactly those in which no solution uses more than `n` one-way moves (`one_hand`).
  - Two hands or more, and at least as many springs as hands: all puzzles (`enough_springs`).
* `loads_is` and `loads_both`. One box with `n` sprung plates is any given puzzle for two to `n`
  hands. For more than `n` hands it is the same puzzle with every move made reversible.
* `hands_row`. Now one-way slides of the other parts are allowed, as with the latch of
  OneLatch.lean. Take one puzzle `Z h` for every number `h` of hands. One box with `n` sprung
  plates is all of them exactly when every move for `h` hands is also one for `h + 1` hands, and
  more than `n + 1` hands add nothing. So the least number of springs is the last `h` at which one
  more hand helps.
* `more_hands`, `spare_hands`, `enough_hands`. The three simple facts behind this.
* `stays_small`. With finitely many arrangements of the other parts the box stays a mechanism with
  finitely many states. So springs and hands add no new puzzle to the boxes with one latch.
* `settling`. Parts may move by themselves as soon as they can. If this always ends, has one
  outcome and is not seen, the mechanism plays like the one that has only the states at rest.

Why it works. A spring that is in stores a push. A single hand that pushes in one plate has no
second hand to catch it with a solid part. It stays in only if another spring jumps in return. So
the number of loaded springs (`Kit.load`) never grows with one hand, and a step that keeps it can
be taken back (`Kit.load_step`). Two hands can load one spring after the other. One hand pushes,
the other one slides the catch. Then one slide sets all `n` springs free at once. To take this
slide back they have to be held all at the same time, and one more hand is needed for the slide.

What was known. Hands are counted in assembly planning, where each hand holds a group of parts.
Snoeyink and Stolfi (1994, https://doi.org/10.1007/BF02574386) give convex parts that two hands
can't take apart. Bosboom, Demaine and others (2020, https://arxiv.org/abs/2006.01256) show that
doors which close behind a walker simulate every finite gadget. There is no count of hands there.
A search found no earlier theorem on hands and springs. That is not a proof that none exists.

What is not covered. The model speaks of arrangements and not of shapes. By PlatesOnRods.lean
every finite set of allowed places of plates is a closed box of solid blocks, but a loose rod in
that box may stand in the way of a spring until it is shaken aside. This is not modelled. The
force of a spring, friction and time are not modelled. One part does not push another one in. A
wedge that pushes a sprung plate in lets one hand load a spring, as in the buckle of a seat belt,
and then `one_hand` says nothing. If several springs can jump, the order is open, and a play may
use any order. In the boxes built here the order does not matter, since their solids only ask that
certain plates are in, and then one jump never stops another one. This remark is not in Lean.
Springs that no hand can reach are treated by `settling` and in SpringLatch.lean.
-/

namespace SpringHands
open Motion

variable {P : Type}

/-! ### Counting -/

/-- Set one of the plates and leave the others alone. -/
def put {n : Nat} (f : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j = i then b else f j

/-- How many are on. -/
def count : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f 0 = true then 1 else 0) + count n fun i => f i.succ

/-- The first `k` are on. -/
def upto (n k : Nat) : Fin n → Bool := fun i => decide (i.val < k)

/-- None is on. -/
def none_on (n : Nat) : Fin n → Bool := fun _ => false

section count

variable {n : Nat} {f g : Fin n → Bool} {i : Fin n}

theorem put_same (f : Fin n → Bool) (i : Fin n) (b : Bool) : put f i b i = b := if_pos rfl

theorem put_other (f : Fin n → Bool) {i j : Fin n} (b : Bool) (h : j ≠ i) : put f i b j = f j :=
  if_neg h

theorem put_put (f : Fin n → Bool) (i : Fin n) (b c : Bool) : put (put f i b) i c = put f i c := by
  funext j
  unfold put
  split <;> rfl

theorem put_self (f : Fin n → Bool) (i : Fin n) : put f i (f i) = f := by
  funext j
  unfold put
  split
  · next e => rw [e]
  · rfl

theorem put_back {b : Bool} (h : f i = b) (c : Bool) : put (put f i c) i b = f := by
  rw [put_put, ← h, put_self]

theorem count_le : ∀ (n : Nat) (f : Fin n → Bool), count n f ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, f => by
    have := count_le n fun i => f i.succ
    unfold count
    split <;> omega

theorem count_mono : ∀ (n : Nat) {f g : Fin n → Bool}, (∀ i, f i = true → g i = true) →
    count n f ≤ count n g
  | 0, _, _, _ => Nat.le_refl _
  | n + 1, f, g, h => by
    have := count_mono (f := fun i => f i.succ) (g := fun i => g i.succ) fun i => h i.succ
    unfold count
    by_cases hf : f 0 = true
    · rw [if_pos hf, if_pos (h 0 hf)]; omega
    · rw [if_neg hf]; omega

theorem count_on : ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n), f i = false →
    count n (put f i true) = count n f + 1
  | 0, _, i, _ => i.elim0
  | n + 1, f, i, h => by
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      have e : (fun k : Fin n => put f 0 true k.succ) = fun k => f k.succ :=
        funext fun k => put_other f true (Fin.succ_ne_zero k)
      unfold count
      rw [e, put_same, h]
      simp; omega
    · intro h
      have e : (fun k : Fin n => put f j.succ true k.succ) = put (fun k => f k.succ) j true := by
        funext k
        by_cases c : k = j
        · rw [c, put_same, put_same]
        · rw [put_other _ _ c, put_other _ _ fun e => c (Fin.succ_inj.1 e)]
      have := count_on n (fun k => f k.succ) j h
      unfold count
      rw [e, this, put_other f true (Fin.succ_ne_zero j).symm]
      omega

theorem count_off (h : f i = true) : count n f = count n (put f i false) + 1 := by
  have := count_on n (put f i false) i (put_same _ _ _)
  rwa [put_back h] at this

theorem count_none : ∀ n, count n (none_on n) = 0
  | 0 => rfl
  | n + 1 => by
    have := count_none n
    unfold count
    simp only [none_on] at this ⊢
    simpa using this

theorem count_zero (h : count n f = 0) (i : Fin n) : f i = false := by
  cases e : f i with
  | false => rfl
  | true => have := count_off e; omega

theorem eq_none (h : count n f = 0) : f = none_on n := funext fun i => count_zero h i

/-- One hand holds one thing. -/
theorem count_one (h : count n f ≤ 1) {i j : Fin n} (hi : f i = true) (hj : f j = true) :
    i = j := by
  apply Classical.byContradiction
  intro ne
  have a := count_off hi
  have b := count_off (f := put f i false) (i := j)
    (by rw [put_other _ _ fun e => ne e.symm]; exact hj)
  omega

theorem upto_zero (n : Nat) : upto n 0 = none_on n :=
  funext fun _ => decide_eq_false (Nat.not_lt_zero _)

theorem upto_on {k : Nat} {i : Fin n} : upto n k i = true ↔ i.val < k := decide_eq_true_iff _

theorem upto_succ {k : Nat} (h : k < n) : upto n (k + 1) = put (upto n k) ⟨k, h⟩ true := by
  funext j
  by_cases c : j = ⟨k, h⟩
  · rw [c, put_same]
    exact upto_on.2 (Nat.lt_succ_self k)
  · rw [put_other _ _ c]
    have : j.val ≠ k := fun e => c (Fin.ext e)
    unfold upto
    rw [decide_eq_decide]
    omega

theorem count_upto : ∀ {k : Nat}, k ≤ n → count n (upto n k) = k
  | 0, _ => by rw [upto_zero, count_none]
  | k + 1, h => by
    rw [upto_succ h, count_on, count_upto (Nat.le_of_succ_le h)]
    exact decide_eq_false (Nat.lt_irrefl k)

end count

/-! ### Boxes with sprung plates -/

/-- A box of solid parts with some sprung plates. `Base` are the arrangements of all parts without
a spring, and `slide` is one slide of one of these parts. A sprung plate has two places. Its spring
pulls it out, and the hand can push it in. `fits` says which arrangements the solids allow. -/
structure Kit (P : Type) where
  Base : Type
  slide : Base → Base → Prop
  springs : Nat
  fits : Base → (Fin springs → Bool) → Prop
  look : Base → (Fin springs → Bool) → P

namespace Kit

/-- Every slide can be taken back. So the box has no latch besides its springs. -/
def Solid (K : Kit P) : Prop := ∀ c d, K.slide c d → K.slide d c

/-- What is the case while a player with `h` hands plays. The places of the parts, and the sprung
plates on which a hand is laid. One hand is laid on one plate. -/
structure State (K : Kit P) (h : Nat) where
  base : K.Base
  pushed : Fin K.springs → Bool
  held : Fin K.springs → Bool
  ok : K.fits base pushed
  few : count K.springs held ≤ h

/-- The sprung plate `i` is in, and no solid part keeps it from jumping out. -/
def Free (K : Kit P) (c : K.Base) (f : Fin K.springs → Bool) (i : Fin K.springs) : Prop :=
  f i = true ∧ K.fits c (put f i false)

/-- Nothing jumps. Every sprung plate that could jump out is held. -/
def Calm (K : Kit P) {h : Nat} (a : K.State h) : Prop :=
  ∀ i, a.held i = false → ¬ K.Free a.base a.pushed i

/-- The steps. A spring is faster than a hand. So the player acts only when nothing jumps. -/
inductive Step (K : Kit P) (h : Nat) (a b : K.State h) : Prop
  /-- A sprung plate that nobody holds jumps out. -/
  | jump (i : Fin K.springs) : a.held i = false → a.pushed i = true →
      b.pushed = put a.pushed i false → b.base = a.base → b.held = a.held → Step K h a b
  /-- A free hand is laid on a sprung plate. -/
  | grip (i : Fin K.springs) : K.Calm a → a.held i = false → b.held = put a.held i true →
      b.base = a.base → b.pushed = a.pushed → Step K h a b
  /-- Some hands let go. -/
  | release : K.Calm a → (∀ i, b.held i = true → a.held i = true) →
      b.base = a.base → b.pushed = a.pushed → Step K h a b
  /-- The hand that is laid on a sprung plate pushes it in, or lets it come out. -/
  | push (i : Fin K.springs) : K.Calm a → a.held i = true →
      b.pushed = put a.pushed i (!a.pushed i) → b.base = a.base → b.held = a.held → Step K h a b
  /-- A free hand slides one of the other parts. -/
  | slide : K.Calm a → count K.springs a.held + 1 ≤ h → K.slide a.base b.base →
      b.pushed = a.pushed → b.held = a.held → Step K h a b

/-- The box in the hands of a player with `h` hands. -/
def mech (K : Kit P) (h : Nat) : Mech P :=
  ⟨K.State h, K.Step h, fun a => K.look a.base a.pushed⟩

end Kit

/-! ### How to see that a mechanism is a puzzle -/

/-- A play with one change has one step in which the look changes. -/
theorem turn_step {M : Mech P} {a b : M.State} {k : Nat} (p : M.Play a k b) :
    (k = 0 → M.look b = M.look a) ∧
    (k = 1 → ∃ c d, M.step c d ∧ M.look c = M.look a ∧ M.look d = M.look b ∧
      M.look d ≠ M.look c) := by
  induction p with
  | stay => exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  | still _ _ e ih =>
    refine ⟨fun z => e.trans (ih.1 z), fun z => ?_⟩
    obtain ⟨c, d, s, x, y, ne⟩ := ih.2 z
    exact ⟨c, d, s, x, y.trans e.symm, ne⟩
  | @turn k b c _ h e ih =>
    refine ⟨fun z => absurd z (Nat.succ_ne_zero _), fun z => ?_⟩
    exact ⟨b, c, h, ih.1 (Nat.succ.inj z), rfl, e⟩

/-- It is enough that every visible step is a move, and that every move can be made from every
state. -/
theorem is_of {M : Mech P} {Z : Puzzle P} (shows : ∀ p, ∃ s, M.look s = p)
    (one : ∀ a b, M.step a b → M.look b ≠ M.look a → Z.move (M.look a) (M.look b))
    (go : ∀ a q, Z.move (M.look a) q → ∃ b, M.Play a 1 b ∧ M.look b = q) : M.Is Z := by
  refine ⟨shows, fun s k q => ⟨?_, ?_⟩⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | turn _ h e ih => exact .move ih (one _ _ h e)
  · intro r
    induction r with
    | stay => exact ⟨s, .stay, rfl⟩
    | move _ m ih =>
      obtain ⟨t, p, rfl⟩ := ih
      obtain ⟨b, p', e⟩ := go t _ m
      exact ⟨b, p.trans p', e⟩

/-- A puzzle move is a visible step of every mechanism that is the puzzle. -/
theorem move_step {M : Mech P} {Z : Puzzle P} (is : M.Is Z) {a : M.State} {q : P}
    (m : Z.move (M.look a) q) : ∃ b k c d, M.Play a k b ∧ k = 1 ∧ M.look b = q ∧ M.step c d ∧
      M.look c = M.look a ∧ M.look d = q ∧ M.look d ≠ M.look c := by
  obtain ⟨b, p, e⟩ := (is.same a 1 q).2 (.move .stay m)
  obtain ⟨c, d, s, x, y, ne⟩ := (turn_step p).2 rfl
  exact ⟨b, 1, c, d, p, rfl, e, s, x, y.trans e, ne⟩

/-- And every visible step is a move of the puzzle. -/
theorem step_move {M : Mech P} {Z : Puzzle P} (is : M.Is Z) {a b : M.State} (s : M.step a b)
    (ne : M.look b ≠ M.look a) : Z.move (M.look a) (M.look b) := by
  have r := (is.same a 1 (M.look b)).1 ⟨b, .turn .stay s ne, rfl⟩
  cases r with
  | move r m =>
    cases r
    exact m

/-! ### More hands can do more -/

namespace Kit

variable {K : Kit P} {h h' : Nat}

/-- The same state with other hands. -/
def State.lift (a : K.State h) (le : count K.springs a.held ≤ h') : K.State h' :=
  ⟨a.base, a.pushed, a.held, a.ok, le⟩

theorem step_lift {a b : K.State h} (s : K.Step h a b) (ha : count K.springs a.held ≤ h')
    (hb : count K.springs b.held ≤ h')
    (more : count K.springs a.held + 1 ≤ h → count K.springs a.held + 1 ≤ h') :
    K.Step h' (a.lift ha) (b.lift hb) := by
  cases s with
  | jump i x y z u v => exact .jump i x y z u v
  | grip i x y z u v => exact .grip i x y z u v
  | release x y z u => exact .release x y z u
  | push i x y z u v => exact .push i x y z u v
  | slide x y z u v => exact .slide x (more y) z u v

/-- A player with `h'` hands can do all that a player with `h` hands does. -/
def Serves (K : Kit P) (h h' : Nat) : Prop := ∀ m, m ≤ K.springs → m ≤ h → m ≤ h'

theorem moves_serve (le : K.Serves h h') (le' : ∀ m, m ≤ K.springs → m + 1 ≤ h → m + 1 ≤ h')
    {Y Z : Puzzle P} (hY : (K.mech h).Is Y)
    (hZ : (K.mech h').Is Z) {p q : P} (m : Y.move p q) : Z.move p q := by
  obtain ⟨a, rfl⟩ := hY.shows p
  obtain ⟨_, _, c, d, _, _, _, s, x, y, ne⟩ := move_step hY m
  have few : ∀ a : K.State h, count K.springs a.held ≤ h' := fun a => le _ (count_le _ _) a.few
  have r := step_move hZ (step_lift s (few c) (few d) (le' _ (count_le _ _))) ne
  have x : K.look c.base c.pushed = (K.mech h).look a := x
  have y : K.look d.base d.pushed = q := y
  have r : Z.move (K.look c.base c.pushed) (K.look d.base d.pushed) := r
  rwa [x, y] at r

end Kit

/-- **More hands can do more.** What a player can do with a box stays possible with more hands. -/
theorem more_hands {K : Kit P} {h h' : Nat} (le : h ≤ h') {Y Z : Puzzle P}
    (hY : (K.mech h).Is Y) (hZ : (K.mech h').Is Z) {p q : P} (m : Y.move p q) : Z.move p q :=
  Kit.moves_serve (fun _ _ x => Nat.le_trans x le) (fun _ _ x => Nat.le_trans x le) hY hZ m

/-- **Spare hands do nothing.** One hand for every sprung plate and one more hand are enough. -/
theorem spare_hands {K : Kit P} {h h' : Nat} (le : K.springs + 1 ≤ h') {Y Z : Puzzle P}
    (hY : (K.mech h).Is Y) (hZ : (K.mech h').Is Z) {p q : P} (m : Y.move p q) : Z.move p q :=
  Kit.moves_serve (fun _ x _ => by omega) (fun _ x _ => by omega) hY hZ m

/-- **Enough hands can take everything back.** A player who can hold all sprung plates and still has
a free hand can take back every move. -/
theorem enough_hands {K : Kit P} (solid : K.Solid) {h : Nat} (le : K.springs + 1 ≤ h)
    {Z : Puzzle P} (is : (K.mech h).Is Z) {p q : P} (m : Z.move p q) : Z.move q p := by
  obtain ⟨a, rfl⟩ := is.shows p
  obtain ⟨_, _, c, d, _, _, _, s, x, y, ne⟩ := move_step is m
  let all : Fin K.springs → Bool := fun _ => true
  have few : count K.springs all ≤ h := by have := count_le _ all; omega
  let full : K.State h → K.State h := fun a => ⟨a.base, a.pushed, all, a.ok, few⟩
  have calm : ∀ a, K.Calm (full a) := fun a i hi => absurd hi (by simp [full, all])
  have back : (K.mech h).step (full d) (full c) := by
    have flip : ∀ i b, c.pushed i = b → d.pushed = put c.pushed i (!b) → d.base = c.base →
        K.Step h (full d) (full c) := by
      intro i b e h1 h2
      refine .push i (calm d) rfl ?_ h2.symm rfl
      show c.pushed = put d.pushed i (!d.pushed i)
      rw [h1, put_same, put_put, Bool.not_not, ← e, put_self]
    cases s with
    | jump i _ h1 h2 h3 _ => exact flip i true h1 h2 h3
    | grip i _ _ _ h2 h3 =>
      refine absurd ?_ ne
      show K.look d.base d.pushed = K.look c.base c.pushed
      rw [h2, h3]
    | release _ _ h2 h3 =>
      refine absurd ?_ ne
      show K.look d.base d.pushed = K.look c.base c.pushed
      rw [h2, h3]
    | push i _ _ h1 h2 _ => exact flip i _ rfl h1 h2
    | slide _ _ h1 h2 _ =>
      refine .slide (calm d) ?_ (solid _ _ h1) h2.symm rfl
      have := count_le _ all
      show count K.springs all + 1 ≤ h
      omega
  have r := step_move is back fun e => ne e.symm
  have x : K.look c.base c.pushed = (K.mech h).look a := x
  have y : K.look d.base d.pushed = q := y
  have r : Z.move (K.look d.base d.pushed) (K.look c.base c.pushed) := r
  rwa [x, y] at r


/-! ### One hand can't load a spring -/

namespace Kit

variable {K : Kit P}

/-- Some sprung plate is in and nothing but a hand can keep it there. -/
def Ready (K : Kit P) (c : K.Base) (f : Fin K.springs → Bool) : Prop := ∃ i, K.Free c f i

open Classical in
/-- The load. It is the number of sprung plates that are in. One of them is not counted if some
sprung plate is free to jump. -/
noncomputable def load (K : Kit P) (c : K.Base) (f : Fin K.springs → Bool) : Nat :=
  count K.springs f - if K.Ready c f then 1 else 0

theorem load_le (c : K.Base) (f : Fin K.springs → Bool) : K.load c f ≤ K.springs := by
  have := count_le _ f
  unfold load
  omega

theorem load_ready {c : K.Base} {f : Fin K.springs → Bool} (r : K.Ready c f) :
    K.load c f + 1 = count K.springs f := by
  obtain ⟨i, hi⟩ := r
  have := count_off hi.1
  unfold load
  rw [if_pos ⟨i, hi⟩]
  omega

theorem load_rest {c : K.Base} {f : Fin K.springs → Bool} (r : ¬ K.Ready c f) :
    K.load c f = count K.springs f := by
  unfold load
  rw [if_neg r]
  rfl

theorem load_most (c : K.Base) (f : Fin K.springs → Bool) : K.load c f ≤ count K.springs f :=
  Nat.sub_le _ _

theorem held_empty {a : K.State 1} (h : count K.springs a.held + 1 ≤ 1) : ¬ ∃ i, a.held i = true :=
  fun ⟨i, hi⟩ => by
    have := count_zero (f := a.held) (by omega) i
    rw [this] at hi
    exact absurd hi (by decide)

/-- A plate that comes out loses load, or nothing is ready to jump afterwards. Then one hand can
push the plate in again. -/
theorem out_back {a b : K.State 1} {i : Fin K.springs} (fi : a.pushed i = true)
    (hb : b.pushed = put a.pushed i false) (base : b.base = a.base) :
    K.load b.base b.pushed ≤ K.load a.base a.pushed ∧
    (K.load b.base b.pushed = K.load a.base a.pushed → ∃ b' a' : K.State 1, K.Step 1 b' a' ∧
      b'.base = b.base ∧ b'.pushed = b.pushed ∧ a'.base = a.base ∧ a'.pushed = a.pushed) := by
  have free : K.Ready a.base a.pushed := ⟨i, fi, by rw [← hb, ← base]; exact b.ok⟩
  have l := load_ready free
  have c := count_off fi
  rw [← hb] at c
  have m := load_most b.base b.pushed
  refine ⟨by omega, fun e => ?_⟩
  have rest : ¬ K.Ready b.base b.pushed := fun r => by
    have := load_ready r
    omega
  have few : count K.springs (put (none_on K.springs) i true) ≤ 1 := by
    rw [count_on _ _ _ rfl, count_none]
    exact Nat.le_refl _
  refine ⟨⟨b.base, b.pushed, _, b.ok, few⟩, ⟨a.base, a.pushed, _, a.ok, few⟩,
    .push i (fun j _ r => rest ⟨j, r⟩) (put_same _ _ _) ?_ base.symm rfl, rfl, rfl, rfl, rfl⟩
  show a.pushed = put b.pushed i (!b.pushed i)
  rw [hb, put_same, put_put]
  show a.pushed = put a.pushed i true
  rw [← fi, put_self]

/-- **One hand never adds load.** A step that keeps the load can be taken back. -/
theorem load_step (solid : K.Solid) {a b : K.State 1} (s : K.Step 1 a b) :
    K.load b.base b.pushed ≤ K.load a.base a.pushed ∧
    (K.load b.base b.pushed = K.load a.base a.pushed →
      (b.base = a.base ∧ b.pushed = a.pushed) ∨ ∃ b' a' : K.State 1, K.Step 1 b' a' ∧
      b'.base = b.base ∧ b'.pushed = b.pushed ∧ a'.base = a.base ∧ a'.pushed = a.pushed) := by
  cases s with
  | jump i _ h1 h2 h3 _ =>
    have := out_back h1 h2 h3
    exact ⟨this.1, fun e => .inr (this.2 e)⟩
  | grip i _ _ _ h2 h3 => rw [h2, h3]; exact ⟨Nat.le_refl _, fun _ => .inl ⟨rfl, rfl⟩⟩
  | release _ _ h2 h3 => rw [h2, h3]; exact ⟨Nat.le_refl _, fun _ => .inl ⟨rfl, rfl⟩⟩
  | push i calm hi h1 h2 _ =>
    cases e : a.pushed i with
    | true =>
      rw [e] at h1
      have := out_back e h1 h2
      exact ⟨this.1, fun e => .inr (this.2 e)⟩
    | false =>
      rw [e] at h1
      have h1 : b.pushed = put a.pushed i true := h1
      have rest : ¬ K.Ready a.base a.pushed := by
        rintro ⟨j, hj⟩
        cases c : a.held j with
        | false => exact calm j c hj
        | true =>
          have := count_one a.few hi c
          rw [← this] at hj
          rw [hj.1] at e
          exact absurd e (by decide)
      have back : a.pushed = put b.pushed i false := by rw [h1, put_back e]
      have on : b.pushed i = true := by rw [h1, put_same]
      have free : K.Ready b.base b.pushed := ⟨i, on, by rw [← back, h2]; exact a.ok⟩
      have l := load_ready free
      have l' := load_rest rest
      have c := count_on _ _ _ e
      rw [← h1] at c
      refine ⟨by omega, fun _ => .inr ?_⟩
      have few : count K.springs (none_on K.springs) ≤ 1 := by rw [count_none]; omega
      exact ⟨⟨b.base, b.pushed, _, b.ok, few⟩, ⟨a.base, a.pushed, _, a.ok, few⟩,
        .jump i rfl on back h2.symm rfl, rfl, rfl, rfl, rfl⟩
  | slide calm free h1 h2 h3 =>
    have no := held_empty free
    have rest : ¬ K.Ready a.base a.pushed := by
      rintro ⟨j, hj⟩
      cases c : a.held j with
      | false => exact calm j c hj
      | true => exact no ⟨j, c⟩
    have l := load_rest rest
    have m := load_most b.base b.pushed
    have c : count K.springs b.pushed = count K.springs a.pushed := by rw [h2]
    refine ⟨by omega, fun e => .inr ?_⟩
    have rest' : ¬ K.Ready b.base b.pushed := fun r => by
      have := load_ready r
      omega
    exact ⟨b, a, .slide (fun j _ r => rest' ⟨j, r⟩) (by rw [h3]; exact free) (solid _ _ h1) h2.symm
      h3.symm, rfl, rfl, rfl, rfl⟩

theorem load_play (solid : K.Solid) {a b : K.State 1} {k : Nat} (p : (K.mech 1).Play a k b) :
    K.load b.base b.pushed ≤ K.load a.base a.pushed := by
  induction p with
  | stay => exact Nat.le_refl _
  | still _ s _ ih => exact Nat.le_trans (load_step solid s).1 ih
  | turn _ s _ ih => exact Nat.le_trans (load_step solid s).1 ih

end Kit

/-- The least number that occurs. -/
theorem least {S : Nat → Prop} (h : ∃ n, S n) : ∃ n, S n ∧ ∀ m, S m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ m, m < n ∧ S m
    · obtain ⟨m, lt, hm⟩ := c
      exact ih m lt hm
    · refine ⟨n, hn, fun m hm => ?_⟩
      exact Nat.le_of_not_lt fun lt => c ⟨m, lt, hm⟩

/-- A solution in which exactly `k` moves can't be taken back by one move. -/
inductive Falls (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Falls Z p 0 p
  | level {k q r} : Falls Z p k q → Z.move q r → Z.move r q → Falls Z p k r
  | fall {k q r} : Falls Z p k q → Z.move q r → ¬ Z.move r q → Falls Z p (k + 1) r

/-- Every position has a level from 0 to `n`. No move goes up, and a one-way move goes down. -/
def Levels (Z : Puzzle P) (n : Nat) (level : P → Nat) : Prop :=
  (∀ p, level p ≤ n) ∧ ∀ p q, Z.move p q → level q ≤ level p ∧ (¬ Z.move q p → level q < level p)

theorem Falls.trans {Z : Puzzle P} {p q r : P} {k m : Nat} (a : Falls Z p k q) (b : Falls Z q m r) :
    Falls Z p (k + m) r := by
  induction b with
  | stay => exact a
  | level _ x y ih => exact .level ih x y
  | fall _ x y ih => exact .fall ih x y

/-- There are such levels exactly when no solution uses more than `n` one-way moves. -/
theorem levels_iff {Z : Puzzle P} {n : Nat} :
    (∃ level, Levels Z n level) ↔ ∀ p k q, Falls Z p k q → k ≤ n := by
  constructor
  · rintro ⟨level, top, down⟩ p k q f
    have : level q + k ≤ level p := by
      induction f with
      | stay => exact Nat.le_refl _
      | level _ x _ ih => have := (down _ _ x).1; omega
      | fall _ x y ih => have := (down _ _ x).2 y; omega
    have := top p
    omega
  · intro short
    -- The level of `p` is the largest number of one-way moves in a solution from `p`.
    have most : ∀ p, ∃ l, l ≤ n ∧ (∃ q, Falls Z p l q) ∧ ∀ k q, Falls Z p k q → k ≤ l := by
      intro p
      obtain ⟨d, ⟨le, q, hq⟩, least⟩ := least (S := fun d => d ≤ n ∧ ∃ q, Falls Z p (n - d) q)
        ⟨n, Nat.le_refl _, p, by rw [Nat.sub_self]; exact .stay⟩
      refine ⟨n - d, Nat.sub_le _ _, ⟨q, hq⟩, fun k r f => ?_⟩
      have kn := short _ _ _ f
      have := least (n - k) ⟨Nat.sub_le _ _, r, by rw [Nat.sub_sub_self kn]; exact f⟩
      omega
    refine ⟨fun p => (most p).choose, fun p => (most p).choose_spec.1, fun p q m => ?_⟩
    obtain ⟨r, f⟩ := (most q).choose_spec.2.1
    have up := (most p).choose_spec.2.2
    show (most q).choose ≤ (most p).choose ∧ (_ → (most q).choose < (most p).choose)
    refine ⟨?_, fun no => ?_⟩
    · by_cases b : Z.move q p
      · have := up _ _ ((Falls.stay.level m b).trans f)
        simpa using this
      · have := up _ _ ((Falls.stay.fall m b).trans f)
        omega
    · have := up _ _ ((Falls.stay.fall m no).trans f)
      omega

/-- **One hand runs out of springs.** If a player with one hand plays the puzzle `Z` on a box
without a latch, then no solution of `Z` uses more one-way moves than there are sprung plates. -/
theorem one_hand_falls {K : Kit P} (solid : K.Solid) {Z : Puzzle P} (is : (K.mech 1).Is Z) :
    ∃ level, Levels Z K.springs level := by
  have low : ∀ p, ∃ l, (∃ a : K.State 1, (K.mech 1).look a = p ∧ K.load a.base a.pushed = l) ∧
      ∀ m, (∃ a : K.State 1, (K.mech 1).look a = p ∧ K.load a.base a.pushed = m) → l ≤ m :=
    fun p => by
      obtain ⟨a, e⟩ := is.shows p
      exact least (S := fun l => ∃ a : K.State 1, (K.mech 1).look a = p ∧
        K.load a.base a.pushed = l) ⟨_, a, e, rfl⟩
  refine ⟨fun p => (low p).choose, fun p => ?_, fun p q m => ?_⟩
  · obtain ⟨a, _, e⟩ := (low p).choose_spec.1
    show (low p).choose ≤ _
    rw [← e]
    exact Kit.load_le _ _
  · obtain ⟨a, ea, la⟩ := (low p).choose_spec.1
    have m' : Z.move ((K.mech 1).look a) q := ea ▸ m
    obtain ⟨b, play, eb⟩ := (is.same a 1 q).2 (.move .stay m')
    have ab := Kit.load_play solid play
    have qb := (low q).choose_spec.2 _ ⟨b, eb, rfl⟩
    refine ⟨by show (low q).choose ≤ (low p).choose; omega, fun no => ?_⟩
    apply Classical.byContradiction
    intro nlt
    have nlt : ¬ (low q).choose < (low p).choose := nlt
    have same : K.load b.base b.pushed = K.load a.base a.pushed := by omega
    -- So the load stays the same all the time, and the visible step can be taken back.
    have key : ∀ {k : Nat} {b : K.State 1}, (K.mech 1).Play a k b →
        K.load b.base b.pushed = K.load a.base a.pushed →
        (k = 0 → (K.mech 1).look b = (K.mech 1).look a) ∧
        (k = 1 → Z.move ((K.mech 1).look b) ((K.mech 1).look a)) := by
      intro k b play
      induction play with
      | stay => exact fun _ => ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
      | @still k b c p s e ih =>
        intro same
        have l1 := (Kit.load_step solid s).1
        have l2 := Kit.load_play solid p
        have := ih (by omega)
        rw [e]
        exact this
      | @turn k b c p s e ih =>
        intro same
        have l1 := Kit.load_step solid s
        have l2 := Kit.load_play solid p
        have := ih (by omega)
        refine ⟨fun h => absurd h (Nat.succ_ne_zero _), fun h => ?_⟩
        rw [← this.1 (Nat.succ.inj h)]
        have look : ∀ {x y : K.State 1}, x.base = y.base → x.pushed = y.pushed →
            (K.mech 1).look x = (K.mech 1).look y := fun {x y} h1 h2 => by
          show K.look x.base x.pushed = K.look y.base y.pushed
          rw [h1, h2]
        rcases l1.2 (by omega) with ⟨h1, h2⟩ | ⟨b', a', s', h1, h2, h3, h4⟩
        · exact absurd (look h1 h2) e
        · rw [← look h1 h2, ← look h3 h4]
          refine step_move is s' ?_
          rw [look h1 h2, look h3 h4]
          exact fun h => e h.symm
    have r := (key play same).2 rfl
    rw [eb, ea] at r
    exact no r


/-! ### Playing with hands and springs -/

namespace Kit

variable {K : Kit P} {h : Nat}

/-- The springs are not seen. -/
def Blind (K : Kit P) : Prop := ∀ c f g, K.look c f = K.look c g

/-- All that can jump jumps, and the hands stay where they are. -/
theorem jumps (blind : K.Blind) : ∀ (m : Nat) (a : K.State h), count K.springs a.pushed ≤ m →
    ∃ b : K.State h, (K.mech h).Play a 0 b ∧ b.base = a.base ∧ b.held = a.held ∧ K.Calm b := by
  intro m
  induction m with
  | zero =>
    intro a z
    refine ⟨a, .stay, rfl, rfl, fun i _ r => ?_⟩
    have := count_zero (Nat.le_zero.1 z) i
    rw [r.1] at this
    exact absurd this (by decide)
  | succ m ih =>
    intro a le
    by_cases c : K.Calm a
    · exact ⟨a, .stay, rfl, rfl, c⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 c
      obtain ⟨no, hi⟩ := Classical.not_imp.1 hi
      have r := Classical.not_not.1 hi
      have := count_off r.1
      obtain ⟨b, p, e1, e2, e3⟩ := ih ⟨a.base, _, a.held, r.2, a.few⟩
        (show count K.springs (put a.pushed i false) ≤ m by omega)
      refine ⟨b, ?_, e1, e2, e3⟩
      have s : (K.mech h).step a ⟨a.base, _, a.held, r.2, a.few⟩ := .jump i no r.1 rfl rfl rfl
      exact (Mech.Play.still .stay s (blind _ _ _)).trans p

/-- **The box comes to rest.** All hands let go and everything jumps that can jump. -/
theorem rests (blind : K.Blind) (a : K.State h) :
    ∃ b : K.State h, (K.mech h).Play a 0 b ∧ b.base = a.base ∧ b.held = none_on K.springs ∧
      K.Calm b := by
  obtain ⟨b, p, e, _, calm⟩ := jumps blind _ a (Nat.le_refl _)
  have few : count K.springs (none_on K.springs) ≤ h := by rw [count_none]; omega
  let c : K.State h := ⟨b.base, b.pushed, _, b.ok, few⟩
  have s : (K.mech h).step b c := .release calm (fun i x => absurd x (by simp [c, none_on])) rfl rfl
  obtain ⟨d, q, e', f, calm'⟩ := jumps blind _ c (Nat.le_refl _)
  exact ⟨d, (p.still s (blind _ _ _)).trans q, e'.trans e, f, calm'⟩

/-- With nothing held, a plate that is in is kept in by solid parts. -/
theorem caught {a : K.State h} (calm : K.Calm a) (no : a.held = none_on K.springs)
    {i : Fin K.springs} (hi : a.pushed i = true) : ¬ K.fits a.base (put a.pushed i false) :=
  fun f => calm i (by rw [no]; rfl) ⟨hi, f⟩

theorem eq_state {a b : K.State h} (x : a.base = b.base) (y : a.pushed = b.pushed)
    (z : a.held = b.held) : a = b := by
  cases a; cases b; cases x; cases y; cases z; rfl

/-- When all plates that are in are held, nothing jumps. -/
theorem calm_upto {c : K.Base} {k : Nat} {ok} {few} :
    K.Calm (⟨c, upto _ k, upto _ k, ok, few⟩ : K.State h) := fun i x r => by
  have x : upto K.springs k i = false := x
  have y : upto K.springs k i = true := r.1
  rw [y] at x
  exact absurd x (by decide)

/-- **Holding with many hands.** Where the solids allow everything, the hands push in one plate
after the other and hold it. -/
theorem press (blind : K.Blind) {c : K.Base} (fits : ∀ f, K.fits c f) :
    ∀ k (n : k ≤ K.springs) (le : k ≤ h),
      (K.mech h).Play (⟨c, none_on _, none_on _, fits _, by rw [count_none]; omega⟩ : K.State h) 0
        (⟨c, upto _ k, upto _ k, fits _, by rw [count_upto n]; exact le⟩ : K.State h) := by
  intro k
  induction k with
  | zero =>
    intro n le
    have e : (⟨c, none_on _, none_on _, fits _, by rw [count_none]; omega⟩ : K.State h) =
        ⟨c, upto _ 0, upto _ 0, fits _, by rw [count_upto n]; exact le⟩ :=
      eq_state rfl (upto_zero _).symm (upto_zero _).symm
    rw [e]
    exact .stay
  | succ k ih =>
    intro n le
    have p := ih (by omega) (by omega)
    have off : upto K.springs k ⟨k, n⟩ = false := decide_eq_false (Nat.lt_irrefl k)
    let b : K.State h := ⟨c, upto _ k, upto _ (k + 1), fits _, by rw [count_upto n]; exact le⟩
    have s : K.Step h ⟨c, upto _ k, upto _ k, fits _, by rw [count_upto (by omega)]; omega⟩ b :=
      .grip ⟨k, n⟩ calm_upto off (upto_succ n) rfl rfl
    refine (p.still s rfl).still (.push ⟨k, n⟩ (fun i x r => ?_)
      (upto_on.2 (Nat.lt_succ_self k)) ?_ rfl rfl) (blind _ _ _)
    · have x : upto K.springs (k + 1) i = false := x
      have y : upto K.springs k i = true := r.1
      have : upto K.springs (k + 1) i = true := upto_on.2 (by have := upto_on.1 y; omega)
      rw [this] at x
      exact absurd x (by decide)
    · show upto K.springs (k + 1) = put (upto K.springs k) ⟨k, n⟩ (!upto K.springs k ⟨k, n⟩)
      rw [off]
      exact upto_succ n

/-- At rest where the solids allow everything, all sprung plates are out. -/
theorem rest_out {a : K.State h} (calm : K.Calm a) (no : a.held = none_on K.springs)
    (fits : ∀ f, K.fits a.base f) : a.pushed = none_on K.springs := by
  funext i
  cases e : a.pushed i with
  | false => rfl
  | true => exact absurd (fits _) (caught calm no e)

/-- From every state the first `k` plates can be pushed in and held, if the solids allow
everything. -/
theorem press_all (blind : K.Blind) (a : K.State h) (fits : ∀ f, K.fits a.base f) {k : Nat}
    (n : k ≤ K.springs) (le : k ≤ h) :
    (K.mech h).Play a 0 (⟨a.base, upto _ k, upto _ k, fits _, by rw [count_upto n]; exact le⟩ :
      K.State h) := by
  obtain ⟨b, p, e, no, calm⟩ := rests blind a
  have out := rest_out calm no (by rw [e]; exact fits)
  have same : b = ⟨a.base, none_on _, none_on _, fits _, by rw [count_none]; omega⟩ :=
    eq_state e out no
  rw [same] at p
  exact p.trans (press blind fits k n le)

end Kit

/-! ### One hand: the puzzle with levels -/

/-- The box for one hand. A position of level `l` keeps the first `l` sprung plates in. -/
def steps (Z : Puzzle P) (n : Nat) (level : P → Nat) : Kit P where
  Base := P
  slide p q := Z.move p q ∨ Z.move q p
  springs := n
  fits p f := ∀ i, i.val < level p → f i = true
  look p _ := p

theorem steps_solid (Z : Puzzle P) (n : Nat) (level : P → Nat) : (steps Z n level).Solid :=
  fun _ _ h => h.symm

theorem steps_is {Z : Puzzle P} {n : Nat} {level : P → Nat} (l : Levels Z n level) :
    ((steps Z n level).mech 1).Is Z := by
  have blind : (steps Z n level).Blind := fun _ _ _ => rfl
  refine is_of (fun p => ⟨⟨p, fun _ => true, none_on _, fun _ _ => rfl,
    by rw [count_none]; exact Nat.zero_le _⟩, rfl⟩) ?_ ?_
  · intro a b s ne
    cases s with
    | jump i _ _ _ h _ => exact absurd h ne
    | grip i _ _ _ h _ => exact absurd h ne
    | release _ _ h _ => exact absurd h ne
    | push i _ _ _ h _ => exact absurd h ne
    | slide calm free h1 h2 h3 =>
      rcases h1 with m | m
      · exact m
      · apply Classical.byContradiction
        intro no
        have lt : level a.base < level b.base := (l.2 _ _ m).2 no
        have top : level b.base ≤ n := l.1 b.base
        have small : level a.base < n := by omega
        have hi := b.ok ⟨level a.base, small⟩ lt
        rw [h2] at hi
        refine calm ⟨level a.base, small⟩ (count_zero (by omega) _) ⟨hi, fun j hj => ?_⟩
        rw [put_other _ _ fun e => by rw [e] at hj; exact Nat.lt_irrefl _ hj]
        exact a.ok j hj
  · intro a q m
    obtain ⟨b, p, e, no, calm⟩ := Kit.rests blind a
    have m' : Z.move b.base q := by rw [e]; exact m
    let c : (steps Z n level).State 1 := ⟨q, b.pushed, b.held, fun i hi =>
      b.ok i (Nat.lt_of_lt_of_le hi (l.2 _ _ m').1), b.few⟩
    have s : ((steps Z n level).mech 1).step b c :=
      .slide calm (by rw [no, count_none]; exact Nat.le_refl _) (.inl m') rfl rfl
    refine ⟨c, p.turn s (fun x => ?_), rfl⟩
    have x : q = b.base := x
    rw [← x] at m'
    exact Z.changes _ m'

/-- **The puzzles for one hand.** A player with one hand can play the puzzle `Z` on some box with
`n` touchable sprung plates and no latch exactly when no solution of `Z` uses more than `n`
one-way moves. -/
theorem one_hand (Z : Puzzle P) (n : Nat) :
    (∃ K : Kit P, K.Solid ∧ K.springs = n ∧ (K.mech 1).Is Z) ↔ ∀ p k q, Falls Z p k q → k ≤ n := by
  rw [← levels_iff]
  constructor
  · rintro ⟨K, solid, rfl, is⟩
    exact one_hand_falls solid is
  · rintro ⟨level, l⟩
    exact ⟨steps Z n level, steps_solid _ _ _, rfl, steps_is l⟩

/-! ### Fewer springs than hands -/

/-- The box for a puzzle in which every move can be reversed. Its springs do nothing. -/
def idle (Z : Puzzle P) (n : Nat) : Kit P where
  Base := P
  slide := Z.move
  springs := n
  fits _ _ := True
  look p _ := p

/-- **Fewer springs than hands.** Then exactly the puzzles can be played in which every move can be
reversed. -/
theorem few_springs (Z : Puzzle P) {n h : Nat} (lt : n < h) :
    (∃ K : Kit P, K.Solid ∧ K.springs = n ∧ (K.mech h).Is Z) ↔
      ∀ p q, Z.move p q → Z.move q p := by
  constructor
  · rintro ⟨K, solid, rfl, is⟩ p q
    exact enough_hands solid lt is
  · intro back
    refine ⟨idle Z n, back, rfl, is_of (fun p => ⟨⟨p, none_on _, none_on _, trivial,
      by rw [count_none]; exact Nat.zero_le _⟩, rfl⟩) ?_ ?_⟩
    · intro a b s ne
      cases s with
      | jump i _ _ _ h _ => exact absurd h ne
      | grip i _ _ _ h _ => exact absurd h ne
      | release _ _ h _ => exact absurd h ne
      | push i _ _ _ h _ => exact absurd h ne
      | slide _ _ h1 _ _ => exact h1
    · intro a q m
      obtain ⟨b, p, e, no, calm⟩ := Kit.rests (K := idle Z n) (fun _ _ _ => rfl) a
      have m' : Z.move b.base q := by rw [e]; exact m
      let c : (idle Z n).State h := ⟨q, b.pushed, b.held, trivial, b.few⟩
      have s : ((idle Z n).mech h).step b c :=
        .slide calm (by rw [no, count_none]; omega) m' rfl rfl
      refine ⟨c, p.turn s (fun x => ?_), rfl⟩
      have x : q = b.base := x
      rw [← x] at m'
      exact Z.changes _ m'

/-! ### At least as many springs as hands -/

/-- An arrangement of the box for several hands. `(p, none)` shows `p`. `(p, some (q, k))` also
shows `p`. It is on the way to `q`, and the first `k` springs are caught. -/
abbrev Way (P : Type) (n : Nat) := P × Option (P × Fin (n + 1))

/-- The slides. First choose a way, then load one spring after the other, then pass. When the box
has passed, all springs are free and jump out. -/
inductive Hop (Z : Puzzle P) (n : Nat) : Way P n → Way P n → Prop
  | enter {p q} (k : Fin (n + 1)) : k.val = 0 → Hop Z n (p, none) (p, some (q, k))
  | load {p q} (k m : Fin (n + 1)) : m.val = k.val + 1 → Hop Z n (p, some (q, k)) (p, some (q, m))
  | pass {p q} (k : Fin (n + 1)) : k.val = n → Z.move p q → Hop Z n (p, some (q, k)) (q, none)

/-- How many springs an arrangement keeps in. -/
def needs {n : Nat} : Way P n → Nat
  | (_, none) => 0
  | (_, some (_, k)) => k.val

/-- The box for several hands. -/
def loads (Z : Puzzle P) (n : Nat) : Kit P where
  Base := Way P n
  slide c d := Hop Z n c d ∨ Hop Z n d c
  springs := n
  fits c f := ∀ i, i.val < needs c → f i = true
  look c _ := c.1

section loads

variable {Z : Puzzle P} {n h : Nat}

theorem loads_solid : (loads Z n).Solid := fun _ _ h => h.symm

theorem loads_blind : (loads Z n).Blind := fun _ _ _ => rfl

/-- At rest exactly the springs are in that the arrangement needs. -/
theorem loads_rest {a : (loads Z n).State h} (calm : (loads Z n).Calm a)
    (no : a.held = none_on n) : a.pushed = upto n (needs a.base) := by
  funext i
  by_cases c : i.val < needs a.base
  · rw [a.ok i c]
    exact (upto_on.2 c).symm
  · have off : upto n (needs a.base) i = false := decide_eq_false c
    rw [off]
    cases e : a.pushed i with
    | false => rfl
    | true =>
      refine absurd (fun j hj => ?_) (Kit.caught calm no e)
      rw [put_other _ _ fun x => by rw [x] at hj; exact c hj]
      exact a.ok j hj

/-- The box at rest in the arrangement `c`. -/
def still (c : Way P n) : (loads Z n).State h :=
  ⟨c, upto n (needs c), none_on n, fun _ hi => upto_on.2 hi, by
    show count n (none_on n) ≤ h
    rw [count_none]; exact Nat.zero_le _⟩

theorem still_calm (c : Way P n) : (loads Z n).Calm (still c : (loads Z n).State h) := by
  intro i _ r
  have a := r.2 i (upto_on.1 r.1)
  rw [put_same] at a
  exact absurd a (by decide)

theorem to_still (a : (loads Z n).State h) :
    ((loads Z n).mech h).Play a 0 (still a.base : (loads Z n).State h) := by
  obtain ⟨b, p, e, no, calm⟩ := Kit.rests loads_blind a
  have : b = (still a.base : (loads Z n).State h) := by
    refine Kit.eq_state e ?_ no
    rw [loads_rest calm no, e]
    rfl
  rwa [this] at p

/-- A slide that needs no further spring is made with one hand. -/
theorem go_down (one : 1 ≤ h) {c d : Way P n} (s : (loads Z n).slide c d) (le : needs d ≤ needs c)
    (same : d.1 = c.1) :
    ((loads Z n).mech h).Play (still c : (loads Z n).State h) 0
      (still d : (loads Z n).State h) := by
  let b : (loads Z n).State h := ⟨d, upto n (needs c), none_on n,
    fun _ hi => upto_on.2 (Nat.lt_of_lt_of_le hi le), by
      show count n (none_on n) ≤ h
      rw [count_none]; exact Nat.zero_le _⟩
  have s : ((loads Z n).mech h).step (still c : (loads Z n).State h) b :=
    .slide (still_calm c) (by show count n (none_on n) + 1 ≤ h; rw [count_none]; exact one) s rfl
      rfl
  exact (Mech.Play.still .stay s same).trans (to_still b)

/-- Two hands load one more spring. One hand pushes it in, and the other one slides the part that
catches it. -/
theorem go_up (two : 2 ≤ h) {p q : P} {k m : Fin (n + 1)} (e : m.val = k.val + 1) :
    ((loads Z n).mech h).Play (still (p, some (q, k)) : (loads Z n).State h) 0
      (still (p, some (q, m)) : (loads Z n).State h) := by
  have kn : k.val < n := by have := m.isLt; omega
  let i : Fin n := ⟨k.val, kn⟩
  have few : count n (put (none_on n) i true) ≤ h := by
    rw [count_on _ _ _ rfl, count_none]; omega
  let b : (loads Z n).State h := ⟨(p, some (q, k)), upto n k.val, put (none_on n) i true,
    fun _ hi => upto_on.2 hi, few⟩
  let c : (loads Z n).State h := ⟨(p, some (q, k)), upto n m.val, put (none_on n) i true,
    fun _ (hi : _ < k.val) => upto_on.2 (by omega), few⟩
  let d : (loads Z n).State h := ⟨(p, some (q, m)), upto n m.val, put (none_on n) i true,
    fun _ hi => upto_on.2 hi, few⟩
  have off : upto n k.val i = false := decide_eq_false (Nat.lt_irrefl _)
  have on : upto n m.val = put (upto n k.val) i true := by rw [e]; exact upto_succ kn
  have s1 : ((loads Z n).mech h).step (still (p, some (q, k)) : (loads Z n).State h) b :=
    .grip i (still_calm _) rfl rfl rfl rfl
  have s2 : ((loads Z n).mech h).step b c := by
    refine .push i (fun j _ r => ?_) (put_same _ _ _) ?_ rfl rfl
    · have a := r.2 j (upto_on.1 r.1)
      rw [put_same] at a
      exact absurd a (by decide)
    · show upto n m.val = put (upto n k.val) i (!upto n k.val i)
      rw [off]; exact on
  have s3 : ((loads Z n).mech h).step c d := by
    refine .slide (fun j x r => ?_) ?_ (.inl (.load k m e)) rfl rfl
    · have ne : j ≠ i := fun y => by
        rw [y] at x
        have x : put (none_on n) i true i = false := x
        rw [put_same] at x
        exact absurd x (by decide)
      have y : j.val < m.val := upto_on.1 r.1
      have z : j.val ≠ k.val := fun z => ne (Fin.ext z)
      have a := r.2 j (show j.val < k.val by omega)
      rw [put_same] at a
      exact absurd a (by decide)
    · show count n (put (none_on n) i true) + 1 ≤ h
      rw [count_on _ _ _ rfl, count_none]; omega
  exact (((Mech.Play.still .stay s1 rfl).still s2 rfl).still s3 rfl).trans (to_still d)

/-- From everywhere the box comes back to the plain arrangement. -/
theorem go_home (one : 1 ≤ h) (p q : P) : ∀ (k : Nat) (lt : k < n + 1),
    ((loads Z n).mech h).Play (still (p, some (q, ⟨k, lt⟩)) : (loads Z n).State h) 0
      (still (p, none) : (loads Z n).State h)
  | 0, _ => go_down one (.inr (.enter _ rfl)) (Nat.le_refl _) rfl
  | k + 1, lt =>
    (go_down (c := (p, some (q, ⟨k + 1, lt⟩))) (d := (p, some (q, ⟨k, by omega⟩))) one
      (.inr (.load _ _ rfl)) (Nat.le_succ k) rfl).trans (go_home one p q k _)

theorem to_home (one : 1 ≤ h) (a : (loads Z n).State h) :
    ((loads Z n).mech h).Play a 0 (still (a.base.1, none) : (loads Z n).State h) := by
  have p := to_still a
  obtain ⟨⟨p0, o⟩, f, g, ok, few⟩ := a
  cases o with
  | none => exact p
  | some x => exact p.trans (go_home one p0 x.1 x.2.val x.2.isLt)

theorem go_load (two : 2 ≤ h) (p q : P) : ∀ (k : Nat) (lt : k < n + 1),
    ((loads Z n).mech h).Play (still (p, none) : (loads Z n).State h) 0
      (still (p, some (q, ⟨k, lt⟩)) : (loads Z n).State h)
  | 0, _ => go_down (by omega) (.inl (.enter _ rfl)) (Nat.le_refl _) rfl
  | k + 1, lt => (go_load two p q k (by omega)).trans (go_up two rfl)

/-- From every state the box can make every move of the puzzle. -/
theorem loads_go (two : 2 ≤ h) (a : (loads Z n).State h) {q : P} (m : Z.move a.base.1 q) :
    ∃ b : (loads Z n).State h, ((loads Z n).mech h).Play a 1 b ∧ b.base.1 = q := by
  let b : (loads Z n).State h := ⟨(q, none), upto n n, none_on n,
    fun i hi => absurd hi (Nat.not_lt_zero _), by
      show count n (none_on n) ≤ h
      rw [count_none]; exact Nat.zero_le _⟩
  have s : ((loads Z n).mech h).step
      (still (a.base.1, some (q, ⟨n, Nat.lt_succ_self n⟩)) : (loads Z n).State h) b :=
    .slide (still_calm _) (by show count n (none_on n) + 1 ≤ h; rw [count_none]; omega)
      (.inl (.pass _ rfl m)) rfl rfl
  refine ⟨b, ((to_home (by omega) a).trans (go_load two _ _ n _)).turn s fun e => ?_, rfl⟩
  have e : q = a.base.1 := e
  rw [← e] at m
  exact Z.changes _ m

/-- A visible step is a move of the puzzle, or a move backwards for which all springs are held. -/
theorem loads_step {a b : (loads Z n).State h} (s : (loads Z n).Step h a b)
    (ne : b.base.1 ≠ a.base.1) :
    Z.move a.base.1 b.base.1 ∨ (Z.move b.base.1 a.base.1 ∧ n + 1 ≤ h) := by
  cases s with
  | jump i _ _ _ h _ => exact absurd (by rw [h]) ne
  | grip i _ _ _ h _ => exact absurd (by rw [h]) ne
  | release _ _ h _ => exact absurd (by rw [h]) ne
  | push i _ _ _ h _ => exact absurd (by rw [h]) ne
  | slide calm free h1 h2 h3 =>
    obtain ⟨ca, fa, ga, oka, fewa⟩ := a
    obtain ⟨cb, fb, gb, okb, fewb⟩ := b
    simp only at ne h1 h2 free ⊢
    rcases h1 with s | s
    · cases s with
      | enter | load => exact absurd rfl ne
      | pass k e m => exact .inl m
    · cases s with
      | enter | load => exact absurd rfl ne
      | pass k e m =>
        refine .inr ⟨m, ?_⟩
        have all : ∀ i : Fin n, ga i = true := fun i => by
          cases c : ga i with
          | true => rfl
          | false =>
            have on := okb i (show i.val < k.val by rw [e]; exact i.isLt)
            rw [h2] at on
            exact absurd ⟨on, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ (calm i c)
        have c := count_mono (f := upto n n) (g := ga) fun i _ => all i
        rw [count_upto (Nat.le_refl n)] at c
        have free : count n ga + 1 ≤ h := free
        omega

theorem loads_shows (p : P) : ∃ s, ((loads Z n).mech h).look s = p := ⟨still (p, none), rfl⟩

/-- **Springs beat hands.** With at least as many sprung plates as hands, and with two hands or
more, the box is the puzzle, one-way moves included. -/
theorem loads_is (two : 2 ≤ h) (le : h ≤ n) : ((loads Z n).mech h).Is Z :=
  is_of loads_shows
    (fun _ _ s ne => (loads_step s ne).resolve_right fun x => by have := x.2; omega)
    fun a _ m => loads_go two a m

/-- The puzzle with every move made reversible. -/
def both (Z : Puzzle P) : Puzzle P where
  move p q := Z.move p q ∨ Z.move q p
  changes p h := h.elim (Z.changes p) (Z.changes p)

/-- **Hands beat springs.** With more hands than sprung plates, and with two hands or more, the same
box is the puzzle with every move made reversible. -/
theorem loads_both (two : 2 ≤ h) (lt : n < h) : ((loads Z n).mech h).Is (both Z) := by
  refine is_of loads_shows (fun _ _ s ne => (loads_step s ne).imp id And.left) ?_
  intro a q m
  rcases m with m | m
  · exact loads_go two a m
  · have p := to_home (by omega) a
    have fits : ∀ f, (loads Z n).fits (a.base.1, none) f :=
      fun _ _ hi => absurd hi (Nat.not_lt_zero _)
    have p' := Kit.press_all loads_blind (still (a.base.1, none) : (loads Z n).State h) fits
      (Nat.le_refl n) (Nat.le_of_lt lt)
    let b : (loads Z n).State h := ⟨(q, some (a.base.1, ⟨n, Nat.lt_succ_self n⟩)), upto n n,
      upto n n, fun _ hi => upto_on.2 hi, by
        show count n (upto n n) ≤ h
        rw [count_upto (Nat.le_refl n)]; omega⟩
    refine ⟨b, (p.trans p').turn (.slide Kit.calm_upto ?_ (.inr (.pass _ rfl m)) rfl rfl)
      fun e => ?_, rfl⟩
    · show count n (upto n n) + 1 ≤ h
      rw [count_upto (Nat.le_refl n)]; exact lt
    · have e : q = a.base.1 := e
      have m : Z.move q a.base.1 := m
      rw [← e] at m
      exact Z.changes _ m

end loads

/-- **At least as many springs as hands.** With two hands or more every puzzle can be played then.
-/
theorem enough_springs (Z : Puzzle P) {n h : Nat} (two : 2 ≤ h) (le : h ≤ n) :
    ∃ K : Kit P, K.Solid ∧ K.springs = n ∧ (K.mech h).Is Z :=
  ⟨loads Z n, loads_solid, rfl, loads_is two le⟩

/-- **Hands against springs.** Which puzzles can a player with `h` hands play on a box of solids
with `n` touchable sprung plates and no latch?
* With fewer springs than hands: exactly those in which every move can be reversed.
* With one hand: exactly those in which no solution uses more than `n` one-way moves.
* With two hands or more and at least as many springs as hands: all. -/
theorem hands_and_springs (Z : Puzzle P) {n h : Nat} (one : 1 ≤ h) :
    (∃ K : Kit P, K.Solid ∧ K.springs = n ∧ (K.mech h).Is Z) ↔
      (∀ p q, Z.move p q → Z.move q p) ∨ (h = 1 ∧ ∀ p k q, Falls Z p k q → k ≤ n) ∨
        (2 ≤ h ∧ h ≤ n) := by
  constructor
  · intro ex
    by_cases lt : n < h
    · exact .inl ((few_springs Z lt).1 ex)
    · by_cases e : h = 1
      · subst e
        exact .inr (.inl ⟨rfl, (one_hand Z n).1 ex⟩)
      · exact .inr (.inr ⟨by omega, by omega⟩)
  · rintro (back | ⟨rfl, short⟩ | ⟨two, le⟩)
    · by_cases lt : n < h
      · exact (few_springs Z lt).2 back
      · by_cases e : h = 1
        · subst e
          refine (one_hand Z n).2 fun p k q f => ?_
          have : k = 0 := by
            induction f with
            | stay => rfl
            | level _ _ _ ih => exact ih
            | fall _ m no _ => exact absurd (back _ _ m) no
          omega
        · exact enough_springs Z (by omega) (by omega)
    · exact (one_hand Z n).2 short
    · exact enough_springs Z two le


/-! ### One box, a puzzle for every number of hands -/

/-- The box for a whole row of puzzles. `(p, some a)` also shows `p`. The box has just come there by
a move for which `a` springs had to be held, and these springs are still caught. -/
def row (Z : Nat → Puzzle P) (n : Nat) : Kit P where
  Base := P × Option (Fin (n + 1))
  slide c d := match c.2, d.2 with
    | none, some a => (Z (a.val + 1)).move c.1 d.1
    | some _, none => d.1 = c.1
    | _, _ => False
  springs := n
  fits c f := match c.2 with
    | none => True
    | some a => ∀ i, i.val < a.val → f i = true
  look c _ := c.1

/-- **Exactly the growing rows.** Let there be a puzzle `Z h` for every number `h` of hands. There
is one box with `n` touchable sprung plates, one-way slides allowed, that is `Z h` for every
player with `h` hands, `h` from 1 on, exactly when
* every move for `h` hands is also a move for `h + 1` hands, and
* more than `n + 1` hands add nothing. -/
theorem hands_row (Z : Nat → Puzzle P) (n : Nat) :
    (∃ K : Kit P, K.springs = n ∧ ∀ h, 1 ≤ h → (K.mech h).Is (Z h)) ↔
      (∀ h, 1 ≤ h → ∀ p q, (Z h).move p q → (Z (h + 1)).move p q) ∧
      (∀ h, n + 1 ≤ h → ∀ p q, (Z h).move p q → (Z (n + 1)).move p q) := by
  constructor
  · rintro ⟨K, rfl, is⟩
    exact ⟨fun h one _ _ => more_hands (Nat.le_succ h) (is h one) (is (h + 1) (by omega)),
      fun h le _ _ => spare_hands (Nat.le_refl _) (is h (by omega)) (is _ (by omega))⟩
  · rintro ⟨grow, stop⟩
    have mono : ∀ h d p q, 1 ≤ h → (Z h).move p q → (Z (h + d)).move p q := by
      intro h d p q one m
      induction d with
      | zero => exact m
      | succ d ih => exact grow (h + d) (by omega) _ _ ih
    have blind : (row Z n).Blind := fun _ _ _ => rfl
    refine ⟨row Z n, rfl, fun h one => is_of (fun p => ⟨⟨(p, none), none_on _, none_on _, trivial,
      by rw [count_none]; exact Nat.zero_le _⟩, rfl⟩) ?_ ?_⟩
    · intro a b s ne
      have ne : b.base.1 ≠ a.base.1 := ne
      show (Z h).move a.base.1 b.base.1
      cases s with
      | jump i _ _ _ h _ => exact absurd (by rw [h]) ne
      | grip i _ _ _ h _ => exact absurd (by rw [h]) ne
      | release _ _ h _ => exact absurd (by rw [h]) ne
      | push i _ _ _ h _ => exact absurd (by rw [h]) ne
      | slide calm free h1 h2 h3 =>
        obtain ⟨⟨p, oa⟩, fa, ga, oka, fewa⟩ := a
        obtain ⟨⟨q, ob⟩, fb, gb, okb, fewb⟩ := b
        cases oa with
        | some x =>
          cases ob with
          | some y => exact absurd h1 id
          | none => exact absurd h1 ne
        | none =>
          cases ob with
          | none => exact absurd h1 id
          | some x =>
            have m : (Z (x.val + 1)).move p q := h1
            have h2 : fb = fa := h2
            have okb : ∀ i : Fin n, i.val < x.val → fb i = true := okb
            have c := count_mono (f := upto n x.val) (g := ga) fun i hi => by
              cases e : ga i with
              | true => rfl
              | false =>
                have on := okb i (upto_on.1 hi)
                rw [h2] at on
                exact absurd ⟨on, trivial⟩ (calm i e)
            rw [count_upto (Nat.le_of_lt_succ x.isLt)] at c
            have free : count n ga + 1 ≤ h := free
            have e : x.val + 1 + (h - (x.val + 1)) = h := by omega
            have r := mono _ (h - (x.val + 1)) _ _ (by omega) m
            rwa [e] at r
    · intro a q m
      have m : (Z h).move a.base.1 q := m
      -- First the box comes to the plain arrangement of the same position.
      have home : ∃ b : (row Z n).State h, ((row Z n).mech h).Play a 0 b ∧
          b.base = (a.base.1, none) := by
        obtain ⟨b, p, e, no, calm⟩ := Kit.rests blind a
        cases o : b.base.2 with
        | none =>
          refine ⟨b, p, ?_⟩
          rw [← e, ← o]
          rfl
        | some x =>
          let c : (row Z n).State h := ⟨(b.base.1, none), b.pushed, b.held, trivial, b.few⟩
          have s : ((row Z n).mech h).step b c := by
            refine .slide calm (by rw [no, count_none]; exact one) ?_ rfl rfl
            show (row Z n).slide b.base (b.base.1, none)
            obtain ⟨bb, _, _, _, _⟩ := b
            obtain ⟨b1, b2⟩ := bb
            have o : b2 = some x := o
            subst o
            exact rfl
          refine ⟨c, p.still s rfl, ?_⟩
          show (b.base.1, none) = _
          rw [e]
      obtain ⟨b, p, e⟩ := home
      have fits : ∀ f, (row Z n).fits b.base f := fun f => by rw [e]; exact trivial
      -- The number of springs that have to be held.
      have ⟨x, xn, xh, mx⟩ : ∃ x, x ≤ n ∧ x + 1 ≤ h ∧ (Z (x + 1)).move a.base.1 q := by
        by_cases c : n + 1 ≤ h
        · exact ⟨n, Nat.le_refl n, c, stop h c _ _ m⟩
        · refine ⟨h - 1, by omega, by omega, ?_⟩
          rw [Nat.sub_add_cancel one]
          exact m
      have p' := Kit.press_all blind b fits (k := x) xn (by omega)
      let c : (row Z n).State h := ⟨(q, some ⟨x, Nat.lt_succ_of_le xn⟩), upto n x, upto n x,
        fun _ hi => upto_on.2 hi, by
          show count n (upto n x) ≤ h
          rw [count_upto xn]; omega⟩
      refine ⟨c, (p.trans p').turn (.slide Kit.calm_upto ?_ ?_ rfl rfl) fun y => ?_, rfl⟩
      · show count n (upto n x) + 1 ≤ h
        rw [count_upto xn]; exact xh
      · show (row Z n).slide b.base _
        rw [e]
        exact mx
      · have y : q = b.base.1 := y
        rw [e] at y
        have y : q = a.base.1 := y
        rw [← y] at mx
        exact (Z (x + 1)).changes _ mx

/-! ### A finite box stays finite -/

/-- All settings of `n` plates. -/
def settings : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | n + 1 => (settings n).bind fun f => [fun i => Fin.cases false f i, fun i => Fin.cases true f i]

theorem mem_settings : ∀ (n : Nat) (f : Fin n → Bool), f ∈ settings n
  | 0, f => by
    have : f = fun _ => false := funext fun i => i.elim0
    rw [this]
    exact List.mem_singleton.2 rfl
  | n + 1, f => by
    refine List.mem_bind.2 ⟨fun i => f i.succ, mem_settings n _, ?_⟩
    have : f = fun i => Fin.cases (f 0) (fun i => f i.succ) i := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    cases e : f 0 with
    | false => rw [e] at this; exact List.mem_cons.2 (.inl this)
    | true =>
      rw [e] at this
      exact List.mem_cons.2 (.inr (List.mem_singleton.2 this))

open Classical in
/-- **Springs and hands add no new mechanism.** If the other parts of the box have finitely many
arrangements, then the box in the hands of a player has finitely many states. -/
theorem stays_small (K : Kit P) (l : Listed K.Base) (h : Nat) : (K.mech h).Small := by
  refine ⟨K.mech h, ⟨⟨l.all.bind fun c => (settings K.springs).bind fun f =>
    (settings K.springs).filterMap fun g =>
      if x : K.fits c f ∧ count K.springs g ≤ h then some ⟨c, f, g, x.1, x.2⟩ else none, ?_⟩⟩,
    Alike.refl _⟩
  intro a
  refine List.mem_bind.2 ⟨a.base, l.complete _, List.mem_bind.2 ⟨a.pushed, mem_settings _ _,
    List.mem_filterMap.2 ⟨a.held, mem_settings _ _, ?_⟩⟩⟩
  rw [dif_pos ⟨a.ok, a.few⟩]
  rfl

/-! ### Parts that settle by themselves -/

/-- One self-move after the other. -/
inductive Selfs {S : Type} (auto : S → S → Prop) (a : S) : S → Prop
  | stay : Selfs auto a a
  | more {b c} : Selfs auto a b → auto b c → Selfs auto a c

/-- Nothing moves by itself. -/
def AtRest {S : Type} (auto : S → S → Prop) (a : S) : Prop := ∀ b, ¬ auto a b

/-- The mechanism with parts that move by themselves. They are faster than the player, who can act
only when they are at rest. -/
def eager (M : Mech P) (auto : M.State → M.State → Prop) : Mech P :=
  ⟨M.State, fun a b => auto a b ∨ (AtRest auto a ∧ M.step a b), M.look⟩

/-- The mechanism that has only the states at rest. One step is a step of the player together with
all that then happens by itself. -/
def rested (M : Mech P) (auto : M.State → M.State → Prop) : Mech P :=
  ⟨{ a // AtRest auto a }, fun a b => ∃ c, M.step a.1 c ∧ Selfs auto c b.1, fun a => M.look a.1⟩

section settle

variable {M : Mech P} {auto : M.State → M.State → Prop}

theorem Selfs.look (calm : ∀ a b, auto a b → M.look b = M.look a) {a b : M.State}
    (s : Selfs auto a b) : M.look b = M.look a := by
  induction s with
  | stay => rfl
  | more _ x ih => exact (calm _ _ x).trans ih

theorem Selfs.play (calm : ∀ a b, auto a b → M.look b = M.look a) {a b : M.State}
    (s : Selfs auto a b) : (eager M auto).Play a 0 b := by
  induction s with
  | stay => exact .stay
  | more _ x ih => exact ih.still (.inl x) (calm _ _ x)

theorem Selfs.first {S : Type} {auto : S → S → Prop} {a b c : S} (x : auto a b)
    (s : Selfs auto b c) : Selfs auto a c := by
  induction s with
  | stay => exact .more .stay x
  | more _ y ih => exact .more ih y

/-- If settling always ends, every state has an outcome. -/
theorem outcome {S : Type} {auto : S → S → Prop} (ends : WellFounded fun b a => auto a b) (a : S) :
    ∃ b, Selfs auto a b ∧ AtRest auto b := by
  induction a using ends.induction with
  | h a ih =>
    by_cases c : AtRest auto a
    · exact ⟨a, .stay, c⟩
    · obtain ⟨b, hb⟩ := Classical.not_forall.1 c
      obtain ⟨d, s, r⟩ := ih b (Classical.not_not.1 hb)
      exact ⟨d, .first (Classical.not_not.1 hb) s, r⟩

/-- **Settling with one outcome adds nothing.** Some parts move by themselves as soon as they can.
Suppose that this always ends, that it has one outcome from every state, and that it is not seen.
Then the mechanism plays like the one that has only the states at rest. -/
theorem settling (ends : WellFounded fun b a => auto a b)
    (one : ∀ a b c, Selfs auto a b → AtRest auto b → Selfs auto a c → AtRest auto c → b = c)
    (calm : ∀ a b, auto a b → M.look b = M.look a) : Alike (eager M auto) (rested M auto) := by
  refine ⟨fun a b => Selfs auto a b.1, Match.of_steps (fun r => r.look calm) ?_ ?_, fun a => ?_,
    fun b => ⟨b.1, .stay⟩⟩
  · rintro a ⟨b, rest⟩ c r (s | ⟨rest', s⟩)
    · -- A self-move leaves the outcome alone.
      obtain ⟨d, s', rest'⟩ := outcome ends c
      cases one _ _ _ r rest (.first s s') rest'
      exact ⟨0, ⟨b, rest⟩, .stay, s', fun _ => rfl, fun ne => absurd (calm _ _ s) ne⟩
    · cases one _ _ _ r rest .stay rest'
      obtain ⟨d, s', rest''⟩ := outcome ends c
      obtain ⟨k, p, o⟩ := Mech.Play.one (M := rested M auto) (a := ⟨b, rest⟩) (b := ⟨d, rest''⟩)
        ⟨c, s, s'⟩
      have e : (rested M auto).look ⟨d, rest''⟩ = M.look c := s'.look calm
      rw [e] at o
      exact ⟨k, _, p, s', fun x => (o.resolve_right fun y => y.2 x).1,
        fun x => (o.resolve_left fun y => x y.2).1⟩
  · rintro a ⟨b, rest⟩ ⟨d, rest'⟩ r ⟨c, s, s'⟩
    have back : (eager M auto).Play a 0 b := r.play calm
    have step : (eager M auto).step b c := .inr ⟨rest, s⟩
    obtain ⟨k, p, o⟩ := Mech.Play.one step
    have e : (rested M auto).look ⟨d, rest'⟩ = M.look c := s'.look calm
    have q := (back.trans p).trans (s'.play calm)
    refine ⟨k, d, by simpa using q, .stay, fun x => ?_, fun x => ?_⟩
    · rw [e] at x
      exact (o.resolve_right fun y => y.2 x).1
    · rw [e] at x
      exact (o.resolve_left fun y => x y.2).1
  · obtain ⟨b, s, rest⟩ := outcome ends a
    exact ⟨⟨b, rest⟩, s⟩

end settle

end SpringHands

#print axioms SpringHands.hands_and_springs
#print axioms SpringHands.loads_both
#print axioms SpringHands.hands_row
#print axioms SpringHands.stays_small
#print axioms SpringHands.settling
