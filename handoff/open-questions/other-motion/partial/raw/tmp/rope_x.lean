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
What a rope with thickness and a fixed length adds to a puzzle.

Prepend `Motion.lean`.

A rope can lie in infinitely many shapes. This file asks what a puzzle gains from it.

What is proved:

* `finite_between`. Take a strict mechanism and a looser one that can do at least the same. Let the
  states of the strict one fall into finitely many cells, such that the looser one can pass between
  any two states of a cell without a visible change. Then a finite mechanism lies in between. It can
  do all that the strict one can do, and the looser one can do all that it can do. If the strict
  steps can be taken back, so can those of the finite one. For a rope in a closed room a little less
  thickness and a little more room are enough to find such cells. That geometric step is a written
  proof in `research/motion/thick_rope.md` and is not in Lean.
* `tolerant_small`. If the looser one does nothing new, the strict one plays like a finite one.
* `slack_needed`. Without the slack this fails. The example has corridors of every length.
* `ring_on_rope`. A ring on a rope that is pulled out of a hole plays exactly the finite connected
  puzzles that can be reversed and have no round tour. The rule that says where the rope fits does
  not matter for this, and a thick rope that fits once into each place is enough.
* `ropes_at_most`, `every_rope_counts` and `rope_memory`. In a room with at most d doors at each
  place a rope through L doors has at most (d + 1)^L states. If all places look different and the
  rope is thick, nothing with fewer states than the rope has can replace it. In a room with n posts
  in a row and 3 n + 1 places, a rope through 2 n doors needs at least 2^n states. `same_place` says
  that 2^n of them show the ring at the same place.
* `tied_rope`. Tie both ends of a rope and let it pass each of n posts above or below. The 2^n ropes
  have at most 5 n + 1 grid points each. No play turns one of them into another one, even if the
  rope may stretch without end and run through itself.

How the proof for the loops works. The rope remembers the way of the ring. The ring can go back only
by pulling the rope in. If a puzzle had a round tour, each of its positions would have two different
neighbors on the tour. At most one of them is where the rope came from. So the ring could always go
on to the other one and the rope would grow for ever, but it has a fixed length.

What was known. Ozawa (Ropelength-Filtered Knot Spaces, 2026, https://arxiv.org/abs/2604.17905)
studies all thick shapes of one closed knot up to a given length. Corollary 6.22 says that only
finitely many components stay apart after a little relaxation. Whether the number is finite without
relaxation is asked there as Question 6.28. Rooms, solid parts, signs and plays are not treated.
Kim, Bhattacharya and Kumar (Path Planning for a Tethered Mobile Robot,
https://www.lehigh.edu/~sub216/local-files/tethered_robot_ICRA14_a2c0f.pdf) search a graph whose
states are a place and the way of the cable. Their cable has no thickness, and they don't say which
graphs can arise. No earlier source for the exact theorem was found in a short search.

What is not covered. The ring stands on places and goes through doors. The rope is pulled in behind
it without friction, and it can't fold up in a corridor. In `tied_rope` the rope lies in a plane and
can't be lifted over a post. Curves in space, bending and the exact thickness are not in Lean.
-/

namespace ThickRope
open Motion

variable {P V K : Type}

/-! ### A rope with slack -/

/-- `N` can do whatever `M` can do. Every play of `M` is answered by a play of `N` that shows the
same and has the same number of changes, and this goes on for ever. -/
def Within (M N : Mech P) : Prop :=
  ∃ rel : M.State → N.State → Prop, (∀ s, ∃ t, rel s t) ∧ (∀ s t, rel s t → N.look t = M.look s) ∧
    ∀ s t k s', rel s t → M.Play s k s' → ∃ t', N.Play t k t' ∧ rel s' t'

theorem Within.trans {L M N : Mech P} : Within L M → Within M N → Within L N
  | ⟨r, a, b, c⟩, ⟨r', a', b', c'⟩ => by
    refine ⟨fun s u => ∃ t, r s t ∧ r' t u, ?_, ?_, ?_⟩
    · intro s
      obtain ⟨t, x⟩ := a s
      obtain ⟨u, y⟩ := a' t
      exact ⟨u, t, x, y⟩
    · intro s u ⟨t, x, y⟩
      exact (b' _ _ y).trans (b _ _ x)
    · intro s u k s' ⟨t, x, y⟩ p
      obtain ⟨t', q, x'⟩ := c _ _ _ _ x p
      obtain ⟨u', q', y'⟩ := c' _ _ _ _ y q
      exact ⟨u', q', t', x', y'⟩

theorem Within.of_alike {M N : Mech P} : Alike M N → Within M N
  | ⟨rel, h, l, _⟩ => ⟨rel, l, fun _ _ r => h.look r, fun _ _ _ _ r p => h.forth r p⟩

/-- `M` is a part of `N`. Its states are among the states of `N` and its steps are steps of `N`. -/
structure Inside (M N : Mech P) where
  to : M.State → N.State
  look : ∀ s, N.look (to s) = M.look s
  step : ∀ s t, M.step s t → N.step (to s) (to t)

theorem Inside.play {M N : Mech P} (i : Inside M N) {s t : M.State} {k : Nat}
    (p : M.Play s k t) : N.Play (i.to s) k (i.to t) := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih (i.step _ _ h) (by rw [i.look, i.look, e])
  | turn _ h e ih => exact .turn ih (i.step _ _ h) (by rw [i.look, i.look]; exact e)

theorem Inside.within {M N : Mech P} (i : Inside M N) : Within M N :=
  ⟨fun s t => t = i.to s, fun s => ⟨_, rfl⟩, fun s t e => by rw [e, i.look],
    fun s t k s' e p => ⟨_, by rw [e]; exact i.play p, rfl⟩⟩

/-- The states fall into cells. Two states of one cell are joined in the looser mechanism `N` by a
play that shows no change. -/
def Cells {M N : Mech P} (i : Inside M N) (cell : M.State → K) : Prop :=
  ∀ s t, cell s = cell t → N.Play (i.to s) 0 (i.to t)

/-- The mechanism whose states are the cells. -/
noncomputable def cells (M : Mech P) (cell : M.State → K) : Mech P where
  State := {k : K // ∃ s, cell s = k}
  step a b := ∃ s t, cell s = a.1 ∧ cell t = b.1 ∧ M.step s t
  look a := M.look a.2.choose

/-- A part of a listed type can be listed. -/
noncomputable def listed_part [Listed K] (q : K → Prop) : Listed {k : K // q k} where
  all := (Listed.all : List K).filterMap fun k =>
    letI := Classical.propDecidable (q k)
    if h : q k then some ⟨k, h⟩ else none
  complete := fun ⟨k, h⟩ => List.mem_filterMap.2 ⟨k, Listed.complete k, by simp only [dif_pos h]⟩

theorem listed_part_size [Listed K] (q : K → Prop) :
    (listed_part q).all.length ≤ size K := by
  unfold listed_part size
  exact List.length_filterMap_le _ _

/-- **With slack there is a finite mechanism in between.** Let the strict mechanism `M` be a part of
the looser mechanism `N`. Let its states fall into finitely many cells such that within a cell the
looser one can go from each state to each other one without a visible change. Then some `F` with at
most as many states as there are cells can do everything that `M` can do, and `N` can do everything
that `F` can do. If the steps of `M` can be taken back, so can those of `F`. -/
theorem finite_between {M N : Mech P} [Listed K] (i : Inside M N) (cell : M.State → K)
    (quiet : Cells i cell) :
    ∃ (F : Mech P) (l : Listed F.State), l.all.length ≤ size K ∧ Within M F ∧ Within F N ∧
      (M.Fair → F.Fair) := by
  have see : ∀ (s : M.State) (a : (cells M cell).State), cell s = a.1 →
      (cells M cell).look a = M.look s := by
    intro s a e
    have h := (quiet s _ (e.trans a.2.choose_spec.symm)).same rfl
    rw [i.look, i.look] at h
    exact h
  refine ⟨cells M cell, listed_part _, listed_part_size _, ?_, ?_, ?_⟩
  · refine ⟨fun s a => cell s = a.1, fun s => ⟨⟨_, s, rfl⟩, rfl⟩, see, ?_⟩
    intro s a k s' r p
    induction p with
    | stay => exact ⟨a, .stay, r⟩
    | @still k b c _ h e ih =>
      obtain ⟨t, q, r'⟩ := ih
      refine ⟨⟨_, c, rfl⟩, .still q ⟨b, c, r', rfl, h⟩ ?_, rfl⟩
      rw [see b t r', see c _ rfl, e]
    | @turn k b c _ h e ih =>
      obtain ⟨t, q, r'⟩ := ih
      refine ⟨⟨_, c, rfl⟩, .turn q ⟨b, c, r', rfl, h⟩ ?_, rfl⟩
      rw [see b t r', see c _ rfl]
      exact e
  · refine ⟨fun a t => ∃ s, cell s = a.1 ∧ t = i.to s, ?_, ?_, ?_⟩
    · intro a
      exact ⟨_, _, a.2.choose_spec, rfl⟩
    · intro a t ⟨s, e, e'⟩
      rw [e', i.look, see s a e]
    · intro a t k b ⟨s, e, e'⟩ p
      rw [e']
      induction p with
      | stay => exact ⟨_, .stay, s, e, rfl⟩
      | @still k b c _ h d ih =>
        obtain ⟨_, q, u, ub, rfl⟩ := ih
        obtain ⟨v, w, vb, wc, m⟩ := h
        have q := q.trans (quiet u v (ub.trans vb.symm))
        refine ⟨_, .still q (i.step _ _ m) ?_, w, wc, rfl⟩
        rw [i.look, i.look, ← see v b vb, ← see w c wc, d]
      | @turn k b c _ h d ih =>
        obtain ⟨_, q, u, ub, rfl⟩ := ih
        obtain ⟨v, w, vb, wc, m⟩ := h
        have q := q.trans (quiet u v (ub.trans vb.symm))
        refine ⟨_, .turn q (i.step _ _ m) ?_, w, wc, rfl⟩
        rw [i.look, i.look, ← see v b vb, ← see w c wc]
        exact d
  · intro fair a b ⟨s, t, x, y, h⟩
    exact ⟨t, s, y, x, fair _ _ h⟩

/-- **A mechanism that does not depend on the last bit of slack is finite.** If the looser mechanism
can do nothing new between two states of the strict one, then the strict one plays like a mechanism
with finitely many states. -/
theorem tolerant_small {M N : Mech P} [Listed K] (i : Inside M N) (cell : M.State → K)
    (quiet : Cells i cell) (robust : ∀ s t k, N.Play (i.to s) k (i.to t) → M.Play s k t) :
    M.Small := by
  have quiet' : ∀ s t, cell s = cell t → M.Play s 0 t := fun s t e => robust s t 0 (quiet s t e)
  have see : ∀ (s : M.State) (a : (cells M cell).State), cell s = a.1 →
      (cells M cell).look a = M.look s := by
    intro s a e
    exact (quiet' s _ (e.trans a.2.choose_spec.symm)).same rfl
  refine ⟨cells M cell, ⟨listed_part _⟩, fun s a => cell s = a.1, ?_, fun s => ⟨⟨_, s, rfl⟩, rfl⟩,
    fun a => ⟨_, a.2.choose_spec⟩⟩
  apply Match.of_steps
  · intro s a e
    exact see s a e
  · intro s a s' r h
    obtain ⟨k, p, c⟩ := Mech.Play.one (M := cells M cell) (a := a) (b := ⟨_, s', rfl⟩)
      ⟨s, s', r, rfl, h⟩
    refine ⟨k, _, p, rfl, ?_, ?_⟩
    · intro e
      rcases c with c | c
      · exact c.1
      · exact absurd (by rw [see s a r, see s' _ rfl, e]) c.2
    · intro e
      rcases c with c | c
      · exact absurd (by rw [← see s a r, ← c.2, see s' _ rfl]) e
      · exact c.1
  · intro s a b r h
    obtain ⟨v, w, va, wb, m⟩ := h
    obtain ⟨k, p, c⟩ := Mech.Play.one (M := M) m
    have q := (quiet' s v (r.trans va.symm)).trans p
    rw [Nat.zero_add] at q
    refine ⟨k, w, q, wb, ?_, ?_⟩
    · intro e
      rcases c with c | c
      · exact c.1
      · exact absurd (by rw [← see v a va, ← see w b wb, e]) c.2
    · intro e
      rcases c with c | c
      · exact absurd (by rw [see v a va, see w b wb, c.2]) e
      · exact c.1

/-- Corridor number `n` has the places 0 to 2 n + 2. -/
def corridors : Mech (Fin 3) where
  State := {s : Nat × Nat // s.2 ≤ 2 * s.1 + 2}
  step s t := s.1.1 = t.1.1 ∧ (t.1.2 = s.1.2 + 1 ∨ s.1.2 = t.1.2 + 1)
  look s := if s.1.2 = 2 * s.1.1 + 2 then 2 else if s.1.2 % 2 = 0 then 0 else 1

/-- The same corridors where one may also step through the walls to a place that looks the same. -/
def leaky : Mech (Fin 3) where
  State := corridors.State
  step s t := corridors.step s t ∨ corridors.look s = corridors.look t
  look := corridors.look

theorem corridors_near {s t : corridors.State} {k : Nat} (p : corridors.Play s k t) :
    t.1.1 = s.1.1 ∧ t.1.2 ≤ s.1.2 + k := by
  induction p with
  | stay => exact ⟨rfl, by omega⟩
  | @still k b c _ h look ih =>
    have e := look
    clear look
    obtain ⟨b, hb⟩ := b
    obtain ⟨c, hc⟩ := c
    obtain ⟨same, h⟩ := h
    simp only [corridors] at *
    refine ⟨by omega, ?_⟩
    rcases h with h | h
    · exfalso
      revert e
      split <;> split <;> (try split) <;> (try split) <;> first | omega | decide
    · omega
  | @turn k b c _ h _ ih =>
    obtain ⟨same, h⟩ := h
    exact ⟨by omega, by omega⟩

theorem corridors_far (n : Nat) : ∀ i (h : i ≤ 2 * n + 2),
    corridors.Play ⟨(n, 0), by simp⟩ i ⟨(n, i), h⟩
  | 0, _ => .stay
  | i + 1, h => by
    refine .turn (corridors_far n i (by omega)) ⟨rfl, .inl rfl⟩ ?_
    simp only [corridors]
    split <;> split <;> (try split) <;> (try split) <;> first | omega | decide

instance : Listed (Fin 3) := ⟨[0, 1, 2], by decide⟩

/-- **Without slack it can be infinite.** -/
theorem slack_needed : ∃ (M N : Mech (Fin 3)) (i : Inside M N), M.Fair ∧ N.Fair ∧
    Cells i M.look ∧ ¬ M.Small := by
  refine ⟨corridors, leaky, ⟨id, fun _ => rfl, fun _ _ h => .inl h⟩, ?_, ?_, ?_, ?_⟩
  · intro s t ⟨a, b⟩
    exact ⟨a.symm, b.symm⟩
  · intro s t h
    rcases h with ⟨a, b⟩ | h
    · exact .inl ⟨a.symm, b.symm⟩
    · exact .inr h.symm
  · intro s t e
    exact .still .stay (.inr e) e.symm
  · intro small
    obtain ⟨i, j, lt, rel, m, r⟩ := small.twins fun n => ⟨(n, 0), by simp⟩
    obtain ⟨t, p, r'⟩ := m.forth r (corridors_far i (2 * i + 2) (Nat.le_refl _))
    have near := corridors_near p
    have look := m.look r'
    obtain ⟨⟨t1, t2⟩, ht⟩ := t
    simp only [corridors] at near look
    rw [if_neg (by omega)] at look
    revert look
    split <;> simp

/-! ### A ring on a rope -/

/-- Whether the rope may run on to the next place, given the places where it lies already. -/
abbrev Law (V : Type) := V → List V → Prop

/-- The rope is so thick that each place has room for it once. -/
def Thick : Law V := fun w l => w ∉ l

/-- A rope that starts at `b` and lies along the listed places. The newest place comes first. -/
inductive Laid (door : V → V → Prop) (law : Law V) (b : V) : List V → Prop
  | start : Laid door law b [b]
  | pay {v w l} : Laid door law b (v :: l) → door v w → law w (v :: l) →
      Laid door law b (w :: v :: l)

/-- Places with doors between them, the hole where the rope comes in, and a sign at each place. -/
structure Room (V P : Type) where
  door : V → V → Prop
  both : ∀ v w, door v w → door w v
  hole : V
  sign : V → P

/-- **A ring on a rope.** The rope comes out of a hole and its other end is tied to the ring. It can
be pulled out until it runs through `L` doors. The ring takes the rope along to the next place, or
it goes back and the rope is pulled in behind it. One sees the sign at the place of the ring. -/
def tether (R : Room V P) (law : Law V) (L : Nat) : Mech P where
  State := {l : List V // Laid R.door law R.hole l ∧ l.length ≤ L + 1}
  step s t := (∃ w, t.1 = w :: s.1) ∨ ∃ w, s.1 = w :: t.1
  look s := R.sign (s.1.headD R.hole)

/-- Every move can be reversed. -/
def Reversible (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- Every position is reached from every other one. -/
def Connected (Z : Puzzle P) : Prop := ∀ p q, ∃ k, Z.Route p k q

/-- A round tour. It visits at least three positions, none of them twice, and then one more move
leads back to its start. -/
def Loop (Z : Puzzle P) : Prop :=
  ∃ b p l, Laid Z.move Thick b (p :: l) ∧ 2 ≤ l.length ∧ Z.move p b

section laid
variable {door : V → V → Prop} {law : Law V} {b : V}

theorem Laid.ne_nil {l : List V} (h : Laid door law b l) : l ≠ [] := by
  cases h <;> simp

/-- What is left when the rope is pulled in. -/
theorem Laid.suffix {n : List V} {v : V} : ∀ {m : List V}, Laid door law b (m ++ v :: n) →
    Laid door law b (v :: n)
  | [], h => h
  | [_], h => by cases h with | pay h _ _ => exact h
  | _ :: x :: m, h => by
    cases h with | pay h _ _ => exact Laid.suffix (m := x :: m) h

theorem Laid.nodup {l : List V} (h : Laid door Thick b l) : l.Nodup := by
  induction h with
  | start => simp
  | pay _ _ n ih => exact List.nodup_cons.2 ⟨n, ih⟩

/-- The part of a thick rope from one of its places on. -/
theorem Laid.prefix {n : List V} {v : V} : ∀ {m : List V}, Laid door Thick b (m ++ v :: n) →
    Laid door Thick v (m ++ [v])
  | [], _ => .start
  | [_], h => by
    cases h with
    | pay _ d n => exact .pay .start d fun h => n (by rw [List.mem_singleton.1 h]; simp)
  | _ :: x :: m, h => by
    cases h with
    | pay h d n =>
      refine .pay (Laid.prefix (m := x :: m) h) d fun h => n ?_
      have h : _ ∈ (x :: m) ++ [v] := h
      show _ ∈ (x :: m) ++ v :: _
      rcases List.mem_append.1 h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self _ _)

theorem Laid.last {l : List V} (h : Laid door law b l) : ∃ m, l = m ++ [b] := by
  induction h with
  | start => exact ⟨[], rfl⟩
  | @pay v w l _ _ _ ih =>
    obtain ⟨m, e⟩ := ih
    exact ⟨w :: m, by rw [e]; rfl⟩

theorem nodup_length {all : List V} : ∀ {l : List V}, l.Nodup → (∀ x ∈ l, x ∈ all) →
    l.length ≤ all.length := by
  intro l
  induction l generalizing all with
  | nil => intro _ _; exact Nat.zero_le _
  | cons x l ih =>
    intro n h
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    obtain ⟨s, t, e⟩ := List.append_of_mem (h x (List.mem_cons_self _ _))
    have := ih (all := s ++ t) n2 (by
      intro y hy
      have m := h y (List.mem_cons_of_mem _ hy)
      rw [e] at m
      rcases List.mem_append.1 m with m | m
      · exact List.mem_append_left _ m
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (m ▸ hy) n1
        · exact List.mem_append_right _ m)
    rw [e]
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

end laid

theorem tether_fair (R : Room V P) (law : Law V) (L : Nat) : (tether R law L).Fair :=
  fun _ _ h => h.symm

/-! #### A puzzle without a loop is a ring on a rope -/

/-- The puzzle itself as a room. -/
def Room.of (Z : Puzzle P) (rev : Reversible Z) (b : P) : Room P P := ⟨Z.move, rev, b, id⟩

theorem one_rope {Z : Puzzle P} [Listed P] (rev : Reversible Z) (con : Connected Z)
    (none : ¬ Loop Z) (b : P) : (tether (Room.of Z rev b) Thick (size P)).Is Z := by
  have short : ∀ l, Laid Z.move Thick b l → l.length ≤ size P + 1 := fun l h =>
    Nat.le_succ_of_le (nodup_length h.nodup fun x _ => Listed.complete x)
  constructor
  · intro p
    obtain ⟨k, r⟩ := con b p
    have : ∃ l, Laid Z.move Thick b (p :: l) := by
      induction r with
      | stay => exact ⟨[], .start⟩
      | @move _ q r _ m ih =>
        obtain ⟨l, h⟩ := ih
        by_cases old : r ∈ q :: l
        · obtain ⟨s, t, e⟩ := List.append_of_mem old
          rw [e] at h
          exact ⟨t, h.suffix⟩
        · exact ⟨_, .pay h m old⟩
    obtain ⟨l, h⟩ := this
    exact ⟨⟨p :: l, h, short _ h⟩, rfl⟩
  · intro s k q
    constructor
    · intro ⟨t, p, e⟩
      rw [← e]
      clear e
      have go : ∀ u v, (tether (Room.of Z rev b) Thick (size P)).step u v →
          Z.move ((tether (Room.of Z rev b) Thick (size P)).look u)
            ((tether (Room.of Z rev b) Thick (size P)).look v) := by
        have up : ∀ (u v : List P) w, Laid Z.move Thick b v → u ≠ [] → v = w :: u →
            Z.move (u.headD b) (v.headD b) := by
          intro u v w h ne e
          rw [e] at h ⊢
          cases h with
          | start => exact absurd rfl ne
          | pay _ d _ => exact d
        intro u v h
        rcases h with ⟨w, h⟩ | ⟨w, h⟩
        · exact up _ _ w v.2.1 u.2.1.ne_nil h
        · exact rev _ _ (up _ _ w u.2.1 v.2.1.ne_nil h)
      induction p with
      | stay => exact .stay
      | @still k b c _ h e _ =>
        exact absurd (go _ _ h) (by rw [e]; exact Z.changes _)
      | @turn k b c _ h _ ih => exact .move ih (go _ _ h)
    · intro r
      induction r with
      | stay => exact ⟨s, .stay, rfl⟩
      | @move k p q _ m ih =>
        obtain ⟨⟨t, h, len⟩, r, e⟩ := ih
        have diff : q ≠ p := fun x => Z.changes p (by rw [x] at m; exact m)
        obtain ⟨v, l, et⟩ := List.exists_cons_of_ne_nil h.ne_nil
        subst et
        have e : v = p := e
        subst e
        by_cases old : q ∈ v :: l
        · rcases List.mem_cons.1 old with old | old
          · exact absurd old diff
          · obtain ⟨a, c, el⟩ := List.append_of_mem old
            subst el
            cases a with
            | nil =>
              have h' : Laid Z.move Thick b (q :: c) := Laid.suffix (m := [v]) h
              exact ⟨⟨q :: c, h', short _ h'⟩, .turn r (.inr ⟨v, rfl⟩) diff, rfl⟩
            | cons x a =>
              refine absurd ⟨q, v, x :: a ++ [q], ?_, ?_, m⟩ none
              · exact Laid.prefix (m := v :: x :: a) h
              · simp
        · have h' : Laid Z.move Thick b (q :: v :: l) := .pay h m old
          exact ⟨⟨_, h', short _ h'⟩, .turn r (.inl ⟨q, rfl⟩) diff, rfl⟩

/-! #### A ring on a rope makes no round tour -/

section converse
variable {R : Room V P} {law : Law V} {L : Nat}

/-- The ring has just come to a new sign. -/
def Fresh (R : Room V P) : List V → Prop
  | v :: u :: _ => R.sign u ≠ R.sign v
  | _ => True

/-- Pulling in the rope while the sign stays the same. -/
theorem fresh_below : ∀ {l : List V} {v : V}, Laid R.door law R.hole (v :: l) →
    ∃ w m, Laid R.door law R.hole (w :: m) ∧ Fresh R (w :: m) ∧ R.sign w = R.sign v ∧
      m.length ≤ l.length
  | [], v, h => ⟨v, [], h, trivial, rfl, Nat.le_refl _⟩
  | u :: l, v, h => by
    by_cases e : R.sign u = R.sign v
    · obtain ⟨w, m, a, b, c, d⟩ := fresh_below (Laid.suffix (m := [v]) h)
      exact ⟨w, m, a, b, c.trans e, Nat.le_succ_of_le d⟩
    · exact ⟨v, u :: l, h, e, rfl, Nat.le_refl _⟩

/-- From a fresh place one move leads back to the sign before, and to other signs only with a longer
rope. -/
theorem longer {r : (tether R law L).State} {v : V} {m : List V} (er : r.1 = v :: m)
    (fresh : Fresh R (v :: m)) {q : P} (other : ∀ u n, m = u :: n → R.sign u ≠ q)
    {k : Nat} {t : (tether R law L).State} (p : (tether R law L).Play r k t) :
    (k = 0 → ∃ a, t.1 = a ++ v :: m ∧ ∀ x ∈ a, R.sign x = R.sign v) ∧
    (k = 1 → (tether R law L).look t = q → ∃ u n, Laid R.door law R.hole (u :: n) ∧
      n.length ≤ L ∧ Fresh R (u :: n) ∧ R.sign u = q ∧ m.length < n.length) := by
  induction p with
  | stay => exact ⟨fun _ => ⟨[], er, by simp⟩, fun h => absurd h (by decide)⟩
  | @still k b c _ h e ih =>
    refine ⟨fun zero => ?_, fun one look => ih.2 one (e ▸ look)⟩
    obtain ⟨a, eb, all⟩ := ih.1 zero
    rcases h with ⟨w, h⟩ | ⟨w, h⟩
    · refine ⟨w :: a, by rw [h, eb]; rfl, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · subst hx
        have e : R.sign (c.1.headD R.hole) = R.sign (b.1.headD R.hole) := e
        rw [h, eb] at e
        cases a with
        | nil => exact e
        | cons y a => exact e.trans (all y (List.mem_cons_self _ _))
      · exact all x hx
    · cases a with
      | cons y a =>
        rw [eb] at h
        exact ⟨a, (List.cons.inj h).2.symm, fun x hx => all x (List.mem_cons_of_mem _ hx)⟩
      | nil =>
        exfalso
        rw [eb] at h
        have h := (List.cons.inj h).2
        have e : R.sign (c.1.headD R.hole) = R.sign (b.1.headD R.hole) := e
        obtain ⟨u, n, ec⟩ := List.exists_cons_of_ne_nil c.2.1.ne_nil
        rw [eb, ec] at e
        rw [h, ec] at fresh
        exact fresh e
  | @turn k b c _ h e ih =>
    refine ⟨fun zero => absurd zero (Nat.succ_ne_zero _), fun one look => ?_⟩
    obtain ⟨a, eb, all⟩ := ih.1 (by omega)
    have e : R.sign (c.1.headD R.hole) ≠ R.sign (b.1.headD R.hole) := e
    have look : R.sign (c.1.headD R.hole) = q := look
    rcases h with ⟨w, h⟩ | ⟨w, h⟩
    · have hc := c.2
      rw [h] at hc e look
      obtain ⟨u, n, ebu⟩ := List.exists_cons_of_ne_nil b.2.1.ne_nil
      refine ⟨w, b.1, hc.1, by have := hc.2; simp only [List.length_cons] at this; omega, ?_,
        look, ?_⟩
      · rw [ebu] at e ⊢
        exact fun x => e x.symm
      · rw [eb]
        simp only [List.length_append, List.length_cons]
        omega
    · exfalso
      obtain ⟨u, n, ec⟩ := List.exists_cons_of_ne_nil c.2.1.ne_nil
      rw [eb] at h
      cases a with
      | nil =>
        have h := (List.cons.inj h).2
        rw [ec] at look h
        exact other u n h look
      | cons y a =>
        have h := (List.cons.inj h).2
        rw [← h, eb] at e
        cases a with
        | nil => exact e (all y (List.mem_cons_self _ _)).symm
        | cons z a =>
          exact e ((all z (by simp)).trans (all y (List.mem_cons_self _ _)).symm)

/-- Each position of a round tour has two different neighbors on it. -/
theorem two_ways {Z : Puzzle P} (rev : Reversible Z) {b p : P} {l : List P}
    (h : Laid Z.move Thick b (p :: l)) (long : 2 ≤ l.length) (back : Z.move p b) :
    ∀ x ∈ p :: l, ∃ y z, y ≠ z ∧ y ∈ p :: l ∧ z ∈ p :: l ∧ Z.move x y ∧ Z.move x z := by
  have step : ∀ {m n : List P} {x y : P}, Laid Z.move Thick b (m ++ x :: y :: n) → Z.move y x := by
    intro m n x y h
    have h := h.suffix
    cases h with | pay _ d _ => exact d
  intro x hx
  have nd := h.nodup
  obtain ⟨m, n, e⟩ := List.append_of_mem hx
  obtain ⟨f, ef⟩ := h.last
  have len := congrArg List.length e
  simp only [List.length_append, List.length_cons] at len
  rcases List.eq_nil_or_concat m with em | ⟨m', z, em⟩
  · subst em
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    match l, long with
    | y :: w :: l, _ =>
      have hb : b ∈ w :: l := by
        have : p :: y :: w :: l = f ++ [b] := ef
        match f, this with
        | [], this => simp at this
        | [_], this => simp at this
        | _ :: _ :: f, this =>
          simp only [List.cons_append, List.cons.injEq] at this
          rw [this.2.2]; simp
      refine ⟨y, b, ?_, by simp, ?_, rev _ _ (step (m := []) h), back⟩
      · intro ey
        have := (List.nodup_cons.1 (List.nodup_cons.1 nd).2).1
        exact this (ey ▸ hb)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  · rw [em] at e
    have e' : p :: l = m' ++ z :: x :: n := by rw [e]; simp
    have zx : Z.move x z := step (e' ▸ h)
    have zin : z ∈ p :: l := by rw [e']; simp
    cases n with
    | nil =>
      have xb : x = b := by
        rw [ef] at e'
        have : f ++ [b] = (m' ++ [z]) ++ [x] := by rw [e']; simp
        have := List.append_inj_right' this rfl
        simpa using this.symm
      refine ⟨z, p, ?_, zin, List.mem_cons_self _ _, zx, by rw [xb]; exact rev _ _ back⟩
      intro zp
      cases m' with
      | nil =>
        rw [em] at len
        simp at len
        omega
      | cons w m' =>
        have e'' := List.cons.inj e'
        exact (List.nodup_cons.1 nd).1 (by rw [← zp, e''.2]; simp)
    | cons y n =>
      refine ⟨z, y, ?_, zin, by rw [e]; simp, zx, rev _ _ (step (e ▸ h))⟩
      intro zy
      have := (List.nodup_cons.1 (Laid.suffix (e' ▸ h)).nodup).1
      exact this (by rw [zy]; simp)

/-- **The rope takes every round tour away.** -/
theorem no_loop {Z : Puzzle P} (is : (tether R law L).Is Z) (rev : Reversible Z) : ¬ Loop Z := by
  intro ⟨b, p, l, h, long, back⟩
  have two := two_ways rev h long back
  have climb : ∀ n, ∃ v m, Laid R.door law R.hole (v :: m) ∧ m.length ≤ L ∧ Fresh R (v :: m) ∧
      R.sign v ∈ p :: l ∧ n ≤ m.length := by
    intro n
    induction n with
    | zero =>
      obtain ⟨⟨s, hs, len⟩, e⟩ := is.shows p
      obtain ⟨v, m, rfl⟩ := List.exists_cons_of_ne_nil hs.ne_nil
      obtain ⟨w, m', a, b, c, d⟩ := fresh_below hs
      have e : R.sign v = p := e
      simp only [List.length_cons] at len
      exact ⟨w, m', a, by omega, b, by rw [c, e]; exact List.mem_cons_self _ _, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨v, m, a, len, fresh, on, le⟩ := ih
      obtain ⟨y, z, diff, hy, hz, my, mz⟩ := two _ on
      have : ∃ q, q ∈ p :: l ∧ Z.move (R.sign v) q ∧ ∀ u n, m = u :: n → R.sign u ≠ q := by
        cases m with
        | nil => exact ⟨y, hy, my, fun _ _ h => by cases h⟩
        | cons u m =>
          by_cases e : R.sign u = y
          · refine ⟨z, hz, mz, fun w n h => ?_⟩
            rw [← (List.cons.inj h).1, e]; exact diff
          · refine ⟨y, hy, my, fun w n h => ?_⟩
            rw [← (List.cons.inj h).1]; exact e
      obtain ⟨q, hq, mq, other⟩ := this
      obtain ⟨t, play, e⟩ := (is.same ⟨v :: m, a, by simpa using len⟩ 1 q).2
        (.move .stay mq)
      obtain ⟨u, n', a', b', c', d', e'⟩ := (longer rfl fresh other play).2 rfl e
      exact ⟨u, n', a', b', c', by rw [d']; exact hq, by omega⟩
  obtain ⟨_, m, _, len, _, _, le⟩ := climb (L + 1)
  omega

end converse

/-! #### How many ropes there are -/

/-- All ways in which the rope can lie, from lists of the next places. -/
def ways (next : V → List V) (b : V) : Nat → List (List V)
  | 0 => [[b]]
  | n + 1 => (ways next b n).bind fun l => l :: (next (l.headD b)).map (· :: l)

theorem ways_length (next : V → List V) (b : V) (d : Nat) (few : ∀ v, (next v).length ≤ d) :
    ∀ n, (ways next b n).length ≤ (d + 1) ^ n
  | 0 => by simp [ways]
  | n + 1 => by
    have go : ∀ (ls : List (List V)),
        (ls.bind fun l => l :: (next (l.headD b)).map (· :: l)).length ≤ ls.length * (d + 1) := by
      intro ls
      induction ls with
      | nil => simp
      | cons l ls ih =>
        have := few (l.headD b)
        simp only [List.bind_cons, List.length_append, List.length_cons, List.length_map,
          Nat.succ_mul] at ih ⊢
        omega
    exact Nat.le_trans (go _) (by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ (ways_length next b d few n))

theorem ways_complete {door : V → V → Prop} {law : Law V} {next : V → List V} {b : V}
    (all : ∀ v w, door v w → w ∈ next v) : ∀ n l, Laid door law b l → l.length ≤ n + 1 →
      l ∈ ways next b n
  | 0, _, h, le => by
    cases h with
    | start => exact List.mem_singleton.2 rfl
    | pay => simp at le
  | n + 1, _, h, le => by
    simp only [ways, List.mem_bind]
    cases h with
    | start =>
      exact ⟨[b], ways_complete (law := law) all n _ .start (by simp), List.mem_cons_self _ _⟩
    | @pay v w l h d _ =>
      refine ⟨v :: l, ways_complete all n _ h (by simpa using le), List.mem_cons_of_mem _ ?_⟩
      exact List.mem_map.2 ⟨w, all _ _ d, rfl⟩

/-- **A rope of length `L` has at most `(d + 1) ^ L` states** in a room with at most `d` doors at
each place. The room may have any number of places. -/
theorem ropes_at_most (R : Room V P) (law : Law V) (L d : Nat) (next : V → List V)
    (all : ∀ v w, R.door v w → w ∈ next v) (few : ∀ v, (next v).length ≤ d) :
    ∃ l : Listed (tether R law L).State, l.all.length ≤ (d + 1) ^ L := by
  letI := Classical.propDecidable
  refine ⟨⟨(ways next R.hole L).filterMap fun l =>
    if h : Laid R.door law R.hole l ∧ l.length ≤ L + 1 then some ⟨l, h⟩ else none, ?_⟩, ?_⟩
  · intro ⟨l, h⟩
    exact List.mem_filterMap.2 ⟨l, ways_complete all L l h.1 h.2, by simp only [dif_pos h]⟩
  · exact Nat.le_trans (List.length_filterMap_le _ _) (ways_length next _ d few L)

/-- A ring on a rope in a room with finitely many places has finitely many states. -/
theorem tether_listed [Listed V] (R : Room V P) (law : Law V) (L : Nat) :
    Nonempty (Listed (tether R law L).State) :=
  let ⟨l, _⟩ := ropes_at_most R law L (size V) (fun _ => Listed.all)
    (fun _ w _ => Listed.complete w) fun _ => Nat.le_refl _
  ⟨l⟩

/-! #### The exact theorem -/

theorem pull_in {R : Room V P} {law : Law V} {L : Nat} : ∀ (l : List V)
    (h : Laid R.door law R.hole l ∧ l.length ≤ L + 1),
    ∃ k, (tether R law L).Play ⟨l, h⟩ k ⟨[R.hole], .start, by simp⟩
  | [], h => absurd rfl h.1.ne_nil
  | [v], h => by
    obtain ⟨m, e⟩ := h.1.last
    have e : v = R.hole := by
      cases m with
      | nil => exact (List.cons.inj e).1
      | cons x m => simp at e
    subst e
    exact ⟨0, .stay⟩
  | v :: u :: l, h => by
    have h' : Laid R.door law R.hole (u :: l) ∧ (u :: l).length ≤ L + 1 :=
      ⟨Laid.suffix (m := [v]) h.1, Nat.le_trans (Nat.le_succ _) h.2⟩
    obtain ⟨k, p⟩ := pull_in (u :: l) h'
    obtain ⟨j, q, _⟩ := Mech.Play.one (M := tether R law L) (a := ⟨v :: u :: l, h⟩)
      (b := ⟨u :: l, h'⟩) (.inr ⟨v, rfl⟩)
    exact ⟨_, q.trans p⟩

/-- What a puzzle needs to be a ring on a rope. It has finitely many positions and at least one, its
moves can be reversed, all positions are joined, and there is no round tour. -/
structure Loopless (Z : Puzzle P) : Prop where
  finite : Nonempty (Listed P)
  some : Nonempty P
  reversible : Reversible Z
  connected : Connected Z
  free : ¬ Loop Z

/-- **Exactly the puzzles without a loop.** A puzzle is a ring on a rope in a room with finitely
many places if and only if it is finite, connected, reversible and without a round tour. This holds
for every law that says where the rope fits. A thick rope, that fits once into each place, is
already enough for all of them. -/
theorem ring_on_rope (Z : Puzzle P) :
    ((∃ (V : Type) (_ : Listed V) (R : Room V P) (law : Law V) (L : Nat),
      (tether R law L).Is Z) ↔ Loopless Z) ∧
    (Loopless Z → ∃ (V : Type) (_ : Listed V) (R : Room V P) (L : Nat),
      (tether R Thick L).Is Z) := by
  have thick : Loopless Z → ∃ (V : Type) (_ : Listed V) (R : Room V P) (L : Nat),
      (tether R Thick L).Is Z := by
    intro ⟨⟨fin⟩, ⟨b⟩, rev, con, free⟩
    exact ⟨P, fin, Room.of Z rev b, size P, one_rope rev con free b⟩
  refine ⟨⟨?_, fun h => ?_⟩, thick⟩
  · intro ⟨V, fin, R, law, L, is⟩
    have rev : Reversible Z := by
      intro p q m
      obtain ⟨s, e⟩ := is.shows p
      obtain ⟨t, play, e'⟩ := (is.same s 1 q).2 (by rw [e]; exact .move .stay m)
      have r := (is.same t 1 p).1 ⟨s, play.back (tether_fair R law L), e⟩
      rw [e'] at r
      cases r with | move r m => cases r with | stay => exact m
    obtain ⟨l⟩ := tether_listed R law L
    refine ⟨⟨⟨l.all.map (tether R law L).look, fun p => ?_⟩⟩, ⟨R.sign R.hole⟩, rev, ?_,
      no_loop is rev⟩
    · obtain ⟨s, e⟩ := is.shows p
      exact List.mem_map.2 ⟨s, l.complete s, e⟩
    · intro p q
      obtain ⟨⟨s, hs⟩, e⟩ := is.shows p
      obtain ⟨⟨t, ht⟩, e'⟩ := is.shows q
      obtain ⟨j, a⟩ := pull_in s hs
      obtain ⟨k, b⟩ := pull_in t ht
      refine ⟨_, e ▸ (is.same _ _ _).1 ⟨_, a.trans (b.back (tether_fair R law L)), e'⟩⟩
  · obtain ⟨V, fin, R, L, is⟩ := thick h
    exact ⟨V, fin, R, Thick, L, is⟩

/-! #### How much a rope remembers -/

section clear
variable {R : Room V V} {L : Nat}

theorem always_turns (clear : R.sign = id) {s t : (tether R Thick L).State}
    (h : (tether R Thick L).step s t) :
    (tether R Thick L).look t ≠ (tether R Thick L).look s := by
  have up : ∀ (a b : List V) w, Laid R.door Thick R.hole a → Laid R.door Thick R.hole b →
      b = w :: a → b.headD R.hole ≠ a.headD R.hole := by
    intro a b w ha hb e
    rw [e] at hb ⊢
    obtain ⟨u, l, ea⟩ := List.exists_cons_of_ne_nil ha.ne_nil
    subst ea
    cases hb with
    | pay _ _ n => exact fun x => n (by rw [show w = u from x]; exact List.mem_cons_self _ _)
  simp only [tether, clear, id]
  rcases h with ⟨w, h⟩ | ⟨w, h⟩
  · exact up _ _ w s.2.1 t.2.1 h
  · exact (up _ _ w t.2.1 s.2.1 h).symm

theorem play_length (clear : R.sign = id) {s t : (tether R Thick L).State} {k : Nat}
    (p : (tether R Thick L).Play s k t) :
    s.1.length ≤ t.1.length + k ∧ (k = 0 → s = t) ∧ (k = 1 → (tether R Thick L).step s t) := by
  induction p with
  | stay => exact ⟨Nat.le_refl _, fun _ => rfl, fun h => absurd h (by decide)⟩
  | still _ h e _ => exact absurd e (always_turns clear h)
  | @turn k b c _ h _ ih =>
    refine ⟨?_, fun h => absurd h (Nat.succ_ne_zero _), fun one => ?_⟩
    · have := ih.1
      rcases h with ⟨w, h⟩ | ⟨w, h⟩
      · rw [h, List.length_cons]; omega
      · rw [h, List.length_cons] at this; omega
    · rw [ih.2.1 (by omega)]; exact h

/-- Only the rope that is pulled in ends at the hole. -/
theorem home_length (clear : R.sign = id) {s : (tether R Thick L).State}
    (h : (tether R Thick L).look s = R.hole) : s.1.length = 1 := by
  obtain ⟨⟨s, hs, _⟩, e⟩ : {x // x = s} := ⟨s, rfl⟩
  subst e
  simp only [tether, clear, id] at h
  obtain ⟨m, e⟩ := hs.last
  cases m with
  | nil => show s.length = 1; rw [e]; rfl
  | cons x m =>
    exfalso
    have nd := hs.nodup
    rw [e] at nd h
    have h : x = R.hole := h
    exact (List.nodup_cons.1 nd).1 (by rw [h]; simp)

theorem pull_exact (clear : R.sign = id) : ∀ (l : List V)
    (h : Laid R.door Thick R.hole l ∧ l.length ≤ L + 1),
    (tether R Thick L).Play ⟨l, h⟩ (l.length - 1) ⟨[R.hole], .start, by simp⟩
  | [], h => absurd rfl h.1.ne_nil
  | [v], h => by
    obtain ⟨m, e⟩ := h.1.last
    have e : v = R.hole := by
      cases m with
      | nil => exact (List.cons.inj e).1
      | cons x m => simp at e
    subst e
    exact .stay
  | v :: u :: l, h => by
    have h' : Laid R.door Thick R.hole (u :: l) ∧ (u :: l).length ≤ L + 1 :=
      ⟨Laid.suffix (m := [v]) h.1, Nat.le_trans (Nat.le_succ _) h.2⟩
    have st : (tether R Thick L).step ⟨v :: u :: l, h⟩ ⟨u :: l, h'⟩ := .inr ⟨v, rfl⟩
    have q := (Mech.Play.turn (M := tether R Thick L) .stay st (always_turns clear st)).trans
      (pull_exact clear (u :: l) h')
    have e : 0 + 1 + ((u :: l).length - 1) = (v :: u :: l).length - 1 := by
      simp only [List.length_cons]; omega
    rwa [e] at q

/-- With a thick rope in a room where all signs differ, the way the rope lies can be found out. Two
different ropes are never twins. -/
theorem twins_eq (clear : R.sign = id) : ∀ (n : Nat) (s t : (tether R Thick L).State),
    s.1.length = n → Twins (tether R Thick L) s t → s = t := by
  have le : ∀ (M : Mech V) (_ : M = tether R Thick L) (s t : (tether R Thick L).State),
      Twins (tether R Thick L) s t → t.1.length ≤ s.1.length := by
    intro _ _ s t ⟨rel, m, r⟩
    obtain ⟨t', q, r'⟩ := m.forth r (pull_exact clear s.1 s.2)
    have one := home_length clear ((m.look r').trans (by simp only [tether, clear, id]; rfl))
    have := (play_length clear q).1
    have pos := List.length_pos.2 s.2.1.ne_nil
    omega
  have same : ∀ (s t : (tether R Thick L).State), Twins (tether R Thick L) s t →
      t.1.length = s.1.length := fun s t h =>
    Nat.le_antisymm (le _ rfl s t h) (le _ rfl t s (let ⟨_, m, r⟩ := h; ⟨_, m.symm, r⟩))
  intro n
  induction n with
  | zero => intro s _ h; exact absurd (List.length_eq_zero.1 h) s.2.1.ne_nil
  | succ n ih =>
    intro s t h tw
    have len := same s t tw
    obtain ⟨rel, m, r⟩ := tw
    have look := m.look r
    obtain ⟨⟨s, hs⟩, es⟩ : {x // x = s} := ⟨s, rfl⟩
    obtain ⟨⟨t, ht⟩, et⟩ : {x // x = t} := ⟨t, rfl⟩
    subst es
    subst et
    simp only [tether, clear, id] at look
    match s, hs, t, ht, h, len, look, r with
    | [], hs, _, _, _, _, _, _ => exact absurd rfl hs.1.ne_nil
    | _, _, [], ht, _, _, _, _ => exact absurd rfl ht.1.ne_nil
    | [v], _, [w], _, _, _, look, _ =>
      have look : w = v := look
      subst look; rfl
    | [_], _, _ :: _ :: _, _, _, len, _, _ => simp at len
    | _ :: _ :: _, _, [_], _, _, len, _, _ => simp at len
    | v :: u :: l, hs, w :: x :: k, ht, h, len, look, r =>
      have look : w = v := look
      have h' : Laid R.door Thick R.hole (u :: l) ∧ (u :: l).length ≤ L + 1 :=
        ⟨Laid.suffix (m := [v]) hs.1, Nat.le_trans (Nat.le_succ _) hs.2⟩
      have st : (tether R Thick L).step ⟨v :: u :: l, hs⟩ ⟨u :: l, h'⟩ := .inr ⟨v, rfl⟩
      obtain ⟨t', q, r'⟩ := m.forth r (.turn .stay st (always_turns clear st))
      have same' := same _ _ ⟨rel, m, r'⟩
      have e := ih _ t' (by simpa using h) ⟨rel, m, r'⟩
      have st' := (play_length clear q).2.2 rfl
      simp only [List.length_cons] at len same'
      rcases st' with ⟨y, st'⟩ | ⟨y, st'⟩
      · have := congrArg List.length st'
        simp only [List.length_cons] at this
        omega
      · rw [← e] at st'
        apply Subtype.ext
        show v :: u :: l = w :: x :: k
        have := (List.cons.inj st').2
        rw [look, this]

/-- **A rope can't be replaced by fewer states than it has.** Whatever plays like a ring on a thick
rope in a room where every place shows its own sign has at least as many states as there are ways
for the rope to lie. -/
theorem every_rope_counts (clear : R.sign = id) (F : Mech V) (fin : Listed F.State)
    (like : Alike (tether R Thick L) F) (ropes : List (List V)) (diff : ropes.Nodup)
    (laid : ∀ l ∈ ropes, Laid R.door Thick R.hole l ∧ l.length ≤ L + 1) :
    ropes.length ≤ fin.all.length := by
  obtain ⟨rel, m, tot, _⟩ := like
  have go : ∀ (ropes : List (List V)) (all : List F.State), ropes.Nodup →
      (∀ l ∈ ropes, ∃ (h : Laid R.door Thick R.hole l ∧ l.length ≤ L + 1) (f : F.State),
        f ∈ all ∧ rel ⟨l, h⟩ f) → ropes.length ≤ all.length := by
    intro ropes
    induction ropes with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons l ropes ih =>
      intro all nd h
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
      obtain ⟨hl, f, hf, rf⟩ := h l (List.mem_cons_self _ _)
      obtain ⟨a, b, e⟩ := List.append_of_mem hf
      have := ih (a ++ b) n2 (by
        intro l' hl'
        obtain ⟨hk, g, hg, rg⟩ := h l' (List.mem_cons_of_mem _ hl')
        refine ⟨hk, g, ?_, rg⟩
        rw [e] at hg
        rcases List.mem_append.1 hg with hg | hg
        · exact List.mem_append_left _ hg
        · rcases List.mem_cons.1 hg with hg | hg
          · exfalso
            subst hg
            have := twins_eq clear _ _ _ rfl ⟨_, m.trans m.symm, g, rf, rg⟩
            exact n1 (by rw [show l = l' from congrArg Subtype.val this]; exact hl')
          · exact List.mem_append_right _ hg)
      rw [e]
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
  exact go ropes fin.all diff fun l h =>
    ⟨laid l h, (tot ⟨l, laid l h⟩).choose, fin.complete _, (tot ⟨l, laid l h⟩).choose_spec⟩

end clear

/-! #### A row of posts -/

/-- One half of the doors in the row of posts. The places 0, 3, 6 and so on are in the row. Post
number `i` stands between place `3 i` and place `3 i + 3`. Place `3 i + 1` is on its left side and
place `3 i + 2` on its right side. -/
def Half (a b : Nat) : Prop :=
  (a % 3 = 0 ∧ (b = a + 1 ∨ b = a + 2)) ∨ (a % 3 = 1 ∧ b = a + 2) ∨ (a % 3 = 2 ∧ b = a + 1)

/-- The room with `n` posts in a row. It has `3 n + 1` places and each one shows its own sign. -/
def posts (n : Nat) : Room (Fin (3 * n + 1)) (Fin (3 * n + 1)) where
  door v w := Half v.1 w.1 ∨ Half w.1 v.1
  both _ _ h := h.symm
  hole := ⟨0, by omega⟩
  sign := id

/-- At most four doors lead away from a place. -/
def nearby (n : Nat) (v : Fin (3 * n + 1)) : List (Fin (3 * n + 1)) :=
  [v.1 + 1, v.1 + 2, v.1 - 1, v.1 - 2].filterMap fun w =>
    if h : w < 3 * n + 1 then some ⟨w, h⟩ else none

/-- The ropes that run past the first `k` posts, each of them on the left or on the right. -/
def lanes (n : Nat) : (k : Nat) → k ≤ n → List (List (Fin (3 * n + 1)))
  | 0, _ => [[⟨0, by omega⟩]]
  | k + 1, h => (lanes n k (by omega)).bind fun l =>
      [⟨3 * k + 3, by omega⟩ :: ⟨3 * k + 1, by omega⟩ :: l,
       ⟨3 * k + 3, by omega⟩ :: ⟨3 * k + 2, by omega⟩ :: l]

theorem bind_two {α : Type} (a b c : α) (ne : b ≠ c) : ∀ ls : List (List α),
    (ls.bind fun l => [a :: b :: l, a :: c :: l]).length = 2 * ls.length ∧
    (ls.Nodup → (ls.bind fun l => [a :: b :: l, a :: c :: l]).Nodup)
  | [] => by simp
  | l :: ls => by
    obtain ⟨len, nd⟩ := bind_two a b c ne ls
    have out : ∀ d, l ∉ ls → a :: d :: l ∉ ls.bind fun l => [a :: b :: l, a :: c :: l] := by
      intro d n h
      obtain ⟨l', hl, h⟩ := List.mem_bind.1 h
      rcases List.mem_cons.1 h with h | h
      · exact n (by rw [(List.cons.inj (List.cons.inj h).2).2]; exact hl)
      · rw [(List.cons.inj (List.cons.inj (List.mem_singleton.1 h)).2).2] at n
        exact n hl
    constructor
    · simp only [List.bind_cons, List.length_append, len, List.length_cons, List.length_nil]
      omega
    · intro h
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 h
      show (_ :: _ :: _).Nodup
      refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨out c n1, nd n2⟩⟩
      rcases List.mem_cons.1 h with h | h
      · exact ne (List.cons.inj (List.cons.inj h).2).1
      · exact out b n1 h

theorem lanes_count (n : Nat) : ∀ k h, (lanes n k h).length = 2 ^ k ∧ (lanes n k h).Nodup
  | 0, _ => by simp [lanes]
  | k + 1, h => by
    obtain ⟨len, nd⟩ := lanes_count n k (by omega)
    obtain ⟨len', nd'⟩ := bind_two (⟨3 * k + 3, by omega⟩ : Fin (3 * n + 1)) ⟨3 * k + 1, by omega⟩
      ⟨3 * k + 2, by omega⟩ (by simp) (lanes n k (by omega))
    exact ⟨by rw [lanes, len', len, Nat.pow_succ, Nat.mul_comm], nd' nd⟩

theorem lanes_laid (n : Nat) : ∀ k h, ∀ l ∈ lanes n k h,
    Laid (posts n).door Thick (posts n).hole l ∧ l.length = 2 * k + 1 ∧
      (∃ m, l = ⟨3 * k, by omega⟩ :: m) ∧ ∀ x ∈ l, x.1 ≤ 3 * k
  | 0, _, l, hl => by
    rw [List.mem_singleton.1 hl]
    refine ⟨.start, rfl, ⟨[], rfl⟩, fun x hx => ?_⟩
    rw [List.mem_singleton.1 hx]
    exact Nat.le_refl _
  | k + 1, h, l, hl => by
    obtain ⟨l', hl', e⟩ := List.mem_bind.1 hl
    obtain ⟨laid, len, ⟨m, top⟩, low⟩ := lanes_laid n k (by omega) l' hl'
    have go : ∀ (d : Nat) (hd : d = 3 * k + 1 ∨ d = 3 * k + 2),
        l = ⟨3 * k + 3, by omega⟩ :: ⟨d, by omega⟩ :: l' →
        Laid (posts n).door Thick (posts n).hole l ∧ l.length = 2 * (k + 1) + 1 ∧
          (∃ m, l = ⟨3 * (k + 1), by omega⟩ :: m) ∧ ∀ x ∈ l, x.1 ≤ 3 * (k + 1) := by
      intro d hd e
      refine ⟨?_, ?_, ⟨_, e⟩, ?_⟩
      · rw [e]
        refine .pay ?_ ?_ ?_
        · rw [top] at laid ⊢
          refine .pay laid (.inl ?_) ?_
          · show Half (3 * k) d
            exact .inl ⟨by omega, by omega⟩
          · rw [← top]
            intro h
            have := low _ h
            simp only at this
            omega
        · refine .inl ?_
          show Half d (3 * k + 3)
          unfold Half
          omega
        · intro h
          rcases List.mem_cons.1 h with h | h
          · have := congrArg Fin.val h
            simp only at this
            omega
          · have := low _ h
            simp only at this
            omega
      · rw [e]
        simp only [List.length_cons, len]
        omega
      · intro x hx
        rw [e] at hx
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]; exact Nat.le_refl _
        · rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]; simp only; omega
          · have := low _ hx
            omega
    rcases List.mem_cons.1 e with e | e
    · exact go _ (.inl rfl) e
    · exact go _ (.inr rfl) (List.mem_singleton.1 e)

/-- **One rope remembers one bit for each post.** Take the room with `n` posts in a row, `3 n + 1`
places and at most four doors at each place, and a ring on a thick rope that runs through `2 n`
doors. Whatever plays like this ring has at least `2 ^ n` states. Some finite mechanism with at most
`5 ^ (2 n)` states does it. -/
theorem rope_memory (n : Nat) :
    (∀ (F : Mech (Fin (3 * n + 1))) (fin : Listed F.State),
      Alike (tether (posts n) Thick (2 * n)) F → 2 ^ n ≤ fin.all.length) ∧
    (∃ (F : Mech (Fin (3 * n + 1))) (fin : Listed F.State),
      Alike (tether (posts n) Thick (2 * n)) F ∧ fin.all.length ≤ 5 ^ (2 * n)) := by
  constructor
  · intro F fin like
    obtain ⟨len, nd⟩ := lanes_count n n (Nat.le_refl _)
    rw [← len]
    refine every_rope_counts rfl F fin like _ nd fun l hl => ?_
    obtain ⟨a, b, _⟩ := lanes_laid n n (Nat.le_refl _) l hl
    exact ⟨a, by omega⟩
  · obtain ⟨fin, le⟩ := ropes_at_most (posts n) Thick (2 * n) 4 (nearby n) (by
      intro v w h
      have h : Half v.1 w.1 ∨ Half w.1 v.1 := h
      unfold Half at h
      refine List.mem_filterMap.2 ⟨w.1, ?_, by rw [dif_pos w.2]⟩
      simp only [List.mem_cons, List.mem_singleton]
      omega) (fun v => List.length_filterMap_le _ _)
    exact ⟨_, fin, Alike.refl _, le⟩

/-- The same with the ring at the far end of the row all the time. There are `2 ^ n` states that
look alike, and no two of them are twins. -/
theorem same_place (n : Nat) : ∃ ropes : List (tether (posts n) Thick (2 * n)).State,
    ropes.length = 2 ^ n ∧ ropes.Nodup ∧
      (∀ s ∈ ropes, (tether (posts n) Thick (2 * n)).look s = ⟨3 * n, by omega⟩) ∧
      ∀ s ∈ ropes, ∀ t ∈ ropes, s ≠ t → ¬ Twins (tether (posts n) Thick (2 * n)) s t := by
  obtain ⟨len, nd⟩ := lanes_count n n (Nat.le_refl _)
  have laid := lanes_laid n n (Nat.le_refl _)
  have go : ∀ ls : List (List (Fin (3 * n + 1))), ls.Nodup → (∀ l ∈ ls, l ∈ lanes n n
      (Nat.le_refl _)) → ∃ ropes : List (tether (posts n) Thick (2 * n)).State,
      ropes.map Subtype.val = ls := by
    intro ls
    induction ls with
    | nil => intro _ _; exact ⟨[], rfl⟩
    | cons l ls ih =>
      intro nd h
      obtain ⟨r, e⟩ := ih (List.nodup_cons.1 nd).2 fun l hl => h l (List.mem_cons_of_mem _ hl)
      have hl := laid l (h l (List.mem_cons_self _ _))
      exact ⟨⟨l, hl.1, by omega⟩ :: r, by simp [e]⟩
  obtain ⟨ropes, e⟩ := go _ nd fun _ h => h
  have mem : ∀ s ∈ ropes, s.1 ∈ lanes n n (Nat.le_refl _) := fun s hs => by
    rw [← e]; exact List.mem_map_of_mem _ hs
  refine ⟨ropes, by rw [← len, ← e, List.length_map], ?_, ?_, ?_⟩
  · rw [← e] at nd
    clear len laid go e mem
    induction ropes with
    | nil => exact List.Pairwise.nil
    | cons s r ih =>
      obtain ⟨a, b⟩ := List.nodup_cons.1 nd
      exact List.nodup_cons.2 ⟨fun h => a (List.mem_map_of_mem _ h), ih b⟩
  · intro s hs
    obtain ⟨_, _, ⟨m, top⟩, _⟩ := laid _ (mem s hs)
    simp only [tether]
    rw [top]
    rfl
  · intro s _ t _ ne tw
    exact ne (twins_eq rfl _ s t rfl tw)

/-! ### A rope with both ends tied -/

/-- The moves of a ghost rope on a square grid. It may stretch, touch itself and run through itself,
but it can't run through a post. Post number `i` fills the square with the lower left corner
`(3 i, 0)`. A rope is the list of its grid points. It may grow or lose a spike, and it may jump over
a square without a post. The tip of a spike may be anywhere. Its two ends stay where they are. -/
inductive Slip (n : Nat) : List (Int × Int) → List (Int × Int) → Prop
  | spike (a b : List (Int × Int)) (u v : Int × Int) : Slip n (a ++ u :: b) (a ++ u :: v :: u :: b)
  | jump (a b : List (Int × Int)) (x y x' y' : Int) : (x' = x + 1 ∨ x = x' + 1) →
      (y' = y + 1 ∨ y = y' + 1) → (∀ i : Nat, i < n → ¬ (min x x' = 3 * i ∧ min y y' = 0)) →
      Slip n (a ++ (x, y) :: (x', y) :: (x', y') :: b) (a ++ (x, y) :: (x, y') :: (x', y') :: b)

/-- The ghost rope as a mechanism. Nothing is shown. -/
def ghost (n : Nat) : Mech Unit where
  State := List (Int × Int)
  step s t := Slip n s t ∨ Slip n t s
  look _ := ()

/-- How one step of the rope crosses the line that runs straight up from the post at `p`. -/
def cross (p : Int) (u v : Int × Int) : Int :=
  if u.2 = v.2 ∧ 1 ≤ u.2 then
    if v.1 = p ∧ u.1 = p + 1 then 1 else if v.1 = p + 1 ∧ u.1 = p then -1 else 0
  else 0

theorem cross_upright {p x y y' : Int} (h : y ≠ y') : cross p (x, y) (x, y') = 0 :=
  if_neg fun c => h c.1

theorem cross_low {p x x' y y' : Int} (h : y < 1) : cross p (x, y) (x', y') = 0 :=
  if_neg fun c => absurd c.2 (by simp only; omega)

theorem cross_aside {p x x' y y' : Int} (h : ¬ (x' = p ∧ x = p + 1)) (h' : ¬ (x' = p + 1 ∧ x = p)) :
    cross p (x, y) (x', y') = 0 := by
  simp only [cross]
  rw [if_neg h, if_neg h', ite_self]

theorem cross_high {p x x' y y' : Int} (h : 1 ≤ y) (h' : 1 ≤ y') :
    cross p (x, y) (x', y) = cross p (x, y') (x', y') := by
  simp [cross, h, h']

/-- How often the rope passes above the post, counted with its direction. -/
def above (p : Int) : List (Int × Int) → Int
  | u :: v :: l => cross p u v + above p (v :: l)
  | _ => 0

theorem above_split (p : Int) (u : Int × Int) (b : List (Int × Int)) : ∀ a,
    above p (a ++ u :: b) = above p (a ++ [u]) + above p (u :: b)
  | [] => by simp [above]
  | [x] => by simp [above]
  | x :: y :: a => by
    have h : above p (y :: (a ++ u :: b)) = above p (y :: (a ++ [u])) + above p (u :: b) :=
      above_split p u b (y :: a)
    show cross p x y + above p (y :: (a ++ u :: b)) =
      cross p x y + above p (y :: (a ++ [u])) + above p (u :: b)
    rw [h, Int.add_assoc]

theorem above_slip {n : Nat} {s t : List (Int × Int)} (h : Slip n s t) (i : Nat) (hi : i < n) :
    above (3 * i) s = above (3 * i) t := by
  cases h with
  | spike a b u v =>
    rw [above_split _ u b, above_split _ u (v :: u :: b)]
    have : cross (3 * i) u v + cross (3 * i) v u = 0 := by
      unfold cross
      repeat' split
      all_goals omega
    simp only [above]
    omega
  | jump a b x y x' y' hx hy free =>
    rw [above_split _ _ ((x', y) :: _), above_split _ _ ((x, y') :: _)]
    have free := free i hi
    have flat : cross (3 * i) (x, y) (x', y) = cross (3 * i) (x, y') (x', y') := by
      by_cases h : 1 ≤ y
      · by_cases h' : 1 ≤ y'
        · exact cross_high h h'
        · rw [Int.min_def, Int.min_def] at free
          split at free <;> split at free <;>
            rw [cross_aside (by omega) (by omega), cross_aside (by omega) (by omega)]
      · by_cases h' : 1 ≤ y'
        · rw [Int.min_def, Int.min_def] at free
          split at free <;> split at free <;>
            rw [cross_aside (by omega) (by omega), cross_aside (by omega) (by omega)]
        · rw [cross_low (by omega), cross_low (by omega)]
    have : cross (3 * i) (x', y) (x', y') = 0 := cross_upright (by omega)
    have : cross (3 * i) (x, y) (x, y') = 0 := cross_upright (by omega)
    simp only [above]
    omega

theorem above_play {n : Nat} {s t : (ghost n).State} {k : Nat} (p : (ghost n).Play s k t)
    (i : Nat) (hi : i < n) : above (3 * i) s = above (3 * i) t := by
  induction p with
  | stay => rfl
  | still _ h _ ih | turn _ h _ ih =>
    rcases h with h | h
    · exact ih.trans (above_slip h i hi)
    · exact ih.trans (above_slip h i hi).symm

/-- Two grid points side by side. -/
def Side (u v : Int × Int) : Prop :=
  (u.1 = v.1 ∧ (u.2 = v.2 + 1 ∨ v.2 = u.2 + 1)) ∨ (u.2 = v.2 ∧ (u.1 = v.1 + 1 ∨ v.1 = u.1 + 1))

/-- A real rope on the grid runs from point to neighboring point and meets no point twice. -/
inductive Real (u : Int × Int) : List (Int × Int) → Prop
  | start : Real u [u]
  | on {v w l} : Real u (v :: l) → Side w v → w ∉ v :: l → Real u (w :: v :: l)

/-- The rope that passes each post above or below. -/
def weave : List Bool → List (Int × Int)
  | [] => [(0, 0)]
  | true :: bs => (3 * bs.length + 3, 0) :: (3 * bs.length + 2, 0) :: (3 * bs.length + 1, 0) ::
      (3 * bs.length + 1, 1) :: (3 * bs.length, 1) :: weave bs
  | false :: bs => (3 * bs.length + 3, 0) :: (3 * bs.length + 2, 0) :: (3 * bs.length + 1, 0) ::
      weave bs

theorem weave_real : ∀ bs : List Bool, Real (0, 0) (weave bs) ∧
    (∃ l, weave bs = (3 * (bs.length : Int), 0) :: l) ∧ (weave bs).length ≤ 5 * bs.length + 1 ∧
    ∀ x y, (x, y) ∈ weave bs → x ≤ 3 * bs.length ∧ (x = 3 * bs.length → y = 0)
  | [] => by
    refine ⟨.start, ⟨[], rfl⟩, Nat.le_refl _, fun x y h => ?_⟩
    simp only [weave, List.mem_singleton, Prod.mk.injEq] at h
    simp only [List.length_nil]
    omega
  | b :: bs => by
    obtain ⟨r, ⟨l, top⟩, len, low⟩ := weave_real bs
    have no : ∀ x y : Int, (3 * (bs.length : Int) < x ∨ x = 3 * bs.length ∧ y ≠ 0) →
        (x, y) ∉ weave bs := by
      intro x y h m
      have := low x y m
      omega
    have n1 := no (3 * bs.length) 1 (.inr ⟨rfl, by decide⟩)
    have n2 := no (3 * bs.length + 1) 1 (.inl (by omega))
    have n3 := no (3 * bs.length + 1) 0 (.inl (by omega))
    have n4 := no (3 * bs.length + 2) 0 (.inl (by omega))
    have n5 := no (3 * bs.length + 3) 0 (.inl (by omega))
    have first : ∀ u : Int × Int, Side u (3 * (bs.length : Int), 0) → u ∉ weave bs →
        Real (0, 0) (u :: weave bs) := by
      intro u d n
      rw [top] at r n ⊢
      exact .on r d n
    cases b with
    | true =>
      refine ⟨?_, ⟨_, rfl⟩, ?_, ?_⟩
      · refine .on (.on (.on (.on (first _ ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
        all_goals try simp only [Side, List.mem_cons, Prod.mk.injEq, n1, n2, n3, n4, n5, or_false,
          not_false_eq_true, true_and]
        all_goals first
          | omega
          | (simp; done)
          | (simp; omega)
      · simp only [weave, List.length_cons]; omega
      · intro x y h
        simp only [weave, List.mem_cons, Prod.mk.injEq] at h
        simp only [List.length_cons]
        rcases h with h | h | h | h | h | h
        all_goals first
          | omega
          | (have := low x y h; omega)
    | false =>
      refine ⟨?_, ⟨_, rfl⟩, ?_, ?_⟩
      · refine .on (.on (first _ ?_ ?_) ?_ ?_) ?_ ?_
        all_goals try simp only [Side, List.mem_cons, Prod.mk.injEq, n1, n2, n3, n4, n5, or_false,
          not_false_eq_true, true_and]
        all_goals first
          | omega
          | (simp; done)
          | (simp; omega)
      · simp only [weave, List.length_cons]; omega
      · intro x y h
        simp only [weave, List.mem_cons, Prod.mk.injEq] at h
        simp only [List.length_cons]
        rcases h with h | h | h | h
        all_goals first
          | omega
          | (have := low x y h; omega)

theorem above_cons (p : Int) (b : Bool) (bs : List Bool) : above p (weave (b :: bs)) =
    (if b then cross p (3 * (bs.length : Int) + 1, 1) (3 * bs.length, 1) else 0) +
      above p (weave bs) := by
  obtain ⟨_, ⟨l, top⟩, _, _⟩ := weave_real bs
  cases b
  · simp only [weave]
    rw [top]
    simp only [above]
    rw [cross_low (by decide), cross_low (by decide), cross_low (by decide)]
    simp
  · simp only [weave]
    rw [top]
    simp only [above]
    rw [cross_low (by decide), cross_low (by decide), cross_low (by decide),
      cross_upright (x := 3 * (bs.length : Int)) (by decide)]
    simp

theorem above_weave (p : Int) : ∀ bs : List Bool, 3 * (bs.length : Int) ≤ p →
    above p (weave bs) = 0
  | [], _ => rfl
  | b :: bs, h => by
    simp only [List.length_cons] at h
    rw [above_cons, above_weave p bs (by omega), cross_aside (by omega) (by omega)]
    cases b <;> rfl

theorem above_old (i : Nat) (b : Bool) (bs : List Bool) (h : i < bs.length) :
    above (3 * i) (weave (b :: bs)) = above (3 * i) (weave bs) := by
  rw [above_cons, cross_aside (by omega) (by omega)]
  cases b <;> simp

/-- The count says on which side of the last post the rope runs. -/
theorem above_new (b : Bool) (bs : List Bool) :
    above (3 * bs.length) (weave (b :: bs)) = if b then 1 else 0 := by
  rw [above_cons, above_weave _ bs (Int.le_refl _)]
  cases b
  · rfl
  · simp [cross]

theorem weave_eq : ∀ bs cs : List Bool, bs.length = cs.length →
    (∀ i : Nat, i < bs.length → above (3 * i) (weave bs) = above (3 * i) (weave cs)) → bs = cs
  | [], [], _, _ => rfl
  | b :: bs, c :: cs, len, h => by
    have len : bs.length = cs.length := by simpa using len
    have top := h bs.length (by simp)
    rw [above_new, len, above_new] at top
    have e : b = c := by revert top; cases b <;> cases c <;> simp
    have e' := weave_eq bs cs len fun i hi => by
      have := h i (by simp only [List.length_cons]; omega)
      rwa [above_old i b bs hi, above_old i c cs (by omega)] at this
    rw [e, e']

/-- **Tied at both ends, a rope holds one bit for each post.** For each list of `n` sides there is a
rope on the grid that passes the posts on these sides. It meets no point twice, it has at most
`5 n + 1` points and it runs from `(0, 0)` to `(3 n, 0)`. No play leads from one of these ropes to
another one, even if the rope may stretch without end and run through itself. -/
theorem tied_rope (bs cs : List Bool) (len : bs.length = cs.length) :
    (Real (0, 0) (weave bs) ∧ (∃ l, weave bs = (3 * (bs.length : Int), 0) :: l) ∧
      (weave bs).length ≤ 5 * bs.length + 1) ∧
    ∀ k, (ghost bs.length).Play (weave bs) k (weave cs) → bs = cs := by
  obtain ⟨a, b, c, _⟩ := weave_real bs
  exact ⟨⟨a, b, c⟩, fun k p => weave_eq bs cs len fun i hi => above_play p i hi⟩

end ThickRope

#print axioms ThickRope.finite_between
#print axioms ThickRope.tolerant_small
#print axioms ThickRope.slack_needed
#print axioms ThickRope.no_loop
#print axioms ThickRope.ring_on_rope
#print axioms ThickRope.ropes_at_most
#print axioms ThickRope.every_rope_counts
#print axioms ThickRope.rope_memory
#print axioms ThickRope.same_place
#print axioms ThickRope.tied_rope
