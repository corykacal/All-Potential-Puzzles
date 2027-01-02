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
One cord through many parts against solid parts that count.

Prepend `Motion.lean`.

A cord of fixed length is laced around the parts of a puzzle. A part in a certain place uses up a
certain length of it. So one cord is one rule on all parts at once. This file compares cords with
solid parts.

What is proved:

* `wedges_are` and `cords_alike`. Cords add nothing. Replace every cord by a channel of the same
  length with one wedge for each part in a row. A wedge touches only the next wedge on each side, or
  an end of the channel. It can shift along the channel. This box does exactly what the cords do,
  with the same numbers of visible moves. For one cord no hidden part is needed if the tip of each
  part is its wedge and the part has side play along the channel.
* `solids_need`. Now let the plates have two places and no side play. Take a rule that pulling a
  plate out never breaks, and under which any two plates may be in together. If `m` hidden parts
  with `q` places each enforce it, then `q ^ m` is at least the number of largest legal settings.
* `one_solid`. For one hidden part this number is exact.
* `count_one` and `count_need`. For "at most `k` of the `n` plates are in", with `k` at least 2, the
  number is the number of ways to choose `k` of `n` things. One cord that is laced once around every
  plate is the same rule (`counter_lets`).
* `cords_iff_closed`. When every plate that is out leaves the cords alone, the rules that cords can
  make are exactly those that pulling a plate out never breaks.
* `Cord.trade`. One cord cannot forbid two settings if swapping the places of some parts between
  them gives two legal settings.
* `fewest_cords`. Some pairs of plates may not be in together, and no three plates are forbidden
  pairwise. Then the fewest cords are the fewest plates that meet all forbidden pairs.
* `pairs_cords`. For `k` separate pairs these are exactly `k` cords.

What was known. R. Dechter, On the expressiveness of networks with hidden variables (1990,
https://cdn.aaai.org/AAAI/1990/AAAI90-084.pdf), shows that one hidden variable with a value for
every solution is enough, and that "exactly one of n" needs n values. A band whose slack is enough
for one drawer is used in filing cabinets, F. Westwinkel, US patent 5062678 (1991,
https://patents.google.com/patent/US5062678).
`fewest_cords` is Theorem 3 of V. Chvatal and P. L. Hammer, Aggregation of inequalities in integer
programming (Annals of Discrete Mathematics 1, 1977, 145-162, report STAN-CS-75-518). They count
inequalities with the same solutions in zeros and ones, and for graphs without triangles the number
is that of the vertices minus the largest set without an edge. Their bound from above holds for all
graphs. The Lean proof here is a separate one. For the other theorems a short search found no
earlier source. That is not a proof that none exists.

What is not covered. Cords are ideal. They are thin, do not stretch, do not rub and never catch. A
slack cord hinders nothing. A part changes its place in one step, and the length used on the way is
not treated. Solid parts are given by the pairs of places that go together, not by their shapes.
In `one_solid` the loose part may go from each of its places to each other one that fits the
plates, and the way between them is not treated. The bound in `solids_need` holds for any way in
which the hidden parts move. It counts places, and it says nothing about plates with side play.
-/

namespace OneCord
open Motion

variable {Q : Type} {n C : Nat}

/-! ## Adding up -/

/-- The sum of the first `j` numbers of `f`. -/
def upto (f : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => upto f j + if h : j < n then f ⟨j, h⟩ else 0

/-- The sum of all numbers of `f`. -/
def total (f : Fin n → Nat) : Nat := upto f n

theorem upto_step (f : Fin n → Nat) (i : Fin n) : upto f (i.val + 1) = upto f i.val + f i := by
  simp only [upto, i.isLt, dif_pos]

theorem upto_mono (f : Fin n → Nat) {a b : Nat} (h : a ≤ b) : upto f a ≤ upto f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem upto_same {f g : Fin n → Nat} {a : Nat} (h : ∀ i : Fin n, i.val < a → f i = g i) :
    upto f a = upto g a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [upto]
    rw [ih fun i hi => h i (by omega)]
    split
    · rw [h ⟨a, by assumption⟩ (Nat.lt_succ_self a)]
    · rfl

/-- If only the number at `i` is changed, the sums above `i` change by the same amount. -/
theorem upto_change {f g : Fin n → Nat} {i : Fin n} (h : ∀ j, j ≠ i → f j = g j) {a : Nat}
    (ia : i.val < a) : upto f a + g i = upto g a + f i := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases e : i.val = a
    · subst e
      rw [upto_step, upto_step, upto_same fun j hj => h j fun e => by rw [e] at hj; omega]
      omega
    · have := ih (by omega)
      simp only [upto]
      split
      · rw [h ⟨a, by assumption⟩ fun e' => e (by rw [← e'])]; omega
      · omega

theorem total_change {f g : Fin n → Nat} {i : Fin n} (h : ∀ j, j ≠ i → f j = g j) :
    total f + g i = total g + f i := upto_change h i.isLt

/-! ## Rules as puzzles -/

/-- One part changes its place, from `p` to `q` with `go i p q`, and all others stay. -/
def Change (go : Fin n → Q → Q → Prop) (i : Fin n) (x y : Fin n → Q) : Prop :=
  go i (x i) (y i) ∧ x i ≠ y i ∧ ∀ j, j ≠ i → y j = x j

/-- The puzzle whose positions are the settings with `Ok`. A move changes the place of one part. -/
def rule (Ok : (Fin n → Q) → Prop) (go : Fin n → Q → Q → Prop) : Puzzle {x // Ok x} where
  move x y := ∃ i, Change go i x.1 y.1
  changes _ := fun ⟨_, h⟩ => h.2.1 rfl

/-- To see that a mechanism is a puzzle it is enough to look at single steps and single moves. -/
theorem is_of {P : Type} {M : Mech P} {Z : Puzzle P} (shows : ∀ p, ∃ s, M.look s = p)
    (sound : ∀ s t, M.step s t → M.look t = M.look s ∨ Z.move (M.look s) (M.look t))
    (full : ∀ s q, Z.move (M.look s) q → ∃ t, M.Play s 1 t ∧ M.look t = q) : M.Is Z := by
  refine ⟨shows, fun s k q => ⟨?_, ?_⟩⟩
  · intro ⟨t, p, e⟩
    subst e
    induction p with
    | stay => exact .stay
    | still _ _ e ih => rw [e]; exact ih
    | turn _ h e ih =>
      rcases sound _ _ h with f | f
      · exact absurd f e
      · exact .move ih f
  · intro r
    induction r with
    | stay => exact ⟨s, .stay, rfl⟩
    | move _ h ih =>
      obtain ⟨t, p, e⟩ := ih
      rw [← e] at h
      obtain ⟨u, p', e'⟩ := full t _ h
      exact ⟨u, p.trans p', e'⟩

/-! ## Cords -/

/-- A cord is laced around the parts. While part `i` is in place `p` it uses up the length
`use i p`. The cord has the length `length`, and slack does no harm. -/
structure Cord (n : Nat) (Q : Type) where
  use : Fin n → Q → Nat
  length : Nat

/-- The cord is long enough for the places `x` of the parts. -/
def Cord.Lets (c : Cord n Q) (x : Fin n → Q) : Prop := total (fun i => c.use i (x i)) ≤ c.length

/-- Every cord is long enough. -/
def Lets (F : Fin C → Cord n Q) (x : Fin n → Q) : Prop := ∀ c, (F c).Lets x

/-- Parts that are held by cords and by nothing else. The cords are not shown, and a slack cord has
no say in anything. So the state is the setting of the parts. -/
def cords (F : Fin C → Cord n Q) (go : Fin n → Q → Q → Prop) : Mech {x // Lets F x} :=
  (rule (Lets F) go).mech

/-! ## Rows of wedges

Every cord gets a channel of the same length. In this channel the parts stand in a row, each with a
tip that is a wedge. While part `i` is in place `p` its tip is `use i p` wide. The tip can shift
along the channel. It touches only the next tip on each side, or the end of the channel. -/

/-- Where the free room for tip `i` ends. This is the left side of the next tip, or the end. -/
def stop (L : Nat) (s : Fin n → Nat) (i : Fin n) : Nat :=
  if h : i.val + 1 < n then s ⟨i.val + 1, h⟩ else L

/-- No two neighbors in the channel overlap. `s i` is the left side of tip `i`. -/
def Cord.Fits (c : Cord n Q) (x : Fin n → Q) (s : Fin n → Nat) : Prop :=
  ∀ i, s i + c.use i (x i) ≤ stop c.length s i

/-- One tip shifts by one unit. -/
def Shift (c : Fin C) (i : Fin n) (s t : Fin C → Fin n → Nat) : Prop :=
  (t c i = s c i + 1 ∨ s c i = t c i + 1) ∧ ∀ d j, (d ≠ c ∨ j ≠ i) → t d j = s d j

theorem stop_last {L : Nat} {s : Fin n → Nat} {i : Fin n} (h : ¬ i.val + 1 < n) : stop L s i = L :=
  dif_neg h

theorem stop_next {L : Nat} {s : Fin n → Nat} {i : Fin n} (h : i.val + 1 < n) :
    stop L s i = s ⟨i.val + 1, h⟩ := dif_pos h

/-- In a row that fits, every tip has all earlier ones on its left and all later ones on its
right. -/
theorem Cord.Fits.left {c : Cord n Q} {x : Fin n → Q} {s : Fin n → Nat} (h : c.Fits x s) :
    ∀ (a : Nat) (ha : a < n), upto (fun i => c.use i (x i)) a ≤ s ⟨a, ha⟩
  | 0, _ => Nat.zero_le _
  | a + 1, ha => by
    have ih := h.left a (by omega)
    have := h ⟨a, by omega⟩
    rw [stop_next (i := ⟨a, by omega⟩) ha] at this
    have e := upto_step (fun i => c.use i (x i)) ⟨a, by omega⟩
    simp only at e this
    omega

/-- **Tips that fit into the channel obey the cord.** -/
theorem Cord.Fits.lets {c : Cord n Q} {x : Fin n → Q} {s : Fin n → Nat} (h : c.Fits x s) :
    c.Lets x := by
  unfold Cord.Lets total
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have a := h.left n (Nat.lt_succ_self n)
    have b := h ⟨n, Nat.lt_succ_self n⟩
    rw [stop_last (i := ⟨n, Nat.lt_succ_self n⟩) (by simp)] at b
    have e := upto_step (fun i => c.use i (x i)) ⟨n, Nat.lt_succ_self n⟩
    simp only at e a b
    omega

/-- The box of wedges. Its state is the setting of the parts and the place of every tip in every
channel. A step changes one part, and its tips get wider or thinner where they are, or it shifts
one tip by one unit. The player sees the setting of the parts. -/
def wedges (F : Fin C → Cord n Q) (go : Fin n → Q → Q → Prop) : Mech {x // Lets F x} where
  State := {a : (Fin n → Q) × (Fin C → Fin n → Nat) // ∀ c, (F c).Fits a.1 (a.2 c)}
  step a b := ((∃ i, Change go i a.1.1 b.1.1) ∧ b.1.2 = a.1.2) ∨
    (b.1.1 = a.1.1 ∧ ∃ c i, Shift c i a.1.2 b.1.2)
  look a := ⟨a.1.1, fun c => (a.2 c).lets⟩

/-- A quiet play of the wedges from the tips `s` to the tips `t`. The setting `x` stays. -/
def Drift (F : Fin C → Cord n Q) (x : Fin n → Q) (s t : Fin C → Fin n → Nat) : Prop :=
  ∀ go (hs : ∀ c, (F c).Fits x (s c)), ∃ ht : ∀ c, (F c).Fits x (t c),
    (wedges F go).Play ⟨(x, s), hs⟩ 0 ⟨(x, t), ht⟩ ∧
    (wedges F go).Play ⟨(x, t), ht⟩ 0 ⟨(x, s), hs⟩

theorem Drift.refl {F : Fin C → Cord n Q} {x : Fin n → Q} (s : Fin C → Fin n → Nat) :
    Drift F x s s := fun _ hs => ⟨hs, .stay, .stay⟩

theorem Drift.trans {F : Fin C → Cord n Q} {x : Fin n → Q} {r s t : Fin C → Fin n → Nat}
    (a : Drift F x r s) (b : Drift F x s t) : Drift F x r t := fun go hr => by
  obtain ⟨hs, p, p'⟩ := a go hr
  obtain ⟨ht, q, q'⟩ := b go hs
  exact ⟨ht, p.trans q, q'.trans p'⟩

theorem Shift.symm {c : Fin C} {i : Fin n} {s t : Fin C → Fin n → Nat} (h : Shift c i s t) :
    Shift c i t s := ⟨h.1.symm, fun d j e => (h.2 d j e).symm⟩

/-- Row `c` is replaced by `r`. -/
def put (s : Fin C → Fin n → Nat) (c : Fin C) (r : Fin n → Nat) : Fin C → Fin n → Nat :=
  fun d => if d = c then r else s d

theorem put_same (s : Fin C → Fin n → Nat) (c : Fin C) (r : Fin n → Nat) : put s c r c = r :=
  if_pos rfl

theorem put_other (s : Fin C → Fin n → Nat) {c d : Fin C} (r : Fin n → Nat) (h : d ≠ c) :
    put s c r d = s d := if_neg h

/-- The row in which the first `a` tips stand at the left end and the others as in `s`. -/
def gather (f : Fin n → Nat) (s : Fin n → Nat) (a : Nat) : Fin n → Nat :=
  fun i => if i.val < a then upto f i.val else s i

theorem Drift.back {F : Fin C → Cord n Q} {x : Fin n → Q} {s t : Fin C → Fin n → Nat}
    (ht : ∀ c, (F c).Fits x (t c)) (a : Drift F x t s) : Drift F x s t := fun go _ => by
  obtain ⟨_, p, p'⟩ := a go ht
  exact ⟨ht, p', p⟩

/-- Tip `i` stands at `v` and the others as in `r`. -/
def at' (r : Fin n → Nat) (i : Fin n) (v : Nat) : Fin n → Nat := fun j => if j = i then v else r j

theorem fits_at {c : Cord n Q} {x : Fin n → Q} {r : Fin n → Nat} {i : Fin n} {v : Nat}
    (h : c.Fits x r) (le : v ≤ r i)
    (left : ∀ j : Fin n, j.val + 1 = i.val → r j + c.use j (x j) ≤ v) : c.Fits x (at' r i v) := by
  intro j
  by_cases e : j = i
  · subst e
    have := h j
    have same : stop c.length (at' r j v) j = stop c.length r j := by
      unfold stop
      split
      · exact if_neg fun e => by have := congrArg Fin.val e; simp at this
      · rfl
    rw [same]
    simp only [at', if_true]
    omega
  · simp only [at', if_neg e]
    by_cases f : j.val + 1 = i.val
    · have lt : j.val + 1 < n := by have := i.isLt; omega
      rw [stop_next lt]
      have e' : (⟨j.val + 1, lt⟩ : Fin n) = i := Fin.ext f
      simp only [at', e', if_true]
      exact left j f
    · have := h j
      have same : stop c.length (at' r i v) j = stop c.length r j := by
        unfold stop
        split
        · exact if_neg fun e => f (by rw [← e])
        · rfl
      rw [same]
      exact this

/-- One tip shifts to the left as far as it can. -/
theorem shift_left (F : Fin C → Cord n Q) (x : Fin n → Q) (s : Fin C → Fin n → Nat) (c : Fin C)
    (i : Fin n) (v : Nat) : ∀ (m : Nat) (r : Fin n → Nat), r i = v + m →
    (∀ j : Fin n, j.val + 1 = i.val → r j + (F c).use j (x j) ≤ v) →
    Drift F x (put s c r) (put s c (at' r i v))
  | 0, r, e, _ => by
    have : at' r i v = r := funext fun j => by
      unfold at'
      split
      · rename_i h; rw [h]; exact e.symm
      · rfl
    rw [this]
    exact .refl _
  | m + 1, r, e, left => by
    have step : Drift F x (put s c r) (put s c (at' r i (v + m))) := fun go hs => by
      have hr : (F c).Fits x r := by have := hs c; rwa [put_same] at this
      have hr' := fits_at hr (v := v + m) (by omega) fun j h => Nat.le_trans (left j h) (by omega)
      have ht : ∀ d, (F d).Fits x (put s c (at' r i (v + m)) d) := fun d => by
        by_cases h : d = c
        · subst h; rwa [put_same]
        · have := hs d; rw [put_other _ _ h] at this; rwa [put_other _ _ h]
      have sh : Shift c i (put s c r) (put s c (at' r i (v + m))) := by
        constructor
        · right
          simp only [put_same, at', if_true]
          omega
        · intro d j h
          by_cases h' : d = c
          · subst h'
            simp only [put_same, at']
            exact if_neg (h.resolve_left fun k => k rfl)
          · rw [put_other _ _ h', put_other _ _ h']
      exact ⟨ht, .still .stay (.inr ⟨rfl, c, i, sh⟩) rfl,
        .still .stay (.inr ⟨rfl, c, i, sh.symm⟩) rfl⟩
    have rest := shift_left F x s c i v m (at' r i (v + m)) (by simp [at']) fun j h => by
      have : j ≠ i := fun e => by rw [e] at h; omega
      simp only [at', if_neg this]
      exact left j h
    have e' : at' (at' r i (v + m)) i v = at' r i v := funext fun j => by
      unfold at'
      split <;> rfl
    rw [e'] at rest
    exact step.trans rest

/-- The widths of the tips. -/
def Cord.width (c : Cord n Q) (x : Fin n → Q) : Fin n → Nat := fun i => c.use i (x i)

/-- The first `a` tips of a row are pushed to the left end. -/
theorem gather_row (F : Fin C → Cord n Q) (x : Fin n → Q) (s : Fin C → Fin n → Nat) (c : Fin C) :
    ∀ a, a ≤ n → Drift F x s (put s c (gather ((F c).width x) (s c) a))
  | 0, _ => by
    have : put s c (gather ((F c).width x) (s c) 0) = s := funext fun d => by
      by_cases h : d = c
      · subst h; rw [put_same]; exact funext fun i => if_neg (Nat.not_lt_zero _)
      · rw [put_other _ _ h]
    rw [this]; exact .refl _
  | a + 1, h => fun go hs => by
    have first := gather_row F x s c a (by omega)
    have hi : gather ((F c).width x) (s c) a ⟨a, h⟩ = s c ⟨a, h⟩ := if_neg (Nat.lt_irrefl _)
    have low := (hs c).left a h
    have second := shift_left F x s c ⟨a, h⟩ (upto ((F c).width x) a)
      (s c ⟨a, h⟩ - upto ((F c).width x) a) (gather ((F c).width x) (s c) a)
      (by rw [hi]; unfold Cord.width; omega) fun j e => by
        have e : j.val + 1 = a := e
        have : gather ((F c).width x) (s c) a j = upto ((F c).width x) j.val :=
          if_pos (by omega)
        rw [this, ← e, upto_step]
        exact Nat.le_refl _
    have same : at' (gather ((F c).width x) (s c) a) ⟨a, h⟩ (upto ((F c).width x) a) =
        gather ((F c).width x) (s c) (a + 1) := funext fun j => by
      unfold at' gather
      by_cases e : j = ⟨a, h⟩
      · subst e; simp
      · rw [if_neg e]
        have : j.val ≠ a := fun k => e (Fin.ext k)
        by_cases k : j.val < a
        · rw [if_pos k, if_pos (by omega)]
        · rw [if_neg k, if_neg (by omega)]
    rw [same] at second
    exact (first.trans second) go hs

/-- All tips of the first `b` channels are pushed to the left end. -/
theorem gather_rows (F : Fin C → Cord n Q) (x : Fin n → Q) (s : Fin C → Fin n → Nat) :
    ∀ b, b ≤ C → Drift F x s fun c => if c.val < b then fun i => upto ((F c).width x) i.val else s c
  | 0, _ => by
    have : (fun c : Fin C => if c.val < 0 then fun i => upto ((F c).width x) i.val else s c) = s :=
      funext fun c => if_neg (Nat.not_lt_zero _)
    rw [this]; exact .refl _
  | b + 1, h => by
    have ih := gather_rows F x s b (by omega)
    have next := gather_row F x
      (fun c => if c.val < b then fun i => upto ((F c).width x) i.val else s c) ⟨b, h⟩ n
      (Nat.le_refl _)
    have same : put (fun c : Fin C => if c.val < b then fun i => upto ((F c).width x) i.val
          else s c) ⟨b, h⟩ (gather ((F ⟨b, h⟩).width x)
          ((fun c : Fin C => if c.val < b then fun i => upto ((F c).width x) i.val else s c) ⟨b, h⟩)
          n) = fun c : Fin C =>
            if c.val < b + 1 then fun i => upto ((F c).width x) i.val else s c :=
      funext fun c => by
        by_cases e : c = ⟨b, h⟩
        · subst e
          rw [put_same]
          simp only [Nat.lt_succ_self, if_true]
          exact funext fun i => if_pos i.isLt
        · rw [put_other _ _ e]
          have : c.val ≠ b := fun k => e (Fin.ext k)
          by_cases k : c.val < b
          · simp only [if_pos k, if_pos (show c.val < b + 1 by omega)]
          · simp only [if_neg k, if_neg (show ¬ c.val < b + 1 by omega)]
    rw [same] at next
    exact ih.trans next

/-- All tips are pushed to the left end. -/
theorem gather_all (F : Fin C → Cord n Q) (x : Fin n → Q) (s : Fin C → Fin n → Nat) :
    Drift F x s fun c i => upto ((F c).width x) i.val := by
  have := gather_rows F x s C (Nat.le_refl _)
  have e : (fun c : Fin C => if c.val < C then fun i => upto ((F c).width x) i.val else s c) =
      fun c i => upto ((F c).width x) i.val := funext fun c => if_pos c.isLt
  rwa [e] at this

/-- The tips up to `i` stand at the left end and the others at the right end. All free room is
between tip `i` and the next one. -/
def spread (f : Fin n → Nat) (L : Nat) (i : Fin n) : Fin n → Nat :=
  fun j => if j.val ≤ i.val then upto f j.val else L - (total f - upto f j.val)

theorem spread_fits {c : Cord n Q} {x : Fin n → Q} (h : c.Lets x) (i : Fin n) :
    c.Fits x (spread (c.width x) c.length i) := by
  intro j
  have h : total (c.width x) ≤ c.length := h
  have st := upto_step (c.width x) j
  have le : upto (c.width x) (j.val + 1) ≤ total (c.width x) := upto_mono _ j.isLt
  have e : c.use j (x j) = c.width x j := rfl
  rw [e]
  by_cases lt : j.val + 1 < n
  · rw [stop_next lt]
    unfold spread
    simp only
    split <;> split <;> omega
  · rw [stop_last lt]
    unfold spread
    split <;> omega

theorem spread_same {f g : Fin n → Nat} {i : Fin n} (h : ∀ j, j ≠ i → f j = g j) (L : Nat) :
    spread f L i = spread g L i := funext fun j => by
  unfold spread
  split
  · exact upto_same fun k hk => h k fun e => by rw [e] at hk; omega
  · have a := upto_change h (a := j.val) (by omega)
    have b := total_change h
    have a' : upto f j.val ≤ total f := upto_mono _ (Nat.le_of_lt j.isLt)
    have : total f - upto f j.val = total g - upto g j.val := by omega
    rw [this]

/-- **Wedges do what cords do.** Take any number of cords, each of a fixed length, around `n` parts
with any places. Put a channel of the same length in place of every cord and a row of wedges into
it, one for each part. Every wedge touches only its two neighbors or an end of the channel. This
box is exactly the puzzle of the cords. It shows every setting that the cords allow, and a play with
`k` visible changes leads from one to the other exactly when the puzzle with the cords has a
solution with `k` moves. -/
theorem wedges_are (F : Fin C → Cord n Q) (go : Fin n → Q → Q → Prop) :
    (wedges F go).Is (rule (Lets F) go) := by
  refine is_of ?_ ?_ ?_
  · intro ⟨x, ok⟩
    refine ⟨⟨(x, fun c i => upto ((F c).width x) i.val), fun c i => ?_⟩, rfl⟩
    have st := upto_step ((F c).width x) i
    have e : (F c).use i (x i) = (F c).width x i := rfl
    simp only
    rw [e]
    by_cases lt : i.val + 1 < n
    · rw [stop_next lt]; simp only; omega
    · rw [stop_last lt]
      have : upto ((F c).width x) (i.val + 1) ≤ total ((F c).width x) := upto_mono _ i.isLt
      have h : total ((F c).width x) ≤ (F c).length := ok c
      omega
  · intro a b st
    rcases st with ⟨⟨i, h⟩, _⟩ | ⟨e, _⟩
    · exact .inr ⟨i, h⟩
    · exact .inl (Subtype.ext e)
  · intro ⟨(x, s), hs⟩ ⟨y, hy⟩ ⟨i, h⟩
    have h : Change go i x y := h
    have hx : Lets F x := fun c => (hs c).lets
    have fx : ∀ c, (F c).Fits x (spread ((F c).width x) (F c).length i) :=
      fun c => spread_fits (hx c) i
    have fy : ∀ c, (F c).Fits y (spread ((F c).width x) (F c).length i) := fun c => by
      have : spread ((F c).width x) (F c).length i = spread ((F c).width y) (F c).length i :=
        spread_same (fun j hj => by unfold Cord.width; rw [h.2.2 j hj]) _
      rw [this]
      exact spread_fits (hy c) i
    have d : Drift F x s fun c => spread ((F c).width x) (F c).length i :=
      (gather_all F x s).trans (.back fx (gather_all F x _))
    obtain ⟨_, p, _⟩ := d go hs
    have last : (wedges F go).step ⟨(x, _), fx⟩ ⟨(y, _), fy⟩ := .inl ⟨⟨i, h⟩, rfl⟩
    refine ⟨⟨(y, _), fy⟩, .turn p last ?_, rfl⟩
    intro e
    exact h.2.1 (congrFun (congrArg Subtype.val e) i).symm

theorem cords_are (F : Fin C → Cord n Q) (go : Fin n → Q → Q → Prop) :
    (cords F go).Is (rule (Lets F) go) := Mech.is_iff.2 (.refl _)

/-- **A cord adds nothing to solids.** -/
theorem cords_alike (F : Fin C → Cord n Q) (go : Fin n → Q → Q → Prop) :
    Alike (cords F go) (wedges F go) := (Mech.is_iff.1 (wedges_are F go)).symm

/-- If the parts themselves can go back and forth, every step of the wedges can be taken back. -/
theorem wedges_fair (F : Fin C → Cord n Q) {go : Fin n → Q → Q → Prop}
    (both : ∀ i p q, go i p q → go i q p) : (wedges F go).Fair := by
  intro a b h
  rcases h with ⟨⟨i, h⟩, e⟩ | ⟨e, c, i, h⟩
  · exact .inl ⟨⟨i, both _ _ _ h.1, fun e => h.2.1 e.symm, fun j hj => (h.2.2 j hj).symm⟩, e.symm⟩
  · exact .inr ⟨e.symm, c, i, h.symm⟩

/-! ## Plates with two places -/

/-- Any plate may be pushed in or pulled out. -/
def flip (_ : Fin n) (_ _ : Bool) : Prop := True

/-- How many plates are in. -/
def count (x : Fin n → Bool) : Nat := total fun i => if x i then 1 else 0

/-- Every plate that is in under `x` is in under `y`. -/
def Under (x y : Fin n → Bool) : Prop := ∀ i, x i = true → y i = true

theorem upto_le {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) (a : Nat) : upto f a ≤ upto g a := by
  induction a with
  | zero => exact Nat.le_refl _
  | succ a ih =>
    simp only [upto]
    split
    · have := h ⟨a, by assumption⟩; omega
    · omega

theorem upto_lt {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) {i : Fin n} (lt : f i < g i) {a : Nat}
    (ia : i.val < a) : upto f a < upto g a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases e : i.val = a
    · subst e
      rw [upto_step, upto_step]
      have := upto_le h i.val
      omega
    · have := ih (by omega)
      simp only [upto]
      split
      · have := h ⟨a, by assumption⟩; omega
      · omega

theorem upto_bound {f : Fin n → Nat} {b : Nat} (h : ∀ i, f i ≤ b) (a : Nat) : upto f a ≤ a * b := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    simp only [upto, Nat.succ_mul]
    split
    · have := h ⟨a, by assumption⟩; omega
    · omega

theorem bit_le {x y : Fin n → Bool} (h : Under x y) (i : Fin n) :
    (if x i then 1 else 0) ≤ if y i then 1 else 0 := by
  cases e : x i
  · exact Nat.zero_le _
  · rw [h i e]; exact Nat.le_refl _

theorem count_le {x y : Fin n → Bool} (h : Under x y) : count x ≤ count y := upto_le (bit_le h) n

theorem count_lt {x y : Fin n → Bool} (h : Under x y) (ne : y ≠ x) : count x < count y := by
  by_cases e : ∃ i, y i = true ∧ x i = false
  · obtain ⟨i, a, b⟩ := e
    exact upto_lt (bit_le h) (i := i) (by simp [a, b]) i.isLt
  · refine absurd (funext fun i => ?_) ne
    cases a : y i <;> cases b : x i
    · rfl
    · exact absurd (h i b) (by rw [a]; exact Bool.false_ne_true)
    · exact absurd ⟨i, a, b⟩ e
    · rfl

theorem count_max (x : Fin n → Bool) : count x ≤ n := by
  have := upto_bound (f := fun i => if x i then 1 else 0) (b := 1)
    (fun i => by simp only; split <;> omega) n
  simpa [count, total] using this

/-- Pulling a plate out never breaks the rule. -/
def Closed (A : (Fin n → Bool) → Prop) : Prop := ∀ x y, Under x y → A y → A x

/-- A legal setting to which no plate can be added. -/
def Largest (A : (Fin n → Bool) → Prop) (x : Fin n → Bool) : Prop :=
  A x ∧ ∀ y, A y → Under x y → y = x

theorem below_largest {A : (Fin n → Bool) → Prop} : ∀ (k : Nat) (x : Fin n → Bool),
    n - count x ≤ k → A x → ∃ t, Largest A t ∧ Under x t := by
  intro k
  induction k with
  | zero =>
    intro x h a
    refine ⟨x, ⟨a, fun y _ u => Classical.byContradiction fun ne => ?_⟩, fun _ h => h⟩
    have := count_lt u ne
    have := count_max y
    omega
  | succ k ih =>
    intro x h a
    by_cases m : ∃ y, A y ∧ Under x y ∧ y ≠ x
    · obtain ⟨y, b, u, ne⟩ := m
      have := count_lt u ne
      have := count_max y
      obtain ⟨t, l, v⟩ := ih y (by omega) b
      exact ⟨t, l, fun i e => v i (u i e)⟩
    · exact ⟨x, ⟨a, fun y b u => Classical.byContradiction fun ne => m ⟨y, b, u, ne⟩⟩, fun _ h => h⟩

/-- Plates `i` and `j` are in and all others out. -/
def pair (i j : Fin n) : Fin n → Bool := fun l => decide (l = i ∨ l = j)

/-! ## Boxes of solids with hidden parts

Here the plates have two places and no side play, and `m` hidden parts with `q` places each lie in
the box. Everything is a matter of two parts at a time. -/

/-- Which places of two parts go together, and how a hidden part may move. -/
structure Box (n m q : Nat) where
  plates : Fin n → Fin n → Bool → Bool → Prop
  touch : Fin n → Fin m → Bool → Fin q → Prop
  hidden : Fin m → Fin m → Fin q → Fin q → Prop
  slide : Fin m → Fin q → Fin q → Prop

variable {m q : Nat}

structure Box.Legal (B : Box n m q) (x : Fin n → Bool) (h : Fin m → Fin q) : Prop where
  plates : ∀ i j, i ≠ j → B.plates i j (x i) (x j)
  touch : ∀ i a, B.touch i a (x i) (h a)
  hidden : ∀ a b, a ≠ b → B.hidden a b (h a) (h b)

/-- The box as a mechanism. A step moves one plate or one hidden part. The player sees the plates.
-/
def Box.mech (B : Box n m q) {A : (Fin n → Bool) → Prop} (sound : ∀ x h, B.Legal x h → A x) :
    Mech {x // A x} where
  State := {a : (Fin n → Bool) × (Fin m → Fin q) // B.Legal a.1 a.2}
  step a b := ((∃ i, Change flip i a.1.1 b.1.1) ∧ b.1.2 = a.1.2) ∨
    (b.1.1 = a.1.1 ∧ ∃ c, B.slide c (a.1.2 c) (b.1.2 c) ∧ ∀ d, d ≠ c → b.1.2 d = a.1.2 d)
  look a := ⟨a.1.1, sound _ _ a.2⟩

/-- The places of all hidden parts written as one number with `m` digits. -/
def code (h : Fin m → Fin q) : Nat → Nat
  | 0 => 0
  | a + 1 => code h a * q + if l : a < m then (h ⟨a, l⟩).val else 0

theorem code_lt (h : Fin m → Fin q) : ∀ a, a ≤ m → code h a < q ^ a
  | 0, _ => Nat.one_pos
  | a + 1, l => by
    have ih := code_lt h a (by omega)
    have d := (h ⟨a, l⟩).isLt
    have : (code h a + 1) * q ≤ q ^ a * q := Nat.mul_le_mul_right q ih
    rw [Nat.succ_mul] at this
    simp only [code, dif_pos (show a < m from l), Nat.pow_succ]
    omega

theorem code_inj {h g : Fin m → Fin q} : ∀ a, a ≤ m → code h a = code g a →
    ∀ i : Fin m, i.val < a → h i = g i
  | 0, _, _, _, l => absurd l (Nat.not_lt_zero _)
  | a + 1, l, e, i, il => by
    simp only [code, dif_pos (show a < m from l)] at e
    have d := (h ⟨a, l⟩).isLt
    have d' := (g ⟨a, l⟩).isLt
    have pos : 0 < q := by omega
    have low : (h ⟨a, l⟩).val = (g ⟨a, l⟩).val := by
      have := congrArg (· % q) e
      simpa [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt d, Nat.mod_eq_of_lt d'] using this
    have high : code h a = code g a := by
      rw [low] at e
      exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel e)
    by_cases k : i.val = a
    · have : i = ⟨a, l⟩ := Fin.ext k
      rw [this]; exact Fin.ext low
    · exact code_inj a (by omega) high i (by omega)

/-- Different members of a list with different numbers below `N` are at most `N` many. -/
theorem list_le {α : Type} {T : List α} (nd : T.Nodup) {f : α → Nat} {N : Nat}
    (lt : ∀ t, t ∈ T → f t < N) (inj : ∀ s t, s ∈ T → t ∈ T → f s = f t → s = t) :
    T.length ≤ N := by
  refine Nat.le_of_not_lt fun big => ?_
  obtain ⟨i, j, ij, jN, e⟩ := two_share (List.range N)
    (fun i => if h : i < T.length then f T[i] else 0) (by
      intro i hi
      rw [List.length_range] at hi
      have : i < T.length := by omega
      simp only [dif_pos this]
      exact List.mem_range.2 (lt _ (List.getElem_mem _ _ _)))
  rw [List.length_range] at jN
  have hi : i < T.length := by omega
  have hj : j < T.length := by omega
  simp only [dif_pos hi, dif_pos hj] at e
  have same := inj _ _ (List.getElem_mem _ _ _) (List.getElem_mem _ _ _) e
  exact (List.pairwise_iff_getElem.1 nd) i j hi hj ij same

/-- **How many hidden places a rule needs.** Suppose that no two plates hinder each other. Let `T`
be a list of legal settings so that between any two of them there is an illegal one. Then the
hidden parts have at least as many places together as `T` has members. -/
theorem places_need {A : (Fin n → Bool) → Prop} (B : Box n m q)
    (shows : ∀ x, (∃ h, B.Legal x h) ↔ A x)
    (free : ∀ i j, i ≠ j → ∀ x y, A x → A y → ∃ z, A z ∧ z i = x i ∧ z j = y j)
    {T : List (Fin n → Bool)} (nd : T.Nodup) (legal : ∀ t, t ∈ T → A t)
    (far : ∀ s t, s ∈ T → t ∈ T → s ≠ t → ∃ z, (∀ i, z i = s i ∨ z i = t i) ∧ ¬ A z) :
    T.length ≤ q ^ m := by
  have pick : ∀ x, ∃ N, A x → ∃ h : Fin m → Fin q, B.Legal x h ∧ N = code h m := fun x => by
    by_cases a : A x
    · obtain ⟨h, l⟩ := (shows x).2 a
      exact ⟨_, fun _ => ⟨h, l, rfl⟩⟩
    · exact ⟨0, fun b => absurd b a⟩
  refine list_le nd (f := fun x => (pick x).choose) ?_ ?_
  · intro t ht
    obtain ⟨h, _, e⟩ := (pick t).choose_spec (legal t ht)
    simp only [e]
    exact code_lt h m (Nat.le_refl _)
  · intro s t hs ht e
    obtain ⟨h, l, e1⟩ := (pick s).choose_spec (legal s hs)
    obtain ⟨g, k, e2⟩ := (pick t).choose_spec (legal t ht)
    have e : (pick s).choose = (pick t).choose := e
    rw [e1, e2] at e
    have same : h = g := funext fun i => code_inj m (Nat.le_refl _) e i i.isLt
    subst same
    refine Classical.byContradiction fun ne => ?_
    obtain ⟨z, mix, bad⟩ := far s t hs ht ne
    refine bad ((shows z).1 ⟨h, ?_, ?_, l.hidden⟩)
    · intro i j ij
      have as := legal s hs
      have at' := legal t ht
      have : ∃ y, A y ∧ y i = z i ∧ y j = z j := by
        rcases mix i with a | a <;> rcases mix j with b | b <;> rw [a, b]
        · exact ⟨s, as, rfl, rfl⟩
        · exact free i j ij s t as at'
        · exact free i j ij t s at' as
        · exact ⟨t, at', rfl, rfl⟩
      obtain ⟨y, hy, a, b⟩ := this
      obtain ⟨g, l'⟩ := (shows y).2 hy
      rw [← a, ← b]
      exact l'.plates i j ij
    · intro i a
      rcases mix i with e | e <;> rw [e]
      · exact l.touch i a
      · exact k.touch i a

theorem shows_of_is {A : (Fin n → Bool) → Prop} {B : Box n m q}
    {sound : ∀ x h, B.Legal x h → A x} (is : (B.mech sound).Is (rule A flip)) (x : Fin n → Bool) :
    (∃ h, B.Legal x h) ↔ A x := by
  constructor
  · exact fun ⟨h, l⟩ => sound x h l
  · intro a
    obtain ⟨⟨⟨y, h⟩, l⟩, e⟩ := is.shows ⟨x, a⟩
    have e : y = x := congrArg Subtype.val e
    exact ⟨h, e ▸ l⟩

/-- **Hidden solids pay for every largest setting.** Take a rule that is never broken by pulling a
plate out, and under which any two plates may be in together. If a box with `m` hidden parts of `q`
places each is this rule, then `q ^ m` is at least the number of largest legal settings. -/
theorem solids_need {A : (Fin n → Bool) → Prop} (closed : Closed A) (two : ∀ i j, A (pair i j))
    {T : List (Fin n → Bool)} (nd : T.Nodup) (largest : ∀ t, t ∈ T → Largest A t)
    {B : Box n m q} {sound : ∀ x h, B.Legal x h → A x} (is : (B.mech sound).Is (rule A flip)) :
    T.length ≤ q ^ m := by
  refine places_need B (shows_of_is is) ?_ nd (fun t h => (largest t h).1) ?_
  · intro i j ij x y _ _
    refine ⟨fun l => if l = i then x i else if l = j then y j else false,
      closed _ _ (fun l h => ?_) (two i j), if_pos rfl, by simp [Ne.symm ij]⟩
    by_cases a : l = i
    · simp [pair, a]
    · by_cases b : l = j
      · simp [pair, b]
      · simp [a, b] at h
  · intro s t hs ht ne
    refine ⟨fun i => s i || t i, fun i => ?_, fun bad => ne ?_⟩
    · simp only
      cases s i <;> simp
    · have a := (largest s hs).2 _ bad fun i h => by simp [h]
      have b := (largest t ht).2 _ bad fun i h => by simp [h]
      exact a.symm.trans b

/-- The holes of the card in its place `p`. -/
def holes (T : List (Fin n → Bool)) (p : Nat) : Fin n → Bool :=
  if h : p < T.length then T[p] else fun _ => false

/-- The box with one loose card. The card has a place for every setting in the list `T`. In this
place exactly the plates of that setting find a hole. -/
def card (T : List (Fin n → Bool)) (q : Nat) : Box n 1 q where
  plates _ _ _ _ := True
  touch i _ b p := b = true → holes T p.val i = true
  hidden _ _ _ _ := True
  slide _ _ _ := True

/-- **One loose solid needs one place for every largest legal setting, and this is enough.** Take
a rule on `n` plates that is never broken by pulling a plate out, and under which any two plates may
be in together. Let `T` list the largest legal settings. Then a box with these plates and one hidden
part with `q` places can be this rule exactly when `q` is at least the length of `T`. -/
theorem one_solid {A : (Fin n → Bool) → Prop} (closed : Closed A) (two : ∀ i j, A (pair i j))
    (some : ∃ x, A x) {T : List (Fin n → Bool)} (nd : T.Nodup) (largest : ∀ t, t ∈ T ↔ Largest A t)
    (q : Nat) : (∃ (B : Box n 1 q) (sound : ∀ x h, B.Legal x h → A x),
      (B.mech sound).Is (rule A flip)) ↔ T.length ≤ q := by
  constructor
  · intro ⟨B, sound, is⟩
    have := solids_need closed two nd (fun t h => (largest t).1 h) is
    rwa [Nat.pow_one] at this
  intro big
  have none : A fun _ => false := by
    obtain ⟨x, a⟩ := some
    exact closed _ _ (fun i h => absurd h Bool.false_ne_true) a
  have get : ∀ p, A (holes T p) := fun p => by
    unfold holes
    split
    · exact ((largest _).1 (List.getElem_mem _ _ _)).1
    · exact none
  have sound : ∀ x h, (card T q).Legal x h → A x := fun x h l =>
    closed _ _ (fun i e => l.touch i 0 e) (get (h 0).val)
  have place : ∀ y, A y → ∃ h : Fin 1 → Fin q, ∀ x, Under x y → (card T q).Legal x h := by
    intro y a
    obtain ⟨t, lt, u⟩ := below_largest _ y (Nat.le_refl _) a
    obtain ⟨p, hp, e⟩ := List.getElem_of_mem ((largest t).2 lt)
    refine ⟨fun _ => ⟨p, by omega⟩, fun x v => ⟨fun _ _ _ => trivial, fun i _ b => ?_,
      fun _ _ _ => trivial⟩⟩
    have b : x i = true := b
    show holes T p i = true
    rw [holes, dif_pos hp, e]
    exact u i (v i b)
  refine ⟨card T q, sound, is_of ?_ ?_ ?_⟩
  · intro ⟨x, a⟩
    obtain ⟨h, l⟩ := place x a
    exact ⟨⟨(x, h), l x fun _ e => e⟩, rfl⟩
  · intro a b st
    rcases st with ⟨⟨i, h⟩, _⟩ | ⟨e, _⟩
    · exact .inr ⟨i, h⟩
    · exact .inl (Subtype.ext e)
  · intro ⟨(x, h), l⟩ ⟨y, b⟩ ⟨i, ch⟩
    have ch : Change flip i x y := ch
    have a : A x := sound x h l
    have both : ∃ z, A z ∧ Under x z ∧ Under y z := by
      cases e : x i
      · refine ⟨y, b, fun j hj => ?_, fun _ e => e⟩
        have : j ≠ i := fun k => by rw [k, e] at hj; exact Bool.false_ne_true hj
        rw [ch.2.2 j this]; exact hj
      · refine ⟨x, a, fun _ e => e, fun j hj => ?_⟩
        by_cases k : j = i
        · rw [k]; exact e
        · rw [← ch.2.2 j k]; exact hj
    obtain ⟨z, az, xz, yz⟩ := both
    obtain ⟨g, leg⟩ := place z az
    have move : ((card T q).mech sound).step ⟨(x, h), l⟩ ⟨(x, g), leg x xz⟩ :=
      .inr ⟨rfl, 0, trivial, fun d hd => absurd (Subsingleton.elim d 0) hd⟩
    refine ⟨⟨(y, g), leg y yz⟩, .turn (.still .stay move rfl) (.inl ⟨⟨i, ch⟩, rfl⟩) ?_, rfl⟩
    intro e
    exact ch.2.1 (congrFun (congrArg Subtype.val e) i).symm

/-! ### At most `k` plates are in -/

/-- At most `k` plates are in. -/
def AtMost (k : Nat) (x : Fin n → Bool) : Prop := count x ≤ k

/-- The cord that counts. It is laced once around every plate and has slack for `k` of them. -/
def counter (n k : Nat) : Cord n Bool := ⟨fun _ b => if b then 1 else 0, k⟩

theorem counter_lets (k : Nat) (x : Fin n → Bool) : (counter n k).Lets x ↔ AtMost k x := Iff.rfl

/-- The number of ways to choose `k` of `n` things. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- A setting of one more plate. -/
def push (x : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else b

/-- All settings with exactly `k` plates in. -/
def picks : (n k : Nat) → List (Fin n → Bool)
  | 0, 0 => [fun _ => false]
  | 0, _ + 1 => []
  | n + 1, 0 => (picks n 0).map fun x => push x false
  | n + 1, k + 1 => (picks n k).map (fun x => push x true) ++
      (picks n (k + 1)).map fun x => push x false

theorem picks_length : ∀ n k, (picks n k).length = choose n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by simp [picks, picks_length n 0, choose]
  | n + 1, k + 1 => by simp [picks, picks_length n k, picks_length n (k + 1), choose]

theorem push_low (x : Fin n → Bool) (b : Bool) (i : Fin n) :
    push x b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = x i := dif_pos i.isLt

theorem push_top (x : Fin n → Bool) (b : Bool) : push x b ⟨n, Nat.lt_succ_self n⟩ = b :=
  dif_neg (Nat.lt_irrefl _)

theorem push_inj {x y : Fin n → Bool} {a b : Bool} (h : push x a = push y b) : x = y ∧ a = b := by
  constructor
  · funext i
    have := congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    rwa [push_low, push_low] at this
  · have := congrFun h ⟨n, Nat.lt_succ_self n⟩
    rwa [push_top, push_top] at this

theorem push_all (x : Fin (n + 1) → Bool) : ∃ y b, x = push y b := by
  refine ⟨fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, x ⟨n, Nat.lt_succ_self n⟩,
    funext fun i => ?_⟩
  unfold push
  split
  · rfl
  · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; simp only; omega)
    rw [this]

theorem upto_push (x : Fin n → Bool) (b : Bool) : ∀ a, a ≤ n →
    upto (fun i => if push x b i then 1 else 0) a = upto (fun i => if x i then 1 else 0) a
  | 0, _ => rfl
  | a + 1, h => by
    have e : push x b ⟨a, by omega⟩ = x ⟨a, h⟩ := push_low x b ⟨a, h⟩
    simp only [upto, upto_push x b a (by omega), dif_pos (show a < n from h),
      dif_pos (show a < n + 1 by omega), e]

theorem count_push (x : Fin n → Bool) (b : Bool) :
    count (push x b) = count x + if b then 1 else 0 := by
  have := upto_step (fun i => if push x b i then 1 else 0) ⟨n, Nat.lt_succ_self n⟩
  simp only [push_top, upto_push x b n (Nat.le_refl _)] at this
  exact this

theorem mem_picks : ∀ {n k : Nat} (x : Fin n → Bool), x ∈ picks n k ↔ count x = k
  | 0, 0, x => by
    have : x = fun _ => false := funext fun i => i.elim0
    subst this
    simp [picks, count, total, upto]
  | 0, k + 1, x => by simp [picks, count, total, upto]
  | n + 1, 0, x => by
    obtain ⟨y, b, rfl⟩ := push_all x
    rw [count_push]
    simp only [picks, List.mem_map]
    constructor
    · intro ⟨z, h, e⟩
      obtain ⟨rfl, rfl⟩ := push_inj e
      simpa using (mem_picks z).1 h
    · intro h
      cases b
      · exact ⟨y, (mem_picks y).2 (by simpa using h), rfl⟩
      · simp at h
  | n + 1, k + 1, x => by
    obtain ⟨y, b, rfl⟩ := push_all x
    rw [count_push]
    simp only [picks, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨z, h, e⟩ | ⟨z, h, e⟩) <;> obtain ⟨rfl, rfl⟩ := push_inj e
      · simpa using (mem_picks z).1 h
      · simpa using (mem_picks z).1 h
    · intro h
      cases b
      · exact .inr ⟨y, (mem_picks y).2 (by simpa using h), rfl⟩
      · exact .inl ⟨y, (mem_picks y).2 (by simpa using h), rfl⟩

theorem nodup_map {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup := List.pairwise_map.2 (h.imp fun ne e => ne (inj _ _ e))

theorem nodup_picks : ∀ n k, (picks n k).Nodup
  | 0, 0 => by simp [picks]
  | 0, _ + 1 => by simp [picks]
  | n + 1, 0 => nodup_map (fun _ _ e => (push_inj e).1) (nodup_picks n 0)
  | n + 1, k + 1 => by
    refine List.pairwise_append.2 ⟨nodup_map (fun _ _ e => (push_inj e).1) (nodup_picks n k),
      nodup_map (fun _ _ e => (push_inj e).1) (nodup_picks n (k + 1)), ?_⟩
    intro x hx x' hy same
    subst same
    obtain ⟨y, _, e⟩ := List.mem_map.1 hx
    obtain ⟨z, _, e'⟩ := List.mem_map.1 hy
    exact Bool.false_ne_true (push_inj (e'.trans e.symm)).2

theorem count_set (x y : Fin n → Bool) (i : Fin n) (h : ∀ j, j ≠ i → y j = x j) :
    count y ≤ count x + 1 := by
  have := total_change (f := fun j => if y j then 1 else 0) (g := fun j => if x j then 1 else 0)
    (i := i) fun j hj => by simp only [h j hj]
  simp only at this
  unfold count
  split at this <;> split at this <;> omega

theorem count_none : count (fun _ : Fin n => false) = 0 := by
  have := upto_bound (f := fun _ : Fin n => if false then 1 else 0) (b := 0) (fun _ => by simp) n
  simpa [count, total] using this

theorem count_pair (i j : Fin n) : count (pair i j) ≤ 2 := by
  have a := count_set (fun _ => false) (fun l => decide (l = i)) i fun l h => by simp [h]
  have b := count_set (fun l => decide (l = i)) (pair i j) j fun l h => by simp [h, pair]
  rw [count_none] at a
  omega

theorem atMost_closed (k : Nat) : Closed (AtMost (n := n) k) :=
  fun _ _ u h => Nat.le_trans (count_le u) h

theorem exists_out {x : Fin n → Bool} (h : count x < n) : ∃ i, x i = false := by
  refine Classical.byContradiction fun no => ?_
  have all : ∀ i, x i = true := fun i => by
    cases e : x i
    · exact absurd ⟨i, e⟩ no
    · rfl
  have : ∀ a, a ≤ n → upto (fun i => if x i then 1 else 0) a = a := by
    intro a
    induction a with
    | zero => exact fun _ => rfl
    | succ a ih =>
      intro ha
      have b := ih (by omega)
      simp only [upto, dif_pos (show a < n from ha), all, if_true] at b ⊢
      omega
  have := this n (Nat.le_refl _)
  unfold count total at h
  omega

theorem largest_atMost {k : Nat} (kn : k ≤ n) (x : Fin n → Bool) :
    Largest (AtMost k) x ↔ count x = k := by
  constructor
  · intro ⟨a, m⟩
    have a : count x ≤ k := a
    refine Classical.byContradiction fun ne => ?_
    obtain ⟨i, e⟩ := exists_out (x := x) (by omega)
    have c := count_set x (fun j => if j = i then true else x j) i fun j h => by simp [h]
    have := m (fun j => if j = i then true else x j) (show count _ ≤ k by omega) fun j h => by
      simp only; split
      · rfl
      · exact h
    have := congrFun this i
    simp [e] at this
  · intro e
    refine ⟨Nat.le_of_eq e, fun y hy u => Classical.byContradiction fun ne => ?_⟩
    have := count_lt u ne
    have : count y ≤ k := hy
    omega

/-- **Hidden solids that count.** If a box with `m` hidden parts of `q` places each is the rule "at
most `k` of the `n` plates are in", then `q ^ m` is at least the number of ways to choose `k` of `n`
things. One cord does the same. -/
theorem count_need {k : Nat} (k2 : 2 ≤ k) (kn : k ≤ n) {B : Box n m q}
    {sound : ∀ x h, B.Legal x h → AtMost k x} (is : (B.mech sound).Is (rule (AtMost k) flip)) :
    choose n k ≤ q ^ m := by
  rw [← picks_length]
  exact solids_need (atMost_closed k) (fun i j => Nat.le_trans (count_pair i j) k2)
    (nodup_picks n k) (fun t h => (largest_atMost kn t).2 ((mem_picks t).1 h)) is

/-- **One hidden solid that counts.** A box with one hidden part can be the rule "at most `k` of the
`n` plates are in" exactly when this part has at least as many places as there are ways to choose
`k` of `n` things. -/
theorem count_one {k : Nat} (k2 : 2 ≤ k) (kn : k ≤ n) (q : Nat) :
    (∃ (B : Box n 1 q) (sound : ∀ x h, B.Legal x h → AtMost k x),
      (B.mech sound).Is (rule (AtMost k) flip)) ↔ choose n k ≤ q := by
  rw [← picks_length]
  exact one_solid (atMost_closed k) (fun i j => Nat.le_trans (count_pair i j) k2)
    ⟨fun _ => false, by show count _ ≤ k; rw [count_none]; exact Nat.zero_le _⟩ (nodup_picks n k)
    (fun t => (mem_picks t).trans (largest_atMost kn t).symm) q

/-! ## How many cords -/

theorem total_zero : total (fun _ : Fin n => 0) = 0 := by
  have := upto_bound (f := fun _ : Fin n => 0) (b := 0) (fun _ => Nat.le_refl _) n
  simpa [total] using this

theorem total_one (v : Fin n) (a : Nat) : total (fun i => if i = v then a else 0) = a := by
  have := total_change (f := fun i => if i = v then a else 0) (g := fun _ => 0) (i := v)
    fun j hj => if_neg hj
  simp only [if_true, total_zero] at this
  omega

theorem upto_trade {f g f' g' : Fin n → Nat} (h : ∀ i, f i + g i = f' i + g' i) (a : Nat) :
    upto f a + upto g a = upto f' a + upto g' a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [upto]
    split
    · have := h ⟨a, by assumption⟩; omega
    · omega

/-- **Swapping defeats a cord.** Let two settings `a` and `b` arise from `u` and `v` by swapping the
places of some parts between the two. If a cord allows `a` and `b`, it allows `u` or `v`. So the
settings `u` and `v` need two cords if both are to be forbidden. -/
theorem Cord.trade (c : Cord n Q) {u v a b : Fin n → Q}
    (h : ∀ i, (a i = u i ∧ b i = v i) ∨ (a i = v i ∧ b i = u i)) (ha : c.Lets a) (hb : c.Lets b) :
    c.Lets u ∨ c.Lets v := by
  have := upto_trade (f := fun i => c.use i (u i)) (g := fun i => c.use i (v i))
    (f' := fun i => c.use i (a i)) (g' := fun i => c.use i (b i)) (fun i => by
      simp only
      rcases h i with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      exact Nat.add_comm _ _) n
  unfold Cord.Lets total at *
  omega

/-- All settings. -/
def settings (n : Nat) : List (Fin n → Bool) := (List.range (n + 1)).bind (picks n)

theorem mem_settings (x : Fin n → Bool) : x ∈ settings n :=
  List.mem_bind.2 ⟨count x, List.mem_range.2 (Nat.lt_succ_of_le (count_max x)), (mem_picks x).2 rfl⟩

/-- **Exactly the rules that pulling out never breaks.** Let every plate that is out leave the
cords alone. Then a rule can be made by cords exactly when pulling a plate out never breaks it and
it allows some setting. -/
theorem cords_iff_closed (A : (Fin n → Bool) → Prop) :
    (∃ (C : Nat) (F : Fin C → Cord n Bool), (∀ c i, (F c).use i false = 0) ∧
      ∀ x, Lets F x ↔ A x) ↔ Closed A ∧ ∃ x, A x := by
  constructor
  · intro ⟨C, F, out, same⟩
    refine ⟨fun x y u a => (same x).1 fun c => ?_, fun _ => false, (same _).1 fun c => ?_⟩
    · refine Nat.le_trans (upto_le (fun i => ?_) n) ((same y).2 a c)
      cases e : x i
      · rw [out]; exact Nat.zero_le _
      · rw [u i e]; exact Nat.le_refl _
    · unfold Cord.Lets
      simp only [out, total_zero]
      exact Nat.zero_le _
  · intro ⟨closed, x0, a0⟩
    have none : A fun _ => false := closed _ _ (fun i h => absurd h Bool.false_ne_true) a0
    have dec : ∀ x, Decidable (A x) := fun x => Classical.propDecidable _
    refine ⟨(settings n).length, fun c => if A (settings n)[c] then ⟨fun _ _ => 0, 0⟩ else
      ⟨fun i b => if ((settings n)[c] i && b) then 1 else 0, count (settings n)[c] - 1⟩, ?_, ?_⟩
    · intro c i
      simp only
      split <;> simp
    · intro x
      constructor
      · intro l
        refine Classical.byContradiction fun bad => ?_
        obtain ⟨c, hc, e⟩ := List.getElem_of_mem (mem_settings x)
        have := l ⟨c, hc⟩
        simp only [Fin.getElem_fin, e, if_neg bad] at this
        have ne : x ≠ fun _ => false := fun e => bad (e ▸ none)
        have pos := count_lt (x := fun _ => false) (y := x)
          (fun i h => absurd h Bool.false_ne_true) ne
        unfold Cord.Lets at this
        simp only [Bool.and_self] at this
        have : count x ≤ count x - 1 := this
        omega
      · intro a c
        simp only
        split
        · exact Nat.le_of_eq total_zero
        · rename_i bad
          have u : Under (fun i => (settings n)[c] i && x i) (settings n)[c] := fun i h => by
            simp only [Bool.and_eq_true] at h
            exact h.1
          have : count (fun i => (settings n)[c] i && x i) < count (settings n)[c] :=
            count_lt u fun e => bad (closed _ _ (fun i h => by
              have := congrFun e i
              simp only at this
              rw [h] at this
              simpa using this.symm) a)
          exact Nat.le_sub_one_of_lt this

/-- No two plates that are joined by `E` are both in. -/
def NoPair (E : Fin n → Fin n → Prop) (x : Fin n → Bool) : Prop :=
  ∀ i j, E i j → ¬ (x i = true ∧ x j = true)

open Classical in
/-- The cord that keeps plate `v` and its enemies apart. It is laced `n` times around `v` and once
around each of its enemies. -/
noncomputable def star (E : Fin n → Fin n → Prop) (v : Fin n) : Cord n Bool :=
  ⟨fun i b => if b = true then (if i = v then n else if E v i then 1 else 0) else 0, n⟩

theorem star_lets {E : Fin n → Fin n → Prop} (v : Fin n) {x : Fin n → Bool} (h : NoPair E x) :
    (star E v).Lets x := by
  show total _ ≤ n
  cases e : x v
  · have := upto_bound (f := fun i => (star E v).use i (x i)) (b := 1) (fun i => by
      unfold star
      simp only
      split
      · rename_i hi
        rw [if_neg fun k => by rw [k, e] at hi; exact Bool.false_ne_true hi]
        split <;> omega
      · omega) n
    rw [Nat.mul_one] at this
    exact this
  · have := upto_le (f := fun i => (star E v).use i (x i)) (g := fun i => if i = v then n else 0)
      (fun i => by
        unfold star
        simp only
        split
        · rename_i hi
          split
          · exact Nat.le_refl _
          · rw [if_neg fun k => h v i k ⟨e, hi⟩]; exact Nat.le_refl _
        · exact Nat.zero_le _) n
    exact Nat.le_trans this (Nat.le_of_eq (total_one v n))

theorem star_stops {E : Fin n → Fin n → Prop} {v j : Fin n} (ne : j ≠ v) (e : E v j)
    {x : Fin n → Bool} (hv : x v = true) (hj : x j = true) : ¬ (star E v).Lets x := by
  intro l
  have l : total (fun i => (star E v).use i (x i)) ≤ n := l
  have := upto_lt (f := fun i => if i = v then n else 0) (g := fun i => (star E v).use i (x i))
    (fun i => by
      simp only
      split
      · rename_i k; rw [k]; simp [star, hv]
      · exact Nat.zero_le _) (i := j) (by simp [star, hj, ne, e]) j.isLt
  have t := total_one v n
  unfold total at t l
  omega

/-- **The fewest cords for rules about pairs.** Some pairs of plates may not be in together, and no
three plates are forbidden pairwise. Then `C` cords can be this rule exactly when there are at most
`C` plates so that every forbidden pair contains one of them. This is the theorem of Chvatal and
Hammer, in the words of cords. A cord may also be laced so that pulling a plate out costs length. -/
theorem fewest_cords {E : Fin n → Fin n → Prop} (symm : ∀ i j, E i j → E j i)
    (noThree : ∀ i j k, E i j → E j k → ¬ E i k) (C : Nat) :
    (∃ F : Fin C → Cord n Bool, ∀ x, Lets F x ↔ NoPair E x) ↔
      ∃ S : List (Fin n), S.length ≤ C ∧ ∀ i j, E i j → i ∈ S ∨ j ∈ S := by
  have irr : ∀ i, ¬ E i i := fun i e => noThree i i i e e e
  constructor
  · intro ⟨F, same⟩
    have bad : ∀ i j, ¬ NoPair E (pair i j) → E i j := by
      intro i j h
      refine Classical.byContradiction fun no => h fun a b e ⟨ha, hb⟩ => ?_
      simp only [pair, decide_eq_true_eq] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact irr _ e
      · exact no e
      · exact no (symm _ _ e)
      · exact irr _ e
    have meet : ∀ c i j k l, E i j → E k l → ¬ (F c).Lets (pair i j) → ¬ (F c).Lets (pair k l) →
        i = k ∨ i = l ∨ j = k ∨ j = l := by
      intro c i j k l eij ekl h1 h2
      refine Classical.byContradiction fun no => ?_
      have ik : i ≠ k := fun h => no (.inl h)
      have il : i ≠ l := fun h => no (.inr (.inl h))
      have jk : j ≠ k := fun h => no (.inr (.inr (.inl h)))
      have jl : j ≠ l := fun h => no (.inr (.inr (.inr h)))
      have ij : i ≠ j := fun h => irr j (h ▸ eij)
      have kl : k ≠ l := fun h => irr l (h ▸ ekl)
      have cross : ∀ a b a' b', ((a = i ∧ a' = j) ∨ (a = j ∧ a' = i)) → b = k → b' = l →
          E a b ∨ E a' b' := by
        intro a b a' b' ha hb hb'
        refine Classical.byContradiction fun no => ?_
        have ga : NoPair E (pair a b) :=
          Classical.byContradiction fun h => no (.inl (bad _ _ h))
        have gb : NoPair E (pair a' b') :=
          Classical.byContradiction fun h => no (.inr (bad _ _ h))
        rcases (F c).trade (u := pair i j) (v := pair k l) (a := pair a b) (b := pair a' b')
          (fun m => by
            subst hb hb'
            rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · simp only [pair]
              by_cases m1 : m = a
              · subst m1; simp [*, Ne.symm]
              · by_cases m2 : m = a'
                · subst m2; simp [*, Ne.symm]
                · by_cases m3 : m = b
                  · subst m3; simp [*, Ne.symm]
                  · simp [*])
          ((same _).2 ga c) ((same _).2 gb c) with h | h
        · exact h1 h
        · exact h2 h
      have p := cross i k j l (.inl ⟨rfl, rfl⟩) rfl rfl
      have r := cross j k i l (.inr ⟨rfl, rfl⟩) rfl rfl
      rcases p with p | p <;> rcases r with r | r
      · exact noThree i j k eij r p
      · exact noThree i k l p ekl r
      · exact noThree j k l r ekl p
      · exact noThree i j l eij p r
    have center : ∀ c, ∃ v : List (Fin n), v.length ≤ 1 ∧
        ∀ i j, E i j → ¬ (F c).Lets (pair i j) → i ∈ v ∨ j ∈ v := by
      intro c
      by_cases any : ∃ i j, E i j ∧ ¬ (F c).Lets (pair i j)
      · obtain ⟨i, j, eij, hij⟩ := any
        by_cases all : ∀ k l, E k l → ¬ (F c).Lets (pair k l) → k = i ∨ l = i
        · refine ⟨[i], Nat.le_refl _, fun k l e h => ?_⟩
          simpa using all k l e h
        refine ⟨[j], Nat.le_refl _, fun k l e h => ?_⟩
        refine Classical.byContradiction fun no => all fun a b e' h' => ?_
        refine Classical.byContradiction fun no' => ?_
        have kj : k ≠ j := fun h => no (.inl (by simp [h]))
        have lj : l ≠ j := fun h => no (.inr (by simp [h]))
        have ai : a ≠ i := fun h => no' (.inl h)
        have bi : b ≠ i := fun h => no' (.inr h)
        have m1 := meet c i j k l eij e hij h
        have m2 := meet c i j a b eij e' hij h'
        have m3 := meet c k l a b e e' h h'
        rcases m1 with rfl | rfl | h1 | h1
        · rcases m2 with h2 | h2 | rfl | rfl
          · exact ai h2.symm
          · exact bi h2.symm
          · rcases m3 with h3 | h3 | h3 | h3
            · exact kj h3
            · exact bi h3.symm
            · exact lj h3
            · subst h3; exact noThree _ _ _ eij e' e
          · rcases m3 with h3 | h3 | h3 | h3
            · exact ai h3.symm
            · exact kj h3
            · subst h3; exact noThree _ _ _ eij (symm _ _ e') e
            · exact lj h3
        · rcases m2 with h2 | h2 | rfl | rfl
          · exact ai h2.symm
          · exact bi h2.symm
          · rcases m3 with h3 | h3 | h3 | h3
            · exact kj h3
            · subst h3; exact noThree _ _ _ eij e' (symm _ _ e)
            · exact lj h3
            · exact bi h3.symm
          · rcases m3 with h3 | h3 | h3 | h3
            · subst h3; exact noThree _ _ _ eij (symm _ _ e') (symm _ _ e)
            · exact kj h3
            · exact ai h3.symm
            · exact lj h3
        · exact kj h1.symm
        · exact lj h1.symm
      · exact ⟨[], Nat.zero_le _, fun i j e h => absurd ⟨i, j, e, h⟩ any⟩
    have gatherS : ∀ b, b ≤ C → ∃ S : List (Fin n), S.length ≤ b ∧ ∀ c : Fin C, c.val < b →
        ∀ i j, E i j → ¬ (F c).Lets (pair i j) → i ∈ S ∨ j ∈ S := by
      intro b
      induction b with
      | zero => exact fun _ => ⟨[], Nat.le_refl _, fun c h => absurd h (Nat.not_lt_zero _)⟩
      | succ b ih =>
        intro hb
        obtain ⟨S, len, hS⟩ := ih (by omega)
        obtain ⟨v, lv, hv⟩ := center ⟨b, hb⟩
        refine ⟨v ++ S, by rw [List.length_append]; omega, fun c hc i j e h => ?_⟩
        by_cases k : c.val = b
        · have : c = ⟨b, hb⟩ := Fin.ext k
          subst this
          exact (hv i j e h).imp (List.mem_append_left _) (List.mem_append_left _)
        · exact (hS c (by omega) i j e h).imp (List.mem_append_right _) (List.mem_append_right _)
    obtain ⟨S, len, hS⟩ := gatherS C (Nat.le_refl _)
    refine ⟨S, len, fun i j e => ?_⟩
    have : ¬ Lets F (pair i j) := fun l =>
      (same _).1 l i j e ⟨by simp [pair], by simp [pair]⟩
    obtain ⟨c, h⟩ := Classical.not_forall.1 this
    exact hS c c.isLt i j e h
  · intro ⟨S, len, cover⟩
    refine ⟨fun c => if h : c.val < S.length then star E S[c.val] else ⟨fun _ _ => 0, 0⟩,
      fun x => ⟨fun l i j e ⟨hi, hj⟩ => ?_, fun h c => ?_⟩⟩
    · have ne : i ≠ j := fun h => irr j (h ▸ e)
      rcases cover i j e with m | m <;> obtain ⟨p, hp, k⟩ := List.getElem_of_mem m
      · have := l ⟨p, by omega⟩
        simp only [dif_pos hp, k] at this
        exact star_stops ne.symm e hi hj this
      · have := l ⟨p, by omega⟩
        simp only [dif_pos hp, k] at this
        exact star_stops ne (symm _ _ e) hj hi this
    · simp only
      split
      · exact star_lets _ h
      · exact Nat.le_of_eq total_zero

/-- **Separate pairs need separate cords.** Plates come in `k` pairs, and the two plates of a pair
may not both be in. This takes exactly `k` cords. -/
theorem pairs_cords (k C : Nat) :
    (∃ F : Fin C → Cord (2 * k) Bool, ∀ x, Lets F x ↔
      NoPair (fun i j => i.val / 2 = j.val / 2 ∧ i ≠ j) x) ↔ k ≤ C := by
  rw [fewest_cords (fun i j h => ⟨h.1.symm, h.2.symm⟩) (fun a b c h h' h'' => by
    have := fun e => h.2 (Fin.ext e)
    have := fun e => h'.2 (Fin.ext e)
    have := fun e => h''.2 (Fin.ext e)
    have := h.1
    have := h'.1
    omega)]
  constructor
  · intro ⟨S, len, cover⟩
    refine Nat.le_trans ?_ len
    refine Nat.le_of_not_lt fun small => ?_
    obtain ⟨i, j, ij, hj, e⟩ := two_share S (fun p => if h : p < k then
        (if (⟨2 * p, by omega⟩ : Fin (2 * k)) ∈ S then ⟨2 * p, by omega⟩
          else ⟨2 * p + 1, by omega⟩) else ⟨0, by omega⟩) (fun p hp => by
      have h : p < k := by omega
      simp only [dif_pos h]
      split
      · assumption
      · rename_i no
        exact (cover ⟨2 * p, by omega⟩ ⟨2 * p + 1, by omega⟩ ⟨by simp only; omega, fun e => by
          have := congrArg Fin.val e; simp only at this; omega⟩).resolve_left no)
    simp only [dif_pos (show i < k by omega), dif_pos (show j < k by omega)] at e
    have e := congrArg Fin.val e
    have half : ∀ p (h : p < k), (if (⟨2 * p, by omega⟩ : Fin (2 * k)) ∈ S then
        (⟨2 * p, by omega⟩ : Fin (2 * k)) else ⟨2 * p + 1, by omega⟩).val / 2 = p := by
      intro p h
      by_cases m : (⟨2 * p, by omega⟩ : Fin (2 * k)) ∈ S
      · rw [if_pos m]; simp only; omega
      · rw [if_neg m]; simp only; omega
    have a := half i (by omega)
    have b := half j (by omega)
    rw [e] at a
    omega
  · intro h
    refine ⟨(List.range k).pmap (fun p (hp : p < k) => (⟨2 * p, by omega⟩ : Fin (2 * k)))
      (fun p hp => List.mem_range.1 hp), by simpa using h, fun i j ⟨e, ne⟩ => ?_⟩
    have ne : i.val ≠ j.val := fun e => ne (Fin.ext e)
    have := i.isLt
    have := j.isLt
    by_cases even : i.val % 2 = 0
    · exact .inl (List.mem_pmap.2 ⟨i.val / 2, List.mem_range.2 (by omega),
        Fin.ext (by simp only; omega)⟩)
    · exact .inr (List.mem_pmap.2 ⟨j.val / 2, List.mem_range.2 (by omega),
        Fin.ext (by simp only; omega)⟩)

end OneCord

#print axioms OneCord.wedges_are
#print axioms OneCord.cords_alike
#print axioms OneCord.solids_need
#print axioms OneCord.one_solid
#print axioms OneCord.count_need
#print axioms OneCord.count_one
#print axioms OneCord.cords_iff_closed
#print axioms OneCord.fewest_cords
#print axioms OneCord.pairs_cords
