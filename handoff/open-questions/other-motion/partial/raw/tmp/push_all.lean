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
Springs and snaps when the hand is weak. Which puzzles can one springy landscape play?

Prepend `Motion.lean`.

A mechanism with springs, humps or magnets stores energy. Draw it as a landscape. A place is an
arrangement of the mechanism and its height is the stored energy. The part rests in the wells. The
hand pushes it from one well to another one, and the hand is limited. This file says exactly which
puzzles arise. A landscape may have any number of dimensions and places, and a place may be next to
any others. There is one landscape and nothing that changes it.

What is proved:

* `carried_iff`. The hand can store a limited work and may carry the part over several wells before
  it lets go. This gives exactly the nested puzzles. Take for every position the position itself
  and everything one move away. Any two of these sets are disjoint or one contains the other one.
  One slider on a track with humps plays all of them. `carried_nested` holds for a hand that is
  stronger in some wells than in others.
* `one_track`. Every landscape can be replaced by one slider on a track, with the same wells at the
  same heights and one hump fewer than wells. It does the same for every hand at once.
* `snapped_iff`. If every push ends in the next well, the same hand plays exactly the finite puzzles
  in which one-way moves alone never lead around a circle.
* `wells_iff`. Now several wells may show the same position, as shelves of different height. Then
  n + k wells are enough for a puzzle with n positions exactly when some k positions meet every
  circle of one-way moves. So `every_puzzle` has at most 2 n wells, one landscape and no latch.
* `carried_shelves`. Shelves do not help in this way a hand that carries. After a one-way move from
  p to q, whatever is one move from q is one move from p.
* `force_plays_all`. If the force is limited and the work is not, one well for each position is
  enough for every puzzle. Steep and gentle ramps do it. `force_on_iff` is the version in which the
  push goes on through other wells. It gives exactly the puzzles in which two moves can be one.
* `pushes_iff`. A table of least pushes between all wells belongs to a landscape exactly when all
  pushes are positive and the sum around every triangle is the same in both directions.

Why. A way over a hump can be used from both sides. Only the height at which the hand starts
differs. So a one-way move always ends lower, and only moves in both directions can lead up again.

What was known. The sets that a hand reaches by carrying are the balls of an ultrametric space, and
two such balls are nested or disjoint. That is standard, and so is the drawing of lowest passes as
a tree: Becker and Karplus 1997, and Wales, Miller and Walsh 1998
(https://www-wales.ch.cam.ac.uk/pdf/NATURE.394.758.1998.pdf). DeVinney and Priebe, A new family of
proximity graphs, 2006 (https://www.cis.jhu.edu/~parky/CEP-Publications/DP-DAM2006.pdf), Theorem 2,
show that directed graphs without a circle of one-way arcs are exactly those of points in balls in
Euclidean space. `snapped_iff` gives the same graphs for landscapes. The triangle rule is the
criterion of Kolmogorov for reversible chains
(https://en.wikipedia.org/wiki/Kolmogorov%27s_criterion).
No earlier source was found for `wells_iff`. That is not a proof that none exists.

What is not covered. Nothing moves by its own speed: a part that snaps comes to rest in the next
well. In the version that carries, the hand gets back the work when the part goes down. Friction,
heat and wear are left out. Heights are whole numbers where a landscape is built. For the limits
any ordered heights will do. That a given landscape can be built from real springs is not shown.
-/

namespace LimitedPush
open Motion

variable {P W H : Type}

/-! ### Landscapes -/

/-- Heights are compared and nothing else. Whole numbers will do, and so do real numbers. -/
class Heights (H : Type) extends LE H where
  trans : ∀ {a b c : H}, a ≤ b → b ≤ c → a ≤ c
  total : ∀ a b : H, a ≤ b ∨ b ≤ a

instance : Heights Int where
  toLE := inferInstance
  trans := Int.le_trans
  total := Int.le_total

/-- **A springy landscape.** The places are all arrangements of the mechanism, of any kind and
number. The height is the energy that is stored in the springs there. The part rests in the wells
and nowhere else. Every way out of a well leads up, and every other place has a way down. -/
structure Springs (H W : Type) [Heights H] where
  Place : Type
  near : Place → Place → Prop
  symm : ∀ {x y}, near x y → near y x
  height : Place → H
  well : W → Place
  apart : ∀ {v w}, well v = well w → v = w
  low : ∀ w x, near (well w) x → ¬ height x ≤ height (well w)
  slides : ∀ x, (∀ w, x ≠ well w) → ∃ y, near x y ∧ ¬ height x ≤ height y

/-- A walk from `x` to `z`. All places between the two ends are `free` and at most `top` high. -/
inductive Thread {Place : Type} (near : Place → Place → Prop) (height : Place → H) [Heights H]
    (free : Place → Prop) (top : H) (x : Place) : Place → Prop
  | one {z} : near x z → Thread near height free top x z
  | more {y z} : Thread near height free top x y → free y → height y ≤ top → near y z →
      Thread near height free top x z

section thread

variable [Heights H] {Place : Type} {near : Place → Place → Prop} {height : Place → H}
  {free free' : Place → Prop} {top top' : H} {x y z : Place}

theorem Thread.after (h : near x y) (f : free y) (l : height y ≤ top)
    (t : Thread near height free top y z) : Thread near height free top x z := by
  induction t with
  | one n => exact .more (.one h) f l n
  | more _ f' l' n ih => exact .more ih f' l' n

theorem Thread.back (symm : ∀ {x y}, near x y → near y x)
    (t : Thread near height free top x y) : Thread near height free top y x := by
  induction t with
  | one n => exact .one (symm n)
  | more _ f l n ih => exact .after (symm n) f l ih

theorem Thread.join (t : Thread near height free top x y) (f : free y) (l : height y ≤ top)
    (u : Thread near height free top y z) : Thread near height free top x z := by
  induction u with
  | one n => exact .more t f l n
  | more _ f' l' n ih => exact .more ih f' l' n

theorem Thread.mono (t : Thread near height free top x y) (f : ∀ z, free z → free' z)
    (l : top ≤ top') : Thread near height free' top' x y := by
  induction t with
  | one n => exact .one n
  | more _ f' l' n ih => exact .more ih (f _ f') (Heights.trans l' l) n

end thread

namespace Springs

variable [Heights H]

/-- The places between the wells. -/
def Open (S : Springs H W) (x : S.Place) : Prop := ∀ w, x ≠ S.well w

/-- There is a way from one well to another one that is nowhere higher than `top`. It may lead
through other wells. -/
def Carry (S : Springs H W) (top : H) (v w : W) : Prop :=
  S.height (S.well v) ≤ top ∧ S.height (S.well w) ≤ top ∧
    Thread S.near S.height (fun _ => True) top (S.well v) (S.well w)

/-- The same for ways that meet no other well. -/
def Snap (S : Springs H W) (top : H) (v w : W) : Prop :=
  S.height (S.well v) ≤ top ∧ S.height (S.well w) ≤ top ∧
    Thread S.near S.height S.Open top (S.well v) (S.well w)

variable {S : Springs H W} {top top' : H} {u v w : W}

theorem Carry.back (h : S.Carry top v w) : S.Carry top w v := ⟨h.2.1, h.1, h.2.2.back S.symm⟩
theorem Snap.back (h : S.Snap top v w) : S.Snap top w v := ⟨h.2.1, h.1, h.2.2.back S.symm⟩

theorem Carry.mono (h : S.Carry top v w) (l : top ≤ top') : S.Carry top' v w :=
  ⟨Heights.trans h.1 l, Heights.trans h.2.1 l, h.2.2.mono (fun _ h => h) l⟩
theorem Snap.mono (h : S.Snap top v w) (l : top ≤ top') : S.Snap top' v w :=
  ⟨Heights.trans h.1 l, Heights.trans h.2.1 l, h.2.2.mono (fun _ h => h) l⟩

theorem Carry.join (h : S.Carry top u v) (k : S.Carry top v w) : S.Carry top u w :=
  ⟨h.1, k.2.1, h.2.2.join trivial h.2.1 k.2.2⟩

theorem Snap.carry (h : S.Snap top v w) : S.Carry top v w :=
  ⟨h.1, h.2.1, h.2.2.mono (fun _ _ => trivial) ((Heights.total top top).elim id id)⟩

end Springs

/-! ### Two kinds of puzzles -/

/-- `q` is `p` itself or one move away. -/
def Within (Z : Puzzle P) (p q : P) : Prop := q = p ∨ Z.move p q

/-- **Nested.** Take for every position the position itself and everything that is one move away.
Any two of these sets are disjoint, or one of them contains the other one. -/
def Nested (Z : Puzzle P) : Prop :=
  ∀ p q r, Within Z p r → Within Z q r →
    (∀ s, Within Z p s → Within Z q s) ∨ (∀ s, Within Z q s → Within Z p s)

/-- A move that has no move back. -/
def OneWay (Z : Puzzle P) (p q : P) : Prop := Z.move p q ∧ ¬ Z.move q p

/-- One step after the other, at least one. -/
inductive Trail (r : P → P → Prop) (p : P) : P → Prop
  | one {q} : r p q → Trail r p q
  | more {q s} : Trail r p q → r q s → Trail r p s

theorem Trail.join {r : P → P → Prop} {p q s : P} (t : Trail r p q) (u : Trail r q s) :
    Trail r p s := by
  induction u with
  | one h => exact .more t h
  | more _ h ih => exact .more ih h

theorem Trail.imp {r r' : P → P → Prop} (f : ∀ p q, r p q → r' p q) {p q : P}
    (t : Trail r p q) : Trail r' p q := by
  induction t with
  | one h => exact .one (f _ _ h)
  | more _ h ih => exact .more ih (f _ _ h)

/-- **Calm.** One-way moves alone never lead around a circle. -/
def Calm (Z : Puzzle P) : Prop := ∀ p, ¬ Trail (OneWay Z) p p

/-! ### What a limited hand can't do -/

section limits

variable [Heights H]

/-- Where the hand gets to from one well contains what it gets to from a well in there that is
not stronger. -/
theorem within_le {S : Springs H P} {top : P → H} {Z : Puzzle P}
    (same : ∀ p q, p ≠ q → (Z.move p q ↔ S.Carry (top p) p q)) {p q r : P}
    (hp : Within Z p r) (hq : Within Z q r) (l : top p ≤ top q) :
    ∀ s, Within Z p s → Within Z q s := by
  have go : ∀ {p q}, Within Z p q → p ≠ q → S.Carry (top p) p q := fun h ne =>
    (same _ _ ne).1 (h.resolve_left fun e => ne e.symm)
  intro s hs
  by_cases e : q = s
  · exact Or.inl e.symm
  refine Or.inr ((same q s e).2 ?_)
  have first : q ≠ p → S.Carry (top q) q p := by
    intro ne
    by_cases a : q = r
    · subst a
      exact ((go hp fun e => ne e.symm).mono l).back
    · by_cases b : p = r
      · subst b; exact go hq a
      · exact (go hq a).join ((go hp b).mono l).back
  by_cases a : q = p
  · subst a; exact go hs e |>.mono l
  · by_cases b : p = s
    · subst b; exact first a
    · exact (first a).join ((go hs b).mono l)

/-- **A hand that carries the part plays nested puzzles only.** The landscape may have any number
of dimensions. The hand may even be stronger in some wells than in others. -/
theorem carried_nested (S : Springs H P) (top : P → H) (Z : Puzzle P)
    (same : ∀ p q, p ≠ q → (Z.move p q ↔ S.Carry (top p) p q)) : Nested Z := fun p q _ hp hq =>
  (Heights.total (top p) (top q)).imp (within_le same hp hq) (within_le same hq hp)

/-- After a one-way snap the hand reaches less high than before. -/
theorem oneway_drop {S : Springs H W} {top : W → H} {v w : W} (there : S.Snap (top v) v w)
    (stuck : ¬ S.Snap (top w) w v) : ¬ top v ≤ top w := fun l => stuck (there.mono l).back

theorem trail_drop {r : P → P → Prop} {top : P → H} (drop : ∀ p q, r p q → ¬ top p ≤ top q)
    {p q : P} (t : Trail r p q) : ¬ top p ≤ top q := by
  induction t with
  | one h => exact drop _ _ h
  | @more q s _ h ih =>
    intro l
    exact ih (Heights.trans l ((Heights.total (top q) (top s)).resolve_left (drop _ _ h)))

/-- **A hand that snaps the part from well to well can't be driven around by one-way moves.** -/
theorem snapped_calm (S : Springs H P) (top : P → H) (Z : Puzzle P)
    (same : ∀ p q, p ≠ q → (Z.move p q ↔ S.Snap (top p) p q)) : Calm Z := by
  intro p t
  refine trail_drop (top := top) ?_ t ((Heights.total _ _).elim id id)
  intro p q ⟨a, b⟩
  have ne : p ≠ q := fun e => Z.changes p (by rw [← e] at a; exact a)
  exact oneway_drop ((same p q ne).1 a) fun c => b ((same q p ne.symm).2 c)

end limits

/-! ### Small tools -/

theorem count_le {α : Type} {f g : α → Bool} : ∀ l : List α,
    (∀ a, a ∈ l → f a = true → g a = true) → l.countP f ≤ l.countP g
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have ih := count_le l fun b m => h b (List.mem_cons_of_mem _ m)
    have ha := h a (List.mem_cons_self _ _)
    rw [List.countP_cons, List.countP_cons]
    cases e : f a
    · simp; omega
    · simp [ha e]; exact ih

theorem count_lt {α : Type} {f g : α → Bool} : ∀ l : List α,
    (∀ a, a ∈ l → f a = true → g a = true) → (∃ a, a ∈ l ∧ g a = true ∧ f a = false) →
    l.countP f < l.countP g
  | [], _, ⟨_, m, _⟩ => absurd m (List.not_mem_nil _)
  | a :: l, h, ⟨b, m, hg, hf⟩ => by
    have le := count_le l fun b m => h b (List.mem_cons_of_mem _ m)
    have ha := h a (List.mem_cons_self _ _)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 m with e | m
    · subst e
      simp [hg, hf]; omega
    · have ih := count_lt l (fun b m => h b (List.mem_cons_of_mem _ m)) ⟨b, m, hg, hf⟩
      cases e : f a
      · simp; omega
      · simp [ha e]; exact ih

/-- A rule about whole numbers that holds from some number on has a least number. -/
theorem least {r : Int → Prop} (up : ∀ a b, r a → a ≤ b → r b) {lo hi : Int}
    (low : ∀ a, r a → lo ≤ a) (some : r hi) : ∃ b, ∀ a, r a ↔ b ≤ a := by
  have go : ∀ (n : Nat) (hi : Int), r hi → hi ≤ lo + n → ∃ b, ∀ a, r a ↔ b ≤ a := by
    intro n
    induction n with
    | zero =>
      intro hi h l
      exact ⟨hi, fun a => ⟨fun h' => by have := low a h'; omega, up _ _ h⟩⟩
    | succ n ih =>
      intro hi h l
      by_cases h' : r (hi - 1)
      · exact ih _ h' (by omega)
      · refine ⟨hi, fun a => ⟨fun ha => ?_, up _ _ h⟩⟩
        apply Classical.byContradiction
        intro lt
        exact h' (up _ _ ha (by omega))
  have := low hi some
  exact go (hi - lo).toNat hi some (by rw [Int.toNat_of_nonneg (by omega)]; omega)

theorem least_in [Heights H] {α : Type} (f : α → H) (c : α → Prop) : ∀ l : List α,
    (∃ a, a ∈ l ∧ c a) → ∃ a, a ∈ l ∧ c a ∧ ∀ b, b ∈ l → c b → f a ≤ f b
  | [], ⟨_, m, _⟩ => absurd m (List.not_mem_nil _)
  | a :: l, h => by
    by_cases rest : ∃ a, a ∈ l ∧ c a
    · obtain ⟨b, hb, cb, min⟩ := least_in f c l rest
      by_cases ca : c a ∧ f a ≤ f b
      · refine ⟨a, List.mem_cons_self _ _, ca.1, fun d hd cd => ?_⟩
        rcases List.mem_cons.1 hd with e | hd
        · rw [e]; exact (Heights.total _ _).elim id id
        · exact Heights.trans ca.2 (min d hd cd)
      · refine ⟨b, List.mem_cons_of_mem _ hb, cb, fun d hd cd => ?_⟩
        rcases List.mem_cons.1 hd with e | hd
        · subst e; exact (Heights.total _ _).resolve_right fun l => ca ⟨cd, l⟩
        · exact min d hd cd
    · obtain ⟨b, hb, cb⟩ := h
      have e : b = a := (List.mem_cons.1 hb).resolve_right fun m => rest ⟨b, m, cb⟩
      subst e
      refine ⟨b, List.mem_cons_self _ _, cb, fun d hd cd => ?_⟩
      have e := (List.mem_cons.1 hd).resolve_right fun m => rest ⟨d, m, cd⟩
      rw [e]; exact (Heights.total _ _).elim id id

/-! ### One slider on a humpy track -/

/-- The landscape is a track with `m` humps and `m + 1` wells. Its places are numbered from 0 to
`2 m`. Each place is next to the one before and the one after it. The even places are the wells. -/
def OnTrack [Heights H] (T : Springs H P) (m : Nat) : Prop :=
  ∃ number : T.Place → Nat, (∀ x y, number x = number y → x = y) ∧
    (∀ i, (∃ x, number x = i) ↔ i ≤ 2 * m) ∧
    (∀ x y, T.near x y ↔ number x + 1 = number y ∨ number y + 1 = number x) ∧
    ∀ x, (∃ p, x = T.well p) ↔ number x % 2 = 0

/-- A table of lowest passes. The pass from one well to a third one is at most as high as the
higher one of two passes over a second well. -/
structure Passes [Heights H] (E : P → H) (B : P → P → H) : Prop where
  symm : ∀ p q top, B p q ≤ top → B q p ≤ top
  join : ∀ p q r top, p ≠ r → p ≠ q → q ≠ r → B p q ≤ top → B q r ≤ top → B p r ≤ top
  high : ∀ p q, p ≠ q → ¬ B p q ≤ E p

/-- The wells of a list stand in a row such that the lowest pass between two wells is the highest
gap between them. -/
theorem in_row [Heights H] {E : P → H} {B : P → P → H} (pass : Passes E B) :
    ∀ (k : Nat) (l : List P), l.length ≤ k → l ≠ [] →
    ∃ (m : Nat) (pos : P → Nat) (at_ : Nat → P) (gap : Nat → H),
      (∀ x, x ∈ l → pos x ≤ m ∧ at_ (pos x) = x) ∧
      (∀ i, i ≤ m → at_ i ∈ l ∧ pos (at_ i) = i) ∧
      ∀ x y, x ∈ l → y ∈ l → pos x < pos y → ∀ top,
        (B x y ≤ top ↔ ∀ i, pos x ≤ i → i < pos y → gap i ≤ top) := by
  have dec : DecidableEq P := fun _ _ => Classical.propDecidable _
  intro k
  induction k with
  | zero =>
    intro l h ne
    cases l with
    | nil => exact absurd rfl ne
    | cons a l => simp at h
  | succ k ih =>
    intro l len ne
    by_cases two : ∃ x y, x ∈ l ∧ y ∈ l ∧ x ≠ y
    · -- the closest pair
      obtain ⟨⟨p, q⟩, hpq, diff, min⟩ := least_in (fun x : P × P => B x.1 x.2)
        (fun x => x.1 ≠ x.2) (l.bind fun x => l.map fun y => (x, y)) (by
          obtain ⟨x, y, hx, hy, ne⟩ := two
          exact ⟨(x, y), List.mem_bind.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩, ne⟩)
      have diff : p ≠ q := diff
      have hpq : p ∈ l ∧ q ∈ l := by
        obtain ⟨x, hx, m⟩ := List.mem_bind.1 hpq
        obtain ⟨y, hy, e⟩ := List.mem_map.1 m
        cases e
        exact ⟨hx, hy⟩
      obtain ⟨hp, hq⟩ := hpq
      have min : ∀ x y, x ∈ l → y ∈ l → x ≠ y → ∀ top, B x y ≤ top → B p q ≤ top := by
        intro x y hx hy ne top le
        exact Heights.trans (min (x, y)
          (List.mem_bind.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩) ne) le
      -- everything sees `p` and `q` alike
      have twin : ∀ x, x ∈ l → x ≠ p → x ≠ q → ∀ top, B p x ≤ top ↔ B q x ≤ top := by
        intro x hx a b top
        constructor
        · intro h
          exact pass.join q p x top (Ne.symm b) (Ne.symm diff) (Ne.symm a)
            (pass.symm _ _ _ (min p x hp hx (Ne.symm a) top h)) h
        · intro h
          exact pass.join p q x top (Ne.symm a) diff (Ne.symm b) (min q x hq hx (Ne.symm b) top h) h
      have mem : ∀ x, x ∈ l.filter (fun x => decide (x ≠ p)) ↔ x ∈ l ∧ x ≠ p := by
        intro x; simp [List.mem_filter]
      have hq' := (mem q).2 ⟨hq, Ne.symm diff⟩
      have short : (l.filter (fun x => decide (x ≠ p))).length ≤ k := by
        have a : l.countP (fun x => decide (x ≠ p)) < l.countP (fun _ => true) :=
          count_lt l (fun _ _ _ => rfl) ⟨p, hp, rfl, by simp⟩
        have b : l.countP (fun _ => true) ≤ l.length := List.countP_le_length _
        rw [← List.countP_eq_length_filter]
        omega
      obtain ⟨m, pos, at_, gap, one, onto, law⟩ := ih _ short (List.ne_nil_of_mem hq')
      have law : ∀ x y, x ∈ l → y ∈ l → x ≠ p → y ≠ p → pos x < pos y → ∀ top,
          (B x y ≤ top ↔ ∀ i, pos x ≤ i → i < pos y → gap i ≤ top) := fun x y hx hy a b =>
        law x y ((mem x).2 ⟨hx, a⟩) ((mem y).2 ⟨hy, b⟩)
      have one : ∀ x, x ∈ l → x ≠ p → pos x ≤ m ∧ at_ (pos x) = x := fun x hx a =>
        one x ((mem x).2 ⟨hx, a⟩)
      have onto : ∀ i, i ≤ m → at_ i ∈ l ∧ at_ i ≠ p ∧ pos (at_ i) = i := fun i hi =>
        let ⟨a, b⟩ := onto i hi
        let ⟨a, c⟩ := (mem _).1 a
        ⟨a, c, b⟩
      have same : ∀ x, x ∈ l → x ≠ p → pos x = pos q → x = q := fun x hx a e => by
        rw [← (one x hx a).2, e, (one q hq (Ne.symm diff)).2]
      have hm := (one q hq (Ne.symm diff)).1
      refine ⟨m + 1, fun x => if x = p then pos q + 1 else if pos x ≤ pos q then pos x
          else pos x + 1, fun i => if i ≤ pos q then at_ i else if i = pos q + 1 then p
          else at_ (i - 1), fun i => if i < pos q then gap i else if i = pos q then B p q
          else gap (i - 1), ?_, ?_, ?_⟩
      · intro x hx
        by_cases e : x = p
        · simp only [if_pos e]
          refine ⟨by omega, ?_⟩
          rw [if_neg (by omega), e]; simp
        · simp only [if_neg e]
          obtain ⟨a, b⟩ := one x hx e
          by_cases c : pos x ≤ pos q
          · simp only [if_pos c]; exact ⟨by omega, b⟩
          · simp only [if_neg c]
            refine ⟨by omega, ?_⟩
            rw [if_neg (by omega), if_neg (by omega)]
            exact b
      · intro i hi
        by_cases c : i ≤ pos q
        · simp only [if_pos c]
          obtain ⟨a, b, d⟩ := onto i (by omega)
          refine ⟨a, ?_⟩
          rw [if_neg b, d, if_pos c]
        · by_cases c' : i = pos q + 1
          · subst c'
            simp only [if_neg c, if_pos]
            exact ⟨hp, trivial⟩
          · simp only [if_neg c, if_neg c']
            obtain ⟨a, b, d⟩ := onto (i - 1) (by omega)
            refine ⟨a, ?_⟩
            rw [if_neg b, d, if_neg (by omega)]
            omega
      · intro x y hx hy lt top
        by_cases ex : x = p
        · subst ex
          have ey : y ≠ x := by
            intro e; subst e; exact absurd lt (Nat.lt_irrefl _)
          simp only [if_pos, if_neg ey] at lt ⊢
          have far : ¬ pos y ≤ pos q := by
            intro h; rw [if_pos h] at lt; omega
          rw [if_neg far] at lt ⊢
          have yq : y ≠ q := by intro e; subst e; exact far (Nat.le_refl _)
          rw [twin y hy ey yq, law q y hq hy (Ne.symm diff) ey (by omega) top]
          constructor
          · intro h i a b
            rw [if_neg (by omega), if_neg (by omega)]
            exact h _ (by omega) (by omega)
          · intro h i a b
            have := h (i + 1) (by omega) (by omega)
            rw [if_neg (by omega), if_neg (by omega)] at this
            exact this
        · by_cases ey : y = p
          · subst ey
            simp only [if_pos, if_neg ex] at lt ⊢
            have near : pos x ≤ pos q := by
              apply Classical.byContradiction
              intro h; rw [if_neg h] at lt; omega
            rw [if_pos near] at lt ⊢
            by_cases xq : x = q
            · subst xq
              constructor
              · intro h i a b
                have e : i = pos x := by omega
                rw [if_neg (by omega), if_pos e]
                exact pass.symm _ _ _ h
              · intro h
                have := h (pos x) (Nat.le_refl _) (by omega)
                rw [if_neg (by omega), if_pos rfl] at this
                exact pass.symm _ _ _ this
            · have lt' : pos x < pos q := by
                have : pos x ≠ pos q := fun e => xq (same x hx ex e)
                omega
              have t := twin x hx ex xq top
              have t : B x y ≤ top ↔ B x q ≤ top :=
                ⟨fun h => pass.symm _ _ _ (t.1 (pass.symm _ _ _ h)),
                  fun h => pass.symm _ _ _ (t.2 (pass.symm _ _ _ h))⟩
              rw [t]
              constructor
              · intro h i a b
                by_cases c : i < pos q
                · rw [if_pos c]
                  exact (law x q hx hq ex (Ne.symm diff) lt' top).1 h i a c
                · rw [if_neg c, if_pos (by omega)]
                  exact min x q hx hq xq top h
              · intro h
                refine (law x q hx hq ex (Ne.symm diff) lt' top).2 fun i a b => ?_
                have := h i a (by omega)
                rwa [if_pos b] at this
          · simp only [if_neg ex, if_neg ey] at lt ⊢
            have lt' : pos x < pos y := by
              by_cases a : pos x ≤ pos q <;> by_cases b : pos y ≤ pos q <;>
                simp only [a, b, if_true, if_false] at lt <;> omega
            have xy : x ≠ y := by intro e; subst e; omega
            rw [law x y hx hy ex ey lt' top]
            by_cases b : pos y ≤ pos q
            · rw [if_pos b, if_pos (by omega : pos x ≤ pos q)]
              constructor
              · intro h i c d
                rw [if_pos (by omega)]; exact h i c d
              · intro h i c d
                have := h i c d
                rwa [if_pos (by omega)] at this
            · rw [if_neg b]
              by_cases a : pos x ≤ pos q
              · rw [if_pos a]
                constructor
                · intro h i c d
                  by_cases e : i < pos q
                  · rw [if_pos e]; exact h i c (by omega)
                  · by_cases e' : i = pos q
                    · rw [if_neg e, if_pos e']
                      exact min x y hx hy xy top ((law x y hx hy ex ey lt' top).2 h)
                    · rw [if_neg e, if_neg e']; exact h _ (by omega) (by omega)
                · intro h i c d
                  by_cases e : i < pos q
                  · have := h i c (by omega)
                    rwa [if_pos e] at this
                  · have := h (i + 1) (by omega) (by omega)
                    rwa [if_neg (by omega), if_neg (by omega)] at this
              · rw [if_neg a]
                constructor
                · intro h i c d
                  rw [if_neg (by omega), if_neg (by omega)]
                  exact h _ (by omega) (by omega)
                · intro h i c d
                  have := h (i + 1) (by omega) (by omega)
                  rwa [if_neg (by omega), if_neg (by omega)] at this
    · cases l with
      | nil => exact absurd rfl ne
      | cons a l =>
        have all : ∀ x, x ∈ a :: l → x = a := fun x hx =>
          Classical.byContradiction fun ne => two ⟨x, a, hx, List.mem_cons_self _ _, ne⟩
        refine ⟨0, fun _ => 0, fun _ => a, fun _ => E a,
          fun x hx => ⟨Nat.le_refl _, (all x hx).symm⟩,
          fun i hi => ⟨List.mem_cons_self _ _, (Nat.le_zero.1 hi).symm⟩,
          fun x y _ _ lt => absurd lt (by simp)⟩

/-- **Any table of lowest passes is the table of a track.** -/
theorem track [Heights H] [Listed P] (p0 : P) {E : P → H} {B : P → P → H} (pass : Passes E B) :
    ∃ (T : Springs H P) (m : Nat), OnTrack T m ∧ (∀ p, T.height (T.well p) = E p) ∧
      ∀ top p q, p ≠ q → (T.Carry top p q ↔ B p q ≤ top) := by
  obtain ⟨m, pos, at_, gap, one, onto, law⟩ := in_row pass _ (Listed.all : List P)
    (Nat.le_refl _) (List.ne_nil_of_mem (Listed.complete p0))
  have one := fun x => one x (Listed.complete x)
  have law := fun x y => law x y (Listed.complete x) (Listed.complete y)
  have inj : ∀ {x y}, pos x = pos y → x = y := fun {x y} e => by
    rw [← (one x).2, e, (one y).2]
  -- a gap is higher than the wells beside it
  have step : ∀ i, i < m → ∀ top, (B (at_ i) (at_ (i + 1)) ≤ top ↔ gap i ≤ top) := by
    intro i hi top
    have a := (onto i (by omega)).2
    have b := (onto (i + 1) (by omega)).2
    rw [law _ _ (by omega) top, a, b]
    exact ⟨fun h => h i (Nat.le_refl _) (by omega), fun h j c d => by
      have : j = i := by omega
      rw [this]; exact h⟩
  have differ : ∀ i, i < m → at_ i ≠ at_ (i + 1) := by
    intro i hi e
    have a := (onto i (by omega)).2
    have b := (onto (i + 1) (by omega)).2
    rw [e] at a; omega
  have left : ∀ i, i < m → ¬ gap i ≤ E (at_ i) := fun i hi h =>
    pass.high _ _ (differ i hi) ((step i hi _).2 h)
  have right : ∀ i, i < m → ¬ gap i ≤ E (at_ (i + 1)) := fun i hi h =>
    pass.high _ _ (Ne.symm (differ i hi)) (pass.symm _ _ _ ((step i hi _).2 h))
  let height : {i : Nat // i ≤ 2 * m} → H := fun i =>
    if i.val % 2 = 0 then E (at_ (i.val / 2)) else gap (i.val / 2)
  have even : ∀ i (h : 2 * i ≤ 2 * m), height ⟨2 * i, h⟩ = E (at_ i) := by
    intro i _
    show (if (2 * i) % 2 = 0 then E (at_ (2 * i / 2)) else gap (2 * i / 2)) = _
    rw [if_pos (by omega), show 2 * i / 2 = i by omega]
  have odd : ∀ i (h : 2 * i + 1 ≤ 2 * m), height ⟨2 * i + 1, h⟩ = gap i := by
    intro i _
    show (if (2 * i + 1) % 2 = 0 then E (at_ ((2 * i + 1) / 2)) else gap ((2 * i + 1) / 2)) = _
    rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
  have le2 : ∀ p, 2 * pos p ≤ 2 * m := fun p => by have := (one p).1; omega
  let T : Springs H P :=
    { Place := {i : Nat // i ≤ 2 * m}
      near := fun x y => x.val + 1 = y.val ∨ y.val + 1 = x.val
      symm := fun h => h.symm
      height := height
      well := fun p => ⟨2 * pos p, le2 p⟩
      apart := fun e => inj (by have := congrArg Subtype.val e; simp at this; omega)
      low := by
        intro p ⟨j, hj⟩ n
        have n : 2 * pos p + 1 = j ∨ j + 1 = 2 * pos p := n
        have hp := (one p).1
        show ¬ height ⟨j, hj⟩ ≤ height ⟨2 * pos p, le2 p⟩
        rw [even (pos p) (le2 p)]
        rcases n with n | n
        · subst n
          rw [odd]
          exact left _ (by omega)
        · obtain ⟨i, e⟩ : ∃ i, pos p = i + 1 := ⟨pos p - 1, by omega⟩
          have : j = 2 * i + 1 := by omega
          subst this
          rw [odd, e]
          exact right i (by omega)
      slides := by
        intro ⟨j, hj⟩ h
        have o : j % 2 = 1 := by
          apply Classical.byContradiction
          intro o
          refine h (at_ (j / 2)) (Subtype.ext ?_)
          show j = 2 * pos (at_ (j / 2))
          rw [(onto (j / 2) (by omega)).2]
          omega
        obtain ⟨i, e⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
        subst e
        refine ⟨⟨2 * i, by omega⟩, Or.inr rfl, ?_⟩
        show ¬ height _ ≤ height _
        rw [odd, even]
        exact left i (by omega) }
  have under : ∀ i, i < m → ∀ {top}, gap i ≤ top → E (at_ i) ≤ top ∧ E (at_ (i + 1)) ≤ top :=
    fun i hi top h => ⟨Heights.trans ((Heights.total _ _).resolve_right (left i hi)) h,
      Heights.trans ((Heights.total _ _).resolve_right (right i hi)) h⟩
  -- a walk on the track meets every place in between
  have all : ∀ top (x z : T.Place), Thread T.near T.height (fun _ => True) top x z →
      ∀ k : T.Place, (x.val < k.val ∧ k.val < z.val) ∨ (z.val < k.val ∧ k.val < x.val) →
        T.height k ≤ top := by
    intro top x z t
    induction t with
    | @one z n =>
      intro k hk
      have n : x.val + 1 = z.val ∨ z.val + 1 = x.val := n
      omega
    | @more y z _ _ l n ih =>
      intro k hk
      have n : y.val + 1 = z.val ∨ z.val + 1 = y.val := n
      by_cases e : k.val = y.val
      · rw [Subtype.ext e]; exact l
      · exact ih k (by omega)
  have way : ∀ top (n i : Nat) (hi : i ≤ 2 * m) (hj : i + n + 1 ≤ 2 * m),
      (∀ k : T.Place, i < k.val → k.val < i + n + 1 → T.height k ≤ top) →
      Thread T.near T.height (fun _ => True) top ⟨i, hi⟩ ⟨i + n + 1, hj⟩ := by
    intro top n i hi
    induction n with
    | zero => exact fun _ _ => .one (Or.inl rfl)
    | succ n ih =>
      intro hj h
      refine .more (ih (by omega) fun k a b => h k a (by omega)) trivial
        (h ⟨i + n + 1, by omega⟩ ?_ ?_) (Or.inl rfl)
      · show i < i + n + 1; omega
      · show i + n + 1 < i + (n + 1) + 1; omega
  have base : ∀ p, T.height (T.well p) = E p := by
    intro p
    show height ⟨2 * pos p, le2 p⟩ = _
    rw [even, (one p).2]
  have main : ∀ top p q, pos p < pos q → (T.Carry top p q ↔ B p q ≤ top) := by
    intro top p q lt
    have hq := (one q).1
    rw [law p q lt]
    constructor
    · intro ⟨_, _, t⟩ i a b
      have := all top _ _ t ⟨2 * i + 1, by omega⟩ (Or.inl ⟨by
        show 2 * pos p < 2 * i + 1; omega, by show 2 * i + 1 < 2 * pos q; omega⟩)
      have e : T.height ⟨2 * i + 1, by omega⟩ = gap i := odd i _
      rwa [e] at this
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · rw [base]
        have := (under (pos p) (by omega) (h _ (Nat.le_refl _) lt)).1
        rwa [(one p).2] at this
      · rw [base]
        have := (under (pos q - 1) (by omega) (h _ (by omega) (by omega))).2
        rwa [show pos q - 1 + 1 = pos q by omega, (one q).2] at this
      · have t := way top (2 * pos q - 2 * pos p - 1) (2 * pos p) (le2 p) (by omega) ?_
        · have e : (⟨2 * pos p + (2 * pos q - 2 * pos p - 1) + 1, by omega⟩ : T.Place)
              = T.well q := Subtype.ext (by
            show 2 * pos p + (2 * pos q - 2 * pos p - 1) + 1 = 2 * pos q; omega)
          rw [e] at t
          exact t
        · intro ⟨k, hk⟩ a b
          have a : 2 * pos p < k := a
          have b : k < 2 * pos p + (2 * pos q - 2 * pos p - 1) + 1 := b
          rcases Nat.mod_two_eq_zero_or_one k with o | o
          · obtain ⟨i, e⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
            subst e
            have e : T.height ⟨2 * i, hk⟩ = E (at_ i) := even i _
            rw [e]
            exact (under i (by omega) (h i (by omega) (by omega))).1
          · obtain ⟨i, e⟩ : ∃ i, k = 2 * i + 1 := ⟨k / 2, by omega⟩
            subst e
            have e : T.height ⟨2 * i + 1, hk⟩ = gap i := odd i _
            rw [e]
            exact h i (by omega) (by omega)
  refine ⟨T, m, ⟨Subtype.val, fun _ _ => Subtype.ext, fun i => ⟨fun ⟨x, e⟩ => e ▸ x.2, fun h =>
    ⟨⟨i, h⟩, rfl⟩⟩, fun _ _ => Iff.rfl, fun x => ⟨fun ⟨p, e⟩ => ?_, fun h => ?_⟩⟩, base, ?_⟩
  · rw [e]; show 2 * pos p % 2 = 0; omega
  · refine ⟨at_ (x.val / 2), Subtype.ext ?_⟩
    show x.val = 2 * pos (at_ (x.val / 2))
    have := x.2
    rw [(onto (x.val / 2) (by omega)).2]
    omega
  · intro top p q ne
    have : pos p ≠ pos q := fun e => ne (inj e)
    rcases Nat.lt_or_gt_of_ne this with lt | lt
    · exact main top p q lt
    · exact ⟨fun h => pass.symm _ _ _ ((main top q p lt).1 h.back),
        fun h => ((main top q p lt).2 (pass.symm _ _ _ h)).back⟩

/-- The lowest passes of a landscape. -/
theorem passes_of [Heights H] {S : Springs H P} {B : P → P → H}
    (lowest : ∀ top p q, p ≠ q → (S.Carry top p q ↔ B p q ≤ top)) :
    Passes (fun p => S.height (S.well p)) B := by
  refine ⟨fun p q top h => ?_, fun p q r top a b c h k => ?_, fun p q ne h => ?_⟩
  · by_cases e : p = q
    · rw [← e] at h ⊢; exact h
    · exact (lowest top q p (Ne.symm e)).1 ((lowest top p q e).2 h).back
  · exact (lowest top p r a).1 (((lowest top p q b).2 h).join ((lowest top q r c).2 k))
  · obtain ⟨_, l, t⟩ := (lowest _ p q ne).2 h
    have : ∀ z, Thread S.near S.height (fun _ => True) (S.height (S.well p)) (S.well p) z →
        S.height z ≤ S.height (S.well p) → False := by
      intro z t
      induction t with
      | one n => exact S.low p _ n
      | more _ _ l _ ih => exact fun _ => ih l
    exact this _ t l

/-- **One slider on one track does what any landscape does, for every hand at once.** -/
theorem one_track [Heights H] [Listed P] (p0 : P) (S : Springs H P) (B : P → P → H)
    (lowest : ∀ top p q, p ≠ q → (S.Carry top p q ↔ B p q ≤ top)) :
    ∃ (T : Springs H P) (m : Nat), OnTrack T m ∧
      (∀ p, T.height (T.well p) = S.height (S.well p)) ∧
      ∀ top p q, p ≠ q → (T.Carry top p q ↔ S.Carry top p q) := by
  obtain ⟨T, m, a, b, c⟩ := track p0 (passes_of lowest)
  exact ⟨T, m, a, b, fun top p q ne => (c top p q ne).trans (lowest top p q ne).symm⟩

/-- With heights in whole numbers there is always a lowest pass. -/
theorem lowest_pass (S : Springs Int P) (joined : ∀ p q, p ≠ q → ∃ top, S.Carry top p q) :
    ∃ B : P → P → Int, ∀ top p q, p ≠ q → (S.Carry top p q ↔ B p q ≤ top) := by
  have h : ∀ p q, ∃ b : Int, p ≠ q → ∀ top, S.Carry top p q ↔ b ≤ top := by
    intro p q
    by_cases e : p = q
    · exact ⟨0, fun ne => absurd e ne⟩
    · obtain ⟨hi, h⟩ := joined p q e
      obtain ⟨b, hb⟩ := least (r := fun top => S.Carry top p q) (fun _ _ h l => h.mono l)
        (fun _ h => h.1) h
      exact ⟨b, fun _ => hb⟩
  exact ⟨fun p q => (h p q).choose, fun top p q ne => (h p q).choose_spec ne top⟩

theorem one_track_int [Listed P] (p0 : P) (S : Springs Int P)
    (joined : ∀ p q, p ≠ q → ∃ top, S.Carry top p q) :
    ∃ (T : Springs Int P) (m : Nat), OnTrack T m ∧
      (∀ p, T.height (T.well p) = S.height (S.well p)) ∧
      ∀ top p q, p ≠ q → (T.Carry top p q ↔ S.Carry top p q) :=
  let ⟨B, h⟩ := lowest_pass S joined
  one_track p0 S B h

/-! ### Nested puzzles on a track -/

/-- **Every finite nested puzzle is played by one slider on one track.** -/
theorem nested_track [Listed P] (p0 : P) (Z : Puzzle P) (nested : Nested Z) :
    ∃ (T : Springs Int P) (m : Nat) (F : Int), 0 < F ∧ OnTrack T m ∧
      ∀ p q, p ≠ q → (Z.move p q ↔ T.Carry (T.height (T.well p) + F) p q) := by
  have dec : ∀ p q, Decidable (Within Z p q) := fun _ _ => Classical.propDecidable _
  let all : List P := Listed.all
  let sz : P → Nat := fun p => all.countP fun q => decide (Within Z p q)
  let n := all.length
  have small : ∀ p, sz p ≤ n := fun p => List.countP_le_length _
  -- both in one set with at most `k` members
  let r : P → P → Int → Prop := fun p q k =>
    (n : Int) < k ∨ ∃ s, Within Z s p ∧ Within Z s q ∧ (sz s : Int) ≤ k
  have up : ∀ p q a b, r p q a → a ≤ b → r p q b := by
    intro p q a b h l
    rcases h with h | ⟨s, x, y, h⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨s, x, y, by omega⟩
  have pos : ∀ p q a, r p q a → (0 : Int) ≤ a := by
    intro p q a h
    rcases h with h | ⟨_, _, _, h⟩ <;> omega
  have ex : ∀ p q, ∃ b, ∀ a, r p q a ↔ b ≤ a := fun p q =>
    least (up p q) (pos p q) (Or.inl (Int.lt_succ (n : Int)) : r p q (n + 1))
  let B : P → P → Int := fun p q => (ex p q).choose + (n + 1)
  have spec : ∀ p q top, B p q ≤ top ↔ r p q (top - (n + 1)) := by
    intro p q top
    rw [(ex p q).choose_spec]
    show (ex p q).choose + (n + 1) ≤ top ↔ _
    constructor <;> intro h <;> omega
  -- a smaller set that meets a bigger one lies in it
  have inside : ∀ {s t x}, Within Z s x → Within Z t x → sz s ≤ sz t →
      ∀ y, Within Z s y → Within Z t y := by
    intro s t x hs ht l y hy
    rcases nested s t x hs ht with h | h
    · exact h y hy
    · apply Classical.byContradiction
      intro no
      have : sz t < sz s := count_lt all (fun a _ h' => decide_eq_true (h a (of_decide_eq_true h')))
        ⟨y, Listed.complete y, decide_eq_true hy, decide_eq_false no⟩
      omega
  have pass : Passes (fun p => (sz p : Int)) B := by
    refine ⟨?_, ?_, ?_⟩
    · intro p q top h
      rw [spec] at h ⊢
      exact h.imp id fun ⟨s, a, b, c⟩ => ⟨s, b, a, c⟩
    · intro p q t top _ _ _ h k
      rw [spec] at h k ⊢
      rcases h with h | ⟨s, a, b, c⟩
      · exact Or.inl h
      · rcases k with k | ⟨s', a', b', c'⟩
        · exact Or.inl k
        · refine Or.inr ?_
          rcases Nat.le_total (sz s) (sz s') with l | l
          · exact ⟨s', inside b a' l _ a, b', c'⟩
          · exact ⟨s, a, inside a' b l _ b', c⟩
    · intro p q _ h
      rw [spec] at h
      have := pos _ _ _ h
      have := small p
      omega
  obtain ⟨T, m, on, high, law⟩ := track p0 pass
  refine ⟨T, m, n + 1, by omega, on, fun p q ne => ?_⟩
  rw [law _ _ _ ne, high, spec, show (sz p : Int) + (n + 1) - (n + 1) = sz p by omega]
  constructor
  · intro h
    exact Or.inr ⟨p, Or.inl rfl, Or.inr h, Int.le_refl _⟩
  · intro h
    rcases h with h | ⟨s, a, b, c⟩
    · have := small p; omega
    · have := inside a (Or.inl rfl : Within Z p p) (by omega) q b
      exact this.resolve_left fun e => ne e.symm

/-- **Exactly the nested puzzles.** A hand of limited work that carries the part over the landscape
plays exactly the nested puzzles, and one slider on a track with humps plays all of them. -/
theorem carried_iff [Listed P] (p0 : P) (Z : Puzzle P) :
    ((∃ (S : Springs Int P) (F : Int),
        ∀ p q, p ≠ q → (Z.move p q ↔ S.Carry (S.height (S.well p) + F) p q)) ↔ Nested Z) ∧
    ((∃ (T : Springs Int P) (m : Nat) (F : Int), OnTrack T m ∧
        ∀ p q, p ≠ q → (Z.move p q ↔ T.Carry (T.height (T.well p) + F) p q)) ↔ Nested Z) := by
  refine ⟨⟨fun ⟨S, F, h⟩ => carried_nested S _ Z h, fun h => ?_⟩,
    ⟨fun ⟨S, _, F, _, h⟩ => carried_nested S _ Z h, fun h => ?_⟩⟩
  · obtain ⟨T, m, F, _, _, h⟩ := nested_track p0 Z h
    exact ⟨T, F, h⟩
  · obtain ⟨T, m, F, _, on, h⟩ := nested_track p0 Z h
    exact ⟨T, m, F, on, h⟩

/-! ### One hump for every pair of wells -/

/-- **Well depths and humps can be chosen freely.** For every pair of wells there is a channel with
one hump of any height above the two wells. -/
theorem humps [Heights H] (E : W → H) (B : W → W → H) (symm : ∀ a b, B a b = B b a)
    (deep : ∀ a b, a ≠ b → ¬ B a b ≤ E a) :
    ∃ S : Springs H W, (∀ w, S.height (S.well w) = E w) ∧
      ∀ top v w, v ≠ w → (S.Snap top v w ↔ B v w ≤ top) := by
  let Hump := {x : W × W // x.1 ≠ x.2}
  let Of : Hump → W → Prop := fun x w => w = x.1.1 ∨ w = x.1.2
  have deep' : ∀ (x : Hump) w, Of x w → ¬ B x.1.1 x.1.2 ≤ E w := by
    intro ⟨(a, b), ne⟩ w h
    rcases h with h | h
    · subst h; exact deep _ _ ne
    · subst h
      show ¬ B a _ ≤ E _
      rw [symm]; exact deep _ _ (Ne.symm ne)
  let S : Springs H W :=
    { Place := W ⊕ Hump
      near := fun x y => match x, y with
        | .inl w, .inr x => Of x w
        | .inr x, .inl w => Of x w
        | _, _ => False
      symm := by
        intro x y h
        cases x <;> cases y <;> exact h
      height := fun x => match x with
        | .inl w => E w
        | .inr x => B x.1.1 x.1.2
      well := .inl
      apart := fun e => Sum.inl.inj e
      low := by
        intro w x n
        cases x with
        | inl _ => exact n.elim
        | inr x => exact deep' x w n
      slides := by
        intro x h
        cases x with
        | inl w => exact absurd rfl (h w)
        | inr x => exact ⟨.inl x.1.1, Or.inl rfl, deep' x _ (Or.inl rfl)⟩ }
  have through : ∀ top v (z : S.Place), Thread S.near S.height S.Open top (S.well v) z →
      match z with
      | .inl w => ∃ x : Hump, Of x v ∧ Of x w ∧ B x.1.1 x.1.2 ≤ top
      | .inr x => Of x v := by
    intro top v z t
    induction t with
    | @one z n =>
      cases z with
      | inl w => exact n.elim
      | inr x => exact n
    | @more y z t f l n ih =>
      cases y with
      | inl w => exact absurd rfl (f w)
      | inr x =>
        cases z with
        | inl w => exact ⟨x, ih, n, l⟩
        | inr _ => exact n.elim
  refine ⟨S, fun _ => rfl, fun top v w ne => ⟨fun ⟨_, _, t⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨x, hv, hw, l⟩ := through top v (.inl w) t
    have hv : v = x.1.1 ∨ v = x.1.2 := hv
    have hw : w = x.1.1 ∨ w = x.1.2 := hw
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact absurd (hv.trans hw.symm) ne
    · rw [hv, hw]; exact l
    · rw [hv, hw, symm]; exact l
    · exact absurd (hv.trans hw.symm) ne
  · let x : Hump := ⟨(v, w), ne⟩
    have up : ∀ u, Of x u → E u ≤ top := fun u hu =>
      Heights.trans ((Heights.total _ _).resolve_right (deep' x u hu)) h
    exact ⟨up v (Or.inl rfl), up w (Or.inr rfl),
      .more (y := .inr x) (.one (Or.inl rfl)) (by intro _ e; cases e) h (Or.inr rfl)⟩

/-- Depths that fall along every one-way step are enough. -/
theorem humps_play (r : W → W → Prop) (E : W → Int) (m : Int) (low : ∀ w, 0 ≤ E w)
    (high : ∀ w, E w ≤ m) (fall : ∀ v w, r v w → ¬ r w v → E w < E v) :
    ∃ (S : Springs Int W) (F : Int), 0 < F ∧
      ∀ v w, v ≠ w → (S.Snap (S.height (S.well v) + F) v w ↔ r v w) := by
  have dec : ∀ v w, Decidable (r v w) := fun _ _ => Classical.propDecidable _
  let B : W → W → Int := fun a b =>
    if r a b then (if r b a then m + 1 else m + 1 + E a)
    else (if r b a then m + 1 + E b else 2 * m + 2)
  have symm : ∀ a b, B a b = B b a := by
    intro a b
    show (if r a b then _ else _) = (if r b a then _ else _)
    by_cases h : r a b <;> by_cases k : r b a <;> simp [h, k]
  have deep : ∀ a b, a ≠ b → ¬ B a b ≤ E a := by
    intro a b _
    show ¬ (if r a b then _ else _) ≤ E a
    have := low a; have := low b; have := high a; have := high b
    by_cases h : r a b <;> by_cases k : r b a <;> simp only [h, k, if_true, if_false] <;> omega
  obtain ⟨S, base, law⟩ := humps E B symm deep
  have m0 : W → 0 ≤ m := fun w => Int.le_trans (low w) (high w)
  by_cases some : Nonempty W
  · obtain ⟨w0⟩ := some
    have := m0 w0
    refine ⟨S, m + 1, by omega, fun v w ne => ?_⟩
    rw [law _ _ _ ne, base]
    show (if r v w then _ else _) ≤ E v + (m + 1) ↔ _
    have := low v; have := low w; have := high v; have := high w
    by_cases h : r v w <;> by_cases k : r w v <;>
      simp only [h, k, if_true, if_false, iff_true, iff_false]
    · omega
    · omega
    · have := fall w v k h; omega
    · omega
  · exact ⟨S, 1, by decide, fun v => absurd ⟨v⟩ some⟩

/-- Where no circle exists, every step can lead down. The depth counts what can be reached. -/
theorem falling [Listed W] (r : W → W → Prop) (calm : ∀ w, ¬ Trail r w w) :
    ∃ (E : W → Int) (m : Int), (∀ w, 0 ≤ E w) ∧ (∀ w, E w ≤ m) ∧ ∀ v w, r v w → E w < E v := by
  have dec : ∀ v w, Decidable (Trail r v w) := fun _ _ => Classical.propDecidable _
  refine ⟨fun v => ((Listed.all : List W).countP fun w => decide (Trail r v w) : Nat),
    ((Listed.all : List W).length : Nat), fun _ => Int.ofNat_nonneg _,
    fun _ => Int.ofNat_le.2 (List.countP_le_length _), fun v w h => Int.ofNat_lt.2 ?_⟩
  exact count_lt _ (fun a _ t => decide_eq_true ((Trail.one h).join (of_decide_eq_true t)))
    ⟨w, Listed.complete w, decide_eq_true (.one h), decide_eq_false (calm w)⟩

/-- **Exactly the calm puzzles.** When every push ends in the next well, a hand of limited work
plays exactly the finite puzzles in which one-way moves alone never lead around a circle. -/
theorem snapped_iff [Listed P] (Z : Puzzle P) :
    (∃ (S : Springs Int P) (F : Int),
      ∀ p q, p ≠ q → (Z.move p q ↔ S.Snap (S.height (S.well p) + F) p q)) ↔ Calm Z := by
  refine ⟨fun ⟨S, F, h⟩ => snapped_calm S _ Z h, fun calm => ?_⟩
  obtain ⟨E, m, low, high, fall⟩ := falling (OneWay Z) calm
  obtain ⟨S, F, _, h⟩ := humps_play Z.move E m low high fun v w a b => fall v w ⟨a, b⟩
  exact ⟨S, F, fun p q ne => (h p q ne).symm⟩

/-! ### How many resting places a puzzle needs -/

/-- The mechanism of a landscape. The part rests in a well, a push brings it to the next well, and
the player sees the position that is written on the well. -/
def snapper (S : Springs Int W) (F : Int) (look : W → P) : Mech P :=
  ⟨W, fun v w => v ≠ w ∧ S.Snap (S.height (S.well v) + F) v w, look⟩

/-- The same when one push may carry the part over several wells. -/
def carrier (S : Springs Int W) (F : Int) (look : W → P) : Mech P :=
  ⟨W, fun v w => v ≠ w ∧ S.Carry (S.height (S.well v) + F) v w, look⟩

theorem is_move {M : Mech P} {Z : Puzzle P} (h : M.Is Z) {s t : M.State} (p : M.Play s 1 t) :
    Z.move (M.look s) (M.look t) := by
  have r := (h.same s 1 (M.look t)).1 ⟨t, p, rfl⟩
  cases r with
  | move r m => cases r; exact m

theorem move_is {M : Mech P} {Z : Puzzle P} (h : M.Is Z) {s : M.State} {q : P}
    (m : Z.move (M.look s) q) : ∃ t, M.Play s 1 t ∧ M.look t = q :=
  (h.same s 1 q).2 (.move .stay m)

/-- A play with one change has a last state before the change and a first state after it. -/
theorem play_split {M : Mech P} {a c : M.State} {k : Nat} (p : M.Play a k c) : k = 1 →
    ∃ b b', M.Play a 0 b ∧ M.step b b' ∧ M.look b' ≠ M.look b ∧ M.Play b' 0 c := by
  induction p with
  | stay => intro e; exact absurd e (by decide)
  | still _ s e ih =>
    intro k
    obtain ⟨b, b', x, y, z, w⟩ := ih k
    exact ⟨b, b', x, y, z, .still w s e⟩
  | @turn k b c p s e _ =>
    intro h
    have : k = 0 := by omega
    subst this
    exact ⟨b, c, p, s, e, .stay⟩

theorem step_move {M : Mech P} {Z : Puzzle P} (h : M.Is Z) {s t : M.State} (st : M.step s t)
    (ne : M.look t ≠ M.look s) : Z.move (M.look s) (M.look t) :=
  is_move h (.turn .stay st ne)

/-- **Shelves don't help a hand that carries.** The same position may now be shown by many wells.
Still, when a move from `p` to `q` has no move back, everything one move from `q` is one move from
`p`. -/
theorem carried_shelves (S : Springs Int W) (F : Int) (look : W → P) (Z : Puzzle P)
    (is : (carrier S F look).Is Z) {p q r : P} (one : OneWay Z p q) (m : Z.move q r) :
    Z.move p r := by
  obtain ⟨s, hs⟩ := is.shows p
  obtain ⟨t, pt, ht⟩ := move_is is (s := s) (q := q) (by rw [hs]; exact one.1)
  obtain ⟨b, t0, pb, st, _, pt0⟩ := play_split pt rfl
  have hb : look b = p := (pb.same rfl).trans hs
  have ht0 : look t0 = q := (pt0.same rfl).symm.trans ht
  -- states that show `q` are not stronger than `b`
  have weak : ∀ x, look x = q → S.Carry (S.height (S.well b) + F) b x →
      S.height (S.well x) ≤ S.height (S.well b) := by
    intro x hx c
    apply Classical.byContradiction
    intro no
    have ne : look b ≠ look x := by
      intro e; rw [hb, hx] at e; rw [e] at one; exact Z.changes _ one.1
    have := step_move is (s := x) (t := b) ⟨fun e => ne (by rw [e]),
      (c.mono (by show _ + F ≤ _ + F; omega)).back⟩ ne
    have this : Z.move (look x) (look b) := this
    rw [hx, hb] at this
    exact one.2 this
  have reach : ∀ {k x}, (carrier S F look).Play t0 k x → k = 0 →
      look x = q ∧ S.Carry (S.height (S.well b) + F) b x := by
    intro k x pl
    induction pl with
    | stay => exact fun _ => ⟨ht0, st.2⟩
    | @still k x y _ s e ih =>
      intro z
      obtain ⟨hx, c⟩ := ih z
      have w := weak x hx c
      exact ⟨e.trans hx, c.join (s.2.mono (by show _ + F ≤ _ + F; omega))⟩
    | turn => exact fun z => absurd z (Nat.succ_ne_zero _)
  obtain ⟨u, pu, hu⟩ := move_is is (s := t0) (q := r) (by
    show Z.move (look t0) r; rw [ht0]; exact m)
  obtain ⟨x, y, px, sy, _, py⟩ := play_split pu rfl
  obtain ⟨hx, c⟩ := reach px rfl
  have w := weak x hx c
  have hy : look y = r := (py.same rfl).symm.trans hu
  have cy := c.join (sy.2.mono (by show _ + F ≤ S.height (S.well b) + F; omega))
  have rp : r ≠ p := fun e => one.2 (e ▸ m)
  have ne : look y ≠ look b := by rw [hy, hb]; exact rp
  have := step_move is (s := b) (t := y) ⟨fun e => ne (by rw [e]), cy⟩ ne
  have this : Z.move (look b) (look y) := this
  rwa [hb, hy] at this

/-- All numbers below `n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_length : ∀ n, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

theorem fins_all : ∀ n (i : Fin n), i ∈ fins n
  | n + 1, ⟨0, _⟩ => List.mem_cons_self _ _
  | n + 1, ⟨i + 1, h⟩ => List.mem_cons_of_mem _
      (List.mem_map.2 ⟨⟨i, by omega⟩, fins_all n _, rfl⟩)

theorem fins_nodup : ∀ n, (fins n).Nodup
  | 0 => .nil
  | n + 1 => by
    refine .cons ?_ ?_
    · intro a h e
      obtain ⟨b, _, hb⟩ := List.mem_map.1 h
      rw [← hb] at e
      exact absurd (congrArg Fin.val e) (by simp)
    · refine List.pairwise_map.2 ((fins_nodup n).imp ?_)
      intro a b ne e
      exact ne (Fin.ext (by have := congrArg Fin.val e; simpa using this))

theorem nodup_length {α : Type} : ∀ (l m : List α), l.Nodup → (∀ a, a ∈ l → a ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, nd, sub => by
    obtain ⟨s, t, e⟩ := List.append_of_mem (sub a (List.mem_cons_self _ _))
    cases nd with
    | cons h nd =>
      have := nodup_length l (s ++ t) nd (by
        intro b hb
        have := sub b (List.mem_cons_of_mem _ hb)
        rw [e] at this
        rcases List.mem_append.1 this with x | x
        · exact List.mem_append_left _ x
        · rcases List.mem_cons.1 x with x | x
          · exact absurd x.symm (h b hb)
          · exact List.mem_append_right _ x)
      rw [e]
      simp only [List.length_append, List.length_cons] at this ⊢
      omega

/-- The positions of `l` meet every circle of one-way moves. -/
def Meets (l : List P) (Z : Puzzle P) : Prop :=
  ∀ p, ¬ Trail (fun p q => OneWay Z p q ∧ ¬ p ∈ l ∧ ¬ q ∈ l) p p

/-- Few wells give few positions that meet every circle. -/
theorem meets_of_wells {n k : Nat} [Listed W] (Z : Puzzle (Fin n)) (S : Springs Int W) (F : Int)
    (look : W → Fin n) (few : size W ≤ n + k) (is : (snapper S F look).Is Z) :
    ∃ l : List (Fin n), l.length ≤ k ∧ Meets l Z := by
  have sh : ∀ p, ∃ w, look w = p := is.shows
  let one : Fin n → W := fun p => (sh p).choose
  have hone : ∀ p, look (one p) = p := fun p => (sh p).choose_spec
  have dec : ∀ p, Decidable (∃ w, look w = p ∧ w ≠ one p) := fun _ => Classical.propDecidable _
  let two : Fin n → W := fun p => if h : ∃ w, look w = p ∧ w ≠ one p then h.choose else one p
  let l := (fins n).filter fun p => decide (∃ w, look w = p ∧ w ≠ one p)
  have mem : ∀ p, p ∈ l ↔ ∃ w, look w = p ∧ w ≠ one p := by
    intro p; simp [l, List.mem_filter, fins_all]
  have htwo : ∀ p, p ∈ l → look (two p) = p ∧ two p ≠ one p := by
    intro p h
    have h := (mem p).1 h
    show look (if h : _ then _ else _) = p ∧ (if h : _ then _ else _) ≠ one p
    rw [dif_pos h]; exact h.choose_spec
  have alone : ∀ p, ¬ p ∈ l → ∀ w, look w = p → w = one p := fun p h w e =>
    Classical.byContradiction fun ne => h ((mem p).2 ⟨w, e, ne⟩)
  refine ⟨l, ?_, ?_⟩
  · have nd : ((fins n).map one ++ l.map two).Nodup := by
      refine List.pairwise_append.2 ⟨List.pairwise_map.2 ((fins_nodup n).imp ?_),
        List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ ((fins_nodup n).filter _)), ?_⟩
      · intro a b ne e; exact ne (by rw [← hone a, e, hone b])
      · intro a b ha hb ne e; exact ne (by rw [← (htwo a ha).1, e, (htwo b hb).1])
      · intro a ha b hb e
        obtain ⟨p, _, hp⟩ := List.mem_map.1 ha
        obtain ⟨q, hq, hq'⟩ := List.mem_map.1 hb
        have pq : p = q := by rw [← hone p, hp, e, ← hq', (htwo q hq).1]
        exact (htwo q hq).2 (by rw [hq', ← e, ← hp, pq])
    have := nodup_length _ (Listed.all : List W) nd fun _ _ => Listed.complete _
    rw [List.length_append, List.length_map, List.length_map, fins_length] at this
    have few : (Listed.all : List W).length ≤ n + k := few
    omega
  · intro p t
    refine trail_drop (top := fun p => S.height (S.well (one p)) + F) ?_ t (Int.le_refl _)
    intro p q ⟨⟨a, b⟩, hp, hq⟩
    obtain ⟨c, pl, hc⟩ := move_is is (s := one p) (q := q) (by
      show Z.move (look (one p)) q; rw [hone]; exact a)
    obtain ⟨x, y, px, st, _, py⟩ := play_split pl rfl
    have ex : x = one p := alone p hp x ((px.same rfl).trans (hone p))
    have ey : y = one q := alone q hq y ((py.same rfl).symm.trans hc)
    rw [ex, ey] at st
    refine oneway_drop (top := fun w => S.height (S.well w) + F) st.2 fun back => b ?_
    have pq : p ≠ q := fun e => Z.changes p (by rw [← e] at a; exact a)
    have := step_move is (s := one q) (t := one p) ⟨fun e => st.1 e.symm, back⟩
      (by show look _ ≠ look _; rw [hone, hone]; exact pq)
    have this : Z.move (look (one q)) (look (one p)) := this
    rwa [hone, hone] at this

instance sumListed {A B : Type} [Listed A] [Listed B] : Listed (A ⊕ B) where
  all := (Listed.all : List A).map .inl ++ (Listed.all : List B).map .inr
  complete := by
    intro x
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.2 ⟨a, Listed.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.2 ⟨b, Listed.complete b, rfl⟩)

instance finListed (n : Nat) : Listed (Fin n) := ⟨fins n, fins_all n⟩

/-- One high shelf for every position that meets the circles is enough. -/
theorem wells_of_meets {n : Nat} (Z : Puzzle (Fin n)) (l : List (Fin n)) (meets : Meets l Z) :
    ∃ (S : Springs Int (Fin n ⊕ Fin l.length)) (F : Int) (look : Fin n ⊕ Fin l.length → Fin n),
      (snapper S F look).Is Z := by
  let W := Fin n ⊕ Fin l.length
  let look : W → Fin n := fun w => match w with
    | .inl p => p
    | .inr j => l[j.val]
  let Src : W → Prop := fun w => match w with
    | .inl p => ¬ p ∈ l
    | .inr _ => True
  let Low : W → Prop := fun w => ∃ p, w = .inl p
  let r : W → W → Prop := fun v w => look v = look w ∨ (Z.move (look v) (look w) ∧ Src v ∧ Low w)
  let o : W → W → Prop := fun v w => r v w ∧ ¬ r w v
  have ostep : ∀ v w, o v w → Z.move (look v) (look w) ∧ Src v ∧ Low w := fun v w ⟨a, b⟩ =>
    a.resolve_left fun e => b (Or.inl e.symm)
  have ends : ∀ v w, Trail o v w → Src v ∧ Low w := by
    intro v w t
    induction t with
    | one h => exact (ostep _ _ h).2
    | more _ h ih => exact ⟨ih.1, (ostep _ _ h).2.2⟩
  have down : ∀ v w, Trail o v w → ∀ p q, v = .inl p → w = .inl q → ¬ q ∈ l →
      Trail (fun p q => OneWay Z p q ∧ ¬ p ∈ l ∧ ¬ q ∈ l) p q := by
    have single : ∀ (p q : Fin n) (v w : W), v = .inl p → w = .inl q → o v w → ¬ q ∈ l →
        OneWay Z p q ∧ ¬ p ∈ l ∧ ¬ q ∈ l := by
      intro p q v w ev ew h hq
      have s := ostep v w h
      subst ev ew
      exact ⟨⟨s.1, fun b => h.2 (Or.inr ⟨b, hq, p, rfl⟩)⟩, s.2.1, hq⟩
    intro v w t
    induction t with
    | one h =>
      intro p q e e' hq
      exact .one (single p q _ _ e e' h hq)
    | @more y w t h ih =>
      intro p q e e' hq
      obtain ⟨y', ey⟩ := (ends _ _ t).2
      have s := single y' q _ _ ey e' h hq
      exact .more (ih p y' e ey s.2.1) s
  have calm : ∀ w, ¬ Trail o w w := by
    intro w t
    obtain ⟨a, p, e⟩ := ends w w t
    rw [e] at a
    exact meets p (down w w t p p e e a)
  obtain ⟨E, m, low, high, fall⟩ := falling o calm
  obtain ⟨S, F, _, law⟩ := humps_play r E m low high fun v w a b => fall v w ⟨a, b⟩
  have go : ∀ v w, v ≠ w → r v w → (snapper S F look).step v w := fun v w ne h =>
    ⟨ne, (law v w ne).2 h⟩
  refine ⟨S, F, look, fun p => ⟨.inl p, rfl⟩, fun s k q => ⟨?_, ?_⟩⟩
  · intro ⟨t, p, e⟩
    rw [← e]
    clear e
    induction p with
    | stay => exact .stay
    | @still k b c _ _ e ih => rw [e]; exact ih
    | @turn k b c _ h e ih =>
      refine .move ih ?_
      rcases (law b c h.1).1 h.2 with x | x
      · exact absurd x.symm e
      · exact x.1
  · intro route
    induction route with
    | stay => exact ⟨s, .stay, rfl⟩
    | @move k q u _ mv ih =>
      obtain ⟨t, p, e⟩ := ih
      have e : look t = q := e
      obtain ⟨t', src, e'⟩ : ∃ t', Src t' ∧ look t' = q := by
        by_cases h : q ∈ l
        · obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
          exact ⟨.inr ⟨j, hj⟩, trivial, e⟩
        · exact ⟨.inl q, h, rfl⟩
      have p' : (snapper S F look).Play s k t' := by
        by_cases same : t = t'
        · rw [← same]; exact p
        · exact .still p (go t t' same (Or.inl (e.trans e'.symm))) (e'.trans e.symm)
      have ne : look (.inl u) ≠ look t' := by
        intro x
        have x : u = look t' := x
        rw [e'] at x
        rw [x] at mv
        exact Z.changes _ mv
      refine ⟨.inl u, .turn p' (go t' (.inl u) (fun x => ne (by rw [x])) (Or.inr ⟨?_, src, u, rfl⟩))
        ne, rfl⟩
      show Z.move (look t') u
      rw [e']; exact mv

/-- **The exact number of resting places.** One landscape and a hand of limited work play a puzzle
with `n` positions with at most `n + k` wells exactly when some `k` positions meet every circle of
one-way moves. -/
theorem wells_iff {n k : Nat} (Z : Puzzle (Fin n)) :
    (∃ (W : Type) (_ : Listed W) (S : Springs Int W) (F : Int) (look : W → Fin n),
      size W ≤ n + k ∧ (snapper S F look).Is Z) ↔
    ∃ l : List (Fin n), l.length ≤ k ∧ Meets l Z := by
  constructor
  · intro ⟨W, _, S, F, look, few, is⟩
    exact meets_of_wells Z S F look few is
  · intro ⟨l, short, meets⟩
    obtain ⟨S, F, look, is⟩ := wells_of_meets Z l meets
    refine ⟨_, inferInstance, S, F, look, ?_, is⟩
    show ((fins n).map Sum.inl ++ (fins l.length).map Sum.inr :
      List (Fin n ⊕ Fin l.length)).length ≤ _
    rw [List.length_append, List.length_map, List.length_map, fins_length, fins_length]
    omega

/-- **One landscape plays every finite puzzle**, also with one-way moves, when a position may have
two resting places. There are at most `2 n` wells and there is no latch. -/
theorem every_puzzle {n : Nat} (Z : Puzzle (Fin n)) :
    ∃ (W : Type) (_ : Listed W) (S : Springs Int W) (F : Int) (look : W → Fin n),
      size W ≤ n + n ∧ (snapper S F look).Is Z := by
  refine (wells_iff Z).2 ⟨fins n, Nat.le_of_eq (fins_length n), fun p t => ?_⟩
  have : ∀ q, ¬ Trail (fun p q => OneWay Z p q ∧ ¬ p ∈ fins n ∧ ¬ q ∈ fins n) p q := by
    intro q t
    cases t with
    | one h => exact h.2.1 (fins_all _ _)
    | more _ h => exact h.2.1 (fins_all _ _)
  exact this p t

/-! ### The least push between any two wells -/

/-- The first step out of a well already needs work. -/
theorem needs_work {S : Springs Int P} {p q : P} :
    ¬ S.Carry (S.height (S.well p)) p q := by
  intro ⟨_, l, t⟩
  have : ∀ z, Thread S.near S.height (fun _ => True) (S.height (S.well p)) (S.well p) z →
      ¬ S.height z ≤ S.height (S.well p) := by
    intro z t
    induction t with
    | one n => exact S.low p _ n
    | more _ _ l _ ih => exact fun _ => ih l
  exact this _ t l

/-- **Which tables of pushes are possible.** `t p q` is the least work that brings the part from
`p` to the next well `q`. A table belongs to a landscape exactly when all entries are positive and
the three pushes around every triangle cost the same in both directions. So as the hand gets
stronger, a pair of wells is first closed, then one-way downhill, then open both ways. -/
theorem pushes_iff (p0 : P) (t : P → P → Int) :
    (∃ S : Springs Int P, ∀ p q, p ≠ q → ∀ F,
      (S.Snap (S.height (S.well p) + F) p q ↔ t p q ≤ F)) ↔
    (∀ p q, p ≠ q → 0 < t p q) ∧
      ∀ p q r, p ≠ q → q ≠ r → p ≠ r → t p q + t q r + t r p = t q p + t r q + t p r := by
  constructor
  · intro ⟨S, h⟩
    have same : ∀ p q, p ≠ q →
        t p q + S.height (S.well p) = t q p + S.height (S.well q) := by
      have le : ∀ p q, p ≠ q → t q p + S.height (S.well q) ≤ t p q + S.height (S.well p) := by
        intro p q ne
        have a := ((h p q ne (t p q)).2 (Int.le_refl _)).back
        have b := (h q p (Ne.symm ne) (S.height (S.well p) + t p q - S.height (S.well q))).1 (by
          rw [show S.height (S.well q) + (S.height (S.well p) + t p q - S.height (S.well q))
            = S.height (S.well p) + t p q by omega]
          exact a)
        omega
      intro p q ne
      have := le p q ne
      have := le q p (Ne.symm ne)
      omega
    refine ⟨fun p q ne => ?_, fun p q r a b c => ?_⟩
    · apply Classical.byContradiction
      intro no
      have := (h p q ne 0).2 (by omega)
      rw [Int.add_zero] at this
      exact needs_work this.carry
    · have := same p q a
      have := same q r b
      have := same p r c
      omega
  · intro ⟨pos, tri⟩
    have dec : DecidableEq P := fun _ _ => Classical.propDecidable _
    let E : P → Int := fun p => if p = p0 then 0 else t p0 p - t p p0
    have root : E p0 = 0 := if_pos rfl
    have other : ∀ p, p ≠ p0 → E p = t p0 p - t p p0 := fun p h => if_neg h
    have same : ∀ p q, p ≠ q → t p q + E p = t q p + E q := by
      intro p q ne
      by_cases a : p = p0
      · rw [a] at ne ⊢
        rw [root, other q (Ne.symm ne)]; omega
      · by_cases b : q = p0
        · rw [b] at ne ⊢
          rw [root, other p a]; omega
        · rw [other p a, other q b]
          have := tri p0 p q (Ne.symm a) ne (Ne.symm b)
          omega
    let B : P → P → Int := fun p q => if p = q then 0 else t p q + E p
    have hB : ∀ p q, p ≠ q → B p q = t p q + E p := fun p q h => if_neg h
    obtain ⟨S, base, law⟩ := humps E B (by
      intro a b
      by_cases e : a = b
      · rw [e]
      · rw [hB a b e, hB b a (Ne.symm e)]; exact same a b e) (by
      intro a b ne
      rw [hB a b ne]
      have := pos a b ne
      omega)
    refine ⟨S, fun p q ne F => ?_⟩
    rw [law _ _ _ ne, base, hB p q ne]
    constructor <;> intro h <;> omega

/-! ### A limited force in place of limited work -/

/-- A walk on which no single step climbs more than `F`. The whole climb has no limit. -/
inductive Climb {Place : Type} (near : Place → Place → Prop) (height : Place → Int)
    (free : Place → Prop) (F : Int) (x : Place) : Place → Prop
  | one {z} : near x z → height z ≤ height x + F → Climb near height free F x z
  | more {y z} : Climb near height free F x y → free y → near y z → height z ≤ height y + F →
      Climb near height free F x z

/-- A hand of limited force pushes the part from one well to the next one. -/
def Springs.Press (S : Springs Int W) (F : Int) (v w : W) : Prop :=
  Climb S.near S.height S.Open F (S.well v) (S.well w)

/-- The same when the push may go on through other wells. -/
def Springs.PressOn (S : Springs Int W) (F : Int) (v w : W) : Prop :=
  Climb S.near S.height (fun _ => True) F (S.well v) (S.well w)

/-- **Ramps of two kinds.** Between two wells stand two ramps back to back. A ramp is gentle if the
move is wanted and steep if it is not. -/
theorem ramps (Z : Puzzle P) : ∃ S : Springs Int P,
    (∀ p q, p ≠ q → (Z.move p q ↔ S.Press 1 p q)) ∧
    ((∀ p q r, Z.move p q → Z.move q r → p ≠ r → Z.move p r) →
      ∀ p q, p ≠ q → (Z.move p q ↔ S.PressOn 1 p q)) := by
  have dec : ∀ p q, Decidable (Z.move p q) := fun _ _ => Classical.propDecidable _
  let Foot := {x : P × P // x.1 ≠ x.2}
  let top : Foot → Int := fun x => if Z.move x.1.1 x.1.2 then 1 else 2
  have yes : ∀ x : Foot, Z.move x.1.1 x.1.2 → top x = 1 := fun _ h => if_pos h
  have no : ∀ x : Foot, ¬ Z.move x.1.1 x.1.2 → top x = 2 := fun _ h => if_neg h
  have tops : ∀ x, 1 ≤ top x ∧ top x ≤ 2 := by
    intro x
    by_cases h : Z.move x.1.1 x.1.2
    · rw [yes x h]; decide
    · rw [no x h]; decide
  have gentle : ∀ x : Foot, top x ≤ 1 ↔ Z.move x.1.1 x.1.2 := by
    intro x
    by_cases h : Z.move x.1.1 x.1.2
    · rw [yes x h]; exact ⟨fun _ => h, fun _ => by decide⟩
    · rw [no x h]; exact ⟨fun h => absurd h (by decide), fun h' => absurd h' h⟩
  let Good : P → P ⊕ Foot → Prop := fun p z => match z with
    | .inl q => Within Z p q
    | .inr x => Within Z p x.1.1 ∧ Within Z p x.1.2
  let S : Springs Int P :=
    { Place := P ⊕ Foot
      near := fun x y => match x, y with
        | .inl p, .inr x => x.1.1 = p
        | .inr x, .inl p => x.1.1 = p
        | .inr x, .inr y => y.1.1 = x.1.2 ∧ y.1.2 = x.1.1
        | _, _ => False
      symm := by
        intro x y h
        cases x with
        | inl _ => cases y <;> exact h
        | inr _ =>
          cases y with
          | inl _ => exact h
          | inr _ => exact ⟨h.2.symm, h.1.symm⟩
      height := fun x => match x with
        | .inl _ => 0
        | .inr x => top x
      well := .inl
      apart := fun e => Sum.inl.inj e
      low := by
        intro w x n
        cases x with
        | inl _ => exact n.elim
        | inr x => show ¬ top x ≤ 0; have := tops x; omega
      slides := by
        intro x h
        cases x with
        | inl w => exact absurd rfl (h w)
        | inr x => exact ⟨.inl x.1.1, rfl, by show ¬ top x ≤ 0; have := tops x; omega⟩ }
  have fwd : ∀ p q : P, p ≠ q → Z.move p q → S.Press 1 p q := by
    intro p q ne m
    let x : Foot := ⟨(p, q), ne⟩
    let y : Foot := ⟨(q, p), Ne.symm ne⟩
    have tx := (gentle x).2 m
    have hx := tops x
    have hy := tops y
    have shut : ∀ z : Foot, S.Open (.inr z) := by intro _ _ e; cases e
    have n1 : S.near (.inl p) (.inr x) := rfl
    have n2 : S.near (.inr x) (.inr y) := ⟨rfl, rfl⟩
    have n3 : S.near (.inr y) (.inl q) := rfl
    have h1 : S.height (.inr x) ≤ S.height (.inl p) + 1 := by show top x ≤ 0 + 1; omega
    have h2 : S.height (.inr y) ≤ S.height (.inr x) + 1 := by show top y ≤ top x + 1; omega
    have h3 : S.height (.inl q) ≤ S.height (.inr y) + 1 := by show 0 ≤ top y + 1; omega
    exact .more (.more (.one n1 h1) (shut x) n2 h2) (shut y) n3 h3
  have inv : ∀ (free : S.Place → Prop) (p : P),
      (∀ a b : P, free (S.well a) → Within Z p a → Z.move a b → Within Z p b) →
      ∀ z, Climb S.near S.height free 1 (S.well p) z → Good p z := by
    intro free p pass z c
    induction c with
    | @one z n h =>
      cases z with
      | inl _ => exact n.elim
      | inr x =>
        have n : x.1.1 = p := n
        have h : top x ≤ 0 + 1 := h
        have m := (gentle x).1 (by omega)
        rw [n] at m
        exact ⟨Or.inl n, Or.inr m⟩
    | @more y z _ f n h ih =>
      cases y with
      | inl a =>
        cases z with
        | inl _ => exact n.elim
        | inr x =>
          have n : x.1.1 = a := n
          have h : top x ≤ 0 + 1 := h
          have m := (gentle x).1 (by omega)
          rw [n] at m
          have ih : Within Z p a := ih
          exact ⟨by rw [n]; exact ih, pass a _ f ih m⟩
      | inr x =>
        cases z with
        | inl q =>
          have n : x.1.1 = q := n
          show Within Z p q
          rw [← n]; exact ih.1
        | inr y =>
          have n : y.1.1 = x.1.2 ∧ y.1.2 = x.1.1 := n
          show Within Z p y.1.1 ∧ Within Z p y.1.2
          rw [n.1, n.2]; exact ⟨ih.2, ih.1⟩
  refine ⟨S, fun p q ne => ⟨fwd p q ne, fun c => ?_⟩, fun tr p q ne => ⟨fun m => ?_, fun c => ?_⟩⟩
  · exact (inv S.Open p (fun a _ f => absurd rfl (f a)) _ c).resolve_left fun e => ne e.symm
  · have : ∀ z, Climb S.near S.height S.Open 1 (S.well p) z →
        Climb S.near S.height (fun _ => True) 1 (S.well p) z := by
      intro z c
      induction c with
      | one n h => exact .one n h
      | more _ _ n h ih => exact .more ih trivial n h
    exact this _ (fwd p q ne m)
  · have pass : ∀ a b, True → Within Z p a → Z.move a b → Within Z p b := by
      intro a b _ ha m
      by_cases e : b = p
      · exact Or.inl e
      · rcases ha with ha | ha
        · rw [ha] at m; exact Or.inr m
        · exact Or.inr (tr p a b ha m (Ne.symm e))
    exact (inv (fun _ => True) p pass _ c).resolve_left fun e => ne e.symm

/-- **A hand of limited force plays every puzzle**, with one well for each position, no shelf and
no latch. The puzzle may even be infinite. -/
theorem force_plays_all (Z : Puzzle P) : ∃ (S : Springs Int P) (F : Int),
    ∀ p q, p ≠ q → (Z.move p q ↔ S.Press F p q) :=
  let ⟨S, h, _⟩ := ramps Z
  ⟨S, 1, h⟩

/-- **If the push may go on through other wells**, a hand of limited force plays exactly the puzzles
in which two moves after each other can also be made as one. -/
theorem force_on_iff (Z : Puzzle P) :
    (∃ (S : Springs Int P) (F : Int), ∀ p q, p ≠ q → (Z.move p q ↔ S.PressOn F p q)) ↔
    ∀ p q r, Z.move p q → Z.move q r → p ≠ r → Z.move p r := by
  constructor
  · intro ⟨S, F, h⟩ p q r a b ne
    have pq : p ≠ q := fun e => Z.changes p (by rw [← e] at a; exact a)
    have qr : q ≠ r := fun e => Z.changes q (by rw [← e] at b; exact b)
    refine (h p r ne).2 ?_
    have x := (h p q pq).1 a
    have y := (h q r qr).1 b
    have : ∀ z, Climb S.near S.height (fun _ => True) F (S.well q) z →
        Climb S.near S.height (fun _ => True) F (S.well p) z := by
      intro z c
      induction c with
      | one n h => exact .more x trivial n h
      | more _ _ n h ih => exact .more ih trivial n h
    exact this _ y
  · intro tr
    obtain ⟨S, _, h⟩ := ramps Z
    exact ⟨S, 1, h tr⟩
end LimitedPush

#print axioms LimitedPush.carried_nested
#print axioms LimitedPush.carried_iff
#print axioms LimitedPush.one_track
#print axioms LimitedPush.one_track_int
#print axioms LimitedPush.snapped_iff
#print axioms LimitedPush.wells_iff
#print axioms LimitedPush.every_puzzle
#print axioms LimitedPush.carried_shelves
#print axioms LimitedPush.pushes_iff
#print axioms LimitedPush.force_plays_all
#print axioms LimitedPush.force_on_iff
