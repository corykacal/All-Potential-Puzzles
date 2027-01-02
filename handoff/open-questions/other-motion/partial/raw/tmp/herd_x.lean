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
Many balls that obey one command.

Prepend `Motion.lean`. Check the joined file with `lean`. Lean 4.12.0, no other library.

Tilt a block with many small mazes in it. There is one ball in each maze. All balls obey each tilt,
and no ball can be moved alone. The balls never meet. This file finds out what such a herd of balls
can play. A maze is given by its table, which says where each command takes the ball from each
place. A ball that rolls until something stops it does not move again when the same tilt is
repeated. Such a table is said to roll (`Rolls`).

What is proved for balls in different mazes:

* `two_places` and `two_places_short`. Every ball has two places and rolls. Then every list of
  commands can be cut down to as many commands as there are balls, and it still does the same from
  every arrangement. So no puzzle played by such a herd needs more moves than there are balls. This
  holds for any number of commands and for everything the player may see.
* `three_places`. Every ball gets a third place, a pit. Then every puzzle can be played. Each
  position gets its own word of zeros and ones, and there is one ball for each letter. So n balls
  are enough for 2^n positions. There is one more position, in which the game is lost.
* `long_play`. A row of n balls with two places and a pit, all of them rolling, plays the Chinese
  rings. The shortest solution has exactly 2^n - 1 moves.

What is proved for balls in copies of the same maze, with the places all in view:

* `together`. Two balls at the same place stay together for ever.
* `one_empty_place`. If the tables roll, then a list of commands that changes anything leaves some
  place empty. With the commands that take the balls from one place to another one and move nothing
  else, this is the only other condition. So the herd gets from x to y exactly when y = x, or when
  balls that are together in x are together in y and some place is empty in y.

How it works. A ball with two places that rolls is either left alone by a command or put at a fixed
place. Only the last command that puts it somewhere counts. A pit does what contact does in other
puzzles. A move that needs a 1 somewhere takes the ball that stands at 0 into the pit. In copies of
one maze the empty place is used like the hole in a sliding puzzle.

What was known. J. M. Howie (1966) showed that the maps of a finite collection to itself that are
not one-to-one are exactly what one gets from arcs, which take one thing to another one and leave
the rest. In 1978 he showed that n (n - 1) / 2 arcs are enough for n >= 3 and that no fewer are.
Both are reported in https://arxiv.org/abs/1704.00937, which was used here. `one_empty_place` is
this fact for any number of balls and any start. The Chinese rings and their 2^n - 1 moves are
classical. That a word can be asked to fit many small automata at once, and that this is hard, is
due to D. Kozen (1977).

What is not covered. The balls never block each other. No walls are built. `three_places` uses
commands that do not roll when two or more letters change at once. A block has few tilts, so many
commands have to be short lists of tilts, and this coding is not treated here.
-/

namespace SharedTilt
open Motion

variable {C I S P : Type}

/-! ### One command for all balls -/

/-- There is one ball for each member of `I`, and `act c i` says where the command `c` takes the
ball `i` from each place. The player sees `look`. All balls answer to each command. -/
def herd (act : C → I → S → S) (look : (I → S) → P) : Mech P where
  State := I → S
  step x y := ∃ c, y = fun i => act c i (x i)
  look := look

/-- The arrangement after a list of commands. -/
def run (act : C → I → S → S) : List C → (I → S) → I → S
  | [], x => x
  | c :: w, x => run act w fun i => act c i (x i)

/-- A command that is given twice in a row does the same as once. This holds for balls that roll
until something stops them. -/
def Rolls (act : C → I → S → S) : Prop := ∀ c i s, act c i (act c i s) = act c i s

theorem run_append (act : C → I → S → S) : ∀ (u v : List C) (x : I → S),
    run act (u ++ v) x = run act v (run act u x)
  | [], _, _ => rfl
  | _ :: u, v, _ => run_append act u v _

/-- A list of commands is a play with at most as many changes. -/
theorem run_play (act : C → I → S → S) (look : (I → S) → P) : ∀ (w : List C) (x : I → S),
    ∃ k, k ≤ w.length ∧ (herd act look).Play x k (run act w x)
  | [], _ => ⟨0, Nat.le_refl _, .stay⟩
  | c :: w, x => by
    obtain ⟨k, le, p⟩ := run_play act look w fun i => act c i (x i)
    have st : (herd act look).step x fun i => act c i (x i) := ⟨c, rfl⟩
    obtain ⟨j, q, a⟩ := Mech.Play.one st
    refine ⟨j + k, ?_, q.trans p⟩
    simp only [List.length_cons]
    rcases a with a | a <;> omega

/-- Every play is a list of commands. -/
theorem play_run {act : C → I → S → S} {look : (I → S) → P} {x y : I → S} {k : Nat}
    (p : (herd act look).Play x k y) : ∃ w, y = run act w x := by
  induction p with
  | stay => exact ⟨[], rfl⟩
  | still _ h _ ih =>
    obtain ⟨w, rfl⟩ := ih
    obtain ⟨c, e⟩ := h
    exact ⟨w ++ [c], by rw [run_append]; exact e⟩
  | turn _ h _ ih =>
    obtain ⟨w, rfl⟩ := ih
    obtain ⟨c, e⟩ := h
    exact ⟨w ++ [c], by rw [run_append]; exact e⟩

/-! ### Counting -/

open Classical in
/-- The number of members of a list with a property. -/
noncomputable def count {A : Type} (f : A → Prop) : List A → Nat
  | [] => 0
  | a :: l => (if f a then 1 else 0) + count f l

section count

variable {A : Type} {f g : A → Prop}

theorem count_mono (h : ∀ a, f a → g a) : ∀ l : List A, count f l ≤ count g l
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := count_mono h l
    unfold count
    by_cases c : f a
    · rw [if_pos c, if_pos (h a c)]; omega
    · rw [if_neg c]; omega

theorem count_length (f : A → Prop) : ∀ l : List A, count f l ≤ l.length
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := count_length f l
    unfold count
    simp only [List.length_cons]
    split <;> omega

theorem count_less (h : ∀ a, f a → g a) {b : A} (fb : ¬ f b) (gb : g b) :
    ∀ l : List A, b ∈ l → count f l < count g l
  | a :: l, m => by
    unfold count
    rcases List.mem_cons.1 m with e | m
    · subst e
      have := count_mono h l
      rw [if_neg fb, if_pos gb]; omega
    · have ih := count_less h fb gb l m
      by_cases c : f a
      · rw [if_pos c, if_pos (h a c)]; omega
      · rw [if_neg c]; omega

end count

/-! ### Two places for each ball -/

/-- The list of commands sends the ball `i` to one place, wherever it starts. -/
def Sets (act : C → I → S → S) (w : List C) (i : I) : Prop :=
  ∀ x y : I → S, run act w x i = run act w y i

/-- What happens to one ball does not depend on the others. -/
theorem run_one (act : C → I → S → S) {i : I} : ∀ (w : List C) {x y : I → S}, x i = y i →
    run act w x i = run act w y i
  | [], _, _, e => e
  | c :: w, _, _, e => run_one act w (by show act c i _ = act c i _; rw [e])

theorem stay_or_set {f : Bool → Bool} (idem : ∀ s, f (f s) = f s) :
    (∀ s, f s = s) ∨ ∀ s t, f s = f t := by
  have a := idem true
  have b := idem false
  cases c : f true <;> cases d : f false <;> simp only [c, d] at a b
  · exact .inr fun s t => by cases s <;> cases t <;> simp [c, d]
  · exact absurd b (by decide)
  · exact .inl fun s => by cases s <;> simp [c, d]
  · exact .inr fun s t => by cases s <;> cases t <;> simp [c, d]

theorem cut (act : C → I → Bool → Bool) (rolls : Rolls act) (all : List I)
    (full : ∀ i, i ∈ all) : ∀ w : List C, ∃ v : List C, v.Sublist w ∧
      v.length ≤ count (Sets act w) all ∧ ∀ x, run act v x = run act w x
  | [] => ⟨[], .slnil, Nat.zero_le _, fun _ => rfl⟩
  | c :: w => by
    obtain ⟨v, sub, le, same⟩ := cut act rolls all full w
    have more : ∀ i, Sets act w i → Sets act (c :: w) i := fun i h x y => h _ _
    by_cases new : ∃ i, ¬ Sets act w i ∧ ∀ s t, act c i s = act c i t
    · obtain ⟨i, no, set⟩ := new
      refine ⟨c :: v, sub.cons₂ c, ?_, fun x => same _⟩
      have := count_less more no (show Sets act (c :: w) i from
        fun x y => run_one act w (set (x i) (y i))) all (full i)
      simp only [List.length_cons]; omega
    · refine ⟨v, sub.cons c, Nat.le_trans le (count_mono more all), fun x => ?_⟩
      rw [same]
      funext i
      show run act w x i = run act w _ i
      by_cases h : Sets act w i
      · exact h _ _
      · refine run_one act w ?_
        rcases stay_or_set (rolls c i) with a | a
        · exact (a _).symm
        · exact absurd ⟨i, h, a⟩ new

/-- **Two places: no long plays.** There are any number of commands, and every ball has two places.
From every list of commands one can strike out all but as many as there are balls, and the rest does
the same from every arrangement. -/
theorem two_places [Listed I] (act : C → I → Bool → Bool) (rolls : Rolls act) (w : List C) :
    ∃ v : List C, v.Sublist w ∧ v.length ≤ size I ∧ ∀ x, run act v x = run act w x := by
  obtain ⟨v, a, b, c⟩ := cut act rolls Listed.all Listed.complete w
  exact ⟨v, a, Nat.le_trans b (count_length _ _), c⟩

/-- **Two places: only short puzzles.** Whatever the player sees, a puzzle that is played by balls
with two places has no solution that needs more moves than there are balls. -/
theorem two_places_short [Listed I] {act : C → I → Bool → Bool} (rolls : Rolls act)
    {look : (I → Bool) → P} {Z : Puzzle P} (is : (herd act look).Is Z) {p q : P} {k : Nat}
    (r : Z.Route p k q) : ∃ m, m ≤ size I ∧ Z.Route p m q := by
  obtain ⟨x, rfl⟩ := is.shows p
  obtain ⟨y, play, rfl⟩ := (is.same x k q).2 r
  obtain ⟨w, rfl⟩ := play_run play
  obtain ⟨v, _, le, same⟩ := two_places act rolls w
  obtain ⟨m, le', p⟩ := run_play act look v x
  rw [same] at p
  exact ⟨m, Nat.le_trans le' le, (is.same x m _).1 ⟨_, p, rfl⟩⟩

/-! ### A pit for each ball -/

/-- The puzzle with one more position, in which the game is lost. One can give up at any time, and
then there is no way back. -/
def orLost (Z : Puzzle P) : Puzzle (Option P) where
  move
    | some p, some q => Z.move p q
    | some _, none => True
    | none, _ => False
  changes
    | some p => Z.changes p
    | none => id

/-- Each ball has the places 0 and 1 and a pit, which is called `none`. `g c i s` says where the
command `c` takes the ball `i` from `s`. One more command drops all balls. -/
def pits (g : C → I → Bool → Option Bool) : Option C → I → Option Bool → Option Bool
  | none, _, _ => none
  | some _, _, none => none
  | some c, i, some s => g c i s

/-- The arrangement `x` stands for the position `p`. -/
def Code (e : P → I → Bool) (x : I → Option Bool) (p : P) : Prop := ∀ i, x i = some (e p i)

open Classical in
/-- The position that the balls show. If they show none, then the game is lost. -/
noncomputable def shown (e : P → I → Bool) (x : I → Option Bool) : Option P :=
  if h : ∃ p, Code e x p then some h.choose else none

section pit

variable {e : P → I → Bool}

theorem shown_code (inj : ∀ p q, (∀ i, e p i = e q i) → p = q) {x : I → Option Bool} {p : P}
    (h : Code e x p) : shown e x = some p := by
  have ex : ∃ p, Code e x p := ⟨p, h⟩
  unfold shown
  rw [dif_pos ex]
  exact congrArg some (inj _ _ fun i => Option.some.inj ((ex.choose_spec i).symm.trans (h i)))

theorem shown_lost {x : I → Option Bool} (h : ¬ ∃ p, Code e x p) : shown e x = none := by
  unfold shown
  rw [dif_neg h]

theorem code_of {x : I → Option Bool} {p : P} (h : shown e x = some p) : Code e x p := by
  unfold shown at h
  split at h
  · rename_i ex
    rw [← Option.some.inj h]
    exact ex.choose_spec
  · exact absurd h (by simp)

/-- The general form. Commands lead from positions to positions or into a pit, and nothing leads
back to a position. -/
theorem pits_is [Inhabited I] (inj : ∀ p q, (∀ i, e p i = e q i) → p = q)
    (g : C → I → Bool → Option Bool)
    (outside : ∀ c x q, (∀ i, g c i (x i) = some (e q i)) → ∃ p, x = e p)
    (Z : Puzzle P) (moves : ∀ p q, p ≠ q →
      (Z.move p q ↔ ∃ c, ∀ i, g c i (e p i) = some (e q i))) :
    (herd (pits g) (shown e)).Is (orLost Z) := by
  refine Mech.is_iff.2 ⟨fun x p => p = shown e x, Match.of_steps (fun r => r) ?_ ?_,
    fun x => ⟨_, rfl⟩, fun p => ?_⟩
  · rintro x _ y rfl ⟨c, ey⟩
    show ∃ k t', (orLost Z).mech.Play (shown e x) k t' ∧ t' = shown e y ∧
      (shown e y = shown e x → k = 0) ∧ (shown e y ≠ shown e x → k = 1)
    by_cases same : shown e y = shown e x
    · exact ⟨0, _, .stay, same.symm, fun _ => rfl, fun ne => absurd same ne⟩
    · refine ⟨1, _, .turn .stay ?_ same, rfl, fun e => absurd e same, fun _ => rfl⟩
      show (orLost Z).move (shown e x) (shown e y)
      cases hx : shown e x with
      | none =>
        exfalso
        cases hy : shown e y with
        | none => exact same (hy.trans hx.symm)
        | some q =>
          have cy := code_of hy
          cases c with
          | none =>
            have := cy default
            rw [ey] at this
            exact absurd this (by simp [pits])
          | some c =>
            have each : ∀ i, ∃ s, x i = some s ∧ g c i s = some (e q i) := by
              intro i
              have h := cy i
              rw [ey] at h
              cases hi : x i with
              | none => simp [hi, pits] at h
              | some s => exact ⟨s, rfl, by simpa [hi, pits] using h⟩
            obtain ⟨p, ep⟩ := outside c (fun i => (each i).choose) q
              fun i => (each i).choose_spec.2
            have : Code e x p := fun i => by
              rw [← congrFun ep i]
              exact (each i).choose_spec.1
            rw [shown_code inj this] at hx
            exact absurd hx (by simp)
      | some p =>
        cases hy : shown e y with
        | none => trivial
        | some q =>
          have cx := code_of hx
          have cy := code_of hy
          have ne : p ≠ q := fun h => same (by rw [hx, hy, h])
          refine (moves p q ne).2 ?_
          cases c with
          | none =>
            have := cy default
            rw [ey] at this
            exact absurd this (by simp [pits])
          | some c =>
            refine ⟨c, fun i => ?_⟩
            have h := cy i
            rw [ey] at h
            simpa [cx i, pits] using h
  · rintro x _ q rfl m
    have m : (orLost Z).move (shown e x) q := m
    have ne : q ≠ shown e x := fun h => (orLost Z).changes _ (h ▸ m)
    have finish : ∀ c, shown e (fun i => pits g c i (x i)) = q →
        ∃ k s', (herd (pits g) (shown e)).Play x k s' ∧ q = shown e s' ∧
          (q = shown e x → k = 0) ∧ (q ≠ shown e x → k = 1) := fun c h =>
      ⟨1, _, .turn .stay ⟨c, rfl⟩ (fun h' => ne (h.symm.trans h')), h.symm,
        fun h => absurd h ne, fun _ => rfl⟩
    cases hx : shown e x with
    | none => rw [hx] at m; exact absurd m id
    | some p =>
      rw [← hx]
      cases q with
      | none =>
        refine finish none (shown_lost fun ⟨p, h⟩ => ?_)
        exact absurd (h default) (by simp [pits])
      | some q =>
        rw [hx] at m ne
        have cx := code_of hx
        obtain ⟨c, hc⟩ := (moves p q fun h => ne (by rw [h])).1 m
        exact finish (some c) (shown_code inj fun i => by simp only [cx i, pits, hc i])
  · cases p with
    | none => exact ⟨fun _ => none, (shown_lost fun ⟨p, h⟩ => absurd (h default) (by simp)).symm⟩
    | some p => exact ⟨fun i => some (e p i), (shown_code inj fun _ => rfl).symm⟩

end pit

open Classical in
/-- The command for the pair `(p, q)`. If the puzzle has this move, then it takes the balls from the
code of `p` to the code of `q`, and a ball that is not where `p` wants it falls into its pit. If the
puzzle has no such move, then all balls fall. -/
noncomputable def order (Z : Puzzle P) (e : P → I → Bool) (c : P × P) (i : I) (s : Bool) :
    Option Bool :=
  if Z.move c.1 c.2 ∧ s = e c.1 i then some (e c.2 i) else none

/-- **Three places: every puzzle.** Give each position of any puzzle its own word of zeros and ones.
One ball for each letter, with the two places and a pit, and one command for each pair of positions
play this puzzle with one more position, in which the game is lost. The balls never meet. -/
theorem three_places [Inhabited I] (Z : Puzzle P) (e : P → I → Bool)
    (inj : ∀ p q, (∀ i, e p i = e q i) → p = q) :
    (herd (pits (order Z e)) (shown e)).Is (orLost Z) := by
  have open' : ∀ {c : P × P} {x y : I → Bool}, (∀ i, order Z e c i (x i) = some (y i)) →
      Z.move c.1 c.2 ∧ x = e c.1 ∧ y = e c.2 := by
    intro c x y h
    have each : ∀ i, (Z.move c.1 c.2 ∧ x i = e c.1 i) ∧ e c.2 i = y i := by
      intro i
      have h := h i
      unfold order at h
      split at h
      · exact ⟨by assumption, Option.some.inj h⟩
      · exact absurd h (by simp)
    exact ⟨(each default).1.1, funext fun i => (each i).1.2, funext fun i => (each i).2.symm⟩
  refine pits_is inj _ (fun c x q h => ⟨c.1, (open' h).2.1⟩)
    Z fun p q _ => ⟨fun m => ⟨(p, q), fun i => ?_⟩, fun ⟨c, h⟩ => ?_⟩
  · unfold order
    rw [if_pos ⟨m, rfl⟩]
  · obtain ⟨m, a, b⟩ := open' h
    have a := inj p c.1 fun i => congrFun a i
    have b := inj q c.2 fun i => congrFun b i
    rw [a, b]; exact m

/-! ### A short row of balls with a long solution -/

/-- Lamp `i` may be switched when the lamp just below it is on and all lamps further down are off.
This is the rule of the Chinese rings. -/
def Free {n : Nat} (i : Fin n) (s : Fin n → Bool) : Prop :=
  ∀ j : Fin n, (j.val + 1 = i.val → s j = true) ∧ (j.val + 1 < i.val → s j = false)

/-- The Chinese rings with `n` rings. -/
def rings (n : Nat) : Puzzle (Fin n → Bool) where
  move s t := ∃ i, Free i s ∧ t i ≠ s i ∧ ∀ j, j ≠ i → t j = s j
  changes _ h := let ⟨_, _, ne, _⟩ := h; ne rfl

/-- The command `(i, b)` puts the ball `i` at `b`. A lower ball that is in the wrong place falls. -/
def ring {n : Nat} (c : Fin n × Bool) (j : Fin n) (s : Bool) : Option Bool :=
  if j = c.1 then some c.2
  else if j.val + 1 = c.1.val then (if s then some true else none)
  else if j.val + 1 < c.1.val then (if s then none else some false)
  else some s

theorem ring_iff {n : Nat} (c : Fin n × Bool) (x y : Fin n → Bool) :
    (∀ j, ring c j (x j) = some (y j)) ↔
      Free c.1 x ∧ y c.1 = c.2 ∧ ∀ j, j ≠ c.1 → y j = x j := by
  constructor
  · intro h
    refine ⟨fun j => ⟨fun e => ?_, fun lt => ?_⟩, ?_, fun j ne => ?_⟩
    · have h := h j
      have ne : j ≠ c.1 := fun h => by rw [h] at e; omega
      rw [ring, if_neg ne, if_pos e] at h
      cases hx : x j with
      | true => rfl
      | false => simp [hx] at h
    · have h := h j
      have ne : j ≠ c.1 := fun h => by rw [h] at lt; omega
      rw [ring, if_neg ne, if_neg (by omega), if_pos lt] at h
      cases hx : x j with
      | false => rfl
      | true => simp [hx] at h
    · have h := h c.1
      rw [ring, if_pos rfl] at h
      exact (Option.some.inj h).symm
    · have h := h j
      rw [ring, if_neg ne] at h
      cases hx : x j <;> cases hy : y j <;> simp only [hx, hy] at h <;>
        first
        | rfl
        | (exfalso; revert h; repeat' split
           all_goals simp_all)
  · intro ⟨f, e, same⟩ j
    unfold ring
    by_cases a : j = c.1
    · rw [if_pos a, a, e]
    · rw [if_neg a, same j a]
      by_cases b : j.val + 1 = c.1.val
      · rw [if_pos b, (f j).1 b]; rfl
      · rw [if_neg b]
        by_cases d : j.val + 1 < c.1.val
        · rw [if_pos d, (f j).2 d]; rfl
        · rw [if_neg d]

/-- These balls roll. Each command may be repeated without any effect. -/
theorem ring_rolls (n : Nat) : Rolls (pits (ring (n := n))) := by
  intro c i s
  match c, s with
  | none, _ => rfl
  | some _, none => rfl
  | some c, some s =>
    show pits ring (some c) i (ring c i s) = ring c i s
    by_cases a : i = c.1
    · simp [ring, a, pits]
    · by_cases b : i.val + 1 = c.1.val
      · cases s <;> simp [ring, a, b, pits]
      · by_cases d : i.val + 1 < c.1.val
        · cases s <;> simp [ring, a, b, d, pits]
        · simp [ring, a, b, d, pits]

theorem rings_is (n : Nat) :
    (herd (pits (ring (n := n + 1))) (shown id)).Is (orLost (rings (n + 1))) := by
  haveI : Inhabited (Fin (n + 1)) := ⟨0⟩
  refine pits_is (fun p q h => funext h) _ (fun c x q _ => ⟨x, rfl⟩) _ fun p q ne => ?_
  constructor
  · rintro ⟨i, f, _, same⟩
    exact ⟨(i, q i), (ring_iff _ _ _).2 ⟨f, rfl, same⟩⟩
  · rintro ⟨c, h⟩
    obtain ⟨f, _, same⟩ := (ring_iff _ _ _).1 h
    refine ⟨c.1, f, fun e => ne ?_, same⟩
    funext j
    by_cases h : j = c.1
    · rw [h]; exact e.symm
    · exact (same j h).symm

/-- How far the lowest `m` lamps are from all off, along the only way there is. -/
def far : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => if f m then 2 ^ (m + 1) - 1 - far m f else far m f

theorem far_le : ∀ (m : Nat) (f : Nat → Bool), far m f + 1 ≤ 2 ^ m
  | 0, _ => Nat.le_refl _
  | m + 1, f => by
    have := far_le m f
    unfold far
    split <;> omega

theorem far_off : ∀ (m : Nat) {f : Nat → Bool}, (∀ j, j < m → f j = false) → far m f = 0
  | 0, _, _ => rfl
  | m + 1, f, h => by
    unfold far
    rw [h m (Nat.lt_succ_self m), if_neg (by decide)]
    exact far_off m fun j lt => h j (by omega)

theorem far_same : ∀ (m : Nat) {f g : Nat → Bool}, (∀ j, j < m → g j = f j) → far m g = far m f
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    unfold far
    rw [h m (Nat.lt_succ_self m), far_same m fun j lt => h j (by omega)]

theorem far_top {m : Nat} {f : Nat → Bool} (on : ∀ j, j + 1 = m → f j = true)
    (off : ∀ j, j + 1 < m → f j = false) : far m f + 1 = 2 ^ m := by
  cases m with
  | zero => rfl
  | succ m =>
    unfold far
    rw [on m rfl, if_pos rfl, far_off m fun j lt => off j (by omega)]
    have := Nat.pos_pow_of_pos (m + 1) (Nat.zero_lt_two)
    omega

/-- One move changes the distance by one. -/
theorem far_step {f g : Nat → Bool} {i : Nat} (on : ∀ j, j + 1 = i → f j = true)
    (off : ∀ j, j + 1 < i → f j = false) (flip : g i ≠ f i) (same : ∀ j, j ≠ i → g j = f j) :
    ∀ m, far m g ≤ far m f + 1 ∧ far m f ≤ far m g + 1
  | 0 => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | m + 1 => by
    have ih := far_step on off flip same m
    have a := far_le m f
    have b := far_le m g
    by_cases e : m = i
    · subst e
      have t := far_top on off
      have s := far_same m (f := f) (g := g) fun j lt => same j (by omega)
      unfold far
      cases hf : f m <;> cases hg : g m <;> simp only [hf, hg, ne_eq, not_true] at flip <;>
        simp <;> omega
    · unfold far
      rw [same m e]
      cases f m <;> simp <;> omega

/-- All lamps are off. -/
def off (n : Nat) : Fin n → Bool := fun _ => false

/-- Only the last lamp is on. -/
def last (n : Nat) : Fin n → Bool := fun i => decide (i.val + 1 = n)

/-- The lamps as a row without end. -/
def wide {n : Nat} (s : Fin n → Bool) (j : Nat) : Bool := if h : j < n then s ⟨j, h⟩ else false

theorem rings_far {n : Nat} {s t : Fin n → Bool} {k : Nat} (r : (rings n).Route s k t) :
    far n (wide t) ≤ far n (wide s) + k := by
  induction r with
  | stay => exact Nat.le_refl _
  | @move k y z _ m ih =>
    obtain ⟨i, f, ne, same⟩ := m
    have a := (far_step (f := wide y) (g := wide z) (i := i.val) (fun j e => by
        have lt : j < n := by omega
        unfold wide; rw [dif_pos lt]; exact (f ⟨j, lt⟩).1 e)
      (fun j e => by
        have lt : j < n := by omega
        unfold wide; rw [dif_pos lt]; exact (f ⟨j, lt⟩).2 e)
      (by unfold wide; rw [dif_pos i.isLt, dif_pos i.isLt]; exact ne)
      (fun j e => by
        unfold wide
        split
        · rename_i lt; exact same ⟨j, lt⟩ fun h => e (congrArg Fin.val h)
        · rfl) n).1
    omega

theorem join {Z : Puzzle P} {p q r : P} {k m : Nat} (a : Z.Route p k q) (b : Z.Route q m r) :
    Z.Route p (k + m) r := by
  induction b with
  | stay => exact a
  | move _ m ih => exact .move ih m

/-- The row `f`, cut to `n` lamps. -/
def narrow (n : Nat) (f : Nat → Bool) : Fin n → Bool := fun i => f i.val

/-- The row with the lamp `m` switched on. -/
def lit (f : Nat → Bool) (m : Nat) : Nat → Bool := fun j => if j = m then true else f j

/-- From all low lamps off to only the top one of them on, and back. -/
theorem rings_go (n : Nat) : ∀ m, m < n → ∀ f : Nat → Bool, (∀ j, j ≤ m → f j = false) →
    (rings n).Route (narrow n f) (2 ^ (m + 1) - 1) (narrow n (lit f m)) ∧
      (rings n).Route (narrow n (lit f m)) (2 ^ (m + 1) - 1) (narrow n f)
  | 0, lt, f, h => by
    have free : ∀ s : Fin n → Bool, Free ⟨0, lt⟩ s := fun s j =>
      ⟨fun e => by simp at e, fun e => by simp at e⟩
    have a : (rings n).move (narrow n f) (narrow n (lit f 0)) :=
      ⟨⟨0, lt⟩, free _, by simp [narrow, lit, h], fun j ne => by
        have : j.val ≠ 0 := fun e => ne (Fin.ext e)
        simp [narrow, lit, this]⟩
    have b : (rings n).move (narrow n (lit f 0)) (narrow n f) :=
      ⟨⟨0, lt⟩, free _, by simp [narrow, lit, h], fun j ne => by
        have : j.val ≠ 0 := fun e => ne (Fin.ext e)
        simp [narrow, lit, this]⟩
    exact ⟨.move .stay a, .move .stay b⟩
  | m + 1, lt, f, h => by
    have low := rings_go n m (by omega) f fun j le => h j (by omega)
    have high := rings_go n m (by omega) (lit f (m + 1)) fun j le => by
      have : j ≠ m + 1 := by omega
      simp [lit, this, h j (by omega)]
    have free : ∀ g : Nat → Bool, g m = true → (∀ j, j < m → g j = false) →
        Free ⟨m + 1, lt⟩ (narrow n g) := fun g a b j =>
      ⟨fun e => by
        have e : j.val = m := by simpa using e
        show g j.val = true; rw [e]; exact a,
      fun e => b j.val (by simpa using e)⟩
    have diff : ∀ j : Fin n, j ≠ ⟨m + 1, lt⟩ →
        narrow n (lit (lit f (m + 1)) m) j = narrow n (lit f m) j := fun j ne => by
      have : j.val ≠ m + 1 := fun e => ne (Fin.ext e)
      simp [narrow, lit, this]
    have zero := h (m + 1) (Nat.le_refl _)
    have a : (rings n).move (narrow n (lit f m)) (narrow n (lit (lit f (m + 1)) m)) :=
      ⟨⟨m + 1, lt⟩, free _ (by simp [lit]) (fun j l => by
        have : j ≠ m := by omega
        simp [lit, this, h j (by omega)]), by simp [narrow, lit, zero], diff⟩
    have b : (rings n).move (narrow n (lit (lit f (m + 1)) m)) (narrow n (lit f m)) :=
      ⟨⟨m + 1, lt⟩, free _ (by simp [lit]) (fun j l => by
        have : j ≠ m := by omega
        have : j ≠ m + 1 := by omega
        simp [lit, *, h j (by omega)]), by simp [narrow, lit, zero], fun j ne => (diff j ne).symm⟩
    have len : 2 ^ (m + 1) - 1 + 1 + (2 ^ (m + 1) - 1) = 2 ^ (m + 1 + 1) - 1 := by
      have := Nat.pos_pow_of_pos (m + 1) (Nat.zero_lt_two)
      have : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := Nat.pow_succ ..
      omega
    rw [← len]
    exact ⟨join (.move low.1 a) high.2, join (.move high.1 b) low.2⟩

/-- Nothing comes back from a lost game. -/
theorem lost_route {Z : Puzzle P} {p q : P} {k : Nat} :
    (orLost Z).Route (some p) k (some q) ↔ Z.Route p k q := by
  constructor
  · intro r
    have : ∀ {k y}, (orLost Z).Route (some p) k y → ∀ q, y = some q → Z.Route p k q := by
      intro k y r
      induction r with
      | stay => intro q e; rw [← Option.some.inj e]; exact .stay
      | @move k y z _ m ih =>
        intro q e
        subst e
        cases y with
        | none => exact absurd m id
        | some y => exact .move (ih y rfl) m
    exact this r q rfl
  · intro r
    induction r with
    | stay => exact .stay
    | move _ m ih => exact .move ih m

/-- **Three places: very long solutions.** A row of `n + 1` balls that roll, each with two places
and a pit, plays the Chinese rings with a position for the lost game. The shortest way from all
balls at 0 to only the last one at 1 has exactly `2 ^ (n + 1) - 1` moves. -/
theorem long_play (n : Nat) :
    Rolls (pits (ring (n := n + 1))) ∧
      (herd (pits (ring (n := n + 1))) (shown id)).Is (orLost (rings (n + 1))) ∧
      (orLost (rings (n + 1))).Route (some (off _)) (2 ^ (n + 1) - 1) (some (last _)) ∧
      ∀ k, (orLost (rings (n + 1))).Route (some (off _)) k (some (last _)) →
        2 ^ (n + 1) - 1 ≤ k := by
  refine ⟨ring_rolls _, rings_is n, lost_route.2 ?_, fun k r => ?_⟩
  · have r := (rings_go (n + 1) n (Nat.lt_succ_self n) (fun _ => false) fun _ _ => rfl).1
    have e : narrow (n + 1) (lit (fun _ => false) n) = last (n + 1) := by
      funext i
      by_cases h : i.val = n <;> simp [narrow, lit, last, h]
    rw [e] at r
    exact r
  · have a := rings_far (lost_route.1 r)
    have b : far (n + 1) (wide (off (n + 1))) = 0 := far_off _ fun j _ => by
      simp [wide, off]
    have c : far (n + 1) (wide (last (n + 1))) + 1 = 2 ^ (n + 1) := far_top
      (fun j e => by
        have lt : j < n + 1 := by omega
        simp [wide, last, lt]; omega)
      (fun j e => by
        have lt : j < n + 1 := by omega
        simp [wide, last, lt]; omega)
    omega

/-! ### Balls in copies of the same maze -/

/-- All balls run in copies of one maze, and the copies are tilted together. -/
def copies (act : C → S → S) : C → I → S → S := fun c _ => act c

/-- **Together for ever.** Two balls at the same place of the same maze stay together. -/
theorem together (act : C → S → S) (w : List C) {x : I → S} {i j : I} (h : x i = x j) :
    run (copies act) w x i = run (copies act) w x j := by
  induction w generalizing x with
  | nil => exact h
  | cons c _ ih => exact ih (by show act c _ = act c _; rw [h])

/-- After a tilt that moves anything, some place is empty, and later some place is empty too. -/
theorem empties {act : C → S → S} (rolls : ∀ c s, act c (act c s) = act c s) :
    ∀ (w : List C) (x : I → S), (run (copies act) w x = x) ∨ ∃ s, ∀ i, run (copies act) w x i ≠ s
  | [], _ => .inl rfl
  | c :: w, x => by
    show run (copies act) w (fun i => act c (x i)) = x ∨ _
    rcases empties rolls w fun i => act c (x i) with h | h
    · by_cases same : ∀ i, act c (x i) = x i
      · left; rw [h]; exact funext same
      · right
        obtain ⟨i, hi⟩ := Classical.not_forall.1 same
        refine ⟨x i, fun j e => hi ?_⟩
        have e : run (copies act) w (fun i => act c (x i)) j = x i := e
        rw [h] at e
        have e : act c (x j) = x i := e
        rw [← e, rolls]
    · exact .inr h

open Classical in
/-- The tilt `(a, b)` takes a ball from `a` to `b` and moves nothing else. -/
noncomputable def shift (c : S × S) (s : S) : S := if s = c.1 then c.2 else s

theorem shift_rolls (c : S × S) (s : S) : shift c (shift c s) = shift c s := by
  unfold shift
  by_cases h : s = c.1
  · rw [if_pos h]; split <;> rfl
  · rw [if_neg h, if_neg h]

theorem shift_at (a b : S) : shift (a, b) a = b := if_pos rfl
theorem shift_else {a s : S} (b : S) (h : s ≠ a) : shift (a, b) s = s := if_neg h

/-- Some list of tilts leads from `x` to `y`. -/
def Leads (x y : I → S) : Prop := ∃ w, run (copies shift) w x = y

theorem Leads.trans {x y z : I → S} : Leads x y → Leads y z → Leads x z
  | ⟨u, a⟩, ⟨v, b⟩ => ⟨u ++ v, by rw [run_append, a, b]⟩

theorem Leads.one (c : S × S) (x : I → S) : Leads x fun i => shift c (x i) := ⟨[c], rfl⟩

/-- With one empty place that the goal leaves empty too, the balls are sorted place by place. -/
theorem sort [Listed S] (h : S) : ∀ (n : Nat) (x y : I → S), (∀ i, x i ≠ h) → (∀ i, y i ≠ h) →
    (∀ i j, x i = x j → y i = y j) →
    count (fun a => ∃ i, x i = a ∧ y i ≠ a) Listed.all ≤ n → Leads x y := by
  intro n
  induction n with
  | zero =>
    intro x y _ _ _ le
    refine ⟨[], funext fun i => ?_⟩
    show x i = y i
    apply Classical.byContradiction
    intro ne
    have := count_less (f := fun _ => False) (g := fun a => ∃ i, x i = a ∧ y i ≠ a)
      (fun _ h => h.elim) id ⟨i, rfl, fun e => ne e.symm⟩ Listed.all (Listed.complete (x i))
    omega
  | succ n ih =>
    intro x y hx hy ker le
    by_cases wrong : ∃ i, y i ≠ x i
    · obtain ⟨i, hi⟩ := wrong
      by_cases other : ∃ j, x j = y i ∧ y j ≠ y i
      · -- the balls at the two places change their places by way of the empty one
        obtain ⟨j, ej, hj⟩ := other
        let z : I → S := fun k => shift (h, y i) (shift (y i, x i) (shift (x i, h) (x k)))
        have at1 : ∀ k, x k = x i → z k = y i := fun k e => by
          show shift (h, y i) (shift (y i, x i) (shift (x i, h) (x k))) = y i
          rw [e, shift_at, shift_else _ (hy i).symm, shift_at]
        have at2 : ∀ k, x k = y i → z k = x i := fun k e => by
          show shift (h, y i) (shift (y i, x i) (shift (x i, h) (x k))) = x i
          rw [e, shift_else _ hi, shift_at, shift_else _ (hx i)]
        have at3 : ∀ k, x k ≠ x i → x k ≠ y i → z k = x k := fun k a b => by
          show shift (h, y i) (shift (y i, x i) (shift (x i, h) (x k))) = x k
          rw [shift_else _ a, shift_else _ b, shift_else _ (hx k)]
        have lead : Leads x z :=
          (Leads.one (x i, h) x).trans ((Leads.one (y i, x i) _).trans (Leads.one (h, y i) _))
        have zero : ∀ k, (x k = x i ∧ z k = y i) ∨ (x k = y i ∧ z k = x i) ∨
            (x k ≠ x i ∧ x k ≠ y i ∧ z k = x k) := fun k => by
          by_cases a : x k = x i
          · exact .inl ⟨a, at1 k a⟩
          · by_cases b : x k = y i
            · exact .inr (.inl ⟨b, at2 k b⟩)
            · exact .inr (.inr ⟨a, b, at3 k a b⟩)
        refine lead.trans (ih z y (fun k => ?_) hy (fun k l e => ker k l ?_) ?_)
        · rcases zero k with ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, _, b⟩ <;> rw [b]
          · exact hy i
          · exact hx i
          · exact hx k
        · rcases zero k with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, a', b⟩ <;>
            rcases zero l with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, c', d⟩ <;> rw [b, d] at e
          · rw [a, c]
          · exact absurd e hi
          · exact absurd e.symm c'
          · exact absurd e.symm hi
          · rw [a, c]
          · exact absurd e.symm c
          · exact absurd e a'
          · exact absurd e a
          · exact e
        · have := count_less (f := fun a => ∃ i, z i = a ∧ y i ≠ a)
            (g := fun a => ∃ i, x i = a ∧ y i ≠ a) (b := y i) (fun a ⟨k, e, ne⟩ => ?_)
            (fun ⟨k, e, ne⟩ => ?_) ⟨j, ej, hj⟩ Listed.all (Listed.complete _)
          · omega
          · rcases zero k with ⟨c, d⟩ | ⟨_, d⟩ | ⟨_, _, d⟩
            · exact absurd ((ker k i c).trans (d.symm.trans e)) ne
            · exact ⟨i, d.symm.trans e, by rw [← e, d]; exact hi⟩
            · exact ⟨k, d.symm.trans e, ne⟩
          · rcases zero k with ⟨c, _⟩ | ⟨_, d⟩ | ⟨_, c, d⟩
            · exact ne (ker k i c)
            · exact hi (e.symm.trans d)
            · exact c (d.symm.trans e)
      · -- nothing at the goal place has to leave it
        let z : I → S := fun k => shift (x i, y i) (x k)
        have zero : ∀ k, (x k = x i ∧ z k = y i) ∨ (x k ≠ x i ∧ z k = x k) := fun k => by
          by_cases a : x k = x i
          · exact .inl ⟨a, by show shift _ (x k) = _; rw [a, shift_at]⟩
          · exact .inr ⟨a, shift_else _ a⟩
        have stays : ∀ k, x k = y i → y k = y i := fun k e =>
          Classical.byContradiction fun ne => other ⟨k, e, ne⟩
        refine (Leads.one (x i, y i) x).trans (ih z y (fun k => ?_) hy (fun k l e => ?_) ?_)
        · rcases zero k with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [b]
          · exact hy i
          · exact hx k
        · rcases zero k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases zero l with ⟨c, d⟩ | ⟨c, d⟩ <;>
            rw [b, d] at e
          · exact ker k l (a.trans c.symm)
          · exact (ker k i a).trans (stays l e.symm).symm
          · exact (stays k e).trans (ker l i c).symm
          · exact ker k l e
        · have := count_less (f := fun a => ∃ i, z i = a ∧ y i ≠ a)
            (g := fun a => ∃ i, x i = a ∧ y i ≠ a) (b := x i) (fun a ⟨k, e, ne⟩ => ?_)
            (fun ⟨k, e, _⟩ => ?_) ⟨i, rfl, hi⟩ Listed.all (Listed.complete _)
          · omega
          · rcases zero k with ⟨c, d⟩ | ⟨_, d⟩
            · exact absurd ((ker k i c).trans (d.symm.trans e)) ne
            · exact ⟨k, d.symm.trans e, ne⟩
          · rcases zero k with ⟨_, d⟩ | ⟨c, d⟩
            · exact hi (d.symm.trans e)
            · exact c (d.symm.trans e)
    · refine ⟨[], funext fun i => ?_⟩
      show x i = y i
      exact Classical.byContradiction fun ne => wrong ⟨i, fun e => ne e.symm⟩

/-- A map of a finite collection to itself that misses something brings two things together. -/
theorem collapses [Listed S] {f : S → S} {h : S} (miss : ∀ s, f s ≠ h) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  let g : Nat → S := fun n => Nat.rec h (fun _ s => f s) n
  have back : ∀ i j, i < j → g i = g j → ∃ a b, a ≠ b ∧ f a = f b := by
    intro i
    induction i with
    | zero =>
      intro j lt e
      match j, lt with
      | j + 1, _ => exact absurd e.symm (miss (g j))
    | succ i ih =>
      intro j lt e
      match j, lt with
      | j + 1, lt =>
        by_cases same : g i = g j
        · exact ih j (by omega) same
        · exact ⟨g i, g j, same, e⟩
  obtain ⟨i, j, lt, _, e⟩ := two_share (Listed.all : List S) g fun _ _ => Listed.complete _
  exact back i j lt e

/-- **What one shared command takes away.** The balls run in copies of one maze with finitely many
places. Every tilt may be repeated without effect.

First, whatever the tilts are, a list of tilts that leads from `x` to `y` changes nothing, or it
keeps balls together that are together and leaves some place empty. Second, with the tilts that take
all balls from one place to another one, nothing else stands in the way. -/
theorem one_empty_place [Listed S] (x y : I → S) :
    (∀ (C : Type) (act : C → S → S), (∀ c s, act c (act c s) = act c s) →
      (∃ w, run (copies act) w x = y) →
        y = x ∨ ((∀ i j, x i = x j → y i = y j) ∧ ∃ s, ∀ i, y i ≠ s)) ∧
    ((∃ w, run (copies shift) w x = y) ↔
      y = x ∨ ((∀ i j, x i = x j → y i = y j) ∧ ∃ s, ∀ i, y i ≠ s)) := by
  have need : ∀ (C : Type) (act : C → S → S), (∀ c s, act c (act c s) = act c s) →
      (∃ w, run (copies act) w x = y) →
        y = x ∨ ((∀ i j, x i = x j → y i = y j) ∧ ∃ s, ∀ i, y i ≠ s) := by
    rintro C act rolls ⟨w, rfl⟩
    rcases empties rolls w x with h | h
    · exact .inl h
    · exact .inr ⟨fun i j e => together act w e, h⟩
  refine ⟨need, need _ _ shift_rolls, ?_⟩
  rintro (rfl | ⟨ker, h, hy⟩)
  · exact ⟨[], rfl⟩
  -- from a start with an empty place
  have start : ∀ x : I → S, (∃ s, ∀ i, x i ≠ s) → (∀ i j, x i = x j → y i = y j) → Leads x y := by
    intro x ⟨s, hs⟩ ker
    by_cases e : s = h
    · subst e; exact sort s _ x y hs hy ker (Nat.le_refl _)
    · have zero : ∀ k, (x k = h ∧ shift (h, s) (x k) = s) ∨
          (x k ≠ h ∧ shift (h, s) (x k) = x k) := fun k => by
        by_cases a : x k = h
        · exact .inl ⟨a, by rw [a, shift_at]⟩
        · exact .inr ⟨a, shift_else _ a⟩
      refine (Leads.one (h, s) x).trans (sort h _ _ y (fun k => ?_) hy (fun k l e' => ?_)
        (Nat.le_refl _))
      · rcases zero k with ⟨_, b⟩ | ⟨a, b⟩ <;> rw [b]
        · exact e
        · exact a
      · rcases zero k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases zero l with ⟨c, d⟩ | ⟨c, d⟩ <;>
          rw [b, d] at e'
        · exact ker k l (a.trans c.symm)
        · exact absurd e'.symm (hs l)
        · exact absurd e' (hs k)
        · exact ker k l e'
  by_cases empty : ∃ s, ∀ i, x i ≠ s
  · exact start x empty ker
  · have onto : ∀ s, ∃ i, x i = s := fun s => Classical.byContradiction fun no =>
      empty ⟨s, fun i e => no ⟨i, e⟩⟩
    obtain ⟨a, b, ne, e⟩ := collapses (f := fun s => y (onto s).choose) fun s => hy _
    have same : ∀ k l, x k = a → x l = b → y k = y l := fun k l ek el =>
      (ker k _ (ek.trans (onto a).choose_spec.symm)).trans
        (e.trans (ker _ l ((onto b).choose_spec.trans el.symm)))
    have zero : ∀ k, (x k = a ∧ shift (a, b) (x k) = b) ∨
        (x k ≠ a ∧ shift (a, b) (x k) = x k) := fun k => by
      by_cases h : x k = a
      · exact .inl ⟨h, by rw [h, shift_at]⟩
      · exact .inr ⟨h, shift_else _ h⟩
    refine (Leads.one (a, b) x).trans (start _ ⟨a, fun k => ?_⟩ fun k l e' => ?_)
    · rcases zero k with ⟨_, b⟩ | ⟨h, b⟩ <;> rw [b]
      · exact ne.symm
      · exact h
    · rcases zero k with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases zero l with ⟨r, s⟩ | ⟨r, s⟩ <;>
        rw [q, s] at e'
      · exact ker k l (p.trans r.symm)
      · exact same k l p e'.symm
      · exact (same l k r e').symm
      · exact ker k l e'

end SharedTilt

#print axioms SharedTilt.two_places
#print axioms SharedTilt.two_places_short
#print axioms SharedTilt.three_places
#print axioms SharedTilt.long_play
#print axioms SharedTilt.together
#print axioms SharedTilt.one_empty_place
