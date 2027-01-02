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
Plates and rods make every puzzle.

Every puzzle that is written with short rules is a closed box of loose solid blocks. The box has one
flat plate for every piece of the puzzle and one rod for every rule. All parts are made of unit
cubes. They slide and never turn.

The puzzle. It has pieces with two positions each. A move takes one piece to its other position, and
the puzzle is legal before and after the move. Short rules say what is legal. A rule names at most
three pieces and asks that at least one of them is in the position that it names. Some of the pieces
may be hidden. Their moves are free.

The box. A plate has two places, and they show the position of its piece. The only law is that all
parts lie in the hollow of the box and that no two parts share a cube. At first every part may be
shifted by any whole numbers. The proof shows that the solids leave only the places that we want.
The player slides one part at a time by one cube. Slides of visible plates are counted. All other
slides are free. A full arrangement gives the place of every part, the hidden ones included.

What is proved:

* `rules_box`. Take M rules on N pieces, the hidden ones included. The box has N plates and M rods.
  It shows exactly the legal positions. Between two full arrangements there is a play with exactly k
  visible slides exactly when the puzzle has a solution with k moves. The outside measures
  8 M + N + 3 by 3 N + 2 M + 3 by N + 7 cubes.
* `every_box`. Every set of legal positions of n pieces has such a box.
* `circuit_box`. If a circuit of g NAND gates tells which positions of n pieces are legal, then
  37 n + 40 g + 19 parts are enough.
* `machine_box` and `box_iff_undoable`. A move may also change many parts of a puzzle at once. Think
  of a turn of the Rubik's Cube. A finite puzzle of this kind is a box with some reading of its
  plates exactly when every move can be undone. `undoable_of_box` is the easy half, and it holds for
  boxes with parts of any shape.
* `pushes_play` and `build_single`. Pushing several parts at once gains nothing. It reaches the same
  arrangements with the same number of visible slides.
* `steps_route`. Walks of whole steps in which groups of parts may slide join two full arrangements
  exactly when the puzzle has a solution. By `glide_iff_whole` of GridMotion.lean the same holds for
  continuous sliding. By `printed_iff_whole` of that file it also holds for printed parts, which are
  a little smaller than their cubes. One gap for every part and one more must add up to less than
  the width of a cube.
* `build_made`. The hollow is closed on all sides. The walls, every plate and every rod are each one
  connected block.
* `box_opens`. The box can be put together. A rod cannot be pushed in lengthwise, because its ends
  are wider than the windows. But one level cut through the walls and all plates opens the box, and
  the rods stay whole. The lid, the upper halves of the plates, the rods and the lower halves of the
  plates then lift straight up one after the other. So the tray is filled from above in the opposite
  order.
* `fits_iff`. The list of all full arrangements.

How the box works. The plates stand one behind the other. Each has its own chamber, two layers deep,
and sits in one of the two layers. Walls with one window for every rod separate the chambers. The
rods run through all walls and all plates. A rod can shift by one cube to the side and by one cube
up, so it has four places. It cannot move along its length, because a row of three cubes at each end
does not pass a window that is two cubes wide.

A rod has arms in the layer where a plate that it names would be wrong. The hole of this plate has
cubes left standing in some corners. While the plate is wrong, they keep the rod out of the places
that stand for this choice of the rule. So the rod can be in a place exactly when the choice of this
place is met. The third choice has two of the four places.

Why no move gets stuck. Any two choices have places side by side. So the rod can go from one met
choice to another while the plates stand still (`allowed_joined`). If one piece moves and the rule
holds before and after, then one choice is met before and after, because the rule does not name a
piece in both positions. There the rod is out of the way (`allowed_shared`).

Why nothing else fits. Each chamber is one cube longer and one cube lower than the one before, so no
plate fits into the chamber of another. Wells behind the end walls take the tips of the rods. They
have different depths, so no rod fits into the lane of another.

Rules at the edge. A rule without choices can never be met. Its rod is too wide and fits nowhere. A
rule that names a piece in both positions always holds. Its rod has no arms. A rule with one or two
choices repeats them.

What was known. Gopalan, Kolaitis, Maneva and Papadimitriou, The connectivity of Boolean
satisfiability (2006, https://arxiv.org/abs/cs/0609072), Definition 3.1, ask that the hidden
settings over each legal position are connected and that neighbouring positions share one. By their
Lemma 3.5 rules with three choices can do this for every set of positions. `allowed_joined` and
`allowed_shared` are these two conditions for the places of a rod. Hearn and Demaine,
PSPACE-completeness of sliding-block puzzles and other problems through the nondeterministic
constraint logic model of computation (2005, https://arxiv.org/abs/cs/0205005), build sliding block
puzzles from small gadgets and show that they are hard to solve. Vergis, Steiglitz and Dickinson,
The complexity of analog computation (1986, https://www.cs.princeton.edu/~ken/MCS86.pdf), Section 7,
propose a mechanical device for rules with three choices.

In this library the nearest result is the written proof in three_positions.md. It realizes every set
of allowed settings of n switches by hidden straight bars. The notes triangle_selector.md and
compact_compiler.md give written proofs for bars and plates in ideal guides. Here the parts are
loose in a closed box without guides, every whole shift of every part is allowed at the start, and
Lean checks the shapes and the lengths of the solutions. UniversalBox.lean does the same for one box
that serves all puzzles with n pieces, with a loose key for each puzzle. The size of that box
follows the number of positions, and it is put together with all its loose parts whole. Here every
puzzle has its own box, the size follows its rules, and every plate is cut in two.

Where the hypotheses come from. The file stands alone. `every_box` takes `every_puzzle` of
CompactMachine.lean as a hypothesis. `circuit_box` takes what `circuit_machine` of that file proves.
`box_iff_undoable` takes one half of `machine_iff_undoable` of UniversalPuzzle.lean. These files and
GridMotion.lean were also joined in one run of Lean, with their theorems in place of the hypotheses.
Lean accepted the results with its three standard axioms.

Not covered. The parts never turn here. A rod is thinner than its windows and has room to tilt, so
turning needs an argument of its own. The box is closed, and the file does not say how a hand
reaches the plates or how the two halves of a plate are joined. Friction and larger gaps are not
treated. Hidden slides and the length of a continuous motion are not counted. Loops in the space of
arrangements are not treated. LoopsKept.lean treats them for plates and rods without solids.
-/

namespace PlatesOnRods

variable {V H K I J P : Type}

/-! ### Puzzles, machines and rules

These definitions are copied from `CompactMachine.lean`. -/

/-- One piece changes position and every other piece stays. -/
def OneMove (x y : I → Bool) : Prop :=
  ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A solution of the puzzle with exactly `k` moves. -/
inductive Route (R : (V → Bool) → Prop) (x : V → Bool) : Nat → (V → Bool) → Prop
  | stay : R x → Route R x 0 x
  | move {k y z} : Route R x k y → OneMove y z → R z → Route R x (k + 1) z

/-- A play of the machine with exactly `k` visible moves. -/
inductive Play (L : (V → Bool) → (H → Bool) → Prop) (x : V → Bool) (h : H → Bool) :
    Nat → (V → Bool) → (H → Bool) → Prop
  | stay : L x h → Play L x h 0 x h
  | hidden {k y g g'} : Play L x h k y g → OneMove g g' → L y g' → Play L x h k y g'
  | visible {k y g z} : Play L x h k y g → OneMove y z → L z g → Play L x h (k + 1) z g

/-- The machine reads as the puzzle and has the same solutions of every length. -/
structure SamePuzzle (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  positions : ∀ x, R x ↔ ∃ h, L x h
  solutions : ∀ k x h y g, L x h → L y g → (Play L x h k y g ↔ Route R x k y)

theorem Play.finish {L : (V → Bool) → (H → Bool) → Prop} {x h k y g}
    (p : Play L x h k y g) : L y g := by
  cases p <;> assumption

theorem Play.trans {L : (V → Bool) → (H → Bool) → Prop} {x h k y g m z f}
    (p : Play L x h k y g) (q : Play L y g m z f) : Play L x h (k + m) z f := by
  induction q with
  | stay _ => exact p
  | hidden _ move ok ih => exact .hidden ih move ok
  | visible _ move ok ih => exact .visible ih move ok

/-- A rule lists allowed choices: some named piece is in the named position. -/
abbrev Rule (I : Type) := List (I × Bool)

/-- At least one choice of the rule is met. -/
def Holds (c : Rule I) (s : I → Bool) : Prop := ∃ l, l ∈ c ∧ s l.1 = l.2

/-- Every rule is met. -/
def Meets (F : List (Rule I)) (s : I → Bool) : Prop := ∀ c, c ∈ F → Holds c s

/-- The rule does not name one piece in both positions. Such a rule would say nothing. -/
def Sharp (c : Rule I) : Prop := ∀ i, (i, true) ∈ c → (i, false) ∈ c → False

/-- Visible and hidden pieces side by side. -/
def join (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The machine given by a list of rules. -/
def Written (F : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) : Prop :=
  Meets F (join x h)

/-! ### Solids, boxes and play with the hands -/

/-- A solid made of unit cubes. `s x y z` says that the cube at `(x, y, z)` belongs to it. -/
abbrev Solid := Int → Int → Int → Prop

/-- How far a part is shifted along the three axes. -/
abbrev Place := Int × Int × Int

/-- The cubes that a solid covers after a shift. -/
def Covers (s : Solid) (d : Place) (x y z : Int) : Prop :=
  s (x - d.1) (y - d.2.1) (z - d.2.2)

/-- A box with loose parts. Every cube outside the hollow is solid wall. Some parts show
the positions of the visible pieces. -/
structure Box (V : Type) where
  Part : Type
  hollow : Solid
  shape : Part → Solid
  shown : V → Part

/-- All parts lie in the hollow and no two parts share a cube. Every shift of every part
is allowed here, not only the shifts that we have in mind. -/
structure Box.Fits (B : Box V) (a : B.Part → Place) : Prop where
  inside : ∀ p x y z, Covers (B.shape p) (a p) x y z → B.hollow x y z
  apart : ∀ p q, p ≠ q → ∀ x y z, Covers (B.shape p) (a p) x y z →
    Covers (B.shape q) (a q) x y z → False

/-- Two places are one cube apart along one axis. -/
def Near (d e : Place) : Prop :=
  ((e.1 = d.1 + 1 ∨ e.1 = d.1 - 1) ∧ e.2.1 = d.2.1 ∧ e.2.2 = d.2.2) ∨
  (e.1 = d.1 ∧ (e.2.1 = d.2.1 + 1 ∨ e.2.1 = d.2.1 - 1) ∧ e.2.2 = d.2.2) ∨
  (e.1 = d.1 ∧ e.2.1 = d.2.1 ∧ (e.2.2 = d.2.2 + 1 ∨ e.2.2 = d.2.2 - 1))

/-- Part `p` slides by one cube and nothing else moves. -/
def Slide (p : P) (a b : P → Place) : Prop := Near (a p) (b p) ∧ ∀ q, q ≠ p → b q = a q

/-- Playing with the box. One part after the other slides by one cube. Only the slides of
shown parts are counted. -/
inductive Box.Play (B : Box V) (a : B.Part → Place) : Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → B.Play a 0 a
  | hidden {k b c p} : B.Play a k b → (∀ v, B.shown v ≠ p) → Slide p b c → B.Fits c → B.Play a k c
  | visible {k b c v} : B.Play a k b → Slide (B.shown v) b c → B.Fits c → B.Play a (k + 1) c

/-- The position `true` is one step along the second axis. -/
def bit (b : Bool) : Int := if b then 1 else 0

/-- The box shows the position `x`. -/
def Box.Reads (B : Box V) (a : B.Part → Place) (x : V → Bool) : Prop :=
  ∀ v, a (B.shown v) = (0, bit (x v), 0)

/-- The box is the same puzzle as `R`. Every arrangement of the parts shows a position. The
positions that can be shown are the legal ones. Between two full arrangements there is a
play with exactly `k` visible slides exactly when the puzzle has a solution with `k` moves. -/
structure Box.Same (B : Box V) (R : (V → Bool) → Prop) : Prop where
  shows : ∀ a, B.Fits a → ∃ x, B.Reads a x
  positions : ∀ x, R x ↔ ∃ a, B.Fits a ∧ B.Reads a x
  solutions : ∀ k a b x y, B.Fits a → B.Fits b → B.Reads a x → B.Reads b y →
    (B.Play a k b ↔ Route R x k y)

/-! ### The shapes -/

/-- What the builder has to know about the rules. Plates and rods are numbered from zero. -/
structure Plan where
  /-- the number of plates -/
  plates : Nat
  /-- the number of rods -/
  rods : Nat
  /-- rod `r` has arms in the layer `y` -/
  arm : Int → Int → Prop
  /-- plate `i` has cubes that stop the arms of rod `r` at choice `k` -/
  stop : Int → Nat → Int → Prop
  /-- rod `r` is made too wide, because its rule has no choice -/
  spoiled : Int → Prop

/-- Rod `r` has a large hole in plate `i`. -/
def Plan.named (D : Plan) (r i : Int) : Prop := D.stop r 0 i ∨ D.stop r 1 i ∨ D.stop r 2 i

/-- The windows of the rods, two cubes wide and two cubes high. -/
def Plan.window (D : Plan) (x z : Int) : Prop :=
  0 ≤ x ∧ x < 8 * D.rods ∧ 2 ≤ x % 8 ∧ x % 8 ≤ 3 ∧ 0 ≤ z ∧ z ≤ 1

/-- The hollow of the box. Every plate has a chamber two layers deep. Walls with one window
for each rod separate the chambers. Behind the last wall at each end there is a room for
each rod, and behind this room a well. The wells have different depths. -/
def Plan.hollow (D : Plan) : Solid := fun x y z =>
  (0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0 ∧ -1 - y / 3 ≤ x ∧ x ≤ 8 * D.rods ∧
    -1 ≤ z ∧ z ≤ 3 + D.plates - y / 3) ∨
  (0 ≤ y ∧ y ≤ 3 * D.plates ∧ y % 3 = 0 ∧ D.window x z) ∨
  ((y = -1 ∨ y = 3 * D.plates + 1) ∧ 0 ≤ x ∧ x < 8 * D.rods ∧ 2 ≤ x % 8 ∧ x % 8 ≤ 5 ∧
    0 ≤ z ∧ z ≤ 1) ∨
  (y ≤ -2 ∧ -1 - x / 8 ≤ y ∧ D.window x z) ∨
  (3 * D.plates + 2 ≤ y ∧ y ≤ 3 * D.plates + D.rods - x / 8 ∧ D.window x z)

/-- Rod `r` has a long core, a row of three cubes in each end room, and a row of five cubes
in each layer where a plate that it names would be wrong. -/
def Plan.rod (D : Plan) (r : Int) : Solid := fun x y z =>
  z = 0 ∧
  ((x = 8 * r + 2 ∧ -1 - r ≤ y ∧ y ≤ 3 * D.plates + D.rods - r) ∨
   ((y = -1 ∨ y = 3 * D.plates + 1) ∧ (x = 8 * r + 3 ∨ x = 8 * r + 4)) ∨
   (D.arm r y ∧ (x = 8 * r ∨ x = 8 * r + 1 ∨ x = 8 * r + 3 ∨ x = 8 * r + 4)) ∨
   (D.spoiled r ∧ y = -1 ∧ (x = 8 * r + 5 ∨ x = 8 * r + 6)))

/-- Plate `i` is one cube thick and fills one layer of its chamber except for one hole for
each rod. A rod that does not name the plate gets a hole of two by two cubes. A rod that
names it gets a hole of six by two cubes with some cubes left standing in the corners. -/
def Plan.plate (D : Plan) (i : Int) : Solid := fun x y z =>
  y = 3 * i + 1 ∧ -1 - i ≤ x ∧ x ≤ 8 * D.rods ∧ -1 ≤ z ∧ z ≤ 3 + D.plates - i ∧
  (x < 0 ∨ x = 8 * D.rods ∨ z = -1 ∨ 2 ≤ z ∨ 6 ≤ x % 8 ∨
   ((x % 8 ≤ 1 ∨ 4 ≤ x % 8) ∧ ¬ D.named (x / 8) i) ∨
   (x % 8 = 0 ∧ z = 0 ∧ D.stop (x / 8) 0 i) ∨
   (x % 8 = 5 ∧ z = 0 ∧ D.stop (x / 8) 1 i) ∨
   ((x % 8 = 0 ∨ x % 8 = 5) ∧ z = 1 ∧ D.stop (x / 8) 2 i))

/-! ### The plan of a list of rules -/

/-- Choice number `k` of a rule. A short rule repeats its choices. -/
def choice (c : Rule I) (k : Nat) : Option (I × Bool) := (c ++ c ++ c).get? k

/-- Rule number `r` of the list. -/
def nth (F : List (Rule I)) (r : Int) : Rule I := F.getD r.toNat []

/-- The plan of the list `F` of rules. The function `code` numbers the pieces. The two layers
of plate `i` are `3 i + 1` for the position `false` and `3 i + 2` for the position `true`. -/
def plan (code : I → Nat) (N : Nat) (F : List (Rule I)) : Plan where
  plates := N
  rods := F.length
  arm r y := Sharp (nth F r) ∧ ∃ l, l ∈ nth F r ∧ y = 3 * code l.1 + (if l.2 then 1 else 2)
  stop r k i := ∃ l, choice (nth F r) k = some l ∧ (code l.1 : Int) = i
  spoiled r := nth F r = []

/-- The box of a list of rules on visible and hidden pieces. There is one plate for every
piece and one rod for every rule. -/
def build (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) : Box V where
  Part := (V ⊕ H) ⊕ Fin F.length
  hollow := (plan code N F).hollow
  shape p := match p with
    | .inl i => (plan code N F).plate (code i)
    | .inr r => (plan code N F).rod (r.val : Int)
  shown v := .inl (.inl v)

/-! ### Where the parts can be -/

/-- Every arm lies in a layer of a chamber, and the plate of this chamber has a large hole
for the rod. -/
structure Plan.Sound (D : Plan) : Prop where
  layer : ∀ r y, D.arm r y → 0 ≤ y ∧ y < 3 * D.plates ∧ y % 3 ≠ 0
  hole : ∀ r i s, s = 0 ∨ s = 1 → D.arm r (3 * i + 1 + s) → D.named r i

/-- A plate fits only into its own chamber, and there it has two places. -/
theorem plate_place (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (d : Place)
    (h : ∀ x y z, Covers (D.plate i) d x y z → D.hollow x y z) :
    d.1 = 0 ∧ (d.2.1 = 0 ∨ d.2.1 = 1) ∧ d.2.2 = 0 := by
  obtain ⟨dx, dy, dz⟩ := d
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩
  simp only [Plan.hollow, Plan.window] at a b ⊢
  omega

/-- A rod fits only into its own window. There it has two places across and two places up
and down, and it cannot move along its length. A spoiled rod fits nowhere. -/
theorem rod_place (D : Plan) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) (d : Place)
    (h : ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z) :
    (d.1 = 0 ∨ d.1 = 1) ∧ d.2.1 = 0 ∧ (d.2.2 = 0 ∨ d.2.2 = 1) ∧ ¬ D.spoiled r := by
  obtain ⟨dx, dy, dz⟩ := d
  have core : ∀ t, -1 - r ≤ t → t ≤ 3 * D.plates + D.rods - r →
      D.hollow (8 * r + 2 + dx) (t + dy) dz := fun t t0 t1 =>
    h _ _ _ ⟨by simp only; omega, .inl ⟨by simp only; omega, by simp only; omega,
      by simp only; omega⟩⟩
  have row : ∀ k, k = 1 ∨ k = 2 → ∀ y, y = -1 ∨ y = 3 * (D.plates : Int) + 1 →
      D.hollow (8 * r + 2 + dx + k) (y + dy) dz := fun k hk y hy =>
    h _ _ _ ⟨by simp only; omega, .inr (.inl ⟨by simp only; omega, by simp only; omega⟩)⟩
  have low := core (-1 - r) (by omega) (by omega)
  have high := core (3 * D.plates + D.rods - r) (by omega) (by omega)
  have bound : r - D.rods < dy ∧ dy ≤ r := by
    simp only [Plan.hollow, Plan.window] at low high
    omega
  have mid : D.window (8 * r + 2 + dx) dz := by
    have m := core (-dy) (by omega) (by omega)
    simp only [Plan.hollow] at m
    rcases m with m | m | m | m | m
    · omega
    · exact m.2.2.2
    · omega
    · omega
    · omega
  have long : dy = r - (8 * r + 2 + dx) / 8 := by
    simp only [Plan.hollow, Plan.window] at low high mid
    omega
  have still : dy = 0 := by
    have a1 := row 1 (by omega) (-1) (by omega)
    have a2 := row 2 (by omega) (-1) (by omega)
    have b1 := row 1 (by omega) (3 * D.plates + 1) (by omega)
    have b2 := row 2 (by omega) (3 * D.plates + 1) (by omega)
    simp only [Plan.hollow, Plan.window] at a1 a2 b1 b2 mid
    have up : ¬ 0 < dy := by omega
    have down : ¬ dy < 0 := by omega
    omega
  simp only [Plan.window] at mid
  refine ⟨by simp only; omega, still, by simp only; omega, fun sp => ?_⟩
  have wide : D.hollow (8 * r + 6 + dx) (-1 + dy) dz :=
    h _ _ _ ⟨by simp only; omega, .inr (.inr (.inr ⟨sp, by simp only; omega,
      by simp only; omega⟩))⟩
  simp only [Plan.hollow, Plan.window] at wide
  omega

/-- A plate fits into both places of its chamber. -/
theorem plate_fits (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (s : Int)
    (hs : s = 0 ∨ s = 1) (x y z : Int) (h : Covers (D.plate i) (0, s, 0) x y z) :
    D.hollow x y z := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  simp only at h1 h2 h3 h4 h5
  exact .inl (by omega)

/-- A rod that is not spoiled fits into all four places of its window. -/
theorem rod_fits (D : Plan) (sound : D.Sound) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods)
    (good : ¬ D.spoiled r) (p q : Int) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1)
    (x y z : Int) (h : Covers (D.rod r) (p, 0, q) x y z) : D.hollow x y z := by
  obtain ⟨hz, h⟩ := h
  simp only [good, false_and, or_false] at hz h
  rcases h with h | h | ⟨arm, h⟩
  · have win : D.window x z := by
      unfold Plan.window
      omega
    have layers : y ≤ -2 ∨ (y = -1 ∨ y = 3 * (D.plates : Int) + 1) ∨
        (0 ≤ y ∧ y ≤ 3 * (D.plates : Int) ∧ y % 3 = 0) ∨
        (0 ≤ y ∧ y < 3 * (D.plates : Int) ∧ y % 3 ≠ 0) ∨ 3 * (D.plates : Int) + 2 ≤ y := by
      omega
    rcases layers with c | c | c | c | c
    · exact .inr (.inr (.inr (.inl ⟨c, by omega, win⟩)))
    · exact .inr (.inr (.inl ⟨c, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · exact .inr (.inl ⟨c.1, c.2.1, c.2.2, win⟩)
    · exact .inl ⟨c.1, c.2.1, c.2.2, by omega, by omega, by omega, by omega⟩
    · exact .inr (.inr (.inr (.inr ⟨c, by omega, win⟩)))
  · exact .inr (.inr (.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩))
  · have l := sound.layer _ _ arm
    simp only [Int.sub_zero] at l
    exact .inl ⟨l.1, l.2.1, l.2.2, by omega, by omega, by omega, by omega⟩

/-- Plates in different chambers never touch each other. -/
theorem plates_apart (D : Plan) (i j : Int) (ne : i ≠ j) (s t : Int) (hs : s = 0 ∨ s = 1)
    (ht : t = 0 ∨ t = 1) (x y z : Int) (h : Covers (D.plate i) (0, s, 0) x y z)
    (g : Covers (D.plate j) (0, t, 0) x y z) : False := by
  have a := h.1
  have b := g.1
  simp only at a b
  omega

/-- A cube of a rod lies at the height of the rod and between the walls of its own columns.
Outside the window and the end rooms it is a cube of an arm. -/
theorem rod_cube (D : Plan) (r : Int) (good : ¬ D.spoiled r) (p q : Int)
    (hp : p = 0 ∨ p = 1) (x y z : Int) (h : Covers (D.rod r) (p, 0, q) x y z) :
    z = q ∧ x / 8 = r ∧ x % 8 ≤ 5 ∧
      ((2 ≤ x % 8 ∧ x % 8 ≤ 3) ∨ (y = -1 ∨ y = 3 * D.plates + 1) ∨
        (D.arm r y ∧ (x % 8 = 0 → p = 0) ∧ (x % 8 = 5 → p = 1))) := by
  obtain ⟨hz, h⟩ := h
  simp only [good, false_and, or_false, Int.sub_zero] at hz h
  refine ⟨by omega, ?_⟩
  rcases h with h | h | ⟨arm, h⟩
  · exact ⟨by omega, by omega, .inl (by omega)⟩
  · exact ⟨by omega, by omega, .inr (.inl h.1)⟩
  · exact ⟨by omega, by omega, .inr (.inr ⟨arm, by omega, by omega⟩)⟩

/-- A cube of a plate in the columns of a rod that it knows is one of the cubes left
standing in the corners of the hole. -/
theorem plate_cube (D : Plan) (i s x y z : Int) (h : Covers (D.plate i) (0, s, 0) x y z)
    (x0 : 0 ≤ x) (xM : x < 8 * D.rods) (z0 : 0 ≤ z) (z1 : z ≤ 1) (x5 : x % 8 ≤ 5) :
    y = 3 * i + 1 + s ∧ (x % 8 ≤ 1 ∨ 4 ≤ x % 8) ∧ (D.named (x / 8) i →
      (x % 8 = 0 ∧ z = 0 ∧ D.stop (x / 8) 0 i) ∨ (x % 8 = 5 ∧ z = 0 ∧ D.stop (x / 8) 1 i) ∨
      ((x % 8 = 0 ∨ x % 8 = 5) ∧ z = 1 ∧ D.stop (x / 8) 2 i)) := by
  obtain ⟨hy, -, -, -, -, g⟩ := h
  simp only [Int.sub_zero] at hy g
  refine ⟨by omega, ?_⟩
  rcases g with g | g | g | g | g | g | g | g | g
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨g.1, fun n => absurd n g.2⟩
  · exact ⟨by omega, fun _ => .inl g⟩
  · exact ⟨by omega, fun _ => .inr (.inl g)⟩
  · exact ⟨by omega, fun _ => .inr (.inr g)⟩

/-- Rods in different windows never touch each other. -/
theorem rods_apart (D : Plan) (r s : Int) (ne : r ≠ s) (p q u v : Int) (hp : p = 0 ∨ p = 1)
    (hu : u = 0 ∨ u = 1) (rs : ¬ D.spoiled r) (ss : ¬ D.spoiled s) (x y z : Int)
    (h : Covers (D.rod r) (p, 0, q) x y z) (g : Covers (D.rod s) (u, 0, v) x y z) : False :=
  ne ((rod_cube D r rs p q hp x y z h).2.1.symm.trans (rod_cube D s ss u v hu x y z g).2.1)

/-- The choice that a rod uses in a place: number 2 in the upper places, and number 0 or 1
in the lower places. -/
def pick (p q : Int) : Nat := if q = 1 then 2 else if p = 1 then 1 else 0

/-- A rod and a plate share a cube exactly when the rod has arms in the layer of the plate
and the plate stops them at the choice that the rod uses. -/
theorem contact (D : Plan) (sound : D.Sound) (r i : Int) (r0 : 0 ≤ r) (rM : r < D.rods)
    (i0 : 0 ≤ i) (iN : i < D.plates) (good : ¬ D.spoiled r) (p q s : Int)
    (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hs : s = 0 ∨ s = 1) :
    (∃ x y z, Covers (D.rod r) (p, 0, q) x y z ∧ Covers (D.plate i) (0, s, 0) x y z) ↔
      D.arm r (3 * i + 1 + s) ∧ D.stop r (pick p q) i := by
  constructor
  · rintro ⟨x, y, z, h, g⟩
    obtain ⟨hz, hx, x5, h⟩ := rod_cube D r good p q hp x y z h
    obtain ⟨hy, side, g⟩ := plate_cube D i s x y z g (by omega) (by omega) (by omega)
      (by omega) x5
    rcases h with h | h | ⟨arm, left, right⟩
    · omega
    · omega
    · rw [hy] at arm
      rw [hx] at g
      refine ⟨arm, ?_⟩
      rcases g (sound.hole r i s hs arm) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨-, b, c⟩
      · have : pick p q = 0 := by
          unfold pick
          rw [if_neg (by omega), if_neg (by omega)]
        exact this ▸ c
      · have : pick p q = 1 := by
          unfold pick
          rw [if_neg (by omega), if_pos (by omega)]
        exact this ▸ c
      · have : pick p q = 2 := by
          unfold pick
          rw [if_pos (by omega)]
        exact this ▸ c
  · rintro ⟨arm, stop⟩
    have hr0 : (8 * r) / 8 = r := by omega
    have hr5 : (8 * r + 5) / 8 = r := by omega
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · refine ⟨8 * r, 3 * i + 1 + s, 0, ⟨by simp only; omega, .inr (.inr (.inl ⟨?_, ?_⟩))⟩,
        by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, ?_⟩
      · simpa only [Int.sub_zero] using arm
      · simp only; omega
      · simp only [Int.sub_zero, hr0]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, trivial, stop⟩))))))
    · refine ⟨8 * r, 3 * i + 1 + s, 1, ⟨by simp only; omega, .inr (.inr (.inl ⟨?_, ?_⟩))⟩,
        by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, ?_⟩
      · simpa only [Int.sub_zero] using arm
      · simp only; omega
      · simp only [Int.sub_zero, hr0]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, trivial, stop⟩)))))))
    · refine ⟨8 * r + 5, 3 * i + 1 + s, 0, ⟨by simp only; omega, .inr (.inr (.inl ⟨?_, ?_⟩))⟩,
        by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, ?_⟩
      · simpa only [Int.sub_zero] using arm
      · simp only; omega
      · simp only [Int.sub_zero, hr5]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, trivial, stop⟩)))))))
    · refine ⟨8 * r + 5, 3 * i + 1 + s, 1, ⟨by simp only; omega, .inr (.inr (.inl ⟨?_, ?_⟩))⟩,
        by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega, ?_⟩
      · simpa only [Int.sub_zero] using arm
      · simp only; omega
      · simp only [Int.sub_zero, hr5]
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, trivial, stop⟩)))))))

/-! ### The places that a rule allows -/

/-- The choice that a rod uses when its two coordinates are the two bits. -/
def use (w : Bool × Bool) : Nat := if w.2 then 2 else if w.1 then 1 else 0

theorem pick_bit (w : Bool × Bool) : pick (bit w.1) (bit w.2) = use w := by
  obtain ⟨p, q⟩ := w
  cases p <;> cases q <;> rfl

theorem use_le (w : Bool × Bool) : use w ≤ 2 := by
  obtain ⟨p, q⟩ := w
  cases p <;> cases q <;> decide

/-- The rod of rule `c` may be in place `w` when the pieces are in position `s`. The rod
looks at one choice of the rule in every place, and this choice has to be met. A rule that
names a piece in both positions always holds, and its rod is free. -/
def Allowed (c : Rule I) (s : I → Bool) (w : Bool × Bool) : Prop :=
  c ≠ [] ∧ (Sharp c → ∃ l, choice c (use w) = some l ∧ s l.1 = l.2)

theorem choice_mem {c : Rule I} {k : Nat} {l : I × Bool} (h : choice c k = some l) : l ∈ c := by
  have := List.get?_mem h
  simpa using this

theorem choice_some {c : Rule I} (ne : c ≠ []) {k : Nat} (hk : k ≤ 2) :
    ∃ l, choice c k = some l := by
  have long : k < (c ++ c ++ c).length := by
    have : 0 < c.length := List.length_pos.mpr ne
    simp only [List.length_append]
    omega
  exact ⟨_, List.get?_eq_get long⟩

theorem choice_all {c : Rule I} (small : c.length ≤ 3) {l : I × Bool} (h : l ∈ c) :
    choice c 0 = some l ∨ choice c 1 = some l ∨ choice c 2 = some l := by
  match c, small, h with
  | [a], _, h =>
    simp only [List.mem_singleton] at h
    exact .inl (by rw [h]; rfl)
  | [a, b], _, h =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (.inl (by rw [h]; rfl))
  | [a, b, d], _, h =>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr (.inl (by rw [h]; rfl))
    · exact .inr (.inr (by rw [h]; rfl))
  | _ :: _ :: _ :: _ :: _, small, _ =>
    simp only [List.length_cons] at small
    omega

theorem choice_use {c : Rule I} (small : c.length ≤ 3) {l : I × Bool} (h : l ∈ c) :
    ∃ w, choice c (use w) = some l := by
  rcases choice_all small h with h | h | h
  · exact ⟨(false, false), h⟩
  · exact ⟨(true, false), h⟩
  · exact ⟨(false, true), h⟩

/-- If the rod has a place, then the rule holds. -/
theorem allowed_holds {c : Rule I} {s : I → Bool} {w : Bool × Bool} (h : Allowed c s w) :
    Holds c s := by
  by_cases sharp : Sharp c
  · obtain ⟨l, hl, e⟩ := h.2 sharp
    exact ⟨l, choice_mem hl, e⟩
  · refine Classical.byContradiction fun no => sharp fun i yes' no' => no ?_
    cases e : s i
    · exact ⟨_, no', e⟩
    · exact ⟨_, yes', e⟩

/-- If the rule holds, then the rod has a place. -/
theorem holds_allowed {c : Rule I} (small : c.length ≤ 3) {s : I → Bool} (h : Holds c s) :
    ∃ w, Allowed c s w := by
  obtain ⟨l, hl, e⟩ := h
  obtain ⟨w, hw⟩ := choice_use small hl
  exact ⟨w, List.ne_nil_of_mem hl, fun _ => ⟨l, hw, e⟩⟩

/-- If one piece changes and the rule holds before and after the change, then the rod has a
place that is allowed before and after the change. -/
theorem allowed_shared {c : Rule I} (small : c.length ≤ 3) {s t : I → Bool} (move : OneMove s t)
    (hs : Holds c s) (ht : Holds c t) : ∃ w, Allowed c s w ∧ Allowed c t w := by
  by_cases sharp : Sharp c
  · have both : ∃ l, l ∈ c ∧ s l.1 = l.2 ∧ t l.1 = l.2 := by
      obtain ⟨i, change, rest⟩ := move
      obtain ⟨l, hl, e⟩ := hs
      obtain ⟨m, hm, f⟩ := ht
      by_cases li : l.1 = i
      · by_cases mi : m.1 = i
        · exfalso
          obtain ⟨_, a⟩ := l
          obtain ⟨_, b⟩ := m
          simp only at li mi e f
          subst li
          subst mi
          rw [e, f] at change
          cases a <;> cases b
          · exact change rfl
          · exact sharp _ hm hl
          · exact sharp _ hl hm
          · exact change rfl
        · exact ⟨m, hm, by rw [← rest _ mi, f], f⟩
      · exact ⟨l, hl, e, by rw [rest _ li, e]⟩
    obtain ⟨l, hl, e, f⟩ := both
    obtain ⟨w, hw⟩ := choice_use small hl
    have ne := List.ne_nil_of_mem hl
    exact ⟨w, ⟨ne, fun _ => ⟨l, hw, e⟩⟩, ⟨ne, fun _ => ⟨l, hw, f⟩⟩⟩
  · obtain ⟨l, hl, -⟩ := hs
    have ne := List.ne_nil_of_mem hl
    exact ⟨(false, false), ⟨ne, fun h => absurd h sharp⟩, ⟨ne, fun h => absurd h sharp⟩⟩

/-- One of the two bits changes. -/
def Hop (w v : Bool × Bool) : Prop := (v.1 ≠ w.1 ∧ v.2 = w.2) ∨ (v.1 = w.1 ∧ v.2 ≠ w.2)

/-- A walk through places that satisfy `A`. -/
inductive Walk (A : Bool × Bool → Prop) (w : Bool × Bool) : Bool × Bool → Prop
  | stay : A w → Walk A w w
  | hop {u v} : Walk A w u → Hop u v → A v → Walk A w v

/-- While the pieces stand still, the rod can walk between any two allowed places. -/
theorem allowed_joined {c : Rule I} {s : I → Bool} {w v : Bool × Bool} (hw : Allowed c s w)
    (hv : Allowed c s v) : Walk (Allowed c s) w v := by
  obtain ⟨p, q⟩ := w
  obtain ⟨p', q'⟩ := v
  have upper : ∀ a b, Allowed c s (a, true) → Allowed c s (b, true) := fun _ _ h => h
  by_cases hp : p' = p
  · by_cases hq : q' = q
    · subst hp
      subst hq
      exact .stay hw
    · exact .hop (.stay hw) (.inr ⟨hp, hq⟩) hv
  · by_cases hq : q' = q
    · exact .hop (.stay hw) (.inl ⟨hp, hq⟩) hv
    · cases q
      · have : q' = true := by simpa using hq
        subst this
        have first : Walk (Allowed c s) (p, false) (p, true) :=
          .hop (.stay hw) (.inr ⟨rfl, hq⟩) (upper p' p hv)
        exact .hop first (.inl ⟨hp, rfl⟩) hv
      · have first : Walk (Allowed c s) (p, true) (p', true) :=
          .hop (.stay hw) (.inl ⟨hp, rfl⟩) (upper p p' hw)
        exact .hop first (.inr ⟨rfl, hq⟩) hv

/-! ### The full arrangements -/

theorem nth_small {F : List (Rule I)} (small : ∀ c, c ∈ F → c.length ≤ 3) (r : Int) :
    (nth F r).length ≤ 3 := by
  show ((F.get? r.toNat).getD []).length ≤ 3
  cases e : F.get? r.toNat with
  | none => exact Nat.zero_le _
  | some c => exact small c (List.get?_mem e)

/-- The arms of a choice lie in the layer where the plate of its piece is wrong. -/
theorem layer_iff (m n : Nat) (a b : Bool) :
    3 * (m : Int) + 1 + bit a = 3 * n + (if b then 1 else 2) ↔ m = n ∧ b ≠ a := by
  cases a <;> cases b <;> simp [bit] <;> omega

theorem plan_sound {code : I → Nat} {N : Nat} (lt : ∀ i, code i < N) {F : List (Rule I)}
    (small : ∀ c, c ∈ F → c.length ≤ 3) : (plan code N F).Sound := by
  constructor
  · rintro r y ⟨-, l, -, hy⟩
    have := lt l.1
    simp only [plan]
    split at hy <;> omega
  · rintro r i s hs ⟨-, l, hl, hy⟩
    have hi : (code l.1 : Int) = i := by split at hy <;> omega
    rcases choice_all (nth_small small r) hl with h | h | h
    · exact .inl ⟨l, h, hi⟩
    · exact .inr (.inl ⟨l, h, hi⟩)
    · exact .inr (.inr ⟨l, h, hi⟩)

/-- A rod is free of all plates exactly in the places that its rule allows. -/
theorem free_iff {code : I → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    {F : List (Rule I)} {r : Int} {s : I → Bool} {w : Bool × Bool} (ne : nth F r ≠ []) :
    Allowed (nth F r) s w ↔ ∀ j, ¬ ((plan code N F).arm r (3 * code j + 1 + bit (s j)) ∧
      (plan code N F).stop r (use w) (code j)) := by
  constructor
  · rintro ⟨-, h⟩ j ⟨⟨sharp, l, hl, hy⟩, m, hm, mj⟩
    obtain ⟨k, hk, e⟩ := h sharp
    have km : k = m := Option.some.inj (hk.symm.trans hm)
    subst km
    have hk := choice_mem hk
    obtain ⟨jl, wrong⟩ := (layer_iff _ _ _ _).mp hy
    have mj := inj _ _ (Int.ofNat.inj mj)
    have lj := inj _ _ jl
    obtain ⟨_, a⟩ := k
    obtain ⟨_, b⟩ := l
    simp only at mj lj e wrong
    subst mj
    subst lj
    rw [e] at wrong
    cases a <;> cases b
    · exact wrong rfl
    · exact sharp _ hl hk
    · exact sharp _ hk hl
    · exact wrong rfl
  · intro free
    refine ⟨ne, fun sharp => ?_⟩
    obtain ⟨l, hl⟩ := choice_some ne (use_le w)
    exact ⟨l, hl, Classical.byContradiction fun wrong => free l.1
      ⟨⟨sharp, l, choice_mem hl, (layer_iff _ _ _ _).mpr ⟨rfl, fun e => wrong e.symm⟩⟩,
        l, hl, rfl⟩⟩

/-- The arrangement that belongs to a position of the plates and a place of every rod. -/
def place {m : Nat} (s : I → Bool) (w : Fin m → Bool × Bool) : I ⊕ Fin m → Place
  | .inl i => (0, bit (s i), 0)
  | .inr r => (bit (w r).1, 0, bit (w r).2)

theorem bit_or (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp [bit] at h ⊢

theorem bit_of {d : Int} (h : d = 0 ∨ d = 1) : d = bit (decide (d = 1)) := by
  rcases h with rfl | rfl <;> rfl

theorem nth_get (F : List (Rule I)) (r : Fin F.length) : nth F (r.val : Int) = F.get r := by
  show (F.get? r.val).getD [] = F.get r
  rw [List.get?_eq_get r.isLt]
  rfl

/-- The full arrangements of the box are known. Every plate is in one of its two places,
every rod is in one of its four places, and every rule allows the place of its rod. -/
theorem fits_iff {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    (a : (V ⊕ H) ⊕ Fin F.length → Place) :
    (build code N F).Fits a ↔
      ∃ s w, a = place s w ∧ ∀ r : Fin F.length, Allowed (F.get r) s (w r) := by
  have sound := plan_sound lt small
  have touch := contact (plan code N F) sound
  constructor
  · intro fits
    have hp : ∀ i, (a (.inl i)).1 = 0 ∧ ((a (.inl i)).2.1 = 0 ∨ (a (.inl i)).2.1 = 1) ∧
        (a (.inl i)).2.2 = 0 := fun i =>
      plate_place (plan code N F) (code i) (by omega) (Int.ofNat_lt.mpr (lt i)) _
        (fits.inside (.inl i))
    have hr : ∀ r : Fin F.length, ((a (.inr r)).1 = 0 ∨ (a (.inr r)).1 = 1) ∧
        (a (.inr r)).2.1 = 0 ∧ ((a (.inr r)).2.2 = 0 ∨ (a (.inr r)).2.2 = 1) ∧
        ¬ (plan code N F).spoiled r.val := fun r =>
      rod_place (plan code N F) r.val (by omega) (Int.ofNat_lt.mpr r.isLt) _
        (fits.inside (.inr r))
    have shape : a = place (fun i => decide ((a (.inl i)).2.1 = 1))
        (fun r => (decide ((a (.inr r)).1 = 1), decide ((a (.inr r)).2.2 = 1))) := by
      funext p
      cases p with
      | inl i =>
        obtain ⟨h1, h2, h3⟩ := hp i
        exact Prod.ext h1 (Prod.ext (bit_of h2) h3)
      | inr r =>
        obtain ⟨h1, h2, h3, -⟩ := hr r
        exact Prod.ext (bit_of h1) (Prod.ext h2 (bit_of h3))
    refine ⟨_, _, shape, fun r => ?_⟩
    have good := (hr r).2.2.2
    rw [← nth_get]
    refine (free_iff inj (N := N) good).mpr fun j hit => ?_
    rw [← pick_bit] at hit
    obtain ⟨x, y, z, h, g⟩ := (touch r.val (code j) (by omega) (Int.ofNat_lt.mpr r.isLt)
      (by omega) (Int.ofNat_lt.mpr (lt j)) good _ _ _ (bit_or _) (bit_or _) (bit_or _)).mpr hit
    refine fits.apart (.inr r) (.inl j) (by simp) x y z ?_ ?_
    · rw [shape]
      exact h
    · rw [shape]
      exact g
  · rintro ⟨s, w, rfl, ok⟩
    have good : ∀ r : Fin F.length, ¬ (plan code N F).spoiled r.val := fun r empty =>
      (ok r).1 (nth_get F r ▸ empty)
    have free : ∀ (r : Fin F.length) (j : V ⊕ H) (x y z : Int),
        Covers ((plan code N F).rod r.val) (bit (w r).1, 0, bit (w r).2) x y z →
        Covers ((plan code N F).plate (code j)) (0, bit (s j), 0) x y z → False := by
      intro r j x y z h g
      have hit := (touch r.val (code j) (by omega) (Int.ofNat_lt.mpr r.isLt)
        (by omega) (Int.ofNat_lt.mpr (lt j)) (good r) _ _ _ (bit_or _) (bit_or _)
        (bit_or _)).mp ⟨x, y, z, h, g⟩
      rw [pick_bit] at hit
      have ok' := ok r
      rw [← nth_get] at ok'
      exact (free_iff inj (N := N) (good r)).mp ok' j hit
    constructor
    · intro p x y z h
      cases p with
      | inl i =>
        exact plate_fits (plan code N F) (code i) (by omega) (Int.ofNat_lt.mpr (lt i)) _
          (bit_or _) x y z h
      | inr r =>
        exact rod_fits (plan code N F) sound r.val (by omega) (Int.ofNat_lt.mpr r.isLt)
          (good r) _ _ (bit_or _) (bit_or _) x y z h
    · intro p q ne x y z h g
      cases p with
      | inl i =>
        cases q with
        | inl j =>
          exact plates_apart (plan code N F) (code i) (code j)
            (fun e => ne (congrArg Sum.inl (inj _ _ (Int.ofNat.inj e)))) _ _
            (bit_or _) (bit_or _) x y z h g
        | inr r => exact free r i x y z g h
      | inr r =>
        cases q with
        | inl j => exact free r j x y z h g
        | inr t =>
          exact rods_apart (plan code N F) r.val t.val
            (fun e => ne (congrArg Sum.inr (Fin.ext (Int.ofNat.inj e)))) _ _ _ _
            (bit_or _) (bit_or _) (good r) (good t) x y z h g

/-! ### Playing with plates and rods -/

theorem Box.Play.trans {B : Box V} {a b c : B.Part → Place} {k m : Nat} (p : B.Play a k b)
    (q : B.Play b m c) : B.Play a (k + m) c := by
  induction q with
  | stay _ => exact p
  | hidden _ other move ok ih => exact .hidden ih other move ok
  | visible _ move ok ih => exact .visible ih move ok

theorem bit_step {a b : Bool} (h : b ≠ a) : bit b = bit a + 1 ∨ bit b = bit a - 1 := by
  cases a <;> cases b
  · exact absurd rfl h
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd rfl h

/-- Every rule allows the place of its rod. -/
def Seated (F : List (Rule I)) (s : I → Bool) (w : Fin F.length → Bool × Bool) : Prop :=
  ∀ r, Allowed (F.get r) s (w r)

theorem seated_meets {F : List (Rule I)} {s : I → Bool} {w : Fin F.length → Bool × Bool}
    (h : Seated F s w) : Meets F s := by
  intro c hc
  obtain ⟨r, hr⟩ := List.get_of_mem hc
  exact hr ▸ allowed_holds (h r)

theorem meets_seated {F : List (Rule I)} (small : ∀ c, c ∈ F → c.length ≤ 3) {s : I → Bool}
    (h : Meets F s) : ∃ w, Seated F s w := by
  have each : ∀ r : Fin F.length, ∃ v, Allowed (F.get r) s v := fun r =>
    holds_allowed (small _ (List.get_mem F r.val r.isLt)) (h _ (List.get_mem F r.val r.isLt))
  exact ⟨fun r => Classical.choose (each r), fun r => Classical.choose_spec (each r)⟩

/-- All rods together have places that suit both ends of a legal move of one plate. -/
theorem seated_shared {F : List (Rule I)} (small : ∀ c, c ∈ F → c.length ≤ 3) {s t : I → Bool}
    (move : OneMove s t) (hs : Meets F s) (ht : Meets F t) :
    ∃ w, Seated F s w ∧ Seated F t w := by
  have each : ∀ r : Fin F.length, ∃ v, Allowed (F.get r) s v ∧ Allowed (F.get r) t v := fun r =>
    allowed_shared (small _ (List.get_mem F r.val r.isLt)) move
      (hs _ (List.get_mem F r.val r.isLt)) (ht _ (List.get_mem F r.val r.isLt))
  exact ⟨fun r => Classical.choose (each r), fun r => (Classical.choose_spec (each r)).1,
    fun r => (Classical.choose_spec (each r)).2⟩

/-- Rod `r` goes to the place `v`. -/
def put {m : Nat} (w : Fin m → Bool × Bool) (r : Fin m) (v : Bool × Bool) :
    Fin m → Bool × Bool :=
  fun t => if t = r then v else w t

theorem put_same {m : Nat} (w : Fin m → Bool × Bool) (r : Fin m) (v : Bool × Bool) :
    put w r v r = v := if_pos rfl

theorem put_other {m : Nat} (w : Fin m → Bool × Bool) {r t : Fin m} (v : Bool × Bool)
    (ne : t ≠ r) : put w r v t = w t := if_neg ne

theorem hop_near {u v : Bool × Bool} (h : Hop u v) :
    Near (bit u.1, 0, bit u.2) (bit v.1, 0, bit v.2) := by
  rcases h with ⟨h, e⟩ | ⟨e, h⟩
  · exact .inl ⟨bit_step h, rfl, by rw [e]⟩
  · exact .inr (.inr ⟨by rw [e], rfl, bit_step h⟩)

section play

variable {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
  (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
include inj lt small

/-- One rod walks while everything else stands still. -/
theorem rod_walk {s : V ⊕ H → Bool} {w : Fin F.length → Bool × Bool} (ok : Seated F s w)
    (r : Fin F.length) {v : Bool × Bool} (walk : Walk (Allowed (F.get r) s) (w r) v) :
    (build code N F).Play (place s w) 0 (place s (put w r v)) ∧ Seated F s (put w r v) := by
  have seat : ∀ u, Allowed (F.get r) s u → Seated F s (put w r u) := by
    intro u hu t
    by_cases e : t = r
    · subst e
      rw [put_same]
      exact hu
    · rw [put_other _ _ e]
      exact ok t
  have fits : ∀ u, Allowed (F.get r) s u → (build code N F).Fits (place s (put w r u)) :=
    fun u hu => (fits_iff inj lt small _).mpr ⟨s, _, rfl, seat u hu⟩
  induction walk with
  | stay h =>
    have same : put w r (w r) = w := by
      funext t
      by_cases e : t = r
      · subst e
        exact put_same _ _ _
      · exact put_other _ _ e
    refine ⟨?_, seat _ h⟩
    have := fits _ h
    rw [same] at this ⊢
    exact .stay this
  | @hop u v _ hop hv ih =>
    refine ⟨.hidden (p := .inr r) ih.1 (fun _ => by simp [build]) ⟨?_, ?_⟩ (fits v hv), seat _ hv⟩
    · show Near (bit (put w r u r).1, 0, bit (put w r u r).2)
        (bit (put w r v r).1, 0, bit (put w r v r).2)
      rw [put_same, put_same]
      exact hop_near hop
    · intro q hq
      cases q with
      | inl _ => rfl
      | inr t =>
        have ne : t ≠ r := fun e => hq (congrArg Sum.inr e)
        show (bit (put w r v t).1, 0, bit (put w r v t).2) =
          (bit (put w r u t).1, (0 : Int), bit (put w r u t).2)
        rw [put_other _ _ ne, put_other _ _ ne]

/-- While the plates stand still, the rods can go from any allowed places to any others. -/
theorem rods_joined {s : V ⊕ H → Bool} {w w' : Fin F.length → Bool × Bool} (ok : Seated F s w)
    (ok' : Seated F s w') : (build code N F).Play (place s w) 0 (place s w') := by
  have part : ∀ k, k ≤ F.length → ∃ u, (∀ r : Fin F.length, u r = if r.val < k then w' r else w r) ∧
      Seated F s u ∧ (build code N F).Play (place s w) 0 (place s u) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨w, fun r => by simp, ok, .stay ((fits_iff inj lt small _).mpr ⟨s, _, rfl, ok⟩)⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, hu, seated, play⟩ := ih (by omega)
      have walk := allowed_joined (seated ⟨k, hk⟩) (ok' ⟨k, hk⟩)
      obtain ⟨more, seated'⟩ := rod_walk inj lt small seated ⟨k, hk⟩ walk
      refine ⟨_, fun r => ?_, seated', play.trans more⟩
      by_cases e : r = ⟨k, hk⟩
      · subst e
        rw [put_same, if_pos (by simp only; omega)]
      · have ne : r.val ≠ k := fun h => e (Fin.ext h)
        rw [put_other _ _ e, hu]
        by_cases less : r.val < k
        · rw [if_pos less, if_pos (by omega)]
        · rw [if_neg less, if_neg (by omega)]
  obtain ⟨u, hu, -, play⟩ := part F.length (Nat.le_refl _)
  have : u = w' := by
    funext r
    rw [hu, if_pos r.isLt]
  exact this ▸ play

end play

theorem join_parts (s : V ⊕ H → Bool) : s = join (fun v => s (.inl v)) (fun e => s (.inr e)) := by
  funext i
  cases i <;> rfl

theorem place_pieces {m : Nat} {s t : I → Bool} {w u : Fin m → Bool × Bool}
    (h : place s w = place t u) : s = t := by
  funext i
  have : (0, bit (s i), 0) = ((0, bit (t i), 0) : Place) := congrFun h (.inl i)
  exact bit_inj (congrArg (fun d : Place => d.2.1) this)

/-- A slide of a plate changes the position of its piece and nothing else. -/
theorem slide_plate {m : Nat} {s t : I → Bool} {w u : Fin m → Bool × Bool} {i : I}
    (h : Slide (.inl i) (place s w) (place t u)) : t i ≠ s i ∧ ∀ j, j ≠ i → t j = s j := by
  refine ⟨fun e => ?_, fun j ne => ?_⟩
  · have near : Near (0, bit (s i), 0) (0, bit (t i), 0) := h.1
    rw [e] at near
    simp only [Near] at near
    omega
  · have : (0, bit (t j), 0) = ((0, bit (s j), 0) : Place) :=
      h.2 (.inl j) (fun e => ne (Sum.inl.inj e))
    exact bit_inj (congrArg (fun d : Place => d.2.1) this)

/-- A slide of a rod does not change the position of any piece. -/
theorem slide_rod {m : Nat} {s t : I → Bool} {w u : Fin m → Bool × Bool} {r : Fin m}
    (h : Slide (.inr r) (place s w) (place t u)) : t = s := by
  funext j
  have : (0, bit (t j), 0) = ((0, bit (s j), 0) : Place) := h.2 (.inl j) (by simp)
  exact bit_inj (congrArg (fun d : Place => d.2.1) this)

/-- A plate slides when its piece changes and the rods stand still. -/
theorem plate_slides {m : Nat} {s t : I → Bool} (w : Fin m → Bool × Bool) {i : I}
    (change : t i ≠ s i) (rest : ∀ j, j ≠ i → t j = s j) :
    Slide (.inl i) (place s w) (place t w) := by
  refine ⟨.inr (.inl ⟨rfl, bit_step change, rfl⟩), fun q hq => ?_⟩
  cases q with
  | inl j =>
    show (0, bit (t j), 0) = ((0, bit (s j), 0) : Place)
    rw [rest j fun e => hq (congrArg Sum.inl e)]
  | inr _ => rfl

section play

variable {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
  (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
include inj lt small

/-- Every play with the box is a play with the rules. -/
theorem play_rules {a b : (V ⊕ H) ⊕ Fin F.length → Place} {k : Nat}
    (p : (build code N F).Play a k b) {x : V → Bool} {h : H → Bool}
    {w : Fin F.length → Bool × Bool} (ha : a = place (join x h) w) :
    ∃ y g u, b = place (join y g) u ∧ Play (Written F) x h k y g := by
  have known := fits_iff inj lt small
  have written : ∀ {y g u}, (build code N F).Fits (place (join y g) u) → Written F y g := by
    intro y g u fits
    obtain ⟨s, u', e, ok⟩ := (known _).mp fits
    rw [Written, place_pieces e]
    exact seated_meets ok
  induction p with
  | stay fits =>
    subst ha
    exact ⟨x, h, w, rfl, .stay (written fits)⟩
  | @hidden k b c p _ other move fits ih =>
    obtain ⟨y, g, u, rfl, play⟩ := ih
    obtain ⟨t, u', rfl, -⟩ := (known _).mp fits
    rw [join_parts t] at move fits ⊢
    refine ⟨_, _, _, rfl, ?_⟩
    cases p with
    | inl i =>
      cases i with
      | inl v => exact absurd rfl (other v)
      | inr e =>
        obtain ⟨change, rest⟩ := slide_plate move
        have hy : (fun v => t (.inl v)) = y := funext fun v => rest (.inl v) (by simp)
        have := written fits
        rw [hy] at this ⊢
        exact .hidden play ⟨e, change, fun j ne => rest (.inr j) (by simpa using ne)⟩ this
    | inr r =>
      have same := slide_rod move
      have hy : (fun v => t (.inl v)) = y := funext fun v => congrFun same (.inl v)
      have hg : (fun e => t (.inr e)) = g := funext fun e => congrFun same (.inr e)
      rw [hy, hg]
      exact play
  | @visible k b c v _ move fits ih =>
    obtain ⟨y, g, u, rfl, play⟩ := ih
    obtain ⟨t, u', rfl, -⟩ := (known _).mp fits
    rw [join_parts t] at move fits ⊢
    refine ⟨_, _, _, rfl, ?_⟩
    obtain ⟨change, rest⟩ := slide_plate move
    have hg : (fun e => t (.inr e)) = g := funext fun e => rest (.inr e) (by simp)
    have := written fits
    rw [hg] at this ⊢
    exact .visible play ⟨v, change, fun j ne => rest (.inl j) (by simpa using ne)⟩ this

/-- Every play with the rules can be played with the box. It starts and ends at any places
of the rods that the rules allow. -/
theorem rules_play {x : V → Bool} {h : H → Bool} {k : Nat} {y : V → Bool} {g : H → Bool}
    (p : Play (Written F) x h k y g) {w : Fin F.length → Bool × Bool}
    (start : Seated F (join x h) w) {u : Fin F.length → Bool × Bool}
    (finish : Seated F (join y g) u) :
    (build code N F).Play (place (join x h) w) k (place (join y g) u) := by
  have fits : ∀ {s : V ⊕ H → Bool} {u : Fin F.length → Bool × Bool}, Seated F s u →
      (build code N F).Fits (place s u) := fun ok => (fits_iff inj lt small _).mpr ⟨_, _, rfl, ok⟩
  induction p generalizing u with
  | stay _ => exact rods_joined inj lt small start finish
  | @hidden k y g g' before move ok ih =>
    obtain ⟨e, change, rest⟩ := move
    have change' : join y g' (.inr e) ≠ join y g (.inr e) := change
    have rest' : ∀ j, j ≠ .inr e → join y g' j = join y g j := by
      intro j ne
      cases j with
      | inl v => rfl
      | inr i => exact rest i fun same => ne (congrArg Sum.inr same)
    obtain ⟨m, here, there⟩ := seated_shared small ⟨_, change', rest'⟩ before.finish ok
    have := Box.Play.hidden (B := build code N F) (p := Sum.inl (Sum.inr e)) (ih here)
      (fun v => by simp [build]) (plate_slides m change' rest') (fits there)
    exact this.trans (rods_joined inj lt small there finish)
  | @visible k y g z before move ok ih =>
    obtain ⟨v, change, rest⟩ := move
    have change' : join z g (.inl v) ≠ join y g (.inl v) := change
    have rest' : ∀ j, j ≠ .inl v → join z g j = join y g j := by
      intro j ne
      cases j with
      | inl i => exact rest i fun same => ne (congrArg Sum.inl same)
      | inr e => rfl
    obtain ⟨m, here, there⟩ := seated_shared small ⟨_, change', rest'⟩ before.finish ok
    have := Box.Play.visible (B := build code N F) (v := v) (ih here)
      (plate_slides m change' rest') (fits there)
    exact this.trans (rods_joined inj lt small there finish)

/-- The box of a list of short rules is the same puzzle as the list. -/
theorem build_same {R : (V → Bool) → Prop} (same : SamePuzzle R (Written F)) :
    (build code N F).Same R := by
  have known := fits_iff inj lt small
  have reads : ∀ {x x' : V → Bool} {h : H → Bool} {w : Fin F.length → Bool × Bool},
      (build code N F).Reads (place (join x h) w) x' → x' = x := by
    intro x x' h w r
    funext v
    have : (0, bit (x v), 0) = ((0, bit (x' v), 0) : Place) := r v
    exact (bit_inj (congrArg (fun d : Place => d.2.1) this)).symm
  constructor
  · intro a fits
    obtain ⟨s, w, rfl, -⟩ := (known a).mp fits
    exact ⟨fun v => s (.inl v), fun v => rfl⟩
  · intro x
    rw [same.positions]
    constructor
    · rintro ⟨h, legal⟩
      obtain ⟨w, ok⟩ := meets_seated small legal
      exact ⟨place (join x h) w, (known _).mpr ⟨_, _, rfl, ok⟩, fun v => rfl⟩
    · rintro ⟨a, fits, shows⟩
      obtain ⟨s, w, rfl, ok⟩ := (known a).mp fits
      rw [join_parts s] at shows ok
      have := reads shows
      subst this
      exact ⟨_, seated_meets ok⟩
  · intro k a b x y fa fb ra rb
    obtain ⟨s, w, rfl, oka⟩ := (known a).mp fa
    obtain ⟨t, u, rfl, okb⟩ := (known b).mp fb
    rw [join_parts s] at ra oka ⊢
    rw [join_parts t] at rb okb ⊢
    have ex := reads ra
    have ey := reads rb
    subst ex
    subst ey
    rw [← same.solutions k _ _ _ _ (seated_meets oka) (seated_meets okb)]
    constructor
    · intro p
      obtain ⟨y, g, u', e, play⟩ := play_rules inj lt small p rfl
      have e := place_pieces e
      have ey : (fun v => t (.inl v)) = y := funext fun v => congrFun e (.inl v)
      have eg : (fun i => t (.inr i)) = g := funext fun i => congrFun e (.inr i)
      rw [ey, eg]
      exact play
    · intro p
      exact rules_play inj lt small p oka okb

end play

/-! ### Several parts at once -/

/-- The parts in `S` slide together by one cube along one axis. The other parts stay. -/
def Push (S : P → Prop) (a b : P → Place) : Prop :=
  ∃ d : Place, Near (0, 0, 0) d ∧
    (∀ p, S p → b p = ((a p).1 + d.1, (a p).2.1 + d.2.1, (a p).2.2 + d.2.2)) ∧
    ∀ p, ¬ S p → b p = a p

/-- Exactly `m` members of `V` satisfy `Q`. -/
def Count (Q : V → Prop) (m : Nat) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.length = m ∧ ∀ v, v ∈ l ↔ Q v

/-- Playing with the box when several parts may slide at once. A step with `m` shown parts
counts as `m` visible slides. -/
inductive Box.Pushes (B : Box V) (a : B.Part → Place) : Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → B.Pushes a 0 a
  | push {k m b c} (S : B.Part → Prop) : B.Pushes a k b → Push S b c →
      Count (fun v => S (B.shown v)) m → B.Fits c → B.Pushes a (k + m) c

theorem Box.Play.finish {B : Box V} {a b : B.Part → Place} {k : Nat} (p : B.Play a k b) :
    B.Fits b := by
  cases p <;> assumption

theorem slide_push {p : P} {a b : P → Place} (h : Slide p a b) : Push (· = p) a b := by
  refine ⟨((b p).1 - (a p).1, (b p).2.1 - (a p).2.1, (b p).2.2 - (a p).2.2), ?_, ?_, h.2⟩
  · have near := h.1
    unfold Near at near ⊢
    simp only
    omega
  · rintro q rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- Sliding one part is a push of one part. -/
theorem play_pushes {B : Box V} (single : ∀ u v, B.shown u = B.shown v → u = v)
    {a b : B.Part → Place} {k : Nat} (p : B.Play a k b) : B.Pushes a k b := by
  induction p with
  | stay h => exact .stay h
  | hidden _ other move ok ih =>
    exact .push (m := 0) _ ih (slide_push move)
      ⟨[], .nil, rfl, fun v => ⟨fun h => absurd h (List.not_mem_nil _), fun h => absurd h (other v)⟩⟩ ok
  | @visible k b c v _ move ok ih =>
    exact .push (m := 1) _ ih (slide_push move)
      ⟨[v], by simp, rfl, fun u => ⟨fun h => by rw [List.mem_singleton.mp h],
        fun h => List.mem_singleton.mpr (single u v h)⟩⟩ ok

/-- A push moves plates or rods, but never both. The plates in the group are those that
change their position. -/
theorem push_plates {m : Nat} {s t : I → Bool} {w u : Fin m → Bool × Bool}
    {S : I ⊕ Fin m → Prop} (h : Push S (place s w) (place t u)) :
    (∀ i, S (.inl i) ↔ t i ≠ s i) ∧ (u = w ∨ t = s) := by
  obtain ⟨d, near, go, rest⟩ := h
  have plate : ∀ i, S (.inl i) → d.1 = 0 ∧ d.2.2 = 0 ∧ bit (t i) = bit (s i) + d.2.1 := by
    intro i hi
    have e : ((0, bit (t i), 0) : Place) = (0 + d.1, bit (s i) + d.2.1, 0 + d.2.2) := go _ hi
    have e1 : (0 : Int) = 0 + d.1 := congrArg (fun c : Place => c.1) e
    have e2 : bit (t i) = bit (s i) + d.2.1 := congrArg (fun c : Place => c.2.1) e
    have e3 : (0 : Int) = 0 + d.2.2 := congrArg (fun c : Place => c.2.2) e
    omega
  have keep : ∀ i, ¬ S (.inl i) → t i = s i := fun i hi =>
    bit_inj (congrArg (fun c : Place => c.2.1) (rest _ hi))
  have moved : ∀ i, S (.inl i) → t i ≠ s i := by
    intro i hi e
    obtain ⟨h1, h2, h3⟩ := plate i hi
    rw [e] at h3
    simp only [Near] at near
    omega
  refine ⟨fun i => ⟨moved i, fun ne => Classical.byContradiction fun hi => ne (keep i hi)⟩, ?_⟩
  by_cases rod : ∃ r, S (.inr r)
  · obtain ⟨r, hr⟩ := rod
    have e : (0 : Int) = 0 + d.2.1 := congrArg (fun c : Place => c.2.1) (go _ hr)
    refine .inr (funext fun i => ?_)
    by_cases hi : S (.inl i)
    · obtain ⟨-, -, h3⟩ := plate i hi
      exact bit_inj (by omega)
    · exact keep i hi
  · refine .inl (funext fun r => ?_)
    have e := rest (.inr r) fun hr => rod ⟨r, hr⟩
    exact Prod.ext (bit_inj (congrArg (fun c : Place => c.1) e))
      (bit_inj (congrArg (fun c : Place => c.2.2) e))

/-- If the rods fit before and after a push of plates, then they fit when only some of the
plates have moved. Every rod looks at a choice that is met before and after. -/
theorem seated_between {F : List (Rule I)} {s t : I → Bool} {w : Fin F.length → Bool × Bool}
    (hs : Seated F s w) (ht : Seated F t w) {u : I → Bool} (hu : ∀ i, u i = s i ∨ u i = t i) :
    Seated F u w := by
  refine fun r => ⟨(hs r).1, fun sharp => ?_⟩
  obtain ⟨l, hl, e⟩ := (hs r).2 sharp
  obtain ⟨l', hl', e'⟩ := (ht r).2 sharp
  have same : l = l' := Option.some.inj (hl.symm.trans hl')
  subst same
  exact ⟨l, hl, (hu l.1).elim (fun h => h.trans e) fun h => h.trans e'⟩

open Classical in
/-- Hidden pieces can change one after the other if every mixture is legal. -/
theorem turn_hidden {L : (V → Bool) → (H → Bool) → Prop} {x : V → Bool} {g : H → Bool} :
    ∀ (l : List H) (h : H → Bool), (∀ e, e ∉ l → g e = h e) →
      (∀ f, (∀ e, f e = h e ∨ f e = g e) → L x f) → Play L x h 0 x g
  | [], h, same, ok => by
    have : g = h := funext fun e => same e (List.not_mem_nil e)
    subst this
    exact .stay (ok _ fun _ => .inl rfl)
  | e :: l, h, same, ok => by
    by_cases c : g e = h e
    · refine turn_hidden l h (fun i hi => ?_) ok
      by_cases ie : i = e
      · rw [ie, c]
      · exact same i fun m => (List.mem_cons.mp m).elim ie hi
    · have first : Play L x h 0 x fun i => if i = e then g e else h i := by
        refine .hidden (.stay (ok h fun _ => .inl rfl))
          ⟨e, by simpa using c, fun i ne => if_neg ne⟩ (ok _ fun i => ?_)
        by_cases ie : i = e
        · exact .inr (by rw [if_pos ie, ie])
        · exact .inl (if_neg ie)
      refine first.trans (turn_hidden l _ (fun i hi => ?_) fun f hf => ok f fun i => ?_)
      · by_cases ie : i = e
        · rw [if_pos ie, ie]
        · rw [if_neg ie]
          exact same i fun m => (List.mem_cons.mp m).elim ie hi
      · by_cases ie : i = e
        · have := hf i
          rw [if_pos ie, ie] at this
          exact .inr (by rw [ie]; exact this.elim id id)
        · have := hf i
          rw [if_neg ie] at this
          exact this

open Classical in
/-- Visible pieces can change one after the other if every mixture is legal. -/
theorem turn_shown {L : (V → Bool) → (H → Bool) → Prop} {y : V → Bool} {h : H → Bool} :
    ∀ (l : List V) (x : V → Bool), l.Nodup → (∀ v, v ∈ l ↔ y v ≠ x v) →
      (∀ z, (∀ v, z v = x v ∨ z v = y v) → L z h) → Play L x h l.length y h
  | [], x, _, moved, ok => by
    have : y = x := funext fun v => Classical.byContradiction fun ne => by
      cases (moved v).mpr ne
    subst this
    exact .stay (ok _ fun _ => .inl rfl)
  | v :: l, x, once, moved, ok => by
    have change : y v ≠ x v := (moved v).mp (List.mem_cons_self v l)
    have alone : v ∉ l := (List.nodup_cons.mp once).1
    have first : Play L x h 1 (fun i => if i = v then y v else x i) h := by
      refine .visible (.stay (ok x fun _ => .inl rfl))
        ⟨v, by simpa using change, fun i ne => if_neg ne⟩ (ok _ fun i => ?_)
      by_cases iv : i = v
      · exact .inr (by rw [if_pos iv, iv])
      · exact .inl (if_neg iv)
    have more := turn_shown (L := L) (y := y) (h := h) l (fun i => if i = v then y v else x i)
      (List.nodup_cons.mp once).2 (fun i => ?_) fun z hz => ok z fun i => ?_
    · have all := first.trans more
      rwa [Nat.add_comm] at all
    · show i ∈ l ↔ y i ≠ if i = v then y v else x i
      by_cases iv : i = v
      · rw [if_pos iv, iv]
        exact ⟨fun m => absurd m alone, fun ne => absurd rfl ne⟩
      · rw [if_neg iv, ← moved i, List.mem_cons]
        exact ⟨.inr, fun m => m.resolve_left iv⟩
    · have := hz i
      simp only at this
      by_cases iv : i = v
      · rw [if_pos iv, iv] at this
        exact .inr (by rw [iv]; exact this.elim id id)
      · rw [if_neg iv] at this
        exact this

/-- **Pushing several parts at once gains nothing.** Everything that a push of a group does
can be done by single slides, with the same number of visible slides. -/
theorem pushes_play {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    (all : List H) (complete : ∀ e, e ∈ all) {a b : (V ⊕ H) ⊕ Fin F.length → Place} {k : Nat}
    (p : (build code N F).Pushes a k b) : (build code N F).Play a k b := by
  induction p with
  | stay h => exact .stay h
  | @push k m b c S _ push count fits ih =>
    refine ih.trans ?_
    obtain ⟨s, w, rfl, hs⟩ := (fits_iff inj lt small _).mp ih.finish
    obtain ⟨t, u, rfl, ht⟩ := (fits_iff inj lt small _).mp fits
    obtain ⟨moved, still⟩ := push_plates push
    have ht' : Seated F t w := by
      rcases still with e | e
      · exact e ▸ ht
      · exact e ▸ hs
    have mixed : ∀ z f, (∀ v, z v = s (.inl v) ∨ z v = t (.inl v)) →
        (∀ e, f e = s (.inr e) ∨ f e = t (.inr e)) → Written F z f := fun z f hz hf =>
      seated_meets (seated_between hs ht' (u := join z f) fun i => by
        cases i with
        | inl v => exact hz v
        | inr e => exact hf e)
    obtain ⟨l, once, rfl, hl⟩ := count
    have one : Play (Written F) (fun v => s (.inl v)) (fun e => s (.inr e)) 0
        (fun v => s (.inl v)) (fun e => t (.inr e)) :=
      turn_hidden all _ (fun e he => absurd (complete e) he) fun f hf =>
        mixed _ f (fun _ => .inl rfl) hf
    have two : Play (Written F) (fun v => s (.inl v)) (fun e => t (.inr e)) l.length
        (fun v => t (.inl v)) (fun e => t (.inr e)) :=
      turn_shown l _ once (fun v => (hl v).trans (moved (.inl v))) fun z hz =>
        mixed z _ hz fun _ => .inr rfl
    have both := one.trans two
    rw [Nat.zero_add] at both
    have hs' := hs
    have ht'' := ht
    rw [join_parts s] at hs'
    rw [join_parts t] at ht''
    have done := rules_play inj lt small both hs' ht''
    rwa [← join_parts s, ← join_parts t] at done

/-- Pushing several parts at once gains nothing. Pushes of groups and slides of single parts
join the same arrangements, with the same numbers of visible slides. -/
def Box.Single (B : Box V) : Prop := ∀ a k b, B.Pushes a k b ↔ B.Play a k b

theorem build_single {code : V ⊕ H → Nat} (inj : ∀ i j, code i = code j → i = j) {N : Nat}
    (lt : ∀ i, code i < N) {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3)
    (all : List H) (complete : ∀ e, e ∈ all) : (build code N F).Single := fun _ _ _ =>
  ⟨pushes_play inj lt small all complete,
    play_pushes fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩

/-! ### Every part is one block -/

/-- The cube at place `c` belongs to the solid. -/
def At (s : Solid) (c : Place) : Prop := s c.1 c.2.1 c.2.2

/-- A way through the cubes of a solid. Every step crosses a common face of two cubes. -/
inductive Way (s : Solid) (a : Place) : Place → Prop
  | stay : At s a → Way s a a
  | step {b c} : Way s a b → Near b c → At s c → Way s a c

/-- The solid is one connected block. -/
def Whole (s : Solid) : Prop := (∃ a, At s a) ∧ ∀ a b, At s a → At s b → Way s a b

theorem near_symm {a b : Place} (h : Near a b) : Near b a := by
  unfold Near at h ⊢
  omega

theorem Way.start {s : Solid} {a b : Place} (w : Way s a b) : At s a := by
  induction w with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Way.trans {s : Solid} {a b c : Place} (v : Way s a b) (w : Way s b c) : Way s a c := by
  induction w with
  | stay _ => exact v
  | step _ near inside ih => exact .step ih near inside

theorem Way.symm {s : Solid} {a b : Place} (w : Way s a b) : Way s b a := by
  induction w with
  | stay h => exact .stay h
  | step before near inside ih =>
    have back : Way s _ _ := .step (.stay inside) (near_symm near)
      (by cases before <;> assumption)
    exact back.trans ih

/-- It is enough to reach one fixed cube from every cube. -/
theorem whole_of_root {s : Solid} (c : Place) (hc : At s c) (h : ∀ a, At s a → Way s a c) :
    Whole s :=
  ⟨⟨c, hc⟩, fun a b ha hb => (h a ha).trans (h b hb).symm⟩

/-- A straight row of cubes of the solid joins any two of its cubes. -/
theorem way_row {s : Solid} (f : Int → Place) (near : ∀ t, Near (f t) (f (t + 1))) {a b : Int}
    (inside : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → At s (f t)) : Way s (f a) (f b) := by
  have up : ∀ (n : Nat) (a : Int), (∀ t, a ≤ t → t ≤ a + n → At s (f t)) →
      Way s (f a) (f (a + n)) := by
    intro n
    induction n with
    | zero =>
      intro a inside
      have := inside a (Int.le_refl a) (by omega)
      simpa using Way.stay this
    | succ n ih =>
      intro a inside
      have e : a + ((n + 1 : Nat) : Int) = a + n + 1 := by omega
      rw [e]
      exact .step (ih a fun t h1 h2 => inside t h1 (by omega)) (near _)
        (inside _ (by omega) (by omega))
  by_cases h : a ≤ b
  · have n : ((b - a).toNat : Int) = b - a := Int.toNat_of_nonneg (by omega)
    have := up (b - a).toNat a fun t h1 h2 => inside t (.inl ⟨h1, by omega⟩)
    have e : a + ((b - a).toNat : Int) = b := by omega
    rwa [e] at this
  · have n : ((a - b).toNat : Int) = a - b := Int.toNat_of_nonneg (by omega)
    have := up (a - b).toNat b fun t h1 h2 => inside t (.inr ⟨h1, by omega⟩)
    have e : b + ((a - b).toNat : Int) = a := by omega
    rw [e] at this
    exact this.symm

/-- A row of cubes along the first axis. -/
theorem way_x {s : Solid} {y z a b : Int}
    (inside : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → s t y z) : Way s (a, y, z) (b, y, z) :=
  way_row (fun t => (t, y, z)) (fun _ => .inl ⟨.inl rfl, rfl, rfl⟩) inside

/-- A row of cubes along the second axis. -/
theorem way_y {s : Solid} {x z a b : Int}
    (inside : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → s x t z) : Way s (x, a, z) (x, b, z) :=
  way_row (fun t => (x, t, z)) (fun _ => .inr (.inl ⟨rfl, .inl rfl, rfl⟩)) inside

/-- A row of cubes along the third axis. -/
theorem way_z {s : Solid} {x y a b : Int}
    (inside : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → s x y t) : Way s (x, y, a) (x, y, b) :=
  way_row (fun t => (x, y, t)) (fun _ => .inr (.inr ⟨rfl, rfl, .inl rfl⟩)) inside

/-- A plate is one block. It holds together through its bottom row, its first columns and
everything above the holes. -/
theorem plate_whole (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) :
    Whole (D.plate i) := by
  have full : ∀ x z, -1 - i ≤ x → x ≤ 8 * D.rods → -1 ≤ z → z ≤ 3 + D.plates - i →
      (x < 0 ∨ z = -1 ∨ 2 ≤ z) → D.plate i x (3 * i + 1) z := by
    intro x z h1 h2 h3 h4 h
    refine ⟨rfl, h1, h2, h3, h4, ?_⟩
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  refine whole_of_root (-1, 3 * i + 1, -1) (full (-1) (-1) (by omega) (by omega) (by omega)
    (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ h
  have cube : D.plate i x y z := h
  obtain ⟨hy, h1, h2, h3, h4, -⟩ := cube
  subst hy
  have row : ∀ z, -1 ≤ z → z ≤ 3 + D.plates - i → z = -1 ∨ 2 ≤ z →
      Way (D.plate i) (x, 3 * i + 1, z) (-1, 3 * i + 1, -1) := by
    intro z h3 h4 hz
    have across : Way (D.plate i) (x, 3 * i + 1, z) (-1, 3 * i + 1, z) :=
      way_x fun t ht => full t z (by omega) (by omega) h3 h4 (.inr hz)
    exact across.trans (way_z fun t ht => full (-1) t (by omega) (by omega) (by omega) (by omega)
      (.inl (by omega)))
  by_cases low : z = 0
  · subst low
    have down : Way (D.plate i) (x, 3 * i + 1, 0) (x, 3 * i + 1, -1) :=
      .step (.stay h) (.inr (.inr ⟨rfl, rfl, .inr rfl⟩))
        (full x (-1) h1 h2 (by omega) (by omega) (by omega))
    exact down.trans (row _ (by omega) (by omega) (by omega))
  · by_cases mid : z = 1
    · subst mid
      have up : Way (D.plate i) (x, 3 * i + 1, 1) (x, 3 * i + 1, 2) :=
        .step (.stay h) (.inr (.inr ⟨rfl, rfl, .inl rfl⟩))
          (full x 2 h1 h2 (by omega) (by omega) (by omega))
      exact up.trans (row _ (by omega) (by omega) (by omega))
    · exact row z h3 h4 (by omega)

/-- A rod is one block. All its rows cross the core. -/
theorem rod_whole (D : Plan) (sound : D.Sound) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) :
    Whole (D.rod r) := by
  have core : ∀ y, -1 - r ≤ y → y ≤ 3 * D.plates + D.rods - r → D.rod r (8 * r + 2) y 0 :=
    fun y h1 h2 => ⟨rfl, .inl ⟨rfl, h1, h2⟩⟩
  refine whole_of_root (8 * r + 2, 0, 0) (core 0 (by omega) (by omega)) ?_
  rintro ⟨x, y, z⟩ h
  have cube : D.rod r x y z := h
  obtain ⟨hz, cube⟩ := cube
  subst hz
  have along : -1 - r ≤ y → y ≤ 3 * D.plates + D.rods - r →
      Way (D.rod r) (8 * r + 2, y, 0) (8 * r + 2, 0, 0) := fun h1 h2 =>
    way_y fun t ht => core t (by omega) (by omega)
  rcases cube with ⟨hx, h1, h2⟩ | ⟨hy, hx⟩ | ⟨arm, hx⟩ | ⟨sp, hy, hx⟩
  · subst hx
    exact along h1 h2
  · refine Way.trans (way_x fun t ht => ?_) (along (by omega) (by omega))
    by_cases e : t = 8 * r + 2
    · subst e
      exact core y (by omega) (by omega)
    · exact ⟨rfl, .inr (.inl ⟨hy, by omega⟩)⟩
  · have l := sound.layer _ _ arm
    refine Way.trans (way_x fun t ht => ?_) (along (by omega) (by omega))
    by_cases e : t = 8 * r + 2
    · subst e
      exact core y (by omega) (by omega)
    · exact ⟨rfl, .inr (.inr (.inl ⟨arm, by omega⟩))⟩
  · refine Way.trans (way_x fun t ht => ?_) (along (by omega) (by omega))
    by_cases e : t = 8 * r + 2
    · subst e
      exact core y (by omega) (by omega)
    · by_cases f : t ≤ 8 * r + 4
      · exact ⟨rfl, .inr (.inl ⟨.inl hy, by omega⟩)⟩
      · exact ⟨rfl, .inr (.inr (.inr ⟨sp, hy, by omega⟩))⟩

/-! ### The box can be made -/

/-- The cube lies in the block between two corner cubes. -/
def Inside (low high : Place) (x y z : Int) : Prop :=
  low.1 ≤ x ∧ x ≤ high.1 ∧ low.2.1 ≤ y ∧ y ≤ high.2.1 ∧ low.2.2 ≤ z ∧ z ≤ high.2.2

/-- The box is one block with a hollow in it. The hollow is closed on all sides, the walls
are one connected block, every part is one connected block, and the drawing of every part
fits between the same corner cubes. -/
structure Box.Made (B : Box V) (low high : Place) : Prop where
  closed : ∀ x y z, B.hollow x y z → low.1 < x ∧ x < high.1 ∧ low.2.1 < y ∧ y < high.2.1 ∧
    low.2.2 < z ∧ z < high.2.2
  walls : Whole fun x y z => Inside low high x y z ∧ ¬ B.hollow x y z
  parts : ∀ p, Whole (B.shape p)
  drawn : ∀ p x y z, B.shape p x y z → Inside low high x y z

/-- The first corner cube of the box for `N` plates and `M` rods. -/
def low (N M : Nat) : Place := (-1 - N, -1 - M, -2)

/-- The last corner cube of the box for `N` plates and `M` rods. -/
def high (N M : Nat) : Place := (8 * M + 1, 3 * N + M + 1, N + 4)

theorem hollow_closed (D : Plan) {x y z : Int} (h : D.hollow x y z) :
    -1 - D.plates < x ∧ x < 8 * D.rods + 1 ∧ -1 - D.rods < y ∧
      y < 3 * D.plates + D.rods + 1 ∧ -2 < z ∧ z < D.plates + 4 := by
  unfold Plan.hollow Plan.window at h
  rcases h with h | h | h | h | h <;> omega

/-- In every upright column of cubes the hollow is one piece. -/
theorem hollow_between (D : Plan) {x y t z u : Int} (h : D.hollow x y t) (h' : D.hollow x y u)
    (tz : t ≤ z) (zu : z ≤ u) : D.hollow x y z := by
  unfold Plan.hollow Plan.window at h h' ⊢
  rcases h with h | h | h | h | h
  · rcases h' with h' | h' | h' | h' | h'
    · exact .inl (by omega)
    all_goals exact absurd h' (by omega)
  · rcases h' with h' | h' | h' | h' | h'
    · exact absurd h' (by omega)
    · exact .inr (.inl (by omega))
    all_goals exact absurd h' (by omega)
  · rcases h' with h' | h' | h' | h' | h'
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact .inr (.inr (.inl (by omega)))
    all_goals exact absurd h' (by omega)
  · rcases h' with h' | h' | h' | h' | h'
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact .inr (.inr (.inr (.inl (by omega))))
    · exact absurd h' (by omega)
  · rcases h' with h' | h' | h' | h' | h'
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact absurd h' (by omega)
    · exact .inr (.inr (.inr (.inr (by omega))))

/-- The walls are one block. From every wall cube a straight way through the wall leads down
to the floor or up to the lid, and one side wall joins the floor and the lid. -/
theorem walls_whole (D : Plan) :
    Whole fun x y z => Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧
      ¬ D.hollow x y z := by
  have outer : ∀ {x y z : Int}, x = -1 - D.plates ∨ z = -2 ∨ z = D.plates + 4 →
      ¬ D.hollow x y z := by
    intro x y z h h'
    have := hollow_closed D h'
    omega
  have corner : ∀ x y z : Int, Inside (low D.plates D.rods) (high D.plates D.rods) x y z ↔
      -1 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  refine whole_of_root (-1 - D.plates, 0, -2)
    ⟨(corner (-1 - D.plates) 0 (-2)).2 (by omega), outer (.inl rfl)⟩ ?_
  rintro ⟨x, y, z⟩ ⟨inside, solid⟩
  have b := (corner x y z).1 inside
  have sheet : ∀ z : Int, z = -2 ∨ z = D.plates + 4 →
      Way (fun x y z => Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧
        ¬ D.hollow x y z) (x, y, z) (-1 - D.plates, 0, -2) := by
    intro z hz
    refine ((way_x (a := x) (b := -1 - D.plates) fun t ht => ?_).trans
      (way_y (a := y) (b := 0) fun t ht => ?_)).trans
      (way_z (a := z) (b := -2) fun t ht => ?_)
    · exact ⟨(corner _ _ _).2 (by omega), outer (.inr hz)⟩
    · exact ⟨(corner _ _ _).2 (by omega), outer (.inl rfl)⟩
    · exact ⟨(corner _ _ _).2 (by omega), outer (.inl rfl)⟩
  by_cases down : ∃ t, t ≤ z ∧ D.hollow x y t
  · obtain ⟨t, tz, ht⟩ := down
    refine Way.trans (way_z (a := z) (b := D.plates + 4) fun u hu => ?_) (sheet _ (.inr rfl))
    have zu : z ≤ u := by
      clear solid ht
      omega
    exact ⟨(corner _ _ _).2 (by omega), fun h => solid (hollow_between D ht h tz zu)⟩
  · refine Way.trans (way_z (a := z) (b := -2) fun u hu => ?_) (sheet _ (.inl rfl))
    exact ⟨(corner _ _ _).2 (by omega), fun h => down ⟨u, by omega, h⟩⟩

/-- The box of a list of rules can be made. -/
theorem build_made {code : V ⊕ H → Nat} {N : Nat} (lt : ∀ i, code i < N)
    {F : List (Rule (V ⊕ H))} (small : ∀ c, c ∈ F → c.length ≤ 3) :
    (build code N F).Made (low N F.length) (high N F.length) := by
  have sound := plan_sound lt small
  have corner : ∀ x y z : Int, Inside (low N F.length) (high N F.length) x y z ↔
      -1 - (N : Int) ≤ x ∧ x ≤ 8 * F.length + 1 ∧ -1 - (F.length : Int) ≤ y ∧
        y ≤ 3 * N + F.length + 1 ∧ -2 ≤ z ∧ z ≤ N + 4 := fun _ _ _ => Iff.rfl
  refine ⟨fun x y z h => hollow_closed (plan code N F) h, walls_whole (plan code N F), ?_, ?_⟩
  · rintro (i | r)
    · have := lt i
      exact plate_whole (plan code N F) (code i) (by omega) (by show (code i : Int) < N; omega)
    · have := r.isLt
      exact rod_whole (plan code N F) sound r.val (by omega)
        (by show (r.val : Int) < F.length; omega)
  · rintro (i | r) x y z h
    · have := lt i
      have h : (plan code N F).plate (code i) x y z := h
      obtain ⟨hy, h1, h2, h3, h4, -⟩ := h
      have e1 : ((plan code N F).plates : Int) = N := rfl
      have e2 : ((plan code N F).rods : Int) = F.length := rfl
      exact (corner _ _ _).2 (by omega)
    · have := r.isLt
      have h : (plan code N F).rod r.val x y z := h
      have e1 : ((plan code N F).plates : Int) = N := rfl
      have e2 : ((plan code N F).rods : Int) = F.length := rfl
      obtain ⟨hz, h⟩ := h
      rcases h with h | h | ⟨arm, h⟩ | ⟨-, h⟩
      · exact (corner _ _ _).2 (by omega)
      · exact (corner _ _ _).2 (by omega)
      · have := sound.layer _ _ arm
        exact (corner _ _ _).2 (by omega)
      · exact (corner _ _ _).2 (by omega)

/-! ### From any finite puzzle to its box

The definitions of a listed type are copied from `CompactMachine.lean`. -/

/-- A type with a list of all its members. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The length of the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

instance [Listed H] [Listed K] : Listed (H ⊕ K) :=
  ⟨Listed.all.map .inl ++ Listed.all.map .inr, by intro a; cases a <;> simp [Listed.complete]⟩

/-- The numbers below `n`. -/
def fins : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fins n).map Fin.succ

theorem fins_complete : ∀ (n : Nat) (i : Fin n), i ∈ fins n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fins]
    · simp only [fins, List.mem_cons, List.mem_map]
      exact Or.inr ⟨j, fins_complete n j, rfl⟩

theorem fins_length : ∀ n : Nat, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

instance (n : Nat) : Listed (Fin n) := ⟨fins n, fins_complete n⟩

theorem size_sum [Listed H] [Listed K] : size (H ⊕ K) = size H + size K := by
  show (Listed.all.map Sum.inl ++ Listed.all.map Sum.inr : List (H ⊕ K)).length = _
  simp [size]

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

/-- The number of a piece is its place in the list. -/
noncomputable def number [Listed I] (i : I) : Nat :=
  Classical.choose (List.mem_iff_get?.mp (Listed.complete i))

theorem number_get [Listed I] (i : I) : (Listed.all : List I).get? (number i) = some i :=
  Classical.choose_spec (List.mem_iff_get?.mp (Listed.complete i))

theorem number_inj [Listed I] (i j : I) (h : number i = number j) : i = j := by
  have hi := number_get i
  rw [h, number_get j] at hi
  exact (Option.some.inj hi).symm

theorem number_lt [Listed I] (i : I) : number i < size I :=
  (List.get?_eq_some.mp (number_get i)).1

/-- The box of a list of rules, with one plate for every piece and one rod for every rule. -/
noncomputable def box [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Box V :=
  build number (size (V ⊕ H)) F

instance [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Listed (box F).Part :=
  inferInstanceAs (Listed ((V ⊕ H) ⊕ Fin F.length))

/-- **A list of short rules is a box of plates and rods.** The box is the same puzzle as the
list. It can be made, and it has one part for every piece and one part for every rule. -/
theorem rules_box [Listed V] [Listed H] {R : (V → Bool) → Prop} (F : List (Rule (V ⊕ H)))
    (small : ∀ c, c ∈ F → c.length ≤ 3) (same : SamePuzzle R (Written F)) :
    (box F).Same R ∧ (box F).Single ∧
      (box F).Made (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) ∧
      size (box F).Part = size V + size H + F.length := by
  refine ⟨build_same number_inj number_lt small same,
    build_single number_inj number_lt small Listed.all Listed.complete,
    build_made number_lt small, ?_⟩
  show size ((V ⊕ H) ⊕ Fin F.length) = _
  rw [size_sum, size_sum, size_fin]

/-- **Every finite puzzle with two-position pieces is a box of sliding solid blocks.** The
hypothesis is the theorem `every_puzzle` of `CompactMachine.lean`. -/
theorem every_box
    (every_puzzle : ∀ (n : Nat) (R : (Fin n → Bool) → Prop),
      ∃ (K : Type) (_ : Listed K) (G : List (Rule (Fin n ⊕ K))),
        (∀ c, c ∈ G → c.length ≤ 3) ∧ SamePuzzle R (Written G))
    (n : Nat) (R : (Fin n → Bool) → Prop) :
    ∃ (B : Box (Fin n)) (_ : Listed B.Part) (lo hi : Place),
      B.Same R ∧ B.Single ∧ B.Made lo hi :=
  let ⟨_, _, G, small, same⟩ := every_puzzle n R
  let ⟨one, two, three, _⟩ := rules_box G small same
  ⟨box G, inferInstance, _, _, one, two, three⟩

/-- **The size of the box of a circuit.** The four hypotheses are the theorem
`circuit_machine` of `CompactMachine.lean` for a circuit with `n` pieces and `g` gates. The
number of parts grows with the size of the circuit and no faster. -/
theorem circuit_box {n g : Nat} [Listed K] {R : (Fin n → Bool) → Prop}
    (G : List (Rule (Fin n ⊕ K))) (same : SamePuzzle R (Written G))
    (small : ∀ c, c ∈ G → c.length ≤ 3) (rules : G.length = 20 * n + 24 * g + 10)
    (inner : size K = 16 * n + 16 * g + 9) :
    (box G).Same R ∧ (box G).Single ∧
      (box G).Made (low (17 * n + 16 * g + 9) (20 * n + 24 * g + 10))
        (high (17 * n + 16 * g + 9) (20 * n + 24 * g + 10)) ∧
      size (box G).Part = 37 * n + 40 * g + 19 := by
  have total : size (Fin n ⊕ K) = 17 * n + 16 * g + 9 := by
    rw [size_sum, size_fin, inner]
    omega
  obtain ⟨one, single, two, three⟩ := rules_box G small same
  rw [total, rules] at two
  refine ⟨one, single, two, ?_⟩
  rw [three, size_fin, inner, rules]
  omega

/-! ### Puzzles in which a move changes many parts at once

`Puzzle`, `Puzzle.Undoable`, `Puzzle.Route` and `Turns` are copied from `UniversalPuzzle.lean`,
where `Turns` is called `Play`. -/

/-- A puzzle is a collection of positions with moves between them. A move may change as many
parts at once as it likes. It only has to change the position. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- Every move can be undone. -/
def Puzzle.Undoable (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- A solution with exactly `k` moves. -/
inductive Puzzle.Route (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Puzzle.Route Z p 0 p
  | move {k q r} : Puzzle.Route Z p k q → Z.move q r → Puzzle.Route Z p (k + 1) r

/-- A play from `s` that moves one piece at a time and stays legal. The first number counts how
often the reading changes. The second number counts all moves of pieces. -/
inductive Turns (L : (I → Bool) → Prop) (read : (I → Bool) → P) (s : I → Bool) :
    Nat → Nat → (I → Bool) → Prop
  | stay : L s → Turns L read s 0 0 s
  | still {k m t u} : Turns L read s k m t → OneMove t u → L u → read u = read t →
      Turns L read s k (m + 1) u
  | turn {k m t u} : Turns L read s k m t → OneMove t u → L u → read u ≠ read t →
      Turns L read s (k + 1) (m + 1) u

/-- The machine with legal states `L` and reading `read` is the puzzle `Z`. This is `Plays` of
`UniversalPuzzle.lean` without its bound on the number of all moves. -/
structure Machine (L : (I → Bool) → Prop) (read : (I → Bool) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ s, L s ∧ read s = p
  same : ∀ k s t, L s → L t → ((∃ m, Turns L read s k m t) ↔ Z.Route (read s) k (read t))

/-- What the shown parts say. A part says `true` after one step along the second axis. -/
def Box.look (B : Box V) (a : B.Part → Place) (v : V) : Bool :=
  decide ((a (B.shown v)).2.1 = 1)

/-- Playing with the box. One part after the other slides by one cube. The number counts how
often the reading of the shown parts changes. -/
inductive Box.Turns (B : Box V) (read : (V → Bool) → P) (a : B.Part → Place) :
    Nat → (B.Part → Place) → Prop
  | stay : B.Fits a → B.Turns read a 0 a
  | still {k b c p} : B.Turns read a k b → Slide p b c → B.Fits c →
      read (B.look c) = read (B.look b) → B.Turns read a k c
  | turn {k b c p} : B.Turns read a k b → Slide p b c → B.Fits c →
      read (B.look c) ≠ read (B.look b) → B.Turns read a (k + 1) c

/-- The box with the reading `read` is the puzzle `Z`. It can show every position. Between two
full arrangements there is a play in which the reading changes exactly `k` times exactly when
the puzzle has a solution with exactly `k` moves. -/
structure Box.Plays (B : Box V) (read : (V → Bool) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  same : ∀ k a b, B.Fits a → B.Fits b →
    (B.Turns read a k b ↔ Z.Route (read (B.look a)) k (read (B.look b)))

theorem Turns.finish {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t : I → Bool}
    {k m : Nat} (p : Turns L read s k m t) : L t := by
  cases p <;> assumption

section turns

variable {B : Box V} {read : (V → Bool) → P} {a b c : B.Part → Place} {k m : Nat}

theorem Box.Turns.finish (p : B.Turns read a k b) : B.Fits b := by
  cases p <;> assumption

theorem Box.Turns.trans (p : B.Turns read a k b) (q : B.Turns read b m c) :
    B.Turns read a (k + m) c := by
  induction q with
  | stay _ => exact p
  | still _ move ok e ih => exact .still ih move ok e
  | turn _ move ok e ih => exact .turn ih move ok e

theorem slide_symm {p : P} {a b : P → Place} (h : Slide p a b) : Slide p b a := by
  refine ⟨?_, fun q hq => (h.2 q hq).symm⟩
  have near := h.1
  unfold Near at near ⊢
  omega

/-- A play with a box can be played backwards. -/
theorem Box.Turns.symm (p : B.Turns read a k b) : B.Turns read b k a := by
  induction p with
  | stay ok => exact .stay ok
  | still before move ok e ih =>
    have back := (Box.Turns.still (.stay ok) (slide_symm move) before.finish e.symm).trans ih
    rwa [Nat.zero_add] at back
  | turn before move ok e ih =>
    have back := (Box.Turns.turn (.stay ok) (slide_symm move) before.finish
      fun h => e h.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at back

/-- A box can only be a puzzle whose moves can be undone. This holds for every box and every
reading. -/
theorem undoable_of_box {Z : Puzzle P} (h : B.Plays read Z) : Z.Undoable := by
  intro p q pq
  obtain ⟨a, fa, ra⟩ := h.shows p
  obtain ⟨b, fb, rb⟩ := h.shows q
  have go : Z.Route (read (B.look a)) 1 (read (B.look b)) := by
    rw [ra, rb]
    exact .move .stay pq
  have back := (h.same 1 b a fb fa).mp ((h.same 1 a b fa fb).mpr go).symm
  rw [ra, rb] at back
  cases back with
  | move r step =>
    cases r with
    | stay => exact step

theorem look_of {x : V → Bool} (h : B.Reads a x) : B.look a = x := by
  funext v
  show decide ((a (B.shown v)).2.1 = 1) = x v
  rw [h v]
  cases x v <;> rfl

/-- A slide of a part that is not shown changes nothing that is shown. -/
theorem look_same {p : B.Part} (h : Slide p b c) (other : ∀ v, B.shown v ≠ p) :
    B.look c = B.look b := by
  funext v
  show decide ((c (B.shown v)).2.1 = 1) = decide ((b (B.shown v)).2.1 = 1)
  rw [h.2 _ (other v)]

/-- Without visible slides the reading never changes. -/
theorem play_still (read : (V → Bool) → P) (p : B.Play a k b) (zero : k = 0) :
    B.Turns read a 0 b ∧ B.look b = B.look a := by
  induction p with
  | stay ok => exact ⟨.stay ok, rfl⟩
  | hidden _ other move ok ih =>
    obtain ⟨t, e⟩ := ih zero
    have same := look_same move other
    exact ⟨.still t move ok (by rw [same]), same.trans e⟩
  | visible _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-- With one visible slide the reading changes once or not at all. -/
theorem play_turn (read : (V → Bool) → P) (p : B.Play a k b) (one : k = 1) :
    (read (B.look b) = read (B.look a) → B.Turns read a 0 b) ∧
      (read (B.look b) ≠ read (B.look a) → B.Turns read a 1 b) := by
  induction p with
  | stay _ => exact absurd one (by omega)
  | hidden _ other move ok ih =>
    obtain ⟨t, t'⟩ := ih one
    have same := look_same move other
    rw [same]
    exact ⟨fun e => .still (t e) move ok (by rw [same]),
      fun e => .still (t' e) move ok (by rw [same])⟩
  | visible before move ok _ =>
    obtain ⟨t, e⟩ := play_still read before (by omega)
    rw [← e]
    exact ⟨fun h => .still t move ok h, fun h => .turn t move ok h⟩

theorem look_legal {R : (V → Bool) → Prop} (same : B.Same R) (fa : B.Fits a) :
    B.Reads a (B.look a) ∧ R (B.look a) := by
  obtain ⟨x, hx⟩ := same.shows a fa
  rw [look_of hx]
  exact ⟨hx, (same.positions x).mpr ⟨a, fa, hx⟩⟩

theorem route_one {R : (V → Bool) → Prop} {x y : V → Bool} (r : Route R x 1 y) :
    OneMove x y ∧ R y := by
  cases r with
  | move r step ok =>
    cases r with
    | stay _ => exact ⟨step, ok⟩

open Classical in
/-- **The reading can be anything.** A box that is the same puzzle as `R` is still the same
puzzle when the player looks at a reading of the shown parts and counts its changes. -/
theorem turns_iff {R : (V → Bool) → Prop} (same : B.Same R) (read : (V → Bool) → P)
    (fa : B.Fits a) (fb : B.Fits b) :
    B.Turns read a k b ↔ ∃ m, Turns R read (B.look a) k m (B.look b) := by
  have shown_step : ∀ {b c : B.Part → Place} {v : V}, B.Fits b → B.Fits c →
      Slide (B.shown v) b c → OneMove (B.look b) (B.look c) ∧ R (B.look c) := by
    intro b c v fb fc move
    exact route_one ((same.solutions 1 b c _ _ fb fc (look_legal same fb).1
      (look_legal same fc).1).mp (.visible (.stay fb) move fc))
  constructor
  · intro p
    clear fb
    induction p with
    | stay ok => exact ⟨0, .stay (look_legal same ok).2⟩
    | @still k b c p before move ok e ih =>
      obtain ⟨m, t⟩ := ih
      by_cases h : ∃ v, B.shown v = p
      · obtain ⟨v, rfl⟩ := h
        obtain ⟨step, good⟩ := shown_step before.finish ok move
        exact ⟨m + 1, .still t step good e⟩
      · rw [look_same move fun v hv => h ⟨v, hv⟩]
        exact ⟨m, t⟩
    | @turn k b c p before move ok e ih =>
      obtain ⟨m, t⟩ := ih
      by_cases h : ∃ v, B.shown v = p
      · obtain ⟨v, rfl⟩ := h
        obtain ⟨step, good⟩ := shown_step before.finish ok move
        exact ⟨m + 1, .turn t step good e⟩
      · exact absurd (by rw [look_same move fun v hv => h ⟨v, hv⟩]) e
  · rintro ⟨m, p⟩
    have reach : ∀ {k m t}, Turns R read (B.look a) k m t → ∀ b, B.Fits b → B.look b = t →
        B.Turns read a k b := by
      intro k m t p
      induction p with
      | stay _ =>
        intro b fb e
        have r : Route R (B.look a) 0 (B.look b) := by
          rw [e]
          exact .stay (look_legal same fa).2
        exact (play_still read ((same.solutions 0 a b _ _ fa fb (look_legal same fa).1
          (look_legal same fb).1).mpr r) rfl).1
      | @still k m t u before step good e ih =>
        intro c fc ec
        obtain ⟨b, fb, rb⟩ := (same.positions t).mp before.finish
        have one := (same.solutions 1 b c t u fb fc rb (ec ▸ (look_legal same fc).1)).mpr
          (.move (.stay before.finish) step good)
        exact (ih b fb (look_of rb)).trans
          ((play_turn read one rfl).1 (by rw [ec, look_of rb]; exact e))
      | @turn k m t u before step good e ih =>
        intro c fc ec
        obtain ⟨b, fb, rb⟩ := (same.positions t).mp before.finish
        have one := (same.solutions 1 b c t u fb fc rb (ec ▸ (look_legal same fc).1)).mpr
          (.move (.stay before.finish) step good)
        exact (ih b fb (look_of rb)).trans
          ((play_turn read one rfl).2 (by rw [ec, look_of rb]; exact e))
    exact reach p b fb rfl

end turns

/-- The same rule when every piece is visible. -/
def lift (c : Rule I) : Rule (I ⊕ Empty) := c.map fun l => (.inl l.1, l.2)

instance : Listed Empty := ⟨[], fun e => e.elim⟩

theorem lift_holds {c : Rule I} {x : I → Bool} {h : Empty → Bool} :
    Holds (lift c) (join x h) ↔ Holds c x := by
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact ⟨m, hm, e⟩
  · rintro ⟨l, hl, e⟩
    exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, e⟩

theorem lift_written {F : List (Rule I)} {x : I → Bool} {h : Empty → Bool} :
    Written (F.map lift) x h ↔ Meets F x := by
  constructor
  · intro all c hc
    exact lift_holds.mp (all _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro all c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact lift_holds.mpr (all d hd)

theorem lift_same (F : List (Rule I)) : SamePuzzle (Meets F) (Written (F.map lift)) := by
  constructor
  · intro x
    exact ⟨fun ok => ⟨fun e => e.elim, lift_written.mpr ok⟩, fun ⟨_, ok⟩ => lift_written.mp ok⟩
  · intro k x h y g _ last
    clear last
    constructor
    · intro p
      induction p with
      | stay ok => exact .stay (lift_written.mp ok)
      | hidden _ move _ _ => exact move.choose.elim
      | visible _ move ok ih => exact .move ih move (lift_written.mp ok)
    · intro r
      have one : g = h := funext fun e => e.elim
      subst one
      induction r with
      | stay ok => exact .stay (lift_written.mpr ok)
      | move _ step ok ih => exact .visible ih step (lift_written.mpr ok)

/-- **A machine with any reading is a box of plates and rods.** There is one plate for every
piece and one rod for every rule. -/
theorem machine_box [Listed I] (F : List (Rule I)) (small : ∀ c, c ∈ F → c.length ≤ 3)
    {read : (I → Bool) → P} {Z : Puzzle P} (machine : Machine (Meets F) read Z) :
    (box (F.map lift)).Plays read Z ∧
      (box (F.map lift)).Made (low (size I) F.length) (high (size I) F.length) ∧
      size (box (F.map lift)).Part = size I + F.length := by
  have short : ∀ c, c ∈ F.map lift → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    rw [lift, List.length_map]
    exact small d hd
  obtain ⟨one, _, two, three⟩ := rules_box (F.map lift) short (lift_same F)
  have total : size (I ⊕ Empty) = size I := by
    rw [size_sum]
    rfl
  rw [total, List.length_map] at two
  rw [List.length_map] at three
  refine ⟨⟨fun p => ?_, fun k a b fa fb => ?_⟩, two, three⟩
  · obtain ⟨s, ok, e⟩ := machine.shows p
    obtain ⟨a, fa, ra⟩ := (one.positions s).mp ok
    exact ⟨a, fa, by rw [look_of ra, e]⟩
  · rw [turns_iff one read fa fb]
    exact machine.same k _ _ (look_legal one fa).2 (look_legal one fb).2

/-- **A finite puzzle is a box of sliding solid blocks exactly when its moves can be undone.**
A move of the puzzle may change many parts at once, like a turn of the Rubik's Cube. The
hypothesis is one half of `machine_iff_undoable` of `UniversalPuzzle.lean`. -/
theorem box_iff_undoable {Z : Puzzle P}
    (machine : Z.Undoable → ∃ (K : Type) (_ : Listed K) (F : List (Rule K))
      (read : (K → Bool) → P), (∀ c, c ∈ F → c.length ≤ 3) ∧ Machine (Meets F) read Z) :
    Z.Undoable ↔ ∃ (K : Type) (B : Box K) (_ : Listed B.Part) (lo hi : Place)
      (read : (K → Bool) → P), B.Made lo hi ∧ B.Plays read Z := by
  constructor
  · intro undo
    obtain ⟨K, _, F, read, small, same⟩ := machine undo
    obtain ⟨one, two, _⟩ := machine_box F small same
    exact ⟨K, _, inferInstance, _, _, read, two, one⟩
  · rintro ⟨_, _, _, _, _, _, _, plays⟩
    exact undoable_of_box plays

/-! ### Continuous sliding

`GridMotion.lean` treats solids that slide without steps, many at once and at different speeds.
Its theorem `glide_iff_whole` says that such a motion joins two whole arrangements exactly when
a walk of whole steps does. Here we show that these walks are the pushes of this file, so
continuous sliding solves nothing new. `Step` is copied from that file. `Clear` is what `Legal`
means there, by its theorem `legal_whole`. -/

/-- The three axes. -/
inductive Axis
  | first | second | third

/-- How far a shift goes along one axis. -/
def along (d : Place) : Axis → Int
  | .first => d.1
  | .second => d.2.1
  | .third => d.2.2

/-- The solids of a box. The walls are one more solid, called `none`. -/
def Box.solid (B : Box V) : Option B.Part → (Axis → Int) → Prop
  | none => fun c => ¬ B.hollow (c .first) (c .second) (c .third)
  | some p => fun c => B.shape p (c .first) (c .second) (c .third)

/-- An arrangement of the parts together with the walls, which are not shifted. -/
def grid (a : P → Place) : Option P → Axis → Int
  | none => fun _ => 0
  | some p => along (a p)

/-- No two solids share a cube. -/
def Clear (shape : P → (K → Int) → Prop) (g : P → K → Int) : Prop :=
  ∀ p q c d, p ≠ q → shape p c → shape q d → ¬ ∀ x, g p x + c x = g q x + d x

/-- A whole step. A group of parts in `M` slides by one cube along one axis. -/
def Step (M : P → Prop) (g h : P → K → Int) : Prop :=
  ∃ (S : P → Prop) (x : K) (e : Int), (e = 1 ∨ e = -1) ∧ (∃ p, S p) ∧ (∀ p, S p → M p) ∧
    (∀ p, S p → h p x = g p x + e) ∧ ∀ p y, (S p → y ≠ x) → h p y = g p y

/-- A walk of whole steps from `g` that stops only at clear arrangements. -/
inductive Steps (shape : P → (K → Int) → Prop) (M : P → Prop) (g : P → K → Int) :
    (P → K → Int) → Prop
  | stay : Clear shape g → Steps shape M g g
  | step {h k} : Steps shape M g h → Step M h k → Clear shape k → Steps shape M g k

theorem covers_of {s : Solid} {d : Place} {c : Axis → Int} (h : s (c .first) (c .second) (c .third))
    {x y z : Int} (hx : d.1 + c .first = x) (hy : d.2.1 + c .second = y) (hz : d.2.2 + c .third = z) :
    Covers s d x y z := by
  have ex : x - d.1 = c .first := by omega
  have ey : y - d.2.1 = c .second := by omega
  have ez : z - d.2.2 = c .third := by omega
  show s (x - d.1) (y - d.2.1) (z - d.2.2)
  rw [ex, ey, ez]
  exact h

theorem clear_iff {B : Box V} {a : B.Part → Place} : Clear B.solid (grid a) ↔ B.Fits a := by
  constructor
  · intro clear
    constructor
    · intro p x y z cover
      refine Classical.byContradiction fun wall => ?_
      refine clear none (some p) (along (x, y, z))
        (along (x - (a p).1, y - (a p).2.1, z - (a p).2.2)) (by simp) wall cover fun k => ?_
      cases k <;> simp only [grid, along] <;> omega
    · intro p q ne x y z one two
      refine clear (some p) (some q) (along (x - (a p).1, y - (a p).2.1, z - (a p).2.2))
        (along (x - (a q).1, y - (a q).2.1, z - (a q).2.2)) (by simpa using ne) one two
        fun k => ?_
      cases k <;> simp only [grid, along] <;> omega
  · intro fits p q c d ne one two same
    have sx := same .first
    have sy := same .second
    have sz := same .third
    cases p with
    | none =>
      cases q with
      | none => exact ne rfl
      | some q =>
        simp only [grid, along, Int.zero_add] at sx sy sz
        exact one (fits.inside q _ _ _ (covers_of two sx.symm sy.symm sz.symm))
    | some p =>
      cases q with
      | none =>
        simp only [grid, along, Int.zero_add] at sx sy sz
        exact two (fits.inside p _ _ _ (covers_of one sx sy sz))
      | some q =>
        simp only [grid, along] at sx sy sz
        exact fits.apart p q (fun e => ne (by rw [e])) _ _ _ (covers_of one sx sy sz)
          (covers_of two rfl rfl rfl)

theorem grid_inj {a b : P → Place} (h : grid a = grid b) : a = b := by
  funext p
  have e : ∀ x, along (a p) x = along (b p) x := fun x => congrFun (congrFun h (some p)) x
  exact Prod.ext (e .first) (Prod.ext (e .second) (e .third))

theorem push_step {S : P → Prop} {a b : P → Place} (push : Push S a b) (one : ∃ p, S p) :
    Step (· ≠ none) (grid a) (grid b) := by
  obtain ⟨d, near, go, rest⟩ := push
  have axis : ∃ (x : Axis) (e : Int), (e = 1 ∨ e = -1) ∧ along d x = e ∧
      ∀ y, y ≠ x → along d y = 0 := by
    unfold Near at near
    simp only at near
    rcases near with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · refine ⟨.first, d.1, by omega, rfl, fun y ne => ?_⟩
      cases y
      · exact absurd rfl ne
      · exact h'
      · exact h''
    · refine ⟨.second, d.2.1, by omega, rfl, fun y ne => ?_⟩
      cases y
      · exact h
      · exact absurd rfl ne
      · exact h''
    · refine ⟨.third, d.2.2, by omega, rfl, fun y ne => ?_⟩
      cases y
      · exact h
      · exact h'
      · exact absurd rfl ne
  obtain ⟨x, e, unit, hx, hy⟩ := axis
  refine ⟨fun q => ∃ p, q = some p ∧ S p, x, e, unit, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := one
    exact ⟨some p, p, rfl, hp⟩
  · rintro _ ⟨p, rfl, _⟩
    simp
  · rintro _ ⟨p, rfl, hp⟩
    show along (b p) x = along (a p) x + e
    rw [go p hp, ← hx]
    cases x <;> rfl
  · intro q y h
    cases q with
    | none => rfl
    | some p =>
      show along (b p) y = along (a p) y
      by_cases hp : S p
      · have zero := hy y (h ⟨p, rfl, hp⟩)
        rw [go p hp]
        cases y <;> simp only [along] at zero ⊢ <;> omega
      · rw [rest p hp]

theorem step_push {a : P → Place} {h : Option P → Axis → Int}
    (step : Step (· ≠ none) (grid a) h) :
    ∃ (S : P → Prop) (b : P → Place), h = grid b ∧ Push S a b := by
  obtain ⟨S, x, e, unit, _, moves, go, rest⟩ := step
  refine ⟨fun p => S (some p), fun p => (h (some p) .first, h (some p) .second, h (some p) .third), ?_, ?_⟩
  · funext q y
    cases q with
    | none => exact rest none y fun s => absurd rfl (moves none s)
    | some p => cases y <;> rfl
  · have still : ∀ p y, (S (some p) → y ≠ x) → h (some p) y = along (a p) y :=
      fun p => rest (some p)
    have moved : ∀ p, S (some p) → h (some p) x = along (a p) x + e := fun p => go (some p)
    cases x with
    | first =>
      refine ⟨(e, 0, 0), .inl ⟨by show e = 0 + 1 ∨ e = 0 - 1; omega, rfl, rfl⟩,
        fun p s => ?_, fun p s => ?_⟩
      · have hx := moved p s
        have hy := still p .second fun _ => by simp
        have hz := still p .third fun _ => by simp
        simp only [along] at hx hy hz
        simp only [hx, hy, hz, Int.add_zero]
      · have hx := still p .first fun t => absurd t s
        have hy := still p .second fun t => absurd t s
        have hz := still p .third fun t => absurd t s
        simp only [along] at hx hy hz
        simp only [hx, hy, hz]
    | second =>
      refine ⟨(0, e, 0), .inr (.inl ⟨rfl, by show e = 0 + 1 ∨ e = 0 - 1; omega, rfl⟩),
        fun p s => ?_, fun p s => ?_⟩
      · have hx := still p .first fun _ => by simp
        have hy := moved p s
        have hz := still p .third fun _ => by simp
        simp only [along] at hx hy hz
        simp only [hx, hy, hz, Int.add_zero]
      · have hx := still p .first fun t => absurd t s
        have hy := still p .second fun t => absurd t s
        have hz := still p .third fun t => absurd t s
        simp only [along] at hx hy hz
        simp only [hx, hy, hz]
    | third =>
      refine ⟨(0, 0, e), .inr (.inr ⟨rfl, rfl, by show e = 0 + 1 ∨ e = 0 - 1; omega⟩),
        fun p s => ?_, fun p s => ?_⟩
      · have hx := still p .first fun _ => by simp
        have hy := still p .second fun _ => by simp
        have hz := moved p s
        simp only [along] at hx hy hz
        simp only [hx, hy, hz, Int.add_zero]
      · have hx := still p .first fun t => absurd t s
        have hy := still p .second fun t => absurd t s
        have hz := still p .third fun t => absurd t s
        simp only [along] at hx hy hz
        simp only [hx, hy, hz]

theorem count_some [Listed V] (Q : V → Prop) : ∃ m, Count Q m := by
  have part : ∀ l : List V, ∃ k : List V, k.Nodup ∧ ∀ v, v ∈ k ↔ v ∈ l ∧ Q v := by
    intro l
    induction l with
    | nil => exact ⟨[], List.nodup_nil, fun v => by simp⟩
    | cons v l ih =>
      obtain ⟨k, once, mem⟩ := ih
      by_cases new : Q v ∧ v ∉ k
      · refine ⟨v :: k, List.nodup_cons.mpr ⟨new.2, once⟩, fun u => ?_⟩
        rw [List.mem_cons, List.mem_cons, mem]
        constructor
        · rintro (rfl | ⟨h, q⟩)
          · exact ⟨.inl rfl, new.1⟩
          · exact ⟨.inr h, q⟩
        · rintro ⟨rfl | h, q⟩
          · exact .inl rfl
          · exact .inr ⟨h, q⟩
      · refine ⟨k, once, fun u => ?_⟩
        rw [List.mem_cons]
        constructor
        · intro h
          exact ⟨.inr ((mem u).mp h).1, ((mem u).mp h).2⟩
        · rintro ⟨rfl | h, q⟩
          · exact Classical.byContradiction fun no => new ⟨q, no⟩
          · exact (mem u).mpr ⟨h, q⟩
  obtain ⟨k, once, mem⟩ := part Listed.all
  exact ⟨k.length, k, once, rfl, fun v =>
    ⟨fun h => ((mem v).mp h).2, fun h => (mem v).mpr ⟨Listed.complete v, h⟩⟩⟩

/-- Walks of whole steps are the same as play with pushes. This holds for every box. -/
theorem steps_iff [Listed V] {B : Box V} {a b : B.Part → Place} :
    Steps B.solid (· ≠ none) (grid a) (grid b) ↔ ∃ k, B.Pushes a k b := by
  constructor
  · intro walk
    have reach : ∀ h, Steps B.solid (· ≠ none) (grid a) h →
        ∃ c k, h = grid c ∧ B.Pushes a k c := by
      intro h walk
      induction walk with
      | stay clear => exact ⟨a, 0, rfl, .stay (clear_iff.mp clear)⟩
      | step _ step clear ih =>
        obtain ⟨c, k, rfl, p⟩ := ih
        obtain ⟨S, d, rfl, push⟩ := step_push step
        obtain ⟨m, count⟩ := count_some fun v => S (B.shown v)
        exact ⟨d, k + m, rfl, .push S p push count (clear_iff.mp clear)⟩
    obtain ⟨c, k, e, p⟩ := reach _ walk
    rw [grid_inj e]
    exact ⟨k, p⟩
  · rintro ⟨k, p⟩
    induction p with
    | stay fits => exact .stay (clear_iff.mpr fits)
    | @push _ _ b c S _ push _ fits ih =>
      by_cases one : ∃ p, S p
      · exact .step ih (push_step push one) (clear_iff.mpr fits)
      · obtain ⟨_, _, _, rest⟩ := push
        rw [show c = b from funext fun p => rest p fun s => one ⟨p, s⟩]
        exact ih

/-- **Continuous sliding solves nothing new.** In a box of plates and rods, walks of whole steps
join two full arrangements exactly when the puzzle can be solved from the one position to the
other. By `glide_iff_whole` of `GridMotion.lean` the same holds for continuous sliding. -/
theorem steps_route [Listed V] {B : Box V} {R : (V → Bool) → Prop} (same : B.Same R)
    (single : B.Single) {a b : B.Part → Place} {x y : V → Bool} (fa : B.Fits a) (fb : B.Fits b)
    (ra : B.Reads a x) (rb : B.Reads b y) :
    Steps B.solid (· ≠ none) (grid a) (grid b) ↔ ∃ k, Route R x k y := by
  rw [steps_iff]
  constructor
  · rintro ⟨k, p⟩
    exact ⟨k, (same.solutions k a b x y fa fb ra rb).mp ((single a k b).mp p)⟩
  · rintro ⟨k, r⟩
    exact ⟨k, (single a k b).mpr ((same.solutions k a b x y fa fb ra rb).mpr r)⟩

/-! ### Putting the box together

A rod cannot be pushed in lengthwise, because its ends are wider than the windows. But every rod
is one cube high and lies at height 0 or 1. So one level cut between these two heights, through
the walls and through every plate, opens the box. The rods stay whole. -/

/-- The cubes of a solid above the cut. -/
def over (s : Solid) : Solid := fun x y z => 1 ≤ z ∧ s x y z

/-- The cubes of a solid below the cut. Every cube of the solid is in one of the two halves. -/
def under (s : Solid) : Solid := fun x y z => z ≤ 0 ∧ s x y z

/-- The pieces of the opened box. The halves of plate `i` are `top i` and `base i`. -/
inductive Piece (I J : Type)
  | lid
  | top (i : I)
  | rod (r : J)
  | base (i : I)
  | tray

/-- The order in which the pieces come off. -/
def Piece.turn : Piece I J → Nat
  | .lid => 0
  | .top _ => 1
  | .rod _ => 2
  | .base _ => 3
  | .tray => 4

/-- The walls of the box of a list of rules. -/
def walls [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) : Solid := fun x y z =>
  Inside (low (size (V ⊕ H)) F.length) (high (size (V ⊕ H)) F.length) x y z ∧
    ¬ (box F).hollow x y z

/-- The cubes of every piece while the parts of the box lie as in `a`. -/
def piece [Listed V] [Listed H] (F : List (Rule (V ⊕ H))) (a : (box F).Part → Place) :
    Piece (V ⊕ H) (Fin F.length) → Solid
  | .lid => over (walls F)
  | .top i => Covers (over ((box F).shape (.inl i))) (a (.inl i))
  | .rod r => Covers ((box F).shape (.inr r)) (a (.inr r))
  | .base i => Covers (under ((box F).shape (.inl i))) (a (.inl i))
  | .tray => under (walls F)

/-- Every piece can be lifted straight up when its turn has come. At no height `h` does it share a
cube with a piece that is still in its place. Between two whole heights a piece stays inside the
cubes that it covers at these two heights, so whole heights are enough. -/
def Lifts (piece : P → Solid) (turn : P → Nat) : Prop :=
  ∀ p q, p ≠ q → turn p ≤ turn q → ∀ (h : Nat) x y z,
    Covers (piece p) (0, 0, h) x y z → piece q x y z → False

/-- A shifted block is one block. -/
theorem whole_covers {s : Solid} (d : Place) (h : Whole s) : Whole (Covers s d) := by
  have put : ∀ c : Place, At s c →
      At (Covers s d) (c.1 + d.1, c.2.1 + d.2.1, c.2.2 + d.2.2) := by
    intro c hc
    show s (c.1 + d.1 - d.1) (c.2.1 + d.2.1 - d.2.1) (c.2.2 + d.2.2 - d.2.2)
    rw [Int.add_sub_cancel, Int.add_sub_cancel, Int.add_sub_cancel]
    exact hc
  have move : ∀ {a b : Place}, Way s a b →
      Way (Covers s d) (a.1 + d.1, a.2.1 + d.2.1, a.2.2 + d.2.2)
        (b.1 + d.1, b.2.1 + d.2.1, b.2.2 + d.2.2) := by
    intro a b w
    induction w with
    | stay h => exact .stay (put _ h)
    | step _ near inside ih =>
      refine .step ih ?_ (put _ inside)
      unfold Near at near ⊢
      simp only
      omega
  obtain ⟨⟨c, hc⟩, way⟩ := h
  refine ⟨⟨_, put c hc⟩, fun a b ha hb => ?_⟩
  have := move (way (a.1 - d.1, a.2.1 - d.2.1, a.2.2 - d.2.2)
    (b.1 - d.1, b.2.1 - d.2.1, b.2.2 - d.2.2) ha hb)
  simp only [Int.sub_add_cancel] at this
  exact this

/-- Every upright column of the hollow contains a cube at height 0. -/
theorem hollow_zero (D : Plan) {x y u : Int} (h : D.hollow x y u) : D.hollow x y 0 := by
  unfold Plan.hollow Plan.window at h ⊢
  rcases h with h | h | h | h | h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr (.inl (by omega))))
  · exact .inr (.inr (.inr (.inr (by omega))))

/-- The walls above the cut are one block, and so are the walls below it. -/
theorem walls_halves (D : Plan) :
    Whole (over fun x y z => Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧
      ¬ D.hollow x y z) ∧
    Whole (under fun x y z => Inside (low D.plates D.rods) (high D.plates D.rods) x y z ∧
      ¬ D.hollow x y z) := by
  have outer : ∀ {x y z : Int}, z = -2 ∨ z = D.plates + 4 → ¬ D.hollow x y z := by
    intro x y z h h'
    have := hollow_closed D h'
    omega
  have corner : ∀ x y z : Int, Inside (low D.plates D.rods) (high D.plates D.rods) x y z ↔
      -1 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  constructor
  · refine whole_of_root (-1 - D.plates, 0, D.plates + 4)
      ⟨by show (1 : Int) ≤ D.plates + 4; omega,
        (corner (-1 - D.plates) 0 (D.plates + 4)).2 (by omega), outer (.inr rfl)⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, inside, solid⟩
    have cut : 1 ≤ z := cut
    have b := (corner x y z).1 inside
    refine ((way_z (a := z) (b := D.plates + 4) fun u hu => ?_).trans
      (way_x (a := x) (b := -1 - D.plates) fun u hu => ?_)).trans
      (way_y (a := y) (b := 0) fun u hu => ?_)
    · have zu : z ≤ u := by omega
      exact ⟨by omega, (corner x y u).2 (by omega),
        fun h => solid (hollow_between D (hollow_zero D h) h (by omega) zu)⟩
    · exact ⟨by omega, (corner u y _).2 (by omega), outer (.inr rfl)⟩
    · exact ⟨by omega, (corner _ u _).2 (by omega), outer (.inr rfl)⟩
  · refine whole_of_root (-1 - D.plates, 0, -2)
      ⟨by show (-2 : Int) ≤ 0; omega,
        (corner (-1 - D.plates) 0 (-2)).2 (by omega), outer (.inl rfl)⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, inside, solid⟩
    have cut : z ≤ 0 := cut
    have b := (corner x y z).1 inside
    refine ((way_z (a := z) (b := -2) fun u hu => ?_).trans
      (way_x (a := x) (b := -1 - D.plates) fun u hu => ?_)).trans
      (way_y (a := y) (b := 0) fun u hu => ?_)
    · have uz : u ≤ z := by omega
      exact ⟨by omega, (corner x y u).2 (by omega),
        fun h => solid (hollow_between D h (hollow_zero D h) uz cut)⟩
    · exact ⟨by omega, (corner u y _).2 (by omega), outer (.inl rfl)⟩
    · exact ⟨by omega, (corner _ u _).2 (by omega), outer (.inl rfl)⟩

/-- Each half of a plate is one block. -/
theorem plate_halves (D : Plan) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) :
    Whole (over (D.plate i)) ∧ Whole (under (D.plate i)) := by
  have full : ∀ x z, -1 - i ≤ x → x ≤ 8 * D.rods → -1 ≤ z → z ≤ 3 + D.plates - i →
      z = -1 ∨ 2 ≤ z → D.plate i x (3 * i + 1) z := by
    intro x z h1 h2 h3 h4 h
    refine ⟨rfl, h1, h2, h3, h4, ?_⟩
    rcases h with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  constructor
  · refine whole_of_root (-1, 3 * i + 1, 2) ⟨by show (1 : Int) ≤ 2; omega,
      full (-1) 2 (by omega) (by omega) (by omega) (by omega) (.inr (by omega))⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, h⟩
    have cut : 1 ≤ z := cut
    have cube : D.plate i x y z := h
    obtain ⟨hy, h1, h2, h3, h4, -⟩ := cube
    subst hy
    have row : ∀ z, 2 ≤ z → z ≤ 3 + D.plates - i →
        Way (over (D.plate i)) (x, 3 * i + 1, z) (-1, 3 * i + 1, 2) := fun z h3 h4 =>
      (way_x fun t ht =>
        ⟨by omega, full t z (by omega) (by omega) (by omega) h4 (.inr h3)⟩).trans
      (way_z fun t ht =>
        ⟨by omega, full (-1) t (by omega) (by omega) (by omega) (by omega) (.inr (by omega))⟩)
    by_cases e : z = 1
    · subst e
      have up : Way (over (D.plate i)) (x, 3 * i + 1, 1) (x, 3 * i + 1, 2) :=
        .step (.stay ⟨cut, h⟩) (.inr (.inr ⟨rfl, rfl, .inl rfl⟩))
          ⟨by show (1 : Int) ≤ 2; omega,
            full x 2 h1 h2 (by omega) (by omega) (.inr (by omega))⟩
      exact up.trans (row 2 (by omega) (by omega))
    · exact row z (by omega) h4
  · refine whole_of_root (-1, 3 * i + 1, -1) ⟨by show (-1 : Int) ≤ 0; omega,
      full (-1) (-1) (by omega) (by omega) (by omega) (by omega) (.inl rfl)⟩ ?_
    rintro ⟨x, y, z⟩ ⟨cut, h⟩
    have cut : z ≤ 0 := cut
    have cube : D.plate i x y z := h
    obtain ⟨hy, h1, h2, h3, h4, -⟩ := cube
    subst hy
    have row : Way (under (D.plate i)) (x, 3 * i + 1, -1) (-1, 3 * i + 1, -1) :=
      way_x fun t ht =>
        ⟨by omega, full t (-1) (by omega) (by omega) (by omega) (by omega) (.inl rfl)⟩
    by_cases e : z = 0
    · subst e
      have down : Way (under (D.plate i)) (x, 3 * i + 1, 0) (x, 3 * i + 1, -1) :=
        .step (.stay ⟨cut, h⟩) (.inr (.inr ⟨rfl, rfl, .inr rfl⟩))
          ⟨by show (-1 : Int) ≤ 0; omega,
            full x (-1) h1 h2 (by omega) (by omega) (.inl rfl)⟩
      exact down.trans row
    · have e : z = -1 := by omega
      subst e
      exact row

/-- Rod `r` stays in its lane of eight cubes, and it is one cube high. -/
theorem rod_lane (D : Plan) {r x y z : Int} {w : Bool × Bool}
    (h : Covers (D.rod r) (bit w.1, 0, bit w.2) x y z) :
    8 * r ≤ x ∧ x < 8 * r + 8 ∧ z = bit w.2 := by
  obtain ⟨hz, h⟩ := h
  have hz : z - bit w.2 = 0 := hz
  have p := bit_or w.1
  refine ⟨?_, ?_, by omega⟩
  all_goals
    rcases h with ⟨hx, -⟩ | ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, -, hx⟩ <;> simp only at hx <;> omega

/-- The cube of a raised piece lies below in the piece itself. -/
theorem raised {s : Solid} {h x y z : Int} (c : Covers s (0, 0, h) x y z) : s x y (z - h) := by
  have c : s (x - 0) (y - 0) (z - h) := c
  rwa [Int.sub_zero, Int.sub_zero] at c

/-- **The box can be put together.** Cut the walls and all plates once, on one level. Then every
piece is one block. In every full arrangement the lid, the upper halves of the plates, the rods
and the lower halves of the plates can be lifted straight up in this order. So the tray is filled
from above in the opposite order. -/
theorem box_opens [Listed V] [Listed H] {F : List (Rule (V ⊕ H))}
    (small : ∀ c, c ∈ F → c.length ≤ 3) {a : (box F).Part → Place} (fits : (box F).Fits a) :
    (∀ p, Whole (piece F a p)) ∧ Lifts (piece F a) Piece.turn := by
  obtain ⟨s, w, rfl, -⟩ := (fits_iff number_inj number_lt small a).1 fits
  have between := @hollow_between (plan number (size (V ⊕ H)) F)
  have zero := @hollow_zero (plan number (size (V ⊕ H)) F)
  have lane := fun {r x y z w} => @rod_lane (plan number (size (V ⊕ H)) F) r x y z w
  have layer : ∀ {i j : V ⊕ H} {x y u v : Int},
      Covers ((box F).shape (.inl i)) (0, bit (s i), 0) x y u →
      Covers ((box F).shape (.inl j)) (0, bit (s j), 0) x y v → i = j := by
    intro i j x y u v h h'
    have l : y - bit (s i) = 3 * (number i : Int) + 1 := h.1
    have m : y - bit (s j) = 3 * (number j : Int) + 1 := h'.1
    have p := bit_or (s i)
    have q := bit_or (s j)
    exact number_inj i j (by omega)
  constructor
  · have half := fun i : V ⊕ H => plate_halves (plan number (size (V ⊕ H)) F) (number i)
      (by omega) (Int.ofNat_lt.mpr (number_lt i))
    have ends := walls_halves (plan number (size (V ⊕ H)) F)
    rintro (_ | i | r | i | _)
    · exact ends.1
    · exact whole_covers _ (half i).1
    · exact whole_covers _ (rod_whole (plan number (size (V ⊕ H)) F) (plan_sound number_lt small)
        r.val (by omega) (Int.ofNat_lt.mpr r.isLt))
    · exact whole_covers _ (half i).2
    · exact ends.2
  · intro p q ne turn h x y z hp hq
    have hp := raised hp
    cases p with
    | lid =>
      have cut : 1 ≤ z - (h : Int) := hp.1
      have out : ¬ (box F).hollow x y z := fun c =>
        hp.2.2 (between (zero c) c (by omega) (by omega))
      cases q with
      | lid => exact ne rfl
      | top i => exact out (fits.inside (.inl i) x y z hq.2)
      | rod r => exact out (fits.inside (.inr r) x y z hq)
      | base i =>
        have below : z - 0 ≤ 0 := hq.1
        omega
      | tray =>
        have below : z ≤ 0 := hq.1
        omega
    | top i =>
      have cut : 1 ≤ z - (h : Int) - 0 := hp.1
      cases q with
      | lid => simp [Piece.turn] at turn
      | top j => exact ne (congrArg Piece.top (layer hp.2 hq.2))
      | rod r =>
        have high := (lane hq).2.2
        have two := bit_or (w r).2
        have e : z - (h : Int) = z := by omega
        rw [e] at hp
        exact fits.apart (.inl i) (.inr r) (fun e => nomatch e) x y z hp.2 hq
      | base j =>
        have below : z - 0 ≤ 0 := hq.1
        omega
      | tray =>
        have below : z ≤ 0 := hq.1
        omega
    | rod r =>
      have one := lane hp
      have two := bit_or (w r).2
      cases q with
      | rod t =>
        have other := lane hq
        exact ne (congrArg Piece.rod (Fin.ext (by omega)))
      | base j =>
        have below : z - 0 ≤ 0 := hq.1
        have e : z - (h : Int) = z := by omega
        rw [e] at hp
        exact fits.apart (.inr r) (.inl j) (fun e => nomatch e) x y z hp hq.2
      | tray =>
        have below : z ≤ 0 := hq.1
        have e : z - (h : Int) = z := by omega
        rw [e] at hp
        exact hq.2.2 (fits.inside (.inr r) x y z hp)
      | _ => simp [Piece.turn] at turn
    | base i =>
      cases q with
      | base j => exact ne (congrArg Piece.base (layer hp.2 hq.2))
      | tray =>
        have below : z ≤ 0 := hq.1
        have c := fits.inside (.inl i) x y (z - h) hp.2
        exact hq.2.2 (between c (zero c) (by omega) below)
      | _ => simp [Piece.turn] at turn
    | tray =>
      cases q with
      | tray => exact ne rfl
      | _ => simp [Piece.turn] at turn

end PlatesOnRods

#print axioms PlatesOnRods.rules_box
#print axioms PlatesOnRods.every_box
#print axioms PlatesOnRods.circuit_box
#print axioms PlatesOnRods.machine_box
#print axioms PlatesOnRods.box_iff_undoable
#print axioms PlatesOnRods.undoable_of_box
#print axioms PlatesOnRods.pushes_play
#print axioms PlatesOnRods.build_made
#print axioms PlatesOnRods.box_opens
#print axioms PlatesOnRods.steps_route
#print axioms PlatesOnRods.fits_iff
/-!
One latch joins reversible and one-way puzzles.

Prepend `PlatesOnRods.lean`.

In some puzzles every move can be reversed, as in the Rubik's Cube. Other puzzles have one-way
moves. A ball drops into a hole, or a part clicks into place. This file treats both kinds in one
theorem. A puzzle is a collection of positions with moves between them. A move may change as many
parts at once as it likes, and it may be one-way. A puzzle to solve also has a start and a goal
that can be reached. The theorems need neither of them, and `goals_alike` says what follows for the
goal.

The box. For every number N of positions, from 3 on, there is one closed box of loose solid blocks
that slide. Its plates have two places each. There is a switch plate for every ordered pair of
positions, a left row and a right row with one plate for every position, one latch plate and one
button plate. Some hidden plates and the rods of `PlatesOnRods.lean` hold them in order. The
switches are set before the play and then stay as they are. The latch works like the buckle of a
seat belt. It goes in at any time, and it comes out only while the button is in.

What is proved:

* `one_latch`. The box has 3 N^2 + 4 N - 8 solid parts and can be put together. For every puzzle
  with at most N positions, reversible or not, the switches can be set such that the box is this
  puzzle. It shows every position. Between any two full arrangements there is a play that changes
  the shown position exactly k times if and only if the puzzle has a solution with k moves. If the
  latch may also come out while the button is out, then the same box is the same puzzle with every
  move made reversible. So the latch is needed exactly when some move of the puzzle can't be
  reversed.
* `every_puzzle`. Every finite puzzle is such a box.
* `goals_alike`. The box has a solution exactly when the puzzle has one, the shortest solutions are
  equally long, and the box has no dead ends of its own.
* `one_way_needed`. A solid part that has slid can slide back. So no box of solid parts can make a
  one-way move as long as its house rules treat both directions alike. This holds for parts of any
  shape and number and for any way to read them.
* `switches_least`. Take any machine that plays all puzzles with N positions, each with its own
  setting of the switches. It has at least N (N - 1) switches. The box has exactly this number.
* `latch_plays` and `free_plays`. The same without solids, for pieces with two positions and rules.
* `rules_same`. The rules say it with at most three pieces each and N - 3 hidden pieces for each
  row.
* `slides_iff`. House rules about the shown plates mean the same for a box and for the puzzle that
  it shows. It holds for every box that shows a puzzle in the sense of `PlatesOnRods.lean`.

How the box works. While the latch is out we read the left row, and while it is in we read the
right row. Only one plate of the row that we read is on, and it shows the position. The other row
is free. The rods allow a plate u on the left and a plate v on the right to be on together only if
the switch from u to v is on. To move from u to v, turn on v in the right row and turn u off there.
This works when the switch allows it. Then push the latch in. Now the box shows v. Before the latch
comes out again the button has to go in, and while the button is in the rods allow nothing in the
right row that is not also on in the left row. So v goes on in the left row too, and when the latch
comes out both rows show v. The position changes when the latch goes in and at no other time. If
the latch could come out while the button is out, the left row could still hold u. Then the box
would step back from v to u. This is the same move in reverse, and it is the only new thing that
can happen.

The exact rule for the latch does not matter. `Latch` is the loosest rule and `Wheel` is the
strictest one. In `Wheel` latch and button move in one fixed order, as if a wheel with four stops
that turns only one way were pushing them. Every rule between the two gives the same puzzle.

What was known. Bosboom, Demaine and others, Walking through doors is hard, even without staircases
(2020, https://arxiv.org/abs/2006.01256), Theorem 2.4, show that doors which close behind a walker
simulate every finite gadget, one-way gadgets included. There a walker passes through many doors,
one for every state. Chung, Demaine and others, Gadgets and gizmos (2026,
https://arxiv.org/abs/2612.10147), treat such walks in general and single out the reversible ones.
Here nobody walks. The parts are the puzzle, one latch serves for all one-way moves, and the number
of moves is kept. For puzzles without one-way moves see `UniversalPuzzle.lean`. A targeted search
found no earlier source for one latch in all. That is not a proof that none exists.

What is not covered. The latch is a house rule. A spring, a pawl or the weight of the plate has to
do it in a real box, and its force is not treated. That the switches rest is also a house rule.
Nothing turns. Sliding in whole steps is treated, and free sliding with the latch rule is not. The
slides between two moves are not counted. The size follows the number of positions, which is far
too large for puzzles such as the Rubik's Cube. For reversible puzzles `SlimBox.lean` has a box
whose size follows the rules of the puzzle.
-/

namespace OneLatch
open PlatesOnRods

variable {I J P S : Type} {n m : Nat}

/-! ### Plays -/

/-- A play is a walk from one state to the next. The number counts how often the reading changes. -/
inductive Run (step : S → S → Prop) (read : S → P) (a : S) : Nat → S → Prop
  | stay : Run step read a 0 a
  | still {k b c} : Run step read a k b → step b c → read c = read b → Run step read a k c
  | turn {k b c} : Run step read a k b → step b c → read c ≠ read b →
      Run step read a (k + 1) c

section run

variable {step : S → S → Prop} {read : S → P} {a b c : S} {k l : Nat}

theorem Run.trans (p : Run step read a k b) (q : Run step read b l c) :
    Run step read a (k + l) c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

theorem Run.one (h : step a b) (e : read b = read a) : Run step read a 0 b := .still .stay h e

theorem Run.then (p : Run step read a 0 b) (q : Run step read b 0 c) : Run step read a 0 c :=
  p.trans q

end run

/-- Two rows of positions are combined. Of the second row only the places in `l` are used. -/
def blend (B C : Fin m → Bool) (l : List (Fin m)) (v : Fin m) : Bool :=
  B v || (C v && decide (v ∈ l))

/-- Turning on more and more pieces of a row, and turning them off again. -/
theorem grow {step : S → S → Prop} {read : S → P} (f : (Fin m → Bool) → S)
    (good : (Fin m → Bool) → Prop)
    (one : ∀ C D, good C → good D → OneMove C D → step (f C) (f D) ∧ read (f D) = read (f C))
    (B C : Fin m → Bool)
    (ok : ∀ D, (∀ v, B v = true → D v = true) → (∀ v, D v = true → B v = true ∨ C v = true) →
      good D) :
    ∀ l : List (Fin m), Run step read (f B) 0 (f (blend B C l)) ∧
      Run step read (f (blend B C l)) 0 (f B)
  | [] => by
    have e : blend B C [] = B := by
      funext v
      simp [blend]
    rw [e]
    exact ⟨.stay, .stay⟩
  | v :: l => by
    obtain ⟨up, down⟩ := grow f good one B C ok l
    have fine : ∀ l, good (blend B C l) := fun l => ok _ (fun v h => by simp [blend, h])
      (fun v h => by
        simp only [blend, Bool.or_eq_true, Bool.and_eq_true] at h
        exact h.imp id And.left)
    by_cases h : blend B C (v :: l) v = blend B C l v
    · have e : blend B C (v :: l) = blend B C l := by
        funext w
        by_cases hw : w = v
        · rw [hw, h]
        · simp [blend, hw]
      rw [e]
      exact ⟨up, down⟩
    · have go : OneMove (blend B C l) (blend B C (v :: l)) :=
        ⟨v, h, fun w hw => by simp [blend, hw]⟩
      have back : OneMove (blend B C (v :: l)) (blend B C l) :=
        ⟨v, fun e => h e.symm, fun w hw => by simp [blend, hw]⟩
      obtain ⟨s, e⟩ := one _ _ (fine l) (fine (v :: l)) go
      obtain ⟨s', e'⟩ := one _ _ (fine (v :: l)) (fine l) back
      exact ⟨.still up s e, (Run.one s' e').then down⟩

/-- A row can be exchanged for another one. First the new pieces are turned on, and then the old
ones are turned off. -/
theorem exchange {step : S → S → Prop} {read : S → P} (f : (Fin m → Bool) → S)
    (good : (Fin m → Bool) → Prop)
    (one : ∀ C D, good C → good D → OneMove C D → step (f C) (f D) ∧ read (f D) = read (f C))
    (B C : Fin m → Bool)
    (ok : ∀ D, ((∀ v, B v = true → D v = true) ∨ (∀ v, C v = true → D v = true)) →
      (∀ v, D v = true → B v = true ∨ C v = true) → good D) :
    Run step read (f B) 0 (f C) := by
  have up := (grow f good one B C (fun D h h' => ok D (Or.inl h) h') (fins m)).1
  have down := (grow f good one C B (fun D h h' => ok D (Or.inr h) fun v hv => (h' v hv).symm)
    (fins m)).2
  have e : blend B C (fins m) = blend C B (fins m) := by
    funext v
    simp only [blend, fins_complete, decide_True, Bool.and_true]
    exact Bool.or_comm _ _
  rw [e] at up
  exact up.then down

/-! ### The machine -/

/-- The parts that carry the puzzle. The positions are numbered from 0 to `n + 2`. There are two
rows with one piece for every position, a latch and a button. The switch `switch u i` belongs to
the position `u` and to the `i`-th position other than `u`. -/
inductive Shown (n : Nat)
  | switch (u : Fin (n + 3)) (i : Fin (n + 2))
  | left (u : Fin (n + 3))
  | right (v : Fin (n + 3))
  | latch
  | button

/-- The `i`-th position other than `u`. -/
def other (u : Fin (n + 3)) (i : Fin (n + 2)) : Fin (n + 3) :=
  if i.val < u.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem other_ne (u : Fin (n + 3)) (i : Fin (n + 2)) : other u i ≠ u := by
  intro e
  have h := congrArg Fin.val e
  unfold other at h
  split at h <;> simp only at h <;> omega

theorem other_onto {u v : Fin (n + 3)} (ne : u ≠ v) : ∃ i, other u i = v := by
  have h : u.val ≠ v.val := fun e => ne (Fin.ext e)
  by_cases lt : v.val < u.val
  · refine ⟨⟨v.val, by omega⟩, ?_⟩
    unfold other
    rw [if_pos lt]
  · refine ⟨⟨v.val - 1, by omega⟩, Fin.ext ?_⟩
    unfold other
    rw [if_neg (by simp only; omega)]
    simp only
    omega

/-- The switches allow the step from `u` to `v`, or there is nothing to do. -/
def Linked (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u v : Fin (n + 3)) : Prop :=
  ∀ i, other u i = v → σ u i = true

theorem linked_self (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : Linked σ u u :=
  fun i e => absurd e (other_ne u i)

/-- The legal states. -/
structure Legal (s : Shown n → Bool) : Prop where
  /-- A piece of the left row and a piece of the right row are on together only if their switch
  allows it. -/
  linked : ∀ u i, s (.left u) = true → s (.right (other u i)) = true → s (.switch u i) = true
  /-- Some piece of each row is on. -/
  someLeft : ∃ u, s (.left u) = true
  someRight : ∃ v, s (.right v) = true
  /-- While the latch is out, only one piece of the left row is on. -/
  oneLeft : s .latch = false → ∀ u v, s (.left u) = true → s (.left v) = true → u = v
  /-- While the latch is in, only one piece of the right row is on. -/
  oneRight : s .latch = true → ∀ u v, s (.right u) = true → s (.right v) = true → u = v
  /-- While the button is in, every position that is on in the right row is also on in the left
  row. -/
  home : s .button = true → ∀ v, s (.right v) = true → s (.left v) = true

/-- The first position that is on. -/
def first (f : Fin (n + 3) → Bool) : Fin (n + 3) :=
  ((fins (n + 3)).find? f).getD ⟨0, by omega⟩

theorem first_on {f : Fin (n + 3) → Bool} (h : ∃ u, f u = true) : f (first f) = true := by
  obtain ⟨u, hu⟩ := h
  unfold first
  cases e : (fins (n + 3)).find? f with
  | none => exact absurd hu (List.find?_eq_none.1 e u (fins_complete _ u))
  | some v => exact List.find?_some e

/-- The position that the machine shows. While the latch is out it is the one in the left row, and
while the latch is in it is the one in the right row. -/
def seen (s : Shown n → Bool) : Fin (n + 3) :=
  if s .latch then first fun v => s (.right v) else first fun u => s (.left u)

section legal

variable {s t : Shown n → Bool}

theorem Legal.left (h : Legal s) (out : s .latch = false) : s (.left (seen s)) = true := by
  have e : seen s = first fun u => s (.left u) := by
    unfold seen
    rw [out]
    rfl
  rw [e]
  exact first_on (f := fun u => s (.left u)) h.someLeft

theorem Legal.right (h : Legal s) (into : s .latch = true) : s (.right (seen s)) = true := by
  have e : seen s = first fun u => s (.right u) := by
    unfold seen
    rw [into]
    rfl
  rw [e]
  exact first_on (f := fun u => s (.right u)) h.someRight

theorem Legal.left_iff (h : Legal s) (out : s .latch = false) (u : Fin (n + 3)) :
    s (.left u) = true ↔ u = seen s :=
  ⟨fun hu => h.oneLeft out _ _ hu (h.left out), fun e => e ▸ h.left out⟩

theorem Legal.right_iff (h : Legal s) (into : s .latch = true) (v : Fin (n + 3)) :
    s (.right v) = true ↔ v = seen s :=
  ⟨fun hv => h.oneRight into _ _ hv (h.right into), fun e => e ▸ h.right into⟩

end legal

/-- The switches stay as they are. -/
def Kept (s t : Shown n → Bool) : Prop := ∀ u i, t (.switch u i) = s (.switch u i)

/-- **What one move can do.** The switches are left alone. Then the shown position stays, or the
latch goes in and the step is allowed by the switches, or the latch comes out while the button is
out. In the last case the same step is made backwards. -/
theorem seen_step {s t : Shown n → Bool} (hs : Legal s) (ht : Legal t) (move : OneMove s t)
    (kept : Kept s t) :
    seen t = seen s ∨
      (s .latch = false ∧ t .latch = true ∧
        Linked (fun u i => s (.switch u i)) (seen s) (seen t)) ∨
      (s .latch = true ∧ t .latch = false ∧ s .button = false ∧
        Linked (fun u i => s (.switch u i)) (seen t) (seen s)) := by
  obtain ⟨x, hx, rest⟩ := move
  cases x with
  | switch u i => exact absurd (kept u i) hx
  | left u =>
    left
    have latch : t .latch = s .latch := rest _ (by simp)
    cases c : s .latch with
    | true =>
      have a := ht.right (latch.trans c)
      rw [rest _ (by simp)] at a
      exact (hs.right_iff c _).1 a
    | false =>
      -- Only one piece of the left row is on before and after, so no such piece has moved.
      exfalso
      have a := hs.left_iff c u
      have b := ht.left_iff (latch.trans c) u
      by_cases e : u = seen s
      · have e' : t (.left u) ≠ true := by
          rw [← a.2 e]
          exact hx
        have h := ht.left (latch.trans c)
        have ne : seen t ≠ u := fun h' => e' (h' ▸ h)
        rw [rest _ (by simpa using ne)] at h
        exact ne (((hs.left_iff c _).1 h).trans e.symm)
      · have off : s (.left u) = false := by
          cases h : s (.left u) with
          | false => rfl
          | true => exact absurd (a.1 h) e
        have on : t (.left u) = true := by
          cases h : t (.left u) with
          | true => rfl
          | false => exact absurd (h.trans off.symm) hx
        have h := hs.left c
        have ne : seen s ≠ u := fun h' => e h'.symm
        rw [← rest _ (by simpa using ne)] at h
        exact ne (((ht.left_iff (latch.trans c) _).1 h).trans (b.1 on).symm)
  | right u =>
    left
    have latch : t .latch = s .latch := rest _ (by simp)
    cases c : s .latch with
    | false =>
      have a := ht.left (latch.trans c)
      rw [rest _ (by simp)] at a
      exact (hs.left_iff c _).1 a
    | true =>
      exfalso
      have a := hs.right_iff c u
      have b := ht.right_iff (latch.trans c) u
      by_cases e : u = seen s
      · have e' : t (.right u) ≠ true := by
          rw [← a.2 e]
          exact hx
        have h := ht.right (latch.trans c)
        have ne : seen t ≠ u := fun h' => e' (h' ▸ h)
        rw [rest _ (by simpa using ne)] at h
        exact ne (((hs.right_iff c _).1 h).trans e.symm)
      · have off : s (.right u) = false := by
          cases h : s (.right u) with
          | false => rfl
          | true => exact absurd (a.1 h) e
        have on : t (.right u) = true := by
          cases h : t (.right u) with
          | true => rfl
          | false => exact absurd (h.trans off.symm) hx
        have h := hs.right c
        have ne : seen s ≠ u := fun h' => e h'.symm
        rw [← rest _ (by simpa using ne)] at h
        exact ne (((ht.right_iff (latch.trans c) _).1 h).trans (b.1 on).symm)
  | latch =>
    have same : ∀ x, x ≠ Shown.latch → t x = s x := rest
    cases c : s .latch with
    | false =>
      have c' : t .latch = true := by
        cases h : t .latch with
        | true => rfl
        | false => exact absurd (h.trans c.symm) hx
      refine Or.inr (Or.inl ⟨rfl, c', fun i e => ?_⟩)
      have a := ht.right c'
      rw [same _ (by simp)] at a
      exact hs.linked _ i (hs.left c) (e ▸ a)
    | true =>
      have c' : t .latch = false := by
        cases h : t .latch with
        | false => rfl
        | true => exact absurd (h.trans c.symm) hx
      cases d : s .button with
      | true =>
        left
        have a := hs.home d _ (hs.right c)
        rw [← same _ (by simp)] at a
        exact ((ht.left_iff c' _).1 a).symm
      | false =>
        refine Or.inr (Or.inr ⟨rfl, c', rfl, fun i e => ?_⟩)
        have a := ht.left c'
        rw [same _ (by simp)] at a
        exact hs.linked _ i a (e ▸ hs.right c)
  | button =>
    left
    have latch : t .latch = s .latch := rest _ (by simp)
    cases c : s .latch with
    | true =>
      have a := ht.right (latch.trans c)
      rw [rest _ (by simp)] at a
      exact (hs.right_iff c _).1 a
    | false =>
      have a := ht.left (latch.trans c)
      rw [rest _ (by simp)] at a
      exact (hs.left_iff c _).1 a

/-! ### House rules -/

/-- **The latch.** The switches stay as they are. The latch can go in at any time. It comes out only
while the button is in. -/
def Latch (s t : Shown n → Bool) : Prop :=
  Kept s t ∧ (s .latch = true → t .latch = false → s .button = true)

/-- One round of the wheel. The first number is the latch and the second one is the button. -/
def next : Bool × Bool → Bool × Bool
  | (false, false) => (true, false)
  | (true, false) => (true, true)
  | (true, true) => (false, true)
  | (false, true) => (false, false)

/-- **The wheel.** A stricter rule. Latch and button are moved in one fixed order: latch in, button
in, latch out, button out. So they work like a wheel with four stops that turns only one way. -/
def Wheel (s t : Shown n → Bool) : Prop :=
  Kept s t ∧ ((t .latch, t .button) = (s .latch, s .button) ∨
    (t .latch, t .button) = next (s .latch, s .button))

theorem wheel_latch {s t : Shown n → Bool} (h : Wheel s t) : Latch s t := by
  refine ⟨h.1, fun a b => ?_⟩
  have h := h.2
  rw [a, b] at h
  cases c : s .button with
  | true => rfl
  | false =>
    rw [c] at h
    simp [next] at h

/-- A legal move of one piece that obeys the rule `law`. -/
def Moves (law : (I → Bool) → (I → Bool) → Prop) (L : (I → Bool) → Prop) (s t : I → Bool) : Prop :=
  L s ∧ L t ∧ OneMove s t ∧ law s t

/-! ### The states that are used -/

/-- A state put together from its parts. -/
def state (σ : Fin (n + 3) → Fin (n + 2) → Bool) (A B : Fin (n + 3) → Bool) (p q : Bool) :
    Shown n → Bool
  | .switch u i => σ u i
  | .left u => A u
  | .right v => B v
  | .latch => p
  | .button => q

theorem state_eq (s : Shown n → Bool) :
    s = state (fun u i => s (.switch u i)) (fun u => s (.left u)) (fun v => s (.right v))
      (s .latch) (s .button) := by
  funext x
  cases x <;> rfl

/-- The row in which only `u` is on. -/
def only (u v : Fin (n + 3)) : Bool := decide (v = u)

theorem only_iff {u v : Fin (n + 3)} : only u v = true ↔ v = u := decide_eq_true_iff _

section runs

variable {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u v : Fin (n + 3)} {A B : Fin (n + 3) → Bool}
  {q : Bool}

theorem legal_out (some : ∃ v, B v = true) (link : ∀ v, B v = true → Linked σ u v)
    (home : q = true → ∀ v, B v = true → v = u) : Legal (state σ (only u) B false q) where
  linked x i hx hi := by
    have e : x = u := only_iff.1 hx
    subst e
    exact link _ hi i rfl
  someLeft := ⟨u, only_iff.2 rfl⟩
  someRight := some
  oneLeft _ x y hx hy := (only_iff.1 hx).trans (only_iff.1 hy).symm
  oneRight h := absurd h (by simp [state])
  home hq v hv := only_iff.2 (home hq v hv)

theorem legal_in (some : ∃ u, A u = true) (link : ∀ u, A u = true → Linked σ u v)
    (home : q = true → A v = true) : Legal (state σ A (only v) true q) where
  linked x i hx hi := link x hx i (only_iff.1 hi)
  someLeft := some
  someRight := ⟨v, only_iff.2 rfl⟩
  oneLeft h := absurd h (by simp [state])
  oneRight _ x y hx hy := (only_iff.1 hx).trans (only_iff.1 hy).symm
  home hq x hx := by
    have e : x = v := only_iff.1 hx
    exact e ▸ home hq

theorem seen_out (h : Legal (state σ (only u) B false q)) : seen (state σ (only u) B false q) = u :=
  ((h.left_iff rfl u).1 (only_iff.2 rfl)).symm

theorem seen_in (h : Legal (state σ A (only v) true q)) : seen (state σ A (only v) true q) = v :=
  ((h.right_iff rfl v).1 (only_iff.2 rfl)).symm

variable {law : (Shown n → Bool) → (Shown n → Bool) → Prop} (wheel : ∀ s t, Wheel s t → law s t)
  (name : Fin (n + 3) → P)

/-- The reading of the machine. -/
def reading (name : Fin (n + 3) → P) (s : Shown n → Bool) : P := name (seen s)

/-- The state to which we always come back. Only `u` is on in both rows, and latch and button are
out. -/
def calm (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : Shown n → Bool :=
  state σ (only u) (only u) false false

theorem link_to (x : Fin (n + 3)) (h : only v x = true) : Linked σ x v :=
  (only_iff.1 h) ▸ linked_self σ v

theorem link_from (x : Fin (n + 3)) (h : only v x = true) : Linked σ v x :=
  (only_iff.1 h) ▸ linked_self σ v

theorem some_only (v : Fin (n + 3)) : ∃ x, only v x = true := ⟨v, only_iff.2 rfl⟩

theorem calm_legal (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : Legal (calm σ u) :=
  legal_out (some_only u) link_from (by simp)

theorem calm_seen (σ : Fin (n + 3) → Fin (n + 2) → Bool) (u : Fin (n + 3)) : seen (calm σ u) = u :=
  seen_out (calm_legal σ u)

/-- A legal move that keeps the shown position. -/
theorem quiet {s t : Shown n → Bool} (h : Moves law Legal s t) (e : seen t = seen s) :
    Run (Moves law Legal) (reading name) s 0 t := .one h (congrArg name e)

include wheel

/-- While the latch and the button are out, the right row can be changed as one likes. -/
theorem edit_right {C : Fin (n + 3) → Bool} (hB : ∃ v, B v = true) (hC : ∃ v, C v = true)
    (linkB : ∀ v, B v = true → Linked σ u v) (linkC : ∀ v, C v = true → Linked σ u v) :
    Run (Moves law Legal) (reading name) (state σ (only u) B false false) 0
      (state σ (only u) C false false) := by
  refine exchange (fun D => state σ (only u) D false false)
    (fun D => (∃ v, D v = true) ∧ ∀ v, D v = true → Linked σ u v) ?_ B C ?_
  · intro D E hD hE ⟨x, hx, rest⟩
    have legal : ∀ D : Fin (n + 3) → Bool, ((∃ v, D v = true) ∧ ∀ v, D v = true → Linked σ u v) →
        Legal (state σ (only u) D false false) := fun D h => legal_out h.1 h.2 (by simp)
    refine ⟨⟨legal D hD, legal E hE, ⟨.right x, hx, ?_⟩,
      wheel _ _ ⟨fun _ _ => rfl, Or.inl rfl⟩⟩, ?_⟩
    · intro y hy
      cases y with
      | right y => exact rest y fun e => hy (by rw [e])
      | _ => rfl
    · show name _ = name _
      rw [seen_out (legal D hD), seen_out (legal E hE)]
  · intro D big small
    refine ⟨?_, fun v hv => (small v hv).elim (linkB v) (linkC v)⟩
    rcases big with h | h
    · obtain ⟨v, hv⟩ := hB
      exact ⟨v, h v hv⟩
    · obtain ⟨v, hv⟩ := hC
      exact ⟨v, h v hv⟩

/-- While the latch is in, the left row can be changed. With the button in, the shown position has
to stay on. -/
theorem edit_left {C : Fin (n + 3) → Bool} (hA : ∃ u, A u = true) (hC : ∃ u, C u = true)
    (linkA : ∀ u, A u = true → Linked σ u v) (linkC : ∀ u, C u = true → Linked σ u v)
    (homeA : q = true → A v = true) (homeC : q = true → C v = true) :
    Run (Moves law Legal) (reading name) (state σ A (only v) true q) 0
      (state σ C (only v) true q) := by
  refine exchange (fun D => state σ D (only v) true q)
    (fun D => (∃ u, D u = true) ∧ (∀ u, D u = true → Linked σ u v) ∧ (q = true → D v = true)) ?_
    A C ?_
  · intro D E hD hE ⟨x, hx, rest⟩
    have legal : ∀ D : Fin (n + 3) → Bool, ((∃ u, D u = true) ∧
        (∀ u, D u = true → Linked σ u v) ∧ (q = true → D v = true)) →
        Legal (state σ D (only v) true q) := fun D h => legal_in h.1 h.2.1 h.2.2
    refine ⟨⟨legal D hD, legal E hE, ⟨.left x, hx, ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inl rfl⟩⟩, ?_⟩
    · intro y hy
      cases y with
      | left y => exact rest y fun e => hy (by rw [e])
      | _ => rfl
    · show name _ = name _
      rw [seen_in (legal D hD), seen_in (legal E hE)]
  · intro D big small
    refine ⟨?_, fun v hv => (small v hv).elim (linkA v) (linkC v), fun hq => ?_⟩
    · rcases big with h | h
      · obtain ⟨v, hv⟩ := hA
        exact ⟨v, h v hv⟩
      · obtain ⟨v, hv⟩ := hC
        exact ⟨v, h v hv⟩
    · exact big.elim (fun h => h v (homeA hq)) (fun h => h v (homeC hq))

/-- The latch goes in. -/
theorem push_latch (link : Linked σ u v) :
    Moves law Legal (state σ (only u) (only v) false false)
      (state σ (only u) (only v) true false) := by
  refine ⟨legal_out (some_only v) (fun x hx => (only_iff.1 hx) ▸ link) (by simp),
    legal_in (some_only u) (fun x hx => (only_iff.1 hx) ▸ link) (by simp),
    ⟨.latch, by simp [state], ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  intro y hy
  cases y <;> first | rfl | exact absurd rfl hy

/-- The button goes in. -/
theorem push_button : Moves law Legal (state σ (only v) (only v) true false)
    (state σ (only v) (only v) true true) := by
  refine ⟨legal_in (some_only v) link_to (by simp),
    legal_in (some_only v) link_to fun _ => only_iff.2 rfl,
    ⟨.button, by simp [state], ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  intro y hy
  cases y <;> first | rfl | exact absurd rfl hy

/-- The latch comes out. -/
theorem free_latch : Moves law Legal (state σ (only v) (only v) true true)
    (state σ (only v) (only v) false true) := by
  refine ⟨legal_in (some_only v) link_to fun _ => only_iff.2 rfl,
    legal_out (some_only v) link_from fun _ x hx => only_iff.1 hx,
    ⟨.latch, by simp [state], ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  intro y hy
  cases y <;> first | rfl | exact absurd rfl hy

/-- The button comes out. -/
theorem free_button : Moves law Legal (state σ (only v) (only v) false true)
    (state σ (only v) (only v) false false) := by
  refine ⟨legal_out (some_only v) link_from fun _ x hx => only_iff.1 hx,
    legal_out (some_only v) link_from (by simp),
    ⟨.button, by simp [state], ?_⟩, wheel _ _ ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  intro y hy
  cases y <;> first | rfl | exact absurd rfl hy

/-- From `calm σ v` to the state in which the latch is in and the rows are as before. -/
theorem calm_in : Run (Moves law Legal) (reading name) (calm σ v) 0
    (state σ (only v) (only v) true false) :=
  quiet name (push_latch wheel (linked_self σ v))
    ((seen_in (push_latch wheel (linked_self σ v)).2.1).trans (calm_seen σ v).symm)

/-- From there the button and the latch bring us back. -/
theorem in_pressed : Run (Moves law Legal) (reading name) (state σ (only v) (only v) true false) 0
    (state σ (only v) (only v) true true) :=
  quiet name (push_button wheel) ((seen_in (push_button wheel).2.1).trans
    (seen_in (push_button wheel).1).symm)

theorem pressed_out : Run (Moves law Legal) (reading name) (state σ (only v) (only v) true true) 0
    (state σ (only v) (only v) false true) :=
  quiet name (free_latch wheel) ((seen_out (free_latch wheel).2.1).trans
    (seen_in (free_latch wheel).1).symm)

theorem out_calm : Run (Moves law Legal) (reading name) (state σ (only v) (only v) false true) 0
    (calm σ v) :=
  quiet name (free_button wheel) ((calm_seen σ v).trans (seen_out (free_button wheel).1).symm)

/-- **Every state can be put in order, and every state can be reached from there.** The shown
position stays the same all the time. -/
theorem settle {s : Shown n → Bool} (hs : Legal s) (hσ : ∀ u i, s (.switch u i) = σ u i) :
    Run (Moves law Legal) (reading name) s 0 (calm σ (seen s)) ∧
      Run (Moves law Legal) (reading name) (calm σ (seen s)) 0 s := by
  obtain ⟨v, hv⟩ : ∃ v, v = seen s := ⟨_, rfl⟩
  rw [← hv]
  have sw : (fun u i => s (.switch u i)) = σ := funext fun u => funext fun i => hσ u i
  cases p : s .latch with
  | false =>
    have left : (fun u => s (.left u)) = only v := by
      funext u
      rw [Bool.eq_iff_iff, hs.left_iff p u, only_iff, hv]
    have right : ∀ x, s (.right x) = true → Linked σ v x := fun x hx i e => by
      have h := hs.linked v i (by rw [hv]; exact hs.left p) (by rw [e]; exact hx)
      rw [← hσ]
      exact h
    cases q : s .button with
    | false =>
      have e := state_eq s
      rw [sw, left, p, q] at e
      rw [e]
      exact ⟨edit_right wheel name hs.someRight (some_only v) right link_from,
        edit_right wheel name (some_only v) hs.someRight link_from right⟩
    | true =>
      have only_right : (fun u => s (.right u)) = only v := by
        have sub : ∀ x, s (.right x) = true → x = v := fun x hx => by
          rw [hv]
          exact (hs.left_iff p x).1 (hs.home q x hx)
        funext x
        rw [Bool.eq_iff_iff, only_iff]
        refine ⟨sub x, fun e => ?_⟩
        obtain ⟨y, hy⟩ := hs.someRight
        rw [e, ← sub y hy]
        exact hy
      have e := state_eq s
      rw [sw, left, only_right, p, q] at e
      rw [e]
      exact ⟨out_calm wheel name, ((calm_in wheel name).then (in_pressed wheel name)).then
        (pressed_out wheel name)⟩
  | true =>
    have right : (fun u => s (.right u)) = only v := by
      funext u
      rw [Bool.eq_iff_iff, hs.right_iff p u, only_iff, hv]
    have left : ∀ x, s (.left x) = true → Linked σ x v := fun x hx i e => by
      have h := hs.linked x i hx (by rw [e, hv]; exact hs.right p)
      rw [← hσ]
      exact h
    cases q : s .button with
    | false =>
      have e := state_eq s
      rw [sw, right, p, q] at e
      rw [e]
      exact ⟨((edit_left wheel name hs.someLeft (some_only v) left link_to (by simp)
          (by simp)).then (in_pressed wheel name)).then
            ((pressed_out wheel name).then (out_calm wheel name)),
        (calm_in wheel name).then (edit_left wheel name (some_only v) hs.someLeft link_to left
          (by simp) (by simp))⟩
    | true =>
      have on : s (.left v) = true := hs.home q v (by rw [hv]; exact hs.right p)
      have e := state_eq s
      rw [sw, right, p, q] at e
      rw [e]
      exact ⟨(edit_left wheel name hs.someLeft (some_only v) left link_to (fun _ => on)
          (fun _ => only_iff.2 rfl)).then ((pressed_out wheel name).then (out_calm wheel name)),
        ((calm_in wheel name).then (in_pressed wheel name)).then
          (edit_left wheel name (some_only v) hs.someLeft link_to left
            (fun _ => only_iff.2 rfl) (fun _ => on))⟩

/-- **A step.** When the switches allow the step from `u` to `v`, the latch makes it. The reading
changes once, or not at all if the two positions have the same name. -/
theorem cross (link : Linked σ u v) :
    (name v = name u → Run (Moves law Legal) (reading name) (calm σ u) 0 (calm σ v)) ∧
      (name v ≠ name u → Run (Moves law Legal) (reading name) (calm σ u) 1 (calm σ v)) := by
  have go := push_latch (σ := σ) wheel link
  have before : reading name (state σ (only u) (only v) false false) = name u :=
    congrArg name (seen_out go.1)
  have after : reading name (state σ (only u) (only v) true false) = name v :=
    congrArg name (seen_in go.2.1)
  have first : Run (Moves law Legal) (reading name) (calm σ u) 0
      (state σ (only u) (only v) false false) :=
    edit_right wheel name (some_only u) (some_only v) link_from
      fun x hx => (only_iff.1 hx) ▸ link
  have last := (settle wheel name go.2.1 (σ := σ) fun _ _ => rfl).1
  rw [seen_in go.2.1] at last
  constructor
  · intro e
    exact (first.still go (by rw [before, after, e])).then last
  · intro e
    exact (first.turn go (by rw [before, after]; exact e)).trans last

end runs

/-- Without the latch the same step can be made backwards. -/
theorem cross_back {σ : Fin (n + 3) → Fin (n + 2) → Bool} {u v : Fin (n + 3)}
    (name : Fin (n + 3) → P) (link : Linked σ u v) (ne : name u ≠ name v) :
    Run (Moves Kept Legal) (reading name) (calm σ v) 1 (calm σ u) := by
  have wheel : ∀ s t : Shown n → Bool, Wheel s t → Kept s t := fun _ _ h => h.1
  have go := push_latch (σ := σ) wheel link
  have before : reading name (state σ (only u) (only v) false false) = name u :=
    congrArg name (seen_out go.1)
  have after : reading name (state σ (only u) (only v) true false) = name v :=
    congrArg name (seen_in go.2.1)
  have first := (settle wheel name go.2.1 (σ := σ) fun _ _ => rfl).2
  have last := (settle wheel name go.1 (σ := σ) fun _ _ => rfl).1
  rw [seen_in go.2.1] at first
  rw [seen_out go.1] at last
  obtain ⟨x, hx, same⟩ := go.2.2.1
  have back : Moves Kept Legal (state σ (only u) (only v) true false)
      (state σ (only u) (only v) false false) :=
    ⟨go.2.1, go.1, ⟨x, fun e => hx e.symm, fun y hy => (same y hy).symm⟩, fun _ _ => rfl⟩
  have turn := Run.turn first back (by rw [before, after]; exact ne)
  exact turn.trans last

/-! ### The machine is the puzzle -/

/-- The puzzle in which every move of `Z` may also be made backwards. -/
def both (Z : Puzzle P) : Puzzle P where
  move p q := Z.move p q ∨ Z.move q p
  changes p h := h.elim (Z.changes p) (Z.changes p)

open Classical in
/-- The switches for the puzzle `Z`. A switch is on when its two positions have the same name or
when the puzzle has a move from the first one to the second one. -/
noncomputable def code (name : Fin (n + 3) → P) (Z : Puzzle P) (u : Fin (n + 3)) (i : Fin (n + 2)) :
    Bool :=
  decide (name u = name (other u i) ∨ Z.move (name u) (name (other u i)))

open Classical in
theorem code_linked {name : Fin (n + 3) → P} {Z : Puzzle P} {u v : Fin (n + 3)} :
    Linked (code name Z) u v ↔ name u = name v ∨ Z.move (name u) (name v) := by
  constructor
  · intro h
    by_cases e : u = v
    · exact Or.inl (congrArg name e)
    · obtain ⟨i, hi⟩ := other_onto e
      have on := of_decide_eq_true (h i hi)
      rw [hi] at on
      exact on
  · intro h i hi
    subst hi
    exact decide_eq_true h

/-- The switches of the state `s` are set to `σ`. -/
def Set (σ : Fin (n + 3) → Fin (n + 2) → Bool) (s : Shown n → Bool) : Prop :=
  ∀ u i, s (.switch u i) = σ u i

/-- Every play is a solution. -/
theorem project {law : (Shown n → Bool) → (Shown n → Bool) → Prop} {σ} (name : Fin (n + 3) → P)
    (W : Puzzle P) (kept : ∀ s t, law s t → Kept s t)
    (one : ∀ s t, Set σ s → Moves law Legal s t → reading name t ≠ reading name s →
      W.move (reading name s) (reading name t))
    {s t : Shown n → Bool} {k : Nat} (hs : Set σ s)
    (p : Run (Moves law Legal) (reading name) s k t) :
    Set σ t ∧ W.Route (reading name s) k (reading name t) := by
  induction p with
  | stay => exact ⟨hs, .stay⟩
  | still _ h e ih => exact ⟨fun u i => (kept _ _ h.2.2.2 u i).trans (ih.1 u i), e ▸ ih.2⟩
  | turn _ h e ih =>
    exact ⟨fun u i => (kept _ _ h.2.2.2 u i).trans (ih.1 u i), .move ih.2 (one _ _ ih.1 h e)⟩

/-- Every solution can be played, from every state to every state. -/
theorem lift_route {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p)
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {W : Puzzle P}
    (same : ∀ u v, name u = name v → Linked σ u v)
    (one : ∀ u v, W.move (name u) (name v) →
      Run (Moves law Legal) (reading name) (calm σ u) 1 (calm σ v))
    {s t : Shown n → Bool} {k : Nat} (hs : Legal s) (ht : Legal t) (sσ : Set σ s) (tσ : Set σ t)
    (r : W.Route (reading name s) k (reading name t)) :
    Run (Moves law Legal) (reading name) s k t := by
  have reach : ∀ {k q}, W.Route (reading name s) k q →
      ∃ v, name v = q ∧ Run (Moves law Legal) (reading name) s k (calm σ v) := by
    intro k q r
    induction r with
    | stay => exact ⟨seen s, rfl, (settle wheel name hs sσ).1⟩
    | @move k q r _ step ih =>
      obtain ⟨v, hv, p⟩ := ih
      obtain ⟨w, hw⟩ := onto r
      rw [← hv, ← hw] at step
      exact ⟨w, hw, p.trans (one v w step)⟩
  obtain ⟨v, hv, p⟩ := reach r
  have link : Linked σ v (seen t) := same _ _ hv
  exact (p.trans ((cross wheel name link).1 hv.symm)).trans (settle wheel name ht tσ).2

/-- **With the latch the machine is the puzzle.** The puzzle may have one-way moves. Every rule
between the wheel and the latch will do. -/
theorem latch_plays {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) (latch : ∀ s t, law s t → Latch s t)
    {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P)
    {s t : Shown n → Bool} (hs : Legal s) (ht : Legal t) (sσ : Set (code name Z) s)
    (tσ : Set (code name Z) t) (k : Nat) :
    Run (Moves law Legal) (reading name) s k t ↔
      Z.Route (reading name s) k (reading name t) := by
  constructor
  · refine fun p => (project name Z (fun s t h => (latch s t h).1) ?_ sσ p).2
    intro s t sσ ⟨hs, ht, move, obey⟩ ne
    have eq : (fun u i => s (.switch u i)) = code name Z :=
      funext fun u => funext fun i => sσ u i
    rcases seen_step hs ht move (latch s t obey).1 with h | ⟨_, _, h⟩ | ⟨a, b, c, _⟩
    · exact absurd (congrArg name h) ne
    · rw [eq] at h
      exact (code_linked.1 h).resolve_left fun e => ne e.symm
    · rw [(latch s t obey).2 a b] at c
      exact absurd c (by simp)
  · refine lift_route wheel onto (fun u v e => code_linked.2 (Or.inl e)) ?_ hs ht sσ tσ
    intro u v step
    exact (cross wheel name (code_linked.2 (Or.inr step))).2
      fun e => Z.changes _ (e ▸ step)

/-- **Without the latch the machine is the same puzzle with every move made reversible.** -/
theorem free_plays {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P)
    {s t : Shown n → Bool} (hs : Legal s) (ht : Legal t) (sσ : Set (code name Z) s)
    (tσ : Set (code name Z) t) (k : Nat) :
    Run (Moves Kept Legal) (reading name) s k t ↔
      (both Z).Route (reading name s) k (reading name t) := by
  have wheel : ∀ s t : Shown n → Bool, Wheel s t → Kept s t := fun _ _ h => h.1
  constructor
  · refine fun p => (project name (both Z) (fun _ _ h => h) ?_ sσ p).2
    intro s t sσ ⟨hs, ht, move, obey⟩ ne
    have eq : (fun u i => s (.switch u i)) = code name Z :=
      funext fun u => funext fun i => sσ u i
    rcases seen_step hs ht move obey with h | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
    · exact absurd (congrArg name h) ne
    · rw [eq] at h
      exact Or.inl ((code_linked.1 h).resolve_left fun e => ne e.symm)
    · rw [eq] at h
      exact Or.inr ((code_linked.1 h).resolve_left ne)
  · refine lift_route wheel onto (fun u v e => code_linked.2 (Or.inl e)) ?_ hs ht sσ tσ
    intro u v step
    have ne : name v ≠ name u := fun e => (both Z).changes _ (e ▸ step)
    rcases step with step | step
    · exact (cross wheel name (code_linked.2 (Or.inr step))).2 ne
    · exact cross_back name (code_linked.2 (Or.inr step)) ne

/-! ### Short rules

"Some piece of this row is on" names many pieces. We cut it into rules on three pieces. Helper
piece `i` may be on only if some position after `i + 1` is on. -/

/-- The choice that says: some later position of the row will be on. At the start and at the end of
the row no helper is needed. -/
def carry (R : Fin (n + 3) → I) (M : Fin n → I) (i : Nat) : I × Bool :=
  if i = 0 then (R ⟨0, by omega⟩, false)
  else if h : i - 1 < n then (M ⟨i - 1, h⟩, true)
  else (R ⟨n + 2, by omega⟩, true)

/-- Rule number `i` of the chain. -/
def chain (R : Fin (n + 3) → I) (M : Fin n → I) (i : Fin (n + 1)) : Rule I :=
  [((carry R M i.val).1, !(carry R M i.val).2), (R ⟨i.val + 1, by omega⟩, true),
    carry R M (i.val + 1)]

/-- The chain of rules for a row `f` and helpers `c`. -/
def Links (f : Fin (n + 3) → Bool) (c : Fin n → Bool) : Prop :=
  (f ⟨0, by omega⟩ = false → f ⟨1, by omega⟩ = true ∨
    (if h : 0 < n then c ⟨0, h⟩ = true else f ⟨n + 2, by omega⟩ = true)) ∧
  ∀ i : Fin n, c i = true → f ⟨i.val + 2, by omega⟩ = true ∨
    (if h : i.val + 1 < n then c ⟨i.val + 1, h⟩ = true else f ⟨n + 2, by omega⟩ = true)

theorem chain_links {R : Fin (n + 3) → I} {M : Fin n → I} {s : I → Bool} :
    (∀ i, Holds (chain R M i) s) ↔ Links (fun u => s (R u)) fun i => s (M i) := by
  have flip : ∀ {a b : Bool}, a = !b ↔ ¬ a = b := by decide
  have read : ∀ i : Fin (n + 1), Holds (chain R M i) s ↔
      (s (carry R M i.val).1 = (carry R M i.val).2 →
        s (R ⟨i.val + 1, by omega⟩) = true ∨
          s (carry R M (i.val + 1)).1 = (carry R M (i.val + 1)).2) := by
    intro i
    constructor
    · rintro ⟨l, hl, e⟩ h
      simp only [chain, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact absurd h (flip.1 e)
      · exact Or.inl e
      · exact Or.inr e
    · intro h
      by_cases c : s (carry R M i.val).1 = (carry R M i.val).2
      · rcases h c with h | h
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), h⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)), h⟩
      · exact ⟨_, List.mem_cons_self _ _, flip.2 c⟩
  have up : ∀ i, (h : i < n) → carry R M (i + 1) = (M ⟨i, h⟩, true) := fun i h => by
    unfold carry
    rw [if_neg (Nat.succ_ne_zero i), dif_pos (show i + 1 - 1 < n from h)]
    rfl
  have top : ∀ i, ¬ i < n → carry R M (i + 1) = (R ⟨n + 2, by omega⟩, true) := fun i h => by
    unfold carry
    rw [if_neg (Nat.succ_ne_zero i), dif_neg (show ¬ i + 1 - 1 < n from h)]
  constructor
  · intro all
    constructor
    · have h := (read ⟨0, by omega⟩).1 (all _)
      intro a
      refine (h a).imp id fun b => ?_
      by_cases c : 0 < n
      · rw [dif_pos c]
        rw [show (⟨0, by omega⟩ : Fin (n + 1)).val + 1 = 0 + 1 from rfl, up 0 c] at b
        exact b
      · rw [dif_neg c]
        rw [show (⟨0, by omega⟩ : Fin (n + 1)).val + 1 = 0 + 1 from rfl, top 0 c] at b
        exact b
    · intro i a
      have h := (read ⟨i.val + 1, by omega⟩).1 (all _)
      simp only [up i.val i.isLt] at h
      refine (h a).imp id fun b => ?_
      by_cases c : i.val + 1 < n
      · rw [dif_pos c]
        rw [up _ c] at b
        exact b
      · rw [dif_neg c]
        rw [top _ c] at b
        exact b
  · intro ⟨h0, h1⟩ i
    refine (read i).2 ?_
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero =>
      intro a
      refine (h0 a).imp id fun b => ?_
      by_cases c : 0 < n
      · rw [dif_pos c] at b
        rw [show (⟨0, hi⟩ : Fin (n + 1)).val + 1 = 0 + 1 from rfl, up 0 c]
        exact b
      · rw [dif_neg c] at b
        rw [show (⟨0, hi⟩ : Fin (n + 1)).val + 1 = 0 + 1 from rfl, top 0 c]
        exact b
    | succ i =>
      have hi' : i < n := by omega
      simp only [up i hi']
      intro a
      refine (h1 ⟨i, hi'⟩ a).imp id fun b => ?_
      by_cases c : i + 1 < n
      · rw [dif_pos c] at b
        rw [up _ c]
        exact b
      · rw [dif_neg c] at b
        rw [top _ c]
        exact b

section links

variable {f g : Fin (n + 3) → Bool} {c d : Fin n → Bool}

/-- A helper that is on tells the truth. -/
theorem Links.later (h : Links f c) : ∀ (k : Nat) (i : Fin n), n ≤ i.val + k → c i = true →
    ∃ v : Fin (n + 3), i.val + 1 < v.val ∧ f v = true
  | 0, i, le, _ => absurd i.isLt (by omega)
  | k + 1, i, le, on => by
    rcases h.2 i on with a | a
    · exact ⟨_, Nat.lt_succ_self _, a⟩
    · by_cases lt : i.val + 1 < n
      · rw [dif_pos lt] at a
        obtain ⟨v, hv, fv⟩ := h.later k ⟨i.val + 1, lt⟩ (by simp only; omega) a
        exact ⟨v, by simp only at hv; omega, fv⟩
      · rw [dif_neg lt] at a
        exact ⟨_, by simp only; omega, a⟩

/-- The chain of rules says that some piece of the row is on. -/
theorem Links.some (h : Links f c) : ∃ u, f u = true := by
  cases e : f ⟨0, by omega⟩ with
  | true => exact ⟨_, e⟩
  | false =>
    rcases h.1 e with a | a
    · exact ⟨_, a⟩
    · by_cases pos : 0 < n
      · rw [dif_pos pos] at a
        obtain ⟨v, _, fv⟩ := h.later n ⟨0, pos⟩ (by simp only; omega) a
        exact ⟨v, fv⟩
      · rw [dif_neg pos] at a
        exact ⟨_, a⟩

/-- The helpers that point to the position `u`. -/
def toward (u : Fin (n + 3)) (i : Fin n) : Bool := decide (i.val + 1 < u.val)

/-- If `u` is on, its helpers satisfy the rules. -/
theorem links_toward {u : Fin (n + 3)} (on : f u = true) : Links f (toward u) := by
  constructor
  · intro off
    have pos : u.val ≠ 0 := by
      intro e
      have : u = ⟨0, by omega⟩ := Fin.ext e
      rw [this, off] at on
      exact absurd on (by simp)
    by_cases one : u.val = 1
    · left
      rw [← on]
      exact congrArg f (Fin.ext one.symm)
    · right
      by_cases h : 0 < n
      · rw [dif_pos h]
        exact decide_eq_true (by simp only; omega)
      · rw [dif_neg h, ← on]
        exact congrArg f (Fin.ext (by simp only; omega))
  · intro i hi
    have lt : i.val + 1 < u.val := of_decide_eq_true hi
    by_cases next : u.val = i.val + 2
    · left
      rw [← on]
      exact congrArg f (Fin.ext next.symm)
    · right
      by_cases h : i.val + 1 < n
      · rw [dif_pos h]
        exact decide_eq_true (by simp only; omega)
      · rw [dif_neg h, ← on]
        exact congrArg f (Fin.ext (by simp only; omega))

open Classical in
/-- From position `t` on the helpers say all that is true. Before that they are as in `c`. -/
noncomputable def raise (f : Fin (n + 3) → Bool) (c : Fin n → Bool) (t : Nat) (i : Fin n) : Bool :=
  if t ≤ i.val then decide (∃ v : Fin (n + 3), i.val + 1 < v.val ∧ f v = true) else c i

open Classical in
theorem raise_links (h : Links f c) (t : Nat) : Links f (raise f c t) := by
  have more : ∀ i : Fin n, c i = true → raise f c t i = true := by
    intro i on
    unfold raise
    by_cases le : t ≤ i.val
    · rw [if_pos le]
      exact decide_eq_true (h.later n i (by omega) on)
    · rw [if_neg le]
      exact on
  constructor
  · intro off
    refine (h.1 off).imp id fun a => ?_
    by_cases pos : 0 < n
    · rw [dif_pos pos] at a ⊢
      exact more _ a
    · rw [dif_neg pos] at a ⊢
      exact a
  · intro i on
    by_cases le : t ≤ i.val
    · unfold raise at on
      rw [if_pos le] at on
      obtain ⟨v, hv, fv⟩ := of_decide_eq_true on
      by_cases next : v.val = i.val + 2
      · left
        rw [← fv]
        exact congrArg f (Fin.ext next.symm)
      · right
        by_cases lt : i.val + 1 < n
        · rw [dif_pos lt]
          unfold raise
          rw [if_pos (by simp only; omega)]
          exact decide_eq_true ⟨v, by simp only; omega, fv⟩
        · rw [dif_neg lt, ← fv]
          exact congrArg f (Fin.ext (by simp only; omega))
    · have on' : c i = true := by
        unfold raise at on
        rwa [if_neg le] at on
      refine (h.2 i on').imp id fun a => ?_
      by_cases lt : i.val + 1 < n
      · rw [dif_pos lt] at a ⊢
        exact more _ a
      · rw [dif_neg lt] at a ⊢
        exact a

/-- All settings of the helpers that fit the row are joined by single moves. -/
theorem links_joined (hc : Links f c) (hd : Links f d) : ∃ k, Route (Links f) c k d := by
  have symm : ∀ {c d k}, Route (Links f) c k d → ∃ k, Route (Links f) d k c := by
    intro c d k r
    have glue : ∀ {a b e : Fin n → Bool} {k l : Nat}, Route (Links f) a k b →
        Route (Links f) b l e → Route (Links f) a (k + l) e := by
      intro a b e k l p q
      induction q with
      | stay _ => exact p
      | move _ m ok ih => exact .move ih m ok
    have finish : ∀ {a b : Fin n → Bool} {k : Nat}, Route (Links f) a k b → Links f b := by
      intro a b k p
      cases p <;> assumption
    induction r with
    | stay ok => exact ⟨0, .stay ok⟩
    | @move k y z before m ok ih =>
      obtain ⟨l, q⟩ := ih
      obtain ⟨i, hi, same⟩ := m
      have back : OneMove z y := ⟨i, fun e => hi e.symm, fun j hj => (same j hj).symm⟩
      exact ⟨_, glue (.move (.stay ok) back (finish before)) q⟩
  have glue : ∀ {a b e : Fin n → Bool} {k l : Nat}, Route (Links f) a k b →
      Route (Links f) b l e → Route (Links f) a (k + l) e := by
    intro a b e k l p q
    induction q with
    | stay _ => exact p
    | move _ m ok ih => exact .move ih m ok
  -- Raise the helpers one after the other, the last one first.
  have climb : ∀ {c : Fin n → Bool}, Links f c → ∀ k, k ≤ n →
      ∃ l, Route (Links f) c l (raise f c (n - k)) := by
    intro c hc k
    induction k with
    | zero =>
      intro _
      have e : raise f c (n - 0) = c := by
        funext i
        unfold raise
        rw [if_neg (by omega)]
      rw [e]
      exact ⟨0, .stay hc⟩
    | succ k ih =>
      intro le
      obtain ⟨l, r⟩ := ih (by omega)
      have lt : n - (k + 1) < n := by omega
      have other : ∀ j : Fin n, j ≠ ⟨n - (k + 1), lt⟩ →
          raise f c (n - (k + 1)) j = raise f c (n - k) j := by
        intro j hj
        have ne : j.val ≠ n - (k + 1) := fun e => hj (Fin.ext e)
        unfold raise
        by_cases h : n - k ≤ j.val
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      by_cases e : raise f c (n - (k + 1)) ⟨n - (k + 1), lt⟩ =
          raise f c (n - k) ⟨n - (k + 1), lt⟩
      · have same : raise f c (n - (k + 1)) = raise f c (n - k) := by
          funext j
          by_cases hj : j = ⟨n - (k + 1), lt⟩
          · rw [hj, e]
          · exact other j hj
        rw [same]
        exact ⟨l, r⟩
      · exact ⟨l + 1, .move r ⟨_, e, other⟩ (raise_links hc _)⟩
  have top : ∀ c d : Fin n → Bool, raise f c (n - n) = raise f d (n - n) := by
    intro c d
    funext i
    unfold raise
    rw [if_pos (by omega), if_pos (by omega)]
  obtain ⟨k, p⟩ := climb hc n (Nat.le_refl n)
  obtain ⟨l, q⟩ := climb hd n (Nat.le_refl n)
  obtain ⟨m, q'⟩ := symm q
  rw [top c d] at p
  exact ⟨_, glue p q'⟩

end links

/-! ### The list of rules -/

/-- All pairs of different numbers below `m`, each pair once. -/
def pairs : (m : Nat) → List (Fin m × Fin m)
  | 0 => []
  | m + 1 => ((fins m).map fun i => (⟨0, Nat.succ_pos m⟩, i.succ)) ++
      (pairs m).map fun p => (p.1.succ, p.2.succ)

theorem pairs_differ : ∀ (m : Nat) (p : Fin m × Fin m), p ∈ pairs m → p.1 ≠ p.2
  | 0, p, h => absurd h (List.not_mem_nil p)
  | m + 1, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
      intro e
      exact absurd (congrArg Fin.val e) (by simp)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      intro e
      exact pairs_differ m q hq (Fin.ext (by simpa using congrArg Fin.val e))

theorem pairs_all : ∀ (m : Nat) (u v : Fin m), u ≠ v → (u, v) ∈ pairs m ∨ (v, u) ∈ pairs m
  | 0, u, _, _ => u.elim0
  | m + 1, u, v, ne => by
    have here : ∀ v : Fin (m + 1), v.val ≠ 0 →
        ((⟨0, Nat.succ_pos m⟩, v) : Fin (m + 1) × Fin (m + 1)) ∈ pairs (m + 1) := by
      intro v hv
      refine List.mem_append.2 (Or.inl (List.mem_map.2 ⟨⟨v.val - 1, by omega⟩,
        fins_complete _ _, ?_⟩))
      exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_succ]; omega))
    by_cases hu : u.val = 0
    · have e : u = ⟨0, Nat.succ_pos m⟩ := Fin.ext hu
      rw [e]
      exact Or.inl (here v fun hv => ne (Fin.ext (hu.trans hv.symm)))
    · by_cases hv : v.val = 0
      · have e : v = ⟨0, Nat.succ_pos m⟩ := Fin.ext hv
        rw [e]
        exact Or.inr (here u hu)
      · have eu : u = Fin.succ ⟨u.val - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have ev : v = Fin.succ ⟨v.val - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have ne' : (⟨u.val - 1, by omega⟩ : Fin m) ≠ ⟨v.val - 1, by omega⟩ := by
          intro e
          have := congrArg Fin.val e
          simp only at this
          exact ne (Fin.ext (by omega))
        rcases pairs_all m _ _ ne' with h | h
        · left
          refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, h, ?_⟩))
          exact Prod.ext eu.symm ev.symm
        · right
          refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨_, h, ?_⟩))
          exact Prod.ext ev.symm eu.symm

theorem pairs_length : ∀ m : Nat, 2 * (pairs (m + 1)).length = (m + 1) * m
  | 0 => rfl
  | m + 1 => by
    have h := pairs_length m
    have e : (pairs (m + 2)).length = (m + 1) + (pairs (m + 1)).length := by
      show (((fins (m + 1)).map _) ++ (pairs (m + 1)).map _).length = _
      rw [List.length_append, List.length_map, List.length_map, fins_length]
    rw [e, Nat.mul_add, h, Nat.mul_comm (m + 1) m, ← Nat.add_mul, Nat.add_comm 2 m]

/-- The hidden helper pieces, one list for each row. -/
abbrev Helper (n : Nat) := Fin n ⊕ Fin n

/-- The switch of `u` and the `i`-th other position. -/
def linkRule (u : Fin (n + 3)) (i : Fin (n + 2)) : Rule (Shown n ⊕ Helper n) :=
  [(.inl (.left u), false), (.inl (.right (other u i)), false), (.inl (.switch u i), true)]

/-- While the latch is out, `u` and `v` are not both on in the left row. -/
def leftRule (p : Fin (n + 3) × Fin (n + 3)) : Rule (Shown n ⊕ Helper n) :=
  [(.inl (.left p.1), false), (.inl (.left p.2), false), (.inl .latch, true)]

/-- While the latch is in, `u` and `v` are not both on in the right row. -/
def rightRule (p : Fin (n + 3) × Fin (n + 3)) : Rule (Shown n ⊕ Helper n) :=
  [(.inl (.right p.1), false), (.inl (.right p.2), false), (.inl .latch, false)]

/-- While the button is in, `v` is on in the right row only if it is on in the left row. -/
def homeRule (v : Fin (n + 3)) : Rule (Shown n ⊕ Helper n) :=
  [(.inl .button, false), (.inl (.right v), false), (.inl (.left v), true)]

/-- All rules of the machine with `n + 3` positions. -/
def rules (n : Nat) : List (Rule (Shown n ⊕ Helper n)) :=
  ((fins (n + 3)).bind fun u => (fins (n + 2)).map (linkRule u)) ++
  ((pairs (n + 3)).map leftRule ++ ((pairs (n + 3)).map rightRule ++
  ((fins (n + 3)).map homeRule ++
  ((fins (n + 1)).map (chain (fun u => .inl (.left u)) fun i => .inr (.inl i)) ++
  (fins (n + 1)).map (chain (fun v => .inl (.right v)) fun i => .inr (.inr i))))))

theorem rules_small : ∀ c, c ∈ rules n → c.length ≤ 3 := by
  intro c hc
  simp only [rules, List.mem_append, List.mem_bind, List.mem_map] at hc
  rcases hc with ⟨u, _, i, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ | ⟨v, _, rfl⟩ | ⟨i, _, rfl⟩ |
    ⟨i, _, rfl⟩ <;> exact Nat.le_refl 3

theorem rules_length : (rules n).length = 2 * ((n + 3) * (n + 2)) + 3 * n + 5 := by
  have bind : ∀ l : List (Fin (n + 3)),
      (l.bind fun u => (fins (n + 2)).map (linkRule u)).length = l.length * (n + 2) := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_map, fins_length, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  have h : 2 * (pairs (n + 3)).length = (n + 3) * (n + 2) := pairs_length (n + 2)
  simp only [rules, List.length_append, bind, List.length_map, fins_length]
  omega

/-- The rules that are not chains. -/
structure Core (s : Shown n → Bool) : Prop where
  linked : ∀ u i, s (.left u) = true → s (.right (other u i)) = true → s (.switch u i) = true
  oneLeft : s .latch = false → ∀ u v, s (.left u) = true → s (.left v) = true → u = v
  oneRight : s .latch = true → ∀ u v, s (.right u) = true → s (.right v) = true → u = v
  home : s .button = true → ∀ v, s (.right v) = true → s (.left v) = true

/-- A rule on three pieces that says: if the first two choices fail, the third one is met. -/
theorem holds_if {a b c : I × Bool} {s : I → Bool} :
    Holds [a, b, c] s ↔ (s a.1 ≠ a.2 → s b.1 ≠ b.2 → s c.1 = c.2) := by
  constructor
  · rintro ⟨l, hl, e⟩ ha hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact absurd e ha
    · exact absurd e hb
    · exact e
  · intro h
    by_cases ha : s a.1 = a.2
    · exact ⟨a, List.mem_cons_self _ _, ha⟩
    · by_cases hb : s b.1 = b.2
      · exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self _ _), hb⟩
      · exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)),
          h ha hb⟩

theorem written_iff {s : Shown n → Bool} {h : Helper n → Bool} :
    Written (rules n) s h ↔ Core s ∧ Links (fun u => s (.left u)) (fun i => h (.inl i)) ∧
      Links (fun v => s (.right v)) fun i => h (.inr i) := by
  have on : ∀ {b : Bool}, b ≠ false ↔ b = true := by decide
  have off : ∀ {b : Bool}, b ≠ true ↔ b = false := by decide
  have link : ∀ u i, Holds (linkRule u i) (join s h) ↔
      (s (.left u) = true → s (.right (other u i)) = true → s (.switch u i) = true) := by
    intro u i
    rw [linkRule, holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  have left : ∀ p, Holds (leftRule p) (join s h) ↔
      (s (.left p.1) = true → s (.left p.2) = true → s .latch = true) := by
    intro p
    rw [leftRule, holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  have right : ∀ p, Holds (rightRule p) (join s h) ↔
      (s (.right p.1) = true → s (.right p.2) = true → s .latch = false) := by
    intro p
    rw [rightRule, holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  have home : ∀ v, Holds (homeRule v) (join s h) ↔
      (s .button = true → s (.right v) = true → s (.left v) = true) := by
    intro v
    rw [homeRule, holds_if]
    exact imp_congr on (imp_congr on Iff.rfl)
  constructor
  · intro all
    have mem : ∀ c, c ∈ rules n → Holds c (join s h) := all
    simp only [rules, List.mem_append, List.mem_bind, List.mem_map] at mem
    refine ⟨⟨fun u i => (link u i).1 (mem _ (Or.inl ⟨u, fins_complete _ u, i, fins_complete _ i,
      rfl⟩)), ?_, ?_, fun b v => (home v).1 (mem _ (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨v, fins_complete _ v, rfl⟩))))) b⟩, ?_, ?_⟩
    · intro out u v hu hv
      refine Classical.byContradiction fun ne => ?_
      have use : ∀ p, p ∈ pairs (n + 3) → s (.left p.1) = true → s (.left p.2) = true → False := by
        intro p hp a b
        have c := (left p).1 (mem _ (Or.inr (Or.inl ⟨p, hp, rfl⟩))) a b
        rw [out] at c
        exact absurd c (by simp)
      rcases pairs_all _ u v ne with h | h
      · exact use _ h hu hv
      · exact use _ h hv hu
    · intro into u v hu hv
      refine Classical.byContradiction fun ne => ?_
      have use : ∀ p, p ∈ pairs (n + 3) → s (.right p.1) = true → s (.right p.2) = true →
          False := by
        intro p hp a b
        have c := (right p).1 (mem _ (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))) a b
        rw [into] at c
        exact absurd c (by simp)
      rcases pairs_all _ u v ne with h | h
      · exact use _ h hu hv
      · exact use _ h hv hu
    · exact chain_links.1 fun i => mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, fins_complete _ i, rfl⟩)))))
    · exact chain_links.1 fun i => mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, fins_complete _ i, rfl⟩)))))
  · intro ⟨core, a, b⟩ c hc
    have a := chain_links (R := fun u => (.inl (.left u) : Shown n ⊕ Helper n))
      (M := fun i => .inr (.inl i)) (s := join s h) |>.2 a
    have b := chain_links (R := fun u => (.inl (.right u) : Shown n ⊕ Helper n))
      (M := fun i => .inr (.inr i)) (s := join s h) |>.2 b
    simp only [rules, List.mem_append, List.mem_bind, List.mem_map] at hc
    rcases hc with ⟨u, _, i, _, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨v, _, rfl⟩ | ⟨i, _, rfl⟩ |
      ⟨i, _, rfl⟩
    · exact (link u i).2 (core.linked u i)
    · refine (left p).2 fun hu hv => on.1 fun out => ?_
      exact pairs_differ _ p hp (core.oneLeft out _ _ hu hv)
    · refine (right p).2 fun hu hv => off.1 fun into => ?_
      exact pairs_differ _ p hp (core.oneRight into _ _ hu hv)
    · exact (home v).2 fun b => core.home b v
    · exact a i
    · exact b i

theorem legal_iff {s : Shown n → Bool} :
    Legal s ↔ Core s ∧ (∃ u, s (.left u) = true) ∧ ∃ v, s (.right v) = true :=
  ⟨fun h => ⟨⟨h.linked, h.oneLeft, h.oneRight, h.home⟩, h.someLeft, h.someRight⟩,
    fun ⟨a, b, c⟩ => ⟨a.linked, b, c, a.oneLeft, a.oneRight, a.home⟩⟩

/-! ### The helpers never get in the way -/

theorem join_eta {J K : Type} (h : J ⊕ K → Bool) :
    h = join (fun i => h (.inl i)) fun i => h (.inr i) := by
  funext i
  cases i <;> rfl

/-- The same position with other helpers is reached by moves of helpers alone. -/
theorem helpers_joined {s : Shown n → Bool} {h g : Helper n → Bool} (a : Written (rules n) s h)
    (b : Written (rules n) s g) : Play (Written (rules n)) s h 0 s g := by
  obtain ⟨core, al, ar⟩ := written_iff.1 a
  obtain ⟨_, bl, br⟩ := written_iff.1 b
  have fits : ∀ c d : Fin n → Bool, Links (fun u => s (.left u)) c →
      Links (fun v => s (.right v)) d → Written (rules n) s (join c d) := fun c d hc hd =>
    written_iff.2 ⟨core, hc, hd⟩
  have first : ∀ {c c' d : Fin n → Bool} {k : Nat}, Links (fun v => s (.right v)) d →
      Route (Links fun u => s (.left u)) c k c' →
      Play (Written (rules n)) s (join c d) 0 s (join c' d) := by
    intro c c' d k hd r
    induction r with
    | stay ok => exact .stay (fits _ _ ok hd)
    | move _ m ok ih =>
      obtain ⟨i, hi, same⟩ := m
      refine .hidden ih ⟨.inl i, hi, fun j hj => ?_⟩ (fits _ _ ok hd)
      cases j with
      | inl j => exact same j fun e => hj (by rw [e])
      | inr j => rfl
  have second : ∀ {c d d' : Fin n → Bool} {k : Nat}, Links (fun u => s (.left u)) c →
      Route (Links fun v => s (.right v)) d k d' →
      Play (Written (rules n)) s (join c d) 0 s (join c d') := by
    intro c d d' k hc r
    induction r with
    | stay ok => exact .stay (fits _ _ hc ok)
    | move _ m ok ih =>
      obtain ⟨i, hi, same⟩ := m
      refine .hidden ih ⟨.inr i, hi, fun j hj => ?_⟩ (fits _ _ hc ok)
      cases j with
      | inl j => rfl
      | inr j => exact same j fun e => hj (by rw [e])
  obtain ⟨k, p⟩ := links_joined al bl
  obtain ⟨l, q⟩ := links_joined ar br
  rw [join_eta h, join_eta g]
  exact (first ar p).trans (second bl q)

/-- If a row changes in one piece and some piece is on before and after, then one and the same piece
is on before and after. -/
theorem row_shared {f g : Fin (n + 3) → Bool} (hf : ∃ u, f u = true) (hg : ∃ u, g u = true)
    (near : ∀ u v, f u ≠ g u → f v ≠ g v → u = v) : ∃ u, f u = true ∧ g u = true := by
  obtain ⟨u, fu⟩ := hf
  obtain ⟨v, gv⟩ := hg
  cases gu : g u with
  | true => exact ⟨u, fu, gu⟩
  | false =>
    cases fv : f v with
    | true => exact ⟨v, fv, gv⟩
    | false =>
      have e : u = v := near u v (by rw [fu, gu]; simp) (by rw [fv, gv]; simp)
      rw [e, fv] at fu
      exact absurd fu (by simp)

/-- **The short rules say the same as the long ones.** Hidden helpers are free, and every solution
keeps its number of moves. -/
theorem rules_same : SamePuzzle (Legal (n := n)) (Written (rules n)) := by
  have fit : ∀ {s h}, Written (rules n) s h → Legal s := fun a => by
    obtain ⟨core, al, ar⟩ := written_iff.1 a
    exact legal_iff.2 ⟨core, al.some, ar.some⟩
  have fill : ∀ {s : Shown n → Bool} {u v : Fin (n + 3)}, Legal s → s (.left u) = true →
      s (.right v) = true → Written (rules n) s (join (toward u) (toward v)) := by
    intro s u v a hu hv
    exact written_iff.2 ⟨(legal_iff.1 a).1, links_toward (f := fun u => s (.left u)) hu,
      links_toward (f := fun v => s (.right v)) hv⟩
  have shared : ∀ {s t : Shown n → Bool}, Legal s → Legal t → OneMove s t →
      ∃ h, Written (rules n) s h ∧ Written (rules n) t h := by
    intro s t a b ⟨i, _, same⟩
    obtain ⟨u, su, tu⟩ := row_shared (f := fun u => s (.left u)) (g := fun u => t (.left u))
      a.someLeft b.someLeft fun u v hu hv => by
        have eu : Shown.left u = i := Classical.byContradiction fun ne => hu (same _ ne).symm
        have ev : Shown.left v = i := Classical.byContradiction fun ne => hv (same _ ne).symm
        exact Shown.left.inj (eu.trans ev.symm)
    obtain ⟨v, sv, tv⟩ := row_shared (f := fun u => s (.right u)) (g := fun u => t (.right u))
      a.someRight b.someRight fun u v hu hv => by
        have eu : Shown.right u = i := Classical.byContradiction fun ne => hu (same _ ne).symm
        have ev : Shown.right v = i := Classical.byContradiction fun ne => hv (same _ ne).symm
        exact Shown.right.inj (eu.trans ev.symm)
    exact ⟨_, fill a su sv, fill b tu tv⟩
  have finish : ∀ {s t : Shown n → Bool} {k : Nat}, Route Legal s k t → Legal t := by
    intro s t k r
    cases r <;> assumption
  refine ⟨fun s => ⟨fun a => ?_, fun ⟨h, a⟩ => fit a⟩, ?_⟩
  · obtain ⟨u, hu⟩ := a.someLeft
    obtain ⟨v, hv⟩ := a.someRight
    exact ⟨_, fill a hu hv⟩
  · intro k s h t g a b
    constructor
    · intro p
      clear b
      induction p with
      | stay a => exact .stay (fit a)
      | hidden _ _ _ ih => exact ih
      | visible _ m ok ih => exact .move ih m (fit ok)
    · intro r
      induction r generalizing g with
      | stay _ => exact helpers_joined a b
      | move r m ok ih =>
        obtain ⟨f, fs, ft⟩ := shared (finish r) ok m
        exact (Play.visible (ih f fs) m ft).trans (helpers_joined ft b)

/-! ### From the rules to the solid box -/

section boxes

variable {V : Type} {B : Box V} {law : (V → Bool) → (V → Bool) → Prop} {read : (V → Bool) → P}
  {a b c : B.Part → Place} {k : Nat}

/-- One part of the box slides by one cube. The box stays in order, and the shown parts obey the
rule `law`. -/
def Box.Slides (B : Box V) (law : (V → Bool) → (V → Bool) → Prop) (a b : B.Part → Place) : Prop :=
  B.Fits a ∧ B.Fits b ∧ (∃ p, Slide p a b) ∧ law (B.look a) (B.look b)

/-- Plays without visible slides obey every rule that allows to leave the shown parts alone. -/
theorem slides_still (refl : ∀ x, law x x) (p : B.Play a k b) (zero : k = 0) :
    Run (Box.Slides B law) (fun a => read (B.look a)) a 0 b ∧ B.look b = B.look a := by
  induction p with
  | stay _ => exact ⟨.stay, rfl⟩
  | @hidden k b c p before other move fits ih =>
    obtain ⟨t, e⟩ := ih zero
    have same := look_same move other
    exact ⟨.still t ⟨before.finish, fits, ⟨p, move⟩, by rw [same]; exact refl _⟩ (by rw [same]),
      same.trans e⟩
  | visible _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-- A play with one visible slide obeys the rule if the change that it shows does. -/
theorem slides_turn (refl : ∀ x, law x x) (p : B.Play a k b) (one : k = 1)
    (obeys : law (B.look a) (B.look b)) :
    (read (B.look b) = read (B.look a) →
        Run (Box.Slides B law) (fun a => read (B.look a)) a 0 b) ∧
      (read (B.look b) ≠ read (B.look a) →
        Run (Box.Slides B law) (fun a => read (B.look a)) a 1 b) := by
  induction p with
  | stay _ => exact absurd one (by omega)
  | @hidden k b c p before other move fits ih =>
    have same := look_same move other
    rw [same] at obeys
    obtain ⟨t, t'⟩ := ih one obeys
    have step : Box.Slides B law b c :=
      ⟨before.finish, fits, ⟨p, move⟩, by rw [same]; exact refl _⟩
    rw [same]
    exact ⟨fun e => .still (t e) step (by rw [same]), fun e => .still (t' e) step (by rw [same])⟩
  | @visible k b c v before move fits _ =>
    obtain ⟨t, e⟩ := slides_still (read := read) refl before (by omega)
    rw [← e] at obeys
    have step : Box.Slides B law b c := ⟨before.finish, fits, ⟨_, move⟩, obeys⟩
    rw [← e]
    exact ⟨fun h => .still t step h, fun h => .turn t step h⟩

/-- **A rule about the shown parts means the same for the box and for its puzzle.** -/
theorem slides_iff {R : (V → Bool) → Prop} (same : B.Same R) (refl : ∀ x, law x x)
    (fa : B.Fits a) (fb : B.Fits b) :
    Run (Box.Slides B law) (fun a => read (B.look a)) a k b ↔
      Run (Moves law R) read (B.look a) k (B.look b) := by
  constructor
  · intro p
    clear fb
    induction p with
    | stay => exact .stay
    | @still k b c _ h e ih =>
      obtain ⟨fb, fc, ⟨q, move⟩, ok⟩ := h
      by_cases shown : ∃ v, B.shown v = q
      · obtain ⟨v, rfl⟩ := shown
        have step := route_one ((same.solutions 1 b c _ _ fb fc (look_legal same fb).1
          (look_legal same fc).1).mp (.visible (.stay fb) move fc))
        exact .still ih ⟨(look_legal same fb).2, step.2, step.1, ok⟩ e
      · rw [look_same move fun v hv => shown ⟨v, hv⟩]
        exact ih
    | @turn k b c _ h e ih =>
      obtain ⟨fb, fc, ⟨q, move⟩, ok⟩ := h
      by_cases shown : ∃ v, B.shown v = q
      · obtain ⟨v, rfl⟩ := shown
        have step := route_one ((same.solutions 1 b c _ _ fb fc (look_legal same fb).1
          (look_legal same fc).1).mp (.visible (.stay fb) move fc))
        exact .turn ih ⟨(look_legal same fb).2, step.2, step.1, ok⟩ e
      · exact absurd (by simp only [look_same move fun v hv => shown ⟨v, hv⟩]) e
  · intro p
    have reach : ∀ {k t}, Run (Moves law R) read (B.look a) k t → ∀ b, B.Fits b → B.look b = t →
        Run (Box.Slides B law) (fun a => read (B.look a)) a k b := by
      intro k t p
      induction p with
      | stay =>
        intro b fb e
        have r : Route R (B.look a) 0 (B.look b) := by
          rw [e]
          exact .stay (look_legal same fa).2
        exact (slides_still refl ((same.solutions 0 a b _ _ fa fb (look_legal same fa).1
          (look_legal same fb).1).mpr r) rfl).1
      | @still k t u _ h e ih =>
        intro c fc ec
        obtain ⟨Rt, Ru, step, ok⟩ := h
        obtain ⟨b, fb, rb⟩ := (same.positions t).mp Rt
        have lb := look_of rb
        have one := (same.solutions 1 b c t u fb fc rb (ec ▸ (look_legal same fc).1)).mpr
          (.move (.stay Rt) step Ru)
        have q := (slides_turn (law := law) (read := read) refl one rfl
          (by rw [ec, lb]; exact ok)).1 (by rw [ec, lb]; exact e)
        exact (ih b fb lb).trans q
      | @turn k t u _ h e ih =>
        intro c fc ec
        obtain ⟨Rt, Ru, step, ok⟩ := h
        obtain ⟨b, fb, rb⟩ := (same.positions t).mp Rt
        have lb := look_of rb
        have one := (same.solutions 1 b c t u fb fc rb (ec ▸ (look_legal same fc).1)).mpr
          (.move (.stay Rt) step Ru)
        have q := (slides_turn (law := law) (read := read) refl one rfl
          (by rw [ec, lb]; exact ok)).2 (by rw [ec, lb]; exact e)
        exact (ih b fb lb).trans q
    exact reach p b fb rfl

end boxes

/-! ### One box for all puzzles with `n + 3` positions -/

/-- The list of the shown parts. -/
instance : Listed (Shown n) :=
  ⟨((fins (n + 3)).bind fun u => (fins (n + 2)).map (Shown.switch u)) ++
    ((fins (n + 3)).map .left ++ ((fins (n + 3)).map .right ++ [.latch, .button])), by
    intro x
    cases x with
    | switch u i =>
      exact List.mem_append.2 (Or.inl (List.mem_bind.2 ⟨u, fins_complete _ u,
        List.mem_map.2 ⟨i, fins_complete _ i, rfl⟩⟩))
    | left u =>
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl (List.mem_map.2
        ⟨u, fins_complete _ u, rfl⟩))))
    | right v =>
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (List.mem_append.2
        (Or.inl (List.mem_map.2 ⟨v, fins_complete _ v, rfl⟩))))))
    | latch => simp
    | button => simp⟩

theorem size_shown : size (Shown n) = (n + 3) * (n + 2) + 2 * (n + 3) + 2 := by
  have bind : ∀ l : List (Fin (n + 3)),
      (l.bind fun u => (fins (n + 2)).map (Shown.switch u)).length = l.length * (n + 2) := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_map, fins_length, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  show (((fins (n + 3)).bind fun u => (fins (n + 2)).map (Shown.switch u)) ++
    ((fins (n + 3)).map .left ++ ((fins (n + 3)).map .right ++ [.latch, .button])) :
      List (Shown n)).length = _
  simp only [List.length_append, bind, List.length_map, fins_length, List.length_cons,
    List.length_nil]
  omega

/-- The box. It has one plate for every piece and one rod for every rule. -/
noncomputable abbrev latchBox (n : Nat) : Box (Shown n) := box (rules n)

/-- The position that the box shows. -/
noncomputable def place (name : Fin (n + 3) → P) (a : (latchBox n).Part → Place) : P :=
  reading name ((latchBox n).look a)

/-- An arrangement of the box in which the switch plates stand as `σ` says. -/
def Ready (σ : Fin (n + 3) → Fin (n + 2) → Bool) (a : (latchBox n).Part → Place) : Prop :=
  (latchBox n).Fits a ∧ Set σ ((latchBox n).look a)

/-- The box with the house rule `law` is the puzzle `Z` when its switch plates stand as `σ` says.
It shows every position. Plays of the box are solutions of the puzzle and keep the number of
moves, from every arrangement to every arrangement. -/
structure Becomes (law : (Shown n → Bool) → (Shown n → Bool) → Prop)
    (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, Ready σ a ∧ place name a = p
  same : ∀ k a b, Ready σ a → Ready σ b →
    (Run (Box.Slides (latchBox n) law) (place name) a k b ↔
      Z.Route (place name a) k (place name b))

theorem box_same : (latchBox n).Same Legal :=
  (rules_box (rules n) rules_small rules_same).1

/-- From the machine to the box. -/
theorem becomes {law : (Shown n → Bool) → (Shown n → Bool) → Prop} {name : Fin (n + 3) → P}
    {Z : Puzzle P} (refl : ∀ x, law x x) (onto : ∀ p, ∃ u, name u = p)
    {σ : Fin (n + 3) → Fin (n + 2) → Bool}
    (plays : ∀ {s t : Shown n → Bool}, Legal s → Legal t → Set σ s → Set σ t → ∀ k,
      (Run (Moves law Legal) (reading name) s k t ↔ Z.Route (reading name s) k (reading name t))) :
    Becomes law σ name Z := by
  constructor
  · intro p
    obtain ⟨u, hu⟩ := onto p
    obtain ⟨a, fits, shown⟩ := (box_same.positions (calm σ u)).mp (calm_legal σ u)
    have look : (latchBox n).look a = calm σ u := look_of shown
    refine ⟨a, ⟨fits, fun v i => by rw [look]; rfl⟩, ?_⟩
    show name (seen ((latchBox n).look a)) = p
    rw [look, calm_seen, hu]
  · intro k a b ha hb
    exact (slides_iff (read := reading name) box_same refl ha.1 hb.1).trans
      (plays (look_legal box_same ha.1).2 (look_legal box_same hb.1).2 ha.2 hb.2 k)

theorem kept_refl (s : Shown n → Bool) : Kept s s := fun _ _ => rfl

theorem wheel_refl (s : Shown n → Bool) : Wheel s s := ⟨kept_refl s, Or.inl rfl⟩

/-- **With its latch the box is the puzzle.** Every puzzle with `n + 3` positions or fewer, also
one with moves that can't be reversed. -/
theorem latch_box {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    (wheel : ∀ s t, Wheel s t → law s t) (latch : ∀ s t, law s t → Latch s t)
    {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    Becomes law (code name Z) name Z :=
  becomes (fun s => wheel s s (wheel_refl s)) onto fun hs ht sσ tσ k =>
    latch_plays wheel latch onto Z hs ht sσ tσ k

/-- **Without its latch the box is the puzzle with every move made reversible.** -/
theorem free_box {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    Becomes Kept (code name Z) name (both Z) :=
  becomes kept_refl onto fun hs ht sσ tσ k => free_plays onto Z hs ht sσ tσ k

/-- A setting turns the box into one puzzle only. -/
theorem Becomes.one {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {name : Fin (n + 3) → P} {Y Z : Puzzle P}
    (h : Becomes law σ name Y) (h' : Becomes law σ name Z) (p q : P) (m : Y.move p q) :
    Z.move p q := by
  obtain ⟨a, ha, ea⟩ := h.shows p
  obtain ⟨b, hb, eb⟩ := h.shows q
  have r := (h'.same 1 a b ha hb).mp ((h.same 1 a b ha hb).mpr (by
    rw [ea, eb]
    exact .move .stay m))
  rw [ea, eb] at r
  cases r with
  | move r m =>
    cases r
    exact m

/-- **The latch is needed exactly when some move can't be reversed.** -/
theorem free_iff {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p) (Z : Puzzle P) :
    Becomes Kept (code name Z) name Z ↔ Z.Undoable := by
  constructor
  · intro h p q m
    exact (free_box onto Z).one h q p (Or.inr m)
  · intro back
    have same : ∀ {k p q}, (both Z).Route p k q ↔ Z.Route p k q := by
      intro k p q
      constructor <;> intro r
      · induction r with
        | stay => exact .stay
        | move _ m ih => exact .move ih (m.elim id (back _ _))
      · induction r with
        | stay => exact .stay
        | move _ m ih => exact .move ih (Or.inl m)
    have h := free_box onto Z
    exact ⟨h.shows, fun k a b ha hb => (h.same k a b ha hb).trans same⟩

theorem box_parts : size (latchBox n).Part = 3 * ((n + 3) * (n + 3)) + 4 * n + 4 := by
  have h : (n + 3) * (n + 3) = (n + 3) * (n + 2) + (n + 3) := Nat.mul_succ _ _
  have h' : size (Helper n) = n + n := by rw [size_sum, size_fin]
  rw [(rules_box (rules n) rules_small rules_same).2.2.2, size_shown, h', rules_length, h]
  omega

/-- **One box with one latch for every puzzle with `N = n + 3` positions or fewer, reversible or
not.** The box has `3 N ^ 2 + 4 N - 8` solid parts, one connected block each. It can be put together
from above after one level cut. For every puzzle there is a setting of the switch plates such that
* the box with its latch is the puzzle, and the exact rule for the latch does not matter,
* the box without its latch is the puzzle with every move made reversible,
* so the latch is needed exactly when some move can't be reversed. -/
theorem one_latch (n : Nat) :
    size (latchBox n).Part = 3 * ((n + 3) * (n + 3)) + 4 * n + 4 ∧
    (∃ lo hi : Place, (latchBox n).Made lo hi) ∧
    (∀ a, (latchBox n).Fits a →
      (∀ p, Whole (piece (rules n) a p)) ∧ Lifts (piece (rules n) a) Piece.turn) ∧
    ∀ (P : Type) (name : Fin (n + 3) → P), (∀ p, ∃ u, name u = p) → ∀ Z : Puzzle P,
      ∃ σ : Fin (n + 3) → Fin (n + 2) → Bool,
        (∀ law, (∀ s t, Wheel s t → law s t) → (∀ s t, law s t → Latch s t) →
          Becomes law σ name Z) ∧
        Becomes Kept σ name (both Z) ∧
        (Becomes Kept σ name Z ↔ Z.Undoable) :=
  ⟨box_parts, ⟨_, _, (rules_box (rules n) rules_small rules_same).2.2.1⟩,
    fun _ fits => box_opens rules_small fits, fun _ name onto Z =>
      ⟨code name Z, fun _ wheel latch => latch_box wheel latch onto Z, free_box onto Z,
        free_iff onto Z⟩⟩

/-- **Every finite puzzle is a box of solid blocks with one latch.** -/
theorem every_puzzle [Listed P] (p : P) (Z : Puzzle P) :
    ∃ (n : Nat) (name : Fin (n + 3) → P) (σ : Fin (n + 3) → Fin (n + 2) → Bool),
      n = size P ∧ Becomes Latch σ name Z := by
  have onto : ∀ q, ∃ u : Fin (size P + 3), (Listed.all[u.val]?).getD p = q := by
    intro q
    obtain ⟨i, hi⟩ := List.mem_iff_get?.mp (Listed.complete q)
    have lt : i < size P := (List.getElem?_eq_some.mp (by rw [← List.get?_eq_getElem?]; exact hi)).1
    refine ⟨⟨i, by omega⟩, ?_⟩
    show (Listed.all[i]?).getD p = q
    rw [← List.get?_eq_getElem?, hi]
    rfl
  exact ⟨size P, _, _, rfl, latch_box (fun _ _ => wheel_latch) (fun _ _ h => h) onto Z⟩

/-- **The box is solved like the puzzle.** Take any arrangement and any goal. The box can reach the
goal with exactly `k` moves if and only if the puzzle can. So the box has a solution exactly when
the puzzle has one, the shortest solutions are equally long, and the only dead ends of the box are
the dead ends of the puzzle. -/
theorem goals_alike {law : (Shown n → Bool) → (Shown n → Bool) → Prop}
    {σ : Fin (n + 3) → Fin (n + 2) → Bool} {name : Fin (n + 3) → P} {Z : Puzzle P}
    (h : Becomes law σ name Z) (goal : P → Prop) {a : (latchBox n).Part → Place} (ha : Ready σ a)
    (k : Nat) :
    (∃ b, Ready σ b ∧ goal (place name b) ∧
      Run (Box.Slides (latchBox n) law) (place name) a k b) ↔
      ∃ q, goal q ∧ Z.Route (place name a) k q := by
  constructor
  · intro ⟨b, hb, g, r⟩
    exact ⟨_, g, (h.same k a b ha hb).mp r⟩
  · intro ⟨q, g, r⟩
    obtain ⟨b, hb, e⟩ := h.shows q
    exact ⟨b, hb, e ▸ g, (h.same k a b ha hb).mpr (e.symm ▸ r)⟩

/-! ### Some part has to work one way only -/

/-- If every step can be made backwards, then every play can be. -/
theorem Run.back {step : S → S → Prop} {read : S → P} (fair : ∀ a b, step a b → step b a)
    {a b : S} {k : Nat} (p : Run step read a k b) : Run step read b k a := by
  induction p with
  | stay => exact .stay
  | still _ h e ih =>
    have q := (Run.one (fair _ _ h) e.symm).trans ih
    rwa [Nat.zero_add] at q
  | turn _ h e ih =>
    have q := (Run.turn .stay (fair _ _ h) fun c => e c.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at q

/-- **Solid parts alone can't make a one-way move.** Take any box of solid parts and any house rule
that allows every slide also backwards. The parts may have any shape and any number. Take any
reading, and look only at the arrangements that we want. If the box is the puzzle `Z`, then all
moves of `Z` can be reversed. -/
theorem one_way_needed {V : Type} {B : Box V} {law : (V → Bool) → (V → Bool) → Prop}
    (fair : ∀ s t, law s t → law t s) {ready : (B.Part → Place) → Prop}
    {read : (B.Part → Place) → P} {Z : Puzzle P} (shows : ∀ p, ∃ a, ready a ∧ read a = p)
    (same : ∀ k a b, ready a → ready b →
      (Run (Box.Slides B law) read a k b ↔ Z.Route (read a) k (read b))) : Z.Undoable := by
  intro p q m
  obtain ⟨a, ha, rfl⟩ := shows p
  obtain ⟨b, hb, rfl⟩ := shows q
  have back := Run.back (fun a b ⟨fa, fb, ⟨p, move⟩, ok⟩ => ⟨fb, fa, ⟨p, slide_symm move⟩,
    fair _ _ ok⟩) ((same 1 a b ha hb).mpr (.move .stay m))
  have r := (same 1 b a hb ha).mp back
  cases r with
  | move r m =>
    cases r
    exact m

/-! ### The number of switches

`start`, `split_length`, `names_needed`, `settings`, `settings_length`, `mem_settings` and
`switches_for_words` are copied from `SwitchCount.lean`. -/

/-- The word that starts with the letter `b` and goes on with the word `x`. -/
def start {a : Nat} (b : Bool) (x : Fin a → Bool) : Fin (a + 1) → Bool := Fin.cases b x

/-- Every entry of a list passes a test or fails it. -/
theorem split_length {C : Type} (p : C → Bool) : ∀ l : List C,
    (l.filter p).length + (l.filter fun c => !p c).length = l.length
  | [] => rfl
  | c :: l => by
    have ih := split_length p l
    cases h : p c
    · rw [List.filter_cons_of_neg (by rw [h]; simp), List.filter_cons_of_pos (by rw [h]; rfl),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by rw [h]; simp),
        List.length_cons, List.length_cons]
      omega

open Classical in
/-- **Words need names.** There are `2 ^ a` words of `a` letters, each letter on or off. If
different words have different names, then a list with all the names has at least `2 ^ a`
entries. -/
theorem names_needed : ∀ (a : Nat) {C : Type} (f : (Fin a → Bool) → C) (all : List C),
    (∀ x y, f x = f y → x = y) → (∀ x, f x ∈ all) → 2 ^ a ≤ all.length
  | 0, _, f, all, _, mem => by
    have h := mem fun k => k.elim0
    cases all with
    | nil => exact absurd h (List.not_mem_nil _)
    | cons c l => rw [List.length_cons]; exact Nat.succ_le_succ (Nat.zero_le _)
  | a + 1, C, f, all, inj, mem => by
    have tail : ∀ (b : Bool) (x y : Fin a → Bool), start b x = start b y → x = y := by
      intro b x y h
      funext i
      exact congrFun h i.succ
    have head : ∀ x y : Fin a → Bool, start true x ≠ start false y := by
      intro x y h
      exact Bool.noConfusion (congrFun h 0)
    let p : C → Bool := fun c => decide (∃ x, f (start true x) = c)
    have h1 := names_needed a (fun x => f (start true x)) (all.filter p)
      (fun x y h => tail _ _ _ (inj _ _ h))
      (fun x => List.mem_filter.2 ⟨mem _, decide_eq_true ⟨x, rfl⟩⟩)
    have h2 := names_needed a (fun x => f (start false x)) (all.filter fun c => !p c)
      (fun x y h => tail _ _ _ (inj _ _ h))
      (fun x => List.mem_filter.2 ⟨mem _, by
        have no : ¬ ∃ y, f (start true y) = f (start false x) :=
          fun ⟨y, h⟩ => head y x (inj _ _ h)
        show (!decide (∃ y, f (start true y) = f (start false x))) = true
        rw [decide_eq_false no]
        rfl⟩)
    have h3 := split_length p all
    rw [Nat.pow_succ]
    omega

open Classical in
/-- All settings of the switches in a list. Every other switch is off. -/
noncomputable def settings : List S → List (S → Bool)
  | [] => [fun _ => false]
  | a :: l => (settings l).map (fun f s => if s = a then false else f s) ++
      (settings l).map (fun f s => if s = a then true else f s)

theorem settings_length : ∀ l : List S, (settings l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by
    simp only [settings, List.length_append, List.length_map, List.length_cons, settings_length l,
      Nat.pow_succ]
    omega

open Classical in
/-- A setting is in the list when it only turns on switches of the list. -/
theorem mem_settings : ∀ (l : List S) (f : S → Bool), (∀ s, f s = true → s ∈ l) → f ∈ settings l
  | [], f, h => by
    have e : f = fun _ => false := by
      funext s
      cases hs : f s with
      | false => rfl
      | true => exact absurd (h s hs) (List.not_mem_nil _)
    rw [e]
    exact List.mem_cons_self _ _
  | a :: l, f, h => by
    have ih := mem_settings l (fun s => if s = a then false else f s) (by
      intro s hs
      have hs' : (if s = a then false else f s) = true := hs
      by_cases e : s = a
      · rw [if_pos e] at hs'
        exact Bool.noConfusion hs'
      · rw [if_neg e] at hs'
        exact (List.mem_cons.1 (h s hs')).resolve_left e)
    refine List.mem_append.2 ?_
    cases ha : f a with
    | false =>
      refine Or.inl (List.mem_map.2 ⟨_, ih, ?_⟩)
      funext s
      by_cases e : s = a
      · simp [e, ha]
      · simp [e]
    | true =>
      refine Or.inr (List.mem_map.2 ⟨_, ih, ?_⟩)
      funext s
      by_cases e : s = a
      · simp [e, ha]
      · simp [e]

/-- **Switches are needed for words.** If different words of `a` letters have different settings of
the switches, then there are at least `a` switches. -/
theorem switches_for_words [Listed S] {a : Nat} (f : (Fin a → Bool) → S → Bool)
    (inj : ∀ x y, f x = f y → x = y) : a ≤ size S := by
  have h := names_needed a f (settings Listed.all) inj
    (fun x => mem_settings _ _ fun s _ => Listed.complete s)
  rw [settings_length] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).1 h

theorem other_inj {u : Fin (n + 3)} {i j : Fin (n + 2)} (h : other u i = other u j) : i = j := by
  have e := congrArg Fin.val h
  unfold other at e
  apply Fin.ext
  split at e <;> split at e <;> simp only at e <;> omega

/-- The number of the `i`-th position other than `u`. -/
def slot (u : Fin (n + 3)) (i : Fin (n + 2)) : Fin ((n + 3) * (n + 2)) :=
  ⟨u.val * (n + 2) + i.val, by
    have h : (u.val + 1) * (n + 2) ≤ (n + 3) * (n + 2) := Nat.mul_le_mul_right _ u.isLt
    rw [Nat.succ_mul] at h
    omega⟩

theorem slot_onto (k : Fin ((n + 3) * (n + 2))) : ∃ u i, slot (n := n) u i = k := by
  have h := Nat.div_add_mod k.val (n + 2)
  refine ⟨⟨k.val / (n + 2), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm _ _))⟩,
    ⟨k.val % (n + 2), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
  show k.val / (n + 2) * (n + 2) + k.val % (n + 2) = k.val
  rw [Nat.mul_comm]
  exact h

/-- The puzzle that a table describes. -/
def wired (x : Fin ((n + 3) * (n + 2)) → Bool) : Puzzle (Fin (n + 3)) where
  move p q := ∃ i, other p i = q ∧ x (slot p i) = true
  changes p := fun ⟨i, e, _⟩ => other_ne p i e

theorem wired_inj {x y : Fin ((n + 3) * (n + 2)) → Bool}
    (h : ∀ p q, (wired x).move p q ↔ (wired y).move p q) : x = y := by
  funext k
  obtain ⟨u, i, rfl⟩ := slot_onto k
  have one : ∀ {x y : Fin ((n + 3) * (n + 2)) → Bool},
      (∀ p q, (wired x).move p q → (wired y).move p q) → x (slot u i) = true →
      y (slot u i) = true := by
    intro x y h on
    obtain ⟨j, e, on'⟩ := h u (other u i) ⟨i, rfl, on⟩
    exact other_inj e ▸ on'
  cases a : x (slot u i) with
  | true => exact (one (fun p q => (h p q).1) a).symm
  | false =>
    cases b : y (slot u i) with
    | false => rfl
    | true => exact absurd (one (fun p q => (h p q).2) b) (by rw [a]; simp)

/-- **No machine has fewer switches.** Let `plays σ Z` mean that some machine is the puzzle `Z` when
its switches stand as `σ` says. The machine may be anything at all. Every setting gives one puzzle
at most. If every puzzle on `N = n + 3` positions is played with some setting, then there are at
least `N (N - 1)` switches. Our box has exactly this number. -/
theorem switches_least [Listed S] (plays : (S → Bool) → Puzzle (Fin (n + 3)) → Prop)
    (one : ∀ {σ Y Z}, plays σ Y → plays σ Z → ∀ p q, Y.move p q → Z.move p q)
    (all : ∀ Z, ∃ σ, plays σ Z) : (n + 3) * (n + 2) ≤ size S := by
  refine switches_for_words (fun x => Classical.choose (all (wired x))) fun x y e => ?_
  have hx := Classical.choose_spec (all (wired x))
  have hy := Classical.choose_spec (all (wired y))
  have e' : Classical.choose (all (wired x)) = Classical.choose (all (wired y)) := e
  rw [e'] at hx
  exact wired_inj fun p q => ⟨one hx hy p q, one hy hx p q⟩

end OneLatch

#print axioms OneLatch.one_latch
#print axioms OneLatch.every_puzzle
#print axioms OneLatch.goals_alike
#print axioms OneLatch.one_way_needed
#print axioms OneLatch.switches_least
#print axioms OneLatch.latch_plays
#print axioms OneLatch.free_plays
#print axioms OneLatch.rules_same
#print axioms OneLatch.slides_iff
/-!
One sprung pawl is the one latch.

Prepend `Motion.lean`, `PlatesOnRods.lean` and `OneLatch.lean`.

OneLatch.lean has one box for all puzzles with at most N positions. It needs one house rule: the
latch plate goes in at any time, and it comes out only while the button plate is in. Here nobody
keeps this rule. A hidden pawl with a spring does it. The pawl moves by itself as soon as it can, and
the player has no say in this.

The pawl has two places, up and down. Its spring pushes it down. While the latch is out, it lies
under the pawl and keeps it up. While the button is in, it keeps the pawl up too. So the pawl can be
down only while the latch is in and the button is out, and then it jumps down at once. The pawl blocks
the way of the latch with a flat side. The button has a slope, so it lifts the pawl when it goes in.
The hand can't reach the pawl. FallingLatch.lean has solid blocks that do all this.

What is proved:

* `pawl_is`. Take any puzzle with at most N positions, N at least 3, one-way moves included. Set the
  switches of the box for it. Then the box with the sprung pawl is this puzzle. It shows every
  position, and from every state the plays with k changes lead to the positions that the puzzle
  reaches with k moves. So it does no harm that the pawl moves without being asked.
* `pawl_latch`. Every step of the player keeps the rule `Latch` of OneLatch.lean.
* `lift_run`. Every play of the box with the house rule is a play with the pawl.

No number of hands helps against this pawl, since no hand can hold it. Springs that hands can hold
are treated in SpringHands.lean. There one spring for every hand is needed.

What was known. See OneLatch.lean for the box and FallingLatch.lean for the pawl. A spring bolt with a
slope is an old lock part. A search found no earlier theorem that one such part is enough for every
finite puzzle. That is not a proof that none exists.

What is not covered. The plates and the pawl are joined by rules here and not in one list of cubes.
The plates of PlatesOnRods.lean stop each other through rods, while the button has to push the pawl.
So a common box needs a drawing and a proof of its own. Force, time and friction are not modelled.
-/

namespace SpringLatch
open OneLatch PlatesOnRods

variable {P : Type} {n : Nat}

/-- A state of the box with the pawl. The switches stand as `σ` says. `up` is the place of the
pawl. It can be down only while the latch is in and the button is out. -/
structure State (σ : Fin (n + 3) → Fin (n + 2) → Bool) where
  at_ : Shown n → Bool
  up : Bool
  legal : Legal at_
  kept : Set σ at_
  under : up = false → at_ .latch = true ∧ at_ .button = false

variable {σ : Fin (n + 3) → Fin (n + 2) → Bool}

/-- The pawl jumps down. -/
def Drop (a b : State σ) : Prop := a.up = true ∧ b.up = false ∧ b.at_ = a.at_

/-- Nothing jumps. -/
def Rests (a : State σ) : Prop := ∀ b, ¬ Drop a b

/-- The hand moves one plate. The pawl stays where it is, or the button goes in and lifts it. -/
def Hand (a b : State σ) : Prop :=
  OneMove a.at_ b.at_ ∧ (b.up = a.up ∨
    (a.at_ .button = false ∧ b.at_ .button = true ∧ b.up = true))

/-- The box with the pawl. The pawl is faster than the hand. -/
def pawl (σ : Fin (n + 3) → Fin (n + 2) → Bool) (name : Fin (n + 3) → P) : Motion.Mech P :=
  ⟨State σ, fun a b => Drop a b ∨ (Rests a ∧ Hand a b), fun a => reading name a.at_⟩

theorem move_one {I : Type} {s t : I → Bool} (m : OneMove s t) {i j : I} (hi : t i ≠ s i)
    (hj : t j ≠ s j) : i = j := by
  obtain ⟨k, _, rest⟩ := m
  have a : i = k := Classical.byContradiction fun e => hi (rest i e)
  have b : j = k := Classical.byContradiction fun e => hj (rest j e)
  exact a.trans b.symm

/-- **The pawl keeps the rule.** When the player acts, the latch comes out only while the button is
in. -/
theorem pawl_latch {a b : State σ} (rest : Rests a) (s : Hand a b) :
    Moves Latch Legal a.at_ b.at_ := by
  refine ⟨a.legal, b.legal, s.1, fun u i => (b.kept u i).trans (a.kept u i).symm,
    fun into out => ?_⟩
  cases c : a.at_ .button with
  | true => rfl
  | false =>
    exfalso
    rcases s.2 with e | ⟨_, y, _⟩
    · cases u : a.up with
      | true => exact rest ⟨a.at_, false, a.legal, a.kept, fun _ => ⟨into, c⟩⟩ ⟨u, rfl, rfl⟩
      | false =>
        have := (b.under (e.trans u)).1
        rw [out] at this
        exact absurd this (by decide)
    · exact absurd (move_one s.1 (i := .latch) (j := .button) (by rw [into, out]; decide)
        (by rw [c, y]; decide)) (by simp)

variable {name : Fin (n + 3) → P}

/-- A play with the pawl is a play with the house rule. -/
theorem to_run {a b : State σ} {k : Nat} (p : (pawl σ name).Play a k b) :
    Run (Moves Latch Legal) (reading name) a.at_ k b.at_ := by
  induction p with
  | stay => exact .stay
  | still _ s e ih =>
    rcases s with d | ⟨r, s⟩
    · rw [d.2.2]; exact ih
    · exact .still ih (pawl_latch r s) e
  | turn _ s e ih =>
    rcases s with d | ⟨r, s⟩
    · exact absurd (congrArg (reading name) d.2.2) e
    · exact .turn ih (pawl_latch r s) e

/-- The pawl comes to rest. -/
theorem to_rest (a : State σ) :
    ∃ b, (pawl σ name).Play a 0 b ∧ b.at_ = a.at_ ∧ Rests b := by
  by_cases c : Rests a
  · exact ⟨a, .stay, rfl, c⟩
  · obtain ⟨b, hb⟩ := Classical.not_forall.1 c
    have d := Classical.not_not.1 hb
    refine ⟨b, .still .stay (.inl d) (congrArg (reading name) d.2.2), d.2.2, fun e h => ?_⟩
    have := h.1
    rw [d.2.1] at this
    exact absurd this (by decide)

/-- **Every play with the house rule can be made with the pawl.** -/
theorem lift_run (a : State σ) {k : Nat} {t : Shown n → Bool}
    (r : Run (Moves Latch Legal) (reading name) a.at_ k t) :
    ∃ b, (pawl σ name).Play a k b ∧ b.at_ = t := by
  have one : ∀ (b : State σ) (t : Shown n → Bool), Moves Latch Legal b.at_ t →
      ∃ c d, (pawl σ name).Play b 0 c ∧ c.at_ = b.at_ ∧ (pawl σ name).step c d ∧ d.at_ = t := by
    intro b t ⟨_, ht, move, kept, latch⟩
    obtain ⟨c, p, e, rest⟩ := to_rest (name := name) b
    have set : Set σ t := fun u i => (kept u i).trans (b.kept u i)
    rw [← e] at move latch
    have up : (c.up = true ∨ (c.at_ .button = false ∧ t .button = true)) →
        ∃ d, (pawl σ name).step c d ∧ d.at_ = t := fun h =>
      ⟨⟨t, true, ht, set, fun x => absurd x (by decide)⟩,
        .inr ⟨rest, move, h.imp Eq.symm fun x => ⟨x.1, x.2, rfl⟩⟩, rfl⟩
    have all : ∃ d, (pawl σ name).step c d ∧ d.at_ = t := by
      cases u : c.up with
      | true => exact up (.inl u)
      | false =>
        have under := c.under u
        cases x : t .button with
        | true => exact up (.inr ⟨under.2, x⟩)
        | false =>
          have y : t .latch = true := by
            cases y : t .latch with
            | true => rfl
            | false => exact absurd ((latch under.1 y).symm.trans under.2) (by decide)
          exact ⟨⟨t, false, ht, set, fun _ => ⟨y, x⟩⟩, .inr ⟨rest, move, .inl u.symm⟩, rfl⟩
    obtain ⟨d, s, f⟩ := all
    exact ⟨c, d, p, e, s, f⟩
  induction r with
  | stay => exact ⟨a, .stay, rfl⟩
  | still _ m e ih =>
    obtain ⟨b, p, rfl⟩ := ih
    obtain ⟨c, d, q, x, s, rfl⟩ := one b _ m
    exact ⟨d, (p.trans q).still s (e.trans (congrArg (reading name) x).symm), rfl⟩
  | turn _ m e ih =>
    obtain ⟨b, p, rfl⟩ := ih
    obtain ⟨c, d, q, x, s, rfl⟩ := one b _ m
    exact ⟨d, (p.trans q).turn s fun y => e (y.trans (congrArg (reading name) x)), rfl⟩

/-- The same puzzle in the words of PlatesOnRods.lean. -/
def old (Z : Motion.Puzzle P) : PlatesOnRods.Puzzle P := ⟨Z.move, Z.changes⟩

theorem old_route {Z : Motion.Puzzle P} {p q : P} {k : Nat} :
    (old Z).Route p k q ↔ Z.Route p k q := by
  constructor <;> intro r <;> induction r with
  | stay => exact .stay
  | move _ m ih => exact .move ih m

/-- **One sprung pawl is enough for every finite puzzle.** Take a puzzle with at most `n + 3`
positions. Its moves may be one-way. With its switches set, the box in which a hidden pawl jumps by
itself is this puzzle, and the numbers of moves agree. -/
theorem pawl_is (onto : ∀ p, ∃ u, name u = p) (Z : Motion.Puzzle P) :
    (pawl (code name (old Z)) name).Is Z := by
  have calm : ∀ u, Set (code name (old Z)) (calm (code name (old Z)) u) := fun _ _ _ => rfl
  have plays := @latch_plays P n Latch (fun _ _ => wheel_latch) (fun _ _ h => h) name onto (old Z)
  constructor
  · intro p
    obtain ⟨u, hu⟩ := onto p
    exact ⟨⟨_, true, calm_legal _ u, calm u, fun x => absurd x (by decide)⟩,
      (congrArg name (calm_seen _ u)).trans hu⟩
  · intro a k q
    constructor
    · rintro ⟨b, p, rfl⟩
      exact old_route.1 ((plays a.legal b.legal a.kept b.kept k).1 (to_run p))
    · intro r
      obtain ⟨u, hu⟩ := onto q
      have e : reading name (OneLatch.calm (code name (old Z)) u) = q :=
        (congrArg name (calm_seen _ u)).trans hu
      have run := (plays a.legal (calm_legal _ u) a.kept (calm u) k).2
        (by rw [e]; exact old_route.2 r)
      obtain ⟨b, p, f⟩ := lift_run a run
      exact ⟨b, p, (congrArg (reading name) f).trans e⟩

end SpringLatch

#print axioms SpringLatch.pawl_latch
#print axioms SpringLatch.pawl_is
