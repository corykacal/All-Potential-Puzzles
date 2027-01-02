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
The puzzles of a hexaflexagon are exactly the trees of triangles.

Prepend `Motion.lean`.

A hexaflexagon is a hexagon folded from one strip of paper triangles. Pinch three of its six spokes,
open it in the middle, and a hidden face comes to light. This file says which puzzles can be
played in this way.

The model. Around the middle lie six stacks of triangles, alternately of two kinds, `one` and
`two`. A stack is a single sheet, or two smaller stacks that lie on each other and hang together at
the rim. A pinch flex turns the upper part of `one` over and puts the turned stack `two` under its
lower part. It can also be done with the spokes folded up, and after turning the ring by one sixth
the other stacks are opened. What the player sees is the pair of faces above and below. Every face
has its own color.

A tree of triangles is a puzzle that starts with one position. Again and again a triangle with two
new positions is hung on an old position, which until then lies on at most one triangle. Two
positions are joined by a move when they are corners of one triangle.

What is proved:

* `flexagon_iff`. A puzzle is played by the pinch flexes of a hexaflexagon with t + 2 faces exactly
  when it is a tree of t triangles. Everything that can be done with the ring can be done in the
  puzzle with the same number of moves, and the other way round. So each hexaflexagon is such a
  puzzle, and each such puzzle comes from a strip. The proof slits one sheet into two layers for
  each triangle.
* `exact_size`. With t triangles there are 2 t + 1 positions and 3 t moves. So n faces give
  2 n - 3 pairs of faces that can be seen and 3 n - 6 flexes.
* `no_long_loop`. In these puzzles every loop of different positions has length three. So a
  puzzle with a loop of four or more positions is not played by any hexaflexagon.
* `tour`. A round trip with 3 t moves shows every pair of faces.
* `adds_nothing`. However the faces are colored and read, a ring plays like a mechanism with
  finitely many states, and every step can be taken back. So sliding solids can do the same.
* `strip_kept`. No flex cuts the strip. The sheets keep their order and their colors along it.
* `joined_flex`, `step_back`. Every move is a single flex, if need be after a turn by one sixth,
  and every flex can be taken back.

What was known. Tuckerman's traverse, the map of a flexagon as an array of triangles and the
slitting of sheets are in Conrad and Hartline, "Flexagons", RIAS report 62-11 (1962),
https://erikdemaine.org/flexagons/Conrad-Hartline-1962/ . They state that slitting gives a map of
triangles without an enclosed corner and that a tour of N faces takes 3 N - 6 flexes. Stacks as
binary trees and their number go back to Oakley and Wisner, "Flexagons", American Mathematical
Monthly 64 (1957), see also https://arxiv.org/abs/1005.5736 .

What is not covered. Paper has no thickness here and bends as far as it has to. Only the pinch flex
of a ring with three equal thirds is treated. The V-flex and other moves that break the threefold
symmetry, and the turning over of the whole ring, are left out. That each list of stacks can be
folded from a straight or bent strip is known and is not proved here, only that the order of the
sheets along the strip stays.
-/

namespace Flexagon

open Motion

/-! ### Stacks, rings and flexes -/

/-- A stack of paper triangles between two neighboring spokes of the ring. A sheet has a color on
its upper and on its lower side. A bigger stack consists of two stacks that lie on each other and
hang together at the rim. -/
inductive Pat where
  | sheet (up down : Nat)
  | pile (top bottom : Pat)

/-- The stack turned over. -/
def Pat.turn : Pat → Pat
  | .sheet u d => .sheet d u
  | .pile t b => .pile b.turn t.turn

/-- The color that is seen from above. -/
def Pat.up : Pat → Nat
  | .sheet u _ => u
  | .pile t _ => t.up

/-- The color that is seen from below. -/
def Pat.down : Pat → Nat
  | .sheet _ d => d
  | .pile _ b => b.down

/-- The number of sheets. -/
def Pat.sheets : Pat → Nat
  | .sheet _ _ => 1
  | .pile t b => t.sheets + b.sheets

/-- The colors between the layers, from top to bottom. -/
def Pat.inner : Pat → List Nat
  | .sheet _ _ => []
  | .pile t b => t.inner ++ t.down :: b.inner

/-- Layers that touch have the same color there. -/
def Pat.Painted : Pat → Prop
  | .sheet _ _ => True
  | .pile t b => t.down = b.up ∧ t.Painted ∧ b.Painted

/-- A hexaflexagon lying flat. Going around there are six stacks, `one two one two one two`. -/
structure Ring where
  one : Pat
  two : Pat

/-- What a hand can do. `around` turns the ring by one sixth of a full turn. `down` is the pinch
flex. Three spokes are folded down such that each stack `two` comes to lie under its neighbor
`one`. The ring opens in the middle, inside the stacks `one`. `up` is the same flex with the spokes
folded up. -/
inductive Step : Ring → Ring → Prop
  | around (p q) : Step ⟨p, q⟩ ⟨q, p⟩
  | down (t b q) : Step ⟨.pile t b, q⟩ ⟨t.turn, .pile b q.turn⟩
  | up (p t b) : Step ⟨p, .pile t b⟩ ⟨.pile p.turn t, b.turn⟩

/-- The color on the upper face of the ring and the color on its lower face. -/
def Ring.seen (r : Ring) : Nat × Nat := (r.one.up, r.one.down)

/-- The number of sheets in each third of the ring. This is the number of faces. -/
def Ring.faces (r : Ring) : Nat := r.one.sheets + r.two.sheets

/-- Each face of the ring has one color, and different faces have different colors. -/
structure Ring.Painted (r : Ring) : Prop where
  one : r.one.Painted
  two : r.two.Painted
  up : r.two.up = r.one.up
  down : r.two.down = r.one.down
  different : (r.one.up :: r.one.down :: (r.one.inner ++ r.two.inner)).Nodup

/-- What can be reached by hand. -/
inductive Reach (r : Ring) : Ring → Prop
  | stay : Reach r r
  | step {s t} : Reach r s → Step s t → Reach r t

/-- The ring as a mechanism. `name` says how the seen pair of faces is read. -/
def Ring.mech {P : Type} (r : Ring) (name : Nat × Nat → P) : Mech P where
  State := {s : Ring // Reach r s}
  step s t := Step s.1 t.1
  look s := name s.1.seen

/-! ### The strip -/

/-- The sheets in the order in which they hang together in the strip of paper, each with its two
colors. The layers of a stack alternate between the two directions. -/
def Pat.strip : Bool → Pat → List (Nat × Nat)
  | true, .sheet u d => [(u, d)]
  | false, .sheet u d => [(d, u)]
  | true, .pile t b => t.strip false ++ b.strip false
  | false, .pile t b => b.strip true ++ t.strip true

/-- One third of the strip. The whole ring is this piece three times, closed to a loop. -/
def Ring.strip (r : Ring) : List (Nat × Nat) := r.one.strip true ++ r.two.strip true

section turning

theorem turn_turn : ∀ p : Pat, p.turn.turn = p
  | .sheet _ _ => rfl
  | .pile t b => by simp only [Pat.turn, turn_turn t, turn_turn b]

theorem up_turn : ∀ p : Pat, p.turn.up = p.down
  | .sheet _ _ => rfl
  | .pile _ b => up_turn b

theorem down_turn : ∀ p : Pat, p.turn.down = p.up
  | .sheet _ _ => rfl
  | .pile t _ => down_turn t

theorem sheets_turn : ∀ p : Pat, p.turn.sheets = p.sheets
  | .sheet _ _ => rfl
  | .pile t b => by simp only [Pat.turn, Pat.sheets, sheets_turn t, sheets_turn b, Nat.add_comm]

theorem sheets_pos : ∀ p : Pat, 0 < p.sheets
  | .sheet _ _ => Nat.one_pos
  | .pile t _ => Nat.add_pos_left (sheets_pos t) _

theorem painted_turn : ∀ p : Pat, p.Painted → p.turn.Painted
  | .sheet _ _, _ => trivial
  | .pile t b, ⟨e, x, y⟩ =>
    ⟨by rw [down_turn, up_turn, e], painted_turn b y, painted_turn t x⟩

theorem inner_turn : ∀ p : Pat, p.Painted → p.turn.inner.Perm p.inner
  | .sheet _ _, _ => .nil
  | .pile t b, ⟨e, x, y⟩ => by
    simp only [Pat.turn, Pat.inner, down_turn, ← e]
    refine (List.Perm.append (inner_turn b y) ((inner_turn t x).cons _)).trans ?_
    refine List.perm_middle.trans ?_
    exact ((List.perm_append_comm).cons _).trans List.perm_middle.symm

theorem strip_turn : ∀ (p : Pat) (s : Bool), p.turn.strip (!s) = p.strip s
  | .sheet _ _, true => rfl
  | .sheet _ _, false => rfl
  | .pile t b, true => by
    have := strip_turn t false; have := strip_turn b false
    simp_all [Pat.turn, Pat.strip]
  | .pile t b, false => by
    have := strip_turn t true; have := strip_turn b true
    simp_all [Pat.turn, Pat.strip]

end turning

/-- **No flex cuts the strip.** The sheets keep their order along the strip and their colors. The
loop may be read from another sheet on. -/
theorem strip_kept {r s : Ring} (h : Step r s) :
    ∃ x y, r.strip = x ++ y ∧ s.strip = y ++ x := by
  cases h with
  | around p q => exact ⟨_, _, rfl, rfl⟩
  | down t b q =>
    refine ⟨[], _, (List.nil_append _).symm, ?_⟩
    have a := strip_turn t false
    have c := strip_turn q true
    simp only [Bool.not_false, Bool.not_true] at a c
    simp only [Ring.strip, Pat.strip, a, c, List.append_assoc, List.append_nil]
  | up p t b =>
    refine ⟨[], _, (List.nil_append _).symm, ?_⟩
    have a := strip_turn b false
    have c := strip_turn p true
    simp only [Bool.not_false, Bool.not_true] at a c
    simp only [Ring.strip, Pat.strip, a, c, List.append_assoc, List.append_nil]

/-- **Every flex can be taken back.** -/
theorem step_back {r s : Ring} (h : Step r s) : Step s r := by
  cases h with
  | around p q => exact .around q p
  | down t b q => simpa only [turn_turn] using Step.up t.turn b q.turn
  | up p t b => simpa only [turn_turn] using Step.down p.turn t b.turn

theorem reach_trans {r s t : Ring} (h : Reach r s) (k : Reach s t) : Reach r t := by
  induction k with
  | stay => exact h
  | step _ m ih => exact .step ih m

theorem reach_back {r s : Ring} (h : Reach r s) : Reach s r := by
  induction h with
  | stay => exact .stay
  | step _ m ih => exact reach_trans (.step .stay (step_back m)) ih

/-- No flex changes the number of faces. -/
theorem faces_kept {r s : Ring} (h : Step r s) : s.faces = r.faces := by
  cases h <;> simp only [Ring.faces, Pat.sheets, sheets_turn] <;> omega

theorem painted_kept {r s : Ring} (h : Step r s) (good : r.Painted) : s.Painted := by
  cases h with
  | around p q =>
    obtain ⟨a, b, c, d, e⟩ := good
    refine ⟨b, a, c.symm, d.symm, ?_⟩
    simp only at c d ⊢
    rw [c, d]
    exact (((List.perm_append_comm).cons _).cons _).nodup_iff.1 e
  | down t b q =>
    obtain ⟨⟨m, a, a'⟩, b', c, d, e⟩ := good
    simp only [Pat.up, Pat.down, Pat.inner] at c d e m
    refine ⟨painted_turn t a, ⟨?_, a', painted_turn q b'⟩, ?_, ?_, ?_⟩
    · rw [up_turn, d]
    · simp only [Pat.up, up_turn, m]
    · simp only [Pat.down, down_turn, c]
    · refine (List.Perm.nodup_iff (List.perm_iff_count.2 fun x => ?_)).1 e
      have h1 := (inner_turn t a).count_eq x
      have h2 := (inner_turn q b').count_eq x
      simp only [Pat.inner, up_turn, down_turn, List.count_append, List.count_cons, h1, h2]
      omega
  | up p t b =>
    obtain ⟨b', ⟨m, a, a'⟩, c, d, e⟩ := good
    simp only [Pat.up, Pat.down, Pat.inner] at c d e m
    refine ⟨⟨?_, painted_turn p b', a⟩, painted_turn b a', ?_, ?_, ?_⟩
    · rw [down_turn, c]
    · simp only [Pat.up, up_turn, d]
    · simp only [Pat.down, down_turn, m]
    · refine (List.Perm.nodup_iff (List.perm_iff_count.2 fun x => ?_)).1 e
      have h1 := (inner_turn p b').count_eq x
      have h2 := (inner_turn b a').count_eq x
      simp only [Pat.inner, Pat.up, Pat.down, up_turn, down_turn, List.count_append,
        List.count_cons, h1, h2]
      omega

/-! ### Trees of triangles -/

/-- Three positions that are joined by moves in pairs. -/
abbrev Tri (P : Type) := P × P × P

/-- `e` is a corner of the triangle. -/
def On {P : Type} (e : P) (T : Tri P) : Prop := e = T.1 ∨ e = T.2.1 ∨ e = T.2.2

/-- The positions of a picture with the first position `a` and the triangles `l`. -/
def Place {P : Type} (a : P) (l : List (Tri P)) (e : P) : Prop := e = a ∨ ∃ T, T ∈ l ∧ On e T

/-- Two different corners of one triangle. -/
def Joined {P : Type} (l : List (Tri P)) (e f : P) : Prop := e ≠ f ∧ ∃ T, T ∈ l ∧ On e T ∧ On f T

/-- At most one triangle has the corner `e`. -/
def Free {P : Type} (l : List (Tri P)) (e : P) : Prop :=
  ∀ T T', T ∈ l → T' ∈ l → On e T → On e T' → T = T'

/-- **How a tree of triangles grows.** It starts with one position. Again and again a triangle with
two new positions is hung on an old position, which until then lies on at most one triangle. -/
inductive Grown {P : Type} (a : P) : List (Tri P) → Prop
  | start : Grown a []
  | grow {l e x y} : Grown a l → Place a l e → Free l e → ¬ Place a l x → ¬ Place a l y → x ≠ y →
      Grown a ((e, x, y) :: l)

/-- The puzzle is a tree of `t` triangles. Two positions are joined by a move exactly when they are
corners of one triangle. -/
def TriangleTree {P : Type} (t : Nat) (Z : Puzzle P) : Prop :=
  ∃ a l, Grown a l ∧ l.length = t ∧ (∀ e, Place a l e) ∧ ∀ e f, Z.move e f ↔ Joined l e f

/-! ### The triangles of a ring -/

/-- The pair of faces that is seen when the stack is a whole stack of the ring. Layers inside a
stack lie upside down in turn, and `s` keeps track of that. -/
def Pat.place (s : Bool) (p : Pat) : Nat × Nat := if s then (p.up, p.down) else (p.down, p.up)

/-- One triangle for every pair of stacks that hang together at the rim. -/
def Pat.tris : Bool → Pat → List (Tri (Nat × Nat))
  | _, .sheet _ _ => []
  | s, .pile t b => b.tris (!s) ++ (t.tris (!s) ++
      [(Pat.place s (.pile t b), t.place (!s), b.place (!s))])

/-- All triangles of the ring. -/
def Ring.tris (r : Ring) : List (Tri (Nat × Nat)) := r.two.tris true ++ r.one.tris true

theorem tris_length : ∀ (p : Pat) (s : Bool), (p.tris s).length + 1 = p.sheets
  | .sheet _ _, _ => rfl
  | .pile t b, s => by
    have := tris_length t (!s); have := tris_length b (!s)
    simp only [Pat.tris, Pat.sheets, List.length_append, List.length_cons, List.length_nil]
    omega

theorem ring_tris_length (r : Ring) : r.tris.length + 2 = r.faces := by
  have := tris_length r.one true; have := tris_length r.two true
  simp only [Ring.tris, Ring.faces, List.length_append]
  omega

theorem place_turn (p : Pat) (s : Bool) : p.turn.place (!s) = p.place s := by
  cases s <;> simp [Pat.place, up_turn, down_turn]

/-- A stack that is turned over has the same triangles. -/
theorem tris_turn : ∀ (p : Pat) (s : Bool) (T), T ∈ p.tris s →
    ∃ T', T' ∈ p.turn.tris (!s) ∧ ∀ e, On e T ↔ On e T'
  | .sheet _ _, _, _, h => absurd h (List.not_mem_nil _)
  | .pile t b, s, T, h => by
    simp only [Pat.tris, List.mem_append, List.mem_singleton, Pat.turn] at h ⊢
    rcases h with h | h | h
    · obtain ⟨T', m, e⟩ := tris_turn b _ T h
      exact ⟨T', .inr (.inl m), e⟩
    · obtain ⟨T', m, e⟩ := tris_turn t _ T h
      exact ⟨T', .inl m, e⟩
    · refine ⟨_, .inr (.inr rfl), fun e => ?_⟩
      rw [h, place_turn b (!s), place_turn t (!s)]
      have : Pat.place (!s) (.pile b.turn t.turn) = Pat.place s (.pile t b) :=
        place_turn (.pile t b) s
      rw [this]
      simp only [On]
      constructor <;> rintro (h | h | h) <;> simp [h]

/-- A step keeps every triangle. -/
theorem tris_kept {r s : Ring} (h : Step r s) (good : r.Painted) (T) (m : T ∈ r.tris) :
    ∃ T', T' ∈ s.tris ∧ ∀ e, On e T ↔ On e T' := by
  cases h with
  | around p q =>
    simp only [Ring.tris, List.mem_append] at m ⊢
    exact ⟨T, m.symm, fun _ => Iff.rfl⟩
  | down t b q =>
    obtain ⟨⟨m', _, _⟩, _, c, d, _⟩ := good
    simp only [Pat.up, Pat.down] at c d m'
    simp only [Ring.tris, Pat.tris, List.mem_append, List.mem_singleton] at m ⊢
    rcases m with m | m | m | m
    · obtain ⟨T', m, e⟩ := tris_turn q _ T m
      exact ⟨T', .inl (.inl m), e⟩
    · exact ⟨T, .inl (.inr (.inl m)), fun _ => Iff.rfl⟩
    · obtain ⟨T', m, e⟩ := tris_turn t _ T m
      exact ⟨T', .inr m, e⟩
    · refine ⟨_, .inl (.inr (.inr rfl)), fun e => ?_⟩
      rw [m, show (!true) = false from rfl]
      simp only [On, Pat.place, Pat.up, Pat.down, up_turn, down_turn, c, d, m', if_true, if_false,
        Bool.false_eq_true]
      constructor <;> rintro (h | h | h) <;> simp [h]
  | up p t b =>
    obtain ⟨_, ⟨m', _, _⟩, c, d, _⟩ := good
    simp only [Pat.up, Pat.down] at c d m'
    simp only [Ring.tris, Pat.tris, List.mem_append, List.mem_singleton] at m ⊢
    rcases m with (m | m | m) | m
    · obtain ⟨T', m, e⟩ := tris_turn b _ T m
      exact ⟨T', .inl m, e⟩
    · exact ⟨T, .inr (.inl m), fun _ => Iff.rfl⟩
    · refine ⟨_, .inr (.inr (.inr rfl)), fun e => ?_⟩
      rw [m, show (!true) = false from rfl]
      simp only [On, Pat.place, Pat.up, Pat.down, up_turn, down_turn, c, d, m', if_true, if_false,
        Bool.false_eq_true]
      constructor <;> rintro (h | h | h) <;> simp [h]
    · obtain ⟨T', m, e⟩ := tris_turn p _ T m
      exact ⟨T', .inr (.inr (.inl m)), e⟩

/-- All pairs of faces that the ring can show. -/
def Ring.Shows (r : Ring) (e : Nat × Nat) : Prop := Place r.seen r.tris e

theorem root_on (t b : Pat) (s : Bool) : On (Pat.place s (.pile t b))
    (Pat.place s (.pile t b), t.place (!s), b.place (!s)) := .inl rfl

theorem shows_step {r s : Ring} (h : Step r s) (good : r.Painted) {e} (m : r.Shows e) :
    s.Shows e := by
  rcases m with m | ⟨T, m, o⟩
  · cases h with
    | around p q => exact .inl (by simp only [m, Ring.seen, good.up.symm, good.down.symm])
    | down t b q =>
      have : On e (Pat.place true (.pile t b), t.place false, b.place false) := .inl m
      obtain ⟨T, m, o⟩ := tris_kept (.down t b q) good _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))
      exact .inr ⟨T, m, (o _).1 this⟩
    | up p t b =>
      have : On e (Pat.place true (.pile t b), t.place false, b.place false) := by
        refine .inl (m.trans ?_)
        have a := good.up; have b := good.down
        simp only [Ring.seen, Pat.place, if_true] at a b ⊢
        rw [a, b]
      obtain ⟨T, m, o⟩ := tris_kept (.up p t b) good _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))
      exact .inr ⟨T, m, (o _).1 this⟩
  · obtain ⟨T', m, o'⟩ := tris_kept h good T m
    exact .inr ⟨T', m, (o' _).1 o⟩

theorem joined_step {r s : Ring} (h : Step r s) (good : r.Painted) {e f} (m : Joined r.tris e f) :
    Joined s.tris e f := by
  obtain ⟨ne, T, m, a, b⟩ := m
  obtain ⟨T', m, o⟩ := tris_kept h good T m
  exact ⟨ne, T', m, (o _).1 a, (o _).1 b⟩

/-- Everything about a ring that stays when it is flexed. -/
structure Kept (r s : Ring) : Prop where
  painted : s.Painted
  faces : s.faces = r.faces
  shows : ∀ e, s.Shows e ↔ r.Shows e
  joined : ∀ e f, Joined s.tris e f ↔ Joined r.tris e f

theorem kept {r s : Ring} (good : r.Painted) (h : Reach r s) : Kept r s := by
  induction h with
  | stay => exact ⟨good, rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | step _ m ih =>
    have good' := painted_kept m ih.painted
    exact ⟨good', (faces_kept m).trans ih.faces,
      fun e => ⟨fun h => (ih.shows e).1 (shows_step (step_back m) good' h),
        fun h => shows_step m ih.painted ((ih.shows e).2 h)⟩,
      fun e f => ⟨fun h => (ih.joined e f).1 (joined_step (step_back m) good' h),
        fun h => joined_step m ih.painted ((ih.joined e f).2 h)⟩⟩

/-! ### Different stacks show different faces -/

/-- All colors of a stack. -/
def Pat.colors (p : Pat) : List Nat := p.up :: p.down :: p.inner

theorem colors_pile {t b : Pat} (e : t.down = b.up) (x : Nat) :
    x ∈ Pat.colors (.pile t b) ↔ x ∈ t.colors ∨ x ∈ b.colors := by
  simp only [Pat.colors, Pat.up, Pat.down, Pat.inner, List.mem_cons, List.mem_append, e]
  constructor
  · rintro (h | h | h | h | h) <;> simp [h]
  · rintro ((h | h | h) | (h | h | h)) <;> simp [h]

theorem place_colors (p : Pat) (s : Bool) :
    (p.place s).1 ∈ p.colors ∧ (p.place s).2 ∈ p.colors := by
  cases s <;> simp [Pat.place, Pat.colors]

/-- A corner of a triangle inside a stack shows colors of this stack. Unless it is the place of the
whole stack, it shows a color from between the layers. -/
theorem on_tris : ∀ (p : Pat) (s : Bool), p.Painted → ∀ {T e}, T ∈ p.tris s → On e T →
    (e.1 ∈ p.colors ∧ e.2 ∈ p.colors) ∧ (e = p.place s ∨ e.1 ∈ p.inner ∨ e.2 ∈ p.inner)
  | .sheet _ _, _, _, _, _, h, _ => absurd h (List.not_mem_nil _)
  | .pile t b, s, ⟨c, x, y⟩, T, e, h, o => by
    have here : ∀ {q : Pat}, (q = t ∨ q = b) → ((e.1 ∈ q.colors ∧ e.2 ∈ q.colors) ∧
        (e = q.place (!s) ∨ e.1 ∈ q.inner ∨ e.2 ∈ q.inner)) →
        (e.1 ∈ Pat.colors (.pile t b) ∧ e.2 ∈ Pat.colors (.pile t b)) ∧
        (e = Pat.place s (.pile t b) ∨ e.1 ∈ Pat.inner (.pile t b) ∨
          e.2 ∈ Pat.inner (.pile t b)) := by
      intro q hq ⟨⟨a, a'⟩, w⟩
      rw [colors_pile c, colors_pile c]
      simp only [Pat.inner, List.mem_append, List.mem_cons]
      rcases hq with rfl | rfl
      · refine ⟨⟨.inl a, .inl a'⟩, .inr ?_⟩
        rcases w with w | w | w
        · cases s <;> simp [w, Pat.place]
        · exact .inl (.inl w)
        · exact .inr (.inl w)
      · refine ⟨⟨.inr a, .inr a'⟩, .inr ?_⟩
        rcases w with w | w | w
        · cases s <;> simp [w, Pat.place, c]
        · exact .inl (.inr (.inr w))
        · exact .inr (.inr (.inr w))
    simp only [Pat.tris, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    · exact here (.inr rfl) (on_tris b _ y h o)
    · exact here (.inl rfl) (on_tris t _ x h o)
    · rw [h] at o
      rcases o with o | o | o
      · exact ⟨by rw [o]; exact place_colors _ s, .inl o⟩
      · exact here (.inl rfl) ⟨by rw [o]; exact place_colors _ _, .inl o⟩
      · exact here (.inr rfl) ⟨by rw [o]; exact place_colors _ _, .inl o⟩

/-- The place of the whole stack lies only on its outermost triangle. -/
theorem root_only {t b : Pat} {s : Bool} (good : Pat.Painted (.pile t b))
    (diff : (Pat.colors (.pile t b)).Nodup) {T} (h : T ∈ Pat.tris s (.pile t b))
    (o : On (Pat.place s (.pile t b)) T) :
    T = (Pat.place s (.pile t b), t.place (!s), b.place (!s)) := by
  obtain ⟨c, x, y⟩ := good
  simp only [Pat.colors, Pat.up, Pat.down, Pat.inner, List.nodup_cons, List.mem_cons,
    List.mem_append, not_or] at diff
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, _⟩ := diff
  simp only [Pat.tris, List.mem_append, List.mem_singleton] at h
  rcases h with h | h | h
  · obtain ⟨_, w⟩ := on_tris b _ y h o
    cases s <;> simp [Pat.place, Pat.up, Pat.down, n1, Ne.symm n1, n4, n7, ← c, n3, n6, Ne.symm n3,
      Ne.symm n6] at w
  · obtain ⟨_, w⟩ := on_tris t _ x h o
    cases s <;> simp [Pat.place, Pat.up, Pat.down, n1, Ne.symm n1, n2, n5, n3, n6, Ne.symm n3,
      Ne.symm n6] at w
  · exact h
/-! ### Flexing walks along the triangles -/

/-- A change of what is seen is a move along a triangle. -/
theorem step_joined {r s : Ring} (h : Step r s) (good : r.Painted) :
    s.seen = r.seen ∨ Joined r.tris r.seen s.seen := by
  by_cases e : s.seen = r.seen
  · exact .inl e
  · refine .inr ⟨Ne.symm e, ?_⟩
    cases h with
    | around p q => exact absurd (by simp only [Ring.seen, good.up, good.down]) e
    | down t b q =>
      refine ⟨_, List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))),
        .inl rfl, .inr (.inl ?_)⟩
      simp [Ring.seen, Pat.place, up_turn, down_turn]
    | up p t b =>
      refine ⟨_, List.mem_append_left _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl))),
        .inl ?_, .inr (.inr ?_)⟩
      · simp only [Ring.seen, Pat.place, if_true, good.up, good.down]
      · have m : t.down = b.up := good.two.1
        have c : b.down = p.down := good.down
        simp [Ring.seen, Pat.place, Pat.up, Pat.down, up_turn, m, c]

theorem diff_one {r : Ring} (good : r.Painted) : r.one.colors.Nodup := by
  refine List.Nodup.sublist ?_ good.different
  exact ((List.sublist_append_left _ _).cons₂ _).cons₂ _

theorem diff_two {r : Ring} (good : r.Painted) : r.two.colors.Nodup := by
  refine List.Nodup.sublist ?_ good.different
  rw [Pat.colors, good.up, good.down]
  exact ((List.sublist_append_right _ _).cons₂ _).cons₂ _

/-- One flex, if need be after turning the ring by one sixth. -/
def Flex (r s : Ring) : Prop := Step r s ∨ ∃ m, Step r m ∧ m.seen = r.seen ∧ Step m s

/-- **Every move along a triangle is a single flex.** -/
theorem joined_flex {r : Ring} (good : r.Painted) {f} (h : Joined r.tris r.seen f) :
    ∃ s, Flex r s ∧ s.seen = f := by
  obtain ⟨p, q⟩ := r
  obtain ⟨ne, T, m, o, o'⟩ := h
  have d1 := diff_one good
  have d2 := diff_two good
  have g1 := good.one
  have g2 := good.two
  have turn : Ring.seen ⟨q, p⟩ = Ring.seen ⟨p, q⟩ := by
    simp only [Ring.seen]; rw [show q.up = p.up from good.up, show q.down = p.down from good.down]
  have back : Step ⟨p, q⟩ ⟨q, p⟩ := .around p q
  rcases List.mem_append.1 m with m | m
  · cases q with
    | sheet => exact absurd m (List.not_mem_nil _)
    | pile t b =>
      have o2 : On (Pat.place true (.pile t b)) T := by
        have : Pat.place true (.pile t b) = Ring.seen ⟨p, .pile t b⟩ := turn
        rw [this]; exact o
      rw [root_only g2 d2 m o2] at o'
      have c : t.down = b.up := g2.1
      have d : b.down = p.down := good.down
      rcases o' with o' | o' | o'
      · exact absurd (turn.symm.trans o'.symm) ne
      · refine ⟨_, .inr ⟨_, back, turn, .down t b p⟩, ?_⟩
        rw [o']; simp [Ring.seen, Pat.place, up_turn, down_turn]
      · refine ⟨_, .inl (.up p t b), ?_⟩
        rw [o']; simp [Ring.seen, Pat.place, Pat.up, Pat.down, up_turn, c, d]
  · cases p with
    | sheet => exact absurd m (List.not_mem_nil _)
    | pile t b =>
      rw [root_only g1 d1 m o] at o'
      have c : t.down = b.up := g1.1
      have d : q.down = b.down := good.down
      rcases o' with o' | o' | o'
      · exact absurd o'.symm ne
      · refine ⟨_, .inl (.down t b q), ?_⟩
        rw [o']; simp [Ring.seen, Pat.place, up_turn, down_turn]
      · refine ⟨_, .inr ⟨_, back, turn, .up q t b⟩, ?_⟩
        rw [o']; simp [Ring.seen, Pat.place, Pat.up, Pat.down, up_turn, c, d]

/-- Every pair of faces in the list comes up. -/
theorem find : ∀ (n : Nat) (p q : Pat), p.sheets ≤ n → ∀ {T e}, T ∈ p.tris true → On e T →
    ∃ s, Reach ⟨p, q⟩ s ∧ s.seen = e
  | 0, p, _, le, _, _, _, _ => absurd (sheets_pos p) (by omega)
  | _ + 1, .sheet _ _, _, _, _, _, m, _ => absurd m (List.not_mem_nil _)
  | n + 1, .pile t b, q, le, T, e, m, o => by
    have ht := sheets_pos t
    have hb := sheets_pos b
    simp only [Pat.sheets] at le
    have goT : Reach ⟨.pile t b, q⟩ ⟨t.turn, .pile b q.turn⟩ := .step .stay (.down t b q)
    have goB : Reach ⟨.pile t b, q⟩ ⟨b.turn, .pile q.turn t⟩ :=
      .step (.step (.step .stay (.around _ _)) (.up q t b)) (.around _ _)
    have seeT : Ring.seen ⟨t.turn, .pile b q.turn⟩ = t.place false := by
      simp [Ring.seen, Pat.place, up_turn, down_turn]
    have seeB : Ring.seen ⟨b.turn, .pile q.turn t⟩ = b.place false := by
      simp [Ring.seen, Pat.place, up_turn, down_turn]
    simp only [Pat.tris, List.mem_append, List.mem_singleton] at m
    rcases m with m | m | m
    · obtain ⟨T', m, o'⟩ := tris_turn b _ T m
      obtain ⟨s, r, e⟩ := find n b.turn (.pile q.turn t) (by rw [sheets_turn]; omega) m ((o' _).1 o)
      exact ⟨s, reach_trans goB r, e⟩
    · obtain ⟨T', m, o'⟩ := tris_turn t _ T m
      obtain ⟨s, r, e⟩ := find n t.turn (.pile b q.turn) (by rw [sheets_turn]; omega) m ((o' _).1 o)
      exact ⟨s, reach_trans goT r, e⟩
    · rw [m] at o
      rcases o with o | o | o
      · exact ⟨_, .stay, by rw [o]; simp [Ring.seen, Pat.place]⟩
      · exact ⟨_, goT, by rw [o]; exact seeT⟩
      · exact ⟨_, goB, by rw [o]; exact seeB⟩

/-- **The ring shows exactly the pairs of faces in the list.** -/
theorem shows_iff {r : Ring} (good : r.Painted) (e) : r.Shows e ↔ ∃ s, Reach r s ∧ s.seen = e := by
  constructor
  · rintro (h | ⟨T, m, o⟩)
    · exact ⟨r, .stay, h.symm⟩
    · obtain ⟨p, q⟩ := r
      rcases List.mem_append.1 m with m | m
      · obtain ⟨s, r, e⟩ := find _ q p (Nat.le_refl _) m o
        exact ⟨s, reach_trans (.step .stay (.around p q)) r, e⟩
      · exact find _ p q (Nat.le_refl _) m o
  · rintro ⟨s, h, w⟩
    exact ((kept good h).shows e).1 (.inl w.symm)

/-- **The ring is the puzzle of its triangles.** -/
theorem ring_is {P : Type} {r : Ring} (good : r.Painted) {name : Nat × Nat → P}
    (apart : ∀ e f, r.Shows e → r.Shows f → name e = name f → e = f) {Z : Puzzle P}
    (all : ∀ z, ∃ e, r.Shows e ∧ name e = z)
    (moves : ∀ z w, Z.move z w ↔ ∃ e f, Joined r.tris e f ∧ name e = z ∧ name f = w) :
    (r.mech name).Is Z := by
  have here : ∀ s : (r.mech name).State, r.Shows s.1.seen := fun s =>
    (shows_iff good _).2 ⟨s.1, s.2, rfl⟩
  refine ⟨fun z => ?_, fun s k z => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨e, h, rfl⟩ := all z
    obtain ⟨s, h', rfl⟩ := (shows_iff good e).1 h
    exact ⟨⟨s, h'⟩, rfl⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | @still k b c _ h e ih => rw [e]; exact ih
    | @turn k b c _ h e ih =>
      refine .move ih ((moves _ _).2 ⟨b.1.seen, c.1.seen, ?_, rfl, rfl⟩)
      have K := kept good b.2
      rcases step_joined (show Step b.1 c.1 from h) K.painted with w | w
      · exact absurd (by simp only [Ring.mech, w]) e
      · exact (K.joined _ _).1 w
  · induction h with
    | stay => exact ⟨s, .stay, rfl⟩
    | @move k z w _ m ih =>
      obtain ⟨t, p, hz⟩ := ih
      obtain ⟨e, f, j, he, hf⟩ := (moves _ _).1 m
      have K := kept good t.2
      have back : ∀ {e f}, Joined r.tris e f → r.Shows e := by
        rintro e f ⟨_, T, m, a, _⟩
        exact .inr ⟨T, m, a⟩
      have e0 : e = t.1.seen := apart _ _ (back j) (here t) (he.trans hz.symm)
      have f0 : r.Shows f := by
        obtain ⟨_, T, m, _, b⟩ := j
        exact .inr ⟨T, m, b⟩
      have j' : Joined t.1.tris t.1.seen f := (K.joined _ _).2 (e0 ▸ j)
      obtain ⟨u, flex, hu⟩ := joined_flex K.painted j'
      have seen : ∀ v : (r.mech name).State, v.1.seen = f → (r.mech name).look v = w :=
        fun v h => by rw [← hf, ← h]; rfl
      have new : name f ≠ name t.1.seen := fun h => j'.1 (apart _ _ f0 (here t) h).symm
      rcases flex with h | ⟨m, h, e1, h'⟩
      · refine ⟨⟨u, .step t.2 h⟩, .turn p h ?_, seen _ hu⟩
        show name u.seen ≠ name t.1.seen
        rw [hu]; exact new
      · let v : (r.mech name).State := ⟨m, .step t.2 h⟩
        refine ⟨⟨u, .step v.2 h'⟩, .turn (.still (c := v) p h ?_) h' ?_, seen _ hu⟩
        · show name m.seen = name t.1.seen
          rw [e1]
        · show name u.seen ≠ name m.seen
          rw [hu, e1]; exact new
/-! ### Every ring gives a tree of triangles -/

theorem place_cons {P : Type} {a : P} {l : List (Tri P)} {T e} (h : Place a (T :: l) e) :
    Place a l e ∨ On e T := by
  rcases h with h | ⟨T', m, o⟩
  · exact .inl (.inl h)
  · rcases List.mem_cons.1 m with rfl | m
    · exact .inr o
    · exact .inl (.inr ⟨T', m, o⟩)

theorem place_more {P : Type} {a : P} {l l' : List (Tri P)} {e} (h : Place a l e) :
    Place a (l' ++ l) e := by
  rcases h with h | ⟨T, m, o⟩
  · exact .inl h
  · exact .inr ⟨T, List.mem_append_right _ m, o⟩

theorem place_append {P : Type} {a : P} {l l' : List (Tri P)} {e} (h : Place a (l' ++ l) e) :
    Place a l e ∨ ∃ T, T ∈ l' ∧ On e T := by
  rcases h with h | ⟨T, m, o⟩
  · exact .inl (.inl h)
  · rcases List.mem_append.1 m with m | m
    · exact .inr ⟨T, m, o⟩
    · exact .inl (.inr ⟨T, m, o⟩)

theorem nodup_parts {l l' : List Nat} (h : (l ++ l').Nodup) :
    l.Nodup ∧ l'.Nodup ∧ ∀ {x}, x ∈ l → x ∈ l' → False := by
  obtain ⟨a, b, c⟩ := List.pairwise_append.1 h
  exact ⟨a, b, fun h h' => c _ h _ h' rfl⟩

/-- The triangles of a stack can be hung on its place one after the other. -/
theorem grow_pat {a : Nat × Nat} : ∀ (p : Pat) (s : Bool) (l : List (Tri (Nat × Nat))),
    p.Painted → p.colors.Nodup → Grown a l → Place a l (p.place s) → Free l (p.place s) →
    (∀ e, Place a l e → e.1 ∉ p.inner ∧ e.2 ∉ p.inner) → Grown a (p.tris s ++ l)
  | .sheet _ _, _, _, _, _, g, _, _, _ => g
  | .pile t b, s, l, ⟨c, gt, gb⟩, diff, g, at', free, fresh => by
    have d := diff
    simp only [Pat.colors, Pat.up, Pat.down, Pat.inner, List.nodup_cons, List.mem_cons,
      List.mem_append, not_or] at d
    obtain ⟨⟨_, n2, n3, n4⟩, ⟨n5, n6, n7⟩, rest⟩ := d
    obtain ⟨dt, db, tb⟩ := nodup_parts rest
    obtain ⟨ct, db⟩ := List.nodup_cons.1 db
    have tc : t.down ∉ t.inner := fun h => tb h (List.mem_cons_self _ _)
    have mid : t.down ∈ Pat.inner (.pile t b) := by simp [Pat.inner]
    have freshX : ¬ Place a l (t.place (!s)) := fun h => by
      have := fresh _ h
      cases s <;> simp [Pat.place, mid] at this
    have freshY : ¬ Place a l (b.place (!s)) := fun h => by
      have := fresh _ h
      cases s <;> simp [Pat.place, ← c, mid] at this
    have ne : t.place (!s) ≠ b.place (!s) := by
      cases s <;> simp [Pat.place, ← c, n3, n6, Ne.symm n3, Ne.symm n6]
    have g1 := Grown.grow g at' free freshX freshY ne
    have root : ∀ {e}, On e (Pat.place s (.pile t b), t.place (!s), b.place (!s)) →
        (e.1 ∉ t.inner ∧ e.2 ∉ t.inner) ∧ (e.1 ∉ b.inner ∧ e.2 ∉ b.inner) := by
      rintro e (o | o | o) <;> rw [o] <;> cases s <;>
        simp [Pat.place, Pat.up, Pat.down, ← c, n2, n4, n5, n7, tc, ct]
    have old : ∀ {e}, Place a l e →
        (e.1 ∉ t.inner ∧ e.2 ∉ t.inner) ∧ (e.1 ∉ b.inner ∧ e.2 ∉ b.inner) := by
      intro e h
      have := fresh _ h
      simp only [Pat.inner, List.mem_append, List.mem_cons, not_or] at this
      exact ⟨⟨this.1.1, this.2.1⟩, this.1.2.2, this.2.2.2⟩
    have g2 := grow_pat t (!s) _ gt
      (by simp only [Pat.colors, List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨n3, n2⟩, tc, dt⟩) g1
      (.inr ⟨_, List.mem_cons_self _ _, .inr (.inl rfl)⟩)
      (by
        intro T T' m m' o o'
        rcases List.mem_cons.1 m with rfl | m
        · rcases List.mem_cons.1 m' with rfl | m'
          · rfl
          · exact absurd (.inr ⟨_, m', o'⟩) freshX
        · exact absurd (.inr ⟨_, m, o⟩) freshX)
      (fun e h => (place_cons h).elim (fun h => (old h).1) fun o => (root o).1)
    have stay : ∀ {T e}, T ∈ t.tris (!s) → On e T →
        (e = t.place (!s) ∨ e.1 ∈ t.inner ∨ e.2 ∈ t.inner) ∧ e.1 ∉ b.inner ∧ e.2 ∉ b.inner := by
      intro T e m o
      obtain ⟨⟨h1, h2⟩, w⟩ := on_tris t _ gt m o
      have out : ∀ x, x ∈ t.colors → x ∉ b.inner := by
        intro x hx hb
        rcases List.mem_cons.1 hx with rfl | hx
        · exact n4 hb
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ct hb
          · exact tb hx (List.mem_cons_of_mem _ hb)
      exact ⟨w, out _ h1, out _ h2⟩
    have g3 := grow_pat b (!s) _ gb
      (by simp only [Pat.colors, List.nodup_cons, List.mem_cons, not_or, ← c]
          exact ⟨⟨Ne.symm n6, ct⟩, n7, db⟩) g2
      (place_more (.inr ⟨_, List.mem_cons_self _ _, .inr (.inr rfl)⟩))
      (by
        have only : ∀ {T}, T ∈ t.tris (!s) ++
            (Pat.place s (.pile t b), t.place (!s), b.place (!s)) :: l → On (b.place (!s)) T →
            T = (Pat.place s (.pile t b), t.place (!s), b.place (!s)) := by
          intro T m o
          rcases List.mem_append.1 m with m | m
          · have h := (stay m o).1
            have h' := (root (.inr (.inr rfl) : On (b.place (!s)) _)).1
            rcases h with h | h | h
            · exact absurd h.symm ne
            · exact absurd h h'.1
            · exact absurd h h'.2
          · rcases List.mem_cons.1 m with m | m
            · exact m
            · exact absurd (.inr ⟨_, m, o⟩) freshY
        intro T T' m m' o o'
        rw [only m o, only m' o'])
      (fun e h => (place_append h).elim
        (fun h => (place_cons h).elim (fun h => (old h).2) fun o => (root o).2)
        fun ⟨_, m, o⟩ => (stay m o).2)
    simpa only [Pat.tris, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using g3

theorem ring_grown {r : Ring} (good : r.Painted) : Grown r.seen r.tris := by
  obtain ⟨p, q⟩ := r
  have d := good.different
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at d
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, rest⟩ := d
  obtain ⟨_, _, apart⟩ := nodup_parts rest
  have g := grow_pat (a := Ring.seen ⟨p, q⟩) p true [] good.one (diff_one good) .start
    (.inl (by simp [Ring.seen, Pat.place])) (fun _ _ m => absurd m (List.not_mem_nil _))
    (by
      rintro e (h | ⟨_, m, _⟩)
      · rw [h]; exact ⟨n2, n4⟩
      · exact absurd m (List.not_mem_nil _))
  rw [List.append_nil] at g
  have same : q.place true = p.place true := by
    simp only [Pat.place, if_true]
    rw [show q.up = p.up from good.up, show q.down = p.down from good.down]
  refine grow_pat q true _ good.two (diff_two good) g ?_ ?_ ?_
  · exact .inl same
  · rw [same]
    cases p with
    | sheet => exact fun _ _ m => absurd m (List.not_mem_nil _)
    | pile t b =>
      intro T T' m m' o o'
      rw [root_only good.one (diff_one good) m o, root_only good.one (diff_one good) m' o']
  · rintro e (h | ⟨T, m, o⟩)
    · rw [h]; exact ⟨n3, n5⟩
    · obtain ⟨⟨h1, h2⟩, _⟩ := on_tris p _ good.one m o
      have out : ∀ x, x ∈ p.colors → x ∉ q.inner := by
        intro x hx hb
        rcases List.mem_cons.1 hx with rfl | hx
        · exact n3 hb
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact n5 hb
          · exact apart hx hb
      exact ⟨out _ h1, out _ h2⟩

/-- New names for the corners of a triangle. -/
def Tri.map {P Q : Type} (g : P → Q) (T : Tri P) : Tri Q := (g T.1, g T.2.1, g T.2.2)

theorem on_map {P Q : Type} {g : P → Q} {T : Tri P} {z : Q} :
    On z (Tri.map g T) ↔ ∃ e, On e T ∧ g e = z := by
  constructor
  · rintro (h | h | h)
    · exact ⟨_, .inl rfl, h.symm⟩
    · exact ⟨_, .inr (.inl rfl), h.symm⟩
    · exact ⟨_, .inr (.inr rfl), h.symm⟩
  · rintro ⟨e, h | h | h, rfl⟩
    · exact .inl (by rw [h]; rfl)
    · exact .inr (.inl (by rw [h]; rfl))
    · exact .inr (.inr (by rw [h]; rfl))

theorem place_map {P Q : Type} {g : P → Q} {a : P} {l : List (Tri P)} {z : Q} :
    Place (g a) (l.map (Tri.map g)) z ↔ ∃ e, Place a l e ∧ g e = z := by
  constructor
  · rintro (h | ⟨T, m, o⟩)
    · exact ⟨a, .inl rfl, h.symm⟩
    · obtain ⟨T, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨e, o, h⟩ := on_map.1 o
      exact ⟨e, .inr ⟨T, m', o⟩, h⟩
  · rintro ⟨e, h | ⟨T, m, o⟩, rfl⟩
    · exact .inl (by rw [h])
    · exact .inr ⟨_, List.mem_map_of_mem _ m, on_map.2 ⟨e, o, rfl⟩⟩

theorem grown_map {P Q : Type} {g : P → Q} {a : P} {l : List (Tri P)} (h : Grown a l) :
    (∀ e f, Place a l e → Place a l f → g e = g f → e = f) →
    Grown (g a) (l.map (Tri.map g)) := by
  induction h with
  | start => exact fun _ => .start
  | @grow l e x y _ at' free nx ny ne ih =>
    intro inj
    have more : ∀ {f}, Place a l f → Place a ((e, x, y) :: l) f := fun h => place_more (l' := [_]) h
    have px : Place a ((e, x, y) :: l) x := .inr ⟨_, List.mem_cons_self _ _, .inr (.inl rfl)⟩
    have py : Place a ((e, x, y) :: l) y := .inr ⟨_, List.mem_cons_self _ _, .inr (.inr rfl)⟩
    refine .grow (ih fun f f' h h' => inj f f' (more h) (more h')) (place_map.2 ⟨e, at', rfl⟩)
      ?_ ?_ ?_ fun h => ne (inj _ _ px py h)
    · intro T T' m m' o o'
      obtain ⟨T, n, rfl⟩ := List.mem_map.1 m
      obtain ⟨T', n', rfl⟩ := List.mem_map.1 m'
      clear m m'
      obtain ⟨f, o, h⟩ := on_map.1 o
      obtain ⟨f', o', h'⟩ := on_map.1 o'
      have h := inj _ _ (more (.inr ⟨T, n, o⟩)) (more at') h
      have h' := inj _ _ (more (.inr ⟨T', n', o'⟩)) (more at') h'
      rw [free T T' n n' (h ▸ o) (h' ▸ o')]
    · intro h
      obtain ⟨f, h, e'⟩ := place_map.1 h
      exact nx (inj _ _ (more h) px e' ▸ h)
    · intro h
      obtain ⟨f, h, e'⟩ := place_map.1 h
      exact ny (inj _ _ (more h) py e' ▸ h)

theorem joined_map {P Q : Type} {g : P → Q} {a : P} {l : List (Tri P)}
    (inj : ∀ e f, Place a l e → Place a l f → g e = g f → e = f) {z w : Q} :
    Joined (l.map (Tri.map g)) z w ↔ ∃ e f, Joined l e f ∧ g e = z ∧ g f = w := by
  constructor
  · rintro ⟨ne, T, m, o, o'⟩
    obtain ⟨T, n, rfl⟩ := List.mem_map.1 m
    obtain ⟨e, q, rfl⟩ := on_map.1 o
    obtain ⟨f, q', rfl⟩ := on_map.1 o'
    exact ⟨e, f, ⟨fun h => ne (by rw [h]), T, n, q, q'⟩, rfl, rfl⟩
  · rintro ⟨e, f, ⟨ne, T, m, o, o'⟩, rfl, rfl⟩
    exact ⟨fun h => ne (inj _ _ (.inr ⟨T, m, o⟩) (.inr ⟨T, m, o'⟩) h), _, List.mem_map_of_mem _ m,
      on_map.2 ⟨e, o, rfl⟩, on_map.2 ⟨f, o', rfl⟩⟩

/-! ### Every tree of triangles is a ring -/

theorem fresh_color : ∀ l : List Nat, ∃ c, ∀ x, x ∈ l → x < c
  | [] => ⟨0, fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: l => by
    obtain ⟨c, h⟩ := fresh_color l
    refine ⟨a + c + 1, fun x m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := h x m; omega

/-- The single sheet of a stack is slit into two layers, with a new color between them. -/
def Ring.slit (p : Pat) (c : Nat) : Ring := ⟨p, .pile (.sheet p.up c) (.sheet c p.down)⟩

/-- Every triangle that is hung on a free place of the ring is the slitting of one sheet. -/
theorem slit_ring {p : Pat} {u d : Nat} (good : Ring.Painted ⟨p, .sheet u d⟩) :
    ∃ c, (Ring.slit p c).Painted ∧ (Ring.slit p c).faces = p.sheets + 2 ∧
      (Ring.slit p c).tris = ((p.up, p.down), (c, p.up), (p.down, c)) :: p.tris true ∧
      ¬ Ring.Shows ⟨p, .sheet u d⟩ (c, p.up) ∧ ¬ Ring.Shows ⟨p, .sheet u d⟩ (p.down, c) ∧
      (c, p.up) ≠ (p.down, c) := by
  obtain ⟨c, hc⟩ := fresh_color p.colors
  have new : c ∉ p.colors := fun h => Nat.lt_irrefl _ (hc c h)
  have diff := diff_one good
  have n := new
  simp only [Pat.colors, List.mem_cons, not_or] at n
  have out : ∀ e, Ring.Shows ⟨p, .sheet u d⟩ e → e.1 ∈ p.colors ∧ e.2 ∈ p.colors := by
    rintro e (h | ⟨T, m, o⟩)
    · rw [h]; exact ⟨by simp [Ring.seen, Pat.colors], by simp [Ring.seen, Pat.colors]⟩
    · exact (on_tris p _ good.one m o).1
  refine ⟨c, ⟨good.one, ⟨rfl, trivial, trivial⟩, rfl, rfl, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩
  · refine (List.Perm.nodup_iff (l₁ := c :: p.colors) ?_).1 (List.nodup_cons.2 ⟨new, diff⟩)
    refine List.perm_iff_count.2 fun x => ?_
    simp only [Ring.slit, Pat.colors, Pat.inner, Pat.down, List.count_cons, List.count_append,
      List.count_nil, List.nil_append]
    omega
  · simp [Ring.slit, Ring.tris, Pat.tris, Pat.place, Pat.up, Pat.down]
  · exact fun h => new (out _ h).1
  · exact fun h => new (out _ h).2
  · intro h
    exact n.2.1 (congrArg Prod.fst h)

/-- A ring that plays a given picture. -/
structure Draws {P : Type} (r : Ring) (g : Nat × Nat → P) (a : P) (l : List (Tri P)) : Prop where
  painted : r.Painted
  faces : r.faces = l.length + 2
  apart : ∀ e f, r.Shows e → r.Shows f → g e = g f → e = f
  shows : ∀ z, Place a l z ↔ ∃ e, r.Shows e ∧ g e = z
  moves : ∀ z w, Joined l z w ↔ ∃ e f, Joined r.tris e f ∧ g e = z ∧ g f = w
theorem Draws.kept {P : Type} {r s : Ring} {g : Nat × Nat → P} {a : P} {l : List (Tri P)}
    (D : Draws r g a l) (h : Reach r s) : Draws s g a l := by
  have K := Flexagon.kept D.painted h
  refine ⟨K.painted, K.faces.trans D.faces, fun e f h h' => D.apart e f ((K.shows e).1 h)
    ((K.shows f).1 h'), fun z => (D.shows z).trans ?_, fun z w => (D.moves z w).trans ?_⟩
  · exact ⟨fun ⟨e, h, h'⟩ => ⟨e, (K.shows e).2 h, h'⟩, fun ⟨e, h, h'⟩ => ⟨e, (K.shows e).1 h, h'⟩⟩
  · exact ⟨fun ⟨e, f, h, h'⟩ => ⟨e, f, (K.joined e f).2 h, h'⟩,
      fun ⟨e, f, h, h'⟩ => ⟨e, f, (K.joined e f).1 h, h'⟩⟩

theorem three_corners {P : Type} {T : Tri P} {a b c d : P} (ha : On a T) (hb : On b T)
    (hc : On c T) (hd : On d T) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    c = d := by
  obtain ⟨x, y, z⟩ := T
  simp only [On] at ha hb hc hd
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> subst ha <;> subst hb <;>
    (first | exact absurd rfl ab | skip) <;> rcases hc with hc | hc | hc <;>
    rcases hd with hd | hd | hd <;> first
      | exact hc.trans hd.symm
      | exact absurd hc.symm ac
      | exact absurd hc.symm bc
      | exact absurd hd.symm ad
      | exact absurd hd.symm bd

/-- Where both stacks can be opened, two triangles meet. -/
theorem not_free {P : Type} {t b t' b' : Pat} {g : Nat × Nat → P} {a : P} {l : List (Tri P)}
    (D : Draws ⟨.pile t b, .pile t' b'⟩ g a l)
    (free : Free l (g (Ring.seen ⟨.pile t b, .pile t' b'⟩))) : False := by
  have good := D.painted
  have d := good.different
  have c : t.down = b.up := good.one.1
  have c' : t'.down = b'.up := good.two.1
  have u : t'.up = t.up := good.up
  have w : b'.down = b.down := good.down
  simp only [Pat.up, Pat.down, Pat.inner, List.nodup_cons, List.mem_cons, List.mem_append,
    not_or] at d
  obtain ⟨⟨n1, ⟨n2, n3, n4⟩, n5, n6, n7⟩, ⟨⟨n8, n9, n10⟩, n11, n12, n13⟩, rest⟩ := d
  obtain ⟨_, _, far⟩ := nodup_parts rest
  have cc : t.down ≠ t'.down := fun h =>
    far (List.mem_append_right _ (List.mem_cons_self _ _))
      (h ▸ List.mem_append_right _ (List.mem_cons_self _ _))
  have in1 : (Pat.place true (.pile t b), t.place false, b.place false) ∈
      Ring.tris ⟨.pile t b, .pile t' b'⟩ := by simp [Ring.tris, Pat.tris]
  have in2 : (Pat.place true (.pile t' b'), t'.place false, b'.place false) ∈
      Ring.tris ⟨.pile t b, .pile t' b'⟩ := by simp [Ring.tris, Pat.tris]
  have e1 : Ring.seen ⟨.pile t b, .pile t' b'⟩ = (t.up, b.down) := rfl
  have j1 : Joined (Ring.tris ⟨.pile t b, .pile t' b'⟩) (t.up, b.down) (t.down, t.up) :=
    ⟨fun h => n3 (congrArg Prod.fst h), _, in1, .inl rfl, .inr (.inl rfl)⟩
  have j2 : Joined (Ring.tris ⟨.pile t b, .pile t' b'⟩) (t.up, b.down) (b.down, t.down) :=
    ⟨fun h => n1 (congrArg Prod.fst h), _, in1, .inl rfl,
      .inr (.inr (by simp [Pat.place, c]))⟩
  have j3 : Joined (Ring.tris ⟨.pile t b, .pile t' b'⟩) (t.up, b.down) (t'.down, t.up) :=
    ⟨fun h => n6 (congrArg Prod.fst h), _, in2, .inl (by simp [Pat.place, Pat.up, Pat.down, u, w]),
      .inr (.inl (by simp [Pat.place, u]))⟩
  have see : ∀ {e f}, Joined (Ring.tris ⟨.pile t b, .pile t' b'⟩) e f →
      Ring.Shows ⟨.pile t b, .pile t' b'⟩ e ∧ Ring.Shows ⟨.pile t b, .pile t' b'⟩ f :=
    fun ⟨_, T, m, o, o'⟩ => ⟨.inr ⟨T, m, o⟩, .inr ⟨T, m, o'⟩⟩
  have tell : ∀ {e f}, Ring.Shows ⟨.pile t b, .pile t' b'⟩ e →
      Ring.Shows ⟨.pile t b, .pile t' b'⟩ f → e ≠ f → g e ≠ g f :=
    fun h h' ne e => ne (D.apart _ _ h h' e)
  obtain ⟨_, T, m, o1, o2⟩ := (D.moves _ _).2 ⟨_, _, j1, rfl, rfl⟩
  obtain ⟨_, T', m', o3, o4⟩ := (D.moves _ _).2 ⟨_, _, j2, rfl, rfl⟩
  obtain ⟨_, T'', m'', o5, o6⟩ := (D.moves _ _).2 ⟨_, _, j3, rfl, rfl⟩
  rw [e1] at free
  rw [← free T T' m m' o1 o3] at o4
  rw [← free T T'' m m'' o1 o5] at o6
  have s0 := (see j1).1
  have s1 := (see j1).2
  have s2 := (see j2).2
  have s3 := (see j3).2
  have := three_corners o1 o2 o4 o6 (tell s0 s1 j1.1) (tell s0 s2 j2.1) (tell s0 s3 j3.1)
    (tell s1 s2 fun h => n9 (congrArg Prod.fst h).symm)
    (tell s1 s3 fun h => cc (congrArg Prod.fst h))
  exact tell s2 s3 (fun h => n12 (congrArg Prod.fst h)) this

/-- **Every tree of triangles is drawn by a ring.** -/
theorem grown_ring {P : Type} {a : P} {l : List (Tri P)} (h : Grown a l) :
    ∃ r g, Draws r g a l := by
  induction h with
  | start =>
    refine ⟨⟨.sheet 0 1, .sheet 0 1⟩, fun _ => a, ⟨trivial, trivial, rfl, rfl, by decide⟩, rfl, ?_,
      ?_, ?_⟩
    · rintro e f (h | ⟨_, m, _⟩) (h' | ⟨_, m', _⟩) _
      · rw [h, h']
      · exact absurd m' (List.not_mem_nil _)
      · exact absurd m (List.not_mem_nil _)
      · exact absurd m (List.not_mem_nil _)
    · intro z
      constructor
      · rintro (h | ⟨_, m, _⟩)
        · exact ⟨_, .inl rfl, h.symm⟩
        · exact absurd m (List.not_mem_nil _)
      · rintro ⟨_, _, h⟩
        exact .inl h.symm
    · intro z w
      constructor
      · rintro ⟨_, _, m, _⟩
        exact absurd m (List.not_mem_nil _)
      · rintro ⟨_, _, ⟨_, _, m, _⟩, _⟩
        exact absurd m (List.not_mem_nil _)
  | @grow l e x y _ at' free nx ny ne ih =>
    obtain ⟨r, g, D⟩ := ih
    obtain ⟨e0, h0, rfl⟩ := (D.shows e).1 at'
    obtain ⟨s, hs, rfl⟩ := (shows_iff D.painted e0).1 h0
    -- turn the ring such that a single sheet lies at the second place
    have one : ∃ p u d, Draws ⟨p, .sheet u d⟩ g a l ∧ Ring.seen ⟨p, .sheet u d⟩ = s.seen := by
      have D := D.kept hs
      obtain ⟨p, q⟩ := s
      cases q with
      | sheet u d => exact ⟨p, u, d, D, rfl⟩
      | pile t' b' =>
        cases p with
        | sheet u d =>
          refine ⟨.pile t' b', u, d, D.kept (.step .stay (.around _ _)), ?_⟩
          simp only [Ring.seen]
          rw [show Pat.up (.pile t' b') = _ from D.painted.up,
            show Pat.down (.pile t' b') = _ from D.painted.down]
        | pile t b => exact (not_free D free).elim
    clear D hs h0
    obtain ⟨p, u, d, D, seen⟩ := one
    rw [← seen] at free at'
    rw [← seen]
    clear seen
    obtain ⟨c, good, faces, tris, newX, newY, neXY⟩ := slit_ring D.painted
    have see : (Ring.slit p c).seen = Ring.seen ⟨p, .sheet u d⟩ := rfl
    have hE : Ring.seen ⟨p, .sheet u d⟩ = (p.up, p.down) := rfl
    generalize (c, p.up) = X at tris newX neXY
    generalize (p.down, c) = Y at tris newY neXY
    rw [← hE] at tris
    have shown : ∀ f, (Ring.slit p c).Shows f ↔ Ring.Shows ⟨p, .sheet u d⟩ f ∨ f = X ∨ f = Y := by
      intro f
      constructor
      · intro h
        have h : Place (Ring.seen ⟨p, .sheet u d⟩) ((Ring.seen ⟨p, .sheet u d⟩, X, Y) ::
          p.tris true) f := by rw [← tris, ← see]; exact h
        rcases place_cons h with h | h | h | h
        · exact .inl h
        · exact .inl (.inl h)
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · intro h
        show Place _ _ f
        rw [tris, see]
        rcases h with h | h | h
        · exact place_more (l' := [_]) h
        · exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inl h)⟩
        · exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inr h)⟩
    let g' : Nat × Nat → P := fun f => if f = X then x else if f = Y then y else g f
    have gX : g' X = x := by simp [g']
    have gY : g' Y = y := by simp [g', Ne.symm neXY]
    have gO : ∀ f, Ring.Shows ⟨p, .sheet u d⟩ f → g' f = g f := by
      intro f h
      have a : f ≠ X := fun e => newX (e ▸ h)
      have b : f ≠ Y := fun e => newY (e ▸ h)
      simp [g', a, b]
    have gR : (g (Ring.seen ⟨p, .sheet u d⟩), x, y) =
        Tri.map g' (Ring.seen ⟨p, .sheet u d⟩, X, Y) := by
      simp only [Tri.map, gX, gY, gO _ (.inl rfl)]
    have old : ∀ f, Ring.Shows ⟨p, .sheet u d⟩ f → Place a l (g f) := fun f h =>
      (D.shows _).2 ⟨f, h, rfl⟩
    have apart : ∀ f f', (Ring.slit p c).Shows f → (Ring.slit p c).Shows f' → g' f = g' f' →
        f = f' := by
      intro f f' h h' e
      rcases (shown f).1 h with h | h | h <;> rcases (shown f').1 h' with h' | h' | h'
      · rw [gO _ h, gO _ h'] at e; exact D.apart _ _ h h' e
      · rw [gO _ h, h', gX] at e; exact absurd (e ▸ old _ h) nx
      · rw [gO _ h, h', gY] at e; exact absurd (e ▸ old _ h) ny
      · rw [gO _ h', h, gX] at e; exact absurd (e ▸ old _ h') nx
      · rw [h, h']
      · rw [h, h', gX, gY] at e; exact absurd e ne
      · rw [gO _ h', h, gY] at e; exact absurd (e ▸ old _ h') ny
      · rw [h, h', gX, gY] at e; exact absurd e.symm ne
      · rw [h, h']
    refine ⟨Ring.slit p c, g', good, ?_, apart, ?_, ?_⟩
    · have := D.faces
      simp only [Ring.faces, Pat.sheets] at this
      rw [faces, List.length_cons]; omega
    · intro z
      constructor
      · intro h
        rcases place_cons h with h | h
        · obtain ⟨f, k, rfl⟩ := (D.shows z).1 h
          exact ⟨f, (shown f).2 (.inl k), gO _ k⟩
        · rw [gR] at h
          obtain ⟨f, o, h⟩ := on_map.1 h
          refine ⟨f, (shown f).2 ?_, h⟩
          rcases o with o | o | o
          · exact .inl (.inl o)
          · exact .inr (.inl o)
          · exact .inr (.inr o)
      · rintro ⟨f, h, rfl⟩
        rcases (shown f).1 h with h | h | h
        · rw [gO _ h]; exact place_more (l' := [_]) (old _ h)
        · rw [h, gX]; exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inl rfl)⟩
        · rw [h, gY]; exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inr rfl)⟩
    · intro z w
      rw [tris]
      constructor
      · rintro ⟨n, T, m, o, o'⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m, gR] at o o'
          obtain ⟨f, k, rfl⟩ := on_map.1 o
          obtain ⟨f', k', rfl⟩ := on_map.1 o'
          exact ⟨f, f', ⟨fun h => n (by rw [h]), _, List.mem_cons_self _ _, k, k'⟩, rfl, rfl⟩
        · obtain ⟨f, f', ⟨n', T', i, k, k'⟩, rfl, rfl⟩ := (D.moves z w).1 ⟨n, T, m, o, o'⟩
          exact ⟨f, f', ⟨n', T', List.mem_cons_of_mem _ i, k, k'⟩, gO _ (.inr ⟨T', i, k⟩),
            gO _ (.inr ⟨T', i, k'⟩)⟩
      · rintro ⟨f, f', ⟨n, T, m, o, o'⟩, rfl, rfl⟩
        rcases List.mem_cons.1 m with m | m
        · have here : ∀ {f}, On f T → (Ring.slit p c).Shows f := fun {f} o =>
            .inr ⟨T, by rw [tris, m]; exact List.mem_cons_self _ _, o⟩
          refine ⟨fun h => n (apart _ _ (here o) (here o') h), _, List.mem_cons_self _ _, ?_, ?_⟩
          · rw [gR, ← m]; exact on_map.2 ⟨f, o, rfl⟩
          · rw [gR, ← m]; exact on_map.2 ⟨f', o', rfl⟩
        · rw [gO _ (.inr ⟨T, m, o⟩), gO _ (.inr ⟨T, m, o'⟩)]
          obtain ⟨n, T, m, o, o'⟩ := (D.moves _ _).2 ⟨f, f', ⟨n, T, m, o, o'⟩, rfl, rfl⟩
          exact ⟨n, T, List.mem_cons_of_mem _ m, o, o'⟩

/-! ### The theorem -/

/-- **The ring plays the puzzle.** Each face has its own color, different pairs of faces are read
as different positions, and everything that can be done with the ring can be done in the puzzle
with the same number of moves, and the other way round. -/
structure Plays {P : Type} (r : Ring) (name : Nat × Nat → P) (Z : Puzzle P) : Prop where
  painted : r.Painted
  apart : ∀ s s', Reach r s → Reach r s' → name s.seen = name s'.seen → s.seen = s'.seen
  same : (r.mech name).Is Z

theorem route_one {P : Type} {Z : Puzzle P} {z w : P} : Z.Route z 1 w ↔ Z.move z w := by
  constructor
  · intro h
    cases h with
    | move h m => cases h; exact m
  · exact fun h => .move .stay h

/-- **Hexaflexagons are exactly the trees of triangles.** A puzzle is played by the pinch flexes of
a hexaflexagon with `t + 2` faces exactly when it is a tree of `t` triangles. -/
theorem flexagon_iff {P : Type} (Z : Puzzle P) (t : Nat) :
    (∃ r name, r.faces = t + 2 ∧ Plays r name Z) ↔ TriangleTree t Z := by
  constructor
  · rintro ⟨r, g, faces, good, apart, same⟩
    have inj : ∀ e f, r.Shows e → r.Shows f → g e = g f → e = f := by
      intro e f h h' k
      obtain ⟨s, hs, rfl⟩ := (shows_iff good e).1 h
      obtain ⟨s', hs', rfl⟩ := (shows_iff good f).1 h'
      exact apart s s' hs hs' k
    refine ⟨g r.seen, r.tris.map (Tri.map g), grown_map (ring_grown good) inj, ?_, ?_, ?_⟩
    · have := ring_tris_length r
      rw [List.length_map]; omega
    · intro z
      obtain ⟨s, h⟩ := same.shows z
      exact place_map.2 ⟨s.1.seen, (shows_iff good _).2 ⟨s.1, s.2, rfl⟩, h⟩
    · intro z w
      rw [joined_map inj]
      let Z' : Puzzle P := ⟨fun z w => ∃ e f, Joined r.tris e f ∧ g e = z ∧ g f = w, by
        rintro z ⟨e, f, ⟨n, T, m, o, o'⟩, h, h'⟩
        exact n (inj e f (.inr ⟨T, m, o⟩) (.inr ⟨T, m, o'⟩) (h.trans h'.symm))⟩
      have same' : (r.mech g).Is Z' := by
        refine ring_is good inj (fun z => ?_) fun _ _ => Iff.rfl
        obtain ⟨s, h⟩ := same.shows z
        exact ⟨s.1.seen, (shows_iff good _).2 ⟨s.1, s.2, rfl⟩, h⟩
      obtain ⟨s, rfl⟩ := same.shows z
      exact route_one.symm.trans ((same.same s 1 w).symm.trans ((same'.same s 1 w).trans route_one))
  · rintro ⟨a, l, h, len, all, moves⟩
    obtain ⟨r, g, D⟩ := grown_ring h
    refine ⟨r, g, by rw [D.faces, len], D.painted, ?_, ?_⟩
    · intro s s' h h' e
      exact D.apart _ _ ((shows_iff D.painted _).2 ⟨s, h, rfl⟩)
        ((shows_iff D.painted _).2 ⟨s', h', rfl⟩) e
    · exact ring_is D.painted D.apart (fun z => (D.shows z).1 (all z))
        fun z w => (moves z w).trans (D.moves z w)
/-! ### What follows -/

/-- **A ring adds nothing to sliding solids.** However its faces are read, also if several faces
have one color, the ring plays like a mechanism with finitely many states, and every step can be
taken back. -/
theorem adds_nothing {P : Type} {r : Ring} (good : r.Painted) (name : Nat × Nat → P) :
    (r.mech name).Small ∧ (r.mech name).Fair := by
  refine ⟨?_, fun a b h => step_back h⟩
  let F : Mech P := ⟨{e // r.Shows e}, fun e f => e = f ∨ Joined r.tris e.1 f.1, fun e => name e.1⟩
  have fin : Listed F.State := by
    let l := r.seen :: r.tris.bind fun T => [T.1, T.2.1, T.2.2]
    have full : ∀ e, r.Shows e → e ∈ l := by
      rintro e (h | ⟨T, m, o⟩)
      · rw [h]; exact List.mem_cons_self _ _
      · refine List.mem_cons_of_mem _ (List.mem_bind.2 ⟨T, m, ?_⟩)
        simpa [On] using o
    have sound : ∀ e, e ∈ l → r.Shows e := by
      intro e h
      rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · obtain ⟨T, m, o⟩ := List.mem_bind.1 h
        exact .inr ⟨T, m, by simpa [On] using o⟩
    exact ⟨l.attach.map fun x => ⟨x.1, sound _ x.2⟩, fun a =>
      List.mem_map.2 ⟨⟨a.1, full _ a.2⟩, List.mem_attach _ _, rfl⟩⟩
  have here : ∀ s : (r.mech name).State, r.Shows s.1.seen := fun s =>
    (shows_iff good _).2 ⟨s.1, s.2, rfl⟩
  refine ⟨F, ⟨fin⟩, fun s e => s.1.seen = e.1, Match.of_steps ?_ ?_ ?_, fun s => ⟨⟨_, here s⟩, rfl⟩,
    fun e => ?_⟩
  · intro s e h
    show name e.1 = name s.1.seen
    rw [h]
  · intro s e s' h m
    have K := kept good s.2
    have go : F.step e ⟨_, here s'⟩ := by
      rcases step_joined (show Step s.1 s'.1 from m) K.painted with w | w
      · exact .inl (Subtype.ext (h.symm.trans w.symm))
      · exact .inr (h ▸ (K.joined _ _).1 w)
    have e1 : F.look e = (r.mech name).look s := by show name e.1 = name s.1.seen; rw [h]
    have e2 : F.look ⟨_, here s'⟩ = (r.mech name).look s' := rfl
    obtain ⟨k, p, w⟩ := Mech.Play.one go
    rw [e1, e2] at w
    exact ⟨k, _, p, rfl, fun h => w.elim (·.1) fun w => absurd h w.2,
      fun h => w.elim (fun w => absurd w.2 h) (·.1)⟩
  · intro s e f h m
    have K := kept good s.2
    have e1 : F.look e = (r.mech name).look s := by show name e.1 = name s.1.seen; rw [h]
    rcases m with m | m
    · subst m
      exact ⟨0, s, .stay, h, fun _ => rfl, fun h => absurd rfl h⟩
    · obtain ⟨u, flex, hu⟩ := joined_flex K.painted ((K.joined _ _).2 (h ▸ m))
      rcases flex with w | ⟨v, w, e3, w'⟩
      · let u' : (r.mech name).State := ⟨u, .step s.2 w⟩
        have e2 : F.look f = (r.mech name).look u' := by show name f.1 = name u.seen; rw [hu]
        obtain ⟨k, p, c⟩ := Mech.Play.one (M := r.mech name) (a := s) (b := u') w
        rw [e1, e2]
        exact ⟨k, u', p, hu, fun h => c.elim (·.1) fun c => absurd h c.2,
          fun h => c.elim (fun c => absurd c.2 h) (·.1)⟩
      · let v' : (r.mech name).State := ⟨v, .step s.2 w⟩
        let u' : (r.mech name).State := ⟨u, .step v'.2 w'⟩
        have e2 : F.look f = (r.mech name).look u' := by show name f.1 = name u.seen; rw [hu]
        have e4 : (r.mech name).look v' = (r.mech name).look s := by
          show name v.seen = name s.1.seen; rw [e3]
        have start : (r.mech name).Play s 0 v' := .still .stay w e4
        obtain ⟨k, p, c⟩ := Mech.Play.one (M := r.mech name) (a := v') (b := u') w'
        rw [e1, e2, ← e4]
        have p := start.trans p
        rw [Nat.zero_add] at p
        exact ⟨k, u', p, hu, fun h => c.elim (·.1) fun c => absurd h c.2,
          fun h => c.elim (fun c => absurd c.2 h) (·.1)⟩
  · obtain ⟨s, h, w⟩ := (shows_iff good e.1).1 e.2
    exact ⟨⟨s, h⟩, w⟩

/-- Two different triangles of a tree share at most one corner. -/
theorem one_triangle {P : Type} {a : P} {l : List (Tri P)} (h : Grown a l) : ∀ {T T' e f},
    T ∈ l → T' ∈ l → e ≠ f → On e T → On f T → On e T' → On f T' → T = T' := by
  induction h with
  | start => exact fun m => absurd m (List.not_mem_nil _)
  | @grow l e0 x y _ _ _ nx ny _ ih =>
    intro T T' e f m m' n o1 o2 o3 o4
    have new : ∀ {T e f}, T ∈ l → e ≠ f → On e T → On f T → On e (e0, x, y) →
        On f (e0, x, y) → False := by
      intro T e f m n o1 o2 o3 o4
      have hx : ∀ z, On z T → z ≠ x := fun z o h => nx (h ▸ .inr ⟨T, m, o⟩)
      have hy : ∀ z, On z T → z ≠ y := fun z o h => ny (h ▸ .inr ⟨T, m, o⟩)
      rcases o3 with o3 | o3 | o3
      · rcases o4 with o4 | o4 | o4
        · exact n (o3.trans o4.symm)
        · exact hx _ o2 o4
        · exact hy _ o2 o4
      · exact hx _ o1 o3
      · exact hy _ o1 o3
    rcases List.mem_cons.1 m with r | m <;> rcases List.mem_cons.1 m' with r' | m'
    · rw [r, r']
    · exact (new m' n o3 o4 (r ▸ o1) (r ▸ o2)).elim
    · exact (new m n o1 o2 (r' ▸ o3) (r' ▸ o4)).elim
    · exact ih m m' n o1 o2 o3 o4

/-- **The exact size.** A tree of `t` triangles has `2 t + 1` positions and `3 t` moves, where a
move and its reverse are counted once. So a hexaflexagon with `n` faces shows `2 n - 3` pairs of
faces and has `3 n - 6` flexes. -/
theorem exact_size {P : Type} {t : Nat} {Z : Puzzle P} (h : TriangleTree t Z) :
    (∃ L : List P, L.Nodup ∧ L.length = 2 * t + 1 ∧ ∀ p, p ∈ L) ∧
    ∃ M : List (P × P), M.length = 3 * t ∧ M.Nodup ∧ (∀ p q, (p, q) ∈ M → (q, p) ∉ M) ∧
      ∀ p q, Z.move p q ↔ (p, q) ∈ M ∨ (q, p) ∈ M := by
  obtain ⟨a, l, h, len, all, moves⟩ := h
  have places : ∃ L : List P, L.Nodup ∧ L.length = 2 * l.length + 1 ∧
      ∀ p, p ∈ L ↔ Place a l p := by
    clear all moves len
    induction h with
    | start => exact ⟨[a], by simp, rfl, fun p => by simp [Place]⟩
    | @grow l e x y _ at' _ nx ny ne ih =>
      obtain ⟨L, d, n, h⟩ := ih
      refine ⟨x :: y :: L, ?_, by simp only [List.length_cons]; omega, fun p => ?_⟩
      · rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨ne, fun m => nx ((h x).1 m)⟩, fun m => ny ((h y).1 m), d⟩
      · rw [List.mem_cons, List.mem_cons, h]
        constructor
        · rintro (h | h | h)
          · exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inl h)⟩
          · exact .inr ⟨_, List.mem_cons_self _ _, .inr (.inr h)⟩
          · exact place_more (l' := [_]) h
        · intro h
          rcases place_cons h with h | h | h | h
          · exact .inr (.inr h)
          · exact .inr (.inr (by rw [h]; exact at'))
          · exact .inl h
          · exact .inr (.inl h)
  have pairs : ∃ M : List (P × P), M.length = 3 * l.length ∧ M.Nodup ∧
      (∀ p q, (p, q) ∈ M → (q, p) ∉ M) ∧
      (∀ p q, (p, q) ∈ M → Place a l p ∧ Place a l q) ∧
      ∀ p q, Joined l p q ↔ (p, q) ∈ M ∨ (q, p) ∈ M := by
    clear all moves len places
    induction h with
    | start =>
      exact ⟨[], rfl, .nil, by simp, by simp, fun p q => by simp [Joined]⟩
    | @grow l e x y _ at' _ nx ny ne ih =>
      obtain ⟨M, n, d, one, inside, h⟩ := ih
      have ex : e ≠ x := fun h => nx (h ▸ at')
      have ey : e ≠ y := fun h => ny (h ▸ at')
      have out : ∀ {p q}, (p, q) ∈ M → p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y := by
        intro p q m
        obtain ⟨h, h'⟩ := inside p q m
        exact ⟨fun e => nx (e ▸ h), fun e => ny (e ▸ h), fun e => nx (e ▸ h'),
          fun e => ny (e ▸ h')⟩
      refine ⟨(e, x) :: (x, y) :: (y, e) :: M, by simp only [List.length_cons]; omega, ?_, ?_, ?_,
        ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, not_or]
        exact ⟨⟨fun h => ex h.1, fun h => ey h.1, fun m => (out m).2.2.1 rfl⟩,
          ⟨fun h => ne h.1, fun m => (out m).1 rfl⟩, fun m => (out m).2.1 rfl, d⟩
      · intro p q m m'
        simp only [List.mem_cons, Prod.mk.injEq] at m m'
        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m
        · rcases m' with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | m'
          · exact ex h.symm
          · exact ey h
          · exact ne h
          · exact (out m').1 rfl
        · rcases m' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | m'
          · exact ey h.symm
          · exact ne h.symm
          · exact ex h.symm
          · exact (out m').2.1 rfl
        · rcases m' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | m'
          · exact ne h.symm
          · exact ex h
          · exact ey h
          · exact (out m').2.2.2 rfl
        · rcases m' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | m'
          · exact (out m).1 h
          · exact (out m).2.2.1 h
          · exact (out m).2.2.2 h
          · exact one p q m m'
      · intro p q m
        have old : ∀ {z}, Place a l z → Place a ((e, x, y) :: l) z :=
          fun h => place_more (l' := [_]) h
        have px : Place a ((e, x, y) :: l) x := .inr ⟨_, List.mem_cons_self _ _, .inr (.inl rfl)⟩
        have py : Place a ((e, x, y) :: l) y := .inr ⟨_, List.mem_cons_self _ _, .inr (.inr rfl)⟩
        simp only [List.mem_cons, Prod.mk.injEq] at m
        rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | m
        · exact ⟨old at', px⟩
        · exact ⟨px, py⟩
        · exact ⟨py, old at'⟩
        · exact ⟨old (inside p q m).1, old (inside p q m).2⟩
      · intro p q
        have split : Joined ((e, x, y) :: l) p q ↔
            (p ≠ q ∧ On p (e, x, y) ∧ On q (e, x, y)) ∨ Joined l p q := by
          constructor
          · rintro ⟨n, T, m, o, o'⟩
            rcases List.mem_cons.1 m with rfl | m
            · exact .inl ⟨n, o, o'⟩
            · exact .inr ⟨n, T, m, o, o'⟩
          · rintro (⟨n, o, o'⟩ | ⟨n, T, m, o, o'⟩)
            · exact ⟨n, _, List.mem_cons_self _ _, o, o'⟩
            · exact ⟨n, T, List.mem_cons_of_mem _ m, o, o'⟩
        rw [split, h]
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨n, o, o'⟩ | h | h)
          · rcases o with rfl | rfl | rfl <;> rcases o' with rfl | rfl | rfl <;> simp_all
          · simp [h]
          · simp [h]
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h))
          · exact .inl ⟨ex, .inl rfl, .inr (.inl rfl)⟩
          · exact .inl ⟨ne, .inr (.inl rfl), .inr (.inr rfl)⟩
          · exact .inl ⟨ey.symm, .inr (.inr rfl), .inl rfl⟩
          · exact .inr (.inl h)
          · exact .inl ⟨ex.symm, .inr (.inl rfl), .inl rfl⟩
          · exact .inl ⟨ne.symm, .inr (.inr rfl), .inr (.inl rfl)⟩
          · exact .inl ⟨ey, .inl rfl, .inr (.inr rfl)⟩
          · exact .inr (.inr h)
  constructor
  · obtain ⟨L, d, n, h⟩ := places
    exact ⟨L, d, by rw [n, len], fun p => (h p).2 (all p)⟩
  · obtain ⟨M, n, d, one, _, h⟩ := pairs
    exact ⟨M, by rw [n, len], d, one, fun p q => (moves p q).trans (h p q)⟩

/-- A loop of `k` different positions. The walk `c` goes around it again and again. -/
structure Loop {P : Type} (Z : Puzzle P) (k : Nat) (c : Nat → P) : Prop where
  again : ∀ i, c (i + k) = c i
  different : ∀ i d, 0 < d → d < k → c (i + d) ≠ c i
  next : ∀ i, Z.move (c i) (c (i + 1))

theorem third {P : Type} {e x y p q r : P} (hp : p = x ∨ p = y) (hq : q = x ∨ q = y)
    (hr : r = e ∨ r = x ∨ r = y) (qp : q ≠ p) (rp : r ≠ p) (rq : r ≠ q) : r = e := by
  rcases hr with h | h | h
  · exact h
  · rcases hp with hp | hp
    · exact absurd (h.trans hp.symm) rp
    · rcases hq with hq | hq
      · exact absurd (h.trans hq.symm) rq
      · exact absurd (hq.trans hp.symm) qp
  · rcases hp with hp | hp
    · rcases hq with hq | hq
      · exact absurd (hq.trans hp.symm) qp
      · exact absurd (h.trans hq.symm) rq
    · exact absurd (h.trans hp.symm) rp

theorem loop_three {P : Type} {a : P} {l : List (Tri P)} (h : Grown a l) {k : Nat} {c : Nat → P}
    (big : 2 < k) (again : ∀ i, c (i + k) = c i)
    (different : ∀ i d, 0 < d → d < k → c (i + d) ≠ c i) :
    (∀ i, Joined l (c i) (c (i + 1))) → k = 3 := by
  induction h with
  | start =>
    intro next
    obtain ⟨_, _, m, _⟩ := next 0
    exact absurd m (List.not_mem_nil _)
  | @grow l e x y _ _ _ nx ny _ ih =>
    intro next
    -- the neighbors of a new corner are the other two corners
    have near : ∀ {p q}, p = x ∨ p = y → Joined ((e, x, y) :: l) p q ∨
        Joined ((e, x, y) :: l) q p → q = e ∨ q = x ∨ q = y := by
      intro p q hp h
      have h : ∃ T, T ∈ (e, x, y) :: l ∧ On p T ∧ On q T := by
        rcases h with ⟨_, T, m, o, o'⟩ | ⟨_, T, m, o, o'⟩
        · exact ⟨T, m, o, o'⟩
        · exact ⟨T, m, o', o⟩
      obtain ⟨T, m, o, o'⟩ := h
      rcases List.mem_cons.1 m with r | i
      · rw [r] at o'; exact o'
      · rcases hp with hp | hp
        · exact absurd (.inr ⟨T, i, hp ▸ o⟩) nx
        · exact absurd (.inr ⟨T, i, hp ▸ o⟩) ny
    by_cases new : ∃ i, c i = x ∨ c i = y
    · obtain ⟨i, w⟩ := new
      -- the two places before `i`, one round later, and the two places after it
      have b1 := next (i + (k - 1))
      have b2 := next (i + (k - 2))
      rw [show i + (k - 1) + 1 = i + k by omega, again] at b1
      rw [show i + (k - 2) + 1 = i + (k - 1) by omega] at b2
      have h1 := near w (.inl (next i))
      have h2 := near w (.inr b1)
      have d1 := different i 1 (by omega) (by omega)
      have d2 := different i (k - 1) (by omega) (by omega)
      have d3 := different i 2 (by omega) (by omega)
      have d4 := different i (k - 2) (by omega) (by omega)
      have d5 : c (i + (k - 1)) ≠ c (i + 1) := by
        have := different (i + 1) (k - 2) (by omega) (by omega)
        rwa [show i + 1 + (k - 2) = i + (k - 1) by omega] at this
      by_cases three : k = 3
      · exact three
      · exfalso
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact d5 (h2.trans h1.symm)
          · have h3 := near h2 (.inr b2)
            have d6 : c (i + (k - 1)) ≠ c (i + (k - 2)) := by
              have := different (i + (k - 2)) 1 (by omega) (by omega)
              rwa [show i + (k - 2) + 1 = i + (k - 1) by omega] at this
            have h4 := third w h2 h3 d2 d4 d6.symm
            have := different (i + 1) (k - 3) (by omega) (by omega)
            rw [show i + 1 + (k - 3) = i + (k - 2) by omega] at this
            exact this (h4.trans h1.symm)
        · have h3 := near h1 (.inl (next (i + 1)))
          have d6 := different (i + 1) 1 (by omega) (by omega)
          have h4 := third w h1 h3 d1 d3 d6
          have h5 := third w h1 h2 d1 d2 d5
          have := different (i + 2) (k - 3) (by omega) (by omega)
          rw [show i + 2 + (k - 3) = i + (k - 1) by omega] at this
          exact this (h5.trans h4.symm)
    · refine ih fun i => ?_
      obtain ⟨n, T, m, o, o'⟩ := next i
      rcases List.mem_cons.1 m with r | m
      · rw [r] at o o'
        rcases o with o | o
        · rcases o' with o' | o'
          · exact absurd (o.trans o'.symm) n
          · exact absurd ⟨_, o'⟩ new
        · exact absurd ⟨_, o⟩ new
      · exact ⟨n, T, m, o, o'⟩

/-- **No loop but a triangle.** A puzzle with a loop of four or more different positions is not
played by any hexaflexagon. -/
theorem no_long_loop {P : Type} {t : Nat} {Z : Puzzle P} (h : TriangleTree t Z) {k : Nat}
    {c : Nat → P} (big : 2 < k) (loop : Loop Z k c) : k = 3 := by
  obtain ⟨_, l, h, _, _, moves⟩ := h
  exact loop_three h big loop.again loop.different fun i => (moves _ _).1 (loop.next i)

/-- **The tour of all faces** (Tuckerman traverse). Some round trip with `3 t` moves shows
every position. -/
theorem tour {P : Type} {t : Nat} {Z : Puzzle P} (h : TriangleTree t Z) :
    ∃ c : Nat → P, c (3 * t) = c 0 ∧ (∀ i, i < 3 * t → Z.move (c i) (c (i + 1))) ∧
      ∀ p, ∃ i, i ≤ 3 * t ∧ c i = p := by
  obtain ⟨a, l, h, len, all, moves⟩ := h
  have walk : ∃ c : Nat → P, c (3 * l.length) = c 0 ∧
      (∀ i, i < 3 * l.length → Joined l (c i) (c (i + 1))) ∧
      ∀ p, Place a l p → ∃ i, i ≤ 3 * l.length ∧ c i = p := by
    clear all moves len
    induction h with
    | start =>
      refine ⟨fun _ => a, rfl, fun i h => absurd h (by simp), ?_⟩
      rintro p (h | ⟨_, m, _⟩)
      · exact ⟨0, Nat.le_refl _, h.symm⟩
      · exact absurd m (List.not_mem_nil _)
    | @grow l e x y _ at' _ nx ny ne ih =>
      obtain ⟨c, close, next, all⟩ := ih
      obtain ⟨m, hm, rfl⟩ := all e at'
      have ex : c m ≠ x := fun h => nx (h ▸ at')
      have ey : c m ≠ y := fun h => ny (h ▸ at')
      have mem := List.mem_cons_self (c m, x, y) l
      rw [show 3 * ((c m, x, y) :: l).length = 3 * l.length + 3 by
        simp only [List.length_cons]; omega]
      refine ⟨fun i => if i ≤ m then c i else if i = m + 1 then x else if i = m + 2 then y else
        c (i - 3), ?_, fun i hi => ?_, fun p hp => ?_⟩
      · have h1 : ¬ 3 * l.length + 3 ≤ m := by omega
        have h2 : ¬ 3 * l.length + 3 = m + 1 := by omega
        have h3 : ¬ 3 * l.length + 3 = m + 2 := by omega
        simp only [h1, h2, h3, if_false, Nat.zero_le, if_true, Nat.add_sub_cancel, close]
      · by_cases h1 : i + 1 ≤ m
        · have h2 : i ≤ m := by omega
          simp only [h1, h2, if_true]
          obtain ⟨n, T, k, o⟩ := next i (by omega)
          exact ⟨n, T, List.mem_cons_of_mem _ k, o⟩
        · by_cases h2 : i = m
          · subst h2
            simp only [Nat.le_refl, if_true, h1, if_false]
            exact ⟨ex, _, mem, .inl rfl, .inr (.inl rfl)⟩
          · have h3 : ¬ i ≤ m := by omega
            by_cases h4 : i = m + 1
            · subst h4
              simp only [h1, h3, if_true, if_false, show ¬ m + 1 + 1 = m + 1 by omega]
              exact ⟨ne, _, mem, .inr (.inl rfl), .inr (.inr rfl)⟩
            · by_cases h5 : i = m + 2
              · subst h5
                simp only [h1, h3, h4, if_true, if_false, show ¬ m + 2 + 1 = m + 1 by omega,
                  show ¬ m + 2 + 1 = m + 2 by omega, show m + 2 + 1 - 3 = m by omega]
                exact ⟨ey.symm, _, mem, .inr (.inr rfl), .inl rfl⟩
              · simp only [h1, h3, h4, h5, if_false, show ¬ i + 1 = m + 1 by omega,
                  show ¬ i + 1 = m + 2 by omega]
                obtain ⟨n, T, k, o⟩ := next (i - 3) (by omega)
                rw [show i - 3 + 1 = i + 1 - 3 by omega] at n o
                exact ⟨n, T, List.mem_cons_of_mem _ k, o⟩
      · have old : Place a l p → ∃ i, i ≤ 3 * l.length + 3 ∧ (if i ≤ m then c i else
            if i = m + 1 then x else if i = m + 2 then y else c (i - 3)) = p := by
          intro hp
          obtain ⟨i, hi, e⟩ := all p hp
          by_cases h : i ≤ m
          · exact ⟨i, by omega, by simp only [h, if_true, e]⟩
          · refine ⟨i + 3, by omega, ?_⟩
            simp only [show ¬ i + 3 ≤ m by omega, show ¬ i + 3 = m + 1 by omega,
              show ¬ i + 3 = m + 2 by omega, if_false, Nat.add_sub_cancel, e]
        rcases place_cons hp with h | h | h | h
        · exact old h
        · exact old (h ▸ at')
        · exact ⟨m + 1, by omega, by simp [show ¬ m + 1 ≤ m by omega]; exact h.symm⟩
        · exact ⟨m + 2, by omega, by simp [show ¬ m + 2 ≤ m by omega]; exact h.symm⟩
  obtain ⟨c, close, next, full⟩ := walk
  rw [len] at close next full
  exact ⟨c, close, fun i h => (moves _ _).2 (next i h), fun p => full p (all p)⟩

end Flexagon

#print axioms Flexagon.flexagon_iff
#print axioms Flexagon.exact_size
#print axioms Flexagon.no_long_loop
#print axioms Flexagon.tour
#print axioms Flexagon.adds_nothing
#print axioms Flexagon.strip_kept
