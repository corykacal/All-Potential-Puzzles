/-!
Prepend `UniversalPuzzle.lean`.

The hidden pieces of the machine need not add any loops. The machine can have exactly the loops of
the puzzle.

`UniversalPuzzle.lean` builds a machine of two-position pieces that plays any puzzle whose moves can
be undone. It leaves one question open. A player who moves hidden pieces for a while and comes back
to the same state may have gone around something without noticing. Then no small changes lead from
this play to waiting. This file says exactly when that happens, and how to build the machine so that
it never happens.

Two plays with the same start and the same end count as one play when small changes lead from one to
the other. There are two small changes. A step that is undone at once may be inserted or deleted.
And two steps of different pieces may be done in the other order if all four states are legal.

What a puzzle player can take away. In the machines built here two plays are the same in this sense
exactly when they show the same solution, after all moves that are undone at once are deleted. So a
play that shows nothing can always be shrunk to waiting. Every way of going around something in the
machine is a way of going around something in the puzzle. And every solution can be played, move by
move, from every hidden state.

What is proved:

* `same_trace` and `every_chain`. These hold for every circuit. Draw a graph. Its points are the
  pictures, and it has one edge for every ordered pair of different pictures that the circuit
  accepts. Two plays with the same ends can be changed into each other if and only if they cross the
  same edges in the same directions, up to crossings that are undone at once. Every walk in this
  graph is crossed by some play between any two legal states that show its ends. So the loops of the
  machine are exactly the loops of this graph.
* `quiet_walks`. For every circuit, a play that never changes the uncovered picture can be shrunk to
  waiting.
* `both_orders`, `right_idles` and `right_not_exact`. The circuit in `machine_plays` accepts both
  orders of every move, and both orders of any two pictures of one position. This gives two edges
  where one is enough, and a loop around them that the puzzle does not have. If some position has
  two pictures, there is even a closed play that never changes the reading and cannot be shrunk. So
  that machine has too many loops as soon as the puzzle has a move.
* `exact_of_once`. Suppose that every picture shows its own position, and that the circuit accepts
  every move in exactly one of the two orders and no other pair of different pictures. Then the
  machine is exact. This word is defined in `Exact` and means four things. Every position can be
  shown. Every play shows a solution. Every solution is shown, move by move, by a play between any
  two legal states with the right readings. And two plays with the same ends can be changed into
  each other if and only if they show the same solution up to moves that are undone at once.
* `Exact.plays`, `Exact.idle`, `Exact.shorten`. An exact machine plays the puzzle in the sense of
  `Plays`. In an exact machine every closed play that shows no move can be shrunk to waiting, and
  every play can be changed into one that undoes no move at once.
* `once_exists`. Every puzzle on pictures whose moves can be undone has a circuit as in
  `exact_of_once`.
* `small_exact_pictures`. The circuit stays small. Take pictures of n bits and a circuit of g gates
  that recognises the moves. Five more gates for every bit tell which of two pictures comes first in
  the dictionary. This gives an exact machine with 19 n + 3 g + 19 pieces and 45 n + 7 g + 38 rules
  on at most three pieces each.
* `small_exact`. Often only some pictures show a position, as for the Rubik's Cube. Then the circuit
  of g gates gives three answers: whether the first picture shows a position, whether the second
  does, and whether the two positions are joined by a move. In this case 28 n + 3 g + 37 pieces and
  66 n + 7 g + 80 rules are enough.
* `one_box_exact`. Take N positions. One box with a switch for every ordered pair of positions,
  12 N² + 88 N + 46 further pieces and 28 N² + 206 N + 101 rules is an exact machine for every
  puzzle on these positions whose moves can be undone. Each switch says whether the puzzle has this
  move.
* `exact_iff_undoable`. A finite puzzle has an exact machine if and only if each of its moves can be
  undone.

How the proof works. Fix the side of the pointer and the uncovered picture, and call the legal
states of this kind a room. In a room all pieces can be put to rest in one fixed order: first the
twin of the pointer, then `free`, then `alike`, then the gates and the covered picture. Now take two
states of a room that differ in one piece and walk straight to rest from both. The two walks run
side by side, and each pair of parallel steps belongs to a legal square. So every step can be
absorbed by the straight walks (`straight_step`, `calm_step`). The pointer can swing only while
`free` is off. Next to a swing only the twin of the pointer and `alike` can move, so all swings
between the same two pictures lie side by side as well (`bridge_step`). Hence every play is a
product of standard plays, one for each pair that it crosses (`walk_home`). In the other direction,
the two ways around a legal square always cross the same (`crossing_square`).

What is not covered. The file speaks of plays, steps and squares. It does not define the space that
is made of all legal states, steps, squares and larger cubes. An argument on paper, not checked by
Lean, goes further. The same order of pieces contracts every room inside itself, and all swings
between the same two pictures form one solid passage between two rooms. So the whole space can be
deformed to the graph of accepted pairs, and there are no holes of higher dimension either. The
file also says nothing about solid parts. Rules on three pieces still have to be built, and the
parts that do this may bring idle loops back.

Related work. P. Schnider and S. Weber, A Topological Version of Schaefer's Dichotomy Theorem, SoCG
2024, https://arxiv.org/abs/2307.03446. They prove that every closed and bounded semi-algebraic set
is, up to homotopy, the space of legal states of some rules on at most three two-position pieces
(Lemma 2.5, see also Theorem 1.13). Only the statements were read, not the proofs. That paper does
not treat readings, solutions of a puzzle, numbers of moves or the size of a machine for a given
circuit. No published version of the theorems below was found in a short search.
-/

namespace NoIdleLoops

open UniversalPuzzle

variable {I M N P S V : Type} {g : Nat}

/-! ### Walks of states and their deformations -/

/-- A walk from `s` to `t`. The list holds the states that are visited after `s`, one after the
other. Every state is legal and every step moves one piece. -/
inductive Walk (L : (I → Bool) → Prop) : (I → Bool) → List (I → Bool) → (I → Bool) → Prop
  | stay {s} : L s → Walk L s [] s
  | step {s a t l} : L s → OneMove s a → Walk L a l t → Walk L s (a :: l) t

/-- Two walks from `s` can be deformed into each other. There are two kinds of changes, and they
may happen anywhere in the walk. A step that is undone at once may be inserted or deleted. And
when `s`, `a`, `t`, `b` are legal states with one move between neighbours, the walk may pass from
`s` to `t` through `b` and not through `a`. -/
inductive Deform (L : (I → Bool) → Prop) :
    (I → Bool) → List (I → Bool) → List (I → Bool) → Prop
  | refl (s l) : Deform L s l l
  | symm {s l m} : Deform L s l m → Deform L s m l
  | trans {s l m n} : Deform L s l m → Deform L s m n → Deform L s l n
  | later {s a l m} : L a → OneMove s a → Deform L a l m → Deform L s (a :: l) (a :: m)
  | back {s a} (l) : L a → OneMove s a → Deform L s (a :: s :: l) l
  | square {s a b t} (l) : L a → L b → L t → OneMove s a → OneMove a t → OneMove s b →
      OneMove b t → Deform L s (a :: t :: l) (b :: t :: l)

section Walks

variable {L : (I → Bool) → Prop} {s t u a : I → Bool} {l m n : List (I → Bool)}

theorem Walk.first (h : Walk L s l t) : L s := by cases h <;> assumption

theorem Walk.last (h : Walk L s l t) : L t := by
  induction h with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Walk.append (h : Walk L s l t) (k : Walk L t m u) : Walk L s (l ++ m) u := by
  induction h with
  | stay _ => exact k
  | step p a _ ih => exact .step p a (ih k)

/-- A deformed walk is again a walk with the same ends. -/
theorem Deform.walk (h : Deform L s l m) : L s → ∀ t, Walk L s l t ↔ Walk L s m t := by
  induction h with
  | refl _ _ => exact fun _ _ => Iff.rfl
  | symm _ ih => exact fun p t => (ih p t).symm
  | trans _ _ ih1 ih2 => exact fun p t => (ih1 p t).trans (ih2 p t)
  | later la sa _ ih =>
    intro p t
    constructor
    · intro w
      cases w with
      | step _ _ w => exact .step p sa ((ih la t).1 w)
    · intro w
      cases w with
      | step _ _ w => exact .step p sa ((ih la t).2 w)
  | back l la sa =>
    intro p t
    constructor
    · intro w
      cases w with
      | step _ _ w => cases w with
        | step _ _ w => exact w
    · exact fun w => .step p sa (.step la sa.symm w)
  | square l la lb _ sa at' sb bt =>
    intro p u
    constructor
    · intro w
      cases w with
      | step _ _ w => cases w with
        | step _ _ w => exact .step p sb (.step lb bt w)
    · intro w
      cases w with
      | step _ _ w => cases w with
        | step _ _ w => exact .step p sa (.step la at' w)

theorem Deform.left (h : Walk L s l t) (k : Deform L t m n) : Deform L s (l ++ m) (l ++ n) := by
  induction h with
  | stay _ => exact k
  | step _ a q ih => exact .later q.first a (ih k)

theorem Deform.right (n : List (I → Bool)) (h : Deform L s l m) : Deform L s (l ++ n) (m ++ n) := by
  induction h with
  | refl s l => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | later p a _ ih => exact .later p a ih
  | back l p a => exact .back _ p a
  | square l p q r a b c d => exact .square _ p q r a b c d

/-- The walk from `s` along `l`, played backwards. -/
def rev : (I → Bool) → List (I → Bool) → List (I → Bool)
  | _, [] => []
  | s, a :: l => rev a l ++ [s]

theorem Walk.rev (h : Walk L s l t) : Walk L t (rev s l) s := by
  induction h with
  | stay h => exact .stay h
  | step p a q ih => exact ih.append (.step q.first a.symm (.stay p))

/-- There and back is the same as waiting. -/
theorem there_back (h : Walk L s l t) : Deform L s (l ++ rev s l) [] := by
  induction h with
  | stay _ => exact .refl _ _
  | @step s a t l _ sa q ih =>
    have h := (Deform.later q.first sa (ih.right [s])).trans (.back [] q.first sa)
    simpa only [NoIdleLoops.rev, List.cons_append, List.append_assoc, List.nil_append] using h

/-- Back and there is the same as waiting. -/
theorem back_there (h : Walk L s l t) : Deform L t (rev s l ++ l) [] := by
  induction h with
  | stay _ => exact .refl _ _
  | @step s a t l p sa q ih =>
    have h := (Deform.left q.rev (Deform.back l p sa.symm)).trans ih
    simpa only [NoIdleLoops.rev, List.cons_append, List.append_assoc, List.nil_append] using h

/-- A common end can be dropped. -/
theorem Deform.cancel (k : Walk L t n u) (h : Deform L s (l ++ n) (m ++ n))
    (hl : Walk L s l t) (hm : Walk L s m t) : Deform L s l m := by
  have h1 := Deform.left hl (there_back k)
  have h2 := Deform.left hm (there_back k)
  have h3 := h.right (NoIdleLoops.rev t n)
  rw [List.append_assoc, List.append_assoc] at h3
  rw [List.append_nil] at h1 h2
  exact (h1.symm.trans h3).trans h2

end Walks

/-! ### Lists of moves up to moves that are undone at once -/

/-- Two lists of moves are the same up to moves that are undone at once. The move `inv e` is the
move `e` backwards. -/
inductive Same (inv : M → M) : List M → List M → Prop
  | refl (l) : Same inv l l
  | symm {l m} : Same inv l m → Same inv m l
  | trans {l m n} : Same inv l m → Same inv m n → Same inv l n
  | undo (l m : List M) (e : M) : Same inv (l ++ e :: inv e :: m) (l ++ m)

section Words

variable {inv : M → M} {inv' : N → N} {l m : List M}

theorem Same.left (n : List M) (h : Same inv l m) : Same inv (n ++ l) (n ++ m) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | undo l m e =>
    have h := Same.undo (inv := inv) (n ++ l) m e
    rw [List.append_assoc, List.append_assoc] at h
    exact h

theorem Same.right (n : List M) (h : Same inv l m) : Same inv (l ++ n) (m ++ n) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | undo l m e =>
    have h := Same.undo (inv := inv) l (m ++ n) e
    rw [List.append_assoc, List.append_assoc]
    exact h

/-- A translation of moves that respects undoing respects sameness. -/
theorem Same.bind {f : M → List N} (ok : ∀ e, Same inv' (f e ++ f (inv e)) [])
    (h : Same inv l m) : Same inv' (l.bind f) (m.bind f) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | undo l m e =>
    have h := ((ok e).right (m.bind f)).left (l.bind f)
    simpa only [List.bind_append, List.bind_cons, List.append_assoc, List.nil_append] using h

open Classical in
/-- Put one more move in front. If the next move undoes it, both disappear. -/
noncomputable def push (inv : M → M) (e : M) : List M → List M
  | [] => [e]
  | f :: l => if f = inv e then l else e :: f :: l

/-- Delete moves that are undone at once as long as there are any. -/
noncomputable def reduce (inv : M → M) : List M → List M
  | [] => []
  | e :: l => push inv e (reduce inv l)

/-- No move is undone at once. -/
def Tight (inv : M → M) : List M → Prop
  | e :: f :: l => f ≠ inv e ∧ Tight inv (f :: l)
  | _ => True

theorem Tight.tail {e : M} (h : Tight inv (e :: l)) : Tight inv l := by
  cases l with
  | nil => trivial
  | cons f l => exact h.2

theorem push_undo (e : M) (l : List M) : push inv e (inv e :: l) = l := by simp [push]

theorem push_keep {e f : M} (ne : f ≠ inv e) (l : List M) :
    push inv e (f :: l) = e :: f :: l := by simp [push, ne]

theorem push_tight (e : M) (h : Tight inv l) : Tight inv (push inv e l) := by
  cases l with
  | nil => trivial
  | cons f l =>
    by_cases c : f = inv e
    · rw [c, push_undo]
      exact h.tail
    · rw [push_keep c]
      exact ⟨c, h⟩

theorem reduce_tight (l : List M) : Tight inv (reduce inv l) := by
  induction l with
  | nil => trivial
  | cons e l ih => exact push_tight e ih

theorem push_push (twice : ∀ e, inv (inv e) = e) (e : M) (h : Tight inv l) :
    push inv e (push inv (inv e) l) = l := by
  cases l with
  | nil => simp [push]
  | cons f l =>
    by_cases c : f = e
    · subst c
      have a := push_undo (inv := inv) (inv f) l
      rw [twice] at a
      rw [a]
      cases l with
      | nil => rfl
      | cons b l => exact push_keep h.1 l
    · rw [push_keep (by rw [twice]; exact c), push_undo]

theorem reduce_append (twice : ∀ e, inv (inv e) = e) (l m : List M) (e : M) :
    reduce inv (l ++ e :: inv e :: m) = reduce inv (l ++ m) := by
  induction l with
  | nil => exact push_push twice e (reduce_tight m)
  | cons f l ih => exact congrArg (push inv f) ih

theorem same_reduce (l : List M) : Same inv l (reduce inv l) := by
  induction l with
  | nil => exact .refl _
  | cons e l ih =>
    refine (ih.left [e]).trans ?_
    show Same inv (e :: reduce inv l) (push inv e (reduce inv l))
    cases reduce inv l with
    | nil => exact .refl _
    | cons f k =>
      by_cases c : f = inv e
      · rw [c, push_undo]
        exact .undo [] k e
      · rw [push_keep c]
        exact .refl _

/-- Two lists of moves are the same up to moves that are undone at once exactly when they become
equal after all such moves are deleted. -/
theorem same_iff (twice : ∀ e, inv (inv e) = e) :
    Same inv l m ↔ reduce inv l = reduce inv m := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | undo l m e => exact reduce_append twice l m e
  · intro h
    exact (same_reduce l).trans (h ▸ (same_reduce m).symm)

end Words

/-! ### Walking straight to a fixed state -/

open Classical in
/-- The state `s` with the piece `i` put in position `b`. -/
noncomputable def put (s : I → Bool) (i : I) (b : Bool) : I → Bool :=
  fun j => if j = i then b else s j

theorem put_same (s : I → Bool) (i : I) (b : Bool) : put s i b i = b := if_pos rfl

theorem put_other (s : I → Bool) {i j : I} (b : Bool) (h : j ≠ i) : put s i b j = s j := if_neg h

theorem put_move {s : I → Bool} {i : I} {b : Bool} (h : s i ≠ b) : OneMove s (put s i b) :=
  ⟨i, by rw [put_same]; exact fun e => h e.symm, fun _ hj => put_other s b hj⟩

theorem put_both {s t : I → Bool} {i : I} (b : Bool) (m : OneMove s t) (same : t i = s i) :
    OneMove (put s i b) (put t i b) := by
  obtain ⟨k, hk, rest⟩ := m
  have ki : k ≠ i := fun e => hk (e ▸ same)
  refine ⟨k, ?_, fun j jk => ?_⟩
  · rw [put_other t _ ki, put_other s _ ki]; exact hk
  · by_cases ji : j = i
    · rw [ji, put_same, put_same]
    · rw [put_other t _ ji, put_other s _ ji]; exact rest j jk

/-- The state `s` with the piece `i` moved. -/
noncomputable def flip (s : I → Bool) (i : I) : I → Bool := put s i (!s i)

theorem move_flip {s a : I → Bool} {i : I} (ne : a i ≠ s i) (rest : ∀ j, j ≠ i → a j = s j) :
    a = flip s i := by
  funext j
  unfold flip
  by_cases c : j = i
  · rw [c, put_same]
    revert ne
    cases a i <;> cases s i <;> simp
  · rw [put_other s _ c]
    exact rest j c

/-- The squares in `Deform` are what they should be. If the two ways around differ and do not
return to `s`, then they move the same two pieces in the two orders. -/
theorem square_kinds {s a b t : I → Bool} (sa : OneMove s a) (at' : OneMove a t)
    (sb : OneMove s b) (bt : OneMove b t) : a = b ∨ t = s ∨
      ∃ i j, i ≠ j ∧ a = flip s i ∧ b = flip s j ∧ t = flip (flip s i) j ∧
        t = flip (flip s j) i := by
  obtain ⟨i, hi, ri⟩ := sa
  obtain ⟨j, hj, rj⟩ := at'
  obtain ⟨k, hk, rk⟩ := sb
  obtain ⟨n, hn, rn⟩ := bt
  have ea := move_flip hi ri
  have eb := move_flip hk rk
  have et := move_flip hj rj
  have et' := move_flip hn rn
  by_cases ij : i = j
  · refine Or.inr (Or.inl ?_)
    subst ij
    funext x
    by_cases c : x = i
    · rw [c]
      revert hi hj
      cases a i <;> cases s i <;> cases t i <;> simp
    · rw [rj x c, ri x c]
  · by_cases ik : i = k
    · left
      rw [ea, eb, ik]
    · refine Or.inr (Or.inr ⟨i, j, ij, ea, ?_, ?_, ?_⟩)
      -- The state `t` differs from `s` at `i` and at `j`, so `b` differs from `s` at `j`.
      all_goals
        have ti : t i ≠ s i := by rw [rj i ij]; exact hi
        have tj : t j ≠ s j := by rw [← ri j fun e => ij e.symm]; exact hj
        have ni : i = n := Classical.byContradiction fun c => ti ((rn i c).trans (rk i ik))
        have jk : j = k := Classical.byContradiction fun c =>
          tj ((rn j fun e => ij (ni.trans e.symm)).trans (rk j c))
      · rw [eb, jk]
      · rw [← ea]; exact et
      · rw [jk, ← eb, ni]; exact et'

/-- Go through the list of pieces and put every piece in its position in `r`. -/
noncomputable def straight (r : I → Bool) : List I → (I → Bool) → List (I → Bool)
  | [], _ => []
  | i :: l, s => if s i = r i then straight r l s else put s i (r i) :: straight r l (put s i (r i))

/-- In the set `Q` the pieces of the list can be put in their positions in `r` one after the
other. Each time all pieces outside the rest of the list are already in position. -/
def Falls (Q : (I → Bool) → Prop) (r : I → Bool) : List I → Prop
  | [] => True
  | i :: l => (∀ s, Q s → (∀ j, s j ≠ r j → j ∈ i :: l) → s i ≠ r i → Q (put s i (r i))) ∧
      Falls Q r l

section Straight

variable {L Q : (I → Bool) → Prop} {r s t : I → Bool}

theorem put_rest {i : I} {l : List I} (cover : ∀ j, s j ≠ r j → j ∈ i :: l) :
    ∀ j, put s i (r i) j ≠ r j → j ∈ l := by
  intro j hj
  by_cases e : j = i
  · rw [e, put_same] at hj
    exact absurd rfl hj
  · rw [put_other s _ e] at hj
    exact (List.mem_cons.1 (cover j hj)).resolve_left e

theorem skip_rest {i : I} {l : List I} (cover : ∀ j, s j ≠ r j → j ∈ i :: l) (h : s i = r i) :
    ∀ j, s j ≠ r j → j ∈ l := by
  intro j hj
  exact (List.mem_cons.1 (cover j hj)).resolve_left fun e => hj (e ▸ h)

theorem straight_skip {i : I} (l : List I) (h : s i = r i) :
    straight r (i :: l) s = straight r l s := if_pos h

theorem straight_put {i : I} (l : List I) (h : s i ≠ r i) :
    straight r (i :: l) s = put s i (r i) :: straight r l (put s i (r i)) := if_neg h

/-- The straight walk ends at `r`. -/
theorem straight_walk (legal : ∀ s, Q s → L s) : ∀ (l : List I) {s : I → Bool}, Falls Q r l →
    Q s → (∀ j, s j ≠ r j → j ∈ l) → Walk L s (straight r l s) r
  | [], s, _, qs, cover => by
    have e : s = r := funext fun j => Classical.byContradiction fun h =>
      absurd (cover j h) (List.not_mem_nil j)
    rw [← e]
    exact .stay (legal s qs)
  | i :: l, s, falls, qs, cover => by
    by_cases h : s i = r i
    · rw [straight_skip l h]
      exact straight_walk legal l falls.2 qs (skip_rest cover h)
    · rw [straight_put l h]
      exact .step (legal s qs) (put_move h)
        (straight_walk legal l falls.2 (falls.1 s qs cover h) (put_rest cover))

/-- **One step does not matter.** When `s` and `t` differ in one piece, the straight walk from `s`
can be deformed into the step to `t` followed by the straight walk from `t`. -/
theorem straight_step (legal : ∀ s, Q s → L s) : ∀ (l : List I) {s t : I → Bool}, Falls Q r l →
    Q s → Q t → (∀ j, s j ≠ r j → j ∈ l) → (∀ j, t j ≠ r j → j ∈ l) → OneMove s t →
    Deform L s (straight r l s) (t :: straight r l t)
  | [], s, t, _, _, _, cs, ct, m => by
    obtain ⟨k, hk, _⟩ := m
    have es : s k = r k := Classical.byContradiction fun h => absurd (cs k h) (List.not_mem_nil k)
    have et : t k = r k := Classical.byContradiction fun h => absurd (ct k h) (List.not_mem_nil k)
    exact absurd (et.trans es.symm) hk
  | i :: l, s, t, falls, qs, qt, cs, ct, m => by
    have m' := m
    obtain ⟨k, hk, rest⟩ := m
    by_cases ki : k = i
    · subst ki
      by_cases h : s k = r k
      · -- The step leaves the right position, so the straight walk from `t` undoes it.
        have h' : t k ≠ r k := fun e => hk (e.trans h.symm)
        have e : put t k (r k) = s := by
          funext j
          by_cases jk : j = k
          · rw [jk, put_same]; exact h.symm
          · rw [put_other t _ jk]; exact rest j jk
        rw [straight_skip l h, straight_put l h', e]
        exact (Deform.back _ (legal t qt) m').symm
      · -- The step is the first step of the straight walk from `s`.
        have h' : t k = r k := by
          revert hk h
          cases s k <;> cases t k <;> cases r k <;> simp
        have e : put s k (r k) = t := by
          funext j
          by_cases jk : j = k
          · rw [jk, put_same]; exact h'.symm
          · rw [put_other s _ jk]; exact (rest j jk).symm
        rw [straight_skip l h', straight_put l h, e]
        exact .refl _ _
    · have same : t i = s i := rest i fun e => ki e.symm
      by_cases h : s i = r i
      · rw [straight_skip l h, straight_skip l (same.trans h)]
        exact straight_step legal l falls.2 qs qt (skip_rest cs h) (skip_rest ct (same.trans h)) m'
      · have h' : t i ≠ r i := fun e => h (same.symm.trans e)
        have qs' := falls.1 s qs cs h
        have qt' := falls.1 t qt ct h'
        have m'' := put_both (r i) m' same
        have ih := straight_step legal l falls.2 qs' qt' (put_rest cs) (put_rest ct) m''
        rw [straight_put l h, straight_put l h']
        exact (Deform.later (legal _ qs') (put_move h) ih).trans
          (.square _ (legal _ qs') (legal _ qt) (legal _ qt') (put_move h) m'' m' (put_move h'))

end Straight

/-! ### The rooms of the machine -/

section Rooms

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
variable {s t : Piece V g → Bool} {x y : V → Bool} {b : Bool}

/-- The legal states in which the pointer is at `b` and the picture `x` is uncovered. -/
def Room (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool) (b : Bool)
    (x : V → Bool) (s : Piece V g → Bool) : Prop :=
  Fits C out σ s ∧ s (.pointer false) = b ∧ shown s = x

/-- The order in which the pieces of a room are put to rest: first the twin of the pointer, then
`free`, then `alike`, then everything else that may be rewritten. -/
def order [Listed V] (g : Nat) (b : Bool) : List (Piece V g) :=
  .pointer true :: .free :: work g (!b)

/-- When `free` is on only four conditions are left. -/
theorem fits_free {f : Piece V g → Bool} (w : f .free = true)
    (u : ∀ v, f (.bit (f (.pointer false)) false v) = f (.bit (f (.pointer false)) true v))
    (p : f (.pointer false) = f (.pointer true))
    (e : f .alike = true → ∀ v, f (.bit false false v) = f (.bit true false v))
    (n : ∀ k, f (.value k) = true → f (.left k) = true → f (.right k) = true → False) :
    Fits C out σ f := by
  refine ⟨u, ?_, fun _ => p, e, n, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun h => absurd (h.symm.trans w) (by simp)

/-- When `free` is off the twin of the pointer is free to move, and so is `alike` as long as its
meaning stays right. -/
theorem fits_off (a : Fits C out σ s) (w : s .free = false) {f : Piece V g → Bool}
    (e : ∀ i, i ≠ .pointer true → i ≠ .alike → f i = s i)
    (same : f .alike = true → ∀ v, s (.bit false false v) = s (.bit true false v))
    (yes : f .alike = true ∨ join (view σ s) (fun k => s (.value k)) out = true) :
    Fits C out σ f := by
  have ep : f (.pointer false) = s (.pointer false) := e _ (by simp) (by simp)
  have eb : ∀ c t v, f (.bit c t v) = s (.bit c t v) := fun c t v => e _ (by simp) (by simp)
  have ef : f .free = s .free := e _ (by simp) (by simp)
  have eo : (fun k => f (.value k)) = fun k => s (.value k) :=
    funext fun k => e _ (by simp) (by simp)
  have el : ∀ k, f (.left k) = s (.left k) := fun k => e _ (by simp) (by simp)
  have er : ∀ k, f (.right k) = s (.right k) := fun k => e _ (by simp) (by simp)
  have ev : view σ f = view σ s := by
    unfold view
    rw [show (fun v => f (.bit false false v)) = fun v => s (.bit false false v) from
        funext fun v => eb _ _ v,
      show (fun v => f (.bit true false v)) = fun v => s (.bit true false v) from
        funext fun v => eb _ _ v]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [ep, eb, eb]; exact a.uncovered v
  · intro h b v; rw [eb, eb]; exact a.closed (ef ▸ h) b v
  · intro h; rw [ef, w] at h; exact Bool.noConfusion h
  · intro h v; rw [eb, eb]; exact same h v
  · intro k h1 h2 h3
    exact a.never k ((congrFun eo k).symm.trans h1) ((el k).symm.trans h2) ((er k).symm.trans h3)
  · intro _ k
    rw [show f (.value k) = s (.value k) from congrFun eo k, el]
    exact a.one w k
  · intro _ k
    rw [show f (.value k) = s (.value k) from congrFun eo k, er]
    exact a.two w k
  · intro _ k; rw [el, ev, eo]; exact a.first w k
  · intro _ k; rw [er, ev, eo]; exact a.second w k
  · intro _; rw [ev, eo]; exact yes

theorem fits_twin (a : Fits C out σ s) (w : s .free = false) (b : Bool) :
    Fits C out σ (put s (.pointer true) b) := by
  have e : put s (.pointer true) b .alike = s .alike := put_other s _ (by simp)
  exact fits_off a w (fun i hi _ => put_other s _ hi) (fun h => a.equal (e.symm.trans h))
    (by rw [e]; exact a.yes w)

theorem fits_alike (a : Fits C out σ s) (w : s .free = false)
    (e : ∀ v, s (.bit false false v) = s (.bit true false v)) :
    Fits C out σ (put s .alike true) :=
  fits_off a w (fun _ _ hi => put_other s _ hi) (fun _ => e) (Or.inl (put_same _ _ _))

/-- In a room the pointer and both copies of the uncovered picture are at rest. -/
theorem room_pointer (h : Room C out σ b x s) :
    s (.pointer false) = (resting b x : Piece V g → Bool) (.pointer false) := h.2.1

theorem room_bit (h : Room C out σ b x s) (c : Bool) (v : V) :
    s (.bit b c v) = (resting b x : Piece V g → Bool) (.bit b c v) := by
  have e : s (.bit b false v) = x v := by
    have := congrFun h.2.2 v
    unfold shown at this
    rw [h.2.1] at this
    exact this
  cases c with
  | false => exact e
  | true =>
    have u := h.1.uncovered v
    rw [h.2.1] at u
    exact u.symm.trans e

theorem room_cover [Listed V] (h : Room C out σ b x s) :
    ∀ j, s j ≠ (resting b x : Piece V g → Bool) j → j ∈ order g b := by
  intro j hj
  rcases mem_work (g := g) (!b) j with m | ⟨c, v, e⟩ | ⟨c, e⟩ | e
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  · rw [Bool.not_not] at e
    rw [e] at hj
    exact absurd (room_bit h c v) hj
  · rw [e] at hj ⊢
    cases c with
    | false => exact absurd (room_pointer h) hj
    | true => exact List.mem_cons_self _ _
  · rw [e]
    exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)

/-- Putting a piece of a room to rest keeps the pointer and the uncovered picture. -/
theorem room_put {i : Piece V g} (h : Room C out σ b x s)
    (ne : s i ≠ (resting b x : Piece V g → Bool) i)
    (fits : Fits C out σ (put s i ((resting b x : Piece V g → Bool) i))) :
    Room C out σ b x (put s i ((resting b x : Piece V g → Bool) i)) := by
  have hp : Piece.pointer false ≠ i := fun e => ne (e ▸ room_pointer h)
  have hb : ∀ v, Piece.bit b false v ≠ i := fun v e => ne (e ▸ room_bit h false v)
  have p : put s i ((resting b x : Piece V g → Bool) i) (.pointer false) = b :=
    (put_other s _ hp).trans h.2.1
  refine ⟨fits, p, funext fun v => ?_⟩
  show put s i _ (.bit (put s i _ (.pointer false)) false v) = x v
  rw [p, put_other s _ (hb v)]
  exact room_bit h false v

/-- Once the twin of the pointer is at rest, `free` can be switched on and everything else can be
put to rest, provided that `alike` comes before the pictures. -/
theorem room_on {i : Piece V g} (h : Room C out σ b x s)
    (ne : s i ≠ (resting b x : Piece V g → Bool) i) (hq : s (.pointer true) = b)
    (hw : i = .free ∨ s .free = true) (ha : ∀ c t v, i = .bit c t v → s .alike = false) :
    Room C out σ b x (put s i ((resting b x : Piece V g → Bool) i)) := by
  refine room_put h ne ?_
  have hp : Piece.pointer false ≠ i := fun e => ne (e ▸ room_pointer h)
  have hp' : Piece.pointer true ≠ i := fun e => ne (e ▸ hq)
  have hb : ∀ c v, Piece.bit b c v ≠ i := fun c v e => ne (e ▸ room_bit h c v)
  have p : put s i ((resting b x : Piece V g → Bool) i) (.pointer false) = b :=
    (put_other s _ hp).trans h.2.1
  -- A piece that rests at `false` and is on now was on before.
  have low : ∀ j, (resting b x : Piece V g → Bool) j = false →
      put s i ((resting b x : Piece V g → Bool) i) j = true → s j = true ∧ j ≠ i := by
    intro j hj e
    by_cases ji : j = i
    · rw [ji, put_same, ← ji, hj] at e
      exact Bool.noConfusion e
    · rw [put_other s _ ji] at e
      exact ⟨e, ji⟩
  apply fits_free
  · by_cases e : Piece.free = i
    · rw [← e, put_same]; rfl
    · rw [put_other s _ e]
      exact hw.resolve_left fun e' => e e'.symm
  · intro v
    rw [p, put_other s _ (hb false v), put_other s _ (hb true v)]
    exact (room_bit h false v).trans (room_bit h true v).symm
  · rw [p, put_other s _ hp', hq]
  · intro e v
    obtain ⟨on, _⟩ := low .alike rfl e
    have nb : ∀ c, Piece.bit c false v ≠ i := by
      intro c e'
      have := ha c false v e'.symm
      rw [on] at this
      exact Bool.noConfusion this
    rw [put_other s _ (nb false), put_other s _ (nb true)]
    exact h.1.equal on v
  · intro k h1 h2 h3
    exact h.1.never k (low (.value k) rfl h1).1 (low (.left k) rfl h2).1 (low (.right k) rfl h3).1

theorem falls_rest (b : Bool) (x : V → Bool) : ∀ l : List (Piece V g),
    (∀ i, i ∈ l → i ≠ .pointer true ∧ i ≠ .free ∧ i ≠ .alike) →
    Falls (Room C out σ b x) (resting b x) l
  | [], _ => trivial
  | i :: l, good => by
    refine ⟨?_, falls_rest b x l fun j hj => good j (List.mem_cons_of_mem _ hj)⟩
    intro s h cover ne
    have at_rest : ∀ j, j ∉ i :: l → s j = (resting b x : Piece V g → Bool) j := fun j hj =>
      Classical.byContradiction fun e => hj (cover j e)
    refine room_on h ne (at_rest _ fun m => (good _ m).1 rfl)
      (Or.inr (at_rest _ fun m => (good _ m).2.1 rfl))
      fun _ _ _ _ => at_rest _ fun m => (good _ m).2.2 rfl

theorem room_falls [Listed V] (b : Bool) (x : V → Bool) :
    Falls (Room C out σ b x) (resting b x) (order g b) := by
  have good : ∀ i : Piece V g, i ∈ (Listed.all.map (.bit (!b) false) ++
      (Listed.all.map (.bit (!b) true) ++ ((fins g).map .value ++ ((fins g).map .left ++
        (fins g).map .right))) : List (Piece V g)) →
      i ≠ .pointer true ∧ i ≠ .free ∧ i ≠ .alike := by
    intro i hi
    simp only [List.mem_append, List.mem_map] at hi
    rcases hi with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [← e] <;> simp
  refine ⟨?_, ?_, ?_, falls_rest b x _ good⟩
  · intro s h _ ne
    refine room_put h ne (fits_twin h.1 ?_ _)
    cases w : s .free with
    | false => rfl
    | true => exact absurd ((h.1.locked w).symm.trans h.2.1) ne
  · intro s h cover ne
    refine room_on h ne ?_ (Or.inl rfl) fun _ _ _ e => Piece.noConfusion e
    refine Classical.byContradiction fun e => ?_
    rcases List.mem_cons.1 (cover (.pointer true) e) with m | m
    · exact Piece.noConfusion m
    · rcases List.mem_cons.1 m with m | m
      · exact Piece.noConfusion m
      · exact (good _ m).1 rfl
  · intro s h cover ne
    have at_rest : ∀ j, j ∉ Piece.alike :: _ → s j = (resting b x : Piece V g → Bool) j :=
      fun j hj => Classical.byContradiction fun e => hj (cover j e)
    refine room_on h ne (at_rest _ fun m => ?_) (Or.inr (at_rest _ fun m => ?_))
      fun _ _ _ e => Piece.noConfusion e
    · rcases List.mem_cons.1 m with m | m
      · exact Piece.noConfusion m
      · exact (good _ m).1 rfl
    · rcases List.mem_cons.1 m with m | m
      · exact Piece.noConfusion m
      · exact (good _ m).2.1 rfl

end Rooms

/-! ### Standard walks -/

section Standard

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
variable {s t : Piece V g → Bool} {x y : V → Bool} {b : Bool}

/-- The picture on one side, uncovered or not. -/
def side (s : Piece V g → Bool) (b : Bool) : V → Bool := fun v => s (.bit b false v)

theorem shown_side (s : Piece V g → Bool) : shown s = side s (s (.pointer false)) := rfl

/-- The pointer moves only while `free` is off, and nothing else changes then. -/
theorem pointer_step (a : Fits C out σ s) (b : Fits C out σ t) (m : OneMove s t)
    (p : t (.pointer false) ≠ s (.pointer false)) :
    s .free = false ∧ ∀ j, j ≠ .pointer false → t j = s j := by
  obtain ⟨i, _, rest⟩ := m
  have hi : i = .pointer false :=
    Classical.byContradiction fun h => p (rest _ fun e => h e.symm)
  subst hi
  refine ⟨?_, rest⟩
  have twin := rest (.pointer true) (by simp)
  have hf := rest .free (by simp)
  cases h : s .free with
  | false => rfl
  | true =>
    have h1 := a.locked h
    have h2 := b.locked (hf.trans h)
    exact absurd (h2.trans (twin.trans h1.symm)) p

open Classical in
/-- When `free` is off, the pictures, the pointer, its twin and `alike` determine the state. -/
theorem stage_of_off (a : Fits C out σ s) (w : s .free = false) (q : s (.pointer true) = b)
    (e : s .alike = decide (side s false = side s true)) :
    s = stage C σ (side s false) (side s true) (s (.pointer false)) b false := by
  have vals := a.values w
  funext i
  cases i with
  | bit c t v =>
    cases t with
    | false => cases c <;> rfl
    | true => cases c <;> exact (a.closed w _ v).symm
  | pointer t =>
    cases t with
    | false => rfl
    | true => exact q
  | free => exact w
  | alike => exact e
  | value k => exact congrFun vals k
  | left k =>
    have h := a.first w k
    rw [vals] at h
    exact h
  | right k =>
    have h := a.second w k
    rw [vals] at h
    exact h

variable [Listed V]

/-- The standard walk from `s` to the resting state with the same pointer and the same uncovered
picture. -/
noncomputable def calm (s : Piece V g → Bool) : List (Piece V g → Bool) :=
  straight (resting (s (.pointer false)) (shown s)) (order g (s (.pointer false))) s

theorem calm_walk (a : Fits C out σ s) :
    Walk (Fits C out σ) s (calm s) (resting (s (.pointer false)) (shown s)) :=
  straight_walk (Q := Room C out σ (s (.pointer false)) (shown s)) (fun _ h => h.1) _
    (room_falls _ _) ⟨a, rfl, rfl⟩ (room_cover ⟨a, rfl, rfl⟩)

/-- A step that leaves the pointer alone does not matter. -/
theorem calm_step (a : Fits C out σ s) (b : Fits C out σ t) (m : OneMove s t)
    (p : t (.pointer false) = s (.pointer false)) :
    Deform (Fits C out σ) s (calm s) (t :: calm t) := by
  have e := shown_stays a b m p
  unfold calm
  rw [p, e]
  have hs : Room C out σ (s (.pointer false)) (shown s) s := ⟨a, rfl, rfl⟩
  have ht : Room C out σ (s (.pointer false)) (shown s) t := ⟨b, p, e⟩
  exact straight_step (Q := Room C out σ (s (.pointer false)) (shown s)) (fun _ h => h.1) _
    (room_falls _ _) hs ht (room_cover hs) (room_cover ht) m

/-- The standard way from the resting state with the picture `x` and the pointer at `false` to the
resting state with the picture `y` and the pointer at `true`. -/
noncomputable def bridge (C : Gates (Input V S) g) (σ : S → Bool) (x y : V → Bool) :
    List (Piece V g → Bool) :=
  rev (stage C σ x y false false false) (calm (stage C σ x y false false false)) ++
    stage C σ x y true false false :: calm (stage C σ x y true false false)

theorem bridge_walk (h : x = y ∨ Says C out σ x y) :
    Walk (Fits C out σ) (resting false x) (bridge C σ x y) (resting true y) := by
  have f1 : Fits C out σ (stage C σ x y false false false) :=
    stage_fits h fun e => Bool.noConfusion e
  have f2 : Fits C out σ (stage C σ x y true false false) :=
    stage_fits h fun e => Bool.noConfusion e
  exact (calm_walk f1).rev.append (.step f1 (stage_pointer x y false false false) (calm_walk f2))

/-- If the same piece is moved before the pointer, the same standard way can be used. -/
theorem bridge_move {s' t' : Piece V g → Bool} {l : List (Piece V g → Bool)}
    (a : Fits C out σ s) (b : Fits C out σ t) (a' : Fits C out σ s') (b' : Fits C out σ t')
    (st : OneMove s t) (ss : OneMove s s') (tt : OneMove t t') (st' : OneMove s' t')
    (ps : s' (.pointer false) = s (.pointer false)) (pt : t' (.pointer false) = t (.pointer false))
    (h : Deform (Fits C out σ) s' (calm s' ++ l) (t' :: calm t')) :
    Deform (Fits C out σ) s (calm s ++ l) (t :: calm t) := by
  refine ((calm_step a a' ss ps).right l).trans ?_
  refine (Deform.later a' ss h).trans ?_
  refine (Deform.square _ a' b b' ss st' st tt).trans ?_
  exact .later b st (calm_step b b' tt pt).symm

open Classical in
/-- Whenever the pointer goes from `false` to `true`, it follows the standard way. -/
theorem bridge_step (a : Fits C out σ s) (b : Fits C out σ t) (m : OneMove s t)
    (ps : s (.pointer false) = false) (pt : t (.pointer false) = true) :
    Deform (Fits C out σ) s (calm s ++ bridge C σ (side s false) (side s true)) (t :: calm t) := by
  obtain ⟨w, rest⟩ := pointer_step a b m (by rw [ps, pt]; simp)
  have w' : t .free = false := (rest _ (by simp)).trans w
  have q : t (.pointer true) = s (.pointer true) := rest _ (by simp)
  -- First the case in which the twin and `alike` are in their standard positions.
  have easy : ∀ {s t : Piece V g → Bool}, Fits C out σ s → Fits C out σ t →
      s .free = false → (∀ j, j ≠ .pointer false → t j = s j) →
      s (.pointer false) = false → t (.pointer false) = true → s (.pointer true) = false →
      s .alike = decide (side s false = side s true) →
      Deform (Fits C out σ) s (calm s ++ bridge C σ (side s false) (side s true))
        (t :: calm t) := by
    intro s t a b w rest ps pt q e
    have sides : ∀ c, side t c = side s c := fun c => funext fun v => rest _ (by simp)
    have es := stage_of_off a w q e
    have et := stage_of_off b ((rest _ (by simp)).trans w) ((rest _ (by simp)).trans q)
      (by rw [sides, sides]; exact (rest _ (by simp)).trans e)
    rw [ps] at es
    rw [pt, sides, sides] at et
    unfold bridge
    rw [← es, ← et, ← List.append_assoc]
    have h := (there_back (calm_walk a)).right (t :: calm t)
    exact h
  -- Then the case in which the twin is in its standard position.
  have next : ∀ {s t : Piece V g → Bool}, Fits C out σ s → Fits C out σ t → OneMove s t →
      s .free = false → (∀ j, j ≠ .pointer false → t j = s j) →
      s (.pointer false) = false → t (.pointer false) = true → s (.pointer true) = false →
      Deform (Fits C out σ) s (calm s ++ bridge C σ (side s false) (side s true))
        (t :: calm t) := by
    intro s t a b m w rest ps pt q
    by_cases e : s .alike = decide (side s false = side s true)
    · exact easy a b w rest ps pt q e
    · have on : s .alike = false := by
        cases h : s .alike with
        | false => rfl
        | true => exact absurd (h.trans (decide_eq_true (funext (a.equal h))).symm) e
      have eq : side s false = side s true := by
        refine Classical.byContradiction fun ne => e ?_
        rw [on, decide_eq_false ne]
      have et : t .alike = s .alike := rest _ (by simp)
      have w' : t .free = false := (rest _ (by simp)).trans w
      have bits : ∀ c v, t (.bit c false v) = s (.bit c false v) := fun c v => rest _ (by simp)
      have a' := fits_alike a w (congrFun eq)
      have b' := fits_alike b w' fun v => by rw [bits, bits]; exact congrFun eq v
      have ms : OneMove s (put s .alike true) := put_move (by rw [on]; simp)
      have mt : OneMove t (put t .alike true) := put_move (by rw [et, on]; simp)
      refine bridge_move a b a' b' m ms mt (put_both true m et) (put_other _ _ (by simp))
        (put_other _ _ (by simp)) ?_
      have same : ∀ c, side (put s .alike true) c = side s c := fun c =>
        funext fun v => put_other _ _ (by simp)
      have h := easy a' b' ((put_other _ _ (by simp)).trans w) ?_
        ((put_other _ _ (by simp)).trans ps) ((put_other _ _ (by simp)).trans pt)
        ((put_other _ _ (by simp)).trans q) ?_
      · rw [same, same] at h
        exact h
      · intro j hj
        by_cases c : j = .alike
        · rw [c, put_same, put_same]
        · rw [put_other _ _ c, put_other _ _ c]
          exact rest j hj
      · rw [same, same, put_same, decide_eq_true eq]
  cases hq : s (.pointer true) with
  | false => exact next a b m w rest ps pt hq
  | true =>
    have ms : OneMove s (put s (.pointer true) false) := put_move (by rw [hq]; simp)
    have mt : OneMove t (put t (.pointer true) false) := put_move (by rw [q, hq]; simp)
    have a' := fits_twin a w false
    have b' := fits_twin b w' false
    have m' := put_both false m q
    refine bridge_move a b a' b' m ms mt m' (put_other _ _ (by simp)) (put_other _ _ (by simp)) ?_
    have same : ∀ c, side (put s (.pointer true) false) c = side s c := fun c =>
      funext fun v => put_other _ _ (by simp)
    have h := next a' b' m' ((put_other _ _ (by simp)).trans w) ?_
      ((put_other _ _ (by simp)).trans ps) ((put_other _ _ (by simp)).trans pt) (put_same _ _ _)
    · rw [same, same] at h
      exact h
    · intro j hj
      by_cases c : j = .pointer true
      · rw [c, put_same, put_same]
      · rw [put_other _ _ c, put_other _ _ c]
        exact rest j hj

end Standard

/-! ### What a walk crosses -/

/-- An ordered pair of pictures, and the direction in which it is crossed. -/
abbrev Crossing (V : Type) := ((V → Bool) × (V → Bool)) × Bool

/-- The same pair in the other direction. -/
def turn (e : Crossing V) : Crossing V := (e.1, !e.2)

theorem turn_turn (e : Crossing V) : turn (turn e) = e := by
  obtain ⟨xy, d⟩ := e
  cases d <;> rfl

/-- The picture before the crossing. -/
def source (e : Crossing V) : V → Bool := bif e.2 then e.1.1 else e.1.2

/-- The picture after the crossing. -/
def target (e : Crossing V) : V → Bool := bif e.2 then e.1.2 else e.1.1

open Classical in
/-- What one step crosses. When the pointer moves and the pictures `x` and `y` on the two sides
differ, the step crosses the pair `(x, y)`. It goes from `x` to `y` when the pointer goes to `true`
and from `y` to `x` when the pointer goes to `false`. Every other step crosses nothing. -/
noncomputable def crossing (s t : Piece V g → Bool) : List (Crossing V) :=
  if t (.pointer false) = s (.pointer false) ∨ side s false = side s true then []
  else [((side s false, side s true), t (.pointer false))]

/-- The pairs that a walk crosses, one after the other. -/
noncomputable def trace : (Piece V g → Bool) → List (Piece V g → Bool) → List (Crossing V)
  | _, [] => []
  | s, t :: l => crossing s t ++ trace t l

/-- The circuit accepts the pair, and the pictures differ. -/
def Open (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool) (e : Crossing V) :
    Prop := e.1.1 ≠ e.1.2 ∧ Says C out σ e.1.1 e.1.2

/-- A list of open crossings that starts at the picture `x` and ends at `y`. -/
inductive Chain (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool) :
    (V → Bool) → List (Crossing V) → (V → Bool) → Prop
  | nil (x) : Chain C out σ x [] x
  | cons {e w y} : Open C out σ e → Chain C out σ (target e) w y →
      Chain C out σ (source e) (e :: w) y

section Traces

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
variable {s t a b : Piece V g → Bool} {x y : V → Bool} {l m : List (Piece V g → Bool)}

theorem crossing_still (p : t (.pointer false) = s (.pointer false)) :
    (crossing s t : List (Crossing V)) = [] := if_pos (Or.inl p)

theorem crossing_same (e : side s false = side s true) :
    (crossing s t : List (Crossing V)) = [] := if_pos (Or.inr e)

theorem crossing_open (p : t (.pointer false) ≠ s (.pointer false))
    (e : side s false ≠ side s true) :
    crossing s t = [((side s false, side s true), t (.pointer false))] :=
  if_neg fun h => h.elim p e

/-- A step of the pointer keeps both pictures. -/
theorem pointer_sides (fs : Fits C out σ s) (ft : Fits C out σ t) (m : OneMove s t)
    (p : t (.pointer false) ≠ s (.pointer false)) (c : Bool) : side t c = side s c :=
  funext fun _ => (pointer_step fs ft m p).2 _ (by simp)

/-- A step crosses an open pair that leads from the picture before to the picture after, or it
crosses nothing and the picture stays. -/
theorem crossing_kind (fs : Fits C out σ s) (ft : Fits C out σ t) (m : OneMove s t) :
    (crossing s t = [] ∧ shown t = shown s) ∨
      ∃ e, crossing s t = [e] ∧ Open C out σ e ∧ source e = shown s ∧ target e = shown t := by
  by_cases p : t (.pointer false) = s (.pointer false)
  · exact Or.inl ⟨crossing_still p, shown_stays fs ft m p⟩
  · have sides := pointer_sides fs ft m p
    by_cases e : side s false = side s true
    · refine Or.inl ⟨crossing_same e, ?_⟩
      rw [shown_side, shown_side, sides]
      cases t (.pointer false) <;> cases s (.pointer false) <;> first | rfl | exact e | exact e.symm
    · refine Or.inr ⟨_, crossing_open p e, ⟨e, ?_⟩, ?_, ?_⟩
      · exact (fs.checked (pointer_step fs ft m p).1).resolve_left e
      · rw [shown_side]
        revert p
        unfold source
        cases t (.pointer false) <;> cases s (.pointer false) <;> intro p <;>
          first | rfl | exact absurd rfl p
      · rw [shown_side, sides]
        unfold target
        cases t (.pointer false) <;> rfl

/-- The same step backwards crosses the same pair backwards. -/
theorem crossing_back (fs : Fits C out σ s) (ft : Fits C out σ t) (m : OneMove s t) :
    crossing t s = (crossing s t).map turn := by
  by_cases p : t (.pointer false) = s (.pointer false)
  · rw [crossing_still p, crossing_still p.symm]
    rfl
  · have sides := pointer_sides fs ft m p
    by_cases e : side s false = side s true
    · rw [crossing_same e, crossing_same (by rw [sides, sides]; exact e)]
      rfl
    · rw [crossing_open p e, crossing_open (fun h => p h.symm) (by rw [sides, sides]; exact e),
        sides, sides]
      show _ = [((side s false, side s true), !t (.pointer false))]
      have : s (.pointer false) = !t (.pointer false) := by
        revert p
        cases t (.pointer false) <;> cases s (.pointer false) <;> simp
      rw [this]

theorem crossing_undo (fs : Fits C out σ s) (ft : Fits C out σ t) (m : OneMove s t) :
    Same turn (crossing s t ++ crossing t s) [] := by
  rw [crossing_back fs ft m]
  rcases crossing_kind fs ft m with ⟨h, _⟩ | ⟨e, h, _⟩
  · rw [h]; exact .refl _
  · rw [h]; exact .undo [] [] e

/-- The pairs crossed by a walk form a chain between the pictures at its ends. -/
theorem trace_chain (h : Walk (Fits C out σ) s l t) :
    Chain C out σ (shown s) (trace s l) (shown t) := by
  induction h with
  | stay _ => exact .nil _
  | @step s a t l fs m q ih =>
    show Chain C out σ (shown s) (crossing s a ++ trace a l) (shown t)
    rcases crossing_kind fs q.first m with ⟨h, e⟩ | ⟨e, h, o, h1, h2⟩
    · rw [h, ← e]; exact ih
    · rw [h, ← h1]
      refine .cons o ?_
      rw [h2]
      exact ih

/-- While `free` is off, a step of another piece than the pointer keeps both pictures. -/
theorem sides_stay (fs : Fits C out σ s) (ft : Fits C out σ t) (m : OneMove s t)
    (ws : s .free = false) (wt : t .free = false) (c : Bool) : side t c = side s c := by
  obtain ⟨i, _, rest⟩ := m
  funext v
  show t (.bit c false v) = s (.bit c false v)
  refine Classical.byContradiction fun bad => ?_
  have hi : i = .bit c false v := Classical.byContradiction fun h => bad (rest _ fun e => h e.symm)
  have twin := rest (.bit c true v) (by rw [hi]; simp)
  exact bad ((ft.closed wt c v).trans (twin.trans (fs.closed ws c v).symm))

/-- Two states that arise from the same state by a move of the same piece are equal. -/
theorem move_eq {i : I} {s a b : I → Bool} (ma : OneMove s a) (mb : OneMove s b)
    (ha : a i ≠ s i) (hb : b i ≠ s i) : a = b := by
  obtain ⟨j, _, ra⟩ := ma
  obtain ⟨k, _, rb⟩ := mb
  have ij : i = j := Classical.byContradiction fun h => ha (ra i h)
  have ik : i = k := Classical.byContradiction fun h => hb (rb i h)
  funext x
  by_cases c : x = i
  · rw [c]
    revert ha hb
    cases a i <;> cases b i <;> cases s i <;> simp
  · rw [ra x (fun h => c (h.trans ij.symm)), rb x (fun h => c (h.trans ik.symm))]

/-- Both ways around a legal square cross the same, up to crossings that are undone at once. -/
theorem crossing_square (fs : Fits C out σ s) (fa : Fits C out σ a) (fb : Fits C out σ b)
    (ft : Fits C out σ t) (sa : OneMove s a) (at' : OneMove a t) (sb : OneMove s b)
    (bt : OneMove b t) :
    Same turn (crossing s a ++ crossing a t) (crossing s b ++ crossing b t) := by
  -- When the pointer moves on opposite sides of the square, both moves cross the same pair.
  have across : ∀ {a b : Piece V g → Bool}, Fits C out σ a → Fits C out σ b → OneMove s a →
      OneMove a t → OneMove s b → OneMove b t →
      a (.pointer false) ≠ s (.pointer false) → t (.pointer false) = a (.pointer false) →
      b (.pointer false) = s (.pointer false) →
      Same turn (crossing s a ++ crossing a t) (crossing s b ++ crossing b t) := by
    intro a b fa fb sa _ sb bt p1 p2 p3
    have p4 : t (.pointer false) ≠ b (.pointer false) := by rw [p2, p3]; exact p1
    have ws := (pointer_step fs fa sa p1).1
    have wb := (pointer_step fb ft bt p4).1
    have sides := sides_stay fs fb sb ws wb
    rw [crossing_still p2, crossing_still p3, List.append_nil, List.nil_append]
    by_cases e : side s false = side s true
    · rw [crossing_same e, crossing_same (by rw [sides, sides]; exact e)]
      exact .refl _
    · rw [crossing_open p1 e, crossing_open p4 (by rw [sides, sides]; exact e), sides, sides, p2]
      exact .refl _
  -- When the walk returns to `s`, both ways cross nothing up to undoing.
  have home : t = s → Same turn (crossing s a ++ crossing a t) (crossing s b ++ crossing b t) := by
    intro e
    subst e
    exact (crossing_undo fs fa sa).trans (crossing_undo fs fb sb).symm
  have other : ∀ {p q r : Bool}, p ≠ q → r ≠ q → r = p := by
    intro p q r; cases p <;> cases q <;> cases r <;> simp
  by_cases pa : a (.pointer false) = s (.pointer false)
  · by_cases pb : b (.pointer false) = s (.pointer false)
    · by_cases pt : t (.pointer false) = s (.pointer false)
      · rw [crossing_still pa, crossing_still pb, crossing_still (pt.trans pa.symm),
          crossing_still (pt.trans pb.symm)]
        exact .refl _
      · -- Both ways end with the move of the pointer, so `a` and `b` are equal.
        have e := move_eq (i := .pointer false) at'.symm bt.symm
          (fun h => pt (h.symm.trans pa)) (fun h => pt (h.symm.trans pb))
        rw [e]
        exact .refl _
    · by_cases pt : t (.pointer false) = s (.pointer false)
      · -- The way through `b` moves the pointer there and back.
        have e := move_eq (i := .pointer false) bt sb.symm (fun h => pb (h.symm.trans pt))
          (fun h => pb h.symm)
        exact home e
      · exact (across fb fa sb bt sa at' pb (other pb pt) pa).symm
  · by_cases pb : b (.pointer false) = s (.pointer false)
    · by_cases pt : t (.pointer false) = s (.pointer false)
      · have e := move_eq (i := .pointer false) at' sa.symm (fun h => pa (h.symm.trans pt))
          (fun h => pa h.symm)
        exact home e
      · exact across fa fb sa at' sb bt pa (other pa pt) pb
    · rw [move_eq (i := .pointer false) sa sb pa pb]
      exact .refl _

/-- Deforming a walk does not change what it crosses, up to crossings that are undone at once. -/
theorem trace_deform (h : Deform (Fits C out σ) s l m) : Fits C out σ s →
    Same turn (trace s l) (trace s m) := by
  induction h with
  | refl _ _ => exact fun _ => .refl _
  | symm _ ih => exact fun p => (ih p).symm
  | trans _ _ ih1 ih2 => exact fun p => (ih1 p).trans (ih2 p)
  | later la _ _ ih => exact fun _ => (ih la).left _
  | @back s a l la sa =>
    intro p
    have h := (crossing_undo p la sa).right (trace s l)
    rw [List.append_assoc] at h
    exact h
  | @square s a b t l la lb lt sa at' sb bt =>
    intro p
    have h := (crossing_square p la lb lt sa at' sb bt).right (trace t l)
    rw [List.append_assoc, List.append_assoc] at h
    exact h

end Traces

/-! ### The main theorem -/

section Main

variable [Listed V] {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
variable {s t : Piece V g → Bool} {x y : V → Bool} {l m : List (Piece V g → Bool)}

/-- From the resting state of `x` to the other side and back to rest at `false`, with no change of
the picture. -/
noncomputable def over (C : Gates (Input V S) g) (σ : S → Bool) (x : V → Bool) :
    List (Piece V g → Bool) := rev (resting false x) (bridge C σ x x)

theorem over_walk (x : V → Bool) :
    Walk (Fits C out σ) (resting true x) (over C σ x) (resting false x) :=
  (bridge_walk (Or.inl rfl)).rev

/-- The standard walk from `s` to the resting state of the uncovered picture with the pointer at
`false`. -/
noncomputable def home (C : Gates (Input V S) g) (σ : S → Bool) (s : Piece V g → Bool) :
    List (Piece V g → Bool) :=
  calm s ++ bif s (.pointer false) then over C σ (shown s) else []

theorem home_walk (a : Fits C out σ s) :
    Walk (Fits C out σ) s (home C σ s) (resting false (shown s)) := by
  have h := calm_walk a
  unfold home
  cases p : s (.pointer false) with
  | false =>
    rw [p] at h
    rw [cond_false, List.append_nil]
    exact h
  | true =>
    rw [p] at h
    exact h.append (over_walk _)

/-- The standard walk along an open pair from `x` to `y`. -/
noncomputable def forth (C : Gates (Input V S) g) (σ : S → Bool) (x y : V → Bool) :
    List (Piece V g → Bool) := bridge C σ x y ++ over C σ y

theorem forth_walk (h : Says C out σ x y) :
    Walk (Fits C out σ) (resting false x) (forth C σ x y) (resting false y) :=
  (bridge_walk (Or.inr h)).append (over_walk y)

/-- The standard walk along a crossing. -/
noncomputable def path (C : Gates (Input V S) g) (σ : S → Bool) (e : Crossing V) :
    List (Piece V g → Bool) :=
  bif e.2 then forth C σ e.1.1 e.1.2 else rev (resting false e.1.1) (forth C σ e.1.1 e.1.2)

theorem path_walk {e : Crossing V} (o : Open C out σ e) :
    Walk (Fits C out σ) (resting false (source e)) (path C σ e) (resting false (target e)) := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  have h := forth_walk o.2
  cases d with
  | true => exact h
  | false => exact h.rev

theorem path_undo {e : Crossing V} (o : Open C out σ e) :
    Deform (Fits C out σ) (resting false (source e)) (path C σ e ++ path C σ (turn e)) [] := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  have h := forth_walk o.2
  cases d with
  | true => exact there_back h
  | false => exact back_there h

/-- The pointer goes from `false` to `true`. -/
theorem home_forth (a : Fits C out σ s) (b : Fits C out σ t) (m : OneMove s t)
    (ps : s (.pointer false) = false) (pt : t (.pointer false) = true) :
    Deform (Fits C out σ) s (home C σ s ++ (crossing s t).bind (path C σ)) (t :: home C σ t) := by
  have ne : t (.pointer false) ≠ s (.pointer false) := by rw [ps, pt]; simp
  have sides := pointer_sides a b m ne
  have hs : home C σ s = calm s := by unfold home; rw [ps, cond_false, List.append_nil]
  have ht : home C σ t = calm t ++ over C σ (side s true) := by
    unfold home; rw [pt, cond_true, shown_side, pt, sides]
  have step := (bridge_step a b m ps pt).right (over C σ (side s true))
  rw [List.append_assoc] at step
  rw [hs, ht]
  by_cases e : side s false = side s true
  · rw [crossing_same e, List.bind_nil, List.append_nil]
    have h := calm_walk a
    rw [ps, shown_side, ps, e] at h
    rw [e] at step
    have round := there_back (bridge_walk (C := C) (out := out) (σ := σ) (x := side s true)
      (Or.inl rfl))
    have back := Deform.left h round
    rw [List.append_nil] at back
    exact back.symm.trans step
  · rw [crossing_open ne e, pt, List.bind_cons, List.bind_nil, List.append_nil]
    exact step

/-- **The standard walks follow every step.** The standard walk from `s`, followed by the standard
walk along what the step crosses, can be deformed into the step followed by the standard walk from
its end. -/
theorem home_step (a : Fits C out σ s) (b : Fits C out σ t) (m : OneMove s t) :
    Deform (Fits C out σ) s (home C σ s ++ (crossing s t).bind (path C σ)) (t :: home C σ t) := by
  by_cases p : t (.pointer false) = s (.pointer false)
  · rw [crossing_still p, List.bind_nil, List.append_nil]
    have e := shown_stays a b m p
    unfold home
    rw [p, e]
    exact (calm_step a b m p).right _
  · cases ps : s (.pointer false) with
    | false =>
      have pt : t (.pointer false) = true := by
        rw [ps] at p; revert p; cases t (.pointer false) <;> simp
      exact home_forth a b m ps pt
    | true =>
      have pt : t (.pointer false) = false := by
        rw [ps] at p; revert p; cases t (.pointer false) <;> simp
      -- Use the same step backwards.
      have h := Deform.later b m (home_forth b a m.symm pt ps)
      have h1 := h.trans (.back _ b m)
      have h2 := (h1.right ((crossing s t).bind (path C σ))).symm
      refine h2.trans ?_
      rw [crossing_back b a m.symm]
      have w : Walk (Fits C out σ) s (t :: home C σ t) (resting false (shown t)) :=
        .step a m (home_walk b)
      have gone : Deform (Fits C out σ) (resting false (shown t))
          ((crossing t s).bind (path C σ) ++ ((crossing t s).map turn).bind (path C σ)) [] := by
        rcases crossing_kind b a m.symm with ⟨h, _⟩ | ⟨e, h, o, h1, _⟩
        · rw [h]; exact .refl _ _
        · rw [h, ← h1]
          simpa only [List.map_cons, List.map_nil, List.bind_cons, List.bind_nil,
            List.append_nil] using path_undo o
      have h3 := Deform.left w gone
      rw [List.append_nil] at h3
      simpa only [List.cons_append, List.append_assoc] using h3

/-- Every walk is the product of the standard walks along its crossings. -/
theorem walk_home (h : Walk (Fits C out σ) s l t) :
    Deform (Fits C out σ) s (home C σ s ++ (trace s l).bind (path C σ)) (l ++ home C σ t) := by
  induction h with
  | stay _ =>
    show Deform _ _ (home C σ _ ++ []) _
    rw [List.append_nil]
    exact .refl _ _
  | @step s a t l fs m q ih =>
    show Deform _ _ (home C σ s ++ (crossing s a ++ trace a l).bind (path C σ)) _
    rw [List.bind_append, ← List.append_assoc]
    exact ((home_step fs q.first m).right _).trans (.later q.first m ih)

/-- Crossings that are undone at once may be deleted from the product. -/
theorem path_reduce {w : List (Crossing V)} (h : Chain C out σ x w y) :
    Deform (Fits C out σ) (resting false x) (w.bind (path C σ))
      ((reduce turn w).bind (path C σ)) := by
  induction h with
  | nil _ => exact .refl _ _
  | @cons e w _ o _ ih =>
    have h := Deform.left (path_walk o) ih
    rw [List.bind_cons]
    refine h.trans ?_
    show Deform _ _ _ ((push turn e (reduce turn w)).bind (path C σ))
    cases reduce turn w with
    | nil => exact .refl _ _
    | cons f k =>
      by_cases c : f = turn e
      · rw [c, push_undo, List.bind_cons, ← List.append_assoc]
        exact (path_undo o).right _
      · rw [push_keep c]
        exact .refl _ _

/-- **The machine has exactly the loops of the graph of accepted pairs.** Take two walks between
the same two legal states. One can be deformed into the other if and only if they cross the same
accepted pairs in the same directions, up to crossings that are undone at once. -/
theorem same_trace (hl : Walk (Fits C out σ) s l t) (hm : Walk (Fits C out σ) s m t) :
    Deform (Fits C out σ) s l m ↔ Same turn (trace s l) (trace s m) := by
  constructor
  · exact fun h => trace_deform h hl.first
  · intro h
    have e := (same_iff turn_turn).1 h
    have h1 := path_reduce (trace_chain hl)
    have h2 := path_reduce (trace_chain hm)
    rw [e] at h1
    have h3 := Deform.left (home_walk hl.first) (h1.trans h2.symm)
    have h4 := ((walk_home hl).symm.trans h3).trans (walk_home hm)
    exact Deform.cancel (home_walk hl.last) h4 hl hm

end Main

/-! ### Solutions and exact machines -/

/-- A solution from one position to another, written as the list of its moves. A move is written as
the pair of the positions before and after it. -/
inductive Solution (Z : Puzzle P) : P → List (P × P) → P → Prop
  | stay (p) : Solution Z p [] p
  | move {p q r w} : Z.move p q → Solution Z q w r → Solution Z p ((p, q) :: w) r

/-- The same move backwards. -/
def swap (m : P × P) : P × P := (m.2, m.1)

open Classical in
/-- The move that one step shows. There is none when the reading stays. -/
noncomputable def shows (read : (I → Bool) → P) (s t : I → Bool) : List (P × P) :=
  if read t = read s then [] else [(read s, read t)]

/-- The moves that a walk shows, one after the other. -/
noncomputable def solution (read : (I → Bool) → P) : (I → Bool) → List (I → Bool) → List (P × P)
  | _, [] => []
  | s, t :: l => shows read s t ++ solution read t l

/-- The machine with legal states `L` and reading `read` is the puzzle `Z` with exactly its
solutions and exactly its loops. Every position can be shown. Every walk of the machine shows a
solution. Every solution is shown, move by move, by a walk between any two legal states with the
right readings, and the walk is not long. And two walks with the same ends can be deformed into
each other if and only if they show the same solution up to moves that are undone at once. -/
structure Exact (L : (I → Bool) → Prop) (read : (I → Bool) → P) (Z : Puzzle P) (d : Nat) :
    Prop where
  shown : ∀ p, ∃ s, L s ∧ read s = p
  sound : ∀ {s t l}, Walk L s l t → Solution Z (read s) (solution read s l) (read t)
  full : ∀ {s t w}, L s → L t → Solution Z (read s) w (read t) →
    ∃ l, Walk L s l t ∧ solution read s l = w ∧ l.length ≤ (w.length + 3) * d
  loops : ∀ {s t l m}, Walk L s l t → Walk L s m t →
    (Deform L s l m ↔ Same swap (solution read s l) (solution read s m))

section Solutions

variable {Z : Puzzle P} {L : (I → Bool) → Prop} {read : (I → Bool) → P} {d k : Nat}
variable {s t u : I → Bool} {l m : List (I → Bool)} {p q r : P} {w w' : List (P × P)}

theorem shows_same (h : read t = read s) : shows read s t = [] := if_pos h

theorem shows_move (h : read t ≠ read s) : shows read s t = [(read s, read t)] := if_neg h

theorem shows_back (s t : I → Bool) : shows read t s = (shows read s t).map swap := by
  by_cases h : read t = read s
  · rw [shows_same h, shows_same h.symm]; rfl
  · rw [shows_move h, shows_move fun e => h e.symm]; rfl

theorem Solution.trans (h : Solution Z p w q) (k : Solution Z q w' r) :
    Solution Z p (w ++ w') r := by
  induction h with
  | stay _ => exact k
  | move a _ ih => exact .move a (ih k)

theorem route_trans {k k' : Nat} (h : Z.Route p k q) (h' : Z.Route q k' r) :
    Z.Route p (k + k') r := by
  induction h' with
  | stay => exact h
  | move _ a ih => exact .move ih a

theorem Solution.route (h : Solution Z p w q) : Z.Route p w.length q := by
  induction h with
  | stay _ => exact .stay
  | @move p q r w a _ ih =>
    have h := route_trans (.move .stay a) ih
    rw [Nat.zero_add, Nat.add_comm] at h
    exact h

theorem solution_of_route (h : Z.Route p k q) : ∃ w, w.length = k ∧ Solution Z p w q := by
  induction h with
  | stay => exact ⟨[], rfl, .stay _⟩
  | @move k q r _ a ih =>
    obtain ⟨w, hw, h⟩ := ih
    exact ⟨w ++ [(q, r)], by rw [List.length_append, hw]; rfl, h.trans (.move a (.stay _))⟩

theorem solution_append (h : Walk L s l t) (m : List (I → Bool)) :
    solution read s (l ++ m) = solution read s l ++ solution read t m := by
  induction h with
  | stay _ => rfl
  | @step s a t l _ _ _ ih =>
    show shows read s a ++ solution read a (l ++ m) = (shows read s a ++ solution read a l) ++ _
    rw [ih, List.append_assoc]

/-- A walk backwards shows the moves backwards. -/
theorem solution_rev (h : Walk L s l t) :
    solution read t (rev s l) = ((solution read s l).map swap).reverse := by
  induction h with
  | stay _ => rfl
  | @step s a t l _ _ q ih =>
    show solution read t (rev a l ++ [s]) =
      ((shows read s a ++ solution read a l).map swap).reverse
    rw [solution_append q.rev, ih, List.map_append, List.reverse_append, ← shows_back]
    have e : (shows read a s).reverse = shows read a s := by
      by_cases h : read s = read a
      · rw [shows_same h]; rfl
      · rw [shows_move h]; rfl
    rw [e]
    show _ ++ (shows read a s ++ []) = _
    rw [List.append_nil]

/-- A walk is a play. -/
theorem Walk.play (h : Walk L s l t) :
    Play L read s (solution read s l).length l.length t := by
  induction h with
  | stay h => exact .stay h
  | @step s a t l ls sa q ih =>
    show Play L read s (shows read s a ++ solution read a l).length (l.length + 1) t
    rw [List.length_append, Nat.add_comm l.length 1]
    by_cases e : read a = read s
    · rw [shows_same e]
      exact (Play.still (.stay ls) sa q.first e).trans ih
    · rw [shows_move e]
      exact (Play.turn (.stay ls) sa q.first e).trans ih

/-- A play is a walk. -/
theorem walk_of_play {k n : Nat} (h : Play L read s k n t) :
    ∃ l, Walk L s l t ∧ l.length = n ∧ (solution read s l).length = k := by
  induction h with
  | stay h => exact ⟨[], .stay h, rfl, rfl⟩
  | @still k n t u p a lu e ih =>
    obtain ⟨l, w, h1, h2⟩ := ih
    refine ⟨l ++ [u], w.append (.step p.finish a (.stay lu)),
      by rw [List.length_append, h1]; rfl, ?_⟩
    rw [solution_append w]
    show (_ ++ (shows read t u ++ [])).length = _
    rw [shows_same e, List.length_append, h2]
    rfl
  | @turn k n t u p a lu e ih =>
    obtain ⟨l, w, h1, h2⟩ := ih
    refine ⟨l ++ [u], w.append (.step p.finish a (.stay lu)),
      by rw [List.length_append, h1]; rfl, ?_⟩
    rw [solution_append w]
    show (_ ++ (shows read t u ++ [])).length = _
    rw [shows_move e, List.length_append, h2]
    rfl

/-- An exact machine plays the puzzle in the sense of `UniversalPuzzle.lean`. -/
theorem Exact.plays (e : Exact L read Z d) : Plays L read Z d where
  shows := e.shown
  same k s t ls lt := by
    constructor
    · intro ⟨_, play⟩
      obtain ⟨l, w, _, h⟩ := walk_of_play play
      rw [← h]
      exact (e.sound w).route
    · intro route
      obtain ⟨w, hw, h⟩ := solution_of_route route
      obtain ⟨l, walk, hl, _⟩ := e.full ls lt h
      have play := walk.play (read := read)
      rw [hl, hw] at play
      exact ⟨_, play⟩
  quick k s t ls lt route := by
    obtain ⟨w, hw, h⟩ := solution_of_route route
    obtain ⟨l, walk, hl, le⟩ := e.full ls lt h
    have play := walk.play (read := read)
    rw [hl, hw] at play
    rw [hw] at le
    exact ⟨_, le, play⟩

/-- **No idle loops.** A closed walk of an exact machine that shows no move can be shrunk to
waiting. -/
theorem Exact.idle (e : Exact L read Z d) (w : Walk L s l s) (h : solution read s l = []) :
    Deform L s l [] := by
  refine (e.loops w (.stay w.first)).2 ?_
  rw [h]
  exact .refl _

theorem swap_swap (m : P × P) : swap (swap m) = m := rfl

/-- Deleting moves that are undone at once from a solution leaves a solution. -/
theorem reduce_solution (h : Solution Z p w q) : Solution Z p (reduce swap w) q := by
  induction h with
  | stay _ => exact .stay _
  | @move p q r w a _ ih =>
    show Solution Z p (push swap (p, q) (reduce swap w)) r
    revert ih
    cases reduce swap w with
    | nil => exact fun ih => .move a ih
    | cons f k =>
      intro ih
      by_cases c : f = swap (p, q)
      · rw [c, push_undo]
        rw [c] at ih
        cases ih with
        | move _ ih => exact ih
      · rw [push_keep c]
        exact .move a ih

/-- Delete from both solutions the moves that are undone at once, as long as there are any. The two
walks can be deformed into each other exactly when the same solution is left. -/
theorem Exact.compare (e : Exact L read Z d) (hl : Walk L s l t) (hm : Walk L s m t) :
    Deform L s l m ↔ reduce swap (solution read s l) = reduce swap (solution read s m) :=
  (e.loops hl hm).trans (same_iff swap_swap)

/-- Every walk of an exact machine can be deformed into a walk that undoes no move at once. -/
theorem Exact.shorten (e : Exact L read Z d) (h : Walk L s l t) :
    ∃ m, Walk L s m t ∧ Deform L s l m ∧ solution read s m = reduce swap (solution read s l) ∧
      Tight swap (solution read s m) := by
  obtain ⟨m, w, hm, _⟩ := e.full h.first h.last (reduce_solution (e.sound h))
  refine ⟨m, w, (e.loops h w).2 ?_, hm, ?_⟩
  · rw [hm]
    exact same_reduce _
  · rw [hm]
    exact reduce_tight _

end Solutions

/-! ### Circuits that accept every move once -/

/-- The circuit is tidy for the puzzle `Z`. Every position `p` has a main picture `main p`. Of the
two directions of a move the circuit accepts only one, and `first p q` says that it is the one from
`p` to `q`. It accepts the main pictures of `p` and `q` exactly in this order. Every picture that is
not a main picture is accepted once, after the main picture of the position that it shows. Nothing
else is accepted. What the circuit says about two equal pictures does not matter. -/
structure Tidy (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool)
    (pos : (V → Bool) → P) (main : P → V → Bool) (Z : Puzzle P) (first : P → P → Prop) :
    Prop where
  moves : ∀ p q, Z.move p q ↔ first p q ∨ first q p
  once : ∀ p q, first p q → ¬ first q p
  shows : ∀ p, pos (main p) = p
  accepts : ∀ x y, x ≠ y → (Says C out σ x y ↔
    (x = main (pos x) ∧ y = main (pos y) ∧ first (pos x) (pos y)) ∨ x = main (pos y))

section Tidy

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
variable {pos : (V → Bool) → P} {main : P → V → Bool} {Z : Puzzle P} {first : P → P → Prop}
variable {s t u : Piece V g → Bool} {x y : V → Bool} {l m : List (Piece V g → Bool)}

open Classical in
/-- The move that a crossing shows. -/
noncomputable def moveOf (pos : (V → Bool) → P) (e : Crossing V) : List (P × P) :=
  if pos (target e) = pos (source e) then [] else [(pos (source e), pos (target e))]

open Classical in
/-- The crossing between main pictures that shows a given move. -/
noncomputable def crossOf (main : P → V → Bool) (first : P → P → Prop) (m : P × P) :
    List (Crossing V) :=
  if first m.1 m.2 then [((main m.1, main m.2), true)]
  else if first m.2 m.1 then [((main m.2, main m.1), false)] else []

open Classical in
/-- The crossing that leads from a picture to the main picture of its position. -/
noncomputable def toMain (pos : (V → Bool) → P) (main : P → V → Bool) (x : V → Bool) :
    List (Crossing V) :=
  if x = main (pos x) then [] else [((main (pos x), x), false)]

theorem source_turn (e : Crossing V) : source (turn e) = target e := by
  obtain ⟨xy, d⟩ := e
  cases d <;> rfl

theorem target_turn (e : Crossing V) : target (turn e) = source e := by
  obtain ⟨xy, d⟩ := e
  cases d <;> rfl

theorem moveOf_undo (pos : (V → Bool) → P) (e : Crossing V) :
    Same swap (moveOf pos e ++ moveOf pos (turn e)) [] := by
  unfold moveOf
  rw [source_turn, target_turn]
  by_cases h : pos (target e) = pos (source e)
  · rw [if_pos h, if_pos h.symm]
    exact .refl _
  · rw [if_neg h, if_neg fun e => h e.symm]
    exact .undo [] [] _

theorem crossOf_undo (once : ∀ p q, first p q → ¬ first q p) (m : P × P) :
    Same turn (crossOf main first m ++ crossOf main first (swap m)) [] := by
  obtain ⟨p, q⟩ := m
  show Same turn (crossOf main first (p, q) ++ crossOf main first (q, p)) []
  unfold crossOf
  by_cases h : first p q
  · have h' := once p q h
    simp only [h, h', if_true, if_false]
    exact .undo [] [] _
  · by_cases h' : first q p
    · simp only [h, h', if_true, if_false]
      exact .undo [] [] _
    · simp only [h, h', if_false]
      exact .refl _

/-- The solution shown by a walk can be read off from its crossings. -/
theorem solution_trace (h : Walk (Fits C out σ) s l t) :
    solution (fun s => pos (shown s)) s l = (trace s l).bind (moveOf pos) := by
  induction h with
  | stay _ => rfl
  | @step s a t l fs m q ih =>
    show shows (fun s => pos (shown s)) s a ++ _ = (crossing s a ++ trace a l).bind (moveOf pos)
    rw [List.bind_append, ih]
    congr 1
    rcases crossing_kind fs q.first m with ⟨h, e⟩ | ⟨e, h, _, h1, h2⟩
    · rw [h, shows_same (read := fun s => pos (shown s)) (congrArg pos e)]
      rfl
    · rw [h, List.bind_cons, List.bind_nil, List.append_nil]
      unfold shows moveOf
      rw [h1, h2]

/-- One crossing is the crossing between main pictures that shows the same move, up to a detour to
the main pictures. -/
theorem Tidy.crossing (T : Tidy C out σ pos main Z first) {e : Crossing V} (o : Open C out σ e) :
    Same turn (toMain pos main (source e) ++ (moveOf pos e).bind (crossOf main first))
      (e :: toMain pos main (target e)) := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  obtain ⟨ne, says⟩ := o
  have ne : x ≠ y := ne
  rcases (T.accepts x y ne).1 says with ⟨hx, hy, hf⟩ | hx
  · -- Both pictures are main pictures.
    have pq : pos x ≠ pos y := fun e => ne (hx.trans ((congrArg main e).trans hy.symm))
    have tx : toMain pos main x = [] := if_pos hx
    have ty : toMain pos main y = [] := if_pos hy
    have hb := T.once _ _ hf
    cases d with
    | true =>
      show Same turn (toMain pos main x ++ (moveOf pos ((x, y), true)).bind _)
        (((x, y), true) :: toMain pos main y)
      have m : moveOf pos ((x, y), true) = [(pos x, pos y)] := if_neg fun e => pq e.symm
      have c : crossOf main first (pos x, pos y) = [((x, y), true)] := by
        unfold crossOf
        rw [if_pos hf]
        show [((main (pos x), main (pos y)), true)] = _
        rw [← hx, ← hy]
      rw [tx, ty, m, List.bind_cons, c]
      exact .refl _
    | false =>
      show Same turn (toMain pos main y ++ (moveOf pos ((x, y), false)).bind _)
        (((x, y), false) :: toMain pos main x)
      have m : moveOf pos ((x, y), false) = [(pos y, pos x)] := if_neg pq
      have c : crossOf main first (pos y, pos x) = [((x, y), false)] := by
        unfold crossOf
        rw [if_neg hb, if_pos hf]
        show [((main (pos x), main (pos y)), false)] = _
        rw [← hx, ← hy]
      rw [tx, ty, m, List.bind_cons, c]
      exact .refl _
  · -- The picture `x` is the main picture of the position that `y` shows.
    have same : pos x = pos y := (congrArg pos hx).trans (T.shows _)
    have tx : toMain pos main x = [] := if_pos (by rw [same]; exact hx)
    have ty : toMain pos main y = [((x, y), false)] := by
      unfold toMain
      rw [if_neg fun e => ne (hx.trans e.symm), ← hx]
    cases d with
    | true =>
      show Same turn (toMain pos main x ++ (moveOf pos ((x, y), true)).bind _)
        (((x, y), true) :: toMain pos main y)
      have m : moveOf pos ((x, y), true) = [] := if_pos same.symm
      rw [tx, ty, m]
      exact (Same.undo [] [] ((x, y), true)).symm
    | false =>
      show Same turn (toMain pos main y ++ (moveOf pos ((x, y), false)).bind _)
        (((x, y), false) :: toMain pos main x)
      have m : moveOf pos ((x, y), false) = [] := if_pos same
      rw [tx, ty, m]
      exact .refl _

theorem Tidy.chain (T : Tidy C out σ pos main Z first) {w : List (Crossing V)}
    (h : Chain C out σ x w y) :
    Same turn (toMain pos main x ++ (w.bind (moveOf pos)).bind (crossOf main first))
      (w ++ toMain pos main y) := by
  induction h with
  | nil x =>
    show Same turn (toMain pos main x ++ []) (toMain pos main x)
    rw [List.append_nil]
    exact .refl _
  | @cons e w y o _ ih =>
    rw [List.bind_cons, List.bind_append, ← List.append_assoc]
    exact ((T.crossing o).right _).trans (ih.left [e])

/-- A common detour at the end can be dropped. -/
theorem same_cancel {inv : M → M} {l m : List M} (e : M) (h : Same inv (l ++ [e]) (m ++ [e])) :
    Same inv l m := by
  have a : ∀ l : List M, Same inv ((l ++ [e]) ++ [inv e]) l := by
    intro l
    have h := Same.undo (inv := inv) l [] e
    rw [List.append_nil] at h
    rw [List.append_assoc]
    exact h
  exact ((a l).symm.trans (h.right [inv e])).trans (a m)

/-- With a tidy circuit two walks with the same ends can be deformed into each other exactly when
they show the same solution up to moves that are undone at once. -/
theorem Tidy.loops [Listed V] (T : Tidy C out σ pos main Z first)
    (hl : Walk (Fits C out σ) s l t) (hm : Walk (Fits C out σ) s m t) :
    Deform (Fits C out σ) s l m ↔ Same swap (solution (fun s => pos (shown s)) s l)
      (solution (fun s => pos (shown s)) s m) := by
  rw [same_trace hl hm, solution_trace hl, solution_trace hm]
  constructor
  · exact fun h => h.bind (moveOf_undo pos)
  · intro h
    have h1 := (h.bind (crossOf_undo (main := main) T.once)).left (toMain pos main (shown s))
    have h2 := ((T.chain (trace_chain hl)).symm.trans h1).trans (T.chain (trace_chain hm))
    unfold toMain at h2
    by_cases c : shown t = main (pos (shown t))
    · rw [if_pos c, List.append_nil, List.append_nil] at h2
      exact h2
    · rw [if_neg c] at h2
      exact same_cancel _ h2

/-- Every walk shows a solution. -/
theorem Tidy.sound (T : Tidy C out σ pos main Z first) (h : Walk (Fits C out σ) s l t) :
    Solution Z (pos (shown s)) (solution (fun s => pos (shown s)) s l) (pos (shown t)) := by
  rw [solution_trace h]
  have c := trace_chain h
  revert c
  generalize shown s = x, shown t = y, trace s l = w
  intro c
  induction c with
  | nil _ => exact .stay _
  | @cons e w y o _ ih =>
    rw [List.bind_cons]
    refine Solution.trans ?_ ih
    unfold moveOf
    by_cases h : pos (target e) = pos (source e)
    · rw [if_pos h, h]
      exact .stay _
    · rw [if_neg h]
      refine .move ((T.moves _ _).2 ?_) (.stay _)
      obtain ⟨⟨x, y⟩, d⟩ := e
      have says := (T.accepts x y o.1).1 o.2
      cases d with
      | true =>
        have h : pos y ≠ pos x := h
        rcases says with ⟨_, _, hf⟩ | hx
        · exact Or.inl hf
        · exact absurd ((congrArg pos hx).trans (T.shows _)).symm h
      | false =>
        have h : pos x ≠ pos y := h
        rcases says with ⟨_, _, hf⟩ | hx
        · exact Or.inr hf
        · exact absurd ((congrArg pos hx).trans (T.shows _)) h

end Tidy

/-! ### Every solution can be played from every hidden state -/

/-- There is a walk from `s` to `t` that shows exactly the moves `w` and has at most `n` steps. -/
def Goes (L : (I → Bool) → Prop) (read : (I → Bool) → P) (s : I → Bool) (w : List (P × P))
    (n : Nat) (t : I → Bool) : Prop :=
  ∃ l, Walk L s l t ∧ solution read s l = w ∧ l.length ≤ n

section Goes

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t u : I → Bool}
variable {w w' : List (P × P)} {n n' : Nat}

theorem Goes.trans (h : Goes L read s w n t) (k : Goes L read t w' n' u) :
    Goes L read s (w ++ w') (n + n') u := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨m, k1, k2, k3⟩ := k
  refine ⟨l ++ m, h1.append k1, by rw [solution_append h1, h2, k2], ?_⟩
  rw [List.length_append]
  exact Nat.add_le_add h3 k3

theorem Goes.more (h : Goes L read s w n t) (le : n ≤ n') : Goes L read s w n' t := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2, Nat.le_trans h3 le⟩

theorem rev_length : ∀ (l : List (I → Bool)) (s : I → Bool), (rev s l).length = l.length
  | [], _ => rfl
  | a :: l, s => by
    show (rev a l ++ [s]).length = _
    rw [List.length_append, rev_length l a]
    rfl

theorem Goes.back (h : Goes L read s w n t) : Goes L read t (w.map swap).reverse n s := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨rev s l, h1.rev, by rw [solution_rev h1, h2], by rw [rev_length]; exact h3⟩

/-- The moves that a walk shows fit together, whatever the reading is. -/
theorem solution_ends {l : List (I → Bool)} (h : Walk L s l t) :
    Solution (⟨fun p q => p ≠ q, fun _ h => h rfl⟩ : Puzzle P) (read s) (solution read s l)
      (read t) := by
  induction h with
  | stay _ => exact .stay _
  | @step s a t l _ _ _ ih =>
    show Solution _ _ (shows read s a ++ solution read a l) _
    by_cases e : read a = read s
    · rw [shows_same e, ← e]
      exact ih
    · rw [shows_move e]
      exact .move (fun h => e h.symm) ih

theorem goes_of_play {k m : Nat} (h : Play L read s k m t) (le : m ≤ n) :
    (k = 0 → Goes L read s [] n t) ∧ (k = 1 → Goes L read s [(read s, read t)] n t) := by
  obtain ⟨l, walk, h1, h2⟩ := walk_of_play h
  constructor
  · intro e
    exact ⟨l, walk, List.length_eq_zero.1 (h2.trans e), h1 ▸ le⟩
  · intro e
    refine ⟨l, walk, ?_, h1 ▸ le⟩
    have ends := solution_ends (read := read) walk
    have one := h2.trans e
    revert ends one
    generalize solution read s l = w, read s = p, read t = q
    intro ends one
    cases ends with
    | stay _ => exact absurd one (by simp)
    | move _ rest =>
      cases rest with
      | stay _ => rfl
      | move _ _ => simp only [List.length_cons] at one; omega

end Goes

section Full

variable [Listed V] {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
variable {pos : (V → Bool) → P} {main : P → V → Bool} {Z : Puzzle P} {first : P → P → Prop}
variable {s t : Piece V g → Bool} {x y : V → Bool}

theorem cross_quiet (h : x = y ∨ Says C out σ x y) (e : pos x = pos y) :
    Goes (Fits C out σ) (fun s => pos (shown s)) (resting false x) [] (4 * size V + 6 * g + 6)
      (resting true y) := by
  obtain ⟨_, _, hm, h0, _, play⟩ := cross (pos := pos) h
  exact (goes_of_play play hm).1 (h0 e)

theorem cross_move (h : x = y ∨ Says C out σ x y) (e : pos x ≠ pos y) :
    Goes (Fits C out σ) (fun s => pos (shown s)) (resting false x) [(pos x, pos y)]
      (4 * size V + 6 * g + 6) (resting true y) := by
  obtain ⟨_, _, hm, _, h1, play⟩ := cross (pos := pos) h
  exact (goes_of_play play hm).2 (h1 e)

/-- From any legal state to rest. -/
theorem settle_goes (a : Fits C out σ s) :
    Goes (Fits C out σ) (fun s => pos (shown s)) s [] (2 * size V + 3 * g + 3)
      (resting (s (.pointer false)) (shown s)) := by
  obtain ⟨_, hm, play⟩ := settle (pos := pos) a
  exact (goes_of_play play hm).1 rfl

/-- From rest at any picture to rest at the main picture of its position, with the pointer at
`false`. -/
theorem Tidy.to_main (T : Tidy C out σ pos main Z first) (b : Bool) (x : V → Bool) :
    Goes (Fits C out σ) (fun s => pos (shown s)) (resting b x) [] (2 * (4 * size V + 6 * g + 6))
      (resting false (main (pos x))) := by
  have says : main (pos x) = x ∨ Says C out σ (main (pos x)) x := by
    by_cases e : main (pos x) = x
    · exact Or.inl e
    · exact Or.inr ((T.accepts _ _ e).2 (Or.inr rfl))
  have h1 := (cross_quiet says (T.shows (pos x))).back
  cases b with
  | true => exact h1.more (by omega)
  | false => exact ((cross_quiet (Or.inl rfl) rfl).trans h1).more (by omega)

/-- One move of the puzzle. When the circuit accepts it only in the other direction, the pointer
first changes sides with two equal pictures. -/
theorem Tidy.hop (T : Tidy C out σ pos main Z first) {p q : P} (h : Z.move p q) :
    Goes (Fits C out σ) (fun s => pos (shown s)) (resting false (main p)) [(p, q)]
      (2 * (4 * size V + 6 * g + 6)) (resting false (main q)) := by
  have pq : p ≠ q := fun e => Z.changes p (by rw [← e] at h; exact h)
  have go : ∀ {p q}, p ≠ q → first p q →
      Goes (Fits C out σ) (fun s => pos (shown s)) (resting false (main p)) [(p, q)]
        (4 * size V + 6 * g + 6) (resting true (main q)) := by
    intro p q pq h
    have ne : main p ≠ main q := fun e => pq (by rw [← T.shows p, e, T.shows q])
    have says : Says C out σ (main p) (main q) := by
      refine (T.accepts _ _ ne).2 (Or.inl ?_)
      rw [T.shows, T.shows]
      exact ⟨rfl, rfl, h⟩
    have k := cross_move (pos := pos) (Or.inr says) (by rw [T.shows, T.shows]; exact pq)
    rw [T.shows, T.shows] at k
    exact k
  have swing : ∀ p, Goes (Fits C out σ) (fun s => pos (shown s)) (resting false (main p)) []
      (4 * size V + 6 * g + 6) (resting true (main p)) := fun p => cross_quiet (Or.inl rfl) rfl
  rcases (T.moves p q).1 h with f | f
  · exact ((go pq f).trans (swing q).back).more (by omega)
  · exact ((swing p).trans (go (fun e => pq e.symm) f).back).more (by omega)

theorem Tidy.follow (T : Tidy C out σ pos main Z first) {p q : P} {w : List (P × P)}
    (h : Solution Z p w q) :
    Goes (Fits C out σ) (fun s => pos (shown s)) (resting false (main p)) w
      (w.length * (2 * (4 * size V + 6 * g + 6))) (resting false (main q)) := by
  induction h with
  | stay p => exact ⟨[], .stay (resting_fits _ _), rfl, Nat.zero_le _⟩
  | @move p q r w a _ ih =>
    refine ((T.hop a).trans ih).more ?_
    have e := Nat.succ_mul w.length (2 * (4 * size V + 6 * g + 6))
    show _ ≤ w.length.succ * _
    rw [e]
    omega

/-- **A tidy circuit makes an exact machine.** The machine has exactly the solutions and exactly
the loops of the puzzle. -/
theorem Tidy.exact (T : Tidy C out σ pos main Z first) :
    Exact (Fits C out σ) (fun s => pos (shown s)) Z (2 * (4 * size V + 6 * g + 6)) where
  shown p := ⟨resting false (main p), resting_fits _ _, T.shows p⟩
  sound h := T.sound h
  full := by
    intro s t w fs ft h
    have h1 := (settle_goes (pos := pos) fs).trans (T.to_main _ _)
    have h2 := (settle_goes (pos := pos) ft).trans (T.to_main _ _)
    have h3 := ((h1.trans (T.follow h)).trans h2.back)
    have e : (([] ++ []) ++ w) ++ ((([] ++ [] : List (P × P)).map swap).reverse) = w := by simp
    rw [e] at h3
    refine h3.more ?_
    rw [Nat.add_mul]
    omega
  loops h k := T.loops h k

end Full

/-! ### Puzzles whose positions are the pictures -/

/-- **The puzzle form.** Every picture shows its own position. For every move between two pictures
the circuit accepts exactly one of the two orders, and it accepts no other pair of different
pictures. Then the machine plays the puzzle from every hidden state, move by move, and its loops
are exactly the loops of the puzzle. -/
theorem exact_of_once [Listed V] {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
    {Z : Puzzle P} {pos : (V → Bool) → P} (onto : ∀ p, ∃ x, pos x = p)
    (inj : ∀ x y, pos x = pos y → x = y)
    (once : ∀ x y, x ≠ y → (Z.move (pos x) (pos y) ↔ Says C out σ x y ∨ Says C out σ y x) ∧
      ¬ (Says C out σ x y ∧ Says C out σ y x)) :
    Exact (Fits C out σ) (fun s => pos (shown s)) Z (2 * (4 * size V + 6 * g + 6)) := by
  let main : P → V → Bool := fun p => Classical.choose (onto p)
  have shows : ∀ p, pos (main p) = p := fun p => Classical.choose_spec (onto p)
  have back : ∀ x, main (pos x) = x := fun x => inj _ _ (shows _)
  have diff : ∀ {p q}, p ≠ q → main p ≠ main q := fun {p q} pq e =>
    pq (by rw [← shows p, e, shows])
  refine Tidy.exact (main := main) (first := fun p q => p ≠ q ∧ Says C out σ (main p) (main q))
    ⟨?_, ?_, shows, ?_⟩
  · intro p q
    by_cases pq : p = q
    · constructor
      · intro h
        rw [pq] at h
        exact absurd h (Z.changes q)
      · intro h
        rcases h with h | h
        · exact absurd pq h.1
        · exact absurd pq.symm h.1
    · have h := (once (main p) (main q) (diff pq)).1
      rw [shows, shows] at h
      rw [h]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl ⟨pq, h⟩
        · exact Or.inr ⟨fun e => pq e.symm, h⟩
      · intro h
        rcases h with h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
  · intro p q h h'
    exact (once (main p) (main q) (diff h.1)).2 ⟨h.2, h'.2⟩
  · intro x y ne
    rw [back, back]
    constructor
    · exact fun h => Or.inl ⟨rfl, rfl, fun e => ne (inj _ _ e), h⟩
    · intro h
      rcases h with h | h
      · exact h.2.2.2
      · exact absurd h ne

/-! ### Every chain of open pairs is crossed by a walk -/

section Lift

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
variable {s t : Piece V g → Bool} {x y : V → Bool} {l m : List (Piece V g → Bool)}

theorem trace_append (h : Walk (Fits C out σ) s l t) (m : List (Piece V g → Bool)) :
    trace s (l ++ m) = trace s l ++ trace t m := by
  induction h with
  | stay _ => rfl
  | @step s a t l _ _ _ ih =>
    show crossing s a ++ trace a (l ++ m) = (crossing s a ++ trace a l) ++ _
    rw [ih, List.append_assoc]

theorem trace_rev (h : Walk (Fits C out σ) s l t) :
    trace t (rev s l) = ((trace s l).map turn).reverse := by
  induction h with
  | stay _ => rfl
  | @step s a t l fs m q ih =>
    show trace t (rev a l ++ [s]) = ((crossing s a ++ trace a l).map turn).reverse
    rw [trace_append q.rev, ih, List.map_append, List.reverse_append, ← crossing_back fs q.first m]
    have e : (crossing a s).reverse = crossing a s := by
      rcases crossing_kind q.first fs m.symm with ⟨h, _⟩ | ⟨e, h, _⟩ <;> rw [h] <;> rfl
    rw [e]
    show _ ++ (crossing a s ++ []) = _
    rw [List.append_nil]

/-- A straight walk inside a room crosses nothing. -/
theorem trace_straight {b : Bool} : ∀ (l : List (Piece V g)) {s : Piece V g → Bool},
    Falls (Room C out σ b x) (resting b x) l → Room C out σ b x s →
    (∀ j, s j ≠ (resting b x : Piece V g → Bool) j → j ∈ l) →
    trace s (straight (resting b x) l s) = []
  | [], _, _, _, _ => rfl
  | i :: l, s, falls, h, cover => by
    by_cases e : s i = (resting b x : Piece V g → Bool) i
    · rw [straight_skip l e]
      exact trace_straight l falls.2 h (skip_rest cover e)
    · rw [straight_put l e]
      have h' := falls.1 s h cover e
      show crossing s _ ++ trace _ _ = []
      rw [crossing_still (h'.2.1.trans h.2.1.symm), trace_straight l falls.2 h' (put_rest cover)]
      rfl

variable [Listed V]

theorem trace_calm (a : Fits C out σ s) : trace s (calm s) = [] :=
  trace_straight _ (room_falls _ _) ⟨a, rfl, rfl⟩ (room_cover ⟨a, rfl, rfl⟩)

theorem trace_bridge (h : x = y ∨ Says C out σ x y) :
    trace (resting false x : Piece V g → Bool) (bridge C σ x y) =
      crossing (stage C σ x y false false false) (stage C σ x y true false false) := by
  have f1 : Fits C out σ (stage C σ x y false false false) :=
    stage_fits h fun e => Bool.noConfusion e
  have f2 : Fits C out σ (stage C σ x y true false false) :=
    stage_fits h fun e => Bool.noConfusion e
  unfold bridge
  have w := (calm_walk f1).rev
  have r := trace_rev (calm_walk f1)
  rw [trace_calm f1] at r
  have r' : trace (resting false x : Piece V g → Bool)
      (rev (stage C σ x y false false false) (calm (stage C σ x y false false false))) = [] := r
  have w' : Walk (Fits C out σ) (resting false x)
      (rev (stage C σ x y false false false) (calm (stage C σ x y false false false)))
      (stage C σ x y false false false) := w
  rw [trace_append w', r']
  show crossing _ _ ++ trace _ _ = _
  rw [trace_calm f2, List.append_nil]

theorem trace_over (out : Input V S ⊕ Fin g) (x : V → Bool) :
    trace (resting true x : Piece V g → Bool) (over C σ x) = [] := by
  have b := trace_bridge (C := C) (out := out) (σ := σ) (x := x) (y := x) (Or.inl rfl)
  have c : crossing (stage C σ x x false false false) (stage C σ x x true false false) = [] :=
    crossing_same rfl
  rw [c] at b
  have r := trace_rev (bridge_walk (C := C) (out := out) (σ := σ) (x := x) (y := x) (Or.inl rfl))
  rw [b] at r
  exact r

/-- The standard walk along an open pair crosses this pair and nothing else. -/
theorem trace_forth (ne : x ≠ y) (h : Says C out σ x y) :
    trace (resting false x : Piece V g → Bool) (forth C σ x y) = [((x, y), true)] := by
  have b := trace_bridge (Or.inr h)
  have c : crossing (stage C σ x y false false false) (stage C σ x y true false false) =
      [((x, y), true)] := crossing_open (show true ≠ false by simp) ne
  rw [c] at b
  unfold forth
  rw [trace_append (bridge_walk (Or.inr h)), b, trace_over out]
  rfl

theorem trace_home (a : Fits C out σ s) : trace s (home C σ s) = [] := by
  unfold home
  rw [trace_append (calm_walk a), trace_calm a]
  cases s (.pointer false) with
  | false => rfl
  | true => exact trace_over out _

theorem trace_path {e : Crossing V} (o : Open C out σ e) :
    trace (resting false (source e) : Piece V g → Bool) (path C σ e) = [e] := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  have h := trace_forth o.1 o.2
  cases d with
  | true => exact h
  | false =>
    have r := trace_rev (forth_walk o.2)
    rw [h] at r
    exact r

/-- **Every chain is crossed.** Take two legal states and a chain of accepted pairs from the picture
of the first to the picture of the second. Some walk between the two states crosses exactly these
pairs, one after the other. -/
theorem every_chain {w : List (Crossing V)} (fs : Fits C out σ s) (ft : Fits C out σ t)
    (h : Chain C out σ (shown s) w (shown t)) :
    ∃ l, Walk (Fits C out σ) s l t ∧ trace s l = w := by
  have along : ∀ {x w y}, Chain C out σ x w y →
      Walk (Fits C out σ) (resting false x) (w.bind (path C σ)) (resting false y) ∧
        trace (resting false x : Piece V g → Bool) (w.bind (path C σ)) = w := by
    intro x w y h
    induction h with
    | nil x => exact ⟨.stay (resting_fits _ _), rfl⟩
    | @cons e w y o _ ih =>
      rw [List.bind_cons]
      refine ⟨(path_walk o).append ih.1, ?_⟩
      rw [trace_append (path_walk o), trace_path o, ih.2]
      rfl
  obtain ⟨w1, t1⟩ := along h
  have back := trace_rev (home_walk ft)
  rw [trace_home ft] at back
  refine ⟨_, ((home_walk fs).append w1).append (home_walk ft).rev, ?_⟩
  rw [trace_append ((home_walk fs).append w1), trace_append (home_walk fs), trace_home fs, t1]
  have back' : trace (resting false (shown t) : Piece V g → Bool) (rev t (home C σ t)) = [] := back
  rw [back', List.append_nil]
  rfl

/-- **A play that shows nothing new can be shrunk to waiting.** This holds for every circuit. If
two walks with the same ends never change the uncovered picture, then they can be deformed into each
other. In particular a closed walk of this kind can be deformed into waiting. -/
theorem quiet_walks (hl : Walk (Fits C out σ) s l t) (hm : Walk (Fits C out σ) s m t)
    (ql : ∀ u, u ∈ l → shown u = shown s) (qm : ∀ u, u ∈ m → shown u = shown s) :
    Deform (Fits C out σ) s l m := by
  have none : ∀ {s t x l}, Walk (Fits C out σ) s l t → shown s = x →
      (∀ u, u ∈ l → shown u = x) → trace s l = [] := by
    intro s t x l h
    induction h with
    | stay _ => exact fun _ _ => rfl
    | @step s a t l fs sa q ih =>
      intro hs hu
      have ha := hu a (List.mem_cons_self _ _)
      show crossing s a ++ trace a l = []
      rw [ih ha fun u hu' => hu u (List.mem_cons_of_mem _ hu'), List.append_nil]
      rcases crossing_kind fs q.first sa with ⟨h, _⟩ | ⟨e, _, o, h1, h2⟩
      · exact h
      · refine absurd ?_ o.1
        have same : source e = target e := by rw [h1, h2, hs, ha]
        obtain ⟨⟨x, y⟩, d⟩ := e
        cases d with
        | true => exact same
        | false => exact same.symm
  rw [same_trace hl hm, none hl rfl ql, none hm rfl qm]
  exact .refl _

end Lift

/-! ### Accepting both orders makes loops that the puzzle does not have -/

section Both

variable [Listed V] {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
variable {s t : Piece V g → Bool} {x y : V → Bool} {l : List (Piece V g → Bool)}

/-- The walk from `x` to `y` through the pair `(x, y)` and back through the pair `(y, x)`. -/
theorem round_trip (ne : x ≠ y) (h1 : Says C out σ x y) (h2 : Says C out σ y x) :
    ∃ l, Walk (Fits C out σ) (resting false x) l (resting false x) ∧
      trace (resting false x) l = [((x, y), true), ((y, x), true)] ∧
      ¬ Deform (Fits C out σ) (resting false x) l [] := by
  have w1 := forth_walk h1
  have w := w1.append (forth_walk h2)
  have tr : trace (resting false x : Piece V g → Bool) (forth C σ x y ++ forth C σ y x) =
      [((x, y), true), ((y, x), true)] := by
    rw [trace_append w1, trace_forth ne h1, trace_forth (fun e => ne e.symm) h2]
    rfl
  refine ⟨_, w, tr, ?_⟩
  intro d
  have h := (same_iff turn_turn).1 ((same_trace w (.stay w.first)).1 d)
  rw [tr] at h
  have e : reduce turn [(((x, y), true) : Crossing V), ((y, x), true)] =
      [((x, y), true), ((y, x), true)] := by
    show push turn _ (push turn _ []) = _
    exact push_keep (fun e => ne (congrArg (fun e => e.1.1) e).symm) []
  rw [e] at h
  exact absurd h (by simp [trace, reduce])

/-- **Accepting both orders makes a new loop.** Suppose that the circuit accepts two different
pictures `x` and `y` in both orders. Then there is a closed walk that goes from `x` to `y` through
one order and comes back through the other. It shows a move that is undone at once, but it cannot be
shrunk to waiting. -/
theorem both_orders (ne : x ≠ y) (h1 : Says C out σ x y) (h2 : Says C out σ y x) :
    ∃ l, Walk (Fits C out σ) (resting false x) l (resting false x) ∧
      solution shown (resting false x) l = [(x, y), (y, x)] ∧
      ¬ Deform (Fits C out σ) (resting false x) l [] := by
  obtain ⟨l, w, tr, no⟩ := round_trip ne h1 h2
  refine ⟨l, w, ?_, no⟩
  have e := solution_trace (pos := fun x => x) w
  rw [tr] at e
  refine e.trans ?_
  have m1 : moveOf (fun x => x) (((x, y), true) : Crossing V) = [(x, y)] :=
    if_neg fun e => ne e.symm
  have m2 : moveOf (fun x => x) (((y, x), true) : Crossing V) = [(y, x)] := if_neg ne
  rw [List.bind_cons, List.bind_cons, m1, m2]
  rfl

variable {Z : Puzzle P} {pos : (V → Bool) → P}

/-- **The machine of `machine_plays` has idle loops.** Its circuit accepts every two different
pictures of the same position, in both orders. So if some position has two pictures, then there is a
closed walk that never changes the reading and still cannot be shrunk to waiting. -/
theorem right_idles (right : Right C out σ pos Z) (ne : x ≠ y) (same : pos x = pos y) :
    ∃ l, Walk (Fits C out σ) (resting false x) l (resting false x) ∧
      solution (fun s => pos (shown s)) (resting false x) l = [] ∧
      ¬ Deform (Fits C out σ) (resting false x) l [] := by
  obtain ⟨l, w, tr, no⟩ := round_trip ne ((right x y ne).2 (Or.inl same))
    ((right y x fun e => ne e.symm).2 (Or.inl same.symm))
  refine ⟨l, w, ?_, no⟩
  rw [solution_trace w, tr]
  have m1 : moveOf pos (((x, y), true) : Crossing V) = [] := if_pos same.symm
  have m2 : moveOf pos (((y, x), true) : Crossing V) = [] := if_pos same
  rw [List.bind_cons, List.bind_cons, m1, m2]
  rfl

/-- **The machine of `machine_plays` is not exact.** Its circuit accepts every move in both orders.
So as soon as the puzzle has a move, the machine has a loop that the puzzle does not have. It plays
the puzzle in the sense of `Plays`, but it is not an exact machine. -/
theorem right_not_exact {d : Nat} (undo : Z.Undoable) (onto : ∀ p, ∃ x, pos x = p)
    (right : Right C out σ pos Z) {p q : P} (h : Z.move p q) :
    ¬ Exact (Fits C out σ) (fun s => pos (shown s)) Z d := by
  intro ex
  obtain ⟨x, hx⟩ := onto p
  obtain ⟨y, hy⟩ := onto q
  have pq : pos x ≠ pos y := by
    rw [hx, hy]
    exact fun e => Z.changes q (e ▸ h)
  have ne : x ≠ y := fun e => pq (congrArg pos e)
  have h1 := (right x y ne).2 (Or.inr (by rw [hx, hy]; exact h))
  have h2 := (right y x fun e => ne e.symm).2 (Or.inr (by rw [hx, hy]; exact undo _ _ h))
  obtain ⟨l, w, tr, no⟩ := round_trip ne h1 h2
  refine no ((ex.loops w (.stay w.first)).2 ?_)
  rw [solution_trace w, tr]
  have m1 : moveOf pos (((x, y), true) : Crossing V) = [(pos x, pos y)] :=
    if_neg fun e => pq e.symm
  have m2 : moveOf pos (((y, x), true) : Crossing V) = [(pos y, pos x)] := if_neg pq
  rw [List.bind_cons, List.bind_cons, m1, m2]
  exact .undo [] [] (pos x, pos y)

end Both

/-! ### Circuits that accept every move once exist and are small -/

section Circuits

variable {J : Type}

/-- Three more gates make the two constants. -/
theorem constants (C : Gates J g) {f : (J → Bool) → Bool} (h : C.Has f) :
    ∃ D : Gates J (g + 3), (∀ e, C.Has e → D.Has e) ∧ D.Has (fun _ => true) ∧
      D.Has (fun _ => false) := by
  obtain ⟨D1, k1, n1⟩ := grow C h h
  obtain ⟨D2, k2, n2⟩ := grow D1 (k1 _ h) n1
  obtain ⟨D3, k3, n3⟩ := grow D2 n2 n2
  refine ⟨D3, fun e he => k3 _ (k2 _ (k1 _ he)), ?_, ?_⟩
  · have e : (fun _ : J → Bool => true) = fun x => !(f x && !(f x && f x)) := by
      funext x
      cases f x <;> rfl
    rw [e]
    exact k3 _ n2
  · have e : (fun _ : J → Bool => false) =
        fun x => !(!(f x && !(f x && f x)) && !(f x && !(f x && f x))) := by
      funext x
      cases f x <;> rfl
    rw [e]
    exact n3

/-- Two more gates say whether both answers are yes. -/
theorem both (C : Gates J g) {f h : (J → Bool) → Bool} (hf : C.Has f) (hh : C.Has h) :
    ∃ D : Gates J (g + 2), (∀ e, C.Has e → D.Has e) ∧ D.Has fun x => f x && h x := by
  obtain ⟨D1, k1, n1⟩ := grow C hf hh
  obtain ⟨D2, k2, n2⟩ := grow D1 n1 n1
  refine ⟨D2, fun e he => k2 _ (k1 _ he), ?_⟩
  have e : (fun x => f x && h x) = fun x => !(!(f x && h x) && !(f x && h x)) := by
    funext x
    cases f x <;> cases h x <;> rfl
  rw [e]
  exact n2

/-- Two different pictures differ at some place of the full list. -/
theorem differ {x y : V → Bool} (ne : x ≠ y) : ∃ v, x v ≠ y v :=
  Classical.byContradiction fun h => ne (funext fun v =>
    Classical.byContradiction fun e => h ⟨v, e⟩)

/-- The order of the dictionary. At the first place of the list where the pictures differ, the
earlier one is off and the later one is on. -/
def less : List V → (V → Bool) → (V → Bool) → Bool
  | [], _, _ => false
  | v :: l, x, y => bif x v then y v && less l x y else y v || less l x y

theorem less_total : ∀ (l : List V) {x y : V → Bool} {v : V}, v ∈ l → x v ≠ y v →
    less l x y = true ∨ less l y x = true
  | [], _, _, _, h, _ => absurd h (List.not_mem_nil _)
  | u :: l, x, y, v, h, ne => by
    have ih : x u = y u → less l x y = true ∨ less l y x = true := by
      intro e
      rcases List.mem_cons.1 h with h | h
      · exact absurd (h ▸ e) ne
      · exact less_total l h ne
    unfold less
    revert ih
    cases x u <;> cases y u <;> simp

theorem less_once : ∀ (l : List V) {x y : V → Bool}, less l x y = true → less l y x = true → False
  | [], _, _, h, _ => Bool.noConfusion h
  | u :: l, x, y, h, h' => by
    have ih := @less_once l x y
    unfold less at h h'
    revert ih h h'
    cases x u <;> cases y u <;> simp

/-- The picture `x` agrees with the fixed picture `c` on the list. -/
def agree : List V → (V → Bool) → (V → Bool) → Bool
  | [], _, _ => true
  | v :: l, c, x => (bif c v then x v else !x v) && agree l c x

theorem agree_iff : ∀ (l : List V) {c x : V → Bool},
    agree l c x = true ↔ ∀ v, v ∈ l → x v = c v
  | [], _, _ => ⟨fun _ _ h => absurd h (List.not_mem_nil _), fun _ => rfl⟩
  | u :: l, c, x => by
    have ih := agree_iff l (c := c) (x := x)
    have e : (agree (u :: l) c x = true) ↔ x u = c u ∧ agree l c x = true := by
      show ((bif c u then x u else !x u) && agree l c x) = true ↔ _
      cases c u <;> cases x u <;> simp
    rw [e, ih]
    constructor
    · intro ⟨h1, h2⟩ v hv
      rcases List.mem_cons.1 hv with h | h
      · rw [h]; exact h1
      · exact h2 v h
    · intro h
      exact ⟨h u (List.mem_cons_self _ _), fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

/-- Five gates for every bit compare the two pictures. -/
theorem less_circuit : ∀ (l : List V) {g : Nat} (C : Gates (Input V S) g),
    C.Has (fun _ => false) → ∃ (g' : Nat) (D : Gates (Input V S) g'), g' = g + 5 * l.length ∧
      (∀ e, C.Has e → D.Has e) ∧
      D.Has fun z => less l (fun v => z (.inl (false, v))) (fun v => z (.inl (true, v)))
  | [], g, C, h => ⟨g, C, rfl, fun _ h => h, h⟩
  | v :: l, g, C, h => by
    obtain ⟨g1, D0, e0, k0, n0⟩ := less_circuit l C h
    have hx := has_input D0 (.inl (false, v))
    have hy := has_input D0 (.inl (true, v))
    obtain ⟨D1, k1, n1⟩ := grow D0 hx hy
    obtain ⟨D2, k2, n2⟩ := grow D1 n1 (k1 _ hy)
    obtain ⟨D3, k3, n3⟩ := grow D2 (k2 _ (k1 _ hx)) (k2 _ n1)
    obtain ⟨D4, k4, n4⟩ := grow D3 n3 (k3 _ (k2 _ (k1 _ n0)))
    obtain ⟨D5, k5, n5⟩ := grow D4 (k4 _ (k3 _ n2)) n4
    refine ⟨g1 + 1 + 1 + 1 + 1 + 1, D5, by rw [List.length_cons]; omega,
      fun e he => k5 _ (k4 _ (k3 _ (k2 _ (k1 _ (k0 _ he))))), ?_⟩
    refine Eq.mp (congrArg D5.Has (funext fun z => ?_)) n5
    show _ = bif z (.inl (false, v)) then z (.inl (true, v)) && less l _ _
      else z (.inl (true, v)) || less l _ _
    cases z (.inl (false, v)) <;> cases z (.inl (true, v)) <;>
      cases less l (fun v => z (.inl (false, v))) (fun v => z (.inl (true, v))) <;> rfl

/-- Three gates for every bit compare the first picture with a fixed one. -/
theorem agree_circuit (c : V → Bool) : ∀ (l : List V) {g : Nat} (C : Gates (Input V S) g),
    C.Has (fun _ => true) → ∃ (g' : Nat) (D : Gates (Input V S) g'), g' = g + 3 * l.length ∧
      (∀ e, C.Has e → D.Has e) ∧ D.Has fun z => agree l c (fun v => z (.inl (false, v)))
  | [], g, C, h => ⟨g, C, rfl, fun _ h => h, h⟩
  | v :: l, g, C, h => by
    obtain ⟨g1, D0, e0, k0, n0⟩ := agree_circuit c l C h
    have hx := has_input D0 (.inl (false, v))
    obtain ⟨D1, k1, n1⟩ := grow D0 hx hx
    have lit : D1.Has fun z => bif c v then z (.inl (false, v)) else !z (.inl (false, v)) := by
      cases c v with
      | true => exact k1 _ hx
      | false =>
        refine Eq.mp (congrArg D1.Has (funext fun z => ?_)) n1
        show _ = !z (.inl (false, v))
        cases z (.inl (false, v)) <;> rfl
    obtain ⟨D2, k2, n2⟩ := both D1 lit (k1 _ n0)
    exact ⟨g1 + 1 + 2, D2, by rw [List.length_cons]; omega, fun e he => k2 _ (k1 _ (k0 _ he)), n2⟩

/-- **A move circuit becomes tidy with few more gates.** A circuit answers three questions about two
pictures `x` and `y`: whether `x` shows a position (`a`), whether `y` shows one (`b`), and whether
they are joined by a move (`c`). With `8 size V + 11` more gates it says yes exactly in two cases.
Both show a position, they are joined by a move and `x` comes first in the dictionary. Or `x` is the
fixed picture `x0` and `y` shows no position. -/
theorem tidy_circuit [Listed V] (C : Gates (Input V S) g) {a b c : (Input V S → Bool) → Bool}
    (ha : C.Has a) (hb : C.Has b) (hc : C.Has c) (x0 : V → Bool) :
    ∃ (g' : Nat) (D : Gates (Input V S) g') (out : Input V S ⊕ Fin g'),
      g' = g + 8 * size V + 11 ∧ ∀ z, join z (D.value z) out =
        (a z && bif b z then
            c z && less Listed.all (fun v => z (.inl (false, v))) (fun v => z (.inl (true, v)))
          else agree Listed.all x0 (fun v => z (.inl (false, v)))) := by
  obtain ⟨D1, k1, t1, f1⟩ := constants C ha
  obtain ⟨g2, D2, e2, k2, n2⟩ := less_circuit Listed.all D1 f1
  obtain ⟨g3, D3, e3, k3, n3⟩ := agree_circuit x0 Listed.all D2 (k2 _ t1)
  obtain ⟨D4, k4, n4⟩ := both D3 (k3 _ (k2 _ (k1 _ hc))) (k3 _ n2)
  obtain ⟨D5, k5, n5⟩ := choose D4 (k4 _ (k3 _ (k2 _ (k1 _ hb)))) n4 (k4 _ n3)
  obtain ⟨D6, _, out, n6⟩ := both D5 (k5 _ (k4 _ (k3 _ (k2 _ (k1 _ ha))))) n5
  refine ⟨_, D6, out, ?_, n6⟩
  unfold size
  omega

/-- **A move circuit accepts every move once after few more gates.** With `5 size V + 5` more gates
a circuit says yes only when it said yes before and the first picture comes first in the
dictionary. -/
theorem once_circuit [Listed V] (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) :
    ∃ (g' : Nat) (D : Gates (Input V S) g') (out' : Input V S ⊕ Fin g'),
      g' = g + 5 * size V + 5 ∧ ∀ (σ : S → Bool) (x y : V → Bool),
        Says D out' σ x y ↔ Says C out σ x y ∧ less Listed.all x y = true := by
  have h : C.Has fun z => join z (C.value z) out := ⟨out, fun _ => rfl⟩
  obtain ⟨D1, k1, _, f1⟩ := constants C h
  obtain ⟨g2, D2, e2, k2, n2⟩ := less_circuit Listed.all D1 f1
  obtain ⟨D3, _, out', n3⟩ := both D2 (k2 _ (k1 _ h)) n2
  refine ⟨_, D3, out', by rw [e2]; unfold size; omega, fun σ x y => ?_⟩
  unfold Says
  rw [n3]
  show (_ && less Listed.all x y) = true ↔ _
  cases join (seen x y σ) (C.value (seen x y σ)) out <;> cases less Listed.all x y <;> simp

/-- Every function of finitely many inputs is computed by some circuit. -/
theorem every_function : ∀ (l : List J) {g : Nat} (C : Gates J g) (f : (J → Bool) → Bool),
    (∀ x y, (∀ j, j ∈ l → x j = y j) → f x = f y) → C.Has (fun _ => true) →
    C.Has (fun _ => false) → ∃ (g' : Nat) (D : Gates J g'), (∀ e, C.Has e → D.Has e) ∧ D.Has f
  | [], g, C, f, dep, yes, no => by
    refine ⟨g, C, fun _ h => h, ?_⟩
    have e : f = fun _ => f fun _ => false := funext fun x =>
      dep x _ fun _ h => absurd h (List.not_mem_nil _)
    rw [e]
    cases f fun _ => false
    · exact no
    · exact yes
  | j :: l, g, C, f, dep, yes, no => by
    have half : ∀ b : Bool, ∀ x y, (∀ i, i ∈ l → x i = y i) → f (put x j b) = f (put y j b) := by
      intro b x y h
      refine dep _ _ fun i hi => ?_
      by_cases c : i = j
      · rw [c, put_same, put_same]
      · rw [put_other x b c, put_other y b c]
        exact h i ((List.mem_cons.1 hi).resolve_left c)
    obtain ⟨g0, D0, k0, n0⟩ := every_function l C (fun x => f (put x j false)) (half false) yes no
    obtain ⟨g1, D1, k1, n1⟩ := every_function l D0 (fun x => f (put x j true)) (half true)
      (k0 _ yes) (k0 _ no)
    obtain ⟨D2, k2, n2⟩ := choose D1 (has_input D1 j) n1 (k1 _ n0)
    refine ⟨_, D2, fun e he => k2 _ (k1 _ (k0 _ he)), ?_⟩
    refine Eq.mp (congrArg D2.Has (funext fun x => ?_)) n2
    have same : ∀ b, x j = b → put x j b = x := by
      intro b hb
      funext i
      by_cases c : i = j
      · rw [c, put_same, hb]
      · exact put_other x b c
    cases h : x j with
    | true => rw [cond_true, same true h]
    | false => rw [cond_false, same false h]

open Classical in
/-- **Every puzzle on pictures has a circuit that accepts each move once.** The positions of the
puzzle are all pictures on some collection of bits that is not empty, and every move can be undone.
Then some circuit accepts every move in exactly one of the two orders and accepts no other pair of
different pictures. -/
theorem once_exists [Listed V] (v : V) (Z : Puzzle (V → Bool)) (undo : Z.Undoable) :
    ∃ (g : Nat) (C : Gates (Input V Empty) g) (out : Input V Empty ⊕ Fin g), ∀ x y, x ≠ y →
      (Z.move x y ↔ Says C out (fun e => e.elim) x y ∨ Says C out (fun e => e.elim) y x) ∧
      ¬ (Says C out (fun e => e.elim) x y ∧ Says C out (fun e => e.elim) y x) := by
  obtain ⟨C0, _, yes, no⟩ := constants (Gates.none : Gates (Input V Empty) 0)
    (has_input _ (.inl (false, v)))
  let f : (Input V Empty → Bool) → Bool := fun z =>
    decide (Z.move (fun v => z (.inl (false, v))) (fun v => z (.inl (true, v)))) &&
      less Listed.all (fun v => z (.inl (false, v))) (fun v => z (.inl (true, v)))
  have map : ∀ {A B : Type} {f : A → B} {l : List A} {a : A}, a ∈ l → f a ∈ l.map f :=
    fun h => List.mem_map.2 ⟨_, h, rfl⟩
  obtain ⟨g, C, _, out, h⟩ := every_function
    (Listed.all.map (fun v => .inl (false, v)) ++ Listed.all.map (fun v => .inl (true, v))) C0 f
    (by
      intro z z' same
      have e1 : (fun v => z (.inl (false, v))) = fun v => z' (.inl (false, v)) := funext fun v =>
        same _ (List.mem_append.2 (Or.inl (map (Listed.complete v))))
      have e2 : (fun v => z (.inl (true, v))) = fun v => z' (.inl (true, v)) := funext fun v =>
        same _ (List.mem_append.2 (Or.inr (map (Listed.complete v))))
      show (decide (Z.move _ _) && less _ _ _) = (decide (Z.move _ _) && less _ _ _)
      rw [e1, e2]) yes no
  refine ⟨g, C, out, ?_⟩
  have says : ∀ x y, Says C out (fun e => e.elim) x y ↔
      Z.move x y ∧ less Listed.all x y = true := by
    intro x y
    unfold Says
    rw [h]
    show (decide (Z.move x y) && less Listed.all x y) = true ↔ _
    by_cases m : Z.move x y
    · simp [m]
    · simp [m]
  intro x y ne
  rw [says, says]
  refine ⟨⟨fun m => ?_, fun h => ?_⟩, fun h => less_once _ h.1.2 h.2.2⟩
  · obtain ⟨v, hv⟩ := differ ne
    rcases less_total Listed.all (Listed.complete v) hv with l | l
    · exact Or.inl ⟨m, l⟩
    · exact Or.inr ⟨undo _ _ m, l⟩
  · rcases h with h | h
    · exact h.1
    · exact undo _ _ h.1

end Circuits

/-! ### Small exact machines -/

open Classical in
/-- The position that a picture shows. It is the position whose main picture it is, or `start` when
it is no main picture. -/
noncomputable def position (main : P → V → Bool) (start : P) (x : V → Bool) : P :=
  if h : ∃ p, x = main p then Classical.choose h else start

theorem position_main {main : P → V → Bool} (inj : ∀ p q, main p = main q → p = q) (start p : P) :
    position main start (main p) = p := by
  have h : ∃ q, main p = main q := ⟨p, rfl⟩
  unfold position
  rw [dif_pos h]
  exact (inj _ _ (Classical.choose_spec h)).symm

theorem position_other {main : P → V → Bool} {x : V → Bool} (start : P) (h : ¬ ∃ p, x = main p) :
    position main start x = start := dif_neg h

/-- **An exact machine from a move circuit.** Positions are shown by pictures, and some pictures
may show no position. The wires `a`, `b` and `c` of a circuit tell of two pictures whether the
first shows a position, whether the second shows a position, and whether the two positions are
joined by a move. Then `8 size V + 11` more gates give a circuit whose machine has exactly the
solutions and the loops of the puzzle. The new circuit does not depend on the puzzle or on the
switches. -/
theorem exact_circuit [Listed V] (main : P → V → Bool) (inj : ∀ p q, main p = main q → p = q)
    (start : P) (C : Gates (Input V S) g) (a b c : Input V S ⊕ Fin g) :
    ∃ (g' : Nat) (D : Gates (Input V S) g') (out : Input V S ⊕ Fin g'),
      g' = g + 8 * size V + 11 ∧ ∀ (Z : Puzzle P) (σ : S → Bool), Z.Undoable →
        (∀ x y, Says C a σ x y ↔ ∃ p, x = main p) → (∀ x y, Says C b σ x y ↔ ∃ p, y = main p) →
        (∀ p q, p ≠ q → (Says C c σ (main p) (main q) ↔ Z.move p q)) →
        Exact (Fits D out σ) (fun s => position main start (shown s)) Z
          (104 * size V + 12 * g + 144) := by
  obtain ⟨g', D, out, hg, hD⟩ := tidy_circuit C (a := fun z => join z (C.value z) a)
    (b := fun z => join z (C.value z) b) (c := fun z => join z (C.value z) c)
    ⟨a, fun _ => rfl⟩ ⟨b, fun _ => rfl⟩ ⟨c, fun _ => rfl⟩ (main start)
  refine ⟨g', D, out, hg, ?_⟩
  intro Z σ undo ha hb hc
  have pm := position_main inj start
  have T : Tidy D out σ (position main start) main Z
      (fun p q => Z.move p q ∧ less Listed.all (main p) (main q) = true) := by
    refine ⟨?_, ?_, pm, ?_⟩
    · intro p q
      constructor
      · intro h
        have pq : p ≠ q := fun e => Z.changes p (by rw [← e] at h; exact h)
        obtain ⟨v, hv⟩ := differ fun e => pq (inj p q e)
        rcases less_total Listed.all (Listed.complete v) hv with l | l
        · exact Or.inl ⟨h, l⟩
        · exact Or.inr ⟨undo _ _ h, l⟩
      · intro h
        rcases h with h | h
        · exact h.1
        · exact undo _ _ h.1
    · intro p q h h'
      exact less_once _ h.2 h'.2
    · intro x y ne
      have formula : Says D out σ x y ↔ Says C a σ x y ∧
          ((Says C b σ x y ∧ Says C c σ x y ∧ less Listed.all x y = true) ∨
            (¬ Says C b σ x y ∧ agree Listed.all (main start) x = true)) := by
        unfold Says
        rw [hD]
        show (_ && bif _ then _ && less Listed.all x y else agree Listed.all (main start) x) =
          true ↔ _
        cases join (seen x y σ) (C.value (seen x y σ)) a <;>
          cases join (seen x y σ) (C.value (seen x y σ)) b <;>
          cases join (seen x y σ) (C.value (seen x y σ)) c <;>
          cases less Listed.all x y <;> cases agree Listed.all (main start) x <;> simp
      rw [formula, ha, hb]
      constructor
      · intro ⟨⟨p, hp⟩, h⟩
        rcases h with ⟨⟨q, hq⟩, hm, hl⟩ | ⟨hn, hs⟩
        · left
          have pq : p ≠ q := fun e => ne (by rw [hp, hq, e])
          rw [hp, hq] at hm hl ⊢
          rw [pm, pm]
          exact ⟨rfl, rfl, (hc p q pq).1 hm, hl⟩
        · right
          rw [position_other start hn]
          exact funext fun v => (agree_iff _).1 hs v (Listed.complete v)
      · intro h
        rcases h with ⟨hx, hy, hm, hl⟩ | hx
        · refine ⟨⟨_, hx⟩, Or.inl ⟨⟨_, hy⟩, ?_, ?_⟩⟩
          · have pq : position main start x ≠ position main start y := fun e =>
              ne (hx.trans ((congrArg main e).trans hy.symm))
            have h := (hc _ _ pq).2 hm
            rw [← hx, ← hy] at h
            exact h
          · rw [← hx, ← hy] at hl
            exact hl
        · refine ⟨⟨_, hx⟩, Or.inr ?_⟩
          have hn : ¬ ∃ q, y = main q := by
            intro ⟨q, hq⟩
            rw [hq, pm] at hx
            exact ne (hx.trans hq.symm)
          refine ⟨hn, (agree_iff _).2 fun v _ => ?_⟩
          rw [position_other start hn] at hx
          exact congrFun hx v
  have e : 2 * (4 * size V + 6 * g' + 6) = 104 * size V + 12 * g + 144 := by rw [hg]; omega
  have ex := T.exact
  rw [e] at ex
  exact ex

/-- Without switches the rules of `UniversalPuzzle.lean` name only pieces. -/
theorem plain_rules [Listed V] (C : Gates (Input V Empty) g) (out : Input V Empty ⊕ Fin g) :
    ∃ F : List (Rule (Piece V g)), Short F ∧ F.length = 10 * size V + 7 * g + 3 ∧
      Meets F = Fits C out fun e => e.elim := by
  let drop : Empty ⊕ Piece V g → Piece V g := fun i =>
    match i with
    | .inl e => e.elim
    | .inr i => i
  refine ⟨(rules C out).map fun c => c.map fun l => (drop l.1, l.2), ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    rw [← e, List.length_map]
    exact rules_short C out d hd
  · rw [List.length_map, rules_count]
  · funext s
    apply propext
    rw [← rules_iff]
    have reads : ∀ i, s (drop i) = join (fun e : Empty => e.elim) s i := fun i => by
      cases i with
      | inl e => exact e.elim
      | inr i => rfl
    constructor
    · intro all c hc
      obtain ⟨l, hl, e⟩ := all _ (List.mem_map.2 ⟨c, hc, rfl⟩)
      obtain ⟨m, hm, e'⟩ := List.mem_map.1 hl
      refine ⟨m, hm, ?_⟩
      rw [← e'] at e
      exact (reads m.1).symm.trans e
    · intro all c hc
      obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
      obtain ⟨m, hm, e'⟩ := all d hd
      refine ⟨(drop m.1, m.2), ?_, (reads m.1).trans e'⟩
      rw [← e]
      exact List.mem_map.2 ⟨m, hm, rfl⟩

/-- **A small exact machine for every puzzle with a small move circuit.** The positions of a puzzle
are shown by pictures of `size V` bits. Some pictures may show no position. A circuit of `g` NAND
gates tells of any two pictures whether the first shows a position, whether the second does, and
whether the two positions are joined by a move. Every move can be undone. Then a machine of
`28 size V + 3 g + 37` two-position pieces and `66 size V + 7 g + 80` rules that name at most three
pieces each has exactly the solutions and exactly the loops of the puzzle. -/
theorem small_exact [Listed V] {Z : Puzzle P} (undo : Z.Undoable) (start : P)
    (main : P → V → Bool) (inj : ∀ p q, main p = main q → p = q)
    (C : Gates (Input V Empty) g) (a b c : Input V Empty ⊕ Fin g)
    (ha : ∀ x y, Says C a (fun e => e.elim) x y ↔ ∃ p, x = main p)
    (hb : ∀ x y, Says C b (fun e => e.elim) x y ↔ ∃ p, y = main p)
    (hc : ∀ p q, p ≠ q → (Says C c (fun e => e.elim) (main p) (main q) ↔ Z.move p q)) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P),
      Short F ∧ F.length = 66 * size V + 7 * g + 80 ∧ size K = 28 * size V + 3 * g + 37 ∧
      Exact (Meets F) read Z (104 * size V + 12 * g + 144) := by
  obtain ⟨g', D, out, hg, ex⟩ := exact_circuit main inj start C a b c
  obtain ⟨F, short, len, same⟩ := plain_rules D out
  refine ⟨Piece V g', inferInstance, F, fun s => position main start (shown s), short, ?_, ?_, ?_⟩
  · rw [len, hg]; omega
  · rw [size_piece, hg]; omega
  · rw [same]
    exact ex Z _ undo ha hb hc

/-- **A small exact machine for puzzles on pictures.** Every picture of `size V` bits shows a
position of its own. Take any circuit of `g` gates as in `small_machine`. It tells of any two
different pictures whether they are joined by a move. Every move can be undone. Then a machine of
`19 size V + 3 g + 19` two-position pieces and `45 size V + 7 g + 38` rules that name at most three
pieces each has exactly the solutions and exactly the loops of the puzzle. -/
theorem small_exact_pictures [Listed V] {Z : Puzzle P} (undo : Z.Undoable)
    {pos : (V → Bool) → P} (onto : ∀ p, ∃ x, pos x = p) (inj : ∀ x y, pos x = pos y → x = y)
    (C : Gates (Input V Empty) g) (out : Input V Empty ⊕ Fin g)
    (right : Right C out (fun e => e.elim) pos Z) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P),
      Short F ∧ F.length = 45 * size V + 7 * g + 38 ∧ size K = 19 * size V + 3 * g + 19 ∧
      Exact (Meets F) read Z (68 * size V + 12 * g + 72) := by
  obtain ⟨g', D, out', hg, says⟩ := once_circuit C out
  obtain ⟨F, short, len, same⟩ := plain_rules D out'
  refine ⟨Piece V g', inferInstance, F, fun s => pos (shown s), short, ?_, ?_, ?_⟩
  · rw [len, hg]; omega
  · rw [size_piece, hg]; omega
  · have e : 2 * (4 * size V + 6 * g' + 6) = 68 * size V + 12 * g + 72 := by rw [hg]; omega
    rw [same, ← e]
    refine exact_of_once onto inj fun x y ne => ?_
    have move : ∀ {x y}, x ≠ y → (Says C out (fun e => e.elim) x y ↔ Z.move (pos x) (pos y)) := by
      intro x y ne
      rw [right x y ne]
      exact ⟨fun h => h.resolve_left fun e => ne (inj _ _ e), Or.inr⟩
    rw [says, says, move ne, move fun e => ne e.symm]
    refine ⟨⟨fun m => ?_, fun h => ?_⟩, fun h => less_once _ h.1.2 h.2.2⟩
    · obtain ⟨v, hv⟩ := differ ne
      rcases less_total Listed.all (Listed.complete v) hv with l | l
      · exact Or.inl ⟨m, l⟩
      · exact Or.inr ⟨undo _ _ m, l⟩
    · rcases h with h | h
      · exact h.1
      · exact undo _ _ h.1

/-! ### One box for all puzzles, with exactly their loops -/

section Lamps

open Classical in
/-- The picture in which only the lamp `p` is on. -/
noncomputable def only (p : P) : P → Bool := fun q => decide (q = p)

/-- All lamps of the list are off. -/
def off : List P → (P → Bool) → Bool
  | [], _ => true
  | p :: l, x => !x p && off l x

/-- Exactly one lamp of the list is on. -/
def one : List P → (P → Bool) → Bool
  | [], _ => false
  | p :: l, x => bif x p then off l x else one l x

open Classical in
theorem only_iff {p q : P} : only p q = true ↔ q = p := by
  unfold only
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem only_self (p : P) : only p p = true := only_iff.2 rfl

theorem only_ne {p q : P} (h : q ≠ p) : only p q = false := by
  cases e : only p q with
  | false => rfl
  | true => exact absurd (only_iff.1 e) h

theorem only_inj (p q : P) (h : only p = only q) : p = q :=
  only_iff.1 ((congrFun h p).symm.trans (only_self p))

theorem off_iff : ∀ (l : List P) {x : P → Bool}, off l x = true ↔ ∀ p, p ∈ l → x p = false
  | [], _ => ⟨fun _ _ h => absurd h (List.not_mem_nil _), fun _ => rfl⟩
  | p :: l, x => by
    have ih := off_iff l (x := x)
    have e : off (p :: l) x = true ↔ x p = false ∧ off l x = true := by
      show (!x p && off l x) = true ↔ _
      cases x p <;> simp
    rw [e, ih]
    constructor
    · intro ⟨h1, h2⟩ q hq
      rcases List.mem_cons.1 hq with h | h
      · rw [h]; exact h1
      · exact h2 q h
    · intro h
      exact ⟨h p (List.mem_cons_self _ _), fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem one_iff : ∀ (l : List P) {x : P → Bool}, l.Nodup →
    (one l x = true ↔ ∃ p, p ∈ l ∧ ∀ q, q ∈ l → x q = only p q)
  | [], _, _ => ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => absurd h (List.not_mem_nil _)⟩
  | p :: l, x, nd => by
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.1 nd
    have ih := one_iff l (x := x) nd'
    show (bif x p then off l x else one l x) = true ↔ _
    cases h : x p with
    | true =>
      rw [cond_true, off_iff]
      constructor
      · intro all
        refine ⟨p, List.mem_cons_self _ _, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with e | e
        · rw [e, h, only_self]
        · rw [all q e, only_ne fun c : q = p => fresh (c ▸ e)]
      · intro ⟨r, _, all⟩ q hq
        have e : p = r := only_iff.1 ((all p (List.mem_cons_self _ _)).symm.trans h)
        rw [all q (List.mem_cons_of_mem _ hq), ← e]
        exact only_ne fun c : q = p => fresh (c ▸ hq)
    | false =>
      rw [cond_false, ih]
      constructor
      · intro ⟨r, hr, all⟩
        refine ⟨r, List.mem_cons_of_mem _ hr, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with e | e
        · rw [e, h, only_ne fun c : p = r => fresh (c ▸ hr)]
        · exact all q e
      · intro ⟨r, hr, all⟩
        have ne : p ≠ r := by
          intro c
          rw [all p (List.mem_cons_self _ _), c, only_self] at h
          exact Bool.noConfusion h
        exact ⟨r, (List.mem_cons.1 hr).resolve_left fun e => ne e.symm,
          fun q hq => all q (List.mem_cons_of_mem _ hq)⟩

/-- When the list names every position once, exactly one lamp is on just for the main pictures. -/
theorem one_only [Listed P] (nodup : (Listed.all : List P).Nodup) {x : P → Bool} :
    one Listed.all x = true ↔ ∃ p, x = only p := by
  rw [one_iff _ nodup]
  constructor
  · intro ⟨p, _, h⟩
    exact ⟨p, funext fun q => h q (Listed.complete q)⟩
  · intro ⟨p, h⟩
    exact ⟨p, Listed.complete p, fun q _ => congrFun h q⟩

theorem lead_only (d p : P) : ∀ l : List P, p ∈ l → lead d (only p) l = p
  | [], h => absurd h (List.not_mem_nil _)
  | q :: l, h => by
    show (bif only p q then q else lead d (only p) l) = p
    by_cases e : q = p
    · rw [only_iff.2 e, cond_true, e]
    · rw [only_ne e, cond_false]
      exact lead_only d p l ((List.mem_cons.1 h).resolve_left fun c => e c.symm)

/-- Six gates for every lamp tell whether exactly one lamp of a picture is on. -/
theorem one_circuit (c : Bool) : ∀ (l : List P) {g : Nat} (C : Gates (Input P S) g),
    C.Has (fun _ => true) → C.Has (fun _ => false) →
    ∃ (g' : Nat) (D : Gates (Input P S) g'), g' = g + 6 * l.length ∧ (∀ e, C.Has e → D.Has e) ∧
      (D.Has fun z => off l (fun q => z (.inl (c, q)))) ∧
      D.Has fun z => one l (fun q => z (.inl (c, q)))
  | [], g, C, ht, hf => ⟨g, C, rfl, fun _ h => h, ht, hf⟩
  | p :: l, g, C, ht, hf => by
    obtain ⟨g1, D0, e0, k0, n0, m0⟩ := one_circuit c l C ht hf
    have hx := has_input D0 (.inl (c, p))
    obtain ⟨D1, k1, n1⟩ := grow D0 hx hx
    obtain ⟨D2, k2, n2⟩ := grow D1 n1 (k1 _ n0)
    obtain ⟨D3, k3, n3⟩ := grow D2 n2 n2
    obtain ⟨D4, k4, n4⟩ := grow D3 (k3 _ (k2 _ (k1 _ hx))) (k3 _ (k2 _ (k1 _ n0)))
    obtain ⟨D5, k5, n5⟩ := grow D4 (k4 _ (k3 _ (k2 _ n1))) (k4 _ (k3 _ (k2 _ (k1 _ m0))))
    obtain ⟨D6, k6, n6⟩ := grow D5 (k5 _ n4) n5
    refine ⟨g1 + 1 + 1 + 1 + 1 + 1 + 1, D6, by rw [List.length_cons]; omega,
      fun e he => k6 _ (k5 _ (k4 _ (k3 _ (k2 _ (k1 _ (k0 _ he)))))), ?_, ?_⟩
    · refine Eq.mp (congrArg D6.Has (funext fun z => ?_)) (k6 _ (k5 _ (k4 _ n3)))
      show _ = (!z (.inl (c, p)) && off l _)
      cases z (.inl (c, p)) <;> cases off l (fun q => z (.inl (c, q))) <;> rfl
    · refine Eq.mp (congrArg D6.Has (funext fun z => ?_)) n6
      show _ = bif z (.inl (c, p)) then off l _ else one l _
      cases z (.inl (c, p)) <;> cases off l (fun q => z (.inl (c, q))) <;>
        cases one l (fun q => z (.inl (c, q))) <;> rfl

/-- The circuit of the box. Two wires tell for each picture whether exactly one lamp is on. A third
wire looks up the entry of the two leading lamps in a table. -/
theorem lamps [Listed P] (start : P) (C : Gates (Input P S) g)
    {e : P → P → (Input P S → Bool) → Bool} (he : ∀ p q, C.Has (e p q)) :
    ∃ (g' : Nat) (D : Gates (Input P S) g') (a b c : Input P S ⊕ Fin g'),
      g' = g + 4 * (size P * size P) + 20 * size P + 3 ∧
      (∀ z, join z (D.value z) a = one Listed.all (fun q => z (.inl (false, q)))) ∧
      (∀ z, join z (D.value z) b = one Listed.all (fun q => z (.inl (true, q)))) ∧
      ∀ z, join z (D.value z) c = e (lead start (fun q => z (.inl (false, q))) Listed.all)
        (lead start (fun q => z (.inl (true, q))) Listed.all) z := by
  obtain ⟨D1, k1, t1, f1⟩ := constants C (has_input C (.inl (false, start)))
  obtain ⟨g2, D2, e2, k2, _, m2⟩ := one_circuit false Listed.all D1 t1 f1
  obtain ⟨g3, D3, e3, k3, _, m3⟩ := one_circuit true Listed.all D2 (k2 _ t1) (k2 _ f1)
  obtain ⟨g4, D4, e4, k4, c, hc⟩ := table start Listed.all Listed.all D3
    fun p q => k3 _ (k2 _ (k1 _ (he p q)))
  obtain ⟨a, ha⟩ := k4 _ (k3 _ m2)
  obtain ⟨b, hb⟩ := k4 _ m3
  refine ⟨g4, D4, a, b, c, ?_, ha, hb, hc⟩
  have h : g4 = g3 + 4 * size P + size P * (4 * size P + 4) := e4
  have h2 : g2 = g + 3 + 6 * size P := e2
  have h3 : g3 = g2 + 6 * size P := e3
  rw [h, h3, h2, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (size P) 4, Nat.mul_assoc]
  omega

/-- **One box has the solutions and the loops of every puzzle.** Fix a collection of `N` positions,
each named once. There is one box with a switch for every ordered pair of positions, with
`12 N² + 88 N + 46` further two-position pieces and `28 N² + 206 N + 101` rules that name at most
three pieces each. Take any puzzle on these positions whose moves can be undone, and put the switch
of every pair on or off according to whether the puzzle has this move. From then on the box has
exactly the solutions and exactly the loops of this puzzle. -/
theorem one_box_exact (P : Type) [Listed P] (nodup : (Listed.all : List P).Nodup) (start : P) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule ((P × P) ⊕ K))) (read : (K → Bool) → P),
      Short F ∧ F.length = 28 * (size P * size P) + 206 * size P + 101 ∧
      size K = 12 * (size P * size P) + 88 * size P + 46 ∧
      ∀ (Z : Puzzle P) (σ : P × P → Bool), Z.Undoable → (∀ p q, σ (p, q) = true ↔ Z.move p q) →
        Exact (Setting F σ) read Z (48 * (size P * size P) + 344 * size P + 180) := by
  obtain ⟨g, C, a, b, c, hg, ha, hb, hc⟩ := lamps (S := P × P) start Gates.none
    (e := fun p q z => z (.inr (p, q))) fun p q => has_input _ _
  obtain ⟨g', D, out, hg', ex⟩ := exact_circuit only only_inj start C a b c
  refine ⟨Piece P g', inferInstance, rules D out, fun s => position only start (shown s),
    rules_short D out, ?_, ?_, ?_⟩
  · rw [rules_count, hg', hg]; omega
  · rw [size_piece, hg', hg]; omega
  · intro Z σ undo set
    rw [setting_eq]
    have h := ex Z σ undo ?_ ?_ ?_
    · have e : 104 * size P + 12 * g + 144 =
          48 * (size P * size P) + 344 * size P + 180 := by rw [hg]; omega
      rw [e] at h
      exact h
    · intro x y
      unfold Says
      rw [ha]
      exact one_only nodup
    · intro x y
      unfold Says
      rw [hb]
      exact one_only nodup
    · intro p q _
      unfold Says
      rw [hc]
      show σ (lead start (only p) Listed.all, lead start (only q) Listed.all) = true ↔ _
      rw [lead_only start p _ (Listed.complete p), lead_only start q _ (Listed.complete q)]
      exact set p q

/-- Every list can be replaced by one without repetitions. -/
theorem without_repeats : ∀ l : List P, ∃ l' : List P, l'.Nodup ∧ ∀ p, p ∈ l → p ∈ l'
  | [] => ⟨[], List.nodup_nil, fun _ h => h⟩
  | p :: l => by
    obtain ⟨l', nd, all⟩ := without_repeats l
    by_cases h : p ∈ l'
    · refine ⟨l', nd, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with e | e
      · rw [e]; exact h
      · exact all q e
    · refine ⟨p :: l', List.nodup_cons.2 ⟨h, nd⟩, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with e | e
      · rw [e]; exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (all q e)

open Classical in
/-- **Exactly the puzzles whose moves can be undone are exact machines.** Take any puzzle with
finitely many positions. If its moves can be undone, there is a machine of two-position pieces with
rules that name at most three pieces each that has exactly the solutions and exactly the loops of
the puzzle. If some move cannot be undone, there is no such machine. -/
theorem exact_iff_undoable (P : Type) [Listed P] (start : P) (Z : Puzzle P) :
    Z.Undoable ↔ ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P) (d : Nat),
      Short F ∧ Exact (Meets F) read Z d := by
  constructor
  · intro undo
    obtain ⟨l, nodup, all⟩ := without_repeats (Listed.all : List P)
    have full : ∀ p, p ∈ l := fun p => all p (Listed.complete p)
    let named : Listed P := ⟨l, full⟩
    obtain ⟨C, _, yes, no⟩ := constants (Gates.none : Gates (Input P Empty) 0)
      (has_input _ (.inl (false, start)))
    have entries : ∀ p q : P, C.Has fun _ => decide (Z.move p q) := by
      intro p q
      cases decide (Z.move p q)
      · exact no
      · exact yes
    obtain ⟨g, D, a, b, c, _, ha, hb, hc⟩ := @lamps P Empty 3 named start C _ entries
    obtain ⟨K, lk, F, read, short, _, _, ex⟩ := @small_exact P P g named Z undo start only only_inj
      D a b c
      (fun x y => by unfold Says; rw [ha]; exact @one_only P named nodup _)
      (fun x y => by unfold Says; rw [hb]; exact @one_only P named nodup _)
      (fun p q _ => by
        unfold Says
        rw [hc]
        show decide (Z.move (lead start (only p) l) (lead start (only q) l)) = true ↔ _
        rw [lead_only start p l (full p), lead_only start q l (full q)]
        exact ⟨of_decide_eq_true, decide_eq_true⟩)
    exact ⟨K, lk, F, read, _, short, ex⟩
  · intro ⟨_, _, _, _, _, _, ex⟩
    exact undoable_of_plays ex.plays

end Lamps

end NoIdleLoops

#print axioms NoIdleLoops.same_trace
#print axioms NoIdleLoops.every_chain
#print axioms NoIdleLoops.quiet_walks
#print axioms NoIdleLoops.both_orders
#print axioms NoIdleLoops.right_idles
#print axioms NoIdleLoops.right_not_exact
#print axioms NoIdleLoops.exact_of_once
#print axioms NoIdleLoops.Exact.plays
#print axioms NoIdleLoops.Exact.shorten
#print axioms NoIdleLoops.once_exists
#print axioms NoIdleLoops.small_exact_pictures
#print axioms NoIdleLoops.small_exact
#print axioms NoIdleLoops.one_box_exact
#print axioms NoIdleLoops.exact_iff_undoable
