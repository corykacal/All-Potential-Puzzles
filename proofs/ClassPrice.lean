/-!
# The shortest solution of every class, read from the shape of the space

This is a grid version of Theorems 1 and 2, parts (i) to (iv), of
research/unified/unreviewed/A1.md. That note is a draft which nobody has reviewed yet.

A puzzle has states and commands. A command may be possible in some states only,
and it can always be undone. A solution from v to w is a word, which is a list of
commands and undone commands that leads from the state v to the state w. Some
words that return to their start are filled in. They count as doing nothing. For
two commands a and b that do not disturb each other, "a, b, undo a, undo b" is
such a word. Two solutions are in the same class if one can be changed into the
other by inserting or deleting a command with its reverse, or a filled word.

From these rules we build a space. Every state is a point and every command is an
edge. On every filled word stands a tower made of grid squares, and a cap with an
apex closes its top ring. A walk in this space costs 1 for every unit step. The
step between the top ring and the apex has a price of its own, which may be 0. A
walk may turn around anywhere, climb towers and cross caps.

What is proved. The comments in the file use the same letters.

(a) Every walk gives a solution. A walk from v to w is decoded to a word. The
    word is possible from v and leads to w. The walk can be deformed into the
    walk that plays the word.
    See `decode_legal` and `decode_same`.
(b) If the towers are high enough, the word has at most as many commands as the
    walk costs. Parts (a) and (b) stay true when neighbours that undo each other
    are removed from the word.
    See `decode_price` and `decode_reduced`.
(c) Every solution is played by a walk. The walk costs exactly 1 for each command,
    and it is decoded to the same word.
    See `play_exact`.
(d) Two walks from v to w can be deformed into each other exactly when their words
    are in the same class. So if the towers are high enough, the cheapest walk of
    every class costs exactly as much as the shortest solution in it has commands.
    The same is true for the cheapest walk and the shortest solution of all classes
    together.
    See `play_same_iff`, `decode_same_iff`, `class_budget`, `class_price`,
    `word_price` and `shortest_price`.
(e) The state does not have to be seen. It is enough to see which command is used,
    which tower the walk is on, and where on the tower it is. This label reading
    gives the word and the price. Two walks with the same label reading have the
    same word and the same price, even if they start at different states, and the
    word is right for both.
    See `controller`, `same_label` and `label_play`.

Machines. A machine may have many poses over one point of the space. Each of its
moves is read as one step or as no step. Every step can be performed, and every
pose can be brought to a chosen seat by moves that are not noticed. Then (a) to (e)
hold for all plays from a pose over v to a pose over w. Different states have
different seats, and the label reading shows the same at all of them.
See `Machine.play_word`, `Machine.play_word_reduced`, `Machine.word_play`,
`Machine.alike_iff`, `Machine.alike_price`, `Machine.play_controller`,
`Machine.seat_inj` and `Machine.seat_label`.

Here two plays count as alike if their readings can be deformed into each other. To
compare deformations of the machine itself, we have to know more about the moves
that are not noticed. `Machine.Fibred` lists these facts. They are exactly what is
needed. With them, part (d) holds for the classes of the machine itself.
See `Machine.fibred_iff`, `Machine.Fibred.class_iff` and
`Machine.Fibred.class_price`.

Examples and limits.

* Two commands that do not disturb each other. If their square is filled, the two
  orders are one class, and the cheapest walk in the class of "a, b, undo a" costs 1.
  If the square is left open, the orders are two classes, and that walk costs 3.
  See `square_orders` and `square_prices`.
* Every set of rules has a machine that meets all demands. It is only a table of
  poses and moves with one hidden switch. It is not a solid object.
  See `switch_fibred`.
* A loose wheel meets the demands on a machine, but not the extra facts. Turning it
  once and doing nothing have the same reading, but they cannot be deformed into each
  other. So the extra facts cannot be left out.
  See `loose_plays`.
* The height condition cannot be weakened. Take states in a circle and one tower on
  the whole circle. If the tower is too low, the way over the apex is a real shortcut.
  See `height_exact`.

Why it is true. Below the cap, a walk can be dropped straight down to the boundary
of the tower. This never costs more. A walk that has been at the apex has paid for
the way up and the way down. In a high tower this is at least as much as the
shorter way around the boundary.

What is needed.

* A command and its reverse undo each other. So a command never leads from two
  states to the same state. If one of your commands does, give each of its edges a
  name of its own. Parts (a) to (d) then hold, but the label reading in (e) will show
  the state.
* A filled word has at least one command. It is filled in only where it is possible
  and returns to its start. Not every such place has to be filled in.
* Only for the prices in (b) and (d), every tower is high enough. Its boundary has at
  most 4 * (height + price of the step to the apex) + 1 commands. This is
  `Rules.Tall`. A height of a quarter of the boundary is enough.

There may be infinitely many states, commands and filled words.

What is not covered. These parts of Theorems 1 and 2 of A1 are missing.

* The machines as solid objects. A1 says that four loose parts are enough for
  Theorem 1 and six for Theorem 2. Nothing is built here. The theorems start from a
  machine that meets the demands.
* The continuous side. A1 places a copy of the space among the poses, with clearance,
  and shrinks all poses onto it. Here there are only single moves, and
  `Machine.Fibred` takes the place of the shrinking.
* The marked points on the posts from which the pose or the controller is read.
* The step from an almost correct reading to a correct one. In A1 the controller
  reading is only close to the label of the state reading. Here the two are equal.
* The claim that the part U3 rests while a word is played.
* Real lengths. The price here counts grid steps. It is not the length of a curve.
* Part (v), which follows every continuation from a hidden pose after a wait.

Turning, friction, tolerance and trials with players are not covered either.
-/

namespace ClassPrice

/-! ## 1. Walks, spaces and deformations -/

section Spaces

variable {P S : Type}

/-- `Walk go p g q`: the listed steps lead from `p` to `q`, one after another. -/
inductive Walk (go : S → P → P → Prop) : P → List S → P → Prop
  | nil (p : P) : Walk go p [] p
  | cons {s : S} {p q t : P} {g : List S} :
      go s p q → Walk go q g t → Walk go p (s :: g) t

namespace Walk

variable {go : S → P → P → Prop} {p q t : P} {a b g : List S} {s : S}

theorem one (h : go s p q) : Walk go p [s] q := .cons h (.nil q)

theorem append (h : Walk go p a q) (k : Walk go q b t) : Walk go p (a ++ b) t := by
  induction h with
  | nil => exact k
  | cons s _ ih => exact .cons s (ih k)

theorem split (h : Walk go p (a ++ b) t) : ∃ q, Walk go p a q ∧ Walk go q b t := by
  induction a generalizing p with
  | nil => exact ⟨p, .nil p, h⟩
  | cons s a ih =>
    cases h with
    | cons hs ht =>
      obtain ⟨q, h1, h2⟩ := ih ht
      exact ⟨q, .cons hs h1, h2⟩

end Walk

/-- A space is given by its points, its unit steps, the reverse of each step,
and its filled loops. A step from a point has at most one end, every step can
be taken back, and a filled loop returns to the point where it starts. -/
structure Space (P S : Type) where
  go : S → P → P → Prop
  inv : S → S
  fill : P → List S → Prop
  det : ∀ {s p q t}, go s p q → go s p t → q = t
  back : ∀ {s p q}, go s p q → go (inv s) q p
  invol : ∀ s, inv (inv s) = s
  closed : ∀ {p d}, fill p d → Walk go p d p

/-- The same steps taken back in the opposite order. -/
def rev (inv : S → S) (g : List S) : List S := (g.map inv).reverse

@[simp] theorem rev_nil (inv : S → S) : rev inv [] = [] := rfl

@[simp] theorem rev_cons (inv : S → S) (s : S) (g : List S) :
    rev inv (s :: g) = rev inv g ++ [inv s] := by simp [rev]

@[simp] theorem rev_append (inv : S → S) (a b : List S) :
    rev inv (a ++ b) = rev inv b ++ rev inv a := by simp [rev]

@[simp] theorem length_rev (inv : S → S) (g : List S) :
    (rev inv g).length = g.length := by simp [rev]

theorem rev_rev {inv : S → S} (h : ∀ s, inv (inv s) = s) (g : List S) :
    rev inv (rev inv g) = g := by
  induction g with
  | nil => rfl
  | cons s g ih => simp [ih, h]

/-- One elementary deformation of a walk from `p`. Either a step and its
reverse are inserted, or a filled loop is inserted, at a place where that is
possible. -/
inductive Near (X : Space P S) (p : P) : List S → List S → Prop
  | pair {a : List S} {s : S} {q t : P} (b : List S) :
      Walk X.go p a q → X.go s q t → Near X p (a ++ b) (a ++ (s :: X.inv s :: b))
  | fill {a d : List S} {q : P} (b : List S) :
      Walk X.go p a q → X.fill q d → Near X p (a ++ b) (a ++ (d ++ b))

/-- Two walks from `p` are deformable into each other when finitely many
insertions and deletions of this kind lead from one to the other. -/
inductive Deform (X : Space P S) (p : P) : List S → List S → Prop
  | near {g h} : Near X p g h → Deform X p g h
  | refl (g) : Deform X p g g
  | symm {g h} : Deform X p g h → Deform X p h g
  | trans {g h k} : Deform X p g h → Deform X p h k → Deform X p g k

variable {X : Space P S} {p q t : P} {a b d g h : List S} {s : S}

/-- The steps of a walk and its starting point determine where it ends. -/
theorem Walk.same (h : Walk X.go p g q) (k : Walk X.go p g t) : q = t := by
  induction h with
  | nil => cases k; rfl
  | cons s _ ih =>
    cases k with
    | cons s' k' =>
      cases X.det s s'
      exact ih k'

theorem Walk.back (w : Walk X.go p g q) : Walk X.go q (rev X.inv g) p := by
  induction w with
  | nil => exact .nil _
  | cons s _ ih => rw [rev_cons]; exact ih.append (.one (X.back s))

theorem Near.walk (e : Near X p g h) : Walk X.go p g t ↔ Walk X.go p h t := by
  cases e with
  | pair b wa hs =>
    constructor
    · intro w
      obtain ⟨q', h1, h2⟩ := w.split
      cases h1.same wa
      exact wa.append (.cons hs (.cons (X.back hs) h2))
    · intro w
      obtain ⟨q', h1, h2⟩ := w.split
      cases h1.same wa
      cases h2 with
      | cons s1 h3 =>
        cases X.det hs s1
        cases h3 with
        | cons s2 h4 =>
          cases X.det (X.back hs) s2
          exact wa.append h4
  | fill b wa hd =>
    constructor
    · intro w
      obtain ⟨q', h1, h2⟩ := w.split
      cases h1.same wa
      exact wa.append ((X.closed hd).append h2)
    · intro w
      obtain ⟨q', h1, h2⟩ := w.split
      cases h1.same wa
      obtain ⟨q'', h3, h4⟩ := h2.split
      cases h3.same (X.closed hd)
      exact wa.append h4

namespace Deform

/-- Deformable walks have the same ends. -/
theorem walk (e : Deform X p g h) : Walk X.go p g t ↔ Walk X.go p h t := by
  induction e with
  | near n => exact n.walk
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem right (e : Deform X p g h) (b : List S) : Deform X p (g ++ b) (h ++ b) := by
  induction e with
  | near n =>
    cases n with
    | pair c wa hs =>
      have := Near.pair (X := X) (c ++ b) wa hs
      exact .near (by simpa [List.append_assoc] using this)
    | fill c wa hd =>
      have := Near.fill (X := X) (c ++ b) wa hd
      exact .near (by simpa [List.append_assoc] using this)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem left (w : Walk X.go p a q) (e : Deform X q g h) :
    Deform X p (a ++ g) (a ++ h) := by
  induction e with
  | near n =>
    cases n with
    | pair c wa hs =>
      have := Near.pair (X := X) c (w.append wa) hs
      exact .near (by simpa [List.append_assoc] using this)
    | fill c wa hd =>
      have := Near.fill (X := X) c (w.append wa) hd
      exact .near (by simpa [List.append_assoc] using this)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem step (w : X.go s p q) (e : Deform X q g h) : Deform X p (s :: g) (s :: h) :=
  left (.one w) e

/-- A filled loop can be shrunk to nothing. -/
theorem filled (hd : X.fill p d) : Deform X p d [] := by
  have := Near.fill (X := X) [] (.nil p) hd
  exact (near (by simpa using this)).symm

theorem pair (w : X.go s p q) (b : List S) : Deform X p (s :: X.inv s :: b) b :=
  (near (Near.pair (X := X) b (.nil p) w)).symm

theorem pair' (w : X.go s p q) (b : List S) : Deform X q (X.inv s :: s :: b) b := by
  have := pair (X.back w) b
  rwa [X.invol] at this

theorem cancel (w : Walk X.go p g q) (b : List S) :
    Deform X p (g ++ (rev X.inv g ++ b)) b := by
  induction w generalizing b with
  | nil => exact .refl _
  | @cons s p _ _ g hs _ ih =>
    have h1 : Deform X p (s :: (g ++ (rev X.inv g ++ (X.inv s :: b)))) (s :: X.inv s :: b) :=
      step hs (ih _)
    have h2 := h1.trans (pair hs b)
    simpa [List.append_assoc] using h2

theorem cancel' (w : Walk X.go p g q) (b : List S) :
    Deform X q (rev X.inv g ++ (g ++ b)) b := by
  have := cancel w.back b
  rwa [rev_rev X.invol] at this

theorem cancel_left (w : Walk X.go p a q) (e : Deform X p (a ++ g) (a ++ h)) :
    Deform X q g h :=
  (cancel' w g).symm.trans ((left w.back e).trans (cancel' w h))

theorem cancel_right (w : Walk X.go q b t) (hg : Walk X.go p g q) (hh : Walk X.go p h q)
    (e : Deform X p (g ++ b) (h ++ b)) : Deform X p g h := by
  have h1 := e.right (rev X.inv b)
  have c := cancel w []
  simp only [List.append_nil] at c
  have h2 := left hg c
  have h3 := left hh c
  simp only [List.append_nil] at h2 h3
  rw [List.append_assoc, List.append_assoc] at h1
  exact h2.symm.trans (h1.trans h3)

/-- Reversing both walks keeps them deformable. -/
theorem reverse (w : Walk X.go p g q) (e : Deform X p g h) :
    Deform X q (rev X.inv g) (rev X.inv h) := by
  have wh : Walk X.go p h q := e.walk.1 w
  have h1 : Deform X q (rev X.inv g ++ (h ++ rev X.inv h)) (rev X.inv g) := by
    have c := cancel wh []
    simp only [List.append_nil] at c
    simpa using left w.back c
  have h2 : Deform X q (rev X.inv g ++ (h ++ rev X.inv h)) (rev X.inv h) :=
    (left w.back (e.symm.right _)).trans (cancel' w _)
  exact h1.symm.trans h2

/-- Sliding over a filled square. -/
theorem square {p' q' : P} {u s' u' : S} {c c' : List S} (hs : X.go s p q)
    (hu : X.go u q q') (hs' : X.go s' p' q') (hu' : X.go u' p p')
    (hf : X.fill p [s, u, X.inv s', X.inv u']) (hc : Deform X p' (s' :: c) c') :
    Deform X p (s :: u :: c) (u' :: c') := by
  have a1 : Deform X p (s :: u :: X.inv s' :: X.inv u' :: u' :: s' :: c) (u' :: s' :: c) :=
    (filled hf).right _
  have a2 : Deform X p (s :: u :: X.inv s' :: X.inv u' :: u' :: s' :: c)
      (s :: u :: X.inv s' :: s' :: c) :=
    step hs (step hu (step (X.back hs') (pair' hu' _)))
  have a3 : Deform X p (s :: u :: X.inv s' :: s' :: c) (s :: u :: c) :=
    step hs (step hu (pair' hs' _))
  exact a3.symm.trans (a2.symm.trans (a1.trans (step hu' hc)))

/-- Sliding over a filled triangle. -/
theorem triangle {r r' : S} (hs : X.go s p q) (hr' : X.go r' q t) (hr : X.go r p t)
    (hf : X.fill p [s, r', X.inv r]) (c : List S) :
    Deform X p (s :: r' :: c) (r :: c) := by
  have a1 : Deform X p (s :: r' :: X.inv r :: r :: c) (r :: c) := (filled hf).right _
  have a2 : Deform X p (s :: r' :: X.inv r :: r :: c) (s :: r' :: c) :=
    step hs (step hr' (pair' hr _))
  exact a2.symm.trans a1

end Deform

end Spaces

/-! ## 2. The rules, and the fine space built from grid cylinders -/

section FineSpace

/-- A signed command: a command, and whether it is done forwards. -/
abbrev Letter (C : Type) := C × Bool

/-- The same command done in the other direction. -/
def opp {C : Type} (l : Letter C) : Letter C := (l.1, !l.2)

@[simp] theorem opp_opp {C : Type} (l : Letter C) : opp (opp l) = l := by simp [opp]

/-- The next corner around a closed boundary with `m` corners. -/
def next (m j : Nat) : Nat := if j + 1 = m then 0 else j + 1

theorem next_lt {m j : Nat} (h : j < m) : next m j < m := by
  unfold next; split <;> omega

/-- The rules of a puzzle together with its filled cells.

`step l x` is the state reached from `x` by the signed command `l`, or `none`
when that command is not possible there. The law `undo` says that a command and
its reverse undo each other, so every command is a partial injection.

`word i` is a boundary word, and `cell i v` says that a cell with this boundary
is glued in at the state `v`. This is only allowed where the word is a legal
closed walk. Different names may carry equal words, and not every possible
place has to be filled.

`height i` is the number of unit steps from the boundary to the top ring of
such a cell, and `cap i` is the price of the one step from the top ring to the
apex. The price `cap i` may be zero. -/
structure Rules (V C I : Type) where
  step : Letter C → V → Option V
  undo : ∀ {l x y}, step l x = some y → step (opp l) y = some x
  word : I → List (Letter C)
  word_pos : ∀ i, 0 < (word i).length
  cell : I → V → Prop
  closed : ∀ {i v}, cell i v → Walk (fun l x y => step l x = some y) v (word i) v
  height : I → Nat
  height_pos : ∀ i, 0 < height i
  cap : I → Nat

variable {V C I : Type}

/-- The space of words. Its points are the states, its unit steps are the signed
commands, and its filled loops are the cell boundaries. Deformation in this space
is equivalence of words: cancelling pairs and cell boundary words are inserted
or deleted where they are legal. -/
def Rules.coarse (K : Rules V C I) : Space V (Letter C) where
  go l x y := K.step l x = some y
  inv := opp
  fill v d := ∃ i, K.cell i v ∧ d = K.word i
  det h k := Option.some.inj (Eq.trans (Eq.symm h) k)
  back h := K.undo h
  invol := opp_opp
  closed := by rintro p d ⟨i, hc, rfl⟩; exact K.closed hc

/-- A word is legal from `v` to `w` when its commands lead from `v` to `w`. -/
abbrev Legal (K : Rules V C I) (v : V) (α : List (Letter C)) (w : V) : Prop :=
  Walk K.coarse.go v α w

/-- Equivalence of words that start at the state `v`. -/
abbrev Same (K : Rules V C I) (v : V) (α β : List (Letter C)) : Prop :=
  Deform K.coarse v α β

/-- Each command really is a partial injection. -/
theorem Rules.injective (K : Rules V C I) {l : Letter C} {x y z : V}
    (h : K.step l x = some z) (k : K.step l y = some z) : x = y :=
  K.coarse.det (K.undo h) (K.undo k)

/-- `x` is the state at corner `j` of the cell `i` glued in at `v`. -/
def Corner (K : Rules V C I) (i : I) (v : V) (j : Nat) (x : V) : Prop :=
  Legal K v ((K.word i).take j) x

section Corners

variable {K : Rules V C I} {i : I} {v v' x y : V} {j : Nat} {l : Letter C}

theorem corner_zero (K : Rules V C I) (i : I) (v : V) : Corner K i v 0 v := .nil _

theorem corner_same (h : Corner K i v j x) (k : Corner K i v j y) : x = y :=
  Walk.same (X := K.coarse) h k

theorem corner_base (h : Corner K i v j x) (k : Corner K i v' j x) : v = v' :=
  Walk.same (X := K.coarse) (Walk.back (X := K.coarse) h) (Walk.back (X := K.coarse) k)

theorem corner_exists (hc : K.cell i v) (j : Nat) : ∃ x, Corner K i v j x := by
  have h : Legal K v ((K.word i).take j ++ (K.word i).drop j) v := by
    rw [List.take_append_drop]; exact K.closed hc
  obtain ⟨x, h1, _⟩ := h.split
  exact ⟨x, h1⟩

theorem take_step {w : List (Letter C)} (h : w[j]? = some l) :
    w.take (j + 1) = w.take j ++ [l] := by
  rw [List.take_succ, h]; rfl

theorem lt_of_get {w : List (Letter C)} (h : w[j]? = some l) : j < w.length := by
  rcases Nat.lt_or_ge j w.length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at h; cases h

theorem exists_get {w : List (Letter C)} (h : j < w.length) : ∃ l, w[j]? = some l :=
  ⟨w[j], List.getElem?_eq_getElem h⟩

/-- From corner `j` the boundary letter leads to the next corner. -/
theorem corner_next (hc : K.cell i v) (hl : (K.word i)[j]? = some l)
    (h : Corner K i v j x) :
    ∃ y, K.step l x = some y ∧ Corner K i v (next (K.word i).length j) y := by
  obtain ⟨y, hy⟩ := corner_exists hc (j + 1)
  have hy' : Legal K v ((K.word i).take j ++ [l]) y := by
    rw [← take_step hl]; exact hy
  obtain ⟨x', h1, h2⟩ := hy'.split
  cases corner_same (K := K) (i := i) (j := j) h h1
  cases h2 with
  | cons hs hn =>
    cases hn
    refine ⟨y, hs, ?_⟩
    unfold next
    split
    · next e =>
      have h3 : Legal K v (K.word i) y := by
        have : (K.word i).take (j + 1) = K.word i := by
          rw [e]; exact List.take_length _
        rw [← this]; exact hy
      cases Walk.same (X := K.coarse) h3 (K.closed hc)
      exact corner_zero K i _
    · exact hy

theorem corner_prev (hc : K.cell i v) (hl : (K.word i)[j]? = some l)
    (h : Corner K i v (next (K.word i).length j) y) :
    ∃ x, K.step l x = some y ∧ Corner K i v j x := by
  obtain ⟨x, hx⟩ := corner_exists hc j
  obtain ⟨y', h1, h2⟩ := corner_next hc hl hx
  cases corner_same h h2
  exact ⟨x, h1, hx⟩

end Corners

/-- The points of the fine space: the states, the grid points of the cylinders
at height one and more, and one apex for each cell. A grid point is named by its
cell, its position around the boundary and its height. -/
inductive Pt (V I : Type)
  | state (x : V)
  | ring (i : I) (v : V) (j h : Nat)
  | apex (i : I) (v : V)

/-- The unit steps of the fine space. Each one names the edge that is used and
the direction. An edge of the rules is named by its command and its first state. -/
inductive Move (V C I : Type)
  | edge (c : C) (x : V) (s : Bool)
  | up (i : I) (v : V) (j h : Nat)
  | down (i : I) (v : V) (j h : Nat)
  | turn (i : I) (v : V) (j h : Nat)
  | unturn (i : I) (v : V) (j h : Nat)
  | rise (i : I) (v : V) (j : Nat)
  | fall (i : I) (v : V) (j : Nat)

/-- The same edge in the other direction. -/
def Move.inv : Move V C I → Move V C I
  | .edge c x s => .edge c x (!s)
  | .up i v j h => .down i v j h
  | .down i v j h => .up i v j h
  | .turn i v j h => .unturn i v j h
  | .unturn i v j h => .turn i v j h
  | .rise i v j => .fall i v j
  | .fall i v j => .rise i v j

/-- The fine step that performs the signed command `l` from `x` to `y`. -/
def along (l : Letter C) (x y : V) : Move V C I :=
  .edge l.1 (if l.2 then x else y) l.2

theorem along_inv (l : Letter C) (x y : V) :
    (along l x y : Move V C I).inv = along (opp l) y x := by
  rcases l with ⟨c, _ | _⟩ <;> rfl

/-- The point of a cell above corner `j` at height `h`. Height zero is glued to
the boundary walk. -/
inductive At (K : Rules V C I) (i : I) (v : V) (j : Nat) : Nat → Pt V I → Prop
  | rim {x : V} : Corner K i v j x → At K i v j 0 (.state x)
  | ring (h : Nat) : At K i v j (h + 1) (.ring i v j (h + 1))

theorem At.same {K : Rules V C I} {i : I} {v : V} {j h : Nat} {p q : Pt V I}
    (a : At K i v j h p) (b : At K i v j h q) : p = q := by
  cases a with
  | rim ha => cases b with | rim hb => cases corner_same ha hb; rfl
  | ring => cases b; rfl

/-- The unit steps of the fine space and their ends. -/
inductive FineGo (K : Rules V C I) : Move V C I → Pt V I → Pt V I → Prop
  | edge {c : C} {x y : V} : K.step (c, true) x = some y →
      FineGo K (.edge c x true) (.state x) (.state y)
  | edgeBack {c : C} {x y : V} : K.step (c, true) x = some y →
      FineGo K (.edge c x false) (.state y) (.state x)
  | up {i : I} {v : V} {j h : Nat} {p q : Pt V I} : K.cell i v →
      j < (K.word i).length → h < K.height i → At K i v j h p → At K i v j (h + 1) q →
      FineGo K (.up i v j h) p q
  | down {i : I} {v : V} {j h : Nat} {p q : Pt V I} : K.cell i v →
      j < (K.word i).length → h < K.height i → At K i v j h p → At K i v j (h + 1) q →
      FineGo K (.down i v j h) q p
  | turn {i : I} {v : V} {j h k : Nat} : K.cell i v →
      j < (K.word i).length → h < K.height i → k = next (K.word i).length j →
      FineGo K (.turn i v j (h + 1)) (.ring i v j (h + 1)) (.ring i v k (h + 1))
  | unturn {i : I} {v : V} {j h k : Nat} : K.cell i v →
      j < (K.word i).length → h < K.height i → k = next (K.word i).length j →
      FineGo K (.unturn i v j (h + 1)) (.ring i v k (h + 1)) (.ring i v j (h + 1))
  | rise {i : I} {v : V} {j h : Nat} : K.cell i v →
      j < (K.word i).length → h = K.height i →
      FineGo K (.rise i v j) (.ring i v j h) (.apex i v)
  | fall {i : I} {v : V} {j h : Nat} : K.cell i v →
      j < (K.word i).length → h = K.height i →
      FineGo K (.fall i v j) (.apex i v) (.ring i v j h)

theorem FineGo.along {K : Rules V C I} {l : Letter C} {x y : V}
    (h : K.step l x = some y) :
    FineGo K (along l x y) (.state x) (.state y) := by
  rcases l with ⟨c, _ | _⟩
  · exact .edgeBack (K.undo h)
  · exact .edge h

/-- The filled loops of the fine space: the grid squares that rest on the
boundary, the grid squares higher up, and the triangles of the cap. -/
inductive FineFill (K : Rules V C I) : Pt V I → List (Move V C I) → Prop
  | low {i : I} {v : V} {j : Nat} {l : Letter C} {x y : V} : K.cell i v →
      (K.word i)[j]? = some l → Corner K i v j x → K.step l x = some y →
      FineFill K (.state x)
        [along l x y, .up i v (next (K.word i).length j) 0, .unturn i v j 1, .down i v j 0]
  | high {i : I} {v : V} {j h : Nat} : K.cell i v →
      j < (K.word i).length → h + 1 < K.height i →
      FineFill K (.ring i v j (h + 1))
        [.turn i v j (h + 1), .up i v (next (K.word i).length j) (h + 1),
          .unturn i v j (h + 2), .down i v j (h + 1)]
  | cap {i : I} {v : V} {j : Nat} : K.cell i v → j < (K.word i).length →
      FineFill K (.ring i v j (K.height i))
        [.turn i v j (K.height i), .rise i v (next (K.word i).length j), .fall i v j]

/-- The fine space of the rules. Its walks are the fine walks. -/
def Rules.fine (K : Rules V C I) : Space (Pt V I) (Move V C I) where
  go := FineGo K
  inv := Move.inv
  fill := FineFill K
  det := by
    intro s p q t h k
    cases h with
    | edge h1 => cases k with | edge k1 => rw [h1] at k1; cases k1; rfl
    | edgeBack h1 => cases k with | edgeBack k1 => rfl
    | up _ _ _ _ hq => cases k with | up _ _ _ _ kq => exact hq.same kq
    | down _ _ _ hp _ => cases k with | down _ _ _ kp _ => exact hp.same kp
    | turn _ _ _ e => cases k with | turn _ _ _ e' => rw [e, e']
    | unturn => cases k with | unturn => rfl
    | rise => cases k with | rise => rfl
    | fall _ _ e => cases k with | fall _ _ e' => rw [e, e']
  back := by
    intro s p q h
    cases h with
    | edge h1 => exact .edgeBack h1
    | edgeBack h1 => exact .edge h1
    | up a b c d e => exact .down a b c d e
    | down a b c d e => exact .up a b c d e
    | turn a b c d => exact .unturn a b c d
    | unturn a b c d => exact .turn a b c d
    | rise a b c => exact .fall a b c
    | fall a b c => exact .rise a b c
  invol := by intro s; cases s <;> simp [Move.inv]
  closed := by
    intro p d h
    cases h with
    | @low i v j l x y hc hl hx hs =>
      have hj := lt_of_get hl
      have hp := K.height_pos i
      obtain ⟨y', hs', hy⟩ := corner_next hc hl hx
      have : y' = y := by rw [hs] at hs'; cases hs'; rfl
      subst this
      exact .cons (.along hs) (.cons (.up hc (next_lt hj) hp (.rim hy) (.ring 0))
        (.cons (.unturn hc hj hp rfl) (.one (.down hc hj hp (.rim hx) (.ring 0)))))
    | high hc hj hh =>
      exact .cons (.turn hc hj (by omega) rfl)
        (.cons (.up hc (next_lt hj) hh (.ring _) (.ring _))
          (.cons (.unturn hc hj hh rfl) (.one (.down hc hj hh (.ring _) (.ring _)))))
    | @cap i v j hc hj =>
      have hp := K.height_pos i
      obtain ⟨n, hn⟩ : ∃ n, K.height i = n + 1 := ⟨K.height i - 1, by omega⟩
      have h1 : FineGo K (.turn i v j (K.height i)) (.ring i v j (K.height i))
          (.ring i v (next (K.word i).length j) (K.height i)) := by
        rw [hn]; exact .turn hc hj (by omega) rfl
      exact .cons h1 (.cons (.rise hc (next_lt hj) rfl) (.one (.fall hc hj rfl)))

/-- A fine walk between two states. -/
abbrev FineWalk (K : Rules V C I) (v : V) (g : List (Move V C I)) (w : V) : Prop :=
  Walk K.fine.go (.state v) g (.state w)

/-- Deformation of fine walks that start at the state `v`: backtracking, grid
squares and cap triangles. -/
abbrev FineSame (K : Rules V C I) (v : V) (g h : List (Move V C I)) : Prop :=
  Deform K.fine (.state v) g h

/-- The fine walk that plays the word `α` from the state `x`. It performs the
commands one by one and stops if one of them is not possible. -/
def play (K : Rules V C I) : V → List (Letter C) → List (Move V C I)
  | _, [] => []
  | x, l :: α =>
    match K.step l x with
    | some y => along l x y :: play K y α
    | none => []

section Play

variable {K : Rules V C I} {x y : V} {l : Letter C} {α β : List (Letter C)}

theorem play_cons (h : K.step l x = some y) (α : List (Letter C)) :
    play K x (l :: α) = along l x y :: play K y α := by
  simp [play, h]

theorem play_append (h : Legal K x α y) (β : List (Letter C)) :
    play K x (α ++ β) = play K x α ++ play K y β := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [List.cons_append, play_cons hs, play_cons hs, ih, List.cons_append]

theorem play_walk (h : Legal K x α y) : FineWalk K x (play K x α) y := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => rw [play_cons hs]; exact .cons (.along hs) ih

end Play

/-! ## 3. Every walk inside one cell can be swept across the cap -/

/-- The steps straight up from height `h` above corner `j`, through `n` more
levels, and then to the apex. -/
def spoke (i : I) (v : V) (j : Nat) : Nat → Nat → List (Move V C I)
  | _, 0 => [.rise i v j]
  | h, n + 1 => .up i v j h :: spoke i v j (h + 1) n

section Spokes

variable {K : Rules V C I} {i : I} {v : V}

theorem spoke_walk (hc : K.cell i v) {j : Nat} (hj : j < (K.word i).length) (n : Nat) :
    ∀ {h : Nat} {p : Pt V I}, At K i v j h p → 0 < h + n → h + n = K.height i →
      Walk K.fine.go p (spoke i v j h n) (.apex i v) := by
  induction n with
  | zero =>
    intro h p hp h0 hh
    cases hp with
    | rim => omega
    | ring h => exact .one (.rise hc hj (by omega))
  | succ n ih =>
    intro h p hp _ hh
    exact .cons (.up hc hj (by omega) hp (.ring h)) (ih (.ring h) (by omega) (by omega))

/-- Going around once and then up is deformable to going straight up. -/
theorem turn_spoke (hc : K.cell i v) {j : Nat} (hj : j < (K.word i).length) (n : Nat) :
    ∀ {h : Nat}, h + 1 + n = K.height i →
      Deform K.fine (.ring i v j (h + 1))
        (.turn i v j (h + 1) :: spoke i v (next (K.word i).length j) (h + 1) n)
        (spoke i v j (h + 1) n) := by
  induction n with
  | zero =>
    intro h hh
    have hr : FineGo K (.rise i v j) (.ring i v j (h + 1)) (.apex i v) :=
      .rise hc hj (by omega)
    have ht : FineGo K (.turn i v j (h + 1)) (.ring i v j (h + 1))
        (.ring i v (next (K.word i).length j) (h + 1)) := .turn hc hj (by omega) rfl
    have hr' : FineGo K (.rise i v (next (K.word i).length j))
        (.ring i v (next (K.word i).length j) (h + 1)) (.apex i v) :=
      .rise hc (next_lt hj) (by omega)
    have hf := FineFill.cap (K := K) hc hj
    have e : K.height i = h + 1 := by omega
    rw [e] at hf
    exact Deform.triangle (X := K.fine) ht hr' hr hf []
  | succ n ih =>
    intro h hh
    have ht : FineGo K (.turn i v j (h + 1)) (.ring i v j (h + 1))
        (.ring i v (next (K.word i).length j) (h + 1)) := .turn hc hj (by omega) rfl
    have hu : FineGo K (.up i v (next (K.word i).length j) (h + 1))
        (.ring i v (next (K.word i).length j) (h + 1))
        (.ring i v (next (K.word i).length j) (h + 2)) :=
      .up hc (next_lt hj) (by omega) (.ring _) (.ring _)
    have hu' : FineGo K (.up i v j (h + 1)) (.ring i v j (h + 1)) (.ring i v j (h + 2)) :=
      .up hc hj (by omega) (.ring _) (.ring _)
    have ht' : FineGo K (.turn i v j (h + 2)) (.ring i v j (h + 2))
        (.ring i v (next (K.word i).length j) (h + 2)) := .turn hc hj (by omega) rfl
    exact Deform.square (X := K.fine) ht hu ht' hu' (.high hc hj (by omega)) (ih (by omega))

/-- The same at height zero: a command along the boundary of a cell, and then
straight up, is deformable to going straight up at once. -/
theorem rim_spoke (hc : K.cell i v) {j : Nat} {l : Letter C} {x y : V}
    (hl : (K.word i)[j]? = some l) (hx : Corner K i v j x) (hs : K.step l x = some y)
    {n : Nat} (hh : n = K.height i) :
    Deform K.fine (.state x) (along l x y :: spoke i v (next (K.word i).length j) 0 n)
      (spoke i v j 0 n) := by
  have hp := K.height_pos i
  have hj := lt_of_get hl
  obtain ⟨y', hs', hy⟩ := corner_next hc hl hx
  have e : y' = y := by rw [hs] at hs'; cases hs'; rfl
  subst e
  cases n with
  | zero => omega
  | succ n =>
    exact Deform.square (X := K.fine) (.along hs)
      (.up hc (next_lt hj) hp (.rim hy) (.ring 0)) (.turn hc hj hp rfl)
      (.up hc hj hp (.rim hx) (.ring 0)) (.low hc hl hx hs)
      (turn_spoke hc hj n (by omega))

end Spokes

/-- `Rim w a α b`: the word `α` runs along the closed boundary `w` from corner
`a` to corner `b`. It may turn back, and it may go around more than once. -/
inductive Rim (w : List (Letter C)) : Nat → List (Letter C) → Nat → Prop
  | nil {a : Nat} : a < w.length → Rim w a [] a
  | fwd {j b : Nat} {l : Letter C} {α : List (Letter C)} : w[j]? = some l →
      Rim w (next w.length j) α b → Rim w j (l :: α) b
  | bwd {j k b : Nat} {l : Letter C} {α : List (Letter C)} : w[j]? = some l →
      k = next w.length j → Rim w j α b → Rim w k (opp l :: α) b

/-- The boundary word read forwards from corner `a` to corner `b`. -/
def ahead (w : List (Letter C)) (a b : Nat) : List (Letter C) :=
  if a ≤ b then (w.drop a).take (b - a) else w.drop a ++ w.take b

/-- The shorter of the two boundary arcs from corner `a` to corner `b`. If both
have the same length, it is the one that runs forwards. -/
def arc (w : List (Letter C)) (a b : Nat) : List (Letter C) :=
  if (ahead w a b).length ≤ (ahead w b a).length then ahead w a b
  else rev opp (ahead w b a)

section Rims

variable {w α β : List (Letter C)} {a b c j : Nat} {l : Letter C}

theorem Rim.append (h : Rim w a α b) (k : Rim w b β c) : Rim w a (α ++ β) c := by
  induction h with
  | nil => exact k
  | fwd hl _ ih => exact .fwd hl (ih k)
  | bwd hl e _ ih => exact .bwd hl e (ih k)

theorem Rim.start_lt (h : Rim w a α b) : a < w.length := by
  cases h with
  | nil h => exact h
  | fwd hl _ => exact lt_of_get hl
  | bwd hl e _ => rw [e]; exact next_lt (lt_of_get hl)

theorem Rim.back (h : Rim w a α b) : Rim w b (rev opp α) a := by
  induction h with
  | nil h => exact .nil h
  | fwd hl h ih =>
    rw [rev_cons]
    exact ih.append (.bwd hl rfl (.nil (lt_of_get hl)))
  | @bwd j k b l α hl e h ih =>
    rw [rev_cons, opp_opp]
    subst e
    exact ih.append (.fwd hl (.nil (next_lt (lt_of_get hl))))

theorem Rim.run (n : Nat) : ∀ a, a + n < w.length →
    Rim w a ((w.drop a).take n) (a + n) := by
  induction n with
  | zero => intro a h; exact .nil h
  | succ n ih =>
    intro a h
    have ha : a < w.length := by omega
    rw [List.drop_eq_getElem_cons ha, List.take_succ_cons]
    refine .fwd (List.getElem?_eq_getElem ha) ?_
    have e : next w.length a = a + 1 := by unfold next; split <;> omega
    rw [e, show a + (n + 1) = a + 1 + n by omega]
    exact ih (a + 1) (by omega)

theorem Rim.close (n : Nat) : ∀ a, a + (n + 1) = w.length → Rim w a (w.drop a) 0 := by
  induction n with
  | zero =>
    intro a h
    have ha : a < w.length := by omega
    rw [List.drop_eq_getElem_cons ha]
    refine .fwd (List.getElem?_eq_getElem ha) ?_
    have e : next w.length a = 0 := by unfold next; split <;> omega
    have d : w.drop (a + 1) = [] := List.drop_of_length_le (by omega)
    rw [e, d]
    exact .nil (by omega)
  | succ n ih =>
    intro a h
    have ha : a < w.length := by omega
    rw [List.drop_eq_getElem_cons ha]
    refine .fwd (List.getElem?_eq_getElem ha) ?_
    have e : next w.length a = a + 1 := by unfold next; split <;> omega
    rw [e]
    exact ih (a + 1) (by omega)

/-- The whole boundary word runs around once. -/
theorem Rim.around (h : 0 < w.length) : Rim w 0 w 0 := by
  have := Rim.close (w := w) (w.length - 1) 0 (by omega)
  simpa using this

theorem Rim.ahead (ha : a < w.length) (hb : b < w.length) :
    Rim w a (ahead w a b) b := by
  unfold ClassPrice.ahead
  split
  · next h =>
    have := Rim.run (w := w) (b - a) a (by omega)
    rwa [show a + (b - a) = b by omega] at this
  · next h =>
    refine (Rim.close (w := w) (w.length - a - 1) a (by omega)).append ?_
    have := Rim.run (w := w) b 0 (by omega)
    simpa using this

theorem Rim.arc (ha : a < w.length) (hb : b < w.length) : Rim w a (arc w a b) b := by
  unfold ClassPrice.arc
  split
  · exact Rim.ahead ha hb
  · exact (Rim.ahead hb ha).back

theorem length_ahead (ha : a < w.length) (hb : b < w.length) :
    (ahead w a b).length = if a ≤ b then b - a else w.length - a + b := by
  unfold ahead
  split
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.length_append, List.length_take, List.length_drop]; omega

/-- The shorter arc is at most half of the boundary. -/
theorem length_arc (ha : a < w.length) (hb : b < w.length) :
    2 * (arc w a b).length ≤ w.length := by
  have h1 := length_ahead ha hb
  have h2 := length_ahead hb ha
  unfold arc
  split
  · split at h1 <;> split at h2 <;> omega
  · rw [length_rev]
    split at h1 <;> split at h2 <;> omega

end Rims

/-- A word along the boundary of a glued cell is legal, and its fine walk
followed by the way up is deformable to going straight up from the start. So all
walks along the boundary with the same two corners are deformable into each
other. -/
theorem rim_sweep {K : Rules V C I} {i : I} {v : V} (hc : K.cell i v) {a b : Nat}
    {α : List (Letter C)} (h : Rim (K.word i) a α b) :
    ∀ {x : V}, Corner K i v a x → ∃ y, Corner K i v b y ∧ Legal K x α y ∧
      Deform K.fine (.state x) (play K x α ++ spoke i v b 0 (K.height i))
        (spoke i v a 0 (K.height i)) := by
  induction h with
  | nil => intro x hx; exact ⟨x, hx, .nil _, .refl _⟩
  | fwd hl _ ih =>
    intro x hx
    obtain ⟨y, hs, hy⟩ := corner_next hc hl hx
    obtain ⟨z, hz, h1, h2⟩ := ih hy
    refine ⟨z, hz, .cons hs h1, ?_⟩
    rw [play_cons hs]
    exact (Deform.step (X := K.fine) (.along hs) h2).trans (rim_spoke hc hl hx hs rfl)
  | @bwd j k b l α hl e _ ih =>
    intro x hx
    subst e
    obtain ⟨y, hs, hy⟩ := corner_prev hc hl hx
    obtain ⟨z, hz, h1, h2⟩ := ih hy
    have hb := K.undo hs
    refine ⟨z, hz, .cons hb h1, ?_⟩
    rw [play_cons hb]
    have h3 := (Deform.step (X := K.fine) (.along hb)
      (h2.trans (rim_spoke hc hl hy hs rfl).symm))
    refine h3.trans ?_
    have h4 := Deform.pair' (X := K.fine) (FineGo.along hs)
      (spoke i v (next (K.word i).length j) 0 (K.height i))
    have e2 : K.fine.inv (along l y x) = along (opp l) x y := along_inv l y x
    rwa [e2] at h4

/-! ## 4. The decoder, and the price of a fine walk -/

/-- What the decoder remembers while a fine walk is above the boundary of a cell:
the corner where it left the boundary, the word along the boundary that it has
passed over since then, and whether it has been at the apex. -/
structure Memory (C : Type) where
  start : Nat
  shadow : List (Letter C)
  top : Bool

/-- One step of the decoder. It gives the new memory and the letters that are
written down now. The step to the boundary ends an excursion. The decoder then
writes the boundary word below the excursion, or the shorter boundary arc if the
excursion has been at the apex. -/
def decodeStep (word : I → List (Letter C)) (m : Option (Memory C)) :
    Move V C I → Option (Memory C) × List (Letter C)
  | .edge c _ s => (none, [(c, s)])
  | .up _ _ j 0 => (some ⟨j, [], false⟩, [])
  | .up _ _ _ (_ + 1) => (m, [])
  | .down _ _ _ (_ + 1) => (m, [])
  | .down i _ j 0 =>
    (none, match m with
      | some ⟨a, _, true⟩ => arc (word i) a j
      | some ⟨_, β, false⟩ => β
      | none => [])
  | .turn i _ j _ =>
    (m.map fun n => ⟨n.start, n.shadow ++ (word i)[j]?.toList, n.top⟩, [])
  | .unturn i _ j _ =>
    (m.map fun n => ⟨n.start, n.shadow ++ rev opp (word i)[j]?.toList, n.top⟩, [])
  | .rise _ _ _ => (m.map fun n => ⟨n.start, n.shadow, true⟩, [])
  | .fall _ _ _ => (m, [])

/-- The decoder reads a fine walk from left to right. -/
def decodeFrom (word : I → List (Letter C)) :
    Option (Memory C) → List (Move V C I) → List (Letter C)
  | _, [] => []
  | m, s :: g => (decodeStep word m s).2 ++ decodeFrom word (decodeStep word m s).1 g

/-- The word of a fine walk. Each excursion into a cell is replaced by a word along
the boundary of the cell. Below the cap this is the word right under the
excursion. If the excursion reached the apex, it is the shorter of the two
boundary arcs between its first and its last boundary point. -/
def decode (K : Rules V C I) (g : List (Move V C I)) : List (Letter C) :=
  decodeFrom K.word none g

/-- The price of one step. A unit step costs 1. The step between the top ring and
the apex costs `cap i`. -/
def Move.price (cap : I → Nat) : Move V C I → Nat
  | .rise i _ _ => cap i
  | .fall i _ _ => cap i
  | _ => 1

/-- The sum of the prices of the steps. -/
def sumPrice (cap : I → Nat) : List (Move V C I) → Nat
  | [] => 0
  | s :: g => s.price cap + sumPrice cap g

/-- The price of a fine walk. -/
def Rules.price (K : Rules V C I) (g : List (Move V C I)) : Nat := sumPrice K.cap g

/-- The cells are high enough. The price of the way from the boundary to the apex
is the height plus the price of the cap. Four times this price has to be at least
the length of the boundary, up to one step. In particular four times the height
is enough. -/
def Rules.Tall (K : Rules V C I) : Prop :=
  ∀ i v, K.cell i v → (K.word i).length ≤ 4 * (K.height i + K.cap i) + 1

theorem Rules.tall_of_height {K : Rules V C I}
    (h : ∀ i, (K.word i).length ≤ 4 * K.height i) : K.Tall := by
  intro i v _; have := h i; omega

section Decoder

variable {K : Rules V C I} {i : I} {v x y w : V}

@[simp] theorem Rules.price_nil (K : Rules V C I) : K.price [] = 0 := rfl

@[simp] theorem Rules.price_cons (K : Rules V C I) (s : Move V C I) (g : List (Move V C I)) :
    K.price (s :: g) = s.price K.cap + K.price g := rfl

@[simp] theorem Rules.price_append (K : Rules V C I) (g h : List (Move V C I)) :
    K.price (g ++ h) = K.price g + K.price h := by
  induction g with
  | nil => simp
  | cons s g ih => simp [ih, Nat.add_assoc]

/-- Leaving a cell at corner `j`. The excursion can be replaced by any boundary word
with the same two corners. -/
theorem exit_cell (hc : K.cell i v) {a j n : Nat} {α : List (Letter C)}
    {e : List (Move V C I)} (hx : Corner K i v a x) (hy : Corner K i v j y)
    (hj : j < (K.word i).length) (hr : Rim (K.word i) a α j) (hn : n + 1 = K.height i)
    (he : Walk K.fine.go (.state x) e (.ring i v j 1))
    (hd : Deform K.fine (.state x) (e ++ spoke i v j 1 n) (spoke i v a 0 (K.height i))) :
    Legal K x α y ∧ FineSame K x (e ++ [.down i v j 0]) (play K x α) := by
  obtain ⟨y', hy', h1, h2⟩ := rim_sweep hc hr hx
  cases corner_same hy hy'
  refine ⟨h1, ?_⟩
  have hp := K.height_pos i
  have d : FineGo K (.down i v j 0) (.ring i v j 1) (.state y) :=
    .down hc hj hp (.rim hy) (.ring 0)
  have sp : Walk K.fine.go (.state y) (spoke i v j 0 (K.height i)) (.apex i v) :=
    spoke_walk hc hj (K.height i) (.rim hy) (by omega) (by omega)
  refine Deform.cancel_right (X := K.fine) sp (he.append (.one d)) (play_walk h1) ?_
  refine Deform.trans ?_ h2.symm
  refine Deform.trans ?_ hd
  rw [← hn, List.append_assoc]
  exact Deform.left (X := K.fine) he (Deform.pair (X := K.fine) d (spoke i v j 1 n))

/-- The fine walk `e` has left the boundary at the state `x` and has stayed inside one
cell since then. It is now at the point `p`, and the memory `m` of the decoder is
right. This also records what the excursion has paid so far. -/
inductive Inside (K : Rules V C I) (x : V) :
    Memory C → List (Move V C I) → Pt V I → Prop
  | ring {i : I} {v : V} {j h n a : Nat} {β : List (Letter C)} {t : Bool}
      {e : List (Move V C I)} :
      K.cell i v → h + 1 + n = K.height i → Corner K i v a x →
      a < (K.word i).length → j < (K.word i).length →
      Walk K.fine.go (.state x) e (.ring i v j (h + 1)) →
      Deform K.fine (.state x) (e ++ spoke i v j (h + 1) n) (spoke i v a 0 (K.height i)) →
      (t = false → Rim (K.word i) a β j ∧ β.length + (h + 1) ≤ K.price e) →
      (t = true → 2 * (K.height i + K.cap i) ≤ K.price e + (h + 1)) →
      Inside K x ⟨a, β, t⟩ e (.ring i v j (h + 1))
  | apex {i : I} {v : V} {a : Nat} {β : List (Letter C)} {e : List (Move V C I)} :
      K.cell i v → Corner K i v a x → a < (K.word i).length →
      Walk K.fine.go (.state x) e (.apex i v) →
      Deform K.fine (.state x) e (spoke i v a 0 (K.height i)) →
      K.height i + K.cap i ≤ K.price e →
      Inside K x ⟨a, β, true⟩ e (.apex i v)

/-- One more step of an excursion. Either it stays inside the cell, or it comes back
to the boundary and the decoder writes a legal word of the right class, which is
not longer than the price of the excursion. -/
theorem Inside.step {m : Memory C} {e : List (Move V C I)} {p q : Pt V I}
    {s : Move V C I} (hI : Inside K x m e p) (hs : FineGo K s p q) :
    (∃ m', decodeStep K.word (some m) s = (some m', []) ∧ Inside K x m' (e ++ [s]) q) ∨
    (∃ y α, q = .state y ∧ decodeStep K.word (some m) s = (none, α) ∧ Legal K x α y ∧
      FineSame K x (e ++ [s]) (play K x α) ∧
      (K.Tall → α.length ≤ K.price (e ++ [s]))) := by
  cases hI with
  | @ring i v j h n a β t e hc hn hx ha hj he hd hf ht =>
    have hs' := hs
    cases hs with
    | up _ _ hh hp hq =>
      cases hp
      cases hq
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine .inl ⟨⟨a, β, t⟩, rfl, .ring (n := k) hc (by omega) hx ha hj
        (he.append (.one hs')) ?_ ?_ ?_⟩
      · rw [List.append_assoc]; exact hd
      · intro h0
        have := hf h0
        refine ⟨this.1, ?_⟩
        have := this.2
        simp [Move.price]; omega
      · intro h0
        have := ht h0
        simp [Move.price]; omega
    | down _ _ hh hp hq =>
      cases hq
      cases hp with
      | @rim y hy =>
        cases t with
        | false =>
          obtain ⟨h1, h2⟩ := hf rfl
          obtain ⟨h3, h4⟩ := exit_cell hc hx hy hj h1 (by omega) he hd
          exact .inr ⟨y, β, rfl, rfl, h3, h4, fun _ => by simp [Move.price]; omega⟩
        | true =>
          have h1 := ht rfl
          obtain ⟨h3, h4⟩ := exit_cell hc hx hy hj (Rim.arc ha hj) (by omega) he hd
          refine .inr ⟨y, arc (K.word i) a j, rfl, rfl, h3, h4, fun hT => ?_⟩
          have h5 := length_arc (w := K.word i) ha hj
          have h6 := hT i v hc
          simp [Move.price]; omega
      | ring h =>
        refine .inl ⟨⟨a, β, t⟩, rfl, .ring (n := n + 1) hc (by omega) hx ha hj
          (he.append (.one hs')) ?_ ?_ ?_⟩
        · rw [List.append_assoc]
          exact (Deform.left (X := K.fine) he (Deform.pair (X := K.fine) hs' _)).trans hd
        · intro h0
          have := hf h0
          refine ⟨this.1, ?_⟩
          have := this.2
          simp [Move.price]; omega
        · intro h0
          have := ht h0
          simp [Move.price]; omega
    | turn _ _ hh hk =>
      subst hk
      obtain ⟨l, hl⟩ := exists_get hj
      refine .inl ⟨⟨a, β ++ [l], t⟩, by simp [decodeStep, hl], .ring (n := n) hc hn hx ha
        (next_lt hj) (he.append (.one hs')) ?_ ?_ ?_⟩
      · rw [List.append_assoc]
        exact (Deform.left (X := K.fine) he (turn_spoke hc hj n hn)).trans hd
      · intro h0
        have := hf h0
        refine ⟨this.1.append (.fwd hl (.nil (next_lt hj))), ?_⟩
        have := this.2
        simp [Move.price]; omega
      · intro h0
        have := ht h0
        simp [Move.price]; omega
    | @unturn _ _ k _ _ _ hk' hh hk =>
      subst hk
      obtain ⟨l, hl⟩ := exists_get hk'
      refine .inl ⟨⟨a, β ++ [opp l], t⟩, by simp [decodeStep, hl, rev], .ring (n := n) hc hn hx ha
        hk' (he.append (.one hs')) ?_ ?_ ?_⟩
      · rw [List.append_assoc]
        have h1 := Deform.step (X := K.fine) hs' (turn_spoke hc hk' n hn).symm
        have h2 := Deform.pair (X := K.fine) hs'
          (spoke i v (next (K.word i).length k) (h + 1) n)
        exact (Deform.left (X := K.fine) he (h1.trans h2)).trans hd
      · intro h0
        have := hf h0
        refine ⟨this.1.append (.bwd hl rfl (.nil hk')), ?_⟩
        have := this.2
        simp [Move.price]; omega
      · intro h0
        have := ht h0
        simp [Move.price]; omega
    | rise _ _ hh =>
      have h0 : n = 0 := by omega
      subst h0
      refine .inl ⟨⟨a, β, true⟩, rfl, .apex hc hx ha (he.append (.one hs')) hd ?_⟩
      cases t with
      | false => have := (hf rfl).2; simp [Move.price]; omega
      | true => have := ht rfl; simp [Move.price]; omega
  | @apex i v a β e hc hx ha he hd hp =>
    have hs' := hs
    cases hs with
    | up _ _ _ hp _ => cases hp
    | down _ _ _ _ hq => cases hq
    | @fall _ _ j h _ hj hh =>
      have h0 := K.height_pos i
      obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      refine .inl ⟨⟨a, β, true⟩, rfl, .ring (n := 0) hc (by omega) hx ha hj
        (he.append (.one hs')) ?_ (by simp) ?_⟩
      · rw [List.append_assoc]
        have h1 := Deform.left (X := K.fine) he (Deform.pair (X := K.fine) hs' [])
        rw [List.append_nil] at h1
        exact h1.trans hd
      · intro _
        simp [Move.price]; omega

/-- The decoder is right for every fine walk that ends at a state, both from a state
and from a point inside a cell. -/
theorem decode_main (K : Rules V C I) (w : V) (g : List (Move V C I)) :
    (∀ x, FineWalk K x g w → Legal K x (decodeFrom K.word none g) w ∧
      FineSame K x g (play K x (decodeFrom K.word none g)) ∧
      (K.Tall → (decodeFrom K.word none g).length ≤ K.price g)) ∧
    (∀ x m e p, Inside K x m e p → Walk K.fine.go p g (.state w) →
      Legal K x (decodeFrom K.word (some m) g) w ∧
      FineSame K x (e ++ g) (play K x (decodeFrom K.word (some m) g)) ∧
      (K.Tall → (decodeFrom K.word (some m) g).length ≤ K.price (e ++ g))) := by
  induction g with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro x h
      cases h
      exact ⟨.nil _, .refl _, fun _ => Nat.le_refl _⟩
    · intro x m e p hI h
      cases h
      cases hI
  | cons s g ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x h
      cases h with
      | cons hs hw =>
        have hs' := hs
        cases hs with
        | @edge c _ y h1 =>
          obtain ⟨h2, h3, h4⟩ := ih1 y hw
          have h5 : K.step (c, true) x = some y := h1
          refine ⟨.cons h5 h2, ?_, fun hT => ?_⟩
          · show FineSame K x _ (play K x ((c, true) :: decodeFrom K.word none g))
            rw [play_cons h5]
            exact Deform.step (X := K.fine) hs' h3
          · have := h4 hT
            simp [decodeFrom, decodeStep, Move.price]; omega
        | @edgeBack c y _ h1 =>
          obtain ⟨h2, h3, h4⟩ := ih1 y hw
          have h5 : K.step (c, false) x = some y := K.undo h1
          refine ⟨.cons h5 h2, ?_, fun hT => ?_⟩
          · show FineSame K x _ (play K x ((c, false) :: decodeFrom K.word none g))
            rw [play_cons h5]
            exact Deform.step (X := K.fine) hs' h3
          · have := h4 hT
            simp [decodeFrom, decodeStep, Move.price]; omega
        | @up i v j _ _ _ hc hj hh hp hq =>
          cases hp with
          | rim hx =>
            cases hq
            obtain ⟨n, hn⟩ : ∃ n, K.height i = n + 1 := ⟨K.height i - 1, by omega⟩
            have hI : Inside K x ⟨j, [], false⟩ [.up i v j 0] (.ring i v j 1) := by
              refine .ring (n := n) hc (by omega) hx hj hj (.one hs') ?_ ?_ (by simp)
              · rw [hn]; exact .refl _
              · intro _; exact ⟨.nil hj, by simp [Move.price]⟩
            exact ih2 x _ _ _ hI hw
        | down _ _ _ _ hq => cases hq
    · intro x m e p hI h
      cases h with
      | cons hs hw =>
        rcases hI.step hs with ⟨m', h1, h2⟩ | ⟨y, α, rfl, h1, h2, h3, h4⟩
        · obtain ⟨h5, h6, h7⟩ := ih2 x m' _ _ h2 hw
          have e1 : decodeFrom K.word (some m) (s :: g) = decodeFrom K.word (some m') g := by
            simp [decodeFrom, h1]
          rw [List.append_assoc] at h6 h7
          rw [e1]
          exact ⟨h5, h6, h7⟩
        · obtain ⟨h5, h6, h7⟩ := ih1 y hw
          have e1 : decodeFrom K.word (some m) (s :: g) = α ++ decodeFrom K.word none g := by
            simp [decodeFrom, h1]
          rw [e1]
          refine ⟨h2.append h5, ?_, fun hT => ?_⟩
          · rw [play_append h2]
            have h8 : e ++ s :: g = (e ++ [s]) ++ g := by simp
            rw [h8]
            exact (h3.right g).trans (Deform.left (X := K.fine) (play_walk h2) h6)
          · have h9 := h4 hT
            have h10 := h7 hT
            simp at h9 ⊢
            omega

/-- (a) Every fine walk from the state `v` to the state `w` decodes to a word that is
legal from `v` to `w`. -/
theorem decode_legal {g : List (Move V C I)} (h : FineWalk K v g w) :
    Legal K v (decode K g) w := ((decode_main K w g).1 v h).1

/-- (a) The decoded word lies in the class of the fine walk. The fine walk can be
deformed into the fine walk that plays the word. -/
theorem decode_same {g : List (Move V C I)} (h : FineWalk K v g w) :
    FineSame K v g (play K v (decode K g)) := ((decode_main K w g).1 v h).2.1

/-- (b) If the cells are high enough, then the decoded word is not longer than the
price of the fine walk. -/
theorem decode_price (hT : K.Tall) {g : List (Move V C I)} (h : FineWalk K v g w) :
    (decode K g).length ≤ K.price g := ((decode_main K w g).1 v h).2.2 hT

/-- (c) A legal word is played by a fine walk with the same ends, its price is exactly
the length of the word, and it decodes to the word itself. -/
theorem play_exact {α : List (Letter C)} (h : Legal K v α w) :
    FineWalk K v (play K v α) w ∧ K.price (play K v α) = α.length ∧
      decode K (play K v α) = α := by
  refine ⟨play_walk h, ?_, ?_⟩
  · induction h with
    | nil => rfl
    | cons hs _ ih => rw [play_cons hs]; simp [ih, along, Move.price, Nat.add_comm]
  · induction h with
    | nil => rfl
    | cons hs _ ih =>
      rw [play_cons hs]
      show _ :: decode K _ = _
      rw [ih]

end Decoder

/-! ## 5. Classes of fine walks are classes of words -/

/-- The word below one fine step, when every cell is pushed down to its boundary and
its apex is pushed along the boundary to the base of the cell. -/
def floorStep (word : I → List (Letter C)) : Move V C I → List (Letter C)
  | .edge c _ s => [(c, s)]
  | .up _ _ _ _ => []
  | .down _ _ _ _ => []
  | .turn i _ j _ => (word i)[j]?.toList
  | .unturn i _ j _ => rev opp (word i)[j]?.toList
  | .rise i _ j => rev opp ((word i).take j)
  | .fall i _ j => (word i).take j

/-- The word below a fine walk. -/
def floor (word : I → List (Letter C)) : List (Move V C I) → List (Letter C)
  | [] => []
  | s :: g => floorStep word s ++ floor word g

/-- `Foot K p x`: the point `p` is pushed down to the state `x`. -/
inductive Foot (K : Rules V C I) : Pt V I → V → Prop
  | state (x : V) : Foot K (.state x) x
  | ring {i : I} {v x : V} {j h : Nat} : K.cell i v → Corner K i v j x →
      Foot K (.ring i v j h) x
  | apex {i : I} {v : V} : K.cell i v → Foot K (.apex i v) v

section Floor

variable {K : Rules V C I} {i : I} {v x y w : V} {p q : Pt V I}

theorem floor_append (word : I → List (Letter C)) (g h : List (Move V C I)) :
    floor word (g ++ h) = floor word g ++ floor word h := by
  induction g with
  | nil => rfl
  | cons s g ih => simp [floor, ih]

theorem floorStep_inv (word : I → List (Letter C)) (s : Move V C I) :
    floorStep word s.inv = rev opp (floorStep word s) := by
  cases s <;> simp [Move.inv, floorStep, rev_rev opp_opp] <;> rfl

theorem At.foot {j h : Nat} (hc : K.cell i v) (a : At K i v j h p) (hx : Corner K i v j x) :
    Foot K p x := by
  cases a with
  | rim hx' => cases corner_same hx hx'; exact .state _
  | ring => exact .ring hc hx

theorem At.corner {j h : Nat} (a : At K i v j h p) (hx : Foot K p x) :
    Corner K i v j x := by
  cases a with
  | rim hx' => cases hx; exact hx'
  | ring => cases hx with | ring _ hx => exact hx

theorem floorStep_walk {s : Move V C I} (hs : FineGo K s p q) (hx : Foot K p x) :
    ∃ y, Foot K q y ∧ Legal K x (floorStep K.word s) y := by
  cases hs with
  | @edge c _ y h => cases hx; exact ⟨y, .state y, .one h⟩
  | @edgeBack c y _ h => cases hx; exact ⟨y, .state y, .one (K.undo h)⟩
  | up hc _ _ hp hq => exact ⟨x, hq.foot hc (hp.corner hx), .nil _⟩
  | down hc _ _ hp hq => exact ⟨x, hp.foot hc (hq.corner hx), .nil _⟩
  | @turn i v j h _ hc hj hh hk =>
    subst hk
    cases hx with
    | ring _ hx =>
      obtain ⟨l, hl⟩ := exists_get hj
      obtain ⟨y, h1, h2⟩ := corner_next hc hl hx
      refine ⟨y, .ring hc h2, ?_⟩
      simp only [floorStep, hl]
      exact .one h1
  | @unturn i v j h _ hc hj hh hk =>
    subst hk
    cases hx with
    | ring _ hx =>
      obtain ⟨l, hl⟩ := exists_get hj
      obtain ⟨y, h1, h2⟩ := corner_prev hc hl hx
      refine ⟨y, .ring hc h2, ?_⟩
      simp only [floorStep, hl]
      exact .one (K.undo h1)
  | rise hc hj hh =>
    cases hx with
    | ring _ hx => exact ⟨_, .apex hc, Walk.back (X := K.coarse) hx⟩
  | @fall i v j h hc hj hh =>
    cases hx
    obtain ⟨y, hy⟩ := corner_exists hc j
    exact ⟨y, .ring hc hy, hy⟩

theorem floor_walk {g : List (Move V C I)} (hg : Walk K.fine.go p g q) :
    ∀ {x : V}, Foot K p x → ∃ y, Foot K q y ∧ Legal K x (floor K.word g) y := by
  induction hg with
  | nil => intro x hx; exact ⟨x, hx, .nil _⟩
  | cons hs _ ih =>
    intro x hx
    obtain ⟨y, hy, h1⟩ := floorStep_walk hs hx
    obtain ⟨z, hz, h2⟩ := ih hy
    exact ⟨z, hz, h1.append h2⟩

/-- A filled loop of the fine space lies over a word that can be shrunk to nothing. -/
theorem floor_fill {d : List (Move V C I)} (hd : FineFill K p d) (hx : Foot K p x) :
    Same K x (floor K.word d) [] := by
  cases hd with
  | @low i v j l _ y hc hl hx' hs =>
    cases hx
    have := Deform.pair (X := K.coarse) hs []
    simpa [floor, floorStep, along, hl, rev] using this
  | @high i v j h hc hj hh =>
    cases hx with
    | ring _ hx =>
      obtain ⟨l, hl⟩ := exists_get hj
      obtain ⟨y, hs, _⟩ := corner_next hc hl hx
      have := Deform.pair (X := K.coarse) hs []
      simpa [floor, floorStep, hl, rev] using this
  | @cap i v j hc hj =>
    cases hx with
    | ring _ hx =>
      obtain ⟨l, hl⟩ := exists_get hj
      obtain ⟨y, hs, hy⟩ := corner_next hc hl hx
      by_cases e : j + 1 = (K.word i).length
      · -- the last corner: the loop is the boundary word, started at its last letter
        have e1 : next (K.word i).length j = 0 := by simp [next, e]
        rw [e1] at hy
        cases hy
        have e2 : (K.word i).take j ++ [l] = K.word i := by
          rw [← take_step hl, e, List.take_length]
        have h1 : Same K v ((K.word i).take j ++ [l]) [] := by
          rw [e2]; exact Deform.filled (X := K.coarse) ⟨i, hc, rfl⟩
        have h2 : Same K x ((l :: (K.word i).take j) ++ [l]) ([] ++ [l]) :=
          Deform.step (X := K.coarse) hs h1
        have h3 : Legal K x (l :: (K.word i).take j) x := .cons hs hx
        have h4 := Deform.cancel_right (X := K.coarse) (.one hs) h3 (.nil x) h2
        simpa [floor, floorStep, hl, e1] using h4
      · have e1 : next (K.word i).length j = j + 1 := by simp [next, e]
        have h1 := Deform.pair (X := K.coarse) hs
          (rev opp ((K.word i).take j) ++ ((K.word i).take j ++ []))
        have h2 := Deform.cancel (X := K.coarse) (Walk.back (X := K.coarse) hx) []
        have e2 : rev K.coarse.inv (rev K.coarse.inv ((K.word i).take j)) = (K.word i).take j :=
          rev_rev opp_opp _
        rw [e2] at h2
        have h3 := h1.trans h2
        have e3 : rev opp ((K.word i).take (j + 1)) = opp l :: rev opp ((K.word i).take j) := by
          rw [take_step hl, rev_append]; rfl
        simpa [floor, floorStep, hl, e1, e3] using h3

/-- Deformable fine walks lie over equivalent words. -/
theorem floor_deform {g h : List (Move V C I)} (e : Deform K.fine p g h)
    (hx : Foot K p x) : Same K x (floor K.word g) (floor K.word h) := by
  induction e with
  | near n =>
    cases n with
    | @pair a s q t b ha hs =>
      obtain ⟨y, hy, h1⟩ := floor_walk ha hx
      obtain ⟨z, _, h2⟩ := floorStep_walk hs hy
      have h3 := Deform.cancel (X := K.coarse) h2 (floor K.word b)
      have h4 : floorStep K.word (K.fine.inv s) = rev opp (floorStep K.word s) :=
        floorStep_inv K.word s
      simp only [floor_append, floor, h4]
      exact (Deform.left (X := K.coarse) h1 h3).symm
    | @fill a d q b ha hd =>
      obtain ⟨y, hy, h1⟩ := floor_walk ha hx
      have h2 := (floor_fill hd hy).right (floor K.word b)
      simp only [floor_append]
      exact (Deform.left (X := K.coarse) h1 h2).symm
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem floor_play {α : List (Letter C)} (h : Legal K v α w) :
    floor K.word (play K v α) = α := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [play_cons hs]; simp [floor, floorStep, along, ih]

/-- Equivalent words are played by deformable fine walks. -/
theorem play_deform {α β : List (Letter C)} (e : Same K v α β) :
    FineSame K v (play K v α) (play K v β) := by
  induction e with
  | near n =>
    cases n with
    | @pair a s q t b ha hs =>
      have hb := K.undo hs
      rw [play_append ha, play_append ha]
      show FineSame K v _ (play K v a ++ play K q (s :: opp s :: b))
      rw [play_cons hs, play_cons hb]
      have h1 := Deform.pair (X := K.fine) (FineGo.along hs) (play K q b)
      have e1 : K.fine.inv (along s q t) = along (opp s) t q := along_inv s q t
      rw [e1] at h1
      exact (Deform.left (X := K.fine) (play_walk ha) h1).symm
    | @fill a d q b ha hd =>
      obtain ⟨i, hc, rfl⟩ := hd
      have hw := K.closed hc
      rw [play_append ha, play_append ha, play_append hw]
      have hm := K.word_pos i
      obtain ⟨q', hq', h1, h2⟩ := rim_sweep hc (Rim.around hm) (corner_zero K i q)
      cases hq'
      have sp : Walk K.fine.go (.state q) (spoke i q 0 0 (K.height i)) (.apex i q) :=
        spoke_walk hc hm (K.height i) (.rim (corner_zero K i q))
          (by have := K.height_pos i; omega) (by omega)
      have h3 : FineSame K q (play K q (K.word i)) [] :=
        Deform.cancel_right (X := K.fine) sp (play_walk hw) (.nil _) h2
      exact (Deform.left (X := K.fine) (play_walk ha) (h3.right _)).symm
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- (d) Two legal words are deformable as fine walks exactly when they are equivalent
as words. -/
theorem play_same_iff {x y : V} {α β : List (Letter C)} (hα : Legal K v α x)
    (hβ : Legal K v β y) :
    FineSame K v (play K v α) (play K v β) ↔ Same K v α β := by
  refine ⟨fun h => ?_, play_deform⟩
  have := floor_deform h (.state v)
  rwa [floor_play hα, floor_play hβ] at this

/-- (d) Two fine walks are deformable into each other exactly when their decoded words
are equivalent. -/
theorem decode_same_iff {x y : V} {g h : List (Move V C I)} (hg : FineWalk K v g x)
    (hh : FineWalk K v h y) :
    FineSame K v g h ↔ Same K v (decode K g) (decode K h) := by
  rw [← play_same_iff (decode_legal hg) (decode_legal hh)]
  exact ⟨fun e => ((decode_same hg).symm.trans e).trans (decode_same hh),
    fun e => ((decode_same hg).trans e).trans (decode_same hh).symm⟩

end Floor

/-- `n` is the least number with the property `Q`. -/
def Least (Q : Nat → Prop) (n : Nat) : Prop := Q n ∧ ∀ k, Q k → n ≤ k

theorem exists_least {Q : Nat → Prop} (h : ∃ k, Q k) : ∃ n, Least Q n := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hs : ∃ j, j < k ∧ Q j
    · obtain ⟨j, hj, hq⟩ := hs; exact ih j hj hq
    · exact ⟨k, hk, fun j hj => Nat.le_of_not_lt fun h => hs ⟨j, h, hj⟩⟩

theorem Least.unique {Q : Nat → Prop} {m n : Nat} (h : Least Q m) (k : Least Q n) : m = n :=
  Nat.le_antisymm (h.2 n k.1) (k.2 m h.1)

/-- If the same budgets are enough for two goals, then their least costs agree. -/
theorem least_of_budget {Q R : Nat → Prop}
    (h : ∀ b, (∃ k, k ≤ b ∧ Q k) ↔ (∃ k, k ≤ b ∧ R k)) (hQ : ∃ k, Q k) :
    ∃ n, Least Q n ∧ Least R n := by
  obtain ⟨n, hn⟩ := exists_least hQ
  refine ⟨n, hn, ?_, ?_⟩
  · obtain ⟨k, hk, hr⟩ := (h n).1 ⟨n, Nat.le_refl _, hn.1⟩
    obtain ⟨j, hj, hq⟩ := (h k).2 ⟨k, Nat.le_refl _, hr⟩
    have := hn.2 j hq
    have e : k = n := by omega
    exact e ▸ hr
  · intro k hr
    obtain ⟨j, hj, hq⟩ := (h k).2 ⟨k, Nat.le_refl _, hr⟩
    exact Nat.le_trans (hn.2 j hq) hj

section Classes

variable {K : Rules V C I} {v w : V}

/-- (d) Budget version. A class has a fine walk for at most `b` coins exactly when it
has a legal word with at most `b` letters. -/
theorem class_budget (hT : K.Tall) {g : List (Move V C I)} (hg : FineWalk K v g w) (b : Nat) :
    (∃ k, k ≤ b ∧ ∃ h, FineWalk K v h w ∧ FineSame K v g h ∧ K.price h = k) ↔
    (∃ k, k ≤ b ∧ ∃ β, Legal K v β w ∧ Same K v (decode K g) β ∧ β.length = k) := by
  constructor
  · rintro ⟨_, hk, h, hw, hs, rfl⟩
    exact ⟨_, Nat.le_trans (decode_price hT hw) hk, _, decode_legal hw,
      (decode_same_iff hg hw).1 hs, rfl⟩
  · rintro ⟨_, hk, β, hw, hs, rfl⟩
    obtain ⟨h1, h2, _⟩ := play_exact hw
    exact ⟨_, hk, _, h1, (decode_same hg).trans (play_deform hs), h2⟩

/-- (d) In the class of every fine walk from `v` to `w` the least price is attained,
and it is the least length of a word in the same class. -/
theorem class_price (hT : K.Tall) {g : List (Move V C I)} (hg : FineWalk K v g w) :
    ∃ n, Least (fun k => ∃ h, FineWalk K v h w ∧ FineSame K v g h ∧ K.price h = k) n ∧
      Least (fun k => ∃ β, Legal K v β w ∧ Same K v (decode K g) β ∧ β.length = k) n :=
  least_of_budget (class_budget hT hg) ⟨_, g, hg, .refl _, rfl⟩

/-- (d) The same for the class of a word. -/
theorem word_price (hT : K.Tall) {α : List (Letter C)} (hα : Legal K v α w) :
    ∃ n, Least (fun k => ∃ h, FineWalk K v h w ∧ FineSame K v (play K v α) h ∧
        K.price h = k) n ∧
      Least (fun k => ∃ β, Legal K v β w ∧ Same K v α β ∧ β.length = k) n := by
  obtain ⟨h1, _, h3⟩ := play_exact hα
  have := class_price hT h1
  rwa [h3] at this

/-- The same when all classes are allowed. The cheapest fine walk from `v` to `w` costs
as much as the shortest legal word has letters. -/
theorem shortest_price (hT : K.Tall) (h : ∃ α, Legal K v α w) :
    ∃ n, Least (fun k => ∃ h, FineWalk K v h w ∧ K.price h = k) n ∧
      Least (fun k => ∃ β, Legal K v β w ∧ β.length = k) n := by
  obtain ⟨α, hα⟩ := h
  refine least_of_budget (fun b => ⟨?_, ?_⟩) ⟨_, _, play_walk hα, rfl⟩
  · rintro ⟨_, hk, h, hw, rfl⟩
    exact ⟨_, Nat.le_trans (decode_price hT hw) hk, _, decode_legal hw, rfl⟩
  · rintro ⟨_, hk, β, hw, rfl⟩
    exact ⟨_, hk, _, play_walk hw, (play_exact hw).2.1⟩

end Classes

section Reduced

variable [DecidableEq C] {K : Rules V C I} {v w x : V} {l : Letter C} {α β : List (Letter C)}

/-- Put one command in front of a word. If the word starts with the reverse command, then
the two cancel. -/
def push (l : Letter C) : List (Letter C) → List (Letter C)
  | [] => [l]
  | k :: β => if k = opp l then β else l :: k :: β

/-- The free reduction of a word. Neighbours that undo each other are removed until there
are none left. -/
def reduce (α : List (Letter C)) : List (Letter C) := α.foldr push []

/-- A word is reduced when no command is followed at once by its reverse. -/
def Reduced : List (Letter C) → Prop
  | [] => True
  | [_] => True
  | l :: k :: β => k ≠ opp l ∧ Reduced (k :: β)

theorem push_reduced (l : Letter C) (h : Reduced β) : Reduced (push l β) := by
  cases β with
  | nil => trivial
  | cons k β =>
    by_cases hk : k = opp l
    · have e : push l (k :: β) = β := if_pos hk
      rw [e]
      cases β with
      | nil => trivial
      | cons j β => exact h.2
    · have e : push l (k :: β) = l :: k :: β := if_neg hk
      rw [e]
      exact ⟨hk, h⟩

/-- The free reduction is a reduced word. -/
theorem reduce_reduced (α : List (Letter C)) : Reduced (reduce α) := by
  induction α with
  | nil => trivial
  | cons l α ih => exact push_reduced l ih

/-- A reduced word is its own free reduction. -/
theorem reduce_of_reduced : ∀ {α : List (Letter C)}, Reduced α → reduce α = α
  | [], _ => rfl
  | [_], _ => rfl
  | l :: k :: β, h => by
    show push l (reduce (k :: β)) = _
    rw [reduce_of_reduced h.2]
    exact if_neg h.1

theorem push_push (l : Letter C) (h : Reduced β) : push l (push (opp l) β) = β := by
  cases β with
  | nil => exact if_pos rfl
  | cons k β =>
    by_cases hk : k = opp (opp l)
    · have e : push (opp l) (k :: β) = β := if_pos hk
      rw [e]
      rw [opp_opp] at hk
      subst hk
      cases β with
      | nil => rfl
      | cons j β => exact if_neg h.1
    · have e : push (opp l) (k :: β) = opp l :: k :: β := if_neg hk
      rw [e]
      exact if_pos rfl

/-- Inserting or deleting a cancelling pair does not change the free reduction. -/
theorem reduce_pair (α β : List (Letter C)) (l : Letter C) :
    reduce (α ++ l :: opp l :: β) = reduce (α ++ β) := by
  unfold reduce
  rw [List.foldr_append, List.foldr_append]
  exact congrArg (fun z => List.foldr push z α) (push_push l (reduce_reduced β))

theorem push_length (l : Letter C) (β : List (Letter C)) :
    (push l β).length ≤ β.length + 1 := by
  cases β with
  | nil => exact Nat.le_refl _
  | cons k β =>
    by_cases hk : k = opp l
    · have e : push l (k :: β) = β := if_pos hk
      rw [e]
      simp only [List.length_cons]
      omega
    · have e : push l (k :: β) = l :: k :: β := if_neg hk
      rw [e]
      exact Nat.le_refl _

/-- The free reduction is never longer than the word. -/
theorem reduce_length (α : List (Letter C)) : (reduce α).length ≤ α.length := by
  induction α with
  | nil => exact Nat.le_refl _
  | cons l α ih => exact Nat.le_trans (push_length l _) (Nat.succ_le_succ ih)

theorem push_legal (hs : K.step l v = some x) (h : Legal K x β w) :
    Legal K v (push l β) w ∧ Same K v (l :: β) (push l β) := by
  cases β with
  | nil => exact ⟨.cons hs h, .refl _⟩
  | cons k β =>
    by_cases hk : k = opp l
    · have e : push l (k :: β) = β := if_pos hk
      rw [e]
      subst hk
      cases h with
      | cons h1 h2 =>
        cases K.coarse.det h1 (K.undo hs)
        exact ⟨h2, Deform.pair (X := K.coarse) hs β⟩
    · have e : push l (k :: β) = l :: k :: β := if_neg hk
      rw [e]
      exact ⟨.cons hs h, .refl _⟩

/-- The free reduction of a legal word is legal between the same states, and it is
equivalent to the word. -/
theorem reduce_legal (h : Legal K v α w) :
    Legal K v (reduce α) w ∧ Same K v α (reduce α) := by
  induction h with
  | nil => exact ⟨.nil _, .refl _⟩
  | cons hs _ ih =>
    obtain ⟨h1, h2⟩ := push_legal hs ih.1
    exact ⟨h1, (Deform.step (X := K.coarse) hs ih.2).trans h2⟩

/-- (a) and (b) for the free reduction of the decoded word. It is a reduced word, it is
legal from `v` to `w`, it lies in the class of the fine walk, and if the cells are high
enough, then it is not longer than the price. -/
theorem decode_reduced {g : List (Move V C I)} (h : FineWalk K v g w) :
    Reduced (reduce (decode K g)) ∧ Legal K v (reduce (decode K g)) w ∧
      FineSame K v g (play K v (reduce (decode K g))) ∧
      (K.Tall → (reduce (decode K g)).length ≤ K.price g) := by
  obtain ⟨h1, h2⟩ := reduce_legal (decode_legal h)
  exact ⟨reduce_reduced _, h1, (decode_same h).trans (play_deform h2),
    fun hT => Nat.le_trans (reduce_length _) (decode_price hT h)⟩

/-- (c) for the free reduction. The fine walk that plays a legal word decodes to the free
reduction of the word. -/
theorem play_reduced (h : Legal K v α w) :
    reduce (decode K (play K v α)) = reduce α := by
  rw [(play_exact h).2.2]

end Reduced

/-! ## 6. The controller sees only labels -/

/-- Forget the state at a point of the fine space. -/
def Pt.forget : Pt V I → Pt Unit I
  | .state _ => .state ()
  | .ring i _ j h => .ring i () j h
  | .apex i _ => .apex i ()

/-- Forget the state in a fine step. The command, its direction, the name of the
cell, the position and the height are kept. -/
def Move.forget : Move V C I → Move Unit C I
  | .edge c _ s => .edge c () s
  | .up i _ j h => .up i () j h
  | .down i _ j h => .down i () j h
  | .turn i _ j h => .turn i () j h
  | .unturn i _ j h => .unturn i () j h
  | .rise i _ j => .rise i () j
  | .fall i _ j => .fall i () j

/-- The label reading of a fine walk. -/
def label (g : List (Move V C I)) : List (Move Unit C I) := g.map Move.forget

theorem one_state {go : Letter C → Unit → Unit → Prop} (h : ∀ l, go l () ())
    (α : List (Letter C)) : Walk go () α () := by
  induction α with
  | nil => exact .nil _
  | cons l α ih => exact .cons (h l) ih

/-- The control rules. There is one state, every command is a loop there, and each
cell name that is used anywhere is glued in once. -/
def Rules.control (K : Rules V C I) : Rules Unit C I where
  step _ _ := some ()
  undo _ := rfl
  word := K.word
  word_pos := K.word_pos
  cell i _ := ∃ v, K.cell i v
  closed := by
    intro i u _
    cases u
    refine one_state ?_ _
    intro _
    rfl
  height := K.height
  height_pos := K.height_pos
  cap := K.cap

section Control

variable {K : Rules V C I} {v w v' w' : V} {p q p' q' : Pt V I}

theorem decodeStep_forget (word : I → List (Letter C)) (m : Option (Memory C))
    (s : Move V C I) : decodeStep word m s.forget = decodeStep word m s := by
  cases s with
  | up i v j h => cases h <;> rfl
  | down i v j h => cases h <;> rfl
  | _ => rfl

theorem decodeFrom_label (word : I → List (Letter C)) (g : List (Move V C I)) :
    ∀ m, decodeFrom word m (label g) = decodeFrom word m g := by
  induction g with
  | nil => intro m; rfl
  | cons s g ih =>
    intro m
    show (decodeStep word m s.forget).2 ++
      decodeFrom word (decodeStep word m s.forget).1 (label g) = _
    rw [decodeStep_forget, ih]
    rfl

/-- (e) The decoded word can be computed from the label reading alone. -/
theorem decode_label (K : Rules V C I) (g : List (Move V C I)) :
    decode K.control (label g) = decode K g := decodeFrom_label K.word g none

/-- (e) The price can be computed from the label reading alone. -/
theorem price_label (K : Rules V C I) (g : List (Move V C I)) :
    K.control.price (label g) = K.price g := by
  induction g with
  | nil => rfl
  | cons s g ih =>
    show s.forget.price K.cap + K.control.price (label g) = s.price K.cap + K.price g
    rw [ih]
    cases s <;> rfl

theorem corner_forget {i : I} {j : Nat} : Corner K.control i () j () := by
  refine one_state ?_ _
  intro _
  rfl

theorem At.forget {i : I} {j h : Nat} (a : At K i v j h p) :
    At K.control i () j h p.forget := by
  cases a with
  | @rim x _ => exact .rim corner_forget
  | ring h => exact .ring h

theorem FineGo.forget {s : Move V C I} (hs : FineGo K s p q) :
    FineGo K.control s.forget p.forget q.forget := by
  cases hs with
  | edge h => exact .edge rfl
  | edgeBack h => exact .edgeBack rfl
  | up hc hj hh hp hq => exact .up ⟨_, hc⟩ hj hh hp.forget hq.forget
  | down hc hj hh hp hq => exact .down ⟨_, hc⟩ hj hh hp.forget hq.forget
  | turn hc hj hh hk => exact .turn ⟨_, hc⟩ hj hh hk
  | unturn hc hj hh hk => exact .unturn ⟨_, hc⟩ hj hh hk
  | rise hc hj hh => exact .rise ⟨_, hc⟩ hj hh
  | fall hc hj hh => exact .fall ⟨_, hc⟩ hj hh

/-- The label reading of a fine walk is a fine walk of the control rules. -/
theorem label_walk {g : List (Move V C I)} (hg : Walk K.fine.go p g q) :
    Walk K.control.fine.go p.forget (label g) q.forget := by
  induction hg with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (FineGo.forget hs) ih

theorem along_forget (l : Letter C) (x y : V) :
    (along l x y : Move V C I).forget = along l () () := by
  rcases l with ⟨c, _ | _⟩ <;> rfl

theorem forget_inv (s : Move V C I) : s.inv.forget = s.forget.inv := by
  cases s <;> rfl

theorem FineFill.forget {d : List (Move V C I)} (hd : FineFill K p d) :
    FineFill K.control p.forget (label d) := by
  cases hd with
  | @low i v j l x y hc hl hx hs =>
    have := FineFill.low (K := K.control) (i := i) (v := ()) (j := j) (l := l) (x := ())
      (y := ()) ⟨v, hc⟩ hl corner_forget rfl
    simpa [label, along_forget, Move.forget, Pt.forget, Rules.control] using this
  | high hc hj hh => exact .high ⟨_, hc⟩ hj hh
  | cap hc hj => exact .cap ⟨_, hc⟩ hj

/-- Deformable fine walks have deformable label readings. -/
theorem label_deform {g h : List (Move V C I)} (e : Deform K.fine p g h) :
    Deform K.control.fine p.forget (label g) (label h) := by
  induction e with
  | near n =>
    cases n with
    | @pair a s q t b ha hs =>
      have h1 := Near.pair (X := K.control.fine) (label b) (label_walk ha) (FineGo.forget hs)
      have h2 : K.control.fine.inv s.forget = (K.fine.inv s).forget := (forget_inv s).symm
      rw [h2] at h1
      simpa [label] using Deform.near h1
    | @fill a d q b ha hd =>
      have h1 := Near.fill (X := K.control.fine) (label b) (label_walk ha) (FineFill.forget hd)
      simpa [label] using Deform.near h1
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- From a known point a label has at most one meaning. -/
theorem FineGo.determined {s s' : Move V C I} (hs : FineGo K s p q) (hs' : FineGo K s' p q')
    (e : s.forget = s'.forget) : s = s' := by
  cases hs with
  | edge h =>
    cases hs' with
    | edge h' => cases e; rfl
    | _ => cases e
  | edgeBack h =>
    cases hs' with
    | edgeBack h' => cases e; cases K.injective h h'; rfl
    | _ => cases e
  | up hc hj hh hp hq =>
    cases hs' with
    | up hc' _ _ hp' _ =>
      cases e
      cases hp with
      | rim hx => cases hp' with | rim hx' => cases corner_base hx hx'; rfl
      | ring => cases hp'; rfl
    | _ => cases e
  | down hc hj hh hp hq =>
    cases hs' with
    | down hc' _ _ _ hq' => cases e; cases hq; cases hq'; rfl
    | _ => cases e
  | turn =>
    cases hs' with
    | turn => cases e; rfl
    | _ => cases e
  | unturn =>
    cases hs' with
    | unturn => cases e; rfl
    | _ => cases e
  | rise =>
    cases hs' with
    | rise => cases e; rfl
    | _ => cases e
  | fall =>
    cases hs' with
    | fall => cases e; rfl
    | _ => cases e

/-- The start and the label reading together determine the whole fine walk. -/
theorem label_lift_unique {g : List (Move V C I)} (hg : Walk K.fine.go p g q) :
    ∀ {h : List (Move V C I)}, Walk K.fine.go p h q' → label g = label h → g = h := by
  induction hg with
  | nil =>
    intro h hh e
    cases h with
    | nil => rfl
    | cons => cases e
  | cons hs _ ih =>
    intro h hh e
    cases hh with
    | nil => cases e
    | cons hs' hw =>
      simp only [label, List.map_cons, List.cons.injEq] at e
      cases FineGo.determined hs hs' e.1
      cases K.fine.det hs hs'
      rw [ih hw e.2]

/-- The label reading of a played word depends only on the word. -/
theorem label_play {α : List (Letter C)} (h : Legal K v α w) :
    label (play K v α) = (play K.control () α : List (Move Unit C I)) := by
  induction h with
  | nil => rfl
  | @cons l x y t α hs _ ih =>
    rw [play_cons hs]
    have h1 : K.control.step l () = some () := rfl
    rw [play_cons h1]
    show (along l x y).forget :: label _ = _
    rw [ih, along_forget]

/-- (e) The controller version. A controller sees only the label reading of a fine walk
from `v` to `w`. From this reading it computes a word and a price without knowing the
state. They are the word and the price of the fine walk. The word is legal from the
actual start `v`, it leads to the actual end `w`, and it lies in the class of the
fine walk. -/
theorem controller {g : List (Move V C I)} (hg : FineWalk K v g w) :
    FineWalk K.control () (label g) () ∧
    decode K.control (label g) = decode K g ∧
    K.control.price (label g) = K.price g ∧
    Legal K v (decode K.control (label g)) w ∧
    FineSame K v g (play K v (decode K.control (label g))) := by
  refine ⟨label_walk hg, decode_label K g, price_label K g, ?_, ?_⟩
  · rw [decode_label]; exact decode_legal hg
  · rw [decode_label]; exact decode_same hg

/-- (e) Two fine walks with the same label reading have the same word and the same price.
They may start at different states. The one word is legal from both starts and leads
to both ends. -/
theorem same_label {g h : List (Move V C I)} (hg : FineWalk K v g w)
    (hh : FineWalk K v' h w') (e : label g = label h) :
    decode K g = decode K h ∧ K.price g = K.price h ∧
      Legal K v (decode K g) w ∧ Legal K v' (decode K g) w' := by
  have h1 : decode K g = decode K h := by rw [← decode_label, e, decode_label]
  refine ⟨h1, by rw [← price_label, e, price_label], decode_legal hg, ?_⟩
  rw [h1]; exact decode_legal hh

end Control

end FineSpace

/-! ## 7. A machine whose play space reads into the fine space -/

section Machines

variable {V C I P M : Type}

/-- The points of the fine space that really occur. -/
inductive Real (K : Rules V C I) : Pt V I → Prop
  | state (x : V) : Real K (.state x)
  | ring {i : I} {v : V} {j h : Nat} : K.cell i v → j < (K.word i).length →
      h < K.height i → Real K (.ring i v j (h + 1))
  | apex {i : I} {v : V} : K.cell i v → Real K (.apex i v)

theorem At.real {K : Rules V C I} {i : I} {v : V} {j h : Nat} {p : Pt V I}
    (hc : K.cell i v) (hj : j < (K.word i).length) (hh : h ≤ K.height i)
    (a : At K i v j h p) : Real K p := by
  cases a with
  | rim => exact .state _
  | ring h => exact .ring hc hj (by omega)

theorem FineGo.real {K : Rules V C I} {s : Move V C I} {p q : Pt V I}
    (hs : FineGo K s p q) : Real K p := by
  cases hs with
  | edge => exact .state _
  | edgeBack => exact .state _
  | up hc hj hh hp _ => exact hp.real hc hj (by omega)
  | down hc hj hh _ hq => exact hq.real hc hj (by omega)
  | turn hc hj hh _ => exact .ring hc hj hh
  | unturn hc hj hh hk => subst hk; exact .ring hc (next_lt hj) hh
  | @rise i v j h hc hj hh =>
    have := K.height_pos i
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    exact .ring hc hj (by omega)
  | fall hc => exact .apex hc

theorem FineFill.real {K : Rules V C I} {d : List (Move V C I)} {p : Pt V I}
    (hd : FineFill K p d) : Real K p := by
  cases hd with
  | low => exact .state _
  | high hc hj hh => exact .ring hc hj (by omega)
  | @cap i v j hc hj =>
    have := K.height_pos i
    obtain ⟨k, hk⟩ : ∃ k, K.height i = k + 1 := ⟨K.height i - 1, by omega⟩
    rw [hk]
    exact .ring hc hj (by omega)

/-- A machine over the rules `K`. `P` is its set of poses and `M` is its set of moves.

* `body` says which moves lead from which pose to which pose. Each move has a reverse.
  It also names the loops of moves that are filled in.
* `spot p` is the point of the fine space where the pose `p` is read. `read m` is the
  fine step that the move `m` performs, or `none` if the move is not noticed. Undoing a
  move undoes its reading.
* `seat x` is a chosen pose over the point `x`. For every fine step there is a play
  `lift s` between the two seats that reads as exactly this step.
* `home p` is a play from the pose `p` to the seat over the same point. It is not
  noticed.

Nothing else is asked. The machine may have many poses over one point. -/
structure Machine (K : Rules V C I) (P M : Type) where
  body : Space P M
  spot : P → Pt V I
  read : M → Option (Move V C I)
  read_move : ∀ {m p q s}, body.go m p q → read m = some s → FineGo K s (spot p) (spot q)
  read_stay : ∀ {m p q}, body.go m p q → read m = none → spot p = spot q
  read_back : ∀ {m p q}, body.go m p q → read (body.inv m) = (read m).map Move.inv
  seat : Pt V I → P
  seat_spot : ∀ {x}, Real K x → spot (seat x) = x
  lift : Move V C I → List M
  lift_walk : ∀ {s x y}, FineGo K s x y → Walk body.go (seat x) (lift s) (seat y)
  lift_read : ∀ {s x y}, FineGo K s x y → (lift s).filterMap read = [s]
  home : P → List M
  home_walk : ∀ p, Walk body.go p (home p) (seat (spot p))
  home_read : ∀ p, (home p).filterMap read = []

namespace Machine

variable {K : Rules V C I} (T : Machine K P M) {p q : P} {v w : V}

/-- The fine walk that a play performs. -/
def reading (γ : List M) : List (Move V C I) := γ.filterMap T.read

/-- The word of a play. -/
def word (γ : List M) : List (Letter C) := decode K (T.reading γ)

/-- The price of a play is the price of its reading. Moves that are not noticed are
free. -/
def price (γ : List M) : Nat := K.price (T.reading γ)

/-- The play between seats that performs a fine walk. -/
def carry : List (Move V C I) → List M
  | [] => []
  | s :: g => T.lift s ++ carry g

theorem reading_append (γ δ : List M) :
    T.reading (γ ++ δ) = T.reading γ ++ T.reading δ := by
  simp [reading, List.filterMap_append]

theorem reading_cons (m : M) (γ : List M) :
    T.reading (m :: γ) = (T.read m).toList ++ T.reading γ := by
  cases h : T.read m with
  | none => rw [reading, List.filterMap_cons_none h]; rfl
  | some s => rw [reading, List.filterMap_cons_some h]; rfl

theorem carry_append (g h : List (Move V C I)) :
    T.carry (g ++ h) = T.carry g ++ T.carry h := by
  induction g with
  | nil => rfl
  | cons s g ih => simp [carry, ih]

theorem step_walk {m : M} (h : T.body.go m p q) :
    Walk K.fine.go (T.spot p) (T.read m).toList (T.spot q) := by
  cases e : T.read m with
  | none => rw [T.read_stay h e]; exact .nil _
  | some s => exact .one (T.read_move h e)

/-- Different states have different seats. -/
theorem seat_inj (h : T.seat (.state v) = T.seat (.state w)) : v = w := by
  have e := congrArg T.spot h
  rw [T.seat_spot (.state v), T.seat_spot (.state w)] at e
  cases e
  rfl

/-- The controller shows the same at every seat of a state. -/
theorem seat_label (v : V) : (T.spot (T.seat (.state v))).forget = .state () := by
  rw [T.seat_spot (.state v)]
  rfl

/-- A play from one pose to another reads as a fine walk between their points. -/
theorem reading_walk {γ : List M} (h : Walk T.body.go p γ q) :
    Walk K.fine.go (T.spot p) (T.reading γ) (T.spot q) := by
  induction h with
  | nil => exact .nil _
  | cons hm _ ih => rw [reading_cons]; exact (T.step_walk hm).append ih

/-- A play run backwards reads as the fine walk run backwards. -/
theorem reading_rev {γ : List M} (h : Walk T.body.go p γ q) :
    T.reading (rev T.body.inv γ) = rev Move.inv (T.reading γ) := by
  induction h with
  | nil => rfl
  | @cons m p q t γ hm _ ih =>
    rw [rev_cons, reading_append, ih, reading_cons, reading_cons, T.read_back hm, rev_append]
    cases T.read m <;> rfl

theorem carry_walk {x y : Pt V I} {g : List (Move V C I)} (h : Walk K.fine.go x g y) :
    Walk T.body.go (T.seat x) (T.carry g) (T.seat y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact (T.lift_walk hs).append ih

theorem reading_carry {x y : Pt V I} {g : List (Move V C I)} (h : Walk K.fine.go x g y) :
    T.reading (T.carry g) = g := by
  induction h with
  | nil => rfl
  | @cons s _ _ _ g hs _ ih =>
    show T.reading (T.lift s ++ T.carry g) = _
    rw [reading_append, ih]
    show (T.lift s).filterMap T.read ++ _ = _
    rw [T.lift_read hs]
    rfl

/-- From every pose to every pose, each fine walk between their points is performed by
a play that reads as exactly this fine walk. -/
theorem exists_play {g : List (Move V C I)} (h : Walk K.fine.go (T.spot p) g (T.spot q)) :
    ∃ γ, Walk T.body.go p γ q ∧ T.reading γ = g := by
  refine ⟨T.home p ++ (T.carry g ++ rev T.body.inv (T.home q)),
    (T.home_walk p).append ((T.carry_walk h).append (T.home_walk q).back), ?_⟩
  have h1 : T.reading (T.home p) = [] := T.home_read p
  have h2 : T.reading (T.home q) = [] := T.home_read q
  rw [reading_append, reading_append, T.reading_carry h, T.reading_rev (T.home_walk q), h1, h2]
  simp

/-- (a) and (b) for plays. Let a play lead from any pose over the state `v` to any pose
over the state `w`. Its word is legal from `v` to `w` and lies in the class of its
reading. If the cells are high enough, the word is not longer than the price. -/
theorem play_word (hp : T.spot p = .state v) (hq : T.spot q = .state w) {γ : List M}
    (h : Walk T.body.go p γ q) :
    Legal K v (T.word γ) w ∧ FineSame K v (T.reading γ) (play K v (T.word γ)) ∧
      (K.Tall → (T.word γ).length ≤ T.price γ) := by
  have h1 := T.reading_walk h
  rw [hp, hq] at h1
  exact ⟨decode_legal h1, decode_same h1, fun hT => decode_price hT h1⟩

/-- (a) and (b) for plays, with the free reduction of the word in place of the word. -/
theorem play_word_reduced [DecidableEq C] (hp : T.spot p = .state v)
    (hq : T.spot q = .state w) {γ : List M} (h : Walk T.body.go p γ q) :
    Reduced (reduce (T.word γ)) ∧ Legal K v (reduce (T.word γ)) w ∧
      FineSame K v (T.reading γ) (play K v (reduce (T.word γ))) ∧
      (K.Tall → (reduce (T.word γ)).length ≤ T.price γ) := by
  have h1 := T.reading_walk h
  rw [hp, hq] at h1
  exact decode_reduced h1

/-- (c) for plays. Every legal word from `v` to `w` is played between any two poses over
`v` and `w`, for a price that is exactly the length of the word. -/
theorem word_play (hp : T.spot p = .state v) (hq : T.spot q = .state w)
    {α : List (Letter C)} (h : Legal K v α w) :
    ∃ γ, Walk T.body.go p γ q ∧ T.reading γ = play K v α ∧ T.price γ = α.length ∧
      T.word γ = α := by
  obtain ⟨h1, h2, h3⟩ := play_exact h
  have h4 : Walk K.fine.go (T.spot p) (play K v α) (T.spot q) := by rw [hp, hq]; exact h1
  obtain ⟨γ, h5, h6⟩ := T.exists_play h4
  exact ⟨γ, h5, h6, by rw [price, h6, h2], by rw [word, h6, h3]⟩

/-- (d) for plays, where two plays count as alike when their readings are deformable in
the fine space. Two plays are alike exactly when their words are equivalent. -/
theorem alike_iff (hp : T.spot p = .state v) (hq : T.spot q = .state w) {γ δ : List M}
    (hγ : Walk T.body.go p γ q) (hδ : Walk T.body.go p δ q) :
    FineSame K v (T.reading γ) (T.reading δ) ↔ Same K v (T.word γ) (T.word δ) := by
  have h1 := T.reading_walk hγ
  have h2 := T.reading_walk hδ
  rw [hp, hq] at h1 h2
  exact decode_same_iff h1 h2

/-- (d) for plays. The least price of a play that is alike to `γ` is attained, and it is
the least length of a word that is equivalent to the word of `γ`. -/
theorem alike_price (hT : K.Tall) (hp : T.spot p = .state v) (hq : T.spot q = .state w)
    {γ : List M} (hγ : Walk T.body.go p γ q) :
    ∃ n, Least (fun k => ∃ δ, Walk T.body.go p δ q ∧
          FineSame K v (T.reading γ) (T.reading δ) ∧ T.price δ = k) n ∧
      Least (fun k => ∃ β, Legal K v β w ∧ Same K v (T.word γ) β ∧ β.length = k) n := by
  have h1 := T.reading_walk hγ
  rw [hp, hq] at h1
  obtain ⟨n, ⟨⟨g, h2, h3, h4⟩, h5⟩, h6⟩ := class_price hT h1
  refine ⟨n, ⟨?_, ?_⟩, h6⟩
  · have h7 : Walk K.fine.go (T.spot p) g (T.spot q) := by rw [hp, hq]; exact h2
    obtain ⟨δ, h8, h9⟩ := T.exists_play h7
    exact ⟨δ, h8, by rw [h9]; exact h3, by rw [price, h9]; exact h4⟩
  · rintro k ⟨δ, h7, h8, h9⟩
    have h10 := T.reading_walk h7
    rw [hp, hq] at h10
    exact h5 k ⟨_, h10, h8, h9⟩

/-- (e) for plays. The word and the price of a play can be computed from its label
reading alone. Two plays with the same label reading, even between poses over other
states, have the same word and the same price, and the word is right for both. -/
theorem play_controller {p' q' : P} {v' w' : V}
    (hp : T.spot p = .state v) (hq : T.spot q = .state w)
    (hp' : T.spot p' = .state v') (hq' : T.spot q' = .state w') {γ δ : List M}
    (hγ : Walk T.body.go p γ q) (hδ : Walk T.body.go p' δ q')
    (e : label (T.reading γ) = label (T.reading δ)) :
    T.word γ = decode K.control (label (T.reading γ)) ∧
      T.price γ = K.control.price (label (T.reading γ)) ∧
      T.word γ = T.word δ ∧ T.price γ = T.price δ ∧
      Legal K v (T.word γ) w ∧ Legal K v' (T.word γ) w' := by
  have h1 := T.reading_walk hγ
  have h2 := T.reading_walk hδ
  rw [hp, hq] at h1
  rw [hp', hq'] at h2
  obtain ⟨h3, h4, h5, h6⟩ := same_label h1 h2 e
  exact ⟨(decode_label K _).symm, (price_label K _).symm, h3, h4, h5, h6⟩

/-- The extra facts that are needed to compare the classes of plays in `P` itself.

* A filled loop of the machine reads as a loop that can be shrunk to nothing.
* A filled loop of the fine space is carried to a loop of the machine that can be shrunk
  to nothing, and so is a fine step followed by its reverse.
* The square of the unnoticed motion: to make a move and then go home is the same, up to
  deformation, as to go home first and then perform the reading of the move. -/
structure Fibred : Prop where
  fill_read : ∀ {p d}, T.body.fill p d → Deform K.fine (T.spot p) (T.reading d) []
  fill_carry : ∀ {x d}, FineFill K x d → Deform T.body (T.seat x) (T.carry d) []
  pair_carry : ∀ {s x y}, FineGo K s x y →
    Deform T.body (T.seat x) (T.lift s ++ T.lift s.inv) []
  square : ∀ {m p q}, T.body.go m p q →
    Deform T.body p (m :: T.home q) (T.home p ++ T.carry (T.read m).toList)

variable {T}

theorem Fibred.reading_deform (F : T.Fibred) {γ δ : List M} (e : Deform T.body p γ δ) :
    Deform K.fine (T.spot p) (T.reading γ) (T.reading δ) := by
  induction e with
  | near n =>
    cases n with
    | @pair a m q t b ha hm =>
      have h1 : Deform K.fine (T.spot q) ((T.read m).toList ++
          ((T.read (T.body.inv m)).toList ++ T.reading b)) (T.reading b) := by
        rw [T.read_back hm]
        cases e : T.read m with
        | none => exact .refl _
        | some s => exact Deform.pair (X := K.fine) (T.read_move hm e) _
      simp only [reading_append, reading_cons]
      exact (Deform.left (X := K.fine) (T.reading_walk ha) h1).symm
    | @fill a d q b ha hd =>
      simp only [reading_append]
      exact (Deform.left (X := K.fine) (T.reading_walk ha) ((F.fill_read hd).right _)).symm
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Fibred.carry_deform (F : T.Fibred) {x : Pt V I} {g h : List (Move V C I)}
    (e : Deform K.fine x g h) : Deform T.body (T.seat x) (T.carry g) (T.carry h) := by
  induction e with
  | near n =>
    cases n with
    | @pair a s q t b ha hs =>
      rw [carry_append, carry_append]
      show Deform T.body _ _ (T.carry a ++ (T.lift s ++ (T.lift s.inv ++ T.carry b)))
      rw [← List.append_assoc (T.lift s)]
      exact (Deform.left (T.carry_walk ha) ((F.pair_carry hs).right _)).symm
    | @fill a d q b ha hd =>
      rw [carry_append, carry_append, carry_append]
      exact (Deform.left (T.carry_walk ha) ((F.fill_carry hd).right _)).symm
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every play, followed by the way home, can be deformed so that it goes home first and
then performs its reading between seats. -/
theorem Fibred.push_home (F : T.Fibred) {γ : List M} (h : Walk T.body.go p γ q) :
    Deform T.body p (γ ++ T.home q) (T.home p ++ T.carry (T.reading γ)) := by
  induction h with
  | nil => simp [reading, carry]; exact .refl _
  | @cons m p q t γ hm _ ih =>
    have h1 := Deform.step hm ih
    have h2 := (F.square hm).right (T.carry (T.reading γ))
    rw [reading_cons, carry_append]
    simp only [List.cons_append, List.append_assoc] at h2 ⊢
    exact h1.trans h2

/-- Two plays with the same ends can be deformed into each other in the machine exactly
when their readings can be deformed into each other in the fine space. -/
theorem Fibred.play_iff (F : T.Fibred) {γ δ : List M} (hγ : Walk T.body.go p γ q)
    (hδ : Walk T.body.go p δ q) :
    Deform T.body p γ δ ↔ Deform K.fine (T.spot p) (T.reading γ) (T.reading δ) := by
  refine ⟨F.reading_deform, fun e => ?_⟩
  refine Deform.cancel_right (T.home_walk q) hγ hδ ?_
  exact (F.push_home hγ).trans
    ((Deform.left (T.home_walk p) (F.carry_deform e)).trans (F.push_home hδ).symm)

/-- The extra facts are not only enough. They are exactly what is needed. They hold if
and only if, for plays with the same ends, deformation in the machine is the same as
deformation of the readings. -/
theorem fibred_iff : T.Fibred ↔ ∀ {p q : P} {γ δ : List M}, Walk T.body.go p γ q →
    Walk T.body.go p δ q →
    (Deform T.body p γ δ ↔ Deform K.fine (T.spot p) (T.reading γ) (T.reading δ)) := by
  refine ⟨fun F => F.play_iff, fun H => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p d hd
    exact (H (T.body.closed hd) (.nil p)).1 (Deform.filled hd)
  · intro x d hd
    have h1 := K.fine.closed hd
    refine (H (T.carry_walk h1) (.nil _)).2 ?_
    rw [T.seat_spot hd.real, T.reading_carry h1]
    exact Deform.filled (X := K.fine) hd
  · intro s x y hs
    have h1 := T.lift_walk hs
    have h2 : Walk T.body.go (T.seat y) (T.lift s.inv) (T.seat x) :=
      T.lift_walk (K.fine.back hs)
    refine (H (h1.append h2) (.nil _)).2 ?_
    have e1 : T.reading (T.lift s) = [s] := T.lift_read hs
    have e2 : T.reading (T.lift s.inv) = [s.inv] := T.lift_read (K.fine.back hs)
    rw [T.seat_spot hs.real, reading_append, e1, e2]
    exact Deform.pair (X := K.fine) hs []
  · intro m p q hm
    have h1 : Walk T.body.go p (m :: T.home q) (T.seat (T.spot q)) := .cons hm (T.home_walk q)
    have h2 := (T.home_walk p).append (T.carry_walk (T.step_walk hm))
    refine (H h1 h2).2 ?_
    have e1 : T.reading (T.home q) = [] := T.home_read q
    have e2 : T.reading (T.home p) = [] := T.home_read p
    rw [reading_cons, reading_append, T.reading_carry (T.step_walk hm), e1, e2]
    simp; exact .refl _

/-- (d) for the classes of the machine itself. Two plays between the same two poses over
states can be deformed into each other exactly when their words are equivalent. -/
theorem Fibred.class_iff (F : T.Fibred) (hp : T.spot p = .state v) (hq : T.spot q = .state w)
    {γ δ : List M} (hγ : Walk T.body.go p γ q) (hδ : Walk T.body.go p δ q) :
    Deform T.body p γ δ ↔ Same K v (T.word γ) (T.word δ) := by
  rw [F.play_iff hγ hδ, hp]
  exact T.alike_iff hp hq hγ hδ

/-- (d) for the classes of the machine itself. In the class of every play the least price
is attained, and it is the least length of a word in the class of its word. -/
theorem Fibred.class_price (F : T.Fibred) (hT : K.Tall) (hp : T.spot p = .state v)
    (hq : T.spot q = .state w) {γ : List M} (hγ : Walk T.body.go p γ q) :
    ∃ n, Least (fun k => ∃ δ, Walk T.body.go p δ q ∧ Deform T.body p γ δ ∧
          T.price δ = k) n ∧
      Least (fun k => ∃ β, Legal K v β w ∧ Same K v (T.word γ) β ∧ β.length = k) n := by
  obtain ⟨n, ⟨⟨δ, h1, h2, h3⟩, h4⟩, h5⟩ := T.alike_price hT hp hq hγ
  refine ⟨n, ⟨⟨δ, h1, (F.play_iff hγ h1).2 (by rw [hp]; exact h2), h3⟩, ?_⟩, h5⟩
  rintro k ⟨δ', h6, h7, h8⟩
  exact h4 k ⟨δ', h6, by have := F.reading_deform h7; rwa [hp] at this, h8⟩

end Machine

end Machines

/-! ## 8. Examples and limits -/

section Square

/-- One signed command on the square. The states are the four corners. The command
`false` moves the first coordinate and the command `true` moves the second one. A
command is only possible when its coordinate is not yet at the wanted place. -/
def squareStep : Letter Bool → Bool × Bool → Option (Bool × Bool)
  | (false, s), (a, b) => if a = s then none else some (s, b)
  | (true, s), (a, b) => if b = s then none else some (a, s)

/-- Two commuting commands on a square. The only cell is the square itself. It has
height 1 and a free cap. With `filled = false` the cell is left out. -/
def square (filled : Bool) : Rules (Bool × Bool) Bool Unit where
  step := squareStep
  undo := by
    rintro ⟨c, s⟩ ⟨a, b⟩ ⟨a', b'⟩ h
    revert h
    cases c <;> cases s <;> cases a <;> cases b <;> cases a' <;> cases b' <;> decide
  word _ := [(false, true), (true, true), (false, false), (true, false)]
  word_pos := fun _ => Nat.succ_pos _
  cell _ v := filled = true ∧ v = (false, false)
  closed := by
    rintro _ _ ⟨_, rfl⟩
    exact .cons (q := (true, false)) rfl (.cons (q := (true, true)) rfl
      (.cons (q := (false, true)) rfl (.one rfl)))
  height _ := 1
  height_pos := fun _ => Nat.one_pos
  cap _ := 0

theorem square_tall (filled : Bool) : (square filled).Tall := by
  intro i v _
  show 4 ≤ 4 * (1 + 0) + 1
  decide

/-- First command, second command. -/
def firstSecond : List (Letter Bool) := [(false, true), (true, true)]

/-- Second command, first command. -/
def secondFirst : List (Letter Bool) := [(true, true), (false, true)]

/-- First command, second command, first command back. -/
def detour : List (Letter Bool) := [(false, true), (true, true), (false, false)]

theorem square_legal (filled : Bool) :
    Legal (square filled) (false, false) firstSecond (true, true) ∧
    Legal (square filled) (false, false) secondFirst (true, true) ∧
    Legal (square filled) (false, false) detour (false, true) :=
  ⟨.cons (q := (true, false)) rfl (.one rfl), .cons (q := (false, true)) rfl (.one rfl),
    .cons (q := (true, false)) rfl (.cons (q := (true, true)) rfl (.one rfl))⟩

theorem square_slide : Same (square true) (false, false) firstSecond secondFirst :=
  Deform.square (X := (square true).coarse) (q := (true, false)) (q' := (true, true))
    (p' := (false, true)) (s' := (false, true)) (u' := (true, true)) rfl rfl rfl rfl
    ⟨(), ⟨rfl, rfl⟩, rfl⟩ (.refl _)

theorem square_detour : Same (square true) (false, false) detour [(true, true)] :=
  (square_slide.right [(false, false)]).trans
    (Deform.step (X := (square true).coarse) (q := (false, true)) rfl
      (Deform.pair (X := (square true).coarse) (p := (false, true)) (q := (true, true))
        (s := (false, true)) rfl []))

/-- Counts a passage of one side of the square, the one that leaves the first corner with
the first command. A passage the other way counts negative. -/
def sideWeight (l : Letter Bool) (x : Bool × Bool) : Int :=
  if l = (false, true) ∧ x = (false, false) then 1
  else if l = (false, false) ∧ x = (true, false) then -1 else 0

/-- All passages of this side along a word. -/
def sideCount : Bool × Bool → List (Letter Bool) → Int
  | _, [] => 0
  | x, l :: α =>
    match squareStep l x with
    | none => 0
    | some y => sideWeight l x + sideCount y α

theorem sideCount_cons {l : Letter Bool} {x y : Bool × Bool}
    (h : squareStep l x = some y) (α : List (Letter Bool)) :
    sideCount x (l :: α) = sideWeight l x + sideCount y α := by
  simp [sideCount, h]

theorem sideCount_append {filled : Bool} {x y : Bool × Bool} {α : List (Letter Bool)}
    (h : Legal (square filled) x α y) (β : List (Letter Bool)) :
    sideCount x (α ++ β) = sideCount x α + sideCount y β := by
  induction h with
  | nil => simp [sideCount]
  | cons hs _ ih =>
    rw [List.cons_append, sideCount_cons hs, sideCount_cons hs, ih, Int.add_assoc]

theorem sideCount_pair {l : Letter Bool} {x y : Bool × Bool}
    (h : squareStep l x = some y) (β : List (Letter Bool)) :
    sideCount x (l :: opp l :: β) = sideCount x β := by
  have h' : squareStep (opp l) y = some x := (square false).undo h
  have e : sideWeight l x + sideWeight (opp l) y = 0 := by
    rcases l with ⟨c, s⟩
    rcases x with ⟨a, b⟩
    rcases y with ⟨a', b'⟩
    revert h
    cases c <;> cases s <;> cases a <;> cases b <;> cases a' <;> cases b' <;> decide
  rw [sideCount_cons h, sideCount_cons h', ← Int.add_assoc, e, Int.zero_add]

/-- When the cell is left out, equivalent words pass this side equally often. -/
theorem sideCount_same {x : Bool × Bool} {α β : List (Letter Bool)}
    (e : Same (square false) x α β) : sideCount x α = sideCount x β := by
  induction e with
  | near n =>
    cases n with
    | pair b ha hs =>
      rw [sideCount_append ha, sideCount_append ha]
      exact congrArg _ (sideCount_pair hs b).symm
    | fill b ha hd =>
      obtain ⟨_, ⟨h, _⟩, _⟩ := hd
      cases h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The square shows that the demands can be met and that the cells matter.

If the cell is filled, then the two orders of the commands are two ways to perform one
solution: their fine walks can be deformed into each other. If the cell is left out,
they are two different solutions. -/
theorem square_orders :
    FineSame (square true) (false, false)
      (play (square true) (false, false) firstSecond)
      (play (square true) (false, false) secondFirst) ∧
    ¬ FineSame (square false) (false, false)
      (play (square false) (false, false) firstSecond)
      (play (square false) (false, false) secondFirst) := by
  refine ⟨(play_same_iff (square_legal true).1 (square_legal true).2.1).2 square_slide, ?_⟩
  intro h
  have h1 := sideCount_same
    ((play_same_iff (square_legal false).1 (square_legal false).2.1).1 h)
  revert h1
  decide

/-- The least price of a class on the square. Take the play "first command, second
command, first command back". If the cell is filled, then the cheapest fine walk in its
class costs 1. If the cell is left out, then it costs 3. -/
theorem square_prices :
    Least (fun k => ∃ h, FineWalk (square true) (false, false) h (false, true) ∧
      FineSame (square true) (false, false) (play (square true) (false, false) detour) h ∧
      (square true).price h = k) 1 ∧
    Least (fun k => ∃ h, FineWalk (square false) (false, false) h (false, true) ∧
      FineSame (square false) (false, false) (play (square false) (false, false) detour) h ∧
      (square false).price h = k) 3 := by
  constructor
  · obtain ⟨n, h1, h2⟩ := word_price (square_tall true) (square_legal true).2.2
    have h3 : Least (fun k => ∃ β, Legal (square true) (false, false) β (false, true) ∧
        Same (square true) (false, false) detour β ∧ β.length = k) 1 := by
      refine ⟨⟨[(true, true)], .one rfl, square_detour, rfl⟩, ?_⟩
      rintro k ⟨β, h4, _, rfl⟩
      cases h4 with
      | cons => simp
    rwa [h2.unique h3] at h1
  · obtain ⟨n, h1, h2⟩ := word_price (square_tall false) (square_legal false).2.2
    have h3 : Least (fun k => ∃ β, Legal (square false) (false, false) β (false, true) ∧
        Same (square false) (false, false) detour β ∧ β.length = k) 3 := by
      refine ⟨⟨detour, (square_legal false).2.2, .refl _, rfl⟩, ?_⟩
      rintro k ⟨β, h4, h5, rfl⟩
      have h6 : sideCount (false, false) β = 1 := (sideCount_same h5).symm
      match β, h4, h6 with
      | [l], .cons hs (.nil _), h6 =>
        exfalso
        have hs' : squareStep l (false, false) = some (false, true) := hs
        rcases l with ⟨c, s⟩
        revert hs' h6
        cases c <;> cases s <;> decide
      | [l, l'], .cons (q := y) hs (.cons hs2 (.nil _)), _ =>
        exfalso
        have hs' : squareStep l (false, false) = some y := hs
        have hs2' : squareStep l' y = some (false, true) := hs2
        rcases l with ⟨c, s⟩
        rcases l' with ⟨c', s'⟩
        rcases y with ⟨a, b⟩
        revert hs' hs2'
        cases c <;> cases s <;> cases c' <;> cases s' <;> cases a <;> cases b <;> decide
      | _ :: _ :: _ :: _, _, _ => simp
    rwa [h2.unique h3] at h1

end Square

section Switch

variable {V C I : Type}

/-- The moves of a machine with a hidden switch. A pose is a point of the fine space and
the position of the switch. The move `none` throws the switch. Every other move is a fine
step and leaves the switch alone. -/
def switchGo (K : Rules V C I) :
    Option (Move V C I) → Pt V I × Bool → Pt V I × Bool → Prop
  | none, p, q => q = (p.1, !p.2)
  | some s, p, q => FineGo K s p.1 q.1 ∧ q.2 = p.2

theorem switch_walk {K : Rules V C I} {x y : Pt V I} {g : List (Move V C I)}
    (h : Walk K.fine.go x g y) (b : Bool) :
    Walk (switchGo K) (x, b) (g.map some) (y, b) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (q := (_, b)) ⟨hs, rfl⟩ ih

/-- The play space of this machine. Its filled loops are those of the fine space, for both
positions of the switch, and the squares "throw the switch, take a step, throw the switch,
take the step back". -/
def switchBody (K : Rules V C I) : Space (Pt V I × Bool) (Option (Move V C I)) where
  go := switchGo K
  inv := Option.map Move.inv
  fill p d := (∃ e, FineFill K p.1 e ∧ d = e.map some) ∨
    (∃ s y, FineGo K s p.1 y ∧ d = [none, some s, none, some s.inv])
  det := by
    intro m p q t h k
    cases m with
    | none => exact Eq.trans h (Eq.symm k)
    | some s => exact Prod.ext (K.fine.det h.1 k.1) (h.2.trans k.2.symm)
  back := by
    intro m p q h
    cases m with
    | none =>
      rcases p with ⟨x, b⟩
      cases h
      cases b <;> rfl
    | some s => exact ⟨K.fine.back h.1, h.2.symm⟩
  invol := by
    intro m
    cases m with
    | none => rfl
    | some s => exact congrArg some (K.fine.invol s)
  closed := by
    rintro ⟨x, b⟩ d (⟨e, he, rfl⟩ | ⟨s, y, hs, rfl⟩)
    · exact switch_walk (K.fine.closed he) b
    · exact .cons (q := (x, !b)) rfl (.cons (q := (y, !b)) ⟨hs, rfl⟩
        (.cons (q := (y, b)) (by cases b <;> rfl) (.one ⟨K.fine.back hs, rfl⟩)))

/-- The machine with a hidden switch. It can be built over every set of rules. -/
def switchMachine (K : Rules V C I) : Machine K (Pt V I × Bool) (Option (Move V C I)) where
  body := switchBody K
  spot := Prod.fst
  read := id
  read_move := by intro m p q s h e; cases e; exact h.1
  read_stay := by intro m p q h e; cases e; exact (congrArg Prod.fst h).symm
  read_back := fun _ => rfl
  seat x := (x, false)
  seat_spot := fun _ => rfl
  lift s := [some s]
  lift_walk := fun h => .one ⟨h, rfl⟩
  lift_read := fun _ => rfl
  home p := if p.2 then [none] else []
  home_walk := by
    rintro ⟨x, _ | _⟩
    · exact .nil _
    · exact .one rfl
  home_read := by rintro ⟨x, _ | _⟩ <;> rfl

theorem switch_carry (K : Rules V C I) (g : List (Move V C I)) :
    (switchMachine K).carry g = g.map some := by
  induction g with
  | nil => rfl
  | cons s g ih => show [some s] ++ _ = _; rw [ih]; rfl

theorem switch_reading (K : Rules V C I) (g : List (Move V C I)) :
    (switchMachine K).reading (g.map some) = g := by
  induction g with
  | nil => rfl
  | cons s g ih =>
    show List.filterMap id (some s :: g.map some) = _
    exact (List.filterMap_cons_some (f := id) (a := some s) (b := s) rfl).trans (congrArg _ ih)

/-- All demands on a machine, also the extra ones, can be met for every set of rules. -/
theorem switch_fibred (K : Rules V C I) : (switchMachine K).Fibred where
  fill_read := by
    rintro p d (⟨e, he, rfl⟩ | ⟨s, y, hs, rfl⟩)
    · rw [switch_reading]
      exact Deform.filled (X := K.fine) he
    · exact Deform.pair (X := K.fine) hs []
  fill_carry := by
    intro x d hd
    rw [switch_carry]
    exact Deform.filled (X := switchBody K) (.inl ⟨d, hd, rfl⟩)
  pair_carry := by
    intro s x y hs
    exact Deform.pair (X := switchBody K) (p := (x, false)) (q := (y, false))
      (s := some s) ⟨hs, rfl⟩ []
  square := by
    rintro m ⟨x, b⟩ ⟨y, c⟩ h
    cases m with
    | none =>
      cases h
      cases b with
      | false =>
        exact Deform.pair (X := switchBody K) (p := (x, false)) (q := (x, true))
          (s := none) rfl []
      | true => exact .refl _
    | some s =>
      obtain ⟨hs, hb⟩ := h
      cases hb
      cases b with
      | false => exact .refl _
      | true =>
        have hs' : FineGo K s x y := hs
        exact (Deform.square (X := switchBody K) (p := (x, true)) (q := (x, false))
          (q' := (y, false)) (p' := (y, true)) (s := none) (u := some s) (s' := none)
          (u' := some s) (c := []) rfl ⟨hs', rfl⟩ rfl ⟨hs', rfl⟩
          (.inr ⟨s, y, hs', rfl⟩) (.refl _)).symm

end Switch

section Loose

/-- One state, no commands and no cells. -/
def restRules : Rules Unit Empty Empty where
  step l _ := l.1.elim
  undo := by rintro ⟨c, _⟩; exact c.elim
  word i := i.elim
  word_pos i := i.elim
  cell i _ := i.elim
  closed := by intro i; exact i.elim
  height i := i.elim
  height_pos i := i.elim
  cap i := i.elim

/-- A machine with one pose and one move. The move is a loop that is not noticed and not
filled, for example a loose wheel that can be turned around. -/
def looseMachine : Machine restRules Unit Unit where
  body :=
    { go := fun _ _ _ => True
      inv := id
      fill := fun _ _ => False
      det := fun _ _ => rfl
      back := fun _ => trivial
      invol := fun _ => rfl
      closed := fun h => h.elim }
  spot _ := .state ()
  read _ := none
  read_move := by intro _ _ _ _ _ e; cases e
  read_stay := fun _ _ => rfl
  read_back := fun _ => rfl
  seat _ := ()
  seat_spot := by
    intro x h
    cases h with
    | state => rfl
    | @ring i => exact i.elim
    | @apex i => exact i.elim
  lift _ := []
  lift_walk := fun _ => .nil _
  lift_read := by
    intro s x y h
    cases h with
    | @edge c => exact c.elim
    | @edgeBack c => exact c.elim
    | @up i => exact i.elim
    | @down i => exact i.elim
    | @turn i => exact i.elim
    | @unturn i => exact i.elim
    | @rise i => exact i.elim
    | @fall i => exact i.elim
  home _ := []
  home_walk := fun _ => .nil _
  home_read := fun _ => rfl

theorem loose_parity {g h : List Unit} (e : Deform looseMachine.body () g h) :
    g.length % 2 = h.length % 2 := by
  induction e with
  | near n =>
    cases n with
    | pair b _ _ => simp only [List.length_append, List.length_cons]; omega
    | fill b _ hd => exact hd.elim
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The extra demands are really needed when the classes of the machine itself are wanted.
This machine meets all other demands. Its two plays "turn once" and "do nothing" have the
same reading, the same word and the same price. They cannot be deformed into each other. -/
theorem loose_plays :
    Walk looseMachine.body.go () [()] () ∧ Walk looseMachine.body.go () [] () ∧
      looseMachine.reading [()] = looseMachine.reading [] ∧
      looseMachine.word [()] = looseMachine.word [] ∧
      looseMachine.price [()] = looseMachine.price [] ∧
      ¬ Deform looseMachine.body () [()] [] ∧ ¬ looseMachine.Fibred := by
  have h : ¬ Deform looseMachine.body () [()] [] := by
    intro e
    have := loose_parity e
    revert this
    decide
  have w : Walk looseMachine.body.go () [()] () := .one trivial
  refine ⟨w, .nil _, rfl, rfl, rfl, h, ?_⟩
  intro F
  exact h ((F.play_iff w (.nil _)).2 (.refl _))

end Loose

section Around

/-- One command on a closed line of `m` states, numbered from 0 to `m - 1`. Forwards it
leads to the next state, and from the last state to the first one. -/
def aroundStep (m : Nat) (l : Letter Unit) (x : Nat) : Option Nat :=
  if x < m then some (if l.2 then next m x else if x = 0 then m - 1 else x - 1) else none

theorem aroundStep_undo {m : Nat} {l : Letter Unit} {x y : Nat}
    (h : aroundStep m l x = some y) : aroundStep m (opp l) y = some x := by
  rcases l with ⟨_, s⟩
  unfold aroundStep at h
  split at h
  · next hx =>
    have h := Option.some.inj h
    have hy : y < m := by
      rw [← h]; unfold next
      cases s <;> simp <;> split <;> omega
    unfold aroundStep
    rw [if_pos hy]
    refine congrArg some ?_
    rw [← h]
    unfold next
    cases s
    · simp [opp]; split <;> split <;> omega
    · simp [opp]; split <;> (try simp) <;> omega
  · cases h

theorem replicate_snoc {A : Type} (n : Nat) (a : A) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show a :: List.replicate (n + 1) a = a :: (List.replicate n a ++ [a])
    rw [ih]

theorem around_walk {m : Nat} (n : Nat) (hn : n < m) :
    Walk (fun l x y => aroundStep m l x = some y) 0 (List.replicate n ((), true)) n := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [replicate_snoc]
    refine (ih (by omega)).append (.one ?_)
    show aroundStep m ((), true) n = some (n + 1)
    unfold aroundStep next
    rw [if_pos (by omega)]
    simp; omega

/-- The rules of the closed line with `m` states. Its only cell fills the whole circle. The
cell has height `H`, and the step to its apex costs `c`. -/
def around (m H c : Nat) (hm : 0 < m) (hH : 0 < H) : Rules Nat Unit Unit where
  step := aroundStep m
  undo := aroundStep_undo
  word _ := List.replicate m ((), true)
  word_pos _ := by simpa using hm
  cell _ v := v = 0
  closed := by
    rintro _ _ rfl
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    show Walk _ 0 (List.replicate (n + 1) ((), true)) 0
    rw [replicate_snoc]
    refine (around_walk n (by omega)).append (.one ?_)
    show aroundStep (n + 1) ((), true) n = some 0
    unfold aroundStep next
    rw [if_pos (by omega)]
    simp
  height _ := H
  height_pos _ := hH
  cap _ := c

/-- The distance from the state 0 on the closed line grows by at most one with each
command. -/
theorem around_far {m H c : Nat} {hm : 0 < m} {hH : 0 < H} {x y : Nat}
    {α : List (Letter Unit)} (h : Legal (around m H c hm hH) x α y) :
    min y (m - y) ≤ min x (m - x) + α.length := by
  induction h with
  | nil => simp
  | @cons l x y z α hs _ ih =>
    have hs' : aroundStep m l x = some y := hs
    have h1 : min y (m - y) ≤ min x (m - x) + 1 := by
      unfold aroundStep at hs'
      split at hs'
      · next hx =>
        have h := Option.some.inj hs'
        rw [← h]
        unfold next
        cases l.2 <;> simp <;> split <;> omega
      · cases hs'
    simp only [List.length_cons]
    omega

theorem price_spoke {V C I : Type} (K : Rules V C I) (i : I) (v : V) (j n : Nat) :
    ∀ h, K.price (spoke i v j h n) = n + K.cap i := by
  induction n with
  | zero => intro _; simp [spoke, Rules.price, sumPrice, Move.price]
  | succ n ih =>
    intro h
    show K.price (.up i v j h :: spoke i v j (h + 1) n) = _
    rw [Rules.price_cons, ih]
    simp only [Move.price]
    omega

theorem price_rev {V C I : Type} (K : Rules V C I) (g : List (Move V C I)) :
    K.price (rev Move.inv g) = K.price g := by
  induction g with
  | nil => rfl
  | cons s g ih =>
    have e : s.inv.price K.cap = s.price K.cap := by cases s <;> rfl
    rw [rev_cons, Rules.price_append, ih, Rules.price_cons, Rules.price_cons, e]
    simp
    omega

/-- The height condition cannot be weakened. On the closed line with `m` states, every fine
walk has a legal word with the same ends that is not longer than its price, exactly when
`m` is at most four times the price of the way up to the apex, plus one.

If `m` is larger, then a fine walk over the apex is a real shortcut. It costs less than
every legal word with the same ends. -/
theorem height_exact (m H c : Nat) (hm : 0 < m) (hH : 0 < H) :
    (∀ x y g, FineWalk (around m H c hm hH) x g y →
      ∃ α, Legal (around m H c hm hH) x α y ∧
        α.length ≤ (around m H c hm hH).price g) ↔ m ≤ 4 * (H + c) + 1 := by
  constructor
  · intro h
    refine Nat.le_of_not_lt fun hlt => ?_
    have hl : ((around m H c hm hH).word ()).length = m := List.length_replicate _ _
    have corner : ∀ j, j < m → At (around m H c hm hH) () 0 j 0 (.state j) := by
      intro j hj
      refine .rim ?_
      show Walk _ 0 ((List.replicate m ((), true)).take j) j
      rw [List.take_replicate, Nat.min_eq_left (by omega)]
      exact around_walk j hj
    have up : ∀ j, j < m → Walk (around m H c hm hH).fine.go (.state j)
        (spoke () 0 j 0 H) (.apex () 0) := by
      intro j hj
      exact spoke_walk (K := around m H c hm hH) (i := ()) (v := 0) rfl (by rw [hl]; exact hj) H
        (corner j hj) (by omega) (Nat.zero_add H)
    have w := (up 0 hm).append (Walk.back (X := (around m H c hm hH).fine)
      (up (2 * (H + c) + 1) (by omega)))
    obtain ⟨α, h1, h2⟩ := h _ _ _ w
    have h3 := around_far h1
    have h4 : (around m H c hm hH).price (spoke () 0 0 0 H ++
        rev (around m H c hm hH).fine.inv (spoke () 0 (2 * (H + c) + 1) 0 H)) =
        (H + c) + (H + c) := by
      rw [Rules.price_append, price_spoke]
      have := price_rev (around m H c hm hH) (spoke () 0 (2 * (H + c) + 1) 0 H)
      rw [price_spoke] at this
      exact congrArg _ this
    rw [h4] at h2
    omega
  · intro h x y g hg
    refine ⟨_, decode_legal hg, decode_price ?_ hg⟩
    intro i v _
    show (List.replicate m ((), true)).length ≤ 4 * (H + c) + 1
    rw [List.length_replicate]
    exact h

end Around

/-! ## Axioms. Only `propext`, `Classical.choice` and `Quot.sound` may appear. -/

#print axioms decode_legal
#print axioms decode_same
#print axioms decode_price
#print axioms decode_reduced
#print axioms play_exact
#print axioms play_reduced
#print axioms play_same_iff
#print axioms decode_same_iff
#print axioms class_budget
#print axioms class_price
#print axioms word_price
#print axioms shortest_price
#print axioms controller
#print axioms same_label
#print axioms label_play
#print axioms label_lift_unique
#print axioms Machine.seat_inj
#print axioms Machine.seat_label
#print axioms Machine.play_word
#print axioms Machine.play_word_reduced
#print axioms Machine.word_play
#print axioms Machine.alike_iff
#print axioms Machine.alike_price
#print axioms Machine.play_controller
#print axioms Machine.fibred_iff
#print axioms Machine.Fibred.class_iff
#print axioms Machine.Fibred.class_price
#print axioms square_orders
#print axioms square_prices
#print axioms switch_fibred
#print axioms loose_plays
#print axioms height_exact

end ClassPrice
