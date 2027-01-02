-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Every finite puzzle whose moves can be undone is a machine with short rules, and no other
puzzle is.

A puzzle is a finite collection of positions with moves between them. A move may change many
parts at once, like a turn of the Rubik's Cube.

A machine is a collection of pieces that each have two positions. Short rules decide which of
its states are legal. A rule names at most three pieces and says that at least one of them is in
the position it names. The player moves one piece at a time and every state must be legal. A
reading tells which position of the puzzle the machine shows.

The machine is the puzzle when two things hold. It can show every position. And for any two legal
states and every number k, it can be played from the first state to the second with exactly k
changes of the reading if and only if the puzzle has a solution with exactly k moves from the
first reading to the second. So the inner pieces can never block a move, nothing new becomes
possible, and shortest solutions keep their length.

What is proved:

* `machine_iff_undoable`. A finite puzzle is a machine exactly when each of its moves can be
  undone. For a puzzle with a one-way move there is no machine at all, even if every set of legal
  states and every reading are allowed.
* `one_box`. One box is enough for all puzzles with N positions. It has a switch for every pair of
  positions. Set the switches once, and the box is the puzzle in which the chosen pairs are joined
  by a move. Besides the switches it has 12 N^2 + 28 N + 4 pieces and 28 N^2 + 66 N + 3 rules.
* `small_machine`. A puzzle can have far more positions than anyone can list. Suppose that
  positions are pictures of n bits, and that a circuit of g NAND gates tells of two different
  pictures whether they show the same position or positions joined by a move. Then 4 n + 3 g + 4
  pieces and 10 n + 7 g + 3 rules are enough. A solution with k moves can be played with at most
  (k + 3) (4 n + 6 g + 6) moves of pieces.

How the machine works. It holds two pictures and a pointer that uncovers one of them. Every bit of
the uncovered picture is held in place by a twin. The covered picture can be rewritten freely. Then
the circuit reads both pictures, and the machine locks them. Only now can the pointer swing to the
other picture, and only if the circuit says yes. This swing is the one move that changes the
reading.

This file covers the logic only. It does not cover solid parts, friction, tolerance or how the
rules are built from wood or plastic. It does not say that the inner pieces have no idle loops.
-/

namespace UniversalPuzzle

variable {I J K P S V : Type} {g : Nat}

/-! ### Puzzles -/

/-- A puzzle is a collection of positions with moves between them. A move may change as many
parts at once as it likes. It only has to change the position. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- Every move can be undone. -/
def Puzzle.Undoable (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- A solution with exactly `k` moves. -/
inductive Puzzle.Route (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Route Z p 0 p
  | move {k q r} : Route Z p k q → Z.move q r → Route Z p (k + 1) r

/-! ### Machines -/

/-- One piece changes position and every other piece stays. -/
def OneMove (s t : I → Bool) : Prop := ∃ i, t i ≠ s i ∧ ∀ j, j ≠ i → t j = s j

/-- A play from `s` that moves one piece at a time and stays legal. The first number counts how
often the reading changes. The second number counts all moves of pieces. -/
inductive Play (L : (I → Bool) → Prop) (read : (I → Bool) → P) (s : I → Bool) :
    Nat → Nat → (I → Bool) → Prop
  | stay : L s → Play L read s 0 0 s
  | still {k m t u} : Play L read s k m t → OneMove t u → L u → read u = read t →
      Play L read s k (m + 1) u
  | turn {k m t u} : Play L read s k m t → OneMove t u → L u → read u ≠ read t →
      Play L read s (k + 1) (m + 1) u

/-- The machine with legal states `L` and reading `read` is the puzzle `Z`. Every position can be
shown. From any legal state to any other, the machine can be played with exactly `k` changes of
the reading if and only if the puzzle has a solution with exactly `k` moves. Such a play needs at
most `(k + 3) * d` moves of pieces. -/
structure Plays (L : (I → Bool) → Prop) (read : (I → Bool) → P) (Z : Puzzle P) (d : Nat) :
    Prop where
  shows : ∀ p, ∃ s, L s ∧ read s = p
  same : ∀ k s t, L s → L t → ((∃ m, Play L read s k m t) ↔ Z.Route (read s) k (read t))
  quick : ∀ k s t, L s → L t → Z.Route (read s) k (read t) →
    ∃ m, m ≤ (k + 3) * d ∧ Play L read s k m t

section Basics

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t u : I → Bool} {k k' m m' : Nat}

theorem OneMove.symm (h : OneMove s t) : OneMove t s := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨i, fun e => a e.symm, fun j hj => (b j hj).symm⟩

theorem Play.finish (p : Play L read s k m t) : L t := by
  cases p <;> assumption

theorem Play.trans (p : Play L read s k m t) (q : Play L read t k' m' u) :
    Play L read s (k + k') (m + m') u := by
  induction q with
  | stay _ => exact p
  | still _ a b c ih => exact .still ih a b c
  | turn _ a b c ih => exact .turn ih a b c

/-- A play can be played backwards. -/
theorem Play.symm (p : Play L read s k m t) : Play L read t k m s := by
  induction p with
  | stay a => exact .stay a
  | @still k m t u p a b c ih =>
    have h := (Play.still (.stay b) a.symm p.finish c.symm).trans ih
    rw [Nat.zero_add, Nat.add_comm] at h
    exact h
  | @turn k m t u p a b c ih =>
    have h := (Play.turn (.stay b) a.symm p.finish (fun e => c e.symm)).trans ih
    rw [Nat.add_comm, Nat.add_comm (0 + 1) m] at h
    exact h

end Basics

/-- **A machine can only play puzzles whose moves can be undone.** This holds for every set of
legal states and every reading. -/
theorem undoable_of_plays {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z : Puzzle P} {d : Nat}
    (T : Plays L read Z d) : Z.Undoable := by
  intro p q pq
  obtain ⟨s, ls, rs⟩ := T.shows p
  obtain ⟨t, lt, rt⟩ := T.shows q
  have go : Z.Route (read s) 1 (read t) := by
    rw [rs, rt]
    exact .move .stay pq
  obtain ⟨m, play⟩ := (T.same 1 s t ls lt).2 go
  have back := (T.same 1 t s lt ls).1 ⟨m, play.symm⟩
  rw [rs, rt] at back
  cases back with
  | move r h =>
    cases r with
    | stay => exact h

/-! ### Changing several pieces, one at a time -/

/-- A list of every piece. Its length is the number of pieces we pay for. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The number of pieces in the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

open Classical in
/-- The pieces in `l` already moved from `s` to `t`. -/
noncomputable def mix (s t : I → Bool) (l : List I) (i : I) : Bool :=
  if i ∈ l then t i else s i

theorem mix_cons {s t : I → Bool} {a i : I} (l : List I) (ia : i ≠ a) :
    mix s t (a :: l) i = mix s t l i := by
  unfold mix
  by_cases il : i ∈ l
  · rw [if_pos il, if_pos (List.mem_cons_of_mem a il)]
  · rw [if_neg il, if_neg]
    intro m
    rcases List.mem_cons.1 m with e | e
    · exact ia e
    · exact il e

/-- The pieces in `l` can be moved one at a time if every mixture of the two states is legal and
has the same reading. -/
theorem change {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t : I → Bool} (l : List I)
    (same : ∀ i, t i ≠ s i → i ∈ l)
    (ok : ∀ f : I → Bool, (∀ i, f i = s i ∨ f i = t i) → L f ∧ read f = read s) :
    ∃ m, m ≤ l.length ∧ Play L read s 0 m t := by
  have mixed : ∀ l : List I, ∀ i, mix s t l i = s i ∨ mix s t l i = t i := by
    intro l i
    unfold mix
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have walk : ∀ l : List I, ∃ m, m ≤ l.length ∧ Play L read s 0 m (mix s t l) := by
    intro l
    induction l with
    | nil =>
      have e : mix s t [] = s := by
        funext i
        simp [mix]
      rw [e]
      exact ⟨0, Nat.le_refl _, .stay (ok s fun i => Or.inl rfl).1⟩
    | cons a l ih =>
      obtain ⟨m, hm, play⟩ := ih
      by_cases eq : mix s t (a :: l) a = mix s t l a
      · have e : mix s t (a :: l) = mix s t l := by
          funext i
          by_cases ia : i = a
          · rw [ia]; exact eq
          · exact mix_cons l ia
        rw [e]
        exact ⟨m, Nat.le_succ_of_le hm, play⟩
      · have one := ok _ (mixed (a :: l))
        have two := ok _ (mixed l)
        exact ⟨m + 1, Nat.succ_le_succ hm,
          .still play ⟨a, eq, fun j ja => mix_cons l ja⟩ one.1 (one.2.trans two.2.symm)⟩
  have e : mix s t l = t := by
    funext i
    unfold mix
    split
    · rfl
    · rename_i h
      exact Classical.byContradiction fun ne => h (same i fun e => ne e.symm)
  have := walk l
  rw [e] at this
  exact this

/-! ### Circuits -/

/-- Two kinds of pieces side by side. -/
def join (x : J → Bool) (h : K → Bool) : J ⊕ K → Bool
  | .inl j => x j
  | .inr k => h k

/-- A list of `g` NAND gates. Each gate reads two wires. A wire is an input or an earlier gate. -/
inductive Gates (J : Type) : Nat → Type
  | none : Gates J 0
  | add {g : Nat} : Gates J g → J ⊕ Fin g → J ⊕ Fin g → Gates J (g + 1)

/-- The same wire after one more gate has been added. -/
def up : J ⊕ Fin g → J ⊕ Fin (g + 1)
  | .inl j => .inl j
  | .inr k => .inr k.castSucc

/-- The value of every gate when the inputs are `x`. -/
def Gates.value : {g : Nat} → Gates J g → (J → Bool) → Fin g → Bool
  | 0, .none, _ => fun k => k.elim0
  | g + 1, .add C a b, x => fun k =>
      if h : k.val < g then C.value x ⟨k.val, h⟩
      else !(join x (C.value x) a && join x (C.value x) b)

/-- The first wire that a gate reads. -/
def Gates.left : {g : Nat} → Gates J g → Fin g → J ⊕ Fin g
  | 0, .none => fun k => k.elim0
  | g + 1, .add C a _ => fun k => up (if h : k.val < g then C.left ⟨k.val, h⟩ else a)

/-- The second wire that a gate reads. -/
def Gates.right : {g : Nat} → Gates J g → Fin g → J ⊕ Fin g
  | 0, .none => fun k => k.elim0
  | g + 1, .add C _ b => fun k => up (if h : k.val < g then C.right ⟨k.val, h⟩ else b)

theorem join_up (x : J → Bool) (h : Fin (g + 1) → Bool) (w : J ⊕ Fin g) :
    join x h (up w) = join x (fun k => h k.castSucc) w := by
  cases w <;> rfl

theorem value_up (C : Gates J g) (a b : J ⊕ Fin g) (x : J → Bool) :
    (fun k : Fin g => (C.add a b).value x k.castSucc) = C.value x := by
  funext k
  show (if h : k.val < g then C.value x ⟨k.val, h⟩ else _) = _
  rw [dif_pos k.isLt]

theorem value_new (C : Gates J g) (a b : J ⊕ Fin g) (x : J → Bool) :
    (C.add a b).value x (Fin.last g) = !(join x (C.value x) a && join x (C.value x) b) := by
  show (if h : g < g then C.value x ⟨g, h⟩ else _) = _
  rw [dif_neg (Nat.lt_irrefl g)]

/-- The values of the gates are the only solution of their equations. -/
theorem gates_eq : ∀ {g : Nat} (C : Gates J g) (x : J → Bool) (h : Fin g → Bool),
    (∀ k, h k = !(join x h (C.left k) && join x h (C.right k))) ↔ h = C.value x
  | 0, .none, x, h => ⟨fun _ => funext fun k => k.elim0, fun _ k => k.elim0⟩
  | g + 1, .add C a b, x, h => by
    have low : ∀ k : Fin g, (C.add a b).left k.castSucc = up (C.left k) ∧
        (C.add a b).right k.castSucc = up (C.right k) := by
      intro k
      constructor
      · show up (if h : k.val < g then C.left ⟨k.val, h⟩ else a) = _
        rw [dif_pos k.isLt]
      · show up (if h : k.val < g then C.right ⟨k.val, h⟩ else b) = _
        rw [dif_pos k.isLt]
    have high : (C.add a b).left (Fin.last g) = up a ∧ (C.add a b).right (Fin.last g) = up b := by
      constructor
      · show up (if h : g < g then C.left ⟨g, h⟩ else a) = _
        rw [dif_neg (Nat.lt_irrefl g)]
      · show up (if h : g < g then C.right ⟨g, h⟩ else b) = _
        rw [dif_neg (Nat.lt_irrefl g)]
    have ih := gates_eq C x fun k => h k.castSucc
    constructor
    · intro all
      have old : (fun k : Fin g => h k.castSucc) = C.value x := by
        apply ih.1
        intro k
        have e := all k.castSucc
        rw [(low k).1, (low k).2, join_up, join_up] at e
        exact e
      funext k
      by_cases hk : k.val < g
      · have e := congrFun old ⟨k.val, hk⟩
        have f := congrFun (value_up C a b x) ⟨k.val, hk⟩
        exact e.trans f.symm
      · have e : k = Fin.last g := Fin.ext (by have := k.isLt; show k.val = g; omega)
        rw [e, value_new, ← old]
        have f := all (Fin.last g)
        rw [high.1, high.2, join_up, join_up] at f
        exact f
    · intro e k
      subst e
      by_cases hk : k.val < g
      · have f := ih.2 (value_up C a b x) ⟨k.val, hk⟩
        have c : k = Fin.castSucc ⟨k.val, hk⟩ := rfl
        rw [c, (low ⟨k.val, hk⟩).1, (low ⟨k.val, hk⟩).2, join_up, join_up]
        exact f
      · have c : k = Fin.last g := Fin.ext (by have := k.isLt; show k.val = g; omega)
        rw [c, high.1, high.2, join_up, join_up, value_up, value_new]

/-! ### The machine -/

/-- The inputs of the move circuit: two pictures, one bit for every `v`, and switches `S`. -/
abbrev Input (V S : Type) := (Bool × V) ⊕ S

/-- The pieces. There are two pictures, and every bit of a picture has a twin. A pointer uncovers
one of the pictures, and it has a twin as well. The piece `free` says that the rest may be
rewritten. The piece `alike` says that the two pictures are equal. Each gate of the circuit has
three pieces, its value and the two values that it has read. -/
inductive Piece (V : Type) (g : Nat)
  | bit (side twin : Bool) (v : V)
  | pointer (twin : Bool)
  | free
  | alike
  | value (k : Fin g)
  | left (k : Fin g)
  | right (k : Fin g)

/-- The picture that the pointer uncovers. -/
def shown (s : Piece V g → Bool) (v : V) : Bool := s (.bit (s (.pointer false)) false v)

/-- What the circuit sees: both pictures and the switches. -/
def seen (x y : V → Bool) (σ : S → Bool) : Input V S → Bool
  | .inl (false, v) => x v
  | .inl (true, v) => y v
  | .inr c => σ c

/-- Both pictures of a state. -/
def view (σ : S → Bool) (s : Piece V g → Bool) : Input V S → Bool :=
  seen (fun v => s (.bit false false v)) (fun v => s (.bit true false v)) σ

/-- The legal states in words. The uncovered picture equals its twin. When `free` is off, both
pictures equal their twins, every gate has the right value, and either the pictures are equal or
the circuit says yes. When `free` is on, the pointer equals its twin. -/
structure Fits (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool)
    (s : Piece V g → Bool) : Prop where
  uncovered : ∀ v, s (.bit (s (.pointer false)) false v) = s (.bit (s (.pointer false)) true v)
  closed : s .free = false → ∀ b v, s (.bit b false v) = s (.bit b true v)
  locked : s .free = true → s (.pointer false) = s (.pointer true)
  equal : s .alike = true → ∀ v, s (.bit false false v) = s (.bit true false v)
  never : ∀ k, s (.value k) = true → s (.left k) = true → s (.right k) = true → False
  one : s .free = false → ∀ k, s (.value k) = true ∨ s (.left k) = true
  two : s .free = false → ∀ k, s (.value k) = true ∨ s (.right k) = true
  first : s .free = false → ∀ k, s (.left k) = join (view σ s) (fun k => s (.value k)) (C.left k)
  second : s .free = false → ∀ k, s (.right k) = join (view σ s) (fun k => s (.value k)) (C.right k)
  yes : s .free = false → s .alike = true ∨ join (view σ s) (fun k => s (.value k)) out = true

section Proofs

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}

/-- The circuit says yes. -/
def Says (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool) (x y : V → Bool) :
    Prop := join (seen x y σ) (C.value (seen x y σ)) out = true

/-- When `free` is off the gates have their true values. -/
theorem Fits.values {s : Piece V g → Bool} (a : Fits C out σ s) (w : s .free = false) :
    (fun k => s (.value k)) = C.value (view σ s) := by
  apply (gates_eq C _ _).1
  intro k
  rw [← a.first w k, ← a.second w k]
  have h1 := a.one w k
  have h2 := a.two w k
  have h3 := a.never k
  revert h1 h2 h3
  cases s (.value k) <;> cases s (.left k) <;> cases s (.right k) <;> simp

/-- When `free` is off the two pictures are equal or the circuit says yes. -/
theorem Fits.checked {s : Piece V g → Bool} (a : Fits C out σ s) (w : s .free = false) :
    (fun v => s (.bit false false v)) = (fun v => s (.bit true false v)) ∨
    Says C out σ (fun v => s (.bit false false v)) (fun v => s (.bit true false v)) := by
  rcases a.yes w with h | h
  · exact Or.inl (funext (a.equal h))
  · refine Or.inr ?_
    rw [a.values w] at h
    exact h

/-- While the pointer stays, the uncovered picture cannot change. -/
theorem shown_stays {s t : Piece V g → Bool} (a : Fits C out σ s) (b : Fits C out σ t)
    (m : OneMove s t) (p : t (.pointer false) = s (.pointer false)) : shown t = shown s := by
  obtain ⟨i, _, rest⟩ := m
  funext v
  unfold shown
  apply Classical.byContradiction
  intro bad
  rw [p] at bad
  have hi : i = .bit (s (.pointer false)) false v :=
    Classical.byContradiction fun h => bad (rest _ fun e => h e.symm)
  have twin := rest (.bit (s (.pointer false)) true v) (by rw [hi]; simp)
  have h1 := a.uncovered v
  have h2 := b.uncovered v
  rw [p] at h2
  exact bad (h2.trans (twin.trans h1.symm))

/-- One move of a piece changes nothing that is shown, or swaps the two pictures when they are
equal or the circuit says yes. -/
theorem one_step {s t : Piece V g → Bool} (a : Fits C out σ s) (b : Fits C out σ t)
    (m : OneMove s t) : shown t = shown s ∨ Says C out σ (shown s) (shown t) ∨
      Says C out σ (shown t) (shown s) := by
  by_cases p : t (.pointer false) = s (.pointer false)
  · exact Or.inl (shown_stays a b m p)
  · obtain ⟨i, _, rest⟩ := m
    have hi : i = .pointer false :=
      Classical.byContradiction fun h => p (rest _ fun e => h e.symm)
    have twin := rest (.pointer true) (by rw [hi]; simp)
    have hf := rest .free (by rw [hi]; simp)
    have bits : ∀ c v, t (.bit c false v) = s (.bit c false v) := fun c v =>
      rest _ (by rw [hi]; simp)
    have w : s .free = false := by
      cases h : s .free with
      | false => rfl
      | true =>
        have h1 := a.locked h
        have h2 := b.locked (hf.trans h)
        exact absurd (h2.trans (twin.trans h1.symm)) p
    have st : shown t = fun v => s (.bit (t (.pointer false)) false v) := funext fun v => bits _ v
    have ss : shown s = fun v => s (.bit (s (.pointer false)) false v) := rfl
    rw [st, ss]
    have ch := a.checked w
    revert p ch
    cases s (.pointer false) <;> cases t (.pointer false) <;> intro p ch
    · exact absurd rfl p
    · rcases ch with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
    · rcases ch with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact absurd rfl p


/-! ### Two kinds of states -/

/-- The resting state. Both pictures are `x`, the pointer is at `b`, and the rest may be
rewritten. -/
def resting (b : Bool) (x : V → Bool) : Piece V g → Bool
  | .bit _ _ v => x v
  | .pointer _ => b
  | .free => true
  | .alike => false
  | .value _ => false
  | .left _ => false
  | .right _ => false

open Classical in
/-- The pictures are `x` and `y` and every gate has its right value. The pointer, its twin and
the piece `free` are at `p`, `q` and `w`. -/
noncomputable def stage (C : Gates (Input V S) g) (σ : S → Bool) (x y : V → Bool)
    (p q w : Bool) : Piece V g → Bool
  | .bit false _ v => x v
  | .bit true _ v => y v
  | .pointer false => p
  | .pointer true => q
  | .free => w
  | .alike => decide (x = y)
  | .value k => C.value (seen x y σ) k
  | .left k => join (seen x y σ) (C.value (seen x y σ)) (C.left k)
  | .right k => join (seen x y σ) (C.value (seen x y σ)) (C.right k)

theorem resting_fits (b : Bool) (x : V → Bool) : Fits C out σ (resting b x) where
  uncovered _ := rfl
  closed h := Bool.noConfusion h
  locked _ := rfl
  equal h := Bool.noConfusion h
  never _ h := Bool.noConfusion h
  one h := Bool.noConfusion h
  two h := Bool.noConfusion h
  first h := Bool.noConfusion h
  second h := Bool.noConfusion h
  yes h := Bool.noConfusion h

theorem stage_gate (x y : V → Bool) (p q w : Bool) (k : Fin g) :
    stage C σ x y p q w (.value k) =
      !(stage C σ x y p q w (.left k) && stage C σ x y p q w (.right k)) :=
  (gates_eq C (seen x y σ) (C.value (seen x y σ))).2 rfl k

open Classical in
theorem stage_fits {x y : V → Bool} (h : x = y ∨ Says C out σ x y) {p q w : Bool}
    (hw : w = true → p = q) : Fits C out σ (stage C σ x y p q w) where
  uncovered v := by
    show stage C σ x y p q w (.bit p false v) = stage C σ x y p q w (.bit p true v)
    cases p <;> rfl
  closed _ b v := by cases b <;> rfl
  locked := hw
  equal e v := congrFun (of_decide_eq_true e) v
  never k := by
    rw [stage_gate x y p q w k]
    cases stage C σ x y p q w (.left k) <;> cases stage C σ x y p q w (.right k) <;> simp
  one _ k := by
    rw [stage_gate x y p q w k]
    cases stage C σ x y p q w (.left k) <;> cases stage C σ x y p q w (.right k) <;> simp
  two _ k := by
    rw [stage_gate x y p q w k]
    cases stage C σ x y p q w (.left k) <;> cases stage C σ x y p q w (.right k) <;> simp
  first _ _ := rfl
  second _ _ := rfl
  yes _ := by
    rcases h with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr h

theorem shown_resting (b : Bool) (x : V → Bool) : shown (resting b x : Piece V g → Bool) = x := rfl

theorem shown_stage (x y : V → Bool) (p q w : Bool) :
    shown (stage C σ x y p q w) = bif p then y else x := by
  funext v
  show stage C σ x y p q w (.bit p false v) = _
  cases p <;> rfl

theorem stage_free (x y : V → Bool) (p q w : Bool) :
    OneMove (stage C σ x y p q w) (stage C σ x y p q (!w)) := by
  refine ⟨.free, by show (!w) ≠ w; cases w <;> simp, ?_⟩
  intro j hj
  cases j with
  | bit c t v => cases c <;> rfl
  | pointer t => cases t <;> rfl
  | free => exact absurd rfl hj
  | _ => rfl

theorem stage_pointer (x y : V → Bool) (p q w : Bool) :
    OneMove (stage C σ x y p q w) (stage C σ x y (!p) q w) := by
  refine ⟨.pointer false, by show (!p) ≠ p; cases p <;> simp, ?_⟩
  intro j hj
  cases j with
  | bit c t v => cases c <;> rfl
  | pointer t =>
    cases t with
    | false => exact absurd rfl hj
    | true => rfl
  | _ => rfl

theorem stage_twin (x y : V → Bool) (p q w : Bool) :
    OneMove (stage C σ x y p q w) (stage C σ x y p (!q) w) := by
  refine ⟨.pointer true, by show (!q) ≠ q; cases q <;> simp, ?_⟩
  intro j hj
  cases j with
  | bit c t v => cases c <;> rfl
  | pointer t =>
    cases t with
    | true => exact absurd rfl hj
    | false => rfl
  | _ => rfl

/-! ### Rewriting the covered picture and the gates -/

/-- The numbers below `n`, in order. -/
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

/-- The pieces that are rewritten while picture `b` is covered. -/
def work [Listed V] (g : Nat) (b : Bool) : List (Piece V g) :=
  .alike :: (Listed.all.map (.bit b false) ++ (Listed.all.map (.bit b true) ++
    ((fins g).map .value ++ ((fins g).map .left ++ (fins g).map .right))))

theorem work_length [Listed V] (g : Nat) (b : Bool) :
    (work g b : List (Piece V g)).length = 2 * size V + 3 * g + 1 := by
  simp only [work, List.length_cons, List.length_append, List.length_map, fins_length, size]
  omega

theorem mem_work [Listed V] (b : Bool) (i : Piece V g) :
    i ∈ work g b ∨ (∃ t v, i = .bit (!b) t v) ∨ (∃ t, i = .pointer t) ∨ i = .free := by
  have map : ∀ {A B : Type} {f : A → B} {l : List A} {a : A}, a ∈ l → f a ∈ l.map f :=
    fun h => List.mem_map.2 ⟨_, h, rfl⟩
  cases i with
  | bit c t v =>
    by_cases h : c = b
    · refine Or.inl (List.mem_cons_of_mem _ ?_)
      rw [h]
      cases t with
      | false => exact List.mem_append.2 (Or.inl (map (Listed.complete v)))
      | true =>
        exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl (map (Listed.complete v)))))
    · have e : c = !b := by cases c <;> cases b <;> simp at h ⊢
      exact Or.inr (Or.inl ⟨t, v, by rw [e]⟩)
  | pointer t => exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
  | free => exact Or.inr (Or.inr (Or.inr rfl))
  | alike => exact Or.inl (List.mem_cons_self _ _)
  | value k =>
    refine Or.inl (List.mem_cons_of_mem _ ?_)
    exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (List.mem_append.2
      (Or.inl (map (fins_complete g k)))))))
  | left k =>
    refine Or.inl (List.mem_cons_of_mem _ ?_)
    exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (List.mem_append.2
      (Or.inr (List.mem_append.2 (Or.inl (map (fins_complete g k)))))))))
  | right k =>
    refine Or.inl (List.mem_cons_of_mem _ ?_)
    exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr (List.mem_append.2
      (Or.inr (List.mem_append.2 (Or.inr (map (fins_complete g k)))))))))

variable {pos : (V → Bool) → P}

/-- From any legal state in which `free` is on, hidden moves lead to the resting state. -/
theorem settle_free [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) (w : s .free = true) :
    ∃ m, m ≤ 2 * size V + 3 * g + 1 ∧
      Play (Fits C out σ) (fun s => pos (shown s)) s 0 m (resting (s (.pointer false)) (shown s)) := by
  have twin := a.locked w
  rw [← work_length g (!s (.pointer false))]
  apply change
  · intro i ne
    rcases mem_work (!s (.pointer false)) i with h | ⟨t, v, h⟩ | ⟨t, h⟩ | h
    · exact h
    · refine absurd ?_ ne
      rw [h, Bool.not_not]
      cases t with
      | false => rfl
      | true => exact a.uncovered v
    · refine absurd ?_ ne
      rw [h]
      cases t with
      | false => rfl
      | true => exact twin
    · refine absurd ?_ ne
      rw [h, w]
      rfl
  · intro f hf
    have fp : f (.pointer false) = s (.pointer false) := (hf _).elim id id
    have fq : f (.pointer true) = s (.pointer false) := (hf _).elim (fun h => h.trans twin.symm) id
    have fw : f .free = true := (hf _).elim (fun h => h.trans w) id
    have fa : f .alike = true → s .alike = true := by
      intro e
      rcases hf .alike with h | h
      · exact h.symm.trans e
      · exact absurd (h.symm.trans e) (by simp [resting])
    have fb : ∀ v, f (.bit (s (.pointer false)) false v) = shown s v := fun v => (hf _).elim id id
    have fc : ∀ v, f (.bit (s (.pointer false)) true v) = shown s v := fun v =>
      (hf _).elim (fun h => h.trans (a.uncovered v).symm) id
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v
        rw [fp]
        exact (fb v).trans (fc v).symm
      · intro h; exact absurd (h.symm.trans fw) (by simp)
      · intro _; exact fp.trans fq.symm
      · intro e v
        have eq := a.equal (fa e) v
        have all : ∀ c, s (.bit c false v) = shown s v := by
          intro c
          show s (.bit c false v) = s (.bit (s (.pointer false)) false v)
          cases c <;> cases s (.pointer false) <;> first | rfl | exact eq | exact eq.symm
        have get : ∀ c, f (.bit c false v) = shown s v := fun c =>
          (hf _).elim (fun h => h.trans (all c)) id
        exact (get false).trans (get true).symm
      · intro k h1 h2 h3
        have get : ∀ {i : Piece V g}, resting (s (.pointer false)) (shown s) i = false →
            f i = true → s i = true := by
          intro i hi e
          rcases hf i with h | h
          · exact h.symm.trans e
          · exact absurd ((h.trans hi).symm.trans e) (by simp)
        exact a.never k (get rfl h1) (get rfl h2) (get rfl h3)
      all_goals
        intro h; exact absurd (h.symm.trans fw) (by simp)
    · refine congrArg pos (funext fun v => ?_)
      show f (.bit (f (.pointer false)) false v) = shown s v
      rw [fp]
      exact fb v


/-- From any legal state, hidden moves lead to the resting state. -/
theorem settle [Listed V] {s : Piece V g → Bool} (a : Fits C out σ s) :
    ∃ m, m ≤ 2 * size V + 3 * g + 3 ∧
      Play (Fits C out σ) (fun s => pos (shown s)) s 0 m (resting (s (.pointer false)) (shown s)) := by
  cases w : s .free with
  | true =>
    obtain ⟨m, hm, play⟩ := settle_free (pos := pos) a w
    exact ⟨m, by omega, play⟩
  | false =>
    -- First move the twin of the pointer, then switch `free` on.
    let s1 : Piece V g → Bool := fun i =>
      match i with
      | .pointer true => s (.pointer false)
      | i => s i
    let s2 : Piece V g → Bool := fun i =>
      match i with
      | .pointer true => s (.pointer false)
      | .free => true
      | i => s i
    have near : ∀ f : Piece V g → Bool, (∀ i, i ≠ .pointer true → f i = s i) → Fits C out σ f := by
      intro f e
      have ep : f (.pointer false) = s (.pointer false) := e _ (by simp)
      have eb : ∀ c t v, f (.bit c t v) = s (.bit c t v) := fun c t v => e _ (by simp)
      have ef : f .free = s .free := e _ (by simp)
      have ea : f .alike = s .alike := e _ (by simp)
      have eo : (fun k => f (.value k)) = fun k => s (.value k) := funext fun k => e _ (by simp)
      have el : ∀ k, f (.left k) = s (.left k) := fun k => e _ (by simp)
      have er : ∀ k, f (.right k) = s (.right k) := fun k => e _ (by simp)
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
      · intro h v; rw [eb, eb]; exact a.equal (ea ▸ h) v
      · intro k h1 h2 h3
        exact a.never k ((congrFun eo k).symm.trans h1) ((el k).symm.trans h2)
          ((er k).symm.trans h3)
      · intro _ k
        rw [show f (.value k) = s (.value k) from congrFun eo k, el]
        exact a.one w k
      · intro _ k
        rw [show f (.value k) = s (.value k) from congrFun eo k, er]
        exact a.two w k
      · intro _ k; rw [el, ev, eo]; exact a.first w k
      · intro _ k; rw [er, ev, eo]; exact a.second w k
      · intro _; rw [ea, ev, eo]; exact a.yes w
    have fits2 : Fits C out σ s2 := by
      refine ⟨a.uncovered, ?_, fun _ => rfl, a.equal, a.never, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact fun h => Bool.noConfusion h
    have one : ∃ m, m ≤ 1 ∧ Play (Fits C out σ) (fun s => pos (shown s)) s 0 m s1 := by
      have h := change (L := Fits C out σ) (read := fun s => pos (shown s)) (s := s) (t := s1)
        [.pointer true]
      refine h ?_ ?_
      · intro i ne
        cases i with
        | pointer t =>
          cases t with
          | false => exact absurd rfl ne
          | true => exact List.mem_cons_self _ _
        | _ => exact absurd rfl ne
      · intro f hf
        have e : ∀ i, i ≠ .pointer true → f i = s i := by
          intro i hi
          cases i with
          | pointer t =>
            cases t with
            | false => exact (hf _).elim id id
            | true => exact absurd rfl hi
          | _ => exact (hf _).elim id id
        refine ⟨near f e, congrArg pos (funext fun v => ?_)⟩
        show f (.bit (f (.pointer false)) false v) = s (.bit (s (.pointer false)) false v)
        rw [e (.pointer false) (by simp), e _ (by simp)]
    have two : OneMove s1 s2 := by
      refine ⟨.free, by show true ≠ s .free; rw [w]; simp, ?_⟩
      intro j hj
      cases j with
      | pointer t => cases t <;> rfl
      | free => exact absurd rfl hj
      | _ => rfl
    obtain ⟨m1, h1, p1⟩ := one
    obtain ⟨m2, h2, p2⟩ := settle_free (pos := pos) fits2 rfl
    have all := (Play.still p1 two fits2 rfl).trans p2
    exact ⟨m1 + 1 + m2, by omega, all⟩

open Classical in
/-- With the pointer at `b`, hidden moves lead from the resting state to the state with the
pictures `x` and `y`. -/
theorem prepare [Listed V] (b : Bool) {x y : V → Bool} :
    ∃ m, m ≤ 2 * size V + 3 * g + 1 ∧
      Play (Fits C out σ) (fun s => pos (shown s)) (resting b (bif b then y else x)) 0 m
        (stage C σ x y b b true) := by
  rw [← work_length g (!b)]
  apply change
  · intro i ne
    rcases mem_work (!b) i with h | ⟨t, v, h⟩ | ⟨t, h⟩ | h
    · exact h
    · refine absurd ?_ ne
      rw [h]
      cases b <;> rfl
    · refine absurd ?_ ne
      rw [h]
      cases t <;> rfl
    · refine absurd ?_ ne
      rw [h]
      rfl
  · intro f hf
    have fp : ∀ t, f (.pointer t) = b := fun t => by
      cases t <;> exact (hf _).elim id id
    have fw : f .free = true := (hf _).elim id id
    have fa : f .alike = true → x = y := by
      intro e
      rcases hf .alike with h | h
      · exact absurd (h.symm.trans e) (by simp [resting])
      · exact of_decide_eq_true (h.symm.trans e)
    have fb : ∀ t v, f (.bit b t v) = (bif b then y else x) v := by
      intro t v
      cases b <;> exact (hf _).elim id id
    have never : ∀ k, f (.value k) = true → f (.left k) = true → f (.right k) = true → False := by
      intro k h1 h2 h3
      have get : ∀ {i : Piece V g}, resting b (bif b then y else x) i = false →
          f i = true → stage C σ x y b b true i = true := by
        intro i hi e
        rcases hf i with h | h
        · exact absurd ((h.trans hi).symm.trans e) (by simp)
        · exact h.symm.trans e
      have e := stage_gate (C := C) (σ := σ) x y b b true k
      rw [get (i := .value k) rfl h1, get (i := .left k) rfl h2, get (i := .right k) rfl h3] at e
      exact absurd e (by simp)
    constructor
    · refine ⟨?_, ?_, ?_, ?_, never, ?_, ?_, ?_, ?_, ?_⟩
      · intro v
        rw [fp]
        exact (fb false v).trans (fb true v).symm
      · intro h; exact absurd (h.symm.trans fw) (by simp)
      · intro _; exact (fp false).trans (fp true).symm
      · intro e v
        have xy := fa e
        have get : ∀ c, f (.bit c false v) = x v := by
          intro c
          refine (hf _).elim (fun h => h.trans ?_) (fun h => h.trans ?_)
          · show (bif b then y else x) v = x v
            rw [xy]; cases b <;> rfl
          · rw [← xy]; cases c <;> rfl
        exact (get false).trans (get true).symm
      all_goals
        intro h; exact absurd (h.symm.trans fw) (by simp)
    · refine congrArg pos (funext fun v => ?_)
      show f (.bit (f (.pointer false)) false v) = (bif b then y else x) v
      rw [fp]
      exact fb false v

/-- The pointer can swap the two pictures when they are equal or the circuit says yes. -/
theorem cross [Listed V] {x y : V → Bool} (h : x = y ∨ Says C out σ x y) :
    ∃ k m, m ≤ 4 * size V + 6 * g + 6 ∧ (pos x = pos y → k = 0) ∧ (pos x ≠ pos y → k = 1) ∧
      Play (Fits C out σ) (fun s => pos (shown s)) (resting false x) k m (resting true y) := by
  obtain ⟨m1, h1, p1⟩ := prepare (C := C) (out := out) (σ := σ) (pos := pos) false (x := x) (y := y)
  obtain ⟨m2, h2, p2⟩ := prepare (C := C) (out := out) (σ := σ) (pos := pos) true (x := x) (y := y)
  have f1 : Fits C out σ (stage C σ x y false false false) := stage_fits h (fun e => Bool.noConfusion e)
  have f2 : Fits C out σ (stage C σ x y true false false) := stage_fits h (fun e => Bool.noConfusion e)
  have f3 : Fits C out σ (stage C σ x y true true false) := stage_fits h (fun e => Bool.noConfusion e)
  have f4 : Fits C out σ (stage C σ x y true true true) := stage_fits h (fun _ => rfl)
  have q1 := Play.still p1 (stage_free x y false false true) f1 rfl
  have g3 : Play (Fits C out σ) (fun s => pos (shown s)) (stage C σ x y true false false) 0
      (0 + 1) (stage C σ x y true true false) :=
    .still (.stay f2) (stage_twin x y true false false) f3 rfl
  have g4 : Play (Fits C out σ) (fun s => pos (shown s)) (stage C σ x y true false false) 0
      (0 + 1 + 1) (stage C σ x y true true true) :=
    .still g3 (stage_free x y true true false) f4 rfl
  have last := g4.trans p2.symm
  by_cases e : pos x = pos y
  · refine ⟨0, _, ?_, fun _ => rfl, fun ne => absurd e ne,
      (Play.still q1 (stage_pointer x y false false false) f2 ?_).trans last⟩
    · omega
    · exact e.symm
  · refine ⟨1, _, ?_, fun eq => absurd eq e, fun _ => rfl,
      (Play.turn q1 (stage_pointer x y false false false) f2 ?_).trans last⟩
    · omega
    · exact fun h => e h.symm


/-- The circuit answers the right question about every two different pictures `x` and `y`: do they
show the same position, or positions joined by a move of the puzzle? -/
def Right (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool)
    (pos : (V → Bool) → P) (Z : Puzzle P) : Prop :=
  ∀ x y, x ≠ y → (Says C out σ x y ↔ pos x = pos y ∨ Z.move (pos x) (pos y))

/-- **The machine is the puzzle.** -/
theorem machine_plays [Listed V] {Z : Puzzle P} (undo : Z.Undoable) (onto : ∀ p, ∃ x, pos x = p)
    (right : Right C out σ pos Z) :
    Plays (Fits C out σ) (fun s => pos (shown s)) Z (4 * size V + 6 * g + 6) := by
  -- Every play of the machine is a solution of the puzzle.
  have sound : ∀ {k m s t}, Play (Fits C out σ) (fun s => pos (shown s)) s k m t →
      Z.Route (pos (shown s)) k (pos (shown t)) := by
    intro k m s t play
    induction play with
    | stay _ => exact .stay
    | @still k _ t u _ _ _ r ih =>
      have r' : pos (shown u) = pos (shown t) := r
      rw [r']
      exact ih
    | @turn k _ t u p move fits r ih =>
      have r' : pos (shown u) ≠ pos (shown t) := r
      have ne : shown u ≠ shown t := fun e => r' (congrArg pos e)
      refine .move ih ?_
      rcases one_step p.finish fits move with h | h | h
      · exact absurd h ne
      · rcases (right _ _ (Ne.symm ne)).1 h with e | e
        · exact absurd e.symm r'
        · exact e
      · rcases (right _ _ ne).1 h with e | e
        · exact absurd e r'
        · exact undo _ _ e
  -- The pointer goes to the other side while the position stays or makes one move.
  have hop : ∀ (b : Bool) (x y : V → Bool), (pos x = pos y ∨ Z.move (pos x) (pos y)) →
      ∃ k m, m ≤ 4 * size V + 6 * g + 6 ∧ (pos x = pos y → k = 0) ∧ (pos x ≠ pos y → k = 1) ∧
        Play (Fits C out σ) (fun s => pos (shown s)) (resting b x) k m (resting (!b) y) := by
    intro b x y h
    have says : ∀ x y, (pos x = pos y ∨ Z.move (pos x) (pos y)) → x = y ∨ Says C out σ x y := by
      intro x y h
      by_cases e : x = y
      · exact Or.inl e
      · exact Or.inr ((right x y e).2 h)
    cases b with
    | false => exact cross (says x y h)
    | true =>
      have h' : pos y = pos x ∨ Z.move (pos y) (pos x) := h.imp Eq.symm (undo _ _)
      obtain ⟨k, m, hm, h0, h1, play⟩ := cross (C := C) (out := out) (σ := σ) (pos := pos)
        (says y x h')
      exact ⟨k, m, hm, fun e => h0 e.symm, fun e => h1 (Ne.symm e), play.symm⟩
  -- Every solution of the puzzle can be played.
  have follow : ∀ {k r} (b : Bool) (x : V → Bool), Z.Route (pos x) k r →
      ∃ (c : Bool) (y : V → Bool) (m : Nat), pos y = r ∧ m ≤ k * (4 * size V + 6 * g + 6) ∧
        Play (Fits C out σ) (fun s => pos (shown s)) (resting b x) k m (resting c y) := by
    intro k r b x route
    induction route with
    | stay => exact ⟨b, x, 0, rfl, Nat.zero_le _, .stay (resting_fits b x)⟩
    | @move k q r _ mv ih =>
      obtain ⟨c, y, m, hy, hm, play⟩ := ih
      obtain ⟨z, hz⟩ := onto r
      have mv' : Z.move (pos y) (pos z) := by rw [hy, hz]; exact mv
      obtain ⟨k', m', hm', _, h1, play'⟩ := hop c y z (Or.inr mv')
      have ne : pos y ≠ pos z := fun e => Z.changes (pos y) (by rw [← e] at mv'; exact mv')
      have k1 := h1 ne
      subst k1
      refine ⟨!c, z, m + m', hz, ?_, play.trans play'⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add hm hm'
  have complete : ∀ k s t, Fits C out σ s → Fits C out σ t →
      Z.Route (pos (shown s)) k (pos (shown t)) →
      ∃ m, m ≤ (k + 3) * (4 * size V + 6 * g + 6) ∧
        Play (Fits C out σ) (fun s => pos (shown s)) s k m t := by
    intro k s t fs ft route
    obtain ⟨m1, h1, p1⟩ := settle (pos := pos) fs
    obtain ⟨m2, h2, p2⟩ := settle (pos := pos) ft
    obtain ⟨c, y, m3, hy, h3, p3⟩ := follow (s (.pointer false)) (shown s) route
    -- Now move inside one position from the picture `y` to the picture of `t`.
    have inside : ∃ m, m ≤ 2 * (4 * size V + 6 * g + 6) ∧
        Play (Fits C out σ) (fun s => pos (shown s)) (resting c y) 0 m
          (resting (t (.pointer false)) (shown t)) := by
      by_cases e : t (.pointer false) = c
      · obtain ⟨k1, n1, l1, z1, _, q1⟩ := hop c y y (Or.inl rfl)
        obtain ⟨k2, n2, l2, z2, _, q2⟩ := hop (!c) y (shown t) (Or.inl hy)
        have a1 := z1 rfl
        have a2 := z2 hy
        subst a1; subst a2
        rw [Bool.not_not] at q2
        rw [e]
        exact ⟨n1 + n2, by omega, q1.trans q2⟩
      · obtain ⟨k1, n1, l1, z1, _, q1⟩ := hop c y (shown t) (Or.inl hy)
        have a1 := z1 hy
        subst a1
        have e' : t (.pointer false) = !c := by
          cases h : t (.pointer false) <;> cases c <;> simp_all
        rw [e']
        exact ⟨n1, by omega, q1⟩
    obtain ⟨m4, h4, p4⟩ := inside
    have all := ((p1.trans p3).trans p4).trans p2.symm
    rw [Nat.zero_add, Nat.add_zero] at all
    refine ⟨_, ?_, all⟩
    rw [Nat.add_mul]
    omega
  refine ⟨?_, ?_, complete⟩
  · intro p
    obtain ⟨x, hx⟩ := onto p
    exact ⟨resting false x, resting_fits false x, hx⟩
  · intro k s t fs ft
    exact ⟨fun ⟨m, play⟩ => sound play, fun route =>
      let ⟨m, _, play⟩ := complete k s t fs ft route
      ⟨m, play⟩⟩

end Proofs

/-! ### Short rules -/

/-- A rule lists choices. It is met when some named piece is in the named position. -/
abbrev Rule (I : Type) := List (I × Bool)

/-- At least one choice of the rule is met. -/
def Holds (c : Rule I) (s : I → Bool) : Prop := ∃ l, l ∈ c ∧ s l.1 = l.2

/-- Every rule is met. -/
def Meets (F : List (Rule I)) (s : I → Bool) : Prop := ∀ c, c ∈ F → Holds c s

theorem holds_three {a b c : I × Bool} {s : I → Bool} :
    Holds [a, b, c] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 ∨ s c.1 = c.2 := by
  constructor
  · intro ⟨l, hl, e⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with h | h | h
    · exact Or.inl (h ▸ e)
    · exact Or.inr (Or.inl (h ▸ e))
    · exact Or.inr (Or.inr (h ▸ e))
  · intro h
    rcases h with h | h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨c, by simp, h⟩

theorem meets_append {F G : List (Rule I)} {s : I → Bool} :
    Meets (F ++ G) s ↔ Meets F s ∧ Meets G s := by
  constructor
  · intro all
    exact ⟨fun c hc => all c (List.mem_append.2 (Or.inl hc)),
      fun c hc => all c (List.mem_append.2 (Or.inr hc))⟩
  · intro ⟨a, b⟩ c hc
    rcases List.mem_append.1 hc with h | h
    · exact a c h
    · exact b c h

theorem meets_bind {f : J → List (Rule I)} {l : List J} {s : I → Bool} :
    Meets (l.bind f) s ↔ ∀ a, a ∈ l → Meets (f a) s := by
  constructor
  · intro all a ha c hc
    exact all c (List.mem_bind.2 ⟨a, ha, hc⟩)
  · intro all c hc
    obtain ⟨a, ha, h⟩ := List.mem_bind.1 hc
    exact all a ha c h

theorem meets_cons {c : Rule I} {F : List (Rule I)} {s : I → Bool} :
    Meets (c :: F) s ↔ Holds c s ∧ Meets F s := by
  constructor
  · intro all
    exact ⟨all c (List.mem_cons_self _ _), fun d hd => all d (List.mem_cons_of_mem _ hd)⟩
  · intro ⟨a, b⟩ d hd
    rcases List.mem_cons.1 hd with h | h
    · exact h ▸ a
    · exact b d h

theorem meets_nil {s : I → Bool} : Meets ([] : List (Rule I)) s :=
  fun _ hc => absurd hc (List.not_mem_nil _)

/-- Two rules. Either the choice `l` is met or the pieces `a` and `b` agree. -/
def orEqual (l : I × Bool) (a b : I) : List (Rule I) :=
  [[l, (a, true), (b, false)], [l, (a, false), (b, true)]]

theorem meets_orEqual {l : I × Bool} {a b : I} {s : I → Bool} :
    Meets (orEqual l a b) s ↔ s l.1 = l.2 ∨ s a = s b := by
  unfold orEqual
  rw [meets_cons, meets_cons, holds_three, holds_three]
  constructor
  · intro ⟨h1, h2, _⟩
    rcases h1 with h | h | h
    · exact Or.inl h
    · rcases h2 with h' | h' | h'
      · exact Or.inl h'
      · exact absurd (h.symm.trans h') (by simp)
      · exact Or.inr (h.trans h'.symm)
    · rcases h2 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (h'.trans h.symm)
      · exact absurd (h.symm.trans h') (by simp)
  · intro h
    rcases h with h | h
    · exact ⟨Or.inl h, Or.inl h, meets_nil⟩
    · cases e : s b with
      | false => exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl (h.trans e)), meets_nil⟩
      | true => exact ⟨Or.inr (Or.inl (h.trans e)), Or.inr (Or.inr rfl), meets_nil⟩

/-- The piece or the switch that carries a wire of the circuit. -/
def carrier : Input V S ⊕ Fin g → S ⊕ Piece V g
  | .inl (.inl (c, v)) => .inr (.bit c false v)
  | .inl (.inr c) => .inl c
  | .inr k => .inr (.value k)

/-- Ten rules for every bit of the pictures. -/
def bitRules (g : Nat) (S : Type) (v : V) : List (Rule (S ⊕ Piece V g)) :=
  orEqual (.inr (.pointer false), true) (.inr (.bit false false v)) (.inr (.bit false true v)) ++
  (orEqual (.inr (.pointer false), false) (.inr (.bit true false v)) (.inr (.bit true true v)) ++
  (orEqual (.inr .free, true) (.inr (.bit false false v)) (.inr (.bit false true v)) ++
  (orEqual (.inr .free, true) (.inr (.bit true false v)) (.inr (.bit true true v)) ++
  orEqual (.inr .alike, false) (.inr (.bit false false v)) (.inr (.bit true false v)))))

/-- Seven rules for every gate. -/
def gateRules (C : Gates (Input V S) g) (k : Fin g) : List (Rule (S ⊕ Piece V g)) :=
  [(.inr (.value k), false), (.inr (.left k), false), (.inr (.right k), false)] ::
  [(.inr .free, true), (.inr (.value k), true), (.inr (.left k), true)] ::
  [(.inr .free, true), (.inr (.value k), true), (.inr (.right k), true)] ::
  (orEqual (.inr .free, true) (.inr (.left k)) (carrier (C.left k)) ++
  orEqual (.inr .free, true) (.inr (.right k)) (carrier (C.right k)))

/-- All rules of the machine. -/
def rules [Listed V] (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) :
    List (Rule (S ⊕ Piece V g)) :=
  [(.inr .free, true), (.inr .alike, true), (carrier out, true)] ::
  (orEqual (.inr .free, false) (.inr (.pointer false)) (.inr (.pointer true)) ++
  ((Listed.all : List V).bind (bitRules g S) ++ (fins g).bind (gateRules C)))

theorem carrier_reads (σ : S → Bool) (s : Piece V g → Bool) (w : Input V S ⊕ Fin g) :
    join σ s (carrier w) = join (view σ s) (fun k => s (.value k)) w := by
  rcases w with (⟨c, v⟩ | c) | k
  · cases c <;> rfl
  · rfl
  · rfl

theorem not_true_iff {b : Bool} : ¬ b = true ↔ b = false := by cases b <;> simp

theorem by_free {b : Bool} {p : Prop} : (b = true ∨ p) ↔ (b = false → p) := by
  cases b <;> simp

/-- The rules say exactly which states are legal. -/
theorem rules_iff [Listed V] (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool)
    (s : Piece V g → Bool) : Meets (rules C out) (join σ s) ↔ Fits C out σ s := by
  have bits : Meets ((Listed.all : List V).bind (bitRules g S)) (join σ s) ↔ ∀ v,
      (s (.pointer false) = true ∨ s (.bit false false v) = s (.bit false true v)) ∧
      (s (.pointer false) = false ∨ s (.bit true false v) = s (.bit true true v)) ∧
      (s .free = true ∨ s (.bit false false v) = s (.bit false true v)) ∧
      (s .free = true ∨ s (.bit true false v) = s (.bit true true v)) ∧
      (s .alike = false ∨ s (.bit false false v) = s (.bit true false v)) := by
    rw [meets_bind]
    constructor
    · intro h v
      have a := h v (Listed.complete v)
      simp only [bitRules, meets_append, meets_orEqual] at a
      exact a
    · intro h v _
      simp only [bitRules, meets_append, meets_orEqual]
      exact h v
  have gates : Meets ((fins g).bind (gateRules C)) (join σ s) ↔ ∀ k,
      (s (.value k) = false ∨ s (.left k) = false ∨ s (.right k) = false) ∧
      (s .free = true ∨ s (.value k) = true ∨ s (.left k) = true) ∧
      (s .free = true ∨ s (.value k) = true ∨ s (.right k) = true) ∧
      (s .free = true ∨
        s (.left k) = join (view σ s) (fun k => s (.value k)) (C.left k)) ∧
      (s .free = true ∨
        s (.right k) = join (view σ s) (fun k => s (.value k)) (C.right k)) := by
    rw [meets_bind]
    constructor
    · intro h k
      have a := h k (fins_complete g k)
      simp only [gateRules, meets_cons, meets_append, meets_orEqual, holds_three,
        carrier_reads] at a
      exact a
    · intro h k _
      simp only [gateRules, meets_cons, meets_append, meets_orEqual, holds_three, carrier_reads]
      exact h k
  unfold rules
  rw [meets_cons, meets_append, meets_append, bits, gates, meets_orEqual, holds_three]
  simp only [carrier_reads]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have h1' : s .free = true ∨ s .alike = true ∨
        join (view σ s) (fun k => s (.value k)) out = true := h1
    have h2' : s .free = false ∨ s (.pointer false) = s (.pointer true) := h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨a, b, _⟩ := h3 v
      cases p : s (.pointer false) with
      | false => exact a.resolve_left (by rw [p]; simp)
      | true => exact b.resolve_left (by rw [p]; simp)
    · intro w b v
      obtain ⟨_, _, c, d, _⟩ := h3 v
      cases b with
      | false => exact by_free.1 c w
      | true => exact by_free.1 d w
    · intro w
      exact h2'.resolve_left (by rw [w]; simp)
    · intro e v
      exact (h3 v).2.2.2.2.resolve_left (by rw [e]; simp)
    · intro k a b c
      rcases (h4 k).1 with h | h | h
      · exact absurd (h.symm.trans a) (by simp)
      · exact absurd (h.symm.trans b) (by simp)
      · exact absurd (h.symm.trans c) (by simp)
    · intro w k; exact by_free.1 (h4 k).2.1 w
    · intro w k; exact by_free.1 (h4 k).2.2.1 w
    · intro w k; exact by_free.1 (h4 k).2.2.2.1 w
    · intro w k; exact by_free.1 (h4 k).2.2.2.2 w
    · intro w; exact by_free.1 h1' w
  · intro a
    refine ⟨by_free.2 a.yes, ?_, ?_, ?_⟩
    · show s .free = false ∨ s (.pointer false) = s (.pointer true)
      cases w : s .free with
      | false => exact Or.inl rfl
      | true => exact Or.inr (a.locked w)
    · intro v
      have u := a.uncovered v
      refine ⟨?_, ?_, by_free.2 fun w => a.closed w false v, by_free.2 fun w => a.closed w true v, ?_⟩
      · cases p : s (.pointer false) with
        | true => exact Or.inl rfl
        | false => rw [p] at u; exact Or.inr u
      · cases p : s (.pointer false) with
        | false => exact Or.inl rfl
        | true => rw [p] at u; exact Or.inr u
      · cases e : s .alike with
        | false => exact Or.inl rfl
        | true => exact Or.inr (a.equal e v)
    · intro k
      refine ⟨?_, by_free.2 fun w => a.one w k, by_free.2 fun w => a.two w k,
        by_free.2 fun w => a.first w k, by_free.2 fun w => a.second w k⟩
      have n := a.never k
      revert n
      cases s (.value k) <;> cases s (.left k) <;> cases s (.right k) <;> simp


/-- No rule names more than three pieces. -/
def Short (F : List (Rule I)) : Prop := ∀ c, c ∈ F → c.length ≤ 3

theorem short_append {F G : List (Rule I)} (a : Short F) (b : Short G) : Short (F ++ G) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact a c h
  · exact b c h

theorem short_cons {c : Rule I} {F : List (Rule I)} (a : c.length ≤ 3) (b : Short F) :
    Short (c :: F) := by
  intro d hd
  rcases List.mem_cons.1 hd with h | h
  · exact h ▸ a
  · exact b d h

theorem short_bind {f : J → List (Rule I)} {l : List J} (a : ∀ j, Short (f j)) :
    Short (l.bind f) := by
  intro c hc
  obtain ⟨j, _, h⟩ := List.mem_bind.1 hc
  exact a j c h

theorem short_nil : Short ([] : List (Rule I)) := fun _ hc => absurd hc (List.not_mem_nil _)

theorem short_orEqual (l : I × Bool) (a b : I) : Short (orEqual l a b) :=
  short_cons (Nat.le_refl 3) (short_cons (Nat.le_refl 3) short_nil)

theorem rules_short [Listed V] (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) :
    Short (rules C out) := by
  refine short_cons (Nat.le_refl 3) (short_append (short_orEqual _ _ _)
    (short_append (short_bind fun v => ?_) (short_bind fun k => ?_)))
  · exact short_append (short_orEqual _ _ _) (short_append (short_orEqual _ _ _)
      (short_append (short_orEqual _ _ _) (short_append (short_orEqual _ _ _)
        (short_orEqual _ _ _))))
  · exact short_cons (Nat.le_refl 3) (short_cons (Nat.le_refl 3) (short_cons (Nat.le_refl 3)
      (short_append (short_orEqual _ _ _) (short_orEqual _ _ _))))

theorem length_bind {f : J → List K} {n : Nat} (l : List J) (h : ∀ j, (f j).length = n) :
    (l.bind f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.bind_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem rules_count [Listed V] (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) :
    (rules C out).length = 10 * size V + 7 * g + 3 := by
  have a := length_bind (f := bitRules (V := V) g S) (n := 10) Listed.all fun _ => rfl
  have b := length_bind (f := gateRules C) (n := 7) (fins g) fun _ => rfl
  rw [fins_length] at b
  unfold rules
  rw [List.length_cons, List.length_append, List.length_append, a, b]
  show 2 + (10 * size V + 7 * g) + 1 = _
  omega

instance [Listed V] : Listed (Piece V g) where
  all := [.pointer false, .pointer true, .free, .alike] ++
    (((Listed.all.map (.bit false false) ++ Listed.all.map (.bit false true)) ++
      (Listed.all.map (.bit true false) ++ Listed.all.map (.bit true true))) ++
      ((fins g).map .value ++ ((fins g).map .left ++ (fins g).map .right)))
  complete i := by
    have map : ∀ {A B : Type} {f : A → B} {l : List A} {a : A}, a ∈ l → f a ∈ l.map f :=
      fun h => List.mem_map.2 ⟨_, h, rfl⟩
    have inl : ∀ {A : Type} {a : A} {l m : List A}, a ∈ l → a ∈ l ++ m :=
      fun h => List.mem_append.2 (Or.inl h)
    have inr : ∀ {A : Type} {a : A} {l m : List A}, a ∈ m → a ∈ l ++ m :=
      fun h => List.mem_append.2 (Or.inr h)
    cases i with
    | pointer t => cases t <;> exact inl (by simp)
    | free => exact inl (by simp)
    | alike => exact inl (by simp)
    | bit c t v =>
      have hv := Listed.complete v
      cases c <;> cases t
      · exact inr (inl (inl (inl (map hv))))
      · exact inr (inl (inl (inr (map hv))))
      · exact inr (inl (inr (inl (map hv))))
      · exact inr (inl (inr (inr (map hv))))
    | value k => exact inr (inr (inl (map (fins_complete g k))))
    | left k => exact inr (inr (inr (inl (map (fins_complete g k)))))
    | right k => exact inr (inr (inr (inr (map (fins_complete g k)))))

theorem size_piece [Listed V] : size (Piece V g) = 4 * size V + 3 * g + 4 := by
  show (([.pointer false, .pointer true, .free, .alike] : List (Piece V g)) ++
    (((Listed.all.map (Piece.bit false false) ++ Listed.all.map (Piece.bit false true)) ++
      (Listed.all.map (Piece.bit true false) ++ Listed.all.map (Piece.bit true true))) ++
      ((fins g).map Piece.value ++
        ((fins g).map Piece.left ++ (fins g).map Piece.right)))).length = _
  simp only [List.length_append, List.length_map, fins_length, size, List.length_cons,
    List.length_nil]
  omega

/-! ### One box with switches -/

/-- The gates compute the function `f` on one of their wires. -/
def Gates.Has (C : Gates J g) (f : (J → Bool) → Bool) : Prop :=
  ∃ w, ∀ x, join x (C.value x) w = f x

theorem has_input (C : Gates J g) (j : J) : C.Has fun x => x j := ⟨.inl j, fun _ => rfl⟩

/-- One more gate computes one more function and keeps the old ones. -/
theorem grow (C : Gates J g) {f h : (J → Bool) → Bool} (hf : C.Has f) (hh : C.Has h) :
    ∃ D : Gates J (g + 1), (∀ e, C.Has e → D.Has e) ∧ D.Has fun x => !(f x && h x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hh
  refine ⟨C.add a b, ?_, .inr (Fin.last g), ?_⟩
  · intro e ⟨w, hw⟩
    refine ⟨up w, fun x => ?_⟩
    rw [join_up, value_up]
    exact hw x
  · intro x
    show (C.add a b).value x (Fin.last g) = _
    rw [value_new, ha, hb]

/-- Four more gates choose between two functions. -/
theorem choose (C : Gates J g) {a b c : (J → Bool) → Bool} (ha : C.Has a) (hb : C.Has b)
    (hc : C.Has c) :
    ∃ D : Gates J (g + 4), (∀ e, C.Has e → D.Has e) ∧ D.Has fun x => bif a x then b x else c x := by
  obtain ⟨D1, k1, n1⟩ := grow C ha ha
  obtain ⟨D2, k2, n2⟩ := grow D1 (k1 _ ha) (k1 _ hb)
  obtain ⟨D3, k3, n3⟩ := grow D2 (k2 _ n1) (k2 _ (k1 _ hc))
  obtain ⟨D4, k4, n4⟩ := grow D3 (k3 _ n2) n3
  refine ⟨D4, fun e he => k4 _ (k3 _ (k2 _ (k1 _ he))), ?_⟩
  have e : (fun x => bif a x then b x else c x) =
      fun x => !(!(a x && b x) && !(!(a x && a x) && c x)) := by
    funext x
    cases a x <;> cases b x <;> cases c x <;> rfl
  rw [e]
  exact n4

/-- The first position in the list whose lamp is on, or `d` if no lamp is on. -/
def lead (d : P) (x : P → Bool) : List P → P
  | [] => d
  | p :: l => bif x p then p else lead d x l

/-- A circuit for one row of a table: the entry of `p` and the leading lamp of the second
picture. -/
theorem row {e : P → P → (Input P S → Bool) → Bool} (d p : P) : ∀ (l : List P) {g : Nat}
    (C : Gates (Input P S) g), (∀ p q, C.Has (e p q)) →
    ∃ (g' : Nat) (D : Gates (Input P S) g'), g' = g + 4 * l.length ∧ (∀ f, C.Has f → D.Has f) ∧
      D.Has fun z => e p (lead d (fun q => z (.inl (true, q))) l) z
  | [], g, C, h => ⟨g, C, rfl, fun _ hf => hf, h p d⟩
  | q :: l, g, C, h => by
    obtain ⟨g1, D1, e1, k1, n1⟩ := row d p l C h
    obtain ⟨D2, k2, n2⟩ := choose D1 (has_input D1 (.inl (true, q))) (k1 _ (h p q)) n1
    refine ⟨g1 + 4, D2, by rw [List.length_cons]; omega, fun f hf => k2 _ (k1 _ hf), ?_⟩
    have eq : (fun z : Input P S → Bool => e p (lead d (fun q => z (.inl (true, q))) (q :: l)) z) =
        fun z => bif z (.inl (true, q)) then e p q z
          else e p (lead d (fun q => z (.inl (true, q))) l) z := by
      funext z
      simp only [lead]
      cases z (.inl (true, q)) <;> rfl
    rw [eq]
    exact n2

/-- A circuit for a whole table: the entry of the two leading lamps. -/
theorem table {e : P → P → (Input P S → Bool) → Bool} (d : P) (all : List P) :
    ∀ (l : List P) {g : Nat} (C : Gates (Input P S) g), (∀ p q, C.Has (e p q)) →
    ∃ (g' : Nat) (D : Gates (Input P S) g'),
      g' = g + 4 * all.length + l.length * (4 * all.length + 4) ∧ (∀ f, C.Has f → D.Has f) ∧
      D.Has fun z => e (lead d (fun q => z (.inl (false, q))) l)
        (lead d (fun q => z (.inl (true, q))) all) z
  | [], g, C, h => by
    obtain ⟨g1, D1, e1, k1, n1⟩ := row d d all C h
    exact ⟨g1, D1, by rw [List.length_nil, Nat.zero_mul]; exact e1, k1, n1⟩
  | p :: l, g, C, h => by
    obtain ⟨g1, D1, e1, k1, n1⟩ := table d all l C h
    obtain ⟨g2, D2, e2, k2, n2⟩ := row d p all D1 fun p q => k1 _ (h p q)
    obtain ⟨D3, k3, n3⟩ := choose D2 (has_input D2 (.inl (false, p))) n2 (k2 _ n1)
    refine ⟨g2 + 4, D3, ?_, fun f hf => k3 _ (k2 _ (k1 _ hf)), ?_⟩
    · rw [e2, e1, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · have eq : (fun z : Input P S → Bool => e (lead d (fun q => z (.inl (false, q))) (p :: l))
          (lead d (fun q => z (.inl (true, q))) all) z) =
          fun z => bif z (.inl (false, p)) then e p (lead d (fun q => z (.inl (true, q))) all) z
            else e (lead d (fun q => z (.inl (false, q))) l)
              (lead d (fun q => z (.inl (true, q))) all) z := by
        funext z
        simp only [lead]
        cases z (.inl (false, p)) <;> rfl
      rw [eq]
      exact n3

/-- Every position is shown by some lamps. -/
theorem lead_onto (d : P) (l : List P) (p : P) (h : p ∈ l) : ∃ x, lead d x l = p := by
  open Classical in
  refine ⟨fun q => decide (q = p), ?_⟩
  induction l with
  | nil => exact absurd h (List.not_mem_nil _)
  | cons q l ih =>
    by_cases e : q = p
    · simp [lead, e]
    · have h' : p ∈ l := (List.mem_cons.1 h).resolve_left fun c => e c.symm
      simp only [lead, decide_eq_false e, cond_false]
      exact ih h'


/-! ### The main theorems -/

/-- The machine with the switches in the positions `σ`. The switches never move during play. -/
def Setting (F : List (Rule (S ⊕ K))) (σ : S → Bool) (s : K → Bool) : Prop := Meets F (join σ s)

theorem setting_eq [Listed V] (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) (σ : S → Bool) :
    Setting (rules C out) σ = Fits C out σ := funext fun s => propext (rules_iff C out σ s)

/-- **A small machine for every puzzle with a small move circuit.** The positions of the puzzle are
shown by pictures of `size V` bits. A circuit of `g` NAND gates tells of any two different pictures
whether they show the same position or positions joined by a move. Every move can be undone. Then
there is a machine of `4 size V + 3 g + 4` two-position pieces and `10 size V + 7 g + 3` rules that
name at most three pieces each, and it is this puzzle. -/
theorem small_machine [Listed V] {Z : Puzzle P} (undo : Z.Undoable) {pos : (V → Bool) → P}
    (onto : ∀ p, ∃ x, pos x = p) (C : Gates (Input V Empty) g) (out : Input V Empty ⊕ Fin g)
    (right : Right C out (fun e => e.elim) pos Z) :
    ∃ F : List (Rule (Piece V g)), Short F ∧ F.length = 10 * size V + 7 * g + 3 ∧
      size (Piece V g) = 4 * size V + 3 * g + 4 ∧
      Plays (Meets F) (fun s => pos (shown s)) Z (4 * size V + 6 * g + 6) := by
  let drop : Empty ⊕ Piece V g → Piece V g := fun i =>
    match i with
    | .inl e => e.elim
    | .inr i => i
  refine ⟨(rules C out).map fun c => c.map fun l => (drop l.1, l.2), ?_, ?_, size_piece, ?_⟩
  · intro c hc
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    rw [← e, List.length_map]
    exact rules_short C out d hd
  · rw [List.length_map, rules_count]
  · have same : Meets ((rules C out).map fun c => c.map fun l => (drop l.1, l.2)) =
        Fits C out fun e => e.elim := by
      funext s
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
    rw [same]
    exact machine_plays undo onto right

open Classical in
/-- **One box plays every puzzle.** Fix a finite collection of `N` positions. There is one box with
a switch for every pair of positions, `12 N² + 28 N + 4` further two-position pieces and
`28 N² + 66 N + 3` rules that name at most three pieces each. Choose any puzzle on these positions
whose moves can be undone and set the switches once. From then on the box is this puzzle. -/
theorem one_box (P : Type) [Listed P] (start : P) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule ((P × P) ⊕ K))) (read : (K → Bool) → P),
      Short F ∧ F.length = 28 * (size P * size P) + 66 * size P + 3 ∧
      size K = 12 * (size P * size P) + 28 * size P + 4 ∧
      ∀ Z : Puzzle P, Z.Undoable → ∃ σ : P × P → Bool,
        Plays (Setting F σ) read Z (24 * (size P * size P) + 52 * size P + 6) := by
  have inputs : ∀ p q : P, (Gates.none : Gates (Input P (P × P)) 0).Has fun z => z (.inr (p, q)) :=
    fun p q => has_input _ _
  obtain ⟨g, D, hg, _, out, ho⟩ := table start Listed.all Listed.all _ inputs
  have hg' : g = 4 * (size P * size P) + 8 * size P := by
    have e : g = 0 + 4 * size P + size P * (4 * size P + 4) := hg
    rw [e, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (size P) 4, Nat.mul_assoc]
    omega
  refine ⟨Piece P g, inferInstance, rules D out,
    fun s => lead start (shown s) Listed.all, rules_short D out, ?_, ?_, ?_⟩
  · rw [rules_count, hg']; omega
  · rw [size_piece, hg']; omega
  · intro Z undo
    refine ⟨fun pq => decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2), ?_⟩
    rw [setting_eq]
    have right : Right D out (fun pq : P × P => decide (pq.1 = pq.2 ∨ Z.move pq.1 pq.2))
        (fun x => lead start x Listed.all) Z := by
      intro x y _
      unfold Says
      rw [ho]
      exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
    have plays := machine_plays undo
      (fun p => lead_onto start Listed.all p (Listed.complete p)) right
    have e : 4 * size P + 6 * g + 6 = 24 * (size P * size P) + 52 * size P + 6 := by
      rw [hg']; omega
    rw [e] at plays
    exact plays

open Classical in
/-- **Exactly the puzzles whose moves can be undone are machines.** Take any puzzle with finitely
many positions. If its moves can be undone, a machine of two-position pieces with rules that name
at most three pieces each is this puzzle. If some move cannot be undone, no machine is this puzzle,
whatever its legal states and its reading are. -/
theorem machine_iff_undoable (P : Type) [Listed P] (start : P) (Z : Puzzle P) :
    Z.Undoable ↔ ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P) (d : Nat),
      Short F ∧ Plays (Meets F) read Z d := by
  constructor
  · intro undo
    -- First make the two constants, then the table with constant entries.
    have first : (Gates.none : Gates (Input P Empty) 0).Has fun z => z (.inl (false, start)) :=
      has_input _ _
    obtain ⟨D1, k1, n1⟩ := grow _ first first
    obtain ⟨D2, _, n2⟩ := grow D1 (k1 _ first) n1
    obtain ⟨D3, k3, n3⟩ := grow D2 n2 n2
    have yes : D3.Has fun _ => true := by
      have e : (fun _ : Input P Empty → Bool => true) = fun z : Input P Empty → Bool =>
          !(z (.inl (false, start)) && !(z (.inl (false, start)) && z (.inl (false, start)))) := by
        funext z
        cases z (.inl (false, start)) <;> rfl
      rw [e]
      exact k3 _ n2
    have no : D3.Has fun _ => false := by
      have e : (fun _ : Input P Empty → Bool => false) = fun z : Input P Empty → Bool =>
          !(!(z (.inl (false, start)) && !(z (.inl (false, start)) && z (.inl (false, start)))) &&
            !(z (.inl (false, start)) && !(z (.inl (false, start)) && z (.inl (false, start))))) := by
        funext z
        cases z (.inl (false, start)) <;> rfl
      rw [e]
      exact n3
    have entries : ∀ p q : P, D3.Has fun _ => decide (p = q ∨ Z.move p q) := by
      intro p q
      cases decide (p = q ∨ Z.move p q)
      · exact no
      · exact yes
    obtain ⟨g, D, _, _, out, ho⟩ := table start Listed.all Listed.all D3 entries
    have right : Right D out (fun e : Empty => e.elim) (fun x => lead start x Listed.all) Z := by
      intro x y _
      unfold Says
      rw [ho]
      exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
    obtain ⟨F, short, _, _, plays⟩ := small_machine undo
      (fun p => lead_onto start Listed.all p (Listed.complete p)) D out right
    exact ⟨Piece P g, inferInstance, F, _, _, short, plays⟩
  · intro ⟨K, _, F, read, d, _, plays⟩
    exact undoable_of_plays plays

end UniversalPuzzle

#print axioms UniversalPuzzle.small_machine
#print axioms UniversalPuzzle.one_box
#print axioms UniversalPuzzle.machine_iff_undoable
/-!
Every puzzle whose pieces each have two positions is a machine with small rules.

A puzzle here is a set of pieces that each have two positions, a list of legal
positions, and moves that change one piece at a time and stay legal.

A machine adds hidden pieces. Small local rules decide which positions of all
its pieces are legal. Each rule looks at three pieces at most and says that at
least one of them is in the position it names. Only the original pieces are
read. Hidden moves are free and visible moves are counted.

The same puzzle means two things. The readable positions are exactly the legal
ones. For every number k, and whatever the hidden pieces are doing at the start
and at the end, the machine can be played with exactly k visible moves if and
only if the puzzle has a solution with exactly k moves. So no hidden piece can
block a legal move, dead ends stay dead ends, and shortest solutions keep their
length.

What is proved:

* `compact_machine`. Take any list of m rules on n visible pieces and h hidden
  pieces, three pieces to a rule. Its hidden pieces may jam. There is a machine
  with the same readable positions that plays exactly as the puzzle of those
  positions should. It has 16 n + 4 h + 4 m + 5 hidden pieces and
  20 n + 8 m + 2 rules, still three pieces to a rule.
* `circuit_machine`. If a circuit of g NAND gates recognises the legal
  positions, the machine has 16 n + 16 g + 9 hidden pieces and 20 n + 24 g + 10
  rules.
* `every_puzzle`. Every set of legal positions on n two-position pieces has such
  a machine. Here nothing is said about its size, which can be very large.

How the machine works. It keeps two written copies of a check that the visible
position is legal, and an on switch for each copy. At least one switch is on, and
a copy that is on must be correct. One copy holds the visible position in place
while the other is rewritten, one piece at a time. A single check covers both
ends of a visible move, which is why the move itself is never blocked.

What was known. Gopalan, Kolaitis, Maneva and Papadimitriou, The connectivity
of Boolean satisfiability (https://arxiv.org/abs/cs/0609072), Definition 3.1,
ask the same of their hidden variables as `Faithful` does below: every legal
position is shown, its hidden positions are connected, and neighbours share one.
Their Lemma 3.5 gives rules on three pieces for every set of positions, so
`every_puzzle` is a checked version of their result. The note
research/universal/compact_machine_prior.md compares the sizes.

This file covers the logic only. It does not cover solid parts, friction,
tolerance or how the rules are built from wood or plastic.
-/

namespace CompactMachine

variable {V H K D W I J : Type}

/-! ### Puzzles, machines and what it means to be the same puzzle -/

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

theorem Route.finish {R : (V → Bool) → Prop} {x y k} (r : Route R x k y) : R y := by
  cases r <;> assumption

theorem Play.finish {L : (V → Bool) → (H → Bool) → Prop} {x h k y g}
    (p : Play L x h k y g) : L y g := by
  cases p <;> assumption

theorem Play.trans {L : (V → Bool) → (H → Bool) → Prop} {x h k y g m z f}
    (p : Play L x h k y g) (q : Play L y g m z f) : Play L x h (k + m) z f := by
  induction q with
  | stay _ => exact p
  | hidden _ move ok ih => exact .hidden ih move ok
  | visible _ move ok ih => exact .visible ih move ok

/-- Four facts about the hidden pieces. The machine reads only legal positions, it
reads all of them, hidden moves join any two hidden settings of one position, and
every legal move has a hidden setting that fits before and after it. -/
structure Faithful (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  fit : ∀ x h, L x h → R x
  fill : ∀ x, R x → ∃ h, L x h
  joined : ∀ x h g, L x h → L x g → Play L x h 0 x g
  shared : ∀ x y, R x → R y → OneMove x y → ∃ h, L x h ∧ L y h

/-- The four facts make the machine the same puzzle. -/
theorem Faithful.same {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}
    (good : Faithful R L) : SamePuzzle R L := by
  refine ⟨fun x => ⟨good.fill x, fun ⟨h, a⟩ => good.fit x h a⟩, ?_⟩
  intro k x h y g a b
  constructor
  · intro p
    clear b
    induction p with
    | stay a => exact .stay (good.fit _ _ a)
    | hidden _ _ _ ih => exact ih
    | visible _ m ok ih => exact .move ih m (good.fit _ _ ok)
  · intro r
    induction r generalizing g with
    | stay _ => exact good.joined _ _ _ a b
    | move r m rz ih =>
      obtain ⟨f, fy, fz⟩ := good.shared _ _ r.finish rz m
      exact (Play.visible (ih f fy) m fz).trans (good.joined _ _ _ fz b)

/-! ### Rewriting several hidden pieces, one at a time -/

/-- A list of every piece. Its length is the number of pieces we pay for. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The number of pieces in the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

instance : Listed Empty := ⟨[], fun a => a.elim⟩

instance : Listed Bool := ⟨[false, true], by intro a; cases a <;> simp⟩

instance [Listed H] [Listed K] : Listed (H ⊕ K) :=
  ⟨Listed.all.map .inl ++ Listed.all.map .inr, by
    intro a
    cases a <;> simp [Listed.complete]⟩

instance [Listed D] : Listed (Bool × D) :=
  ⟨(Listed.all.map fun d => (false, d)) ++ Listed.all.map fun d => (true, d), by
    intro ⟨c, d⟩
    cases c <;> simp [Listed.complete]⟩

/-- The numbers below `n`, in order. -/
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

theorem size_pair [Listed D] : size (Bool × D) = 2 * size D := by
  show ((Listed.all.map fun d => (false, d)) ++
    (Listed.all.map fun d => (true, d)) : List (Bool × D)).length = _
  simp [size]
  omega

open Classical in
/-- The pieces in `l` already moved from `h` to `g`. -/
noncomputable def mix (h g : I → Bool) (l : List I) (i : I) : Bool :=
  if i ∈ l then g i else h i

theorem mix_cons {h g : I → Bool} {a i : I} (l : List I) (ia : i ≠ a) :
    mix h g (a :: l) i = mix h g l i := by
  unfold mix
  by_cases il : i ∈ l
  · rw [if_pos il, if_pos (List.mem_cons_of_mem a il)]
  · rw [if_neg il, if_neg]
    intro m
    rcases List.mem_cons.1 m with e | e
    · exact ia e
    · exact il e

/-- If every mixture of two hidden settings is legal, hidden moves join them. -/
theorem cube [Listed H] {L : (V → Bool) → (H → Bool) → Prop} {x : V → Bool} {h g : H → Bool}
    (ok : ∀ f : H → Bool, (∀ i, f i = h i ∨ f i = g i) → L x f) : Play L x h 0 x g := by
  have mixed : ∀ l : List H, ∀ i, mix h g l i = h i ∨ mix h g l i = g i := by
    intro l i
    unfold mix
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have walk : ∀ l : List H, Play L x h 0 x (mix h g l) := by
    intro l
    induction l with
    | nil =>
      have e : mix h g [] = h := by
        funext i
        simp [mix]
      rw [e]
      exact .stay (ok h fun i => Or.inl rfl)
    | cons a l ih =>
      by_cases same : mix h g (a :: l) a = mix h g l a
      · have e : mix h g (a :: l) = mix h g l := by
          funext i
          by_cases ia : i = a
          · rw [ia]; exact same
          · exact mix_cons l ia
        rw [e]
        exact ih
      · refine .hidden ih ⟨a, same, ?_⟩ (ok _ (mixed _))
        intro j ja
        exact mix_cons l ja
  have e : mix h g Listed.all = g := by
    funext i
    simp [mix, Listed.complete i]
  rw [← e]
  exact walk _

/-! ### The machine with two copies -/

/-- The hidden pieces: an on switch for each copy and the pieces of each copy. -/
abbrev Hid (D : Type) := Bool ⊕ (Bool × D)

/-- One switch is on, and every copy that is on is correct. -/
def Machine (Good : (V → Bool) → (D → Bool) → Prop) (x : V → Bool) (h : Hid D → Bool) : Prop :=
  (h (.inl false) = true ∨ h (.inl true) = true) ∧
  ∀ c, h (.inl c) = true → Good x (fun d => h (.inr (c, d)))

/-- Both switches on, with `p` in copy `a` and `q` in the other copy. -/
def pack (a : Bool) (p q : D → Bool) : Hid D → Bool
  | .inl _ => true
  | .inr (c, d) => if c = a then p d else q d

theorem machine_of_on {Good : (V → Bool) → (D → Bool) → Prop} {x : V → Bool} {h : Hid D → Bool}
    (c : Bool) (on : h (.inl c) = true)
    (good : ∀ b, h (.inl b) = true → Good x (fun d => h (.inr (b, d)))) : Machine Good x h := by
  refine ⟨?_, good⟩
  cases c
  · exact Or.inl on
  · exact Or.inr on

/-- While copy `c` is on and unchanged, everything about the other copy can change. -/
theorem hold [Listed D] {Good : (V → Bool) → (D → Bool) → Prop} {x : V → Bool}
    {h g : Hid D → Bool} (c : Bool) (lh : Machine Good x h) (lg : Machine Good x g)
    (hc : h (.inl c) = true) (gc : g (.inl c) = true)
    (same : ∀ d, h (.inr (c, d)) = g (.inr (c, d))) :
    Play (Machine Good) x h 0 x g := by
  -- `off k` is the state `k` with the other copy switched off.
  let off : (Hid D → Bool) → Hid D → Bool := fun k i =>
    match i with
    | .inl b => if b = c then true else false
    | .inr p => k (.inr p)
  have other : ∀ b : Bool, b ≠ c → ∀ k : Hid D → Bool, off k (.inl b) = false := by
    intro b bc k
    simp [off, bc]
  have goodc : Good x (fun d => h (.inr (c, d))) := lh.2 c hc
  have samef : (fun d => h (.inr (c, d))) = fun d => g (.inr (c, d)) := funext same
  -- First switch the other copy off.
  have one : Play (Machine Good) x h 0 x (off h) := by
    apply cube
    intro f hf
    have fc : f (.inl c) = true := by
      rcases hf (.inl c) with e | e
      · rw [e, hc]
      · rw [e]; simp [off]
    refine machine_of_on c fc ?_
    intro b fb
    have data : (fun d => f (.inr (b, d))) = fun d => h (.inr (b, d)) := by
      funext d
      rcases hf (.inr (b, d)) with e | e
      · exact e
      · exact e
    rw [data]
    by_cases bc : b = c
    · rw [bc]; exact goodc
    · rcases hf (.inl b) with e | e
      · exact lh.2 b (by rw [← e]; exact fb)
      · rw [e, other b bc h] at fb
        exact absurd fb (by simp)
  -- Then rewrite its pieces freely.
  have two : Play (Machine Good) x (off h) 0 x (off g) := by
    apply cube
    intro f hf
    have fc : f (.inl c) = true := by
      rcases hf (.inl c) with e | e <;> (rw [e]; simp [off])
    refine machine_of_on c fc ?_
    intro b fb
    by_cases bc : b = c
    · have data : (fun d => f (.inr (b, d))) = fun d => h (.inr (c, d)) := by
        funext d
        rw [bc]
        rcases hf (.inr (c, d)) with e | e
        · exact e
        · exact e.trans (same d).symm
      rw [data]; exact goodc
    · rcases hf (.inl b) with e | e
      · rw [e, other b bc h] at fb
        exact absurd fb (by simp)
      · rw [e, other b bc g] at fb
        exact absurd fb (by simp)
  -- Then set its switch.
  have three : Play (Machine Good) x (off g) 0 x g := by
    apply cube
    intro f hf
    have fc : f (.inl c) = true := by
      rcases hf (.inl c) with e | e
      · rw [e]; simp [off]
      · rw [e, gc]
    refine machine_of_on c fc ?_
    intro b fb
    have data : (fun d => f (.inr (b, d))) = fun d => g (.inr (b, d)) := by
      funext d
      rcases hf (.inr (b, d)) with e | e
      · exact e
      · exact e
    rw [data]
    by_cases bc : b = c
    · rw [bc, ← samef]; exact goodc
    · rcases hf (.inl b) with e | e
      · rw [e, other b bc g] at fb
        exact absurd fb (by simp)
      · exact lg.2 b (by rw [← e]; exact fb)
  exact (one.trans two).trans three

theorem pack_legal {Good : (V → Bool) → (D → Bool) → Prop} {x : V → Bool} {p q : D → Bool}
    (a : Bool) (gp : Good x p) (gq : Good x q) : Machine Good x (pack a p q) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro c _
  by_cases ca : c = a
  · have e : (fun d => pack a p q (.inr (c, d))) = p := by
      funext d
      simp [pack, ca]
    rw [e]; exact gp
  · have e : (fun d => pack a p q (.inr (c, d))) = q := by
      funext d
      simp [pack, ca]
    rw [e]; exact gq

/-- Every two hidden settings of one visible position are joined by hidden moves. -/
theorem joined [Listed D] {Good : (V → Bool) → (D → Bool) → Prop} {x : V → Bool}
    {h g : Hid D → Bool} (lh : Machine Good x h) (lg : Machine Good x g) :
    Play (Machine Good) x h 0 x g := by
  obtain ⟨a, ha⟩ : ∃ a, h (.inl a) = true := by
    rcases lh.1 with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  obtain ⟨b, gb⟩ : ∃ b, g (.inl b) = true := by
    rcases lg.1 with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  have gp := lh.2 a ha
  have gq := lg.2 b gb
  by_cases ab : a = b
  · subst ab
    -- Copy the old proof across, rewrite the first copy, then finish.
    have first : Play (Machine Good) x h 0 x
        (pack a (fun d => h (.inr (a, d))) (fun d => h (.inr (a, d)))) :=
      hold a lh (pack_legal a gp gp) ha rfl (fun d => by simp [pack])
    have second : Play (Machine Good) x
        (pack a (fun d => h (.inr (a, d))) (fun d => h (.inr (a, d)))) 0 x
        (pack a (fun d => g (.inr (a, d))) (fun d => h (.inr (a, d)))) :=
      hold (!a) (pack_legal a gp gp) (pack_legal a gq gp) rfl rfl
        (fun d => by cases a <;> simp [pack])
    have third : Play (Machine Good) x
        (pack a (fun d => g (.inr (a, d))) (fun d => h (.inr (a, d)))) 0 x g :=
      hold a (pack_legal a gq gp) lg rfl gb (fun d => by simp [pack])
    exact (first.trans second).trans third
  · have ba : b ≠ a := fun e => ab e.symm
    have first : Play (Machine Good) x h 0 x
        (pack a (fun d => h (.inr (a, d))) (fun d => g (.inr (b, d)))) :=
      hold a lh (pack_legal a gp gq) ha rfl (fun d => by simp [pack])
    have second : Play (Machine Good) x
        (pack a (fun d => h (.inr (a, d))) (fun d => g (.inr (b, d)))) 0 x g :=
      hold b (pack_legal a gp gq) lg rfl gb (fun d => by simp [pack, ba])
    exact first.trans second

/-- **Two copies are enough.** Three conditions on the written check give the four facts. -/
theorem two_copies [Listed D] {R : (V → Bool) → Prop} {Good : (V → Bool) → (D → Bool) → Prop}
    (accept : ∀ x d, Good x d → R x)
    (still : ∀ x, R x → ∃ d, Good x d)
    (edge : ∀ x y, R x → R y → OneMove x y → ∃ d, Good x d ∧ Good y d) :
    Faithful R (Machine Good) where
  fit x h lh := by
    rcases lh.1 with e | e
    · exact accept x _ (lh.2 _ e)
    · exact accept x _ (lh.2 _ e)
  fill x rx := by
    obtain ⟨d, gd⟩ := still x rx
    exact ⟨pack false d d, pack_legal false gd gd⟩
  joined x h g lh lg := joined lh lg
  shared x y rx ry m := by
    obtain ⟨d, gx, gy⟩ := edge x y rx ry m
    exact ⟨pack false d d, pack_legal false gx gx, pack_legal false gy gy⟩

/-! ### Short rules -/

/-- A rule lists allowed choices: some named piece is in the named position. -/
abbrev Rule (I : Type) := List (I × Bool)

/-- At least one choice of the rule is met. -/
def Holds (c : Rule I) (s : I → Bool) : Prop := ∃ l, l ∈ c ∧ s l.1 = l.2

/-- Every rule is met. -/
def Meets (F : List (Rule I)) (s : I → Bool) : Prop := ∀ c, c ∈ F → Holds c s

/-- The rule does not name one piece in both positions. Such a rule would say nothing. -/
def Sharp (c : Rule I) : Prop := ∀ i, (i, true) ∈ c → (i, false) ∈ c → False

/-- No rule names one piece in both positions. -/
def Clean (F : List (Rule I)) : Prop := ∀ c, c ∈ F → Sharp c

/-- The same rule about other pieces. -/
def rename (f : I → J) (c : Rule I) : Rule J := c.map fun l => (f l.1, l.2)

/-- Visible and hidden pieces side by side. -/
def join (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The machine given by a list of rules. -/
def Written (F : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) : Prop :=
  Meets F (join x h)

/-- The positions that can be read from a list of rules. -/
def Readable (F : List (Rule (V ⊕ H))) (x : V → Bool) : Prop := ∃ h, Written F x h

theorem holds_cons {l : I × Bool} {c : Rule I} {s : I → Bool} :
    Holds (l :: c) s ↔ s l.1 = l.2 ∨ Holds c s := by
  constructor
  · intro ⟨m, hm, e⟩
    rcases List.mem_cons.1 hm with r | r
    · exact Or.inl (r ▸ e)
    · exact Or.inr ⟨m, r, e⟩
  · intro h
    rcases h with e | ⟨m, hm, e⟩
    · exact ⟨l, List.mem_cons_self _ _, e⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm, e⟩

theorem holds_nil {s : I → Bool} : ¬ Holds ([] : Rule I) s := by
  intro ⟨m, hm, _⟩
  exact absurd hm (List.not_mem_nil _)

theorem holds_rename {f : I → J} {c : Rule I} {s : J → Bool} :
    Holds (rename f c) s ↔ Holds c fun i => s (f i) := by
  constructor
  · intro ⟨m, hm, e⟩
    obtain ⟨l, hl, r⟩ := List.mem_map.1 hm
    exact ⟨l, hl, by rw [← r] at e; exact e⟩
  · intro ⟨l, hl, e⟩
    exact ⟨(f l.1, l.2), List.mem_map.2 ⟨l, hl, rfl⟩, e⟩

theorem meets_append {F G : List (Rule I)} {s : I → Bool} :
    Meets (F ++ G) s ↔ Meets F s ∧ Meets G s := by
  constructor
  · intro all
    exact ⟨fun c hc => all c (List.mem_append.2 (Or.inl hc)),
      fun c hc => all c (List.mem_append.2 (Or.inr hc))⟩
  · intro ⟨a, b⟩ c hc
    rcases List.mem_append.1 hc with h | h
    · exact a c h
    · exact b c h

theorem meets_map {f : J → Rule I} {l : List J} {s : I → Bool} :
    Meets (l.map f) s ↔ ∀ a, a ∈ l → Holds (f a) s := by
  constructor
  · intro all a ha
    exact all _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  · intro all c hc
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hc
    exact e ▸ all a ha

theorem meets_rename {f : I → J} {F : List (Rule I)} {s : J → Bool} :
    Meets (F.map (rename f)) s ↔ Meets F fun i => s (f i) := by
  rw [meets_map]
  exact ⟨fun all c hc => holds_rename.1 (all c hc), fun all c hc => holds_rename.2 (all c hc)⟩

/-- Renaming pieces one to one and adding one choice about a new piece keeps a rule sharp. -/
theorem sharp_cons {f : I → J} {a : J} {b : Bool} {c : Rule I} (new : ∀ i, f i ≠ a)
    (one : ∀ i j, f i = f j → i = j) (sharp : Sharp c) : Sharp ((a, b) :: rename f c) := by
  have inside : ∀ i t, (i, t) ∈ rename f c → ∃ j, (j, t) ∈ c ∧ f j = i := by
    intro i t h
    obtain ⟨l, hl, e⟩ := List.mem_map.1 h
    have e1 : f l.1 = i := congrArg Prod.fst e
    have e2 : l.2 = t := congrArg Prod.snd e
    exact ⟨l.1, by rw [← e2]; exact hl, e1⟩
  intro i yes no
  rcases List.mem_cons.1 yes with p | p <;> rcases List.mem_cons.1 no with q | q
  · have e1 : true = b := congrArg Prod.snd p
    have e2 : false = b := congrArg Prod.snd q
    exact absurd (e1.trans e2.symm) (by simp)
  · obtain ⟨j, _, e⟩ := inside _ _ q
    have e1 : i = a := congrArg Prod.fst p
    exact new j (e.trans e1)
  · obtain ⟨j, _, e⟩ := inside _ _ p
    have e1 : i = a := congrArg Prod.fst q
    exact new j (e.trans e1)
  · obtain ⟨j, hj, e⟩ := inside _ _ p
    obtain ⟨k, hk, e'⟩ := inside _ _ q
    have jk := one j k (e.trans e'.symm)
    exact sharp j hj (jk ▸ hk)

theorem sharp_rename {f : I → J} {c : Rule I} (one : ∀ i j, f i = f j → i = j)
    (sharp : Sharp c) : Sharp (rename f c) := by
  have inside : ∀ i t, (i, t) ∈ rename f c → ∃ j, (j, t) ∈ c ∧ f j = i := by
    intro i t h
    obtain ⟨l, hl, e⟩ := List.mem_map.1 h
    have e1 : f l.1 = i := congrArg Prod.fst e
    have e2 : l.2 = t := congrArg Prod.snd e
    exact ⟨l.1, by rw [← e2]; exact hl, e1⟩
  intro i yes no
  obtain ⟨j, hj, e⟩ := inside _ _ yes
  obtain ⟨k, hk, e'⟩ := inside _ _ no
  exact sharp j hj (one j k (e.trans e'.symm) ▸ hk)

/-! ### The two copies written as rules -/

/-- Name the pieces of copy `b`. -/
def place (b : Bool) : V ⊕ D → V ⊕ Hid D
  | .inl v => .inl v
  | .inr d => .inr (.inr (b, d))

/-- The rule `c` for copy `b`, which applies only while that copy is on. -/
def guarded (b : Bool) (c : Rule (V ⊕ D)) : Rule (V ⊕ Hid D) :=
  (.inr (.inl b), false) :: rename (place b) c

/-- All rules of the machine with two copies. -/
def rules (F : List (Rule (V ⊕ D))) : List (Rule (V ⊕ Hid D)) :=
  [(.inr (.inl false), true), (.inr (.inl true), true)] ::
    (F.map (guarded false) ++ F.map (guarded true))

theorem rules_count (F : List (Rule (V ⊕ D))) : (rules F).length = 2 * F.length + 1 := by
  simp [rules]
  omega

theorem rules_mem {F : List (Rule (V ⊕ D))} {c : Rule (V ⊕ Hid D)} (hc : c ∈ rules F) :
    c = [(.inr (.inl false), true), (.inr (.inl true), true)] ∨
      ∃ b a, a ∈ F ∧ c = guarded b a := by
  rcases List.mem_cons.1 hc with e | hc
  · exact Or.inl e
  · rcases List.mem_append.1 hc with h | h
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      exact Or.inr ⟨false, a, ha, e.symm⟩
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      exact Or.inr ⟨true, a, ha, e.symm⟩

theorem rules_width {F : List (Rule (V ⊕ D))} {w : Nat} (wide : 1 ≤ w)
    (small : ∀ c, c ∈ F → c.length ≤ w) : ∀ c, c ∈ rules F → c.length ≤ w + 1 := by
  intro c hc
  rcases rules_mem hc with e | ⟨b, a, ha, e⟩
  · rw [e]; simpa using wide
  · rw [e]; simpa [guarded, rename] using small a ha

theorem place_one (b : Bool) (i j : V ⊕ D) (e : place b i = place b j) : i = j := by
  cases i <;> cases j <;> simp [place] at e ⊢ <;> exact e

theorem rules_clean {F : List (Rule (V ⊕ D))} (clean : Clean F) : Clean (rules F) := by
  intro c hc
  rcases rules_mem hc with e | ⟨b, a, ha, e⟩
  · intro i _ no
    rw [e] at no
    simp at no
  · rw [e]
    refine sharp_cons ?_ (place_one b) (clean a ha)
    intro i
    cases i <;> simp [place]

theorem guarded_iff (b : Bool) (F : List (Rule (V ⊕ D))) (x : V → Bool) (h : Hid D → Bool) :
    Meets (F.map (guarded b)) (join x h) ↔
      (h (.inl b) = true → Written F x fun d => h (.inr (b, d))) := by
  have read : (fun i => join x h (place b i)) = join x fun d => h (.inr (b, d)) := by
    funext i
    cases i <;> rfl
  rw [meets_map]
  constructor
  · intro all on c hc
    rcases holds_cons.1 (all c hc) with e | e
    · have e' : h (.inl b) = false := e
      rw [on] at e'
      exact absurd e' (by simp)
    · have e' := holds_rename.1 e
      rw [read] at e'
      exact e'
  · intro all c hc
    apply holds_cons.2
    cases on : h (.inl b) with
    | false => exact Or.inl on
    | true =>
      refine Or.inr (holds_rename.2 ?_)
      rw [read]
      exact all on c hc

/-- The written rules say exactly what the machine with two copies needs. -/
theorem rules_iff (F : List (Rule (V ⊕ D))) (x : V → Bool) (h : Hid D → Bool) :
    Written (rules F) x h ↔ Machine (Written F) x h := by
  have split : Written (rules F) x h ↔
      Holds [(.inr (.inl false), true), (.inr (.inl true), true)] (join x h) ∧
      Meets (F.map (guarded false) ++ F.map (guarded true)) (join x h) := by
    constructor
    · intro all
      exact ⟨all _ (List.mem_cons_self _ _), fun c hc => all c (List.mem_cons_of_mem _ hc)⟩
    · intro ⟨a, b⟩ c hc
      rcases List.mem_cons.1 hc with e | hc
      · exact e ▸ a
      · exact b c hc
  rw [split, meets_append, guarded_iff, guarded_iff, holds_cons, holds_cons]
  constructor
  · intro ⟨on, f, t⟩
    refine ⟨?_, ?_⟩
    · rcases on with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e holds_nil
    · intro c
      cases c
      · exact f
      · exact t
  · intro ⟨on, all⟩
    refine ⟨?_, all false, all true⟩
    rcases on with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)

theorem written_rules (F : List (Rule (V ⊕ D))) : Written (rules F) = Machine (Written F) := by
  funext x h
  exact propext (rules_iff F x h)

/-! ### Making rules shorter -/

/-- One new hidden piece for each rule. -/
abbrev Link (F : List (Rule I)) := {c : Rule I // c ∈ F}

instance (F : List (Rule I)) : Listed (Link F) := ⟨F.attach, List.mem_attach F⟩

theorem size_link (F : List (Rule I)) : size (Link F) = F.length := by
  show F.attach.length = _
  simp

/-- The pieces that were there before. -/
def old : V ⊕ H → V ⊕ (H ⊕ K)
  | .inl v => .inl v
  | .inr h => .inr (.inl h)

theorem old_one (i j : V ⊕ H) (e : (old i : V ⊕ (H ⊕ K)) = old j) : i = j := by
  cases i <;> cases j <;> simp [old] at e ⊢ <;> exact e

/-- The first two choices, or the new piece is up. -/
def front (F : List (Rule (V ⊕ H))) (c : Link F) : Rule (V ⊕ (H ⊕ Link F)) :=
  (.inr (.inr c), true) :: rename old (c.1.take 2)

/-- The other choices, or the new piece is down. -/
def back (F : List (Rule (V ⊕ H))) (c : Link F) : Rule (V ⊕ (H ⊕ Link F)) :=
  (.inr (.inr c), false) :: rename old (c.1.drop 2)

/-- Cut every rule into two rules. -/
def split (F : List (Rule (V ⊕ H))) : List (Rule (V ⊕ (H ⊕ Link F))) :=
  F.attach.map (front F) ++ F.attach.map (back F)

theorem split_count (F : List (Rule (V ⊕ H))) : (split F).length = 2 * F.length := by
  simp [split]
  omega

theorem split_mem {F : List (Rule (V ⊕ H))} {c : Rule (V ⊕ (H ⊕ Link F))} (hc : c ∈ split F) :
    ∃ a : Link F, c = front F a ∨ c = back F a := by
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨a, _, e⟩ := List.mem_map.1 h
    exact ⟨a, Or.inl e.symm⟩
  · obtain ⟨a, _, e⟩ := List.mem_map.1 h
    exact ⟨a, Or.inr e.symm⟩

theorem split_width {F : List (Rule (V ⊕ H))} {w : Nat}
    (small : ∀ c, c ∈ F → c.length ≤ w + 4) : ∀ c, c ∈ split F → c.length ≤ w + 3 := by
  intro c hc
  obtain ⟨a, e | e⟩ := split_mem hc
  · rw [e]
    simp only [front, rename, List.length_cons, List.length_map, List.length_take]
    omega
  · rw [e]
    simp only [back, rename, List.length_cons, List.length_map, List.length_drop]
    have := small a.1 a.2
    omega

theorem split_clean {F : List (Rule (V ⊕ H))} (clean : Clean F) : Clean (split F) := by
  have new : ∀ (a : Link F) (i : V ⊕ H), (old i : V ⊕ (H ⊕ Link F)) ≠ .inr (.inr a) := by
    intro a i
    cases i <;> simp [old]
  intro c hc
  obtain ⟨a, e | e⟩ := split_mem hc
  · rw [e]
    exact sharp_cons (new a) old_one fun i yes no =>
      clean a.1 a.2 i (List.mem_of_mem_take yes) (List.mem_of_mem_take no)
  · rw [e]
    exact sharp_cons (new a) old_one fun i yes no =>
      clean a.1 a.2 i (List.mem_of_mem_drop yes) (List.mem_of_mem_drop no)

/-- What the cut rules say about the old pieces `s` and the new pieces `u`. -/
def Tied (F : List (Rule I)) (s : I → Bool) (u : Link F → Bool) : Prop :=
  ∀ c : Link F, (u c = true ∨ Holds (c.1.take 2) s) ∧ (u c = false ∨ Holds (c.1.drop 2) s)

theorem split_iff (F : List (Rule (V ⊕ H))) (x : V → Bool) (f : H ⊕ Link F → Bool) :
    Written (split F) x f ↔ Tied F (join x fun i => f (.inl i)) fun c => f (.inr c) := by
  have read : (fun i => join x f (old i)) = join x fun i => f (.inl i) := by
    funext i
    cases i <;> rfl
  unfold Written split
  rw [meets_append, meets_map, meets_map]
  constructor
  · intro ⟨a, b⟩ c
    have p := holds_cons.1 (a c (List.mem_attach F c))
    have q := holds_cons.1 (b c (List.mem_attach F c))
    rw [holds_rename, read] at p q
    exact ⟨p, q⟩
  · intro all
    refine ⟨fun c _ => holds_cons.2 ?_, fun c _ => holds_cons.2 ?_⟩
    · rw [holds_rename, read]; exact (all c).1
    · rw [holds_rename, read]; exact (all c).2

theorem cut (c : Rule I) (s : I → Bool) : Holds c s ↔ Holds (c.take 2) s ∨ Holds (c.drop 2) s := by
  constructor
  · intro ⟨l, hl, e⟩
    rw [← List.take_append_drop 2 c] at hl
    rcases List.mem_append.1 hl with h | h
    · exact Or.inl ⟨l, h, e⟩
    · exact Or.inr ⟨l, h, e⟩
  · intro h
    rcases h with ⟨l, hl, e⟩ | ⟨l, hl, e⟩
    · exact ⟨l, List.mem_of_mem_take hl, e⟩
    · exact ⟨l, List.mem_of_mem_drop hl, e⟩

theorem tied_meets {F : List (Rule I)} {s : I → Bool} {u : Link F → Bool} (t : Tied F s u) :
    Meets F s := by
  intro c hc
  apply (cut c s).2
  rcases (t ⟨c, hc⟩).1 with e | e
  · rcases (t ⟨c, hc⟩).2 with e' | e'
    · rw [e] at e'
      exact absurd e' (by simp)
    · exact Or.inr e'
  · exact Or.inl e

/-- Two states that differ in at most one piece. -/
def Near (s t : I → Bool) : Prop := ∀ i j, s i ≠ t i → s j ≠ t j → i = j

theorem Near.symm {s t : I → Bool} (n : Near s t) : Near t s :=
  fun i j a b => n i j (fun e => a e.symm) (fun e => b e.symm)

theorem near_self (s : I → Bool) : Near s s := fun _ _ a _ => absurd rfl a

theorem near_of_move {s t : I → Bool} (m : OneMove s t) : Near s t := by
  obtain ⟨i, _, rest⟩ := m
  have only : ∀ j, s j ≠ t j → j = i := by
    intro j d
    by_cases ji : j = i
    · exact ji
    · exact absurd (rest j ji).symm d
  intro j k a b
  exact (only j a).trans (only k b).symm

/-- One flip cannot pass a sharp rule from one part of it to another. -/
theorem other_half {c : Rule I} {s t : I → Bool} (sharp : Sharp c) (near : Near s t)
    (hs : Holds c s) (ht : Holds c t) (no : ¬ Holds (c.take 2) s) :
    Holds (c.drop 2) s ∧ Holds (c.drop 2) t := by
  obtain ⟨l, hl, e⟩ : Holds (c.drop 2) s := ((cut c s).1 hs).resolve_left no
  refine ⟨⟨l, hl, e⟩, ?_⟩
  by_cases e' : t l.1 = l.2
  · exact ⟨l, hl, e'⟩
  · rcases (cut c t).1 ht with ⟨m, hm, f⟩ | h
    · have f' : s m.1 ≠ m.2 := fun r => no ⟨m, hm, r⟩
      have same : m.1 = l.1 := near m.1 l.1 (fun r => f' (r.trans f)) (fun r => e' (r.symm.trans e))
      have ml : m.2 ≠ l.2 := by
        intro r
        apply f'
        rw [same, r]
        exact e
      have hl' := List.mem_of_mem_drop hl
      have hm' := List.mem_of_mem_take hm
      obtain ⟨i, b⟩ := l
      obtain ⟨j, d⟩ := m
      simp only at same ml
      subst same
      cases b <;> cases d
      · exact absurd rfl ml
      · exact (sharp j hm' hl').elim
      · exact (sharp j hl' hm').elim
      · exact absurd rfl ml
    · exact h

open Classical in
/-- One setting of the new pieces fits both ends of a move. -/
theorem carry {F : List (Rule I)} (clean : Clean F) {s t : I → Bool} (near : Near s t)
    (hs : Meets F s) (ht : Meets F t) : ∃ u, Tied F s u ∧ Tied F t u := by
  let u : Link F → Bool := fun c => decide (¬ (Holds (c.1.take 2) s ∧ Holds (c.1.take 2) t))
  have main : ∀ c : Link F,
      ((u c = true ∨ Holds (c.1.take 2) s) ∧ (u c = false ∨ Holds (c.1.drop 2) s)) ∧
      ((u c = true ∨ Holds (c.1.take 2) t) ∧ (u c = false ∨ Holds (c.1.drop 2) t)) := by
    intro c
    by_cases both : Holds (c.1.take 2) s ∧ Holds (c.1.take 2) t
    · have uc : u c = false := decide_eq_false (fun n => n both)
      exact ⟨⟨Or.inr both.1, Or.inl uc⟩, ⟨Or.inr both.2, Or.inl uc⟩⟩
    · have uc : u c = true := decide_eq_true both
      have rest : Holds (c.1.drop 2) s ∧ Holds (c.1.drop 2) t := by
        by_cases a : Holds (c.1.take 2) s
        · have b : ¬ Holds (c.1.take 2) t := fun b => both ⟨a, b⟩
          have r := other_half (clean c.1 c.2) near.symm (ht c.1 c.2) (hs c.1 c.2) b
          exact ⟨r.2, r.1⟩
        · exact other_half (clean c.1 c.2) near (hs c.1 c.2) (ht c.1 c.2) a
      exact ⟨⟨Or.inl uc, Or.inr rest.1⟩, ⟨Or.inl uc, Or.inr rest.2⟩⟩
  exact ⟨u, fun c => (main c).1, fun c => (main c).2⟩

/-- Old hidden pieces and new hidden pieces side by side. -/
def both (h : H → Bool) (u : K → Bool) : H ⊕ K → Bool
  | .inl i => h i
  | .inr c => u c

theorem both_eta (f : H ⊕ K → Bool) : both (fun i => f (.inl i)) (fun c => f (.inr c)) = f := by
  funext i
  cases i <;> rfl

theorem split_both (F : List (Rule (V ⊕ H))) (x : V → Bool) (h : H → Bool) (u : Link F → Bool) :
    Written (split F) x (both h u) ↔ Tied F (join x h) u :=
  split_iff F x (both h u)

/-- The new pieces can be set again at any time. -/
theorem slide [Listed H] {F : List (Rule (V ⊕ H))} {x : V → Bool} {h : H → Bool}
    {u v : Link F → Bool} (a : Tied F (join x h) u) (b : Tied F (join x h) v) :
    Play (Written (split F)) x (both h u) 0 x (both h v) := by
  apply cube
  intro f hf
  have e : (fun i => f (.inl i)) = h := by
    funext i
    rcases hf (.inl i) with r | r <;> exact r
  rw [split_iff, e]
  intro c
  rcases hf (.inr c) with r | r
  · show (f (.inr c) = true ∨ _) ∧ (f (.inr c) = false ∨ _)
    rw [r]; exact a c
  · show (f (.inr c) = true ∨ _) ∧ (f (.inr c) = false ∨ _)
    rw [r]; exact b c

theorem join_hidden {x : V → Bool} {g g' : H → Bool} (m : OneMove g g') :
    OneMove (join x g) (join x g') := by
  obtain ⟨i, d, rest⟩ := m
  refine ⟨.inr i, d, ?_⟩
  intro j ji
  cases j with
  | inl v => rfl
  | inr j => exact rest j fun e => ji (e ▸ rfl)

theorem join_visible {x y : V → Bool} {h : H → Bool} (m : OneMove x y) :
    OneMove (join x h) (join y h) := by
  obtain ⟨i, d, rest⟩ := m
  refine ⟨.inl i, d, ?_⟩
  intro j ji
  cases j with
  | inl v => exact rest v fun e => ji (e ▸ rfl)
  | inr j => rfl

theorem both_hidden {g g' : H → Bool} {u : K → Bool} (m : OneMove g g') :
    OneMove (both g u) (both g' u) := by
  obtain ⟨i, d, rest⟩ := m
  refine ⟨.inl i, d, ?_⟩
  intro j ji
  cases j with
  | inl v => exact rest v fun e => ji (e ▸ rfl)
  | inr j => rfl

/-- A play with the old rules is a play with the cut rules. -/
theorem lift [Listed H] {F : List (Rule (V ⊕ H))} (clean : Clean F) {x h k y g}
    (p : Play (Written F) x h k y g) (u : Link F → Bool) (a : Tied F (join x h) u) :
    ∃ v, Tied F (join y g) v ∧ Play (Written (split F)) x (both h u) k y (both g v) := by
  induction p with
  | stay _ => exact ⟨u, a, .stay ((split_both F x h u).2 a)⟩
  | hidden p m ok ih =>
    obtain ⟨v, tv, q⟩ := ih
    obtain ⟨w, w1, w2⟩ := carry clean (near_of_move (join_hidden m)) p.finish ok
    exact ⟨w, w2, .hidden (q.trans (slide tv w1)) (both_hidden m) ((split_both F _ _ _).2 w2)⟩
  | visible p m ok ih =>
    obtain ⟨v, tv, q⟩ := ih
    obtain ⟨w, w1, w2⟩ := carry clean (near_of_move (join_visible m)) p.finish ok
    exact ⟨w, w2, .visible (q.trans (slide tv w1)) m ((split_both F _ _ _).2 w2)⟩

/-- Cutting rules keeps all four facts about the hidden pieces. -/
theorem split_faithful [Listed H] {R : (V → Bool) → Prop} {F : List (Rule (V ⊕ H))}
    (clean : Clean F) (base : Faithful R (Written F)) : Faithful R (Written (split F)) where
  fit x f ok := base.fit x _ (tied_meets ((split_iff F x f).1 ok))
  fill x rx := by
    obtain ⟨h, ok⟩ := base.fill x rx
    obtain ⟨u, tu, _⟩ := carry clean (near_self _) ok ok
    exact ⟨both h u, (split_both F x h u).2 tu⟩
  joined x f g a b := by
    have ta := (split_iff F x f).1 a
    have tb := (split_iff F x g).1 b
    obtain ⟨v, tv, q⟩ := lift clean (base.joined x _ _ (tied_meets ta) (tied_meets tb)) _ ta
    have r := q.trans (slide tv tb)
    rw [both_eta, both_eta] at r
    exact r
  shared x y rx ry m := by
    obtain ⟨h, a, b⟩ := base.shared x y rx ry m
    obtain ⟨u, ta, tb⟩ := carry clean (near_of_move (join_visible m)) a b
    exact ⟨both h u, (split_both F x h u).2 ta, (split_both F y h u).2 tb⟩

/-! ### A check that also covers both ends of a move -/

/-- The pieces of the checker: a low guess and a high guess for the visible position, a
counter that is up once the guesses have differed, and private work for each guess. -/
abbrev Part (n : Nat) (W : Type) := (Bool × Fin n) ⊕ (Fin (n + 1) ⊕ (Bool × W))

variable {n : Nat} {W : Type}

def look (i : Fin n) : Fin n ⊕ Part n W := .inl i

/-- The low guess is `guess false` and the high guess is `guess true`. -/
def guess (b : Bool) (i : Fin n) : Fin n ⊕ Part n W := .inr (.inl (b, i))

def seen (j : Fin (n + 1)) : Fin n ⊕ Part n W := .inr (.inr (.inl j))

/-- Read a guess in place of the visible position. -/
def aim (b : Bool) : Fin n ⊕ W → Fin n ⊕ Part n W
  | .inl i => guess b i
  | .inr w => .inr (.inr (.inr (b, w)))

/-- Five rules for each visible piece. The position lies between the two guesses,
and the guesses differ in one piece at most. -/
def between (i : Fin n) : List (Rule (Fin n ⊕ Part n W)) :=
  [[(guess false i, false), (look i, true)],
   [(look i, false), (guess true i, true)],
   [(seen i.castSucc, false), (seen i.succ, true)],
   [(guess false i, true), (guess true i, false), (seen i.succ, true)],
   [(seen i.castSucc, false), (guess false i, true), (guess true i, false)]]

/-- The whole check: the guesses are close together and both of them pass the rules `F`. -/
def checker (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Part n W)) :=
  (fins n).bind between ++ (F.map (rename (aim false)) ++ F.map (rename (aim true)))

theorem between_mem {c : Rule (Fin n ⊕ Part n W)} {l : List (Fin n)}
    (hc : c ∈ l.bind between) : ∃ i, c ∈ between (W := W) i := by
  obtain ⟨i, _, h⟩ := List.mem_bind.1 hc
  exact ⟨i, h⟩

theorem between_count (l : List (Fin n)) :
    (l.bind (between (W := W))).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.bind_cons, List.length_append, ih, List.length_cons]
    simp [between]
    omega

theorem checker_count (F : List (Rule (Fin n ⊕ W))) :
    (checker F).length = 5 * n + 2 * F.length := by
  simp only [checker, List.length_append, between_count, fins_length, List.length_map]
  omega

theorem checker_width {F : List (Rule (Fin n ⊕ W))} (small : ∀ c, c ∈ F → c.length ≤ 3) :
    ∀ c, c ∈ checker F → c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨i, hi⟩ := between_mem h
    simp only [between, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with e | e | e | e | e <;> rw [e] <;> simp
  · rcases List.mem_append.1 h with h | h <;>
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      rw [← e]
      simpa [rename] using small a ha

theorem aim_one (b : Bool) (i j : Fin n ⊕ W) (e : aim b i = aim b j) : i = j := by
  cases i <;> cases j <;> simp [aim, guess] at e ⊢ <;> exact e

theorem castSucc_ne (i : Fin n) : i.succ ≠ i.castSucc := by
  intro e
  have := congrArg Fin.val e
  simp at this

theorem checker_clean {F : List (Rule (Fin n ⊕ W))} (clean : Clean F) : Clean (checker F) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨i, hi⟩ := between_mem h
    have ne := castSucc_ne i
    simp only [between, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with e | e | e | e | e <;> rw [e] <;> intro j yes no <;>
      simp [look, guess, seen] at yes no
    · rw [yes] at no; simp at no
    · rw [yes] at no; simp at no
    · rw [yes] at no; simp at no; exact ne no
    · rcases yes with y | y <;> rw [y] at no <;> simp at no
    · rcases no with y | y <;> rw [y] at yes <;> simp at yes
  · rcases List.mem_append.1 h with h | h <;>
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      rw [← e]
      exact sharp_rename (aim_one _) (clean a ha)

/-- What the checker asks for, in words. -/
structure Checked (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (d : Part n W → Bool) :
    Prop where
  above : ∀ i, d (.inl (false, i)) = true → x i = true
  below : ∀ i, x i = true → d (.inl (true, i)) = true
  keeps : ∀ i : Fin n, d (.inr (.inl i.castSucc)) = true → d (.inr (.inl i.succ)) = true
  marks : ∀ i : Fin n, d (.inl (false, i)) = false → d (.inl (true, i)) = true →
    d (.inr (.inl i.succ)) = true
  once : ∀ i : Fin n, d (.inr (.inl i.castSucc)) = true → d (.inl (false, i)) = false →
    d (.inl (true, i)) = true → False
  passes : ∀ b, Written F (fun i => d (.inl (b, i))) fun w => d (.inr (.inr (b, w)))

theorem not_true' {b : Bool} : ¬ b = true ↔ b = false := by cases b <;> simp

theorem aim_read (b : Bool) (x : Fin n → Bool) (d : Part n W → Bool) :
    (fun i => join x d (aim b i)) =
      join (fun i => d (.inl (b, i))) fun w => d (.inr (.inr (b, w))) := by
  funext i
  cases i <;> rfl

theorem checker_iff (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (d : Part n W → Bool) :
    Written (checker F) x d ↔ Checked F x d := by
  have near : Meets ((fins n).bind between) (join x d) ↔
      ∀ i : Fin n, ∀ c, c ∈ between (W := W) i → Holds c (join x d) := by
    constructor
    · intro all i c hc
      exact all c (List.mem_bind.2 ⟨i, fins_complete n i, hc⟩)
    · intro all c hc
      obtain ⟨i, hi⟩ := between_mem hc
      exact all i c hi
  have ends : ∀ b, Meets (F.map (rename (aim b))) (join x d) ↔
      Written F (fun i => d (.inl (b, i))) fun w => d (.inr (.inr (b, w))) := by
    intro b
    rw [meets_rename, aim_read]
    exact Iff.rfl
  have five : ∀ i : Fin n, (∀ c, c ∈ between (W := W) i → Holds c (join x d)) ↔
      (d (.inl (false, i)) = false ∨ x i = true) ∧
      (x i = false ∨ d (.inl (true, i)) = true) ∧
      (d (.inr (.inl i.castSucc)) = false ∨ d (.inr (.inl i.succ)) = true) ∧
      (d (.inl (false, i)) = true ∨ d (.inl (true, i)) = false ∨
        d (.inr (.inl i.succ)) = true) ∧
      (d (.inr (.inl i.castSucc)) = false ∨ d (.inl (false, i)) = true ∨
        d (.inl (true, i)) = false) := by
    intro i
    simp only [between, List.forall_mem_cons, holds_cons, holds_nil, or_false]
    constructor
    · intro ⟨a, b, c, e, f, _⟩
      exact ⟨a, b, c, e, f⟩
    · intro ⟨a, b, c, e, f⟩
      exact ⟨a, b, c, e, f, fun _ h => absurd h (List.not_mem_nil _)⟩
  unfold Written checker
  rw [meets_append, meets_append, near, ends, ends]
  constructor
  · intro ⟨all, lo, hi⟩
    have all' := fun i => (five i).1 (all i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i e
      rcases (all' i).1 with h | h
      · rw [e] at h; exact absurd h (by simp)
      · exact h
    · intro i e
      rcases (all' i).2.1 with h | h
      · rw [e] at h; exact absurd h (by simp)
      · exact h
    · intro i e
      rcases (all' i).2.2.1 with h | h
      · rw [e] at h; exact absurd h (by simp)
      · exact h
    · intro i e f
      rcases (all' i).2.2.2.1 with h | h | h
      · rw [e] at h; exact absurd h (by simp)
      · rw [f] at h; exact absurd h (by simp)
      · exact h
    · intro i e f g
      rcases (all' i).2.2.2.2 with h | h | h
      · rw [e] at h; exact absurd h (by simp)
      · rw [f] at h; exact absurd h (by simp)
      · rw [g] at h; exact absurd h (by simp)
    · intro b
      cases b
      · exact lo
      · exact hi
  · intro ok
    refine ⟨fun i => (five i).2 ⟨?_, ?_, ?_, ?_, ?_⟩, ok.passes false, ok.passes true⟩
    · cases e : d (.inl (false, i)) with
      | false => exact Or.inl rfl
      | true => exact Or.inr (ok.above i e)
    · cases e : x i with
      | false => exact Or.inl rfl
      | true => exact Or.inr (ok.below i e)
    · cases e : d (.inr (.inl i.castSucc)) with
      | false => exact Or.inl rfl
      | true => exact Or.inr (ok.keeps i e)
    · cases e : d (.inl (false, i)) with
      | true => exact Or.inl rfl
      | false =>
        cases f : d (.inl (true, i)) with
        | false => exact Or.inr (Or.inl rfl)
        | true => exact Or.inr (Or.inr (ok.marks i e f))
    · cases e : d (.inr (.inl i.castSucc)) with
      | false => exact Or.inl rfl
      | true =>
        cases f : d (.inl (false, i)) with
        | true => exact Or.inr (Or.inl rfl)
        | false =>
          cases g : d (.inl (true, i)) with
          | false => exact Or.inr (Or.inr rfl)
          | true => exact (ok.once i e f g).elim

/-- Once the counter is up it stays up. -/
theorem stays_up {F : List (Rule (Fin n ⊕ W))} {x : Fin n → Bool} {d : Part n W → Bool}
    (ok : Checked F x d) {i : Nat} (hi : i < n + 1) (up : d (.inr (.inl ⟨i, hi⟩)) = true) :
    ∀ k (hk : i + k < n + 1), d (.inr (.inl ⟨i + k, hk⟩)) = true
  | 0, _ => up
  | k + 1, hk => by
    have small : i + k < n := by omega
    exact ok.keeps ⟨i + k, small⟩ (stays_up ok hi up k (by omega))

/-- The two guesses differ in one piece at most. -/
theorem one_gap {F : List (Rule (Fin n ⊕ W))} {x : Fin n → Bool} {d : Part n W → Bool}
    (ok : Checked F x d) {i j : Fin n} (li : d (.inl (false, i)) = false)
    (hi : d (.inl (true, i)) = true) (lj : d (.inl (false, j)) = false)
    (hj : d (.inl (true, j)) = true) : i = j := by
  have no : ∀ a b : Fin n, a.val < b.val → d (.inl (false, a)) = false →
      d (.inl (true, a)) = true → d (.inl (false, b)) = false →
      d (.inl (true, b)) = true → False := by
    intro a b ab la ha lb hb
    have up := ok.marks a la ha
    have far := stays_up ok (i := a.val + 1) (by omega) up (b.val - (a.val + 1)) (by omega)
    have e : (⟨a.val + 1 + (b.val - (a.val + 1)), by omega⟩ : Fin (n + 1)) = b.castSucc := by
      apply Fin.ext
      show a.val + 1 + (b.val - (a.val + 1)) = b.val
      omega
    rw [e] at far
    exact ok.once b far lb hb
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact (no i j h li hi lj hj).elim
  · exact h
  · exact (no j i h lj hj li hi).elim

/-- A checked position is one of the two guesses, so it is legal. -/
theorem checker_accept (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (d : Part n W → Bool)
    (ok : Written (checker F) x d) : Readable F x := by
  have ok := (checker_iff F x d).1 ok
  by_cases gap : ∃ i, x i = true ∧ d (.inl (false, i)) = false
  · obtain ⟨i, xi, li⟩ := gap
    have e : (fun j => d (.inl (true, j))) = x := by
      funext j
      cases xj : x j with
      | true => exact ok.below j xj
      | false =>
        cases hj : d (.inl (true, j)) with
        | false => rfl
        | true =>
          have lj : d (.inl (false, j)) = false := by
            cases lj : d (.inl (false, j)) with
            | false => rfl
            | true => rw [ok.above j lj] at xj; exact absurd xj (by simp)
          have ij := one_gap ok li (ok.below i xi) lj hj
          rw [ij, xj] at xi
          exact absurd xi (by simp)
    exact ⟨_, e ▸ ok.passes true⟩
  · have e : (fun j => d (.inl (false, j))) = x := by
      funext j
      cases lj : d (.inl (false, j)) with
      | true => exact (ok.above j lj).symm
      | false =>
        cases xj : x j with
        | false => rfl
        | true => exact (gap ⟨j, xj, lj⟩).elim
    exact ⟨_, e ▸ ok.passes false⟩

/-- Put two guesses, a counter and two sheets of work together. -/
def sheet (lo hi : Fin n → Bool) (c : Fin (n + 1) → Bool) (u v : W → Bool) : Part n W → Bool
  | .inl (false, i) => lo i
  | .inl (true, i) => hi i
  | .inr (.inl j) => c j
  | .inr (.inr (false, w)) => u w
  | .inr (.inr (true, w)) => v w

/-- Every legal position can be checked. -/
theorem checker_still (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (legal : Readable F x) :
    ∃ d, Written (checker F) x d := by
  obtain ⟨w, ok⟩ := legal
  refine ⟨sheet x x (fun _ => false) w w, (checker_iff F _ _).2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ e => e
  · exact fun _ e => e
  · exact fun _ e => e
  · intro i e f
    have e' : x i = false := e
    have f' : x i = true := f
    rw [e'] at f'
    exact absurd f' (by simp)
  · intro i e
    exact absurd e (by simp [sheet])
  · intro b
    cases b <;> exact ok

open Classical in
/-- One sheet checks both ends of an upward move. -/
theorem checker_up (F : List (Rule (Fin n ⊕ W))) {x y : Fin n → Bool} (lx : Readable F x)
    (ly : Readable F y) {i : Fin n} (yi : y i = true)
    (rest : ∀ j, j ≠ i → y j = x j) :
    ∃ d, Written (checker F) x d ∧ Written (checker F) y d := by
  obtain ⟨u, ux⟩ := lx
  obtain ⟨v, vy⟩ := ly
  have le : ∀ j, x j = true → y j = true := by
    intro j e
    by_cases ji : j = i
    · rw [ji]; exact yi
    · rw [rest j ji]; exact e
  have only : ∀ j, x j = false → y j = true → j = i := by
    intro j e f
    by_cases ji : j = i
    · exact ji
    · rw [rest j ji, e] at f
      exact absurd f (by simp)
  let d : Part n W → Bool := sheet x y (fun j => decide (i.val < j.val)) u v
  have keeps : ∀ j : Fin n, d (.inr (.inl j.castSucc)) = true → d (.inr (.inl j.succ)) = true := by
    intro j e
    have e' : i.val < j.val := of_decide_eq_true e
    exact decide_eq_true (show i.val < j.val + 1 by omega)
  have marks : ∀ j : Fin n, d (.inl (false, j)) = false → d (.inl (true, j)) = true →
      d (.inr (.inl j.succ)) = true := by
    intro j e f
    have ji := only j e f
    refine decide_eq_true (show i.val < j.val + 1 from ?_)
    rw [ji]; omega
  have once : ∀ j : Fin n, d (.inr (.inl j.castSucc)) = true → d (.inl (false, j)) = false →
      d (.inl (true, j)) = true → False := by
    intro j e f g
    have ji := only j f g
    have e' : i.val < j.val := of_decide_eq_true e
    rw [ji] at e'
    omega
  have passes : ∀ b, Written F (fun i => d (.inl (b, i))) fun w => d (.inr (.inr (b, w))) := by
    intro b
    cases b
    · exact ux
    · exact vy
  exact ⟨d, (checker_iff F _ _).2 ⟨fun _ e => e, le, keeps, marks, once, passes⟩,
    (checker_iff F _ _).2 ⟨le, fun _ e => e, keeps, marks, once, passes⟩⟩

/-- One sheet checks both ends of every legal move. -/
theorem checker_edge (F : List (Rule (Fin n ⊕ W))) (x y : Fin n → Bool) (lx : Readable F x)
    (ly : Readable F y) (m : OneMove x y) :
    ∃ d, Written (checker F) x d ∧ Written (checker F) y d := by
  obtain ⟨i, d, rest⟩ := m
  cases xi : x i with
  | false =>
    have yi : y i = true := by
      cases yi : y i with
      | true => rfl
      | false => rw [xi, yi] at d; exact absurd rfl d
    exact checker_up F lx ly yi rest
  | true =>
    obtain ⟨e, ey, ex⟩ := checker_up F ly lx xi fun j ji => (rest j ji).symm
    exact ⟨e, ex, ey⟩

/-! ### The compact machine -/

/-- The rules of the finished machine. -/
def compact (F : List (Rule (Fin n ⊕ W))) :
    List (Rule (Fin n ⊕ (Hid (Part n W) ⊕ Link (rules (checker F))))) :=
  split (rules (checker F))

/-- The hidden pieces of the finished machine. -/
abbrev Inner (F : List (Rule (Fin n ⊕ W))) := Hid (Part n W) ⊕ Link (rules (checker F))

theorem compact_faithful [Listed W] (F : List (Rule (Fin n ⊕ W))) (clean : Clean F) :
    Faithful (Readable F) (Written (compact F)) := by
  apply split_faithful (rules_clean (checker_clean clean))
  rw [written_rules]
  exact two_copies (checker_accept F) (checker_still F) (checker_edge F)

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

theorem compact_size [Listed W] (F : List (Rule (Fin n ⊕ W))) :
    size (Inner F) = 16 * n + 4 * size W + 4 * F.length + 5 := by
  have two : size Bool = 2 := rfl
  rw [size_sum, size_link, rules_count, checker_count, size_sum, size_pair, size_sum, size_pair,
    size_sum, size_pair, size_fin, size_fin, two]
  omega

/-- **The compact machine.** Take `n` visible pieces, hidden pieces `W` and a list `F` of
rules that name three pieces at most. The hidden pieces may jam. There is a machine whose
rules also name three pieces at most, that reads exactly the same positions, and in which
no hidden piece ever blocks a legal move. Its solutions have exactly the lengths of the
solutions of the puzzle. -/
theorem compact_machine [Listed W] (F : List (Rule (Fin n ⊕ W))) (clean : Clean F)
    (small : ∀ c, c ∈ F → c.length ≤ 3) :
    SamePuzzle (Readable F) (Written (compact F)) ∧
    (∀ c, c ∈ compact F → c.length ≤ 3) ∧
    (compact F).length = 20 * n + 8 * F.length + 2 ∧
    size (Inner F) = 16 * n + 4 * size W + 4 * F.length + 5 := by
  refine ⟨(compact_faithful F clean).same, ?_, ?_, compact_size F⟩
  · exact split_width (w := 0) (rules_width (by omega) (checker_width small))
  · show (split _).length = _
    rw [split_count, rules_count, checker_count]
    omega

/-! ### Circuits -/

/-- A circuit of `g` NAND gates on `n` inputs. A gate reads two wires. A wire is an input
or an earlier gate. The answer is read from one wire. -/
structure Circuit (n g : Nat) where
  left : (k : Fin g) → Fin n ⊕ Fin k.val
  right : (k : Fin g) → Fin n ⊕ Fin k.val
  out : Fin n ⊕ Fin g

variable {g : Nat}

/-- The value of gate `k` when the inputs are `x`. -/
def Circuit.gate (C : Circuit n g) (x : Fin n → Bool) (k : Fin g) : Bool :=
  !((match C.left k with
      | .inl i => x i
      | .inr j => C.gate x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) &&
    (match C.right k with
      | .inl i => x i
      | .inr j => C.gate x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))
termination_by k.val

/-- The circuit says yes. -/
def Circuit.Accepts (C : Circuit n g) (x : Fin n → Bool) : Prop := join x (C.gate x) C.out = true

/-- A wire of gate `k` as a wire of the whole circuit. -/
def wire (k : Fin g) : Fin n ⊕ Fin k.val → Fin n ⊕ Fin g
  | .inl i => .inl i
  | .inr j => .inr ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩

theorem Circuit.gate_eq (C : Circuit n g) (x : Fin n → Bool) (k : Fin g) :
    C.gate x k =
      !(join x (C.gate x) (wire k (C.left k)) && join x (C.gate x) (wire k (C.right k))) := by
  rw [Circuit.gate]
  cases C.left k <;> cases C.right k <;> rfl

/-- Three rules fix the value of a gate. -/
def gateRules (C : Circuit n g) (k : Fin g) : List (Rule (Fin n ⊕ Fin g)) :=
  [[(wire k (C.left k), true), (.inr k, true)],
   [(wire k (C.right k), true), (.inr k, true)],
   [(wire k (C.left k), false), (wire k (C.right k), false), (.inr k, false)]]

/-- The circuit as a list of rules, with one hidden piece for each gate. -/
def Circuit.wiring (C : Circuit n g) : List (Rule (Fin n ⊕ Fin g)) :=
  [(C.out, true)] :: (fins g).bind (gateRules C)

theorem gate_count (C : Circuit n g) (l : List (Fin g)) :
    (l.bind (gateRules C)).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.bind_cons, List.length_append, ih, List.length_cons]
    simp [gateRules]
    omega

theorem wiring_count (C : Circuit n g) : C.wiring.length = 3 * g + 1 := by
  simp only [Circuit.wiring, List.length_cons, gate_count, fins_length]

theorem wiring_mem {C : Circuit n g} {c : Rule (Fin n ⊕ Fin g)} (hc : c ∈ C.wiring) :
    c = [(C.out, true)] ∨ ∃ k, c ∈ gateRules C k := by
  rcases List.mem_cons.1 hc with e | h
  · exact Or.inl e
  · obtain ⟨k, _, h⟩ := List.mem_bind.1 h
    exact Or.inr ⟨k, h⟩

theorem wiring_width (C : Circuit n g) : ∀ c, c ∈ C.wiring → c.length ≤ 3 := by
  intro c hc
  rcases wiring_mem hc with e | ⟨k, h⟩
  · rw [e]; simp
  · simp only [gateRules, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e | e <;> rw [e] <;> simp

theorem wiring_clean (C : Circuit n g) : Clean C.wiring := by
  intro c hc i yes no
  rcases wiring_mem hc with e | ⟨k, h⟩
  · rw [e] at no; simp at no
  · simp only [gateRules, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e | e
    · rw [e] at no; simp at no
    · rw [e] at no; simp at no
    · rw [e] at yes; simp at yes

/-- Three rules say that the gate has the right value. -/
theorem gate_rules_iff (C : Circuit n g) (x : Fin n → Bool) (h : Fin g → Bool) (k : Fin g) :
    (∀ c, c ∈ gateRules C k → Holds c (join x h)) ↔
      h k = !(join x h (wire k (C.left k)) && join x h (wire k (C.right k))) := by
  simp only [gateRules, List.forall_mem_cons, holds_cons, holds_nil, or_false]
  have none : (∀ c, c ∈ ([] : List (Rule (Fin n ⊕ Fin g))) → Holds c (join x h)) ↔ True :=
    ⟨fun _ => trivial, fun _ _ hc => absurd hc (List.not_mem_nil _)⟩
  rw [none]
  have hk : join x h (.inr k) = h k := rfl
  rw [hk]
  cases join x h (wire k (C.left k)) <;> cases join x h (wire k (C.right k)) <;>
    cases h k <;> simp

/-- The rules can be met exactly when the circuit says yes. -/
theorem wiring_reads (C : Circuit n g) : Readable C.wiring = C.Accepts := by
  have parts : ∀ x h, Written C.wiring x h ↔ join x h C.out = true ∧
      ∀ k, h k = !(join x h (wire k (C.left k)) && join x h (wire k (C.right k))) := by
    intro x h
    constructor
    · intro all
      refine ⟨?_, fun k => (gate_rules_iff C x h k).1 fun c hc => ?_⟩
      · rcases holds_cons.1 (all _ (List.mem_cons_self _ _)) with e | e
        · exact e
        · exact absurd e holds_nil
      · exact all c (List.mem_cons_of_mem _ (List.mem_bind.2 ⟨k, fins_complete g k, hc⟩))
    · intro ⟨a, b⟩ c hc
      rcases wiring_mem hc with e | ⟨k, h'⟩
      · rw [e]; exact holds_cons.2 (Or.inl a)
      · exact (gate_rules_iff C x h k).2 (b k) c h'
  funext x
  apply propext
  constructor
  · intro ⟨h, ok⟩
    obtain ⟨a, b⟩ := (parts x h).1 ok
    have same : ∀ m (k : Fin g), k.val < m → h k = C.gate x k := by
      intro m
      induction m with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
      | succ m ih =>
        intro k hk
        have read : ∀ w : Fin n ⊕ Fin k.val, join x h (wire k w) = join x (C.gate x) (wire k w) := by
          intro w
          cases w with
          | inl i => rfl
          | inr j => exact ih ⟨j.val, _⟩ (by have := j.isLt; show j.val < m; omega)
        rw [b k, C.gate_eq x k, read, read]
    have e : h = C.gate x := funext fun k => same (k.val + 1) k (Nat.lt_succ_self _)
    show join x (C.gate x) C.out = true
    rw [← e]; exact a
  · intro yes
    exact ⟨C.gate x, (parts x _).2 ⟨yes, C.gate_eq x⟩⟩

/-- **A machine from a circuit.** If a circuit of `g` NAND gates recognises the legal
positions, `16 n + 16 g + 9` hidden pieces and `20 n + 24 g + 10` rules are enough. -/
theorem circuit_machine (C : Circuit n g) :
    SamePuzzle C.Accepts (Written (compact C.wiring)) ∧
    (∀ c, c ∈ compact C.wiring → c.length ≤ 3) ∧
    (compact C.wiring).length = 20 * n + 24 * g + 10 ∧
    size (Inner C.wiring) = 16 * n + 16 * g + 9 := by
  obtain ⟨a, b, c, d⟩ := compact_machine C.wiring (wiring_clean C) (wiring_width C)
  rw [wiring_reads] at a
  rw [wiring_count] at c d
  rw [size_fin] at d
  exact ⟨a, b, by omega, by omega⟩

/-! ### Every puzzle -/

/-- All positions of `n` pieces. -/
def positions : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (positions n).bind fun p =>
      [fun i => Fin.cases (motive := fun _ => Bool) false p i,
       fun i => Fin.cases (motive := fun _ => Bool) true p i]

theorem positions_complete : ∀ (n : Nat) (p : Fin n → Bool), p ∈ positions n
  | 0, p => by
    have e : p = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_cons_self _ _
  | n + 1, p => by
    refine List.mem_bind.2 ⟨fun i => p i.succ, positions_complete n _, ?_⟩
    have e : p = fun i => Fin.cases (motive := fun _ => Bool) (p 0) (fun i => p i.succ) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    cases h : p 0 with
    | false => rw [h] at e; rw [e]; exact List.mem_cons_self _ _
    | true =>
      rw [h] at e; rw [e]
      exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)

/-- One long rule that forbids the position `p` and nothing else. -/
def forbid (p : Fin n → Bool) : Rule (Fin n ⊕ Empty) := (fins n).map fun i => (.inl i, !p i)

theorem forbid_iff (p x : Fin n → Bool) (h : Empty → Bool) :
    Holds (forbid p) (join x h) ↔ ∃ i, x i = !p i := by
  constructor
  · intro ⟨l, hl, e⟩
    obtain ⟨i, _, r⟩ := List.mem_map.1 hl
    rw [← r] at e
    exact ⟨i, e⟩
  · intro ⟨i, e⟩
    exact ⟨(.inl i, !p i), List.mem_map.2 ⟨i, fins_complete n i, rfl⟩, e⟩

theorem forbid_sharp (p : Fin n → Bool) : Sharp (forbid p) := by
  intro i yes no
  obtain ⟨a, _, e⟩ := List.mem_map.1 yes
  obtain ⟨b, _, f⟩ := List.mem_map.1 no
  have ab : a = b := Sum.inl.inj ((congrArg Prod.fst e).trans (congrArg Prod.fst f).symm)
  have e2 : (!p a) = true := congrArg Prod.snd e
  have f2 : (!p b) = false := congrArg Prod.snd f
  rw [ab, f2] at e2
  exact absurd e2 (by simp)

open Classical in
/-- One long rule for each illegal position. -/
noncomputable def forbidAll (R : (Fin n → Bool) → Prop) : List (Rule (Fin n ⊕ Empty)) :=
  ((positions n).filter fun p => decide (¬ R p)).map forbid

open Classical in
theorem forbidAll_iff (R : (Fin n → Bool) → Prop) (x : Fin n → Bool) (h : Empty → Bool) :
    Written (forbidAll R) x h ↔ R x := by
  unfold Written forbidAll
  rw [meets_map]
  constructor
  · intro all
    apply Classical.byContradiction
    intro no
    obtain ⟨i, e⟩ := (forbid_iff x x h).1
      (all x (List.mem_filter.2 ⟨positions_complete n x, decide_eq_true no⟩))
    cases x i <;> simp at e
  · intro yes p hp
    have no : ¬ R p := of_decide_eq_true (List.mem_filter.1 hp).2
    apply (forbid_iff p x h).2
    apply Classical.byContradiction
    intro none
    apply no
    have e : x = p := by
      funext i
      cases a : x i <;> cases b : p i <;> first | rfl | exact (none ⟨i, by rw [a, b]; rfl⟩).elim
    exact e ▸ yes

theorem forbidAll_faithful (R : (Fin n → Bool) → Prop) : Faithful R (Written (forbidAll R)) where
  fit x h ok := (forbidAll_iff R x h).1 ok
  fill x rx := ⟨fun e => e.elim, (forbidAll_iff R x _).2 rx⟩
  joined x h g a _ := by
    have e : g = h := funext fun i => i.elim
    rw [e]
    exact .stay a
  shared x y rx ry _ := ⟨fun e => e.elim, (forbidAll_iff R x _).2 rx, (forbidAll_iff R y _).2 ry⟩

/-- Cut the rules again and again until none names more than three pieces. -/
theorem shorten {R : (V → Bool) → Prop} : ∀ (w : Nat) (H : Type) [Listed H]
    (F : List (Rule (V ⊕ H))), Clean F → (∀ c, c ∈ F → c.length ≤ w + 3) →
    Faithful R (Written F) → ∃ (K : Type) (_ : Listed K) (G : List (Rule (V ⊕ K))),
      (∀ c, c ∈ G → c.length ≤ 3) ∧ Faithful R (Written G)
  | 0, H, inst, F, _, small, good => ⟨H, inst, F, small, good⟩
  | w + 1, _, _, _, clean, small, good =>
    shorten w _ _ (split_clean clean) (split_width small) (split_faithful clean good)

/-- **Every puzzle.** Take any set of legal positions of `n` two-position pieces. There is
a machine with finitely many hidden pieces, whose rules name three pieces at most, that is
the same puzzle. -/
theorem every_puzzle (R : (Fin n → Bool) → Prop) :
    ∃ (K : Type) (_ : Listed K) (G : List (Rule (Fin n ⊕ K))),
      (∀ c, c ∈ G → c.length ≤ 3) ∧ SamePuzzle R (Written G) := by
  have clean : Clean (forbidAll R) := by
    intro c hc
    obtain ⟨p, _, e⟩ := List.mem_map.1 hc
    exact e ▸ forbid_sharp p
  have small : ∀ c, c ∈ forbidAll R → c.length ≤ n + 3 := by
    intro c hc
    obtain ⟨p, _, e⟩ := List.mem_map.1 hc
    rw [← e]
    simp [forbid, fins_length]
  obtain ⟨K, inst, G, a, b⟩ := shorten n Empty (forbidAll R) clean small (forbidAll_faithful R)
  exact ⟨K, inst, G, a, b.same⟩

end CompactMachine

#print axioms CompactMachine.compact_machine
#print axioms CompactMachine.circuit_machine
#print axioms CompactMachine.every_puzzle
/-!
Plates and rods keep the loops of a puzzle.

Every puzzle can be rebuilt from parts that only get in each other's way two at a time. The new
machine has the same solutions and the same loops.

The puzzle. It has n pieces with two places each, and any set of positions may be the legal one.
A move takes one piece to its other place. The position is legal before and after the move.

Loops. A loop is a round trip of the puzzle. Two round trips count as the same when one can be
deformed into the other in steps. A step cancels a move and its undo, or puts such a pair in, or
swaps two moves in a row of different pieces when all four positions are legal. So loops up to
deformation are the fundamental group of the space of positions with every legal square filled in.
A puzzle has no loops when every round trip deforms to standing still.

The machine. It has plates with two places and rods that slide in two directions. A rod has two
places in each direction, so four places in all. Each condition is about one plate and one rod.
The n plates of the puzzle are visible. All other parts are hidden and their moves are free.

What is proved:

* `every_puzzle_keeps_loops`. Every set of legal positions has such a machine, with n + 1 hidden
  plates and n + 2 rods for each illegal position. The machine shows exactly the legal positions.
  Every solution can be played between any two states of the machine that show its ends, with no
  extra visible move. Two plays with the same ends deform into each other exactly when the
  solutions that they show do.
* `SameLoops.solutions`. A play with k visible moves exists exactly when the puzzle has a solution
  with k moves.
* `rods_keep_loops`. Take rules that name three literals each. A literal asks for one piece to be
  in one place, and no rule asks for both places of one piece. Every rule gets one rod. Each place
  of the rod stands for a literal, and the rod can only be there when the literal is true. This
  machine has the same solutions and the same loops as the puzzle that the rules write.
* `split_keeps_loops`. A long rule can be cut into blocks that are linked by hidden pieces. This
  keeps the solutions and the loops as well.
* `no_loops` and `pairs_major`. If every part has two places and every condition is about two
  parts, then the machine has no loops.
* `two_places_fail`. That is why a rod has more than two places. Three pieces that are never all
  in the same place have a loop. No machine of the kind in `pairs_major` has the same loops.
* `same_loops`. This is the general reason. Hidden parts keep the loops when three things hold.
  Over each legal position there is a hidden setting, hidden moves join any two settings, and these
  moves make no loops. Over each legal move some setting fits both ends, and hidden moves that fit
  both ends join any two such settings. Over each legal square some setting fits all four corners.
* `SameLoops.comp`. Machines can be built on machines.

What was known. Gopalan, Kolaitis, Maneva and Papadimitriou, The connectivity of Boolean
satisfiability (2006, https://arxiv.org/abs/cs/0609072), Section 3, say when rules with hidden
variables express a set of positions faithfully. Every legal position has a hidden setting, its
settings are connected, and neighbours share one. These are `fit`, `fill`, `joined` and `edge` in
`Tight`. The conditions `flat`, `edge_joined` and `square` are added here for the loops.

It is a classical idea that a map keeps the loops when the part over each point is connected and
has no loops. See Smale, A Vietoris mapping theorem for homotopy (1957,
https://doi.org/10.1090/S0002-9939-1957-0087106-9), Quillen, Homotopy properties of the poset of
nontrivial p-subgroups of a group (1978, https://doi.org/10.1016/0001-8708(78)90058-0), and
Björner, Nerves, fibers and homotopy groups (2003,
https://doi.org/10.1016/S0097-3165(03)00015-3). `same_loops` proves the version for puzzles by
moves alone.

Schnider and Weber, A topological version of Schaefer's dichotomy theorem (2023,
https://arxiv.org/abs/2307.03446), prove that cutting a long clause into short ones keeps the
shape of the space of solutions, and that this space has trivial homology when each clause has two
literals. The connected parts of a set that is closed under majority are median graphs. Median
graphs are the edges of CAT(0) cube complexes, and these have no loops. See Chepoi, Graphs of some
CAT(0) complexes (2000, https://doi.org/10.1006/aama.1999.0677), and Roller, Poc sets, median
algebras and group actions (1998, https://arxiv.org/abs/1607.07747). `no_loops` is a proof by moves
alone.

In this repository, `homotopy` in StepGraphs.lean keeps the loops for puzzles that are graphs, so
without squares. The notes compact_compiler.md and triangle_selector.md prove in words that
cutting rules and parts that slide in two directions keep the whole shape. The entry `idle_loop` in
index/theorems.md says that parts with one direction each and contacts between two parts always
have a loop of their own for the rule that at least one of three pieces is on. So some part needs a
second direction. We know of no earlier proof of `every_puzzle_keeps_loops`.

Which loops occur. This paragraph is not proved in Lean. Let K be a finite simplicial complex. Take
one piece for each corner of K, and call a position legal when the pieces that are on are the
corners of a face of K. At least one piece must be on. The legal squares and cubes then form the
cubical subdivision of K, which has the shape of K (Schnider and Weber, Section 2, after Blass and
Holsztyński). Every finitely presented group is the fundamental group of such a K. So every
finitely presented group is the group of loops of a machine of plates and rods.

Not covered. This file is about logic. It builds no solid parts and says nothing about guides,
clearance or friction. PlatesOnRods.lean builds solid blocks that follow rules of this kind, but
the two files are not joined. The theorems are about loops and not about holes of higher dimension.
The number of parts follows the number of illegal positions or the length of the given rules, and
not the size of a circuit. CompactMachine.lean has small machines for small circuits, but it says
nothing about their loops. Hidden moves are not counted.
-/

namespace LoopsKept

variable {I J K M V H P Q : Type}

/-! ### Positions, moves, walks and loops

Every piece has two places. A position says for each piece in which place it is. -/

/-- The piece `i` changes its place and every other piece stays. -/
def Flip (i : I) (x y : I → Bool) : Prop := y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- One piece changes position and every other piece stays. -/
def OneMove (x y : I → Bool) : Prop := ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A walk through legal positions. The list holds the positions after the first one. -/
inductive Walk (S : (I → Bool) → Prop) : (I → Bool) → List (I → Bool) → (I → Bool) → Prop
  | stop {x} : S x → Walk S x [] x
  | move {x y z a} : S x → OneMove x y → Walk S y a z → Walk S x (y :: a) z

/-- Two walks from `x` deform into each other. There are two ways to change a walk. A move and
its undo may be cancelled or put in. Two moves of different pieces in a row may be swapped
when all four positions are legal. A walk that comes back to its start is a loop, and loops up
to deformation are the fundamental group of the space of positions. -/
inductive Deform (S : (I → Bool) → Prop) :
    (I → Bool) → List (I → Bool) → List (I → Bool) → Prop
  | refl (x a) : Deform S x a a
  | symm {x a b} : Deform S x a b → Deform S x b a
  | trans {x a b c} : Deform S x a b → Deform S x b c → Deform S x a c
  | cons {x y a b} : S y → OneMove x y → Deform S y a b → Deform S x (y :: a) (y :: b)
  | back {x y} (a) : S y → OneMove x y → Deform S x (y :: x :: a) a
  | square {x y z u i j} (a) : i ≠ j → S y → S z → S u → Flip i x y → Flip j y z →
      Flip j x u → Flip i u z → Deform S x (y :: z :: a) (u :: z :: a)

/-- What the pieces `e v` of a machine show when the machine is in the state `s`. -/
def look (e : V → I) (s : I → Bool) : V → Bool := fun v => s (e v)

open Classical in
/-- What a walk of the machine shows. Moves that change nothing visible are left out. -/
noncomputable def seen (e : V → I) : (I → Bool) → List (I → Bool) → List (V → Bool)
  | _, [] => []
  | s, t :: a => if look e t = look e s then seen e t a else look e t :: seen e t a

/-- The machine `S` has the same solutions and the same loops as the puzzle `R`. The piece `v`
of the puzzle is the piece `e v` of the machine.

* `fit` and `fill`: the machine shows the legal positions and no others.
* `play`: every walk of the machine shows a walk of the puzzle.
* `lift`: every walk of the puzzle can be played between any two states of the machine that
  show its ends, without any extra visible move.
* `loops`: two walks of the machine with the same ends deform into each other exactly when the
  walks that they show do. -/
structure SameLoops (e : V → I) (R : (V → Bool) → Prop) (S : (I → Bool) → Prop) : Prop where
  fit : ∀ s, S s → R (look e s)
  fill : ∀ x, R x → ∃ s, S s ∧ look e s = x
  play : ∀ {s a t}, Walk S s a t → Walk R (look e s) (seen e s a) (look e t)
  lift : ∀ {s t w}, S s → S t → Walk R (look e s) w (look e t) → ∃ a, Walk S s a t ∧ seen e s a = w
  loops : ∀ {s t a b}, Walk S s a t → Walk S s b t →
    (Deform S s a b ↔ Deform R (look e s) (seen e s a) (seen e s b))

/-! ### Walks -/

section Walks

variable {S T : (I → Bool) → Prop} {x y z : I → Bool} {a b c : List (I → Bool)} {i : I}

theorem Flip.symm (h : Flip i x y) : Flip i y x :=
  ⟨fun e => h.1 e.symm, fun j n => (h.2 j n).symm⟩

theorem OneMove.symm (h : OneMove x y) : OneMove y x :=
  let ⟨i, k⟩ := h
  ⟨i, Flip.symm k⟩

theorem OneMove.ne (h : OneMove x y) : y ≠ x := fun e =>
  let ⟨i, a, _⟩ := h
  a (congrFun e i)

theorem Walk.first (h : Walk S x a y) : S x := by
  cases h <;> assumption

theorem Walk.last (h : Walk S x a y) : S y := by
  induction h with
  | stop ok => exact ok
  | move _ _ _ ih => exact ih

theorem Walk.append (h : Walk S x a y) (k : Walk S y b z) : Walk S x (a ++ b) z := by
  induction h with
  | stop _ => exact k
  | move ok m _ ih => exact .move ok m (ih k)

theorem Walk.mono (f : ∀ x, S x → T x) (h : Walk S x a y) : Walk T x a y := by
  induction h with
  | stop ok => exact .stop (f _ ok)
  | move ok m _ ih => exact .move (f _ ok) m ih

/-- The same walk can be put in front of both sides of a deformation. -/
theorem Deform.left (h : Walk S x a y) (k : Deform S y b c) : Deform S x (a ++ b) (a ++ c) := by
  induction h with
  | stop _ => exact k
  | move _ m w ih => exact .cons w.first m (ih k)

/-- The same walk can be put behind both sides of a deformation. -/
theorem Deform.right (c : List (I → Bool)) (h : Deform S x a b) :
    Deform S x (a ++ c) (b ++ c) := by
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih => exact .cons ok m ih
  | back _ ok m => exact .back _ ok m
  | square _ n oy oz ou f g f' g' => exact .square _ n oy oz ou f g f' g'

/-- A deformation keeps the end of a walk. -/
theorem Deform.walk (h : Deform S x a b) : ∀ y, Walk S x a y ↔ Walk S x b y := by
  induction h with
  | refl _ _ => exact fun _ => Iff.rfl
  | symm _ ih => exact fun y => (ih y).symm
  | trans _ _ ih1 ih2 => exact fun y => (ih1 y).trans (ih2 y)
  | cons _ _ _ ih =>
    intro y
    constructor
    · intro w
      cases w with
      | move ok m w => exact .move ok m ((ih y).1 w)
    · intro w
      cases w with
      | move ok m w => exact .move ok m ((ih y).2 w)
  | back a oy m =>
    intro y
    constructor
    · intro w
      cases w with
      | move _ _ w =>
        cases w with
        | move _ _ w => exact w
    · intro w
      exact .move w.first m (.move oy m.symm w)
  | square a _ oy _ ou f g f' g' =>
    intro y
    constructor
    · intro w
      cases w with
      | move ok _ w =>
        cases w with
        | move _ _ w => exact .move ok ⟨_, f'⟩ (.move ou ⟨_, g'⟩ w)
    · intro w
      cases w with
      | move ok _ w =>
        cases w with
        | move _ _ w => exact .move ok ⟨_, f⟩ (.move oy ⟨_, g⟩ w)

/-- Every walk can be walked back. -/
theorem Walk.reverse (h : Walk S x a y) :
    ∃ b, Walk S y b x ∧ Deform S x (a ++ b) [] ∧ Deform S y (b ++ a) [] := by
  induction h with
  | stop ok => exact ⟨[], .stop ok, .refl _ _, .refl _ _⟩
  | @move c x e a ok m w ih =>
    obtain ⟨b, r, s, t⟩ := ih
    have step : Walk S x [c] c := .move w.first m.symm (.stop ok)
    refine ⟨b ++ [c], r.append step, ?_, ?_⟩
    · have := (Deform.cons w.first m (s.right [c])).trans (.back [] w.first m)
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using this
    · have := (Deform.left r (Deform.back a ok m.symm)).trans t
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- If every walk that returns to its start can be deformed to nothing, then any two walks with
the same ends deform into each other. -/
theorem same_of_closed (closed : ∀ {x a}, Walk S x a x → Deform S x a [])
    (h : Walk S x a y) (k : Walk S x b y) : Deform S x a b := by
  obtain ⟨b', r, _, t⟩ := k.reverse
  have h1 : Deform S x (a ++ (b' ++ b)) a := by
    simpa only [List.append_nil] using Deform.left h t
  have h2 : Deform S x (a ++ (b' ++ b)) b := by
    simpa only [List.append_assoc, List.nil_append] using (closed (h.append r)).right b
  exact h1.symm.trans h2

end Walks

/-! ### Step 1. Rules about two pieces leave no loops -/

/-- A list of every piece. -/
class Listed (α : Type) where
  all : List α
  complete : ∀ a, a ∈ all

/-- The value that at least two of the three have. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- With any three positions the set also contains their majority. -/
def Major (S : (I → Bool) → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → S fun i => maj (x i) (y i) (z i)

theorem maj_pair {C : Bool → Bool → Prop} {a b c a' b' c' : Bool}
    (h : C a a') (k : C b b') (l : C c c') : C (maj a b c) (maj a' b' c') := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    first | exact h | exact k | exact l

/-- Rules that look at two pieces each, whatever they say, give a set that is closed under
majority. -/
theorem pairs_major (C : J → Bool → Bool → Prop) (p q : J → I) :
    Major fun s : I → Bool => ∀ j, C j (s (p j)) (s (q j)) :=
  fun _ _ _ hx hy hz j => maj_pair (hx j) (hy j) (hz j)

/-- The number of listed pieces at which `y` differs from `o`. -/
def gap (o y : I → Bool) : List I → Nat
  | [] => 0
  | i :: l => (if y i = o i then 0 else 1) + gap o y l

theorem gap_le {o m y : I → Bool} (h : ∀ i, m i = o i ∨ m i = y i) :
    ∀ l, gap o m l ≤ gap o y l
  | [] => Nat.le_refl _
  | i :: l => by
    have ih := gap_le h l
    simp only [gap]
    rcases h i with e | e
    · rw [if_pos e]; omega
    · rw [e]; omega

theorem gap_lt {o m y : I → Bool} (h : ∀ i, m i = o i ∨ m i = y i) {i : I} (a : m i = o i)
    (b : y i ≠ o i) : ∀ l, i ∈ l → gap o m l < gap o y l
  | [], k => absurd k (List.not_mem_nil _)
  | j :: l, k => by
    have le := gap_le h l
    simp only [gap]
    rcases List.mem_cons.1 k with e | k
    · subst e
      rw [if_pos a, if_neg b]; omega
    · have lt := gap_lt h a b l k
      rcases h j with e | e
      · rw [if_pos e]; omega
      · rw [e]; omega

/-- How far a walk strays from `o`, added up over all its positions. -/
def weight [Listed I] (o : I → Bool) : List (I → Bool) → Nat
  | [] => 0
  | y :: a => 1 + gap o y Listed.all + weight o a

/-- A walk that ends at `o` and starts with a move away from `o` can be pulled closer to `o`.
Somewhere it turns round. There two moves either cancel or can be swapped, because the majority
of the two neighbours and `o` is the fourth corner of the square. -/
theorem lower [Listed I] {S : (I → Bool) → Prop} (M : Major S) {o : I → Bool} :
    ∀ (a : List (I → Bool)) (x y : I → Bool) (i : I), Flip i x y → x i = o i →
      Walk S x (y :: a) o →
      ∃ b, Walk S x b o ∧ Deform S x (y :: a) b ∧ weight o b < weight o (y :: a)
  | [], x, y, i, f, e, w => by
    cases w with
    | move _ _ w => cases w; exact absurd e.symm f.1
  | r :: a, x, y, i, f, e, w => by
    cases w with
    | move sx m w =>
      have sy := w.first
      by_cases away : ∃ j, Flip j y r ∧ y j = o j
      · obtain ⟨j, g, far⟩ := away
        obtain ⟨b, h1, h2, h3⟩ := lower M a y r j g far w
        exact ⟨y :: b, .move sx m h1, .cons sy m h2, by simp only [weight] at h3 ⊢; omega⟩
      · cases w with
        | move _ m' w1 =>
          obtain ⟨j, g⟩ := m'
          have yj : y j ≠ o j := fun e => away ⟨j, g, e⟩
          have rj : r j = o j := by
            have := g.1
            revert this yj
            cases r j <;> cases y j <;> cases o j <;> simp
          by_cases ij : i = j
          · subst ij
            have rx : r = x := funext fun k => by
              by_cases ki : k = i
              · rw [ki, rj, e]
              · rw [g.2 k ki, f.2 k ki]
            subst rx
            exact ⟨a, w1, .back a sy m, by simp only [weight]; omega⟩
          · have sr := w1.first
            have ji : j ≠ i := fun h => ij h.symm
            have xj : x j = y j := (f.2 j ji).symm
            have xr : x i ≠ r i := fun h => f.1 (by rw [h, g.2 i ij])
            -- the fourth corner of the square
            have sm : S fun k => maj (x k) (r k) (o k) := M x r o sx sr w1.last
            have mi : maj (x i) (r i) (o i) = o i := by
              rw [e]; cases r i <;> cases o i <;> rfl
            have mj : maj (x j) (r j) (o j) = o j := by
              rw [rj]; cases x j <;> cases o j <;> rfl
            have mk : ∀ k, k ≠ i → k ≠ j → maj (x k) (r k) (o k) = y k := by
              intro k ki kj
              rw [g.2 k kj, ← f.2 k ki]; cases y k <;> cases o k <;> rfl
            have f' : Flip j x fun k => maj (x k) (r k) (o k) := by
              refine ⟨fun h => yj ?_, fun k kj => ?_⟩
              · rw [← xj, ← mj]; exact h.symm
              · by_cases ki : k = i
                · subst ki; exact mi.trans e.symm
                · exact (mk k ki kj).trans (f.2 k ki)
            have g' : Flip i (fun k => maj (x k) (r k) (o k)) r := by
              refine ⟨fun h => xr ?_, fun k ki => ?_⟩
              · rw [e, ← mi]; exact h.symm
              · by_cases kj : k = j
                · subst kj; exact rj.trans mj.symm
                · exact (g.2 k kj).trans (mk k ki kj).symm
            have near : gap o (fun k => maj (x k) (r k) (o k)) Listed.all < gap o y Listed.all := by
              refine gap_lt (i := i) (fun k => ?_) mi (fun h => f.1 (h.trans e.symm)) _
                (Listed.complete i)
              by_cases ki : k = i
              · subst ki; exact Or.inl mi
              · by_cases kj : k = j
                · subst kj; exact Or.inl mj
                · exact Or.inr (mk k ki kj)
            exact ⟨(fun k => maj (x k) (r k) (o k)) :: r :: a,
              .move sx ⟨j, f'⟩ (.move sm ⟨i, g'⟩ w1),
              .square a ij sy sr sm f g f' g', by simp only [weight]; omega⟩

theorem closed_loops [Listed I] {S : (I → Bool) → Prop} (M : Major S) :
    ∀ (n : Nat) (o : I → Bool) (a : List (I → Bool)), weight o a < n → Walk S o a o →
      Deform S o a []
  | 0, _, _, lt, _ => absurd lt (Nat.not_lt_zero _)
  | _ + 1, _, [], _, _ => .refl _ _
  | n + 1, o, y :: a, lt, w => by
    have step : ∃ i, Flip i o y := by
      cases w with
      | move _ m _ => exact m
    obtain ⟨i, f⟩ := step
    obtain ⟨b, h1, h2, h3⟩ := lower M a o y i f rfl w
    exact h2.trans (closed_loops M n o b (by omega) h1)

/-- **No loops.** Let a set of positions contain the majority of any three of its members. Then
any two walks in it with the same ends deform into each other. -/
theorem no_loops [Listed I] {S : (I → Bool) → Prop} (M : Major S) {x y : I → Bool}
    {a b : List (I → Bool)} (h : Walk S x a y) (k : Walk S x b y) : Deform S x a b :=
  same_of_closed (fun w => closed_loops M _ _ _ (Nat.lt_succ_self _) w) h k

/-! ### What a walk shows, and machines built on machines -/

section Seen

variable {e : V → I} {s t : I → Bool}

theorem seen_same (h : look e t = look e s) (a : List (I → Bool)) :
    seen e s (t :: a) = seen e t a := by
  simp only [seen, if_pos h]

theorem seen_new (h : look e t ≠ look e s) (a : List (I → Bool)) :
    seen e s (t :: a) = look e t :: seen e t a := by
  simp only [seen, if_neg h]

/-- One walk after another shows one walk after another. So `seen` respects the product of loops.
With `lift` and `loops` of `SameLoops` this says that the machine and the puzzle have the same
fundamental group. -/
theorem seen_append {S : (I → Bool) → Prop} {x y : I → Bool} {a : List (I → Bool)}
    (w : Walk S x a y) (b : List (I → Bool)) :
    seen e x (a ++ b) = seen e x a ++ seen e y b := by
  induction w with
  | stop _ => rfl
  | @move x y z a _ _ _ ih =>
    by_cases h : look e y = look e x
    · rw [List.cons_append, seen_same h, seen_same h, ih]
    · rw [List.cons_append, seen_new h, seen_new h, ih, List.cons_append]

theorem seen_comp (e : V → I) (f : I → M) : ∀ (a : List (M → Bool)) (s : M → Bool),
    seen (fun v => f (e v)) s a = seen e (look f s) (seen f s a)
  | [], _ => rfl
  | t :: a, s => by
    have ih := seen_comp e f a t
    by_cases h : look f t = look f s
    · have k : look (fun v => f (e v)) t = look (fun v => f (e v)) s := congrArg (look e) h
      rw [seen_same h, seen_same k, ih, h]
    · rw [seen_new h]
      by_cases k : look (fun v => f (e v)) t = look (fun v => f (e v)) s
      · rw [seen_same k, ih]
        exact (seen_same (e := e) (s := look f s) (t := look f t) k _).symm
      · rw [seen_new k, ih]
        exact (seen_new (e := e) (s := look f s) (t := look f t) k _).symm

/-- A machine for a machine for a puzzle is a machine for the puzzle. -/
theorem SameLoops.comp {f : I → M} {R : (V → Bool) → Prop} {S : (I → Bool) → Prop}
    {T : (M → Bool) → Prop} (A : SameLoops e R S) (B : SameLoops f S T) :
    SameLoops (fun v => f (e v)) R T where
  fit s h := A.fit _ (B.fit s h)
  fill x h := by
    obtain ⟨s, hs, es⟩ := A.fill x h
    obtain ⟨t, ht, et⟩ := B.fill s hs
    exact ⟨t, ht, by rw [← es, ← et]; rfl⟩
  play h := by
    rw [seen_comp]
    exact A.play (B.play h)
  lift hs ht w := by
    obtain ⟨a, ha, ea⟩ := A.lift (B.fit _ hs) (B.fit _ ht) w
    obtain ⟨b, hb, eb⟩ := B.lift hs ht ha
    exact ⟨b, hb, by rw [seen_comp, eb, ea]⟩
  loops h k := by
    rw [seen_comp e f, seen_comp e f]
    exact (B.loops h k).trans (A.loops (B.play h) (B.play k))

/-- **The same solutions.** Between any two states of the machine there is a play with exactly
`k` visible moves exactly when the puzzle has a solution with `k` moves. -/
theorem SameLoops.solutions {R : (V → Bool) → Prop} {S : (I → Bool) → Prop}
    (A : SameLoops e R S) (hs : S s) (ht : S t) (k : Nat) :
    (∃ a, Walk S s a t ∧ (seen e s a).length = k) ↔
      ∃ w, Walk R (look e s) w (look e t) ∧ w.length = k := by
  constructor
  · intro ⟨a, h, n⟩
    exact ⟨_, A.play h, n⟩
  · intro ⟨w, h, n⟩
    obtain ⟨a, k, q⟩ := A.lift hs ht h
    exact ⟨a, k, by rw [q, n]⟩

end Seen

/-! ### Machines with visible and hidden pieces -/

/-- Visible and hidden pieces side by side. -/
def join (x : V → Bool) (h : H → Bool) : V ⊕ H → Bool
  | .inl v => x v
  | .inr i => h i

/-- The states of the machine in which visible position and hidden setting fit together. -/
def Full (L : (V → Bool) → (H → Bool) → Prop) (s : V ⊕ H → Bool) : Prop :=
  L (look .inl s) (look .inr s)

section Machines

variable {L : (V → Bool) → (H → Bool) → Prop} {x y : V → Bool} {h g : H → Bool}
  {a b c : List (H → Bool)}

theorem join_look (s : V ⊕ H → Bool) : join (look .inl s) (look .inr s) = s := by
  funext i
  cases i <;> rfl

theorem Flip.hidden {i : H} (x : V → Bool) (f : Flip i h g) :
    Flip (.inr i) (join x h) (join x g) := by
  refine ⟨f.1, fun j n => ?_⟩
  cases j with
  | inl _ => rfl
  | inr j => exact f.2 j fun e => n (congrArg _ e)

theorem Flip.visible {v : V} (h : H → Bool) (f : Flip v x y) :
    Flip (.inl v) (join x h) (join y h) := by
  refine ⟨f.1, fun j n => ?_⟩
  cases j with
  | inl j => exact f.2 j fun e => n (congrArg _ e)
  | inr _ => rfl

theorem OneMove.visible (h : H → Bool) (m : OneMove x y) : OneMove (join x h) (join y h) := by
  obtain ⟨v, f⟩ := m
  exact ⟨.inl v, Flip.visible h f⟩

/-- A move of the machine moves a hidden piece or a visible one. -/
theorem step_cases {s t : V ⊕ H → Bool} (m : OneMove s t) :
    (look .inl t = look .inl s ∧ OneMove (look .inr s) (look .inr t)) ∨
    (look .inr t = look .inr s ∧ OneMove (look .inl s) (look .inl t)) := by
  obtain ⟨i, a, b⟩ := m
  cases i with
  | inl v =>
    exact Or.inr ⟨funext fun i => b (.inr i) (by simp), v, a,
      fun j n => b (.inl j) fun e => n (Sum.inl.inj e)⟩
  | inr i =>
    exact Or.inl ⟨funext fun v => b (.inl v) (by simp), i, a,
      fun j n => b (.inr j) fun e => n (Sum.inr.inj e)⟩

/-- Hidden moves over one visible position are moves of the machine. -/
theorem Walk.inside (w : Walk (L x) h a g) :
    Walk (Full L) (join x h) (a.map (join x)) (join x g) := by
  induction w with
  | stop ok => exact .stop ok
  | move ok m _ ih =>
    obtain ⟨i, f⟩ := m
    exact .move ok ⟨.inr i, Flip.hidden x f⟩ ih

theorem Deform.inside (d : Deform (L x) h a b) :
    Deform (Full L) (join x h) (a.map (join x)) (b.map (join x)) := by
  induction d with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih =>
    obtain ⟨i, f⟩ := m
    exact .cons ok ⟨.inr i, Flip.hidden x f⟩ ih
  | back _ ok m =>
    obtain ⟨i, f⟩ := m
    exact .back _ ok ⟨.inr i, Flip.hidden x f⟩
  | square _ n oy oz ou f g f' g' =>
    exact .square _ (fun e => n (Sum.inr.inj e)) oy oz ou (f.hidden x) (g.hidden x)
      (f'.hidden x) (g'.hidden x)

/-- Hidden moves show nothing. -/
theorem seen_inside (w : Walk (L x) h a g) (b : List (V ⊕ H → Bool)) :
    seen .inl (join x h) (a.map (join x) ++ b) = seen .inl (join x g) b := by
  induction w with
  | stop _ => rfl
  | @move h k g a _ _ _ ih =>
    exact (seen_same (e := Sum.inl) (s := join x h) (t := join x k) rfl _).trans ih

/-- A visible move can be made before or after a row of hidden moves, when all of them are
possible on both sides. -/
theorem slide {v : V} (f : Flip v x y) (w : Walk (fun k => L x k ∧ L y k) h a g)
    (b : List (V ⊕ H → Bool)) :
    Deform (Full L) (join x h) (join y h :: (a.map (join y) ++ b))
      (a.map (join x) ++ join y g :: b) := by
  induction w with
  | stop _ => exact .refl _ _
  | @move h k g a ok m w ih =>
    obtain ⟨i, c⟩ := m
    have okk := w.first
    refine Deform.trans (.square (y := join y h) (z := join y k) (u := join x k) (i := .inl v)
      (j := .inr i) (a.map (join y) ++ b) (by simp) ok.2 okk.2 okk.1 (f.visible h)
      (Flip.hidden y c) (Flip.hidden x c) (f.visible k)) ?_
    exact .cons (y := join x k) okk.1 ⟨.inr i, Flip.hidden x c⟩ ih

/-- A walk that shows nothing stays over one visible position. -/
theorem quiet {s t : V ⊕ H → Bool} {a : List (V ⊕ H → Bool)} (w : Walk (Full L) s a t) :
    seen .inl s a = [] → look .inl t = look .inl s ∧ ∃ c, a = c.map (join (look .inl s)) ∧
      Walk (L (look .inl s)) (look .inr s) c (look .inr t) := by
  induction w with
  | stop ok => exact fun _ => ⟨rfl, [], rfl, .stop ok⟩
  | @move s r t a ok m _ ih =>
    intro e
    rcases step_cases m with ⟨p, q⟩ | ⟨_, q⟩
    · rw [seen_same p] at e
      obtain ⟨u, c, k, l⟩ := ih e
      rw [p] at u k l
      refine ⟨u, look .inr r :: c, ?_, .move ok q l⟩
      rw [k, List.map_cons, ← p, join_look]
    · rw [seen_new q.ne] at e
      exact absurd e (List.cons_ne_nil _ _)

/-- Cut a walk at its first visible move. -/
theorem crossing {s t : V ⊕ H → Bool} {a : List (V ⊕ H → Bool)} (w : Walk (Full L) s a t) :
    ∀ {y w}, seen .inl s a = y :: w → OneMove (look .inl s) y ∧ ∃ c g b,
      a = c.map (join (look .inl s)) ++ join y g :: b ∧
      Walk (L (look .inl s)) (look .inr s) c g ∧ L y g ∧ Walk (Full L) (join y g) b t ∧
      seen .inl (join y g) b = w := by
  induction w with
  | stop _ => intro y w e; exact absurd e (List.cons_ne_nil _ _).symm
  | @move s r t a ok m w ih =>
    intro y u e
    rcases step_cases m with ⟨p, q⟩ | ⟨p, q⟩
    · rw [seen_same p] at e
      obtain ⟨o, c, g, b, k1, k2, k3, k4, k5⟩ := ih e
      rw [p] at o k1 k2
      refine ⟨o, look .inr r :: c, g, b, ?_, .move ok q k2, k3, k4, k5⟩
      rw [k1, List.map_cons, List.cons_append, ← p, join_look]
    · rw [seen_new q.ne] at e
      injection e with e1 e2
      subst e1
      have jr : join (look .inl r) (look .inr s) = r := by rw [← p, join_look]
      refine ⟨q, [], look Sum.inr s, a, ?_, .stop ok, ?_, ?_, ?_⟩
      · rw [jr]; rfl
      · rw [← p]; exact w.first
      · rw [jr]; exact w
      · rw [jr]; exact e2

end Machines

/-! ### Step 2. When hidden pieces keep the loops -/

/-- What the hidden pieces must satisfy.

* Over every legal position there is a hidden setting, hidden moves join any two of them, and
  hidden moves make no loops of their own.
* Over every legal move the settings that fit before and after it are joined to each other by
  hidden moves that fit before and after it, and there is at least one.
* Over every legal square some setting fits at all four corners. -/
structure Tight (R : (V → Bool) → Prop) (L : (V → Bool) → (H → Bool) → Prop) : Prop where
  fit : ∀ x h, L x h → R x
  fill : ∀ x, R x → ∃ h, L x h
  joined : ∀ x h g, L x h → L x g → ∃ a, Walk (L x) h a g
  flat : ∀ x h g a b, Walk (L x) h a g → Walk (L x) h b g → Deform (L x) h a b
  edge : ∀ x y, R x → R y → OneMove x y → ∃ h, L x h ∧ L y h
  edge_joined : ∀ x y h g, OneMove x y → L x h ∧ L y h → L x g ∧ L y g →
    ∃ a, Walk (fun k => L x k ∧ L y k) h a g
  square : ∀ x y z u i j, i ≠ j → R x → R y → R z → R u → Flip i x y → Flip j y z →
    Flip j x u → Flip i u z → ∃ h, L x h ∧ L y h ∧ L z h ∧ L u h

section Main

variable {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}

/-- The place of the first visible move can be changed at will. -/
theorem Tight.recross (T : Tight R L) {x y : V → Bool} {h g : H → Bool} {t : V ⊕ H → Bool}
    {a : List (V ⊕ H → Bool)} {c : List (H → Bool)} {w : List (V → Bool)}
    (d : Walk (L x) h c g) (ok : L y g) (k : Walk (Full L) (join x h) a t)
    (e : seen .inl (join x h) a = y :: w) :
    ∃ b, Walk (Full L) (join y g) b t ∧ seen .inl (join y g) b = w ∧
      Deform (Full L) (join x h) a (c.map (join x) ++ join y g :: b) := by
  obtain ⟨m, c', g', b', rfl, k1, k2, k3, k4⟩ := crossing k e
  have k1 : Walk (L x) h c' g' := k1
  obtain ⟨v, f⟩ := (show OneMove x y from m)
  obtain ⟨r, q⟩ := T.edge_joined x y g g' ⟨v, f⟩ ⟨d.last, ok⟩ ⟨k1.last, k2⟩
  have qx : Walk (L x) g r g' := q.mono fun _ o => o.1
  have qy : Walk (L y) g r g' := q.mono fun _ o => o.2
  refine ⟨r.map (join y) ++ b', qy.inside.append k3, (seen_inside qy b').trans k4, ?_⟩
  have h1 : Deform (Full L) (join x h) (c'.map (join x) ++ join y g' :: b')
      ((c ++ r).map (join x) ++ join y g' :: b') :=
    (T.flat x h g' _ _ k1 (d.append qx)).inside.right _
  have h2 : Deform (Full L) (join x h) (c.map (join x) ++ (r.map (join x) ++ join y g' :: b'))
      (c.map (join x) ++ join y g :: (r.map (join y) ++ b')) :=
    Deform.left d.inside (slide f q b').symm
  rw [List.map_append, List.append_assoc] at h1
  exact h1.trans h2

/-- Two walks of the machine with the same ends that show the same deform into each other. -/
theorem Tight.alike (T : Tight R L) : ∀ (w : List (V → Bool)) {x : V → Bool} {h : H → Bool}
    {t : V ⊕ H → Bool} {a b : List (V ⊕ H → Bool)}, Walk (Full L) (join x h) a t →
    Walk (Full L) (join x h) b t → seen .inl (join x h) a = w → seen .inl (join x h) b = w →
    Deform (Full L) (join x h) a b
  | [], x, h, t, a, b, k, l, e, f => by
    obtain ⟨_, c, rfl, k1⟩ := quiet k e
    obtain ⟨_, d, rfl, l1⟩ := quiet l f
    exact (T.flat x h _ c d k1 l1).inside
  | y :: w, x, h, t, a, b, k, l, e, f => by
    obtain ⟨m, c, g, a', rfl, k1, k2, k3, k4⟩ := crossing k e
    have k1 : Walk (L x) h c g := k1
    obtain ⟨b', l1, l2, l3⟩ := T.recross k1 k2 l f
    have m : OneMove x y := m
    have rest : Deform (Full L) (join x g) (join y g :: a') (join y g :: b') :=
      .cons (S := Full L) k2 (m.visible g) (T.alike w k3 l1 k4 l2)
    exact (Deform.left k1.inside rest).trans l3.symm

/-- Every walk of the puzzle can be played between any two states of the machine. -/
theorem Tight.lifts (T : Tight R L) {x y : V → Bool} {w : List (V → Bool)} (k : Walk R x w y) :
    ∀ {h g}, L x h → L y g → ∃ a, Walk (Full L) (join x h) a (join y g) ∧
      seen .inl (join x h) a = w := by
  induction k with
  | @stop x _ =>
    intro h g ok ok'
    obtain ⟨a, q⟩ := T.joined x h g ok ok'
    have s := seen_inside q []
    rw [List.append_nil] at s
    exact ⟨_, q.inside, s⟩
  | @move x y z w ok m k ih =>
    intro h g oh og
    obtain ⟨r, r1, r2⟩ := T.edge x y ok k.first m
    obtain ⟨c, q⟩ := T.joined x h r oh r1
    obtain ⟨b, k1, k2⟩ := ih r2 og
    refine ⟨c.map (join x) ++ join y r :: b, q.inside.append (.move r1 (m.visible r) k1),
      (seen_inside q _).trans ?_⟩
    rw [seen_new (e := Sum.inl) (s := join x r) (t := join y r) m.ne, k2]
    rfl

/-- Walks of the machine show walks of the puzzle. -/
theorem Tight.shows (T : Tight R L) {s t : V ⊕ H → Bool} {a : List (V ⊕ H → Bool)}
    (w : Walk (Full L) s a t) : Walk R (look .inl s) (seen .inl s a) (look .inl t) := by
  induction w with
  | stop ok => exact .stop (T.fit _ _ ok)
  | move ok m _ ih =>
    rcases step_cases m with ⟨p, _⟩ | ⟨_, q⟩
    · rw [seen_same p, ← p]; exact ih
    · rw [seen_new q.ne]; exact .move (T.fit _ _ ok) q ih

/-- A deformation in the machine shows a deformation in the puzzle. -/
theorem Tight.down (T : Tight R L) {s : V ⊕ H → Bool} {a b : List (V ⊕ H → Bool)}
    (d : Deform (Full L) s a b) : Deform R (look .inl s) (seen .inl s a) (seen .inl s b) := by
  induction d with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih =>
    rcases step_cases m with ⟨p, _⟩ | ⟨_, q⟩
    · rw [seen_same p, seen_same p, ← p]; exact ih
    · rw [seen_new q.ne, seen_new q.ne]; exact .cons (T.fit _ _ ok) q ih
  | @back s t a ok m =>
    rcases step_cases m with ⟨p, _⟩ | ⟨_, q⟩
    · rw [seen_same p, seen_same p.symm]; exact .refl _ _
    · rw [seen_new q.ne, seen_new q.ne.symm]; exact .back _ (T.fit _ _ ok) q
  | @square s t r u i j a n oy oz ou f g f' g' =>
    have hid : ∀ {i : H} {s t : V ⊕ H → Bool}, Flip (.inr i) s t → look .inl t = look .inl s :=
      fun f => funext fun v => f.2 (.inl v) (by simp)
    have vis : ∀ {v : V} {s t : V ⊕ H → Bool}, Flip (.inl v) s t →
        Flip v (look .inl s) (look .inl t) :=
      fun f => ⟨f.1, fun j n => f.2 (.inl j) fun e => n (Sum.inl.inj e)⟩
    cases i with
    | inl i =>
      have f1 := vis f
      have g1 := vis g'
      cases j with
      | inl j =>
        have f2 := vis f'
        have g2 := vis g
        rw [seen_new (OneMove.ne ⟨_, f1⟩), seen_new (OneMove.ne ⟨_, g2⟩),
          seen_new (OneMove.ne ⟨_, f2⟩), seen_new (OneMove.ne ⟨_, g1⟩)]
        exact .square _ (fun e => n (congrArg _ e)) (T.fit _ _ oy) (T.fit _ _ oz) (T.fit _ _ ou)
          f1 g2 f2 g1
      | inr j =>
        rw [seen_new (OneMove.ne ⟨_, f1⟩), seen_same (hid g), seen_same (hid f'),
          seen_new (OneMove.ne ⟨_, g1⟩), hid g]
        exact .refl _ _
    | inr i =>
      cases j with
      | inl j =>
        have f2 := vis f'
        have g2 := vis g
        rw [seen_same (hid f), seen_new (OneMove.ne ⟨_, g2⟩), seen_new (OneMove.ne ⟨_, f2⟩),
          seen_same (hid g'), hid g']
        exact .refl _ _
      | inr j =>
        rw [seen_same (hid f), seen_same (hid g), seen_same (hid f'), seen_same (hid g')]
        exact .refl _ _

/-- A deformation in the puzzle can be played in the machine. -/
theorem Tight.up (T : Tight R L) {x : V → Bool} {w w' : List (V → Bool)} (d : Deform R x w w') :
    ∀ {h t a b}, Walk (Full L) (join x h) a t → Walk (Full L) (join x h) b t →
      seen .inl (join x h) a = w → seen .inl (join x h) b = w' →
      Deform (Full L) (join x h) a b := by
  induction d with
  | refl x w => intro h t a b k l e f; exact T.alike w k l e f
  | symm _ ih => intro h t a b k l e f; exact (ih l k f e).symm
  | @trans x w1 w2 w3 d1 _ ih1 ih2 =>
    intro h t a b k l e f
    have walk : Walk R x w2 (look .inl t) := (d1.walk _).1 (e ▸ T.shows k)
    obtain ⟨c, q1, q2⟩ := T.lifts walk k.first (show L (look .inl t) (look .inr t) from k.last)
    rw [join_look] at q1
    exact (ih1 k q1 e q2).trans (ih2 q1 l q2 f)
  | @cons x y w w' _ m _ ih =>
    intro h t a b k l e f
    obtain ⟨_, c, g, a', rfl, k1, k2, k3, k4⟩ := crossing k e
    have k1 : Walk (L x) h c g := k1
    obtain ⟨b', l1, l2, l3⟩ := T.recross k1 k2 l f
    have rest : Deform (Full L) (join x g) (join y g :: a') (join y g :: b') :=
      .cons (S := Full L) k2 (m.visible g) (ih k3 l1 k4 l2)
    exact (Deform.left k1.inside rest).trans l3.symm
  | @back x y w oy m =>
    intro h t a b k l e f
    have ox := T.fit _ _ k.first
    -- choose a setting that fits before and after the move, and do both moves there
    obtain ⟨g, g1, g2⟩ := T.edge x y ox oy m
    obtain ⟨c, q⟩ := T.joined x h g k.first g1
    obtain ⟨a1, k1, k2, k3⟩ := T.recross q g2 k e
    obtain ⟨a2, l1, l2, l3⟩ := T.recross (.stop g2) g1 k1 k2
    have l3 : Deform (Full L) (join y g) a1 (join x g :: a2) := l3
    have h1 : Deform (Full L) (join x h) a (c.map (join x) ++ a2) :=
      k3.trans (Deform.left q.inside
        ((Deform.cons (S := Full L) (y := join y g) g2 (m.visible g) l3).trans
          (.back (S := Full L) (y := join y g) a2 g2 (m.visible g))))
    exact h1.trans (T.alike w (q.inside.append l1) l ((seen_inside q a2).trans l2) f)
  | @square x y z u i j w n oy oz ou f g f' g' =>
    intro h t a b k l e e'
    have ox := T.fit _ _ k.first
    -- choose a setting that fits at all four corners, and go round the square there
    obtain ⟨r, r1, r2, r3, r4⟩ := T.square x y z u i j n ox oy oz ou f g f' g'
    obtain ⟨c, q⟩ := T.joined x h r k.first r1
    obtain ⟨a1, k1, k2, k3⟩ := T.recross q r2 k e
    obtain ⟨a2, l1, l2, l3⟩ := T.recross (.stop r2) r3 k1 k2
    have l3 : Deform (Full L) (join y r) a1 (join z r :: a2) := l3
    have h1 : Deform (Full L) (join x h) a (c.map (join x) ++ join u r :: join z r :: a2) :=
      k3.trans (Deform.left q.inside
        ((Deform.cons (S := Full L) (y := join y r) r2 (OneMove.visible r ⟨i, f⟩) l3).trans
          (.square (S := Full L) (y := join y r) (z := join z r) (u := join u r) (i := .inl i)
            (j := .inl j) a2 (fun e => n (Sum.inl.inj e)) r2 r3 r4 (f.visible r) (g.visible r)
            (f'.visible r) (g'.visible r))))
    have way : Walk (Full L) (join x r) (join u r :: join z r :: a2) t :=
      .move (S := Full L) r1 (OneMove.visible r ⟨j, f'⟩)
        (.move (S := Full L) r4 (OneMove.visible r ⟨i, g'⟩) l1)
    refine h1.trans (T.alike _ (q.inside.append way) l ((seen_inside q _).trans ?_) e')
    rw [seen_new (e := Sum.inl) (s := join x r) (t := join u r) (OneMove.ne ⟨_, f'⟩),
      seen_new (e := Sum.inl) (s := join u r) (t := join z r) (OneMove.ne ⟨_, g'⟩), l2]
    rfl

/-- **The same loops.** If the hidden pieces are tight, then every walk of the puzzle can be
played between any two states of the machine, and two walks of the machine with the same ends
deform into each other exactly when the walks that they show do. -/
theorem same_loops (T : Tight R L) : SameLoops Sum.inl R (Full L) where
  fit _ ok := T.fit _ _ ok
  fill x ok := by
    obtain ⟨h, k⟩ := T.fill x ok
    exact ⟨join x h, k, rfl⟩
  play w := T.shows w
  lift {s t w} hs ht k := by
    obtain ⟨a, k1, k2⟩ := T.lifts k hs ht
    rw [join_look] at k1 k2
    rw [join_look] at k1
    exact ⟨a, k1, k2⟩
  loops {s t a b} h k := by
    refine ⟨T.down, fun d => ?_⟩
    have up := T.up d (h := look .inr s) (t := t) (a := a) (b := b)
    rw [join_look] at up
    exact up h k rfl rfl

end Main

/-! ### Rules, and hidden pieces that point at a block that holds -/

/-- Block `k` of rule `j` holds at `x` when one of its literals is true. The literal `(v, b)`
asks for the piece `v` to be in the place `b`. -/
def Holds (rule : J → K → List (V × Bool)) (x : V → Bool) (j : J) (k : K) : Prop :=
  ∃ l, l ∈ rule j k ∧ x l.1 = l.2

/-- The puzzle written by the rules. In every rule some block holds. -/
def Written (rule : J → K → List (V × Bool)) (x : V → Bool) : Prop :=
  ∀ j, ∃ k, Holds rule x j k

/-- No rule asks for both places of one piece. Such a rule would say nothing. -/
def Sharp (rule : J → K → List (V × Bool)) : Prop :=
  ∀ j v k k', (v, true) ∈ rule j k → (v, false) ∉ rule j k'

theorem bool_eq {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

section Rules

variable {rule : J → K → List (V × Bool)} {x y z u : V → Bool}

theorem Sharp.spare (S : Sharp rule) (j : J) (v : V) : ∃ b, ∀ k, (v, b) ∉ rule j k := by
  by_cases h : ∃ k, (v, true) ∈ rule j k
  · obtain ⟨k, h⟩ := h
    exact ⟨false, fun k' => S j v k k' h⟩
  · exact ⟨true, fun k h' => h ⟨k, h'⟩⟩

/-- Let the pieces in `F` stand where the rule does not ask for them. Then a block that holds
does not need them, so it still holds when they move. -/
theorem still {F : V → Prop} (ok : Written rule x) (j : J)
    (f : ∀ v, F v → ∀ k, (v, x v) ∉ rule j k) :
    ∃ k, ∀ y, (∀ v, ¬ F v → y v = x v) → Holds rule y j k := by
  obtain ⟨k, l, hl, e⟩ := ok j
  refine ⟨k, fun y h => ⟨l, hl, ?_⟩⟩
  rw [h l.1 fun m => f l.1 m k (by rw [e]; exact hl), e]

/-- One block of each rule holds before and after a legal move. -/
theorem common_edge (S : Sharp rule) (hx : Written rule x) (hy : Written rule y)
    (m : OneMove x y) (j : J) : ∃ k, Holds rule x j k ∧ Holds rule y j k := by
  obtain ⟨v, n, o⟩ := m
  obtain ⟨b, hb⟩ := S.spare j v
  by_cases h : x v = b
  · obtain ⟨k, hk⟩ := still (F := fun u => u = v) hx j fun u e k => by rw [e, h]; exact hb k
    exact ⟨k, hk x fun _ _ => rfl, hk y fun u e => o u e⟩
  · have h' : y v = b := bool_eq n fun e => h e.symm
    obtain ⟨k, hk⟩ := still (F := fun u => u = v) hy j fun u e k => by rw [e, h']; exact hb k
    exact ⟨k, hk x fun u e => (o u e).symm, hk y fun _ _ => rfl⟩

/-- One block of each rule holds at all four corners of a legal square. -/
theorem common_square (S : Sharp rule) {i j : V} (n : i ≠ j) (hx : Written rule x)
    (hy : Written rule y) (hz : Written rule z) (hu : Written rule u) (f : Flip i x y)
    (g : Flip j y z) (f' : Flip j x u) (r : J) :
    ∃ k, Holds rule x r k ∧ Holds rule y r k ∧ Holds rule z r k ∧ Holds rule u r k := by
  obtain ⟨b, hb⟩ := S.spare r i
  obtain ⟨c, hc⟩ := S.spare r j
  have ji : j ≠ i := fun e => n e.symm
  -- at some corner both moving pieces stand where the rule does not ask for them
  have corner : ∃ p, Written rule p ∧ p i = b ∧ p j = c ∧ ∀ v, v ≠ i → v ≠ j → p v = x v := by
    by_cases h1 : x i = b
    · by_cases h2 : x j = c
      · exact ⟨x, hx, h1, h2, fun _ _ _ => rfl⟩
      · exact ⟨u, hu, (f'.2 i n).trans h1, bool_eq f'.1 fun e => h2 e.symm,
          fun v _ hj => f'.2 v hj⟩
    · have yi : y i = b := bool_eq f.1 fun e => h1 e.symm
      by_cases h2 : x j = c
      · exact ⟨y, hy, yi, (f.2 j ji).trans h2, fun v hi _ => f.2 v hi⟩
      · exact ⟨z, hz, (g.2 i n).trans yi, bool_eq g.1 fun e => h2 ((f.2 j ji).symm.trans e.symm),
          fun v hi hj => (g.2 v hj).trans (f.2 v hi)⟩
  obtain ⟨p, hp, ei, ej, q⟩ := corner
  obtain ⟨k, hk⟩ := still (F := fun v => v = i ∨ v = j) hp r (by
    intro v h k
    rcases h with e | e
    · rw [e, ei]; exact hb k
    · rw [e, ej]; exact hc k)
  refine ⟨k, hk x fun v h => ?_, hk y fun v h => ?_, hk z fun v h => ?_, hk u fun v h => ?_⟩
  all_goals
    have hi : v ≠ i := fun e => h (.inl e)
    have hj : v ≠ j := fun e => h (.inr e)
  · exact (q v hi hj).symm
  · exact (f.2 v hi).trans (q v hi hj).symm
  · exact ((g.2 v hj).trans (f.2 v hi)).trans (q v hi hj).symm
  · exact (f'.2 v hj).trans (q v hi hj).symm

end Rules

/-- Hidden pieces that point at a block that holds, for every rule. `T j k` says that block `k`
of rule `j` holds. `ok T h` says that the hidden setting `h` is allowed then. -/
structure Pointer (ok : (J → K → Prop) → (H → Bool) → Prop) : Prop where
  fit : ∀ T h, ok T h → ∀ j, ∃ k, T j k
  fill : ∀ T : J → K → Prop, (∀ j, ∃ k, T j k) → ∃ h, ok T h
  joined : ∀ T h g, ok T h → ok T g → ∃ a, Walk (ok T) h a g
  major : ∀ T, Major (ok T)
  both : ∀ T U h, ok (fun j k => T j k ∧ U j k) h ↔ ok T h ∧ ok U h

/-- Hidden pieces of this kind are tight. -/
theorem Pointer.tight [Listed H] {ok : (J → K → Prop) → (H → Bool) → Prop} (P : Pointer ok)
    {rule : J → K → List (V × Bool)} (S : Sharp rule) :
    Tight (Written rule) fun x => ok (Holds rule x) where
  fit _ h := P.fit _ h
  fill _ := P.fill _
  joined _ := P.joined _
  flat _ _ _ _ _ k l := no_loops (P.major _) k l
  edge x y hx hy m := by
    obtain ⟨h, k⟩ := P.fill _ (common_edge S hx hy m)
    exact ⟨h, (P.both _ _ h).1 k⟩
  edge_joined x y h g _ a b := by
    obtain ⟨c, w⟩ := P.joined _ h g ((P.both _ _ h).2 a) ((P.both _ _ g).2 b)
    exact ⟨c, w.mono fun k => (P.both _ _ k).1⟩
  square x y z u i j n hx hy hz hu f g f' _ := by
    obtain ⟨h, k⟩ := P.fill _ (common_square S n hx hy hz hu f g f')
    have k1 := (P.both _ _ h).1 k
    have k2 := (P.both _ _ h).1 k1.2
    exact ⟨h, k1.1, k2.1, (P.both _ _ h).1 k2.2⟩

/-! ### Joining hidden settings by short walks -/

theorem gap_comm (o y : I → Bool) : ∀ l, gap o y l = gap y o l
  | [] => rfl
  | i :: l => by simp only [gap, gap_comm o y l, eq_comm (a := y i)]

/-- Let one of any two different members of `S` have a legal move toward the other. Then walks
in `S` join all its members. -/
theorem reach [Listed H] {S : (H → Bool) → Prop}
    (step : ∀ h g, S h → S g → h ≠ g → ∃ i k, h i ≠ g i ∧ S k ∧ (Flip i h k ∨ Flip i g k)) :
    ∀ (n : Nat) (h g : H → Bool), gap h g Listed.all < n → S h → S g → ∃ a, Walk S h a g
  | 0, _, _, lt, _, _ => absurd lt (Nat.not_lt_zero _)
  | n + 1, h, g, lt, hh, hg => by
    by_cases e : h = g
    · exact ⟨[], e ▸ .stop hh⟩
    · obtain ⟨i, k, d, s, f | f⟩ := step h g hh hg e
      · have ki : k i = g i := bool_eq f.1 fun z => d z.symm
        have less : gap g k Listed.all < gap g h Listed.all := by
          refine gap_lt (i := i) (fun j => ?_) ki d _ (Listed.complete i)
          by_cases ji : j = i
          · rw [ji]; exact Or.inl ki
          · exact Or.inr (f.2 j ji)
        rw [gap_comm g k, gap_comm g h] at less
        obtain ⟨a, w⟩ := reach step n k g (by omega) s hg
        exact ⟨k :: a, .move hh ⟨i, f⟩ w⟩
      · have ki : k i = h i := bool_eq f.1 d
        have less : gap h k Listed.all < gap h g Listed.all := by
          refine gap_lt (i := i) (fun j => ?_) ki (fun z => d z.symm) _ (Listed.complete i)
          by_cases ji : j = i
          · rw [ji]; exact Or.inl ki
          · exact Or.inr (f.2 j ji)
        obtain ⟨a, w⟩ := reach step n h k (by omega) hh s
        exact ⟨a ++ [g], w.append (.move s ⟨i, f.symm⟩ (.stop hg))⟩

open Classical in
/-- The hidden setting `h` with the piece `i` put in the place `b`. -/
noncomputable def put (h : H → Bool) (i : H) (b : Bool) : H → Bool :=
  fun j => if j = i then b else h j

theorem put_same (h : H → Bool) (i : H) (b : Bool) : put h i b i = b := if_pos rfl

theorem put_other (h : H → Bool) {i j : H} (b : Bool) (n : j ≠ i) : put h i b j = h j := if_neg n

theorem put_flip {h : H → Bool} {i : H} {b : Bool} (n : b ≠ h i) : Flip i h (put h i b) :=
  ⟨by rw [put_same]; exact n, fun _ k => put_other h b k⟩

theorem differ {h g : H → Bool} (n : h ≠ g) : ∃ i, h i ≠ g i :=
  Classical.byContradiction fun no => n (funext fun i =>
    Classical.byContradiction fun k => no ⟨i, k⟩)

instance : Listed Bool := ⟨[false, true], fun a => by cases a <;> simp⟩

instance [Listed J] [Listed K] : Listed (J × K) where
  all := (Listed.all : List J).bind fun j => (Listed.all : List K).map fun k => (j, k)
  complete := fun (j, k) =>
    List.mem_bind.2 ⟨j, Listed.complete j, List.mem_map.2 ⟨k, Listed.complete k, rfl⟩⟩

/-! ### Step 3. Rods

Every rule names three literals and gets one rod. A rod has two hidden bits, so it has four
places. In each place it stands for one literal of its rule, and it can only be there when that
literal is true. So each condition is about one rod and one visible piece. -/

/-- The number of the literal for which a rod in the place `(p, q)` stands. -/
def pick (p q : Bool) : Fin 3 := if q then 2 else if p then 1 else 0

/-- Every rod stands for a literal that is true. -/
def Aim (T : Q → Fin 3 → Prop) (h : Q × Bool → Bool) : Prop :=
  ∀ r, T r (pick (h (r, false)) (h (r, true)))

theorem aim_put {T : Q → Fin 3 → Prop} {h : Q × Bool → Bool} (ok : Aim T h) (r : Q) (c b : Bool)
    (t : T r (pick (put h (r, c) b (r, false)) (put h (r, c) b (r, true)))) :
    Aim T (put h (r, c) b) := by
  intro s
  by_cases e : s = r
  · rw [e]; exact t
  · rw [put_other h b fun z => e (congrArg Prod.fst z),
      put_other h b fun z => e (congrArg Prod.fst z)]
    exact ok s

theorem rod_pointer [Listed Q] : Pointer (Aim : (Q → Fin 3 → Prop) → (Q × Bool → Bool) → Prop) where
  fit _ _ ok r := ⟨_, ok r⟩
  fill T some := by
    have spot : ∀ r, ∃ w : Bool × Bool, T r (pick w.1 w.2) := by
      intro r
      obtain ⟨k, t⟩ := some r
      match k, t with
      | 0, t => exact ⟨(false, false), t⟩
      | 1, t => exact ⟨(true, false), t⟩
      | 2, t => exact ⟨(false, true), t⟩
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice spot
    exact ⟨fun | (r, false) => (w r).1 | (r, true) => (w r).2, hw⟩
  joined T h g hh hg := by
    refine reach ?_ _ h g (Nat.lt_succ_self _) hh hg
    clear hh hg h g
    intro h g hh hg n
    obtain ⟨⟨r, c⟩, n⟩ := differ n
    by_cases q : h (r, true) = g (r, true)
    · -- the rods agree in `q`, so they differ in `p`, and `p` can move at once
      cases c with
      | true => exact absurd q n
      | false =>
        refine ⟨(r, false), put h (r, false) (g (r, false)), n, aim_put hh r _ _ ?_,
          .inl (put_flip fun z => n z.symm)⟩
        rw [put_same, put_other h _ (by simp), q]
        exact hg r
    · -- one of the rods has `q = 1`, so literal 2 is true and the other rod can go there
      cases e : g (r, true) with
      | true =>
        have two := hg r
        rw [e] at two q
        refine ⟨(r, true), put h (r, true) true, by rw [e]; exact q, aim_put hh r _ _ ?_,
          .inl (put_flip fun z => q z.symm)⟩
        rw [put_same]
        exact two
      | false =>
        rw [e] at q
        have q' : h (r, true) = true := by revert q; cases h (r, true) <;> simp
        have two := hh r
        rw [q'] at two
        refine ⟨(r, true), put g (r, true) true, by rw [e]; exact q, aim_put hg r _ _ ?_,
          .inr (put_flip (by rw [e]; simp))⟩
        rw [put_same]
        exact two
  major T := pairs_major (fun r a b => T r (pick a b)) (fun r => (r, false)) fun r => (r, true)
  both _ _ _ := ⟨fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩, fun h r => ⟨h.1 r, h.2 r⟩⟩

/-- The rod machine for the rules `G`. Every rod stands for a literal that is true. -/
def Rods (G : Q → Fin 3 → V × Bool) (x : V → Bool) (h : Q × Bool → Bool) : Prop :=
  ∀ r, x (G r (pick (h (r, false)) (h (r, true)))).1 = (G r (pick (h (r, false)) (h (r, true)))).2

/-- **Rods keep the loops.** Let every rule name three literals, and let no rule ask for both
places of one piece. Then the rod machine has the same solutions and the same loops as the
puzzle that the rules write. -/
theorem rods_keep_loops [Listed Q] (G : Q → Fin 3 → V × Bool)
    (sharp : ∀ r k k', (G r k).1 = (G r k').1 → (G r k).2 = (G r k').2) :
    SameLoops Sum.inl (fun x => ∀ r, ∃ k, x (G r k).1 = (G r k).2) (Full (Rods G)) := by
  have S : Sharp fun r k => [G r k] := by
    intro r v k k' h h'
    have e := List.mem_singleton.1 h
    have e' := List.mem_singleton.1 h'
    have := sharp r k k' (by rw [← e, ← e'])
    rw [← e, ← e'] at this
    exact Bool.noConfusion this
  have same : ∀ x r k, Holds (fun r k => [G r k]) x r k = (x (G r k).1 = (G r k).2) :=
    fun x r k => propext ⟨fun ⟨l, m, e⟩ => by rw [List.mem_singleton.1 m] at e; exact e,
      fun e => ⟨_, List.mem_singleton.2 rfl, e⟩⟩
  have puzzle : Written (fun r k => [G r k]) = fun x => ∀ r, ∃ k, x (G r k).1 = (G r k).2 := by
    funext x; simp only [Written, same]
  have machine : (fun x => Aim (Holds (fun r k => [G r k]) x)) = Rods G := by
    funext x h; simp only [Aim, Rods, same]
  exact puzzle ▸ machine ▸ same_loops (rod_pointer.tight S)

/-! ### Step 4. Splitting a long rule

Cut a long rule into `m + 1` blocks. Hidden pieces `z 0, ..., z (m - 1)` link the blocks.
The short rules are

    block 0 or z 0,   not z 0 or block 1 or z 1,   ...,   not z (m - 1) or block m.

Each of them names at most two hidden pieces. -/

/-- The links of one rule read as signals. Signal 0 is always on, signal `k + 1` is the hidden
piece `k`, and every signal after the last hidden piece is off. -/
def on {m : Nat} (z : Fin m → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => if h : k < m then z ⟨k, h⟩ else false

/-- If signal `k` is on, then block `k` holds or signal `k + 1` is on. -/
def Chain {m : Nat} (T : J → Fin (m + 1) → Prop) (z : J × Fin m → Bool) : Prop :=
  ∀ j (k : Fin (m + 1)), on (fun i => z (j, i)) k.val = true →
    T j k ∨ on (fun i => z (j, i)) (k.val + 1) = true

section Chains

variable {m : Nat} {T : J → Fin (m + 1) → Prop}

theorem on_end (z : Fin m → Bool) {k : Nat} (h : m < k) : on z k = false := by
  cases k with
  | zero => omega
  | succ k => exact dif_neg (by omega)

theorem on_maj (x y z : Fin m → Bool) (k : Nat) :
    on (fun i => maj (x i) (y i) (z i)) k = maj (on x k) (on y k) (on z k) := by
  cases k with
  | zero => rfl
  | succ k =>
    by_cases h : k < m
    · simp only [on, dif_pos h]
    · simp only [on, dif_neg h]; rfl

/-- Going along two different rows of signals, there is a last place where they differ. -/
theorem last_difference (x y : Fin m → Bool) : ∀ (d k : Nat), k + d = m + 1 → on x k ≠ on y k →
    ∃ i, on x i ≠ on y i ∧ on x (i + 1) = on y (i + 1)
  | 0, k, e, n => absurd ((on_end x (by omega)).trans (on_end y (by omega)).symm) n
  | d + 1, k, e, n => by
    by_cases q : on x (k + 1) = on y (k + 1)
    · exact ⟨k, n, q⟩
    · exact last_difference x y d (k + 1) (by omega) q

theorem on_put (h : J × Fin m → Bool) (j : J) (e : Fin m) (k : Nat) :
    on (fun i => put h (j, e) true (j, i)) k =
      if k = e.val + 1 then true else on (fun i => h (j, i)) k := by
  cases k with
  | zero => rfl
  | succ k =>
    by_cases q : k < m
    · simp only [on, dif_pos q]
      by_cases ke : k = e.val
      · subst ke
        rw [if_pos rfl]; exact put_same _ _ _
      · rw [if_neg (by omega)]
        exact put_other _ _ fun z => ke (congrArg (fun w => w.2.val) z)
    · have := e.isLt
      simp only [on, dif_neg q]
      rw [if_neg (by omega)]

/-- A link can be switched on when it is on in another allowed setting that agrees with this one
in the next signal. -/
theorem switch_on {h g : J × Fin m → Bool} (hh : Chain T h) (hg : Chain T g) (j : J) (e : Fin m)
    (now : on (fun i => g (j, i)) (e.val + 1) = true)
    (next : on (fun i => h (j, i)) (e.val + 1 + 1) = on (fun i => g (j, i)) (e.val + 1 + 1)) :
    Chain T (put h (j, e) true) := by
  intro r k o
  by_cases rj : r = j
  · subst rj
    rw [on_put] at o ⊢
    by_cases k1 : k.val = e.val + 1
    · rw [k1, if_neg (by omega), next]
      have := hg r k
      rw [k1] at this
      exact this now
    · rw [if_neg k1] at o
      by_cases k2 : k.val + 1 = e.val + 1
      · rw [if_pos k2]; exact Or.inr rfl
      · rw [if_neg k2]; exact hh r k o
  · have row : (fun i => put h (j, e) true (r, i)) = fun i => h (r, i) :=
      funext fun i => put_other h true fun z => rj (congrArg Prod.fst z)
    rw [row] at o ⊢
    exact hh r k o

theorem chain_pointer [Listed J] [Listed (Fin m)] :
    Pointer (Chain : (J → Fin (m + 1) → Prop) → (J × Fin m → Bool) → Prop) where
  fit T h ok j := by
    refine Classical.byContradiction fun no => ?_
    -- without a block that holds all signals would be on, also the last one
    have all : ∀ k, k ≤ m + 1 → on (fun i => h (j, i)) k = true := by
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro le
        rcases ok j ⟨k, by omega⟩ (ih (by omega)) with t | t
        · exact absurd ⟨_, t⟩ no
        · exact t
    have last := all (m + 1) (Nat.le_refl _)
    rw [on_end _ (Nat.lt_succ_self m)] at last
    exact Bool.noConfusion last
  fill T some := by
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice some
    refine ⟨fun (j, i) => decide (i.val < (f j).val), ?_⟩
    -- signal `k` is on up to the chosen block
    have up : ∀ j k, on (fun i : Fin m => decide (i.val < (f j).val)) k = true ↔
        k ≤ (f j).val := by
      intro j k
      have := (f j).isLt
      cases k with
      | zero => simp [on]
      | succ k =>
        by_cases q : k < m
        · simp only [on, dif_pos q, decide_eq_true_eq]; omega
        · simp only [on, dif_neg q]
          constructor
          · intro z; exact Bool.noConfusion z
          · intro z; omega
    intro j k o
    have le := (up j k.val).1 o
    by_cases e : k.val = (f j).val
    · rw [Fin.ext e]; exact Or.inl (hf j)
    · exact Or.inr ((up j (k.val + 1)).2 (by omega))
  joined T h g hh hg := by
    refine reach ?_ _ h g (Nat.lt_succ_self _) hh hg
    clear hh hg h g
    intro h g hh hg n
    obtain ⟨⟨j, c⟩, n⟩ := differ n
    have lt := c.isLt
    have start : on (fun i => h (j, i)) (c.val + 1) ≠ on (fun i => g (j, i)) (c.val + 1) := by
      simp only [on, dif_pos lt]; exact n
    obtain ⟨i, d, next⟩ := last_difference _ _ (m - c.val) (c.val + 1) (by omega) start
    cases i with
    | zero => exact absurd rfl d
    | succ e =>
      have em : e < m := Classical.byContradiction fun no =>
        d ((on_end _ (by omega)).trans (on_end _ (by omega)).symm)
      have here : ∀ z : J × Fin m → Bool, on (fun i => z (j, i)) (e + 1) = z (j, ⟨e, em⟩) :=
        fun z => dif_pos em
      have d' : h (j, ⟨e, em⟩) ≠ g (j, ⟨e, em⟩) := by rw [← here h, ← here g]; exact d
      refine ⟨(j, ⟨e, em⟩), ?_⟩
      cases q : g (j, ⟨e, em⟩) with
      | true =>
        rw [q] at d'
        exact ⟨_, d', switch_on hh hg j ⟨e, em⟩ ((here g).trans q) next,
          .inl (put_flip fun z => d' z.symm)⟩
      | false =>
        rw [q] at d'
        have q' : h (j, ⟨e, em⟩) = true := by revert d'; cases h (j, ⟨e, em⟩) <;> simp
        exact ⟨_, d', switch_on hg hh j ⟨e, em⟩ ((here h).trans q') next.symm,
          .inr (put_flip (by rw [q]; simp))⟩
  major T := by
    intro x y z hx hy hz j k
    rw [on_maj (fun i => x (j, i)) (fun i => y (j, i)) fun i => z (j, i),
      on_maj (fun i => x (j, i)) (fun i => y (j, i)) fun i => z (j, i)]
    exact maj_pair (C := fun a b => a = true → T j k ∨ b = true) (hx j k) (hy j k) (hz j k)
  both T U z := by
    refine ⟨fun h => ⟨fun j k o => (h j k o).imp And.left id,
      fun j k o => (h j k o).imp And.right id⟩, fun h j k o => ?_⟩
    rcases h.1 j k o with t | t
    · rcases h.2 j k o with u | u
      · exact Or.inl ⟨t, u⟩
      · exact Or.inr u
    · exact Or.inr t

end Chains

/-- All numbers below `n`. -/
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

instance {n : Nat} : Listed (Fin n) := ⟨fins n, fins_complete n⟩

/-- **Splitting keeps the loops.** Let no rule ask for both places of one piece. Link the blocks
of every rule by a chain of hidden pieces. The new machine has the same solutions and the same
loops as the puzzle that the long rules write. -/
theorem split_keeps_loops [Listed J] {m : Nat} (rule : J → Fin (m + 1) → List (V × Bool))
    (S : Sharp rule) : SameLoops Sum.inl (Written rule) (Full fun x => Chain (Holds rule x)) :=
  same_loops (chain_pointer.tight S)

/-! ### Step 5. Every puzzle

Let `R` be any set of legal positions of `n` pieces. Every illegal position `p` gives one long
rule: some piece is not where `p` has it. Cut this rule into `n + 2` blocks. The first and the
last block are empty, and block `k + 1` holds the literal of piece `k`. Then every short rule
has at most three literals, and it gets one rod. -/

/-- The illegal positions. -/
abbrev Bad {n : Nat} (R : (Fin n → Bool) → Prop) : Type := {p : Fin n → Bool // ¬ R p}

/-- Every position of `n` pieces. -/
def positions : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => i.elim0]
  | n + 1 => (positions n).bind fun p =>
      [fun i => Fin.cases (motive := fun _ => Bool) false p i,
       fun i => Fin.cases (motive := fun _ => Bool) true p i]

theorem positions_complete : ∀ (n : Nat) (p : Fin n → Bool), p ∈ positions n
  | 0, p => by
    have e : p = fun i => i.elim0 := funext fun i => i.elim0
    rw [e]
    exact List.mem_cons_self _ _
  | n + 1, p => by
    refine List.mem_bind.2 ⟨fun i => p i.succ, positions_complete n _, ?_⟩
    have e : p = fun i => Fin.cases (motive := fun _ => Bool) (p 0) (fun i => p i.succ) i := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    cases h : p 0 with
    | false => rw [h] at e; rw [e]; exact List.mem_cons_self _ _
    | true =>
      rw [h] at e; rw [e]
      exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)

open Classical in
noncomputable instance {n : Nat} (R : (Fin n → Bool) → Prop) : Listed (Bad R) where
  all := (positions n).filterMap fun p => if h : R p then none else some ⟨p, h⟩
  complete := fun ⟨p, h⟩ =>
    List.mem_filterMap.2 ⟨p, positions_complete n p, dif_neg h⟩

section Every

variable {n : Nat} {R : (Fin n → Bool) → Prop}

/-- The blocks of the long rule against the position `p`. -/
def against (p : Fin n → Bool) : Fin (n + 2) → List (Fin n × Bool)
  | ⟨0, _⟩ => []
  | ⟨k + 1, _⟩ => if h : k < n then [(⟨k, h⟩, !p ⟨k, h⟩)] else []

theorem against_mem {p : Fin n → Bool} {k : Fin (n + 2)} {l : Fin n × Bool}
    (h : l ∈ against p k) : l.2 = !p l.1 := by
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => exact absurd h (List.not_mem_nil _)
  | succ k =>
    by_cases q : k < n
    · simp only [against, dif_pos q, List.mem_singleton] at h
      rw [h]
    · simp only [against, dif_neg q] at h
      exact absurd h (List.not_mem_nil _)

theorem against_sharp : Sharp fun p : Bad R => against p.1 := by
  intro p v k k' h h'
  have a := against_mem h
  have b := against_mem h'
  rw [← a] at b
  exact Bool.noConfusion b

/-- The long rules against all illegal positions write the puzzle. -/
theorem against_written (x : Fin n → Bool) :
    Written (fun p : Bad R => against p.1) x ↔ R x := by
  constructor
  · intro h
    refine Classical.byContradiction fun no => ?_
    obtain ⟨k, l, m, e⟩ := h ⟨x, no⟩
    have f : l.2 = !x l.1 := against_mem m
    rw [e] at f
    revert f
    cases l.2 <;> simp
  · intro ok p
    obtain ⟨i, d⟩ := differ fun e : x = p.1 => p.2 (e ▸ ok)
    refine ⟨⟨i.val + 1, by omega⟩, (i, !p.1 i), ?_, ?_⟩
    · simp only [against, dif_pos i.isLt, List.mem_singleton]
    · show x i = !p.1 i
      revert d
      cases x i <;> cases p.1 i <;> simp

/-- The three literals for which the rod `(p, k)` can stand. They name links of the rule against
`p` and at most one piece of the puzzle. -/
def literal : Bad R × Fin (n + 2) → Fin 3 → (Fin n ⊕ Bad R × Fin (n + 1)) × Bool
  | (p, ⟨0, _⟩) => fun _ => (.inr (p, ⟨0, Nat.succ_pos n⟩), true)
  | (p, ⟨k + 1, _⟩) =>
    if h : k < n then fun
      | 0 => (.inr (p, ⟨k, Nat.lt_succ_of_lt h⟩), false)
      | 1 => (.inl ⟨k, h⟩, !p.1 ⟨k, h⟩)
      | 2 => (.inr (p, ⟨k + 1, Nat.succ_lt_succ h⟩), true)
    else fun _ => (.inr (p, ⟨n, Nat.lt_succ_self n⟩), false)

theorem three {P : Fin 3 → Prop} : (∃ t, P t) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · intro ⟨t, h⟩
    match t, h with
    | 0, h => exact Or.inl h
    | 1, h => exact Or.inr (Or.inl h)
    | 2, h => exact Or.inr (Or.inr h)
  · intro h
    rcases h with h | h | h <;> exact ⟨_, h⟩

theorem literal_sharp (r : Bad R × Fin (n + 2)) (t t' : Fin 3)
    (e : (literal r t).1 = (literal r t').1) : (literal r t).2 = (literal r t').2 := by
  obtain ⟨p, k, hk⟩ := r
  cases k with
  | zero => rfl
  | succ k =>
    by_cases h : k < n
    · simp only [literal, dif_pos h] at e ⊢
      match t, t' with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 2, 2 => rfl
      | 0, 1 => simp at e
      | 1, 0 => simp at e
      | 1, 2 => simp at e
      | 2, 1 => simp at e
      | 0, 2 => simp at e
      | 2, 0 => simp at e
    · simp only [literal, dif_neg h]

/-- The short rules, written with three literals each, say the same as the chains. -/
theorem literal_chain (s : Fin n ⊕ Bad R × Fin (n + 1) → Bool) :
    (∀ r, ∃ t, s (literal r t).1 = (literal r t).2) ↔
      Full (fun x => Chain (Holds (fun p : Bad R => against p.1) x)) s := by
  have one : ∀ (p : Bad R) (k : Fin (n + 2)),
      (∃ t, s (literal (p, k) t).1 = (literal (p, k) t).2) ↔
        (on (fun i => look .inr s (p, i)) k.val = true →
          Holds (fun p : Bad R => against p.1) (look .inl s) p k ∨
            on (fun i => look .inr s (p, i)) (k.val + 1) = true) := by
    intro p ⟨k, hk⟩
    rw [three]
    cases k with
    | zero =>
      simp only [literal, on, Holds, against, look, or_self, dif_pos (Nat.succ_pos n)]
      simp
    | succ k =>
      by_cases h : k < n
      · simp only [literal, on, Holds, against, look, dif_pos h, dif_pos (Nat.lt_succ_of_lt h),
          dif_pos (Nat.succ_lt_succ h)]
        cases s (.inr (p, ⟨k, Nat.lt_succ_of_lt h⟩)) <;> simp
      · have e : k = n := by omega
        subst e
        simp only [literal, on, Holds, against, look, dif_neg h, dif_pos (Nat.lt_succ_self k),
          dif_neg (Nat.lt_irrefl (k + 1))]
        simp
  exact ⟨fun h p k => (one p k).1 (h (p, k)), fun h r => (one r.1 r.2).2 (h r.1 r.2)⟩

end Every

/-- **Every puzzle keeps its loops.** Let `R` be any set of legal positions of `n` pieces. There
is a machine of plates and rods that has the same solutions and the same loops. It has the `n`
plates of the puzzle, `n + 1` hidden plates and `n + 2` rods for each illegal position. A plate
has two places and a rod has two bits, so four places. Each condition is about one plate and one
rod. -/
theorem every_puzzle_keeps_loops {n : Nat} (R : (Fin n → Bool) → Prop) :
    ∃ fits : Fin n ⊕ Bad R × Fin (n + 1) → Bad R × Fin (n + 2) → Bool → Bool → Bool → Prop,
      SameLoops (fun i => Sum.inl (Sum.inl i)) R fun s =>
        ∀ plate rod,
          fits plate rod (s (.inl plate)) (s (.inr (rod, false))) (s (.inr (rod, true))) := by
  refine ⟨fun plate rod b p q => (literal rod (pick p q)).1 = plate →
    b = (literal rod (pick p q)).2, ?_⟩
  have long := split_keeps_loops (fun p : Bad R => against p.1) against_sharp
  have rods := rods_keep_loops (literal (R := R)) literal_sharp
  have e1 : Written (fun p : Bad R => against p.1) = R :=
    funext fun x => propext (against_written x)
  have e2 : (fun s => ∀ r, ∃ t, s (literal (R := R) r t).1 = (literal r t).2) =
      Full fun x => Chain (Holds (fun p : Bad R => against p.1) x) :=
    funext fun s => propext (literal_chain s)
  rw [e1] at long
  rw [e2] at rods
  have all := long.comp rods
  have e3 : Full (Rods (literal (R := R))) = fun s => ∀ plate rod,
      (literal rod (pick (s (.inr (rod, false))) (s (.inr (rod, true))))).1 = plate →
        s (.inl plate) = (literal rod (pick (s (.inr (rod, false))) (s (.inr (rod, true))))).2 :=
    funext fun s => propext ⟨fun h plate rod e => e ▸ h rod, fun h rod => h _ rod rfl⟩
  rw [e3] at all
  exact all

/-! ### Two places are not enough

A rod has four places. Suppose that every part of a machine has only two places and every
condition is about two parts. By step 1 this machine has no loops, so it can only serve a puzzle
without loops. Three pieces that are never all in the same place are a puzzle with a loop. The six
legal positions form a ring, and no square of the ring is legal. -/

/-- A machine without loops only serves puzzles without loops. -/
theorem two_places_lose_loops [Listed I] {e : V → I} {R : (V → Bool) → Prop}
    {S : (I → Bool) → Prop} (M : Major S) (A : SameLoops e R S) {x y : V → Bool}
    {a b : List (V → Bool)} (h : Walk R x a y) (k : Walk R x b y) : Deform R x a b := by
  obtain ⟨s, hs, rfl⟩ := A.fill x h.first
  obtain ⟨t, ht, rfl⟩ := A.fill y h.last
  obtain ⟨a', ha, rfl⟩ := A.lift hs ht h
  obtain ⟨b', hb, rfl⟩ := A.lift hs ht k
  exact (A.loops ha hb).1 (no_loops M ha hb)

/-- Three pieces that are never all in the same place. -/
def Mixed (x : Fin 3 → Bool) : Prop := ¬ (x 0 = x 1 ∧ x 1 = x 2)

theorem third : ∀ {i j : Fin 3}, i ≠ j →
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ x, Mixed x → ¬ (x i = x k ∧ x j = x k)
  | 0, 0, n | 1, 1, n | 2, 2, n => absurd rfl n
  | 0, 1, _ | 1, 0, _ => ⟨2, by decide, by decide, fun x m e => m (by rw [e.1, e.2]; simp)⟩
  | 0, 2, _ | 2, 0, _ => ⟨1, by decide, by decide, fun x m e => m (by rw [e.1, e.2]; simp)⟩
  | 1, 2, _ | 2, 1, _ => ⟨0, by decide, by decide, fun x m e => m (by rw [e.1, e.2]; simp)⟩

/-- Every square has an illegal corner. -/
theorem no_square {x y z u : Fin 3 → Bool} {i j : Fin 3} (n : i ≠ j) (f : Flip i x y)
    (g : Flip j y z) (f' : Flip j x u) (g' : Flip i u z) (hx : Mixed x) (hy : Mixed y)
    (hz : Mixed z) (hu : Mixed u) : False := by
  obtain ⟨k, ki, kj, alike⟩ := third n
  have yk := f.2 k ki
  have uk := f'.2 k kj
  have zk := (g.2 k kj).trans yk
  have yj := f.2 j n.symm
  have ui := f'.2 i n
  have zi := g.2 i n
  have zj := g'.2 j n.symm
  by_cases a : x i = x k
  · by_cases b : x j = x k
    · exact alike x hx ⟨a, b⟩
    · exact alike u hu ⟨by rw [ui, uk, a], by rw [uk]; exact bool_eq f'.1 fun e => b e.symm⟩
  · have yi : y i = x k := bool_eq f.1 fun e => a e.symm
    by_cases b : x j = x k
    · exact alike y hy ⟨by rw [yi, yk], by rw [yj, yk, b]⟩
    · exact alike z hz ⟨by rw [zi, zk, yi],
        by rw [zj, zk]; exact bool_eq f'.1 fun e => b e.symm⟩

/-- How often piece 0 is switched on while piece 1 is on, less how often it is switched off. -/
def turns : (Fin 3 → Bool) → List (Fin 3 → Bool) → Int
  | _, [] => 0
  | x, y :: a =>
    (if x 1 && y 1 then (if y 0 then 1 else 0) - (if x 0 then 1 else 0) else 0) + turns y a

theorem turns_keep {x : Fin 3 → Bool} {a b : List (Fin 3 → Bool)} (d : Deform Mixed x a b) :
    Mixed x → turns x a = turns x b := by
  induction d with
  | refl _ _ => exact fun _ => rfl
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | cons ok _ _ ih => intro _; simp only [turns, ih ok]
  | @back x y a _ _ =>
    intro _
    simp only [turns]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> simp <;> omega
  | square _ n oy oz ou f g f' g' => exact fun h => (no_square n f g f' g' h oy oz ou).elim

/-- The position with the given places. -/
def spot (a b c : Bool) : Fin 3 → Bool
  | 0 => a
  | 1 => b
  | 2 => c

/-- The round trip through all six legal positions. -/
theorem ring : Walk Mixed (spot true false false)
    [spot true true false, spot false true false, spot false true true, spot false false true,
      spot true false true, spot true false false] (spot true false false) := by
  have m0 : ∀ a b c, OneMove (spot a b c) (spot (!a) b c) := fun a b c =>
    ⟨0, by cases a <;> simp [spot], fun | 0, n => absurd rfl n | 1, _ => rfl | 2, _ => rfl⟩
  have m1 : ∀ a b c, OneMove (spot a b c) (spot a (!b) c) := fun a b c =>
    ⟨1, by cases b <;> simp [spot], fun | 0, _ => rfl | 1, n => absurd rfl n | 2, _ => rfl⟩
  have m2 : ∀ a b c, OneMove (spot a b c) (spot a b (!c)) := fun a b c =>
    ⟨2, by cases c <;> simp [spot], fun | 0, _ => rfl | 1, _ => rfl | 2, n => absurd rfl n⟩
  have ok : ∀ a b c, ¬ (a = b ∧ b = c) → Mixed (spot a b c) := fun _ _ _ h => h
  exact .move (ok _ _ _ (by decide)) (m1 _ _ _) <| .move (ok _ _ _ (by decide)) (m0 _ _ _) <|
    .move (ok _ _ _ (by decide)) (m2 _ _ _) <| .move (ok _ _ _ (by decide)) (m1 _ _ _) <|
    .move (ok _ _ _ (by decide)) (m0 _ _ _) <| .move (ok _ _ _ (by decide)) (m2 _ _ _) <|
    .stop (ok _ _ _ (by decide))

/-- **Two places are not enough.** Three pieces that are never all in the same place have a round
trip that does not deform to nothing. No machine of finitely many parts with two places each and
with conditions about two parts each has the same loops. -/
theorem two_places_fail [Listed I] (C : J → Bool → Bool → Prop) (p q : J → I) (e : Fin 3 → I) :
    ¬ SameLoops e Mixed fun s => ∀ j, C j (s (p j)) (s (q j)) := by
  intro A
  have d := two_places_lose_loops (pairs_major C p q) A ring (.stop ring.first)
  exact absurd (turns_keep d ring.first) (by decide)

end LoopsKept

#print axioms LoopsKept.every_puzzle_keeps_loops
#print axioms LoopsKept.SameLoops.solutions
#print axioms LoopsKept.rods_keep_loops
#print axioms LoopsKept.split_keeps_loops
#print axioms LoopsKept.same_loops
#print axioms LoopsKept.no_loops
#print axioms LoopsKept.two_places_fail
-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `CompactMachine.lean` and `LoopsKept.lean`.
-/

namespace ThreeCopies

open LoopsKept

variable {I V D : Type}

/-! ### Walking straight to a fixed state -/

/-- Put the pieces of the list in their places in `r`, one after the other. -/
noncomputable def straight (r : I → Bool) : List I → (I → Bool) → List (I → Bool)
  | [], _ => []
  | i :: l, s =>
    open Classical in
    if s i = r i then straight r l s else put s i (r i) :: straight r l (put s i (r i))

/-- In the set `Q` the pieces of the list can be put in their places in `r` one after the other.
Each time all pieces outside the rest of the list are already in place. -/
def Falls (Q : (I → Bool) → Prop) (r : I → Bool) : List I → Prop
  | [] => True
  | i :: l => (∀ s, Q s → (∀ j, s j ≠ r j → j ∈ i :: l) → s i ≠ r i → Q (put s i (r i))) ∧
      Falls Q r l

theorem falls_append {Q : (I → Bool) → Prop} {r : I → Bool} {k : List I} (fk : Falls Q r k) :
    ∀ l : List I, (∀ i, i ∈ l → ∀ s, Q s → (∀ j, s j ≠ r j → j ∈ l ∨ j ∈ k) → s i ≠ r i →
      Q (put s i (r i))) → Falls Q r (l ++ k)
  | [], _ => fk
  | i :: l, h => by
    refine ⟨fun s qs cover ne => h i (List.mem_cons_self _ _) s qs (fun j hj => ?_) ne,
      falls_append fk l fun i' hi s qs cover ne => h i' (List.mem_cons_of_mem _ hi) s qs
        (fun j hj => (cover j hj).imp_left (List.mem_cons_of_mem _)) ne⟩
    rcases List.mem_cons.1 (cover j hj) with e | e
    · exact Or.inl (e ▸ List.mem_cons_self _ _)
    · exact (List.mem_append.1 e).imp_left (List.mem_cons_of_mem _)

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
    ∀ j, s j ≠ r j → j ∈ l := fun j hj =>
  (List.mem_cons.1 (cover j hj)).resolve_left fun e => hj (e ▸ h)

theorem straight_skip {i : I} (l : List I) (h : s i = r i) :
    straight r (i :: l) s = straight r l s := if_pos h

theorem straight_put {i : I} (l : List I) (h : s i ≠ r i) :
    straight r (i :: l) s = put s i (r i) :: straight r l (put s i (r i)) := if_neg h

/-- The straight walk ends at `r` and stays in `Q`. -/
theorem straight_walk : ∀ (l : List I) {s : I → Bool}, Falls Q r l →
    Q s → (∀ j, s j ≠ r j → j ∈ l) → Walk Q s (straight r l s) r
  | [], s, _, qs, cover => by
    have e : s = r := funext fun j => Classical.byContradiction fun h =>
      absurd (cover j h) (List.not_mem_nil j)
    rw [← e]
    exact .stop qs
  | i :: l, s, falls, qs, cover => by
    by_cases h : s i = r i
    · rw [straight_skip l h]
      exact straight_walk l falls.2 qs (skip_rest cover h)
    · rw [straight_put l h]
      exact .move qs ⟨i, put_flip fun e => h e.symm⟩
        (straight_walk l falls.2 (falls.1 s qs cover h) (put_rest cover))

/-- **One step does not matter.** When `s` and `t` differ in one piece, the straight walk from `s`
deforms into the step to `t` followed by the straight walk from `t`. -/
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
      · have h' : t k ≠ r k := fun e => hk (e.trans h.symm)
        have e : put t k (r k) = s := by
          funext j
          by_cases jk : j = k
          · rw [jk, put_same]; exact h.symm
          · rw [put_other t _ jk]; exact rest j jk
        rw [straight_skip l h, straight_put l h', e]
        exact (Deform.back _ (legal t qt) m').symm
      · have h' : t k = r k := by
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
        have f : Flip k (put s i (r i)) (put t i (r i)) := by
          refine ⟨by rw [put_other t _ ki, put_other s _ ki]; exact hk, fun j jk => ?_⟩
          by_cases ji : j = i
          · rw [ji, put_same, put_same]
          · rw [put_other t _ ji, put_other s _ ji]; exact rest j jk
        have ih := straight_step legal l falls.2 qs' qt' (put_rest cs) (put_rest ct) ⟨k, f⟩
        rw [straight_put l h, straight_put l h']
        exact (Deform.cons (legal _ qs') ⟨i, put_flip fun e => h e.symm⟩ ih).trans
          (.square _ (fun e => ki e.symm) (legal _ qs') (legal _ qt') (legal _ qt)
            (put_flip fun e => h e.symm) f ⟨hk, rest⟩ (put_flip fun e => h' e.symm))

/-- If all pieces can be put in place one after the other, all walks in `Q` with the same ends
deform into each other. -/
theorem falls_flat (legal : ∀ s, Q s → L s) {l : List I} (falls : Falls Q r l)
    (cover : ∀ s, Q s → ∀ j, s j ≠ r j → j ∈ l) {a b : List (I → Bool)} (h : Walk Q s a t)
    (k : Walk Q s b t) : Deform L s a b := by
  have pull : ∀ {s t a}, Walk Q s a t → Deform L s (straight r l s) (a ++ straight r l t) := by
    intro s t a w
    induction w with
    | stop _ => exact .refl _ _
    | move qs m w ih =>
      exact (straight_step legal l falls qs w.first (cover _ qs) (cover _ w.first) m).trans
        (.cons (legal _ w.first) m ih)
  have both := (pull h).symm.trans (pull k)
  have down := (straight_walk l falls h.last (cover _ h.last)).mono legal
  obtain ⟨c, _, e, _⟩ := down.reverse
  have h1 := Deform.left (h.mono legal) e
  have h2 := Deform.left (k.mono legal) e
  have h3 := both.right c
  rw [List.append_assoc, List.append_assoc] at h3
  rw [List.append_nil] at h1 h2
  exact (h1.symm.trans h3).trans h2

theorem falls_joined {l : List I} (falls : Falls Q r l)
    (cover : ∀ s, Q s → ∀ j, s j ≠ r j → j ∈ l) (qs : Q s) (qt : Q t) : ∃ a, Walk Q s a t := by
  obtain ⟨c, w, _, _⟩ := (straight_walk l falls qt (cover _ qt)).reverse
  exact ⟨_, (straight_walk l falls qs (cover _ qs)).append w⟩

end Straight

/-! ### Two sets without loops that meet in connected pieces -/

/-- Let every move of `S` stay in `A` or stay in `B`. Let walks in `A` and walks in `B` make no
loops. Whenever a walk in `B` joins two states of `A`, let some walk in both sets join them. Then
every walk between states of `A` deforms into a walk in `A`. -/
theorem glue {S A B : (I → Bool) → Prop} (AS : ∀ s, A s → S s)
    (cover : ∀ s t, S s → S t → OneMove s t → (A s ∧ A t) ∨ (B s ∧ B t))
    (flatB : ∀ {s t a b}, Walk B s a t → Walk B s b t → Deform S s a b)
    (meet : ∀ {s t a}, Walk B s a t → A s → A t → ∃ b, Walk (fun u => A u ∧ B u) s b t)
    {c t : I → Bool} {a : List (I → Bool)} (w : Walk S c a t) : A t →
    (A c → ∃ b, Walk A c b t ∧ Deform S c a b) ∧
    (∀ s p, A s → Walk B s p c → ∃ b, Walk A s b t ∧ Deform S s (p ++ a) b) := by
  induction w with
  | stop _ =>
    intro ht
    refine ⟨fun hc => ⟨[], .stop hc, .refl _ _⟩, fun s p hs wp => ?_⟩
    obtain ⟨b, wb⟩ := meet wp hs ht
    refine ⟨b, wb.mono fun _ h => h.1, ?_⟩
    rw [List.append_nil]
    exact flatB wp (wb.mono fun _ h => h.2)
  | @move c c' t a' hc m w ih =>
    intro ht
    have ih := ih ht
    rcases cover c c' hc w.first m with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨b, wb, db⟩ := ih.1 h'
      have first : Walk A c (c' :: b) t := .move h m wb
      have same : Deform S c (c' :: a') (c' :: b) := .cons w.first m db
      refine ⟨fun _ => ⟨_, first, same⟩, fun s p hs wp => ?_⟩
      obtain ⟨q, wq⟩ := meet wp hs h
      have wq' : Walk A s q c := wq.mono fun _ h => h.1
      refine ⟨q ++ (c' :: b), wq'.append first, ?_⟩
      exact ((flatB wp (wq.mono fun _ h => h.2)).right _).trans
        (Deform.left (wq'.mono AS) same)
    · refine ⟨fun hA => ih.2 c [c'] hA (.move h m (.stop h')), fun s p hs wp => ?_⟩
      have := ih.2 s (p ++ [c']) hs (wp.append (.move h m (.stop h')))
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- Under the conditions of `glue` the whole set has no loops, when walks in `A` make no loops
and every state can walk to `A`. -/
theorem glue_flat {S A B : (I → Bool) → Prop} (AS : ∀ s, A s → S s)
    (cover : ∀ s t, S s → S t → OneMove s t → (A s ∧ A t) ∨ (B s ∧ B t))
    (flatA : ∀ {s t a b}, Walk A s a t → Walk A s b t → Deform S s a b)
    (flatB : ∀ {s t a b}, Walk B s a t → Walk B s b t → Deform S s a b)
    (meet : ∀ {s t a}, Walk B s a t → A s → A t → ∃ b, Walk (fun u => A u ∧ B u) s b t)
    (home : ∀ s, S s → ∃ t a, A t ∧ Walk S s a t)
    {s t : I → Bool} {a b : List (I → Bool)} (h : Walk S s a t) (k : Walk S s b t) :
    Deform S s a b := by
  refine same_of_closed (fun {x a} w => ?_) h k
  obtain ⟨z, c, hz, wc⟩ := home x w.first
  obtain ⟨c', wc', e1, _⟩ := wc.reverse
  have loop : Walk S z (c' ++ (a ++ c)) z := wc'.append (w.append wc)
  obtain ⟨b, wb, db⟩ := (glue AS cover flatB meet loop hz).1 hz
  have none : Deform S z (c' ++ (a ++ c)) [] := db.trans (flatA wb (.stop hz))
  have h1 : Deform S x (c ++ ((c' ++ (a ++ c)) ++ c')) (c ++ ([] ++ c')) :=
    Deform.left wc (none.right c')
  have h2 : Deform S x (c ++ ((c' ++ (a ++ c)) ++ c')) a := by
    have p1 : Deform S x ((c ++ c') ++ (a ++ (c ++ c'))) ([] ++ (a ++ (c ++ c'))) := e1.right _
    have p2 : Deform S x (a ++ (c ++ c')) (a ++ []) := Deform.left w e1
    have p3 := p1.trans p2
    simpa only [List.append_assoc, List.nil_append, List.append_nil] using p3
  exact (h2.symm.trans h1).trans e1

/-! ### The machine with three copies -/

/-- The hidden pieces: a switch for each copy and the pieces of each copy. -/
abbrev Hid (D : Type) := Fin 3 ⊕ (Fin 3 × D)

/-- What is written in copy `c`. -/
def copy (h : Hid D → Bool) (c : Fin 3) : D → Bool := fun d => h (.inr (c, d))

/-- At least one switch is on. A copy that is switched on is correct. Two copies that are switched
on are nested in the order of the copies. -/
structure Three (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop)
    (h : Hid D → Bool) : Prop where
  some : ∃ c, h (.inl c) = true
  good : ∀ c, h (.inl c) = true → Good (copy h c)
  nest : ∀ c c', c < c' → h (.inl c) = true → h (.inl c') = true → Le (copy h c) (copy h c')

section Copies

variable {Good : (D → Bool) → Prop} {Le : (D → Bool) → (D → Bool) → Prop}
variable {h s t : Hid D → Bool} {p q e : D → Bool} {c : Fin 3} {K : Prop}

/-- The states in which copy 0 may be switched on with `p` in it. If `K` holds, then `p` is
already there. -/
structure Room (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop) (K : Prop)
    (p : D → Bool) (h : Hid D → Bool) : Prop where
  legal : Three Good Le h
  low : h (.inl 0) = true → copy h 0 = p
  above : ∀ c, 0 < c → h (.inl c) = true → Le p (copy h c)
  fixed : K → copy h 0 = p

theorem copy_put_bit {c c' : Fin 3} (n : c' ≠ c) (d : D) (b : Bool) :
    copy (put h (.inr (c, d)) b) c' = copy h c' :=
  funext fun d' => put_other h b (by simp [n])

theorem copy_put_switch (c c' : Fin 3) (b : Bool) : copy (put h (.inl c) b) c' = copy h c' :=
  funext fun d => put_other h b (by simp)

/-- A copy that is switched off can be rewritten. -/
theorem room_bit (a : Room Good Le K p h) (off : h (.inl c) = false) (nk : c = 0 → ¬ K) (d : D)
    (b : Bool) : Room Good Le K p (put h (.inr (c, d)) b) := by
  have sw : ∀ c', put h (.inr (c, d)) b (.inl c') = h (.inl c') := fun c' => put_other h b (by simp)
  have on : ∀ {c'}, put h (.inr (c, d)) b (.inl c') = true → h (.inl c') = true ∧ c' ≠ c := by
    intro c' k
    rw [sw] at k
    exact ⟨k, fun e => by rw [e, off] at k; exact Bool.noConfusion k⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨c', k⟩ := a.legal.some
    exact ⟨c', (sw c').trans k⟩
  · intro c' k
    rw [copy_put_bit (on k).2]
    exact a.legal.good c' (on k).1
  · intro c' c'' l k k'
    rw [copy_put_bit (on k).2, copy_put_bit (on k').2]
    exact a.legal.nest c' c'' l (on k).1 (on k').1
  · intro k
    rw [copy_put_bit (on k).2]
    exact a.low (on k).1
  · intro c' l k
    rw [copy_put_bit (on k).2]
    exact a.above c' l (on k).1
  · intro k
    rw [copy_put_bit fun e => nk e.symm k]
    exact a.fixed k

/-- While copy 0 is on the others can be switched off. -/
theorem room_off (a : Room Good Le K p h) (on : h (.inl 0) = true) (n : c ≠ 0) :
    Room Good Le K p (put h (.inl c) false) := by
  have sw : ∀ {c'}, put h (.inl c) false (.inl c') = true → h (.inl c') = true := by
    intro c' k
    by_cases e : c' = c
    · rw [e, put_same] at k; exact Bool.noConfusion k
    · rw [put_other h _ (by simp [e])] at k; exact k
  refine ⟨⟨⟨0, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [put_other h _ (by simp [n.symm])]; exact on
  · intro c' k; rw [copy_put_switch]; exact a.legal.good c' (sw k)
  · intro c' c'' l k k'; rw [copy_put_switch, copy_put_switch]
    exact a.legal.nest c' c'' l (sw k) (sw k')
  · intro k; rw [copy_put_switch]; exact a.low (sw k)
  · intro c' l k; rw [copy_put_switch]; exact a.above c' l (sw k)
  · intro k; rw [copy_put_switch]; exact a.fixed k

/-- When `p` is in copy 0 this copy can be switched on. -/
theorem room_on (a : Room Good Le K p h) (gp : Good p) (e : copy h 0 = p) :
    Room Good Le K p (put h (.inl 0) true) := by
  have sw : ∀ {c'}, c' ≠ 0 → put h (.inl 0) true (.inl c') = h (.inl c') :=
    fun n => put_other h _ (by simp [n])
  refine ⟨⟨⟨0, put_same _ _ _⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro c' k; rw [copy_put_switch]
    by_cases z : c' = 0
    · rw [z, e]; exact gp
    · exact a.legal.good c' ((sw z).symm.trans k)
  · intro c' c'' l k k'; rw [copy_put_switch, copy_put_switch]
    have z'' : c'' ≠ 0 := fun z => by rw [z] at l; exact absurd l (Fin.not_lt_zero c')
    have k'' := (sw z'').symm.trans k'
    by_cases z : c' = 0
    · rw [z, e]; exact a.above c'' (z ▸ l) k''
    · exact a.legal.nest c' c'' l ((sw z).symm.trans k) k''
  · intro _; rw [copy_put_switch]; exact e
  · intro c' l k; rw [copy_put_switch]
    exact a.above c' l ((sw fun z => by rw [z] at l; exact absurd l (Fin.not_lt_zero 0)).symm.trans k)
  · intro _; rw [copy_put_switch]; exact e

/-- The state of rest. Copy 0 is on, the others are off, and `p` is in every copy. -/
def rest (p : D → Bool) : Hid D → Bool
  | .inl c => decide (c = 0)
  | .inr (_, d) => p d

/-- The pieces of copy `c`. -/
def bits [Listed D] (c : Fin 3) : List (Hid D) := (Listed.all : List D).map fun d => .inr (c, d)

theorem mem_bits [Listed D] {c : Fin 3} {i : Hid D} : i ∈ bits c ↔ ∃ d, i = .inr (c, d) :=
  ⟨fun h => let ⟨d, _, e⟩ := List.mem_map.1 h; ⟨d, e.symm⟩,
    fun ⟨d, e⟩ => List.mem_map.2 ⟨d, Listed.complete d, e.symm⟩⟩

/-- The order in which the pieces are put to rest. -/
def order (D : Type) [Listed D] : List (Hid D) :=
  bits 0 ++ ([.inl 0] ++ ([.inl 1, .inl 2] ++ (bits 1 ++ (bits 2 ++ []))))

theorem fin3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem last_two : ∀ c c' : Fin 3, c < c' → c ≠ 0 → c = 1 ∧ c' = 2 := by decide

theorem mem_order [Listed D] (i : Hid D) : i ∈ order D := by
  simp only [order, List.mem_append, mem_bits, List.mem_cons, List.mem_nil_iff, or_false]
  rcases i with c | ⟨c, d⟩ <;> rcases fin3 c with e | e | e <;> subst e
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl (.inl rfl)))
  · exact .inr (.inr (.inl (.inr rfl)))
  · exact .inl ⟨d, rfl⟩
  · exact .inr (.inr (.inr (.inl ⟨d, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨d, rfl⟩)))

theorem room_falls [Listed D] (gp : Good p) : Falls (Room Good Le K p) (rest p) (order D) := by
  have sit : ∀ {s : Hid D → Bool} {c : Fin 3}, ¬ s (.inl c) ≠ rest p (.inl c) →
      s (.inl c) = decide (c = 0) := fun h => Classical.byContradiction h
  have none : Falls (Room Good Le K p) (rest p) [] := trivial
  refine falls_append (falls_append (falls_append (falls_append (falls_append none _ ?_) _ ?_) _
    ?_) _ ?_) _ ?_
  · intro i hi s a cover _
    obtain ⟨d, e⟩ := mem_bits.1 hi
    have off : s (.inl 2) = false := sit fun k => by
      have := cover _ k
      simp [mem_bits] at this
    rw [e]
    exact room_bit a off (by simp) d _
  · intro i hi s a cover _
    obtain ⟨d, e⟩ := mem_bits.1 hi
    have off : s (.inl 1) = false := sit fun k => by
      have := cover _ k
      simp [mem_bits] at this
    rw [e]
    exact room_bit a off (by simp) d _
  · intro i hi s a cover _
    have on : s (.inl 0) = true := sit fun k => by
      have := cover _ k
      simp [mem_bits] at this
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with e | e <;> rw [e]
    · exact room_off a on (by simp)
    · exact room_off a on (by simp)
  · intro i hi s a cover _
    rw [List.mem_singleton.1 hi]
    refine room_on a gp (funext fun d => Classical.byContradiction fun k => ?_)
    have := cover (.inr (0, d)) k
    simp [mem_bits] at this
  · intro i hi s a _ ne
    obtain ⟨d, e⟩ := mem_bits.1 hi
    subst e
    have nk : ¬ K := fun k => ne (congrFun (a.fixed k) d)
    have off : s (.inl 0) = false := by
      cases k : s (.inl 0) with
      | false => rfl
      | true => exact absurd (congrFun (a.low k) d) ne
    exact room_bit a off (fun _ => nk) d _

theorem room_flat [Listed D] (gp : Good p) {a b : List (Hid D → Bool)}
    (w : Walk (Room Good Le K p) s a t) (v : Walk (Room Good Le K p) s b t) :
    Deform (Three Good Le) s a b :=
  falls_flat (fun _ k => k.legal) (room_falls gp) (fun _ _ j _ => mem_order j) w v

theorem room_joined [Listed D] (gp : Good p) (hs : Room Good Le K p s) (ht : Room Good Le K p t) :
    ∃ a, Walk (Room Good Le K p) s a t :=
  falls_joined (room_falls gp) (fun _ _ j _ => mem_order j) hs ht

/-! ### Two copies are connected

Copy 0 is off and holds `p`. The other two copies hold proofs above `p`. -/

/-- Copy 0 is off and holds `p`, and what the other copies show is above `p`. -/
structure Off (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop)
    (p : D → Bool) (h : Hid D → Bool) : Prop where
  legal : Three Good Le h
  off : h (.inl 0) = false
  above : ∀ c, 0 < c → h (.inl c) = true → Le p (copy h c)
  fixed : copy h 0 = p

/-- The state `h` with `q` written in copy `c`. -/
def fill (h : Hid D → Bool) (c : Fin 3) (q : D → Bool) : Hid D → Bool
  | .inl c' => h (.inl c')
  | .inr (c', d) => if c' = c then q d else h (.inr (c', d))

theorem fill_same : copy (fill h c q) c = q := funext fun _ => if_pos rfl

theorem fill_other {c' : Fin 3} (n : c' ≠ c) : copy (fill h c q) c' = copy h c' :=
  funext fun _ => if_neg n

/-- Hidden moves can write anything in a copy, if all ways to fill this copy are legal. -/
theorem rewrite [Listed D] {S : (Hid D → Bool) → Prop} (c : Fin 3) (q : D → Bool)
    (ok : ∀ k : Hid D → Bool, (∀ c', k (.inl c') = h (.inl c')) →
      (∀ c', c' ≠ c → copy k c' = copy h c') → S k) : ∃ a, Walk S h a (fill h c q) := by
  let Q : (Hid D → Bool) → Prop := fun k => (∀ c', k (.inl c') = h (.inl c')) ∧
    ∀ c', c' ≠ c → copy k c' = copy h c'
  have falls : Falls Q (fill h c q) (bits c ++ []) := by
    refine falls_append (show Falls Q (fill h c q) [] from trivial) _ ?_
    intro i hi s a _ _
    obtain ⟨d, e⟩ := mem_bits.1 hi
    rw [e]
    exact ⟨fun c' => (put_other s _ (by simp)).trans (a.1 c'),
      fun c' n => (copy_put_bit n d _).trans (a.2 c' n)⟩
  have w : Walk Q h _ (fill h c q) := straight_walk _ falls ⟨fun _ => rfl, fun _ _ => rfl⟩ (by
    intro j hj
    rw [List.append_nil]
    rcases j with c' | ⟨c', d⟩
    · exact absurd rfl hj
    · by_cases n : c' = c
      · exact mem_bits.2 ⟨d, by rw [n]⟩
      · exact absurd (if_neg n).symm hj)
  exact ⟨_, w.mono fun k a => ok k a.1 a.2⟩

theorem off_fill (a : Off Good Le p h) (off : h (.inl c) = false) (pos : c ≠ 0)
    (k : Hid D → Bool) (sw : ∀ c', k (.inl c') = h (.inl c'))
    (same : ∀ c', c' ≠ c → copy k c' = copy h c') : Off Good Le p k := by
  have on : ∀ {c'}, k (.inl c') = true → h (.inl c') = true ∧ c' ≠ c := by
    intro c' k
    rw [sw] at k
    exact ⟨k, fun e => by rw [e, off] at k; exact Bool.noConfusion k⟩
  refine ⟨⟨?_, ?_, ?_⟩, (sw 0).trans a.off, ?_, (same 0 pos.symm).trans a.fixed⟩
  · obtain ⟨c', k⟩ := a.legal.some
    exact ⟨c', (sw c').trans k⟩
  · intro c' k
    rw [same c' (on k).2]
    exact a.legal.good c' (on k).1
  · intro c' c'' l k k'
    rw [same c' (on k).2, same c'' (on k').2]
    exact a.legal.nest c' c'' l (on k).1 (on k').1
  · intro c' l k
    rw [same c' (on k).2]
    exact a.above c' l (on k).1

/-- Copy 1 is on, the other copies are off, and `p` is in every copy. -/
def door (p : D → Bool) : Hid D → Bool
  | .inl c => decide (c = 1)
  | .inr (_, d) => p d

theorem flip_switch {b : Bool} (n : b ≠ h (.inl c)) : OneMove h (put h (.inl c) b) :=
  ⟨_, put_flip n⟩

/-- First case. Copy 1 is off. Write `p` in it, switch it on, switch copy 2 off and write `p`. -/
theorem off_first [Listed D] (gp : Good p) (self : ∀ q, Good q → Le q q) (a : Off Good Le p h)
    (o1 : h (.inl 1) = false) : ∃ w, Walk (Off Good Le p) h w (door p) := by
  have o2 : h (.inl 2) = true := by
    obtain ⟨c, k⟩ := a.legal.some
    rcases fin3 c with e | e | e <;> rw [e] at k
    · rw [a.off] at k; exact Bool.noConfusion k
    · rw [o1] at k; exact Bool.noConfusion k
    · exact k
  obtain ⟨w1, k1⟩ := rewrite (S := Off Good Le p) 1 p (off_fill a o1 (by simp))
  have a1 := k1.last
  have b1 : fill h 1 p (.inl 1) = false := o1
  have c1 : copy (fill h 1 p) 1 = p := fill_same
  -- switch copy 1 on
  have a2 : Off Good Le p (put (fill h 1 p) (.inl 1) true) := by
    have sw : ∀ {c'}, c' ≠ 1 → put (fill h 1 p) (.inl 1) true (.inl c') = fill h 1 p (.inl c') :=
      fun n => put_other _ _ (by simp [n])
    refine ⟨⟨⟨1, put_same _ _ _⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro c' k; rw [copy_put_switch]
      by_cases z : c' = 1
      · rw [z, c1]; exact gp
      · exact a1.legal.good c' ((sw z).symm.trans k)
    · intro c' c'' l k k'; rw [copy_put_switch, copy_put_switch]
      have n0 : c' ≠ 0 := fun z => by
        rw [z, sw (by simp), a1.off] at k; exact Bool.noConfusion k
      have e' := last_two c' c'' l n0
      rw [e'.1, e'.2, c1]
      rw [e'.2, sw (by simp)] at k'
      exact a1.above 2 (by decide) k'
    · rw [sw (by simp)]; exact a1.off
    · intro c' l k; rw [copy_put_switch]
      by_cases z : c' = 1
      · rw [z, c1]; exact self p gp
      · exact a1.above c' l ((sw z).symm.trans k)
    · rw [copy_put_switch]; exact a1.fixed
  have m2 : OneMove (fill h 1 p) (put (fill h 1 p) (.inl 1) true) :=
    flip_switch (by rw [b1]; simp)
  generalize hk : put (fill h 1 p) (.inl 1) true = k at a2 m2
  have k1on : k (.inl 1) = true := by rw [← hk]; exact put_same _ _ _
  have k2on : k (.inl 2) = true := by rw [← hk, put_other _ _ (by simp)]; exact o2
  have kcopy : copy k 1 = p := by rw [← hk, copy_put_switch]; exact c1
  -- switch copy 2 off
  have a3 : Off Good Le p (put k (.inl 2) false) := by
    have sw : ∀ {c'}, put k (.inl 2) false (.inl c') = true → k (.inl c') = true := by
      intro c' j
      by_cases e : c' = 2
      · rw [e, put_same] at j; exact Bool.noConfusion j
      · rw [put_other k _ (by simp [e])] at j; exact j
    refine ⟨⟨⟨1, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [put_other k _ (by simp)]; exact k1on
    · intro c' j; rw [copy_put_switch]; exact a2.legal.good c' (sw j)
    · intro c' c'' l j j'; rw [copy_put_switch, copy_put_switch]
      exact a2.legal.nest c' c'' l (sw j) (sw j')
    · rw [put_other k _ (by simp)]; exact a2.off
    · intro c' l j; rw [copy_put_switch]; exact a2.above c' l (sw j)
    · rw [copy_put_switch]; exact a2.fixed
  have m3 : OneMove k (put k (.inl 2) false) := flip_switch (by rw [k2on]; simp)
  obtain ⟨w4, k4⟩ := rewrite (S := Off Good Le p) 2 p
    (off_fill a3 (put_same _ _ _) (by simp))
  have last : fill (put k (.inl 2) false) 2 p = door p := by
    funext i
    rcases i with c | ⟨c, d⟩
    · show put k (.inl 2) false (.inl c) = decide (c = 1)
      rcases fin3 c with e | e | e <;> rw [e]
      · rw [put_other k _ (by simp), a2.off]; rfl
      · rw [put_other k _ (by simp), k1on]; rfl
      · rw [put_same]; rfl
    · rcases fin3 c with e | e | e <;> rw [e]
      · exact congrFun a3.fixed d
      · show put k (.inl 2) false (.inr (1, d)) = p d
        rw [put_other k _ (by simp)]; exact congrFun kcopy d
      · exact congrFun fill_same d
  rw [last] at k4
  exact ⟨_, k1.append (.move a1 m2 (.move a2 m3 k4))⟩

/-- From every state there is a walk to the door. -/
theorem off_door [Listed D] (gp : Good p) (self : ∀ q, Good q → Le q q) (a : Off Good Le p h) :
    ∃ w, Walk (Off Good Le p) h w (door p) := by
  -- Second case. Copies 1 and 2 are both on. Switch copy 1 off.
  have second : ∀ {h : Hid D → Bool}, Off Good Le p h → h (.inl 1) = true → h (.inl 2) = true →
      ∃ w, Walk (Off Good Le p) h w (door p) := by
    intro h a o1 o2
    have sw : ∀ {c'}, put h (.inl 1) false (.inl c') = true → h (.inl c') = true := by
      intro c' j
      by_cases e : c' = 1
      · rw [e, put_same] at j; exact Bool.noConfusion j
      · rw [put_other h _ (by simp [e])] at j; exact j
    have a1 : Off Good Le p (put h (.inl 1) false) := by
      refine ⟨⟨⟨2, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [put_other h _ (by simp)]; exact o2
      · intro c' j; rw [copy_put_switch]; exact a.legal.good c' (sw j)
      · intro c' c'' l j j'; rw [copy_put_switch, copy_put_switch]
        exact a.legal.nest c' c'' l (sw j) (sw j')
      · rw [put_other h _ (by simp)]; exact a.off
      · intro c' l j; rw [copy_put_switch]; exact a.above c' l (sw j)
      · rw [copy_put_switch]; exact a.fixed
    obtain ⟨w, k⟩ := off_first gp self a1 (put_same _ _ _)
    exact ⟨_, .move a (flip_switch (by rw [o1]; simp)) k⟩
  cases o1 : h (.inl 1) with
  | false => exact off_first gp self a o1
  | true =>
    cases o2 : h (.inl 2) with
    | true => exact second a o1 o2
    | false =>
      -- Third case. Only copy 1 is on. Copy it to copy 2 and switch copy 2 on.
      obtain ⟨w1, k1⟩ := rewrite (S := Off Good Le p) 2 (copy h 1) (off_fill a o2 (by simp))
      have a1 := k1.last
      have c2 : copy (fill h 2 (copy h 1)) 2 = copy h 1 := fill_same
      have c1 : copy (fill h 2 (copy h 1)) 1 = copy h 1 := fill_other (by simp)
      have g1 := a.legal.good 1 o1
      have sw : ∀ {c'}, c' ≠ 2 → put (fill h 2 (copy h 1)) (.inl 2) true (.inl c') =
          fill h 2 (copy h 1) (.inl c') := fun n => put_other _ _ (by simp [n])
      have a2 : Off Good Le p (put (fill h 2 (copy h 1)) (.inl 2) true) := by
        refine ⟨⟨⟨2, put_same _ _ _⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
        · intro c' k; rw [copy_put_switch]
          by_cases z : c' = 2
          · rw [z, c2]; exact g1
          · exact a1.legal.good c' ((sw z).symm.trans k)
        · intro c' c'' l k k'; rw [copy_put_switch, copy_put_switch]
          have n0 : c' ≠ 0 := fun z => by
            rw [z, sw (by simp), a1.off] at k; exact Bool.noConfusion k
          have e' := last_two c' c'' l n0
          rw [e'.1, e'.2, c1, c2]
          exact self _ g1
        · rw [sw (by simp)]; exact a1.off
        · intro c' l k; rw [copy_put_switch]
          by_cases z : c' = 2
          · rw [z, c2]; exact a.above 1 (by decide) o1
          · exact a1.above c' l ((sw z).symm.trans k)
        · rw [copy_put_switch]; exact a1.fixed
      obtain ⟨w, k⟩ := second a2 (by rw [sw (by simp)]; exact o1) (put_same _ _ _)
      have b2 : fill h 2 (copy h 1) (.inl 2) = false := o2
      exact ⟨_, k1.append (.move a1 (flip_switch (by rw [b2]; simp)) k)⟩

theorem off_joined [Listed D] (gp : Good p) (self : ∀ q, Good q → Le q q) (hs : Off Good Le p s)
    (ht : Off Good Le p t) : ∃ w, Walk (Off Good Le p) s w t := by
  obtain ⟨a, wa⟩ := off_door gp self hs
  obtain ⟨b, wb⟩ := off_door gp self ht
  obtain ⟨c, wc, _, _⟩ := wb.reverse
  exact ⟨_, wa.append wc⟩

/-! ### Three copies are connected and have no loops -/

/-- Copy 0 holds a correct proof and may be switched on. -/
def Lies (Good : (D → Bool) → Prop) (Le : (D → Bool) → (D → Bool) → Prop)
    (h : Hid D → Bool) : Prop :=
  Three Good Le h ∧ Good (copy h 0) ∧ ∀ c, 0 < c → h (.inl c) = true → Le (copy h 0) (copy h c)

theorem copy_move (m : OneMove s t) (c : Fin 3) :
    copy t c = copy s c ∨ OneMove (copy s c) (copy t c) := by
  obtain ⟨i, n, o⟩ := m
  by_cases h : ∃ d, i = .inr (c, d)
  · obtain ⟨d, e⟩ := h
    subst e
    exact Or.inr ⟨d, n, fun d' k => o _ (by simp [k])⟩
  · exact Or.inl (funext fun d => o _ fun e => h ⟨d, e.symm⟩)

/-- A correct proof in copy 0 cannot change as long as it may be switched on. -/
theorem lies_room (apart : ∀ p q, Good p → Good q → ¬ OneMove p q) {a : List (Hid D → Bool)}
    (w : Walk (Lies Good Le) s a t) : Walk (Room Good Le True (copy s 0)) s a t := by
  have room : ∀ {u}, Lies Good Le u → ∀ {p}, copy u 0 = p → Room Good Le True p u := by
    intro u a p e
    subst e
    exact ⟨a.1, fun _ => rfl, a.2.2, fun _ => rfl⟩
  induction w with
  | stop a => exact .stop (room a rfl)
  | move a m w ih =>
    have e := (copy_move m 0).resolve_right (apart _ _ a.2.1 w.first.2.1)
    rw [e] at ih
    exact .move (room a rfl) m ih

/-- **Three copies make one class.** Let correct proofs never differ in one piece. Let every
correct proof be above itself, and let `e` be a correct proof below all others. Then hidden moves
join any two states of the machine with three copies, and hidden moves with the same ends deform
into each other. -/
theorem one_class [Listed D] (apart : ∀ p q, Good p → Good q → ¬ OneMove p q)
    (self : ∀ p, Good p → Le p p) (ge : Good e) (least : ∀ p, Good p → Le e p) :
    (∀ {s t}, Three Good Le s → Three Good Le t → ∃ a, Walk (Three Good Le) s a t) ∧
    (∀ {s t a b}, Walk (Three Good Le) s a t → Walk (Three Good Le) s b t →
      Deform (Three Good Le) s a b) := by
  have inA : ∀ {u}, Three Good Le u → u (.inl 0) = false → Room Good Le False e u := by
    intro u a off
    exact ⟨a, fun on => by rw [off] at on; exact Bool.noConfusion on,
      fun c _ on => least _ (a.good c on), False.elim⟩
  have inB : ∀ {u}, Three Good Le u → u (.inl 0) = true → Lies Good Le u := fun a on =>
    ⟨a, a.good 0 on, fun c l k => a.nest 0 c l on k⟩
  have beside : ∀ {s t : Hid D → Bool}, OneMove s t → s (.inl 0) = true → t (.inl 0) = false →
      (∀ c, 0 < c → t (.inl c) = s (.inl c)) ∧ ∀ c, copy t c = copy s c := by
    intro s t m on off
    obtain ⟨i, n, o⟩ := m
    have e : .inl 0 = i := Classical.byContradiction fun k => by
      have := o (.inl 0) k
      rw [on, off] at this
      exact Bool.noConfusion this
    subst e
    refine ⟨fun c l => o _ fun e => ?_, fun c => funext fun d => o _ (by simp)⟩
    rw [Sum.inl.inj e] at l
    exact absurd l (Fin.not_lt_zero 0)
  have cover : ∀ s t, Three Good Le s → Three Good Le t → OneMove s t →
      (Room Good Le False e s ∧ Room Good Le False e t) ∨ (Lies Good Le s ∧ Lies Good Le t) := by
    intro s t hs ht m
    cases s0 : s (.inl 0) with
    | true =>
      refine Or.inr ⟨inB hs s0, ?_⟩
      cases t0 : t (.inl 0) with
      | true => exact inB ht t0
      | false =>
        obtain ⟨b1, b2⟩ := beside m s0 t0
        have bs := inB hs s0
        refine ⟨ht, by rw [b2]; exact bs.2.1, fun c l on => ?_⟩
        rw [b2, b2]
        exact bs.2.2 c l ((b1 c l).symm.trans on)
    | false =>
      cases t0 : t (.inl 0) with
      | true =>
        refine Or.inr ⟨?_, inB ht t0⟩
        obtain ⟨b1, b2⟩ := beside m.symm t0 s0
        have bt := inB ht t0
        refine ⟨hs, by rw [b2]; exact bt.2.1, fun c l on => ?_⟩
        rw [b2, b2]
        exact bt.2.2 c l ((b1 c l).symm.trans on)
      | false => exact Or.inl ⟨inA hs s0, inA ht t0⟩
  have meet : ∀ {s t a}, Walk (Lies Good Le) s a t → Room Good Le False e s →
      Room Good Le False e t → ∃ b, Walk (fun u => Room Good Le False e u ∧ Lies Good Le u) s b t := by
    intro s t a w hs ht
    have r := lies_room apart w
    by_cases pe : copy s 0 = e
    · refine ⟨a, r.mono fun u k => ?_⟩
      have ce := (k.fixed trivial).trans pe
      refine ⟨⟨k.legal, fun _ => ce, fun c l on => pe ▸ k.above c l on, False.elim⟩, k.legal, ?_, ?_⟩
      · rw [ce]; exact ge
      · intro c l on; rw [ce]; exact pe ▸ k.above c l on
    · have gs := w.first.2.1
      have os : Off Good Le (copy s 0) s := by
        refine ⟨hs.legal, ?_, w.first.2.2, rfl⟩
        cases k : s (.inl 0) with
        | false => rfl
        | true => exact absurd (hs.low k) pe
      have ct := r.last.fixed trivial
      have ot : Off Good Le (copy s 0) t := by
        refine ⟨ht.legal, ?_, r.last.above, ct⟩
        cases k : t (.inl 0) with
        | false => rfl
        | true => exact absurd (ct.symm.trans (ht.low k)) pe
      obtain ⟨b, wb⟩ := off_joined gs self os ot
      refine ⟨b, wb.mono fun u k => ⟨inA k.legal k.off, k.legal, ?_, ?_⟩⟩
      · rw [k.fixed]; exact gs
      · intro c l on; rw [k.fixed]; exact k.above c l on
  have home : ∀ s, Three Good Le s → ∃ t a, Room Good Le False e t ∧ Walk (Three Good Le) s a t := by
    intro s hs
    cases s0 : s (.inl 0) with
    | false => exact ⟨s, [], inA hs s0, .stop hs⟩
    | true =>
      have gs := hs.good 0 s0
      let m : Hid D → Bool := fun i => match i with
        | .inl c => decide (c ≠ 2)
        | .inr (_, d) => copy s 0 d
      have rm : Room Good Le True (copy s 0) m :=
        ⟨⟨⟨0, rfl⟩, fun _ _ => gs, fun _ _ _ _ _ => self _ gs⟩, fun _ => rfl,
          fun _ _ _ => self _ gs, fun _ => rfl⟩
      obtain ⟨a, w⟩ := room_joined gs (⟨hs, fun _ => rfl, fun c l on => hs.nest 0 c l s0 on,
        fun _ => rfl⟩ : Room Good Le True (copy s 0) s) rm
      have ld : Three Good Le (door (copy s 0)) :=
        ⟨⟨1, rfl⟩, fun _ _ => gs, fun _ _ _ _ _ => self _ gs⟩
      have step : OneMove m (door (copy s 0)) := by
        refine ⟨.inl 0, by simp [m, door], fun j n => ?_⟩
        rcases j with c | ⟨c, d⟩
        · rcases fin3 c with e | e | e <;> subst e
          · exact absurd rfl n
          · rfl
          · rfl
        · rfl
      exact ⟨_, _, inA ld rfl, (w.mono fun _ k => k.legal).append (.move rm.legal step (.stop ld))⟩
  constructor
  · intro s t hs ht
    obtain ⟨s', a, as', wa⟩ := home s hs
    obtain ⟨t', b, bt', wb⟩ := home t ht
    obtain ⟨c, wc⟩ := room_joined ge as' bt'
    obtain ⟨b', wb', _, _⟩ := wb.reverse
    exact ⟨_, wa.append ((wc.mono fun _ k => k.legal).append wb')⟩
  · intro s t a b wa wb
    exact glue_flat (A := Room Good Le False e) (B := Lies Good Le) (fun _ k => k.legal) cover
      (fun h k => room_flat ge h k)
      (fun h k => room_flat h.first.2.1 (lies_room apart h) (lies_room apart k)) meet home wa wb

end Copies

/-! ### The machine plays the puzzle with its loops -/

/-- What the written proofs must satisfy. `Good x d` says that `d` is a correct proof for the
visible position `x`. `Le d d'` says that `d'` is correct wherever `d` is, as for two faces of
which the first lies in the second.

* `accept`: a correct proof exists only for a legal position.
* `apart`: two correct proofs for one position never differ in just one piece.
* `self`: every correct proof is above itself.
* `point`: every legal position has a correct proof below all its correct proofs.
* `edge`: every legal move has a proof that is correct before and after the move and lies below
  all proofs of this kind.
* `square`: every legal square has a proof that is correct at its four corners. -/
structure Proofs (R : (V → Bool) → Prop) (Good : (V → Bool) → (D → Bool) → Prop)
    (Le : (D → Bool) → (D → Bool) → Prop) : Prop where
  accept : ∀ x d, Good x d → R x
  apart : ∀ x p q, Good x p → Good x q → ¬ OneMove p q
  self : ∀ x p, Good x p → Le p p
  point : ∀ x, R x → ∃ e, Good x e ∧ ∀ d, Good x d → Le e d
  edge : ∀ x y, R x → R y → OneMove x y →
    ∃ e, (Good x e ∧ Good y e) ∧ ∀ d, Good x d ∧ Good y d → Le e d
  square : ∀ x y z u i j, i ≠ j → R x → R y → R z → R u → Flip i x y → Flip j y z →
    Flip j x u → Flip i u z → ∃ d, Good x d ∧ Good y d ∧ Good z d ∧ Good u d

theorem three_both {G G' : (D → Bool) → Prop} {Le : (D → Bool) → (D → Bool) → Prop}
    (h : Hid D → Bool) : Three (fun d => G d ∧ G' d) Le h ↔ Three G Le h ∧ Three G' Le h :=
  ⟨fun a => ⟨⟨a.some, fun c k => (a.good c k).1, a.nest⟩, ⟨a.some, fun c k => (a.good c k).2, a.nest⟩⟩,
    fun ⟨a, b⟩ => ⟨a.some, fun c k => ⟨a.good c k, b.good c k⟩, a.nest⟩⟩

/-- All switches are on and every copy holds `d`. -/
def full (d : D → Bool) : Hid D → Bool
  | .inl _ => true
  | .inr (_, i) => d i

theorem three_full {G : (D → Bool) → Prop} {Le : (D → Bool) → (D → Bool) → Prop} {d : D → Bool}
    (g : G d) (self : Le d d) : Three G Le (full d) :=
  ⟨⟨0, rfl⟩, fun _ _ => g, fun _ _ _ _ _ => self⟩

/-- The hidden pieces of the machine with three copies keep the loops. -/
theorem three_tight [Listed D] {R : (V → Bool) → Prop} {Good : (V → Bool) → (D → Bool) → Prop}
    {Le : (D → Bool) → (D → Bool) → Prop} (P : Proofs R Good Le) :
    Tight R fun x => Three (Good x) Le where
  fit x _ a := by
    obtain ⟨c, k⟩ := a.some
    exact P.accept x _ (a.good c k)
  fill x r := by
    obtain ⟨e, g, _⟩ := P.point x r
    exact ⟨full e, three_full g (P.self x e g)⟩
  joined x h g a b := by
    obtain ⟨c, k⟩ := a.some
    obtain ⟨e, ge, least⟩ := P.point x (P.accept x _ (a.good c k))
    exact (one_class (P.apart x) (P.self x) ge least).1 a b
  flat x h g a b wa wb := by
    obtain ⟨c, k⟩ := wa.first.some
    obtain ⟨e, ge, least⟩ := P.point x (P.accept x _ (wa.first.good c k))
    exact (one_class (P.apart x) (P.self x) ge least).2 wa wb
  edge x y rx ry m := by
    obtain ⟨e, ⟨gx, gy⟩, _⟩ := P.edge x y rx ry m
    exact ⟨full e, three_full gx (P.self x e gx), three_full gy (P.self x e gx)⟩
  edge_joined x y h g m a b := by
    obtain ⟨c, k⟩ := a.1.some
    obtain ⟨e, ge, least⟩ := P.edge x y (P.accept x _ (a.1.good c k))
      (P.accept y _ (a.2.good c k)) m
    obtain ⟨w, hw⟩ := (one_class (Good := fun d => Good x d ∧ Good y d) (Le := Le)
      (fun p q gp gq => P.apart x p q gp.1 gq.1) (fun p gp => P.self x p gp.1) ge least).1
      ((three_both h).2 a) ((three_both g).2 b)
    exact ⟨w, hw.mono fun k => (three_both k).1⟩
  square x y z u i j n rx ry rz ru f g f' g' := by
    obtain ⟨d, gx, gy, gz, gu⟩ := P.square x y z u i j n rx ry rz ru f g f' g'
    have self := P.self x d gx
    exact ⟨full d, three_full gx self, three_full gy self, three_full gz self, three_full gu self⟩

/-- **Three copies keep the loops.** Let written proofs be as in `Proofs`. Then the machine with
three copies shows exactly the legal positions. Every solution can be played between any two
states that show its ends, with no extra visible move. Two plays with the same ends deform into
each other exactly when the solutions that they show do. -/
theorem three_copies [Listed D] {R : (V → Bool) → Prop} {Good : (V → Bool) → (D → Bool) → Prop}
    {Le : (D → Bool) → (D → Bool) → Prop} (P : Proofs R Good Le) :
    SameLoops Sum.inl R (Full fun x => Three (Good x) Le) := same_loops (three_tight P)

/-! ### Written faces of dimension at most two

The puzzle is given by rules `F` on `n` visible pieces and hidden pieces `W`, for instance by a
circuit with one hidden piece for each gate. A written proof names two settings. The settings
between them form a face. Two counters make sure that each of the two settings has at most one
piece up that the other has down. So the face has dimension at most two, and its corners are the
two settings, the setting `low` where both are up and the setting `high` where one is up. All four
corners are checked against the rules. -/

section Faces

open CompactMachine (Rule Meets Readable Clean)

variable {n : Nat} {W : Type} {F : List (Rule (Fin n ⊕ W))} {x y z u p q : Fin n → Bool}

/-- The pieces of one written proof. The pieces with `twin = true` repeat the others. -/
inductive Sheet (n : Nat) (W : Type)
  | low (v : Fin n)
  | high (v : Fin n)
  | mid (twin side : Bool) (v : Fin n)
  | count (twin side : Bool) (j : Fin (n + 1))
  | work (corner : Fin 4) (w : W)

/-- The four corners. -/
def corner : Fin 4 → Fin n → Sheet n W
  | 0, v => .low v
  | 1, v => .mid false false v
  | 2, v => .mid false true v
  | 3, v => .high v

/-- What a correct proof `d` for the position `x` has to satisfy. -/
structure Checked (F : List (Rule (Fin n ⊕ W))) (x : Fin n → Bool) (d : Sheet n W → Bool) :
    Prop where
  above : ∀ v, d (.low v) = true → x v = true
  below : ∀ v, x v = true → d (.high v) = true
  under : ∀ b v, d (.low v) = true → d (.mid false b v) = true
  both : ∀ v, d (.mid false false v) = true → d (.mid false true v) = true → d (.low v) = true
  over : ∀ b v, d (.mid false b v) = true → d (.high v) = true
  either : ∀ v, d (.high v) = true → d (.mid false false v) = true ∨ d (.mid false true v) = true
  keeps : ∀ b (v : Fin n), d (.count false b v.castSucc) = true → d (.count false b v.succ) = true
  marks : ∀ b v, d (.mid false b v) = true → d (.mid false (!b) v) = true ∨
    d (.count false b v.succ) = true
  once : ∀ b v, d (.count false b v.castSucc) = true → d (.mid false b v) = true →
    d (.mid false (!b) v) = true
  twins : ∀ b v, d (.mid false b v) = d (.mid true b v)
  counts : ∀ b j, d (.count false b j) = d (.count true b j)
  passes : ∀ k, Meets F (CompactMachine.join (fun v => d (corner k v)) fun w => d (.work k w))

/-- The face of `d` lies in the face of `d'`. -/
def Inside (d d' : Sheet n W → Bool) : Prop :=
  ∀ v, (d' (.low v) = true → d (.low v) = true) ∧ (d (.high v) = true → d' (.high v) = true)

/-- Once a counter is up it stays up. -/
theorem stays_up {d : Sheet n W → Bool} (ok : Checked F x d) {b : Bool} {i : Nat} (hi : i < n + 1)
    (up : d (.count false b ⟨i, hi⟩) = true) :
    ∀ k (hk : i + k < n + 1), d (.count false b ⟨i + k, hk⟩) = true
  | 0, _ => up
  | k + 1, hk => by
    have small : i + k < n := by omega
    exact ok.keeps b ⟨i + k, small⟩ (stays_up ok hi up k (by omega))

/-- Each of the two settings has at most one piece up that the other has down. -/
theorem one_mark {d : Sheet n W → Bool} (ok : Checked F x d) {b : Bool} {i j : Fin n}
    (hi : d (.mid false b i) = true) (li : d (.mid false (!b) i) = false)
    (hj : d (.mid false b j) = true) (lj : d (.mid false (!b) j) = false) : i = j := by
  have no : ∀ a c : Fin n, a.val < c.val → d (.mid false b a) = true →
      d (.mid false (!b) a) = false → d (.mid false b c) = true →
      d (.mid false (!b) c) = false → False := by
    intro a c ac ha la hc lc
    have up := (ok.marks b a ha).resolve_left (by rw [la]; simp)
    have far := stays_up ok (i := a.val + 1) (by omega) up (c.val - (a.val + 1)) (by omega)
    have e : (⟨a.val + 1 + (c.val - (a.val + 1)), by omega⟩ : Fin (n + 1)) = c.castSucc := by
      apply Fin.ext
      show a.val + 1 + (c.val - (a.val + 1)) = c.val
      omega
    rw [e] at far
    have := ok.once b c far hc
    rw [lc] at this
    exact Bool.noConfusion this
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact (no i j h hi li hj lj).elim
  · exact h
  · exact (no j i h hj lj hi li).elim

/-- A position in a checked face is one of its corners, so it is legal. -/
theorem checked_accept {d : Sheet n W → Bool} (ok : Checked F x d) : Readable F x := by
  have side : ∀ b, (∀ v, d (.mid false b v) = true → d (.mid false (!b) v) = false → x v = true) ∨
      (∀ v, d (.mid false b v) = true → d (.mid false (!b) v) = false → x v = false) := by
    intro b
    by_cases h : ∃ v, d (.mid false b v) = true ∧ d (.mid false (!b) v) = false ∧ x v = true
    · obtain ⟨v, h1, h2, h3⟩ := h
      exact Or.inl fun u k1 k2 => by rw [one_mark ok k1 k2 h1 h2]; exact h3
    · refine Or.inr fun u k1 k2 => ?_
      cases e : x u with
      | false => rfl
      | true => exact absurd ⟨u, k1, k2, e⟩ h
  have is : ∀ k, (∀ v, d (corner k v) = x v) → Readable F x := by
    intro k e
    have := ok.passes k
    rw [show (fun v => d (corner k v)) = x from funext e] at this
    exact ⟨_, this⟩
  rcases side false with h | h <;> rcases side true with h' | h'
  · refine is 3 fun v => ?_
    have h : d (.mid false false v) = true → d (.mid false true v) = false → x v = true := h v
    have h' : d (.mid false true v) = true → d (.mid false false v) = false → x v = true := h' v
    have a := ok.below v
    have b := ok.either v
    have c := ok.above v
    have e := ok.both v
    show d (.high v) = x v
    revert h h' a b c e
    cases d (.mid false false v) <;> cases d (.mid false true v) <;> cases d (.high v) <;>
      cases d (.low v) <;> cases x v <;> simp
  · refine is 1 fun v => ?_
    have h : d (.mid false false v) = true → d (.mid false true v) = false → x v = true := h v
    have h' : d (.mid false true v) = true → d (.mid false false v) = false → x v = false := h' v
    have a := ok.below v
    have b := ok.either v
    have c := ok.above v
    have e := ok.both v
    show d (.mid false false v) = x v
    revert h h' a b c e
    cases d (.mid false false v) <;> cases d (.mid false true v) <;> cases d (.high v) <;>
      cases d (.low v) <;> cases x v <;> simp
  · refine is 2 fun v => ?_
    have h : d (.mid false false v) = true → d (.mid false true v) = false → x v = false := h v
    have h' : d (.mid false true v) = true → d (.mid false false v) = false → x v = true := h' v
    have a := ok.below v
    have b := ok.either v
    have c := ok.above v
    have e := ok.both v
    show d (.mid false true v) = x v
    revert h h' a b c e
    cases d (.mid false false v) <;> cases d (.mid false true v) <;> cases d (.high v) <;>
      cases d (.low v) <;> cases x v <;> simp
  · refine is 0 fun v => ?_
    have h : d (.mid false false v) = true → d (.mid false true v) = false → x v = false := h v
    have h' : d (.mid false true v) = true → d (.mid false false v) = false → x v = false := h' v
    have a := ok.below v
    have b := ok.either v
    have c := ok.above v
    have e := ok.both v
    show d (.low v) = x v
    revert h h' a b c e
    cases d (.mid false false v) <;> cases d (.mid false true v) <;> cases d (.high v) <;>
      cases d (.low v) <;> cases x v <;> simp

/-- The four corners of the face between `p` and `q`. -/
def four (p q : Fin n → Bool) : Fin 4 → Fin n → Bool
  | 0, v => p v && q v
  | 1, v => p v
  | 2, v => q v
  | 3, v => p v || q v

/-- The setting `p` for `side = false` and the setting `q` for `side = true`. -/
def pair (p q : Fin n → Bool) : Bool → Fin n → Bool
  | false => p
  | true => q

open Classical in
/-- The face between `p` and `q` can be written down, when its corners are legal and each of the
two settings has at most one piece up that the other has down. -/
theorem write_face (one : ∀ b u v, pair p q b u = true → pair p q (!b) u = false →
      pair p q b v = true → pair p q (!b) v = false → u = v)
    (legal : ∀ k, Readable F (four p q k)) : ∃ d : Sheet n W → Bool,
      (∀ v, d (.low v) = (p v && q v)) ∧ (∀ v, d (.high v) = (p v || q v)) ∧
      ∀ x : Fin n → Bool, (∀ v, p v = true → q v = true → x v = true) →
        (∀ v, x v = true → p v = true ∨ q v = true) → Checked F x d := by
  let w : Fin 4 → W → Bool := fun k => (legal k).choose
  have hw : ∀ k, Meets F (CompactMachine.join (four p q k) (w k)) := fun k => (legal k).choose_spec
  let d : Sheet n W → Bool := fun i => match i with
    | .low v => p v && q v
    | .high v => p v || q v
    | .mid _ b v => pair p q b v
    | .count _ b j => decide (∃ v : Fin n, v.val < j.val ∧ pair p q b v = true ∧
        pair p q (!b) v = false)
    | .work k i => w k i
  refine ⟨d, fun _ => rfl, fun _ => rfl, fun x h1 h2 => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · intro v h
    have h : (p v && q v) = true := h
    rw [Bool.and_eq_true] at h
    exact h1 v h.1 h.2
  · intro v h
    show (p v || q v) = true
    rw [Bool.or_eq_true]
    exact h2 v h
  · intro b v h
    have h : (p v && q v) = true := h
    rw [Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro v h h'
    show (p v && q v) = true
    rw [Bool.and_eq_true]
    exact ⟨h, h'⟩
  · intro b v h
    show (p v || q v) = true
    rw [Bool.or_eq_true]
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · intro v h
    have h : (p v || q v) = true := h
    rw [Bool.or_eq_true] at h
    exact h
  · intro b v h
    obtain ⟨u, l, k⟩ := of_decide_eq_true h
    have l : u.val < v.val := l
    exact decide_eq_true ⟨u, show u.val < v.val + 1 by omega, k⟩
  · intro b v h
    cases e : pair p q (!b) v with
    | true => exact Or.inl e
    | false => exact Or.inr (decide_eq_true ⟨v, show v.val < v.val + 1 by omega, h, e⟩)
  · intro b v h h'
    obtain ⟨u, l, k1, k2⟩ := of_decide_eq_true h
    have l : u.val < v.val := l
    cases e : pair p q (!b) v with
    | true => exact e
    | false =>
      have := one b u v k1 k2 h' e
      rw [this] at l
      exact absurd l (Nat.lt_irrefl _)
  · intro k
    have : (fun v => d (corner k v)) = four p q k := by
      funext v
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    rw [this]
    exact hw k

/-- No two hidden settings that pass the rules at one position differ in just one piece. This is
so for a circuit, because its gates have only one right value. -/
def Firm (F : List (Rule (Fin n ⊕ W))) : Prop :=
  ∀ x w w', Meets F (CompactMachine.join x w) → Meets F (CompactMachine.join x w') → ¬ OneMove w w'

/-- Two correct proofs for one position never differ in just one piece. -/
theorem checked_apart (firm : Firm F) {a b : Sheet n W → Bool} (ha : Checked F x a)
    (hb : Checked F x b) : ¬ OneMove a b := by
  intro ⟨i, ne, o⟩
  have mids : (∀ t c v, i ≠ .mid t c v) → ∀ t c v, b (.mid t c v) = a (.mid t c v) :=
    fun h t c v => o _ fun e => h t c v e.symm
  cases i with
  | low v =>
    have m := mids (by simp)
    apply ne
    have a1 := ha.under false v
    have a2 := ha.under true v
    have a3 := ha.both v
    have b1 := hb.under false v
    have b2 := hb.under true v
    have b3 := hb.both v
    rw [m] at b1 b2 b3
    rw [m] at b3
    revert a1 a2 a3 b1 b2 b3
    cases a (.low v) <;> cases b (.low v) <;> cases a (.mid false false v) <;>
      cases a (.mid false true v) <;> simp
  | high v =>
    have m := mids (by simp)
    apply ne
    have a1 := ha.over false v
    have a2 := ha.over true v
    have a3 := ha.either v
    have b1 := hb.over false v
    have b2 := hb.over true v
    have b3 := hb.either v
    rw [m] at b1 b2 b3
    rw [m] at b3
    revert a1 a2 a3 b1 b2 b3
    cases a (.high v) <;> cases b (.high v) <;> cases a (.mid false false v) <;>
      cases a (.mid false true v) <;> simp
  | mid t c v =>
    have h := o (.mid (!t) c v) (by cases t <;> simp)
    have ea := ha.twins c v
    have eb := hb.twins c v
    cases t
    · exact ne (eb.trans (h.trans ea.symm))
    · exact ne (eb.symm.trans (h.trans ea))
  | count t c j =>
    have h := o (.count (!t) c j) (by cases t <;> simp)
    have ea := ha.counts c j
    have eb := hb.counts c j
    cases t
    · exact ne (eb.trans (h.trans ea.symm))
    · exact ne (eb.symm.trans (h.trans ea))
  | work k w =>
    have same : (fun v => b (corner k v)) = fun v => a (corner k v) := by
      funext v
      match k with
      | 0 => exact o _ (by simp [corner])
      | 1 => exact o _ (by simp [corner])
      | 2 => exact o _ (by simp [corner])
      | 3 => exact o _ (by simp [corner])
    have pb := hb.passes k
    rw [same] at pb
    exact firm _ _ _ (ha.passes k) pb ⟨w, ne, fun w' n' => o _ (by simp [n'])⟩

theorem not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

/-- The face of a single position. -/
theorem point_face (rx : Readable F x) : ∃ d : Sheet n W → Bool, (∀ v, d (.low v) = (x v && x v)) ∧
    (∀ v, d (.high v) = (x v || x v)) ∧ Checked F x d := by
  obtain ⟨d, lo, hi, good⟩ := write_face (F := F) (p := x) (q := x)
    (by intro b u v h1 h2; cases b <;> exact absurd (h1.symm.trans h2) (by simp))
    (by
      intro k
      have : four x x k = x := by
        funext v
        match k with
        | 0 => exact Bool.and_self _
        | 1 => rfl
        | 2 => rfl
        | 3 => exact Bool.or_self _
      rw [this]; exact rx)
  exact ⟨d, lo, hi, good x (fun _ h _ => h) (fun _ h => Or.inl h)⟩

/-- The face of a legal move. -/
theorem edge_face (rx : Readable F x) (ry : Readable F y) (m : OneMove x y) :
    ∃ d : Sheet n W → Bool, (∀ v, d (.low v) = (x v && y v)) ∧
      (∀ v, d (.high v) = (x v || y v)) ∧ Checked F x d ∧ Checked F y d := by
  obtain ⟨i, ni, o⟩ := m
  have only : ∀ b u, pair x y b u = true → pair x y (!b) u = false → u = i := by
    intro b u h1 h2
    refine Classical.byContradiction fun n => ?_
    have e := o u n
    cases b
    · have h1 : x u = true := h1
      have h2 : y u = false := h2
      rw [e, h1] at h2; exact Bool.noConfusion h2
    · have h1 : y u = true := h1
      have h2 : x u = false := h2
      rw [e, h2] at h1; exact Bool.noConfusion h1
  obtain ⟨d, lo, hi, good⟩ := write_face (F := F) (p := x) (q := y)
    (fun b u v h1 h2 h3 h4 => (only b u h1 h2).trans (only b v h3 h4).symm)
    (by
      intro k
      match k with
      | 1 => exact rx
      | 2 => exact ry
      | 0 =>
        cases xi : x i with
        | true =>
          have : four x y 0 = y := funext fun v => by
            show (x v && y v) = y v
            by_cases e : v = i
            · rw [e, xi, Bool.true_and]
            · rw [o v e, Bool.and_self]
          rw [this]; exact ry
        | false =>
          have : four x y 0 = x := funext fun v => by
            show (x v && y v) = x v
            by_cases e : v = i
            · rw [e, xi, Bool.false_and]
            · rw [o v e, Bool.and_self]
          rw [this]; exact rx
      | 3 =>
        cases xi : x i with
        | true =>
          have : four x y 3 = x := funext fun v => by
            show (x v || y v) = x v
            by_cases e : v = i
            · rw [e, xi, Bool.true_or]
            · rw [o v e, Bool.or_self]
          rw [this]; exact rx
        | false =>
          have : four x y 3 = y := funext fun v => by
            show (x v || y v) = y v
            by_cases e : v = i
            · rw [e, xi, Bool.false_or]
            · rw [o v e, Bool.or_self]
          rw [this]; exact ry)
  exact ⟨d, lo, hi, good x (fun _ h _ => h) (fun _ h => Or.inl h),
    good y (fun _ _ h => h) (fun _ h => Or.inr h)⟩

/-- Written faces are proofs in the sense of `Proofs`. -/
theorem faces_proofs (firm : Firm F) : Proofs (Readable F) (Checked F) Inside where
  accept _ _ ok := checked_accept ok
  apart _ _ _ ha hb := checked_apart firm ha hb
  self _ _ _ := fun _ => ⟨id, id⟩
  point x rx := by
    obtain ⟨d, lo, hi, good⟩ := point_face rx
    refine ⟨d, good, fun d' ok v => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [lo, ok.above v h]; rfl
    · rw [hi, Bool.or_self] at h
      exact ok.below v h
  edge x y rx ry m := by
    obtain ⟨d, lo, hi, gx, gy⟩ := edge_face rx ry m
    refine ⟨d, ⟨gx, gy⟩, fun d' ok v => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [lo, ok.1.above v h, ok.2.above v h]; rfl
    · rw [hi, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ok.1.below v h
      · exact ok.2.below v h
  square x y z u i j ij rx ry rz ru f g f' _ := by
    have ji : j ≠ i := fun e => ij e.symm
    have yi := not_of_ne f.1
    have yj := f.2 j ji
    have yv := f.2
    have uj := not_of_ne f'.1
    have ui := f'.2 i ij
    have uv := f'.2
    have zi : z i = !x i := (g.2 i ij).trans yi
    have zj : z j = !x j := by rw [not_of_ne g.1, yj]
    have zv : ∀ v, v ≠ i → v ≠ j → z v = x v := fun v h1 h2 => (g.2 v h2).trans (f.2 v h1)
    have cases3 : ∀ {P : Fin n → Prop}, P i → P j → (∀ v, v ≠ i → v ≠ j → P v) → ∀ v, P v := by
      intro P pi pj pv v
      by_cases e : v = i
      · rw [e]; exact pi
      · by_cases e' : v = j
        · rw [e']; exact pj
        · exact pv v e e'
    -- It is enough to name the two middle corners.
    have done : ∀ p q : Fin n → Bool, Readable F p → Readable F q →
        (Readable F fun v => p v && q v) → (Readable F fun v => p v || q v) →
        p i = (!q i) → p j = (!q j) → p i = (!p j) → (∀ v, v ≠ i → v ≠ j → p v = x v) →
        (∀ v, v ≠ i → v ≠ j → q v = x v) →
        ∃ d, Checked F x d ∧ Checked F y d ∧ Checked F z d ∧ Checked F u d := by
      intro p q rp rq rl rh ei ej ep pv qv
      obtain ⟨d, _, _, good⟩ := write_face (F := F) (p := p) (q := q)
        (by
          have only : ∀ b v, pair p q b v = true → pair p q (!b) v = false →
              (v = i ∧ p i = !b) ∨ (v = j ∧ p i = b) := by
            intro b
            refine cases3 ?_ ?_ ?_
            · intro h1 h2
              refine Or.inl ⟨rfl, ?_⟩
              cases b
              · exact h1
              · exact h2
            · intro h1 h2
              refine Or.inr ⟨rfl, ?_⟩
              rw [ep]
              cases b
              · have h1 : p j = true := h1
                rw [h1]; rfl
              · have h2 : p j = false := h2
                rw [h2]; rfl
            · intro v n1 n2 h1 h2
              have a := pv v n1 n2
              have b' := qv v n1 n2
              cases b
              · have h1 : p v = true := h1
                have h2 : q v = false := h2
                rw [h1] at a; rw [h2, ← a] at b'; exact Bool.noConfusion b'
              · have h1 : q v = true := h1
                have h2 : p v = false := h2
                rw [h2] at a; rw [h1, ← a] at b'; exact Bool.noConfusion b'
          intro b v w h1 h2 h3 h4
          rcases only b v h1 h2 with ⟨e, k⟩ | ⟨e, k⟩ <;> rcases only b w h3 h4 with ⟨e', k'⟩ | ⟨e', k'⟩
          · exact e.trans e'.symm
          · rw [k] at k'; cases b <;> exact Bool.noConfusion k'
          · rw [k] at k'; cases b <;> exact Bool.noConfusion k'
          · exact e.trans e'.symm)
        (by
          intro k
          match k with
          | 0 => exact rl
          | 1 => exact rp
          | 2 => exact rq
          | 3 => exact rh)
      have fits : ∀ t : Fin n → Bool, (∀ v, v ≠ i → v ≠ j → t v = x v) → Checked F t d := by
        intro t tv
        refine good t (cases3 ?_ ?_ ?_) (cases3 ?_ ?_ ?_)
        · intro h1 h2; rw [ei, h2] at h1; exact Bool.noConfusion h1
        · intro h1 h2; rw [ej, h2] at h1; exact Bool.noConfusion h1
        · intro v n1 n2 h1 _; rw [tv v n1 n2, ← pv v n1 n2]; exact h1
        · intro _; rw [ei]; cases q i <;> simp
        · intro _; rw [ej]; cases q j <;> simp
        · intro v n1 n2 h; rw [pv v n1 n2, ← tv v n1 n2]; exact Or.inl h
      exact ⟨d, fits x fun _ _ _ => rfl, fits y fun v n1 _ => yv v n1, fits z zv,
        fits u fun v _ n2 => uv v n2⟩
    have swap : ∀ {a b : Fin n → Bool}, (∀ v, a v = b v) → Readable F b → Readable F a :=
      fun h r => by rw [funext h]; exact r
    cases xi : x i <;> cases xj : x j
    · refine done y u ry ru (swap ?_ rx) (swap ?_ rz) ?_ ?_ ?_ (fun v n1 _ => yv v n1)
        fun v _ n2 => uv v n2
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [yi, ui, xi]
        · simp [yj, uj, xj]
        · simp [yv v n1, uv v n2]
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [yi, ui, zi, xi]
        · simp [yj, uj, zj, xj]
        · simp [yv v n1, uv v n2, zv v n1 n2]
      · simp [yi, ui]
      · simp [yj, uj]
      · simp [yi, yj, xi, xj]
    · refine done x z rx rz (swap ?_ ru) (swap ?_ ry) ?_ ?_ ?_ (fun _ _ _ => rfl) zv
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [zi, ui, xi]
        · simp [zj, uj, xj]
        · simp [zv v n1 n2, uv v n2]
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [zi, yi, xi]
        · simp [zj, yj, xj]
        · simp [zv v n1 n2, yv v n1]
      · simp [zi]
      · simp [zj]
      · simp [xi, xj]
    · refine done x z rx rz (swap ?_ ry) (swap ?_ ru) ?_ ?_ ?_ (fun _ _ _ => rfl) zv
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [zi, yi, xi]
        · simp [zj, yj, xj]
        · simp [zv v n1 n2, yv v n1]
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [zi, ui, xi]
        · simp [zj, uj, xj]
        · simp [zv v n1 n2, uv v n2]
      · simp [zi]
      · simp [zj]
      · simp [xi, xj]
    · refine done y u ry ru (swap ?_ rz) (swap ?_ rx) ?_ ?_ ?_ (fun v n1 _ => yv v n1)
        fun v _ n2 => uv v n2
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [yi, ui, zi, xi]
        · simp [yj, uj, zj, xj]
        · simp [yv v n1, uv v n2, zv v n1 n2]
      · refine cases3 ?_ ?_ fun v n1 n2 => ?_
        · simp [yi, ui, xi]
        · simp [yj, uj, xj]
        · simp [yv v n1, uv v n2]
      · simp [yi, ui]
      · simp [yj, uj]
      · simp [yi, yj, xi, xj]

end Faces

/-! ### Counting pieces and rules -/

/-- The number of pieces in the list. -/
def size (α : Type) [Listed α] : Nat := (Listed.all : List α).length

instance {A B : Type} [Listed A] [Listed B] : Listed (A ⊕ B) :=
  ⟨Listed.all.map .inl ++ Listed.all.map .inr, fun a => by
    cases a <;> simp [Listed.complete]⟩

theorem size_sum {A B : Type} [Listed A] [Listed B] : size (A ⊕ B) = size A + size B := by
  show (Listed.all.map Sum.inl ++ Listed.all.map Sum.inr : List (A ⊕ B)).length = _
  simp [size]

theorem length_bind {α β : Type} {f : α → List β} {m : Nat} (h : ∀ a, (f a).length = m) :
    ∀ l : List α, (l.bind f).length = m * l.length
  | [] => rfl
  | a :: l => by
    rw [List.bind_cons, List.length_append, h, length_bind h l, List.length_cons, Nat.mul_succ]
    omega

theorem count_bind {α β : Type} {f : α → List β} {t : β → Bool} {m : Nat}
    (h : ∀ a, (f a).countP t = m) : ∀ l : List α, (l.bind f).countP t = m * l.length
  | [] => rfl
  | a :: l => by
    rw [List.bind_cons, List.countP_append, h, count_bind h l, List.length_cons, Nat.mul_succ]
    omega

theorem size_times {A B : Type} [Listed A] [Listed B] : size (A × B) = size B * size A := by
  show ((Listed.all : List A).bind fun j => (Listed.all : List B).map fun k => (j, k)).length = _
  exact length_bind (fun a => by rw [List.length_map]; rfl) _

theorem fins_length : ∀ n : Nat, (fins n).length = n
  | 0 => rfl
  | n + 1 => by simp [fins, fins_length n]

theorem size_fin (n : Nat) : size (Fin n) = n := fins_length n

theorem size_bool : size Bool = 2 := rfl

/-! ### Cutting only the long rules -/

section Cut

open CompactMachine (Rule Meets Clean rename)

variable {G F : List (Rule I)} {s : I → Bool}

theorem meets_cons {c : Rule I} : Meets (c :: G) s ↔ CompactMachine.Holds c s ∧ Meets G s :=
  List.forall_mem_cons

theorem meets_nil : Meets ([] : List (Rule I)) s ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => absurd h (List.not_mem_nil _)⟩

theorem meets_all {α : Type} [Listed α] {f : α → List (Rule I)} :
    Meets ((Listed.all : List α).bind f) s ↔ ∀ a, Meets (f a) s :=
  ⟨fun h a c hc => h c (List.mem_bind.2 ⟨a, Listed.complete a, hc⟩), fun h c hc =>
    let ⟨a, _, k⟩ := List.mem_bind.1 hc
    h a c k⟩

/-- Hidden pieces that keep the loops still do so when the visible pieces obey further rules. -/
theorem also {H : Type} {R : (V → Bool) → Prop} {L : (V → Bool) → (H → Bool) → Prop}
    (T : Tight R L) (P : (V → Bool) → Prop) :
    Tight (fun x => P x ∧ R x) fun x h => P x ∧ L x h where
  fit x h a := ⟨a.1, T.fit x h a.2⟩
  fill x r := let ⟨h, k⟩ := T.fill x r.2; ⟨h, r.1, k⟩
  joined x h g a b := let ⟨w, k⟩ := T.joined x h g a.2 b.2; ⟨w, k.mono fun _ l => ⟨a.1, l⟩⟩
  flat x h g a b k l := by
    have up : ∀ {h a b}, P x → Deform (L x) h a b → Deform (fun h => P x ∧ L x h) h a b := by
      intro h a b px d
      induction d with
      | refl _ _ => exact .refl _ _
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | cons o m _ ih => exact .cons ⟨px, o⟩ m ih
      | back _ o m => exact .back _ ⟨px, o⟩ m
      | square _ n o1 o2 o3 f g f' g' =>
        exact .square _ n ⟨px, o1⟩ ⟨px, o2⟩ ⟨px, o3⟩ f g f' g'
    exact up k.first.1 (T.flat x h g a b (k.mono fun _ o => o.2) (l.mono fun _ o => o.2))
  edge x y rx ry m := let ⟨h, a, b⟩ := T.edge x y rx.2 ry.2 m; ⟨h, ⟨rx.1, a⟩, ry.1, b⟩
  edge_joined x y h g m a b :=
    let ⟨w, k⟩ := T.edge_joined x y h g m ⟨a.1.2, a.2.2⟩ ⟨b.1.2, b.2.2⟩
    ⟨w, k.mono fun _ l => ⟨⟨a.1.1, l.1⟩, a.2.1, l.2⟩⟩
  square x y z u i j n rx ry rz ru f g f' g' :=
    let ⟨h, a, b, c, d⟩ := T.square x y z u i j n rx.2 ry.2 rz.2 ru.2 f g f' g'
    ⟨h, ⟨rx.1, a⟩, ⟨ry.1, b⟩, ⟨rz.1, c⟩, ru.1, d⟩

/-- The rule names more than three pieces. -/
def long (c : Rule I) : Bool := decide (3 < c.length)

/-- One new piece for each long rule. -/
abbrev Long (G : List (Rule I)) := {c : Rule I // c ∈ G.filter long}

instance (G : List (Rule I)) : Listed (Long G) := ⟨(G.filter long).attach, List.mem_attach _⟩

/-- The two halves of a long rule. -/
def half (G : List (Rule I)) (c : Long G) (k : Fin 2) : List (I × Bool) :=
  if k = 0 then c.1.take 2 else c.1.drop 2

/-- The first two choices, or the new piece is up. -/
def front (G : List (Rule I)) (c : Long G) : Rule (I ⊕ Long G × Fin 1) :=
  (.inr (c, 0), true) :: rename .inl (half G c 0)

/-- The other choices, or the new piece is down. -/
def back (G : List (Rule I)) (c : Long G) : Rule (I ⊕ Long G × Fin 1) :=
  (.inr (c, 0), false) :: rename .inl (half G c 1)

/-- Cut every long rule into two rules. Short rules stay. -/
def cut (G : List (Rule I)) : List (Rule (I ⊕ Long G × Fin 1)) :=
  (G.filter fun c => !long c).map (rename .inl) ++
    ((Listed.all : List (Long G)).map (front G) ++ (Listed.all : List (Long G)).map (back G))

theorem cut_width (small : ∀ c, c ∈ G → c.length ≤ 4) : ∀ c, c ∈ cut G → c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
    have := (List.mem_filter.1 ha).2
    rw [← e]
    simp only [long, Bool.not_eq_true', decide_eq_false_iff_not] at this
    simp only [rename, List.length_map]
    omega
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨a, _, e⟩ := List.mem_map.1 h
      rw [← e]
      simp only [front, half, rename, if_true, List.length_cons, List.length_map, List.length_take]
      omega
    · obtain ⟨a, _, e⟩ := List.mem_map.1 h
      have := small a.1 (List.mem_filter.1 a.2).1
      rw [← e]
      simp only [back, half, rename, if_neg (show ¬ (1 : Fin 2) = 0 by decide), List.length_cons,
        List.length_map, List.length_drop]
      omega

theorem size_long (G : List (Rule I)) : size (Long G × Fin 1) = G.countP long := by
  rw [size_times, size_fin, Nat.one_mul, List.countP_eq_length_filter]
  show (G.filter long).attach.length = _
  rw [List.length_attach]

theorem cut_length (G : List (Rule I)) : (cut G).length = G.length + G.countP long := by
  have e : (Listed.all : List (Long G)).length = G.countP long := by
    show (G.filter long).attach.length = _
    rw [List.length_attach, List.countP_eq_length_filter]
  have s : G.length = G.countP long + (G.filter fun c => !long c).length := by
    rw [← List.countP_eq_length_filter, List.length_eq_countP_add_countP long]
    congr 1
    exact List.countP_congr fun c _ => by simp
  simp only [cut, List.length_append, List.length_map, e]
  omega

/-- **Cutting long rules keeps the loops.** -/
theorem cut_keeps (sharp : ∀ c, c ∈ G → 3 < c.length → CompactMachine.Sharp c) :
    SameLoops Sum.inl (Meets G) (Meets (cut G)) := by
  have S : LoopsKept.Sharp (half G) := by
    intro c v k k' h h'
    have inside : ∀ {b : Bool} {k : Fin 2}, (v, b) ∈ half G c k → (v, b) ∈ c.1 := by
      intro b k h
      unfold half at h
      split at h
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    have m := List.mem_filter.1 c.2
    exact sharp c.1 m.1 (of_decide_eq_true m.2) v (inside h) (inside h')
  have T := also (chain_pointer.tight S) (Meets (G.filter fun c => !long c))
  have e1 : (fun x => Meets (G.filter fun c => !long c) x ∧ Written (half G) x) = Meets G := by
    funext x
    have two : ∀ c : Long G, (∃ k, LoopsKept.Holds (half G) x c k) ↔ CompactMachine.Holds c.1 x := by
      intro c
      rw [CompactMachine.cut]
      constructor
      · intro ⟨k, l, hl, e⟩
        unfold half at hl
        split at hl
        · exact Or.inl ⟨l, hl, e⟩
        · exact Or.inr ⟨l, hl, e⟩
      · intro h
        rcases h with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    apply propext
    constructor
    · intro ⟨a, b⟩ c hc
      cases l : long c with
      | true => exact (two ⟨c, List.mem_filter.2 ⟨hc, l⟩⟩).1 (b _)
      | false => exact a c (List.mem_filter.2 ⟨hc, by rw [l]; rfl⟩)
    · intro h
      exact ⟨fun c hc => h c (List.mem_filter.1 hc).1,
        fun c => (two c).2 (h c.1 (List.mem_filter.1 c.2).1)⟩
  have e2 : (Full fun x z => Meets (G.filter fun c => !long c) x ∧
      Chain (LoopsKept.Holds (half G) x) z) = Meets (cut G) := by
    funext t
    apply propext
    unfold cut
    rw [CompactMachine.meets_append, CompactMachine.meets_append, CompactMachine.meets_rename,
      CompactMachine.meets_map, CompactMachine.meets_map]
    have f1 : ∀ c : Long G, CompactMachine.Holds (front G c) t ↔
        (t (.inr (c, 0)) = true ∨ LoopsKept.Holds (half G) (look .inl t) c 0) := by
      intro c
      unfold front
      rw [CompactMachine.holds_cons, CompactMachine.holds_rename]
      exact Iff.rfl
    have f2 : ∀ c : Long G, CompactMachine.Holds (back G c) t ↔
        (t (.inr (c, 0)) = false ∨ LoopsKept.Holds (half G) (look .inl t) c 1) := by
      intro c
      unfold back
      rw [CompactMachine.holds_cons, CompactMachine.holds_rename]
      exact Iff.rfl
    constructor
    · intro ⟨a, b⟩
      refine ⟨a, fun c _ => (f1 c).2 ?_, fun c _ => (f2 c).2 ?_⟩
      · rcases b c 0 rfl with h | h
        · exact Or.inr h
        · exact Or.inl h
      · cases e : t (.inr (c, 0)) with
        | false => exact Or.inl rfl
        | true =>
          rcases b c 1 e with h | h
          · exact Or.inr h
          · exact Bool.noConfusion h
    · intro ⟨a, b, d⟩
      refine ⟨a, fun c k => ?_⟩
      match k with
      | 0 => exact fun _ => ((f1 c).1 (b c (Listed.complete c))).symm
      | 1 =>
        intro h
        have h : t (.inr (c, 0)) = true := h
        rcases (f2 c).1 (d c (Listed.complete c)) with e | e
        · rw [h] at e; exact Bool.noConfusion e
        · exact Or.inl e
  exact e1 ▸ e2 ▸ same_loops T

end Cut

/-! ### The machine as a list of short rules -/

section Machine

open CompactMachine (Rule Meets Readable Clean rename)

variable {n : Nat} {W : Type} {F : List (Rule (Fin n ⊕ W))}

instance [Listed W] : Listed (Sheet n W) where
  all := (Listed.all.map .low ++ Listed.all.map .high) ++
    (((Listed.all : List (Bool × Bool × Fin n)).map fun i => .mid i.1 i.2.1 i.2.2) ++
    (((Listed.all : List (Bool × Bool × Fin (n + 1))).map fun i => .count i.1 i.2.1 i.2.2) ++
      (Listed.all : List (Fin 4 × W)).map fun i => .work i.1 i.2))
  complete i := by
    simp only [List.mem_append, List.mem_map]
    cases i with
    | low v => exact .inl (.inl ⟨v, Listed.complete v, rfl⟩)
    | high v => exact .inl (.inr ⟨v, Listed.complete v, rfl⟩)
    | mid t b v => exact .inr (.inl ⟨(t, b, v), Listed.complete _, rfl⟩)
    | count t b j => exact .inr (.inr (.inl ⟨(t, b, j), Listed.complete _, rfl⟩))
    | work k w => exact .inr (.inr (.inr ⟨(k, w), Listed.complete _, rfl⟩))

theorem size_sheet [Listed W] : size (Sheet n W) = 10 * n + 4 + 4 * size W := by
  have a := @size_times Bool (Bool × Fin n) _ _
  have b := @size_times Bool (Fin n) _ _
  have c := @size_times Bool (Bool × Fin (n + 1)) _ _
  have d := @size_times Bool (Fin (n + 1)) _ _
  have e := @size_times (Fin 4) W _ _
  rw [size_bool] at a b c d
  rw [size_fin] at b d e
  have f : size (Sheet n W) = (size (Fin n) + size (Fin n)) + (size (Bool × Bool × Fin n) +
      (size (Bool × Bool × Fin (n + 1)) + size (Fin 4 × W))) := by
    show (List.length _) = _
    simp only [Listed.all, List.length_append, List.length_map, size]
  rw [f, a, b, c, d, e, size_fin]
  omega

theorem size_hid [Listed W] : size (Hid (Sheet n W)) = 30 * n + 12 * size W + 15 := by
  have a := @size_times (Fin 3) (Sheet n W) _ _
  rw [size_fin] at a
  rw [size_sum, size_fin, a, size_sheet]
  omega

/-- A visible piece. -/
def see (v : Fin n) : Fin n ⊕ Sheet n W := .inl v

/-- Read a corner in place of the visible position. -/
def aim (k : Fin 4) : Fin n ⊕ W → Fin n ⊕ Sheet n W
  | .inl v => .inr (corner k v)
  | .inr w => .inr (.work k w)

/-- Twelve rules for each visible piece that name two pieces each. -/
def easy (v : Fin n) : List (Rule (Fin n ⊕ Sheet n W)) :=
  [[(.inr (.low v), false), (see v, true)], [(see v, false), (.inr (.high v), true)]] ++
    (Listed.all : List Bool).bind fun b =>
      [[(.inr (.low v), false), (.inr (.mid false b v), true)],
       [(.inr (.mid false b v), false), (.inr (.high v), true)],
       [(.inr (.count false b v.castSucc), false), (.inr (.count false b v.succ), true)],
       [(.inr (.mid false b v), false), (.inr (.mid true b v), true)],
       [(.inr (.mid false b v), true), (.inr (.mid true b v), false)]]

/-- The repeated counters agree. -/
def agree (j : Fin (n + 1)) : List (Rule (Fin n ⊕ Sheet n W)) :=
  (Listed.all : List Bool).bind fun b =>
    [[(.inr (.count false b j), false), (.inr (.count true b j), true)],
     [(.inr (.count false b j), true), (.inr (.count true b j), false)]]

/-- Six rules for each visible piece that name three pieces each. -/
def hard (v : Fin n) : List (Rule (Fin n ⊕ Sheet n W)) :=
  [[(.inr (.mid false false v), false), (.inr (.mid false true v), false), (.inr (.low v), true)],
   [(.inr (.high v), false), (.inr (.mid false false v), true), (.inr (.mid false true v), true)]] ++
    (Listed.all : List Bool).bind fun b =>
      [[(.inr (.mid false b v), false), (.inr (.mid false (!b) v), true),
        (.inr (.count false b v.succ), true)],
       [(.inr (.count false b v.castSucc), false), (.inr (.mid false b v), false),
        (.inr (.mid false (!b) v), true)]]

/-- All rules for one written proof. -/
def sheetRules (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Sheet n W)) :=
  (Listed.all : List (Fin n)).bind easy ++ ((Listed.all : List (Fin (n + 1))).bind agree ++
    ((Listed.all : List (Fin n)).bind hard ++
      (Listed.all : List (Fin 4)).bind fun k => F.map (rename (aim k))))

theorem or_two {a b : Bool} : (a = false ∨ b = true) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

theorem or_same {a b : Bool} : ((a = false ∨ b = true) ∧ (a = true ∨ b = false)) ↔ a = b := by
  cases a <;> cases b <;> simp

theorem or_and {a b c : Bool} :
    (a = false ∨ b = false ∨ c = true) ↔ (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> simp

theorem or_or {a b c : Bool} :
    (a = false ∨ b = true ∨ c = true) ↔ (a = true → b = true ∨ c = true) := by
  cases a <;> cases b <;> cases c <;> simp

/-- The rules for one written proof say what they should. -/
theorem sheet_iff (x : Fin n → Bool) (d : Sheet n W → Bool) :
    Meets (sheetRules F) (join x d) ↔ Checked F x d := by
  have e1 : ∀ v, Meets (easy (W := W) v) (join x d) ↔
      ((d (.low v) = true → x v = true) ∧ (x v = true → d (.high v) = true)) ∧
      ∀ b, (d (.low v) = true → d (.mid false b v) = true) ∧
        (d (.mid false b v) = true → d (.high v) = true) ∧
        (d (.count false b v.castSucc) = true → d (.count false b v.succ) = true) ∧
        d (.mid false b v) = d (.mid true b v) := by
    intro v
    unfold easy
    rw [CompactMachine.meets_append, meets_all]
    simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
      and_true]
    refine and_congr (and_congr or_two or_two) (forall_congr' fun b => ?_)
    exact and_congr or_two (and_congr or_two (and_congr or_two or_same))
  have e2 : ∀ j, Meets (agree (W := W) (n := n) j) (join x d) ↔
      ∀ b, d (.count false b j) = d (.count true b j) := by
    intro j
    unfold agree
    rw [meets_all]
    simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
      and_true]
    exact forall_congr' fun b => or_same
  have e3 : ∀ v, Meets (hard (W := W) v) (join x d) ↔
      ((d (.mid false false v) = true → d (.mid false true v) = true → d (.low v) = true) ∧
        (d (.high v) = true → d (.mid false false v) = true ∨ d (.mid false true v) = true)) ∧
      ∀ b, (d (.mid false b v) = true → d (.mid false (!b) v) = true ∨
          d (.count false b v.succ) = true) ∧
        (d (.count false b v.castSucc) = true → d (.mid false b v) = true →
          d (.mid false (!b) v) = true) := by
    intro v
    unfold hard
    rw [CompactMachine.meets_append, meets_all]
    simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
      and_true]
    exact and_congr (and_congr or_and or_or) (forall_congr' fun b => and_congr or_or or_and)
  have e4 : ∀ k, Meets (F.map (rename (aim k))) (join x d) ↔
      Meets F (CompactMachine.join (fun v => d (corner k v)) fun w => d (.work k w)) := by
    intro k
    rw [CompactMachine.meets_rename]
    have : (fun i => join x d (aim k i)) =
        CompactMachine.join (fun v => d (corner k v)) fun w => d (.work k w) := by
      funext i
      cases i <;> rfl
    rw [this]
  unfold sheetRules
  rw [CompactMachine.meets_append, CompactMachine.meets_append, CompactMachine.meets_append,
    meets_all, meets_all, meets_all, meets_all]
  constructor
  · intro ⟨a, b, c, e⟩
    have a := fun v => (e1 v).1 (a v)
    have b := fun j => (e2 j).1 (b j)
    have c := fun v => (e3 v).1 (c v)
    exact ⟨fun v => (a v).1.1, fun v => (a v).1.2, fun b v => ((a v).2 b).1, fun v => (c v).1.1,
      fun b v => ((a v).2 b).2.1, fun v => (c v).1.2, fun b v => ((a v).2 b).2.2.1,
      fun b v => ((c v).2 b).1, fun b v => ((c v).2 b).2, fun b v => ((a v).2 b).2.2.2,
      fun i j => b j i, fun k => (e4 k).1 (e k)⟩
  · intro h
    exact ⟨fun v => (e1 v).2 ⟨⟨h.above v, h.below v⟩, fun b => ⟨h.under b v, h.over b v, h.keeps b v,
      h.twins b v⟩⟩, fun j => (e2 j).2 fun b => h.counts b j,
      fun v => (e3 v).2 ⟨⟨h.both v, h.either v⟩, fun b => ⟨h.marks b v, h.once b v⟩⟩,
      fun k => (e4 k).2 (h.passes k)⟩

/-- Name the pieces of copy `c`. -/
def place (c : Fin 3) : Fin n ⊕ Sheet n W → Fin n ⊕ Hid (Sheet n W)
  | .inl v => .inl v
  | .inr d => .inr (.inr (c, d))

/-- A rule for copy `c`, which applies only while that copy is on. -/
def guarded (c : Fin 3) (r : Rule (Fin n ⊕ Sheet n W)) : Rule (Fin n ⊕ Hid (Sheet n W)) :=
  (.inr (.inl c), false) :: rename (place c) r

/-- While copies `c` and `c'` are on, the face of `c` lies in the face of `c'`. -/
def nested (v : Fin n) (c c' : Fin 3) : List (Rule (Fin n ⊕ Hid (Sheet n W))) :=
  [[(.inr (.inl c), false), (.inr (.inl c'), false), (.inr (.inr (c', .low v)), false),
    (.inr (.inr (c, .low v)), true)],
   [(.inr (.inl c), false), (.inr (.inl c'), false), (.inr (.inr (c, .high v)), false),
    (.inr (.inr (c', .high v)), true)]]

/-- All rules of the machine with three copies. -/
def threeRules (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Hid (Sheet n W))) :=
  [(.inr (.inl 0), true), (.inr (.inl 1), true), (.inr (.inl 2), true)] ::
    (((Listed.all : List (Fin 3)).bind fun c => (sheetRules F).map (guarded c)) ++
      (Listed.all : List (Fin n)).bind fun v => nested v 0 1 ++ (nested v 0 2 ++ nested v 1 2))

theorem guard_iff {c : Fin 3} {G : List (Rule (Fin n ⊕ Sheet n W))} {s : Fin n ⊕ Hid (Sheet n W) → Bool} :
    Meets (G.map (guarded c)) s ↔
      (s (.inr (.inl c)) = true → Meets G (join (look .inl s) (copy (look .inr s) c))) := by
  have read : (fun i => s (place c i)) = join (look .inl s) (copy (look .inr s) c) := by
    funext i
    cases i <;> rfl
  rw [CompactMachine.meets_map, ← read]
  constructor
  · intro all on r hr
    rcases CompactMachine.holds_cons.1 (all r hr) with e | e
    · have e : s (.inr (.inl c)) = false := e
      rw [on] at e; exact Bool.noConfusion e
    · exact CompactMachine.holds_rename.1 e
  · intro all r hr
    apply CompactMachine.holds_cons.2
    cases on : s (.inr (.inl c)) with
    | false => exact Or.inl rfl
    | true => exact Or.inr (CompactMachine.holds_rename.2 (all on r hr))

/-- The rules say exactly what the machine with three copies needs. -/
theorem three_iff : Meets (threeRules F) = Full fun x => Three (Checked F x) Inside := by
  funext s
  apply propext
  have nest : ∀ v c c', Meets (nested (W := W) v c c') s ↔
      (s (.inr (.inl c)) = true → s (.inr (.inl c')) = true →
        ((s (.inr (.inr (c', .low v))) = true → s (.inr (.inr (c, .low v))) = true) ∧
         (s (.inr (.inr (c, .high v))) = true → s (.inr (.inr (c', .high v))) = true))) := by
    intro v c c'
    unfold nested
    simp only [meets_cons, meets_nil, CompactMachine.holds_cons, CompactMachine.holds_nil, or_false,
      and_true]
    cases s (.inr (.inl c)) <;> cases s (.inr (.inl c')) <;> simp [or_two]
  unfold threeRules
  rw [meets_cons, CompactMachine.meets_append, meets_all, meets_all]
  simp only [CompactMachine.holds_cons, CompactMachine.holds_nil, or_false, guard_iff, sheet_iff,
    CompactMachine.meets_append, nest]
  constructor
  · intro ⟨a, b, c⟩
    refine ⟨?_, b, ?_⟩
    · rcases a with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · intro i j l hi hj v
      rcases fin3 i with e | e | e <;> rcases fin3 j with e' | e' | e' <;> subst e <;> subst e'
      · exact absurd l (by decide)
      · exact (c v).1 hi hj
      · exact (c v).2.1 hi hj
      · exact absurd l (by decide)
      · exact absurd l (by decide)
      · exact (c v).2.2 hi hj
      · exact absurd l (by decide)
      · exact absurd l (by decide)
      · exact absurd l (by decide)
  · intro h
    refine ⟨?_, h.good, fun v => ⟨fun a b => h.nest 0 1 (by decide) a b v,
      fun a b => h.nest 0 2 (by decide) a b v, fun a b => h.nest 1 2 (by decide) a b v⟩⟩
    obtain ⟨c, k⟩ := h.some
    rcases fin3 c with e | e | e <;> subst e
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr k)

/-- The rule names more than two pieces. -/
def wide (c : Rule I) : Bool := decide (2 < c.length)

theorem easy_short {v : Fin n} {r : Rule (Fin n ⊕ Sheet n W)} (h : r ∈ easy v) : r.length = 2 := by
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e <;> rw [e] <;> rfl
  · obtain ⟨b, _, h⟩ := List.mem_bind.1 h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e | e | e | e <;> rw [e] <;> rfl

theorem agree_short {j : Fin (n + 1)} {r : Rule (Fin n ⊕ Sheet n W)} (h : r ∈ agree j) :
    r.length = 2 := by
  obtain ⟨b, _, h⟩ := List.mem_bind.1 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with e | e <;> rw [e] <;> rfl

theorem hard_three {v : Fin n} {r : Rule (Fin n ⊕ Sheet n W)} (h : r ∈ hard v) :
    r.length = 3 ∧ CompactMachine.Sharp r := by
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e <;> rw [e] <;> refine ⟨rfl, fun i yes no => ?_⟩ <;> simp at yes no
    · rw [yes] at no; simp at no
    · rw [no] at yes; simp at yes
  · obtain ⟨b, _, h⟩ := List.mem_bind.1 h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with e | e <;> rw [e] <;> refine ⟨rfl, fun i yes no => ?_⟩ <;> simp at yes no
    · rw [no] at yes; cases b <;> simp at yes
    · rw [yes] at no; cases b <;> simp at no

theorem aim_one (k : Fin 4) (i j : Fin n ⊕ W) (e : aim k i = aim k j) : i = j := by
  have c : ∀ v v' : Fin n, corner (W := W) k v = corner k v' → v = v' := by
    intro v v' h
    match k with
    | 0 => simpa [corner] using h
    | 1 => simpa [corner] using h
    | 2 => simpa [corner] using h
    | 3 => simpa [corner] using h
  have d : ∀ (v : Fin n) (w : W), corner k v ≠ .work k w := by
    intro v w h
    match k with
    | 0 => simp [corner] at h
    | 1 => simp [corner] at h
    | 2 => simp [corner] at h
    | 3 => simp [corner] at h
  cases i with
  | inl v => cases j with
    | inl v' => rw [c v v' (Sum.inr.inj e)]
    | inr w => exact absurd (Sum.inr.inj e) (d v w)
  | inr w => cases j with
    | inl v => exact absurd (Sum.inr.inj e).symm (d v w)
    | inr w' =>
      have := Sum.inr.inj e
      simp only [Sheet.work.injEq, true_and] at this
      rw [this]

theorem place_one (c : Fin 3) (i j : Fin n ⊕ Sheet n W) (e : place c i = place c j) : i = j := by
  cases i <;> cases j <;> simp [place] at e ⊢ <;> exact e

/-- What is known about each rule of the machine. -/
theorem three_mem {c : Rule (Fin n ⊕ Hid (Sheet n W))} (clean : Clean F)
    (small : ∀ c, c ∈ F → c.length ≤ 3) (h : c ∈ threeRules F) :
    c.length ≤ 4 ∧ (3 < c.length → CompactMachine.Sharp c) := by
  rcases List.mem_cons.1 h with e | h
  · rw [e]; exact ⟨by simp, fun k => absurd k (by simp)⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, _, h⟩ := List.mem_bind.1 h
    obtain ⟨r, hr, e⟩ := List.mem_map.1 h
    have len : c.length = r.length + 1 := by rw [← e]; simp [guarded, rename]
    have up : CompactMachine.Sharp r → CompactMachine.Sharp c := fun k => by
      rw [← e]
      exact CompactMachine.sharp_cons (fun j => by cases j <;> simp [place]) (place_one i) k
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
      have := easy_short h
      exact ⟨by omega, fun k => absurd k (by omega)⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
      have := agree_short h
      exact ⟨by omega, fun k => absurd k (by omega)⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
      have := hard_three h
      exact ⟨by omega, fun _ => up this.2⟩
    · obtain ⟨k, _, h⟩ := List.mem_bind.1 h
      obtain ⟨q, hq, e'⟩ := List.mem_map.1 h
      have l : r.length = q.length := by rw [← e']; simp [rename]
      have := small q hq
      exact ⟨by omega, fun _ => up (by
        rw [← e']; exact CompactMachine.sharp_rename (aim_one k) (clean q hq))⟩
  · obtain ⟨v, _, h⟩ := List.mem_bind.1 h
    have one : ∀ i j : Fin 3, i ≠ j → c ∈ nested v i j → c.length = 4 ∧ CompactMachine.Sharp c := by
      intro i j ij h
      simp only [nested, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with e | e <;> rw [e] <;> refine ⟨rfl, fun p yes no => ?_⟩ <;> simp at yes no
      · rw [yes] at no; simp at no; exact ij no
      · rw [yes] at no; simp at no; exact ij no.symm
    have all : c.length = 4 ∧ CompactMachine.Sharp c := by
      rcases List.mem_append.1 h with h | h
      · exact one 0 1 (by decide) h
      rcases List.mem_append.1 h with h | h
      · exact one 0 2 (by decide) h
      · exact one 1 2 (by decide) h
    exact ⟨by omega, fun _ => all.2⟩

theorem sheet_length : (sheetRules F).length = 22 * n + 4 * F.length + 4 := by
  have a := length_bind (f := easy (n := n) (W := W)) (m := 12) (fun _ => rfl) Listed.all
  have b := length_bind (f := agree (n := n) (W := W)) (m := 4) (fun _ => rfl) Listed.all
  have c := length_bind (f := hard (n := n) (W := W)) (m := 6) (fun _ => rfl) Listed.all
  have d := length_bind (f := fun k : Fin 4 => F.map (rename (aim k))) (m := F.length)
    (fun _ => List.length_map _ _) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e2 : (Listed.all : List (Fin (n + 1))).length = n + 1 := fins_length _
  have e3 : (Listed.all : List (Fin 4)).length = 4 := rfl
  simp only [sheetRules, List.length_append, a, b, c, d, e1, e2, e3]
  omega

theorem sheet_wide : (sheetRules F).countP wide = 6 * n + 4 * F.countP wide := by
  have a := count_bind (f := easy (n := n) (W := W)) (t := wide) (m := 0) (fun _ => rfl) Listed.all
  have b := count_bind (f := agree (n := n) (W := W)) (t := wide) (m := 0) (fun _ => rfl) Listed.all
  have c := count_bind (f := hard (n := n) (W := W)) (t := wide) (m := 6) (fun _ => rfl) Listed.all
  have d := count_bind (f := fun k : Fin 4 => F.map (rename (aim k))) (t := wide)
    (m := F.countP wide) (fun k => by
      rw [List.countP_map]
      exact List.countP_congr fun r _ => by simp [wide, rename]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e3 : (Listed.all : List (Fin 4)).length = 4 := rfl
  simp only [sheetRules, List.countP_append, a, b, c, d, e1, e3]
  omega

theorem three_length : (threeRules F).length = 72 * n + 12 * F.length + 13 := by
  have a := length_bind (f := fun c : Fin 3 => (sheetRules F).map (guarded c))
    (m := (sheetRules F).length) (fun _ => List.length_map _ _) Listed.all
  have b := length_bind (f := fun v : Fin n => nested (W := W) v 0 1 ++ (nested v 0 2 ++ nested v 1 2))
    (m := 6) (fun _ => by simp [nested]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e3 : (Listed.all : List (Fin 3)).length = 3 := rfl
  simp only [threeRules, List.length_cons, List.length_append, a, b, e1, e3, sheet_length]
  omega

theorem three_long : (threeRules F).countP long = 24 * n + 12 * F.countP wide := by
  have a := count_bind (f := fun c : Fin 3 => (sheetRules F).map (guarded c)) (t := long)
    (m := (sheetRules F).countP wide) (fun c => by
      rw [List.countP_map]
      exact List.countP_congr fun r _ => by simp [wide, long, guarded, rename]; omega) Listed.all
  have b := count_bind (f := fun v : Fin n => nested (W := W) v 0 1 ++ (nested v 0 2 ++ nested v 1 2))
    (t := long) (m := 6) (fun _ => by simp [nested, long]) Listed.all
  have e1 : (Listed.all : List (Fin n)).length = n := fins_length n
  have e3 : (Listed.all : List (Fin 3)).length = 3 := rfl
  have first : long [((.inr (.inl 0) : Fin n ⊕ Hid (Sheet n W)), true), (.inr (.inl 1), true),
    (.inr (.inl 2), true)] = false := rfl
  rw [threeRules, List.countP_cons_of_neg _ _ (by rw [first]; simp), List.countP_append, a, b, e1, e3,
    sheet_wide]
  omega

/-- The hidden pieces of the finished machine. -/
abbrev Inner (F : List (Rule (Fin n ⊕ W))) := Hid (Sheet n W) ⊕ Long (threeRules F) × Fin 1

/-- The machine has three groups of pieces. Here the hidden ones are put together. -/
def group {A B C : Type} : (A ⊕ B) ⊕ C → A ⊕ (B ⊕ C)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c => .inr (.inr c)

/-- The rules of the finished machine. -/
def machine (F : List (Rule (Fin n ⊕ W))) : List (Rule (Fin n ⊕ Inner F)) :=
  (cut (threeRules F)).map (rename group)

theorem group_one {A B C : Type} (i j : (A ⊕ B) ⊕ C) (e : group i = group j) : i = j := by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [group] at e ⊢ <;> exact e

/-- The other direction of `group`. -/
def split {A B C : Type} : A ⊕ (B ⊕ C) → (A ⊕ B) ⊕ C
  | .inl a => .inl (.inl a)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr c) => .inr c

/-- New names for the pieces change nothing. -/
theorem renamed {A B : Type} (f : A → B) (g : B → A) (fg : ∀ b, f (g b) = b) (gf : ∀ a, g (f a) = a)
    {S : (A → Bool) → Prop} : SameLoops f S fun s => S (look f s) := by
  have one : ∀ {i j}, f i = f j → i = j := fun {i j} e => by rw [← gf i, ← gf j, e]
  have two : ∀ {i j}, g i = g j → i = j := fun {i j} e => by rw [← fg i, ← fg j, e]
  have flip : ∀ {i s t}, Flip i s t → Flip (g i) (look f s) (look f t) := by
    intro i s t h
    refine ⟨by show t (f (g i)) ≠ s (f (g i)); rw [fg]; exact h.1, fun j n => h.2 _ fun e => n ?_⟩
    rw [← e, gf]
  have move : ∀ {s t}, OneMove s t → OneMove (look f s) (look f t) := fun ⟨i, h⟩ => ⟨g i, flip h⟩
  have lookg : ∀ s : B → Bool, look g (look f s) = s := fun s => funext fun b => congrArg s (fg b)
  have lookf : ∀ s : A → Bool, look f (look g s) = s := fun s => funext fun a => congrArg s (gf a)
  have flip' : ∀ {i} {s t : A → Bool}, Flip i s t → Flip (f i) (look g s) (look g t) := by
    intro i s t h
    refine ⟨by show t (g (f i)) ≠ s (g (f i)); rw [gf]; exact h.1, fun j n => h.2 _ fun e => n ?_⟩
    rw [← e, fg]
  have all : ∀ {T : (B → Bool) → Prop} {s a t}, Walk T s a t → seen f s a = a.map (look f) := by
    intro T s a t w
    induction w with
    | stop _ => rfl
    | move _ m _ ih => rw [seen_new (move m).ne, ih]; rfl
  have up : ∀ {s a t}, Walk S s a t → Walk (fun s => S (look f s)) (look g s) (a.map (look g)) (look g t) := by
    intro s a t w
    induction w with
    | stop o => exact .stop (by show S (look f (look g _)); rw [lookf]; exact o)
    | move o m _ ih =>
      obtain ⟨i, h⟩ := m
      exact .move (by show S (look f (look g _)); rw [lookf]; exact o) ⟨f i, flip' h⟩ ih
  have back : ∀ a : List (B → Bool), (a.map (look f)).map (look g) = a := by
    intro a
    rw [List.map_map]
    exact (List.map_congr_left fun s _ => lookg s).trans (List.map_id _)
  have down : ∀ {s a b}, Deform (fun s => S (look f s)) s a b →
      Deform S (look f s) (a.map (look f)) (b.map (look f)) := by
    intro s a b d
    induction d with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons o m _ ih => exact .cons o (move m) ih
    | back _ o m => exact .back _ o (move m)
    | square _ n o1 o2 o3 h1 h2 h3 h4 =>
      exact .square _ (fun e => n (two e)) o1 o2 o3 (flip h1) (flip h2) (flip h3) (flip h4)
  have rise : ∀ {s a b}, Deform S s a b →
      Deform (fun s => S (look f s)) (look g s) (a.map (look g)) (b.map (look g)) := by
    have ok : ∀ {s}, S s → S (look f (look g s)) := fun h => by rw [lookf]; exact h
    intro s a b d
    induction d with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons o m _ ih => obtain ⟨i, h⟩ := m; exact .cons (ok o) ⟨f i, flip' h⟩ ih
    | back _ o m => obtain ⟨i, h⟩ := m; exact .back _ (ok o) ⟨f i, flip' h⟩
    | square _ n o1 o2 o3 h1 h2 h3 h4 =>
      exact .square _ (fun e => n (one e)) (ok o1) (ok o2) (ok o3) (flip' h1) (flip' h2) (flip' h3)
        (flip' h4)
  refine ⟨fun _ h => h, fun x h => ⟨look g x, by show S (look f (look g x)); rw [lookf]; exact h, lookf x⟩,
    fun {s a t} w => ?_, fun {s t w} _ _ k => ?_, fun {s t a b} h k => ?_⟩
  · rw [all w]
    induction w with
    | stop o => exact .stop o
    | move o m _ ih => exact .move o (move m) ih
  · have u := up k
    rw [lookg, lookg] at u
    refine ⟨_, u, ?_⟩
    rw [all u, List.map_map]
    exact (List.map_congr_left fun s _ => lookf s).trans (List.map_id _)
  · rw [all h, all k]
    refine ⟨down, fun d => ?_⟩
    have r := rise d
    rw [lookg, back, back] at r
    exact r

/-- **A small machine keeps the loops.** Take `n` visible pieces, hidden pieces `W` and rules `F`
that name three pieces at most, such that no two hidden settings over one position differ in just
one piece. There is a machine whose rules also name three pieces at most, with the same solutions
and the same loops. If `t` of the rules name three pieces, the machine has
`54 n + 12 |W| + 12 t + 15` hidden pieces and `96 n + 12 |F| + 12 t + 13` rules. -/
theorem short_rules_keep_loops [Listed W] (F : List (Rule (Fin n ⊕ W))) (clean : Clean F)
    (small : ∀ c, c ∈ F → c.length ≤ 3) (firm : Firm F) :
    SameLoops Sum.inl (Readable F) (Meets (machine F)) ∧
    (∀ c, c ∈ machine F → c.length ≤ 3) ∧
    (machine F).length = 96 * n + 12 * F.length + 12 * F.countP wide + 13 ∧
    size (Inner F) = 54 * n + 12 * size W + 12 * F.countP wide + 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a := three_copies (faces_proofs firm)
    rw [← three_iff] at a
    have b := cut_keeps fun c hc => (three_mem clean small hc).2
    have c := renamed (S := Meets (cut (threeRules F))) group split
      (fun i => by rcases i with i | i | i <;> rfl) fun i => by rcases i with (i | i) | i <;> rfl
    have e : (fun s => Meets (cut (threeRules F)) (look group s)) = Meets (machine F) := by
      funext s
      apply propext
      unfold machine
      rw [CompactMachine.meets_rename]
      exact Iff.rfl
    rw [e] at c
    exact (a.comp b).comp c
  · intro c hc
    obtain ⟨r, hr, e⟩ := List.mem_map.1 hc
    rw [← e]
    simp only [rename, List.length_map]
    exact cut_width (fun c hc => (three_mem clean small hc).1) r hr
  · show ((cut (threeRules F)).map (rename group)).length = _
    rw [List.length_map, cut_length, three_length, three_long]
    omega
  · rw [size_sum, size_hid, size_long, three_long]
    omega

/-! ### Circuits -/

open CompactMachine (Circuit wire)

variable {g : Nat}

/-- The hidden pieces of a circuit have only one right setting. -/
theorem wiring_value (C : Circuit n g) {x : Fin n → Bool} {h : Fin g → Bool}
    (ok : Meets C.wiring (CompactMachine.join x h)) : h = C.gate x := by
  have b : ∀ k, h k = !(CompactMachine.join x h (wire k (C.left k)) &&
      CompactMachine.join x h (wire k (C.right k))) := fun k =>
    (CompactMachine.gate_rules_iff C x h k).1 fun c hc => ok c (List.mem_cons_of_mem _
      (List.mem_bind.2 ⟨k, CompactMachine.fins_complete g k, hc⟩))
  have same : ∀ m (k : Fin g), k.val < m → h k = C.gate x k := by
    intro m
    induction m with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      intro k hk
      have read : ∀ w : Fin n ⊕ Fin k.val, CompactMachine.join x h (wire k w) =
          CompactMachine.join x (C.gate x) (wire k w) := by
        intro w
        cases w with
        | inl i => rfl
        | inr j => exact ih ⟨j.val, _⟩ (by have := j.isLt; show j.val < m; omega)
      rw [b k, C.gate_eq x k, read, read]
  exact funext fun k => same (k.val + 1) k (Nat.lt_succ_self _)

theorem wiring_firm (C : Circuit n g) : Firm C.wiring := by
  intro x w w' h h' m
  rw [wiring_value C h, wiring_value C h'] at m
  exact m.ne rfl

theorem wiring_wide (C : Circuit n g) : C.wiring.countP wide = g := by
  have a := count_bind (f := CompactMachine.gateRules C) (t := wide) (m := 1) (fun _ => rfl)
    (CompactMachine.fins g)
  unfold Circuit.wiring
  rw [List.countP_cons_of_neg _ _ (by simp [wide]), a, CompactMachine.fins_length, Nat.one_mul]

/-- **The circuit of the rule alone is enough.** Let a circuit of `g` NAND gates recognise the
legal positions of `n` pieces. There is a machine whose rules name three pieces at most, with the
same solutions and the same loops, where two independent moves may be swapped. It has
`54 n + 24 g + 15` hidden pieces and `96 n + 48 g + 25` rules. -/
theorem circuit_keeps_loops (C : Circuit n g) :
    SameLoops Sum.inl C.Accepts (Meets (machine C.wiring)) ∧
    (∀ c, c ∈ machine C.wiring → c.length ≤ 3) ∧
    (machine C.wiring).length = 96 * n + 48 * g + 25 ∧
    size (Inner C.wiring) = 54 * n + 24 * g + 15 := by
  obtain ⟨a, b, c, d⟩ := short_rules_keep_loops C.wiring (CompactMachine.wiring_clean C)
    (CompactMachine.wiring_width C) (wiring_firm C)
  rw [CompactMachine.wiring_reads] at a
  rw [CompactMachine.wiring_count, wiring_wide] at c
  rw [size_fin, wiring_wide] at d
  exact ⟨a, b, by omega, by omega⟩

end Machine

end ThreeCopies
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
-- STATE: accepted by Lean up to puzzle_all and pictures_all (size, rules, loops, counts and class prices in one box). Examples and the file header still to come. Needs UniversalPuzzle, CompactMachine, LoopsKept, the part of handoff ThreeCopies.lean before its section on two copies, NoIdleLoops and PlatesOnRods in front.
namespace CompactAll

open PlatesOnRods (Box Place Slide Near bit place Rule Holds Meets Sharp choice use Allowed)

variable {V H I P : Type}

/-! ### Play with a box as walks, and small changes of a walk -/

/-- One part slides by one cube and nothing else moves. -/
def Step (B : Box V) (a b : B.Part → Place) : Prop := ∃ p, Slide p a b

/-- A walk of the box from `a` to `c`. The list holds the arrangements after the first one. All
parts lie in the hollow all the time and no two share a cube. -/
inductive Walk (B : Box V) :
    (B.Part → Place) → List (B.Part → Place) → (B.Part → Place) → Prop
  | stay {a} : B.Fits a → Walk B a [] a
  | step {a b l c} : B.Fits a → Step B a b → Walk B b l c → Walk B a (b :: l) c

/-- Two walks of the box from `a` can be changed into each other by small changes. A slide that is
undone at once may be put in or left out. And when `a`, `b`, `d`, `c` are four full arrangements
around a square, the walk may pass from `a` to `d` through `c` and not through `b`. -/
inductive Deform (B : Box V) :
    (B.Part → Place) → List (B.Part → Place) → List (B.Part → Place) → Prop
  | refl (a l) : Deform B a l l
  | symm {a l m} : Deform B a l m → Deform B a m l
  | trans {a l m n} : Deform B a l m → Deform B a m n → Deform B a l n
  | later {a b l m} : B.Fits a → B.Fits b → Step B a b → Deform B b l m →
      Deform B a (b :: l) (b :: m)
  | back {a b} (l) : B.Fits a → B.Fits b → Step B a b → Deform B a (b :: a :: l) l
  | square {a b c d} (l) : B.Fits a → B.Fits b → B.Fits c → B.Fits d → Step B a b → Step B b d →
      Step B a c → Step B c d → Deform B a (b :: d :: l) (c :: d :: l)

open Classical in
/-- The positions that a walk shows, one after the other. Slides that show nothing are left out. -/
noncomputable def shown (B : Box V) :
    (B.Part → Place) → List (B.Part → Place) → List (V → Bool)
  | _, [] => []
  | a, b :: l => if B.look b = B.look a then shown B b l else B.look b :: shown B b l

theorem Walk.first {B : Box V} {a c : B.Part → Place} {l} (h : Walk B a l c) : B.Fits a := by
  cases h <;> assumption

theorem Walk.last {B : Box V} {a c : B.Part → Place} {l} (h : Walk B a l c) : B.Fits c := by
  induction h with
  | stay h => exact h
  | step _ _ _ ih => exact ih

/-- The box is the puzzle `R` with its exact rules, its exact solutions and its exact loops.

* `fit` and `fill`: the box shows the legal positions and no others.
* `play`: every walk of the box shows a solution of the puzzle.
* `lift`: every solution can be played between any two full arrangements that show its ends, move
  by move and without any extra shown move.
* `loops`: two walks of the box with the same ends can be changed into each other exactly when the
  solutions that they show can. In the puzzle a move and its undo may be put in or left out, and two
  moves of different pieces may be swapped when all four positions are legal. -/
structure Keeps (B : Box V) (R : (V → Bool) → Prop) : Prop where
  fit : ∀ a, B.Fits a → R (B.look a)
  fill : ∀ x, R x → ∃ a, B.Fits a ∧ B.look a = x
  play : ∀ {a l b}, Walk B a l b → LoopsKept.Walk R (B.look a) (shown B a l) (B.look b)
  lift : ∀ {a b w}, B.Fits a → B.Fits b → LoopsKept.Walk R (B.look a) w (B.look b) →
    ∃ l, Walk B a l b ∧ shown B a l = w
  loops : ∀ {a b l m}, Walk B a l b → Walk B a m b →
    (Deform B a l m ↔ LoopsKept.Deform R (B.look a) (shown B a l) (shown B a m))

/-! ### Arrangements of plates and rods as lists of bits

A plate has one bit and a rod has two. By `fits_iff` of `PlatesOnRods.lean` a full arrangement is
the same as a legal state of these bits, and a slide changes one bit. -/

/-- The choice number `k` of a rule that has a choice. -/
noncomputable def lit (c : Rule I) (ne : c ≠ []) (k : Fin 3) : I × Bool :=
  Classical.choose (PlatesOnRods.choice_some ne (k := k.val) (by have := k.isLt; omega))

theorem lit_spec (c : Rule I) (ne : c ≠ []) (k : Fin 3) : choice c k.val = some (lit c ne k) :=
  Classical.choose_spec (PlatesOnRods.choice_some ne (k := k.val) (by have := k.isLt; omega))

theorem lit_mem (c : Rule I) (ne : c ≠ []) (k : Fin 3) : lit c ne k ∈ c :=
  PlatesOnRods.choice_mem (lit_spec c ne k)

theorem pick_use (p q : Bool) : (LoopsKept.pick p q).val = use (p, q) := by
  cases p <;> cases q <;> rfl

theorem allowed_lit {c : Rule I} (ne : c ≠ []) (sharp : Sharp c) (s : I → Bool) (p q : Bool) :
    Allowed c s (p, q) ↔
      s (lit c ne (LoopsKept.pick p q)).1 = (lit c ne (LoopsKept.pick p q)).2 := by
  have e := lit_spec c ne (LoopsKept.pick p q)
  rw [pick_use] at e
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨l, hl, hs⟩ := h sharp
    rw [e] at hl
    cases hl
    exact hs
  · exact fun h => ⟨ne, fun _ => ⟨_, e, h⟩⟩

theorem holds_lit {c : Rule I} (ne : c ≠ []) (small : c.length ≤ 3) (s : I → Bool) :
    (∃ k, s (lit c ne k).1 = (lit c ne k).2) ↔ Holds c s := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨_, lit_mem c ne k, h⟩
  · rintro ⟨l, hl, h⟩
    have find : ∀ k : Fin 3, choice c k.val = some l → s (lit c ne k).1 = (lit c ne k).2 := by
      intro k hk
      rw [lit_spec c ne k] at hk
      cases hk
      exact h
    rcases PlatesOnRods.choice_all small hl with e | e | e
    · exact ⟨0, find 0 e⟩
    · exact ⟨1, find 1 e⟩
    · exact ⟨2, find 2 e⟩

section Bits

variable {F : List (Rule I)}

/-- The bits of plates and rods. -/
abbrev Bits (F : List (Rule I)) := I ⊕ (Fin F.length × Bool) → Bool

/-- Read the bits from an arrangement. -/
def enc (a : I ⊕ Fin F.length → Place) : Bits F
  | .inl i => decide ((a (.inl i)).2.1 = 1)
  | .inr (r, false) => decide ((a (.inr r)).1 = 1)
  | .inr (r, true) => decide ((a (.inr r)).2.2 = 1)

/-- The arrangement with the given bits. -/
def dec (s : Bits F) : I ⊕ Fin F.length → Place :=
  place (fun i => s (.inl i)) fun r => (s (.inr (r, false)), s (.inr (r, true)))

theorem bit_one (b : Bool) : decide (bit b = 1) = b := by cases b <;> rfl

theorem enc_dec (s : Bits F) : enc (dec s) = s := by
  funext i
  rcases i with i | ⟨r, _ | _⟩ <;> exact bit_one _

theorem dec_enc_place (s : I → Bool) (w : Fin F.length → Bool × Bool) :
    dec (enc (F := F) (place s w)) = place s w := by
  funext p
  rcases p with i | r
  · show (0, bit (decide (bit (s i) = 1)), 0) = ((0, bit (s i), 0) : Place)
    rw [bit_one]
  · show (bit (decide (bit (w r).1 = 1)), 0, bit (decide (bit (w r).2 = 1))) =
      ((bit (w r).1, 0, bit (w r).2) : Place)
    rw [bit_one, bit_one]

theorem dec_inj {s t : Bits F} (h : dec s = dec t) : s = t := by
  rw [← enc_dec s, h, enc_dec]

/-- The choices of all rules, one rule for every rod. -/
noncomputable def lits (F : List (Rule I)) (ne : ∀ r : Fin F.length, F.get r ≠ []) :
    Fin F.length → Fin 3 → I × Bool := fun r => lit (F.get r) (ne r)

/-- A slide changes one bit, and every change of one bit is a slide. -/
theorem slide_iff (s t : Bits F) :
    (∃ p, Slide p (dec s) (dec t)) ↔ LoopsKept.OneMove s t := by
  have plate : ∀ j, dec t (.inl j) = dec s (.inl j) → t (.inl j) = s (.inl j) := by
    intro j h
    have : (0, bit (t (.inl j)), 0) = ((0, bit (s (.inl j)), 0) : Place) := h
    exact PlatesOnRods.bit_inj (congrArg (fun d : Place => d.2.1) this)
  have rod : ∀ r, dec t (.inr r) = dec s (.inr r) → ∀ b, t (.inr (r, b)) = s (.inr (r, b)) := by
    intro r h b
    have : (bit (t (.inr (r, false))), 0, bit (t (.inr (r, true)))) =
      ((bit (s (.inr (r, false))), 0, bit (s (.inr (r, true)))) : Place) := h
    cases b
    · exact PlatesOnRods.bit_inj (congrArg (fun d : Place => d.1) this)
    · exact PlatesOnRods.bit_inj (congrArg (fun d : Place => d.2.2) this)
  constructor
  · rintro ⟨p, near, rest⟩
    rcases p with i | r
    · have near : Near (0, bit (s (.inl i)), 0) (0, bit (t (.inl i)), 0) := near
      refine ⟨.inl i, fun e => ?_, fun j ne => ?_⟩
      · rw [e] at near
        simp only [Near] at near
        omega
      · rcases j with j | ⟨r, b⟩
        · exact plate j (rest _ fun e => ne (by rw [Sum.inl.inj e]))
        · exact rod r (rest _ (by simp)) b
    · have near : Near (bit (s (.inr (r, false))), 0, bit (s (.inr (r, true))))
        (bit (t (.inr (r, false))), 0, bit (t (.inr (r, true)))) := near
      have others : ∀ j, (∀ b, j ≠ .inr (r, b)) → t j = s j := by
        intro j ne
        rcases j with j | ⟨q, b⟩
        · exact plate j (rest _ (by simp))
        · exact rod q (rest _ fun e => ne b (by rw [Sum.inr.inj e])) b
      simp only [Near] at near
      rcases near with ⟨h, -, e⟩ | ⟨-, h, -⟩ | ⟨e, -, h⟩
      · have e := PlatesOnRods.bit_inj e
        refine ⟨.inr (r, false), fun c => ?_, fun j ne => ?_⟩
        · rw [c] at h; omega
        · by_cases c : j = .inr (r, true)
          · rw [c]; exact e
          · exact others j fun b => by cases b <;> assumption
      · omega
      · have e := PlatesOnRods.bit_inj e
        refine ⟨.inr (r, true), fun c => ?_, fun j ne => ?_⟩
        · rw [c] at h; omega
        · by_cases c : j = .inr (r, false)
          · rw [c]; exact e
          · exact others j fun b => by cases b <;> assumption
  · rintro ⟨i, change, rest⟩
    have step := PlatesOnRods.bit_step change
    rcases i with i | ⟨r, b⟩
    · refine ⟨.inl i, .inr (.inl ⟨rfl, step, rfl⟩), fun q hq => ?_⟩
      rcases q with j | r
      · show (0, bit (t (.inl j)), 0) = ((0, bit (s (.inl j)), 0) : Place)
        rw [rest (.inl j) fun e => hq (by rw [Sum.inl.inj e])]
      · show (bit (t (.inr (r, false))), 0, bit (t (.inr (r, true)))) =
          ((bit (s (.inr (r, false))), 0, bit (s (.inr (r, true)))) : Place)
        rw [rest _ (by simp), rest _ (by simp)]
    · have others : ∀ q, q ≠ Sum.inr r → dec t q = dec s q := by
        intro q hq
        rcases q with j | q
        · show (0, bit (t (.inl j)), 0) = ((0, bit (s (.inl j)), 0) : Place)
          rw [rest _ (by simp)]
        · have ne : ∀ b', (Sum.inr (q, b') : I ⊕ (Fin F.length × Bool)) ≠ .inr (r, b) := by
            intro b' e
            exact hq (by rw [(Prod.mk.inj (Sum.inr.inj e)).1])
          show (bit (t (.inr (q, false))), 0, bit (t (.inr (q, true)))) =
            ((bit (s (.inr (q, false))), 0, bit (s (.inr (q, true)))) : Place)
          rw [rest _ (ne _), rest _ (ne _)]
      refine ⟨.inr r, ?_, others⟩
      show Near (bit (s (.inr (r, false))), 0, bit (s (.inr (r, true))))
        (bit (t (.inr (r, false))), 0, bit (t (.inr (r, true))))
      cases b
      · exact .inl ⟨step, rfl, by rw [rest (.inr (r, true)) (by simp)]⟩
      · exact .inr (.inr ⟨by rw [rest (.inr (r, false)) (by simp)], rfl, step⟩)

end Bits

/-! ### Two ways to write walks of states

`LoopsKept.lean` and `NoIdleLoops.lean` have the same walks and the same small changes, written in
two ways. -/

section Bridge

variable {S : (I → Bool) → Prop} {s t a b : I → Bool} {l m : List (I → Bool)}

theorem flips (s : I → Bool) (i : I) : LoopsKept.Flip i s (NoIdleLoops.flip s i) :=
  ⟨by unfold NoIdleLoops.flip; rw [NoIdleLoops.put_same]; cases s i <;> simp,
    fun j h => by unfold NoIdleLoops.flip; rw [NoIdleLoops.put_other _ _ h]⟩

/-- Two ways around four legal states may be exchanged, whatever pieces move. -/
theorem around (l : List (I → Bool)) (ha : S a) (hb : S b) (ht : S t)
    (sa : LoopsKept.OneMove s a) (at' : LoopsKept.OneMove a t) (sb : LoopsKept.OneMove s b)
    (bt : LoopsKept.OneMove b t) : LoopsKept.Deform S s (a :: t :: l) (b :: t :: l) := by
  rcases NoIdleLoops.square_kinds sa at' sb bt with e | e | ⟨i, j, ij, ea, eb, et, et'⟩
  · rw [e]; exact .refl _ _
  · subst e; exact (LoopsKept.Deform.back l ha sa).trans (LoopsKept.Deform.back l hb sb).symm
  · refine .square l ij ha ht hb (ea ▸ flips s i) ?_ (eb ▸ flips s j) ?_
    · rw [et, ← ea]; exact flips a j
    · rw [et', ← eb]; exact flips b i

theorem walk_iff : LoopsKept.Walk S s l t ↔ NoIdleLoops.Walk S s l t := by
  constructor
  · intro h
    induction h with
    | stop h => exact .stay h
    | move h m _ ih => exact .step h m ih
  · intro h
    induction h with
    | stay h => exact .stop h
    | step h m _ ih => exact .move h m ih

theorem deform_iff : LoopsKept.Deform S s l m ↔ NoIdleLoops.Deform S s l m := by
  constructor
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cons h m _ ih => exact .later h m ih
    | back _ h m => exact .back _ h m
    | square _ _ h1 h2 h3 f1 f2 f3 f4 =>
      exact .square _ h1 h3 h2 ⟨_, f1⟩ ⟨_, f2⟩ ⟨_, f3⟩ ⟨_, f4⟩
  · intro h
    induction h with
    | refl _ _ => exact .refl _ _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | later h m _ ih => exact .cons h m ih
    | back _ h m => exact .back _ h m
    | square l h1 h2 h3 m1 m2 m3 m4 => exact around l h1 h2 h3 m1 m2 m3 m4

end Bridge

/-! ### The box of a list of rules keeps rules, solutions and loops -/

section Transfer

variable [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] {F : List (Rule (V ⊕ H))}

/-- The legal states of the bits: every rod stands for a choice of its rule that is met. -/
def Good (F : List (Rule (V ⊕ H))) (ne : ∀ r : Fin F.length, F.get r ≠ []) : Bits F → Prop :=
  LoopsKept.Full (LoopsKept.Rods (lits F ne))

variable (small : ∀ c, c ∈ F → c.length ≤ 3) (sharp : ∀ c, c ∈ F → Sharp c)
  (ne : ∀ r : Fin F.length, F.get r ≠ [])
include small

theorem dec_enc {a : (PlatesOnRods.box F).Part → Place} (h : (PlatesOnRods.box F).Fits a) :
    dec (enc (F := F) a) = a := by
  obtain ⟨s, w, e, -⟩ :=
    (PlatesOnRods.fits_iff PlatesOnRods.number_inj PlatesOnRods.number_lt small a).1 h
  subst e
  exact dec_enc_place s w

include sharp

theorem fits_dec (s : Bits F) : (PlatesOnRods.box F).Fits (dec s) ↔ Good F ne s := by
  have known := PlatesOnRods.fits_iff PlatesOnRods.number_inj PlatesOnRods.number_lt small (dec s)
  constructor
  · intro h
    obtain ⟨t, w, e, ok⟩ := known.1 h
    intro r
    have e' : s = enc (F := F) (place t w) := by rw [← e, enc_dec]
    have h1 : ∀ i, s (.inl i) = t i := fun i => by rw [e']; exact bit_one _
    have h2 : s (.inr (r, false)) = (w r).1 := by rw [e']; exact bit_one _
    have h3 : s (.inr (r, true)) = (w r).2 := by rw [e']; exact bit_one _
    have := (allowed_lit (ne r) (sharp _ (List.get_mem F r.val r.isLt)) t (w r).1 (w r).2).1 (ok r)
    show s (.inl (lits F ne r (LoopsKept.pick (s (.inr (r, false))) (s (.inr (r, true))))).1) =
      (lits F ne r (LoopsKept.pick (s (.inr (r, false))) (s (.inr (r, true))))).2
    rw [h1, h2, h3]
    exact this
  · intro h
    exact known.2 ⟨_, _, rfl, fun r =>
      (allowed_lit (ne r) (sharp _ (List.get_mem F r.val r.isLt)) _ _ _).2 (h r)⟩

theorem fits_enc {a : (PlatesOnRods.box F).Part → Place} (h : (PlatesOnRods.box F).Fits a) :
    Good F ne (enc a) :=
  (fits_dec small sharp ne _).1 (by rw [dec_enc small h]; exact h)

omit small sharp in
theorem step_dec (s t : Bits F) :
    Step (PlatesOnRods.box F) (dec s) (dec t) ↔ LoopsKept.OneMove s t := slide_iff s t

omit sharp in
theorem step_enc {a b : (PlatesOnRods.box F).Part → Place} (ha : (PlatesOnRods.box F).Fits a)
    (hb : (PlatesOnRods.box F).Fits b) (h : Step (PlatesOnRods.box F) a b) :
    LoopsKept.OneMove (enc (F := F) a) (enc b) :=
  (step_dec _ _).1 (by rw [dec_enc small ha, dec_enc small hb]; exact h)

theorem walk_enc {a b : (PlatesOnRods.box F).Part → Place} {l}
    (h : Walk (PlatesOnRods.box F) a l b) :
    LoopsKept.Walk (Good F ne) (enc a) (l.map enc) (enc b) := by
  induction h with
  | stay h => exact .stop (fits_enc small sharp ne h)
  | step h s w ih => exact .move (fits_enc small sharp ne h) (step_enc small h w.first s) ih

theorem walk_dec {s t : Bits F} {l} (h : LoopsKept.Walk (Good F ne) s l t) :
    Walk (PlatesOnRods.box F) (dec s) (l.map dec) (dec t) := by
  induction h with
  | stop h => exact .stay ((fits_dec small sharp ne _).2 h)
  | move h m _ ih => exact .step ((fits_dec small sharp ne _).2 h) ((step_dec _ _).2 m) ih

omit sharp in
theorem back_map {a b : (PlatesOnRods.box F).Part → Place} {l}
    (h : Walk (PlatesOnRods.box F) a l b) : (l.map (enc (F := F))).map dec = l := by
  induction h with
  | stay _ => rfl
  | step _ _ w ih =>
    show dec (enc _) :: _ = _
    rw [dec_enc small w.first, ih]

omit [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] small sharp in
theorem forth_map : ∀ l : List (Bits F), (l.map dec).map enc = l
  | [] => rfl
  | s :: l => by
    show enc (dec s) :: _ = _
    rw [enc_dec, forth_map l]

/-- Small changes of a walk of the box are small changes of the walk of its bits. -/
theorem deform_enc {a : (PlatesOnRods.box F).Part → Place} {l m}
    (h : Deform (PlatesOnRods.box F) a l m) :
    LoopsKept.Deform (Good F ne) (enc a) (l.map enc) (m.map enc) := by
  have good := fun {a} => @fits_enc V H _ _ F small sharp ne a
  have one := fun {a b} => @step_enc V H _ _ F small a b
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | later ha hb s _ ih => exact .cons (good hb) (one ha hb s) ih
  | back _ ha hb s => exact .back _ (good hb) (one ha hb s)
  | square l ha hb hc hd ab bd ac cd =>
    exact around _ (good hb) (good hc) (good hd) (one ha hb ab)
      (one hb hd bd) (one ha hc ac) (one hc hd cd)

theorem deform_dec {s : Bits F} {l m} (h : LoopsKept.Deform (Good F ne) s l m) :
    Good F ne s → Deform (PlatesOnRods.box F) (dec s) (l.map dec) (m.map dec) := by
  have fits := fun s => (fits_dec small sharp ne s).2
  have one : ∀ {s t : Bits F}, LoopsKept.OneMove s t → Step (PlatesOnRods.box F) (dec s) (dec t) :=
    fun m => (step_dec _ _).2 m
  induction h with
  | refl _ _ => exact fun _ => .refl _ _
  | symm _ ih => exact fun h => (ih h).symm
  | trans _ _ ih1 ih2 => exact fun h => (ih1 h).trans (ih2 h)
  | cons o m _ ih => exact fun h => .later (fits _ h) (fits _ o) (one m) (ih o)
  | back _ o m => exact fun h => .back _ (fits _ h) (fits _ o) (one m)
  | square _ _ o1 o2 o3 h1 h2 h3 h4 =>
    exact fun h => .square _ (fits _ h) (fits _ o1) (fits _ o3) (fits _ o2) (one ⟨_, h1⟩)
      (one ⟨_, h2⟩) (one ⟨_, h3⟩) (one ⟨_, h4⟩)

omit small sharp in
/-- What the box shows is what its bits show. -/
theorem look_enc (a : (PlatesOnRods.box F).Part → Place) :
    LoopsKept.look (fun v => Sum.inl (Sum.inl v)) (enc (F := F) a) =
      (PlatesOnRods.box F).look a := rfl

end Transfer

/-! ### The general step: a list of short rules that keeps the loops gives a box that keeps them -/

open Classical in
/-- The rules that do not name one piece in both positions. The others always hold, so they can be
left out. -/
noncomputable def trim (F : List (Rule I)) : List (Rule I) := F.filter fun c => decide (Sharp c)

theorem trim_mem {F : List (Rule I)} {c : Rule I} : c ∈ trim F ↔ c ∈ F ∧ Sharp c := by
  unfold trim
  rw [List.mem_filter, decide_eq_true_iff]

theorem trim_length (F : List (Rule I)) : (trim F).length ≤ F.length := List.length_filter_le _ _

theorem trim_meets (F : List (Rule I)) : Meets (trim F) = Meets F := by
  funext s
  apply propext
  constructor
  · intro h c hc
    by_cases sharp : Sharp c
    · exact h c (trim_mem.2 ⟨hc, sharp⟩)
    · have : ∃ i, (i, true) ∈ c ∧ (i, false) ∈ c := Classical.byContradiction fun no =>
        sharp fun i a b => no ⟨i, a, b⟩
      obtain ⟨i, a, b⟩ := this
      cases e : s i
      · exact ⟨_, b, e⟩
      · exact ⟨_, a, e⟩
  · exact fun h c hc => h c (trim_mem.1 hc).1

theorem shown_enc [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] {F : List (Rule (V ⊕ H))} :
    ∀ (l : List ((PlatesOnRods.box F).Part → Place)) (a : (PlatesOnRods.box F).Part → Place),
      LoopsKept.seen (fun v => Sum.inl (Sum.inl v)) (enc (F := F) a) (l.map enc) =
        shown (PlatesOnRods.box F) a l
  | [], _ => rfl
  | b :: l, a => by
    have ih := shown_enc l b
    have ea := look_enc (F := F) a
    have eb := look_enc (F := F) b
    show LoopsKept.seen _ (enc a) (enc b :: l.map enc) = _
    unfold shown
    by_cases h : (PlatesOnRods.box F).look b = (PlatesOnRods.box F).look a
    · rw [if_pos h, LoopsKept.seen_same (by rw [ea, eb]; exact h), ih]
    · rw [if_neg h, LoopsKept.seen_new (by rw [ea, eb]; exact h), ih, eb]

/-- **Solid blocks keep the loops.** Let the rules `F` name at most three pieces each, some of them
hidden, and let the machine with these rules have the same solutions and the same loops as the
puzzle `R`. Then the box of plates and rods for these rules is the puzzle `R` with its exact rules,
solutions and loops. -/
theorem rules_keep [PlatesOnRods.Listed V] [PlatesOnRods.Listed H] {F : List (Rule (V ⊕ H))}
    (small : ∀ c, c ∈ F → c.length ≤ 3) {R : (V → Bool) → Prop}
    (A : LoopsKept.SameLoops Sum.inl R (Meets F)) : Keeps (PlatesOnRods.box (trim F)) R := by
  have small' : ∀ c, c ∈ trim F → c.length ≤ 3 := fun c hc => small c (trim_mem.1 hc).1
  have sharp : ∀ c, c ∈ trim F → Sharp c := fun c hc => (trim_mem.1 hc).2
  rw [← trim_meets F] at A
  revert A small' sharp
  generalize trim F = E
  intro A small' sharp
  by_cases ne : ∀ r : Fin E.length, E.get r ≠ []
  · -- every rule has a choice
    have rods := LoopsKept.rods_keep_loops (lits E ne) fun r k k' e => by
      have a := lit_mem (E.get r) (ne r) k
      have b := lit_mem (E.get r) (ne r) k'
      have s := sharp _ (List.get_mem E r.val r.isLt)
      have e : (lit (E.get r) (ne r) k).1 = (lit (E.get r) (ne r) k').1 := e
      show (lit (E.get r) (ne r) k).2 = (lit (E.get r) (ne r) k').2
      revert a b e
      generalize lit (E.get r) (ne r) k = x
      generalize lit (E.get r) (ne r) k' = y
      obtain ⟨i, p⟩ := x
      obtain ⟨j, q⟩ := y
      intro a b e
      have e : i = j := e
      subst e
      cases p <;> cases q
      · rfl
      · exact (s i b a).elim
      · exact (s i a b).elim
      · rfl
    have puzzle : (fun x => ∀ r, ∃ k, x (lits E ne r k).1 = (lits E ne r k).2) = Meets E := by
      funext x
      apply propext
      constructor
      · intro h c hc
        obtain ⟨r, hr⟩ := List.get_of_mem hc
        rw [← hr]
        exact (holds_lit (ne r) (small' _ (List.get_mem E r.val r.isLt)) x).1 (h r)
      · exact fun h r => (holds_lit (ne r) (small' _ (List.get_mem E r.val r.isLt)) x).2
          (h _ (List.get_mem E r.val r.isLt))
    rw [puzzle] at rods
    have B := A.comp rods
    have good := fun {a} => @fits_enc V H _ _ E small' sharp ne a
    refine ⟨fun a h => B.fit _ (good h), fun x h => ?_, fun w => ?_, fun {a b w} ha hb h => ?_,
      fun {a b l m} h k => ?_⟩
    · obtain ⟨s, hs, e⟩ := B.fill x h
      refine ⟨dec s, (fits_dec small' sharp ne s).2 hs, ?_⟩
      rw [← look_enc, enc_dec]
      exact e
    · rw [← shown_enc]
      exact B.play (walk_enc small' sharp ne w)
    · obtain ⟨l, hl, e⟩ := B.lift (good ha) (good hb) h
      have k := walk_dec small' sharp ne hl
      rw [dec_enc small' ha, dec_enc small' hb] at k
      refine ⟨_, k, ?_⟩
      rw [← shown_enc, forth_map]
      exact e
    · rw [← shown_enc, ← shown_enc]
      refine Iff.trans ?_ (B.loops (walk_enc small' sharp ne h) (walk_enc small' sharp ne k))
      refine ⟨deform_enc small' sharp ne, fun d => ?_⟩
      have d := deform_dec small' sharp ne d (good h.first)
      rw [dec_enc small' h.first, back_map small' h, back_map small' k] at d
      exact d
  · -- a rule without a choice can never be met, so there is nothing to show
    have empty : ∀ s, ¬ Meets E s := by
      intro s h
      refine ne fun r e => ?_
      obtain ⟨l, hl, -⟩ := h _ (List.get_mem E r.val r.isLt)
      have e : E.get ⟨r.val, r.isLt⟩ = [] := e
      rw [e] at hl
      exact absurd hl (List.not_mem_nil _)
    have none : ∀ a, ¬ (PlatesOnRods.box E).Fits a := by
      intro a h
      obtain ⟨s, w, -, ok⟩ :=
        (PlatesOnRods.fits_iff PlatesOnRods.number_inj PlatesOnRods.number_lt small' a).1 h
      exact empty s (PlatesOnRods.seated_meets ok)
    refine ⟨fun a h => (none a h).elim, fun x h => ?_, fun w => (none _ w.first).elim,
      fun ha _ _ => (none _ ha).elim, fun h _ => (none _ h.first).elim⟩
    obtain ⟨s, hs, -⟩ := A.fill x h
    exact (empty s hs).elim

/-! ### Exact counts and exact prices -/

theorem exists_least {Q : Nat → Prop} (h : ∃ k, Q k) : ∃ n, Q n ∧ ∀ m, Q m → n ≤ m := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases c : ∃ m, m < k ∧ Q m
    · obtain ⟨m, lt, hm⟩ := c
      exact ih m lt hm
    · exact ⟨k, hk, fun m hm => Classical.byContradiction fun lt => c ⟨m, by omega, hm⟩⟩

section Prices

variable {B : Box V} {R : (V → Bool) → Prop} {a b : B.Part → Place} {l m : List (B.Part → Place)}

/-- **Exact counts.** A play with exactly `k` shown moves joins two full arrangements exactly when
the puzzle has a solution with `k` moves between the positions that they show. -/
theorem Keeps.counts (A : Keeps B R) (ha : B.Fits a) (hb : B.Fits b) (k : Nat) :
    (∃ l, Walk B a l b ∧ (shown B a l).length = k) ↔
      ∃ w, LoopsKept.Walk R (B.look a) w (B.look b) ∧ w.length = k := by
  constructor
  · rintro ⟨l, h, e⟩
    exact ⟨_, A.play h, e⟩
  · rintro ⟨w, h, e⟩
    obtain ⟨l, hl, e'⟩ := A.lift ha hb h
    exact ⟨l, hl, by rw [e', e]⟩

/-- **Exact prices in every class.** Take a play `l` and all plays that it can be changed into. They
have exactly the numbers of shown moves that the solutions have into which the shown solution can be
changed. -/
theorem Keeps.prices (A : Keeps B R) (h : Walk B a l b) (k : Nat) :
    (∃ m, Walk B a m b ∧ Deform B a l m ∧ (shown B a m).length = k) ↔
      ∃ w, LoopsKept.Walk R (B.look a) w (B.look b) ∧
        LoopsKept.Deform R (B.look a) (shown B a l) w ∧ w.length = k := by
  constructor
  · rintro ⟨m, hm, d, e⟩
    exact ⟨_, A.play hm, (A.loops h hm).1 d, e⟩
  · rintro ⟨w, hw, d, e⟩
    obtain ⟨m, hm, e'⟩ := A.lift h.first h.last hw
    exact ⟨m, hm, (A.loops h hm).2 (by rw [e']; exact d), by rw [e', e]⟩

/-- **The cheapest play of a class.** Every play can be changed into one that shows as few moves as
any play of its class. This number is the length of a shortest solution in the class of the shown
solution. -/
theorem Keeps.cheapest (A : Keeps B R) (h : Walk B a l b) :
    ∃ m, Walk B a m b ∧ Deform B a l m ∧
      (∀ m', Walk B a m' b → Deform B a l m' → (shown B a m).length ≤ (shown B a m').length) ∧
      ∀ w, LoopsKept.Walk R (B.look a) w (B.look b) →
        LoopsKept.Deform R (B.look a) (shown B a l) w → (shown B a m).length ≤ w.length := by
  obtain ⟨k, ⟨m, hm, d, e⟩, least⟩ :=
    exists_least (Q := fun k => ∃ m, Walk B a m b ∧ Deform B a l m ∧ (shown B a m).length = k)
      ⟨_, l, h, .refl _ _, rfl⟩
  refine ⟨m, hm, d, fun m' h' d' => ?_, fun w hw dw => ?_⟩
  · rw [e]; exact least _ ⟨m', h', d', rfl⟩
  · rw [e]; exact least _ ((A.prices h _).2 ⟨w, hw, dw, rfl⟩)

/-- **No idle loops.** A closed play that shows no move can be shrunk to waiting. -/
theorem Keeps.idle (A : Keeps B R) (h : Walk B a l a) (still : shown B a l = []) :
    Deform B a l [] := by
  refine (A.loops h (.stay h.first)).2 ?_
  rw [still]
  exact .refl _ _

end Prices

/-! ### The same counts for plays that push several parts at once

`PlatesOnRods.lean` counts the slides of visible plates, also when several parts are pushed at once.
The next lemmas supply its hypothesis. -/

section Counts

variable {F : List (Rule (V ⊕ H))} {R : (V → Bool) → Prop}

theorem route_walk {x y : V → Bool} {k : Nat} :
    PlatesOnRods.Route R x k y ↔ ∃ w, LoopsKept.Walk R x w y ∧ w.length = k := by
  constructor
  · intro h
    induction h with
    | stay h => exact ⟨[], .stop h, rfl⟩
    | @move k y z _ m hz ih =>
      obtain ⟨w, hw, e⟩ := ih
      exact ⟨w ++ [z], hw.append (.move hw.last m (.stop hz)), by
        rw [List.length_append, e]; rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have front : ∀ {x y z : V → Bool} {k}, R x → LoopsKept.OneMove x y →
        PlatesOnRods.Route R y k z → PlatesOnRods.Route R x (k + 1) z := by
      intro x y z k hx m r
      induction r with
      | stay hy => exact .move (.stay hx) m hy
      | move _ m' hz ih => exact .move ih m' hz
    induction hw with
    | stop h => exact .stay h
    | move h m _ ih => exact front h m ih

theorem join_left (x : V → Bool) (h : H → Bool) :
    LoopsKept.look Sum.inl (PlatesOnRods.join x h) = x := rfl

theorem play_walk {x y : V → Bool} {h g : H → Bool} {k : Nat}
    (p : PlatesOnRods.Play (PlatesOnRods.Written F) x h k y g) :
    ∃ a, LoopsKept.Walk (Meets F) (PlatesOnRods.join x h) a (PlatesOnRods.join y g) ∧
      (LoopsKept.seen Sum.inl (PlatesOnRods.join x h) a).length = k := by
  induction p with
  | stay h => exact ⟨[], .stop h, rfl⟩
  | @hidden k y g g' _ m ok ih =>
    obtain ⟨a, ha, e⟩ := ih
    obtain ⟨i, c, r⟩ := m
    refine ⟨a ++ [PlatesOnRods.join y g'], ha.append (.move ha.last ⟨.inr i, c, fun j n => ?_⟩
      (.stop ok)), ?_⟩
    · cases j with
      | inl _ => rfl
      | inr j => exact r j fun e => n (by rw [e])
    · rw [LoopsKept.seen_append ha, LoopsKept.seen_same (by rfl), List.length_append, e]
      rfl
  | @visible k y g z _ m ok ih =>
    obtain ⟨a, ha, e⟩ := ih
    obtain ⟨i, c, r⟩ := m
    refine ⟨a ++ [PlatesOnRods.join z g], ha.append (.move ha.last ⟨.inl i, c, fun j n => ?_⟩
      (.stop ok)), ?_⟩
    · cases j with
      | inl j => exact r j fun e => n (by rw [e])
      | inr _ => rfl
    · rw [LoopsKept.seen_append ha, LoopsKept.seen_new, List.length_append, e]
      · rfl
      · exact fun e => c (congrFun e i)

theorem walk_play {s t : V ⊕ H → Bool} {a} (w : LoopsKept.Walk (Meets F) s a t) :
    PlatesOnRods.Play (PlatesOnRods.Written F) (fun v => s (.inl v)) (fun i => s (.inr i))
      (LoopsKept.seen Sum.inl s a).length (fun v => t (.inl v)) fun i => t (.inr i) := by
  have whole : ∀ {s : V ⊕ H → Bool}, Meets F s →
      PlatesOnRods.Written F (fun v => s (.inl v)) fun i => s (.inr i) := by
    intro s h
    show Meets F (PlatesOnRods.join _ _)
    rw [← PlatesOnRods.join_parts]
    exact h
  induction w with
  | stop h => exact .stay (whole h)
  | @move s u t a hs m w ih =>
    obtain ⟨i, c, r⟩ := m
    have hu := whole w.first
    cases i with
    | inl v =>
      have e : (fun i => u (.inr i)) = fun i => s (.inr i) := funext fun i => r _ (by simp)
      rw [LoopsKept.seen_new fun e => c (congrFun e v), List.length_cons, Nat.add_comm]
      refine (PlatesOnRods.Play.visible (.stay (whole hs)) ⟨v, c, fun j n => r _ ?_⟩ ?_).trans ?_
      · exact fun e => n (Sum.inl.inj e)
      · rw [← e]; exact hu
      · rw [← e]; exact ih
    | inr i =>
      have e : (fun v => u (.inl v)) = fun v => s (.inl v) := funext fun i => r _ (by simp)
      have e' : LoopsKept.look (Sum.inl : V → V ⊕ H) u = LoopsKept.look Sum.inl s := e
      rw [LoopsKept.seen_same e']
      have one : PlatesOnRods.Play (PlatesOnRods.Written F) (fun v => s (.inl v))
          (fun i => s (.inr i)) 0 (fun v => s (.inl v)) fun i => u (.inr i) := by
        refine .hidden (.stay (whole hs)) ⟨i, c, fun j n => r _ fun e => n (Sum.inr.inj e)⟩ ?_
        rw [← e]; exact hu
      rw [e] at ih
      have both := one.trans ih
      rw [Nat.zero_add] at both
      exact both

/-- A machine with the same loops is in particular the same puzzle in the sense of
`PlatesOnRods.lean`. -/
theorem same_puzzle (A : LoopsKept.SameLoops Sum.inl R (Meets F)) :
    PlatesOnRods.SamePuzzle R (PlatesOnRods.Written F) where
  positions x := by
    constructor
    · intro h
      obtain ⟨s, hs, e⟩ := A.fill x h
      refine ⟨fun i => s (.inr i), ?_⟩
      show Meets F (PlatesOnRods.join _ _)
      rw [← e]
      have := PlatesOnRods.join_parts s
      exact this ▸ hs
    · rintro ⟨h, k⟩
      exact A.fit _ k
  solutions k x h y g hx hy := by
    rw [route_walk]
    constructor
    · intro p
      obtain ⟨a, w, e⟩ := play_walk p
      exact ⟨_, A.play w, e⟩
    · rintro ⟨w, hw, e⟩
      obtain ⟨a, ha, e'⟩ := A.lift (s := PlatesOnRods.join x h) (t := PlatesOnRods.join y g) hx hy hw
      have p := walk_play ha
      rw [e', e] at p
      exact p

end Counts

/-! ### First answer: positions given by a circuit, commuting moves may be swapped -/

/-- **Size, rules, loops and prices at once.** Let a circuit of `g` NAND gates recognise the legal
positions of `n` two-place pieces. Then there is one closed box of loose solid blocks with these
properties.

* It has at most `151 n + 72 g + 40` parts: a plate for each of the `n` pieces, `54 n + 24 g + 15`
  hidden plates and at most `96 n + 48 g + 25` rods. The walls and all parts are one block each, and
  the outside has the stated measures (`Made`).
* After one level cut every part lifts straight out (`Lifts`).
* It shows exactly the legal positions, plays with exactly `k` slides of shown plates match solutions
  with exactly `k` moves (`Same`), and pushing several parts at once gains nothing (`Single`).
* It has exactly the loops of the puzzle, where two independent moves may be swapped (`Keeps`). By
  `Keeps.cheapest` the least number of shown moves in every class of plays is the length of the
  shortest solution in the class of solutions that it shows. -/
theorem circuit_all {n g : Nat} (C : CompactMachine.Circuit n g) :
    ∃ (H : Type) (_ : PlatesOnRods.Listed H) (F : List (Rule (Fin n ⊕ H))),
      PlatesOnRods.size H = 54 * n + 24 * g + 15 ∧ F.length ≤ 96 * n + 48 * g + 25 ∧
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 151 * n + 72 * g + 40 ∧
      (PlatesOnRods.box F).Made (PlatesOnRods.low (55 * n + 24 * g + 15) F.length)
        (PlatesOnRods.high (55 * n + 24 * g + 15) F.length) ∧
      (∀ a, (PlatesOnRods.box F).Fits a →
        (∀ p, PlatesOnRods.Whole (PlatesOnRods.piece F a p)) ∧
          PlatesOnRods.Lifts (PlatesOnRods.piece F a) PlatesOnRods.Piece.turn) ∧
      (PlatesOnRods.box F).Same C.Accepts ∧ (PlatesOnRods.box F).Single ∧
      Keeps (PlatesOnRods.box F) C.Accepts := by
  obtain ⟨A, small, count, inner⟩ := ThreeCopies.circuit_keeps_loops C
  let E : List (Rule (Fin n ⊕ ThreeCopies.Inner C.wiring)) := ThreeCopies.machine C.wiring
  have A : LoopsKept.SameLoops Sum.inl C.Accepts (Meets E) := A
  have small : ∀ c, c ∈ E → c.length ≤ 3 := small
  have count : E.length = 96 * n + 48 * g + 25 := count
  let here : PlatesOnRods.Listed (ThreeCopies.Inner C.wiring) :=
    ⟨LoopsKept.Listed.all, LoopsKept.Listed.complete⟩
  have hidden : PlatesOnRods.size (ThreeCopies.Inner C.wiring) = 54 * n + 24 * g + 15 := inner
  have keep := rules_keep small A
  rw [← trim_meets E] at A
  have small' : ∀ c, c ∈ trim E → c.length ≤ 3 := fun c hc => small c (trim_mem.1 hc).1
  have fewer := trim_length E
  rw [count] at fewer
  obtain ⟨same, single, made, parts⟩ := PlatesOnRods.rules_box (trim E) small' (same_puzzle A)
  have total : PlatesOnRods.size (Fin n ⊕ ThreeCopies.Inner C.wiring) = 55 * n + 24 * g + 15 := by
    rw [PlatesOnRods.size_sum, PlatesOnRods.size_fin, hidden]; omega
  rw [total] at made
  refine ⟨_, here, trim E, hidden, fewer, ?_, made,
    fun a h => PlatesOnRods.box_opens small' h, same, single, keep⟩
  rw [parts, PlatesOnRods.size_fin, hidden]
  omega

/-! ### Second answer: moves of any kind given by a circuit -/

open Classical in
/-- The moves that a walk shows under a reading, one after the other. Each is written as the pair of
the positions before and after it. -/
noncomputable def moves (B : Box V) (read : (V → Bool) → P) :
    (B.Part → Place) → List (B.Part → Place) → List (P × P)
  | _, [] => []
  | a, b :: l => (if read (B.look b) = read (B.look a) then [] else
      [(read (B.look a), read (B.look b))]) ++ moves B read b l

theorem moves_shown (B : Box V) (read : (V → Bool) → P) :
    ∀ (l : List (B.Part → Place)) (a : B.Part → Place),
      moves B read a l = NoIdleLoops.solution read (B.look a) (shown B a l)
  | [], _ => rfl
  | b :: l, a => by
    have ih := moves_shown B read l b
    unfold moves shown
    by_cases h : B.look b = B.look a
    · rw [if_pos h, if_pos (by rw [h]), ih, h]
      rfl
    · rw [if_neg h, ih]
      rfl

/-- The box with the reading `read` is the puzzle `Z` with its exact solutions and its exact loops.
A move of `Z` may change many parts at once.

* `shows`: every position is shown.
* `sound`: every walk of the box shows a solution.
* `full`: every solution is shown, move by move, between any two full arrangements that show its
  ends.
* `loops`: two walks with the same ends can be changed into each other exactly when they show the
  same solution, up to moves that are undone at once. -/
structure Plays (B : Box V) (read : (V → Bool) → P) (Z : UniversalPuzzle.Puzzle P) : Prop where
  shows : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  sound : ∀ {a l b}, Walk B a l b →
    NoIdleLoops.Solution Z (read (B.look a)) (moves B read a l) (read (B.look b))
  full : ∀ {a b w}, B.Fits a → B.Fits b →
    NoIdleLoops.Solution Z (read (B.look a)) w (read (B.look b)) →
      ∃ l, Walk B a l b ∧ moves B read a l = w
  loops : ∀ {a b l m}, Walk B a l b → Walk B a m b →
    (Deform B a l m ↔ NoIdleLoops.Same NoIdleLoops.swap (moves B read a l) (moves B read a m))

open Classical in
theorem push_short {M : Type} (inv : M → M) (e : M) :
    ∀ l : List M, (NoIdleLoops.push inv e l).length ≤ l.length + 1
  | [] => Nat.le_refl _
  | f :: k => by
    show (if f = inv e then k else e :: f :: k).length ≤ k.length + 1 + 1
    by_cases h : f = inv e
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact Nat.le_refl _

theorem reduce_short {M : Type} (inv : M → M) :
    ∀ l : List M, (NoIdleLoops.reduce inv l).length ≤ l.length
  | [] => Nat.le_refl _
  | e :: l => Nat.le_trans (push_short inv e _) (Nat.succ_le_succ (reduce_short inv l))

/-- **The cheapest play of a class.** Every play can be changed into one that shows exactly the
solution without moves that are undone at once. No play of its class shows fewer moves. -/
theorem Plays.cheapest {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    (A : Plays B read Z) {a b : B.Part → Place} {l} (h : Walk B a l b) :
    ∃ m, Walk B a m b ∧ Deform B a l m ∧
      moves B read a m = NoIdleLoops.reduce NoIdleLoops.swap (moves B read a l) ∧
      ∀ m', Walk B a m' b → Deform B a l m' →
        (moves B read a m).length ≤ (moves B read a m').length := by
  obtain ⟨m, hm, e⟩ := A.full h.first h.last (NoIdleLoops.reduce_solution (A.sound h))
  refine ⟨m, hm, (A.loops h hm).2 (by rw [e]; exact NoIdleLoops.same_reduce _), e,
    fun m' h' d => ?_⟩
  have same := (NoIdleLoops.same_iff NoIdleLoops.swap_swap).1 ((A.loops h h').1 d)
  rw [e, same]
  exact reduce_short _ _

/-- **Exact counts.** -/
theorem Plays.counts {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    (A : Plays B read Z) {a b : B.Part → Place} (ha : B.Fits a) (hb : B.Fits b) (k : Nat) :
    (∃ l, Walk B a l b ∧ (moves B read a l).length = k) ↔
      Z.Route (read (B.look a)) k (read (B.look b)) := by
  constructor
  · rintro ⟨l, h, rfl⟩
    exact (A.sound h).route
  · intro r
    obtain ⟨w, e, h⟩ := NoIdleLoops.solution_of_route r
    obtain ⟨l, hl, e'⟩ := A.full ha hb h
    exact ⟨l, hl, by rw [e', e]⟩

/-- An exact machine whose box keeps its loops is an exact box. -/
theorem plays_of {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    {L : (V → Bool) → Prop} {d : Nat} (A : Keeps B L) (E : NoIdleLoops.Exact L read Z d) :
    Plays B read Z where
  shows p := by
    obtain ⟨s, hs, e⟩ := E.shown p
    obtain ⟨a, ha, e'⟩ := A.fill s hs
    exact ⟨a, ha, by rw [e', e]⟩
  sound h := by
    rw [moves_shown]
    exact E.sound (walk_iff.1 (A.play h))
  full ha hb h := by
    obtain ⟨w, hw, e, -⟩ := E.full (A.fit _ ha) (A.fit _ hb) h
    obtain ⟨l, hl, e'⟩ := A.lift ha hb (walk_iff.2 hw)
    exact ⟨l, hl, by rw [moves_shown, e', e]⟩
  loops h k := by
    rw [moves_shown, moves_shown, A.loops h k, deform_iff]
    exact E.loops (walk_iff.1 (A.play h)) (walk_iff.1 (A.play k))

/-- The box of a machine of `NoIdleLoops.lean`. Every piece of the machine has a plate that shows
it, and every rule has a rod. -/
theorem machine_plays {K : Type} [PlatesOnRods.Listed K] {F : List (Rule K)}
    (small : ∀ c, c ∈ F → c.length ≤ 3) {read : (K → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    {d : Nat} (E : NoIdleLoops.Exact (Meets F) read Z d) :
    Plays (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))) read Z ∧
      (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Single ∧
      (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Made
        (PlatesOnRods.low (PlatesOnRods.size K) (trim (F.map PlatesOnRods.lift)).length)
        (PlatesOnRods.high (PlatesOnRods.size K) (trim (F.map PlatesOnRods.lift)).length) ∧
      PlatesOnRods.size (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Part ≤
        PlatesOnRods.size K + F.length := by
  have small' : ∀ c, c ∈ F.map PlatesOnRods.lift → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    rw [PlatesOnRods.lift, List.length_map]
    exact small d hd
  have A : LoopsKept.SameLoops (Sum.inl : K → K ⊕ Empty) (Meets F)
      (Meets (F.map PlatesOnRods.lift)) := by
    have A := ThreeCopies.renamed (Sum.inl : K → K ⊕ Empty)
      (fun i => match i with | .inl k => k | .inr e => e.elim)
      (fun i => match i with | .inl _ => rfl | .inr e => e.elim) (fun _ => rfl) (S := Meets F)
    have e : (fun s => Meets F (LoopsKept.look (Sum.inl : K → K ⊕ Empty) s)) =
        Meets (F.map PlatesOnRods.lift) := by
      funext s
      apply propext
      have h := PlatesOnRods.lift_written (F := F) (x := fun k => s (.inl k))
        (h := fun e => s (.inr e))
      unfold PlatesOnRods.Written at h
      rw [← PlatesOnRods.join_parts] at h
      exact h.symm
    rw [e] at A
    exact A
  have keep := rules_keep small' A
  rw [← trim_meets (F.map PlatesOnRods.lift)] at A
  have small'' : ∀ c, c ∈ trim (F.map PlatesOnRods.lift) → c.length ≤ 3 :=
    fun c hc => small' c (trim_mem.1 hc).1
  obtain ⟨-, single, made, parts⟩ := PlatesOnRods.rules_box _ small'' (same_puzzle A)
  have z : PlatesOnRods.size Empty = 0 := rfl
  have total : PlatesOnRods.size (K ⊕ Empty) = PlatesOnRods.size K := by
    rw [PlatesOnRods.size_sum, z]; rfl
  rw [total] at made
  refine ⟨plays_of keep E, single, made, ?_⟩
  rw [parts, z]
  have := trim_length (F.map PlatesOnRods.lift)
  rw [List.length_map] at this
  omega

/-- **Size, rules, loops and prices at once for moves of any kind.** The positions of a puzzle are
pictures of `n` bits, and a circuit of `g` NAND gates tells of two different pictures whether a move
joins them. A move may change many bits at once, like a turn of the Rubik's Cube. Every move is
reversible. Then there is a closed box of at most `64 n + 10 g + 57` loose solid blocks, with a
reading of its plates, that has exactly the solutions and exactly the loops of the puzzle. Here the
loops are those of the graph of positions and moves. -/
theorem pictures_all [UniversalPuzzle.Listed V] {g : Nat} {Z : UniversalPuzzle.Puzzle P}
    (undo : Z.Undoable) {pos : (V → Bool) → P} (onto : ∀ p, ∃ x, pos x = p)
    (inj : ∀ x y, pos x = pos y → x = y)
    (C : UniversalPuzzle.Gates (UniversalPuzzle.Input V Empty) g)
    (out : UniversalPuzzle.Input V Empty ⊕ Fin g)
    (right : UniversalPuzzle.Right C out (fun e => e.elim) pos Z) :
    ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
      (read : (K → Bool) → P) (lo hi : Place),
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 64 * UniversalPuzzle.size V + 10 * g + 57 ∧
      (PlatesOnRods.box F).Made lo hi ∧ Plays (PlatesOnRods.box F) read Z := by
  obtain ⟨K, list, F, read, short, count, size, exact⟩ :=
    NoIdleLoops.small_exact_pictures undo onto inj C out right
  let here : PlatesOnRods.Listed K := ⟨list.all, list.complete⟩
  have size : PlatesOnRods.size K = 19 * UniversalPuzzle.size V + 3 * g + 19 := size
  obtain ⟨plays, -, made, parts⟩ := machine_plays (F := F) short exact
  refine ⟨K, here, _, read, _, _, ?_, made, plays⟩
  refine Nat.le_trans parts ?_
  rw [size]
  have count : F.length = 45 * UniversalPuzzle.size V + 7 * g + 38 := count
  rw [count]
  omega

/-- The same when only some pictures show a position. The circuit gives three answers about two
pictures: whether the first shows a position, whether the second does, and whether a move joins
them. At most `94 n + 10 g + 117` blocks are enough. -/
theorem puzzle_all [UniversalPuzzle.Listed V] {g : Nat} {Z : UniversalPuzzle.Puzzle P}
    (undo : Z.Undoable) (start : P) (main : P → V → Bool) (inj : ∀ p q, main p = main q → p = q)
    (C : UniversalPuzzle.Gates (UniversalPuzzle.Input V Empty) g)
    (a b c : UniversalPuzzle.Input V Empty ⊕ Fin g)
    (ha : ∀ x y, UniversalPuzzle.Says C a (fun e => e.elim) x y ↔ ∃ p, x = main p)
    (hb : ∀ x y, UniversalPuzzle.Says C b (fun e => e.elim) x y ↔ ∃ p, y = main p)
    (hc : ∀ p q, p ≠ q →
      (UniversalPuzzle.Says C c (fun e => e.elim) (main p) (main q) ↔ Z.move p q)) :
    ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
      (read : (K → Bool) → P) (lo hi : Place),
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 94 * UniversalPuzzle.size V + 10 * g + 117 ∧
      (PlatesOnRods.box F).Made lo hi ∧ Plays (PlatesOnRods.box F) read Z := by
  obtain ⟨K, list, F, read, short, count, size, exact⟩ :=
    NoIdleLoops.small_exact undo start main inj C a b c ha hb hc
  let here : PlatesOnRods.Listed K := ⟨list.all, list.complete⟩
  have size : PlatesOnRods.size K = 28 * UniversalPuzzle.size V + 3 * g + 37 := size
  obtain ⟨plays, -, made, parts⟩ := machine_plays (F := F) short exact
  refine ⟨K, here, _, read, _, _, ?_, made, plays⟩
  refine Nat.le_trans parts ?_
  rw [size]
  have count : F.length = 66 * UniversalPuzzle.size V + 7 * g + 80 := count
  rw [count]
  omega
end CompactAll

#print axioms CompactAll.circuit_all
#print axioms CompactAll.Keeps.cheapest
#print axioms CompactAll.pictures_all
#print axioms CompactAll.puzzle_all
#print axioms CompactAll.Plays.cheapest
#print axioms CompactAll.Plays.counts
