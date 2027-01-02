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
