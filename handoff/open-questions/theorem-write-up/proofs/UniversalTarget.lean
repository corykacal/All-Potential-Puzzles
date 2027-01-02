-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import UniversalPuzzle
import NoIdleLoops
import PlatesOnRods

/-!
# The universal puzzle theorem as one statement

This file writes the theorem down. It does not prove it. `SlidingTarget` is a definition, and nobody
has a proof of it yet.

In words. There is a number `c` such that every finite puzzle is a closed box of loose solid blocks.
If pictures of `n` bits show the positions and a circuit of `g` NAND gates checks a move, then
`c (n + g + 1)` blocks are enough. The box shows the positions of the puzzle. Its plays are the
solutions of the puzzle, move by move. Two plays can be changed into each other by small changes
exactly when they tell the same solution, after moves that are taken back at once have been removed.
The player keeps one rule: the plate of the latch comes out only while the plate of the button is
in. If every move can be reversed, the player needs no rule.

`LogicTarget` is the same statement about a list of rules on two-place pieces, before any blocks are
built. All that is known about it suggests to prove it first.

What is proved here:
* `Same.counts`: the statement about single moves gives the one about numbers of moves. A play with
  exactly `k` changes of the shown position joins two arrangements exactly when a solution with
  exactly `k` moves joins their positions.
* `Same.undoable`: a box that needs no rule plays only puzzles whose moves can be reversed.
* `parts`, `opens`: a box of this kind has one plate for each piece and one rod for each rule, every
  part and the walls are one block each, and after one level cut the pieces can be lifted out one
  after the other. So the target need not ask for this.

What the target leaves out: a falling part in place of the rule for the latch, parts that move a
little or turn, one box for all puzzles of a size, and pushes of several parts at once.
-/

namespace UniversalTarget

open PlatesOnRods (Box Place Slide Listed Rule Meets box lift size)
open UniversalPuzzle (Puzzle Gates Input Says)
open NoIdleLoops (Solution swap)

variable {V I P S : Type}

/-! ### Plays of a system with a rule for the player -/

/-- A system: which states are in order, and which steps the player may make. -/
structure System (S : Type) where
  legal : S → Prop
  step : S → S → Prop

/-- A play from `a` to `c`. The list holds the states after the first one. -/
inductive Walk (M : System S) : S → List S → S → Prop
  | stay {a} : M.legal a → Walk M a [] a
  | step {a b l c} : M.legal a → M.step a b → Walk M b l c → Walk M a (b :: l) c

/-- **Small changes of a play.** A step that is taken back at once may be put in or left out, if the
player may make both steps. Two steps may be made in the other order, if the player may make them in
both orders. Both ends stay as they are. -/
inductive Deform (M : System S) : S → List S → List S → Prop
  | refl (a l) : Deform M a l l
  | symm {a l m} : Deform M a l m → Deform M a m l
  | trans {a l m n} : Deform M a l m → Deform M a m n → Deform M a l n
  | later {a b l m} : M.legal a → M.step a b → Deform M b l m → Deform M a (b :: l) (b :: m)
  | back {a b} (l) : M.legal a → M.legal b → M.step a b → M.step b a → Deform M a (b :: a :: l) l
  | square {a b c d} (l) : M.legal a → M.legal b → M.legal c → M.legal d →
      M.step a b → M.step b d → M.step a c → M.step c d → Deform M a (b :: d :: l) (c :: d :: l)

open Classical in
/-- The moves that a play shows, one after the other. Steps that keep the reading show nothing. -/
noncomputable def moves (read : S → P) : S → List S → List (P × P)
  | _, [] => []
  | a, b :: l => (if read b = read a then [] else [(read a, read b)]) ++ moves read b l

/-- **The system is the puzzle.**
* `shows`: every position is shown.
* `sound`: every play shows a solution.
* `full`: every solution can be played, move by move, between any two states that show its ends.
* `loops`: two plays with the same ends can be changed into each other exactly when they show the
  same solution, after moves that are taken back at once have been removed. -/
structure Same (M : System S) (read : S → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, M.legal a ∧ read a = p
  sound : ∀ {a l b}, Walk M a l b → Solution Z (read a) (moves read a l) (read b)
  full : ∀ {a b w}, M.legal a → M.legal b → Solution Z (read a) w (read b) →
    ∃ l, Walk M a l b ∧ moves read a l = w
  loops : ∀ {a b l m}, Walk M a l b → Walk M a m b →
    (Deform M a l m ↔ NoIdleLoops.Same swap (moves read a l) (moves read a m))

/-- **Exact counts.** -/
theorem Same.counts {M : System S} {read : S → P} {Z : Puzzle P} (h : Same M read Z) {a b : S}
    (ha : M.legal a) (hb : M.legal b) (k : Nat) :
    (∃ l, Walk M a l b ∧ (moves read a l).length = k) ↔
      ∃ w, Solution Z (read a) w (read b) ∧ w.length = k := by
  constructor
  · rintro ⟨l, w, e⟩
    exact ⟨_, h.sound w, e⟩
  · rintro ⟨w, s, e⟩
    obtain ⟨l, hl, e'⟩ := h.full ha hb s
    exact ⟨l, hl, by rw [e', e]⟩

/-! ### The two systems -/

/-- The rule of the latch. The piece `latch` changes from in to out only while the piece `button` is
in. A piece is in when its value is `true`. -/
def Held (latch button : I) (x y : I → Bool) : Prop :=
  x latch = true → y latch = false → x button = true

/-- The states of two-place pieces that meet the rules `F`. One piece changes its place at a time, and
the player keeps the rule `law`. -/
def machine (F : List (Rule I)) (law : (I → Bool) → (I → Bool) → Prop) : System (I → Bool) where
  legal := Meets F
  step x y := (∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j) ∧ law x y

/-- The full arrangements of a box. One part slides by one cube at a time, and the player keeps the
rule `law` about what the box shows. -/
def solid (B : Box V) (law : (V → Bool) → (V → Bool) → Prop) : System (B.Part → Place) where
  legal := B.Fits
  step a b := (∃ p, Slide p a b) ∧ law (B.look a) (B.look b)

/-! ### The target -/

/-- **The circuit checks a move.** Every position `p` has its own picture `main p` of `n` bits. The
circuit looks at two pictures and gives three answers on the wires `a`, `b` and `c`: whether the
first picture shows a position, whether the second one does, and, for two different positions,
whether a move leads from the first to the second. -/
structure Checks {n g : Nat} (C : Gates (Input (Fin n) Empty) g) (a b c : Input (Fin n) Empty ⊕ Fin g)
    (main : P → Fin n → Bool) (Z : Puzzle P) : Prop where
  own : ∀ p q, main p = main q → p = q
  first : ∀ x y, Says C a (fun e => e.elim) x y ↔ ∃ p, x = main p
  second : ∀ x y, Says C b (fun e => e.elim) x y ↔ ∃ p, y = main p
  move : ∀ p q, p ≠ q → (Says C c (fun e => e.elim) (main p) (main q) ↔ Z.move p q)

/-- **The target in logic.** Every puzzle is a list of rules on at most three two-place pieces each, and
the list grows only like the move test. The rule of the latch is the only rule for the player. If
all moves can be reversed, the player needs none. -/
def LogicTarget : Prop :=
  ∃ c : Nat, ∀ (n g : Nat) (P : Type) (_ : P) (Z : Puzzle P) (main : P → Fin n → Bool)
    (C : Gates (Input (Fin n) Empty) g) (x y z : Input (Fin n) Empty ⊕ Fin g),
    Checks C x y z main Z →
    ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (latch button : K) (read : (K → Bool) → P),
      (∀ r, r ∈ F → r.length ≤ 3) ∧ size K + F.length ≤ c * (n + g + 1) ∧
      Same (machine F (Held latch button)) read Z ∧
      (Z.Undoable → Same (machine F fun _ _ => True) read Z)

/-- **The target for solid blocks that slide by whole cubes.** The same for the closed box with one
plate for each piece and one rod for each rule. -/
def SlidingTarget : Prop :=
  ∃ c : Nat, ∀ (n g : Nat) (P : Type) (_ : P) (Z : Puzzle P) (main : P → Fin n → Bool)
    (C : Gates (Input (Fin n) Empty) g) (x y z : Input (Fin n) Empty ⊕ Fin g),
    Checks C x y z main Z →
    ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (latch button : K) (read : (K → Bool) → P),
      (∀ r, r ∈ F → r.length ≤ 3) ∧ size (box (F.map lift)).Part ≤ c * (n + g + 1) ∧
      Same (solid (box (F.map lift)) (Held latch button)) (fun a => read ((box (F.map lift)).look a))
        Z ∧
      (Z.Undoable →
        Same (solid (box (F.map lift)) fun _ _ => True) (fun a => read ((box (F.map lift)).look a)) Z)

/-! ### What the target need not ask for -/

theorem map_short {F : List (Rule I)} (short : ∀ r, r ∈ F → r.length ≤ 3) :
    ∀ r, r ∈ F.map lift → r.length ≤ 3 := by
  intro r hr
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
  rw [lift, List.length_map]
  exact short d hd

theorem size_lift [Listed I] : size (I ⊕ Empty) = size I := by
  rw [PlatesOnRods.size_sum]
  rfl

/-- One plate for each piece, one rod for each rule, and every part and the walls are one block. -/
theorem parts [Listed I] {F : List (Rule I)} (short : ∀ r, r ∈ F → r.length ≤ 3) :
    size (box (F.map lift)).Part = size I + F.length ∧
      (box (F.map lift)).Made (PlatesOnRods.low (size I) F.length)
        (PlatesOnRods.high (size I) F.length) := by
  obtain ⟨_, _, made, count⟩ :=
    PlatesOnRods.rules_box (F.map lift) (map_short short) (PlatesOnRods.lift_same F)
  rw [size_lift, List.length_map] at made
  rw [List.length_map] at count
  exact ⟨count, made⟩

/-- After one level cut every piece is one block and can be lifted out when its turn has come. -/
theorem opens [Listed I] {F : List (Rule I)} (short : ∀ r, r ∈ F → r.length ≤ 3)
    {a : (box (F.map lift)).Part → Place} (fits : (box (F.map lift)).Fits a) :
    (∀ p, PlatesOnRods.Whole (PlatesOnRods.piece (F.map lift) a p)) ∧
      PlatesOnRods.Lifts (PlatesOnRods.piece (F.map lift) a) PlatesOnRods.Piece.turn :=
  PlatesOnRods.box_opens (map_short short) fits

/-! ### Without a rule all moves can be reversed -/

theorem near_back {d e : Place} (h : PlatesOnRods.Near d e) : PlatesOnRods.Near e d := by
  unfold PlatesOnRods.Near at *
  omega

theorem Walk.first {M : System S} {a c : S} {l : List S} (h : Walk M a l c) : M.legal a := by
  cases h <;> assumption

theorem Walk.last {M : System S} {a c : S} {l : List S} (h : Walk M a l c) : M.legal c := by
  induction h with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Walk.snoc {M : System S} {a b c : S} {l : List S} (h : Walk M a l b) (s : M.step b c)
    (hc : M.legal c) : Walk M a (l ++ [c]) c := by
  induction h with
  | stay h => exact .step h s (.stay hc)
  | step h t _ ih => exact .step h t (ih s)

theorem moves_append (read : S → P) : ∀ (l m : List S) (a b : S) {M : System S}, Walk M a l b →
    moves read a (l ++ m) = moves read a l ++ moves read b m
  | [], m, a, b, M, h => by cases h; rfl
  | c :: l, m, a, b, M, h => by
    cases h with
    | step _ _ w =>
      show _ ++ moves read c (l ++ m) = (_ ++ moves read c l) ++ _
      rw [moves_append read l m c b w, List.append_assoc]

theorem moves_cons (read : S → P) (a b : S) (l : List S) :
    (moves read a (b :: l)).length = (moves read a [b]).length + (moves read b l).length := by
  show (_ ++ moves read b l).length = (_ ++ []).length + _
  rw [List.append_nil, List.length_append]

theorem moves_one (read : S → P) (a b : S) :
    (moves read a [b]).length = (moves read b [a]).length := by
  unfold moves
  by_cases h : read b = read a
  · rw [if_pos h, if_pos h.symm]
    rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    rfl

/-- A play backwards shows as many moves. -/
theorem Walk.reverse {M : System S} (back : ∀ {a b}, M.step a b → M.step b a) (read : S → P)
    {a c : S} {l : List S} (h : Walk M a l c) :
    ∃ m, Walk M c m a ∧ (moves read c m).length = (moves read a l).length := by
  induction h with
  | stay h => exact ⟨[], .stay h, rfl⟩
  | @step a b l c ha s _ ih =>
    obtain ⟨m, hm, e⟩ := ih
    refine ⟨m ++ [a], hm.snoc (back s) ha, ?_⟩
    rw [moves_append read m [a] c b hm, List.length_append, e, moves_cons read a b l,
      moves_one read a b, Nat.add_comm]

theorem one_move {Z : Puzzle P} {p q : P} {w : List (P × P)} (s : Solution Z p w q)
    (e : w.length = 1) : Z.move p q := by
  cases s with
  | stay => exact absurd e (by simp)
  | move m r =>
    cases r with
    | stay => exact m
    | move _ _ => exact absurd e (by simp)

/-- **A box that needs no rule plays only puzzles whose moves can be reversed.** -/
theorem Same.undoable {B : Box V} {read : (B.Part → Place) → P} {Z : Puzzle P}
    (h : Same (solid B fun _ _ => True) read Z) : Z.Undoable := by
  intro p q m
  obtain ⟨a, ha, rfl⟩ := h.shows p
  obtain ⟨b, hb, rfl⟩ := h.shows q
  obtain ⟨l, hl, e⟩ := h.full ha hb (.move m (.stay _))
  have back : ∀ {a b : B.Part → Place}, (solid B fun _ _ => True).step a b →
      (solid B fun _ _ => True).step b a := by
    rintro a b ⟨⟨p, near, rest⟩, -⟩
    exact ⟨⟨p, near_back near, fun q hq => (rest q hq).symm⟩, trivial⟩
  obtain ⟨r, hr, c⟩ := hl.reverse back read
  exact one_move (h.sound hr) (by rw [c, e]; rfl)

end UniversalTarget

#print axioms UniversalTarget.Same.counts
#print axioms UniversalTarget.Same.undoable
#print axioms UniversalTarget.parts
#print axioms UniversalTarget.opens
#check UniversalTarget.LogicTarget
#check UniversalTarget.SlidingTarget
