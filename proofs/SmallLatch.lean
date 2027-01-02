/-!
One small box with one latch plays every puzzle with a short description, one-way moves included.

Prepend `UniversalPuzzle.lean`, `CircuitBox.lean`, `SlimBox.lean`, `PlatesOnRods.lean` and
`OneLatch.lean`.

What a puzzle player should take away. A puzzle is a collection of positions with moves between
them. A move may change many parts at once, like a turn of the Rubik's Cube. It may also be
one-way, like a ball that drops into a hole. The number of positions can be far larger than anyone
can list. Suppose that a position is shown by a picture of n bits, and that a circuit of g NAND
gates looks at two pictures and says whether they show the same position or the puzzle has a move
from the first one to the second one. Then a closed box of loose solid blocks is this puzzle. The
blocks slide and never turn. One block has a latch that lets it go back only while another block,
the button, is in. Nothing else in the box works one way only. The number of blocks follows n and
g and not the number of positions. Solutions of the box and of the puzzle have the same numbers of
moves, when we count how often the box changes the position that it shows.

One-way moves cost no extra parts. The same box serves a puzzle with one-way moves and the puzzle
in which every move can also be made backwards. With the latch the box is the first puzzle, and
without the latch it is the second one.

What is proved:

* `one_small_latch`. For all n and g there is one box for all puzzles that g gates describe on
  pictures of n bits. Let N = 2 n + 3 g + 1 and M = N (log N + 1), where the logarithm has base
  two and is rounded down. The box has at most 163 M loose solid blocks, and at most 6 M of them
  are switch plates. It can be put together. For every such puzzle, reversible or not, the switch
  plates can be set once so that the box with its latch is this puzzle. Without the latch the same
  box is the puzzle with every move made reversible. So the latch is needed exactly when some move
  can't be reversed.
* `slim_latch`. The same with exact numbers.
* `small_latch`. A box for one puzzle needs no switches. It has 14 n + 10 g + 7 loose solid
  blocks.
* `Is` and `Becomes` say what it means that a device is a puzzle. It shows every position. Between
  any two full arrangements, hidden parts included, there is a play that changes the shown
  position exactly k times if and only if the puzzle has a solution with k moves. `Is.goals` says
  what follows for a start and a goal: the same solvability, the same shortest solutions, and no
  new dead ends.
* `catch_plays`, `free_plays`, `catch_needed` and `catch_quick`. The same for the machine of
  `UniversalPuzzle.lean`, before it is made of solids. `one_latch_machine` gives its size and a
  bound on the work. A solution with k moves takes at most 572 (k + 2) M moves of pieces.
* `every_puzzle`. No finite puzzle is left out. With N positions, 40 N^2 + 94 N + 37 blocks are
  enough. For few positions the box of `OneLatch.lean` is smaller.
* `sticker_latch`. One box with one latch for all sticker puzzles with p places, 2^c colors and at
  most m turns. Every turn may be one-way.
* `cube_latch`. One box with 2639341 loose solid blocks, 27648 of them switch plates, for all
  sticker puzzles with 48 places, eight colors and at most twelve turns. So any choice of the
  twelve quarter turns of the Rubik's Cube has a setting.
* `clockwise_latch`. One box with 62713 loose solid blocks is two cubes. With its latch it is the
  cube on which every face turns clockwise only. Without the latch it is the Rubik's Cube. Here a
  position is any way to color the 48 places with eight colors.
* `order_of_switches`. The number of switch plates has the right order. For move tests of 14 m + 6
  gates on pictures of 2 m bits, with m = 2^(e + 1), there is a box with 384 (e + 7) 2^e switch
  plates. Every device with switches and a fixed reading that can be each of these puzzles has at
  least e 2^e switches, whatever its parts and its house rules are.
* `fair_undoable`. A device whose steps can all be made backwards plays only puzzles whose moves
  can all be reversed. So no box of sliding blocks makes a one-way move without some part that
  works one way only.

How it works. The machine holds two pictures, before and after, and a pointer that uncovers one of
them. The circuit reads both pictures, and the rules let the pointer swing only when the circuit
says yes or when both pictures are equal. A further piece called `alike` may be on only while both
pictures are equal. The pointer is the latch and `alike` is its button (`Catch`). When the pointer
goes on, the shown picture changes from the first to the second, and the circuit has allowed this
step. When the pointer goes off, the button is in, so both pictures are equal and the shown
picture stays (`catch_step`). So every change is a move of the puzzle made forwards. After a move
the first picture, which is now covered, is rewritten until it is equal to the second one. Then
the button goes in, and the pointer goes off and is ready for the next move (`home`, `round`).
Nothing gets stuck. A play of the machine without the latch that never changes the picture can be
repaired (`repair`). Where its pointer goes off while the button is out, both pictures are equal,
and the button can be pressed first and released afterwards.

The rules of the machine become plates and rods by `rules_box` of `PlatesOnRods.lean`, and
`slides_iff` of `OneLatch.lean` carries the rule of the latch over to the solid blocks. The box
for all puzzles contains the circuit with switches of `SlimBox.lean`, which imitates every circuit
with at most g gates.

What was known. Bosboom, Demaine and others, Walking through doors is hard, even without
staircases (2020, https://arxiv.org/abs/2006.01256), Theorem 2.4, show that doors which close
behind a walker simulate every finite gadget, one-way gadgets included. Their construction has one
door for every state, so its size follows the number of states. Ani, Demaine and others,
Traversability, Reconfiguration, and Reachability in the Gadget Framework (2022,
https://arxiv.org/abs/2204.00600), study how hard it is to reach a goal in systems of gadgets and
treat reversible gadgets as a class of their own. Of this paper only the abstract and extracts
were read. Here nobody walks, one latch serves for all one-way moves, the size follows a circuit,
and the number of moves is kept. Circuits that imitate all circuits of a given size are due to
Valiant (Universal Circuits, STOC 1976, https://doi.org/10.1145/800113.803649). See `SlimBox.lean`
for what was consulted. A targeted search found no earlier source for a box of this size with one
latch. That is not a proof that none exists.

What is not covered. The latch is a house rule for two plates. A spring, a pawl or a snap has to
do it in a real box, and its force is not treated. That the switch plates rest during play is also
a house rule. Nothing turns. The parts slide in whole steps, one after the other, and free sliding
with the rule of the latch is not treated. The slides between two moves are counted for the
machine and not for the solid box. The constants are not the best possible. That the table of
turns is the Rubik's Cube is not proved here, see `CircuitBox.lean`.
-/

namespace SmallLatch

open UniversalPuzzle CircuitBox
open OneLatch (Run Moves)

variable {I K P Q S V : Type} {g : Nat}

/-! ### Plays under a house rule -/

/-- A play with two counts. The first number counts how often the reading changes. The second
number counts all moves. -/
inductive Counted (step : S → S → Prop) (read : S → P) (a : S) : Nat → Nat → S → Prop
  | stay : Counted step read a 0 0 a
  | still {k m b c} : Counted step read a k m b → step b c → read c = read b →
      Counted step read a k (m + 1) c
  | turn {k m b c} : Counted step read a k m b → step b c → read c ≠ read b →
      Counted step read a (k + 1) (m + 1) c

section counted

variable {step : S → S → Prop} {read : S → P} {a b c : S} {k l m n : Nat}

theorem Counted.run (p : Counted step read a k m b) : Run step read a k b := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

theorem Counted.trans (p : Counted step read a k m b) (q : Counted step read b l n c) :
    Counted step read a (k + l) (m + n) c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

/-- A play that never changes the reading never changes a coarser reading. -/
theorem Counted.coarse (f : P → Q) (p : Counted step read a k m b) (zero : k = 0) :
    Counted step (fun s => f (read s)) a 0 m b := by
  induction p with
  | stay => exact .stay
  | still _ h e ih => exact .still (ih zero) h (congrArg f e)
  | turn _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

end counted

/-- **What it means to be a puzzle.** A device has states and single steps between them. We look at
the states that are `ready` and read a position off each of them. The device is the puzzle `Z` when
two things hold. It shows every position. And for any two ready states and every number `k` there is
a play from the first one to the second one that changes the shown position exactly `k` times if and
only if the puzzle has a solution with exactly `k` moves from the one position to the other. -/
structure Is (step : S → S → Prop) (ready : S → Prop) (read : S → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ a, ready a ∧ read a = p
  same : ∀ k a b, ready a → ready b → (Run step read a k b ↔ Z.Route (read a) k (read b))

/-- The puzzle in which every move of `Z` may also be made backwards. -/
def twoWay (Z : Puzzle P) : Puzzle P where
  move p q := Z.move p q ∨ Z.move q p
  changes p h := h.elim (Z.changes p) (Z.changes p)

section devices

variable {step free : S → S → Prop} {ready : S → Prop} {read : S → P} {Y Z : Puzzle P}

theorem route_one {p q : P} (r : Z.Route p 1 q) : Z.move p q := by
  cases r with
  | move r m =>
    cases r
    exact m

/-- A device is one puzzle at most. -/
theorem Is.one (h : Is step ready read Y) (h' : Is step ready read Z) {p q : P}
    (m : Y.move p q) : Z.move p q := by
  obtain ⟨a, ha, rfl⟩ := h.shows p
  obtain ⟨b, hb, rfl⟩ := h.shows q
  exact route_one ((h'.same 1 a b ha hb).1 ((h.same 1 a b ha hb).2 (.move .stay m)))

/-- **The device is solved like the puzzle.** From any ready state it reaches a goal with exactly
`k` changes of the position if and only if the puzzle does. So the device has a solution exactly
when the puzzle has one, the shortest solutions are equally long, and the only dead ends of the
device are the dead ends of the puzzle. -/
theorem Is.goals (h : Is step ready read Z) (goal : P → Prop) {a : S} (ha : ready a) (k : Nat) :
    (∃ b, ready b ∧ goal (read b) ∧ Run step read a k b) ↔ ∃ q, goal q ∧ Z.Route (read a) k q := by
  constructor
  · intro ⟨b, hb, g, r⟩
    exact ⟨_, g, (h.same k a b ha hb).1 r⟩
  · intro ⟨q, g, r⟩
    obtain ⟨b, hb, rfl⟩ := h.shows q
    exact ⟨b, hb, g, (h.same k a b ha hb).2 r⟩

/-- Allow the steps of a device also backwards. If each new step is a move of the puzzle or such a
move in reverse, the device becomes the puzzle in which every move can be reversed. -/
theorem Is.loosen (h : Is step ready read Z) (more : ∀ s t, step s t → free s t)
    (back : ∀ s t, free s t → free t s)
    (sound : ∀ {k a b}, ready a → Run free read a k b → (twoWay Z).Route (read a) k (read b)) :
    Is free ready read (twoWay Z) := by
  have wide : ∀ {k a b}, Run step read a k b → Run free read a k b := by
    intro k a b p
    induction p with
    | stay => exact .stay
    | still _ h e ih => exact .still ih (more _ _ h) e
    | turn _ h e ih => exact .turn ih (more _ _ h) e
  refine ⟨h.shows, fun k a b ha hb => ⟨sound ha, fun r => ?_⟩⟩
  have reach : ∀ {k q}, (twoWay Z).Route (read a) k q → ∀ b, ready b → read b = q →
      Run free read a k b := by
    intro k q r
    induction r with
    | stay =>
      intro b hb e
      exact wide ((h.same 0 a b ha hb).2 (by rw [e]; exact .stay))
    | @move k q r _ mv ih =>
      intro c hc e
      obtain ⟨b, hb, eb⟩ := h.shows q
      have p := ih b hb eb
      rcases mv with mv | mv
      · exact p.trans (wide ((h.same 1 b c hb hc).2 (by rw [eb, e]; exact .move .stay mv)))
      · exact p.trans (OneLatch.Run.back back
          (wide ((h.same 1 c b hc hb).2 (by rw [eb, e]; exact .move .stay mv))))
  exact reach r b hb rfl

/-- If a device is the two-way version of a puzzle, it is the puzzle itself exactly when every move
can be reversed. -/
theorem Is.needed (h : Is free ready read (twoWay Z)) : Is free ready read Z ↔ Z.Undoable := by
  constructor
  · intro h' p q m
    exact h.one h' (Or.inr m)
  · intro back
    have same : ∀ {k p q}, (twoWay Z).Route p k q ↔ Z.Route p k q := by
      intro k p q
      constructor <;> intro r
      · induction r with
        | stay => exact .stay
        | move _ m ih => exact .move ih (m.elim id (back _ _))
      · induction r with
        | stay => exact .stay
        | move _ m ih => exact .move ih (Or.inl m)
    exact ⟨h.shows, fun k a b ha hb => (h.same k a b ha hb).trans same⟩

end devices

/-! ### The latch -/

/-- **The latch.** The pointer may go on at any time. It may go off only while the piece `alike` is
on. So `alike` is the button that opens the latch. -/
def Catch (s t : Piece V g → Bool) : Prop :=
  s (.pointer false) = true → t (.pointer false) = false → s .alike = true

/-- No house rule at all. -/
def Any (_ _ : I → Bool) : Prop := True

section machine

variable {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
  {s t : Piece V g → Bool}

/-- When the pointer moves, `free` is off and nothing else moves. -/
theorem swing (a : Fits C out σ s) (b : Fits C out σ t) (m : OneMove s t)
    (p : t (.pointer false) ≠ s (.pointer false)) :
    s .free = false ∧ ∀ i, i ≠ .pointer false → t i = s i := by
  obtain ⟨i, _, rest⟩ := m
  have hi : i = .pointer false :=
    Classical.byContradiction fun h => p (rest _ fun e => h e.symm)
  subst hi
  refine ⟨?_, rest⟩
  cases h : s .free with
  | false => rfl
  | true =>
    have hf := rest .free (by simp)
    have twin := rest (.pointer true) (by simp)
    exact absurd ((b.locked (hf.trans h)).trans (twin.trans (a.locked h).symm)) p

/-- **With the latch every change is a move of the puzzle, made forwards.** -/
theorem catch_step (a : Fits C out σ s) (b : Fits C out σ t) (m : OneMove s t) (c : Catch s t) :
    shown t = shown s ∨ Says C out σ (shown s) (shown t) := by
  by_cases p : t (.pointer false) = s (.pointer false)
  · exact Or.inl (shown_stays a b m p)
  · obtain ⟨w, rest⟩ := swing a b m p
    have st : shown t = fun v => s (.bit (t (.pointer false)) false v) :=
      funext fun v => rest _ (by simp)
    have ss : shown s = fun v => s (.bit (s (.pointer false)) false v) := rfl
    rw [st, ss]
    cases hs : s (.pointer false) with
    | false =>
      have ht : t (.pointer false) = true := by
        cases h : t (.pointer false) with
        | true => rfl
        | false => exact absurd (h.trans hs.symm) p
      rw [ht]
      exact (a.checked w).imp Eq.symm id
    | true =>
      have ht : t (.pointer false) = false := by
        cases h : t (.pointer false) with
        | false => rfl
        | true => exact absurd (h.trans hs.symm) p
      rw [ht]
      exact Or.inl (funext (a.equal (c hs ht)))

/-! ### Repairing a play that breaks the rule of the latch -/

/-- The same state with the button pressed. -/
def press (s : Piece V g → Bool) : Piece V g → Bool
  | .alike => true
  | i => s i

theorem press_fits (a : Fits C out σ s) (e : ∀ v, s (.bit false false v) = s (.bit true false v)) :
    Fits C out σ (press s) where
  uncovered := a.uncovered
  closed := a.closed
  locked := a.locked
  equal _ := e
  never := a.never
  one := a.one
  two := a.two
  first := a.first
  second := a.second
  yes _ := Or.inl rfl

theorem press_move (off : s .alike = false) : OneMove s (press s) := by
  refine ⟨.alike, by show true ≠ s .alike; rw [off]; simp, fun j hj => ?_⟩
  cases j <;> first | rfl | exact absurd rfl hj

/-- **Plays that keep the picture can be repaired.** Where the pointer goes off with the button out,
both pictures are equal. So the button can be pressed first and released afterwards. -/
theorem repair {k m : Nat} (p : Play (Fits C out σ) shown s k m t) (zero : k = 0) :
    ∃ m', m' ≤ 3 * m ∧ Counted (Moves Catch (Fits C out σ)) shown s 0 m' t := by
  induction p with
  | stay _ => exact ⟨0, Nat.le_refl _, .stay⟩
  | @still k m t u p move fu e ih =>
    obtain ⟨m', hm, q⟩ := ih zero
    have ft := p.finish
    by_cases c : Catch t u
    · exact ⟨m' + 1, by omega, .still q ⟨ft, fu, move, c⟩ e⟩
    · have ht : t (.pointer false) = true := Classical.byContradiction fun h =>
        c fun h' => absurd h' h
      have hu : u (.pointer false) = false := by
        cases h : u (.pointer false) with
        | false => rfl
        | true => exact absurd (fun _ h' => by rw [h] at h'; exact Bool.noConfusion h') c
      have off : t .alike = false := by
        cases h : t .alike with
        | false => rfl
        | true => exact absurd (fun _ _ => h) c
      obtain ⟨_, rest⟩ := swing ft fu move (by rw [ht, hu]; simp)
      have bit : ∀ c v, u (.bit c false v) = t (.bit c false v) := fun c v => rest _ (by simp)
      have eq : ∀ v, t (.bit false false v) = t (.bit true false v) := by
        intro v
        have h := congrFun e v
        unfold shown at h
        rw [ht, hu, bit] at h
        exact h
      have f1 := press_fits ft eq
      have f2 := press_fits fu fun v => by rw [bit, bit]; exact eq v
      have offu : u .alike = false := (rest _ (by simp)).trans off
      refine ⟨m' + 3, by omega, .still (.still (.still q ⟨ft, f1, press_move off, ?_⟩ rfl)
        ⟨f1, f2, ⟨.pointer false, ?_, ?_⟩, fun _ _ => rfl⟩ e)
        ⟨f2, fu, (press_move offu).symm, ?_⟩ rfl⟩
      · intro _ h
        exact absurd (h.symm.trans ht) (by simp)
      · show u (.pointer false) ≠ t (.pointer false)
        rw [ht, hu]
        simp
      · intro j hj
        cases j <;> first | rfl | exact rest _ hj
      · intro h
        exact absurd (h.symm.trans hu) (by simp)
  | turn _ _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

/-! ### One step of the puzzle -/

/-- From every legal state hidden moves lead to the resting state with the same picture. -/
theorem rest_here [Listed V] (a : Fits C out σ s) :
    (∃ m, m ≤ 6 * size V + 9 * g + 9 ∧ Counted (Moves Catch (Fits C out σ)) shown s 0 m
      (resting (s (.pointer false)) (shown s))) ∧
    ∃ m, m ≤ 6 * size V + 9 * g + 9 ∧ Counted (Moves Catch (Fits C out σ)) shown
      (resting (s (.pointer false)) (shown s)) 0 m s := by
  obtain ⟨m, hm, p⟩ := settle (pos := id) a
  obtain ⟨m1, h1, p1⟩ := repair p rfl
  obtain ⟨m2, h2, p2⟩ := repair p.symm rfl
  exact ⟨⟨m1, by omega, p1⟩, m2, by omega, p2⟩

/-- **Home.** In the resting state the pointer can go off without any change of the picture. -/
theorem home [Listed V] (x : V → Bool) :
    ∃ m, m ≤ 12 * size V + 18 * g + 18 ∧
      Counted (Moves Catch (Fits C out σ)) shown (resting true x) 0 m (resting false x) := by
  obtain ⟨k, m, hm, zero, _, p⟩ := cross (C := C) (out := out) (σ := σ) (pos := id) (x := x)
    (Or.inl rfl)
  obtain ⟨m', h', p'⟩ := repair p.symm (zero rfl)
  exact ⟨m', by omega, p'⟩

/-- **Forwards.** The pointer goes on and shows the other picture, when the circuit allows it or
when both pictures are equal. -/
theorem forward [Listed V] {pos : (V → Bool) → P} {x y : V → Bool}
    (h : x = y ∨ Says C out σ x y) :
    ∃ k m, m ≤ 12 * size V + 18 * g + 10 ∧ (pos x = pos y → k = 0) ∧ (pos x ≠ pos y → k = 1) ∧
      Counted (Moves Catch (Fits C out σ)) (fun s => pos (shown s)) (resting false x) k m
        (resting true y) := by
  obtain ⟨n1, h1, p1⟩ := prepare (C := C) (out := out) (σ := σ) (pos := id) false (x := x) (y := y)
  obtain ⟨n2, h2, p2⟩ := prepare (C := C) (out := out) (σ := σ) (pos := id) true (x := x) (y := y)
  obtain ⟨m1, l1, q1⟩ := repair p1 rfl
  obtain ⟨m2, l2, q2⟩ := repair p2.symm rfl
  have q1 := q1.coarse pos rfl
  have q2 := q2.coarse pos rfl
  have f0 : Fits C out σ (stage C σ x y false false true) := stage_fits h fun _ => rfl
  have f1 : Fits C out σ (stage C σ x y false false false) :=
    stage_fits h fun e => Bool.noConfusion e
  have f2 : Fits C out σ (stage C σ x y true false false) :=
    stage_fits h fun e => Bool.noConfusion e
  have f3 : Fits C out σ (stage C σ x y true true false) :=
    stage_fits h fun e => Bool.noConfusion e
  have f4 : Fits C out σ (stage C σ x y true true true) := stage_fits h fun _ => rfl
  have s1 : Moves Catch (Fits C out σ) (stage C σ x y false false true)
      (stage C σ x y false false false) :=
    ⟨f0, f1, stage_free x y false false true, fun e => Bool.noConfusion e⟩
  have s2 : Moves Catch (Fits C out σ) (stage C σ x y false false false)
      (stage C σ x y true false false) :=
    ⟨f1, f2, stage_pointer x y false false false, fun e => Bool.noConfusion e⟩
  have s3 : Moves Catch (Fits C out σ) (stage C σ x y true false false)
      (stage C σ x y true true false) :=
    ⟨f2, f3, stage_twin x y true false false, fun _ e => Bool.noConfusion e⟩
  have s4 : Moves Catch (Fits C out σ) (stage C σ x y true true false)
      (stage C σ x y true true true) :=
    ⟨f3, f4, stage_free x y true true false, fun _ e => Bool.noConfusion e⟩
  have last : Counted (Moves Catch (Fits C out σ)) (fun s => pos (shown s))
      (stage C σ x y true false false) 0 (0 + 1 + 1 + m2) (resting true y) := by
    have r : Counted (Moves Catch (Fits C out σ)) (fun s => pos (shown s))
        (stage C σ x y true false false) 0 (0 + 1) (stage C σ x y true true false) :=
      .still .stay s3 rfl
    have r' : Counted (Moves Catch (Fits C out σ)) (fun s => pos (shown s))
        (stage C σ x y true false false) 0 (0 + 1 + 1) (stage C σ x y true true true) :=
      .still r s4 rfl
    exact r'.trans q2
  by_cases e : pos x = pos y
  · refine ⟨0, _, ?_, fun _ => rfl, fun ne => absurd e ne,
      ((q1.still s1 rfl).still s2 e.symm).trans last⟩
    omega
  · refine ⟨1, _, ?_, fun e' => absurd e' e, fun _ => rfl,
      ((q1.still s1 rfl).turn s2 fun h => e h.symm).trans last⟩
    omega

/-- One round of the latch. It goes on and off again, and the picture `x` has become `y`. -/
theorem round [Listed V] {pos : (V → Bool) → P} {x y : V → Bool}
    (h : x = y ∨ Says C out σ x y) :
    ∃ k m, m ≤ 24 * size V + 36 * g + 28 ∧ (pos x = pos y → k = 0) ∧ (pos x ≠ pos y → k = 1) ∧
      Counted (Moves Catch (Fits C out σ)) (fun s => pos (shown s)) (resting false x) k m
        (resting false y) := by
  obtain ⟨k, m, hm, zero, one, p⟩ := forward (pos := pos) h
  obtain ⟨m', hm', q⟩ := home (C := C) (out := out) (σ := σ) y
  exact ⟨k, m + m', by omega, zero, one, p.trans (q.coarse pos rfl)⟩

/-! ### The machine with the latch is the puzzle -/

section main

variable {pos : (V → Bool) → P} {Z : Puzzle P}

/-- What the circuit has to answer, in the form in which we use it. -/
theorem right_says (right : Right C out σ pos Z) {x y : V → Bool}
    (h : pos x = pos y ∨ Z.move (pos x) (pos y)) : x = y ∨ Says C out σ x y := by
  by_cases e : x = y
  · exact Or.inl e
  · exact Or.inr ((right x y e).2 h)

/-- Every play of the machine with its latch is a solution of the puzzle. -/
theorem catch_sound (right : Right C out σ pos Z) {k : Nat}
    (p : Run (Moves Catch (Fits C out σ)) (fun s => pos (shown s)) s k t) :
    Z.Route (pos (shown s)) k (pos (shown t)) := by
  induction p with
  | stay => exact .stay
  | @still k b c _ _ e ih =>
    have e' : pos (shown c) = pos (shown b) := e
    rw [e']
    exact ih
  | @turn k b c _ h e ih =>
    have e' : pos (shown c) ≠ pos (shown b) := e
    have ne : shown b ≠ shown c := fun h => e' (congrArg pos h.symm)
    refine .move ih ?_
    rcases catch_step h.1 h.2.1 h.2.2.1 h.2.2.2 with h | h
    · exact absurd h.symm ne
    · exact ((right _ _ ne).1 h).resolve_left fun h => e' h.symm

/-- **Every solution can be played.** From every legal state to every other, whatever the hidden
pieces do there. A solution with `k` moves needs at most `(k + 2) (24 n + 36 g + 32)` moves of
pieces. -/
theorem catch_quick [Listed V] (onto : ∀ p, ∃ x, pos x = p) (right : Right C out σ pos Z)
    (hs : Fits C out σ s) (ht : Fits C out σ t) {k : Nat}
    (r : Z.Route (pos (shown s)) k (pos (shown t))) :
    ∃ m, m ≤ (k + 2) * (24 * size V + 36 * g + 32) ∧
      Counted (Moves Catch (Fits C out σ)) (fun s => pos (shown s)) s k m t := by
  -- First the pointer goes off.
  have first : ∃ m, m ≤ 18 * size V + 27 * g + 27 ∧
      Counted (Moves Catch (Fits C out σ)) shown s 0 m (resting false (shown s)) := by
    obtain ⟨m, hm, p⟩ := (rest_here hs).1
    cases b : s (.pointer false) with
    | false =>
      rw [b] at p
      exact ⟨m, by omega, p⟩
    | true =>
      rw [b] at p
      obtain ⟨m', hm', q⟩ := home (C := C) (out := out) (σ := σ) (shown s)
      exact ⟨m + m', by omega, p.trans q⟩
  -- Then there is one round for every move.
  have follow : ∀ {k q}, Z.Route (pos (shown s)) k q → ∃ (y : V → Bool) (m : Nat), pos y = q ∧
      m ≤ k * (24 * size V + 36 * g + 32) ∧
      Counted (Moves Catch (Fits C out σ)) (fun s => pos (shown s)) (resting false (shown s)) k m
        (resting false y) := by
    intro k q r
    induction r with
    | stay => exact ⟨_, 0, rfl, Nat.zero_le _, .stay⟩
    | @move k q r _ mv ih =>
      obtain ⟨y, m, hy, hm, p⟩ := ih
      obtain ⟨z, hz⟩ := onto r
      have mv' : Z.move (pos y) (pos z) := by rw [hy, hz]; exact mv
      have ne : pos y ≠ pos z := fun e => Z.changes (pos y) (by rw [← e] at mv'; exact mv')
      obtain ⟨k', m', hm', _, one, p'⟩ := round (pos := pos) (right_says right (Or.inr mv'))
      have k1 := one ne
      subst k1
      refine ⟨z, m + m', hz, ?_, p.trans p'⟩
      rw [Nat.succ_mul]
      omega
  -- At last we arrange the hidden pieces as they are in `t`.
  obtain ⟨m1, h1, p1⟩ := first
  obtain ⟨y, m2, hy, h2, p2⟩ := follow r
  obtain ⟨k3, m3, h3, zero, _, p3⟩ := forward (pos := pos)
    (right_says right (Or.inl hy) : y = shown t ∨ Says C out σ y (shown t))
  have k0 := zero hy
  subst k0
  obtain ⟨m4, h4, p4⟩ := (rest_here ht).2
  have last : ∃ m, m ≤ 18 * size V + 27 * g + 27 ∧
      Counted (Moves Catch (Fits C out σ)) shown (resting true (shown t)) 0 m t := by
    cases b : t (.pointer false) with
    | true =>
      rw [b] at p4
      exact ⟨m4, by omega, p4⟩
    | false =>
      rw [b] at p4
      obtain ⟨m', hm', q⟩ := home (C := C) (out := out) (σ := σ) (shown t)
      exact ⟨m' + m4, by omega, q.trans p4⟩
  obtain ⟨m5, h5, p5⟩ := last
  have all := (((p1.coarse pos rfl).trans p2).trans p3).trans (p5.coarse pos rfl)
  rw [Nat.zero_add, Nat.add_zero] at all
  refine ⟨_, ?_, all⟩
  rw [Nat.add_mul]
  omega

/-- **The machine with its latch is the puzzle.** The puzzle may have one-way moves. -/
theorem catch_plays [Listed V] (onto : ∀ p, ∃ x, pos x = p) (right : Right C out σ pos Z) :
    Is (Moves Catch (Fits C out σ)) (Fits C out σ) (fun s => pos (shown s)) Z := by
  constructor
  · intro p
    obtain ⟨x, hx⟩ := onto p
    exact ⟨resting false x, resting_fits false x, hx⟩
  · intro k s t hs ht
    exact ⟨catch_sound right, fun r =>
      let ⟨_, _, p⟩ := catch_quick onto right hs ht r
      p.run⟩

/-- **Without its latch the same machine is the puzzle in which every move can be reversed.** -/
theorem free_plays [Listed V] (onto : ∀ p, ∃ x, pos x = p) (right : Right C out σ pos Z) :
    Is (Moves Any (Fits C out σ)) (Fits C out σ) (fun s => pos (shown s)) (twoWay Z) := by
  refine (catch_plays onto right).loosen (fun s t h => ⟨h.1, h.2.1, h.2.2.1, trivial⟩)
    (fun s t h => ⟨h.2.1, h.1, OneMove.symm h.2.2.1, trivial⟩) ?_
  intro k s t _ p
  induction p with
  | stay => exact .stay
  | @still k b c _ _ e ih =>
    have e' : pos (shown c) = pos (shown b) := e
    rw [e']
    exact ih
  | @turn k b c _ h e ih =>
    have e' : pos (shown c) ≠ pos (shown b) := e
    have ne : shown b ≠ shown c := fun h => e' (congrArg pos h.symm)
    refine .move ih ?_
    rcases one_step h.1 h.2.1 h.2.2.1 with h | h | h
    · exact absurd h.symm ne
    · exact Or.inl (((right _ _ ne).1 h).resolve_left fun h => e' h.symm)
    · exact Or.inr (((right _ _ ne.symm).1 h).resolve_left e')

/-- **The latch is needed exactly when some move can't be reversed.** -/
theorem catch_needed [Listed V] (onto : ∀ p, ∃ x, pos x = p) (right : Right C out σ pos Z) :
    Is (Moves Any (Fits C out σ)) (Fits C out σ) (fun s => pos (shown s)) Z ↔ Z.Undoable :=
  (free_plays onto right).needed

end main

end machine

/-! ### Switches -/

/-- The switches stay as they are, and the other pieces obey the rule `law`. -/
def Kept (law : (K → Bool) → (K → Bool) → Prop) (x y : S ⊕ K → Bool) : Prop :=
  (∀ c, y (.inl c) = x (.inl c)) ∧ law (fun i => x (.inr i)) fun i => y (.inr i)

section switches

variable {F : List (Rule (S ⊕ K))} {σ : S → Bool} {law : (K → Bool) → (K → Bool) → Prop}
  {read : (K → Bool) → P}

/-- A state with its switches at `σ` is put together from `σ` and its other pieces. -/
theorem join_set {x : S ⊕ K → Bool} (h : ∀ c, x (.inl c) = σ c) :
    x = UniversalPuzzle.join σ fun i => x (.inr i) := by
  funext i
  cases i with
  | inl c => exact h c
  | inr i => rfl

/-- Switches that stand still can be seen as pieces or as a fixed setting. -/
theorem kept_iff {x y : S ⊕ K → Bool} (hx : ∀ c, x (.inl c) = σ c) (hy : ∀ c, y (.inl c) = σ c)
    (k : Nat) :
    Run (Moves (Kept law) (Meets F)) (fun x => read fun i => x (.inr i)) x k y ↔
      Run (Moves law (Setting F σ)) read (fun i => x (.inr i)) k fun i => y (.inr i) := by
  constructor
  · intro p
    have all : (∀ c, y (.inl c) = σ c) ∧ Run (Moves law (Setting F σ)) read
        (fun i => x (.inr i)) k fun i => y (.inr i) := by
      clear hy
      have one : ∀ {b c : S ⊕ K → Bool}, (∀ i, b (.inl i) = σ i) →
          Moves (Kept law) (Meets F) b c → (∀ i, c (.inl i) = σ i) ∧
          Moves law (Setting F σ) (fun i => b (.inr i)) fun i => c (.inr i) := by
        intro b c hb ⟨mb, mc, ⟨i, hi, rest⟩, keep, ok⟩
        have hc : ∀ i, c (.inl i) = σ i := fun i => (keep i).trans (hb i)
        have eb := join_set hb
        have ec := join_set hc
        refine ⟨hc, by rw [eb] at mb; exact mb, by rw [ec] at mc; exact mc, ?_, ok⟩
        cases i with
        | inl i => exact absurd (keep i) hi
        | inr i => exact ⟨i, hi, fun j hj => rest (.inr j) fun e => hj (Sum.inr.inj e)⟩
      induction p with
      | stay => exact ⟨hx, .stay⟩
      | still _ h e ih =>
        have h' := one ih.1 h
        exact ⟨h'.1, .still ih.2 h'.2 e⟩
      | turn _ h e ih =>
        have h' := one ih.1 h
        exact ⟨h'.1, .turn ih.2 h'.2 e⟩
    exact all.2
  · intro p
    have up : ∀ {s t : K → Bool} {k : Nat}, Run (Moves law (Setting F σ)) read s k t →
        Run (Moves (Kept law) (Meets F)) (fun x => read fun i => x (.inr i))
          (UniversalPuzzle.join σ s) k (UniversalPuzzle.join σ t) := by
      intro s t k p
      have one : ∀ {b c : K → Bool}, Moves law (Setting F σ) b c →
          Moves (Kept law) (Meets F) (UniversalPuzzle.join σ b) (UniversalPuzzle.join σ c) := by
        intro b c ⟨mb, mc, ⟨i, hi, rest⟩, ok⟩
        refine ⟨mb, mc, ⟨.inr i, hi, fun j hj => ?_⟩, fun _ => rfl, ok⟩
        cases j with
        | inl j => rfl
        | inr j => exact rest j fun e => hj (by rw [e])
      induction p with
      | stay => exact .stay
      | still _ h e ih => exact .still ih (one h) e
      | turn _ h e ih => exact .turn ih (one h) e
    have q := up p
    rw [← join_set hx, ← join_set hy] at q
    exact q

end switches

/-! ### From rules to solid blocks -/

/-- Both files list the members of a type in the same way. -/
instance listed [h : UniversalPuzzle.Listed I] : PlatesOnRods.Listed I := ⟨h.all, h.complete⟩

/-- The box of a list of rules. It has one plate for every switch and for every piece, and one rod
for every rule. The box is described in `PlatesOnRods.lean`. -/
noncomputable def solid [Listed S] [Listed K] (F : List (Rule (S ⊕ K))) :
    PlatesOnRods.Box (S ⊕ K) := PlatesOnRods.box (F.map PlatesOnRods.lift)

noncomputable instance [Listed S] [Listed K] (F : List (Rule (S ⊕ K))) :
    PlatesOnRods.Listed (solid F).Part :=
  inferInstanceAs (PlatesOnRods.Listed (PlatesOnRods.box (F.map PlatesOnRods.lift)).Part)

/-- The number of loose solid blocks in the box. -/
noncomputable def parts [Listed S] [Listed K] (F : List (Rule (S ⊕ K))) : Nat :=
  PlatesOnRods.size (solid F).Part

/-- The box can be made and put together. Its hollow is closed on all sides, and the walls and all
parts are connected blocks. One level cut through the walls and the plates opens it. Then every
piece is still one block, and all pieces can be lifted out one after the other, straight up. -/
def CanBeBuilt [Listed S] [Listed K] (F : List (Rule (S ⊕ K))) : Prop :=
  (∃ lo hi : PlatesOnRods.Place, (solid F).Made lo hi) ∧
  ∀ a, (solid F).Fits a →
    (∀ p, PlatesOnRods.Whole (PlatesOnRods.piece (F.map PlatesOnRods.lift) a p)) ∧
      PlatesOnRods.Lifts (PlatesOnRods.piece (F.map PlatesOnRods.lift) a) PlatesOnRods.Piece.turn

/-- All parts of the box lie in order, and the switch plates stand as `σ` says. -/
def Ready [Listed S] [Listed K] (F : List (Rule (S ⊕ K))) (σ : S → Bool)
    (a : (solid F).Part → PlatesOnRods.Place) : Prop :=
  (solid F).Fits a ∧ ∀ c, (solid F).look a (.inl c) = σ c

/-- **The box becomes the puzzle `Z`** under the house rule `law` when its switch plates stand as
`σ` says. During play the switch plates rest. The reading `read` looks at the other plates. -/
def Becomes [Listed S] [Listed K] (F : List (Rule (S ⊕ K)))
    (law : (K → Bool) → (K → Bool) → Prop) (σ : S → Bool) (read : (K → Bool) → P)
    (Z : Puzzle P) : Prop :=
  Is (OneLatch.Box.Slides (solid F) (Kept law)) (Ready F σ)
    (fun a => read fun i => (solid F).look a (.inr i)) Z

section solids

variable [Listed S] [Listed K] {F : List (Rule (S ⊕ K))}

omit [Listed S] [Listed K] in
theorem lift_short (short : Short F) : ∀ c, c ∈ F.map PlatesOnRods.lift → c.length ≤ 3 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  rw [PlatesOnRods.lift, List.length_map]
  exact short d hd

theorem solid_same (short : Short F) : (solid F).Same (Meets F) :=
  (PlatesOnRods.rules_box (F.map PlatesOnRods.lift) (lift_short short)
    (PlatesOnRods.lift_same F)).1

theorem can_be_built (short : Short F) : CanBeBuilt F :=
  ⟨⟨_, _, (PlatesOnRods.rules_box (F.map PlatesOnRods.lift) (lift_short short)
    (PlatesOnRods.lift_same F)).2.2.1⟩,
    fun _ fits => PlatesOnRods.box_opens (lift_short short) fits⟩

theorem parts_count (short : Short F) : parts F = size S + size K + F.length := by
  have h := (PlatesOnRods.rules_box (F.map PlatesOnRods.lift) (lift_short short)
    (PlatesOnRods.lift_same F)).2.2.2
  rw [List.length_map] at h
  have e : PlatesOnRods.size (S ⊕ K) = size S + size K := size_sum
  have z : PlatesOnRods.size Empty = 0 := rfl
  rw [e, z] at h
  exact h

/-- **A machine with a house rule is a box of solid blocks with the same house rule.** -/
theorem box_becomes (short : Short F) {σ : S → Bool} {law : (K → Bool) → (K → Bool) → Prop}
    (refl : ∀ s, law s s) {read : (K → Bool) → P} {Z : Puzzle P}
    (h : Is (Moves law (Setting F σ)) (Setting F σ) read Z) : Becomes F law σ read Z := by
  have same := solid_same short
  constructor
  · intro p
    obtain ⟨s, hs, rfl⟩ := h.shows p
    obtain ⟨a, fits, shown⟩ := (same.positions (UniversalPuzzle.join σ s)).1 hs
    have look := PlatesOnRods.look_of shown
    exact ⟨a, ⟨fits, fun c => by rw [look]; rfl⟩, by rw [look]; rfl⟩
  · intro k a b ha hb
    have legal : ∀ {a}, Ready F σ a → Setting F σ fun i => (solid F).look a (.inr i) := by
      intro a ha
      have m := (PlatesOnRods.look_legal same ha.1).2
      rw [join_set ha.2] at m
      exact m
    exact ((OneLatch.slides_iff (read := fun x : S ⊕ K → Bool => read fun i => x (.inr i)) same
      (fun x => ⟨fun _ => rfl, refl _⟩) ha.1 hb.1).trans (kept_iff ha.2 hb.2 k)).trans
      (h.same k _ _ (legal ha) (legal hb))

end solids

/-! ### One circuit, one box -/

section circuits

variable [Listed V] [Listed S] {C : Gates (Input V S) g} {out : Input V S ⊕ Fin g} {σ : S → Bool}
  {pos : (V → Bool) → P} {Z : Puzzle P}

/-- **The box of a circuit.** The circuit looks at two pictures, before and after, and says whether
the puzzle has a move from the one to the other. With its latch the box of this circuit is the
puzzle. Without the latch it is the puzzle with every move made reversible. So the latch is needed
exactly when some move can't be reversed. -/
theorem circuit_latch (onto : ∀ p, ∃ x, pos x = p) (right : Right C out σ pos Z) :
    Becomes (rules C out) Catch σ (fun s => pos (shown s)) Z ∧
    Becomes (rules C out) Any σ (fun s => pos (shown s)) (twoWay Z) ∧
    (Becomes (rules C out) Any σ (fun s => pos (shown s)) Z ↔ Z.Undoable) := by
  have latch : Becomes (rules C out) Catch σ (fun s => pos (shown s)) Z := by
    refine box_becomes (rules_short C out) (fun s a b => ?_) ?_
    · exact absurd (a.symm.trans b) (by simp)
    · rw [setting_eq]
      exact catch_plays onto right
  have loose : Becomes (rules C out) Any σ (fun s => pos (shown s)) (twoWay Z) := by
    refine box_becomes (rules_short C out) (fun _ => trivial) ?_
    rw [setting_eq]
    exact free_plays onto right
  exact ⟨latch, loose, Is.needed loose⟩

theorem circuit_parts (C : Gates (Input V S) g) (out : Input V S ⊕ Fin g) :
    parts (rules C out) = size S + 14 * size V + 10 * g + 7 := by
  rw [parts_count (rules_short C out), size_piece, rules_count]
  omega

omit [Listed V] [Listed S] in
/-- A circuit with switches that answers like the circuit `C` is right for the same puzzle. -/
theorem right_of {G g' : Nat} {U : Gates (Input V S) G} {w : Input V S ⊕ Fin G}
    {C : Gates (Input V Empty) g'} {out : Input V Empty ⊕ Fin g'}
    (h : ∀ z : Input V S → Bool, (∀ s, z (.inr s) = σ s) →
      UniversalPuzzle.join z (U.value z) w =
        UniversalPuzzle.join (fun j => z (bits j)) (C.value fun j => z (bits j)) out)
    (right : Right C out (fun e => e.elim) pos Z) : Right U w σ pos Z := by
  intro x y ne
  refine Iff.trans ?_ (right x y ne)
  unfold Says
  rw [h (seen x y σ) fun _ => rfl, seen_bits]

end circuits

/-! ### Puzzles with a short description -/

/-- **A puzzle with a short description.** Its positions are shown by pictures of `n` bits, and
every position has a picture. At most `g` NAND gates look at two different pictures, before and
after, and say whether both show the same position or whether the puzzle has a move from the first
one to the second one. Moves may be one-way. -/
structure Described (n g : Nat) (Z : Puzzle P) (pos : (Fin n → Bool) → P) : Prop where
  onto : ∀ p, ∃ x, pos x = p
  test : ∃ g', g' ≤ g ∧ ∃ (C : Gates (Input (Fin n) Empty) g') (out : Input (Fin n) Empty ⊕ Fin g'),
    Right C out (fun e => e.elim) pos Z

/-- `Simple` of `CircuitBox.lean` is the same for puzzles whose moves can all be reversed. -/
theorem simple_iff {n g : Nat} {Z : Puzzle P} {pos : (Fin n → Bool) → P} :
    Simple n g Z pos ↔ Z.Undoable ∧ Described n g Z pos :=
  ⟨fun h => ⟨h.undo, h.onto, h.test⟩, fun h => ⟨h.1, h.2.onto, h.2.test⟩⟩

/-- **Each puzzle with a short description is a small box with one latch.** With `g` gates on
pictures of `n` bits the box has `14 n + 10 g + 7` loose solid blocks. -/
theorem small_latch {n g : Nat} {Z : Puzzle P} {pos : (Fin n → Bool) → P}
    (h : Described n g Z pos) :
    ∃ g', g' ≤ g ∧ ∃ (C : Gates (Input (Fin n) Empty) g') (out : Input (Fin n) Empty ⊕ Fin g'),
      parts (rules C out) = 14 * n + 10 * g' + 7 ∧ CanBeBuilt (rules C out) ∧
      Becomes (rules C out) Catch (fun e => e.elim) (fun s => pos (shown s)) Z ∧
      Becomes (rules C out) Any (fun e => e.elim) (fun s => pos (shown s)) (twoWay Z) ∧
      (Becomes (rules C out) Any (fun e => e.elim) (fun s => pos (shown s)) Z ↔ Z.Undoable) := by
  obtain ⟨g', le, C, out, right⟩ := h.test
  refine ⟨g', le, C, out, ?_, can_be_built (rules_short C out), circuit_latch h.onto right⟩
  rw [circuit_parts, size_fin]
  show 0 + _ + _ + _ = _
  omega

/-- **One box for all of them, with exact numbers.** `2 ^ (d + 1)` has to be at least
`2 n + 3 g + 1`. Let `B` be `(d + 1) 2 ^ d`. Then `156 B + 14 n + 10 g + 7` loose solid blocks are
enough, and `6 B` of them are switch plates. -/
theorem slim_latch (n g d : Nat) (room : 2 * n + 3 * g + 1 ≤ 2 ^ (d + 1)) :
    ∃ (G : Nat) (U : Gates (Input (Fin n) (SlimBox.Knobs (d + 1))) G)
      (w : Input (Fin n) (SlimBox.Knobs (d + 1)) ⊕ Fin G),
      G = 15 * ((d + 1) * 2 ^ d) + g ∧
      size (SlimBox.Knobs (d + 1)) = 6 * ((d + 1) * 2 ^ d) ∧
      parts (rules U w) = 156 * ((d + 1) * 2 ^ d) + 14 * n + 10 * g + 7 ∧
      CanBeBuilt (rules U w) ∧
      ∀ (P : Type) (Z : Puzzle P) (pos : (Fin n → Bool) → P), Described n g Z pos →
        ∃ σ : SlimBox.Knobs (d + 1) → Bool, Right U w σ pos Z ∧
          Becomes (rules U w) Catch σ (fun s => pos (shown s)) Z ∧
          Becomes (rules U w) Any σ (fun s => pos (shown s)) (twoWay Z) ∧
          (Becomes (rules U w) Any σ (fun s => pos (shown s)) Z ↔ Z.Undoable) := by
  obtain ⟨U, w, h⟩ := SlimBox.slim_universal (J := Input (Fin n) Empty) g d
    (by rw [size_bits, size_fin]; exact room)
    (bits : Input (Fin n) Empty → Input (Fin n) (SlimBox.Knobs (d + 1))) .inr
  refine ⟨_, U, w, rfl, SlimBox.size_knobs (d + 1), ?_, can_be_built (rules_short U w), ?_⟩
  · have e : size (SlimBox.Knobs (d + 1)) = 6 * ((d + 1) * 2 ^ d) := SlimBox.size_knobs (d + 1)
    rw [circuit_parts, size_fin, e]
    omega
  · intro P Z pos des
    obtain ⟨g', le, C, out, right⟩ := des.test
    obtain ⟨σ, hσ⟩ := h g' le C out
    have r := right_of hσ right
    exact ⟨σ, r, circuit_latch des.onto r⟩

/-- **One small box with one latch for every puzzle with a short description.** Write
`N = 2 n + 3 g + 1` and `M = N (log N + 1)`, where the logarithm has base two and is rounded down.
The box has at most `163 M` loose solid blocks, and at most `6 M` of them are switch plates. It can
be put together. For every puzzle that `g` gates describe on pictures of `n` bits, reversible or
not, the switch plates can be set once such that
* the box with its latch is the puzzle,
* the box without its latch is the puzzle with every move made reversible,
* so the latch is needed exactly when some move can't be reversed. -/
theorem one_small_latch (n g : Nat) :
    ∃ (S : Type) (_ : Listed S) (G : Nat) (U : Gates (Input (Fin n) S) G)
      (w : Input (Fin n) S ⊕ Fin G),
      size S ≤ 6 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      parts (rules U w) ≤ 163 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      CanBeBuilt (rules U w) ∧
      ∀ (P : Type) (Z : Puzzle P) (pos : (Fin n → Bool) → P), Described n g Z pos →
        ∃ σ : S → Bool,
          Becomes (rules U w) Catch σ (fun s => pos (shown s)) Z ∧
          Becomes (rules U w) Any σ (fun s => pos (shown s)) (twoWay Z) ∧
          (Becomes (rules U w) Any σ (fun s => pos (shown s)) Z ↔ Z.Undoable) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n + 3 * g + 1 := ⟨_, rfl⟩
  rw [← hN]
  have room : 2 * n + 3 * g + 1 ≤ 2 ^ (N.log2 + 1) := by
    rw [← hN]
    exact Nat.le_of_lt Nat.lt_log2_self
  have B : (N.log2 + 1) * 2 ^ N.log2 ≤ N * (N.log2 + 1) := by
    rw [Nat.mul_comm N]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have M : N ≤ N * (N.log2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨G, U, w, _, hS, hp, built, play⟩ := slim_latch n g N.log2 room
  refine ⟨_, inferInstance, G, U, w, by rw [hS]; omega, by rw [hp]; omega, built, ?_⟩
  intro P Z pos des
  obtain ⟨σ, _, h⟩ := play P Z pos des
  exact ⟨σ, h⟩

/-- **The same as a machine, with a bound on the work.** The machine has at most `6 M` switches,
`49 M` pieces and `110 M` rules that name at most three pieces each. From every legal state to every
other a solution with `k` moves can be played with at most `572 (k + 2) M` moves of pieces. -/
theorem one_latch_machine (n g : Nat) :
    ∃ (S : Type) (_ : Listed S) (G : Nat) (F : List (Rule (S ⊕ Piece (Fin n) G))),
      Short F ∧
      size S ≤ 6 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      size (Piece (Fin n) G) ≤ 49 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      F.length ≤ 110 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1)) ∧
      ∀ (P : Type) (Z : Puzzle P) (pos : (Fin n → Bool) → P), Described n g Z pos →
        ∃ σ : S → Bool,
          Is (Moves Catch (Setting F σ)) (Setting F σ) (fun s => pos (shown s)) Z ∧
          Is (Moves Any (Setting F σ)) (Setting F σ) (fun s => pos (shown s)) (twoWay Z) ∧
          ∀ s t, Setting F σ s → Setting F σ t → ∀ k,
            Z.Route (pos (shown s)) k (pos (shown t)) →
            ∃ m, m ≤ (k + 2) *
                (572 * ((2 * n + 3 * g + 1) * ((2 * n + 3 * g + 1).log2 + 1))) ∧
              Counted (Moves Catch (Setting F σ)) (fun s => pos (shown s)) s k m t := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n + 3 * g + 1 := ⟨_, rfl⟩
  rw [← hN]
  have room : 2 * n + 3 * g + 1 ≤ 2 ^ (N.log2 + 1) := by
    rw [← hN]
    exact Nat.le_of_lt Nat.lt_log2_self
  have B : (N.log2 + 1) * 2 ^ N.log2 ≤ N * (N.log2 + 1) := by
    rw [Nat.mul_comm N]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have M : N ≤ N * (N.log2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨G, U, w, hG, hS, _, _, play⟩ := slim_latch n g N.log2 room
  refine ⟨_, inferInstance, G, rules U w, rules_short U w, by rw [hS]; omega,
    by rw [size_piece, size_fin]; omega, by rw [rules_count, size_fin]; omega, ?_⟩
  intro P Z pos des
  obtain ⟨σ, right, _⟩ := play P Z pos des
  refine ⟨σ, ?_⟩
  rw [setting_eq]
  refine ⟨catch_plays des.onto right, free_plays des.onto right, fun s t hs ht k r => ?_⟩
  obtain ⟨m, hm, p⟩ := catch_quick des.onto right hs ht r
  refine ⟨m, Nat.le_trans hm (Nat.mul_le_mul_left _ ?_), p⟩
  rw [size_fin]
  omega

/-! ### Which puzzles have a short description -/

open Classical in
/-- **No finite puzzle is left out.** Every puzzle with `N` positions, also one with one-way moves,
is described by `4 N ^ 2 + 8 N + 3` gates on pictures of `N` bits. The proof is the one of
`undoable_simple` in `CircuitBox.lean`. -/
theorem every_described [Listed P] (start : P) (Z : Puzzle P) :
    ∃ pos : (Fin (size P) → Bool) → P,
      Described (size P) (4 * (size P * size P) + 8 * size P + 3) Z pos := by
  obtain ⟨i, _⟩ := List.get_of_mem (Listed.complete start)
  obtain ⟨D, _, yes, no⟩ :=
    constants (.none : Gates (Input (Fin (size P)) Empty) 0) (.inl (false, i))
  have entries : ∀ p q : Fin (size P), D.Has fun _ =>
      decide (Listed.all.get p = Listed.all.get q ∨
        Z.move (Listed.all.get p) (Listed.all.get q)) := by
    intro p q
    cases decide (Listed.all.get p = Listed.all.get q ∨
      Z.move (Listed.all.get p) (Listed.all.get q))
    · exact no
    · exact yes
  obtain ⟨g, E, hg, _, out, ho⟩ := table i Listed.all Listed.all D entries
  refine ⟨fun x => Listed.all.get (lead i x Listed.all), fun p => ?_, g, ?_, E, out, ?_⟩
  · obtain ⟨j, hj⟩ := List.get_of_mem (Listed.complete p)
    obtain ⟨x, hx⟩ := lead_onto i Listed.all j (Listed.complete j)
    exact ⟨x, (congrArg Listed.all.get hx).trans hj⟩
  · have e : g = 0 + 3 + 4 * size (Fin (size P)) +
        size (Fin (size P)) * (4 * size (Fin (size P)) + 4) := hg
    rw [e, size_fin, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (size P) 4, Nat.mul_assoc]
    omega
  · intro x y _
    unfold Says
    rw [ho]
    exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- A circuit for a sticker puzzle with `m` turns on pictures of `n` bits has `m (7 n + 3) + 3`
gates. Every turn in the list `T` carries the stickers around, and it may be one-way. The proof is
the one of `stickers_simple` in `CircuitBox.lean`. -/
theorem stickers_circuit [Listed V] (v : V) (T : List (V → V)) :
    ∃ (C : Gates (Input V Empty) (T.length * (7 * size V + 3) + 3))
      (out : Input V Empty ⊕ Fin (T.length * (7 * size V + 3) + 3)),
      Right C out (fun e => e.elim) id (stickers T) := by
  obtain ⟨C, _, yes, no⟩ := constants (.none : Gates (Input V Empty) 0) (.inl (false, v))
  obtain ⟨g, D, hg, _, out, ho⟩ := any_gates (c := 7 * size V) C no
    (f := fun t z => Listed.all.all fun v => z (.inl (true, v)) == z (.inl (false, t v)))
    (fun t G D k => by
      obtain ⟨G', E, e, k', h⟩ := all_gates (c := 5) D (k _ yes)
        (f := fun v z => z (.inl (true, v)) == z (.inl (false, t v)))
        (fun v G' D' _ => same D' (has_input D' _) (has_input D' _)) Listed.all
      have len : (Listed.all : List V).length = size V := rfl
      have e' : G' = G + 7 * size V := by rw [e, len]; omega
      subst e'
      exact ⟨E, k', h⟩) T
  have e : g = T.length * (7 * size V + 3) + 3 := by omega
  subst e
  refine ⟨D, out, fun x y ne => ?_⟩
  unfold Says
  rw [ho]
  show (T.any fun t => Listed.all.all fun v => y v == x (t v)) = true ↔
    x = y ∨ (x ≠ y ∧ ∃ t, t ∈ T ∧ ∀ v, y v = x (t v))
  rw [List.any_eq_true]
  constructor
  · intro ⟨t, ht, h⟩
    exact Or.inr ⟨ne, t, ht, fun v => eq_of_beq (List.all_eq_true.1 h v (Listed.complete v))⟩
  · intro h
    rcases h with h | ⟨_, t, ht, h⟩
    · exact absurd h ne
    · exact ⟨t, ht, List.all_eq_true.2 fun v _ => (beq_iff_eq _ _).2 (h v)⟩

/-- **Sticker puzzles have a short description**, also with one-way turns. -/
theorem stickers_described {n : Nat} (v : Fin n) (T : List (Fin n → Fin n)) :
    Described n (T.length * (7 * n + 3) + 3) (stickers T) id := by
  obtain ⟨C, out, right⟩ := stickers_circuit v T
  exact ⟨fun p => ⟨p, rfl⟩, _, by rw [size_fin]; exact Nat.le_refl _, C, out, right⟩

/-- **Every finite puzzle is a box with one latch.** With `N` positions and any moves between them,
`40 N ^ 2 + 94 N + 37` loose solid blocks are enough. For few positions the box of `OneLatch.lean`
is smaller. -/
theorem every_puzzle [Listed P] (start : P) (Z : Puzzle P) :
    ∃ (g : Nat) (C : Gates (Input (Fin (size P)) Empty) g)
      (out : Input (Fin (size P)) Empty ⊕ Fin g) (pos : (Fin (size P) → Bool) → P),
      parts (rules C out) ≤ 40 * (size P * size P) + 94 * size P + 37 ∧
      CanBeBuilt (rules C out) ∧
      Becomes (rules C out) Catch (fun e => e.elim) (fun s => pos (shown s)) Z := by
  obtain ⟨pos, h⟩ := every_described start Z
  obtain ⟨g, le, C, out, e, built, latch, _⟩ := small_latch h
  exact ⟨g, C, out, pos, by rw [e]; omega, built, latch⟩

/-! ### Sticker puzzles with one-way turns -/

/-- **One box with one latch for all sticker puzzles of a given size.** There are `p` places,
`2 ^ c` colors and at most `m` turns. Every turn may be one-way. The box has `m p ^ 2` switch
plates. The switch `(i, v, u)` says that the turn `i` carries the sticker from the place `u` to the place `v`.
The circuit is the one of `sticker_box` in `CircuitBox.lean`. -/
theorem sticker_latch (p c m : Nat) (hp : 0 < p) (hc : 0 < c) :
    ∃ (D : Gates (Input (Fin p × Fin c) (Fin m × (Fin p × Fin p))) (turnGates p c m))
      (out : Input (Fin p × Fin c) (Fin m × (Fin p × Fin p)) ⊕ Fin (turnGates p c m)),
      size (Fin m × (Fin p × Fin p)) = m * (p * p) ∧
      parts (rules D out) = m * (p * p) + 14 * (p * c) + 10 * turnGates p c m + 7 ∧
      CanBeBuilt (rules D out) ∧
      ∀ T : List (Fin p → Fin p), T.length ≤ m →
        ∃ σ : Fin m × (Fin p × Fin p) → Bool,
          Becomes (rules D out) Catch σ shown (stickers (T.map turn)) ∧
          Becomes (rules D out) Any σ shown (twoWay (stickers (T.map turn))) ∧
          (Becomes (rules D out) Any σ shown (stickers (T.map turn)) ↔
            (stickers (T.map (turn (c := c)))).Undoable) := by
  have bitsize : size (Fin p × Fin c) = p * c := by rw [size_prod, size_fin, size_fin]
  have places : (Listed.all : List (Fin p)).length = p := size_fin
  have turns : (Listed.all : List (Fin m)).length = m := size_fin
  have switches : size (Fin m × (Fin p × Fin p)) = m * (p * p) := by
    rw [size_prod, size_prod, size_fin, size_fin]
  obtain ⟨C, _, yes, no⟩ :=
    constants (.none : Gates (Input (Fin p × Fin c) (Fin m × (Fin p × Fin p))) 0)
      (.inl (false, (⟨0, hp⟩, ⟨0, hc⟩)))
  obtain ⟨g, D, hg, _, out, ho⟩ := any_gates (c := p * c * (3 * p + 7)) C no
    (f := fun i z => Listed.all.all fun v => z (.inl (true, v)) ==
      pick false (fun u => z (.inr (i, (v.1, u)))) (fun u => z (.inl (false, (u, v.2)))) Listed.all)
    (fun i G D k => by
      obtain ⟨G', E, e, k', h⟩ := all_gates (c := 3 * p + 5) D (k _ yes)
        (f := fun v z => z (.inl (true, v)) == pick false (fun u => z (.inr (i, (v.1, u))))
          (fun u => z (.inl (false, (u, v.2)))) Listed.all)
        (fun v G' D' k' => by
          obtain ⟨G1, E1, e1, k1, n1⟩ := pick_gates (b := fun _ => false)
            (t := fun u z => z (.inr (i, (v.1, u)))) (v := fun u z => z (.inl (false, (u, v.2))))
            Listed.all D' (k' _ (k _ no)) (fun _ => has_input _ _) fun _ => has_input _ _
          rw [places] at e1
          subst e1
          obtain ⟨E2, k2, n2⟩ := same E1 (has_input E1 (.inl (true, v))) n1
          exact ⟨E2, fun e he => k2 _ (k1 _ he), n2⟩) Listed.all
      have len : (Listed.all : List (Fin p × Fin c)).length = p * c := bitsize
      rw [len] at e
      subst e
      exact ⟨E, k', h⟩) Listed.all
  have e : g = turnGates p c m := by
    rw [hg, turns]
    unfold turnGates
    omega
  subst e
  refine ⟨D, out, switches, ?_, can_be_built (rules_short D out), fun T short => ?_⟩
  · rw [circuit_parts, bitsize, switches]
  · -- The turns beyond the end of the list do nothing.
    let move : Fin m → Fin p → Fin p := fun i v =>
      if h : i.val < T.length then T.get ⟨i.val, h⟩ v else v
    refine ⟨fun s => decide (s.2.2 = move s.1 s.2.1), ?_⟩
    refine circuit_latch (pos := id) (fun q => ⟨q, rfl⟩) fun x y ne => ?_
    unfold Says
    rw [ho]
    show ((Listed.all : List (Fin m)).any fun i => Listed.all.all fun v => y v ==
      pick false (fun u => decide (u = move i v.1)) (fun u => x (u, v.2)) Listed.all) = true ↔
      x = y ∨ (x ≠ y ∧ ∃ t, t ∈ T.map turn ∧ ∀ v, y v = x (t v))
    have read : ∀ i (v : Fin p × Fin c),
        pick false (fun u => decide (u = move i v.1)) (fun u => x (u, v.2)) Listed.all =
          x (move i v.1, v.2) := fun i v =>
      pick_one (fun u => ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩) _
        (Listed.complete _)
    simp only [read]
    rw [List.any_eq_true]
    constructor
    · intro ⟨i, _, h⟩
      have h' : ∀ v, y v = x (move i v.1, v.2) := fun v =>
        eq_of_beq (List.all_eq_true.1 h v (Listed.complete v))
      by_cases hi : i.val < T.length
      · refine Or.inr ⟨ne, turn (T.get ⟨i.val, hi⟩),
          List.mem_map.2 ⟨_, List.get_mem _ _ _, rfl⟩, fun v => ?_⟩
        have e : move i v.1 = T.get ⟨i.val, hi⟩ v.1 := dif_pos hi
        rw [h' v, e]
        rfl
      · refine absurd (funext fun v => ?_) ne
        have e : move i v.1 = v.1 := dif_neg hi
        rw [h' v, e]
    · intro h
      rcases h with h | ⟨_, t, ht, h⟩
      · exact absurd h ne
      · obtain ⟨t', ht', e⟩ := List.mem_map.1 ht
        obtain ⟨j, hj⟩ := List.get_of_mem ht'
        refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt short⟩, Listed.complete _,
          List.all_eq_true.2 fun v _ => (beq_iff_eq _ _).2 ?_⟩
        have e' : move ⟨j.val, Nat.lt_of_lt_of_le j.isLt short⟩ v.1 = T.get j v.1 := dif_pos j.isLt
        rw [h v, ← e, e', hj]
        rfl

/-- The cube on which every face turns clockwise only. -/
def clockwise : List (Fin 48 → Fin 48) := faces.map quarter

set_option maxRecDepth 100000 in
/-- No clockwise quarter turn takes back the first one on the sticker number 1. -/
theorem clockwise_only : ∀ l, l ∈ faces → quarter l 2 ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
theorem first_turn : ∃ l, l ∈ faces ∧ quarter l 0 = 2 := by
  exact ⟨_, List.mem_cons_self _ _, by decide⟩

/-- On this cube some move can't be reversed by one move. -/
theorem clockwise_one_way : ¬ (stickers (clockwise.map (turn (c := 3)))).Undoable := by
  intro undo
  obtain ⟨l, hl, e⟩ := first_turn
  -- Light only the place 2 in the first color bit. The turn carries the light to the place 0.
  have step : (stickers (clockwise.map (turn (c := 3)))).move
      (fun v => decide (v = ((2 : Fin 48), (0 : Fin 3))))
      fun v => decide (turn (quarter l) v = ((2 : Fin 48), (0 : Fin 3))) := by
    refine ⟨fun same => ?_, turn (quarter l),
      List.mem_map.2 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩, fun _ => rfl⟩
    have h := congrFun same ((0 : Fin 48), (0 : Fin 3))
    have h1 : decide (((0 : Fin 48), (0 : Fin 3)) = ((2 : Fin 48), (0 : Fin 3))) = false := by
      decide
    have h2 : decide (turn (quarter l) ((0 : Fin 48), (0 : Fin 3)) =
        ((2 : Fin 48), (0 : Fin 3))) = true := decide_eq_true (by unfold turn; rw [e])
    exact Bool.noConfusion (h1.symm.trans (h.trans h2))
  obtain ⟨_, t, ht, h⟩ := undo _ _ step
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 ht'
  have h := h ((2 : Fin 48), (0 : Fin 3))
  have on : turn (quarter l) (turn (quarter l') ((2 : Fin 48), (0 : Fin 3))) =
      ((2 : Fin 48), (0 : Fin 3)) := of_decide_eq_true (h.symm.trans (decide_eq_true rfl))
  have on' : quarter l (quarter l' 2) = 2 := congrArg Prod.fst on
  have back := (quarter_back l hl (quarter l' 2)).2
  have back' := (quarter_back l hl 0).2
  rw [on'] at back
  rw [e] at back'
  exact clockwise_only l' hl' (back.symm.trans back')

/-- The two-way version of the clockwise cube is the Rubik's Cube with its twelve quarter turns. -/
theorem clockwise_two_way :
    twoWay (stickers (clockwise.map (turn (c := 3)))) = stickers (rubik.map turn) := by
  have same : ∀ x y, (twoWay (stickers (clockwise.map (turn (c := 3))))).move x y ↔
      (stickers (rubik.map turn)).move x y := by
    intro x y
    constructor
    · rintro (⟨ne, t, ht, h⟩ | ⟨ne, t, ht, h⟩)
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        exact ⟨ne, _, List.mem_map.2 ⟨t', List.mem_append.2 (Or.inl ht'), rfl⟩, h⟩
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht'
        refine ⟨ne.symm, turn (quarter (opposite l)), List.mem_map.2 ⟨_, List.mem_append.2 (Or.inr
          (List.mem_map.2 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩)), rfl⟩, fun v => ?_⟩
        rw [h]
        exact congrArg y (Prod.ext ((quarter_back l hl v.1).1).symm rfl)
    · rintro ⟨ne, t, ht, h⟩
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      rcases List.mem_append.1 ht' with ht' | ht'
      · exact Or.inl ⟨ne, _, List.mem_map.2 ⟨t', ht', rfl⟩, h⟩
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 ht'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
        refine Or.inr ⟨ne.symm, turn (quarter l),
          List.mem_map.2 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩, fun v => ?_⟩
        rw [h]
        exact congrArg x (Prod.ext ((quarter_back l hl v.1).2).symm rfl)
  have ext : ∀ {Y Z : Puzzle (Fin 48 × Fin 3 → Bool)}, Y.move = Z.move → Y = Z := by
    intro Y Z h
    cases Y
    cases Z
    cases h
    rfl
  exact ext (funext fun x => funext fun y => propext (same x y))

/-- **Two cubes in one box.** There is a box with 62713 loose solid blocks. With one latch it is the
cube on which every face turns clockwise only. Without the latch it is the Rubik's Cube. -/
theorem clockwise_latch :
    ∃ (g : Nat) (C : Gates (Input (Fin 48 × Fin 3) Empty) g)
      (out : Input (Fin 48 × Fin 3) Empty ⊕ Fin g),
      parts (rules C out) = 62713 ∧ CanBeBuilt (rules C out) ∧
      Becomes (rules C out) Catch (fun e => e.elim) shown (stickers (clockwise.map turn)) ∧
      Becomes (rules C out) Any (fun e => e.elim) shown (stickers (rubik.map turn)) ∧
      ¬ Becomes (rules C out) Any (fun e => e.elim) shown (stickers (clockwise.map turn)) := by
  obtain ⟨C, out, right⟩ := stickers_circuit ((0 : Fin 48), (0 : Fin 3)) (clockwise.map turn)
  have h := circuit_latch (fun q => ⟨q, rfl⟩) right
  rw [clockwise_two_way] at h
  refine ⟨_, C, out, ?_, can_be_built (rules_short C out), h.1, h.2.1,
    fun b => clockwise_one_way (h.2.2.1 b)⟩
  rw [circuit_parts, size_prod, size_fin, size_fin]
  rfl

/-- **A box with one latch of the size of the Rubik's Cube.** It has 2639341 loose solid blocks, and
27648 of them are switch plates. It plays every sticker puzzle with 48 places, eight colors and at
most twelve turns. Every turn may be one-way. So for every list of the twelve quarter turns of the
cube there is a setting for the cube with exactly these turns. One setting is the Rubik's Cube.
Another one is the cube on which every face turns clockwise only, and there the latch is needed. -/
theorem cube_latch :
    ∃ (D : Gates (Input (Fin 48 × Fin 3) (Fin 12 × (Fin 48 × Fin 48))) (turnGates 48 3 12))
      (out : Input (Fin 48 × Fin 3) (Fin 12 × (Fin 48 × Fin 48)) ⊕ Fin (turnGates 48 3 12)),
      size (Fin 12 × (Fin 48 × Fin 48)) = 27648 ∧ parts (rules D out) = 2639341 ∧
      CanBeBuilt (rules D out) ∧
      (∀ T : List (Fin 48 → Fin 48), T.length ≤ 12 →
        ∃ σ, Becomes (rules D out) Catch σ shown (stickers (T.map turn)) ∧
          Becomes (rules D out) Any σ shown (twoWay (stickers (T.map turn)))) ∧
      (∃ σ, Becomes (rules D out) Catch σ shown (stickers (rubik.map turn))) ∧
      ∃ σ, Becomes (rules D out) Catch σ shown (stickers (clockwise.map turn)) ∧
        ¬ Becomes (rules D out) Any σ shown (stickers (clockwise.map turn)) := by
  obtain ⟨D, out, hS, hp, built, play⟩ := sticker_latch 48 3 12 (by decide) (by decide)
  refine ⟨D, out, hS, hp, built, fun T h => ?_, ?_, ?_⟩
  · obtain ⟨σ, a, b, _⟩ := play T h
    exact ⟨σ, a, b⟩
  · obtain ⟨σ, a, _⟩ := play rubik (by decide)
    exact ⟨σ, a⟩
  · obtain ⟨σ, a, _, c⟩ := play clockwise (by decide)
    exact ⟨σ, a, fun h => clockwise_one_way (c.1 h)⟩

/-! ### Why some rule has to work one way only -/

/-- **A device whose steps can all be made backwards plays only puzzles whose moves can all be
reversed.** It may be anything at all, with any reading. Solid blocks that slide are such a device
as long as the house rules treat both directions alike. So a one-way move needs a latch or another
part that works one way only. -/
theorem fair_undoable {step : S → S → Prop} {ready : S → Prop} {read : S → P} {Z : Puzzle P}
    (fair : ∀ a b, step a b → step b a) (h : Is step ready read Z) : Z.Undoable := by
  intro p q m
  obtain ⟨a, ha, rfl⟩ := h.shows p
  obtain ⟨b, hb, rfl⟩ := h.shows q
  exact route_one ((h.same 1 b a hb ha).1
    (OneLatch.Run.back fair ((h.same 1 a b ha hb).2 (.move .stay m))))

/-! ### How many switches every such device needs -/

open Classical in
/-- **Few switches are not enough, with latches or without.** Take any device with switches and a
fixed reading that shows pictures of `2 m` bits. Its parts and its house rules may be anything.
Suppose that for every sticker puzzle with one turn that swaps places in pairs there is a setting
with which the device is this puzzle. Then it has at least as many settings as there are
permutations of `m` things. The proof is the one of `switches_needed` in `SlimBox.lean`. -/
theorem switches_needed (m : Nat) [Listed S] {D : Type} (step : (S → Bool) → D → D → Prop)
    (ready : (S → Bool) → D → Prop) (read : D → Fin (2 * m) → Bool)
    (all : ∀ t : Fin (2 * m) → Fin (2 * m), (∀ v, t (t v) = v) →
      ∃ σ, Is (step σ) (ready σ) read (stickers [t])) :
    SlimBox.factorial m ≤ 2 ^ size S := by
  let setting : Nat → S → Bool := fun i =>
    if h : i < SlimBox.factorial m then Classical.choose (all _ (SlimBox.swap_swap ⟨i, h⟩))
    else fun _ => false
  have good : ∀ i (h : i < SlimBox.factorial m),
      Is (step (setting i)) (ready (setting i)) read (stickers [SlimBox.swap m ⟨i, h⟩]) := by
    intro i h
    have e : setting i = Classical.choose (all _ (SlimBox.swap_swap ⟨i, h⟩)) := dif_pos h
    rw [e]
    exact Classical.choose_spec (all _ (SlimBox.swap_swap ⟨i, h⟩))
  refine SlimBox.settings _ setting fun i j hi hj e => ?_
  have a := good i hi
  have b := good j hj
  rw [e] at a
  refine SlimBox.perm_inj m i j hi hj fun x hx => ?_
  let v : Fin (2 * m) := ⟨x, by omega⟩
  have step : (stickers [SlimBox.swap m ⟨i, hi⟩]).move
      (fun u => decide (u = SlimBox.swap m ⟨i, hi⟩ v))
      fun u => decide (SlimBox.swap m ⟨i, hi⟩ u = SlimBox.swap m ⟨i, hi⟩ v) := by
    refine ⟨fun same => ?_, SlimBox.swap m ⟨i, hi⟩, List.mem_cons_self _ _, fun _ => rfl⟩
    have h := congrFun same v
    have yes : decide (SlimBox.swap m ⟨i, hi⟩ v = SlimBox.swap m ⟨i, hi⟩ v) = true :=
      decide_eq_true rfl
    have eq : v = SlimBox.swap m ⟨i, hi⟩ v := of_decide_eq_true (h.trans yes)
    have val := congrArg Fin.val eq
    rw [SlimBox.swap_low ⟨i, hi⟩ (x := v) hx] at val
    have : v.val = x := rfl
    omega
  obtain ⟨_, t, ht, h⟩ := a.one b step
  have tj : t = SlimBox.swap m ⟨j, hj⟩ := by
    rcases List.mem_cons.1 ht with h | h
    · exact h
    · exact absurd h (List.not_mem_nil _)
  subst tj
  have yes : decide (SlimBox.swap m ⟨i, hi⟩ v = SlimBox.swap m ⟨i, hi⟩ v) = true :=
    decide_eq_true rfl
  have eq : SlimBox.swap m ⟨j, hj⟩ v = SlimBox.swap m ⟨i, hi⟩ v :=
    of_decide_eq_true ((h v).symm.trans yes)
  have val := congrArg Fin.val eq
  rw [SlimBox.swap_low ⟨i, hi⟩ (x := v) hx, SlimBox.swap_low ⟨j, hj⟩ (x := v) hx] at val
  have val' : m + SlimBox.perm m j x = m + SlimBox.perm m i x := val
  omega

/-- **The number of switches has the right order.** Let `m = 2 ^ (e + 1)`. Consider all puzzles,
reversible or not, that `14 m + 6` gates describe on pictures of `2 m` bits. There is a box for them
with one latch and `384 (e + 7) 2 ^ e` switch plates. Every device for them with a fixed reading,
whatever its parts and its house rules are, has at least `e 2 ^ e` switches. -/
theorem order_of_switches (e : Nat) :
    (∃ (S : Type) (_ : Listed S) (G : Nat) (U : Gates (Input (Fin (2 * 2 ^ (e + 1))) S) G)
      (w : Input (Fin (2 * 2 ^ (e + 1))) S ⊕ Fin G),
      size S = 384 * ((e + 7) * 2 ^ e) ∧
      ∀ (P : Type) (Z : Puzzle P) (pos : (Fin (2 * 2 ^ (e + 1)) → Bool) → P),
        Described (2 * 2 ^ (e + 1)) (14 * 2 ^ (e + 1) + 6) Z pos →
        ∃ σ, Becomes (rules U w) Catch σ (fun s => pos (shown s)) Z) ∧
    ∀ (S D : Type) (_ : Listed S) (step : (S → Bool) → D → D → Prop)
      (ready : (S → Bool) → D → Prop) (read : D → Fin (2 * 2 ^ (e + 1)) → Bool),
      (∀ (P : Type) (Z : Puzzle P) (pos : (Fin (2 * 2 ^ (e + 1)) → Bool) → P),
        Described (2 * 2 ^ (e + 1)) (14 * 2 ^ (e + 1) + 6) Z pos →
        ∃ σ, Is (step σ) (ready σ) (fun a => pos (read a)) Z) → e * 2 ^ e ≤ size S := by
  have two : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; omega
  have pos : 0 < 2 ^ e := Nat.pos_pow_of_pos e (by decide)
  constructor
  · have big : 2 ^ (e + 6) = 64 * 2 ^ e := by rw [Nat.pow_add, Nat.mul_comm]
    have big' : 2 ^ (e + 6 + 1) = 128 * 2 ^ e := by rw [Nat.pow_succ, big]; omega
    obtain ⟨G, U, w, _, hS, _, _, play⟩ := slim_latch (2 * 2 ^ (e + 1))
      (14 * 2 ^ (e + 1) + 6) (e + 6) (by rw [big', two]; omega)
    refine ⟨_, inferInstance, G, U, w, ?_, fun P Z pos des => ?_⟩
    · rw [hS, big, Nat.mul_left_comm (e + 6 + 1)]
      show 6 * (64 * ((e + 7) * 2 ^ e)) = _
      omega
    · obtain ⟨σ, _, h, _⟩ := play P Z pos des
      exact ⟨σ, h⟩
  · intro S D _ step ready read box
    have need : SlimBox.factorial (2 ^ (e + 1)) ≤ 2 ^ size S := by
      refine switches_needed (2 ^ (e + 1)) step ready read fun t _ => ?_
      refine box _ (stickers [t]) id ?_
      have h := stickers_described (n := 2 * 2 ^ (e + 1)) ⟨0, by rw [two]; omega⟩ [t]
      have count : [t].length * (7 * (2 * 2 ^ (e + 1)) + 3) + 3 = 14 * 2 ^ (e + 1) + 6 := by
        rw [List.length_singleton]
        omega
      rw [count] at h
      exact h
    have many := SlimBox.factorial_big (2 ^ e) (2 ^ e)
    rw [← Nat.pow_mul, ← two] at many
    exact (Nat.pow_le_pow_iff_right (by decide)).1 (Nat.le_trans many need)

end SmallLatch

#print axioms SmallLatch.one_small_latch
#print axioms SmallLatch.slim_latch
#print axioms SmallLatch.small_latch
#print axioms SmallLatch.circuit_latch
#print axioms SmallLatch.catch_plays
#print axioms SmallLatch.free_plays
#print axioms SmallLatch.catch_needed
#print axioms SmallLatch.catch_quick
#print axioms SmallLatch.one_latch_machine
#print axioms SmallLatch.box_becomes
#print axioms SmallLatch.every_puzzle
#print axioms SmallLatch.every_described
#print axioms SmallLatch.stickers_described
#print axioms SmallLatch.sticker_latch
#print axioms SmallLatch.cube_latch
#print axioms SmallLatch.clockwise_latch
#print axioms SmallLatch.clockwise_two_way
#print axioms SmallLatch.order_of_switches
#print axioms SmallLatch.switches_needed
#print axioms SmallLatch.fair_undoable
#print axioms SmallLatch.Is.goals
