-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
What one lever adds to sliding blocks.

Prepend `Motion.lean`.

A box holds loose solid blocks that slide by whole cubes. Some of them are plates with two places.
The player reads the position of the puzzle directly on the plates. There is no code between what
is seen and what is meant. One push may move many parts at once. This file says exactly which
puzzles such a box can be, with or without one lever and with or without one latch.

A lever is a bar that turns about a pin. Its ends hold two parts. One end goes down while the other
one goes up. A latch is a part that goes up at any time and goes down only while a button is up.

What is proved:

* `only_allowed`. This is what no box can do. The solids may have any shape and number. Without a
  latch every move can be reversed. Without a lever all plates that change in one move go the same
  way, and all one-way moves go the way of the latch.
* `which_puzzles`. The other direction holds too. So for finite puzzles the four lists are exact.
  Sliding blocks alone are the puzzles with reversible moves in which every move pushes all its
  plates the same way, for one choice of how each plate is mounted. With a lever the last condition
  falls away (`one_lever`). With a latch and no lever the moves may be one-way, but all one-way
  moves go the same way. With one lever and one latch the box can be every finite puzzle
  (`every_puzzle`).
* `builds`. The box for these puzzles is made of cubes. Its walls and every part are connected
  blocks. It has one part for each plate, one for each position, three for each move and seven more
  (`parts_count`). A move that can be reversed counts twice, once for each direction.
* `one_of_three`. Of three plates exactly one is up, and one push puts any other one in its place.
  No box of sliding blocks is this puzzle, also not with a latch. One lever is enough.
* `Plan.meet_iff`, `Plan.shape_whole` and `Plan.wall_whole`. This is a tool for other boxes. Write
  down any finite list of forbidden displacements between parts that slide in one plane. Connected
  blocks between a floor and a lid collide exactly when the list says so.

Why blocks can't do it. When blocks with square faces push each other, all of them go the same way
by the same amount. So in one push one plate can't go up while another one goes down. In a plan
with three plates, where each pair swaps, two of the three are mounted alike, and these two can't
swap.

How the box works. For every position there is a bar that holds all plates still while it is in.
For every move there is a bar that holds the plates that rest, a grip that ties the plates that go
up to one end of the lever, and a grip that ties the plates that go down to the other end. Two
sliders and a bolt see to it that one of these bars is always in. A slider has a pocket for every
bar and can enter it only while the bar is in. The bolt lets only one slider at a time leave its
pocket. To make a move, push its bar and grips in, let both sliders go there, pull the old bar out
and push the lever. A one-way move also takes the latch along. The latch can't come back before the
button goes up, and the button can't go up while the bar of this move is in.

The lever needs no exact rule of its own beyond "the two ends move against each other". It is the
same lever for all moves.

What was known. `PlatesOnRods.lean` and `OneLatch.lean` give every finite puzzle under a reading.
There a position is a code on many plates, and single plates move. So a lever adds no new puzzle. It
adds that the plates themselves are the picture. That a lever turns a push around is very old.
Merkle and others, Mechanical computing systems using only links and rotary joints (2018,
https://arxiv.org/abs/1801.03534), build logic from pivots and balances alone. A search in this
library and four short web searches found no earlier exact list. That is not a proof that none
exists.

What is not covered. The lever is a rule and not a solid. It needs slotted ends or short travel, and
it lies outside the layers of the blocks. The latch is a rule too, as in `OneLatch.lean`. Faces are
square. A slanted face (a wedge) also turns a push around, so it can take the place of the lever.
Parts move by whole cubes. For boxes without a lever `GridMotion.lean` says that free sliding adds
nothing. Parts don't turn. The box can be put together in every position by hypothesis, and how its
layers are assembled is not treated. Hidden pushes are not counted. Force and friction are left out.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace OneLever
open Motion

variable {P V I J : Type}

/-! ### Solids, pushes, a lever and a latch -/

/-- A cube of space, or a shift by whole cubes. -/
@[ext] structure Cell where
  x : Int
  y : Int
  z : Int

/-- A solid is a collection of cubes. -/
abbrev Solid := Cell → Prop

/-- The solid after the shift `a`. -/
def Solid.at (B : Solid) (a : Cell) : Solid := fun c => B ⟨c.x - a.x, c.y - a.y, c.z - a.z⟩

/-- Two solids share a cube. -/
def Meet (A B : Solid) : Prop := ∃ c, A c ∧ B c

inductive Axis
  | x | y | z
  deriving DecidableEq

/-- Move by `t` cubes along an axis. -/
def Axis.go : Axis → Int → Cell → Cell
  | .x, t, c => ⟨c.x + t, c.y, c.z⟩
  | .y, t, c => ⟨c.x, c.y + t, c.z⟩
  | .z, t, c => ⟨c.x, c.y, c.z + t⟩

/-- A box with walls and loose parts. There may be one lever and one latch.

The lever is a bar that turns about a pin. Its ends hold two parts. When one of them goes up by a
cube the other one goes down by a cube. The latch is a part together with a button. It goes up at
any time, and it goes down only while the button is up and rests. -/
structure Box (I : Type) where
  wall : Solid
  body : I → Solid
  lever : Option (I × I)
  latch : Option (I × I)

/-- No two solids share a cube. -/
structure Box.Clear (D : Box I) (a : I → Cell) : Prop where
  wall : ∀ i, ¬ Meet D.wall ((D.body i).at (a i))
  pair : ∀ i j, i ≠ j → ¬ Meet ((D.body i).at (a i)) ((D.body j).at (a j))

/-- One push. Every part moves by at most one cube along the axis `w`, and `t` says by how much. -/
structure Box.Push (D : Box I) (a b : I → Cell) (w : Axis) (t : I → Int) : Prop where
  small : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1
  goes : ∀ i, b i = w.go (t i) (a i)
  before : D.Clear a
  after : D.Clear b
  /-- All parts that move go the same way. Only the lever can change this. -/
  way : (∀ i, 0 ≤ t i) ∨ (∀ i, t i ≤ 0) ∨ ∃ u d, D.lever = some (u, d) ∧ w = .z ∧ t u ≠ 0
  /-- Two parts that move against each other pass the place halfway. -/
  between : ∀ i j, t i = 1 → t j = -1 → ¬ Meet ((D.body i).at (b i)) ((D.body j).at (a j))
  tied : ∀ u d, D.lever = some (u, d) → w = .z → t u + t d = 0
  held : ∀ l k, D.latch = some (l, k) → w = .z → t l = -1 → (a k).z = 1 ∧ t k = 0

/-- A box in which some of the parts are plates with two places that the player sees. -/
structure Toy (V I : Type) where
  box : Box I
  /-- The arrangements in which the box can be put together. -/
  start : (I → Cell) → Prop
  part : V → I
  off : V → Cell
  axis : V → Axis
  sense : V → Bool

/-- The second place of a plate. It is one cube away from the first one. -/
def Toy.on (T : Toy V I) (v : V) : Cell := (T.axis v).go (if T.sense v then 1 else -1) (T.off v)

/-- The arrangements that pushes reach. -/
inductive Toy.Reached (T : Toy V I) : (I → Cell) → Prop
  | start {a} : T.start a → T.box.Clear a → T.Reached a
  | push {a b w t} : T.Reached a → T.box.Push a b w t → T.Reached b

open Classical in
/-- What the player sees. -/
noncomputable def Toy.seen (T : Toy V I) (a : I → Cell) (v : V) : Bool :=
  decide (a (T.part v) = T.on v)

def Toy.mech (T : Toy V I) (look : {a // T.Reached a} → P) : Mech P :=
  ⟨{a // T.Reached a}, fun a b => ∃ w t, T.box.Push a.1 b.1 w t, look⟩

/-- The toy is the puzzle, and the positions are seen directly on the plates. `face p v` says
whether the plate `v` is on in the position `p`. -/
def Toy.Plays (T : Toy V I) (Z : Puzzle P) (face : P → V → Bool) : Prop :=
  (∀ a, T.Reached a → ∀ v, a (T.part v) = T.off v ∨ a (T.part v) = T.on v) ∧
  ∃ look, (∀ s, face (look s) = T.seen s.1) ∧ (T.mech look).Is Z

/-- The puzzles that a box can be, with or without a lever and with or without a latch. The signs
`way` tell in which sense each plate is mounted. -/
structure Allowed (lever latch : Bool) (Z : Puzzle P) (face : P → V → Bool) (way : V → Bool) :
    Prop where
  /-- Without a latch every move can be reversed. -/
  back : latch = true ∨ ∀ p q, Z.move p q → Z.move q p
  /-- Without a lever all plates that change in one move go the same way. -/
  same : lever = true ∨ ∀ p q v w, Z.move p q → face p v ≠ face q v → face p w ≠ face q w →
    (face p v = face p w ↔ way v = way w)
  /-- Without a lever all one-way moves go the way of the latch. -/
  up : lever = true ∨ ∀ p q v, Z.move p q → ¬ Z.move q p → face p v ≠ face q v → face p v ≠ way v

/-! ### What no box can do -/

theorem Axis.go_back (w : Axis) (t : Int) (a b : Cell) (h : b = w.go t a) : a = w.go (-t) b := by
  subst h
  cases w <;> simp only [Axis.go] <;> ext <;> simp <;> omega

theorem Box.Push.back {D : Box I} {a b : I → Cell} {w t} (none : D.latch = none)
    (h : D.Push a b w t) : D.Push b a w fun i => - t i where
  small i := by have := h.small i; omega
  goes i := Axis.go_back _ _ _ _ (h.goes i)
  before := h.after
  after := h.before
  way := by
    rcases h.way with g | g | ⟨u, d, e, z, g⟩
    · exact .inr (.inl fun i => by have := g i; omega)
    · exact .inl fun i => by have := g i; omega
    · exact .inr (.inr ⟨u, d, e, z, by omega⟩)
  between i j hi hj m := by
    obtain ⟨c, x, y⟩ := m
    exact h.between j i (by omega) (by omega) ⟨c, y, x⟩
  tied u d e z := by have := h.tied u d e z; omega
  held l k e := by rw [none] at e; cases e

/-- A single change is one step. -/
theorem one_step {M : Mech P} {s t : M.State} (p : M.Play s 1 t) :
    ∃ a b, M.step a b ∧ M.look a = M.look s ∧ M.look b = M.look t := by
  generalize e : 1 = k at p
  induction p with
  | stay => cases e
  | still _ _ h ih =>
    obtain ⟨a, b, x, y, z⟩ := ih e
    exact ⟨a, b, x, y, z.trans h.symm⟩
  | turn q h _ _ =>
    cases e
    exact ⟨_, _, h, q.same rfl, rfl⟩

theorem step_of_move {M : Mech P} {Z : Puzzle P} (h : M.Is Z) {p q : P} (m : Z.move p q) :
    ∃ a b, M.step a b ∧ M.look a = p ∧ M.look b = q := by
  obtain ⟨s, e⟩ := h.shows p
  obtain ⟨t, r, e'⟩ := (h.same s 1 q).2 (by rw [e]; exact .move .stay m)
  obtain ⟨a, b, x, y, z⟩ := one_step r
  exact ⟨a, b, x, y.trans e, z.trans e'⟩

theorem move_of_step {M : Mech P} {Z : Puzzle P} (h : M.Is Z) {a b : M.State} (s : M.step a b)
    (ne : M.look a ≠ M.look b) : Z.move (M.look a) (M.look b) := by
  have r := (h.same a 1 (M.look b)).1 ⟨b, .turn .stay s fun e => ne e.symm, rfl⟩
  cases r with
  | move r m => cases r; exact m

def Axis.pick : Axis → Cell → Int
  | .x, c => c.x
  | .y, c => c.y
  | .z, c => c.z

/-- A plate that changes goes on or off along its own axis. -/
theorem changes {T : Toy V I} {a b : I → Cell} {w : Axis} {t : I → Int} {v : V}
    (ha : a (T.part v) = T.off v ∨ a (T.part v) = T.on v)
    (hb : b (T.part v) = T.off v ∨ b (T.part v) = T.on v)
    (g : b (T.part v) = w.go (t (T.part v)) (a (T.part v))) (ne : T.seen a v ≠ T.seen b v) :
    T.axis v = w ∧ (T.seen a v = T.sense v ↔ t (T.part v) = -1) ∧
      (T.seen a v ≠ T.sense v ↔ t (T.part v) = 1) := by
  have apart : T.on v ≠ T.off v := by
    unfold Toy.on
    intro e
    cases h : T.axis v <;> rw [h] at e <;> have := congrArg (Axis.pick (T.axis v)) e <;>
      rw [h] at this <;> simp only [Axis.go, Axis.pick] at this <;> split at this <;> omega
  have see : ∀ c : I → Cell, c (T.part v) = T.on v → T.seen c v = true := fun c h => by
    simp [Toy.seen, h]
  have not : ∀ c : I → Cell, c (T.part v) = T.off v → T.seen c v = false := fun c h => by
    simp [Toy.seen, h, Ne.symm apart]
  have main : ∀ s r : Int, (s = 1 ∨ s = -1) → (T.axis v).go s (T.off v) = w.go r (T.off v) →
      T.axis v = w ∧ r = s := by
    intro s r hs e
    have ex := congrArg Cell.x e
    have ey := congrArg Cell.y e
    have ez := congrArg Cell.z e
    cases h : T.axis v <;> cases w <;> rw [h] at ex ey ez <;> simp only [Axis.go] at ex ey ez <;>
      first
      | exact ⟨rfl, by omega⟩
      | (exfalso; omega)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [not a ha, not b hb] at ne; exact absurd rfl ne
  · rw [ha, hb] at g
    obtain ⟨e, f⟩ := main _ _ (by split <;> omega) g
    rw [not a ha]
    refine ⟨e, ?_⟩
    rw [f]
    cases T.sense v <;> simp
  · rw [ha, hb] at g
    have g := Axis.go_back _ _ _ _ g
    obtain ⟨e, f⟩ := main _ _ (by split <;> omega) g
    rw [see a ha]
    refine ⟨e, ?_⟩
    have f : t (T.part v) = - (if T.sense v = true then 1 else -1) := by omega
    rw [f]
    cases T.sense v <;> simp
  · rw [see a ha, see b hb] at ne; exact absurd rfl ne

/-- **No box can do more.** Solids of any shape and number in a box without a latch can reverse
every move. Without a lever all plates that change in one move go the same way, and all one-way
moves go the way of the latch. -/
theorem only_allowed (T : Toy V I) (Z : Puzzle P) (face : P → V → Bool) (lever latch : Bool)
    (hl : T.box.lever ≠ none → lever = true) (hk : T.box.latch ≠ none → latch = true)
    (plays : T.Plays Z face) : ∃ way, Allowed lever latch Z face way := by
  obtain ⟨two, look, seen, is⟩ := plays
  have part : ∀ p q, Z.move p q → ∃ a b : {a // T.Reached a}, look a = p ∧ look b = q ∧
      ∃ w t, T.box.Push a.1 b.1 w t := by
    intro p q m
    obtain ⟨a, b, s, x, y⟩ := step_of_move is m
    exact ⟨a, b, x, y, s⟩
  have alike : lever ≠ true → ∀ {a b w t}, T.box.Push a b w t →
      (∀ i, 0 ≤ t i) ∨ (∀ i, t i ≤ 0) := by
    intro no a b w t h
    rcases h.way with g | g | ⟨u, d, e, _⟩
    · exact .inl g
    · exact .inr g
    · exact absurd (hl (by rw [e]; simp)) no
  refine ⟨T.sense, ?_, ?_, ?_⟩
  · by_cases y : latch = true
    · exact .inl y
    refine .inr fun p q m => ?_
    have none : T.box.latch = none := Classical.byContradiction fun h => y (hk h)
    obtain ⟨a, b, rfl, rfl, w, t, h⟩ := part p q m
    exact move_of_step is ⟨w, _, h.back none⟩ fun e => Z.changes _ (by
      have e : look b = look a := e
      rw [e] at m; exact m)
  · by_cases y : lever = true
    · exact .inl y
    refine .inr fun p q v u m hv hu => ?_
    obtain ⟨a, b, rfl, rfl, w, t, h⟩ := part p q m
    rw [seen a, seen b] at hv hu
    rw [seen a]
    obtain ⟨_, v1, v2⟩ := changes (two _ a.2 v) (two _ b.2 v) (h.goes _) hv
    obtain ⟨_, u1, u2⟩ := changes (two _ a.2 u) (two _ b.2 u) (h.goes _) hu
    have hv := h.small (T.part v)
    have hu := h.small (T.part u)
    have same : t (T.part v) = t (T.part u) := by
      by_cases ev : T.seen a.1 v = T.sense v <;> by_cases eu : T.seen a.1 u = T.sense u <;>
        simp only [ev, eu, true_iff, ne_eq, not_true, not_false_iff, false_iff] at v1 v2 u1 u2 <;>
        rcases alike y h with g | g <;> have := g (T.part v) <;> have := g (T.part u) <;> omega
    rw [same] at v1
    have both := v1.trans u1.symm
    revert both
    cases T.seen a.1 v <;> cases T.seen a.1 u <;> cases T.sense v <;> cases T.sense u <;> simp
  · by_cases y : lever = true
    · exact .inl y
    refine .inr fun p q v m no hv => ?_
    obtain ⟨a, b, rfl, rfl, w, t, h⟩ := part p q m
    rw [seen a, seen b] at hv
    rw [seen a]
    obtain ⟨_, v1, v2⟩ := changes (two _ a.2 v) (two _ b.2 v) (h.goes _) hv
    intro e
    have down := v1.1 e
    apply no
    have ne : look b ≠ look a := fun e => Z.changes _ (by rw [e] at m; exact m)
    have low : ∀ i, t i ≤ 0 := by
      rcases alike y h with g | g
      · have := g (T.part v); omega
      · exact g
    refine move_of_step is ⟨w, fun i => - t i, ?_⟩ ne
    exact
      { small := fun i => by have := h.small i; omega
        goes := fun i => Axis.go_back _ _ _ _ (h.goes i)
        before := h.after
        after := h.before
        way := .inl fun i => by have := low i; omega
        between := fun i j _ hj => by have := low j; omega
        tied := fun u d e z => by have := h.tied u d e z; omega
        held := fun l k _ _ hl => by have := low l; omega }

/-! ### Every table of contacts is made of blocks -/

/-- From cube to cube inside a solid. -/
inductive Way (s : Solid) (a : Cell) : Cell → Prop
  | stay : s a → Way s a a
  | step {b c} (w : Axis) : Way s a b → (c = w.go 1 b ∨ c = w.go (-1) b) → s c → Way s a c

/-- The solid is one connected piece. -/
def Whole (s : Solid) : Prop := ∀ a b, s a → s b → Way s a b

theorem Way.trans {s : Solid} {a b c : Cell} (p : Way s a b) (q : Way s b c) : Way s a c := by
  induction q with
  | stay => exact p
  | step w _ n h ih => exact .step w ih n h

theorem Way.inside {s : Solid} {a b : Cell} (p : Way s a b) : s a := by
  induction p with
  | stay h => exact h
  | step _ _ _ _ ih => exact ih

theorem Way.symm {s : Solid} {a b : Cell} (p : Way s a b) : Way s b a := by
  induction p with
  | stay h => exact .stay h
  | @step b c w q n h ih =>
    have e : Way s c b := .step w (.stay h) (by
      rcases n with n | n
      · exact .inr (Axis.go_back _ _ _ _ n)
      · exact .inl (Axis.go_back _ _ _ _ n)) (by cases q <;> assumption)
    exact e.trans ih

/-- A straight row of cubes. -/
theorem Way.row {s : Solid} (w : Axis) (a : Cell) : ∀ n : Nat,
    (∀ t : Int, 0 ≤ t → t ≤ n → s (w.go t a)) → Way s a (w.go n a)
  | 0, h => by
    have e : w.go (0 : Nat) a = a := by cases w <;> ext <;> simp [Axis.go]
    have := h 0 (by omega) (by omega)
    have e' : w.go 0 a = a := e
    rw [e'] at this
    rw [e]; exact .stay this
  | n + 1, h => by
    refine .step w (Way.row w a n fun t h0 h1 => h t h0 (by omega)) (.inl ?_)
      (h _ (by omega) (by omega))
    cases w <;> ext <;> simp [Axis.go] <;> omega

theorem Way.to {s : Solid} (w : Axis) (a b : Cell) (n : Int) (h0 : 0 ≤ n) (e : b = w.go n a)
    (h : ∀ t : Int, 0 ≤ t → t ≤ n → s (w.go t a)) : Way s a b := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [e]; exact Way.row w a m h

/-- A forbidden displacement. The parts `i` and `j` may not stand such that the place of `i` minus
the place of `j` is `(dx, dz)`. The walls count as the part `none`. -/
structure Test (I : Type) where
  i : Option I
  j : Option I
  dx : Int
  dz : Int

/-- The data of a box. All parts get numbers, and the walls have the largest one. -/
structure Plan (I : Type) where
  num : Option I → Int
  size : Int
  tests : List (Test I)
  low : ∀ m, 0 ≤ num m
  last : ∀ m, num m ≤ num none
  apart : ∀ m m', m ≠ m' → num m + 1 ≤ num m' ∨ num m' + 1 ≤ num m
  pos : 1 ≤ size
  short : ∀ t ∈ tests, -size ≤ t.dx ∧ t.dx ≤ size ∧ -size ≤ t.dz ∧ t.dz ≤ size

namespace Plan
variable (D : Plan I)

/-- The column of a part. -/
def col (m : Option I) : Int := 10 * D.size * D.num m

def wide : Int := 10 * D.size

def high : Int := 3 * D.tests.length

/-- The first part of a test reaches out in its own layer and ends in a pin. -/
def ArmI (m : Option I) (n : Int) (c : Cell) : Prop :=
  (c.y = 3 * n ∧ (c.x = D.col m ∧ 0 ≤ c.z ∧ c.z ≤ D.wide ∨
    c.z = D.wide ∧ -D.wide ≤ c.x ∧ c.x ≤ D.col m)) ∨
  (c.y = 3 * n + 1 ∧ c.x = -D.wide ∧ c.z = D.wide)

/-- The second part comes from the other side. Its pin is off by the forbidden displacement. -/
def ArmJ (m : Option I) (n dx dz : Int) (c : Cell) : Prop :=
  (c.y = 3 * n + 2 ∧ (c.x = D.col m ∧ 0 ≤ c.z ∧ c.z ≤ D.wide + dz ∨
    c.z = D.wide + dz ∧ -D.wide + dx ≤ c.x ∧ c.x ≤ D.col m)) ∨
  (c.y = 3 * n + 1 ∧ c.x = -D.wide + dx ∧ c.z = D.wide + dz)

def Spine (m : Option I) (c : Cell) : Prop :=
  c.x = D.col m ∧ c.z = 0 ∧ 0 ≤ c.y ∧ c.y ≤ D.high

/-- A part is a column with an arm for every test that names it. -/
def shape (m : Option I) : Solid := fun c => D.Spine m c ∨
  ∃ (n : Nat) (t : Test I), D.tests[n]? = some t ∧
    (t.i = m ∧ D.ArmI m n c ∨ t.j = m ∧ D.ArmJ m n t.dx t.dz c)

/-- The floor and the lid. -/
def Cover (c : Cell) : Prop :=
  (c.y = -1 ∨ c.y = D.high + 1) ∧ -D.wide ≤ c.x ∧ c.x ≤ D.col none + D.wide ∧
    -D.wide ≤ c.z ∧ c.z ≤ D.wide

def wall : Solid := fun c => D.shape none c ∨ D.Cover c

theorem col_apart {m m' : Option I} (h : m ≠ m') :
    D.col m + D.wide ≤ D.col m' ∨ D.col m' + D.wide ≤ D.col m := by
  have key : ∀ a b : Int, a + 1 ≤ b → 10 * D.size * a + 10 * D.size ≤ 10 * D.size * b := by
    intro a b h
    have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 10 * D.size by have := D.pos; omega)
    rwa [Int.mul_add, Int.mul_one] at this
  rcases D.apart m m' h with h | h
  · exact .inl (key _ _ h)
  · exact .inr (key _ _ h)

theorem col_low (m : Option I) : 0 ≤ D.col m :=
  Int.mul_nonneg (by have := D.pos; omega) (D.low m)

theorem col_last (m : Option I) : D.col m ≤ D.col none :=
  Int.mul_le_mul_of_nonneg_left (D.last m) (by have := D.pos; omega)

theorem index {n : Nat} {t : Test I} (h : D.tests[n]? = some t) :
    3 * (n : Int) + 3 ≤ D.high ∧ t ∈ D.tests := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some.1 h
  refine ⟨?_, e ▸ List.getElem_mem ..⟩
  unfold high; omega

/-- A part stands at `(x, z)` in the plane in which it slides. -/
def Near (D : Plan I) (x z : Int) : Prop := -D.size ≤ x ∧ x ≤ D.size ∧ -D.size ≤ z ∧ z ≤ D.size

/-- A test is hit. -/
def Hit (D : Plan I) (i j : Option I) (dx dz : Int) : Prop := (⟨i, j, dx, dz⟩ : Test I) ∈ D.tests

/-- **Two parts collide exactly when a test says so.** -/
theorem meet_iff {m m' : Option I} (ne : m ≠ m') {x z x' z' : Int} (h : D.Near x z)
    (h' : D.Near x' z') : Meet ((D.shape m).at ⟨x, 0, z⟩) ((D.shape m').at ⟨x', 0, z'⟩) ↔
      D.Hit m m' (x - x') (z - z') ∨ D.Hit m' m (x' - x) (z' - z) := by
  have pos := D.pos
  have hw : D.wide = 10 * D.size := rfl
  have far := D.col_apart ne
  have l := D.col_low m
  have l' := D.col_low m'
  unfold Near at h h'
  constructor
  · rintro ⟨⟨cx, cy, cz⟩, a, b⟩
    simp only [Solid.at, shape, Spine] at a b
    rcases a with a | ⟨n, t, ht, a⟩ <;> rcases b with b | ⟨n', t', ht', b⟩
    · omega
    · have s := D.short t' (D.index ht').2
      rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;> simp only [ArmI, ArmJ] at b <;> omega
    · have s := D.short t (D.index ht).2
      rcases a with ⟨_, a⟩ | ⟨_, a⟩ <;> simp only [ArmI, ArmJ] at a <;> omega
    · have s := D.short t (D.index ht).2
      have s' := D.short t' (D.index ht').2
      have same : n = n' := by
        rcases a with ⟨_, a⟩ | ⟨_, a⟩ <;> rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;>
          simp only [ArmI, ArmJ] at a b <;> omega
      subst same
      rw [ht] at ht'
      cases ht'
      rcases a with ⟨e, a⟩ | ⟨e, a⟩ <;> rcases b with ⟨e', b⟩ | ⟨e', b⟩
      · exact absurd (e.symm.trans e') ne
      · left
        simp only [ArmI, ArmJ] at a b
        have : t = ⟨m, m', x - x', z - z'⟩ := by
          cases t; simp only at e e' a b ⊢; subst e; subst e'
          congr 1 <;> omega
        show _ ∈ D.tests
        rw [← this]; exact (D.index ht).2
      · right
        simp only [ArmI, ArmJ] at a b
        have : t = ⟨m', m, x' - x, z' - z⟩ := by
          cases t; simp only at e e' a b ⊢; subst e; subst e'
          congr 1 <;> omega
        show _ ∈ D.tests
        rw [← this]; exact (D.index ht).2
      · exact absurd (e.symm.trans e') ne
  · rintro (k | k) <;> obtain ⟨n, hn⟩ := List.getElem?_of_mem k
    · refine ⟨⟨-D.wide + x, 3 * n + 1, D.wide + z⟩, .inr ⟨n, _, hn, .inl ⟨rfl, .inr ?_⟩⟩,
        .inr ⟨n, _, hn, .inr ⟨rfl, .inr ?_⟩⟩⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
    · refine ⟨⟨-D.wide + x', 3 * n + 1, D.wide + z'⟩, .inr ⟨n, _, hn, .inr ⟨rfl, .inr ?_⟩⟩,
        .inr ⟨n, _, hn, .inl ⟨rfl, .inr ?_⟩⟩⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega

/-- Between the floor and the lid the walls are only the part `none`. -/
theorem wall_iff {i : I} {x z : Int} (h : D.Near x z) :
    Meet D.wall ((D.shape (some i)).at ⟨x, 0, z⟩) ↔
      D.Hit none (some i) (-x) (-z) ∨ D.Hit (some i) none x z := by
  have pos := D.pos
  have key := D.meet_iff (m := none) (m' := some i) (by simp) (x := 0) (z := 0)
    (by unfold Near; omega) h
  simp only [Int.zero_sub, Int.sub_zero] at key
  rw [← key]
  constructor
  · rintro ⟨c, a | a, b⟩
    · exact ⟨c, by simpa [Solid.at] using a, b⟩
    · exfalso
      obtain ⟨a, -⟩ := a
      have lay : 0 ≤ c.y ∧ c.y ≤ D.high := by
        simp only [Solid.at, shape, Spine] at b
        rcases b with b | ⟨n, t, ht, b⟩
        · omega
        · have := (D.index ht).1
          rcases b with ⟨_, b⟩ | ⟨_, b⟩ <;> simp only [ArmI, ArmJ] at b <;> omega
      omega
  · rintro ⟨c, a, b⟩
    exact ⟨c, .inl (by simpa [Solid.at] using a), b⟩

/-- No part can leave its layers. -/
theorem wall_stops {i : I} {x y z : Int} (h : D.Near x z) (off : y = 1 ∨ y = -1) :
    Meet D.wall ((D.shape (some i)).at ⟨x, y, z⟩) := by
  have pos := D.pos
  have l := D.col_low (some i)
  have l' := D.col_last (some i)
  have hw : D.wide = 10 * D.size := rfl
  have hh : 0 ≤ D.high := by unfold high; omega
  unfold Near at h
  rcases off with rfl | rfl
  · refine ⟨⟨D.col (some i) + x, D.high + 1, z⟩, .inr ⟨.inr rfl, ?_, ?_, ?_, ?_⟩,
      .inl ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only <;> omega
  · refine ⟨⟨D.col (some i) + x, -1, z⟩, .inr ⟨.inl rfl, ?_, ?_, ?_, ?_⟩,
      .inl ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only <;> omega

/-- A row of cubes of a part. The cells are given by what changes along the axis. -/
theorem row_x {s : Solid} {x x' y z : Int} (h : x ≤ x')
    (fill : ∀ t, x ≤ t → t ≤ x' → s ⟨t, y, z⟩) : Way s ⟨x, y, z⟩ ⟨x', y, z⟩ :=
  Way.to .x _ _ (x' - x) (by omega) (by simp only [Axis.go]; ext <;> simp; omega)
    fun t h0 h1 => fill (x + t) (by omega) (by omega)

theorem row_y {s : Solid} {x y y' z : Int} (h : y ≤ y')
    (fill : ∀ t, y ≤ t → t ≤ y' → s ⟨x, t, z⟩) : Way s ⟨x, y, z⟩ ⟨x, y', z⟩ :=
  Way.to .y _ _ (y' - y) (by omega) (by simp only [Axis.go]; ext <;> simp; omega)
    fun t h0 h1 => fill (y + t) (by omega) (by omega)

theorem row_z {s : Solid} {x y z z' : Int} (h : z ≤ z')
    (fill : ∀ t, z ≤ t → t ≤ z' → s ⟨x, y, t⟩) : Way s ⟨x, y, z⟩ ⟨x, y, z'⟩ :=
  Way.to .z _ _ (z' - z) (by omega) (by simp only [Axis.go]; ext <;> simp; omega)
    fun t h0 h1 => fill (z + t) (by omega) (by omega)

theorem whole_of_root {s : Solid} (r : Cell) (h : ∀ c, s c → Way s r c) : Whole s :=
  fun a b ha hb => (h a ha).symm.trans (h b hb)

/-- From the foot of its column to every cube of a part. -/
theorem shape_root (m : Option I) (c : Cell) (h : D.shape m c) :
    Way (D.shape m) ⟨D.col m, 0, 0⟩ c := by
  have pos := D.pos
  have l := D.col_low m
  have hw : D.wide = 10 * D.size := rfl
  have spine : ∀ y, 0 ≤ y → y ≤ D.high → Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨D.col m, y, 0⟩ :=
    fun y h0 h1 => row_y h0 fun t ht ht' => .inl ⟨rfl, rfl, ht, by simp only; omega⟩
  obtain ⟨x, y, z⟩ := c
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨n, t, ht, h⟩
  · simp only at h1 h2 h3 h4
    subst h1; subst h2
    exact spine y h3 h4
  · have hi := (D.index ht).1
    have s := D.short t (D.index ht).2
    rcases h with ⟨e, h⟩ | ⟨e, h⟩
    · have up : ∀ z, 0 ≤ z → z ≤ D.wide → Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨D.col m, 3 * n, z⟩ :=
        fun z h0 h1 => (spine (3 * n) (by omega) (by omega)).trans
          (row_z h0 fun u hu hu' => .inr ⟨n, t, ht, .inl ⟨e, .inl ⟨rfl, .inl ⟨rfl, hu, by
            simp only; omega⟩⟩⟩⟩)
      have far : ∀ x, -D.wide ≤ x → x ≤ D.col m →
          Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨x, 3 * n, D.wide⟩ :=
        fun x h0 h1 => (up D.wide (by omega) (by omega)).trans (row_x h1 fun u hu hu' =>
          .inr ⟨n, t, ht, .inl ⟨e, .inl ⟨rfl, .inr ⟨rfl, by simp only; omega, hu'⟩⟩⟩⟩).symm
      rcases h with ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ | ⟨h1, h2, h3⟩ <;>
        simp only at h1 h2 h3 <;> subst h1 <;> subst h2
      · exact up z h3 h4
      · exact far x h3 h4
      · subst h3
        refine (far _ (by omega) (by omega)).trans (row_y (by omega) fun u hu hu' => ?_)
        refine .inr ⟨n, t, ht, .inl ⟨e, ?_⟩⟩
        rcases (by omega : u = 3 * n ∨ u = 3 * n + 1) with rfl | rfl
        · exact .inl ⟨rfl, .inr ⟨rfl, by simp only; omega, by simp only; omega⟩⟩
        · exact .inr ⟨rfl, rfl, rfl⟩
    · have up : ∀ z, 0 ≤ z → z ≤ D.wide + t.dz →
          Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨D.col m, 3 * n + 2, z⟩ :=
        fun z h0 h1 => (spine (3 * n + 2) (by omega) (by omega)).trans
          (row_z h0 fun u hu hu' => .inr ⟨n, t, ht, .inr ⟨e, .inl ⟨rfl, .inl ⟨rfl, hu, by
            simp only; omega⟩⟩⟩⟩)
      have far : ∀ x, -D.wide + t.dx ≤ x → x ≤ D.col m →
          Way (D.shape m) ⟨D.col m, 0, 0⟩ ⟨x, 3 * n + 2, D.wide + t.dz⟩ :=
        fun x h0 h1 => (up _ (by omega) (by omega)).trans (row_x h1 fun u hu hu' =>
          .inr ⟨n, t, ht, .inr ⟨e, .inl ⟨rfl, .inr ⟨rfl, by simp only; omega, hu'⟩⟩⟩⟩).symm
      rcases h with ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ | ⟨h1, h2, h3⟩ <;>
        simp only at h1 h2 h3 <;> subst h1 <;> subst h2
      · exact up z h3 h4
      · exact far x h3 h4
      · subst h3
        refine (far _ (by omega) (by omega)).trans (row_y (by omega) fun u hu hu' => ?_).symm
        refine .inr ⟨n, t, ht, .inr ⟨e, ?_⟩⟩
        rcases (by omega : u = 3 * n + 2 ∨ u = 3 * n + 1) with rfl | rfl
        · exact .inl ⟨rfl, .inr ⟨rfl, by simp only; omega, by simp only; omega⟩⟩
        · exact .inr ⟨rfl, rfl, rfl⟩

theorem shape_whole (m : Option I) : Whole (D.shape m) := whole_of_root _ (D.shape_root m)

theorem Way.mono {s s' : Solid} (h : ∀ c, s c → s' c) {a b : Cell} (p : Way s a b) :
    Way s' a b := by
  induction p with
  | stay k => exact .stay (h _ k)
  | step w _ n k ih => exact .step w ih n (h _ k)

/-- The walls with the floor and the lid are one connected piece. -/
theorem wall_whole : Whole D.wall := by
  have pos := D.pos
  have l := D.col_low none
  have hw : D.wide = 10 * D.size := rfl
  have hh : 0 ≤ D.high := by unfold high; omega
  refine whole_of_root ⟨D.col none, 0, 0⟩ ?_
  rintro ⟨x, y, z⟩ (h | ⟨h1, h2, h3, h4, h5⟩)
  · exact Way.mono (fun _ => .inl) (D.shape_root none _ h)
  · simp only at h1 h2 h3 h4 h5
    have across : ∀ y', y' = -1 ∨ y' = D.high + 1 →
        Way D.wall ⟨D.col none, y', 0⟩ ⟨x, y', z⟩ := by
      intro y' hy
      have cov : ∀ u v, -D.wide ≤ u → u ≤ D.col none + D.wide → -D.wide ≤ v → v ≤ D.wide →
          D.wall ⟨u, y', v⟩ := fun u v a b c d => .inr ⟨hy, a, b, c, d⟩
      have one : Way D.wall ⟨D.col none, y', 0⟩ ⟨x, y', 0⟩ := by
        by_cases h : D.col none ≤ x
        · exact row_x h fun t _ _ => cov _ _ (by omega) (by omega) (by omega) (by omega)
        · exact (row_x (by omega) fun t _ _ =>
            cov _ _ (by omega) (by omega) (by omega) (by omega)).symm
      refine one.trans ?_
      by_cases h : 0 ≤ z
      · exact row_z h fun t _ _ => cov _ _ (by omega) (by omega) (by omega) (by omega)
      · exact (row_z (by omega) fun t _ _ =>
          cov _ _ (by omega) (by omega) (by omega) (by omega)).symm
    have col : ∀ t, -1 ≤ t → t ≤ D.high + 1 → D.wall ⟨D.col none, t, 0⟩ := by
      intro t a b
      by_cases e : 0 ≤ t ∧ t ≤ D.high
      · exact .inl (.inl ⟨rfl, rfl, e.1, e.2⟩)
      · exact .inr ⟨by simp only; omega, by simp only; omega, by simp only; omega,
          by simp only; omega, by simp only; omega⟩
    rcases h1 with rfl | rfl
    · exact (row_y (by omega) fun t _ _ => col t (by omega) (by omega)).symm.trans
        (across _ (.inl rfl))
    · exact (row_y (by omega) fun t _ _ => col t (by omega) (by omega)).trans
        (across _ (.inr rfl))

end Plan

variable {E : Type}

/-! ### The parts -/

/-- The parts of the box for a puzzle with the positions `P`, the plates `V` and the moves `E`. -/
inductive Part (V P E : Type)
  /-- The plates that the player sees. -/
  | plate (v : V)
  /-- A bar for every position and every move. Pushed in, it holds the plates that rest. -/
  | bar (k : P ⊕ E)
  /-- A grip for every move. Pushed in, it ties the plates that go up to one end of the lever. -/
  | up (e : E)
  /-- A grip for every move. It ties the plates that go down to the other end of the lever. -/
  | down (e : E)
  /-- The two ends of the lever. -/
  | lift
  | drop
  | latch
  | button
  /-- Two sliders. Each has a pocket for every bar that it can enter only if the bar is in. -/
  | first
  | second
  /-- It lets one slider at a time out of its pocket. -/
  | bolt

/-- What the box needs to know about the puzzle. A plate is high or low in each position. -/
structure Sketch (V P E : Type) where
  high : P → V → Bool
  src : E → P
  dst : E → P
  /-- The moves that can't be reversed. -/
  one : E → Prop
  idx : P ⊕ E → Nat
  top : Nat
  idx_lt : ∀ k, idx k < top
  idx_inj : ∀ k k', idx k = idx k' → k = k'

def val (b : Bool) : Int := if b then 1 else 0

theorem val_cases (b : Bool) : b = false ∧ val b = 0 ∨ b = true ∧ val b = 1 := by
  cases b <;> simp [val]

theorem val_inj {a b : Bool} (h : val a = val b) : a = b := by
  revert h; cases a <;> cases b <;> simp [val]

namespace Sketch
variable (G : Sketch V P E)

/-- The bar `k` holds the plate `v`. -/
def Rests : P ⊕ E → V → Prop
  | .inl _, _ => True
  | .inr e, v => G.high (G.src e) v = G.high (G.dst e) v

/-- The height at which the bar `k` holds the plates. -/
def base : P ⊕ E → V → Bool
  | .inl p, v => G.high p v
  | .inr e, v => G.high (G.src e) v

def Rises (e : E) (v : V) : Prop := G.high (G.src e) v = false ∧ G.high (G.dst e) v = true

def Sinks (e : E) (v : V) : Prop := G.high (G.src e) v = true ∧ G.high (G.dst e) v = false

/-- The places that the walls leave to a part. -/
def Home : Part V P E → Int → Int → Prop
  | .bar _, x, z => (x = 0 ∨ x = 1) ∧ z = 0
  | .up _, x, z => (x = 0 ∨ x = 1) ∧ (z = 0 ∨ z = 1)
  | .down _, x, z => (x = 0 ∨ x = 1) ∧ (z = 0 ∨ z = 1)
  | .first, x, z => 0 ≤ x ∧ x ≤ 2 * G.top ∧ (z = 0 ∨ z = 1 ∧ ∃ k, x = 2 * G.idx k)
  | .second, x, z => 0 ≤ x ∧ x ≤ 2 * G.top ∧ (z = 1 ∨ z = 0 ∧ ∃ k, x = 2 * G.idx k)
  | _, x, z => x = 0 ∧ (z = 0 ∨ z = 1)

/-- All contacts. The numbers say how far the first part stands from the second one. -/
inductive Bad : Option (Part V P E) → Option (Part V P E) → Int → Int → Prop
  | home {i x z} : ¬ G.Home i x z → Bad (some i) none x z
  | rest {k v x z} : x = 1 → G.Rests k v → z = - val (!G.base k v) →
      Bad (some (.bar k)) (some (.plate v)) x z
  | rise {e v x z} : x = 1 → G.Rises e v → z ≠ 0 → Bad (some (.up e)) (some (.plate v)) x z
  | sink {e v x z} : x = 1 → G.Sinks e v → z ≠ 0 → Bad (some (.down e)) (some (.plate v)) x z
  | lift {e x z} : x = 1 → z ≠ 0 → Bad (some (.up e)) (some .lift) x z
  | drop {e x z} : x = 1 → z ≠ 0 → Bad (some (.down e)) (some .drop) x z
  | latch {e x z} : x = 1 → G.one e → z ≠ 0 → Bad (some (.up e)) (some .latch) x z
  | button {e x z} : x = 1 → G.one e → z = -1 → Bad (some (.bar (.inr e))) (some .button) x z
  | pairUp {e x z} : x ≠ 0 → Bad (some (.up e)) (some (.bar (.inr e))) x z
  | pairDown {e x z} : x ≠ 0 → Bad (some (.down e)) (some (.bar (.inr e))) x z
  | pocket {k} {x z : Int} : x = 2 * G.idx k → z = 1 → Bad (some .first) (some (.bar k)) x z
  | pocket' {k} {x z : Int} : x = 2 * G.idx k → z = 0 → Bad (some .second) (some (.bar k)) x z
  | bolt {x z} : z = 1 → Bad (some .bolt) (some .first) x z
  | bolt' {x z} : z = -1 → Bad (some .bolt) (some .second) x z

/-! ### Arrangements -/

/-- The arrangement in numbers. -/
structure St (V P E : Type) where
  plate : V → Bool
  on : P ⊕ E → Bool
  up : E → Bool
  down : E → Bool
  lift : Bool
  drop : Bool
  latch : Bool
  button : Bool
  bolt : Bool
  x1 : Int
  z1 : Bool
  x2 : Int
  z2 : Bool

/-- Where every part stands. -/
def St.pos (s : St V P E) : Part V P E → Cell
  | .plate v => ⟨0, 0, val (s.plate v)⟩
  | .bar k => ⟨val (s.on k), 0, 0⟩
  | .up e => ⟨val (s.on (.inr e)), 0, val (s.up e)⟩
  | .down e => ⟨val (s.on (.inr e)), 0, val (s.down e)⟩
  | .lift => ⟨0, 0, val s.lift⟩
  | .drop => ⟨0, 0, val s.drop⟩
  | .latch => ⟨0, 0, val s.latch⟩
  | .button => ⟨0, 0, val s.button⟩
  | .first => ⟨s.x1, 0, val s.z1⟩
  | .second => ⟨s.x2, 0, val s.z2⟩
  | .bolt => ⟨0, 0, val s.bolt⟩

/-- The arrangements in which nothing collides. -/
structure Good (s : St V P E) : Prop where
  r1 : 0 ≤ s.x1 ∧ s.x1 ≤ 2 * G.top
  r2 : 0 ≤ s.x2 ∧ s.x2 ≤ 2 * G.top
  s1 : s.z1 = true → ∃ k, s.x1 = 2 * G.idx k ∧ s.on k = true
  s2 : s.z2 = false → ∃ k, s.x2 = 2 * G.idx k ∧ s.on k = true
  b1 : s.bolt = true → s.z1 = true
  b2 : s.bolt = false → s.z2 = false
  rest : ∀ k v, s.on k = true → G.Rests k v → s.plate v = G.base k v
  rise : ∀ e v, s.on (.inr e) = true → G.Rises e v → s.plate v = s.up e
  sink : ∀ e v, s.on (.inr e) = true → G.Sinks e v → s.plate v = s.down e
  lift : ∀ e, s.on (.inr e) = true → s.up e = s.lift
  drop : ∀ e, s.on (.inr e) = true → s.down e = s.drop
  latch : ∀ e, s.on (.inr e) = true → G.one e → s.up e = s.latch
  button : ∀ e, s.on (.inr e) = true → G.one e → s.button = false

/-- Nothing collides, said with the table. -/
def Legal (a : Part V P E → Cell) : Prop :=
  (∀ i, G.Home i (a i).x (a i).z) ∧
    ∀ i j, ¬ G.Bad (some i) (some j) ((a i).x - (a j).x) ((a i).z - (a j).z)

variable {G}

theorem Good.legal {s : St V P E} (g : G.Good s) : G.Legal s.pos := by
  constructor
  · intro i
    have bit : ∀ b : Bool, val b = 0 ∨ val b = 1 := fun b => by cases b <;> simp [val]
    cases i <;> simp only [Home, St.pos, bit, and_self, true_and, true_or, and_true]
    · refine ⟨g.r1.1, g.r1.2, ?_⟩
      rcases val_cases s.z1 with ⟨e, f⟩ | ⟨e, f⟩
      · exact .inl f
      · obtain ⟨k, hk, _⟩ := g.s1 e
        exact .inr ⟨f, k, hk⟩
    · refine ⟨g.r2.1, g.r2.2, ?_⟩
      rcases val_cases s.z2 with ⟨e, f⟩ | ⟨e, f⟩
      · obtain ⟨k, hk, _⟩ := g.s2 e
        exact .inr ⟨f, k, hk⟩
      · exact .inl f
  · intro i j h
    have one : ∀ b : Bool, val b - 0 = 1 → b = true := by intro b; cases b <;> simp [val]
    generalize ex : (s.pos i).x - (s.pos j).x = x at h
    generalize ez : (s.pos i).z - (s.pos j).z = z at h
    cases h with
    | rest hx r hz =>
      subst hx; subst hz
      simp only [St.pos] at ex ez
      rw [g.rest _ _ (one _ ex) r] at ez
      revert ez
      cases G.base _ _ <;> simp [val]
    | rise hx r hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.rise _ _ (one _ ex) r]; omega)
    | sink hx r hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.sink _ _ (one _ ex) r]; omega)
    | lift hx hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.lift _ (one _ ex)]; omega)
    | drop hx hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.drop _ (one _ ex)]; omega)
    | latch hx o hz =>
      subst hx; subst ez
      exact hz (by simp only [St.pos]; rw [g.latch _ (one _ ex) o]; omega)
    | button hx o hz =>
      subst hx; subst hz
      simp only [St.pos] at ex ez
      rw [g.button _ (one _ ex) o] at ez
      simp [val] at ez
    | pairUp hx => subst ex; exact hx (by simp only [St.pos]; omega)
    | pairDown hx => subst ex; exact hx (by simp only [St.pos]; omega)
    | @pocket k _ _ hx hz =>
      simp only [St.pos] at ex ez
      have z : s.z1 = true := by
        rcases val_cases s.z1 with ⟨_, b⟩ | ⟨a, _⟩
        · omega
        · exact a
      obtain ⟨k', e, o⟩ := g.s1 z
      rcases val_cases (s.on k) with ⟨a, b⟩ | ⟨a, b⟩
      · have := G.idx_inj k k' (by omega)
        subst this; rw [a] at o; cases o
      · omega
    | @pocket' k _ _ hx hz =>
      simp only [St.pos] at ex ez
      have z : s.z2 = false := by
        rcases val_cases s.z2 with ⟨a, _⟩ | ⟨_, b⟩
        · exact a
        · omega
      obtain ⟨k', e, o⟩ := g.s2 z
      rcases val_cases (s.on k) with ⟨a, b⟩ | ⟨a, b⟩
      · have := G.idx_inj k k' (by omega)
        subst this; rw [a] at o; cases o
      · omega
    | bolt hz =>
      simp only [St.pos] at ez
      rcases val_cases s.bolt with ⟨a, b⟩ | ⟨a, b⟩
      · rcases val_cases s.z1 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
      · rw [g.b1 a, a] at ez; simp only [val] at ez; omega
    | bolt' hz =>
      simp only [St.pos] at ez
      rcases val_cases s.bolt with ⟨a, b⟩ | ⟨a, b⟩
      · rw [g.b2 a, a] at ez; simp only [val] at ez; omega
      · rcases val_cases s.z2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega

theorem bit_of {n : Int} (h : n = 0 ∨ n = 1) : n = val (decide (n = 1)) := by
  rcases h with rfl | rfl <;> simp [val]

theorem exists_state {a : Part V P E → Cell} (flat : ∀ i, (a i).y = 0) (h : G.Legal a) :
    ∃ s : St V P E, a = s.pos ∧ G.Good s := by
  obtain ⟨home, free⟩ := h
  have hb : ∀ e, (a (.up e)).x = (a (.bar (.inr e))).x := fun e =>
    Classical.byContradiction fun n => free _ _ (.pairUp (e := e) (by omega))
  have hd : ∀ e, (a (.down e)).x = (a (.bar (.inr e))).x := fun e =>
    Classical.byContradiction fun n => free _ _ (.pairDown (e := e) (by omega))
  obtain ⟨s, same⟩ : ∃ s : St V P E, a = s.pos := by
    refine ⟨
      { plate := fun v => decide ((a (.plate v)).z = 1)
        on := fun k => decide ((a (.bar k)).x = 1)
        up := fun e => decide ((a (.up e)).z = 1)
        down := fun e => decide ((a (.down e)).z = 1)
        lift := decide ((a .lift).z = 1)
        drop := decide ((a .drop).z = 1)
        latch := decide ((a .latch).z = 1)
        button := decide ((a .button).z = 1)
        bolt := decide ((a .bolt).z = 1)
        x1 := (a .first).x
        z1 := decide ((a .first).z = 1)
        x2 := (a .second).x
        z2 := decide ((a .second).z = 1) }, ?_⟩
    funext i
    have f := flat i
    have h := home i
    have mk : ∀ c d : Cell, c.x = d.x → c.y = d.y → c.z = d.z → c = d := fun c d => by
      intro x y z; ext <;> assumption
    cases i <;> simp only [Home] at h <;> refine mk _ _ ?_ f ?_ <;> simp only [St.pos]
    all_goals
      first
      | exact h.1
      | exact h.2
      | exact bit_of h.1
      | exact bit_of h.2
      | (rw [← hb]; exact bit_of h.1)
      | (rw [← hd]; exact bit_of h.1)
      | rfl
      | (obtain ⟨_, _, h⟩ := h
         exact bit_of (by rcases h with h | h
                          · first | exact .inl h | exact .inr h
                          · first | exact .inr h.1 | exact .inl h.1))
  refine ⟨s, same, ?_⟩
  rw [same] at home free
  have nx : ∀ b : Bool, b = true → val b - 0 = 1 := by intro b h; rw [h]; rfl
  have tie : ∀ b c : Bool, ¬ (val b - val c ≠ 0) → c = b := fun b c h => by
    revert h; cases b <;> cases c <;> simp [val]
  have pocket : ∀ k (x : Int), x = 2 * G.idx k → ¬ (x - val (s.on k) = 2 * G.idx k) →
      s.on k = true := by
    intro k x e n
    rcases val_cases (s.on k) with ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · exact a
  constructor
  · have h := home .first; exact ⟨h.1, h.2.1⟩
  · have h := home .second; exact ⟨h.1, h.2.1⟩
  · intro z
    obtain ⟨_, _, h | ⟨_, k, e⟩⟩ := home .first
    · simp only [St.pos, z] at h; simp [val] at h
    · refine ⟨k, e, pocket k _ e fun n => free .first (.bar k) (.pocket n ?_)⟩
      simp only [St.pos, z]; rfl
  · intro z
    obtain ⟨_, _, h | ⟨_, k, e⟩⟩ := home .second
    · simp only [St.pos, z] at h; simp [val] at h
    · refine ⟨k, e, pocket k _ e fun n => free .second (.bar k) (.pocket' n ?_)⟩
      simp only [St.pos, z]; rfl
  · intro b
    refine Classical.byContradiction fun n => free .bolt .first (.bolt ?_)
    simp only [St.pos, b, eq_false_of_ne_true n]; rfl
  · intro b
    refine Classical.byContradiction fun n => free .bolt .second (.bolt' ?_)
    have n : s.z2 = true := by revert n; cases s.z2 <;> simp
    simp only [St.pos, b, n]; rfl
  · intro k v o r
    refine Classical.byContradiction fun n => free (.bar k) (.plate v) (.rest (nx _ o) r ?_)
    have n : s.plate v = !G.base k v := by
      revert n; cases s.plate v <;> cases G.base k v <;> simp
    simp only [St.pos, n]; omega
  · exact fun e v o r => tie _ _ fun n => free _ _ (.rise (nx _ o) r n)
  · exact fun e v o r => tie _ _ fun n => free _ _ (.sink (nx _ o) r n)
  · exact fun e o => (tie _ _ fun n => free _ _ (.lift (e := e) (nx _ o) n)).symm
  · exact fun e o => (tie _ _ fun n => free _ _ (.drop (e := e) (nx _ o) n)).symm
  · exact fun e o r => (tie _ _ fun n => free _ _ (.latch (e := e) (nx _ o) r n)).symm
  · intro e o r
    refine Classical.byContradiction fun n =>
      free (.bar (.inr e)) .button (.button (nx _ o) r ?_)
    have n : s.button = true := by revert n; cases s.button <;> simp
    simp only [St.pos, n]; rfl

end Sketch

/-! ### The box -/

/-- All members of `α` and the walls get different numbers, and the walls get the largest one. -/
theorem numbers (α : Type) [l : Listed α] : ∃ f : Option α → Int, (∀ m, 0 ≤ f m) ∧
    (∀ m, f m ≤ f none) ∧ ∀ m m', m ≠ m' → f m + 1 ≤ f m' ∨ f m' + 1 ≤ f m := by
  have h : ∀ a : α, ∃ n : Nat, l.all[n]? = some a := fun a =>
    List.getElem?_of_mem (l.complete a)
  have lt : ∀ a, (h a).choose < l.all.length := fun a =>
    (List.getElem?_eq_some.1 (h a).choose_spec).1
  refine ⟨fun | none => l.all.length | some a => (h a).choose, ?_, ?_, ?_⟩
  · rintro (_ | a) <;> simp only <;> omega
  · rintro (_ | a) <;> simp only
    · omega
    · have := lt a; omega
  · rintro (_ | a) (_ | b) ne
    · exact absurd rfl ne
    · have := lt b; simp only; omega
    · have := lt a; simp only; omega
    · have : (h a).choose ≠ (h b).choose := fun e => ne (by
        have x := (h a).choose_spec
        rw [e, (h b).choose_spec] at x
        exact x.symm)
      simp only; omega

/-- The numbers from `-n` to `n`. -/
def span (n : Nat) : List Int := (List.range (2 * n + 1)).map fun k : Nat => (k : Int) - n

theorem mem_span {n : Nat} {x : Int} : x ∈ span n ↔ -(n : Int) ≤ x ∧ x ≤ n := by
  simp only [span, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, h, rfl⟩; omega
  · intro h
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x + n by omega)
    exact ⟨k, by omega, by omega⟩

open Classical in
/-- All tests of a table of contacts, as a list. -/
noncomputable def allTests [l : Listed I] (bad : Option I → Option I → Int → Int → Prop) (n : Nat) :
    List (Test I) :=
  ((none :: l.all.map some).bind fun i => (none :: l.all.map some).bind fun j =>
    (span n).bind fun x => (span n).map fun z => (⟨i, j, x, z⟩ : Test I)).filter
      fun t => decide (bad t.i t.j t.dx t.dz)

theorem mem_allTests [l : Listed I] {bad : Option I → Option I → Int → Int → Prop} {n : Nat}
    {t : Test I} : t ∈ allTests bad n ↔ bad t.i t.j t.dx t.dz ∧
      (-(n : Int) ≤ t.dx ∧ t.dx ≤ n) ∧ -(n : Int) ≤ t.dz ∧ t.dz ≤ n := by
  have all : ∀ i : Option I, i ∈ none :: l.all.map some := by
    rintro (_ | i)
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (l.complete i))
  simp only [allTests, List.mem_filter, decide_eq_true_eq, List.mem_bind, List.mem_map]
  constructor
  · rintro ⟨⟨i, _, j, _, x, hx, z, hz, rfl⟩, b⟩
    exact ⟨b, mem_span.1 hx, mem_span.1 hz⟩
  · rintro ⟨b, hx, hz⟩
    exact ⟨⟨t.i, all _, t.j, all _, t.dx, mem_span.2 hx, t.dz, mem_span.2 hz, rfl⟩, b⟩

namespace Sketch
variable (G : Sketch V P E)

/-- The plan of the box. -/
noncomputable def plan [Listed (Part V P E)] : Plan (Part V P E) where
  num := (numbers (Part V P E)).choose
  size := ((2 * G.top + 2 : Nat) : Int)
  tests := allTests G.Bad (2 * G.top + 2)
  low := (numbers (Part V P E)).choose_spec.1
  last := (numbers (Part V P E)).choose_spec.2.1
  apart := (numbers (Part V P E)).choose_spec.2.2
  pos := by omega
  short t h := by have := (mem_allTests.1 h).2; omega

/-- The box. All its parts are blocks made of cubes. The lever holds `lift` and `drop`. -/
noncomputable def box [Listed (Part V P E)] (lever latch : Bool) : Box (Part V P E) where
  wall := G.plan.wall
  body i := G.plan.shape (some i)
  lever := if lever then some (.lift, .drop) else none
  latch := if latch then some (.latch, .button) else none

variable {G}

theorem hit_iff [Listed (Part V P E)] {i j : Option (Part V P E)} {x z : Int} :
    G.plan.Hit i j x z ↔ G.Bad i j x z ∧ G.plan.Near x z := by
  unfold Plan.Hit Plan.Near
  show _ ∈ allTests _ _ ↔ _
  rw [mem_allTests]
  simp only [plan, and_assoc]

theorem Home.near {i : Part V P E} {x z : Int} (h : G.Home i x z) :
    0 ≤ x ∧ x ≤ 2 * G.top + 1 ∧ 0 ≤ z ∧ z ≤ 1 := by
  cases i <;> simp only [Home] at h <;> omega

/-- The blocks collide exactly when the table says so. -/
theorem clear_iff [Listed (Part V P E)] {lever latch : Bool} {a : Part V P E → Cell}
    (flat : ∀ i, (a i).y = 0) (near : ∀ i, G.plan.Near (a i).x (a i).z) :
    (G.box lever latch).Clear a ↔ G.Legal a := by
  have size : G.plan.size = 2 * G.top + 2 := by simp [plan]
  have eq : ∀ i, a i = ⟨(a i).x, 0, (a i).z⟩ := fun i => by ext <;> simp [flat i]
  have home : ∀ i, ¬ Meet (G.box lever latch).wall (((G.box lever latch).body i).at (a i)) ↔
      G.Home i (a i).x (a i).z := by
    intro i
    show ¬ Meet G.plan.wall ((G.plan.shape (some i)).at (a i)) ↔ _
    rw [eq i, Plan.wall_iff _ (near i), hit_iff, hit_iff]
    constructor
    · intro h
      exact Classical.byContradiction fun n => h (.inr ⟨.home n, near i⟩)
    · rintro h (⟨b, _⟩ | ⟨b, _⟩)
      · cases b
      · cases b with | home n => exact n h
  have pair : ∀ i j, i ≠ j →
      (Meet (((G.box lever latch).body i).at (a i)) (((G.box lever latch).body j).at (a j)) ↔
        G.plan.Hit (some i) (some j) ((a i).x - (a j).x) ((a i).z - (a j).z) ∨
        G.plan.Hit (some j) (some i) ((a j).x - (a i).x) ((a j).z - (a i).z)) := by
    intro i j ne
    have k := G.plan.meet_iff (m := some i) (m' := some j) (fun e => ne (Option.some.inj e))
      (near i) (near j)
    rw [← eq i, ← eq j] at k
    exact k
  constructor
  · intro ⟨w, p⟩
    have hm := fun i => (home i).1 (w i)
    refine ⟨hm, fun i j b => ?_⟩
    have ne : i ≠ j := by rintro rfl; cases b
    refine p i j ne ((pair i j ne).2 (.inl (hit_iff.2 ⟨b, ?_⟩)))
    have h1 := (hm i).near
    have h2 := (hm j).near
    unfold Plan.Near
    omega
  · intro ⟨h, f⟩
    refine ⟨fun i => (home i).2 (h i), fun i j ne m => ?_⟩
    rcases (pair i j ne).1 m with m | m
    · exact f _ _ (hit_iff.1 m).1
    · exact f _ _ (hit_iff.1 m).1

theorem Good.near [Listed (Part V P E)] {s : St V P E} (g : G.Good s) (i) :
    (s.pos i).y = 0 ∧ G.plan.Near (s.pos i).x (s.pos i).z := by
  have h := (g.legal.1 i).near
  refine ⟨by cases i <;> rfl, ?_⟩
  have size : G.plan.size = 2 * G.top + 2 := by simp [plan]
  unfold Plan.Near; omega

theorem Good.clear [Listed (Part V P E)] {lever latch : Bool} {s : St V P E} (g : G.Good s) :
    (G.box lever latch).Clear s.pos :=
  (clear_iff (fun i => (g.near i).1) fun i => (g.near i).2).2 g.legal

/-- A push leads from a good arrangement to a good one. -/
theorem push_good [Listed (Part V P E)] {lever latch : Bool} {s : St V P E} (g : G.Good s)
    {b w t} (h : (G.box lever latch).Push s.pos b w t) :
    ∃ s' : St V P E, b = s'.pos ∧ G.Good s' := by
  have size : G.plan.size = 2 * G.top + 2 := by simp [plan]
  have near := fun i => (g.legal.1 i).near
  have flat := fun i => (g.near i).1
  by_cases y : w = .y ∧ ∃ i, t i ≠ 0
  · obtain ⟨rfl, i, ne⟩ := y
    exfalso
    refine h.after.wall i ?_
    have e : b i = ⟨(s.pos i).x, t i, (s.pos i).z⟩ := by
      rw [h.goes i]; simp only [Axis.go]; ext <;> simp [flat i]
    rw [e]
    exact G.plan.wall_stops (g.near i).2 (by have := h.small i; omega)
  · have key : ∀ i, (b i).y = 0 ∧ G.plan.Near (b i).x (b i).z := by
      intro i
      have n := near i
      have f := flat i
      have sm := h.small i
      rw [h.goes i]
      unfold Plan.Near
      cases w <;> simp only [Axis.go]
      · omega
      · have : t i = 0 := Classical.byContradiction fun n => y ⟨rfl, i, n⟩
        omega
      · omega
    exact exists_state (fun i => (key i).1)
      ((clear_iff (fun i => (key i).1) fun i => (key i).2).1 h.after)

end Sketch

variable {P V I J E : Type}
namespace Sketch
variable {G : Sketch V P E} [Listed (Part V P E)] {lever latch : Bool}

/-! ### One push changes the position only along a move -/

theorem has_bar {s : St V P E} (g : G.Good s) : ∃ k, s.on k = true := by
  cases h : s.bolt
  · obtain ⟨k, _, o⟩ := g.s2 (g.b2 h); exact ⟨k, o⟩
  · obtain ⟨k, _, o⟩ := g.s1 (g.b1 h); exact ⟨k, o⟩

/-- What the puzzle must fulfil for this box. -/
structure Suits (G : Sketch V P E) (lever latch : Bool) : Prop where
  way : lever = true ∨ ∀ e, (∀ v, ¬ G.Sinks e v) ∨ (∀ v, ¬ G.Rises e v) ∧ ¬ G.one e
  latch : latch = true ∨ ∀ e, ¬ G.one e

/-- The ends of the lever stand against each other. -/
def Tied (lever : Bool) (s : St V P E) : Prop := lever = true → s.drop = !s.lift

theorem by_lift {s : St V P E} (g : G.Good s) (tied : Tied lever s) {e}
    (o : s.on (.inr e) = true) (h : lever = true ∨ ∀ v, ¬ G.Sinks e v) :
    s.plate = if s.lift then G.high (G.dst e) else G.high (G.src e) := by
  funext v
  have a := g.rest _ v o
  have b := g.rise e v o
  have c := g.sink e v o
  rw [g.lift e o] at b
  rw [g.drop e o] at c
  simp only [Rests, base, Rises, Sinks] at a b c h
  suffices k : s.plate v = if s.lift then G.high (G.dst e) v else G.high (G.src e) v by
    rw [k]; cases s.lift <;> rfl
  rcases h with h | h
  · rw [tied h] at c
    revert a b c
    cases G.high (G.src e) v <;> cases G.high (G.dst e) v <;> cases s.lift <;> simp
  · have h := h v
    revert a b h
    cases G.high (G.src e) v <;> cases G.high (G.dst e) v <;> cases s.lift <;> simp

theorem by_drop {s : St V P E} (g : G.Good s) {e}
    (o : s.on (.inr e) = true) (h : ∀ v, ¬ G.Rises e v) :
    s.plate = if s.drop then G.high (G.src e) else G.high (G.dst e) := by
  funext v
  have a := g.rest _ v o
  have c := g.sink e v o
  rw [g.drop e o] at c
  have h := h v
  simp only [Rests, base, Rises, Sinks] at a c h
  suffices k : s.plate v = if s.drop then G.high (G.src e) v else G.high (G.dst e) v by
    rw [k]; cases s.drop <;> rfl
  revert a c h
  cases G.high (G.src e) v <;> cases G.high (G.dst e) v <;> cases s.drop <;> simp

/-- Every good arrangement shows a position. -/
theorem shows {s : St V P E} (u : G.Suits lever latch) (g : G.Good s) (tied : Tied lever s) :
    ∃ p, s.plate = G.high p := by
  obtain ⟨k | e, o⟩ := has_bar g
  · exact ⟨k, funext fun v => g.rest _ v o trivial⟩
  · have one : (lever = true ∨ ∀ v, ¬ G.Sinks e v) ∨ ∀ v, ¬ G.Rises e v := by
      rcases u.way with h | h
      · exact .inl (.inl h)
      · rcases h e with h | h
        · exact .inl (.inr h)
        · exact .inr h.1
    rcases one with h | h
    · have := by_lift g tied o h
      cases l : s.lift <;> rw [l] at this
      · exact ⟨_, this⟩
      · exact ⟨_, this⟩
    · have := by_drop g o h
      cases l : s.drop <;> rw [l] at this
      · exact ⟨_, this⟩
      · exact ⟨_, this⟩

theorem step_sound {s s' : St V P E} (u : G.Suits lever latch) (g : G.Good s) (g' : G.Good s')
    (c : Tied lever s) (c' : Tied lever s') {w t} (h : (G.box lever latch).Push s.pos s'.pos w t)
    (ne : s'.plate ≠ s.plate) : ∃ e, (s.plate = G.high (G.src e) ∧ s'.plate = G.high (G.dst e)) ∨
      (¬ G.one e ∧ s.plate = G.high (G.dst e) ∧ s'.plate = G.high (G.src e)) := by
  have up : w = .z := by
    refine Classical.byContradiction fun n => ne (funext fun v => ?_)
    have e := congrArg Cell.z (h.goes (.plate v))
    cases w
    · exact val_inj e
    · exact val_inj e
    · exact absurd rfl n
  subst up
  have on : s'.on = s.on := funext fun k => val_inj (congrArg Cell.x (h.goes (.bar k)))
  obtain ⟨k | e, o⟩ := has_bar g
  · exact absurd (funext fun v => (g'.rest (.inl k) v (on ▸ o) trivial).trans
      (g.rest (.inl k) v o trivial).symm) ne
  have o' : s'.on (.inr e) = true := on ▸ o
  refine ⟨e, ?_⟩
  have one : (lever = true ∨ ∀ v, ¬ G.Sinks e v) ∨ (∀ v, ¬ G.Rises e v) ∧ ¬ G.one e := by
    rcases u.way with h | h
    · exact .inl (.inl h)
    · exact (h e).imp .inr id
  rcases one with k | ⟨k, no⟩
  · have a := by_lift g c o k
    have a' := by_lift g' c' o' k
    cases l : s.lift <;> cases l' : s'.lift <;> rw [l] at a <;> rw [l'] at a'
    · exact absurd (a'.trans a.symm) ne
    · exact .inl ⟨a, a'⟩
    · refine .inr ⟨fun one => ?_, a, a'⟩
      have y : latch = true := u.latch.resolve_right fun n => n e one
      have m := g.latch e o one
      have m' := g'.latch e o' one
      rw [g.lift e o, l] at m
      rw [g'.lift e o', l'] at m'
      have z := congrArg Cell.z (h.goes .latch)
      simp only [St.pos, Axis.go, ← m, ← m', val] at z
      have b := (h.held .latch .button (by simp [box, y]) rfl (by simp at z; omega)).1
      simp only [St.pos, g.button e o one, val] at b
      simp at b
    · exact absurd (a'.trans a.symm) ne
  · have a := by_drop g o k
    have a' := by_drop g' o' k
    cases l : s.drop <;> cases l' : s'.drop <;> rw [l] at a <;> rw [l'] at a'
    · exact absurd (a'.trans a.symm) ne
    · exact .inr ⟨no, a, a'⟩
    · exact .inl ⟨a, a'⟩
    · exact absurd (a'.trans a.symm) ne

/-- The lever keeps its ends tied. -/
theorem keeps_tied {s s' : St V P E} (c : Tied lever s) {w t}
    (h : (G.box lever latch).Push s.pos s'.pos w t) : Tied lever s' := by
  intro y
  have c := c y
  have a := congrArg Cell.z (h.goes .lift)
  have b := congrArg Cell.z (h.goes .drop)
  have k := h.tied .lift .drop (by simp [box, y])
  rw [show (s'.pos .lift).z = val s'.lift from rfl] at a
  rw [show (s'.pos .drop).z = val s'.drop from rfl] at b
  have inv : val s'.lift + val s'.drop = val s.lift + val s.drop := by
    cases w <;> simp only [Axis.go, St.pos] at a b
    · omega
    · omega
    · have := k rfl; omega
  rw [c] at inv
  revert inv
  cases s.lift <;> cases s'.lift <;> cases s'.drop <;> simp [val]

/-! ### Pushes that exist -/

theorem hop_x {s s' : St V P E} (g : G.Good s) (g' : G.Good s')
    (hz : ∀ i, (s'.pos i).z = (s.pos i).z)
    (hx : (∀ i, 0 ≤ (s'.pos i).x - (s.pos i).x ∧ (s'.pos i).x - (s.pos i).x ≤ 1) ∨
      ∀ i, -1 ≤ (s'.pos i).x - (s.pos i).x ∧ (s'.pos i).x - (s.pos i).x ≤ 0) :
    (G.box lever latch).Push s.pos s'.pos .x fun i => (s'.pos i).x - (s.pos i).x where
  small i := by rcases hx with h | h <;> have := h i <;> omega
  goes i := by
    have a := (g.near i).1
    have b := (g'.near i).1
    have := hz i
    simp only [Axis.go]
    ext <;> simp only <;> omega
  before := g.clear
  after := g'.clear
  way := by
    rcases hx with h | h
    · exact .inl fun i => (h i).1
    · exact .inr (.inl fun i => (h i).2)
  between i j hi hj := by
    exfalso
    rcases hx with h | h
    · have := h j; omega
    · have := h i; omega
  tied _ _ _ h := by cases h
  held _ _ _ h := by cases h

theorem hop_z {s s' : St V P E} (g : G.Good s) (g' : G.Good s')
    (hx : ∀ i, (s'.pos i).x = (s.pos i).x)
    (way : (∀ i, 0 ≤ (s'.pos i).z - (s.pos i).z) ∨ (∀ i, (s'.pos i).z - (s.pos i).z ≤ 0) ∨
      (lever = true ∧ s'.lift ≠ s.lift ∧
        ∀ i j, (s'.pos i).z - (s.pos i).z = 1 → (s'.pos j).z - (s.pos j).z = -1 →
          (∀ x z, ¬ G.Bad (some i) (some j) x z) ∧ ∀ x z, ¬ G.Bad (some j) (some i) x z))
    (tied : lever = true → val s'.lift + val s'.drop = val s.lift + val s.drop)
    (held : s.latch = true → s'.latch = false → s.button = true ∧ s'.button = true) :
    (G.box lever latch).Push s.pos s'.pos .z fun i => (s'.pos i).z - (s.pos i).z where
  small i := by
    have := (g.legal.1 i).near
    have := (g'.legal.1 i).near
    omega
  goes i := by
    have a := (g.near i).1
    have b := (g'.near i).1
    have := hx i
    simp only [Axis.go]
    ext <;> simp only <;> omega
  before := g.clear
  after := g'.clear
  way := by
    refine way.imp id (.imp id ?_)
    rintro ⟨h, n, _⟩
    refine ⟨.lift, .drop, by simp [box, h], rfl, ?_⟩
    show val s'.lift - val s.lift ≠ 0
    exact fun e => n (val_inj (by omega))
  between i j hi hj := by
    rcases way with h | h | ⟨_, _, h⟩
    · have := h j; omega
    · have := h i; omega
    · have ⟨n1, n2⟩ := h i j hi hj
      have ne : i ≠ j := by rintro rfl; omega
      have k := G.plan.meet_iff (m := some i) (m' := some j) (fun e => ne (Option.some.inj e))
        (g'.near i).2 (g.near j).2
      have e1 : s'.pos i = ⟨(s'.pos i).x, 0, (s'.pos i).z⟩ := by ext <;> simp [(g'.near i).1]
      have e2 : s.pos j = ⟨(s.pos j).x, 0, (s.pos j).z⟩ := by ext <;> simp [(g.near j).1]
      rw [← e1, ← e2] at k
      intro m
      rcases k.1 m with m | m
      · exact n1 _ _ (hit_iff.1 m).1
      · exact n2 _ _ (hit_iff.1 m).1
  tied a b e _ := by
    have l : lever = true := by revert e; cases lever <;> simp [box]
    have := tied l
    simp only [box, l, if_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    show val s'.lift - val s.lift + (val s'.drop - val s.drop) = 0
    omega
  held a b e _ h := by
    have l : latch = true := by revert e; cases latch <;> simp [box]
    simp only [box, l, if_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have h : val s'.latch - val s.latch = -1 := h
    have x : s.latch = true ∧ s'.latch = false := by
      revert h; cases s.latch <;> cases s'.latch <;> simp [val]
    have y := held x.1 x.2
    show val s.button = 1 ∧ val s'.button - val s.button = 0
    rw [y.1, y.2]; exact ⟨rfl, rfl⟩

end Sketch

theorem val_up {a b : Bool} (h : a = true → b = true) : 0 ≤ val b - val a ∧ val b - val a ≤ 1 := by
  revert h; cases a <;> cases b <;> simp [val]

theorem val_down {a b : Bool} (h : b = true → a = true) :
    -1 ≤ val b - val a ∧ val b - val a ≤ 0 := by
  revert h; cases a <;> cases b <;> simp [val]

theorem val_self (a : Bool) : val a - val a = 0 := by omega

namespace Sketch

/-- One push between two arrangements. -/
def Hop (G : Sketch V P E) [Listed (Part V P E)] (lever latch : Bool) (s s' : St V P E) : Prop :=
  ∃ w t, (G.box lever latch).Push s.pos s'.pos w t

/-- Pushes that the player does not see. -/
inductive Hush (G : Sketch V P E) [Listed (Part V P E)] (lever latch : Bool) (s : St V P E) :
    St V P E → Prop
  | stay : Hush G lever latch s s
  | step {a b} : Hush G lever latch s a → Hop G lever latch a b → b.plate = a.plate →
      Hush G lever latch s b

variable {G : Sketch V P E} [Listed (Part V P E)] {lever latch : Bool}

theorem Hush.trans {a b c : St V P E} (p : Hush G lever latch a b) (q : Hush G lever latch b c) :
    Hush G lever latch a c := by
  induction q with
  | stay => exact p
  | step _ h e ih => exact .step ih h e

theorem Hush.one {a b : St V P E} (h : Hop G lever latch a b) (e : b.plate = a.plate) :
    Hush G lever latch a b := .step .stay h e

/-- Bars go in or out, a slider goes along its lane. -/
theorem side {s : St V P E} (g : G.Good s) {on : P ⊕ E → Bool} {x1 x2 : Int}
    (g' : G.Good { s with on := on, x1 := x1, x2 := x2 })
    (h : ((∀ k, s.on k = true → on k = true) ∧ (x1 = s.x1 ∨ x1 = s.x1 + 1) ∧
        (x2 = s.x2 ∨ x2 = s.x2 + 1)) ∨
      (∀ k, on k = true → s.on k = true) ∧ (x1 = s.x1 ∨ x1 = s.x1 - 1) ∧
        (x2 = s.x2 ∨ x2 = s.x2 - 1)) :
    Hush G lever latch s { s with on := on, x1 := x1, x2 := x2 } := by
  refine .one ⟨_, _, hop_x g g' (fun i => by cases i <;> rfl) ?_⟩ rfl
  rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · left
    intro i
    cases i <;> simp only [St.pos] <;> first | exact val_up (h _) | omega
  · right
    intro i
    cases i <;> simp only [St.pos] <;> first | exact val_down (h _) | omega

/-- The second slider goes along its lane. -/
theorem lane2 : ∀ (n : Nat) (s : St V P E) (y : Int), G.Good s → s.z2 = true → 0 ≤ y →
    y ≤ 2 * G.top → (y - s.x2 = n ∨ s.x2 - y = n) →
    G.Good { s with x2 := y } ∧ Hush G lever latch s { s with x2 := y }
  | 0, s, y, g, _, _, _, h => by
    have : y = s.x2 := by omega
    subst this; exact ⟨g, .stay⟩
  | n + 1, s, y, g, z, h0, h1, h => by
    have ok : ∀ x, 0 ≤ x → x ≤ 2 * (G.top : Int) → G.Good { s with x2 := x } := fun x a b =>
      { g with r2 := ⟨a, b⟩, s2 := fun e => absurd (z.symm.trans e) (by simp) }
    have r := g.r2
    refine ⟨ok y h0 h1, ?_⟩
    rcases h with h | h
    · have g1 := ok (s.x2 + 1) (by omega) (by omega)
      exact (side g (on := s.on) (x1 := s.x1) g1 (.inl ⟨fun _ h => h, .inl rfl, .inr rfl⟩)).trans
        (lane2 n _ y g1 z h0 h1 (.inl (by simp only; omega))).2
    · have g1 := ok (s.x2 - 1) (by omega) (by omega)
      exact (side g (on := s.on) (x1 := s.x1) g1 (.inr ⟨fun _ h => h, .inl rfl, .inr rfl⟩)).trans
        (lane2 n _ y g1 z h0 h1 (.inr (by simp only; omega))).2

theorem lane1 : ∀ (n : Nat) (s : St V P E) (y : Int), G.Good s → s.z1 = false → 0 ≤ y →
    y ≤ 2 * G.top → (y - s.x1 = n ∨ s.x1 - y = n) →
    G.Good { s with x1 := y } ∧ Hush G lever latch s { s with x1 := y }
  | 0, s, y, g, _, _, _, h => by
    have : y = s.x1 := by omega
    subst this; exact ⟨g, .stay⟩
  | n + 1, s, y, g, z, h0, h1, h => by
    have ok : ∀ x, 0 ≤ x → x ≤ 2 * (G.top : Int) → G.Good { s with x1 := x } := fun x a b =>
      { g with r1 := ⟨a, b⟩, s1 := fun e => absurd (z.symm.trans e) (by simp) }
    have r := g.r1
    refine ⟨ok y h0 h1, ?_⟩
    rcases h with h | h
    · have g1 := ok (s.x1 + 1) (by omega) (by omega)
      exact (side g (on := s.on) (x2 := s.x2) g1 (.inl ⟨fun _ h => h, .inr rfl, .inl rfl⟩)).trans
        (lane1 n _ y g1 z h0 h1 (.inl (by simp only; omega))).2
    · have g1 := ok (s.x1 - 1) (by omega) (by omega)
      exact (side g (on := s.on) (x2 := s.x2) g1 (.inr ⟨fun _ h => h, .inr rfl, .inl rfl⟩)).trans
        (lane1 n _ y g1 z h0 h1 (.inr (by simp only; omega))).2

/-- Parts that the player does not see go up. -/
theorem rise {s : St V P E} (g : G.Good s) {up down lift drop button bolt z1 z2}
    (g' : G.Good { s with up := up, down := down, lift := lift, drop := drop, button := button,
                          bolt := bolt, z1 := z1, z2 := z2 })
    (hu : ∀ e, s.up e = true → up e = true) (hd : ∀ e, s.down e = true → down e = true)
    (hl : s.lift = true → lift = true) (hr : s.drop = true → drop = true)
    (ht : lever = true → s.lift = lift ∧ s.drop = drop)
    (hb : s.button = true → button = true) (ho : s.bolt = true → bolt = true)
    (h1 : s.z1 = true → z1 = true) (h2 : s.z2 = true → z2 = true) :
    Hush G lever latch s { s with up := up, down := down, lift := lift, drop := drop,
                                  button := button, bolt := bolt, z1 := z1, z2 := z2 } := by
  refine .one ⟨_, _, hop_z g g' (fun i => by cases i <;> rfl) (.inl fun i => ?_)
    (fun h => by rw [(ht h).1, (ht h).2]) (fun a b => absurd (a.symm.trans b) (by simp))⟩ rfl
  cases i <;> simp only [St.pos] <;>
    first
    | omega
    | exact (val_up (hu _)).1
    | exact (val_up (hd _)).1
    | exact (val_up hl).1
    | exact (val_up hr).1
    | exact (val_up hb).1
    | exact (val_up ho).1
    | exact (val_up h1).1
    | exact (val_up h2).1

/-- Parts that the player does not see go down. -/
theorem sink {s : St V P E} (g : G.Good s) {up down lift drop latch' button bolt z1 z2}
    (g' : G.Good { s with up := up, down := down, lift := lift, drop := drop, latch := latch',
                          button := button, bolt := bolt, z1 := z1, z2 := z2 })
    (hu : ∀ e, up e = true → s.up e = true) (hd : ∀ e, down e = true → s.down e = true)
    (hl : lift = true → s.lift = true) (hr : drop = true → s.drop = true)
    (ht : lever = true → s.lift = lift ∧ s.drop = drop)
    (hb : button = true → s.button = true) (ho : bolt = true → s.bolt = true)
    (h1 : z1 = true → s.z1 = true) (h2 : z2 = true → s.z2 = true)
    (hk : latch' = s.latch ∨ latch' = false ∧ s.button = true ∧ button = true) :
    Hush G lever latch s { s with up := up, down := down, lift := lift, drop := drop,
                                  latch := latch', button := button, bolt := bolt,
                                  z1 := z1, z2 := z2 } := by
  have ha : latch' = true → s.latch = true := by
    rcases hk with h | ⟨h, _⟩
    · rw [h]; exact id
    · rw [h]; exact fun h => by cases h
  refine .one ⟨_, _, hop_z g g' (fun i => by cases i <;> rfl) (.inr (.inl fun i => ?_))
    (fun h => by rw [(ht h).1, (ht h).2]) (fun a b => ?_)⟩ rfl
  · cases i <;> simp only [St.pos] <;>
      first
      | omega
      | exact (val_down (hu _)).2
      | exact (val_down (hd _)).2
      | exact (val_down hl).2
      | exact (val_down hr).2
      | exact (val_down ha).2
      | exact (val_down hb).2
      | exact (val_down ho).2
      | exact (val_down h1).2
      | exact (val_down h2).2
  · rcases hk with h | ⟨_, h⟩
    · exact absurd ((a.symm.trans h.symm).trans b) (by simp)
    · exact h

/-- The place of the pocket of a bar. -/
def spot (G : Sketch V P E) (k : P ⊕ E) : Int := 2 * G.idx k

theorem spot_in (k : P ⊕ E) : 0 ≤ G.spot k ∧ G.spot k ≤ 2 * G.top := by
  have := G.idx_lt k
  unfold spot; omega

theorem distance (x y : Int) : ∃ n : Nat, y - x = n ∨ x - y = n :=
  ⟨(y - x).natAbs, by omega⟩

/-- The second slider goes into the pocket of the bar `k`. -/
theorem enter2 {s : St V P E} (g : G.Good s) (b : s.bolt = true) {k} (o : s.on k = true) :
    G.Good { s with x2 := G.spot k, z2 := false } ∧
      Hush G lever latch s { s with x2 := G.spot k, z2 := false } := by
  have g1 : G.Good { s with z2 := true } :=
    { g with s2 := fun e => (by cases e), b2 := fun e => absurd (b.symm.trans e) (by simp) }
  have h1 : Hush G lever latch s { s with z2 := true } :=
    rise g g1 (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) id id id fun _ => rfl
  obtain ⟨n, hn⟩ := distance s.x2 (G.spot k)
  obtain ⟨g2, h2⟩ := lane2 (lever := lever) (latch := latch) n _ _ g1 rfl (spot_in k).1
    (spot_in k).2 hn
  have g3 : G.Good { s with x2 := G.spot k, z2 := false } :=
    { g2 with s2 := fun _ => ⟨k, rfl, o⟩, b2 := fun _ => rfl }
  exact ⟨g3, (h1.trans h2).trans (sink g2 g3 (fun _ h => h) (fun _ h => h) id id
    (fun _ => ⟨rfl, rfl⟩) id id id (fun _ => rfl) (.inl rfl))⟩

theorem enter1 {s : St V P E} (g : G.Good s) (b : s.bolt = false) {k} (o : s.on k = true) :
    G.Good { s with x1 := G.spot k, z1 := true } ∧
      Hush G lever latch s { s with x1 := G.spot k, z1 := true } := by
  have g1 : G.Good { s with z1 := false } :=
    { g with s1 := fun e => (by cases e), b1 := fun e => absurd (b.symm.trans e) (by simp) }
  have h1 : Hush G lever latch s { s with z1 := false } :=
    sink g g1 (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) id id
      (fun h => by cases h) id (.inl rfl)
  obtain ⟨n, hn⟩ := distance s.x1 (G.spot k)
  obtain ⟨g2, h2⟩ := lane1 (lever := lever) (latch := latch) n _ _ g1 rfl (spot_in k).1
    (spot_in k).2 hn
  have g3 : G.Good { s with x1 := G.spot k, z1 := true } :=
    { g2 with s1 := fun _ => ⟨k, rfl, o⟩, b1 := fun _ => rfl }
  exact ⟨g3, (h1.trans h2).trans (rise g2 g3 (fun _ h => h) (fun _ h => h) id id
    (fun _ => ⟨rfl, rfl⟩) id id (fun _ => rfl) id)⟩

/-- Both sliders go into the pocket of `k`. -/
theorem settle {s : St V P E} (g : G.Good s) {k} (o : s.on k = true) :
    G.Good { s with x1 := G.spot k, z1 := true, x2 := G.spot k, z2 := false, bolt := true } ∧
      Hush G lever latch s
        { s with x1 := G.spot k, z1 := true, x2 := G.spot k, z2 := false, bolt := true } := by
  have low : ∃ x2 z2 b, G.Good { s with x2 := x2, z2 := z2, bolt := b } ∧ b = false ∧
      Hush G lever latch s { s with x2 := x2, z2 := z2, bolt := b } := by
    cases b : s.bolt
    · refine ⟨s.x2, s.z2, s.bolt, g, b, .stay⟩
    · obtain ⟨g1, h1⟩ := enter2 (lever := lever) (latch := latch) g b o
      have g2 : G.Good { s with x2 := G.spot k, z2 := false, bolt := false } :=
        { g1 with b1 := fun e => (by cases e), b2 := fun _ => rfl }
      exact ⟨_, _, _, g2, rfl, h1.trans (sink g1 g2 (fun _ h => h) (fun _ h => h) id id
        (fun _ => ⟨rfl, rfl⟩) id (fun h => by cases h) id id (.inl rfl))⟩
  obtain ⟨x2, z2, b, g1, rfl, h1⟩ := low
  obtain ⟨g2, h2⟩ := enter1 (lever := lever) (latch := latch) g1 rfl (k := k) o
  have g3 : G.Good { s with x1 := G.spot k, z1 := true, x2 := x2, z2 := z2, bolt := true } :=
    { g2 with b1 := fun _ => rfl, b2 := fun e => by cases e }
  have h3 := rise (lever := lever) (latch := latch) g2 g3 (fun _ h => h) (fun _ h => h) id id
    (fun _ => ⟨rfl, rfl⟩) id (fun _ => rfl) id id
  obtain ⟨g4, h4⟩ := enter2 (lever := lever) (latch := latch) g3 rfl (k := k) o
  exact ⟨g4, ((h1.trans h2).trans h3).trans h4⟩

open Classical in
/-- Only the bar `k` is in. -/
noncomputable def only (k : P ⊕ E) : P ⊕ E → Bool := fun k' => decide (k' = k)

theorem only_iff {k k' : P ⊕ E} : only k k' = true ↔ k' = k := by simp [only]

/-- The arrangement in which everything rests in the position `p`. -/
noncomputable def home (G : Sketch V P E) (p : P) : St V P E where
  plate := G.high p
  on := only (.inl p)
  up _ := false
  down _ := false
  lift := false
  drop := true
  latch := false
  button := false
  bolt := true
  x1 := G.spot (.inl p)
  z1 := true
  x2 := G.spot (.inl p)
  z2 := false

theorem home_good (p : P) : G.Good (G.home p) := by
  have no : ∀ e : E, ¬ only (Sum.inl p : P ⊕ E) (.inr e) = true := fun e h => by
    cases only_iff.1 h
  exact
    { r1 := spot_in _
      r2 := spot_in _
      s1 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
      s2 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
      b1 := fun _ => rfl
      b2 := fun _ => rfl
      rest := fun k v o _ => by cases only_iff.1 o; rfl
      rise := fun e _ o => absurd o (no e)
      sink := fun e _ o => absurd o (no e)
      lift := fun e o => absurd o (no e)
      drop := fun e o => absurd o (no e)
      latch := fun e o => absurd o (no e)
      button := fun e o => absurd o (no e) }

end Sketch

variable {P V I J E : Type}
namespace Sketch
variable {G : Sketch V P E} [Listed (Part V P E)] {lever latch : Bool}

/-- The free lever turns. -/
theorem swing {s : St V P E} (g : G.Good s) (h : lever = true) (l : s.lift = true)
    (d : s.drop = false) (g' : G.Good { s with lift := false, drop := true }) :
    Hush G lever latch s { s with lift := false, drop := true } := by
  have up : ∀ i, (St.pos { s with lift := false, drop := true } i).z - (s.pos i).z = 1 →
      i = .drop := by
    intro i
    cases i <;> simp [St.pos, val, l]
  have down : ∀ i, (St.pos { s with lift := false, drop := true } i).z - (s.pos i).z = -1 →
      i = .lift := by
    intro i
    cases i <;> simp [St.pos, val, d]
  refine .one ⟨_, _, hop_z g g' (fun i => by cases i <;> rfl) (.inr (.inr ⟨h, by simp [l], ?_⟩))
    (fun _ => by rw [l, d]; rfl) (fun a b => absurd (a.symm.trans b) (by simp))⟩ rfl
  intro i j hi hj
  rw [up i hi, down j hj]
  constructor <;> intro x z b <;> cases b

/-- **Everything can be put to rest.** -/
theorem to_home {s : St V P E} (g : G.Good s) (tied : Tied lever s) {p : P}
    (see : s.plate = G.high p) : Hush G lever latch s (G.home p) := by
  have no : ∀ e : E, ¬ only (Sum.inl p : P ⊕ E) (.inr e) = true := fun e h => by
    cases only_iff.1 h
  have g1 : G.Good { s with on := fun k => s.on k || only (.inl p) k } :=
    have back : ∀ e : E, (s.on (.inr e) || only (.inl p) (.inr e)) = true →
        s.on (.inr e) = true := fun e h => by
      rcases Bool.or_eq_true .. ▸ h with h | h
      · exact h
      · exact absurd h (no e)
    { r1 := g.r1
      r2 := g.r2
      s1 := fun z => by obtain ⟨k, e, o⟩ := g.s1 z; exact ⟨k, e, by simp [o]⟩
      s2 := fun z => by obtain ⟨k, e, o⟩ := g.s2 z; exact ⟨k, e, by simp [o]⟩
      b1 := g.b1
      b2 := g.b2
      rest := fun k v o r => by
        rcases Bool.or_eq_true .. ▸ o with o | o
        · exact g.rest k v o r
        · cases only_iff.1 o; exact congrFun see v
      rise := fun e v o => g.rise e v (back e o)
      sink := fun e v o => g.sink e v (back e o)
      lift := fun e o => g.lift e (back e o)
      drop := fun e o => g.drop e (back e o)
      latch := fun e o => g.latch e (back e o)
      button := fun e o => g.button e (back e o) }
  have h1 : Hush G lever latch s _ := side g g1
    (.inl ⟨fun k h => by simp [h], .inl rfl, .inl rfl⟩)
  obtain ⟨g2, h2⟩ := settle (lever := lever) (latch := latch) g1 (k := .inl p)
    (by simp [only_iff.2 rfl])
  -- now every other bar leaves, and the grips are free
  have free : ∀ up down lift drop la bu, G.Good
      { plate := s.plate, on := only (.inl p), up := up, down := down, lift := lift, drop := drop,
        latch := la, button := bu, bolt := true, x1 := G.spot (.inl p), z1 := true,
        x2 := G.spot (.inl p), z2 := false } := fun _ _ _ _ _ _ =>
    { r1 := spot_in _
      r2 := spot_in _
      s1 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
      s2 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
      b1 := fun _ => rfl
      b2 := fun _ => rfl
      rest := fun k v o _ => by cases only_iff.1 o; exact congrFun see v
      rise := fun e _ o => absurd o (no e)
      sink := fun e _ o => absurd o (no e)
      lift := fun e o => absurd o (no e)
      drop := fun e o => absurd o (no e)
      latch := fun e o => absurd o (no e)
      button := fun e o => absurd o (no e) }
  have h3 := side (lever := lever) (latch := latch) g2
    (free s.up s.down s.lift s.drop s.latch s.button)
    (.inr ⟨fun k h => by simp [h], .inl rfl, .inl rfl⟩)
  have h4 := sink (lever := lever) (latch := latch)
    (free s.up s.down s.lift s.drop s.latch s.button)
    (free (fun _ => false) (fun _ => false) s.lift s.drop s.latch s.button)
    (fun _ h => by cases h) (fun _ h => by cases h) id id (fun _ => ⟨rfl, rfl⟩) id id id id
    (.inl rfl)
  have h5 := rise (lever := lever) (latch := latch)
    (free (fun _ => false) (fun _ => false) s.lift s.drop s.latch s.button)
    (free (fun _ => false) (fun _ => false) s.lift s.drop s.latch true)
    (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) id id id
  have h6 := sink (lever := lever) (latch := latch)
    (free (fun _ => false) (fun _ => false) s.lift s.drop s.latch true)
    (free (fun _ => false) (fun _ => false) s.lift s.drop false true)
    (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) id id id id (.inr ⟨rfl, rfl, rfl⟩)
  have h7 := sink (lever := lever) (latch := latch)
    (free (fun _ => false) (fun _ => false) s.lift s.drop false true)
    (free (fun _ => false) (fun _ => false) s.lift s.drop false false)
    (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) id id id
    (.inl rfl)
  have most := ((((h1.trans h2).trans h3).trans h4).trans h5).trans (h6.trans h7)
  refine most.trans ?_
  have goal : G.home p = { G.home p with plate := s.plate } := by rw [see]; rfl
  rw [goal]
  by_cases y : lever = true
  · have t := tied y
    cases l : s.lift
    · rw [l] at t
      rw [show s.drop = true from t]
      exact .stay
    · rw [l] at t
      rw [show s.drop = false from t]
      exact swing (free _ _ _ _ _ _) y rfl rfl (free _ _ _ _ _ _)
  · exact (sink (free _ _ _ _ _ _) (free (fun _ => false) (fun _ => false) false s.drop false false)
      (fun _ h => h) (fun _ h => h) (fun h => by cases h) id (fun h => absurd h y) id id id id
      (.inl rfl)).trans (rise (free _ _ _ _ _ _)
        (free (fun _ => false) (fun _ => false) false true false false)
      (fun _ h => h) (fun _ h => h) id (fun _ => rfl) (fun h => absurd h y) id id id id)

/-- The grip of the move `e` stands up and the other ones don't. -/
noncomputable def grip (e : E) : E → Bool := fun e' => only (.inr e : E ⊕ E) (.inr e')

theorem grip_iff {e e' : E} : grip e e' = true ↔ e' = e := by simp [grip, only]

theorem grip_self (e : E) : grip e e = true := grip_iff.2 rfl

/-- **Every move can be made with one push that the player sees.** -/
theorem make_move (u : G.Suits lever latch) (e : E) : ∃ a b : St V P E,
    Hush G lever latch (G.home (G.src e)) a ∧ a.plate = G.high (G.src e) ∧
    Hop G lever latch a b ∧ b.plate = G.high (G.dst e) := by
  let p := G.src e
  have no : ∀ e : E, ¬ only (Sum.inl p : P ⊕ E) (.inr e) = true := fun e h => by
    cases only_iff.1 h
  have g0 := home_good (G := G) p
  have g1 : G.Good { G.home p with down := grip e } :=
    { g0 with sink := fun e _ o => absurd o (no e), drop := fun e o => absurd o (no e) }
  have h1 : Hush G lever latch _ _ := rise g0 g1 (fun _ h => h) (fun _ h => by cases h) id id
    (fun _ => ⟨rfl, rfl⟩) id id id id
  have good : ∀ (on : P ⊕ E → Bool) (k : P ⊕ E), on k = true →
      (∀ k, on k = true → k = .inl p ∨ k = .inr e) →
      G.Good { G.home p with down := grip e, on := on, x1 := G.spot k, x2 := G.spot k } := by
    intro on k ok only
    have this' : ∀ e', on (.inr e') = true → e' = e := fun e' h => by
      rcases only _ h with h | h
      · cases h
      · exact Sum.inr.inj h
    exact
      { r1 := spot_in _
        r2 := spot_in _
        s1 := fun _ => ⟨_, rfl, ok⟩
        s2 := fun _ => ⟨_, rfl, ok⟩
        b1 := fun _ => rfl
        b2 := fun _ => rfl
        rest := fun k v o _ => by rcases only k o with h | h <;> subst h <;> rfl
        rise := fun e' v o r => by cases this' e' o; exact r.1
        sink := fun e' v o r => by cases this' e' o; exact r.1.trans (grip_self e).symm
        lift := fun e' o => rfl
        drop := fun e' o => by cases this' e' o; exact grip_self e
        latch := fun e' o _ => rfl
        button := fun e' o _ => rfl }
  have g2 := good (fun k => only (.inl p) k || only (.inr e) k) (.inl p)
    (by simp [only_iff.2 rfl]) (fun k h => by simpa [only_iff] using h)
  have h2 : Hush G lever latch _ _ := side g1 g2
    (.inl ⟨fun k h => by
      have h : only (.inl p) k = true := h
      simp [h], .inl rfl, .inl rfl⟩)
  have both : (only (.inl p) (.inr e) || only (.inr e) (.inr e : P ⊕ E)) = true := by
    simp [only_iff.2 rfl]
  obtain ⟨_, h3⟩ := settle (lever := lever) (latch := latch) g2 (k := .inr e) both
  have g3 := good (fun k => only (.inl p) k || only (.inr e) k) (.inr e)
    (by simp [only_iff.2 rfl]) (fun k h => by simpa [only_iff] using h)
  have g4 := good (only (.inr e)) (.inr e) (only_iff.2 rfl) fun k h => .inr (only_iff.1 h)
  have h4 : Hush G lever latch _ _ := side g3 g4
    (.inr ⟨fun k h => by
      have h : only (.inr e) k = true := h
      show (only _ _ || only _ _) = true
      simp [h], .inl rfl, .inl rfl⟩)
  have all := ((h1.trans h2).trans h3).trans h4
  have mine : ∀ e' : E, only (.inr e : P ⊕ E) (.inr e') = true → e' = e := fun e' h =>
    Sum.inr.inj (only_iff.1 h)
  have final : ∀ up down lift drop la, up e = lift → down e = drop → (G.one e → la = lift) →
      (∀ v, G.Rises e v → lift = true) → (∀ v, G.Sinks e v → drop = false) →
      G.Good { G.home p with plate := G.high (G.dst e), on := only (.inr e), up := up,
                             down := down, lift := lift, drop := drop, latch := la,
                             x1 := G.spot (.inr e), x2 := G.spot (.inr e) } := by
    intro up down lift drop la hu hd hl hr hs
    exact
      { r1 := spot_in _
        r2 := spot_in _
        s1 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
        s2 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
        b1 := fun _ => rfl
        b2 := fun _ => rfl
        rest := fun k v o r => by cases only_iff.1 o; exact Eq.symm r
        rise := fun e' v o r => by cases mine e' o; exact r.2.trans ((hu.trans (hr v r)).symm)
        sink := fun e' v o r => by cases mine e' o; exact r.2.trans ((hd.trans (hs v r)).symm)
        lift := fun e' o => by cases mine e' o; exact hu
        drop := fun e' o => by cases mine e' o; exact hd
        latch := fun e' o i => by cases mine e' o; exact hu.trans (hl i).symm
        button := fun e' o _ => rfl }
  have plates : ∀ v, G.high (G.src e) v = G.high (G.dst e) v ∨ G.Rises e v ∨ G.Sinks e v := by
    intro v
    unfold Rises Sinks
    cases G.high (G.src e) v <;> cases G.high (G.dst e) v <;> simp
  have bit : ∀ b : Bool, val b - val false = 1 → b = true := fun b => by
    cases b <;> simp [val]
  have bit' : ∀ b : Bool, val false - val b = -1 → b = true := fun b => by
    cases b <;> simp [val]
  by_cases y : lever = true
  · have g5 := final (grip e) (fun _ => false) true false true (grip_self e) rfl (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨_, _, all, rfl, ⟨_, _, hop_z g4 g5 (fun i => by cases i <;> rfl)
      (.inr (.inr ⟨y, by simp [home], ?_⟩)) (fun _ => rfl) (fun a => by cases a)⟩, rfl⟩
    intro i j hi hj
    have up : (∃ v, i = .plate v ∧ G.Rises e v) ∨ i = .up e ∨ i = .lift ∨ i = .latch := by
      cases i with
      | plate v =>
        have hi : val (G.high (G.dst e) v) - val (G.high (G.src e) v) = 1 := hi
        rcases plates v with h | h | h
        · rw [h] at hi; omega
        · exact .inl ⟨v, rfl, h⟩
        · rw [h.1, h.2] at hi; simp [val] at hi
      | up e' => cases grip_iff.1 (bit _ hi); exact .inr (.inl rfl)
      | lift => exact .inr (.inr (.inl rfl))
      | latch => exact .inr (.inr (.inr rfl))
      | down e' =>
        have hi : val false - val (grip e e') = 1 := hi
        revert hi; cases grip e e' <;> simp [val]
      | drop => simp [St.pos, home, val] at hi
      | _ => simp only [St.pos] at hi; omega
    have down : (∃ v, j = .plate v ∧ G.Sinks e v) ∨ j = .down e ∨ j = .drop := by
      cases j with
      | plate v =>
        have hj : val (G.high (G.dst e) v) - val (G.high (G.src e) v) = -1 := hj
        rcases plates v with h | h | h
        · rw [h] at hj; omega
        · rw [h.1, h.2] at hj; simp [val] at hj
        · exact .inl ⟨v, rfl, h⟩
      | down e' => cases grip_iff.1 (bit' _ hj); exact .inr (.inl rfl)
      | drop => exact .inr (.inr rfl)
      | up e' =>
        have hj : val (grip e e') - val false = -1 := hj
        revert hj; cases grip e e' <;> simp [val]
      | lift => simp [St.pos, home, val] at hj
      | latch => simp [St.pos, home, val] at hj
      | _ => simp only [St.pos] at hj; omega
    have clash : ∀ v, G.Rises e v → ¬ G.Sinks e v := fun v a b => by
      have := a.1.symm.trans b.1; cases this
    rcases up with ⟨v, rfl, r⟩ | rfl | rfl | rfl <;> rcases down with ⟨w, rfl, k⟩ | rfl | rfl <;>
      constructor <;> intro x z b <;> cases b
    · exact clash _ r (by assumption)
    · exact clash _ (by assumption) k
  · have lv := y
    rcases u.way.resolve_left y e with y | ⟨y, one⟩
    · have g5 := final (grip e) (grip e) true true true (grip_self e) (grip_self e) (fun _ => rfl)
        (fun _ _ => rfl) (fun v h => absurd h (y v))
      refine ⟨_, _, all, rfl, ⟨_, _, hop_z g4 g5 (fun i => by cases i <;> rfl)
        (.inl ?_) (fun h => absurd h lv) (fun a => by cases a)⟩, rfl⟩
      intro i
      cases i <;> simp only [St.pos, home] <;>
        first | omega | exact (val_up (fun h => by cases h)).1 | skip
      rename_i v
      refine (val_up fun h => ?_).1
      rcases plates v with k | k | k
      · exact k ▸ h
      · exact k.2
      · exact absurd k (y v)
    · have g5 := final (fun _ => false) (fun _ => false) false false false rfl rfl (fun _ => rfl)
        (fun v h => absurd h (y v)) (fun v h => rfl)
      refine ⟨_, _, all, rfl, ⟨_, _, hop_z g4 g5 (fun i => by cases i <;> rfl)
        (.inr (.inl ?_)) (fun h => absurd h lv) (fun a => by cases a)⟩, rfl⟩
      intro i
      cases i <;> simp only [St.pos, home] <;>
        first | omega | exact (val_down (fun h => by cases h)).2 | skip
      rename_i v
      refine (val_down fun h => ?_).2
      rcases plates v with k | k | k
      · exact k.trans h
      · exact absurd k (y v)
      · exact k.1

end Sketch

/-! ### The box for a puzzle -/

/-- The moves of a puzzle. -/
def Moves (Z : Puzzle P) : Type := {e : P × P // Z.move e.1 e.2}

open Classical in
noncomputable instance [l : Listed P] (Z : Puzzle P) : Listed (Moves Z) where
  all := (l.all.bind fun p => l.all.map fun q => (p, q)).filterMap fun e =>
    if h : Z.move e.1 e.2 then some ⟨e, h⟩ else none
  complete := by
    rintro ⟨⟨p, q⟩, h⟩
    refine List.mem_filterMap.2 ⟨(p, q), List.mem_bind.2 ⟨p, l.complete p,
      List.mem_map.2 ⟨q, l.complete q, rfl⟩⟩, ?_⟩
    have h : Z.move p q := h
    simp [h]

instance [v : Listed V] [p : Listed P] [e : Listed E] : Listed (Part V P E) where
  all := v.all.map .plate ++ (p.all.map (.bar ∘ .inl) ++ (e.all.map (.bar ∘ .inr) ++
    (e.all.map .up ++ (e.all.map .down ++
      [.lift, .drop, .latch, .button, .first, .second, .bolt]))))
  complete i := by
    simp only [List.mem_append, List.mem_map]
    rcases i with v' | (p' | e') | e' | e' | _ | _ | _ | _ | _ | _ | _
    · exact .inl ⟨_, v.complete _, rfl⟩
    · exact .inr (.inl ⟨_, p.complete _, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, e.complete _, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, e.complete _, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, e.complete _, rfl⟩))))
    all_goals exact .inr (.inr (.inr (.inr (.inr (by simp)))))

/-- The box has one part for each plate, one for each position, three for each move and seven
more. -/
theorem parts_count [Listed V] [Listed P] [Listed E] :
    size (Part V P E) = size V + size P + 3 * size E + 7 := by
  simp only [size, Listed.all, List.length_append, List.length_map, List.length_cons,
    List.length_nil]
  omega

theorem count_bars [v : Listed V] [p : Listed P] : ∃ f : V ⊕ P → Nat,
    (∀ k, f k < v.all.length + p.all.length) ∧ ∀ k k', f k = f k' → k = k' := by
  have hv : ∀ a : V, ∃ n : Nat, v.all[n]? = some a := fun a => List.getElem?_of_mem (v.complete a)
  have hp : ∀ a : P, ∃ n : Nat, p.all[n]? = some a := fun a => List.getElem?_of_mem (p.complete a)
  have lv : ∀ a, (hv a).choose < v.all.length := fun a =>
    (List.getElem?_eq_some.1 (hv a).choose_spec).1
  have lp : ∀ a, (hp a).choose < p.all.length := fun a =>
    (List.getElem?_eq_some.1 (hp a).choose_spec).1
  refine ⟨fun | .inl a => (hv a).choose | .inr a => v.all.length + (hp a).choose, ?_, ?_⟩
  · rintro (a | a) <;> simp only
    · have := lv a; omega
    · have := lp a; omega
  · rintro (a | a) (b | b) e <;> simp only at e
    · have x := (hv a).choose_spec
      rw [e, (hv b).choose_spec] at x
      rw [Option.some.inj x]
    · have := lv a; omega
    · have := lv b; omega
    · have x := (hp a).choose_spec
      rw [Nat.add_left_cancel e, (hp b).choose_spec] at x
      rw [Option.some.inj x]

/-- The box of a puzzle. A plate is high when it is on, or the other way round if `way` says so. -/
noncomputable def sketch [Listed P] (Z : Puzzle P) (face : P → V → Bool) (way : V → Bool) :
    Sketch V P (Moves Z) where
  high p v := face p v == way v
  src e := e.1.1
  dst e := e.1.2
  one e := ¬ Z.move e.1.2 e.1.1
  idx := (count_bars (V := P) (P := Moves Z)).choose
  top := _
  idx_lt := (count_bars (V := P) (P := Moves Z)).choose_spec.1
  idx_inj := (count_bars (V := P) (P := Moves Z)).choose_spec.2

theorem suits [Listed P] {Z : Puzzle P} {face : P → V → Bool} {way : V → Bool}
    {lever latch : Bool} (h : Allowed lever latch Z face way) :
    (sketch Z face way).Suits lever latch where
  way := by
    refine (Classical.em (lever = true)).imp id fun y => ?_
    have same := h.same.resolve_left y
    have up := h.up.resolve_left y
    rintro ⟨⟨p, q⟩, m⟩
    have m : Z.move p q := m
    simp only [Sketch.Sinks, Sketch.Rises, sketch]
    have key : ∀ v w, (face p v == way v) = true → (face q v == way v) = false →
        (face p w == way w) = false → (face q w == way w) = true → False := by
      intro v w a b c d
      have s := same p q v w m
      revert a b c d s
      cases face p v <;> cases face q v <;> cases face p w <;> cases face q w <;>
        cases way v <;> cases way w <;> simp
    by_cases one : Z.move q p
    · by_cases r : ∃ v, (face p v == way v) = true ∧ (face q v == way v) = false
      · obtain ⟨v, a, b⟩ := r
        exact .inr ⟨fun w ⟨c, d⟩ => key v w a b c d, fun n => n one⟩
      · exact .inl fun v k => r ⟨v, k⟩
    · refine .inl fun v ⟨a, b⟩ => ?_
      have s := up p q v m one
      revert a b s
      cases face p v <;> cases face q v <;> cases way v <;> simp
  latch := by
    refine h.back.imp id fun back e n => n (back _ _ e.2)

/-- The box as a toy. It can be put together in every position of the puzzle. -/
noncomputable def toy [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool) (way : V → Bool)
    (lever latch : Bool) : Toy V (Part V P (Moves Z)) where
  box := (sketch Z face way).box lever latch
  start a := ∃ p, a = ((sketch Z face way).home p).pos
  part := .plate
  off v := ⟨0, 0, val (!way v)⟩
  axis _ := .z
  sense := way

section plays
variable [Listed P] [Listed V] {Z : Puzzle P} {face : P → V → Bool} {way : V → Bool}
  {lever latch : Bool}

theorem toy_on (v : V) : (toy Z face way lever latch).on v = ⟨0, 0, val (way v)⟩ := by
  show Axis.go .z (if way v then 1 else -1) ⟨0, 0, val (!way v)⟩ = _
  cases way v <;> rfl

theorem reached {a} (h : (toy Z face way lever latch).Reached a) :
    ∃ s, a = s.pos ∧ (sketch Z face way).Good s ∧ Sketch.Tied lever s := by
  induction h with
  | start h _ =>
    obtain ⟨p, rfl⟩ := h
    exact ⟨_, rfl, Sketch.home_good p, fun _ => rfl⟩
  | push _ h ih =>
    obtain ⟨s, rfl, g, c⟩ := ih
    have h : ((sketch Z face way).box lever latch).Push _ _ _ _ := h
    obtain ⟨s', rfl, g'⟩ := Sketch.push_good g h
    exact ⟨s', rfl, g', Sketch.keeps_tied c h⟩

theorem seen_iff (s : Sketch.St V P (Moves Z)) (v : V) :
    (toy Z face way lever latch).seen s.pos v = (s.plate v == way v) := by
  unfold Toy.seen
  rw [toy_on]
  have k : s.pos ((toy Z face way lever latch).part v) = ⟨0, 0, val (way v)⟩ ↔
      s.plate v = way v :=
    ⟨fun e => val_inj (congrArg Cell.z e), fun e => by rw [← e]; rfl⟩
  simp only [k]
  cases s.plate v <;> cases way v <;> simp

/-- **The box is the puzzle.** -/
theorem toy_plays (h : Allowed lever latch Z face way)
    (differ : ∀ p q, face p = face q → p = q) : (toy Z face way lever latch).Plays Z face := by
  let T := toy Z face way lever latch
  let G := sketch Z face way
  have u := suits h
  have high : ∀ {p q}, G.high p = G.high q → p = q := fun {p q} e => differ p q (funext fun v => by
    have e : (face p v == way v) = (face q v == way v) := congrFun e v
    revert e; cases face p v <;> cases face q v <;> cases way v <;> simp)
  have exist : ∀ a : {a // T.Reached a}, ∃ p, ∀ s : Sketch.St V P (Moves Z), a.1 = s.pos →
      s.plate = G.high p := by
    rintro ⟨a, r⟩
    obtain ⟨s, rfl, g, c⟩ := reached r
    obtain ⟨p, e⟩ := Sketch.shows u g c
    exact ⟨p, fun s' e' => (funext fun v => val_inj (congrArg Cell.z (congrFun e' (.plate v)).symm)
      : s'.plate = s.plate).trans e⟩
  let look : {a // T.Reached a} → P := fun a => (exist a).choose
  have look_eq : ∀ (s : Sketch.St V P (Moves Z)) (r : T.Reached s.pos),
      s.plate = G.high (look ⟨s.pos, r⟩) := fun s r => (exist ⟨s.pos, r⟩).choose_spec s rfl
  have look_of : ∀ (s : Sketch.St V P (Moves Z)) (r : T.Reached s.pos) p, s.plate = G.high p →
      look ⟨s.pos, r⟩ = p := fun s r p e => high ((look_eq s r).symm.trans e)
  have begin_ : ∀ p, T.Reached (G.home p).pos := fun p =>
    .start ⟨p, rfl⟩ (Sketch.home_good p).clear
  have hush : ∀ {s s'}, G.Hush lever latch s s' → ∀ r : T.Reached s.pos, ∃ r' : T.Reached s'.pos,
      (T.mech look).Play ⟨s.pos, r⟩ 0 ⟨s'.pos, r'⟩ := by
    intro s s' q r
    induction q with
    | stay => exact ⟨r, .stay⟩
    | @step a b _ hop e ih =>
      obtain ⟨ra, p⟩ := ih
      obtain ⟨w, t, k⟩ := hop
      refine ⟨.push ra k, .still p ⟨w, t, k⟩ ?_⟩
      exact look_of b _ _ (e.trans (look_eq a ra))
  have sound : ∀ {a b}, (T.mech look).step a b → look b ≠ look a → Z.move (look a) (look b) := by
    rintro ⟨a, ra⟩ ⟨b, rb⟩ ⟨w, t, k⟩ ne
    obtain ⟨s, rfl, g, c⟩ := reached ra
    obtain ⟨s', rfl, g', c'⟩ := reached rb
    have k : (G.box lever latch).Push _ _ _ _ := k
    have ne : s'.plate ≠ s.plate := fun e => ne (look_of s' rb _ (e.trans (look_eq s ra)))
    obtain ⟨e, ⟨h1, h2⟩ | ⟨no, h1, h2⟩⟩ := Sketch.step_sound u g g' c c' k ne
    · rw [look_of s ra _ h1, look_of s' rb _ h2]; exact e.2
    · rw [look_of s ra _ h1, look_of s' rb _ h2]
      exact Classical.byContradiction no
  refine ⟨fun a r v => ?_, look, fun ⟨a, r⟩ => ?_, fun p => ?_, fun s k q => ⟨?_, ?_⟩⟩
  · obtain ⟨s, rfl, _⟩ := reached r
    rw [toy_on]
    show (⟨0, 0, val (s.plate v)⟩ : Cell) = ⟨0, 0, val (!way v)⟩ ∨ _ = _
    cases h : s.plate v <;> cases h' : way v <;> simp [h, h', Sketch.St.pos, toy]
  · obtain ⟨s, rfl, _⟩ := reached r
    funext v
    have e : s.plate v = (face (look ⟨s.pos, r⟩) v == way v) := congrFun (look_eq s r) v
    show _ = (toy Z face way lever latch).seen s.pos v
    rw [seen_iff, e]
    cases face (look ⟨s.pos, r⟩) v <;> cases way v <;> rfl
  · exact ⟨⟨_, begin_ p⟩, look_of _ _ _ rfl⟩
  · rintro ⟨t, p, rfl⟩
    induction p with
    | stay => exact .stay
    | @still _ b c _ _ e ih =>
      have e : look c = look b := e
      show Z.Route _ _ (look c)
      rw [e]; exact ih
    | turn _ m e ih => exact .move ih (sound m e)
  · intro route
    have go : ∀ {p k q}, Z.Route p k q → ∀ s, look s = p →
        ∃ t, (T.mech look).Play s k t ∧ look t = q := by
      intro p k q route
      induction route with
      | stay => exact fun s e => ⟨s, .stay, e⟩
      | @move k q r _ m ih =>
        intro s e
        obtain ⟨⟨a, ra⟩, play, e⟩ := ih s e
        obtain ⟨st, rfl, g, c⟩ := reached ra
        have see : st.plate = G.high q := by rw [look_eq st ra, e]
        obtain ⟨rh, p1⟩ := hush (Sketch.to_home (latch := latch) g c see) ra
        obtain ⟨x, y, h1, h2, ⟨w, t, h3⟩, h4⟩ := Sketch.make_move u (⟨(q, r), m⟩ : Moves Z)
        obtain ⟨rx, p2⟩ := hush h1 rh
        have ly := look_of y (.push rx h3) r h4
        have lx := look_of x rx q h2
        have all := (play.trans p1).trans p2
        refine ⟨⟨y.pos, .push rx h3⟩, .turn all ⟨w, t, h3⟩ ?_, ly⟩
        show look _ ≠ look _
        rw [ly, lx]
        intro e
        rw [e] at m
        exact Z.changes _ m
    exact go route s rfl

end plays

/-! ### The theorems -/

/-- **A box for every allowed puzzle.** Its walls and all its parts are connected blocks made of
cubes. It has one part for each plate, one for each position, three for each move and seven more
(`parts_count`). It has a lever and a latch only if the puzzle is allowed to use them. -/
theorem builds [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool)
    (differ : ∀ p q, face p = face q → p = q) (lever latch : Bool) (way : V → Bool)
    (h : Allowed lever latch Z face way) : ∃ T : Toy V (Part V P (Moves Z)),
      (T.box.lever ≠ none ↔ lever = true) ∧ (T.box.latch ≠ none ↔ latch = true) ∧
      Whole T.box.wall ∧ (∀ i, Whole (T.box.body i)) ∧ T.Plays Z face :=
  ⟨toy Z face way lever latch,
    by show (if lever then _ else _) ≠ none ↔ _; cases lever <;> simp,
    by show (if latch then _ else _) ≠ none ↔ _; cases latch <;> simp,
    Plan.wall_whole _, fun _ => Plan.shape_whole _ _, toy_plays h differ⟩

/-- **Exactly these puzzles.** The position is read directly on plates with two places. The list of
puzzles that a box can be is known for each of the four cases, with or without one lever and with
or without one latch. -/
theorem which_puzzles [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool)
    (differ : ∀ p q, face p = face q → p = q) (lever latch : Bool) :
    (∃ (I : Type) (T : Toy V I), (T.box.lever ≠ none → lever = true) ∧
      (T.box.latch ≠ none → latch = true) ∧ T.Plays Z face) ↔
    ∃ way, Allowed lever latch Z face way := by
  constructor
  · rintro ⟨I, T, a, b, p⟩
    exact only_allowed T Z face lever latch a b p
  · rintro ⟨way, h⟩
    obtain ⟨T, a, b, _, _, p⟩ := builds Z face differ lever latch way h
    exact ⟨_, T, a.1, b.1, p⟩

/-- **With one lever and no latch a box can be exactly the puzzles whose moves can be reversed.** -/
theorem one_lever [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool)
    (differ : ∀ p q, face p = face q → p = q) :
    (∃ (I : Type) (T : Toy V I), T.box.latch = none ∧ T.Plays Z face) ↔
      ∀ p q, Z.move p q → Z.move q p := by
  have k := which_puzzles Z face differ true false
  constructor
  · rintro ⟨I, T, b, p⟩
    obtain ⟨_, h⟩ := k.1 ⟨I, T, fun _ => rfl, fun n => absurd b n, p⟩
    exact h.back.resolve_left (by simp)
  · intro h
    obtain ⟨I, T, _, b, p⟩ := k.2 ⟨fun _ => true, .inr h, .inl rfl, .inl rfl⟩
    exact ⟨I, T, Classical.byContradiction fun n => (by cases b n), p⟩

/-- **One lever and one latch make every finite puzzle,** seen directly on the plates. -/
theorem every_puzzle [Listed P] [Listed V] (Z : Puzzle P) (face : P → V → Bool)
    (differ : ∀ p q, face p = face q → p = q) : ∃ (I : Type) (T : Toy V I), T.Plays Z face := by
  obtain ⟨I, T, _, _, p⟩ := (which_puzzles Z face differ true true).2
    ⟨fun _ => true, .inl rfl, .inl rfl, .inl rfl⟩
  exact ⟨I, T, p⟩

/-- Three plates. Exactly one of them is up, and any other one can take its place in one move. -/
def oneUp : Puzzle (Fin 3) := ⟨fun p q => p ≠ q, fun _ h => h rfl⟩

def oneUpFace (p v : Fin 3) : Bool := decide (p = v)

instance : Listed (Fin 3) := ⟨[0, 1, 2], by decide⟩

/-- **What a lever adds.** No box without a lever is this puzzle, whatever the shape and number of
its solids are, and a latch doesn't help. A box with one lever is this puzzle. -/
theorem one_of_three :
    (¬ ∃ (I : Type) (T : Toy (Fin 3) I), T.box.lever = none ∧ T.Plays oneUp oneUpFace) ∧
    ∃ (I : Type) (T : Toy (Fin 3) I), T.box.latch = none ∧ T.Plays oneUp oneUpFace := by
  constructor
  · rintro ⟨I, T, a, p⟩
    obtain ⟨way, h⟩ := only_allowed T oneUp oneUpFace false true (fun n => absurd a n)
      (fun _ => rfl) p
    have s := h.same.resolve_left (by simp)
    have a := s 0 1 0 1 (by simp [oneUp]) (by decide) (by decide)
    have b := s 1 2 1 2 (by simp [oneUp]) (by decide) (by decide)
    have c := s 0 2 0 2 (by simp [oneUp]) (by decide) (by decide)
    revert a b c
    simp only [oneUpFace]
    cases way 0 <;> cases way 1 <;> cases way 2 <;> decide
  · refine (one_lever oneUp oneUpFace (fun p q e => ?_)).2 fun p q h e => h e.symm
    have := congrFun e p
    simp [oneUpFace] at this
    exact this.symm

end OneLever

#print axioms OneLever.only_allowed
#print axioms OneLever.builds
#print axioms OneLever.which_puzzles
#print axioms OneLever.one_lever
#print axioms OneLever.every_puzzle
#print axioms OneLever.one_of_three
#print axioms OneLever.parts_count
