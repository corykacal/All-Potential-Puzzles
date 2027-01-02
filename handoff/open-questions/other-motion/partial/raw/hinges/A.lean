-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Motion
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

end OneLever
