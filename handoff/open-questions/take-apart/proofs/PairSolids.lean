-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Pair rules are solids.

This file turns a list of rules about pairs of parts into a box with parts made of unit cubes. It is a
tool for puzzles that come apart. There one first says which parts may stand where and which pairs are
in each other's way, and then wants solids that do exactly this.

The rules. There are `m` hidden plates, which stay in the box for ever, and `n` loose plates, which can
leave through the open top. All plates move in x and z. The window has the places `0 ≤ x ≤ wide`,
`0 ≤ z ≤ high`. Every plate has any set of allowed places. Hidden plates stay below the top row. For
every hidden plate and every other plate, hidden or loose, any set of forbidden relative places can be
named. A group of plates moves by one place at a time. A loose plate that goes up from the top row is
gone. The pair rules are still checked in this last step.

What is proved:

* `pair_solids`. For all such rules there is a box and a solid for each plate with these properties. The
  box is one connected piece, and so is every plate. For any of the plates, anywhere in the window, the
  solids share no cube exactly when all rules hold. From a legal arrangement a group of solids can make
  a step in one of the six directions exactly when the same group can make this step by the rules. So no
  plate ever leaves its layer, also when its neighbours are gone. A plate that is gone by the rules has
  all its cubes outside the block around the box, and no other plate has. With `n = 0` this says that
  all pair rules between all plates of a closed kit can be had.
* The size. The block around the box measures `(2 wide + 2)(2m + 1)(m + n) + wide + 2` by
  `4 (m + n) + 1` by `2 high + 2` cubes. The box and all plates at height 0 lie in it.
* The kit can be put together. Parallel flat cuts divide the box into `m + n + 1` slabs of one piece each.
  Slabs and whole plates are put in one after the other, each of them by straight slides from as far
  away as you like, and nothing that is there already has to move. This works for every legal arrangement.
* `walk_iff` and `outs_iff`. Plays with `k` steps are the same for the solids and for the rules, and so
  are the sets of parts that can be taken out.

A rod that runs through all plates is a hidden plate, so rods are covered.

How it works. The plates stand one behind the other along y, the hidden ones in front. Between two
plates the box has two layers of wall. Along x every pair of a hidden plate and a later plate has two zones
of its own, far from all others. In each of them the hidden plate has a pin that runs back to the later
plate, and the later plate has a pattern of cubes that marks the forbidden relative places. One of
the two pins ends low and serves the case that the hidden plate stands higher. The other one climbs to the
top of the box in the last wall and serves the other case. So it can hold a plate back until this
plate is gone. Plates in between have slots for the pins. The slots of hidden plates are open upward and
those of loose plates are open downward, so a loose plate can be lifted off the pins. One more zone for
every plate holds its foot, a single cube that moves in a maze in the wall. The maze has the shape of the
allowed places. The foot is also the last cube of a loose plate that leaves the box.

Why there are no rules between two loose plates. A pin from `p` to `q` through the layer of `r` is in the
way when `r` leaves or when `p` leaves. This cannot be repaired. The research note
pair_rules_as_solids.md shows that five connected solids cannot be such that each can be lifted straight
out while the others stay and any two have cubes side by side. So rules between two loose plates go
through a hidden plate.

Why a clash by more than `high` downwards is ignored. A hidden plate at height 0 lies wholly inside the
window, so it cannot touch a plate that is wholly outside above it.

The steps of the proof. `mid_apart`: cubes of different zones never meet. `fits`, `foot_hits` and
`layer_hits`: one plate and the box. `clear_of` and `meets`: two plates. `plate_whole` and `box_whole`:
everything is one piece. `free_iff`, `away_iff` and `step_iff`: solids and rules agree. `builds`: the kit
goes together.

What was known. Puzzles made of plates with pins and slots are old, and so is the remark that
each pair of parts can be given contacts of its own. No earlier result with this statement was found.
UniversalBox.lean and PlatesOnRods.lean in this library build closed boxes from two-place plates. There
nothing leaves the box, and the rules are about single plates and rods.

Not covered. Parts slide by whole cubes and never turn. By GridMotion.lean whole steps reach everything
that continuous sliding reaches. The pins are one cube thick and the slots fit them exactly, so the
solids are meant for proofs and not for printing. What holds the slabs together is not treated.
-/

namespace PairSolids

/-! ### Solids -/

/-- A solid: the set of its unit cubes. -/
abbrev Solid := Int → Int → Int → Prop

/-- How far a part is moved from the place in which it is drawn. -/
@[ext] structure Place where
  x : Int
  y : Int
  z : Int

/-- The solid `C` moved by `d`. -/
def Solid.at (C : Solid) (d : Place) : Solid := fun x y z => C (x - d.x) (y - d.y) (z - d.z)

/-- Two solids share no cube. -/
def Apart (C D : Solid) : Prop := ∀ x y z, C x y z → ¬ D x y z

/-- From one cube of `C` to another through common faces. -/
inductive Path (C : Solid) (x y z : Int) : Int → Int → Int → Prop
  | start : C x y z → Path C x y z x y z
  | next {a b c a' b' c'} : Path C x y z a b c → C a' b' c' →
      (a' - a).natAbs + (b' - b).natAbs + (c' - c).natAbs = 1 → Path C x y z a' b' c'

/-- One connected piece, and not empty. -/
def Whole (C : Solid) : Prop :=
  (∃ x y z, C x y z) ∧ ∀ x y z a b c, C x y z → C a b c → Path C x y z a b c

/-! ### Steps, for solids and for rules alike

An arrangement gives every part its place, or `none` when the part is gone. -/

/-- A step of the group `G`. All of `G` is present and goes by `go`, the others stay. The new
arrangement `u` has to be legal with all parts that are present. Then the parts that are away are
put aside. -/
def Step {P D : Type} (legal : (P → Option D) → Prop) (away : P → D → Prop) (go : D → D)
    (G : P → Prop) (s t : P → Option D) : Prop :=
  (∃ p, G p) ∧ ∃ u : P → Option D,
    (∀ p, G p → ∃ a, s p = some a ∧ u p = some (go a)) ∧ (∀ p, ¬ G p → u p = s p) ∧ legal u ∧
    ∀ p, (∀ a, u p = some a → away p a → t p = none) ∧
      ((∀ a, u p = some a → ¬ away p a) → t p = u p)

/-- A set of parts, the box that stays put, and the window. -/
structure Kit (P : Type) where
  box : Solid
  shape : P → Solid
  window : Solid

/-- No two of the present parts share a cube, and none shares a cube with the box. -/
def Kit.Free {P : Type} (K : Kit P) (a : P → Option Place) : Prop :=
  (∀ p d, a p = some d → Apart ((K.shape p).at d) K.box) ∧
    ∀ p q d e, p ≠ q → a p = some d → a q = some e → Apart ((K.shape p).at d) ((K.shape q).at e)

/-- A part is away when it is wholly outside the window. -/
def Kit.Away {P : Type} (K : Kit P) (p : P) (d : Place) : Prop := Apart ((K.shape p).at d) K.window

/-- The step of the group `G` by the vector `(dx, dy, dz)`. -/
def Kit.Step {P : Type} (K : Kit P) (dx dy dz : Int) (G : P → Prop) (a b : P → Option Place) : Prop :=
  PairSolids.Step K.Free K.Away (fun d => ⟨d.x + dx, d.y + dy, d.z + dz⟩) G a b

/-! ### Rules -/

/-- `m` hidden plates stay in the box, `n` loose plates can leave through the top. -/
inductive Part (m n : Nat)
  | hidden (i : Fin m)
  | loose (i : Fin n)
  deriving DecidableEq

/-- Where a plate stands: to the right and up. -/
@[ext] structure Spot where
  x : Int
  z : Int

/-- Rules for single plates and for pairs. All sets are arbitrary. What lies outside the window is
ignored. -/
structure Rules (m n : Nat) where
  /-- the window is `0 ≤ x ≤ wide`, `0 ≤ z ≤ high` -/
  wide : Nat
  high : Nat
  tall : 1 ≤ high
  /-- the places that a plate may take -/
  place : Part m n → Int → Int → Prop
  /-- `clash h q dx dz`: the hidden plate `h` must not stand at `(dx, dz)` as seen from `q` -/
  clash : Fin m → Part m n → Int → Int → Prop

variable {m n : Nat}

/-- The allowed places in the window. Hidden plates stay below the top row. -/
def Rules.Room (R : Rules m n) : Part m n → Spot → Prop
  | .hidden i, a => R.place (.hidden i) a.x a.z ∧ 0 ≤ a.x ∧ a.x ≤ R.wide ∧ 0 ≤ a.z ∧ a.z < R.high
  | .loose i, a => R.place (.loose i) a.x a.z ∧ 0 ≤ a.x ∧ a.x ≤ R.wide ∧ 0 ≤ a.z ∧ a.z ≤ R.high

/-- One row above the window a loose plate is out. -/
def Rules.Out (R : Rules m n) : Part m n → Spot → Prop
  | .hidden _, _ => False
  | .loose _, a => 0 ≤ a.x ∧ a.x ≤ R.wide ∧ a.z = R.high + 1

/-- The pair rules hold for all present plates. A hidden plate at height 0 cannot hold a plate that
is already out, so a clash by more than `high` downwards is ignored. -/
def Rules.Agree (R : Rules m n) (s : Part m n → Option Spot) : Prop :=
  ∀ h q a b, .hidden h ≠ q → s (.hidden h) = some a → s q = some b → -(R.high : Int) ≤ a.z - b.z →
    ¬ R.clash h q (a.x - b.x) (a.z - b.z)

/-- A legal arrangement. Every present plate is at an allowed place and all pair rules hold. -/
def Rules.Good (R : Rules m n) (s : Part m n → Option Spot) : Prop :=
  (∀ p a, s p = some a → R.Room p a) ∧ R.Agree s

/-- The step of the group `G` by `(dx, dz)`. A loose plate may also go to the row above the window,
where the pair rules are checked once more, and then it is gone. -/
def Rules.Step (R : Rules m n) (dx dz : Int) (G : Part m n → Prop) (s t : Part m n → Option Spot) :
    Prop :=
  PairSolids.Step (fun u => (∀ p a, u p = some a → R.Room p a ∨ R.Out p a) ∧ R.Agree u) R.Out
    (fun a => ⟨a.x + dx, a.z + dz⟩) G s t

/-- The arrangement of the solids: nobody is moved along `y`. -/
def lift (s : Part m n → Option Spot) : Part m n → Option Place :=
  fun p => (s p).map fun a => ⟨a.x, 0, a.z⟩

/-! ### Putting the kit together -/

/-- `C` slides from the place `d` to the place `e` in unit steps and never meets `F`. -/
inductive Slides (C F : Solid) (d : Place) : Place → Prop
  | start : Apart (C.at d) F → Slides C F d d
  | next {e f : Place} : Slides C F d e → Apart (C.at f) F →
      (f.x - e.x).natAbs + (f.y - e.y).natAbs + (f.z - e.z).natAbs = 1 → Slides C F d f

/-- The `j`-th slab of the box between two flat cuts. Every slab is four cubes thick. -/
def Kit.slab {P : Type} (K : Kit P) (j : Nat) : Solid := fun x y z =>
  K.box x y z ∧ 4 * (j : Int) - 4 ≤ y ∧ y < 4 * j

/-- The box is cut by parallel flat cuts into slabs of one piece each. Then the slabs and the parts
can be put in one after the other. Each of them comes from as far away as you like, and nothing
that is already there has to move. -/
def Kit.Builds {P : Type} (K : Kit P) (N : Nat) (a : P → Option Place) : Prop :=
  (∀ x y z, K.box x y z → ∃ j, j ≤ N ∧ K.slab j x y z) ∧ (∀ j, j ≤ N → Whole (K.slab j)) ∧
  ∃ turn : P → Nat, (∀ p q, turn p = turn q → p = q) ∧ (∀ p, turn p < N) ∧
    -- slab 0, part of turn 0, slab 1, part of turn 1, slab 2, and so on
    (∀ j, j ≤ N → ∀ far : Nat, ∃ d : Place, (far : Int) ≤ d.y ∧
      Slides (K.slab j) (fun x y z => (∃ i, i < j ∧ K.slab i x y z) ∨
        ∃ p e, turn p < j ∧ a p = some e ∧ (K.shape p).at e x y z) d ⟨0, 0, 0⟩) ∧
    (∀ p e, a p = some e → ∀ far : Nat, ∃ d : Place, ((far : Int) ≤ d.y ∨ (far : Int) ≤ d.z) ∧
      Slides (K.shape p) (fun x y z => (∃ i, i ≤ turn p ∧ K.slab i x y z) ∨
        ∃ q e, turn q < turn p ∧ a q = some e ∧ (K.shape q).at e x y z) d e)

/-! ### Paths -/

theorem Path.first {C : Solid} {x y z a b c : Int} (p : Path C x y z a b c) : C x y z := by
  induction p with
  | start h => exact h
  | next _ _ _ ih => exact ih

theorem Path.trans {C : Solid} {x y z a b c a' b' c' : Int} (p : Path C x y z a b c)
    (q : Path C a b c a' b' c') : Path C x y z a' b' c' := by
  induction q with
  | start _ => exact p
  | next _ h n ih => exact .next ih h n

theorem Path.symm {C : Solid} {x y z a b c : Int} (p : Path C x y z a b c) :
    Path C a b c x y z := by
  induction p with
  | start h => exact .start h
  | @next a b c a' b' c' p h n ih =>
    have last : C a b c := ih.first
    exact (Path.next (.start h) last (by omega)).trans ih

/-- Two cubes with a common face. -/
theorem Path.near {C : Solid} {x y z a b c : Int} (h : C x y z) (h' : C a b c)
    (n : (a - x).natAbs + (b - y).natAbs + (c - z).natAbs = 1) : Path C x y z a b c :=
  .next (.start h) h' n

theorem path_line {C : Solid} (f : Int → Int × Int × Int)
    (unit : ∀ t, ((f (t + 1)).1 - (f t).1).natAbs + ((f (t + 1)).2.1 - (f t).2.1).natAbs +
      ((f (t + 1)).2.2 - (f t).2.2).natAbs = 1) (a : Int) :
    ∀ n : Nat, (∀ t, a ≤ t → t ≤ a + n → C (f t).1 (f t).2.1 (f t).2.2) →
      Path C (f a).1 (f a).2.1 (f a).2.2 (f (a + n)).1 (f (a + n)).2.1 (f (a + n)).2.2
  | 0, h => by
    rw [show a + ((0 : Nat) : Int) = a by omega]
    exact .start (h a (by omega) (by omega))
  | n + 1, h => by
    have p := path_line f unit a n fun t h0 h1 => h t h0 (by omega)
    rw [show a + ((n + 1 : Nat) : Int) = a + n + 1 by omega]
    exact .next p (h _ (by omega) (by omega)) (unit _)

theorem path_line' {C : Solid} (f : Int → Int × Int × Int)
    (unit : ∀ t, ((f (t + 1)).1 - (f t).1).natAbs + ((f (t + 1)).2.1 - (f t).2.1).natAbs +
      ((f (t + 1)).2.2 - (f t).2.2).natAbs = 1) (a b : Int)
    (h : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → C (f t).1 (f t).2.1 (f t).2.2) :
    Path C (f a).1 (f a).2.1 (f a).2.2 (f b).1 (f b).2.1 (f b).2.2 := by
  by_cases le : a ≤ b
  · have e := Int.toNat_of_nonneg (show 0 ≤ b - a by omega)
    have p := path_line f unit a (b - a).toNat fun t h0 h1 => h t (by omega)
    rwa [show a + ((b - a).toNat : Int) = b by omega] at p
  · have e := Int.toNat_of_nonneg (show 0 ≤ a - b by omega)
    have p := path_line f unit b (a - b).toNat fun t h0 h1 => h t (by omega)
    rw [show b + ((a - b).toNat : Int) = a by omega] at p
    exact p.symm

theorem path_x {C : Solid} {y z : Int} (a b : Int)
    (h : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → C t y z) : Path C a y z b y z :=
  path_line' (fun t => (t, y, z)) (fun t => by simp only; omega) a b h

theorem path_y {C : Solid} {x z : Int} (a b : Int)
    (h : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → C x t z) : Path C x a z x b z :=
  path_line' (fun t => (x, t, z)) (fun t => by simp only; omega) a b h

theorem path_z {C : Solid} {x y : Int} (a b : Int)
    (h : ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → C x y t) : Path C x y a x y b :=
  path_line' (fun t => (x, y, t)) (fun t => by simp only; omega) a b h

theorem whole_of_root {C : Solid} (x y z : Int) (h : C x y z)
    (all : ∀ a b c, C a b c → Path C a b c x y z) : Whole C :=
  ⟨⟨x, y, z, h⟩, fun _ _ _ _ _ _ h h' => (all _ _ _ h).trans (all _ _ _ h').symm⟩

/-! ### The drawing

Plates carry numbers from now on. Plate `r` is hidden when `r < m`. -/

/-- The data of a drawing: the window, the number `m` of hidden plates, the number `N` of all plates,
the allowed places of each plate, and the forbidden relative places for `h < q`. -/
structure Plan where
  X : Nat
  H : Nat
  m : Nat
  N : Nat
  spot : Nat → Int → Int → Prop
  bad : Nat → Nat → Int → Int → Prop
  tall : 1 ≤ H
  few : m ≤ N
  inside : ∀ r a b, spot r a b → 0 ≤ a ∧ a ≤ X ∧ 0 ≤ b ∧ b ≤ H ∧ (r < m → b < H)

/-- A zone along the x axis: one for each tip of a pin and one for the foot of each plate. -/
inductive Zone
  | tip (h q : Nat) (t : Bool)
  | foot (r : Nat)

namespace Plan

variable (D : Plan)

def Ok : Zone → Prop
  | .tip h q _ => h < D.m ∧ h < q ∧ q < D.N
  | .foot r => r < D.N

/-- The number of a zone. -/
def num : Zone → Nat
  | .tip h q t => 2 * (h * D.N + q) + t.toNat
  | .foot r => 2 * (D.m * D.N) + r

/-- The middle of a zone. -/
def mid (k : Zone) : Int := (2 * D.X + 2 : Nat) * (D.num k : Int)

/-- The length of all zones together. -/
def len : Int := (2 * D.X + 2 : Nat) * (((2 * D.m + 1) * D.N : Nat) : Int)

theorem row_lt {h m q N : Nat} (hm : h < m) (hq : q < N) : h * N + q < m * N := by
  have : (h + 1) * N ≤ m * N := Nat.mul_le_mul_right N hm
  rw [Nat.add_mul] at this
  omega

theorem row_inj {h h' q q' N : Nat} (hq : q < N) (hq' : q' < N) (e : h * N + q = h' * N + q') :
    h = h' ∧ q = q' := by
  have key : ∀ a b : Nat, a < b → ∀ s t, s < N → a * N + s ≠ b * N + t := by
    intro a b ab s t hs e
    have := row_lt (m := b) ab hs
    omega
  have : h = h' := by
    rcases Nat.lt_trichotomy h h' with l | l | l
    · exact absurd e (key _ _ l _ _ hq)
    · exact l
    · exact absurd e.symm (key _ _ l _ _ hq')
  subst this
  exact ⟨rfl, by omega⟩

theorem num_lt {k : Zone} (ok : D.Ok k) : D.num k < (2 * D.m + 1) * D.N := by
  rw [Nat.add_mul, Nat.mul_assoc]
  cases k with
  | tip h q t =>
    obtain ⟨h1, h2, h3⟩ := ok
    have := row_lt h1 h3
    have := Bool.toNat_le t
    simp only [num]
    omega
  | foot r =>
    have : r < D.N := ok
    simp only [num]
    omega

theorem num_inj {k l : Zone} (hk : D.Ok k) (hl : D.Ok l) (e : D.num k = D.num l) : k = l := by
  cases k with
  | tip h q t =>
    obtain ⟨h1, h2, h3⟩ := hk
    have b := row_lt h1 h3
    have bt := Bool.toNat_le t
    cases l with
    | tip h' q' t' =>
      obtain ⟨h1', h2', h3'⟩ := hl
      have bt' := Bool.toNat_le t'
      simp only [num] at e
      obtain ⟨rfl, rfl⟩ := row_inj (h := h) (h' := h') h3 h3' (by omega)
      have : t.toNat = t'.toNat := by omega
      cases t <;> cases t' <;> simp_all
    | foot r =>
      simp only [num] at e
      omega
  | foot r =>
    cases l with
    | tip h' q' t' =>
      obtain ⟨h1', h2', h3'⟩ := hl
      have b := row_lt h1' h3'
      have bt' := Bool.toNat_le t'
      simp only [num] at e
      omega
    | foot r' =>
      simp only [num] at e
      rw [show r = r' by omega]

/-- Places near the middles of different zones are different. -/
theorem mid_apart {k l : Zone} (hk : D.Ok k) (hl : D.Ok l) {u v : Int}
    (e : D.mid k + u = D.mid l + v) (near : u - v ≤ 2 * D.X + 1) (near' : v - u ≤ 2 * D.X + 1) :
    k = l ∧ u = v := by
  have key : ∀ a b : Nat, a < b → (2 * D.X + 2 : Nat) * (a : Int) + (2 * D.X + 2 : Nat) ≤
      (2 * D.X + 2 : Nat) * (b : Int) := by
    intro a b ab
    have : (2 * D.X + 2) * (a + 1) ≤ (2 * D.X + 2) * b := Nat.mul_le_mul_left _ ab
    rw [Nat.mul_add, Nat.mul_one] at this
    exact_mod_cast this
  unfold mid at e
  rcases Nat.lt_trichotomy (D.num k) (D.num l) with h | h | h
  · have := key _ _ h
    omega
  · rw [h] at e
    exact ⟨D.num_inj hk hl h, by omega⟩
  · have := key _ _ h
    omega

/-- All zones lie between `0` and `len`. -/
theorem mid_range {k : Zone} (hk : D.Ok k) : 0 ≤ D.mid k ∧ D.mid k + (2 * D.X + 2) ≤ D.len := by
  constructor
  · exact Int.mul_nonneg (by omega) (by omega)
  · have : (2 * D.X + 2) * (D.num k + 1) ≤ (2 * D.X + 2) * ((2 * D.m + 1) * D.N) :=
      Nat.mul_le_mul_left _ (D.num_lt hk)
    rw [Nat.mul_add, Nat.mul_one] at this
    have h : ((2 * D.X + 2 : Nat) : Int) * (D.num k : Int) + ((2 * D.X + 2 : Nat) : Int) ≤
        ((2 * D.X + 2 : Nat) : Int) * (((2 * D.m + 1) * D.N : Nat) : Int) := by exact_mod_cast this
    unfold mid len
    omega

theorem len_nonneg : 0 ≤ D.len := Int.mul_nonneg (by omega) (by omega)

/-! ### The solids -/

/-- Plate `r` has a slot here, because a pin passes through it. -/
def Slot (r : Nat) (x : Int) : Prop :=
  ∃ h q t, h < D.m ∧ h < r ∧ r < q ∧ q < D.N ∧
    D.mid (.tip h q t) - D.X ≤ x ∧ x ≤ D.mid (.tip h q t) + D.X

/-- The walls behind plate `r` have a window here. -/
def Window (r : Nat) (x : Int) : Prop :=
  ∃ h q t, h < D.m ∧ h ≤ r ∧ r < q ∧ q < D.N ∧
    D.mid (.tip h q t) ≤ x ∧ x ≤ D.mid (.tip h q t) + D.X

/-- The lowest row of the sheet of plate `r`. -/
def low (r : Nat) : Int := if r < D.m then -D.H else 0

/-- The row of the sheet that has no slots. -/
def bar (r : Nat) : Int := if r < D.m then -D.H else D.H

/-- The height at which a pin ends. -/
def level (t : Bool) : Int := if t then D.H else 0

def sheet (r : Nat) : Solid := fun x y z =>
  y = 4 * r + 1 ∧ -D.X ≤ x ∧ x ≤ D.len - D.X - 1 ∧ D.low r ≤ z ∧ z ≤ D.H ∧
    (z = D.bar r ∨ ¬ D.Slot r x)

/-- The pattern in front of the sheet. -/
def studs (r : Nat) : Solid := fun x y z =>
  y = 4 * r ∧ ((x = D.mid (.foot r) ∧ z = 0) ∨
    ∃ h t d e, h < D.m ∧ h < r ∧ D.bad h r d e ∧ -D.X ≤ d ∧ d ≤ D.X ∧
      x = D.mid (.tip h r t) + d ∧ z = D.level t + e ∧
      ((t = true ∧ -D.H ≤ e ∧ e ≤ 0) ∨ (t = false ∧ 1 ≤ e ∧ e ≤ D.H)))

/-- The pins of a hidden plate. -/
def pins (r : Nat) : Solid := fun x y z =>
  r < D.m ∧ ∃ q t, r < q ∧ q < D.N ∧ x = D.mid (.tip r q t) ∧
    ((4 * r + 2 ≤ y ∧ y ≤ 4 * q - 1 ∧ z = 0) ∨ (y = 4 * q - 1 ∧ 0 ≤ z ∧ z ≤ D.level t) ∨
      (y = 4 * q ∧ z = D.level t))

def foot (r : Nat) : Solid := fun x y z => x = D.mid (.foot r) ∧ y = 4 * r + 2 ∧ z = 0

/-- Plate `r`. -/
def plate (r : Nat) : Solid := fun x y z =>
  D.sheet r x y z ∨ D.studs r x y z ∨ D.pins r x y z ∨ D.foot r x y z

/-- The block around everything. It is also the window for being gone. -/
def block : Solid := fun x y z =>
  -D.X - 1 ≤ x ∧ x ≤ D.len ∧ -1 ≤ y ∧ y ≤ 4 * D.N - 1 ∧ -D.H - 1 ≤ z ∧ z ≤ D.H

/-- The space that is cut out behind and around plate `r`. -/
def hollow (r : Nat) : Solid := fun x y z =>
  ((y = 4 * r ∨ y = 4 * r + 1) ∧ -D.X ≤ x ∧ x ≤ D.len - 1 ∧ -D.H ≤ z) ∨
  ((y = 4 * r + 2 ∨ y = 4 * r + 3) ∧ 0 ≤ z ∧ D.Window r x) ∨
  (y = 4 * r + 2 ∧ ∃ a b, D.spot r a b ∧ x = D.mid (.foot r) + a ∧ z = b)

def box : Solid := fun x y z => D.block x y z ∧ ∀ r, r < D.N → ¬ D.hollow r x y z

theorem low_le (r : Nat) : D.low r ≤ 0 ∧ -D.H ≤ D.low r := by
  unfold low
  split <;> omega

theorem bar_range (r : Nat) : D.low r ≤ D.bar r ∧ D.bar r ≤ D.H := by
  unfold low bar
  split <;> omega

theorem level_range (t : Bool) : 0 ≤ D.level t ∧ D.level t ≤ D.H := by
  cases t <;> simp only [level, if_true, Bool.false_eq_true, if_false] <;> omega

/-! ### One plate and the box -/

/-- Where the cubes of a plate are. -/
theorem plate_range {r : Nat} (hr : r < D.N) {x y z : Int} (h : D.plate r x y z) :
    -D.X ≤ x ∧ x ≤ D.len - D.X - 1 ∧ 4 * r ≤ y ∧ y ≤ 4 * D.N - 2 ∧ D.low r ≤ z ∧ z ≤ D.H := by
  have l := D.low_le r
  have f := D.mid_range (k := .foot r) hr
  rcases h with h | h | h | h
  · obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
    omega
  · obtain ⟨h1, ⟨h2, h3⟩ | ⟨h', t, d, e, a1, a2, _, a3, a4, a5, a6, a7⟩⟩ := h
    · omega
    · have g := D.mid_range (k := .tip h' r t) ⟨a1, a2, hr⟩
      rcases a7 with ⟨rfl, a7⟩ | ⟨rfl, a7⟩ <;> simp only [level] at a6 <;>
        simp only [if_true, Bool.false_eq_true, if_false] at a6 <;> omega
  · obtain ⟨h1, q, t, h2, h3, h4, h5⟩ := h
    have g := D.mid_range (k := .tip r q t) ⟨h1, h2, h3⟩
    have lv := D.level_range t
    omega
  · obtain ⟨h1, h2, h3⟩ := h
    omega

/-- At an allowed place, and above the box, a plate meets no cube of the box. -/
theorem fits {r : Nat} (hr : r < D.N) {a b : Int}
    (ok : D.spot r a b ∨ (D.m ≤ r ∧ 0 ≤ a ∧ a ≤ D.X ∧ b = D.H + 1)) :
    Apart ((D.plate r).at ⟨a, 0, b⟩) D.box := by
  rintro x y z h ⟨⟨_, _, _, _, _, top⟩, free⟩
  have h' : D.plate r (x - a) (y - 0) (z - b) := h
  have g := D.plate_range hr h'
  have l := D.low_le r
  rcases ok with ok | ⟨ok, _, _, e⟩
  · have i := D.inside _ _ _ ok
    rcases h' with h | h | h | h
    · exact free r hr (Or.inl (by have := h.1; omega))
    · exact free r hr (Or.inl (by have := h.1; omega))
    · obtain ⟨h1, q, t, h2, h3, h4, h5⟩ := h
      have g' := D.mid_range (k := .tip r q t) ⟨h1, h2, h3⟩
      have lv := D.level_range t
      -- the layer of this cube
      have : ∃ s : Nat, r ≤ s ∧ s ≤ q ∧ 4 * (s : Int) ≤ y ∧ y ≤ 4 * s + 3 :=
        ⟨(y / 4).toNat, by
          have e := Int.toNat_of_nonneg (show 0 ≤ y / 4 by omega)
          omega⟩
      obtain ⟨s, s1, s2, s3, s4⟩ := this
      by_cases lay : y = 4 * s ∨ y = 4 * s + 1
      · exact free s (by omega) (Or.inl ⟨lay, by omega⟩)
      · exact free s (by omega) (Or.inr (Or.inl ⟨by omega, by omega, r, q, t, h1, s1, by omega, h3,
          by omega, by omega⟩))
    · obtain ⟨h1, h2, h3⟩ := h
      exact free r hr (Or.inr (Or.inr ⟨by omega, a, b, ok, by omega, by omega⟩))
  · have : D.low r = 0 := if_neg (by omega)
    omega

/-- A place in reach at which the foot meets the box. -/
theorem foot_hits {r : Nat} (hr : r < D.N) {a b : Int} (no : ¬ D.spot r a b) (a0 : -1 ≤ a)
    (a1 : a ≤ D.X + 1) (b0 : -1 ≤ b) (b1 : b ≤ D.H) :
    ¬ Apart ((D.plate r).at ⟨a, 0, b⟩) D.box := by
  intro h
  have g := D.mid_range (k := .foot r) hr
  refine h (D.mid (.foot r) + a) (4 * r + 2) b (Or.inr (Or.inr (Or.inr ?_))) ⟨?_, ?_⟩
  · simp only [foot]
    omega
  · simp only [block]
    omega
  · rintro s hs (h | h | h)
    · omega
    · obtain ⟨e, _, h, q, t, h1, h2, h3, h4, h5, h6⟩ := h
      have := D.mid_apart (k := .foot r) (l := .tip h q t) hr ⟨h1, by omega, h4⟩ (u := a)
        (v := D.mid (.foot r) + a - D.mid (.tip h q t)) (by omega) (by omega) (by omega)
      exact absurd this.1 (by simp)
    · obtain ⟨e, c, d, ok, e1, e2⟩ := h
      have : s = r := by omega
      subst this
      have : c = a := by omega
      subst this
      subst e2
      exact no ok

/-- A plate cannot leave its layers while its foot is not above the box. -/
theorem layer_hits {r : Nat} (hr : r < D.N) {a b c : Int} (a0 : 0 ≤ a) (a1 : a ≤ D.X) (b0 : 0 ≤ b)
    (b1 : b ≤ D.H) (hc : c = 1 ∨ c = -1) : ¬ Apart ((D.plate r).at ⟨a, c, b⟩) D.box := by
  intro h
  have g := D.mid_range (k := .foot r) hr
  have solid : ∀ y : Int, (y = 4 * r + 3 ∨ y = 4 * r - 1) → D.box (D.mid (.foot r) + a) y b := by
    intro y hy
    refine ⟨?_, ?_⟩
    · simp only [block]
      omega
    · rintro s hs (h | h | h)
      · omega
      · obtain ⟨e, _, h, q, t, h1, h2, h3, h4, h5, h6⟩ := h
        have := D.mid_apart (k := .foot r) (l := .tip h q t) hr ⟨h1, by omega, h4⟩ (u := a)
          (v := D.mid (.foot r) + a - D.mid (.tip h q t)) (by omega) (by omega) (by omega)
        exact absurd this.1 (by simp)
      · omega
  rcases hc with rfl | rfl
  · refine h (D.mid (.foot r) + a) (4 * r + 3) b (Or.inr (Or.inr (Or.inr ?_))) (solid _ (.inl rfl))
    simp only [foot]
    omega
  · refine h (D.mid (.foot r) + a) (4 * r - 1) b (Or.inr (Or.inl ?_)) (solid _ (.inr rfl))
    refine ⟨by simp only; omega, Or.inl ?_⟩
    simp only
    omega
/-! ### Two plates -/

/-- When plate `h` stands in its place and the later plate `q` is moved back by `c`, they meet only
at `c = 0` and only if their relative place is forbidden. For `c > 0` this is used when the kit is
put together. -/
theorem clear_of {h q : Nat} (hq : h < q) (qN : q < D.N) {a b a' b' c : Int} (a0 : 0 ≤ a)
    (a1 : a ≤ D.X) (a0' : 0 ≤ a') (a1' : a' ≤ D.X) (c0 : 0 ≤ c)
    (side : (q < D.m ∧ -D.H < b - b') ∨ (D.m ≤ q ∧ c ≤ 1 ∧ b - b' < D.H))
    (rule : c = 0 → h < D.m → -D.H ≤ b - b' → ¬ D.bad h q (a - a') (b - b')) :
    Apart ((D.plate h).at ⟨a, 0, b⟩) ((D.plate q).at ⟨a', c, b'⟩) := by
  intro x y z u v
  have u : D.plate h (x - a) (y - 0) (z - b) := u
  have v : D.plate q (x - a') (y - c) (z - b') := v
  have low := (D.plate_range qN v).2.2.1
  rcases u with u | u | u | u
  · have := u.1
    omega
  · have := u.1
    omega
  · obtain ⟨hm, p, t, u1, u2, u3, u4⟩ := u
    have lv := D.level_range t
    rcases v with v | v | v | v
    · obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
      have v6 := v6.resolve_right fun no => no ⟨h, p, t, hm, hq, by omega, u2, by omega, by omega⟩
      unfold bar at v6
      split at v6 <;> omega
    · obtain ⟨v1, ⟨v2, v3⟩ | ⟨h', t', d, e, v2, v3, v4, v5, v6, v7, v8, v9⟩⟩ := v
      · have := D.mid_apart (k := .foot q) (l := .tip h p t) qN ⟨hm, u1, u2⟩ (u := a') (v := a)
          (by omega) (by omega) (by omega)
        exact absurd this.1 (by simp)
      · have := D.mid_apart (k := .tip h' q t') (l := .tip h p t) ⟨v2, v3, qN⟩ ⟨hm, u1, u2⟩
          (u := d + a') (v := a) (by omega) (by omega) (by omega)
        obtain ⟨e1, e2⟩ := this
        injection e1 with e3 e4 e5
        subst e3 e4 e5
        have : c = 0 := by omega
        have ez : e = b - b' := by omega
        have ed : d = a - a' := by omega
        subst ez ed
        exact rule this hm (by omega) v4
    · obtain ⟨v1, p', t', v2, v3, v4, v5⟩ := v
      have := D.mid_apart (k := .tip q p' t') (l := .tip h p t) ⟨v1, v2, v3⟩ ⟨hm, u1, u2⟩
        (u := a') (v := a) (by omega) (by omega) (by omega)
      have e := this.1
      injection e with e
      omega
    · obtain ⟨v1, v2, v3⟩ := v
      have := D.mid_apart (k := .foot q) (l := .tip h p t) qN ⟨hm, u1, u2⟩ (u := a') (v := a)
        (by omega) (by omega) (by omega)
      exact absurd this.1 (by simp)
  · have := u.2.1
    omega

/-- A forbidden relative place is a collision. -/
theorem meets {h q : Nat} (hm : h < D.m) (hq : h < q) (qN : q < D.N) {a b a' b' : Int}
    (a0 : 0 ≤ a) (a1 : a ≤ D.X) (a0' : 0 ≤ a') (a1' : a' ≤ D.X) (low : -D.H ≤ b - b')
    (high : b - b' ≤ D.H) (bad : D.bad h q (a - a') (b - b')) :
    ¬ Apart ((D.plate h).at ⟨a, 0, b⟩) ((D.plate q).at ⟨a', 0, b'⟩) := by
  intro f
  have both : ∀ t : Bool, ((t = true ∧ -D.H ≤ b - b' ∧ b - b' ≤ 0) ∨
      (t = false ∧ 1 ≤ b - b' ∧ b - b' ≤ D.H)) → False := by
    intro t ht
    refine f (D.mid (.tip h q t) + a) (4 * q) (D.level t + b)
      (Or.inr (Or.inr (Or.inl ⟨hm, q, t, hq, qN, by simp only; omega, Or.inr (Or.inr ?_)⟩)))
      (Or.inr (Or.inl ⟨by simp only; omega, Or.inr ⟨h, t, a - a', b - b', hm, hq, bad, by omega,
        by omega, by simp only; omega, by simp only; omega, ht⟩⟩))
    simp only
    omega
  by_cases s : b - b' ≤ 0
  · exact both true (.inl ⟨rfl, low, s⟩)
  · exact both false (.inr ⟨rfl, by omega, high⟩)

/-! ### Every plate is one piece -/

/-- The sheet has no slot in the zones in which the plate has something. -/
theorem no_slot {r : Nat} {k : Zone} (hk : D.Ok k)
    (own : ∀ h q t, h < r → r < q → k ≠ .tip h q t) {d x : Int} (d0 : -D.X ≤ d) (d1 : d ≤ D.X)
    (e : x = D.mid k + d) : ¬ D.Slot r x := by
  rintro ⟨h, q, t, h1, h2, h3, h4, h5, h6⟩
  have := D.mid_apart (k := k) (l := .tip h q t) hk ⟨h1, by omega, h4⟩ (u := d)
    (v := x - D.mid (.tip h q t)) (by omega) (by omega) (by omega)
  exact own h q t h2 h3 this.1

theorem plate_whole {r : Nat} (hr : r < D.N) : Whole (D.plate r) := by
  have g := D.mid_range (k := .foot r) hr
  have l := D.low_le r
  have br := D.bar_range r
  have row : ∀ x : Int, -D.X ≤ x → x ≤ D.len - D.X - 1 → D.plate r x (4 * r + 1) (D.bar r) :=
    fun x h0 h1 => Or.inl ⟨rfl, h0, h1, br.1, br.2, .inl rfl⟩
  have home := row (D.mid (.foot r)) (by omega) (by omega)
  -- from the sheet to the root
  have flat : ∀ x y z, D.sheet r x y z →
      Path (D.plate r) x y z (D.mid (.foot r)) (4 * r + 1) (D.bar r) := by
    rintro x y z ⟨rfl, h1, h2, h3, h4, h5⟩
    have up : Path (D.plate r) x (4 * r + 1) z x (4 * r + 1) (D.bar r) := by
      rcases h5 with h5 | h5
      · rw [h5]
        exact .start (row x h1 h2)
      · exact path_z _ _ fun t ht => Or.inl ⟨rfl, h1, h2, by omega, by omega, .inr h5⟩
    exact up.trans (path_x _ _ fun t ht => row t (by omega) (by omega))
  -- the sheet behind and in front of something
  have base : ∀ (k : Zone) (d x z : Int), D.Ok k → (∀ h q t, h < r → r < q → k ≠ .tip h q t) → -D.X ≤ d →
      d ≤ D.X → x = D.mid k + d → 0 ≤ z → z ≤ D.H → D.sheet r x (4 * r + 1) z := by
    intro k d x z hk own d0 d1 e z0 z1
    have := D.mid_range hk
    exact ⟨rfl, by omega, by omega, by omega, z1, .inr (D.no_slot hk own d0 d1 e)⟩
  refine whole_of_root _ _ _ home fun x y z h => ?_
  rcases h with h | h | h | h
  · exact flat _ _ _ h
  · have here : D.plate r x y z := Or.inr (Or.inl h)
    have back : D.sheet r x (4 * r + 1) z := by
      obtain ⟨h1, ⟨h2, h3⟩ | ⟨h', t, d, e, a1, a2, _, a3, a4, a5, a6, a7⟩⟩ := h
      · exact base (.foot r) 0 x z hr (fun _ _ _ _ _ => by simp) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      · refine base (.tip h' r t) d x z ⟨a1, a2, hr⟩ ?_ a3 a4 a5 ?_ ?_
        · intro h q t' _ h2 e
          injection e with _ e
          omega
        · rcases a7 with ⟨rfl, a7⟩ | ⟨rfl, a7⟩ <;> simp only [level, if_true, Bool.false_eq_true,
            if_false] at a6 <;> omega
        · rcases a7 with ⟨rfl, a7⟩ | ⟨rfl, a7⟩ <;> simp only [level, if_true, Bool.false_eq_true,
            if_false] at a6 <;> omega
    have y0 := h.1
    exact (Path.near here (.inl back) (by omega)).trans (flat _ _ _ back)
  · obtain ⟨hm, q, t, h2, h3, h4, h5⟩ := h
    have lv := D.level_range t
    have back : D.sheet r x (4 * r + 1) 0 := by
      refine base (.tip r q t) 0 x 0 ⟨hm, h2, h3⟩ ?_ (by omega) (by omega) (by omega) (by omega)
        (by omega)
      intro h q t' h1 _ e
      injection e with e
      omega
    have run : ∀ t', 4 * (r : Int) + 2 ≤ t' → t' ≤ 4 * q - 1 → D.plate r x t' 0 := fun t' a b =>
      Or.inr (Or.inr (Or.inl ⟨hm, q, t, h2, h3, h4, .inl ⟨a, b, rfl⟩⟩))
    have post : ∀ z, 0 ≤ z → z ≤ D.level t → D.plate r x (4 * q - 1) z := fun z a b =>
      Or.inr (Or.inr (Or.inl ⟨hm, q, t, h2, h3, h4, .inr (.inl ⟨rfl, a, b⟩)⟩))
    have tip : D.plate r x (4 * q) (D.level t) :=
      Or.inr (Or.inr (Or.inl ⟨hm, q, t, h2, h3, h4, .inr (.inr ⟨rfl, rfl⟩)⟩))
    have home' : ∀ y, 4 * (r : Int) + 2 ≤ y → y ≤ 4 * q - 1 →
        Path (D.plate r) x y 0 (D.mid (.foot r)) (4 * r + 1) (D.bar r) := by
      intro y a b
      have p1 : Path (D.plate r) x y 0 x (4 * r + 2) 0 :=
        path_y _ _ fun t ht => run t (by omega) (by omega)
      have p2 : Path (D.plate r) x (4 * r + 2) 0 x (4 * r + 1) 0 :=
        .near (run _ (by omega) (by omega)) (.inl back) (by omega)
      exact (p1.trans p2).trans (flat _ _ _ back)
    have home'' : ∀ z, 0 ≤ z → z ≤ D.level t →
        Path (D.plate r) x (4 * q - 1) z (D.mid (.foot r)) (4 * r + 1) (D.bar r) := by
      intro z a b
      have p1 : Path (D.plate r) x (4 * q - 1) z x (4 * q - 1) 0 :=
        path_z _ _ fun t ht => post t (by omega) (by omega)
      exact p1.trans (home' _ (by omega) (by omega))
    rcases h5 with ⟨a, b, rfl⟩ | ⟨rfl, a, b⟩ | ⟨rfl, rfl⟩
    · exact home' y a b
    · exact home'' z a b
    · exact (Path.near tip (post _ lv.1 (Int.le_refl _)) (by omega)).trans
        (home'' _ lv.1 (Int.le_refl _))
  · have here : D.plate r x y z := Or.inr (Or.inr (Or.inr h))
    obtain ⟨h1, h2, h3⟩ := h
    have back : D.sheet r x (4 * r + 1) z :=
      base (.foot r) 0 x z hr (fun _ _ _ _ _ => by simp) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    exact (Path.near here (.inl back) (by omega)).trans (flat _ _ _ back)

/-! ### The box and its slabs are one piece -/

/-- The part of the box between two flat cuts. -/
def part (j : Nat) : Solid := fun x y z => D.box x y z ∧ 4 * (j : Int) - 4 ≤ y ∧ y < 4 * j

theorem floor_box {x y z : Int} (b : D.block x y z) (e : z = -D.H - 1) : D.box x y z := by
  refine ⟨b, ?_⟩
  rintro r hr (h | h | ⟨_, c, d, ok, _, h⟩)
  · omega
  · omega
  · have := D.inside _ _ _ ok
    omega

/-- From every cube of a slab a way leads down to the floor and along it to the corner. -/
theorem to_corner {j : Nat} {x y z : Int} (h : D.part j x y z) :
    Path (D.part j) x y z (-D.X - 1) (4 * j - 1) (-D.H - 1) := by
  have tall := D.tall
  have len := D.len_nonneg
  -- along the floor
  have floor : ∀ x y, D.block x y (-D.H - 1) → 4 * (j : Int) - 4 ≤ y → y < 4 * j →
      Path (D.part j) x y (-D.H - 1) (-D.X - 1) (4 * j - 1) (-D.H - 1) := by
    intro x y b y0 y1
    have b' := b
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b'
    have jN : (j : Int) ≤ D.N := by omega
    have p1 : Path (D.part j) x y (-D.H - 1) (-D.X - 1) y (-D.H - 1) :=
      path_x _ _ fun t ht => ⟨D.floor_box ⟨by omega, by omega, b3, b4, b5, b6⟩ rfl, y0, y1⟩
    exact p1.trans (path_y _ _ fun t ht =>
      ⟨D.floor_box ⟨by omega, by omega, by omega, by omega, b5, b6⟩ rfl, by omega, by omega⟩)
  -- straight down
  have down : ∀ x y z, D.part j x y z → (∀ t, t ≤ z → -D.H - 1 ≤ t → D.box x y t) →
      Path (D.part j) x y z (-D.X - 1) (4 * j - 1) (-D.H - 1) := by
    intro x y z h col
    obtain ⟨⟨b, _⟩, y0, y1⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
    have p1 : Path (D.part j) x y z x y (-D.H - 1) :=
      path_z _ _ fun t ht => ⟨col t (by omega) (by omega), y0, y1⟩
    exact p1.trans (floor x y ⟨b1, b2, b3, b4, by omega, by omega⟩ y0 y1)
  have whole := h
  obtain ⟨⟨b, free⟩, y0, y1⟩ := h
  have bb := b
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bb
  by_cases front : y = -1
  · refine down x y z whole fun t t0 t1 => ⟨⟨b1, b2, b3, b4, by omega, by omega⟩, ?_⟩
    rintro r hr (h | h | h) <;> omega
  have e := Int.toNat_of_nonneg (show 0 ≤ y / 4 by omega)
  obtain ⟨r, rN, r0, r1⟩ : ∃ r : Nat, r < D.N ∧ 4 * (r : Int) ≤ y ∧ y ≤ 4 * r + 3 :=
    ⟨(y / 4).toNat, by omega⟩
  have f := free r rN
  by_cases flat : y ≤ 4 * r + 1
  · refine down x y z whole fun t t0 t1 => ⟨⟨b1, b2, b3, b4, by omega, by omega⟩, ?_⟩
    rintro s hs (h | h | h)
    · exact f (.inl (by omega))
    · omega
    · omega
  have wall : D.box x (4 * r + 3) z := by
    refine ⟨⟨b1, b2, by omega, by omega, b5, b6⟩, ?_⟩
    rintro s hs (h | ⟨h1, h2, h3⟩ | h)
    · omega
    · have : s = r := by omega
      subst this
      exact f (.inr (.inl ⟨by omega, h2, h3⟩))
    · omega
  have rest := down x (4 * r + 3) z ⟨wall, by omega, by omega⟩ fun t t0 t1 => by
    refine ⟨⟨b1, b2, by omega, by omega, by omega, by omega⟩, ?_⟩
    rintro s hs (h | ⟨h1, h2, h3⟩ | h)
    · omega
    · have : s = r := by omega
      subst this
      exact f (.inr (.inl ⟨by omega, by omega, h3⟩))
    · omega
  by_cases back : y = 4 * r + 3
  · rw [back]
    exact rest
  · exact (Path.near whole ⟨wall, by omega, by omega⟩ (by omega)).trans rest

theorem corner {j : Nat} (h : j ≤ D.N) : D.part j (-D.X - 1) (4 * j - 1) (-D.H - 1) :=
  have := D.len_nonneg
  ⟨D.floor_box (by simp only [block]; omega) rfl, by omega, by omega⟩

theorem part_whole {j : Nat} (h : j ≤ D.N) : Whole (D.part j) :=
  whole_of_root _ _ _ (D.corner h) fun _ _ _ h => D.to_corner h

theorem _root_.PairSolids.Path.mono {C C' : Solid} (sub : ∀ x y z, C x y z → C' x y z)
    {x y z a b c : Int} (p : Path C x y z a b c) : Path C' x y z a b c := by
  induction p with
  | start h => exact .start (sub _ _ _ h)
  | next _ h n ih => exact .next ih (sub _ _ _ h) n

theorem in_part {x y z : Int} (h : D.box x y z) : ∃ j, j ≤ D.N ∧ D.part j x y z := by
  obtain ⟨⟨_, _, b3, b4, _⟩, _⟩ := id h
  have e := Int.toNat_of_nonneg (show 0 ≤ (y + 4) / 4 by omega)
  exact ⟨((y + 4) / 4).toNat, by omega, h, by omega, by omega⟩

theorem box_whole : Whole D.box := by
  have len := D.len_nonneg
  refine whole_of_root (-D.X - 1) (-1) (-D.H - 1) (D.corner (j := 0) (Nat.zero_le _)).1 ?_
  intro x y z h
  obtain ⟨j, hj, p⟩ := D.in_part h
  refine ((D.to_corner p).mono fun _ _ _ h => h.1).trans ?_
  exact path_y _ _ fun t ht => D.floor_box (by simp only [block]; omega) rfl
/-! ### Putting the kit together -/

theorem slides_y {C F : Solid} {a b : Int} : ∀ n : Nat,
    (∀ t : Int, 0 ≤ t → t ≤ n → Apart (C.at ⟨a, t, b⟩) F) → Slides C F ⟨a, n, b⟩ ⟨a, 0, b⟩ := by
  have key : ∀ (n k : Nat), (∀ t : Int, 0 ≤ t → t ≤ n + k → Apart (C.at ⟨a, t, b⟩) F) →
      Slides C F ⟨a, (n + k : Nat), b⟩ ⟨a, n, b⟩ := by
    intro n k
    induction k generalizing n with
    | zero => exact fun h => .start (h n (by omega) (by omega))
    | succ k ih =>
      intro h
      have p := ih (n + 1) fun t h0 h1 => h t h0 (by omega)
      rw [show n + 1 + k = n + (k + 1) by omega] at p
      exact .next p (h n (by omega) (by omega)) (by simp only; omega)
  intro n h
  have p := key 0 n fun t h0 h1 => h t h0 (by omega)
  rwa [Nat.zero_add] at p

theorem slides_z {C F : Solid} {a c b : Int} : ∀ n : Nat,
    (∀ t : Int, b ≤ t → t ≤ b + n → Apart (C.at ⟨a, c, t⟩) F) →
    Slides C F ⟨a, c, b + n⟩ ⟨a, c, b⟩ := by
  have key : ∀ (n k : Nat), (∀ t : Int, b ≤ t → t ≤ b + n + k → Apart (C.at ⟨a, c, t⟩) F) →
      Slides C F ⟨a, c, b + (n + k : Nat)⟩ ⟨a, c, b + n⟩ := by
    intro n k
    induction k generalizing n with
    | zero => exact fun h => .start (h _ (by omega) (by omega))
    | succ k ih =>
      intro h
      have p := ih (n + 1) fun t h0 h1 => h t h0 (by omega)
      rw [show n + 1 + k = n + (k + 1) by omega] at p
      exact .next p (h _ (by omega) (by omega)) (by simp only; omega)
  intro n h
  have p := key 0 n fun t h0 h1 => h t h0 (by omega)
  rwa [Nat.zero_add, show b + ((0 : Nat) : Int) = b by omega] at p

/-- The places of the plates when the kit is put together. Plates may be missing. -/
def Legal (s : Nat → Int → Int → Prop) : Prop :=
  (∀ r a b, s r a b → r < D.N ∧ D.spot r a b) ∧
    ∀ h q a b a' b', h < q → h < D.m → s h a b → s q a' b' → ¬ D.bad h q (a - a') (b - b')

/-- A slab comes along y from behind. -/
theorem slab_comes {s : Nat → Int → Int → Prop} (ok : D.Legal s) {j : Nat} (jN : j ≤ D.N)
    {t : Int} (t0 : 0 ≤ t) :
    Apart ((D.part j).at ⟨0, t, 0⟩) fun x y z => (∃ i, i < j ∧ D.part i x y z) ∨
      ∃ r a b, r < j ∧ s r a b ∧ (D.plate r).at ⟨a, 0, b⟩ x y z := by
  rintro x y z u (⟨i, ij, _, _, v⟩ | ⟨r, a, b, rj, h, v⟩)
  · have := u.2.1
    simp only at this
    omega
  · have u : D.part j (x - 0) (y - t) (z - 0) := u
    have v : D.plate r (x - a) (y - 0) (z - b) := v
    obtain ⟨⟨_, free⟩, y0, y1⟩ := u
    obtain ⟨rN, sp⟩ := ok.1 _ _ _ h
    have i := D.inside _ _ _ sp
    have g := D.plate_range rN v
    have l := D.low_le r
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have f := free k (by omega)
    by_cases lay : y - t ≤ 4 * k + 1
    · exact f (.inl ⟨by omega, by omega⟩)
    · rcases v with v | v | v | v
      · have := v.1
        omega
      · have := v.1
        omega
      · obtain ⟨h1, q, t', h2, h3, h4, h5⟩ := v
        have lv := D.level_range t'
        exact f (.inr (.inl ⟨by omega, by omega, r, q, t', h1, by omega, by omega, h3, by omega,
          by omega⟩))
      · obtain ⟨h1, h2, h3⟩ := v
        have : k = r := by omega
        subst this
        exact f (.inr (.inr ⟨by omega, a, b, sp, by omega, by omega⟩))

/-- A plate on its way in, moved back by `c`. Hidden plates come along y. Loose plates come down from
above, one layer behind their place. -/
theorem plate_comes {s : Nat → Int → Int → Prop} (ok : D.Legal s) {r : Nat} {a b c t : Int}
    (here : s r a b) (c0 : 0 ≤ c) (bt : b ≤ t)
    (way : (r < D.m ∧ t = b) ∨ (D.m ≤ r ∧ c = 1) ∨ (c = 0 ∧ t = b)) :
    Apart ((D.plate r).at ⟨a, c, t⟩) fun x y z => (∃ i, i ≤ r ∧ D.part i x y z) ∨
      ∃ h a b, h < r ∧ s h a b ∧ (D.plate h).at ⟨a, 0, b⟩ x y z := by
  obtain ⟨rN, sp⟩ := ok.1 _ _ _ here
  have i := D.inside _ _ _ sp
  rintro x y z u (⟨i, ij, _, _, v⟩ | ⟨h, a', b', hr, there, v⟩)
  · have u : D.plate r (x - a) (y - c) (z - t) := u
    have g := D.plate_range rN u
    omega
  · have i' := D.inside _ _ _ (ok.1 _ _ _ there).2
    have tall := D.tall
    by_cases hm : h < D.m
    · refine D.clear_of hr rN i'.1 i'.2.1 i.1 i.2.1 c0 ?_ ?_ x y z v u
      · by_cases rm : r < D.m
        · exact .inl ⟨rm, by omega⟩
        · exact .inr ⟨by omega, by omega, by omega⟩
      · intro e _ _
        have : t = b := by omega
        subst this
        exact ok.2 _ _ _ _ _ _ hr hm there here
    · -- two loose plates
      have u : D.plate r (x - a) (y - c) (z - t) := u
      have v : D.plate h (x - a') (y - 0) (z - b') := v
      have g := D.plate_range rN u
      rcases v with v | v | v | v
      · have := v.1
        omega
      · have := v.1
        omega
      · exact hm v.1
      · have := v.2.1
        omega
/-- Two loose plates lie in different layers. -/
theorem loose_apart {h q : Nat} (hm : D.m ≤ h) (hq : h < q) (qN : q < D.N) (a b a' b' : Int) :
    Apart ((D.plate h).at ⟨a, 0, b⟩) ((D.plate q).at ⟨a', 0, b'⟩) := by
  intro x y z u v
  have u : D.plate h (x - a) (y - 0) (z - b) := u
  have v : D.plate q (x - a') (y - 0) (z - b') := v
  have g := D.plate_range qN v
  rcases u with v | v | v | v
  · have := v.1
    omega
  · have := v.1
    omega
  · have := v.1
    omega
  · have := v.2.1
    omega

end Plan

theorem Apart.symm {C D : Solid} (h : Apart C D) : Apart D C := fun x y z d c => h x y z c d

/-! ### From rules to solids -/

/-- The number of a plate. Hidden plates come first. -/
def code : Part m n → Nat
  | .hidden i => i
  | .loose i => m + i

theorem code_lt (p : Part m n) : code p < m + n := by
  cases p with
  | hidden i => exact Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)
  | loose i => exact Nat.add_lt_add_left i.2 m

theorem code_inj {p q : Part m n} (h : code p = code q) : p = q := by
  cases p with
  | hidden i =>
    cases q with
    | hidden j => exact congrArg _ (Fin.ext h)
    | loose j =>
      have := i.2
      simp only [code] at h
      omega
  | loose i =>
    cases q with
    | hidden j =>
      have := j.2
      simp only [code] at h
      omega
    | loose j =>
      simp only [code] at h
      exact congrArg _ (Fin.ext (by omega))

/-- The drawing for the rules `R`. -/
def Rules.plan (R : Rules m n) : Plan where
  X := R.wide
  H := R.high
  m := m
  N := m + n
  spot r a b := ∃ p, code p = r ∧ R.Room p ⟨a, b⟩
  bad h q d e := ∃ i p, i.val = h ∧ code p = q ∧
    (R.clash i p d e ∨ ∃ j, p = .hidden j ∧ R.clash j (.hidden i) (-d) (-e))
  tall := R.tall
  few := Nat.le_add_right _ _
  inside := by
    rintro r a b ⟨p, rfl, h⟩
    cases p with
    | hidden i =>
      obtain ⟨_, h1, h2, h3, h4⟩ := h
      simp only at h1 h2 h3 h4
      exact ⟨h1, h2, h3, by omega, fun _ => h4⟩
    | loose i =>
      obtain ⟨_, h1, h2, h3, h4⟩ := h
      simp only at h1 h2 h3 h4
      refine ⟨h1, h2, h3, h4, fun h => ?_⟩
      simp only [code] at h
      omega

/-- The box and the plates for the rules `R`. -/
def Rules.kit (R : Rules m n) : Kit (Part m n) where
  box := R.plan.box
  shape p := R.plan.plate (code p)
  window := R.plan.block

theorem Rules.spot_iff (R : Rules m n) (p : Part m n) (a : Spot) :
    R.plan.spot (code p) a.x a.z ↔ R.Room p a :=
  ⟨fun ⟨_, e, h⟩ => code_inj e ▸ h, fun h => ⟨p, rfl, h⟩⟩

theorem Rules.room_range (R : Rules m n) {p : Part m n} {a : Spot} (h : R.Room p a) :
    0 ≤ a.x ∧ a.x ≤ R.wide ∧ 0 ≤ a.z ∧ a.z ≤ R.high ∧ (code p < m → a.z < R.high) :=
  R.plan.inside _ _ _ ((R.spot_iff p a).2 h)

/-- The places next to allowed ones: one step around the window. In the row above it there are only
loose plates that went straight up. -/
def Rules.Close (R : Rules m n) (p : Part m n) (a : Spot) : Prop :=
  -1 ≤ a.x ∧ a.x ≤ R.wide + 1 ∧ -1 ≤ a.z ∧ (a.z ≤ R.high ∨ R.Out p a)

theorem out_loose {R : Rules m n} {p : Part m n} {a : Spot} (h : R.Out p a) :
    m ≤ code p ∧ 0 ≤ a.x ∧ a.x ≤ R.wide ∧ a.z = R.high + 1 := by
  cases p with
  | hidden i => exact h.elim
  | loose i => exact ⟨Nat.le_add_right _ _, h⟩

/-- **The solids know the rules.** For plates at places close to the window the solids share no cube
exactly when every plate is at an allowed place or just out and all pair rules hold. -/
theorem Rules.free_iff (R : Rules m n) {u : Part m n → Option Spot}
    (close : ∀ p a, u p = some a → R.Close p a) :
    R.kit.Free (lift u) ↔ (∀ p a, u p = some a → R.Room p a ∨ R.Out p a) ∧ R.Agree u := by
  have up : ∀ p a, u p = some a → lift u p = some ⟨a.x, 0, a.z⟩ := fun p a h => by
    simp only [lift, h, Option.map_some']
  constructor
  · rintro ⟨one, two⟩
    have room : ∀ p a, u p = some a → R.Room p a ∨ R.Out p a := by
      intro p a h
      obtain ⟨c1, c2, c3, c4⟩ := close p a h
      rcases c4 with c4 | c4
      · refine .inl ((R.spot_iff p a).1 (Classical.byContradiction fun no => ?_))
        exact R.plan.foot_hits (code_lt p) no c1 c2 c3 c4 (one p _ (up p a h))
      · exact .inr c4
    refine ⟨room, ?_⟩
    intro h q a b ne ha hb low bad
    have hid : (code (.hidden h : Part m n)) < m := h.2
    have ra : R.Room (.hidden h) a := (room _ _ ha).resolve_right fun o => o.elim
    have ga := R.room_range ra
    have gb : 0 ≤ b.x ∧ b.x ≤ R.wide ∧ 0 ≤ b.z ∧ (code q < m → b.z < R.high) := by
      rcases room _ _ hb with r | r
      · have := R.room_range r
        exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2⟩
      · have := out_loose r
        exact ⟨this.2.1, this.2.2.1, by omega, fun _ => by omega⟩
    have gh := ga.2.2.2.2 hid
    rcases Nat.lt_trichotomy (code (.hidden h : Part m n)) (code q) with l | l | l
    · refine R.plan.meets (h := code (.hidden h : Part m n)) (q := code q) hid l (code_lt q)
        ga.1 ga.2.1 gb.1 gb.2.1 low ?_ ⟨h, q, rfl, rfl, .inl bad⟩ (two _ _ _ _ ne (up _ _ ha)
          (up _ _ hb))
      show a.z - b.z ≤ (R.high : Int)
      omega
    · exact ne (code_inj l)
    · cases q with
      | loose j =>
        simp only [code] at l
        omega
      | hidden j =>
        have gb' := gb.2.2.2 j.2
        refine R.plan.meets (h := code (.hidden j : Part m n)) (q := code (.hidden h : Part m n))
          j.2 l (code_lt _) gb.1 gb.2.1 ga.1 ga.2.1 ?_ ?_ ⟨j, .hidden h, rfl, rfl, .inr ⟨h, rfl, ?_⟩⟩
          (two _ _ _ _ ne.symm (up _ _ hb) (up _ _ ha))
        · show -(R.high : Int) ≤ b.z - a.z
          omega
        · show b.z - a.z ≤ (R.high : Int)
          omega
        · rwa [Int.neg_sub, Int.neg_sub]
  · rintro ⟨room, agree⟩
    have down : ∀ p d, lift u p = some d → ∃ a, u p = some a ∧ d = ⟨a.x, 0, a.z⟩ := by
      intro p d h
      simp only [lift, Option.map_eq_some'] at h
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, h1, h2.symm⟩
    constructor
    · intro p d h
      obtain ⟨a, ha, rfl⟩ := down p d h
      refine R.plan.fits (code_lt p) ?_
      rcases room p a ha with r | r
      · exact .inl ((R.spot_iff p a).2 r)
      · exact .inr (out_loose r)
    · have half : ∀ p q a b, code p < code q → u p = some a → u q = some b →
          Apart ((R.kit.shape p).at ⟨a.x, 0, a.z⟩) ((R.kit.shape q).at ⟨b.x, 0, b.z⟩) := by
        intro p q a b l ha hb
        cases p with
        | loose i => exact R.plan.loose_apart (Nat.le_add_right _ _) l (code_lt q) _ _ _ _
        | hidden i =>
          have ra : R.Room (.hidden i) a := (room _ _ ha).resolve_right fun o => o.elim
          have ga := R.room_range ra
          have gh := ga.2.2.2.2 i.2
          have gb : 0 ≤ b.x ∧ b.x ≤ R.wide ∧ 0 ≤ b.z ∧ (code q < m → b.z < R.high) := by
            rcases room _ _ hb with r | r
            · have := R.room_range r
              exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2⟩
            · have := out_loose r
              exact ⟨this.2.1, this.2.2.1, by omega, fun _ => by omega⟩
          refine R.plan.clear_of l (code_lt q) ga.1 ga.2.1 gb.1 gb.2.1 (Int.le_refl 0) ?_ ?_
          · by_cases qm : code q < m
            · have := gb.2.2.2 qm
              exact .inl ⟨qm, by show -(R.high : Int) < a.z - b.z; omega⟩
            · exact .inr ⟨by show m ≤ code q; omega, by omega,
                by show a.z - b.z < (R.high : Int); omega⟩
          · rintro _ _ low ⟨i', p, e1, e2, bad⟩
            have low : -(R.high : Int) ≤ a.z - b.z := low
            have : i' = i := Fin.ext e1
            subst this
            have := code_inj e2
            subst this
            have ne : (.hidden i' : Part m n) ≠ p := fun e => by
              rw [e] at l
              exact Nat.lt_irrefl _ l
            rcases bad with bad | ⟨j, rfl, bad⟩
            · exact agree i' p a b ne ha hb low bad
            · refine agree j (.hidden i') b a ne.symm hb ha ?_ (by rwa [Int.neg_sub, Int.neg_sub] at bad)
              have := gb.2.2.2 j.2
              omega
      intro p q d e ne hd he
      obtain ⟨a, ha, rfl⟩ := down p d hd
      obtain ⟨b, hb, rfl⟩ := down q e he
      rcases Nat.lt_trichotomy (code p) (code q) with l | l | l
      · exact half p q a b l ha hb
      · exact absurd (code_inj l) ne
      · exact (half q p b a l hb ha).symm

/-- A plate is wholly outside the window exactly when it went out by the rules. -/
theorem Rules.away_iff (R : Rules m n) {p : Part m n} {a : Spot} (h : R.Room p a ∨ R.Out p a) :
    R.kit.Away p ⟨a.x, 0, a.z⟩ ↔ R.Out p a := by
  constructor
  · intro w
    refine h.resolve_left fun r => ?_
    have g := R.room_range r
    have f := R.plan.mid_range (k := .foot (code p)) (code_lt p)
    have N := code_lt p
    have f2 : R.plan.mid (.foot (code p)) + (2 * R.wide + 2) ≤ R.plan.len := f.2
    refine w (R.plan.mid (.foot (code p)) + a.x) (4 * code p + 2) a.z
      (Or.inr (Or.inr (Or.inr ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩))) ?_
    show -(R.wide : Int) - 1 ≤ _ ∧ _ ∧ -1 ≤ _ ∧ _ ≤ 4 * ((m + n : Nat) : Int) - 1 ∧
      -(R.high : Int) - 1 ≤ _ ∧ _ ≤ (R.high : Int)
    omega
  · intro o x y z u ⟨_, _, _, _, _, top⟩
    obtain ⟨o1, o2, o3, o4⟩ := out_loose o
    have g := R.plan.plate_range (code_lt p) u
    have l : R.plan.low (code p) = 0 := if_neg (by show ¬ code p < m; omega)
    have top : z ≤ (R.high : Int) := top
    simp only at g
    omega

/-! ### The steps agree -/

/-- Steps carry over along a map of places that respects the law, the way out and the push. -/
theorem Step.carry {P A B : Type} (f : A → B) {legal : (P → Option B) → Prop}
    {legal' : (P → Option A) → Prop} {away : P → B → Prop} {away' : P → A → Prop} {go : B → B}
    {go' : A → A} {G : P → Prop} {s : P → Option A} {b : P → Option B}
    (push : ∀ a, go (f a) = f (go' a))
    (law : ∀ u : P → Option A, (∀ p, G p → ∃ a, s p = some a ∧ u p = some (go' a)) →
      (∀ p, ¬ G p → u p = s p) → (legal (fun p => (u p).map f) ↔ legal' u))
    (out : ∀ u p a, legal' u → u p = some a → (away p (f a) ↔ away' p a)) :
    PairSolids.Step legal away go G (fun p => (s p).map f) b ↔
      ∃ t, PairSolids.Step legal' away' go' G s t ∧ b = fun p => (t p).map f := by
  constructor
  · rintro ⟨any, w, moved, still, ok, rest⟩
    let u : P → Option A := fun p => open Classical in if G p then (s p).map go' else s p
    have u1 : ∀ p, G p → ∃ a, s p = some a ∧ u p = some (go' a) := by
      intro p hp
      obtain ⟨d, h1, _⟩ := moved p hp
      obtain ⟨a, h1, _⟩ := Option.map_eq_some'.1 h1
      exact ⟨a, h1, by simp only [u, if_pos hp, h1, Option.map_some']⟩
    have u2 : ∀ p, ¬ G p → u p = s p := fun p hp => if_neg hp
    have same : w = fun p => (u p).map f := by
      funext p
      by_cases hp : G p
      · obtain ⟨d, h1, h2⟩ := moved p hp
        obtain ⟨a, h3, h4⟩ := u1 p hp
        simp only [h3, Option.map_some', Option.some.injEq] at h1
        rw [h2, h4, ← h1, push]
        rfl
      · rw [still p hp, u2 p hp]
    subst same
    have ok' := (law u u1 u2).1 ok
    let t : P → Option A := fun p => open Classical in
      if ∃ a, u p = some a ∧ away' p a then none else u p
    refine ⟨t, ⟨any, u, u1, u2, ok', fun p => ⟨fun a h1 h2 => if_pos ⟨a, h1, h2⟩, fun h =>
      if_neg fun ⟨a, h1, h2⟩ => h a h1 h2⟩⟩, ?_⟩
    funext p
    by_cases h : ∃ a, u p = some a ∧ away' p a
    · obtain ⟨a, h1, h2⟩ := h
      have e : t p = none := if_pos ⟨a, h1, h2⟩
      rw [e, (rest p).1 (f a) (by simp only [h1, Option.map_some']) ((out u p a ok' h1).2 h2)]
      rfl
    · have e : t p = u p := if_neg h
      rw [e]
      refine (rest p).2 fun d h1 h2 => ?_
      obtain ⟨a, h3, rfl⟩ := Option.map_eq_some'.1 h1
      exact h ⟨a, h3, (out u p a ok' h3).1 h2⟩
  · rintro ⟨t, ⟨any, u, u1, u2, ok, rest⟩, rfl⟩
    refine ⟨any, fun p => (u p).map f, ?_, ?_, (law u u1 u2).2 ok, fun p => ⟨?_, ?_⟩⟩
    · intro p hp
      obtain ⟨a, h1, h2⟩ := u1 p hp
      exact ⟨f a, by simp only [h1, Option.map_some'], by simp only [h2, Option.map_some', push]⟩
    · intro p hp
      simp only [u2 p hp]
    · intro d h1 h2
      obtain ⟨a, h3, rfl⟩ := Option.map_eq_some'.1 h1
      simp only [(rest p).1 a h3 ((out u p a ok h3).1 h2), Option.map_none']
    · intro h
      simp only [(rest p).2 fun a h1 h2 => h (f a) (by simp only [h1, Option.map_some'])
        ((out u p a ok h1).2 h2)]

/-- After a unit step from a legal arrangement every plate is close to the window. -/
theorem Rules.close_step (R : Rules m n) {s u : Part m n → Option Spot} (good : R.Good s)
    {G : Part m n → Prop} {dx dz : Int} (unit : dx.natAbs + dz.natAbs ≤ 1)
    (moved : ∀ p, G p → ∃ a, s p = some a ∧ u p = some ⟨a.x + dx, a.z + dz⟩)
    (still : ∀ p, ¬ G p → u p = s p) : ∀ p a, u p = some a → R.Close p a := by
  intro p a h
  by_cases hp : G p
  · obtain ⟨c, h1, h2⟩ := moved p hp
    rw [h2] at h
    injection h with h
    subst h
    have r := good.1 p c h1
    have g := R.room_range r
    refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, ?_⟩
    by_cases top : c.z + dz ≤ R.high
    · exact .inl top
    · refine .inr ?_
      cases p with
      | hidden i =>
        have := g.2.2.2.2 i.2
        omega
      | loose i =>
        show 0 ≤ c.x + dx ∧ c.x + dx ≤ R.wide ∧ c.z + dz = R.high + 1
        omega
  · rw [still p hp] at h
    have g := R.room_range (good.1 p a h)
    exact ⟨by omega, by omega, by omega, .inl (by omega)⟩

theorem Rules.step_iff (R : Rules m n) {s : Part m n → Option Spot} (good : R.Good s)
    (G : Part m n → Prop) (dx dy dz : Int) (b : Part m n → Option Place)
    (unit : dx.natAbs + dy.natAbs + dz.natAbs = 1) :
    R.kit.Step dx dy dz G (lift s) b ↔ dy = 0 ∧ ∃ t, R.Step dx dz G s t ∧ b = lift t := by
  by_cases flat : dy = 0
  · subst flat
    refine Iff.trans ?_ (and_iff_right rfl).symm
    refine Step.carry (fun a : Spot => (⟨a.x, 0, a.z⟩ : Place)) (fun a => rfl) ?_ ?_
    · intro u moved still
      exact R.free_iff (R.close_step good (by omega) moved still)
    · intro u p a ok h
      exact R.away_iff (ok.1 p a h)
  · refine ⟨?_, fun h => absurd h.1 flat⟩
    rintro ⟨⟨p, hp⟩, u, moved, _, ⟨one, _⟩, _⟩
    obtain ⟨d, h1, h2⟩ := moved p hp
    obtain ⟨a, h3, rfl⟩ := Option.map_eq_some'.1 h1
    have g := R.room_range (good.1 p a h3)
    have hit := one p _ h2
    simp only [show dx = 0 by omega, show dz = 0 by omega, Int.add_zero, Int.zero_add] at hit
    exact absurd hit (R.plan.layer_hits (code_lt p) g.1 g.2.1 g.2.2.1 g.2.2.2.1 (by omega))

/-! ### Putting the kit together -/

theorem Slides.mono {C F F' : Solid} (sub : ∀ x y z, F' x y z → F x y z) {d e : Place}
    (h : Slides C F d e) : Slides C F' d e := by
  induction h with
  | start a => exact .start fun x y z c f => a x y z c (sub _ _ _ f)
  | next _ a n ih => exact .next ih (fun x y z c f => a x y z c (sub _ _ _ f)) n

theorem Rules.builds (R : Rules m n) {s : Part m n → Option Spot} (good : R.Good s) :
    R.kit.Builds (m + n) (lift s) := by
  let w : Nat → Int → Int → Prop := fun r a b => ∃ p, code p = r ∧ s p = some ⟨a, b⟩
  have legal : R.plan.Legal w := by
    constructor
    · rintro r a b ⟨p, rfl, h⟩
      exact ⟨code_lt p, p, rfl, good.1 p _ h⟩
    · rintro h q a b a' b' hq hm ⟨p, rfl, hp⟩ ⟨p', rfl, hp'⟩ ⟨i, p2, e1, e2, bad⟩
      have e1 : code (.hidden i : Part m n) = code p := e1
      have := code_inj e1
      subst this
      have := code_inj e2
      subst this
      have ne : (.hidden i : Part m n) ≠ p2 := fun e => by
        rw [e] at hq
        exact Nat.lt_irrefl _ hq
      have g := R.room_range (good.1 _ _ hp)
      have g' := R.room_range (good.1 _ _ hp')
      simp only at g g'
      rcases bad with bad | ⟨j, rfl, bad⟩
      · exact good.2 i p2 _ _ ne hp hp' (by simp only; omega) bad
      · refine good.2 j (.hidden i) _ _ ne.symm hp' hp (by simp only; omega) ?_
        rwa [Int.neg_sub, Int.neg_sub] at bad
  have down : ∀ p d, lift s p = some d → ∃ a, s p = some a ∧ d = ⟨a.x, 0, a.z⟩ := by
    intro p d h
    obtain ⟨a, h1, h2⟩ := Option.map_eq_some'.1 h
    exact ⟨a, h1, h2.symm⟩
  refine ⟨fun x y z h => R.plan.in_part h, fun j hj => R.plan.part_whole hj, code,
    fun p q => code_inj, code_lt, ?_, ?_⟩
  · intro j hj far
    refine ⟨⟨0, far, 0⟩, Int.le_refl _, Slides.mono ?_ (Plan.slides_y far fun t t0 _ =>
      R.plan.slab_comes legal hj t0)⟩
    rintro x y z (h | ⟨p, e, pj, he, h⟩)
    · exact .inl h
    · obtain ⟨a, ha, rfl⟩ := down p e he
      exact .inr ⟨code p, a.x, a.z, pj, ⟨p, rfl, ha⟩, h⟩
  · intro p e he far
    obtain ⟨a, ha, rfl⟩ := down p e he
    have g := R.room_range (good.1 _ _ ha)
    have sub : ∀ x y z, ((∃ i, i ≤ code p ∧ R.kit.slab i x y z) ∨ ∃ q e, code q < code p ∧
        lift s q = some e ∧ (R.kit.shape q).at e x y z) →
        ((∃ i, i ≤ code p ∧ R.plan.part i x y z) ∨ ∃ h a b, h < code p ∧ w h a b ∧
          (R.plan.plate h).at ⟨a, 0, b⟩ x y z) := by
      rintro x y z (h | ⟨q, e, pj, he, h⟩)
      · exact .inl h
      · obtain ⟨c, hc, rfl⟩ := down q e he
        exact .inr ⟨code q, c.x, c.z, pj, ⟨q, rfl, hc⟩, h⟩
    by_cases hm : code p < m
    · exact ⟨⟨a.x, far, a.z⟩, .inl (Int.le_refl _), Slides.mono sub (Plan.slides_y far fun t t0 _ =>
        R.plan.plate_comes legal ⟨p, rfl, ha⟩ t0 (Int.le_refl _) (.inl ⟨hm, rfl⟩))⟩
    · refine ⟨⟨a.x, 1, a.z + far⟩, .inr (by simp only; omega), Slides.mono sub ?_⟩
      refine .next (Plan.slides_z (b := a.z) far fun t t0 _ => R.plan.plate_comes legal ⟨p, rfl, ha⟩
        (by omega) t0 (.inr (.inl ⟨by show m ≤ code p; omega, rfl⟩))) ?_ (by simp only; omega)
      exact R.plan.plate_comes legal ⟨p, rfl, ha⟩ (Int.le_refl _) (Int.le_refl _)
        (.inr (.inr ⟨rfl, rfl⟩))

/-! ### The theorem -/

/-- **Pair rules are solids.** -/
theorem pair_solids (R : Rules m n) : ∃ K : Kit (Part m n),
    -- the box and every part are one piece
    Whole K.box ∧ (∀ p, Whole (K.shape p)) ∧
    -- the window is a block of this size, and the box lies in it
    (∀ x y z, K.window x y z ↔
      -(R.wide : Int) - 1 ≤ x ∧ x ≤ (2 * R.wide + 2) * ((2 * m + 1) * (m + n)) ∧
      -1 ≤ y ∧ y ≤ 4 * (m + n) - 1 ∧ -(R.high : Int) - 1 ≤ z ∧ z ≤ R.high) ∧
    (∀ x y z, K.box x y z → K.window x y z) ∧
    -- the parts at height 0 lie in the window too
    (∀ p x y z (a : Int), 0 ≤ a → a ≤ R.wide → (K.shape p).at ⟨a, 0, 0⟩ x y z → K.window x y z) ∧
    -- any of the plates, anywhere in the window: no shared cube exactly when all rules hold
    (∀ s : Part m n → Option Spot,
      (∀ p a, s p = some a → 0 ≤ a.x ∧ a.x ≤ R.wide ∧ 0 ≤ a.z ∧ a.z ≤ R.high) →
      (K.Free (lift s) ↔ R.Good s)) ∧
    -- the steps of the solids are the steps of the rules
    (∀ s, R.Good s → ∀ (G : Part m n → Prop) (dx dy dz : Int) (b : Part m n → Option Place),
      dx.natAbs + dy.natAbs + dz.natAbs = 1 →
      (K.Step dx dy dz G (lift s) b ↔ dy = 0 ∧ ∃ t, R.Step dx dz G s t ∧ b = lift t)) ∧
    -- every legal arrangement can be put together from slabs of the box and whole plates
    (∀ s, R.Good s → K.Builds (m + n) (lift s)) := by
  have cast : R.plan.len = (2 * R.wide + 2) * ((2 * m + 1) * (m + n)) := by
    show ((2 * R.wide + 2 : Nat) : Int) * (((2 * m + 1) * (m + n) : Nat) : Int) = _
    simp only [Int.ofNat_mul, Int.ofNat_add]
    rfl
  refine ⟨R.kit, R.plan.box_whole, fun p => R.plan.plate_whole (code_lt p), ?_,
    fun x y z h => h.1, ?_, ?_, fun s good G dx dy dz b unit => R.step_iff good G dx dy dz b unit,
    fun s good => R.builds good⟩
  · intro x y z
    rw [← cast]
    show (-(R.wide : Int) - 1 ≤ x ∧ x ≤ R.plan.len ∧ -1 ≤ y ∧ y ≤ 4 * ((m + n : Nat) : Int) - 1 ∧
      -(R.high : Int) - 1 ≤ z ∧ z ≤ (R.high : Int)) ↔ _
    rw [Int.ofNat_add]
  · intro p x y z a a0 a1 h
    have g := R.plan.plate_range (code_lt p) h
    have l : _ ∧ -(R.high : Int) ≤ _ := R.plan.low_le (code p)
    have g1 : -(R.wide : Int) ≤ x - a ∧ x - a ≤ R.plan.len - (R.wide : Int) - 1 := ⟨g.1, g.2.1⟩
    have g2 : y - 0 ≤ 4 * ((m + n : Nat) : Int) - 2 ∧ R.plan.low (code p) ≤ z - 0 ∧
      z - 0 ≤ (R.high : Int) := g.2.2.2
    have g3 := g.2.2.1
    simp only at g3
    show -(R.wide : Int) - 1 ≤ x ∧ x ≤ R.plan.len ∧ -1 ≤ y ∧ y ≤ 4 * ((m + n : Nat) : Int) - 1 ∧
      -(R.high : Int) - 1 ≤ z ∧ z ≤ (R.high : Int)
    omega
  · intro s window
    rw [R.free_iff fun p a h => by
      have := window p a h
      exact ⟨by omega, by omega, by omega, .inl this.2.2.2⟩]
    refine and_congr_left fun _ => forall_congr' fun p => forall_congr' fun a => ?_
    refine ⟨fun h e => (h e).resolve_right fun o => ?_, fun h e => .inl (h e)⟩
    have := (out_loose o).2.2.2
    have := (window p a e).2.2.2
    omega

/-! ### Whole plays -/

/-- A walk of `k` steps of the kind `E`. -/
inductive Walk {A : Type} (E : A → A → Prop) (a : A) : Nat → A → Prop
  | stay : Walk E a 0 a
  | step {k : Nat} {b c : A} : Walk E a k b → E b c → Walk E a (k + 1) c

/-- Any group makes a step in any of the six directions. -/
def Kit.Any {P : Type} (K : Kit P) (a b : P → Option Place) : Prop :=
  ∃ G dx dy dz, dx.natAbs + dy.natAbs + dz.natAbs = 1 ∧ K.Step dx dy dz G a b

/-- Any group makes a step in any of the four directions. -/
def Rules.Any (R : Rules m n) (s t : Part m n → Option Spot) : Prop :=
  ∃ G dx dz, dx.natAbs + dz.natAbs = 1 ∧ R.Step dx dz G s t

/-- The sets of parts that can be gone after some steps. -/
def Outs {P D : Type} (E : (P → Option D) → (P → Option D) → Prop) (s : P → Option D)
    (S : P → Prop) : Prop := ∃ k t, Walk E s k t ∧ ∀ p, S p ↔ t p = none

/-- A step leads from a legal arrangement to a legal one. -/
theorem Rules.Step.good {R : Rules m n} {dx dz : Int} {G : Part m n → Prop}
    {s t : Part m n → Option Spot} (h : R.Step dx dz G s t) : R.Good t := by
  obtain ⟨_, u, _, _, ⟨room, agree⟩, rest⟩ := h
  have back : ∀ p a, t p = some a → u p = some a ∧ R.Room p a := by
    intro p a ht
    by_cases o : ∃ c, u p = some c ∧ R.Out p c
    · obtain ⟨c, h1, h2⟩ := o
      rw [(rest p).1 c h1 h2] at ht
      cases ht
    · rw [(rest p).2 fun c h1 h2 => o ⟨c, h1, h2⟩] at ht
      exact ⟨ht, (room p a ht).resolve_right fun h => o ⟨a, ht, h⟩⟩
  exact ⟨fun p a h => (back p a h).2,
    fun h q a b ne ha hb => agree h q a b ne (back _ _ ha).1 (back _ _ hb).1⟩

theorem Rules.walk_good {R : Rules m n} {s t : Part m n → Option Spot} (good : R.Good s) {k : Nat}
    (w : Walk R.Any s k t) : R.Good t := by
  cases w with
  | stay => exact good
  | step _ e =>
    obtain ⟨_, _, _, _, e⟩ := e
    exact e.good

/-- The plays of the solids are the plays of the rules, step for step. -/
theorem Rules.walk_iff (R : Rules m n) {s : Part m n → Option Spot} (good : R.Good s) (k : Nat)
    (b : Part m n → Option Place) :
    Walk R.kit.Any (lift s) k b ↔ ∃ t, Walk R.Any s k t ∧ b = lift t := by
  constructor
  · intro v
    induction v with
    | stay => exact ⟨s, .stay, rfl⟩
    | step _ e ih =>
      obtain ⟨t, w, rfl⟩ := ih
      obtain ⟨G, dx, dy, dz, unit, e⟩ := e
      obtain ⟨flat, t', e', same⟩ := (R.step_iff (walk_good good w) G dx dy dz _ unit).1 e
      exact ⟨t', .step w ⟨G, dx, dz, by omega, e'⟩, same⟩
  · rintro ⟨t, w, rfl⟩
    induction w with
    | stay => exact .stay
    | step w e ih =>
      obtain ⟨G, dx, dz, unit, e⟩ := e
      exact .step ih ⟨G, dx, 0, dz, by omega,
        (R.step_iff (walk_good good w) G dx 0 dz _ (by omega)).2 ⟨rfl, _, e, rfl⟩⟩

/-- The same sets of parts can be taken out of the box and out of the rules. -/
theorem Rules.outs_iff (R : Rules m n) {s : Part m n → Option Spot} (good : R.Good s)
    (S : Part m n → Prop) : Outs R.kit.Any (lift s) S ↔ Outs R.Any s S := by
  have none_iff : ∀ (t : Part m n → Option Spot) p, lift t p = none ↔ t p = none := fun t p => by
    simp only [lift, Option.map_eq_none']
  constructor
  · rintro ⟨k, b, w, h⟩
    obtain ⟨t, v, rfl⟩ := (R.walk_iff good k b).1 w
    exact ⟨k, t, v, fun p => (h p).trans (none_iff t p)⟩
  · rintro ⟨k, t, w, h⟩
    exact ⟨k, _, (R.walk_iff good k _).2 ⟨t, w, rfl⟩, fun p => (h p).trans (none_iff t p).symm⟩

end PairSolids
