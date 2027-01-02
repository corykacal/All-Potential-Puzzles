-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Putting parts into a box.

* `no_take_backs`: a packing that can be reached at all can be reached without taking a part out again.
* `alive_inter`, `safe_iff`: the partial packings that can be completed are closed under intersection. All of
  them can be completed exactly when each single part can be the last one.
* `last_push`: if the parts fill the box, the last push is straight down through the opening.
* `full_columns`: in a filled box with an open top every part can be the last one, with all others at
  rest, exactly when every column of the box belongs to one part.
* `three_moves`: rectangular blocks of any sizes that fit through the opening can always be packed, with at most
  three straight moves for each block, if the opening touches a wall or is one cube wide in each
  direction, and the box is one cube high or the opening is a full slot or one cube wide.

Not in this file: that these conditions on the opening are also needed. That part is written in
research/apart/packing_order.md. Turning is not covered.
-/

namespace PuttingIn

/-! ## Laws of putting in -/

section Laws
open Classical

variable {P Pos : Type}

/-- Where every part is. `none` means outside and out of the way. -/
abbrev State (P Pos : Type) := P → Option Pos

/-- All parts are outside. -/
def empty : State P Pos := fun _ => none

/-- Keep the parts of `S` where they are and put the others outside. -/
noncomputable def keep (S : P → Prop) (x : State P Pos) : State P Pos :=
  fun p => if S p then x p else none

/-- The rules of a packing puzzle, as far as the laws need them. Every step can be undone, and
what is possible with more parts stays possible with fewer. -/
structure Kit (P Pos : Type) where
  step : State P Pos → State P Pos → Prop
  back : ∀ {x y}, step x y → step y x
  fewer : ∀ {x y}, step x y → ∀ S, step (keep S x) (keep S y)

/-- A play of exactly `n` steps. -/
inductive Play {X : Type} (R : X → X → Prop) : Nat → X → X → Prop
  | nil (x) : Play R 0 x x
  | cons {n x y z} : R x y → Play R n y z → Play R (n+1) x z

theorem Play.snoc {X : Type} {R : X → X → Prop} {n : Nat} {x y z : X}
    (h : Play R n x y) (r : R y z) : Play R (n+1) x z := by
  induction h with
  | nil => exact .cons r (.nil _)
  | cons s _ ih => exact .cons s (ih r)

theorem Play.append {X : Type} {R : X → X → Prop} {n m : Nat} {x y z : X}
    (h : Play R n x y) (k : Play R m y z) : Play R (n+m) x z := by
  induction h with
  | nil => simpa using k
  | @cons n _ _ _ s _ ih =>
    have := Play.cons s (ih k)
    rwa [show n + 1 + m = n + m + 1 by omega]

theorem Play.turn {X : Type} {R S : X → X → Prop} (hRS : ∀ {x y}, R x y → S y x)
    {n : Nat} {x y : X} (h : Play R n x y) : Play S n y x := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => exact ih.snoc (hRS s)

theorem Play.weaken {X : Type} {R S : X → X → Prop} (hRS : ∀ {x y}, R x y → S x y)
    {n : Nat} {x y : X} (h : Play R n x y) : Play S n x y := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (hRS s) ih

/-- A step in which no part goes outside. -/
def Inward (K : Kit P Pos) (x y : State P Pos) : Prop :=
  K.step x y ∧ ∀ p, x p ≠ none → y p ≠ none

/-- A step in which no part comes in. -/
def Outward (K : Kit P Pos) (x y : State P Pos) : Prop :=
  K.step x y ∧ ∀ p, y p ≠ none → x p ≠ none

variable {K : Kit P Pos}

theorem Inward.turn {x y : State P Pos} (h : Inward K x y) : Outward K y x := ⟨K.back h.1, h.2⟩
theorem Outward.turn {x y : State P Pos} (h : Outward K x y) : Inward K y x := ⟨K.back h.1, h.2⟩

theorem keep_empty (S : P → Prop) : keep S (empty : State P Pos) = empty := by
  funext p; simp [keep, empty]

theorem keep_keep (S T : P → Prop) (x : State P Pos) :
    keep S (keep T x) = keep (fun p => S p ∧ T p) x := by
  funext p; by_cases s : S p <;> by_cases t : T p <;> simp [keep, s, t]

/-- Forget every part once it has been outside. What is left is a play in which parts only
leave. -/
theorem shed {n : Nat} {x y : State P Pos} (h : Play K.step n x y) (S : P → Prop) :
    ∃ T : P → Prop, (∀ p, T p → S p) ∧ Play (Outward K) n (keep S x) (keep T y) := by
  induction h generalizing S with
  | nil x => exact ⟨S, fun _ h => h, .nil _⟩
  | @cons n x y z s _ ih =>
    have e1 : keep S x = keep (fun p => S p ∧ x p ≠ none) x := by
      funext p; by_cases h : S p <;> by_cases k : x p = none <;> simp [keep, h, k]
    have e2 : keep (fun p => S p ∧ x p ≠ none) y =
        keep (fun p => (S p ∧ x p ≠ none) ∧ y p ≠ none) y := by
      funext p; by_cases h : S p ∧ x p ≠ none <;> by_cases k : y p = none <;> simp [keep, h, k]
    obtain ⟨T, sub, rest⟩ := ih (fun p => (S p ∧ x p ≠ none) ∧ y p ≠ none)
    refine ⟨T, fun p t => (sub p t).1.1, ?_⟩
    rw [e1]
    refine .cons ⟨K.fewer s _, ?_⟩ (by rw [e2]; exact rest)
    intro p hp
    by_cases h : S p ∧ x p ≠ none
    · simp only [keep, if_pos h]; exact h.2
    · simp [keep, h] at hp

/-- Taking a part out again never helps. If a packing can be reached at all, then it, and every
partial packing that lies in it, can be reached without ever taking a part out, in as many
steps. (A step may leave everything in place, so this means at most as many.) -/
theorem no_take_backs {n : Nat} {H : State P Pos} (h : Play K.step n empty H) (S : P → Prop) :
    Play (Inward K) n empty (keep S H) := by
  obtain ⟨T, _, p⟩ := shed (h.turn (S := K.step) K.back) S
  rw [keep_empty] at p
  exact p.turn Outward.turn

/-- `S` is alive for the packing `H` if `H` can be completed from the partial packing with
exactly the parts in `S`, without taking a part out. -/
def Alive (K : Kit P Pos) (H : State P Pos) (S : P → Prop) : Prop :=
  ∃ n, Play (Inward K) n (keep S H) H

theorem Outward.fewer {x y : State P Pos} (h : Outward K x y) (S : P → Prop) :
    Outward K (keep S x) (keep S y) := by
  refine ⟨K.fewer h.1 S, fun p => ?_⟩
  by_cases s : S p
  · simpa [keep, s] using h.2 p
  · simp [keep, s]

theorem outward_fewer {n : Nat} {x y : State P Pos} (h : Play (Outward K) n x y)
    (S : P → Prop) : Play (Outward K) n (keep S x) (keep S y) := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (s.fewer S) ih

theorem alive_all (H : State P Pos) : Alive K H (fun _ => True) :=
  ⟨0, by have : keep (fun _ => True) H = H := by funext p; simp [keep]
         rw [this]; exact .nil _⟩

/-- Alive sets are closed under intersection. -/
theorem alive_inter {H : State P Pos} {S T : P → Prop} (hS : Alive K H S) (hT : Alive K H T) :
    Alive K H (fun p => S p ∧ T p) := by
  obtain ⟨n, a⟩ := hS
  obtain ⟨m, b⟩ := hT
  have b' := outward_fewer (b.turn Inward.turn) S
  rw [keep_keep] at b'
  exact ⟨m + n, (b'.turn Outward.turn).append a⟩

/-- The empty set is alive exactly when the packing can be reached by any play. -/
theorem alive_empty {H : State P Pos} :
    Alive K H (fun _ => False) ↔ ∃ n, Play K.step n empty H := by
  have e : keep (fun _ => False) H = empty := by funext p; simp [keep, empty]
  have e' : keep (fun _ => True) H = H := by funext p; simp [keep]
  constructor
  · rintro ⟨n, a⟩
    rw [e] at a
    exact ⟨n, a.weaken fun h => h.1⟩
  · rintro ⟨n, a⟩
    have := no_take_backs a (fun _ => True)
    rw [e'] at this
    exact ⟨n, by rw [e]; exact this⟩

theorem outward_stays {n : Nat} {x y : State P Pos} (h : Play (Outward K) n x y) (p : P)
    (hp : y p ≠ none) : x p ≠ none := by
  induction h with
  | nil => exact hp
  | cons s _ ih => exact s.2 p (ih hp)

/-- It does not matter where the parts inside lie. If the packing `H` can be completed from any
state `y` without taking a part out, then the set of parts inside in `y` is alive, and these
parts can first be brought to their final places. -/
theorem alive_anywhere {n : Nat} {y H : State P Pos} (h : Play (Inward K) n y H) :
    Alive K H (fun p => y p ≠ none) ∧
      Play (Inward K) n y (keep (fun p => y p ≠ none) H) := by
  have out := h.turn Inward.turn
  have both : ∀ {m x}, Play (Outward K) m x y →
      Play (Inward K) m (keep (fun p => y p ≠ none) x) y := by
    intro m x q
    have ey : keep (fun p => y p ≠ none) y = y := by
      funext p; by_cases k : y p = none <;> simp [keep, k]
    have gen : ∀ {m x z}, Play (Outward K) m x z → (∀ p, y p ≠ none → z p ≠ none) →
        Play (Inward K) m (keep (fun p => y p ≠ none) x) (keep (fun p => y p ≠ none) z) := by
      intro m x z q
      induction q with
      | nil => intro _; exact .nil _
      | @cons k x x' z s r ih =>
        intro hz
        refine .cons ⟨K.fewer s.1 _, ?_⟩ (ih hz)
        intro p hp
        by_cases k : y p = none
        · simp [keep, k] at hp
        · simp only [keep, ne_eq, k, not_false_eq_true, if_true]
          exact outward_stays r p (hz p k)
    have := gen q (fun _ h => h)
    rwa [ey] at this
  refine ⟨⟨n + n, (both out).append h⟩, ?_⟩
  have := outward_fewer out (fun p => y p ≠ none)
  have ey : keep (fun p => y p ≠ none) y = y := by
    funext p; by_cases k : y p = none <;> simp [keep, k]
  rw [ey] at this
  exact this.turn Outward.turn

/-- A packing is safe, which means that every partial packing in it can be completed, exactly
when every single part can be the last one. -/
theorem safe_iff {H : State P Pos} (all : List P) (every : ∀ p, p ∈ all) :
    (∀ S, Alive K H S) ↔ ∀ p, Alive K H (fun q => q ≠ p) := by
  refine ⟨fun h p => h _, fun h S => ?_⟩
  have gen : ∀ l : List P, Alive K H (fun q => ∀ p, p ∈ l → q = p → S p) := by
    intro l
    induction l with
    | nil => simpa using alive_all H
    | cons a l ih =>
      have e : (fun q => ∀ p, p ∈ a :: l → q = p → S p) =
          (fun q => (q = a → S a) ∧ ∀ p, p ∈ l → q = p → S p) := by
        funext q; simp
      rw [e]
      refine alive_inter ?_ ih
      by_cases s : S a
      · simpa [s] using alive_all H
      · simpa [s] using h a
  have e : S = fun q => ∀ p, p ∈ all → q = p → S p := by
    funext q
    exact propext ⟨fun s p _ e => e ▸ s, fun k => k q (every q) rfl⟩
  rw [e]
  exact gen all

end Laws

/-! ## Solids made of unit cubes -/

structure Cell where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def Cell.add (a b : Cell) : Cell := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- `s` moved `i` times by `u`. -/
def Cell.go (s u : Cell) (i : Int) : Cell := ⟨s.x + i * u.x, s.y + i * u.y, s.z + i * u.z⟩

/-- The six directions. -/
def Dir (u : Cell) : Prop :=
  u = ⟨1,0,0⟩ ∨ u = ⟨-1,0,0⟩ ∨ u = ⟨0,1,0⟩ ∨ u = ⟨0,-1,0⟩ ∨ u = ⟨0,0,1⟩ ∨ u = ⟨0,0,-1⟩

/-- A box with solid cells `wall`, a region `inside`, and a shape for every part. -/
structure Solid (P : Type) where
  wall : Cell → Prop
  inside : Cell → Prop
  shape : P → Cell → Prop

section Solids
variable {P : Type} (B : Solid P)

/-- No part meets the wall and no two parts share a cell. -/
def Legal (x : State P Cell) : Prop :=
  (∀ p s c, x p = some s → B.shape p c → ¬ B.wall (s.add c)) ∧
  ∀ p q s t c d, p ≠ q → x p = some s → x q = some t → B.shape p c → B.shape q d →
    s.add c ≠ t.add d

/-- No cell of the part lies inside. -/
def Away (p : P) (s : Cell) : Prop := ∀ c, B.shape p c → ¬ B.inside (s.add c)

open Classical in
/-- The parts in `G` move `i` cells in the direction `u`. -/
noncomputable def shift (G : P → Prop) (u : Cell) (i : Int) (x : State P Cell) : State P Cell :=
  fun p => if G p then (x p).map (fun s => s.go u i) else x p

/-- Parts that are away from the inside are put aside or taken up again. -/
def Aside (x y : State P Cell) : Prop :=
  ∀ p, y p = x p ∨ (x p = none ∧ ∃ s, y p = some s ∧ Away B p s) ∨
    (y p = none ∧ ∃ s, x p = some s ∧ Away B p s)

/-- One step. A group of parts moves by one cell, or parts are put aside or taken up. -/
def Step (x y : State P Cell) : Prop :=
  Legal B x ∧ Legal B y ∧ ((∃ G u, Dir u ∧ y = shift G u 1 x) ∨ Aside B x y)

theorem Dir.neg {u : Cell} (h : Dir u) : Dir ⟨-u.x, -u.y, -u.z⟩ := by
  unfold Dir at *
  rcases h with h | h | h | h | h | h <;> subst h <;> simp

theorem go_go (s u : Cell) (i j : Int) : (s.go u i).go u j = s.go u (i + j) := by
  simp only [Cell.go, Cell.mk.injEq, Int.add_mul]; omega

theorem go_neg (s u : Cell) (i : Int) : (s.go u i).go ⟨-u.x, -u.y, -u.z⟩ i = s := by
  cases s; simp only [Cell.go, Cell.mk.injEq, Int.mul_neg]; omega

theorem go_zero (s u : Cell) : s.go u 0 = s := by cases s; simp [Cell.go]

theorem shift_zero (G : P → Prop) (u : Cell) (x : State P Cell) : shift G u 0 x = x := by
  funext p; unfold shift; split
  · cases x p <;> simp [go_zero]
  · rfl

theorem shift_shift (G : P → Prop) (u : Cell) (i j : Int) (x : State P Cell) :
    shift G u j (shift G u i x) = shift G u (i + j) x := by
  funext p; unfold shift; split
  · cases x p <;> simp [go_go]
  · rfl

theorem shift_neg (G : P → Prop) (u : Cell) (i : Int) (x : State P Cell) :
    shift G ⟨-u.x, -u.y, -u.z⟩ i (shift G u i x) = x := by
  funext p; unfold shift; split
  · cases x p <;> simp [go_neg]
  · rfl

theorem Aside.turn {x y : State P Cell} (h : Aside B x y) : Aside B y x := by
  intro p
  rcases h p with h | h | h
  · exact .inl h.symm
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem Legal.fewer {x : State P Cell} (h : Legal B x) (S : P → Prop) :
    Legal B (keep S x) := by
  have k : ∀ {p s}, keep S x p = some s → x p = some s := by
    intro p s e; unfold keep at e; split at e
    · exact e
    · cases e
  exact ⟨fun p s c e => h.1 p s c (k e),
    fun p q s t c d n e f => h.2 p q s t c d n (k e) (k f)⟩

/-- The packing puzzle of these solids obeys the laws above. -/
def kit : Kit P Cell where
  step := Step B
  back := by
    rintro x y ⟨a, b, c⟩
    refine ⟨b, a, ?_⟩
    rcases c with ⟨G, u, hu, e⟩ | c
    · exact .inl ⟨G, _, hu.neg, by rw [e, shift_neg]⟩
    · exact .inr (Aside.turn B c)
  fewer := by
    rintro x y ⟨a, b, c⟩ S
    refine ⟨a.fewer B S, b.fewer B S, ?_⟩
    rcases c with ⟨G, u, hu, e⟩ | c
    · refine .inl ⟨G, u, hu, ?_⟩
      subst e; funext p; unfold keep shift
      by_cases s : S p <;> by_cases g : G p <;> simp [s, g]
    · refine .inr fun p => ?_
      unfold keep
      by_cases s : S p
      · simpa [s] using c p
      · simp [s]

/-- One move. A group of parts slides any number of cells in one direction. -/
def Slide (x y : State P Cell) : Prop :=
  ∃ G u, ∃ m : Nat, Dir u ∧ y = shift G u m x ∧ ∀ i : Nat, i ≤ m → Legal B (shift G u i x)

/-- A play with `k` moves. Putting parts aside is free. -/
inductive Route : Nat → State P Cell → State P Cell → Prop
  | nil (x) : Route 0 x x
  | slide {k x y z} : Slide B x y → Route k y z → Route (k+1) x z
  | aside {k x y z} : Legal B x → Legal B y → Aside B x y → Route k y z → Route k x z

variable {B}

theorem Slide.turn {x y : State P Cell} (h : Slide B x y) : Slide B y x := by
  obtain ⟨G, u, m, hu, e, l⟩ := h
  refine ⟨G, _, m, hu.neg, by rw [e, shift_neg], fun i hi => ?_⟩
  have : shift G ⟨-u.x, -u.y, -u.z⟩ i y = shift G u ((m - i : Nat) : Int) x := by
    have : y = shift G u i (shift G u ((m - i : Nat) : Int) x) := by
      rw [shift_shift, e, show ((m - i : Nat) : Int) + i = m by omega]
    rw [this, shift_neg]
  rw [this]; exact l _ (by omega)

theorem Route.append {k l : Nat} {x y z : State P Cell} (h : Route B k x y)
    (r : Route B l y z) : Route B (k + l) x z := by
  induction h with
  | nil => simpa using r
  | @slide k _ _ _ s _ ih =>
    have := Route.slide s (ih r)
    rwa [show k + 1 + l = k + l + 1 by omega]
  | aside a b c _ ih => exact .aside a b c (ih r)

theorem Route.turn {k : Nat} {x y : State P Cell} (h : Route B k x y) : Route B k y x := by
  induction h with
  | nil => exact .nil _
  | slide s _ ih => exact ih.append (.slide s.turn (.nil _))
  | aside a b c _ ih => exact ih.append (.aside b a (Aside.turn B c) (.nil _))

theorem Slide.play {x y : State P Cell} (h : Slide B x y) : ∃ n, Play (kit B).step n x y := by
  obtain ⟨G, u, m, hu, e, l⟩ := h
  subst e
  refine ⟨m, ?_⟩
  induction m with
  | zero => simpa [shift_zero] using Play.nil (R := (kit B).step) x
  | succ m ih =>
    refine (ih fun i hi => l i (by omega)).snoc ⟨l m (by omega), l _ (Nat.le_refl _), .inl ?_⟩
    exact ⟨G, u, hu, by rw [shift_shift]; rfl⟩

/-- A play with moves is a play with steps. -/
theorem Route.play {k : Nat} {x y : State P Cell} (h : Route B k x y) :
    ∃ n, Play (kit B).step n x y := by
  induction h with
  | nil => exact ⟨0, .nil _⟩
  | slide s _ ih =>
    obtain ⟨n, a⟩ := s.play
    obtain ⟨m, b⟩ := ih
    exact ⟨_, a.append b⟩
  | aside a b c _ ih =>
    obtain ⟨m, d⟩ := ih
    exact ⟨_, .cons ⟨a, b, .inr c⟩ d⟩

end Solids

/-! ## Filled boxes -/

section Filled
variable {P : Type}

def InBox (W D H : Int) (c : Cell) : Prop :=
  0 ≤ c.x ∧ c.x < W ∧ 0 ≤ c.y ∧ c.y < D ∧ 0 ≤ c.z ∧ c.z < H

/-- A box with `W` by `D` by `H` cells inside. Its top has a hole over the columns in `Opening`.
Above the top everything is free. -/
def room (W D H : Int) (Opening : Int → Int → Prop) (shape : P → Cell → Prop) : Solid P where
  wall c := (c.z < H ∧ ¬ InBox W D H c) ∨ (c.z = H ∧ ¬ Opening c.x c.y)
  inside c := c.z < H
  shape := shape

/-- The cells of the parts in `G`. -/
def Cells (B : Solid P) (x : State P Cell) (G : P → Prop) (c : Cell) : Prop :=
  ∃ p s d, G p ∧ x p = some s ∧ B.shape p d ∧ s.add d = c

theorem go_one_add (s u d : Cell) : (s.go u 1).add d = (s.add d).go u 1 := by
  simp only [Cell.go, Cell.add, Cell.mk.injEq]; omega

theorem go_add (s u d : Cell) (i : Int) : (s.go u i).add d = (s.add d).go u i := by
  simp only [Cell.go, Cell.add, Cell.mk.injEq]; omega

/-- A set of cells in the box has a last cell in every direction. -/
theorem last_cell {W D H : Int} {g : Cell → Prop} (bound : ∀ c, g c → InBox W D H c)
    {u : Cell} (hu : Dir u) {c : Cell} (hc : g c) : ∃ e, g e ∧ ¬ g (e.go u 1) := by
  by_cases h : ∃ e, g e ∧ ¬ g (e.go u 1)
  · exact h
  have on : ∀ e, g e → g (e.go u 1) := fun e he =>
    Classical.byContradiction fun k => h ⟨e, he, k⟩
  have far : ∀ i : Nat, g (c.go u i) := by
    intro i
    induction i with
    | zero => simpa [go_zero] using hc
    | succ i ih => have := on _ ih; rwa [go_go] at this
  have a := bound _ hc
  have b := bound _ (far (W + D + H).toNat)
  unfold InBox at a b
  simp only [Cell.go] at b
  have e : (((W + D + H).toNat : Nat) : Int) = W + D + H := Int.toNat_of_nonneg (by omega)
  rw [e] at b
  rcases hu with h | h | h | h | h | h <;> subst h <;> simp at b <;> omega

/-- What a resting part and a moved part cannot share, and the wall. -/
theorem push_front {B : Solid P} {x : State P Cell} {G : P → Prop} {u : Cell}
    (legal : Legal B (shift G u 1 x)) {c : Cell} (hc : Cells B x G c) :
    ¬ B.wall (c.go u 1) ∧ ¬ Cells B x (fun p => ¬ G p) (c.go u 1) := by
  obtain ⟨p, s, d, gp, xp, sh, e⟩ := hc
  have hp : shift G u 1 x p = some (s.go u 1) := by simp [shift, gp, xp]
  constructor
  · have := legal.1 p _ d hp sh
    rwa [go_one_add, e] at this
  · rintro ⟨q, t, f, gq, xq, sq, k⟩
    have hq : shift G u 1 x q = some t := by simp [shift, gq, xq]
    have ne : p ≠ q := fun h => gq (h ▸ gp)
    apply legal.2 p q _ _ d f ne hp hq sh sq
    rw [go_one_add, e, k]

/-- The last push is straight. The parts fill the box. A group `G` can make a step only straight
up. Then all columns of `G` are open, nothing outside `G` lies above `G`, and `G` can be lifted
to any height in one straight push while the others rest. Read backwards, every solution of a
filled packing ends with a push straight down that could have started far outside. -/
theorem last_push {W D H : Int} {Opening : Int → Int → Prop} {shape : P → Cell → Prop}
    {home : State P Cell}
    (here : Legal (room W D H Opening shape) home)
    (within : ∀ p s d, home p = some s → shape p d → InBox W D H (s.add d))
    (full : ∀ c, InBox W D H c → Cells (room W D H Opening shape) home (fun _ => True) c)
    {G : P → Prop} {u : Cell} (hu : Dir u)
    (some_cell : ∃ c, Cells (room W D H Opening shape) home G c)
    (legal : Legal (room W D H Opening shape) (shift G u 1 home)) :
    u = ⟨0,0,1⟩ ∧
    (∀ c, Cells (room W D H Opening shape) home G c → Opening c.x c.y ∧
      ∀ z, c.z ≤ z → z < H → Cells (room W D H Opening shape) home G ⟨c.x, c.y, z⟩) ∧
    ∀ k : Nat, Legal (room W D H Opening shape) (shift G u k home) := by
  have bound : ∀ c, Cells (room W D H Opening shape) home G c → InBox W D H c := by
    rintro c ⟨p, s, d, _, a, b, e⟩; exact e ▸ within p s d a b
  have next : ∀ c, Cells (room W D H Opening shape) home G c → InBox W D H (c.go u 1) →
      Cells (room W D H Opening shape) home G (c.go u 1) := by
    intro c hc hin
    obtain ⟨q, t, f, _, a, b, e⟩ := full _ hin
    by_cases gq : G q
    · exact ⟨q, t, f, gq, a, b, e⟩
    · exact absurd ⟨q, t, f, gq, a, b, e⟩ (push_front legal hc).2
  have up : u = ⟨0,0,1⟩ := by
    obtain ⟨c, hc⟩ := some_cell
    obtain ⟨e, he, no⟩ := last_cell bound hu hc
    have out : ¬ InBox W D H (e.go u 1) := fun k => no (next e he k)
    have b := bound e he
    have w := (push_front legal he).1
    unfold InBox at b
    have low : ¬ (e.go u 1).z < H := fun k => w (.inl ⟨k, out⟩)
    rcases hu with h | h | h | h | h | h <;> subst h <;>
      first | rfl | (simp [Cell.go] at low; omega)
  subst up
  have col : ∀ c, Cells (room W D H Opening shape) home G c → ∀ n : Nat, c.z + n < H →
      Cells (room W D H Opening shape) home G ⟨c.x, c.y, c.z + n⟩ := by
    intro c hc n
    induction n with
    | zero => intro _; simpa using hc
    | succ n ih =>
      intro hn
      have a := ih (by omega)
      have b := bound _ a
      have := next _ a (by unfold InBox at *; simp [Cell.go] at *; omega)
      have e : (Cell.go ⟨c.x, c.y, c.z + n⟩ ⟨0,0,1⟩ 1) = ⟨c.x, c.y, c.z + (n+1 : Nat)⟩ := by
        simp [Cell.go]; omega
      rwa [e] at this
  have col' : ∀ c, Cells (room W D H Opening shape) home G c → ∀ z, c.z ≤ z → z < H →
      Cells (room W D H Opening shape) home G ⟨c.x, c.y, z⟩ := by
    intro c hc z h1 h2
    have k : ((z - c.z).toNat : Int) = z - c.z := Int.toNat_of_nonneg (by omega)
    have := col c hc (z - c.z).toNat (by omega)
    have e : c.z + ((z - c.z).toNat : Int) = z := by omega
    rwa [e] at this
  have op : ∀ c, Cells (room W D H Opening shape) home G c → Opening c.x c.y := by
    intro c hc
    have b := bound c hc
    have top := col' c hc (H-1) (by unfold InBox at b; omega) (by omega)
    have w := (push_front legal top).1
    refine Classical.byContradiction fun k => w (.inr ⟨?_, ?_⟩)
    · simp [Cell.go]
    · simpa [Cell.go] using k
  refine ⟨rfl, fun c hc => ⟨op c hc, col' c hc⟩, fun k => ⟨?_, ?_⟩⟩
  · intro p s d hp sh
    by_cases gp : G p
    · obtain ⟨t, ht, e⟩ : ∃ t, home p = some t ∧ s = t.go ⟨0,0,1⟩ k := by
        simp only [shift, gp, if_true, Option.map_eq_some'] at hp
        obtain ⟨t, a, b⟩ := hp; exact ⟨t, a, b.symm⟩
      subst e
      have hc : Cells (room W D H Opening shape) home G (t.add d) :=
        ⟨p, t, d, gp, ht, sh, rfl⟩
      have b := bound _ hc
      have o := op _ hc
      rw [go_add]
      unfold InBox at b
      rintro (⟨a, n⟩ | ⟨_, n⟩)
      · apply n; unfold InBox; simp [Cell.go] at *; omega
      · apply n; simpa [Cell.go] using o
    · simp only [shift, gp, if_false] at hp
      exact here.1 p s d hp sh
  · intro p q s t c d ne hp hq sp sq e
    have split : ∀ {r v}, shift G ⟨0,0,1⟩ k home r = some v → (G r ∧ ∃ t, home r = some t ∧
        v = t.go ⟨0,0,1⟩ k) ∨ (¬ G r ∧ home r = some v) := by
      intro r v h
      by_cases g : G r
      · simp only [shift, g, if_true, Option.map_eq_some'] at h
        obtain ⟨t, a, b⟩ := h; exact .inl ⟨g, t, a, b.symm⟩
      · simp only [shift, g, if_false] at h; exact .inr ⟨g, h⟩
    have mixed : ∀ {p q s t c d}, G p → ¬ G q → home p = some s → home q = some t →
        shape p c → shape q d → (s.go ⟨0,0,1⟩ k).add c ≠ t.add d := by
      intro p q s t c d gp gq hp hq sp sq e
      have b := within q t d hq sq
      rw [← e, go_add] at b
      have := col (s.add c) ⟨p, s, c, gp, hp, sp, rfl⟩ k
        (by unfold InBox at b; simp [Cell.go] at b; omega)
      obtain ⟨r, v, f, gr, hr, sr, e'⟩ := this
      refine here.2 r q v t f d (fun h => gq (h ▸ gr)) hr hq sr sq ?_
      rw [e', ← e, go_add]; simp [Cell.go]
    rcases split hp with ⟨gp, a, ha, ea⟩ | ⟨gp, ha⟩ <;>
      rcases split hq with ⟨gq, b, hb, eb⟩ | ⟨gq, hb⟩
    · subst ea; subst eb
      apply here.2 p q a b c d ne ha hb sp sq
      rw [go_add, go_add] at e
      simp only [Cell.go, Cell.add, Cell.mk.injEq] at e ⊢; omega
    · subst ea; exact mixed gp gq ha hb sp sq e
    · subst eb; exact mixed gq gp hb ha sq sp e.symm
    · exact here.2 p q s t c d ne ha hb sp sq e

/-- In a filled box with a fully open top every single part can be pushed in last, with all
others at rest, exactly when every column of the box belongs to one part. -/
theorem full_columns {W D H : Int} {shape : P → Cell → Prop} {home : State P Cell}
    (here : Legal (room W D H (fun _ _ => True) shape) home)
    (solid : ∀ p, ∃ s d, home p = some s ∧ shape p d)
    (within : ∀ p s d, home p = some s → shape p d → InBox W D H (s.add d))
    (full : ∀ c, InBox W D H c →
      Cells (room W D H (fun _ _ => True) shape) home (fun _ => True) c) :
    (∀ p, ∃ u, Dir u ∧ Legal (room W D H (fun _ _ => True) shape) (shift (· = p) u 1 home)) ↔
    ∀ p q s t c d, home p = some s → home q = some t → shape p c → shape q d →
      (s.add c).x = (t.add d).x → (s.add c).y = (t.add d).y → p = q := by
  constructor
  · intro h
    have main : ∀ p q s t c d, home p = some s → home q = some t → shape p c → shape q d →
        (s.add c).x = (t.add d).x → (s.add c).y = (t.add d).y →
        (s.add c).z ≤ (t.add d).z → p = q := by
      intro p q s t c d hp hq sp sq ex ey ez
      obtain ⟨u, hu, l⟩ := h p
      have := (last_push (G := (· = p)) here within full hu ⟨_, p, s, c, rfl, hp, sp, rfl⟩ l).2.1 (s.add c)
        ⟨p, s, c, rfl, hp, sp, rfl⟩
      have b := within q t d hq sq
      obtain ⟨r, v, f, gr, hr, sr, e⟩ := this.2 _ ez (by unfold InBox at b; omega)
      refine Classical.byContradiction fun ne => here.2 r q v t f d (gr ▸ ne) hr hq sr sq ?_
      rw [e, ex, ey]
    intro p q s t c d hp hq sp sq ex ey
    rcases Int.le_total (s.add c).z (t.add d).z with h | h
    · exact main p q s t c d hp hq sp sq ex ey h
    · exact (main q p t s d c hq hp sq sp ex.symm ey.symm h).symm
  · intro h p
    refine ⟨⟨0,0,1⟩, by simp [Dir], ?_, ?_⟩
    · intro q s d hq sh
      by_cases g : q = p
      · simp only [shift, g, if_true, Option.map_eq_some'] at hq
        obtain ⟨t, a, b⟩ := hq
        subst b; subst g
        have b := within _ t d a sh
        rw [go_add]
        unfold InBox at b
        rintro (⟨a, n⟩ | ⟨_, n⟩)
        · apply n; unfold InBox; simp [Cell.go] at *; omega
        · exact n trivial
      · simp only [shift, g, if_false] at hq
        exact here.1 q s d hq sh
    · have key : ∀ q r s t c d, q = p → r ≠ p → home q = some s → home r = some t →
          shape q c → shape r d → (s.go ⟨0,0,1⟩ 1).add c ≠ t.add d := by
        intro q r s t c d hq hr a b sq sr e
        apply hr
        rw [← hq]
        refine (h q r s t c d a b sq sr ?_ ?_).symm <;> rw [← e, go_add] <;> simp [Cell.go]
      intro q r s t c d ne hq hr sq sr e
      by_cases g : q = p <;> by_cases k : r = p
      · exact ne (g.trans k.symm)
      · simp only [shift, g, k, if_true, if_false, Option.map_eq_some'] at hq hr
        obtain ⟨v, a, b⟩ := hq
        subst b
        exact key q r v t c d g k (g ▸ a) hr sq sr e
      · simp only [shift, g, k, if_true, if_false, Option.map_eq_some'] at hq hr
        obtain ⟨v, a, b⟩ := hr
        subst b
        exact key r q v s d c k g (k ▸ a) hq sr sq e.symm
      · simp only [shift, g, k, if_false] at hq hr
        exact here.2 q r s t c d ne hq hr sq sr e

end Filled

/-! ## Plain blocks: which block can leave first -/

section Choice
variable {P : Type}

/-- Among the members of a list with a property one has the greatest value. -/
theorem best (f : P → Int) (N : P → Prop) (L : List P) (h : ∃ p, p ∈ L ∧ N p) :
    ∃ p, p ∈ L ∧ N p ∧ ∀ q, q ∈ L → N q → f q ≤ f p := by
  induction L with
  | nil => obtain ⟨p, h, _⟩ := h; cases h
  | cons a L ih =>
    by_cases k : ∃ p, p ∈ L ∧ N p
    · obtain ⟨p, hp, np, top⟩ := ih k
      by_cases better : N a ∧ f p < f a
      · refine ⟨a, by simp, better.1, fun q hq nq => ?_⟩
        rcases List.mem_cons.mp hq with e | hq
        · subst e; omega
        · have := top q hq nq; omega
      · refine ⟨p, by simp [hp], np, fun q hq nq => ?_⟩
        rcases List.mem_cons.mp hq with e | hq
        · subst e
          exact Int.not_lt.mp fun l => better ⟨nq, l⟩
        · exact top q hq nq
    · obtain ⟨p, hp, np⟩ := h
      rcases List.mem_cons.mp hp with e | hp
      · subst e
        refine ⟨p, by simp, np, fun q hq nq => ?_⟩
        rcases List.mem_cons.mp hq with e | hq
        · subst e; omega
        · exact absurd ⟨q, hq, nq⟩ k
      · exact absurd ⟨p, hp, np⟩ k

/-- The slot. Blocks have a place along the depth (`l`, length `s`) and along the height (`z`,
height `h`), and `X p q` says that they are apart along the width. The opening has length `d` and
starts at `b`. It touches a wall or has length one. Then some block can slide along the depth
under the opening and go straight up. -/
theorem slot (L : List P) (nonempty : ∃ p, p ∈ L) (b d D : Int)
    (touch : b = 0 ∨ b + d = D ∨ d = 1) (l s z h : P → Int) (X : P → P → Prop)
    (size : ∀ p, p ∈ L → 1 ≤ s p ∧ s p ≤ d ∧ 1 ≤ h p ∧ 0 ≤ l p ∧ l p + s p ≤ D)
    (apart : ∀ p q, p ∈ L → q ∈ L → p ≠ q → X p q ∨ l p + s p ≤ l q ∨ l q + s q ≤ l p ∨
      z p + h p ≤ z q ∨ z q + h q ≤ z p) :
    ∃ p, p ∈ L ∧ ∃ y, b ≤ y ∧ y + s p ≤ b + d ∧ ∀ q, q ∈ L → q ≠ p → X p q ∨
      (((l p + s p ≤ l q ∧ y + s p ≤ l q) ∨ (l q + s q ≤ l p ∧ l q + s q ≤ y) ∨
        z p + h p ≤ z q ∨ z q + h q ≤ z p) ∧
       (y + s p ≤ l q ∨ l q + s q ≤ y ∨ z q + h q ≤ z p)) := by
  by_cases near : ∃ p, p ∈ L ∧ (l p < b + d ∧ b < l p + s p)
  · obtain ⟨p, hp, np, top⟩ := best z _ L near
    obtain ⟨y, hy⟩ : ∃ y, (l p < b ∧ y = b) ∨ (b ≤ l p ∧ l p + s p ≤ b + d ∧ y = l p) ∨
        (b ≤ l p ∧ b + d < l p + s p ∧ y = b + d - s p) := by
      by_cases h1 : l p < b
      · exact ⟨b, .inl ⟨h1, rfl⟩⟩
      · by_cases h2 : l p + s p ≤ b + d
        · exact ⟨l p, .inr (.inl ⟨by omega, h2, rfl⟩)⟩
        · exact ⟨_, .inr (.inr ⟨by omega, by omega, rfl⟩)⟩
    have sp := size p hp
    by_cases free : ∀ q, q ∈ L → q ≠ p → X p q ∨
        ((l p + s p ≤ l q ∧ y + s p ≤ l q) ∨ (l q + s q ≤ l p ∧ l q + s q ≤ y) ∨
        z p + h p ≤ z q ∨ z q + h q ≤ z p)
    · refine ⟨p, hp, y, by omega, by omega, fun q hq ne => ?_⟩
      rcases free q hq ne with x | f
      · exact .inl x
      · refine .inr ⟨f, ?_⟩
        by_cases nq : l q < b + d ∧ b < l q + s q
        · have := top q hq nq; omega
        · omega
    · have ⟨q, hq, ne, block⟩ : ∃ q, q ∈ L ∧ q ≠ p ∧ ¬ (X p q ∨
          ((l p + s p ≤ l q ∧ y + s p ≤ l q) ∨ (l q + s q ≤ l p ∧ l q + s q ≤ y) ∨
          z p + h p ≤ z q ∨ z q + h q ≤ z p)) := by
        refine Classical.byContradiction fun k => free fun q hq ne => ?_
        exact Classical.byContradiction fun m => k ⟨q, hq, ne, m⟩
      have sq := size q hq
      have nx : ¬ X p q := fun x => block (.inl x)
      have nb := fun f => block (.inr f)
      have pq := (apart p q hp hq (Ne.symm ne)).resolve_left nx
      have inside : b ≤ l q ∧ l q + s q ≤ b + d ∧ z p < z q + h q := by omega
      refine ⟨q, hq, l q, inside.1, inside.2.1, fun r hr nr => ?_⟩
      rcases apart q r hq hr (Ne.symm nr) with x | f
      · exact .inl x
      · refine .inr ⟨by omega, ?_⟩
        by_cases n' : l r < b + d ∧ b < l r + s r
        · have := top r hr n'; omega
        · omega
  · have far : ∀ q, q ∈ L → b + d ≤ l q ∨ l q + s q ≤ b := by
      intro q hq
      by_cases c : b + d ≤ l q
      · exact .inl c
      · refine .inr (Int.not_lt.mp fun k => near ⟨q, hq, by omega, k⟩)
    -- the closest block, measured to the opening
    obtain ⟨p, hp, _, top⟩ := best (fun p => if b + d ≤ l p then b - l p else l p + s p - b - d)
      (fun _ => True) L ⟨nonempty.choose, nonempty.choose_spec, trivial⟩
    have sp := size p hp
    by_cases c : b + d ≤ l p
    · refine ⟨p, hp, b + d - s p, by omega, by omega, fun q hq ne => ?_⟩
      have sq := size q hq
      have t := top q hq trivial
      rcases apart p q hp hq (Ne.symm ne) with x | f
      · exact .inl x
      · refine .inr ⟨?_, by omega⟩
        simp only [c, if_true] at t
        by_cases c' : b + d ≤ l q
        · simp only [c', if_true] at t; omega
        · omega
    · refine ⟨p, hp, b, by omega, by omega, fun q hq ne => ?_⟩
      have sq := size q hq
      have fq := far q hq
      have t := top q hq trivial
      rcases apart p q hp hq (Ne.symm ne) with x | f
      · exact .inl x
      · refine .inr ⟨?_, by omega⟩
        simp only [c, if_false] at t
        by_cases c' : b + d ≤ l q
        · omega
        · simp only [c', if_false] at t; omega

/-- Among disjoint rectangles in the plane there is one, `p`, whose lower left corner is free: no
other one starts both left of the right end of `p` and below the upper end of `p`. -/
theorem free_corner (L : List P) (nonempty : ∃ p, p ∈ L) (x a y b : P → Int)
    (size : ∀ p, p ∈ L → 1 ≤ a p ∧ 1 ≤ b p ∧ 0 ≤ y p)
    (apart : ∀ p q, p ∈ L → q ∈ L → p ≠ q → x p + a p ≤ x q ∨ x q + a q ≤ x p ∨
      y p + b p ≤ y q ∨ y q + b q ≤ y p) :
    ∃ p, p ∈ L ∧ ∀ q, q ∈ L → q ≠ p → x p + a p ≤ x q ∨ y p + b p ≤ y q := by
  have walk : ∀ n : Nat, ∀ p, p ∈ L → y p < n →
      (∀ q, q ∈ L → q ≠ p → x q < x p + a p → y q < y p + b p → y q + b q ≤ y p) →
      ∃ p, p ∈ L ∧ ∀ q, q ∈ L → q ≠ p → x p + a p ≤ x q ∨ y p + b p ≤ y q := by
    intro n
    induction n with
    | zero => intro p hp h; have := size p hp; omega
    | succ n ih =>
      intro p hp hn inv
      by_cases k : ∃ q, q ∈ L ∧ (q ≠ p ∧ x q < x p + a p ∧ y q < y p + b p)
      · obtain ⟨r, hr, ⟨nr, xr, yr⟩, least⟩ := best (fun q => - x q) _ L k
        have below := inv r hr nr xr yr
        have sr := size r hr
        have sp := size p hp
        refine ih r hr (by omega) fun q hq nq xq yq => ?_
        have sq := size q hq
        have ap := apart q r hq hr nq
        by_cases c : x q < x p + a p
        · by_cases e : q = p
          · subst e; omega
          · have := least q hq ⟨e, c, by omega⟩
            omega
        · omega
      · refine ⟨p, hp, fun q hq ne => ?_⟩
        by_cases c : x q < x p + a p
        · exact .inr (Int.not_lt.mp fun m => k ⟨q, hq, ne, c, m⟩)
        · exact .inl (by omega)
  obtain ⟨p, hp, _, least⟩ := best (fun q => - x q) (fun _ => True) L
    ⟨nonempty.choose, nonempty.choose_spec, trivial⟩
  have sp := size p hp
  refine walk (y p + 1).toNat p hp (by
    have : ((y p + 1).toNat : Int) = y p + 1 := Int.toNat_of_nonneg (by omega)
    omega) fun q hq ne xq yq => ?_
  have sq := size q hq
  have := least q hq trivial
  have := apart q p hq hp ne
  omega

end Choice

section Leaving
variable {P : Type}

/-- Block `p` can slide along the first axis to `x'`, then along the second to `y'`, then straight
up, and meets no other block of `L`. -/
def Leaves (L : List P) (x a y b z h : P → Int) (p : P) (x' y' : Int) : Prop :=
  ∀ q, q ∈ L → q ≠ p →
    ((x p + a p ≤ x q ∧ x' + a p ≤ x q) ∨ (x q + a q ≤ x p ∧ x q + a q ≤ x') ∨
      y p + b p ≤ y q ∨ y q + b q ≤ y p ∨ z p + h p ≤ z q ∨ z q + h q ≤ z p) ∧
    (x' + a p ≤ x q ∨ x q + a q ≤ x' ∨ (y p + b p ≤ y q ∧ y' + b p ≤ y q) ∨
      (y q + b q ≤ y p ∧ y q + b q ≤ y') ∨ z p + h p ≤ z q ∨ z q + h q ≤ z p) ∧
    (x' + a p ≤ x q ∨ x q + a q ≤ x' ∨ y' + b p ≤ y q ∨ y q + b q ≤ y' ∨ z q + h q ≤ z p)

theorem wide (L : List P) (nonempty : ∃ p, p ∈ L) (W D v d : Int)
    (touch : v = 0 ∨ v + d = D ∨ d = 1) (x a y b z h : P → Int)
    (size : ∀ p, p ∈ L → 1 ≤ b p ∧ b p ≤ d ∧ 1 ≤ h p ∧ 0 ≤ y p ∧ y p + b p ≤ D ∧
      0 ≤ x p ∧ x p + a p ≤ W)
    (apart : ∀ p q, p ∈ L → q ∈ L → p ≠ q → x p + a p ≤ x q ∨ x q + a q ≤ x p ∨
      y p + b p ≤ y q ∨ y q + b q ≤ y p ∨ z p + h p ≤ z q ∨ z q + h q ≤ z p) :
    ∃ p, p ∈ L ∧ ∃ x' y', 0 ≤ x' ∧ x' + a p ≤ W ∧ v ≤ y' ∧ y' + b p ≤ v + d ∧
      Leaves L x a y b z h p x' y' := by
  obtain ⟨p, hp, y', h1, h2, free⟩ := slot L nonempty v d D touch y b z h
    (fun p q => x p + a p ≤ x q ∨ x q + a q ≤ x p)
    (fun p hp => by have := size p hp; omega)
    (fun p q hp hq ne => by have := apart p q hp hq ne; omega)
  have sp := size p hp
  refine ⟨p, hp, x p, y', by omega, by omega, h1, h2, fun q hq ne => ?_⟩
  have := free q hq ne
  have := apart p q hp hq (Ne.symm ne)
  omega

theorem thin (L : List P) (nonempty : ∃ p, p ∈ L) (D u v d : Int)
    (touch : v = 0 ∨ v + d = D ∨ d = 1) (x a y b z h : P → Int)
    (size : ∀ p, p ∈ L → a p = 1 ∧ 1 ≤ b p ∧ b p ≤ d ∧ 1 ≤ h p ∧ 0 ≤ y p ∧ y p + b p ≤ D)
    (apart : ∀ p q, p ∈ L → q ∈ L → p ≠ q → x p + a p ≤ x q ∨ x q + a q ≤ x p ∨
      y p + b p ≤ y q ∨ y q + b q ≤ y p ∨ z p + h p ≤ z q ∨ z q + h q ≤ z p) :
    ∃ p, p ∈ L ∧ ∃ x' y', u ≤ x' ∧ x' + a p ≤ u + 1 ∧ v ≤ y' ∧ y' + b p ≤ v + d ∧
      Leaves L x a y b z h p x' y' := by
  by_cases on : ∃ p, p ∈ L ∧ x p = u
  · have mem : ∀ p, p ∈ L.filter (fun p => decide (x p = u)) ↔ p ∈ L ∧ x p = u := by
      intro p; simp [List.mem_filter]
    obtain ⟨p, hp, y', h1, h2, free⟩ := slot (L.filter (fun p => decide (x p = u)))
      (by obtain ⟨p, hp⟩ := on; exact ⟨p, (mem p).2 hp⟩) v d D touch y b z h (fun _ _ => False)
      (fun p hp => by have := size p ((mem p).1 hp).1; omega)
      (fun p q hp hq ne => by
        have hp := (mem p).1 hp
        have hq := (mem q).1 hq
        have := apart p q hp.1 hq.1 ne
        have := size p hp.1
        have := size q hq.1
        omega)
    have hp := (mem p).1 hp
    have sp := size p hp.1
    refine ⟨p, hp.1, u, y', by omega, by omega, h1, h2, fun q hq ne => ?_⟩
    have sq := size q hq
    by_cases c : x q = u
    · have := free q ((mem q).2 ⟨hq, c⟩) ne
      simp only [false_or] at this
      omega
    · omega
  · obtain ⟨p, hp, _, top⟩ := best (fun p => if u ≤ x p then u - x p else x p - u)
      (fun _ => True) L ⟨nonempty.choose, nonempty.choose_spec, trivial⟩
    have sp := size p hp
    refine ⟨p, hp, u, v, by omega, by omega, by omega, by omega, fun q hq ne => ?_⟩
    have sq := size q hq
    have t := top q hq trivial
    have no : x q ≠ u := fun e => on ⟨q, hq, e⟩
    have ap := apart p q hp hq (Ne.symm ne)
    refine ⟨?_, by omega, by omega⟩
    by_cases c : u ≤ x p <;> by_cases c' : u ≤ x q <;> simp only [c, c', if_true, if_false] at t <;>
      omega

theorem flat (L : List P) (nonempty : ∃ p, p ∈ L) (W D u v w d : Int)
    (tx : u = 0 ∨ u + w = W) (ty : v = 0 ∨ v + d = D) (x a y b z h : P → Int)
    (size : ∀ p, p ∈ L → 1 ≤ a p ∧ a p ≤ w ∧ 1 ≤ b p ∧ b p ≤ d ∧ 0 ≤ x p ∧ x p + a p ≤ W ∧
      0 ≤ y p ∧ y p + b p ≤ D)
    (apart : ∀ p q, p ∈ L → q ∈ L → p ≠ q → x p + a p ≤ x q ∨ x q + a q ≤ x p ∨
      y p + b p ≤ y q ∨ y q + b q ≤ y p) :
    ∃ p, p ∈ L ∧ ∃ x' y', u ≤ x' ∧ x' + a p ≤ u + w ∧ v ≤ y' ∧ y' + b p ≤ v + d ∧
      Leaves L x a y b z h p x' y' := by
  rcases tx with tx | tx <;> rcases ty with ty | ty
  · obtain ⟨p, hp, free⟩ := free_corner L nonempty x a y b
      (fun p hp => by have := size p hp; omega) apart
    have sp := size p hp
    refine ⟨p, hp, 0, 0, by omega, by omega, by omega, by omega, fun q hq ne => ?_⟩
    have := free q hq ne
    have := size q hq
    have := apart p q hp hq (Ne.symm ne)
    omega
  · obtain ⟨p, hp, free⟩ := free_corner L nonempty x a (fun p => D - y p - b p) b
      (fun p hp => by have := size p hp; first | omega | (dsimp only; omega))
      (fun p q hp hq ne => by have := apart p q hp hq ne; dsimp only; omega)
    have sp := size p hp
    refine ⟨p, hp, 0, D - b p, by omega, by omega, by omega, by omega, fun q hq ne => ?_⟩
    have := free q hq ne
    have := size q hq
    have := apart p q hp hq (Ne.symm ne)
    omega
  · obtain ⟨p, hp, free⟩ := free_corner L nonempty (fun p => W - x p - a p) a y b
      (fun p hp => by have := size p hp; first | omega | (dsimp only; omega))
      (fun p q hp hq ne => by have := apart p q hp hq ne; dsimp only; omega)
    have sp := size p hp
    refine ⟨p, hp, W - a p, 0, by omega, by omega, by omega, by omega, fun q hq ne => ?_⟩
    have := free q hq ne
    have := size q hq
    have := apart p q hp hq (Ne.symm ne)
    omega
  · obtain ⟨p, hp, free⟩ := free_corner L nonempty (fun p => W - x p - a p) a
      (fun p => D - y p - b p) b
      (fun p hp => by have := size p hp; first | omega | (dsimp only; omega))
      (fun p q hp hq ne => by have := apart p q hp hq ne; dsimp only; omega)
    have sp := size p hp
    refine ⟨p, hp, W - a p, D - b p, by omega, by omega, by omega, by omega, fun q hq ne => ?_⟩
    have := free q hq ne
    have := size q hq
    have := apart p q hp hq (Ne.symm ne)
    omega

/-- The sizes of the opening for which everything can be packed. The box is `W` by `D` by `H` and
the opening is `[a, a+w)` by `[b, b+d)` in its top. -/
def Good (W D H a b w d : Int) : Prop :=
  (a = 0 ∨ a + w = W ∨ w = 1) ∧ (b = 0 ∨ b + d = D ∨ d = 1) ∧
    (H = 1 ∨ w = 1 ∨ d = 1 ∨ w = W ∨ d = D)

theorem some_leaves (L : List P) (nonempty : ∃ p, p ∈ L) {W D H a b w d : Int}
    (good : Good W D H a b w d) (ha : 0 ≤ a) (ha' : a + w ≤ W) (hb : 0 ≤ b) (hb' : b + d ≤ D)
    (x sx y sy z h : P → Int)
    (size : ∀ p, p ∈ L → 1 ≤ sx p ∧ sx p ≤ w ∧ 1 ≤ sy p ∧ sy p ≤ d ∧ 1 ≤ h p ∧ 0 ≤ x p ∧
      x p + sx p ≤ W ∧ 0 ≤ y p ∧ y p + sy p ≤ D ∧ 0 ≤ z p ∧ z p + h p ≤ H)
    (apart : ∀ p q, p ∈ L → q ∈ L → p ≠ q → x p + sx p ≤ x q ∨ x q + sx q ≤ x p ∨
      y p + sy p ≤ y q ∨ y q + sy q ≤ y p ∨ z p + h p ≤ z q ∨ z q + h q ≤ z p) :
    ∃ p, p ∈ L ∧ ∃ x' y', a ≤ x' ∧ x' + sx p ≤ a + w ∧ b ≤ y' ∧ y' + sy p ≤ b + d ∧
      (Leaves L x sx y sy z h p x' y' ∨ Leaves L y sy x sx z h p y' x') := by
  obtain ⟨gx, gy, g⟩ := good
  by_cases c1 : w = 1
  · obtain ⟨p, hp, x', y', h1, h2, h3, h4, l⟩ := thin L nonempty D a b d gy x sx y sy z h
      (fun p hp => by have := size p hp; omega) apart
    exact ⟨p, hp, x', y', h1, by omega, h3, h4, .inl l⟩
  by_cases c2 : d = 1
  · obtain ⟨p, hp, y', x', h1, h2, h3, h4, l⟩ := thin L nonempty W b a w gx y sy x sx z h
      (fun p hp => by have := size p hp; omega)
      (fun p q hp hq ne => by have := apart p q hp hq ne; omega)
    exact ⟨p, hp, x', y', h3, h4, h1, by omega, .inr l⟩
  by_cases c3 : w = W
  · obtain ⟨p, hp, x', y', h1, h2, h3, h4, l⟩ := wide L nonempty W D b d gy x sx y sy z h
      (fun p hp => by have := size p hp; omega) apart
    exact ⟨p, hp, x', y', by omega, by omega, h3, h4, .inl l⟩
  by_cases c4 : d = D
  · obtain ⟨p, hp, y', x', h1, h2, h3, h4, l⟩ := wide L nonempty D W a w gx y sy x sx z h
      (fun p hp => by have := size p hp; omega)
      (fun p q hp hq ne => by have := apart p q hp hq ne; omega)
    exact ⟨p, hp, x', y', h3, h4, by omega, by omega, .inr l⟩
  have one : H = 1 := by omega
  obtain ⟨p, hp, x', y', h1, h2, h3, h4, l⟩ := flat L nonempty W D a b w d (by omega) (by omega)
    x sx y sy z h (fun p hp => by have := size p hp; omega)
    (fun p q hp hq ne => by
      have := apart p q hp hq ne; have := size p hp; have := size q hq; omega)
  exact ⟨p, hp, x', y', h1, h2, h3, h4, .inl l⟩

end Leaving

/-! ## Plain blocks: three straight moves for each -/

section Blocks
open Classical
variable {P : Type}

/-- A block of size `a`, with its lowest corner at the origin. -/
def block (a c : Cell) : Prop :=
  0 ≤ c.x ∧ c.x < a.x ∧ 0 ≤ c.y ∧ c.y < a.y ∧ 0 ≤ c.z ∧ c.z < a.z

/-- Two blocks of sizes `a` and `b` with lowest corners `s` and `t` are apart. -/
def Apart (s a t b : Cell) : Prop :=
  s.x + a.x ≤ t.x ∨ t.x + b.x ≤ s.x ∨ s.y + a.y ≤ t.y ∨ t.y + b.y ≤ s.y ∨
    s.z + a.z ≤ t.z ∨ t.z + b.z ≤ s.z

/-- The opening `[a, a+w)` by `[b, b+d)`. -/
def Hole (a b w d : Int) (x y : Int) : Prop := a ≤ x ∧ x < a + w ∧ b ≤ y ∧ y < b + d

/-- The box with blocks of the given sizes. -/
def blocks (W D H a b w d : Int) (size : P → Cell) : Solid P :=
  room W D H (Hole a b w d) (fun p => block (size p))

/-- A lone block of size `a` may stand at `s`. -/
def Fine (W D H a b w d : Int) (s e : Cell) : Prop :=
  0 ≤ s.x ∧ s.x + e.x ≤ W ∧ 0 ≤ s.y ∧ s.y + e.y ≤ D ∧ 0 ≤ s.z ∧
    (s.z + e.z ≤ H ∨ (a ≤ s.x ∧ s.x + e.x ≤ a + w ∧ b ≤ s.y ∧ s.y + e.y ≤ b + d))

theorem apart_cells {s a t b c d : Cell} (h : Apart s a t b) (hc : block a c) (hd : block b d) :
    s.add c ≠ t.add d := by
  unfold Apart at h; unfold block at hc hd
  simp only [Cell.add, ne_eq, Cell.mk.injEq]; omega

/-- Two blocks are apart exactly when they share no cell. -/
theorem apart_iff {s a t b : Cell} (ha : 1 ≤ a.x ∧ 1 ≤ a.y ∧ 1 ≤ a.z)
    (hb : 1 ≤ b.x ∧ 1 ≤ b.y ∧ 1 ≤ b.z) :
    Apart s a t b ↔ ∀ c d, block a c → block b d → s.add c ≠ t.add d := by
  refine ⟨fun h c d => apart_cells h, fun h => ?_⟩
  refine Classical.byContradiction fun k => ?_
  have pick : ∀ s a t b : Int, 1 ≤ a → 1 ≤ b → ¬ s + a ≤ t → ¬ t + b ≤ s →
      ∃ c d, 0 ≤ c ∧ c < a ∧ 0 ≤ d ∧ d < b ∧ s + c = t + d := by
    intro s a t b h1 h2 h3 h4
    by_cases l : s ≤ t
    · exact ⟨t - s, 0, by omega⟩
    · exact ⟨0, s - t, by omega⟩
  unfold Apart at k
  obtain ⟨c1, d1, h1⟩ := pick s.x a.x t.x b.x ha.1 hb.1 (by omega) (by omega)
  obtain ⟨c2, d2, h2⟩ := pick s.y a.y t.y b.y ha.2.1 hb.2.1 (by omega) (by omega)
  obtain ⟨c3, d3, h3⟩ := pick s.z a.z t.z b.z ha.2.2 hb.2.2 (by omega) (by omega)
  refine h ⟨c1,c2,c3⟩ ⟨d1,d2,d3⟩ (by unfold block; simp only; omega)
    (by unfold block; simp only; omega) ?_
  simp only [Cell.add, Cell.mk.injEq]; omega

theorem fine_cells {W D H a b w d : Int} {s e c : Cell} (h : Fine W D H a b w d s e) (hc : block e c)
    (size : P → Cell) : ¬ (blocks W D H a b w d size).wall (s.add c) := by
  unfold Fine at h; unfold block at hc
  show ¬ ((_ ∧ ¬ InBox W D H _) ∨ (_ ∧ ¬ Hole a b w d _ _))
  unfold InBox Hole; simp only [Cell.add]; omega

/-- The blocks in `L` stand at `lo` and the others are outside. -/
noncomputable def at_places (L : List P) (lo : P → Cell) : State P Cell :=
  fun p => if p ∈ L then some (lo p) else none

/-- Block `p` stands at `s`, the others are as in `x`. -/
noncomputable def put (x : State P Cell) (p : P) (s : Cell) : State P Cell :=
  fun q => if q = p then some s else x q

variable {W D H a b w d : Int} {size : P → Cell}

theorem put_legal
    {x : State P Cell} {p : P} {s : Cell} (legal : Legal (blocks W D H a b w d size) x)
    (fine : Fine W D H a b w d s (size p))
    (apart : ∀ q t, q ≠ p → x q = some t → Apart s (size p) t (size q)) :
    Legal (blocks W D H a b w d size) (put x p s) := by
  have split : ∀ {q t}, put x p s q = some t → (q = p ∧ t = s) ∨ (q ≠ p ∧ x q = some t) := by
    intro q t h
    by_cases e : q = p
    · simp only [put, e, if_true, Option.some.injEq] at h; exact .inl ⟨e, h.symm⟩
    · simp only [put, e, if_false] at h; exact .inr ⟨e, h⟩
  constructor
  · intro q t c h sh
    rcases split h with ⟨e, f⟩ | ⟨_, h⟩
    · subst e; subst f; exact fine_cells fine sh size
    · exact legal.1 q t c h sh
  · intro q r t v c e ne h k sc sd
    rcases split h with ⟨e1, f1⟩ | ⟨n1, h'⟩ <;> rcases split k with ⟨e2, f2⟩ | ⟨n2, k'⟩
    · exact absurd (e1.trans e2.symm) ne
    · subst e1; subst f1; exact apart_cells (apart r v n2 k') sc sd
    · subst e2; subst f2; exact fun e => apart_cells (apart q t n1 h') sd sc e.symm
    · exact legal.2 q r t v c e ne h' k' sc sd

theorem put_slide
    {x : State P Cell} {p : P} {s u : Cell} (legal : Legal (blocks W D H a b w d size) x)
    (hu : Dir u) (m : Nat)
    (fine : ∀ i : Nat, i ≤ m → Fine W D H a b w d (s.go u i) (size p))
    (apart : ∀ i : Nat, i ≤ m → ∀ q t, q ≠ p → x q = some t →
      Apart (s.go u i) (size p) t (size q)) :
    Slide (blocks W D H a b w d size) (put x p s) (put x p (s.go u m)) := by
  have e : ∀ i : Int, shift (· = p) u i (put x p s) = put x p (s.go u i) := by
    intro i; funext q; by_cases h : q = p <;> simp [shift, put, h]
  refine ⟨(· = p), u, m, hu, (e m).symm, fun i hi => ?_⟩
  rw [e]
  exact put_legal legal (fine i hi) (apart i hi)

/-- A slide along one of the three axes. -/
theorem axis_slide
    {x : State P Cell} {p : P} {s t : Cell} (legal : Legal (blocks W D H a b w d size) x)
    (line : (s.y = t.y ∧ s.z = t.z) ∨ (s.x = t.x ∧ s.z = t.z) ∨ (s.x = t.x ∧ s.y = t.y))
    (free : ∀ c : Cell, ((s.x ≤ c.x ∧ c.x ≤ t.x) ∨ (t.x ≤ c.x ∧ c.x ≤ s.x)) →
      ((s.y ≤ c.y ∧ c.y ≤ t.y) ∨ (t.y ≤ c.y ∧ c.y ≤ s.y)) →
      ((s.z ≤ c.z ∧ c.z ≤ t.z) ∨ (t.z ≤ c.z ∧ c.z ≤ s.z)) →
      Fine W D H a b w d c (size p) ∧
      ∀ q v, q ≠ p → x q = some v → Apart c (size p) v (size q)) :
    Slide (blocks W D H a b w d size) (put x p s) (put x p t) := by
  have run : ∀ u (m : Nat), Dir u → s.go u m = t →
      (∀ i : Nat, i ≤ m → Fine W D H a b w d (s.go u i) (size p) ∧
        ∀ q v, q ≠ p → x q = some v → Apart (s.go u i) (size p) v (size q)) →
      Slide (blocks W D H a b w d size) (put x p s) (put x p t) := by
    intro u m hu e h
    have := put_slide (p := p) (s := s) legal hu m (fun i hi => (h i hi).1)
      (fun i hi => (h i hi).2)
    rwa [e] at this
  obtain ⟨sx, sy, sz⟩ := s
  obtain ⟨tx, ty, tz⟩ := t
  simp only at line free
  rcases line with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 <;> subst e2
  · rcases Int.le_total sx tx with l | l
    · refine run ⟨1,0,0⟩ (tx - sx).toNat (by simp [Dir]) ?_ fun i hi => free _ ?_ ?_ ?_ <;>
        simp only [Cell.go, Cell.mk.injEq] <;>
        have := Int.toNat_of_nonneg (Int.sub_nonneg_of_le l) <;> omega
    · refine run ⟨-1,0,0⟩ (sx - tx).toNat (by simp [Dir]) ?_ fun i hi => free _ ?_ ?_ ?_ <;>
        simp only [Cell.go, Cell.mk.injEq] <;>
        have := Int.toNat_of_nonneg (Int.sub_nonneg_of_le l) <;> omega
  · rcases Int.le_total sy ty with l | l
    · refine run ⟨0,1,0⟩ (ty - sy).toNat (by simp [Dir]) ?_ fun i hi => free _ ?_ ?_ ?_ <;>
        simp only [Cell.go, Cell.mk.injEq] <;>
        have := Int.toNat_of_nonneg (Int.sub_nonneg_of_le l) <;> omega
    · refine run ⟨0,-1,0⟩ (sy - ty).toNat (by simp [Dir]) ?_ fun i hi => free _ ?_ ?_ ?_ <;>
        simp only [Cell.go, Cell.mk.injEq] <;>
        have := Int.toNat_of_nonneg (Int.sub_nonneg_of_le l) <;> omega
  · rcases Int.le_total sz tz with l | l
    · refine run ⟨0,0,1⟩ (tz - sz).toNat (by simp [Dir]) ?_ fun i hi => free _ ?_ ?_ ?_ <;>
        simp only [Cell.go, Cell.mk.injEq] <;>
        have := Int.toNat_of_nonneg (Int.sub_nonneg_of_le l) <;> omega
    · refine run ⟨0,0,-1⟩ (sz - tz).toNat (by simp [Dir]) ?_ fun i hi => free _ ?_ ?_ ?_ <;>
        simp only [Cell.go, Cell.mk.injEq] <;>
        have := Int.toNat_of_nonneg (Int.sub_nonneg_of_le l) <;> omega

/-- The blocks fit through the opening one by one. -/
def Admissible (w d : Int) (size : P → Cell) : Prop :=
  ∀ p, 1 ≤ (size p).x ∧ (size p).x ≤ w ∧ 1 ≤ (size p).y ∧ (size p).y ≤ d ∧ 1 ≤ (size p).z

/-- All blocks lie inside the box and no two meet. -/
def Arranged (W D H : Int) (size lo : P → Cell) : Prop :=
  (∀ p, 0 ≤ (lo p).x ∧ (lo p).x + (size p).x ≤ W ∧ 0 ≤ (lo p).y ∧ (lo p).y + (size p).y ≤ D ∧
    0 ≤ (lo p).z ∧ (lo p).z + (size p).z ≤ H) ∧
  ∀ p q, p ≠ q → Apart (lo p) (size p) (lo q) (size q)

theorem places_legal
    {lo : P → Cell} (arr : Arranged W D H size lo) (L : List P) :
    Legal (blocks W D H a b w d size) (at_places L lo) := by
  have get : ∀ {p s}, at_places L lo p = some s → p ∈ L ∧ s = lo p := by
    intro p s h
    by_cases m : p ∈ L
    · simp only [at_places, m, if_true, Option.some.injEq] at h; exact ⟨m, h.symm⟩
    · simp [at_places, m] at h
  constructor
  · intro p s c h sh
    obtain ⟨_, e⟩ := get h; subst e
    refine fine_cells ?_ sh size
    have := arr.1 p
    unfold Fine; omega
  · intro p q s t c e ne h k sc sd
    obtain ⟨_, e1⟩ := get h; obtain ⟨_, e2⟩ := get k; subst e1; subst e2
    exact apart_cells (arr.2 p q ne) sc sd

theorem clear_out {W D H a b w d : Int} (good : Good W D H a b w d)
    (ha : 0 ≤ a) (ha' : a + w ≤ W) (hb : 0 ≤ b) (hb' : b + d ≤ D)
    {size lo : P → Cell} (adm : Admissible w d size) (arr : Arranged W D H size lo) :
    ∀ n : Nat, ∀ L : List P, L.length ≤ n →
      ∃ k, k ≤ 3 * n ∧ Route (blocks W D H a b w d size) k (at_places L lo) empty := by
  intro n
  induction n with
  | zero =>
    intro L h
    have : L = [] := List.length_eq_zero.mp (by omega)
    subst this
    have : at_places ([] : List P) lo = empty := by funext p; simp [at_places, empty]
    rw [this]; exact ⟨0, by omega, .nil _⟩
  | succ n ih =>
    intro L len
    by_cases ne : ∃ p, p ∈ L
    case neg =>
      have : at_places L lo = empty := by
        funext p; simp [at_places, empty, show ¬ p ∈ L from fun h => ne ⟨p, h⟩]
      rw [this]; exact ⟨0, by omega, .nil _⟩
    obtain ⟨p, hp, x', y', h1, h2, h3, h4, l⟩ := some_leaves L ne good ha ha' hb hb'
      (fun p => (lo p).x) (fun p => (size p).x) (fun p => (lo p).y) (fun p => (size p).y)
      (fun p => (lo p).z) (fun p => (size p).z)
      (fun p _ => by have := adm p; have := arr.1 p; dsimp only; omega)
      (fun p q _ _ ne => by have := arr.2 p q ne; unfold Apart at this; exact this)
    unfold Leaves at l
    dsimp only at l
    obtain ⟨R, mem, short⟩ : ∃ R : List P, (∀ q, q ∈ R ↔ q ∈ L ∧ q ≠ p) ∧ R.length < L.length := by
      refine ⟨L.filter (fun q => decide (q ≠ p)), fun q => by simp [List.mem_filter], ?_⟩
      have := List.length_filter_lt_length_iff_exists (p := fun q => decide (q ≠ p)) L
      exact this.mpr ⟨p, hp, by simp⟩
    obtain ⟨k, hk, rest⟩ := ih R (by omega)
    have le := places_legal (a := a) (b := b) (w := w) (d := d) (size := size) arr R
    have others : ∀ q v, q ≠ p → at_places R lo q = some v → q ∈ L ∧ v = lo q := by
      intro q v nq h
      by_cases m : q ∈ R
      · simp only [at_places, m, if_true, Option.some.injEq] at h
        exact ⟨((mem q).1 m).1, h.symm⟩
      · simp [at_places, m] at h
    have start : at_places L lo = put (at_places R lo) p (lo p) := by
      funext q
      by_cases e : q = p
      · subst e; simp [at_places, put, hp]
      · have : q ∈ R ↔ q ∈ L := by rw [mem]; exact ⟨fun h => h.1, fun h => ⟨h, e⟩⟩
        simp [at_places, put, e, this]
    have sp := adm p
    have ip := arr.1 p
    have up : Slide (blocks W D H a b w d size)
        (put (at_places R lo) p ⟨x', y', (lo p).z⟩)
        (put (at_places R lo) p ⟨x', y', (lo p).z + H⟩) := by
      refine axis_slide le (.inr (.inr ⟨rfl, rfl⟩)) fun c c1 c2 c3 => ⟨?_, ?_⟩
      · unfold Fine; simp only at c1 c2 c3 ⊢; omega
      · intro q v nq hv
        obtain ⟨mq, e⟩ := others q v nq hv; subst e
        simp only at c1 c2 c3
        rcases l with l | l <;> have := (l q mq nq).2.2 <;> unfold Apart <;> omega
    have gone : Aside (blocks W D H a b w d size)
        (put (at_places R lo) p ⟨x', y', (lo p).z + H⟩)
        (at_places R lo) := by
      intro q
      by_cases e : q = p
      · subst e
        refine .inr (.inr ⟨?_, _, by simp [put]; rfl, ?_⟩)
        · have : ¬ q ∈ R := fun m => ((mem q).1 m).2 rfl
          simp [at_places, this]
        · intro c hc k
          change (Cell.add _ c).z < H at k
          change block (size q) c at hc
          unfold block at hc; simp only [Cell.add] at k; omega
      · exact .inl (by simp [put, e])
    have final : Route (blocks W D H a b w d size) (k + 1)
        (put (at_places R lo) p ⟨x', y', (lo p).z⟩) empty := by
      refine .slide up (.aside ?_ le gone rest)
      obtain ⟨G, u, m, _, e, k⟩ := up
      rw [e]; exact k m (Nat.le_refl _)
    rw [start]
    refine ⟨k + 1 + 1 + 1, by omega, ?_⟩
    rcases l with l | l
    · refine .slide (y := put (at_places R lo) p ⟨x', (lo p).y, (lo p).z⟩) ?_
        (.slide ?_ final)
      · refine axis_slide le (.inl ⟨rfl, rfl⟩) fun c c1 c2 c3 => ⟨?_, ?_⟩
        · unfold Fine; simp only at c1 c2 c3 ⊢; omega
        · intro q v nq hv
          obtain ⟨mq, e⟩ := others q v nq hv; subst e
          simp only at c1 c2 c3
          have := (l q mq nq).1; unfold Apart; omega
      · refine axis_slide le (.inr (.inl ⟨rfl, rfl⟩)) fun c c1 c2 c3 => ⟨?_, ?_⟩
        · unfold Fine; simp only at c1 c2 c3 ⊢; omega
        · intro q v nq hv
          obtain ⟨mq, e⟩ := others q v nq hv; subst e
          simp only at c1 c2 c3
          have := (l q mq nq).2.1; unfold Apart; omega
    · refine .slide (y := put (at_places R lo) p ⟨(lo p).x, y', (lo p).z⟩) ?_
        (.slide ?_ final)
      · refine axis_slide le (.inr (.inl ⟨rfl, rfl⟩)) fun c c1 c2 c3 => ⟨?_, ?_⟩
        · unfold Fine; simp only at c1 c2 c3 ⊢; omega
        · intro q v nq hv
          obtain ⟨mq, e⟩ := others q v nq hv; subst e
          simp only at c1 c2 c3
          have := (l q mq nq).1; unfold Apart; omega
      · refine axis_slide le (.inl ⟨rfl, rfl⟩) fun c c1 c2 c3 => ⟨?_, ?_⟩
        · unfold Fine; simp only at c1 c2 c3 ⊢; omega
        · intro q v nq hv
          obtain ⟨mq, e⟩ := others q v nq hv; subst e
          simp only at c1 c2 c3
          have := (l q mq nq).2.1; unfold Apart; omega

/-- With a good opening every arrangement of admissible blocks can be packed. Three straight
moves for each block are enough. Here `L` is any list that names every block. -/
theorem three_moves {W D H a b w d : Int} (good : Good W D H a b w d)
    (ha : 0 ≤ a) (ha' : a + w ≤ W) (hb : 0 ≤ b) (hb' : b + d ≤ D)
    {size lo : P → Cell} (adm : Admissible w d size) (arr : Arranged W D H size lo)
    (L : List P) (all : ∀ p, p ∈ L) :
    ∃ k, k ≤ 3 * L.length ∧
      Route (blocks W D H a b w d size) k empty (fun p => some (lo p)) := by
  obtain ⟨k, hk, r⟩ := clear_out good ha ha' hb hb' adm arr L.length L (Nat.le_refl _)
  have e : at_places L lo = fun p => some (lo p) := by funext p; simp [at_places, all p]
  rw [e] at r
  exact ⟨k, hk, r.turn⟩

end Blocks
end PuttingIn
