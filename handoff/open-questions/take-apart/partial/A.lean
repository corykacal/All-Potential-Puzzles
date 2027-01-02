-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PlatesOnRods
import CompactMachine

namespace FreeThePrize

open PlatesOnRods

variable {V H P : Type}

/-! ### Boxes that parts can leave -/

/-- Loose parts in walls with openings. `free` says which cubes are not wall. The cubes outside the
block between `lo` and `hi` are free as well. Some parts show the positions of the visible
pieces. -/
structure Frame (V : Type) where
  Part : Type
  free : Solid
  shape : Part → Solid
  shown : V → Part
  lo : Place
  hi : Place

/-- The place of every part. A part without a place is gone. -/
abbrev Frame.State (B : Frame V) : Type := B.Part → Option Place

/-- No present part meets a wall and no two present parts share a cube. -/
structure Frame.Fits (B : Frame V) (a : B.State) : Prop where
  inside : ∀ p d, a p = some d → ∀ x y z, Covers (B.shape p) d x y z → B.free x y z
  apart : ∀ p q d e, p ≠ q → a p = some d → a q = some e → ∀ x y z,
    Covers (B.shape p) d x y z → Covers (B.shape q) e x y z → False

/-- The place `d` after a shift by `v`. -/
def shift (v d : Place) : Place := (d.1 + v.1, d.2.1 + v.2.1, d.2.2 + v.2.2)

/-- The present parts in `S` slide together by one cube along one axis. -/
def Shove (S : P → Prop) (a b : P → Option Place) : Prop :=
  ∃ v : Place, Near (0, 0, 0) v ∧ (∀ p, S p → a p ≠ none ∧ b p = (a p).map (shift v)) ∧
    ∀ p, ¬ S p → b p = a p

/-- Part `p` at the place `d` has no cube in the block of the box. -/
def Frame.Away (B : Frame V) (p : B.Part) (d : Place) : Prop :=
  ∀ x y z, Covers (B.shape p) d x y z → ¬ Inside B.lo B.hi x y z

/-- Parts that are wholly outside are put aside. All other parts stay where they are. -/
def Frame.Cleared (B : Frame V) (b c : B.State) : Prop :=
  ∀ p, (c p = none ∧ ∀ d, b p = some d → B.Away p d) ∨
    (c p = b p ∧ ∀ d, b p = some d → ¬ B.Away p d)

/-- The positions that the box shows. -/
def Frame.look (B : Frame V) (a : B.State) (v : V) : Bool := decide (a (B.shown v) = some (0, 1, 0))

/-- Playing with the box. In every step a group of parts slides by one cube, and then the parts
that are outside are put aside. A step with `m` shown parts counts as `m` moves. The relation `law`
is a house rule about the shown positions before and after the slide. -/
inductive Frame.Play (B : Frame V) (law : (V → Bool) → (V → Bool) → Prop) (a : B.State) :
    Nat → B.State → Prop
  | stay : B.Fits a → B.Play law a 0 a
  | step {k m b b' c} (S : B.Part → Prop) : B.Play law a k b → Shove S b b' → B.Fits b' →
      law (B.look b) (B.look b') → Count (fun v => S (B.shown v)) m → B.Cleared b' c →
      B.Play law a (k + m) c

/-! ### The shapes -/

/-- The channels of the arms and the tunnels of the prizes. -/
def extra (N c : Nat) : Solid := fun x y z =>
  0 ≤ y ∧ y < 6 * c ∧
    ((y % 3 ≠ 0 ∧ z = 2 ∧ -3 - N ≤ x ∧ x ≤ -2 - y / 3) ∨
     (y % 6 = 3 ∧ (z = 2 ∨ z = 3) ∧ (x = -3 - N ∨ x = -2 - N)))

/-- All cubes that are not wall. -/
def free (D : Plan) (c : Nat) : Solid := fun x y z =>
  ¬ (-3 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧ y ≤ 3 * D.plates + D.rods + 1 ∧
    -2 ≤ z ∧ z ≤ D.plates + 4) ∨ D.hollow x y z ∨ extra D.plates c x y z

/-- The arm of plate `i`. The even plates are guards, and their arm ends in a nose. The odd plates
are plugs, and their arm ends in a ridge of two cubes. -/
def arm (N c : Nat) (i : Int) : Solid := fun x y z =>
  i < 2 * c ∧ z = 2 ∧
    ((y = 3 * i + 1 ∧ -3 - N ≤ x ∧ x ≤ -2 - i) ∨
     (i % 2 = 0 ∧ y = 3 * i + 2 ∧ x = -3 - N) ∨
     (i % 2 = 1 ∧ y = 3 * i ∧ (x = -3 - N ∨ x = -2 - N)))

/-- A plate with its arm. -/
def armed (D : Plan) (c : Nat) (i : Int) : Solid := fun x y z =>
  D.plate i x y z ∨ arm D.plates c i x y z

/-- Prize number `p` is a block of two cubes, one above the other. -/
def prize (N : Nat) (p : Int) : Solid := fun x y z =>
  x = -2 - N ∧ y = 6 * p + 3 ∧ (z = 2 ∨ z = 3)

/-- The box of a list of rules with `c` prizes. -/
def prizeBox (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H))) (c : Nat) : Frame V where
  Part := ((V ⊕ H) ⊕ Fin F.length) ⊕ Fin c
  free := free (plan code N F) c
  shape q := match q with
    | .inl (.inl i) => armed (plan code N F) c (code i)
    | .inl (.inr r) => (plan code N F).rod (r.val : Int)
    | .inr p => prize N (p.val : Int)
  shown v := .inl (.inl (.inl v))
  lo := (-3 - N, -1 - F.length, -2)
  hi := (8 * F.length + 1, 3 * N + F.length + 1, N + 4)

/-! ### Every part stays in its known places -/

/-- At most one cube away. -/
def Close (d e : Place) : Prop := e = d ∨ Near d e

theorem armed_place (D : Plan) (c : Nat) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (b : Bool)
    (d : Place) (near : Close (0, bit b, 0) d)
    (h : ∀ x y z, Covers (armed D c i) d x y z → free D c x y z) :
    ∃ b', d = (0, bit b', 0) := by
  obtain ⟨dx, dy, dz⟩ := d
  have near' : (dx = 0 ∨ dx = 1 ∨ dx = -1) ∧ (dy = -1 ∨ dy = 0 ∨ dy = 1 ∨ dy = 2) ∧
      (dz = 0 ∨ dz = 1 ∨ dz = -1) := by
    have hb := bit_or b
    unfold Close Near at near
    simp only [Prod.mk.injEq] at near
    omega
  clear near
  have a := h (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz)
    (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩)
  have b := h (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz)
    (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩)
  have a' : D.hollow (-1 - i + dx) (3 * i + 1 + dy) (-1 + dz) := by
    rcases a with a | a | a
    · exact absurd a (by omega)
    · exact a
    · unfold extra at a
      omega
  have b' : D.hollow (8 * D.rods + dx) (3 * i + 1 + dy) (3 + D.plates - i + dz) := by
    rcases b with b | b | b
    · exact absurd b (by omega)
    · exact b
    · unfold extra at b
      omega
  have known : dx = 0 ∧ (dy = 0 ∨ dy = 1) ∧ dz = 0 := by
    simp only [Plan.hollow, Plan.window] at a' b'
    omega
  refine ⟨decide (dy = 1), ?_⟩
  obtain ⟨rfl, hy, rfl⟩ := known
  rw [← bit_of hy]

theorem rod_box (D : Plan) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods)
    (sound : D.Sound) (x y z : Int) (h : D.rod r x y z) :
    0 ≤ x ∧ x ≤ 8 * D.rods - 2 ∧ -D.rods ≤ y ∧ y ≤ 3 * D.plates + D.rods ∧ z = 0 := by
  obtain ⟨hz, h⟩ := h
  rcases h with h | h | ⟨a, h⟩ | h
  · omega
  · omega
  · have := sound.layer _ _ a
    omega
  · omega

theorem rod_spot (D : Plan) (c : Nat) (sound : D.Sound) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods)
    (b b' : Bool) (d : Place) (near : Close (bit b, 0, bit b') d)
    (h : ∀ x y z, Covers (D.rod r) d x y z → free D c x y z) :
    (∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z) ∧ ∃ u u', d = (bit u, 0, bit u') := by
  have hollow : ∀ x y z, Covers (D.rod r) d x y z → D.hollow x y z := by
    intro x y z k
    obtain ⟨dx, dy, dz⟩ := d
    have near' : (-1 ≤ dx ∧ dx ≤ 2) ∧ (-1 ≤ dy ∧ dy ≤ 1) ∧ (-1 ≤ dz ∧ dz ≤ 2) := by
      have hb := bit_or b
      have hb' := bit_or b'
      unfold Close Near at near
      simp only [Prod.mk.injEq] at near
      omega
    have q := rod_box D r r0 rM sound _ _ _ k
    simp only at q
    rcases h x y z k with a | a | a
    · exact absurd a (by omega)
    · exact a
    · unfold extra at a
      omega
  refine ⟨hollow, ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := rod_place D r r0 rM d hollow
  obtain ⟨dx, dy, dz⟩ := d
  simp only at h1 h2 h3
  refine ⟨decide (dx = 1), decide (dz = 1), ?_⟩
  rw [← bit_of h1, ← bit_of h3, h2]

/-- A prize moves only along its tunnel. -/
theorem prize_spot (D : Plan) (c : Nat) (p : Int) (p0 : 0 ≤ p) (pc : p < c)
    (room : 2 * c ≤ D.plates) (n : Nat) (hn : n ≤ 1) (d : Place)
    (near : Close (-(n : Int), 0, 0) d)
    (h : ∀ x y z, Covers (prize D.plates p) d x y z → free D c x y z) :
    ∃ m : Nat, m ≤ 2 ∧ d = (-(m : Int), 0, 0) := by
  obtain ⟨dx, dy, dz⟩ := d
  have near' : (dx = 0 ∨ dx = 1 ∨ dx = -1 ∨ dx = -2) ∧ (dy = 0 ∨ dy = 1 ∨ dy = -1) ∧
      (dz = 0 ∨ dz = 1 ∨ dz = -1) ∧ (dx = -2 → dy = 0 ∧ dz = 0) := by
    unfold Close Near at near
    simp only [Prod.mk.injEq] at near
    omega
  clear near
  have a := h (-2 - D.plates + dx) (6 * p + 3 + dy) (2 + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
  have b := h (-2 - D.plates + dx) (6 * p + 3 + dy) (3 + dz)
    ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
  by_cases out : dx = -2
  · obtain ⟨rfl, rfl⟩ := near'.2.2.2 out
    exact ⟨2, by omega, by rw [out]; rfl⟩
  · have hollow : ∀ x y z, D.hollow x y z → -D.plates ≤ x := by
      intro x y z k
      unfold Plan.hollow Plan.window at k
      omega
    have a' : extra D.plates c (-2 - D.plates + dx) (6 * p + 3 + dy) (2 + dz) := by
      rcases a with a | a | a
      · exact absurd a (by omega)
      · have := hollow _ _ _ a
        omega
      · exact a
    have b' : extra D.plates c (-2 - D.plates + dx) (6 * p + 3 + dy) (3 + dz) := by
      rcases b with b | b | b
      · exact absurd b (by omega)
      · have := hollow _ _ _ b
        omega
      · exact b
    have : (dx = 0 ∨ dx = -1) ∧ dy = 0 ∧ dz = 0 := by
      unfold extra at a' b'
      omega
    obtain ⟨hx, rfl, rfl⟩ := this
    rcases hx with rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩


end FreeThePrize
