-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PlatesOnRods
import CompactMachine

/-!
Getting a prize out of a box is as general as any goal.

Take any puzzle whose pieces have two positions each, any legal start and any set of goal positions.
There is a box of solid blocks with a prize in it. The prize can leave the box exactly when the
puzzle has been brought to a goal. The fewest slides that free the prize are the fewest moves that
solve the puzzle and one more, which opens the door.

The box may also hold several prizes, and it can notice which of them are really gone. This is the
general tool for puzzles that come apart.

The model. All parts are made of unit cubes. They slide by whole cubes and never turn. In one step
any group of parts slides together by one cube, and afterwards no two parts share a cube and no part
meets a wall. The walls are a finite block with openings, and all cubes beyond the block are free. A
part that lies wholly beyond the block is put aside. It is gone and never in the way again. Slides of
shown plates are counted. Slides of hidden plates, rods and prizes are free.

What is proved:

* `every_prize_box`. Take any set R of allowed positions of the shown plates, among them a guard and a
  plug for each of c prizes. The only demand on R is that a plug is in only while the guard of this
  prize is open. Then there is one box that does what R allows and nothing else. One plate after the
  other changes its position, and every position is in R. A plug goes in only when its prize is gone.
  A prize leaves only while its guard is open and its plug is out. The numbers of moves agree, and
  pushing groups gains nothing. Only prizes ever leave. A house rule about the shown plates, such as a
  latch, may be added to both sides. It has to be a rule that a group of plates can also follow one
  plate at a time (`Fair`).
* `free_the_prize`. For every puzzle R with two-position pieces and every set G of goals there is a
  box with one prize. For every legal position x of the puzzle there is an arrangement with all parts
  in the box. From there the prize can be out after at most k + 1 slides of shown plates exactly when
  the puzzle can reach G from x in at most k moves. Without a slide of a shown plate it never gets
  out, and no other part ever leaves.
* `prize_made`. The walls are one connected block, and so is every part. Each part lies within the
  corners of the box at the start.
* `fits_seat`. The list of all full arrangements.

How the box works. It is the box of `PlatesOnRods.lean` with a tunnel for every prize at its left
end. The tunnel is two cubes long and two cubes high and lies in the wall between two plates. The
prize is a block of two cubes, one above the other, and it stands in the inner half. The plate on one
side is its guard. An arm of the guard reaches along a channel to the mouth of the tunnel. There it
ends in a nose, which closes the mouth or not. The plate on the other side is its plug. Its arm ends in
a ridge that fills the lower row of the tunnel or not. So the ridge can go in only when the prize is
gone. The channels are one cube high, so the prize cannot stray into them.

Why nothing else is possible. Two far corners of every plate keep it in its chamber as before. The
rods never reach the left end. So after a slide of any group each part is again in one of its known
places (`shove_seat`).

What was known. `PlatesOnRods.lean` has the closed box for every puzzle, and `every_puzzle` of
`CompactMachine.lean` gives the rules for any set of positions. Hearn and Demaine, PSPACE-completeness
of sliding-block puzzles and other problems through the nondeterministic constraint logic model of
computation (2005, https://arxiv.org/abs/cs/0205005), ask whether one chosen block can be moved.
There the number of moves is not kept and nothing leaves the board. No earlier result was found in
which a part leaves exactly at a chosen goal and the lengths of the solutions are kept.

Not covered. The plates and rods never leave the box, so this is not a theorem about boxes that come
apart as a whole. Turning is not covered. Slides of hidden plates and rods are not counted, so the
number here is not the number of all slides. Sizes are not given: the box has one plate for every
piece and every hidden piece, two plates and one block for the prize, and one rod for every rule. How
a hand reaches the plates is not part of the model. The guard can be seen from outside at the mouth.
-/

namespace FreeThePrize

open PlatesOnRods

variable {V H P W : Type}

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

/-! ### The full arrangements -/

/-- The place of a prize that has been pulled by some cubes. -/
def spot (κ : Option Nat) : Option Place := κ.map fun n : Nat => (-(n : Int), 0, 0)

theorem spot_some {κ : Option Nat} {d : Place} :
    spot κ = some d ↔ ∃ n : Nat, κ = some n ∧ d = (-(n : Int), 0, 0) := by
  cases κ <;> simp [spot, eq_comm]

/-- The plates show the position `s`, rod `r` is in the place `w r`, and prize `p` has been pulled
by `κ p` cubes or is gone. -/
def seat {m c : Nat} (s : V ⊕ H → Bool) (w : Fin m → Bool × Bool) (κ : Fin c → Option Nat) :
    ((V ⊕ H) ⊕ Fin m) ⊕ Fin c → Option Place
  | .inl q => some (place s w q)
  | .inr p => spot (κ p)

/-- What the plates and the prizes ask of each other. A prize is in the box only while its plug is
out, and it stands in the outer half of the tunnel only while its guard is open. -/
def Good {c : Nat} (gate plug : Fin c → V) (s : V → Bool) (κ : Fin c → Option Nat) : Prop :=
  ∀ p n, κ p = some n → n ≤ 2 ∧ (n ≤ 1 → s (plug p) = true) ∧ (n = 1 → s (gate p) = false)

theorem armed_apart (D : Plan) (c : Nat) (i j : Int) (less : i < j) (s t : Bool)
    (no : i % 2 = 0 → j = i + 1 → i < 2 * c → s = true → t = false → False) (x y z : Int)
    (h : Covers (armed D c i) (0, bit s, 0) x y z)
    (g : Covers (armed D c j) (0, bit t, 0) x y z) : False := by
  have hs : (s = true ∧ bit s = 1) ∨ bit s = 0 := by cases s <;> simp [bit]
  have ht : (t = false ∧ bit t = 0) ∨ bit t = 1 := by cases t <;> simp [bit]
  have h' : (y = 3 * i + 1 + bit s) ∨ (i < 2 * c ∧ x = -3 - D.plates ∧ i % 2 = 0 ∧
      y = 3 * i + 2 + bit s) ∨ (i % 2 = 1 ∧ y = 3 * i + bit s) := by
    rcases h with h | h
    · have := h.1
      simp only at this
      omega
    · simp only [arm] at h
      omega
  have g' : (y = 3 * j + 1 + bit t) ∨ (j % 2 = 0 ∧ y = 3 * j + 2 + bit t) ∨
      (j % 2 = 1 ∧ y = 3 * j + bit t) := by
    rcases g with h | h
    · have := h.1
      simp only at this
      omega
    · simp only [arm] at h
      omega
  have e : i % 2 = 0 ∧ j = i + 1 ∧ i < 2 * c ∧ bit s = 1 ∧ bit t = 0 := by omega
  refine no e.1 e.2.1 e.2.2.1 ?_ ?_
  · rcases hs with h | h
    · exact h.1
    · omega
  · rcases ht with h | h
    · exact h.1
    · omega

theorem armed_free (D : Plan) (c : Nat) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates)
    (s : Bool) (x y z : Int) (h : Covers (armed D c i) (0, bit s, 0) x y z) : free D c x y z := by
  rcases h with h | h
  · exact .inr (.inl (plate_fits D i i0 iN _ (bit_or s) x y z h))
  · have hs := bit_or s
    refine .inr (.inr ?_)
    simp only [arm] at h
    unfold extra
    rcases hs with e | e <;> rw [e] at h <;> omega

theorem prize_cube {N : Nat} {p x y z : Int} {n : Nat}
    (h : Covers (prize N p) (-(n : Int), 0, 0) x y z) :
    x = -2 - N - n ∧ y = 6 * p + 3 ∧ (z = 2 ∨ z = 3) := by
  simp only [Covers, prize] at h
  omega

theorem cube_prize {N : Nat} {p x y z : Int} {n : Nat}
    (h : x = -2 - N - n ∧ y = 6 * p + 3 ∧ (z = 2 ∨ z = 3)) :
    Covers (prize N p) (-(n : Int), 0, 0) x y z := by
  simp only [Covers, prize]
  omega

theorem prize_apart (D : Plan) (c : Nat) (i p : Int) (s : Bool) (n : Nat)
    (one : i = 2 * p → n = 1 → s = false) (two : i = 2 * p + 1 → n ≤ 1 → s = true) (x y z : Int)
    (h : Covers (prize D.plates p) (-(n : Int), 0, 0) x y z)
    (g : Covers (armed D c i) (0, bit s, 0) x y z) : False := by
  have h := prize_cube h
  have b := bit_or s
  rcases g with g | g
  · have := g.1
    simp only at this
    omega
  · simp only [arm] at g
    have cases' : (i = 2 * p ∧ n = 1 ∧ bit s = 1) ∨ (i = 2 * p + 1 ∧ n ≤ 1 ∧ bit s = 0) := by omega
    rcases cases' with ⟨a, b, e⟩ | ⟨a, b, e⟩
    · rw [one a b] at e
      exact absurd e (by decide)
    · rw [two a b] at e
      exact absurd e (by decide)

section fits

variable {code : V ⊕ H → Nat} {N c : Nat} {F : List (Rule (V ⊕ H))} {gate plug : Fin c → V}

/-- The plates of the prizes come first. Prize `p` has the guard `2 p` and the plug `2 p + 1`. -/
structure Numbered (code : V ⊕ H → Nat) (N : Nat) (F : List (Rule (V ⊕ H)))
    (gate plug : Fin c → V) : Prop where
  inj : ∀ i j, code i = code j → i = j
  lt : ∀ i, code i < N
  small : ∀ r, r ∈ F → r.length ≤ 3
  gate : ∀ p, code (.inl (gate p)) = 2 * p.val
  plug : ∀ p, code (.inl (plug p)) = 2 * p.val + 1

theorem Numbered.room (h : Numbered code N F gate plug) : 2 * c ≤ N := by
  cases c with
  | zero => omega
  | succ c =>
    have := h.lt (.inl (plug (Fin.last c)))
    rw [h.plug] at this
    simp only [Fin.last] at this
    omega

theorem Numbered.is_gate (h : Numbered code N F gate plug) {q : V ⊕ H} {p : Fin c}
    (e : (code q : Int) = 2 * (p.val : Int)) : q = .inl (gate p) :=
  h.inj _ _ (by rw [h.gate]; omega)

theorem Numbered.is_plug (h : Numbered code N F gate plug) {q : V ⊕ H} {p : Fin c}
    (e : (code q : Int) = 2 * (p.val : Int) + 1) : q = .inl (plug p) :=
  h.inj _ _ (by rw [h.plug]; omega)

theorem place_rods {m : Nat} {s t : V ⊕ H → Bool} {w u : Fin m → Bool × Bool}
    (h : place s w = place t u) : w = u := by
  funext r
  have : (bit (w r).1, 0, bit (w r).2) = ((bit (u r).1, 0, bit (u r).2) : Place) :=
    congrFun h (.inr r)
  exact Prod.ext (bit_inj (congrArg (fun d : Place => d.1) this))
    (bit_inj (congrArg (fun d : Place => d.2.2) this))

/-- Parts that fit follow the rules. -/
theorem seat_fits (h : Numbered code N F gate plug) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 2)
    (f : (prizeBox code N F c).Fits (seat s w κ)) :
      Seated F s w ∧ Good gate plug (fun v => s (.inl v)) κ := by
  have sound := plan_sound h.lt h.small
  have known := fits_iff h.inj h.lt h.small (F := F)
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  refine ⟨?_, ?_⟩
  · have old : (build code N F).Fits (place s w) := by
      constructor
      · rintro (i | r) x y z k
        · exact plate_fits (plan code N F) (code i) (by omega)
            (by have := h.lt i; omega) _ (bit_or _) x y z k
        · have := r.isLt
          exact (rod_spot (plan code N F) c sound r.val (by omega) (by omega) (w r).1 (w r).2 _
            (.inl rfl) (f.inside (.inl (.inr r)) _ rfl)).1 x y z k
      · intro p q ne x y z k g
        refine f.apart (.inl p) (.inl q) _ _ (fun e => ne (Sum.inl.inj e)) rfl rfl x y z ?_ ?_
        · cases p with
          | inl i => exact .inl k
          | inr r => exact k
        · cases q with
          | inl i => exact .inl g
          | inr r => exact g
    obtain ⟨s', w', e, ok⟩ := (known _).mp old
    rw [place_pieces e, place_rods e]
    exact ok
  · intro p n hn
    have n2 := hκ p n hn
    refine ⟨n2, fun n1 => ?_, fun n1 => ?_⟩
    · refine Classical.byContradiction fun no => ?_
      have no : s (.inl (plug p)) = false := by simpa using no
      refine f.apart (.inr p) (.inl (.inl (.inl (plug p)))) (-(n : Int), 0, 0)
        (0, bit (s (.inl (plug p))), 0) (by simp) (by simp [seat, spot, hn]) rfl
        (-2 - N - n) (6 * p.val + 3) 2 (cube_prize ⟨rfl, rfl, .inl rfl⟩) (.inr ?_)
      have := p.isLt
      rw [no, h.plug]
      simp only [Covers, bit, arm, eN, Bool.false_eq_true, if_false, if_true]
      omega
    · refine Classical.byContradiction fun no => ?_
      have no : s (.inl (gate p)) = true := by simpa using no
      refine f.apart (.inr p) (.inl (.inl (.inl (gate p)))) (-(n : Int), 0, 0)
        (0, bit (s (.inl (gate p))), 0) (by simp) (by simp [seat, spot, hn]) rfl
        (-2 - N - n) (6 * p.val + 3) 2 (cube_prize ⟨rfl, rfl, .inl rfl⟩) (.inr ?_)
      have := p.isLt
      rw [no, h.gate]
      simp only [Covers, bit, arm, eN, Bool.false_eq_true, if_false, if_true]
      omega

/-- The list of all full arrangements. -/
theorem fits_seat (h : Numbered code N F gate plug) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 2)
    (calm : ∀ p, s (.inl (plug p)) = false → s (.inl (gate p)) = false) :
    (prizeBox code N F c).Fits (seat s w κ) ↔
      Seated F s w ∧ Good gate plug (fun v => s (.inl v)) κ := by
  have sound := plan_sound h.lt h.small
  have known := fits_iff h.inj h.lt h.small (F := F)
  have room := h.room
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  constructor
  · exact seat_fits h hκ
  · rintro ⟨seated, good⟩
    have old := (known _).mpr ⟨s, w, rfl, seated⟩
    have rod_hollow : ∀ r x y z, Covers ((plan code N F).rod (r.val : Int))
        (place s w (.inr r)) x y z → (plan code N F).hollow x y z := fun r =>
      old.inside (.inr r)
    have rod_side : ∀ (r : Fin F.length) x y z, Covers ((plan code N F).rod (r.val : Int))
        (place s w (.inr r)) x y z → 0 ≤ x := by
      intro r x y z k
      have k' := rod_box (plan code N F) r.val (by omega) (by have := r.isLt; omega) sound _ _ _ k
      have e : (place s w (.inr r)).1 = bit (w r).1 := rfl
      have := bit_or (w r).1
      omega
    have plates : ∀ i j : V ⊕ H, i ≠ j → ∀ x y z,
        Covers (armed (plan code N F) c (code i)) (0, bit (s i), 0) x y z →
        Covers (armed (plan code N F) c (code j)) (0, bit (s j), 0) x y z → False := by
      have half : ∀ i j : V ⊕ H, code i < code j → ∀ x y z,
          Covers (armed (plan code N F) c (code i)) (0, bit (s i), 0) x y z →
          Covers (armed (plan code N F) c (code j)) (0, bit (s j), 0) x y z → False := by
        intro i j less
        refine armed_apart _ c _ _ (by omega) _ _ fun even next low on off => ?_
        have lt : code i / 2 < c := by omega
        have gi : i = .inl (gate ⟨code i / 2, lt⟩) := h.is_gate (by simp only; omega)
        have pj : j = .inl (plug ⟨code i / 2, lt⟩) := h.is_plug (by simp only; omega)
        rw [pj] at off
        rw [gi, calm _ off] at on
        exact absurd on (by decide)
      intro i j ne x y z k g
      by_cases less : code i < code j
      · exact half i j less x y z k g
      · have : code i ≠ code j := fun e => ne (h.inj _ _ e)
        exact half j i (by omega) x y z g k
    have mixed : ∀ (i : V ⊕ H) (r : Fin F.length) x y z,
        Covers (armed (plan code N F) c (code i)) (0, bit (s i), 0) x y z →
        Covers ((plan code N F).rod (r.val : Int)) (place s w (.inr r)) x y z → False := by
      intro i r x y z k g
      rcases k with k | k
      · exact old.apart (.inl i) (.inr r) (by simp) x y z k g
      · have := rod_side r x y z g
        have := h.lt i
        simp only [arm] at k
        omega
    have coins : ∀ (p : Fin c) n, κ p = some n → ∀ (i : V ⊕ H) x y z,
        Covers (prize N (p.val : Int)) (-(n : Int), 0, 0) x y z →
        Covers (armed (plan code N F) c (code i)) (0, bit (s i), 0) x y z → False := by
      intro p n hn i
      obtain ⟨-, one, two⟩ := good p n hn
      refine prize_apart (plan code N F) c (code i) p.val (s i) n (fun e n1 => ?_) fun e n1 => ?_
      · rw [h.is_gate e]
        exact two n1
      · rw [h.is_plug e]
        exact one n1
    constructor
    · rintro ((i | r) | p) d hd x y z k
      · cases hd
        exact armed_free (plan code N F) c (code i) (by omega) (by have := h.lt i; omega) _ x y z k
      · cases hd
        exact .inr (.inl (rod_hollow r x y z k))
      · replace hd := spot_some.mp hd
        obtain ⟨n, hn, rfl⟩ := hd
        have k := prize_cube k
        have n2 := hκ p n hn
        have := p.isLt
        show free (plan code N F) c x y z
        unfold free extra
        rw [eN, eM]
        by_cases out : n = 2
        · exact .inl (by omega)
        · exact .inr (.inr (by omega))
    · rintro ((i | r) | p) ((j | t) | q) d e ne hd he x y z k g
      · cases hd
        cases he
        exact plates i j (fun e => ne (by rw [e])) x y z k g
      · cases hd
        cases he
        exact mixed i t x y z k g
      · cases hd
        replace he := spot_some.mp he
        obtain ⟨n, hn, rfl⟩ := he
        exact coins q n hn i x y z g k
      · cases hd
        cases he
        exact mixed j r x y z g k
      · cases hd
        cases he
        exact old.apart (.inr r) (.inr t) (fun e => ne (by rw [Sum.inr.inj e])) x y z k g
      · cases hd
        replace he := spot_some.mp he
        obtain ⟨n, -, rfl⟩ := he
        have := rod_side r x y z k
        have := prize_cube g
        omega
      · cases he
        replace hd := spot_some.mp hd
        obtain ⟨n, hn, rfl⟩ := hd
        exact coins p n hn j x y z k g
      · cases he
        replace hd := spot_some.mp hd
        obtain ⟨n, -, rfl⟩ := hd
        have := rod_side t x y z g
        have := prize_cube k
        omega
      · replace hd := spot_some.mp hd
        replace he := spot_some.mp he
        obtain ⟨n, -, rfl⟩ := hd
        obtain ⟨m, -, rfl⟩ := he
        have a := prize_cube k
        have b := prize_cube g
        exact ne (by rw [show p = q from Fin.ext (by omega)])

end fits

/-! ### The same play without solids -/

open Classical in
/-- The position in which piece `v` has been set to `b`. -/
noncomputable def set {I A : Type} (s : I → A) (v : I) (b : A) : I → A := fun i => if i = v then b else s i

theorem set_same {I A : Type} (s : I → A) (v : I) (b : A) : set s v b v = b := if_pos rfl

theorem set_other {I A : Type} (s : I → A) {v i : I} (b : A) (ne : i ≠ v) : set s v b i = s i :=
  if_neg ne

/-- Playing by the rules. One piece changes its position, or one prize leaves. A plug goes in only
when its prize is gone. A prize leaves only while its guard is open and its plug is out. The number
counts the moves of pieces. The list `g` says which prizes are gone. -/
inductive Hand {c : Nat} (gate plug : Fin c → V) (R : (V → Bool) → Prop)
    (law : (V → Bool) → (V → Bool) → Prop) (x : V → Bool) (e : Fin c → Bool) :
    Nat → (V → Bool) → (Fin c → Bool) → Prop
  | stay : Hand gate plug R law x e 0 x e
  | turn {k y z g} : Hand gate plug R law x e k y g → OneMove y z → R z → law y z →
      (∀ p, z (plug p) = false → g p = true) → Hand gate plug R law x e (k + 1) z g
  | take {k y g} (p : Fin c) : Hand gate plug R law x e k y g → y (gate p) = false →
      y (plug p) = true → g p = false → Hand gate plug R law x e k y (set g p true)

/-- What we ask of a house rule. Staying is allowed, and a change of several pieces that is allowed
can be made one piece after the other. -/
structure Fair (law : (V → Bool) → (V → Bool) → Prop) : Prop where
  refl : ∀ x, law x x
  split : ∀ x y, law x y → x ≠ y → ∃ v, y v ≠ x v ∧ law x (set x v (y v)) ∧ law (set x v (y v)) y

section hand

variable {c : Nat} {gate plug : Fin c → V} {R : (V → Bool) → Prop}
  {law : (V → Bool) → (V → Bool) → Prop} {x : V → Bool} {e : Fin c → Bool}

/-- Several prizes leave, one after the other. -/
theorem Hand.takes {k : Nat} {y : V → Bool} {g' : Fin c → Bool} :
    ∀ (l : List (Fin c)) {g : Fin c → Bool}, Hand gate plug R law x e k y g →
      (∀ p, p ∉ l → g' p = g p) → (∀ p, g p = true → g' p = true) →
      (∀ p, g p = false → g' p = true → y (gate p) = false ∧ y (plug p) = true) →
      Hand gate plug R law x e k y g'
  | [], g, h, same, _, _ => by
    have : g' = g := funext fun p => same p (List.not_mem_nil p)
    exact this ▸ h
  | p :: l, g, h, same, more, ok => by
    by_cases c' : g' p = g p
    · refine Hand.takes l h (fun q hq => ?_) more ok
      by_cases e : q = p
      · rw [e, c']
      · exact same q fun m => (List.mem_cons.mp m).elim e hq
    · have gp : g p = false := by
        cases gp : g p with
        | false => rfl
        | true => exact absurd ((more p gp).trans gp.symm) c'
      have gp' : g' p = true := by
        cases gp' : g' p with
        | false => exact absurd (gp'.trans gp.symm) c'
        | true => rfl
      refine Hand.takes l (.take p h (ok p gp gp').1 (ok p gp gp').2 gp) (fun q hq => ?_)
        (fun q hq => ?_) fun q hq hq' => ?_
      · by_cases e : q = p
        · rw [e, set_same, gp']
        · rw [set_other _ _ e]
          exact same q fun m => (List.mem_cons.mp m).elim e hq
      · by_cases e : q = p
        · rw [e, gp']
        · rw [set_other _ _ e] at hq
          exact more q hq
      · by_cases e : q = p
        · rw [e, set_same] at hq
          exact absurd hq (by decide)
        · rw [set_other _ _ e] at hq
          exact ok q hq hq'

/-- Several pieces change, one after the other. -/
theorem Hand.turns (fair : Fair law) {y : V → Bool} {g : Fin c → Bool} :
    ∀ (n : Nat) {k : Nat} (z : V → Bool), Hand gate plug R law x e k z g →
      (∃ l : List V, l.Nodup ∧ l.length = n ∧ ∀ v, v ∈ l ↔ y v ≠ z v) → law z y →
      (∀ u, (∀ v, u v = z v ∨ u v = y v) → R u ∧ ∀ p, u (plug p) = false → g p = true) →
      Hand gate plug R law x e (k + n) y g
  | 0, k, z, h, ⟨l, _, len, mem⟩, _, _ => by
    have : l = [] := List.length_eq_zero.mp len
    subst this
    have : y = z := funext fun v => Classical.byContradiction fun ne => by cases (mem v).mpr ne
    exact this ▸ h
  | n + 1, k, z, h, ⟨l, once, len, mem⟩, ok, all => by
    have _inst : DecidableEq V := fun a b => Classical.propDecidable (a = b)
    have ne : z ≠ y := by
      intro same
      subst same
      cases l with
      | nil => simp at len
      | cons v l => exact (mem v).mp (List.mem_cons_self v l) rfl
    obtain ⟨v, change, one, two⟩ := fair.split z y ok ne
    have mix : ∀ u, set z v (y v) u = z u ∨ set z v (y v) u = y u := by
      intro u
      by_cases e : u = v
      · rw [e, set_same]
        exact .inr rfl
      · exact .inl (set_other _ _ e)
    have step := Hand.turn h ⟨v, by rw [set_same]; exact change, fun i ne => set_other _ _ ne⟩
      (all _ mix).1 one (all _ mix).2
    have more := Hand.turns fair n _ step ⟨l.erase v, once.erase v, by
      rw [List.length_erase_of_mem ((mem v).mpr change), len]; rfl, fun u => ?_⟩ two fun u hu =>
        all u fun i => ?_
    · rwa [show k + 1 + n = k + (n + 1) by omega] at more
    · rw [once.mem_erase_iff, mem u]
      by_cases e : u = v
      · rw [e, set_same]
        exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h⟩
      · rw [set_other _ _ e]
        exact ⟨fun h => h.2, fun h => ⟨e, h⟩⟩
    · rcases hu i with h | h
      · rw [h]
        exact mix i
      · exact .inr h

end hand

/-! ### Every play with the box goes by the rules -/

/-- A prize that has been pulled by two cubes is gone. -/
def settle {c : Nat} (κ : Fin c → Option Nat) (p : Fin c) : Option Nat :=
  if κ p = some 2 then none else κ p

theorem settle_some {c : Nat} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 2)
    {p : Fin c} {n : Nat} (h : settle κ p = some n) : κ p = some n ∧ n ≤ 1 := by
  unfold settle at h
  split at h
  · cases h
  · rename_i no
    have := hκ p n h
    have : n ≠ 2 := fun e => no (e ▸ h)
    exact ⟨h, by omega⟩

/-- Which prizes are gone. -/
def gone {c : Nat} (κ : Fin c → Option Nat) (p : Fin c) : Bool := (κ p).isNone

theorem cleared_one {B : Frame V} {b c c' : B.State} (h : B.Cleared b c) (h' : B.Cleared b c') :
    c = c' := by
  funext p
  rcases h p with ⟨e, a⟩ | ⟨e, a⟩ <;> rcases h' p with ⟨e', a'⟩ | ⟨e', a'⟩
  · rw [e, e']
  · cases hb : b p with
    | none => rw [e, e', hb]
    | some d => exact absurd (a d hb) (a' d hb)
  · cases hb : b p with
    | none => rw [e, e', hb]
    | some d => exact absurd (a' d hb) (a d hb)
  · rw [e, e']

section plays

variable {code : V ⊕ H → Nat} {N c : Nat} {F : List (Rule (V ⊕ H))} {gate plug : Fin c → V}

theorem look_seat (s : V ⊕ H → Bool) (w : Fin F.length → Bool × Bool) (κ : Fin c → Option Nat) :
    (prizeBox code N F c).look (seat s w κ) = fun v => s (.inl v) := by
  funext v
  show decide (some ((0, bit (s (.inl v)), 0) : Place) = some (0, 1, 0)) = s (.inl v)
  cases s (.inl v) <;> decide

theorem armed_cube (D : Plan) (c : Nat) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) (s : Bool) :
    Covers (armed D c i) (0, bit s, 0) (-1 - i) (3 * i + 1 + bit s) (-1) :=
  .inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
    by simp only; omega, by simp only; omega⟩

theorem rod_core (D : Plan) (r : Int) (r0 : 0 ≤ r) (rM : r < D.rods) (u v : Bool) :
    Covers (D.rod r) (bit u, 0, bit v) (8 * r + 2 + bit u) 0 (bit v) :=
  ⟨by simp only; omega, .inl ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩⟩

theorem cleared_seat (h : Numbered code N F gate plug) (s : V ⊕ H → Bool)
    (w : Fin F.length → Bool × Bool) {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 2) :
    (prizeBox code N F c).Cleared (seat s w κ) (seat s w (settle κ)) := by
  have room := h.room
  have corner : ∀ x y z : Int, Inside (prizeBox code N F c).lo (prizeBox code N F c).hi x y z ↔
      -3 - (N : Int) ≤ x ∧ x ≤ 8 * F.length + 1 ∧ -1 - (F.length : Int) ≤ y ∧
        y ≤ 3 * N + F.length + 1 ∧ -2 ≤ z ∧ z ≤ N + 4 := fun _ _ _ => Iff.rfl
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  rintro ((i | r) | p)
  · refine .inr ⟨rfl, fun d hd away => ?_⟩
    cases hd
    have b := bit_or (s i)
    have := h.lt i
    refine away _ _ _ (armed_cube (plan code N F) c (code i) (by omega) (by omega) (s i)) ((corner _ _ _).2 (by omega))
  · refine .inr ⟨rfl, fun d hd away => ?_⟩
    cases hd
    have b := bit_or (w r).1
    have b' := bit_or (w r).2
    have := r.isLt
    refine away _ _ _ (rod_core (plan code N F) r.val (by omega) (by omega) (w r).1 (w r).2)
      ((corner _ _ _).2 (by omega))
  · by_cases out : κ p = some 2
    · refine .inl ⟨by simp [seat, settle, out, spot], fun d hd x y z k inside => ?_⟩
      obtain ⟨n, hn, rfl⟩ := spot_some.mp hd
      rw [out] at hn
      cases hn
      have k := prize_cube k
      have := (corner _ _ _).1 inside
      omega
    · refine .inr ⟨by simp [seat, settle, out], fun d hd away => ?_⟩
      obtain ⟨n, hn, rfl⟩ := spot_some.mp hd
      have := hκ p n hn
      have : n ≠ 2 := fun e => out (e ▸ hn)
      have := p.isLt
      exact away (-2 - N - n) (6 * p.val + 3) 2 (cube_prize ⟨rfl, rfl, .inl rfl⟩)
        ((corner _ _ _).2 (by omega))

theorem shove_close {S : P → Prop} {a b : P → Option Place} (h : Shove S a b) {p : P} {d : Place}
    (hd : a p = some d) : ∃ e, b p = some e ∧ Close d e := by
  obtain ⟨v, near, go, rest⟩ := h
  by_cases hp : S p
  · refine ⟨shift v d, by rw [(go p hp).2, hd]; rfl, .inr ?_⟩
    unfold Near shift at *
    simp only at near ⊢
    omega
  · exact ⟨d, by rw [rest p hp, hd], .inl rfl⟩

theorem shove_none {S : P → Prop} {a b : P → Option Place} (h : Shove S a b) {p : P}
    (hd : a p = none) : b p = none := by
  obtain ⟨_, _, go, rest⟩ := h
  have : ¬ S p := fun hp => (go p hp).1 hd
  exact (rest p this).trans hd

/-- After a slide of any group every part is again in one of its known places. -/
theorem shove_seat (h : Numbered code N F gate plug) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    {S : (prizeBox code N F c).Part → Prop} {b : (prizeBox code N F c).State}
    (push : Shove S (seat s w κ) b) (fits : (prizeBox code N F c).Fits b) :
    ∃ t u κ', b = seat t u κ' ∧ (∀ p n, κ' p = some n → n ≤ 2) ∧
      (∀ p, κ' p = none ↔ κ p = none) := by
  have sound := plan_sound h.lt h.small
  have room := h.room
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  have plates : ∀ i : V ⊕ H, ∃ t : Bool, b (.inl (.inl i)) = some (0, bit t, 0) := by
    intro i
    obtain ⟨e, he, close⟩ := shove_close push (p := .inl (.inl i)) rfl
    obtain ⟨t, rfl⟩ := armed_place (plan code N F) c (code i) (by omega)
      (by have := h.lt i; omega) (s i) e close (fits.inside (.inl (.inl i)) _ he)
    exact ⟨t, he⟩
  have rods : ∀ r : Fin F.length, ∃ u : Bool × Bool,
      b (.inl (.inr r)) = some (bit u.1, 0, bit u.2) := by
    intro r
    obtain ⟨e, he, close⟩ := shove_close push (p := .inl (.inr r)) rfl
    have := r.isLt
    obtain ⟨-, u, u', rfl⟩ := rod_spot (plan code N F) c sound r.val (by omega) (by omega)
      (w r).1 (w r).2 e close (fits.inside (.inl (.inr r)) _ he)
    exact ⟨(u, u'), he⟩
  have coins : ∀ p : Fin c, ∃ n : Option Nat, b (.inr p) = spot n ∧ (∀ m, n = some m → m ≤ 2) ∧
      (n = none ↔ κ p = none) := by
    intro p
    cases hp : κ p with
    | none => exact ⟨none, shove_none push (by simp [seat, hp, spot]), by simp, by simp⟩
    | some n =>
      obtain ⟨e, he, close⟩ := shove_close push (p := .inr p) (d := (-(n : Int), 0, 0))
        (by simp [seat, hp, spot])
      have := p.isLt
      obtain ⟨m, hm, rfl⟩ := prize_spot (plan code N F) c p.val (by omega) (by omega)
        (by omega) n (hκ p n hp) e close (fits.inside (.inr p) _ he)
      exact ⟨some m, he, fun k hk => by cases hk; exact hm, by simp⟩
  refine ⟨fun i => Classical.choose (plates i), fun r => Classical.choose (rods r),
    fun p => Classical.choose (coins p), ?_, fun p => (Classical.choose_spec (coins p)).2.1,
    fun p => (Classical.choose_spec (coins p)).2.2⟩
  funext q
  rcases q with (i | r) | p
  · exact Classical.choose_spec (plates i)
  · exact Classical.choose_spec (rods r)
  · exact (Classical.choose_spec (coins p)).1

/-- The plates and rods of a pushed group form a pushed group in the old box. -/
theorem shove_push {m : Nat} {s t : V ⊕ H → Bool} {w u : Fin m → Bool × Bool}
    {κ κ' : Fin c → Option Nat} {S : ((V ⊕ H) ⊕ Fin m) ⊕ Fin c → Prop}
    (h : Shove S (seat s w κ) (seat t u κ')) :
    Push (fun q => S (.inl q)) (place s w) (place t u) := by
  obtain ⟨v, near, go, rest⟩ := h
  exact ⟨v, near, fun q hq => Option.some.inj (go (.inl q) hq).2,
    fun q hq => Option.some.inj (rest (.inl q) hq)⟩

/-- **From the box to the rules.** -/
theorem play_hand (h : Numbered code N F gate plug) {R : (V → Bool) → Prop}
    (same : SamePuzzle R (Written F))
    {law : (V → Bool) → (V → Bool) → Prop} (fair : Fair law) {x : V → Bool} {f : H → Bool}
    {w : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    {k : Nat} {b : (prizeBox code N F c).State}
    (play : (prizeBox code N F c).Play law (seat (join x f) w κ) k b) :
    ∃ s u κ', b = seat s u κ' ∧ (∀ p n, κ' p = some n → n ≤ 1) ∧ Seated F s u ∧
      Good gate plug (fun v => s (.inl v)) κ' ∧
      Hand gate plug R law x (gone κ) k (fun v => s (.inl v)) (gone κ') := by
  induction play with
  | stay fits =>
    obtain ⟨one, two⟩ := seat_fits h (fun p n e => Nat.le_succ_of_le (hκ p n e)) fits
    exact ⟨_, _, _, rfl, hκ, one, two, .stay⟩
  | @step k m b b' d S _ push fits ok count clear ih =>
    obtain ⟨s, u, κ₁, rfl, h1, seated, good, hand⟩ := ih
    obtain ⟨t, u', κ₂, rfl, h2, none'⟩ := shove_seat h h1 push fits
    obtain ⟨seated', good'⟩ := seat_fits h h2 fits
    have := cleared_one clear (cleared_seat h t u' h2)
    subst this
    have good2 : Good gate plug (fun v => t (.inl v)) (settle κ₂) := fun p n e =>
      good' p n (settle_some h2 e).1
    refine ⟨_, _, _, rfl, fun p n e => (settle_some h2 e).2, seated', good2, ?_⟩
    -- first the prizes that leave
    have taken : Hand gate plug R law x (gone κ) k (fun v => s (.inl v)) (gone (settle κ₂)) := by
      have same1 : ∀ p, gone κ₁ p = false → gone (settle κ₂) p = true → κ₂ p = some 2 := by
        intro p a b
        unfold gone settle at b
        split at b
        · assumption
        · have : κ₂ p = none := by simpa using b
          have := (none' p).mp this
          rw [gone, this] at a
          exact absurd a (by decide)
      refine hand.takes (fins c) (fun p hp => absurd (fins_complete c p) hp) (fun p hp => ?_)
        fun p a b => ?_
      · have : κ₁ p = none := by simpa [gone] using hp
        have := (none' p).mpr this
        simp [gone, settle, this]
      · have two := same1 p a b
        cases e : κ₁ p with
        | none =>
          rw [(none' p).mpr e] at two
          cases two
        | some n =>
          have n1 : n = 1 := by
            obtain ⟨e', he', close⟩ := shove_close push (p := .inr p) (d := (-(n : Int), 0, 0))
              (by simp [seat, e, spot])
            have he' : spot (κ₂ p) = some e' := he'
            rw [two] at he'
            simp only [spot, Option.map_some', Option.some.injEq] at he'
            subst he'
            have := h1 p n e
            unfold Close Near at close
            simp only [Prod.mk.injEq] at close
            omega
          obtain ⟨-, a, b⟩ := good p n e
          exact ⟨b n1, a (by omega)⟩
    -- then the plates that move
    obtain ⟨moved, still⟩ := push_plates (shove_push push)
    have seated2 : Seated F t u := by
      rcases still with e | e
      · exact e ▸ seated'
      · exact e ▸ seated
    rw [look_seat, look_seat] at ok
    obtain ⟨l, once, len, mem⟩ := count
    refine taken.turns fair m _ ⟨l, once, len, fun v => (mem v).trans (moved (.inl v))⟩ ok
      fun z hz => ⟨(same.positions z).mpr ⟨fun e => s (.inr e), ?_⟩, fun p hp => ?_⟩
    · refine seated_meets (w := u) (seated_between seated seated2 (u := join z _) fun i => ?_)
      cases i with
      | inl v => exact hz v
      | inr e => exact .inl rfl
    · cases e : settle κ₂ p with
      | none => simp [gone, e]
      | some n =>
        obtain ⟨e2, n1⟩ := settle_some h2 e
        have after := (good' p n e2).2.1 n1
        have before : s (.inl (plug p)) = true := by
          cases e1 : κ₁ p with
          | none =>
            rw [(none' p).mpr e1] at e2
            cases e2
          | some m => exact (good p m e1).2.1 (h1 p m e1)
        have : z (plug p) = true := (hz (plug p)).elim (fun e => e.trans before) fun e => e.trans after
        rw [this] at hp
        exact absurd hp (by decide)

end plays

/-! ### Everything that the rules allow can be played with the box -/

/-- No prize has been pulled, and the prizes in `e` are gone. -/
def home {c : Nat} (e : Fin c → Bool) (p : Fin c) : Option Nat := if e p then none else some 0

theorem gone_home {c : Nat} (e : Fin c → Bool) : gone (home e) = e := by
  funext p
  unfold gone home
  cases e p <;> rfl

theorem settle_low {c : Nat} {κ : Fin c → Option Nat} (h : ∀ p n, κ p = some n → n ≤ 1) :
    settle κ = κ := by
  funext p
  exact if_neg fun e => absurd (h p 2 e) (by omega)

theorem home_low {c : Nat} {e : Fin c → Bool} : ∀ p n, home e p = some n → n ≤ 1 := by
  intro p n h
  unfold home at h
  split at h
  · cases h
  · cases h
    omega

section back

variable {code : V ⊕ H → Nat} {N c : Nat} {F : List (Rule (V ⊕ H))} {gate plug : Fin c → V}
  {law : (V → Bool) → (V → Bool) → Prop} {a : (prizeBox code N F c).State} {k : Nat}

/-- One plate or rod slides. -/
theorem one_slide (h : Numbered code N F gate plug) {s t : V ⊕ H → Bool}
    {w u : Fin F.length → Bool × Bool} {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    (play : (prizeBox code N F c).Play law a k (seat s w κ)) {q : (V ⊕ H) ⊕ Fin F.length}
    (move : Slide q (place s w) (place t u)) (fits : (prizeBox code N F c).Fits (seat t u κ))
    (ok : law (fun v => s (.inl v)) fun v => t (.inl v)) {m : Nat}
    (count : Count (fun v : V => Sum.inl (Sum.inl v) = q) m) :
    (prizeBox code N F c).Play law a (k + m) (seat t u κ) := by
  have clear := cleared_seat h t u fun p n e => Nat.le_succ_of_le (hκ p n e)
  rw [settle_low hκ] at clear
  obtain ⟨d, near, go, rest⟩ := slide_push move
  refine .step (fun r => r = .inl q) play ⟨d, near, ?_, ?_⟩ fits
    (by rw [look_seat, look_seat]; exact ok) ?_ clear
  · rintro _ rfl
    exact ⟨by simp [seat], congrArg some (go q rfl)⟩
  · intro r hr
    cases r with
    | inl r => exact congrArg some (rest r fun e => hr (congrArg _ e))
    | inr p => rfl
  · obtain ⟨l, once, len, mem⟩ := count
    exact ⟨l, once, len, fun v => (mem v).trans ⟨congrArg _, Sum.inl.inj⟩⟩

theorem count_none {q : (V ⊕ H) ⊕ P} (no : ∀ v, Sum.inl (Sum.inl v) ≠ q) :
    Count (fun v : V => Sum.inl (Sum.inl v) = q) 0 :=
  ⟨[], .nil, rfl, fun v => ⟨fun m => absurd m (List.not_mem_nil v), fun e => absurd e (no v)⟩⟩

theorem count_one (v : V) :
    Count (fun u : V => (Sum.inl (Sum.inl u) : (V ⊕ H) ⊕ P) = .inl (.inl v)) 1 :=
  ⟨[v], by simp, rfl, fun u => by simp⟩

/-- While the plates and the prizes stand still, the rods can go to any other places. -/
theorem rods_go (h : Numbered code N F gate plug) (refl : ∀ x, law x x) {s : V ⊕ H → Bool}
    {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    (good : Good gate plug (fun v => s (.inl v)) κ)
    (calm : ∀ p, s (.inl (plug p)) = false → s (.inl (gate p)) = false)
    {w w' : Fin F.length → Bool × Bool} (ok : Seated F s w) (ok' : Seated F s w')
    (play : (prizeBox code N F c).Play law a k (seat s w κ)) :
    (prizeBox code N F c).Play law a k (seat s w' κ) := by
  have fits : ∀ {u}, Seated F s u → (prizeBox code N F c).Fits (seat s u κ) := fun e =>
    (fits_seat h (fun p n e => Nat.le_succ_of_le (hκ p n e)) calm).mpr ⟨e, good⟩
  have walk : ∀ {w : Fin F.length → Bool × Bool} (r : Fin F.length) {v}, Seated F s w →
      (prizeBox code N F c).Play law a k (seat s w κ) → Walk (Allowed (F.get r) s) (w r) v →
      (prizeBox code N F c).Play law a k (seat s (put w r v) κ) ∧ Seated F s (put w r v) := by
    intro w r v ok play way
    have seat' : ∀ u, Allowed (F.get r) s u → Seated F s (put w r u) := by
      intro u hu t
      by_cases e : t = r
      · subst e
        rw [put_same]
        exact hu
      · rw [put_other _ _ e]
        exact ok t
    induction way with
    | stay hh =>
      have same : put w r (w r) = w := by
        funext t
        by_cases e : t = r
        · subst e
          exact put_same _ _ _
        · exact put_other _ _ e
      rw [same]
      exact ⟨play, ok⟩
    | @hop u v _ hop hv ih =>
      refine ⟨one_slide h hκ ih.1 (q := .inr r) ⟨?_, ?_⟩ (fits (seat' v hv)) (refl _)
        (count_none fun _ => by simp), seat' v hv⟩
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
  have part : ∀ n, n ≤ F.length → ∃ u, (∀ r : Fin F.length, u r = if r.val < n then w' r else w r) ∧
      Seated F s u ∧ (prizeBox code N F c).Play law a k (seat s u κ) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨w, fun r => by simp, ok, play⟩
    | succ n ih =>
      intro hn
      obtain ⟨u, hu, seated, play⟩ := ih (by omega)
      obtain ⟨more, seated'⟩ := walk ⟨n, hn⟩ seated play
        (allowed_joined (seated ⟨n, hn⟩) (ok' ⟨n, hn⟩))
      refine ⟨_, fun r => ?_, seated', more⟩
      by_cases e : r = ⟨n, hn⟩
      · subst e
        rw [put_same, if_pos (by simp only; omega)]
      · have ne : r.val ≠ n := fun h => e (Fin.ext h)
        rw [put_other _ _ e, hu]
        by_cases less : r.val < n
        · rw [if_pos less, if_pos (by omega)]
        · rw [if_neg less, if_neg (by omega)]
  obtain ⟨u, hu, -, play⟩ := part F.length (Nat.le_refl _)
  have : u = w' := by
    funext r
    rw [hu, if_pos r.isLt]
  exact this ▸ play

/-- The hidden plates can make room for one move of a visible plate. -/
theorem lift_move (h : Numbered code N F gate plug) {R : (V → Bool) → Prop}
    (same : SamePuzzle R (Written F))
    (calm : ∀ y, R y → ∀ p, y (plug p) = false → y (gate p) = false)
    (refl : ∀ x, law x x) {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    {y : V → Bool} {f : H → Bool} {w : Fin F.length → Bool × Bool} (seated : Seated F (join y f) w)
    (good : Good gate plug y κ) (play : (prizeBox code N F c).Play law a k (seat (join y f) w κ))
    {m : Nat} {z : V → Bool} {f' : H → Bool} (p : Play (Written F) y f m z f') :
    (m = 0 → z = y ∧ ∀ u, Seated F (join y f') u →
      (prizeBox code N F c).Play law a k (seat (join y f') u κ)) ∧
    (m = 1 → law y z → Good gate plug z κ → ∀ u, Seated F (join z f') u →
      (prizeBox code N F c).Play law a (k + 1) (seat (join z f') u κ)) := by
  have legal : ∀ {y f}, Written F y f → R y := fun e => (same.positions _).mpr ⟨_, e⟩
  have still : ∀ {y f} {w u : Fin F.length → Bool × Bool} {k}, Good gate plug y κ →
      Seated F (join y f) w → Seated F (join y f) u →
      (prizeBox code N F c).Play law a k (seat (join y f) w κ) →
      (prizeBox code N F c).Play law a k (seat (join y f) u κ) := fun good one two play =>
    rods_go h refl (s := join _ _) hκ good (calm _ (legal (seated_meets one))) one two play
  have fits : ∀ {y f u}, Seated F (join y f) u → Good gate plug y κ →
      (prizeBox code N F c).Fits (seat (join y f) u κ) := fun one good =>
    (fits_seat h (s := join _ _) (fun p n e => Nat.le_succ_of_le (hκ p n e))
      (calm _ (legal (seated_meets one)))).mpr ⟨one, good⟩
  have inner : ∀ {y g g'} {k}, Good gate plug y κ → Written F y g → OneMove g g' →
      Written F y g' → (∀ u, Seated F (join y g) u →
        (prizeBox code N F c).Play law a k (seat (join y g) u κ)) →
      ∀ u, Seated F (join y g') u →
        (prizeBox code N F c).Play law a k (seat (join y g') u κ) := by
    intro y g g' k good before move ok go u hu
    obtain ⟨e, change, rest⟩ := move
    have change' : join y g' (.inr e) ≠ join y g (.inr e) := change
    have rest' : ∀ j, j ≠ .inr e → join y g' j = join y g j := by
      intro j ne
      cases j with
      | inl v => rfl
      | inr i => exact rest i fun same => ne (congrArg Sum.inr same)
    obtain ⟨m, here, there⟩ := seated_shared h.small ⟨_, change', rest'⟩ before ok
    exact still good there hu (one_slide h hκ (go m here) (plate_slides m change' rest')
      (fits there good) (refl _) (count_none fun _ => by simp))
  induction p with
  | stay _ => exact ⟨fun _ => ⟨rfl, fun u hu => still good seated hu play⟩, fun e => by cases e⟩
  | @hidden m z g g' before move ok ih =>
    refine ⟨fun e => ?_, fun e lawful good' => ?_⟩
    · obtain ⟨rfl, go⟩ := ih.1 e
      exact ⟨rfl, inner good before.finish move ok go⟩
    · exact inner good' before.finish move ok (ih.2 e lawful good')
  | @visible m z g z' before move ok ih =>
    refine ⟨fun e => by omega, fun e lawful good' u hu => ?_⟩
    obtain ⟨rfl, go⟩ := ih.1 (by omega)
    obtain ⟨v, change, rest⟩ := move
    have change' : join z' g (.inl v) ≠ join z g (.inl v) := change
    have rest' : ∀ j, j ≠ .inl v → join z' g j = join z g j := by
      intro j ne
      cases j with
      | inl i => exact rest i fun same => ne (congrArg Sum.inl same)
      | inr e => rfl
    obtain ⟨m, here, there⟩ := seated_shared h.small ⟨_, change', rest'⟩ before.finish ok
    exact still good' there hu (one_slide h hκ (go m here) (plate_slides m change' rest')
      (fits there good') lawful (count_one v))

/-- A prize is pulled by one cube. -/
theorem pull (h : Numbered code N F gate plug) (refl : ∀ x, law x x) {s : V ⊕ H → Bool}
    {w : Fin F.length → Bool × Bool} (seated : Seated F s w)
    (calm : ∀ p, s (.inl (plug p)) = false → s (.inl (gate p)) = false)
    {κ : Fin c → Option Nat} (hκ : ∀ p n, κ p = some n → n ≤ 1)
    (good : Good gate plug (fun v => s (.inl v)) κ) {p : Fin c} {n : Nat} (at_ : κ p = some n)
    (isOpen : s (.inl (gate p)) = false) (out : s (.inl (plug p)) = true)
    (play : (prizeBox code N F c).Play law a k (seat s w κ)) :
    (prizeBox code N F c).Play law a k (seat s w (settle (set κ p (some (n + 1))))) := by
  have n1 := hκ p n at_
  have low : ∀ q m, set κ p (some (n + 1)) q = some m → m ≤ 2 := by
    intro q m hm
    by_cases e : q = p
    · rw [e, set_same] at hm
      cases hm
      omega
    · rw [set_other _ _ e] at hm
      exact Nat.le_succ_of_le (hκ q m hm)
  have good' : Good gate plug (fun v => s (.inl v)) (set κ p (some (n + 1))) := by
    intro q m hm
    by_cases e : q = p
    · subst e
      exact ⟨low q m hm, fun _ => out, fun _ => isOpen⟩
    · rw [set_other _ _ e] at hm
      exact good q m hm
  refine .step (m := 0) (fun q => q = .inr p) play ⟨(-1, 0, 0), .inl ⟨.inr (by decide), rfl, rfl⟩, ?_, ?_⟩
    ((fits_seat h low calm).mpr ⟨seated, good'⟩) (by rw [look_seat, look_seat]; exact refl _)
    ⟨[], .nil, rfl, fun v => by simp [prizeBox]⟩ (cleared_seat h s w low)
  · rintro _ rfl
    refine ⟨by simp [seat, at_, spot], ?_⟩
    simp only [seat, set_same, at_, spot, Option.map_some', shift, Option.some.injEq, Prod.mk.injEq]
    omega
  · intro q hq
    rcases q with q | q
    · rfl
    · show spot _ = spot _
      rw [set_other _ _ fun e => hq (congrArg _ e)]

theorem Hand.legal {R : (V → Bool) → Prop} {x y : V → Bool} {e g : Fin c → Bool}
    (p : Hand gate plug R law x e k y g) (start : R x) : R y := by
  induction p with
  | stay => exact start
  | turn _ _ r _ _ _ => exact r
  | take _ _ _ _ _ ih => exact ih

theorem Hand.plugged {R : (V → Bool) → Prop} {x y : V → Bool} {e g : Fin c → Bool}
    (p : Hand gate plug R law x e k y g) (start : ∀ p, x (plug p) = false → e p = true) :
    ∀ p, y (plug p) = false → g p = true := by
  induction p with
  | stay => exact start
  | turn _ _ _ _ r _ => exact r
  | take p _ _ _ _ ih =>
    intro q hq
    by_cases e : q = p
    · rw [e, set_same]
    · rw [set_other _ _ e]
      exact ih q hq

theorem good_home {y : V → Bool} {g : Fin c → Bool} (h : ∀ p, y (plug p) = false → g p = true) :
    Good gate plug y (home g) := by
  intro p n e
  have := home_low p n e
  unfold home at e
  split at e
  · cases e
  · rename_i no
    cases e
    refine ⟨by omega, fun _ => ?_, fun e => by cases e⟩
    cases c : y (plug p) with
    | true => rfl
    | false => exact absurd (h p c) no

/-- **From the rules to the box.** -/
theorem hand_play (h : Numbered code N F gate plug) {R : (V → Bool) → Prop}
    (same : SamePuzzle R (Written F))
    (calm : ∀ y, R y → ∀ p, y (plug p) = false → y (gate p) = false)
    (refl : ∀ x, law x x) {x : V → Bool} {f : H → Bool} {w : Fin F.length → Bool × Bool}
    (seated : Seated F (join x f) w) {e : Fin c → Bool}
    (start : ∀ p, x (plug p) = false → e p = true) {y : V → Bool} {g : Fin c → Bool}
    (p : Hand gate plug R law x e k y g) :
    ∀ f' u, Seated F (join y f') u →
      (prizeBox code N F c).Play law (seat (join x f) w (home e)) k (seat (join y f') u (home g)) := by
  have legal : ∀ {y f u}, Seated F (join y f) u → R y := fun e =>
    (same.positions _).mpr ⟨_, seated_meets e⟩
  have find : ∀ {y}, R y → ∃ f u, Seated F (join y f) u := fun e =>
    let ⟨f, hf⟩ := (same.positions _).mp e
    ⟨f, meets_seated h.small hf⟩
  induction p with
  | stay =>
    intro f' u hu
    refine ((lift_move h same calm refl home_low seated (good_home start) (.stay ?_)
      ((same.solutions 0 x f x f' (seated_meets seated) (seated_meets hu)).mpr
        (.stay (legal hu)))).1 rfl).2 u hu
    exact (fits_seat h (s := join x f) (fun p n e => Nat.le_succ_of_le (home_low p n e))
      (calm _ (legal seated))).mpr ⟨seated, good_home start⟩
  | @turn k y z g before move ok lawful plugs ih =>
    intro f' u hu
    have ry := before.legal (legal seated)
    obtain ⟨f₁, u₁, h₁⟩ := find ry
    exact (lift_move h same calm refl home_low h₁ (good_home (before.plugged start)) (ih f₁ u₁ h₁)
      ((same.solutions 1 y f₁ z f' (seated_meets h₁) (seated_meets hu)).mpr
        (.move (.stay ry) move ok))).2 rfl lawful (good_home plugs) u hu
  | @take k y g p before isOpen out here ih =>
    intro f' u hu
    have good := good_home (gate := gate) (before.plugged start)
    have cy := calm y (legal hu)
    have at_ : home g p = some 0 := by simp [home, here]
    have one := pull h refl (s := join y f') hu cy home_low good at_ isOpen out (ih f' u hu)
    have low : ∀ q m, set (home g) p (some (0 + 1)) q = some m → m ≤ 1 := by
      intro q m hm
      by_cases e : q = p
      · rw [e, set_same] at hm
        cases hm
        omega
      · rw [set_other _ _ e] at hm
        exact home_low q m hm
    rw [settle_low low] at one
    have good' : Good gate plug y (set (home g) p (some (0 + 1))) := by
      intro q m hm
      have := low q m hm
      refine ⟨by omega, fun _ => ?_, fun m1 => ?_⟩
      · by_cases e : q = p
        · exact e ▸ out
        · rw [set_other _ _ e] at hm
          exact (good q m hm).2.1 this
      · by_cases e : q = p
        · exact e ▸ isOpen
        · rw [set_other _ _ e] at hm
          exact (good q m hm).2.2 m1
    have two := pull h refl (s := join y f') hu cy low good' (set_same _ _ _) isOpen out one
    have last : settle (set (set (home g) p (some (0 + 1))) p (some (0 + 1 + 1))) =
        home (set g p true) := by
      funext q
      unfold settle
      by_cases e : q = p
      · subst e
        simp [set_same, home]
      · rw [set_other _ _ e, set_other _ _ e]
        have : home (set g p true) q = home g q := by
          unfold home
          rw [set_other _ _ e]
        rw [this]
        exact if_neg fun e => absurd (home_low q 2 e) (by omega)
    rw [last] at two
    exact two

end back

/-! ### The box can be made -/

/-- The walls are one connected block, every part is one connected block, and the drawing of every
part fits between the corners of the box. Everything beyond these corners is free. -/
structure Frame.Made (B : Frame V) : Prop where
  walls : Whole fun x y z => Inside B.lo B.hi x y z ∧ ¬ B.free x y z
  parts : ∀ p, Whole (B.shape p)
  drawn : ∀ p x y z, B.shape p x y z → Inside B.lo B.hi x y z
  outside : ∀ x y z, ¬ Inside B.lo B.hi x y z → B.free x y z

theorem way_mono {s t : Solid} (sub : ∀ x y z, s x y z → t x y z) {a b : Place} (w : Way s a b) :
    Way t a b := by
  induction w with
  | stay h => exact .stay (sub _ _ _ h)
  | step _ near inside ih => exact .step ih near (sub _ _ _ inside)

theorem armed_whole (D : Plan) (c : Nat) (i : Int) (i0 : 0 ≤ i) (iN : i < D.plates) :
    Whole (armed D c i) := by
  have old := plate_whole D i i0 iN
  have edge : ∀ x : Int, -1 - i ≤ x → x ≤ -1 → D.plate i x (3 * i + 1) 2 := fun x h1 h2 =>
    ⟨rfl, h1, by omega, by omega, by omega, .inl (by omega)⟩
  refine whole_of_root (-1, 3 * i + 1, 2) (.inl (edge (-1) (by omega) (by omega))) ?_
  rintro ⟨x, y, z⟩ h
  have home := edge (-1) (by omega) (by omega)
  rcases h with h | h
  · exact way_mono (fun _ _ _ => .inl) (old.2 _ _ h home)
  · have row : ∀ x : Int, -3 - D.plates ≤ x → x ≤ -2 - i → i < 2 * c →
        Way (armed D c i) (x, 3 * i + 1, 2) (-1, 3 * i + 1, 2) := fun x h1 h2 h3 =>
      way_x fun t ht => by
        by_cases e : t ≤ -2 - i
        · exact .inr ⟨h3, rfl, .inl ⟨rfl, by omega, e⟩⟩
        · exact .inl (edge t (by omega) (by omega))
    have h' := h
    obtain ⟨h3, hz, h⟩ := h
    simp only at hz h3
    subst hz
    rcases h with ⟨hy, h1, h2⟩ | ⟨-, hy, hx⟩ | ⟨-, hy, hx⟩
    · simp only at hy h1 h2
      subst hy
      exact row x h1 h2 h3
    · simp only at hy hx
      have next : Way (armed D c i) (x, y, 2) (x, 3 * i + 1, 2) :=
        .step (.stay (.inr h')) (.inr (.inl ⟨rfl, .inr (by simp only; omega), rfl⟩))
          (.inr ⟨h3, rfl, .inl ⟨rfl, by omega, by omega⟩⟩)
      exact next.trans (row x (by omega) (by omega) h3)
    · simp only at hy hx
      have next : Way (armed D c i) (x, y, 2) (x, 3 * i + 1, 2) :=
        .step (.stay (.inr h')) (.inr (.inl ⟨rfl, .inl (by simp only; omega), rfl⟩))
          (.inr ⟨h3, rfl, .inl ⟨rfl, by omega, by omega⟩⟩)
      exact next.trans (row x (by omega) (by omega) h3)

theorem prize_whole (N : Nat) (p : Int) : Whole (prize N p) := by
  refine whole_of_root (-2 - N, 6 * p + 3, 2) ⟨rfl, rfl, .inl rfl⟩ ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  simp only at hx hy hz
  subst hx
  subst hy
  rcases hz with rfl | rfl
  · exact .stay ⟨rfl, rfl, .inl rfl⟩
  · exact .step (.stay ⟨rfl, rfl, .inr rfl⟩) (.inr (.inr ⟨rfl, rfl, .inr rfl⟩)) ⟨rfl, rfl, .inl rfl⟩

/-- In every upright column the hollow with its channels and tunnels is one piece. -/
theorem open_between (D : Plan) (c : Nat) (room : 2 * c ≤ D.plates) {x y t z u : Int}
    (h : D.hollow x y t ∨ extra D.plates c x y t) (h' : D.hollow x y u ∨ extra D.plates c x y u)
    (tz : t ≤ z) (zu : z ≤ u) : D.hollow x y z ∨ extra D.plates c x y z := by
  have apart : ∀ {t u}, D.hollow x y t → extra D.plates c x y u → False := by
    intro t u a b
    unfold extra at b
    unfold Plan.hollow Plan.window at a
    rcases a with a | a | a | a | a <;> omega
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl (hollow_between D h h' tz zu)
  · exact (apart h h').elim
  · exact (apart h' h).elim
  · refine .inr ?_
    unfold extra at h h' ⊢
    omega

theorem frame_walls (D : Plan) (c : Nat) (room : 2 * c ≤ D.plates) :
    Whole fun x y z => Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z ∧ ¬ free D c x y z := by
  have corner : ∀ x y z : Int, Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z ↔
      -3 - D.plates ≤ x ∧ x ≤ 8 * D.rods + 1 ∧ -1 - D.rods ≤ y ∧
        y ≤ 3 * D.plates + D.rods + 1 ∧ -2 ≤ z ∧ z ≤ D.plates + 4 := fun _ _ _ => Iff.rfl
  have solid : ∀ {x y z : Int}, Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z →
      (¬ free D c x y z ↔ ¬ (D.hollow x y z ∨ extra D.plates c x y z)) := by
    intro x y z h
    unfold free
    have := (corner x y z).1 h
    constructor
    · exact fun a b => a (.inr b)
    · rintro a (b | b)
      · exact b this
      · exact a b
  have outer : ∀ {x y z : Int}, (x = -3 - D.plates ∧ y = -1) ∨ z = -2 ∨ z = D.plates + 4 →
      ¬ (D.hollow x y z ∨ extra D.plates c x y z) := by
    rintro x y z h (h' | h')
    · have := hollow_closed D h'
      omega
    · unfold extra at h'
      omega
  have good : ∀ {x y z : Int}, Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z →
      ¬ (D.hollow x y z ∨ extra D.plates c x y z) →
      Inside (-3 - D.plates, -1 - D.rods, -2)
      (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z ∧ ¬ free D c x y z :=
    fun a b => ⟨a, (solid a).2 b⟩
  refine whole_of_root (-3 - D.plates, -1, -2)
    (good ((corner (-3 - D.plates) (-1) (-2)).2 (by omega)) (outer (.inl ⟨rfl, rfl⟩))) ?_
  rintro ⟨x, y, z⟩ ⟨inside, wall⟩
  have b := (corner x y z).1 inside
  have wall := (solid inside).1 wall
  have sheet : ∀ z : Int, z = -2 ∨ z = D.plates + 4 →
      Way (fun x y z => Inside (-3 - D.plates, -1 - D.rods, -2)
        (8 * D.rods + 1, 3 * D.plates + D.rods + 1, D.plates + 4) x y z ∧ ¬ free D c x y z)
        (x, y, z) (-3 - D.plates, -1, -2) := by
    intro z hz
    refine ((way_x (a := x) (b := -3 - D.plates) fun t ht => ?_).trans
      (way_y (a := y) (b := -1) fun t ht => ?_)).trans
      (way_z (a := z) (b := -2) fun t ht => ?_)
    · exact good ((corner _ _ _).2 (by omega)) (outer (.inr hz))
    · exact good ((corner _ _ _).2 (by omega)) (outer (.inr hz))
    · exact good ((corner _ _ _).2 (by omega)) (outer (.inl ⟨rfl, rfl⟩))
  by_cases down : ∃ t, t ≤ z ∧ (D.hollow x y t ∨ extra D.plates c x y t)
  · obtain ⟨t, tz, ht⟩ := down
    refine Way.trans (way_z (a := z) (b := D.plates + 4) fun u hu => ?_) (sheet _ (.inr rfl))
    have zu : z ≤ u := by
      clear wall ht
      omega
    exact good ((corner _ _ _).2 (by omega)) fun h => wall (open_between D c room ht h tz zu)
  · refine Way.trans (way_z (a := z) (b := -2) fun u hu => ?_) (sheet _ (.inl rfl))
    exact good ((corner _ _ _).2 (by omega)) fun h => down ⟨u, by omega, h⟩

theorem prize_made {code : V ⊕ H → Nat} {N c : Nat} {F : List (Rule (V ⊕ H))}
    {gate plug : Fin c → V} (h : Numbered code N F gate plug) : (prizeBox code N F c).Made := by
  have sound := plan_sound h.lt h.small
  have room := h.room
  have eN : ((plan code N F).plates : Int) = N := rfl
  have eM : ((plan code N F).rods : Int) = F.length := rfl
  have corner : ∀ x y z : Int, Inside (prizeBox code N F c).lo (prizeBox code N F c).hi x y z ↔
      -3 - (N : Int) ≤ x ∧ x ≤ 8 * F.length + 1 ∧ -1 - (F.length : Int) ≤ y ∧
        y ≤ 3 * N + F.length + 1 ∧ -2 ≤ z ∧ z ≤ N + 4 := fun _ _ _ => Iff.rfl
  refine ⟨frame_walls (plan code N F) c room, ?_, ?_, fun x y z no => .inl fun yes => no yes⟩
  · rintro ((i | r) | p)
    · have := h.lt i
      exact armed_whole (plan code N F) c (code i) (by omega) (by omega)
    · have := r.isLt
      exact rod_whole (plan code N F) sound r.val (by omega) (by omega)
    · exact prize_whole N p.val
  · rintro ((i | r) | p) x y z k
    · have := h.lt i
      rcases k with k | k
      · obtain ⟨hy, h1, h2, h3, h4, -⟩ := k
        exact (corner _ _ _).2 (by omega)
      · simp only [arm] at k
        exact (corner _ _ _).2 (by omega)
    · have := r.isLt
      have := rod_box (plan code N F) r.val (by omega) (by omega) sound x y z k
      exact (corner _ _ _).2 (by omega)
    · have := p.isLt
      have k : prize N p.val x y z := k
      simp only [prize] at k
      exact (corner _ _ _).2 (by omega)

/-! ### Every set of rules has such a box -/

/-- A type whose members are numbered without gaps. -/
class Coded (V : Type) where
  count : Nat
  to : V → Fin count
  back : Fin count → V
  back_to : ∀ v, back (to v) = v
  to_back : ∀ i, to (back i) = i

instance (n : Nat) : Coded (Fin n) := ⟨n, id, id, fun _ => rfl, fun _ => rfl⟩

instance [A : Coded V] [B : Coded W] : Coded (V ⊕ W) where
  count := A.count + B.count
  to
    | .inl v => (A.to v).castAdd B.count
    | .inr w => (B.to w).natAdd A.count
  back i := if h : i.val < A.count then .inl (A.back ⟨i.val, h⟩)
    else .inr (B.back ⟨i.val - A.count, by have := i.isLt; omega⟩)
  back_to v := by
    cases v with
    | inl v => simp [A.back_to]
    | inr w =>
      have no : ¬ ((B.to w).natAdd A.count).val < A.count := by simp only [Fin.natAdd]; omega
      have e : (⟨((B.to w).natAdd A.count).val - A.count, by
          have := ((B.to w).natAdd A.count).isLt; omega⟩ : Fin B.count) = B.to w :=
        Fin.ext (by simp only [Fin.natAdd]; omega)
      simp only [no, dif_neg, not_false_eq_true]
      rw [e, B.back_to]
  to_back i := by
    by_cases h : i.val < A.count
    · simp only [h, dif_pos, A.to_back]
      rfl
    · simp only [h, dif_neg, not_false_eq_true, B.to_back]
      apply Fin.ext
      simp only [Fin.natAdd]
      omega

theorem compact_finish {L : (V → Bool) → (H → Bool) → Prop} {x y : V → Bool} {h g : H → Bool}
    {k : Nat} (p : CompactMachine.Play L x h k y g) : L y g := by
  cases p <;> assumption

/-- The list of rules of `CompactMachine.lean` for numbered pieces. -/
theorem every_rule [C : Coded V] (R : (V → Bool) → Prop) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule (V ⊕ K))),
      (∀ r, r ∈ F → r.length ≤ 3) ∧ SamePuzzle R (Written F) := by
  obtain ⟨K, list, G, small, same⟩ := CompactMachine.every_puzzle fun x : Fin C.count → Bool =>
    R fun v => x (C.to v)
  let name : Fin C.count ⊕ K → V ⊕ K := fun
    | .inl i => .inl (C.back i)
    | .inr k => .inr k
  let out : (V → Bool) → Fin C.count → Bool := fun x i => x (C.back i)
  have out_back : ∀ x : V → Bool, (fun v => out x (C.to v)) = x := fun x =>
    funext fun v => congrArg x (C.back_to v)
  have inj : ∀ x y, out x = out y → x = y := fun x y e => by
    rw [← out_back x, ← out_back y, e]
  have onto : ∀ f : Fin C.count → Bool, ∃ x, f = out x := fun f =>
    ⟨fun v => f (C.to v), funext fun i => (congrArg f (C.to_back i)).symm⟩
  have joined : ∀ (x : V → Bool) (h : K → Bool) i,
      CompactMachine.join (out x) h i = join x h (name i) := by
    intro x h i
    cases i <;> rfl
  have written : ∀ x h, CompactMachine.Written G (out x) h ↔
      Written (G.map fun r => r.map fun l => (name l.1, l.2)) x h := by
    intro x h
    constructor
    · intro w r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      obtain ⟨l, hl, e⟩ := w r' hr'
      exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, (joined x h l.1).symm.trans e⟩
    · intro w r hr
      obtain ⟨l, hl, e⟩ := w _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact ⟨l', hl', (joined x h l'.1).trans e⟩
  have one : ∀ x y, OneMove x y → CompactMachine.OneMove (out x) (out y) := by
    rintro x y ⟨v, change, rest⟩
    refine ⟨C.to v, by show y (C.back _) ≠ x (C.back _); rwa [C.back_to], fun j ne => ?_⟩
    exact rest _ fun e => ne (by rw [← e, C.to_back])
  have one' : ∀ x y, CompactMachine.OneMove (out x) (out y) → OneMove x y := by
    rintro x y ⟨i, change, rest⟩
    refine ⟨C.back i, change, fun v ne => ?_⟩
    have := rest (C.to v) fun e => ne (by rw [← e, C.back_to])
    show y v = x v
    have e : out y (C.to v) = out x (C.to v) := this
    simpa only [out, C.back_to] using e
  have legal : ∀ x, (fun x : Fin C.count → Bool => R fun v => x (C.to v)) (out x) ↔ R x := fun x => by
    show R (fun v => out x (C.to v)) ↔ R x
    rw [out_back]
  refine ⟨K, ⟨list.all, list.complete⟩, G.map fun r => r.map fun l => (name l.1, l.2), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    rw [List.length_map]
    exact small r' hr'
  · intro x
    refine ((legal x).symm.trans (same.positions (out x))).trans ?_
    exact ⟨fun ⟨h, w⟩ => ⟨h, (written x h).mp w⟩, fun ⟨h, w⟩ => ⟨h, (written x h).mpr w⟩⟩
  · intro k x h y g hx hy
    have play : Play (Written (G.map fun r => r.map fun l => (name l.1, l.2))) x h k y g ↔
        CompactMachine.Play (CompactMachine.Written G) (out x) h k (out y) g := by
      constructor
      · intro p
        induction p with
        | stay w => exact .stay ((written _ _).mpr w)
        | hidden before move ok ih =>
          exact .hidden (ih before.finish) move ((written _ _).mpr ok)
        | visible before move ok ih =>
          exact .visible (ih before.finish) (one _ _ move) ((written _ _).mpr ok)
      · intro p
        generalize ey : out y = y' at p
        induction p generalizing y with
        | stay w =>
          cases inj _ _ ey
          exact .stay ((written _ _).mp w)
        | hidden before move ok ih =>
          subst ey
          exact .hidden (ih y ((written _ _).mp (compact_finish before)) rfl) move ((written _ _).mp ok)
        | @visible k y₁ g z before move ok ih =>
          subst ey
          obtain ⟨y₁, rfl⟩ := onto y₁
          exact .visible (ih y₁ ((written _ _).mp (compact_finish before)) rfl) (one' _ _ move) ((written _ _).mp ok)
    have route : Route R x k y ↔ CompactMachine.Route
        (fun x : Fin C.count → Bool => R fun v => x (C.to v)) (out x) k (out y) := by
      clear play hy
      constructor
      · intro p
        induction p with
        | stay w => exact .stay ((legal _).mpr w)
        | move _ move ok ih => exact .move ih (one _ _ move) ((legal _).mpr ok)
      · intro p
        generalize ey : out y = y' at p
        induction p generalizing y with
        | stay w =>
          cases inj _ _ ey
          exact .stay ((legal _).mp w)
        | @move k y₁ z before move ok ih =>
          subst ey
          obtain ⟨y₁, rfl⟩ := onto y₁
          exact .move (ih y₁ rfl) (one' _ _ move) ((legal _).mp ok)
    rw [play, route]
    exact same.solutions k (out x) h (out y) g ((written x h).mpr hx) ((written y g).mpr hy)

/-- The guards and the plugs of `c` prizes and further pieces. -/
abbrev Pieces (c : Nat) (W : Type) := (Fin c ⊕ Fin c) ⊕ W

def gate {c : Nat} (p : Fin c) : Pieces c W := .inl (.inl p)
def plug {c : Nat} (p : Fin c) : Pieces c W := .inl (.inr p)

/-- The plates of the prizes come first. -/
noncomputable def order {c : Nat} [Listed W] [Listed H] : Pieces c W ⊕ H → Nat
  | .inl (.inl (.inl p)) => 2 * p.val
  | .inl (.inl (.inr p)) => 2 * p.val + 1
  | .inl (.inr w) => 2 * c + number w
  | .inr h => 2 * c + size W + number h

theorem order_numbered {c : Nat} [Listed W] [Listed H] {F : List (Rule (Pieces c W ⊕ H))}
    (small : ∀ r, r ∈ F → r.length ≤ 3) :
    Numbered order (2 * c + size W + size H) F (gate (c := c)) plug := by
  refine ⟨?_, ?_, small, fun _ => rfl, fun _ => rfl⟩
  · rintro (((p | p) | w) | h) (((q | q) | v) | g) e <;> simp only [order] at e
    · rw [show p = q from Fin.ext (by omega)]
    · omega
    · have := p.isLt; omega
    · have := p.isLt; omega
    · omega
    · rw [show p = q from Fin.ext (by omega)]
    · have := p.isLt; omega
    · have := p.isLt; omega
    · have := q.isLt; omega
    · have := q.isLt; omega
    · rw [number_inj w v (by omega)]
    · have := number_lt w; omega
    · have := q.isLt; omega
    · have := q.isLt; omega
    · have := number_lt v; omega
    · rw [number_inj h g (by omega)]
  · rintro (((p | p) | w) | h) <;> simp only [order]
    · have := p.isLt; omega
    · have := p.isLt; omega
    · have := number_lt w; omega
    · have := number_lt h; omega

/-- The box `B` with the prizes `prize` does what the rules `R` allow, and nothing else. It starts
in any allowed position in which all plugs are out. In this arrangement all parts are present. For
every fair house rule and every `k` the following two lists agree: what the box can show after `k`
slides of shown plates together with the prizes that are gone, and what can be reached with `k`
moves by the rules. Only prizes ever leave. -/
def Frame.Follows {c : Nat} (B : Frame (Pieces c W)) (prize : Fin c → B.Part)
    (R : (Pieces c W → Bool) → Prop) : Prop :=
  ∀ x, R x → (∀ p, x (plug p) = true) → ∃ a : B.State, B.Fits a ∧ (∀ q, a q ≠ none) ∧ B.look a = x ∧
    ∀ law, Fair law → ∀ k,
      (∀ y g, (∃ b, B.Play law a k b ∧ B.look b = y ∧ ∀ p, g p = true ↔ b (prize p) = none) ↔
        Hand gate plug R law x (fun _ => false) k y g) ∧
      ∀ b, B.Play law a k b → ∀ q, b q = none → ∃ p, q = prize p

/-- **One box for every set of rules, with prizes that leave.** The only demand is that a plug goes
in only next to an open guard. -/
theorem every_prize_box (c : Nat) [Listed W] [Coded W] (R : (Pieces c W → Bool) → Prop)
    (calm : ∀ x, R x → ∀ p, x (plug p) = false → x (gate p) = false) :
    ∃ (B : Frame (Pieces c W)) (_ : Listed B.Part) (prize : Fin c → B.Part),
      B.Made ∧ B.Follows prize R := by
  obtain ⟨K, list, F, small, same⟩ := every_rule R
  have num : Numbered order (2 * c + size W + size K) F (gate (c := c)) plug :=
    order_numbered small
  refine ⟨prizeBox order (2 * c + size W + size K) F c,
    inferInstanceAs (Listed (((Pieces c W ⊕ K) ⊕ Fin F.length) ⊕ Fin c)), .inr,
    prize_made num, fun x rx out => ?_⟩
  obtain ⟨f, hf⟩ := (same.positions x).mp rx
  obtain ⟨w, hw⟩ := meets_seated small hf
  have start : ∀ p, x (plug p) = false → (fun _ : Fin c => false) p = true := fun p e => by
    rw [out p] at e
    cases e
  have fits := (fits_seat num (s := join x f) (w := w) (κ := home fun _ => false)
    (fun p n e => Nat.le_succ_of_le (home_low p n e)) (calm x rx)).mpr ⟨hw, good_home start⟩
  refine ⟨seat (join x f) w (home fun _ => false), fits, ?_, look_seat _ _ _, fun law fair k =>
    ⟨fun y g => ⟨?_, fun hand => ?_⟩, fun b play q gone => ?_⟩⟩
  · rintro (q | p)
    · simp [seat]
    · simp [seat, home, spot]
  · rintro ⟨b, play, rfl, hg⟩
    obtain ⟨s, u, κ, rfl, -, -, -, hand⟩ := play_hand num same fair home_low play
    rw [gone_home] at hand
    have e : g = gone κ := by
      funext p
      have h := hg p
      have h' : seat s u κ (.inr p) = none ↔ gone κ p = true := by
        show spot (κ p) = none ↔ _
        cases e : κ p <;> simp [spot, gone, e]
      rw [h'] at h
      cases h1 : g p <;> cases h2 : gone κ p <;> simp_all
    rw [look_seat, e]
    exact hand
  · obtain ⟨f', hf'⟩ := (same.positions y).mp (hand.legal rx)
    obtain ⟨u, hu⟩ := meets_seated small hf'
    refine ⟨_, hand_play num same calm fair.refl hw start hand f' u hu, look_seat _ _ _, fun p => ?_⟩
    show g p = true ↔ spot (home g p) = none
    cases e : g p <;> simp [spot, home, e]
  · obtain ⟨s, u, κ, rfl, -⟩ := play_hand num same fair home_low play
    rcases q with q | p
    · simp [seat] at gone
    · exact ⟨p, rfl⟩

/-! ### Getting the prize out is as general as any goal -/

/-- No house rule. -/
def Any (_ _ : V → Bool) : Prop := True

theorem any_fair : Fair (Any (V := V)) := by
  refine ⟨fun _ => trivial, fun x y _ ne => ?_⟩
  have : ∃ v, y v ≠ x v := Classical.byContradiction fun no => ne (funext fun v =>
    Classical.byContradiction fun e => no ⟨v, fun e' => e e'.symm⟩)
  obtain ⟨v, hv⟩ := this
  exact ⟨v, hv, trivial, trivial⟩

/-- The rules of the box with one prize. The guard opens only at a goal. -/
def Guarded (R G : (W → Bool) → Prop) (x : Pieces 1 W → Bool) : Prop :=
  R (fun w => x (.inr w)) ∧ x (plug 0) = true ∧ (x (gate 0) = false → G fun w => x (.inr w))

/-- The position `x` with the guard and the plug of the prize. -/
def withGuard (x : W → Bool) (b : Bool) : Pieces 1 W → Bool
  | .inl (.inl _) => b
  | .inl (.inr _) => true
  | .inr w => x w

/-- **Free the prize.** Take any puzzle `R` whose pieces have two positions each and any set `G` of
goals. There is a box of solid blocks with one plate for every piece and with one prize, and it has
an arrangement for every legal position `x`, with all parts present. From there the prize can be out
after at most `k + 1` slides of shown plates exactly when the puzzle can reach a goal from `x` with
at most `k` moves. -/
theorem free_the_prize (n : Nat) (R G : (Fin n → Bool) → Prop) :
    ∃ (B : Frame (Pieces 1 (Fin n))) (_ : Listed B.Part) (prize : B.Part), B.Made ∧
      ∀ x, R x → ∃ a : B.State, B.Fits a ∧ (∀ q, a q ≠ none) ∧ B.look a = withGuard x true ∧
        (∀ k, (∃ j b, j ≤ k + 1 ∧ B.Play Any a j b ∧ b prize = none) ↔
          ∃ j y, j ≤ k ∧ G y ∧ Route R x j y) ∧
        (∀ b, B.Play Any a 0 b → b prize ≠ none) ∧
        ∀ j b q, B.Play Any a j b → b q = none → q = prize := by
  obtain ⟨B, list, prize, made, follows⟩ := every_prize_box 1 (Guarded R G) (by
    rintro x ⟨-, out, -⟩ p e
    rw [show p = 0 from Fin.ext (by omega), out] at e
    cases e)
  refine ⟨B, list, prize 0, made, fun x rx => ?_⟩
  obtain ⟨a, fits, all, look, plays⟩ := follows (withGuard x true)
    ⟨rx, rfl, fun e => by cases e⟩ fun _ => rfl
  -- what the rules say
  have sound : ∀ {k y g}, Hand gate plug (Guarded R G) Any (withGuard x true) (fun _ => false) k y g →
      (y (gate 0) = true ∧ g 0 = false ∧ Route R x k fun w => y (.inr w)) ∨
        ∃ j z, j + 1 ≤ k ∧ G z ∧ Route R x j z := by
    intro k y g hand
    induction hand with
    | stay => exact .inl ⟨rfl, rfl, .stay rx⟩
    | @turn k y z g before move ok _ _ ih =>
      rcases ih with ⟨shut, here, route⟩ | ⟨j, u, less, goal, route⟩
      · obtain ⟨v, change, rest⟩ := move
        by_cases e : v = gate 0
        · subst e
          have same : (fun w => z (.inr w)) = fun w => y (.inr w) :=
            funext fun w => rest _ (by simp [gate])
          have isOpen : z (gate 0) = false := by
            cases c : z (gate 0) with
            | false => rfl
            | true => exact absurd (c.trans shut.symm) change
          exact .inr ⟨k, _, Nat.le_refl _, same ▸ ok.2.2 isOpen, route⟩
        · have shut' : z (gate 0) = true := (rest _ fun c => e c.symm).trans shut
          rcases v with (v | v) | w
          · exact absurd (by rw [show v = 0 from Fin.ext (by omega)]; rfl) e
          · have : Sum.inl (Sum.inr v) = (plug 0 : Pieces 1 (Fin n)) := by
              rw [show v = 0 from Fin.ext (by omega)]; rfl
            rw [this] at change
            have was := before.legal (R := Guarded R G) ⟨rx, rfl, fun e => by cases e⟩
            exact absurd (ok.2.1.trans was.2.1.symm) change
          · exact .inl ⟨shut', here, .move route ⟨w, change, fun j ne => rest _ (by simpa using ne)⟩ ok.1⟩
      · exact .inr ⟨j, u, by omega, goal, route⟩
    | take p _ isOpen _ _ ih =>
      rcases ih with ⟨shut, -, -⟩ | h
      · rw [show p = 0 from Fin.ext (by omega), shut] at isOpen
        cases isOpen
      · exact .inr h
  have complete : ∀ {j y}, Route R x j y →
      Hand gate plug (Guarded R G) Any (withGuard x true) (fun _ => false) j (withGuard y true)
        fun _ => false := by
    intro j y route
    induction route with
    | stay _ => exact .stay
    | @move j y z _ move ok ih =>
      obtain ⟨w, change, rest⟩ := move
      refine .turn ih ⟨.inr w, change, ?_⟩ ⟨ok, rfl, fun e => by cases e⟩ trivial
        fun _ e => by cases e
      rintro ((v | v) | u) ne
      · rfl
      · rfl
      · exact rest u fun e => ne (by rw [e])
  have route_legal : ∀ {j y}, Route R x j y → R y := fun r => by cases r <;> assumption
  have prize_one : ∀ q, prize q = prize 0 := fun q => by rw [show q = 0 from Fin.ext (by omega)]
  refine ⟨a, fits, all, look, fun k => ⟨?_, ?_⟩, fun b play out => ?_, fun j b q play out => ?_⟩
  · rintro ⟨j, b, less, play, out⟩
    have hand := ((plays Any any_fair j).1 (B.look b) fun p => decide (b (prize p) = none)).mp
      ⟨b, play, rfl, fun p => decide_eq_true_iff _⟩
    rcases sound hand with ⟨-, here, -⟩ | ⟨i, z, le, goal, route⟩
    · exact absurd out (of_decide_eq_false here)
    · exact ⟨i, z, by omega, goal, route⟩
  · rintro ⟨j, y, less, goal, route⟩
    have isOpen : Hand gate plug (Guarded R G) Any (withGuard x true) (fun _ => false) (j + 1)
        (withGuard y false) fun _ => false := by
      refine .turn (complete route) ⟨gate 0, by simp [withGuard, gate], ?_⟩
        ⟨route_legal route, rfl, fun _ => goal⟩ trivial fun _ e => by cases e
      rintro ((v | v) | u) ne
      · exact absurd (by rw [show v = 0 from Fin.ext (by omega)]; rfl) ne
      · rfl
      · rfl
    obtain ⟨b, play, -, hg⟩ := ((plays Any any_fair (j + 1)).1 _ _).mpr
      (.take 0 isOpen rfl rfl rfl)
    exact ⟨j + 1, b, by omega, play, (hg 0).mp (set_same _ _ _)⟩
  · have hand := ((plays Any any_fair 0).1 (B.look b) fun p => decide (b (prize p) = none)).mp
      ⟨b, play, rfl, fun p => decide_eq_true_iff _⟩
    rcases sound hand with ⟨-, here, -⟩ | ⟨i, z, le, -, -⟩
    · exact of_decide_eq_false here out
    · omega
  · obtain ⟨p, e⟩ := (plays Any any_fair j).2 b play q out
    rw [e, prize_one p]

end FreeThePrize
