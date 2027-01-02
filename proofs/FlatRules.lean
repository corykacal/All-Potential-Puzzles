import PlatesOnRods

/-!
WORK IN PROGRESS. Unfinished.

Every finite puzzle whose moves can be undone is a flat tray: loose tiles in one layer that only
slide, with one visible tile for each two-place piece. The written proof and a program that moves
the actual tiles are in `research/universal/flat_puzzles.md` and `lab/flat_puzzles.py`.

Done here: the tiles, their rooms, the free floor and the conditions `Good` that describe the
contacts.

Missing here: that an arrangement in which every tile is in its room fits exactly when it is
`Good`, that no slide leaves the rooms, and that the plays are the solutions of the rules with the
same number of moves. Next step: `Good` and `Box.Fits` say the same about such an arrangement.
-/

namespace FlatRules
open PlatesOnRods

/-! ### The tiles

The first coordinate of a cell counts upward in the plane, the second counts to the right, and the
third is the height above the table, which is always 0. Rules stand side by side as columns of
width 3. Pieces lie above each other as rows of height 7. -/

/-- The loose tiles: one frame for each piece, one crossing and one push bar for each piece and
each rule. -/
inductive Tile (N M : Nat)
  | frame (k : Fin N)
  | cross (k : Fin N) (r : Fin M)
  | bar (k : Fin N) (r : Fin M)
  deriving DecidableEq

variable {N M : Nat}

/-- The frame of piece `k` runs around all lower frames: two arms in row `7 * k + 2`, two legs
and a bar below. -/
def frame (M k : Nat) : Solid := fun y x z => z = 0 ∧
  ((y = 7 * k + 2 ∧ (-3 * k - 3 ≤ x ∧ x ≤ -1 ∨ 3 * M + 1 ≤ x ∧ x ≤ 3 * M + 3 * k + 3)) ∨
   (-2 * k - 2 ≤ y ∧ y ≤ 7 * k + 2 ∧ (x = -3 * k - 3 ∨ x = 3 * M + 3 * k + 3)) ∨
   (y = -2 * k - 2 ∧ -3 * k - 3 ≤ x ∧ x ≤ 3 * M + 3 * k + 3))

/-- The crossing of row `k` and column `r` is a square of side 3. Its lower left corner is cut off
if the rule names the piece in place 1, its lower right corner if it names it in place 0. -/
def cross (c : Rule (Fin N)) (k : Fin N) (r : Nat) : Solid := fun y x z => z = 0 ∧
  7 * k.val ≤ y ∧ y ≤ 7 * k.val + 2 ∧ 3 * r ≤ x ∧ x ≤ 3 * r + 2 ∧
  (y = 7 * k.val → x = 3 * r → (k, true) ∉ c) ∧
  (y = 7 * k.val → x = 3 * r + 2 → (k, false) ∉ c)

/-- The push bar above the crossing of row `k` and column `r`, with a bump on its right side. -/
def bar (k r : Nat) : Solid := fun y x z => z = 0 ∧
  ((x = 3 * r + 2 ∧ 7 * k + 3 ≤ y ∧ y ≤ 7 * k + 6) ∨ (x = 3 * r + 3 ∧ y = 7 * k + 4))

/-- The cells of a tile at its drawn place. -/
def shape (F : Fin M → Rule (Fin N)) : Tile N M → Solid
  | .frame k => frame M k.val
  | .cross k r => cross (F r) k r.val
  | .bar k r => bar k.val r.val

/-- The places of a tile in its own room: a frame goes one step to the right, a crossing two steps
to the right and one step up, a push bar one step up. -/
def InRoom : Tile N M → Place → Prop
  | .frame _, d => d.1 = 0 ∧ 0 ≤ d.2.1 ∧ d.2.1 ≤ 1 ∧ d.2.2 = 0
  | .cross _ _, d => 0 ≤ d.1 ∧ d.1 ≤ 1 ∧ 0 ≤ d.2.1 ∧ d.2.1 ≤ 2 ∧ d.2.2 = 0
  | .bar _ _, d => 0 ≤ d.1 ∧ d.1 ≤ 1 ∧ d.2.1 = 0 ∧ d.2.2 = 0

/-- The free floor is what the tiles cover in their rooms. Everything from row `7 * N` up is wall,
and a fixed pin stands at the bottom of each column. -/
def floor (F : Fin M → Rule (Fin N)) : Solid := fun y x z =>
  y < 7 * N ∧ (∀ r : Fin M, ¬ (y = 0 ∧ x = 3 * r.val + 2)) ∧
  ∃ t d, InRoom t d ∧ Covers (shape F t) d y x z

/-- The flat tray for the rules `F`. Only the frames are marked as visible pieces. -/
def tray (F : Fin M → Rule (Fin N)) : Box (Fin N) where
  Part := Tile N M
  hollow := floor F
  shape := shape F
  shown := .frame

/-- Every tile is in its own room. -/
def Home (a : Tile N M → Place) : Prop := ∀ t, InRoom t (a t)

/-- The same floor, described by rows. -/
theorem floor_cases {F : Fin M → Rule (Fin N)} {y x z : Int} (h : floor F y x z) :
    z = 0 ∧ ∃ k : Nat, k < N ∧
      ((7 * k ≤ y ∧ y ≤ 7 * k + 3 ∧ 0 ≤ x ∧ x ≤ 3 * M + 1) ∨
       (∃ r : Nat, r < M ∧ ((7 * k + 4 ≤ y ∧ y ≤ 7 * k + 5 ∧ 3 * r + 2 ≤ x ∧ x ≤ 3 * r + 3) ∨
         (y = 7 * k + 6 ∧ x = 3 * r + 2) ∨ (y = 7 * k + 7 ∧ x = 3 * r + 2 ∧ k + 1 < N))) ∨
       (y = 7 * k + 2 ∧ (-3 * k - 3 ≤ x ∧ x ≤ 0 ∨ 3 * M + 1 ≤ x ∧ x ≤ 3 * M + 3 * k + 4)) ∨
       (-2 * k - 2 ≤ y ∧ y ≤ 7 * k + 2 ∧ (-3 * k - 3 ≤ x ∧ x ≤ -3 * k - 2 ∨
         3 * M + 3 * k + 3 ≤ x ∧ x ≤ 3 * M + 3 * k + 4)) ∨
       (y = -2 * k - 2 ∧ -3 * k - 3 ≤ x ∧ x ≤ 3 * M + 3 * k + 4)) := by
  obtain ⟨top, -, t, d, room, cover⟩ := h
  cases t with
  | frame k =>
    have hk := k.isLt
    simp only [InRoom] at room
    simp only [Covers, shape, frame] at cover
    refine ⟨by omega, k.val, hk, ?_⟩
    obtain ⟨-, c | c | c⟩ := cover
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr (.inl (by omega))))
    · exact .inr (.inr (.inr (.inr (by omega))))
  | cross k r =>
    have hk := k.isLt
    have hr := r.isLt
    simp only [InRoom] at room
    simp only [Covers, shape, cross] at cover
    obtain ⟨c0, c1, c2, c3, c4, -, -⟩ := cover
    exact ⟨by omega, k.val, hk, .inl (by omega)⟩
  | bar k r =>
    have hk := k.isLt
    have hr := r.isLt
    simp only [InRoom] at room
    simp only [Covers, shape, bar] at cover
    refine ⟨by omega, k.val, hk, ?_⟩
    by_cases low : y ≤ 7 * k.val + 3
    · exact .inl (by omega)
    · exact .inr (.inl ⟨r.val, hr, by omega⟩)

/-! ### What the contacts say -/

/-- A notch of the crossing stands over the push bar below it. This happens only when the piece
is in a place that the rule names. -/
def Swallow (F : Fin M → Rule (Fin N)) (k : Fin N) (r : Fin M) (p : Int) : Prop :=
  (p = 2 ∧ (k, true) ∈ F r) ∨ (p = 0 ∧ (k, false) ∈ F r)

/-- The conditions for an arrangement in which every tile is in its room. -/
structure Good (F : Fin M → Rule (Fin N)) (a : Tile N M → Place) : Prop where
  home : Home a
  left : ∀ k r, r.val = 0 → (a (.frame k)).2.1 ≤ (a (.cross k r)).2.1
  step : ∀ k r s, r.val + 1 = s.val → (a (.cross k r)).2.1 ≤ (a (.cross k s)).2.1
  right : ∀ k r, r.val + 1 = M → (a (.cross k r)).2.1 ≤ (a (.frame k)).2.1 + 1
  pin : ∀ k r, k.val = 0 → (a (.cross k r)).1 = 1 ∨ Swallow F k r (a (.cross k r)).2.1
  lift : ∀ j k r, j.val + 1 = k.val → (a (.bar j r)).1 = 1 →
    (a (.cross k r)).1 = 1 ∨ Swallow F k r (a (.cross k r)).2.1
  push : ∀ k r, (a (.cross k r)).1 ≤ (a (.bar k r)).1
  top : ∀ k r, k.val + 1 = N → (a (.bar k r)).1 = 0

end FlatRules
