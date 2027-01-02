-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import GridMotion
import UniversalBox

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

/-! ## Places as numbers along three axes -/

/-- The three directions of space. -/
inductive Axis where
  | x
  | y
  | z

/-- The cells of a piece in the form that GridMotion.lean uses. -/
def solid {P : Type} (piece : P → Cells) (p : P) (c : Axis → Int) : Prop :=
  piece p (c .x) (c .y) (c .z)

/-- The places of the pieces as numbers, one for each axis. -/
def grid {P : Type} (a : P → Place) (p : P) : Axis → Int
  | .x => (a p).x
  | .y => (a p).y
  | .z => (a p).z

/-- The way back from numbers to places. -/
def back {P : Type} (g : P → Axis → Int) (p : P) : Place := ⟨g p .x, g p .y, g p .z⟩

theorem grid_back {P : Type} (g : P → Axis → Int) : grid (back g) = g := by
  funext p i
  cases i <;> rfl

theorem back_grid {P : Type} (a : P → Place) : back (grid a) = a := rfl

/-- Both files mean the same by a legal arrangement. -/
theorem legal_grid {P : Type} {piece : P → Cells} {a : P → Place} :
    GridMotion.Legal (solids (solid piece)) (grid a) ↔ UniversalBox.Clear piece a := by
  rw [GridMotion.legal_whole]
  constructor
  · intro h p q ne x y z hp hq
    refine h p q
      (fun | .x => x - (a p).x | .y => y - (a p).y | .z => z - (a p).z)
      (fun | .x => x - (a q).x | .y => y - (a q).y | .z => z - (a q).z) ne hp hq fun c => ?_
    cases c <;> simp only [grid] <;> omega
  · intro h p q c d ne hp hq same
    have sx := same .x
    have sy := same .y
    have sz := same .z
    simp only [grid] at sx sy sz
    refine h p q ne (c .x + (a p).x) (c .y + (a p).y) (c .z + (a p).z) ?_ ?_
    · rwa [Int.add_sub_cancel, Int.add_sub_cancel, Int.add_sub_cancel]
    · rw [show c .x + (a p).x - (a q).x = d .x by omega,
        show c .y + (a p).y - (a q).y = d .y by omega,
        show c .z + (a p).z - (a q).z = d .z by omega]
      exact hq

/-! ## The closed box -/

variable {n N : Nat} {room : Cells} {shape : Part n → Cells} {a b c : Part n → Place}

/-- The pieces that the player can push. The three layers of the walls are held. -/
def Loose : Piece n → Prop
  | .part _ => True
  | _ => False

theorem seat (l : Legal room shape a) {p : Part n} {x y z : Int}
    (h : shape p (x - (a p).x) (y - (a p).y) (z - (a p).z)) : room x y z := by
  have := l.1 p _ _ _ h
  rwa [Int.sub_add_cancel, Int.sub_add_cancel, Int.sub_add_cancel] at this

/-- A held piece is a part of the walls. -/
theorem held_walls {p : Piece n} (held : ¬ Loose p) {x y z : Int}
    (h : kit N room shape p (x - (closed a p).x) (y - (closed a p).y) (z - (closed a p).z)) :
    Walls N room x y z := by
  cases p with
  | part p => exact (held trivial).elim
  | base | ring | lid =>
    have := h.1
    simpa only [closed, Int.sub_zero] using this

/-- In a closed box with a legal position inside, no two pieces share a cell. -/
theorem clear_closed (l : Legal room shape a) :
    UniversalBox.Clear (kit N room shape) (closed a) := by
  intro p q ne x y z hp hq
  by_cases lp : Loose p
  · by_cases lq : Loose q
    · cases p with
      | part p => cases q with
        | part q => exact l.2 p q (fun e => ne (congrArg Piece.part e)) x y z hp hq
        | _ => exact lq
      | _ => exact lp
    · cases p with
      | part p => exact (held_walls lq hq).2 (seat l hp)
      | _ => exact lp
  · by_cases lq : Loose q
    · cases q with
      | part q => exact (held_walls lp hp).2 (seat l hq)
      | _ => exact lq
    · cases p <;> cases q <;> first
        | exact ne rfl
        | exact lp trivial
        | exact lq trivial
        | (have := hp.2
           have := hq.2
           simp only [closed] at *
           omega)

/-- If the parts are inside the block and touch no layer, then they are inside the room. -/
theorem legal_of_clear (h : UniversalBox.Clear (kit N room shape) (closed a))
    (near : ∀ p x y z, shape p x y z → (x + (a p).x).natAbs ≤ N ∧ (y + (a p).y).natAbs ≤ N ∧
      (z + (a p).z).natAbs ≤ N) : Legal room shape a := by
  refine ⟨fun p x y z hp => Classical.byContradiction fun out => ?_,
    fun p q ne => h (.part p) (.part q) fun e => ne (Piece.part.inj e)⟩
  have b := near p x y z hp
  have here : kit N room shape (.part p) (x + (a p).x - (closed a (.part p)).x)
      (y + (a p).y - (closed a (.part p)).y) (z + (a p).z - (closed a (.part p)).z) := by
    simpa only [closed, kit, Int.add_sub_cancel] using hp
  have wall : ∀ q : Piece n, (kit N room shape q (x + (a p).x) (y + (a p).y) (z + (a p).z)) →
      (∀ r, q ≠ .part r) → False := by
    intro q hq no
    refine h (.part p) q (fun e => no p e.symm) _ _ _ here ?_
    cases q with
    | part r => exact (no r rfl).elim
    | _ => simpa only [closed, Int.sub_zero] using hq
  by_cases low : z + (a p).z ≤ -1
  · exact wall .base ⟨⟨b, out⟩, by omega, low⟩ fun _ => nofun
  · by_cases mid : z + (a p).z ≤ 2
    · exact wall .ring ⟨⟨b, out⟩, by omega, mid⟩ fun _ => nofun
    · exact wall .lid ⟨⟨b, out⟩, by omega, by omega⟩ fun _ => nofun


