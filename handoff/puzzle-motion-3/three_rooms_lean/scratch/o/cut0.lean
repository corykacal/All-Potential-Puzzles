-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Base
set_option profiler true
set_option profiler.threshold 500
namespace ThreeRooms
open StepGraphs

/-! ## Three rooms by hand

A token stands on a point of a five by five board. At home, which is the hub, it may not enter the
rooms A = (1, 1), B = (3, 1) and C = (1, 3). Three pages AB, AC and BC can be turned while the token
stands on their outline. On a turned page the token may go to every point of the page, rooms
included. Poses and steps are those of a plate and a slider, with another contact rule. -/

/-- The group with two elements. -/
instance parity : Grp Bool where
  mul := xor
  one := false
  inv := id
  mul_assoc' := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul' := by intro a; cases a <;> rfl
  mul_one' := by intro a; cases a <;> rfl
  inv_mul' := by intro a; cases a <;> rfl
  mul_inv' := by intro a; cases a <;> rfl

def isRoom (x y : Nat) : Bool := (Nat.beq x 1 && (Nat.beq y 1 || Nat.beq y 3)) || (Nat.beq x 3 && Nat.beq y 1)

/-- The points of the pages AB, AC and BC, which have the numbers 0, 1 and 2. -/
def onPage : Nat → Nat → Nat → Bool
  | 0, _, y => Nat.ble y 2
  | 1, x, _ => Nat.ble x 2
  | 2, x, y => Nat.ble 2 x || Nat.ble 2 y
  | _, _, _ => false

/-- The points of their outlines. -/
def onOutline : Nat → Nat → Nat → Bool
  | 0, x, y => Nat.ble y 2 && (Nat.beq x 0 || Nat.beq x 4 || Nat.beq y 0 || Nat.beq y 2)
  | 1, x, y => Nat.ble x 2 && (Nat.beq x 0 || Nat.beq x 2 || Nat.beq y 0 || Nat.beq y 4)
  | 2, x, y => (Nat.ble 2 x || Nat.ble 2 y) && (Nat.beq x 0 || Nat.beq x 4 || Nat.beq y 0 || Nat.beq y 4 ||
      (Nat.beq x 2 && Nat.ble y 2) || (Nat.beq y 2 && Nat.ble x 2))
  | _, _, _ => false

/-- The contact rule of the small board. -/
def legal3 (p : Pose) : Bool := Nat.ble p.x 4 && Nat.ble p.y 4 && match p.h with
  | .hub => !isRoom p.x p.y
  | .half j => onOutline j p.x p.y
  | .full j => onPage j p.x p.y

/-- The three-room puzzle. The base is the point (2, 2) at home. -/
def threeRooms : Machine where
  Pose := Pose
  Step := Step
  Legal p := legal3 p = true
  base := ⟨2, 2, .hub⟩
  undo := step_symm
  start := rfl


end ThreeRooms
