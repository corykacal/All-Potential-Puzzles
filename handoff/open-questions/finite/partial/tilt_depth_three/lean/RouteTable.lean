-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Init
/-! Draft -/
namespace RouteTable

inductive Ax | x | y | z deriving DecidableEq, Repr
abbrev Pt := Ax → Int

/-- Change one coordinate. -/
def put (p : Pt) (w : Ax) (v : Int) : Pt := fun u => if u = w then v else p u
@[simp] theorem put_same (p w v) : put p w v w = v := by simp [put]
@[simp] theorem put_ne (p : Pt) {w u} (v) (h : u ≠ w) : put p w v u = p u := by simp [put, h]

/-- One full slide on axis `w`, by unit steps `d`, through the open cells `O`. -/
inductive Slide (O : Pt → Prop) (w : Ax) (d : Int) : Pt → Pt → Prop
  | stop {p} : ¬ O (put p w (p w + d)) → Slide O w d p p
  | go {p q} : O (put p w (p w + d)) → Slide O w d (put p w (p w + d)) q → Slide O w d p q

/-- A step from `src` to `dst` with two bends and the three axes of its runs. -/
structure Route (V : Type) where
  src : V
  dst : V
  a : Ax
  b : Ax
  c : Ax
  A : Pt
  B : Pt

end RouteTable
