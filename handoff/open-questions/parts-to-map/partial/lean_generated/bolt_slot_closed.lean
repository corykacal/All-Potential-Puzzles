-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxPuzzleCheck

/-!
bolt_slot_closed.

The same slot with both ends closed. The bolt has three places and never leaves.

The start can reach 1 room and nothing else, by continuous sliding of all parts at once. A room is a set of
arrangements given by differences of shifts.
Bolt can never come out.
-/

namespace BoltSlotClosed

open BoxPuzzle GridMotion GridMotion.Line

/-- part 0 is Block; part 1 is Bolt. Sizes are in um. -/
def parts : List Part := [
  ⟨true, [
    ⟨0, -20000, 0, 50000, 30000, 10000⟩,
    ⟨0, 10000, 20000, 50000, 30000, 40000⟩,
    ⟨0, -20000, 20000, 50000, 0, 40000⟩,
    ⟨40000, -20000, 0, 50000, 30000, 40000⟩,
    ⟨0, -20000, 0, 10000, 30000, 40000⟩,
    ⟨0, 20000, 0, 50000, 30000, 40000⟩,
    ⟨0, -20000, 0, 50000, -10000, 40000⟩]⟩,
  ⟨false, [
    ⟨10000, 0, 10000, 20000, 10000, 60000⟩,
    ⟨10000, -10000, 10000, 20000, 20000, 20000⟩]⟩]

/-- The shift of every part at the start. -/
def start : Stop := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩]

/-- The rooms, each given by its walls. A wall `⟨i, j, x, g⟩` says that the shift of part `i` plus `g` is
at most the shift of part `j` along the axis. -/
def rooms : List (List Link) := [
  [⟨0, 1, .Y, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨1, 0, .X, -20000⟩, ⟨0, 1, .X, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .Z, 0⟩]]

def c0 : Cert := ⟨[⟨1, 0, .X, -20000⟩, ⟨0, 1, .X, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩],
  [[2], [3], [1], [0], [5], [4]],
  (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨1, 0, .Y, 0⟩ (.turn ⟨1, 0, .X, -20000⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨1, 0, .Z, 0⟩ (.enter 0 [.kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 1 1 1 (.kid (.cut 0 .X [0, 7]) (.kid (.cut 0 .X [8, 0]) (.kid (.cut 0 .Y [0, 9]) (.kid (.cut 0 .Y [10, 0]) (.kid (.cut 0 .Z [0, 11]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 6]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 8]) (.kid (.cut 0 .Y [9, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [11, 0]) .done))))))))
    (.split 0 4 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [6, 0]) (.kid (.cut 0 .Y [0, 7]) (.kid (.cut 0 .Y [8, 0]) (.kid (.cut 0 .Z [0, 9]) (.kid (.cut 0 .Z [10, 0]) .done))))))))
    (.split 0 3 1 0 (.kid (.cut 0 .X [0, 4]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 6]) (.kid (.cut 0 .Y [7, 0]) (.kid (.cut 0 .Z [0, 8]) (.kid (.cut 0 .Z [9, 0]) .done))))))))
    (.split 0 1 1 0 (.kid (.cut 0 .X [0, 3]) (.kid (.cut 0 .X [4, 0]) (.kid (.cut 0 .Y [0, 5]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 7]) (.kid (.cut 0 .Z [8, 0]) .done))))))))
    (.split 0 2 1 0 (.kid (.cut 0 .X [0, 2]) (.kid (.cut 0 .X [3, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [5, 0]) (.kid (.cut 0 .Z [0, 6]) (.kid (.cut 0 .Z [7, 0]) .done))))))))⟩

theorem shut : closedAll parts [] rooms rooms [c0] = true := by
  by_kernel

theorem legal : legalAll parts [] rooms [
  ([[⟨some (0, [3]), some (-20000, [2]), some (0, [0]), some (0, [1]), some (0, [4]), some (0, [5])⟩], []], [])] = true := by
  by_kernel

theorem join : joined parts start [[⟨0, 1, .Y, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨1, 0, .X, -20000⟩, ⟨0, 1, .X, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .Z, 0⟩]] (rooms.drop 1) [
  ] = true := by
  by_kernel

/-- **The map.** A motion leads from the start to the arrangement `b` exactly when `b` lies in one of the
rooms and part 0 is where it was. -/
theorem map (b : Place Real) : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ↔
    (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b :=
  exact_map (closedAll_sound shut) (legalAll_sound legal) (by by_kernel) join b

theorem hold_1 : heldAll 1 [0] 20000 rooms [(0, [[2], [3], [1], [0], [5], [4]])] = true := by
  by_kernel

/-- **Bolt never comes out.** Bolt never gets more than 20000 um away from Block, along every axis. -/
theorem locked_1 (b : Place Real) (h : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b) :
    Held 1 0 20000 b :=
  locked_by (closedAll_sound shut) hold_1 rfl (by by_kernel) h

#print axioms map
#print axioms locked_1

end BoltSlotClosed
