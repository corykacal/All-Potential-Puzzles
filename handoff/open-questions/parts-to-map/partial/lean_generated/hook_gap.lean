-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxPuzzleCheck

/-!
hook_gap.

The same with a gap of 0.4 mm between neighbouring cells. The peg still cannot leave the ring.

The start can reach 1 room and nothing else, by continuous sliding of all parts at once. A room is a set of
arrangements given by differences of shifts.
The goal can be reached.
-/

namespace HookGap

open BoxPuzzle GridMotion GridMotion.Line

/-- part 0 is Tray; part 1 is Ring; part 2 is Peg. Sizes are in um. -/
def parts : List Part := [
  ⟨true, [
    ⟨-9800, -9800, 10200, 59800, 49800, 19800⟩,
    ⟨-9800, -9800, -9800, 59800, 49800, -200⟩,
    ⟨-9800, 40200, -9800, 59800, 49800, 19800⟩,
    ⟨-9800, -9800, -9800, 59800, -200, 19800⟩,
    ⟨50200, -9800, -9800, 59800, 49800, 19800⟩,
    ⟨-9800, -9800, -9800, -200, 49800, 19800⟩]⟩,
  ⟨false, [
    ⟨200, 200, 200, 29800, 9800, 9800⟩,
    ⟨200, 200, 200, 9800, 29800, 9800⟩,
    ⟨20200, 200, 200, 29800, 19800, 9800⟩,
    ⟨200, 20200, 200, 19800, 29800, 9800⟩]⟩,
  ⟨false, [
    ⟨10200, 10200, 200, 19800, 19800, 9800⟩]⟩]

/-- The shift of every part at the start. -/
def start : Stop := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩]

/-- The rooms, each given by its walls. A wall `⟨i, j, x, g⟩` says that the shift of part `i` plus `g` is
at most the shift of part `j` along the axis. -/
def rooms : List (List Link) := [
  [⟨1, 0, .X, -20400⟩, ⟨1, 0, .Y, -10400⟩, ⟨0, 1, .X, -400⟩, ⟨0, 1, .Y, -400⟩, ⟨0, 1, .Z, -400⟩, ⟨1, 0, .Z, -400⟩, ⟨1, 2, .X, -400⟩, ⟨1, 2, .Y, -400⟩, ⟨2, 1, .X, -400⟩, ⟨2, 1, .Y, -400⟩, ⟨0, 2, .Z, -400⟩, ⟨2, 0, .Z, -400⟩]]

def c0 : Cert := ⟨[⟨2, 0, .X, -20800⟩, ⟨0, 2, .X, -800⟩, ⟨2, 0, .Y, -10800⟩, ⟨0, 2, .Y, -800⟩, ⟨2, 0, .Z, -400⟩, ⟨0, 2, .Z, -400⟩, ⟨2, 1, .X, -400⟩, ⟨1, 2, .X, -400⟩, ⟨0, 1, .Y, -400⟩, ⟨0, 1, .Z, -400⟩, ⟨1, 0, .Z, -400⟩, ⟨2, 1, .Y, -400⟩, ⟨1, 0, .Y, -10400⟩, ⟨1, 0, .X, -20400⟩, ⟨0, 1, .X, -400⟩],
  [[8, 0], [2, 6], [9, 1], [3, 7], [11], [10], [8], [6], [3], [4], [5], [9], [1], [0], [2]],
  (.turn ⟨1, 0, .X, -20400⟩ (.turn ⟨1, 0, .Y, -10400⟩ (.turn ⟨0, 1, .X, -400⟩ (.turn ⟨0, 1, .Y, -400⟩ (.turn ⟨0, 1, .Z, -400⟩ (.turn ⟨1, 0, .Z, -400⟩ (.turn ⟨1, 2, .X, -400⟩ (.turn ⟨1, 2, .Y, -400⟩ (.turn ⟨2, 1, .X, -400⟩ (.turn ⟨2, 1, .Y, -400⟩ (.turn ⟨0, 2, .Z, -400⟩ (.turn ⟨2, 0, .Z, -400⟩ (.enter 0 [.kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 0 2 0 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [14, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [16, 0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 1 2 0 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [13, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [17, 0]) .done))))))))
    (.split 1 3 2 0 (.kid (.cut 1 .X [0, 17]) (.kid (.cut 1 .X [18, 0]) (.kid (.cut 0 .Y [19, 0, 13]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [20, 0, 15]) (.kid (.cut 0 .Z [16, 0, 21]) .done))))))))
    (.split 1 2 2 0 (.kid (.cut 1 .X [0, 16]) (.kid (.wall 0 [0]) (.kid (.cut 1 .Y [0, 21]) (.kid (.cut 0 .Y [13, 0, 22]) (.kid (.cut 0 .Z [19, 0, 14]) (.kid (.cut 0 .Z [15, 0, 20]) .done))))))))
    (.split 1 0 2 0 (.kid (.cut 1 .X [0, 15]) (.kid (.cut 1 .X [16, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [12, 0, 21]) (.kid (.cut 0 .Z [18, 0, 13]) (.kid (.cut 0 .Z [14, 0, 19]) .done))))))))
    (.split 1 1 2 0 (.kid (.wall 0 [0]) (.kid (.cut 1 .X [15, 0]) (.kid (.cut 0 .Y [16, 0, 10]) (.kid (.cut 0 .Y [11, 0, 20]) (.kid (.cut 0 .Z [17, 0, 12]) (.kid (.cut 0 .Z [13, 0, 18]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [21, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 1 1 0 (.kid (.cut 0 .X [0, 19]) (.kid (.cut 0 .X [20, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [14, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [15, 0]) .done))))))))
    (.split 0 3 1 0 (.kid (.cut 0 .X [0, 18]) (.kid (.cut 0 .X [19, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [13, 0]) (.kid (.cut 0 .Z [0, 15]) (.kid (.cut 0 .Z [14, 0]) .done))))))))
    (.split 0 5 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 14]) (.kid (.cut 0 .Z [13, 0]) .done))))))))
    (.split 0 2 1 1 (.kid (.cut 0 .X [0, 16]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 13]) (.kid (.cut 0 .Z [12, 0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 15]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [10, 0]) (.kid (.cut 0 .Z [0, 12]) (.kid (.cut 0 .Z [11, 0]) .done))))))))⟩

theorem shut : closedAll parts [] rooms rooms [c0] = true := by
  by_kernel

theorem legal : legalAll parts [] rooms [
  ([[⟨some (-400, [2]), some (-20400, [0]), some (-400, [3]), some (-10400, [1]), some (-400, [4]), some (-400, [5])⟩, ⟨some (-800, [2, 6]), some (-20800, [8, 0]), some (-800, [3, 7]), some (-10800, [9, 1]), some (-400, [10]), some (-400, [11])⟩], [⟨some (-400, [6]), some (-400, [8]), some (-400, [7]), some (-400, [9]), none, none⟩], []], [])] = true := by
  by_kernel

theorem join : joined parts start [[⟨1, 0, .X, -20400⟩, ⟨1, 0, .Y, -10400⟩, ⟨0, 1, .X, -400⟩, ⟨0, 1, .Y, -400⟩, ⟨0, 1, .Z, -400⟩, ⟨1, 0, .Z, -400⟩, ⟨1, 2, .X, -400⟩, ⟨1, 2, .Y, -400⟩, ⟨2, 1, .X, -400⟩, ⟨2, 1, .Y, -400⟩, ⟨0, 2, .Z, -400⟩, ⟨2, 0, .Z, -400⟩]] (rooms.drop 1) [
  ] = true := by
  by_kernel

/-- **The map.** A motion leads from the start to the arrangement `b` exactly when `b` lies in one of the
rooms and part 0 is where it was. -/
theorem map (b : Place Real) : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ↔
    (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b :=
  exact_map (closedAll_sound shut) (legalAll_sound legal) (by by_kernel) join b

/-- The goal: part `i` shifted by `g` is not ahead of part `j`, for every `⟨i, j, x, g⟩`. -/
def goal : List Link := [⟨0, 1, .X, 17500⟩, ⟨1, 0, .X, -22500⟩, ⟨0, 1, .Y, 7500⟩, ⟨1, 0, .Y, -12500⟩, ⟨0, 1, .Z, -2500⟩, ⟨1, 0, .Z, -2500⟩, ⟨0, 2, .X, 17500⟩, ⟨2, 0, .X, -22500⟩, ⟨0, 2, .Y, 7500⟩, ⟨2, 0, .Y, -12500⟩, ⟨0, 2, .Z, -2500⟩, ⟨2, 0, .Z, -2500⟩]

/-- **The goal can be reached.** -/
theorem solvable : ∃ b, Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ∧ In goal b :=
  reaches (s := [⟨0, 0, 0⟩, ⟨17500, 7500, 0⟩, ⟨17500, 7500, 0⟩])
    map (k := 0) rfl (by by_kernel)

#print axioms map
#print axioms solvable

end HookGap
