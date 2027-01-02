-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxPuzzleCheck

/-!
false_twin_b.

Four equal pieces fill 4 by 4 by 2. No piece and no group can move at all.

The start can reach 1 room and nothing else, by continuous sliding of all parts at once. A room is a set of
arrangements given by differences of shifts.
P1 can never come out.
-/

namespace FalseTwinB

open BoxPuzzle GridMotion GridMotion.Line

/-- part 0 is P0; part 1 is P1; part 2 is P2; part 3 is P3. Sizes are in um. -/
def parts : List Part := [
  ⟨true, [
    ⟨0, 0, 0, 10000, 30000, 10000⟩,
    ⟨10000, 30000, 10000, 30000, 40000, 20000⟩,
    ⟨10000, 20000, 0, 20000, 30000, 20000⟩,
    ⟨0, 0, 0, 10000, 10000, 20000⟩]⟩,
  ⟨false, [
    ⟨10000, 0, 0, 40000, 10000, 10000⟩,
    ⟨10000, 10000, 0, 20000, 20000, 20000⟩,
    ⟨0, 10000, 10000, 10000, 30000, 20000⟩,
    ⟨30000, 0, 0, 40000, 10000, 20000⟩]⟩,
  ⟨false, [
    ⟨30000, 10000, 0, 40000, 40000, 10000⟩,
    ⟨20000, 10000, 0, 30000, 20000, 20000⟩,
    ⟨10000, 0, 10000, 30000, 10000, 20000⟩,
    ⟨30000, 30000, 0, 40000, 40000, 20000⟩]⟩,
  ⟨false, [
    ⟨0, 30000, 0, 30000, 40000, 10000⟩,
    ⟨30000, 10000, 10000, 40000, 30000, 20000⟩,
    ⟨20000, 20000, 0, 30000, 30000, 20000⟩,
    ⟨0, 30000, 0, 10000, 40000, 20000⟩]⟩]

/-- The shift of every part at the start. -/
def start : Stop := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩]

/-- The rooms, each given by its walls. A wall `⟨i, j, x, g⟩` says that the shift of part `i` plus `g` is
at most the shift of part `j` along the axis. -/
def rooms : List (List Link) := [
  [⟨0, 2, .X, 0⟩, ⟨1, 3, .Y, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨3, 2, .Y, 0⟩, ⟨1, 0, .X, 0⟩, ⟨2, 3, .X, 0⟩, ⟨2, 1, .X, 0⟩, ⟨3, 0, .X, 0⟩, ⟨2, 1, .Y, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 2, .Z, 0⟩, ⟨2, 3, .Z, 0⟩, ⟨3, 0, .Z, 0⟩]]

def c0 : Cert := ⟨[⟨3, 0, .X, 0⟩, ⟨0, 3, .X, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨3, 0, .Z, 0⟩, ⟨0, 2, .X, 0⟩, ⟨2, 0, .X, 0⟩, ⟨0, 2, .Y, 0⟩, ⟨2, 0, .Y, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 0, .X, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩],
  [[7], [0, 5], [3, 8, 9], [2, 1], [13], [0], [5, 7], [2, 1, 3], [8, 9], [10, 11, 12], [12, 13], [0, 6], [4], [2], [9], [10, 11], [11, 12, 13], [10]],
  (.turn ⟨0, 2, .X, 0⟩ (.turn ⟨1, 3, .Y, 0⟩ (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨3, 2, .Y, 0⟩ (.turn ⟨1, 0, .X, 0⟩ (.turn ⟨2, 3, .X, 0⟩ (.turn ⟨2, 1, .X, 0⟩ (.turn ⟨3, 0, .X, 0⟩ (.turn ⟨2, 1, .Y, 0⟩ (.turn ⟨1, 0, .Y, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨1, 2, .Z, 0⟩ (.turn ⟨2, 3, .Z, 0⟩ (.turn ⟨3, 0, .Z, 0⟩ (.enter 0 [.kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 1 3 0 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.wall 0 [0]) .done))))))))
    (.split 2 0 3 1 (.kid (.cut 0 .X [19, 0, 14]) (.kid (.cut 0 .X [15, 0, 20]) (.kid (.cut 0 .Y [21, 0, 16]) (.kid (.cut 0 .Y [17, 0, 22]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [23, 0, 24]) .done))))))))
    (.split 1 0 2 2 (.kid (.cut 0 .X [24, 0, 19]) (.kid (.cut 0 .X [18, 0, 25]) (.kid (.cut 0 .Y [26, 0, 21]) (.kid (.cut 0 .Y [20, 0, 27]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [28, 0, 29]) .done))))))))
    (.split 0 0 1 2 (.kid (.cut 0 .X [0, 24]) (.kid (.cut 0 .X [23, 0]) (.kid (.cut 0 .Y [0, 26]) (.kid (.cut 0 .Y [25, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [29, 0]) .done))))))))
    (.split 0 2 1 1 (.kid (.cut 0 .X [0, 23]) (.kid (.cut 0 .X [22, 0]) (.kid (.cut 0 .Y [0, 25]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.cut 0 .Z [28, 0]) .done))))))))
    (.split 1 1 2 2 (.kid (.cut 0 .X [21, 0, 16]) (.kid (.cut 0 .X [15, 0, 22]) (.kid (.cut 0 .Y [23, 0, 18]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [27, 0, 20]) (.kid (.cut 0 .Z [25, 0, 26]) .done))))))))
    (.split 0 1 3 3 (.kid (.cut 0 .X [0, 9]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 11]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 13]) (.kid (.cut 0 .Z [18, 0]) .done))))))))
    (.split 1 3 2 2 (.kid (.cut 0 .X [19, 0, 14]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [21, 0, 16]) (.kid (.cut 0 .Y [15, 0, 22]) (.kid (.cut 0 .Z [25, 0, 18]) (.kid (.cut 0 .Z [23, 0, 24]) .done))))))))
    (.split 2 1 3 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [8, 0, 13]) (.kid (.cut 0 .Y [14, 0, 9]) (.kid (.cut 0 .Y [10, 0, 15]) (.kid (.cut 0 .Z [22, 0, 11]) (.kid (.cut 0 .Z [16, 0, 17]) .done))))))))
    (.split 0 2 1 2 (.kid (.cut 0 .X [0, 18]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 2 3 3 1 (.kid (.cut 0 .X [10, 0, 5]) (.kid (.cut 0 .X [6, 0, 11]) (.kid (.cut 0 .Y [12, 0, 7]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [20, 0, 9]) (.kid (.cut 0 .Z [14, 0, 15]) .done))))))))
    (.split 0 3 1 2 (.kid (.cut 0 .X [0, 16]) (.kid (.cut 0 .X [15, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [17, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))))
    (.split 1 2 3 3 (.kid (.cut 0 .X [14, 0, 3]) (.kid (.cut 0 .X [4, 0, 15]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [6, 0, 17]) (.kid (.cut 0 .Z [20, 0, 7]) (.kid (.cut 0 .Z [12, 0, 19]) .done))))))))
    (.split 0 1 2 3 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 10]) (.kid (.cut 0 .Y [9, 0]) (.kid (.cut 0 .Z [0, 12]) (.kid (.cut 0 .Z [17, 0]) .done))))))))⟩

theorem shut : closedAll parts [] rooms rooms [c0] = true := by
  by_kernel

theorem legal : legalAll parts [] rooms [
  ([[⟨some (0, [0, 6]), some (0, [4]), some (0, [2]), some (0, [9]), some (0, [10]), none⟩, ⟨some (0, [0]), none, none, some (0, [8, 9]), none, none⟩, ⟨some (0, [0, 5]), some (0, [7]), some (0, [2, 1]), some (0, [3, 8, 9]), none, some (0, [13])⟩], [⟨some (0, [4, 0]), some (0, [6]), some (0, [1, 3]), some (0, [8]), some (0, [11]), none⟩, ⟨some (0, [4, 0, 5]), none, some (0, [1]), none, none, none⟩], [⟨some (0, [5]), some (0, [7, 0]), some (0, [8, 1]), some (0, [3]), some (0, [12]), none⟩], []], [])] = true := by
  by_kernel

theorem join : joined parts start [[⟨0, 2, .X, 0⟩, ⟨1, 3, .Y, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨3, 2, .Y, 0⟩, ⟨1, 0, .X, 0⟩, ⟨2, 3, .X, 0⟩, ⟨2, 1, .X, 0⟩, ⟨3, 0, .X, 0⟩, ⟨2, 1, .Y, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 2, .Z, 0⟩, ⟨2, 3, .Z, 0⟩, ⟨3, 0, .Z, 0⟩]] (rooms.drop 1) [
  ] = true := by
  by_kernel

/-- **The map.** A motion leads from the start to the arrangement `b` exactly when `b` lies in one of the
rooms and part 0 is where it was. -/
theorem map (b : Place Real) : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ↔
    (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b :=
  exact_map (closedAll_sound shut) (legalAll_sound legal) (by by_kernel) join b

theorem hold_1 : heldAll 1 [0] 0 rooms [(0, [[4], [0, 6], [9], [2], [11, 12, 13], [10]])] = true := by
  by_kernel

/-- **P1 never comes out.** P1 never gets more than 0 um away from P0, along every axis. -/
theorem locked_1 (b : Place Real) (h : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b) :
    Held 1 0 0 b :=
  locked_by (closedAll_sound shut) hold_1 rfl (by by_kernel) h

#print axioms map
#print axioms locked_1

end FalseTwinB
