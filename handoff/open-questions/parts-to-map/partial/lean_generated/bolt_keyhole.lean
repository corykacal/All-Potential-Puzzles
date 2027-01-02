-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxPuzzleCheck

/-!
bolt_keyhole.

A keyhole. The head fits through the wide end of the slot only.

The start can reach 10 rooms and nothing else, by continuous sliding of all parts at once. A room is a set of
arrangements given by differences of shifts.
The file also says which rooms touch, 22 pairs.
Bolt can come out.
-/

namespace BoltKeyhole

open BoxPuzzle GridMotion GridMotion.Line

/-- part 0 is Block; part 1 is Bolt. Sizes are in um. -/
def parts : List Part := [
  ⟨true, [
    ⟨0, -20000, 0, 50000, 30000, 10000⟩,
    ⟨40000, -20000, 0, 50000, 30000, 40000⟩,
    ⟨0, -20000, 0, 10000, 30000, 40000⟩,
    ⟨0, 20000, 0, 50000, 30000, 40000⟩,
    ⟨0, -20000, 0, 50000, -10000, 40000⟩,
    ⟨0, 10000, 20000, 30000, 30000, 40000⟩,
    ⟨0, -20000, 20000, 30000, 0, 40000⟩]⟩,
  ⟨false, [
    ⟨10000, 0, 10000, 20000, 10000, 60000⟩,
    ⟨10000, -10000, 10000, 20000, 20000, 20000⟩]⟩]

/-- The shift of every part at the start. -/
def start : Stop := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩]

/-- The rooms, each given by its walls. A wall `⟨i, j, x, g⟩` says that the shift of part `i` plus `g` is
at most the shift of part `j` along the axis. -/
def rooms : List (List Link) := [
  [⟨0, 1, .Y, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨1, 0, .X, -20000⟩, ⟨0, 1, .X, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .Z, 0⟩],
  [⟨0, 1, .X, 20000⟩, ⟨0, 1, .Y, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .X, -20000⟩, ⟨1, 0, .Y, 0⟩],
  [⟨0, 1, .Z, 30000⟩],
  [⟨0, 1, .X, 40000⟩],
  [⟨1, 0, .X, 20000⟩],
  [⟨0, 1, .Y, 40000⟩],
  [⟨1, 0, .Y, 40000⟩],
  [⟨0, 1, .Y, 30000⟩, ⟨1, 0, .Z, 20000⟩],
  [⟨1, 0, .Y, 30000⟩, ⟨1, 0, .Z, 20000⟩],
  [⟨1, 0, .Z, 60000⟩]]

def c0 : Cert := ⟨[⟨0, 1, .X, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨1, 0, .X, -20000⟩, ⟨0, 1, .Z, 0⟩],
  [[3], [1], [0], [5], [2], [4]],
  (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨1, 0, .Y, 0⟩ (.turn ⟨1, 0, .X, -20000⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨1, 0, .Z, 0⟩ (.enter 0 [.kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 5 1 1 (.kid (.enter 1 [.kept [0], .kept [6], .kept [2], .kept [4], .kept [5]]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 8]) (.kid (.cut 0 .Y [9, 0]) (.kid (.cut 0 .Z [0, 10]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [6, 0]) (.kid (.cut 0 .Y [0, 7]) (.kid (.cut 0 .Y [8, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [11, 0]) .done))))))))
    (.split 0 2 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [5, 0]) (.kid (.cut 0 .Y [0, 6]) (.kid (.cut 0 .Y [7, 0]) (.kid (.cut 0 .Z [0, 8]) (.kid (.cut 0 .Z [10, 0]) .done))))))))
    (.split 0 1 1 0 (.kid (.cut 0 .X [0, 8]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 5]) (.kid (.cut 0 .Y [6, 0]) (.kid (.cut 0 .Z [0, 7]) (.kid (.cut 0 .Z [9, 0]) .done))))))))
    (.split 0 3 1 1 (.kid (.cut 0 .X [0, 7]) (.kid (.cut 0 .X [3, 0]) (.kid (.cut 0 .Y [0, 4]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 6]) (.kid (.cut 0 .Z [8, 0]) .done))))))))
    (.split 0 4 1 1 (.kid (.cut 0 .X [0, 6]) (.kid (.cut 0 .X [2, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [4, 0]) (.kid (.cut 0 .Z [0, 5]) (.kid (.cut 0 .Z [7, 0]) .done))))))))⟩

def c1 : Cert := ⟨[⟨1, 0, .X, -20000⟩, ⟨0, 1, .X, 20000⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨0, 1, .Y, 0⟩],
  [[3], [0], [4], [2], [1]],
  (.turn ⟨0, 1, .X, 20000⟩ (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨1, 0, .X, -20000⟩ (.turn ⟨1, 0, .Y, 0⟩ (.enter 1 [.kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 3 1 1 (.kid (.cut 0 .X [0, 6]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 8]) (.kid (.wall 0 [0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [9, 0]) .done))))))))
    (.split 0 1 1 0 (.kid (.cut 0 .X [0, 5]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 7]) (.kid (.cut 0 .Y [9, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [8, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 4]) (.kid (.cut 0 .X [5, 0]) (.kid (.cut 0 .Y [0, 6]) (.kid (.cut 0 .Y [8, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [7, 0]) .done))))))))
    (.split 0 4 1 1 (.kid (.cut 0 .X [0, 3]) (.kid (.cut 0 .X [4, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [7, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [6, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 2]) (.kid (.cut 0 .X [3, 0]) (.kid (.cut 0 .Y [0, 4]) (.kid (.cut 0 .Y [6, 0]) (.kid (.split 0 2 1 0 (.kid (.split 0 3 1 1 (.kid (.cut 0 .X [0, 4]) (.kid (.cut 0 .X [5, 0]) (.kid (.cut 0 .Y [0, 6]) (.kid (.split 0 4 1 1 (.kid (.cut 0 .X [0, 5]) (.kid (.cut 0 .X [6, 0]) (.kid (.split 0 5 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 8]) (.kid (.cut 0 .Y [10, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.enter 0 [.kept [1], .kept [2], .kept [5], .kept [3], .kept [4], .kept [0]]) .done))))))) (.kid (.cut 0 .Y [9, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [8, 0]) .done))))))) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [7, 0]) .done))))))) (.kid (.cut 0 .X [4, 0]) (.kid (.cut 0 .Y [0, 5]) (.kid (.cut 0 .Y [7, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [6, 0]) .done))))))) (.kid (.cut 0 .Z [5, 0]) .done))))))))⟩

def c2 : Cert := ⟨[⟨0, 1, .Z, 30000⟩],
  [[0]],
  (.turn ⟨0, 1, .Z, 30000⟩ (.enter 2 [.kept [0]])
    (.split 0 1 1 0 (.kid (.enter 3 [.kept [0]]) (.kid (.split 0 3 1 0 (.kid (.cut 0 .X [0, 1]) (.kid (.enter 4 [.kept [0]]) (.kid (.split 0 3 1 1 (.kid (.cut 0 .X [0, 2]) (.kid (.enter 4 [.kept [0]]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [1, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [4, 0]) .done))))))) (.kid (.split 0 3 1 1 (.kid (.cut 0 .X [0, 2]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 1]) (.kid (.split 0 0 1 0 (.kid (.cut 0 .X [0, 3]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 1]) (.kid (.split 0 4 1 1 (.kid (.cut 0 .X [0, 4]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 1]) (.kid (.enter 6 [.kept [0]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [6, 0]) .done))))))) (.kid (.split 0 2 1 0 (.kid (.split 0 4 1 0 (.kid (.cut 0 .X [0, 5]) (.kid (.cut 0 .X [1, 0]) (.kid (.split 0 4 1 1 (.kid (.cut 0 .X [0, 6]) (.kid (.cut 0 .X [2, 0]) (.kid (.split 0 5 1 1 (.kid (.enter 1 [.kept [0], .kept [1], .kept [4], .kept [7], .kept [5]]) (.kid (.cut 0 .X [3, 0]) (.kid (.cut 0 .Y [0, 5]) (.kid (.cut 0 .Y [1, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [9, 0]) .done))))))) (.kid (.cut 0 .Y [1, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [8, 0]) .done))))))) (.kid (.split 0 4 1 1 (.kid (.cut 0 .X [0, 6]) (.kid (.cut 0 .X [2, 0]) (.kid (.cut 0 .Y [0, 1]) (.kid (.enter 6 [.kept [0]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [8, 0]) .done))))))) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [7, 0]) .done))))))) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 2]) (.kid (.split 0 4 1 1 (.kid (.cut 0 .X [0, 5]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 1]) (.kid (.enter 6 [.kept [0]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [7, 0]) .done))))))) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [6, 0]) .done))))))) (.kid (.cut 0 .Z [5, 0]) .done))))))) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [4, 0]) .done))))))) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [3, 0]) .done))))))) (.kid (.split 0 1 1 1 (.kid (.enter 3 [.kept [0]]) (.kid (.split 0 3 1 1 (.kid (.cut 0 .X [0, 1]) (.kid (.enter 4 [.kept [0]]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [2, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [4, 0]) .done))))))) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [1, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [3, 0]) .done))))))) (.kid (.split 0 1 1 1 (.kid (.enter 3 [.kept [0]]) (.kid (.split 0 4 1 1 (.kid (.cut 0 .X [0, 1]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 2]) (.kid (.enter 6 [.kept [0]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [4, 0]) .done))))))) (.kid (.cut 0 .Y [0, 1]) (.kid (.enter 6 [.kept [0]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [3, 0]) .done))))))) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [2, 0]) .done))))))))⟩

def c3 : Cert := ⟨[⟨0, 1, .X, 40000⟩],
  [[0]],
  (.turn ⟨0, 1, .X, 40000⟩ (.enter 3 [.kept [0]])
    (.split 0 0 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [2, 0]) (.kid (.split 0 0 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [3, 0]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [1, 0]) (.kid (.split 0 1 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [4, 0]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [2, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [1, 0]) .done))))))) (.kid (.enter 7 [.kept [1], .kept [0]]) .done))))))) (.kid (.split 0 0 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [3, 0]) (.kid (.cut 0 .Y [0, 1]) (.kid (.enter 6 [.kept [0]]) (.kid (.split 0 1 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [4, 0]) (.kid (.cut 0 .Y [0, 2]) (.kid (.enter 6 [.kept [0]]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [1, 0]) .done))))))) (.kid (.enter 8 [.kept [1], .kept [0]]) .done))))))) (.kid (.split 0 1 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [3, 0]) (.kid (.split 0 1 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [4, 0]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [1, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [2, 0]) .done))))))) (.kid (.split 0 1 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [4, 0]) (.kid (.cut 0 .Y [0, 1]) (.kid (.enter 6 [.kept [0]]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [2, 0]) .done))))))) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [1, 0]) .done))))))) (.kid (.enter 9 [.kept [0]]) .done))))))))⟩

def c4 : Cert := ⟨[⟨1, 0, .X, 20000⟩],
  [[0]],
  (.turn ⟨1, 0, .X, 20000⟩ (.enter 4 [.kept [0]])
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 2]) (.kid (.wall 0 [0]) (.kid (.split 0 0 1 1 (.kid (.cut 0 .X [0, 3]) (.kid (.wall 0 [0]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [1, 0]) (.kid (.split 0 2 1 1 (.kid (.cut 0 .X [0, 4]) (.kid (.wall 0 [0]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [2, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [1, 0]) .done))))))) (.kid (.enter 7 [.kept [1], .kept [0]]) .done))))))) (.kid (.split 0 0 1 1 (.kid (.cut 0 .X [0, 3]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 1]) (.kid (.enter 6 [.kept [0]]) (.kid (.split 0 2 1 1 (.kid (.cut 0 .X [0, 4]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 2]) (.kid (.enter 6 [.kept [0]]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [1, 0]) .done))))))) (.kid (.enter 8 [.kept [1], .kept [0]]) .done))))))) (.kid (.split 0 2 1 0 (.kid (.cut 0 .X [0, 3]) (.kid (.wall 0 [0]) (.kid (.split 0 2 1 1 (.kid (.cut 0 .X [0, 4]) (.kid (.wall 0 [0]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [1, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [2, 0]) .done))))))) (.kid (.split 0 2 1 1 (.kid (.cut 0 .X [0, 4]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 1]) (.kid (.enter 6 [.kept [0]]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [2, 0]) .done))))))) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [1, 0]) .done))))))) (.kid (.enter 9 [.kept [0]]) .done))))))))⟩

def c5 : Cert := ⟨[⟨0, 1, .Y, 40000⟩],
  [[0]],
  (.turn ⟨0, 1, .Y, 40000⟩ (.enter 5 [.kept [0]])
    (.split 0 0 1 1 (.kid (.enter 3 [.kept [0]]) (.kid (.enter 4 [.kept [0]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [2, 0]) (.kid (.split 0 1 1 1 (.kid (.enter 3 [.kept [0]]) (.kid (.split 0 3 1 1 (.kid (.cut 0 .X [0, 1]) (.kid (.enter 4 [.kept [0]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [4, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [2, 0]) .done))))))) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [3, 0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [1, 0]) .done))))))) (.kid (.enter 7 [.slack [2], .kept [0]]) .done))))))))⟩

def c6 : Cert := ⟨[⟨1, 0, .Y, 40000⟩],
  [[0]],
  (.turn ⟨1, 0, .Y, 40000⟩ (.enter 6 [.kept [0]])
    (.split 0 0 1 1 (.kid (.enter 3 [.kept [0]]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 2]) (.kid (.wall 0 [0]) (.kid (.split 0 1 1 1 (.kid (.enter 3 [.kept [0]]) (.kid (.split 0 4 1 1 (.kid (.cut 0 .X [0, 1]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 4]) (.kid (.wall 0 [0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [2, 0]) .done))))))) (.kid (.cut 0 .Y [0, 3]) (.kid (.wall 0 [0]) (.kid (.enter 2 [.kept [0]]) (.kid (.cut 0 .Z [1, 0]) .done))))))) (.kid (.enter 8 [.slack [2], .kept [0]]) .done))))))))⟩

def c7 : Cert := ⟨[⟨0, 1, .Y, 30000⟩, ⟨1, 0, .Z, 20000⟩],
  [[0], [1]],
  (.turn ⟨0, 1, .Y, 30000⟩ (.turn ⟨1, 0, .Z, 20000⟩ (.enter 7 [.kept [1], .kept [0]])
    (.split 0 0 1 1 (.kid (.enter 3 [.kept [0]]) (.kid (.enter 4 [.kept [0]]) (.kid (.enter 5 [.kept [0]]) (.kid (.cut 0 .Y [3, 0]) (.kid (.cut 0 .Z [0, 4]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 0 1 0 (.kid (.enter 3 [.kept [0]]) (.kid (.enter 4 [.kept [0]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [2, 0]) (.kid (.cut 0 .Z [0, 3]) (.kid (.enter 9 [.kept [0]]) .done))))))))⟩

def c8 : Cert := ⟨[⟨1, 0, .Y, 30000⟩, ⟨1, 0, .Z, 20000⟩],
  [[0], [1]],
  (.turn ⟨1, 0, .Y, 30000⟩ (.turn ⟨1, 0, .Z, 20000⟩ (.enter 8 [.kept [1], .kept [0]])
    (.split 0 0 1 1 (.kid (.enter 3 [.kept [0]]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 3]) (.kid (.enter 6 [.kept [0]]) (.kid (.cut 0 .Z [0, 4]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 0 1 0 (.kid (.enter 3 [.kept [0]]) (.kid (.enter 4 [.kept [0]]) (.kid (.cut 0 .Y [0, 2]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 3]) (.kid (.enter 9 [.kept [0]]) .done))))))))⟩

def c9 : Cert := ⟨[⟨1, 0, .Z, 60000⟩],
  [[0]],
  (.turn ⟨1, 0, .Z, 60000⟩ (.enter 9 [.kept [0]])
    (.split 0 0 1 0 (.kid (.enter 3 [.kept [0]]) (.kid (.enter 4 [.kept [0]]) (.kid (.enter 7 [.kept [0], .slack [2]]) (.kid (.enter 8 [.kept [0], .slack [2]]) (.kid (.cut 0 .Z [0, 2]) (.kid (.wall 0 [0]) .done))))))))⟩

theorem shut : closedAll parts [] rooms rooms [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] = true := by
  by_kernel

theorem legal : legalAll parts [] rooms [
  ([[⟨some (0, [3]), some (-20000, [2]), some (0, [0]), some (0, [1]), some (0, [4]), some (0, [5])⟩], []], []),
  ([[⟨some (20000, [0]), some (-20000, [3]), some (0, [1]), some (0, [4]), some (0, [2]), none⟩], []], []),
  ([[⟨none, none, none, none, some (30000, [0]), none⟩], []], []),
  ([[⟨some (40000, [0]), none, none, none, none, none⟩], []], []),
  ([[⟨none, some (20000, [0]), none, none, none, none⟩], []], []),
  ([[⟨none, none, some (40000, [0]), none, none, none⟩], []], []),
  ([[⟨none, none, none, some (40000, [0]), none, none⟩], []], []),
  ([[⟨none, none, some (30000, [0]), none, none, some (20000, [1])⟩], []], []),
  ([[⟨none, none, none, some (30000, [0]), none, some (20000, [1])⟩], []], []),
  ([[⟨none, none, none, none, none, some (60000, [0])⟩], []], [])] = true := by
  by_kernel

theorem join : joined parts start [[⟨0, 1, .Y, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨1, 0, .X, -20000⟩, ⟨0, 1, .X, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .Z, 0⟩]] (rooms.drop 1) [
  (0, [⟨0, 0, 0⟩, ⟨20000, 0, 0⟩]),
  (0, [⟨0, 0, 0⟩, ⟨20000, 0, 30000⟩]),
  (0, [⟨0, 0, 0⟩, ⟨40000, 0, 30000⟩]),
  (1, [⟨0, 0, 0⟩, ⟨-20000, 0, 30000⟩]),
  (2, [⟨0, 0, 0⟩, ⟨0, 40000, 30000⟩]),
  (3, [⟨0, 0, 0⟩, ⟨0, -40000, 30000⟩]),
  (3, [⟨0, 0, 0⟩, ⟨40000, 30000, -20000⟩]),
  (4, [⟨0, 0, 0⟩, ⟨40000, -30000, -20000⟩]),
  (5, [⟨0, 0, 0⟩, ⟨40000, 0, -60000⟩])] = true := by
  by_kernel

/-- **The map.** A motion leads from the start to the arrangement `b` exactly when `b` lies in one of the
rooms and part 0 is where it was. -/
theorem map (b : Place Real) : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ↔
    (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b :=
  exact_map (closedAll_sound shut) (legalAll_sound legal) (by by_kernel) join b

/-- For every room the later rooms that touch it. -/
def near : List (List Nat) :=
  [[1], [2], [3, 4, 5, 6], [5, 6, 7, 8, 9], [5, 6, 7, 8, 9], [7, 9], [8, 9], [9], [9], []]

theorem touching : touchRows parts start 0 rooms near [
  [.touch [⟨0, 0, 0⟩, ⟨20000, 0, 0⟩], .apart 0 .Z [6, 5], .apart 0 .X [6, 2], .apart 0 .X [3, 6], .apart 0 .Y [6, 1], .apart 0 .Y [0, 6], .apart 0 .Y [6, 1], .apart 0 .Y [0, 6], .apart 0 .Z [4, 6]],
  [.touch [⟨0, 0, 0⟩, ⟨20000, 0, 30000⟩], .apart 0 .X [5, 3], .apart 0 .X [0, 5], .apart 0 .Y [5, 4], .apart 0 .Y [1, 5], .apart 0 .Y [5, 4], .apart 0 .Y [1, 5], .apart 0 .Z [2, 5]],
  [.touch [⟨0, 0, 0⟩, ⟨40000, 0, 30000⟩], .touch [⟨0, 0, 0⟩, ⟨-20000, 0, 30000⟩], .touch [⟨0, 0, 0⟩, ⟨0, 40000, 30000⟩], .touch [⟨0, 0, 0⟩, ⟨0, -40000, 30000⟩], .apart 0 .Z [0, 2], .apart 0 .Z [0, 2], .apart 0 .Z [0, 1]],
  [.apart 0 .X [0, 1], .touch [⟨0, 0, 0⟩, ⟨40000, 40000, 0⟩], .touch [⟨0, 0, 0⟩, ⟨40000, -40000, 0⟩], .touch [⟨0, 0, 0⟩, ⟨40000, 30000, -20000⟩], .touch [⟨0, 0, 0⟩, ⟨40000, -30000, -20000⟩], .touch [⟨0, 0, 0⟩, ⟨40000, 0, -60000⟩]],
  [.touch [⟨0, 0, 0⟩, ⟨-20000, 40000, 0⟩], .touch [⟨0, 0, 0⟩, ⟨-20000, -40000, 0⟩], .touch [⟨0, 0, 0⟩, ⟨-20000, 30000, -20000⟩], .touch [⟨0, 0, 0⟩, ⟨-20000, -30000, -20000⟩], .touch [⟨0, 0, 0⟩, ⟨-20000, 0, -60000⟩]],
  [.apart 0 .Y [0, 1], .touch [⟨0, 0, 0⟩, ⟨0, 40000, -20000⟩], .apart 0 .Y [0, 1], .touch [⟨0, 0, 0⟩, ⟨0, 40000, -60000⟩]],
  [.apart 0 .Y [1, 0], .touch [⟨0, 0, 0⟩, ⟨0, -40000, -20000⟩], .touch [⟨0, 0, 0⟩, ⟨0, -40000, -60000⟩]],
  [.apart 0 .Y [0, 2], .touch [⟨0, 0, 0⟩, ⟨0, 30000, -60000⟩]],
  [.touch [⟨0, 0, 0⟩, ⟨0, -30000, -60000⟩]],
  []] = true := by
  by_kernel

/-- **The graph of the map.** Two rooms have an arrangement in common exactly when `near` says so. -/
theorem map_graph {m n : Nat} {r q : List Link} {nb : List Nat} (mn : m < n) (hr : rooms.get? m = some r)
    (hq : rooms.get? n = some q) (hn : near.get? m = some nb) :
    (∃ b : Place Real, (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ In r b ∧ In q b) ↔ n ∈ nb := by
  have h := graph (T := Real) rooms 0 near _ touching m n r q nb mn hr hq hn
  rwa [Nat.zero_add] at h

/-- **The goal parts come out.** They can get more than any distance `d` away from every other part. -/
theorem comes_out (d : Nat) : ∃ b, Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ∧
    ∀ g, g ∈ [1] → Away parts d g b :=
  escapes (s := [⟨0, 0, 0⟩, ⟨20000, 0, 0⟩])
    (v := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩]) map (k := 1) rfl (by by_kernel) d

#print axioms map
#print axioms map_graph
#print axioms comes_out

end BoltKeyhole
