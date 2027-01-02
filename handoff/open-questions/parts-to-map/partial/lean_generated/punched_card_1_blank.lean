-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxPuzzleCheck

/-!
punched_card_1_blank.

Punched card tray with the bar kept level. Slider places (2,), rules [(0, 0, [[0, 1]])], punched [False].

The start can reach 2 rooms and nothing else, by continuous sliding of all parts at once. A room is a set of
arrangements given by differences of shifts.
The file also says which rooms touch, 1 pairs.
The goal can never be reached.
-/

namespace PunchedCard1Blank

open BoxPuzzle GridMotion GridMotion.Line

/-- part 0 is Tray; part 1 is Slider 0; part 2 is Bar; part 3 is Card. Sizes are in um. -/
def parts : List Part := [
  ⟨true, [
    ⟨50000, -30000, 10000, 80000, 100000, 50000⟩,
    ⟨-30000, -30000, 10000, 0, 100000, 50000⟩,
    ⟨-30000, -30000, -10000, 80000, 100000, 0⟩,
    ⟨-30000, -30000, 40000, 80000, 100000, 50000⟩,
    ⟨-30000, -30000, 10000, 80000, -10000, 50000⟩,
    ⟨-30000, 90000, -10000, 80000, 100000, 50000⟩,
    ⟨60000, 0, -10000, 80000, 100000, 50000⟩,
    ⟨-30000, 0, -10000, -10000, 100000, 50000⟩,
    ⟨-30000, -30000, -10000, 80000, -20000, 50000⟩,
    ⟨-30000, 80000, -10000, 80000, 100000, 10000⟩,
    ⟨-30000, 0, -10000, 80000, 10000, 10000⟩,
    ⟨70000, -30000, -10000, 80000, 100000, 50000⟩,
    ⟨-30000, -30000, -10000, -20000, 100000, 50000⟩]⟩,
  ⟨false, [
    ⟨20000, 10000, 0, 60000, 60000, 10000⟩,
    ⟨0, 50000, 0, 50000, 60000, 20000⟩,
    ⟨0, 10000, 0, 50000, 20000, 20000⟩,
    ⟨-10000, 10000, 0, 0, 60000, 10000⟩,
    ⟨10000, 30000, 10000, 50000, 40000, 20000⟩]⟩,
  ⟨false, [
    ⟨0, -10000, 20000, 10000, 90000, 30000⟩,
    ⟨0, 40000, 0, 10000, 50000, 30000⟩,
    ⟨0, -10000, 0, 10000, 0, 30000⟩,
    ⟨0, 40000, 0, 20000, 50000, 10000⟩]⟩,
  ⟨false, [
    ⟨-20000, -20000, 0, 70000, 0, 10000⟩]⟩]

/-- The shift of every part at the start. -/
def start : Stop := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 10000⟩, ⟨0, 0, 0⟩]

/-- The rooms, each given by its walls. A wall `⟨i, j, x, g⟩` says that the shift of part `i` plus `g` is
at most the shift of part `j` along the axis. -/
def rooms : List (List Link) := [
  [⟨0, 1, .Y, 0⟩, ⟨1, 0, .X, 0⟩, ⟨2, 1, .X, 0⟩, ⟨0, 2, .X, 0⟩, ⟨1, 2, .Y, 0⟩, ⟨2, 0, .Y, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨2, 0, .Z, -10000⟩, ⟨0, 3, .X, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨3, 2, .Z, 10000⟩],
  [⟨0, 1, .X, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨2, 0, .X, -30000⟩, ⟨2, 0, .Z, -10000⟩, ⟨2, 0, .Y, 0⟩, ⟨3, 0, .Z, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨3, 0, .X, 0⟩, ⟨0, 3, .X, 0⟩, ⟨1, 2, .Z, 10000⟩, ⟨1, 2, .Y, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨1, 0, .X, 0⟩, ⟨0, 2, .X, 0⟩]]

def c0 : Cert := ⟨[⟨0, 2, .X, 0⟩, ⟨3, 0, .X, 0⟩, ⟨0, 3, .X, 0⟩, ⟨2, 0, .X, 0⟩, ⟨0, 2, .Y, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨2, 0, .Y, 0⟩, ⟨0, 2, .Z, 10000⟩, ⟨3, 0, .Z, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨2, 0, .Z, -10000⟩, ⟨1, 0, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .Z, 0⟩],
  [[3], [13], [10], [2, 1], [0, 4], [6], [11], [5], [12, 14], [14, 9], [12], [9], [1], [3, 2], [4, 5], [0], [8], [7]],
  (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨1, 0, .X, 0⟩ (.turn ⟨2, 1, .X, 0⟩ (.turn ⟨0, 2, .X, 0⟩ (.turn ⟨1, 2, .Y, 0⟩ (.turn ⟨2, 0, .Y, 0⟩ (.turn ⟨3, 0, .Y, 0⟩ (.turn ⟨1, 0, .Z, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨2, 0, .Z, -10000⟩ (.turn ⟨0, 3, .X, 0⟩ (.turn ⟨0, 3, .Y, 0⟩ (.turn ⟨0, 3, .Z, 0⟩ (.turn ⟨3, 0, .X, 0⟩ (.turn ⟨3, 2, .Z, 10000⟩ (.enter 0 [.kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 2 2 3 0 (.kid (.cut 0 .X [16, 0, 17]) (.kid (.cut 0 .X [18, 0, 19]) (.kid (.cut 0 .Y [20, 0, 21]) (.kid (.cut 0 .Y [22, 0, 23]) (.kid (.cut 0 .Z [24, 0, 25]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 11 3 0 (.kid (.cut 0 .X [0, 16]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.cut 0 .Y [21, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.cut 0 .Z [25, 0]) .done))))))))
    (.split 0 2 3 0 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [20, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 0 8 3 0 (.kid (.cut 0 .X [0, 14]) (.kid (.cut 0 .X [15, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 0 12 3 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [14, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 3 2 0 (.kid (.cut 0 .X [0, 14]) (.kid (.cut 0 .X [11, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 2 1 0 (.kid (.cut 0 .X [0, 22]) (.kid (.cut 0 .X [23, 0]) (.kid (.cut 0 .Y [0, 24]) (.kid (.cut 0 .Y [25, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [26, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 21]) (.kid (.cut 0 .X [22, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [24, 0]) (.kid (.cut 0 .Z [0, 26]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 6 3 0 (.kid (.cut 0 .X [0, 9]) (.kid (.cut 0 .X [10, 0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [18, 0]) .done))))))))
    (.split 0 5 2 0 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.cut 0 .Z [15, 0]) .done))))))))
    (.split 1 4 2 3 (.kid (.cut 0 .X [19, 0, 9]) (.kid (.cut 0 .X [6, 0, 18]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [10, 0, 20]) (.kid (.cut 0 .Z [22, 0, 17]) (.kid (.cut 0 .Z [14, 0, 23]) .done))))))))
    (.split 0 1 2 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [5, 0]) (.kid (.cut 0 .Y [0, 12]) (.kid (.cut 0 .Y [9, 0]) (.kid (.cut 0 .Z [0, 16]) (.kid (.cut 0 .Z [13, 0]) .done))))))))
    (.split 0 1 1 1 (.kid (.split 0 2 1 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [20, 0]) (.kid (.split 0 0 2 3 (.kid (.cut 0 .X [0, 9]) (.kid (.split 0 3 2 0 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [11, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.split 0 5 2 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [8, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.split 0 0 3 0 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [11, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.split 0 2 3 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [12, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [16, 0]) (.kid (.split 0 6 3 0 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [13, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.split 0 8 3 0 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [14, 0]) (.kid (.split 0 11 3 0 (.kid (.cut 0 .X [0, 14]) (.kid (.split 0 12 3 0 (.kid (.split 1 0 2 3 (.kid (.cut 0 .X [28, 0, 18]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [30, 0, 22]) (.kid (.cut 0 .Y [19, 0, 29]) (.kid (.split 1 4 2 1 (.kid (.cut 0 .X [29, 0, 19]) (.kid (.wall 0 [0]) (.kid (.enter 1 [.kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0], .kept [15], .kept [14], .kept [12, 13]]) (.kid (.cut 0 .Y [20, 0, 30]) (.kid (.cut 0 .Z [32, 0, 27]) (.kid (.cut 0 .Z [24, 0, 33]) .done))))))) (.kid (.cut 0 .Z [23, 0, 32]) .done))))))) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.cut 0 .Z [24, 0]) .done))))))) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [23, 0]) .done))))))) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))) (.kid (.cut 0 .Z [20, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [16, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Y [0, 13]) (.kid (.cut 0 .Y [10, 0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [14, 0]) .done))))))) (.kid (.cut 0 .Z [21, 0]) .done))))))) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 0 1 1 (.kid (.cut 0 .X [0, 15]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [19, 0]) .done))))))))
    (.split 0 10 1 0 (.kid (.cut 0 .X [0, 14]) (.kid (.cut 0 .X [15, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [17, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [18, 0]) .done))))))))⟩

def c1 : Cert := ⟨[⟨0, 2, .X, 0⟩, ⟨2, 0, .Y, 0⟩, ⟨0, 2, .Y, 0⟩, ⟨2, 0, .Z, -10000⟩, ⟨0, 2, .Z, 10000⟩, ⟨1, 0, .X, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨0, 1, .X, 0⟩, ⟨2, 0, .X, -30000⟩, ⟨3, 0, .X, 0⟩, ⟨0, 3, .X, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨3, 0, .Z, 0⟩, ⟨0, 3, .Z, 0⟩],
  [[15], [4], [13, 12], [3], [1, 11], [14], [12, 4], [13], [11, 3], [1], [0], [2], [9], [10], [7], [8], [5], [6]],
  (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨2, 0, .X, -30000⟩ (.turn ⟨2, 0, .Z, -10000⟩ (.turn ⟨2, 0, .Y, 0⟩ (.turn ⟨3, 0, .Z, 0⟩ (.turn ⟨0, 3, .Z, 0⟩ (.turn ⟨3, 0, .Y, 0⟩ (.turn ⟨0, 3, .Y, 0⟩ (.turn ⟨3, 0, .X, 0⟩ (.turn ⟨0, 3, .X, 0⟩ (.turn ⟨1, 2, .Z, 10000⟩ (.turn ⟨1, 2, .Y, 0⟩ (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨1, 0, .X, 0⟩ (.turn ⟨0, 2, .X, 0⟩ (.enter 1 [.kept [15], .kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 1 2 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))))
    (.split 0 0 1 1 (.kid (.cut 0 .X [0, 21]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.cut 0 .Y [23, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.cut 0 .Z [25, 0]) .done))))))))
    (.split 0 10 1 0 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [25, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [22, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 1 4 2 3 (.kid (.cut 0 .X [24, 0, 25]) (.kid (.cut 0 .X [14, 0, 19]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [16, 0, 20]) (.kid (.cut 0 .Z [23, 0, 17]) (.kid (.cut 0 .Z [18, 0, 22]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 18]) (.kid (.cut 0 .X [23, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.split 2 2 3 0 (.kid (.cut 0 .X [14, 0, 26]) (.kid (.cut 0 .X [27, 0, 25]) (.kid (.cut 0 .Y [16, 0, 28]) (.kid (.cut 0 .Y [29, 0, 15]) (.kid (.cut 0 .Z [18, 0, 30]) (.kid (.wall 0 [1, 7, 0]) .done))))))) .done))))))))
    (.split 0 12 3 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [25, 0]) (.kid (.cut 0 .Y [0, 26]) (.kid (.cut 0 .Y [27, 0]) (.kid (.cut 0 .Z [0, 28]) (.kid (.cut 0 .Z [29, 0]) .done))))))))
    (.split 0 11 3 0 (.kid (.cut 0 .X [0, 23]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 25]) (.kid (.cut 0 .Y [26, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.cut 0 .Z [28, 0]) .done))))))))
    (.split 0 8 3 0 (.kid (.cut 0 .X [0, 22]) (.kid (.cut 0 .X [23, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [25, 0]) (.kid (.cut 0 .Z [0, 26]) (.kid (.cut 0 .Z [27, 0]) .done))))))))
    (.split 0 6 3 0 (.kid (.cut 0 .X [0, 21]) (.kid (.cut 0 .X [22, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 25]) (.kid (.cut 0 .Z [26, 0]) .done))))))))
    (.split 0 2 3 0 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [21, 0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.cut 0 .Y [23, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [25, 0]) .done))))))))
    (.split 0 0 3 0 (.kid (.cut 0 .X [0, 19]) (.kid (.cut 0 .X [20, 0]) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [22, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 5 2 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [6, 0]) (.kid (.cut 0 .Y [0, 7]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 9]) (.kid (.cut 0 .Z [10, 0]) .done))))))))
    (.split 0 3 2 0 (.kid (.cut 0 .X [0, 16]) (.kid (.cut 0 .X [5, 0]) (.kid (.cut 0 .Y [0, 6]) (.kid (.cut 0 .Y [7, 0]) (.kid (.cut 0 .Z [0, 8]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 0 2 3 (.kid (.cut 0 .X [0, 15]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 5]) (.kid (.cut 0 .Y [6, 0]) (.kid (.cut 0 .Z [0, 7]) (.kid (.cut 0 .Z [8, 0]) .done))))))))
    (.split 0 2 1 0 (.kid (.cut 0 .X [0, 8]) (.kid (.cut 0 .X [13, 0]) (.kid (.cut 0 .Y [0, 9]) (.kid (.cut 0 .Y [10, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [12, 0]) .done))))))))
    (.split 0 1 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [12, 0]) (.kid (.cut 0 .Y [0, 8]) (.kid (.cut 0 .Y [9, 0]) (.kid (.cut 0 .Z [0, 10]) (.kid (.cut 0 .Z [11, 0]) .done))))))))⟩

theorem shut : closedAll parts [] rooms rooms [c0, c1] = true := by
  by_kernel

theorem legal : legalAll parts [] rooms [
  ([[⟨some (0, [3, 2]), some (0, [1]), some (0, [0]), some (0, [4, 5]), some (0, [8]), some (0, [7])⟩, ⟨some (0, [3]), some (0, [2, 1]), some (0, [0, 4]), some (0, [5]), some (10000, [12, 14]), some (-10000, [9])⟩, ⟨some (0, [10]), some (0, [13]), some (0, [11]), some (0, [6]), some (0, [12]), some (0, [14, 9])⟩], [⟨none, none, some (0, [4]), some (0, [5, 0]), some (10000, [7, 12, 14]), none⟩, ⟨none, none, none, some (0, [6, 0]), none, none⟩], [⟨none, none, none, none, none, some (10000, [14])⟩], []], []),
  ([[⟨some (0, [0]), some (0, [14]), some (0, [13]), some (0, [12, 4]), some (0, [1]), some (0, [11, 3])⟩, ⟨some (0, [15]), some (-30000, [2]), some (0, [13, 12]), some (0, [4]), some (10000, [1, 11]), some (-10000, [3])⟩, ⟨some (0, [10]), some (0, [9]), some (0, [8]), some (0, [7]), some (0, [6]), some (0, [5])⟩], [⟨none, none, some (0, [12]), some (0, [4, 13]), some (10000, [11]), none⟩, ⟨none, none, none, some (0, [7, 13]), none, none⟩], [⟨none, none, none, none, none, some (10000, [5, 1, 11])⟩], []], [])] = true := by
  by_kernel

theorem join : joined parts start [[⟨0, 1, .Y, 0⟩, ⟨1, 0, .X, 0⟩, ⟨2, 1, .X, 0⟩, ⟨0, 2, .X, 0⟩, ⟨1, 2, .Y, 0⟩, ⟨2, 0, .Y, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨2, 0, .Z, -10000⟩, ⟨0, 3, .X, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨3, 2, .Z, 10000⟩]] (rooms.drop 1) [
  (0, [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 10000⟩, ⟨0, 0, 0⟩])] = true := by
  by_kernel

/-- **The map.** A motion leads from the start to the arrangement `b` exactly when `b` lies in one of the
rooms and part 0 is where it was. -/
theorem map (b : Place Real) : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ↔
    (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b :=
  exact_map (closedAll_sound shut) (legalAll_sound legal) (by by_kernel) join b

/-- For every room the later rooms that touch it. -/
def near : List (List Nat) :=
  [[1], []]

theorem touching : touchRows parts start 0 rooms near [
  [.touch [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 10000⟩, ⟨0, 0, 0⟩]],
  []] = true := by
  by_kernel

/-- **The graph of the map.** Two rooms have an arrangement in common exactly when `near` says so. -/
theorem map_graph {m n : Nat} {r q : List Link} {nb : List Nat} (mn : m < n) (hr : rooms.get? m = some r)
    (hq : rooms.get? n = some q) (hn : near.get? m = some nb) :
    (∃ b : Place Real, (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ In r b ∧ In q b) ↔ n ∈ nb := by
  have h := graph (T := Real) rooms 0 near _ touching m n r q nb mn hr hq hn
  rwa [Nat.zero_add] at h

/-- The goal: part `i` shifted by `g` is not ahead of part `j`, for every `⟨i, j, x, g⟩`. -/
def goal : List Link := [⟨0, 1, .X, -2500⟩, ⟨1, 0, .X, -2500⟩, ⟨0, 1, .Y, 17500⟩, ⟨1, 0, .Y, -22500⟩, ⟨0, 1, .Z, -2500⟩, ⟨1, 0, .Z, -2500⟩]

theorem miss : missAll goal rooms [
  (0, .Y, [2, 10, 11]), (0, .Y, [2, 18, 10])] = true := by
  by_kernel

/-- **The goal can never be reached.** -/
theorem impossible : ¬ ∃ b, Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ∧ In goal b := fun ⟨_, g, h⟩ =>
  never (closedAll_sound shut) (missAll_sound miss) g ⟨_, .head _, within_marks (by by_kernel)⟩ h

#print axioms map
#print axioms map_graph
#print axioms impossible

end PunchedCard1Blank
