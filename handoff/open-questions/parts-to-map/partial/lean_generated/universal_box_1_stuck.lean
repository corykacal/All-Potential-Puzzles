-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxPuzzleCheck

/-!
universal_box_1_stuck.

One box for every puzzle. 1 plates, allowed positions [(0,)].

The start can reach 4 rooms and nothing else, by continuous sliding of all parts at once. A room is a set of
arrangements given by differences of shifts.
The file also says which rooms touch, 3 pairs.
The goal can never be reached.
-/

namespace UniversalBox1Stuck

open BoxPuzzle GridMotion GridMotion.Line

/-- part 0 is Box; part 1 is Plate 0; part 2 is Comb; part 3 is Key. Sizes are in um. -/
def parts : List Part := [
  ⟨true, [
    ⟨60000, 10000, -20000, 110000, 110000, 100000⟩,
    ⟨-60000, -50000, 20000, 110000, -10000, 100000⟩,
    ⟨-60000, 10000, -20000, 0, 110000, 30000⟩,
    ⟨-10000, 10000, 20000, 110000, 50000, 100000⟩,
    ⟨50000, -50000, -20000, 110000, 0, 100000⟩,
    ⟨-60000, -50000, -20000, 110000, 110000, -10000⟩,
    ⟨-60000, -50000, 90000, 110000, 110000, 100000⟩,
    ⟨-60000, 100000, -20000, 110000, 110000, 100000⟩,
    ⟨-60000, -50000, -20000, 0, 0, 30000⟩,
    ⟨-60000, -50000, -20000, -50000, 110000, 100000⟩,
    ⟨-60000, 40000, 0, 110000, 80000, 30000⟩,
    ⟨-60000, 10000, 60000, 110000, 50000, 100000⟩,
    ⟨-10000, -50000, 20000, 110000, 0, 100000⟩,
    ⟨-60000, 90000, 60000, 110000, 110000, 100000⟩,
    ⟨-60000, -50000, 0, 110000, -20000, 100000⟩,
    ⟨50000, 10000, -20000, 110000, 110000, 30000⟩,
    ⟨-60000, -50000, 80000, 110000, 50000, 100000⟩,
    ⟨-60000, 90000, -20000, 0, 110000, 100000⟩,
    ⟨100000, -50000, -20000, 110000, 110000, 100000⟩,
    ⟨-40000, 40000, 0, 110000, 50000, 100000⟩,
    ⟨-60000, -50000, 60000, 110000, 0, 100000⟩,
    ⟨30000, 90000, -20000, 40000, 110000, 100000⟩,
    ⟨10000, 90000, -20000, 20000, 110000, 100000⟩,
    ⟨-60000, -50000, -20000, 110000, -40000, 100000⟩,
    ⟨50000, -50000, -20000, 110000, 110000, 0⟩,
    ⟨-60000, -50000, -20000, 0, 110000, 0⟩,
    ⟨-60000, -50000, -20000, -40000, 110000, 30000⟩,
    ⟨50000, 90000, -20000, 110000, 110000, 100000⟩,
    ⟨-60000, -50000, 60000, -40000, 50000, 100000⟩,
    ⟨-20000, 40000, 50000, -10000, 70000, 60000⟩]⟩,
  ⟨false, [
    ⟨-10000, 0, 20000, 90000, 10000, 80000⟩,
    ⟨-40000, 0, 0, 90000, 10000, 10000⟩,
    ⟨-40000, 0, 0, 0, 10000, 30000⟩,
    ⟨-40000, 0, 60000, 90000, 10000, 80000⟩,
    ⟨50000, 0, 0, 90000, 10000, 80000⟩,
    ⟨-40000, 0, 0, -30000, 10000, 80000⟩,
    ⟨-20000, 0, 40000, 90000, 10000, 50000⟩,
    ⟨20000, 0, 0, 30000, 10000, 80000⟩,
    ⟨-40000, 0, 0, -20000, 10000, 40000⟩]⟩,
  ⟨false, [
    ⟨0, -40000, -10000, 10000, 90000, 0⟩,
    ⟨0, 80000, -10000, 10000, 90000, 60000⟩,
    ⟨0, -20000, -10000, 10000, -10000, 20000⟩,
    ⟨0, 70000, 50000, 10000, 90000, 60000⟩,
    ⟨0, -20000, 10000, 10000, 0, 20000⟩]⟩,
  ⟨false, [
    ⟨10000, 70000, 30000, 60000, 90000, 70000⟩,
    ⟨-50000, 70000, 30000, -20000, 90000, 70000⟩,
    ⟨-10000, 70000, 30000, 60000, 80000, 70000⟩,
    ⟨-50000, 70000, 30000, 0, 90000, 50000⟩,
    ⟨-50000, 70000, 60000, 60000, 90000, 70000⟩,
    ⟨-50000, 30000, 30000, -40000, 90000, 40000⟩,
    ⟨-50000, 30000, 30000, -10000, 40000, 40000⟩,
    ⟨-20000, 10000, 30000, -10000, 40000, 40000⟩,
    ⟨-10000, 70000, 30000, 0, 90000, 70000⟩]⟩]

/-- The shift of every part at the start. -/
def start : Stop := [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, -20000, 0⟩]

/-- The rooms, each given by its walls. A wall `⟨i, j, x, g⟩` says that the shift of part `i` plus `g` is
at most the shift of part `j` along the axis. -/
def rooms : List (List Link) := [
  [⟨1, 0, .Y, 0⟩, ⟨0, 3, .Y, -20000⟩, ⟨2, 1, .Y, 0⟩, ⟨3, 2, .Y, 20000⟩, ⟨0, 3, .Z, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨3, 1, .Z, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨2, 0, .X, -40000⟩, ⟨0, 2, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 3, .X, 0⟩, ⟨0, 2, .Z, 0⟩],
  [⟨0, 1, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨0, 1, .X, 0⟩, ⟨2, 0, .X, -40000⟩, ⟨0, 2, .Z, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨2, 0, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨3, 0, .Z, 0⟩, ⟨1, 3, .X, 0⟩, ⟨0, 2, .X, 40000⟩, ⟨3, 2, .Y, 20000⟩, ⟨1, 3, .Y, -20000⟩, ⟨1, 0, .Y, 0⟩],
  [⟨0, 1, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨0, 1, .X, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨2, 0, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨3, 0, .Z, 0⟩, ⟨1, 2, .X, 0⟩, ⟨1, 3, .X, 0⟩, ⟨3, 2, .Y, 10000⟩, ⟨2, 0, .X, 0⟩, ⟨1, 3, .Y, -20000⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 2, .Y, 0⟩],
  [⟨1, 0, .Y, 0⟩, ⟨3, 0, .Z, -20000⟩, ⟨0, 3, .X, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨2, 0, .X, 0⟩, ⟨1, 2, .X, 0⟩, ⟨3, 2, .Y, 10000⟩, ⟨2, 1, .Y, -10000⟩, ⟨0, 3, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 2, .Z, 0⟩]]

def c0 : Cert := ⟨[⟨2, 0, .X, -40000⟩, ⟨0, 2, .X, 0⟩, ⟨2, 0, .Y, 0⟩, ⟨0, 2, .Y, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨0, 3, .X, 0⟩, ⟨1, 0, .X, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨3, 0, .Y, 20000⟩, ⟨0, 3, .Y, -20000⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨3, 0, .Z, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .X, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨3, 2, .Y, 20000⟩],
  [[9], [10], [2, 0], [1, 3], [13], [11, 12], [12, 8], [1, 3, 2], [3, 2, 0], [1], [0], [4, 6], [6, 7], [4], [7], [11], [5], [8], [3]],
  (.turn ⟨1, 0, .Y, 0⟩ (.turn ⟨0, 3, .Y, -20000⟩ (.turn ⟨2, 1, .Y, 0⟩ (.turn ⟨3, 2, .Y, 20000⟩ (.turn ⟨0, 3, .Z, 0⟩ (.turn ⟨2, 0, .Z, 0⟩ (.turn ⟨3, 1, .Z, 0⟩ (.turn ⟨1, 0, .Z, 0⟩ (.turn ⟨3, 0, .X, 0⟩ (.turn ⟨2, 0, .X, -40000⟩ (.turn ⟨0, 2, .X, 0⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨1, 3, .X, 0⟩ (.turn ⟨0, 2, .Z, 0⟩ (.enter 0 [.kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 5 2 0 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [19, 0]) .done))))))))
    (.split 1 8 3 7 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [19, 0, 20]) (.kid (.cut 0 .Y [21, 0, 22]) (.kid (.cut 0 .Y [23, 0, 24]) (.kid (.cut 0 .Z [25, 0, 26]) (.kid (.cut 0 .Z [27, 0, 28]) .done))))))))
    (.split 0 26 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [28, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 0 2 2 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [13, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 28]) (.kid (.cut 0 .Z [16, 0]) .done))))))))
    (.split 0 4 2 0 (.kid (.cut 0 .X [0, 11]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.cut 0 .Y [14, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.cut 0 .Z [15, 0]) .done))))))))
    (.split 0 0 3 0 (.kid (.cut 0 .X [0, 27]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 0 16 1 0 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [16, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.wall 0 [0]) .done))))))))
    (.split 1 6 3 7 (.kid (.cut 0 .X [23, 0, 25]) (.kid (.cut 0 .X [13, 0, 14]) (.kid (.cut 0 .Y [15, 0, 16]) (.kid (.cut 0 .Y [17, 0, 18]) (.kid (.cut 0 .Z [19, 0, 20]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 10 2 0 (.kid (.cut 0 .X [0, 7]) (.kid (.cut 0 .X [8, 0]) (.kid (.cut 0 .Y [0, 9]) (.kid (.cut 0 .Y [10, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 2 3 1 (.kid (.cut 0 .X [0, 23]) (.kid (.cut 0 .X [11, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [19, 0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [20, 0]) (.kid (.split 0 16 1 0 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [21, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [13, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.split 0 24 1 1 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [22, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [14, 0]) (.kid (.split 0 26 1 1 (.kid (.split 0 2 2 0 (.kid (.split 0 5 2 0 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [11, 0]) (.kid (.cut 0 .Y [0, 12]) (.kid (.cut 0 .Y [13, 0]) (.kid (.split 0 10 2 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [12, 0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.cut 0 .Y [14, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.split 0 10 2 1 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [13, 0]) (.kid (.split 0 0 3 0 (.kid (.cut 0 .X [0, 30]) (.kid (.split 0 2 3 1 (.kid (.cut 0 .X [0, 31]) (.kid (.cut 0 .X [19, 0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.cut 0 .Y [23, 0]) (.kid (.split 0 29 3 3 (.kid (.cut 0 .X [0, 32]) (.kid (.cut 0 .X [20, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [24, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.split 1 8 3 7 (.kid (.split 2 3 3 0 (.kid (.enter 2 [.kept [12], .kept [11], .kept [10], .kept [9], .kept [7], .kept [14, 16], .kept [6], .kept [4], .kept [3], .kept [2], .kept [1, 4, 8], .kept [1], .slack [35], .kept [0, 4], .kept [16, 15], .kept [16], .kept [5]]) (.kid (.cut 0 .X [22, 0, 17]) (.kid (.cut 0 .Y [20, 0, 25]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [21, 0, 29]) (.kid (.cut 0 .Z [30, 0, 33]) .done))))))) (.kid (.cut 0 .X [21, 0, 22]) (.kid (.cut 0 .Y [23, 0, 24]) (.kid (.cut 0 .Y [25, 0, 26]) (.kid (.cut 0 .Z [27, 0, 28]) (.kid (.cut 0 .Z [29, 0, 30]) .done))))))) .done))))))) (.kid (.cut 0 .Z [27, 0]) .done))))))) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [22, 0]) (.kid (.cut 0 .Z [0, 25]) (.kid (.cut 0 .Z [26, 0]) .done))))))) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 28]) (.kid (.cut 0 .Z [16, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Z [14, 0]) .done))))))) (.kid (.cut 0 .X [10, 0]) (.kid (.cut 0 .Y [0, 11]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 25]) (.kid (.cut 0 .Z [13, 0]) .done))))))) (.kid (.cut 0 .X [23, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [19, 0]) .done))))))) (.kid (.cut 0 .Z [18, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [16, 0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [19, 0]) (.kid (.split 0 16 1 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [20, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.split 0 24 1 1 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [21, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [13, 0]) (.kid (.split 0 26 1 1 (.kid (.split 0 4 2 0 (.kid (.cut 0 .X [0, 8]) (.kid (.split 0 5 2 0 (.kid (.cut 0 .X [0, 9]) (.kid (.cut 0 .X [10, 0]) (.kid (.cut 0 .Y [0, 11]) (.kid (.cut 0 .Y [12, 0]) (.kid (.split 0 7 2 0 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [11, 0]) (.kid (.cut 0 .Y [0, 12]) (.kid (.split 0 10 2 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [12, 0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.cut 0 .Y [14, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.split 0 0 3 0 (.kid (.cut 0 .X [0, 29]) (.kid (.split 0 2 3 1 (.kid (.cut 0 .X [0, 30]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [22, 0]) (.kid (.split 0 29 3 3 (.kid (.cut 0 .X [0, 31]) (.kid (.cut 0 .X [19, 0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.cut 0 .Y [23, 0]) (.kid (.cut 0 .Z [0, 26]) (.kid (.split 1 2 2 4 (.kid (.split 1 8 3 7 (.kid (.split 2 3 3 2 (.kid (.cut 0 .X [18, 0, 34]) (.kid (.cut 0 .X [22, 0, 17]) (.kid (.cut 0 .Y [20, 0, 25]) (.kid (.split 0 21 2 0 (.kid (.split 2 3 3 0 (.kid (.cut 0 .X [1, 0, 36]) (.kid (.cut 0 .X [24, 0, 19]) (.kid (.cut 0 .Y [22, 0, 27]) (.kid (.enter 1 [.kept [15], .kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [3], .kept [1], .kept [0], .kept [18, 17], .kept [18]]) (.kid (.cut 0 .Z [23, 0, 31]) (.kid (.cut 0 .Z [32, 0, 35]) .done))))))) (.kid (.split 1 7 2 4 (.kid (.cut 0 .X [34, 0, 1]) (.kid (.split 0 22 2 0 (.kid (.cut 0 .X [0, 1, 26]) (.kid (.enter 2 [.kept [16], .kept [15], .kept [14], .kept [13], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [0], .kept [19, 18], .kept [19], .kept [16, 17]]) (.kid (.cut 0 .Y [0, 22]) (.kid (.wall 0 [0, 16]) (.kid (.cut 0 .Z [0, 36]) (.kid (.cut 0 .Z [24, 0]) .done))))))) (.kid (.cut 0 .Y [26, 0, 21]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [30, 0, 35]) (.kid (.cut 0 .Z [23, 0, 33]) .done))))))) (.kid (.cut 0 .Y [0, 20]) (.kid (.wall 0 [0, 14]) (.kid (.cut 0 .Z [0, 34]) (.kid (.cut 0 .Z [22, 0]) .done))))))) (.kid (.cut 0 .Z [21, 0, 29]) (.kid (.cut 0 .Z [30, 0, 33]) .done))))))) (.kid (.cut 0 .X [21, 0, 22]) (.kid (.cut 0 .Y [23, 0, 24]) (.kid (.cut 0 .Y [25, 0, 26]) (.kid (.cut 0 .Z [27, 0, 28]) (.kid (.cut 0 .Z [29, 0, 30]) .done))))))) (.kid (.cut 0 .X [16, 0, 21]) (.kid (.cut 0 .Y [22, 0, 17]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [26, 0, 31]) (.kid (.cut 0 .Z [19, 0, 29]) .done))))))) .done))))))) (.kid (.cut 0 .Z [26, 0]) .done))))))) (.kid (.cut 0 .Y [0, 20]) (.kid (.cut 0 .Y [21, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.cut 0 .Z [25, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Z [0, 26]) (.kid (.cut 0 .Z [14, 0]) .done))))))) (.kid (.cut 0 .Z [13, 0]) .done))))))) (.kid (.cut 0 .Y [0, 10]) (.kid (.cut 0 .Y [11, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.cut 0 .Z [12, 0]) .done))))))) (.kid (.cut 0 .X [22, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [14, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [18, 0]) .done))))))) (.kid (.cut 0 .Z [17, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Y [11, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.cut 0 .Z [15, 0]) .done))))))))
    (.split 0 1 3 7 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [8, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 15]) (.kid (.cut 0 .Z [16, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 8]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 12]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 16]) (.kid (.cut 0 .Z [13, 0]) .done))))))))⟩

def c1 : Cert := ⟨[⟨1, 0, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨0, 3, .X, 0⟩, ⟨0, 3, .Y, -20000⟩, ⟨3, 0, .Z, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨0, 2, .X, 40000⟩, ⟨2, 0, .X, -40000⟩, ⟨0, 2, .Y, 0⟩, ⟨3, 0, .Y, 10000⟩, ⟨0, 2, .Z, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨0, 1, .Y, 0⟩],
  [[11, 8], [3], [15], [1], [2], [8], [3, 11], [0, 14], [10], [9], [12], [4], [0, 14, 13], [13, 6], [5], [7], [6], [0]],
  (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨1, 0, .Z, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨2, 0, .X, -40000⟩ (.turn ⟨0, 2, .Z, 0⟩ (.turn ⟨2, 0, .Y, -10000⟩ (.turn ⟨2, 0, .Z, 0⟩ (.turn ⟨3, 0, .X, 0⟩ (.turn ⟨0, 3, .Z, 0⟩ (.turn ⟨3, 0, .Z, 0⟩ (.turn ⟨1, 3, .X, 0⟩ (.turn ⟨0, 2, .X, 40000⟩ (.turn ⟨3, 2, .Y, 20000⟩ (.turn ⟨1, 3, .Y, -20000⟩ (.turn ⟨1, 0, .Y, 0⟩ (.enter 1 [.kept [15], .kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))))
    (.split 1 5 3 6 (.kid (.cut 0 .X [17, 0, 21]) (.kid (.cut 0 .X [22, 0, 16]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [23, 0, 18]) (.kid (.cut 0 .Z [20, 0, 24]) (.kid (.cut 0 .Z [25, 0, 19]) .done))))))))
    (.split 2 3 3 0 (.kid (.cut 0 .X [25, 0, 20]) (.kid (.cut 0 .X [21, 0, 26]) (.kid (.cut 0 .Y [27, 0, 28]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [29, 0, 23]) (.kid (.cut 0 .Z [24, 0, 30]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 14]) (.kid (.cut 0 .X [15, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.split 0 2 2 0 (.kid (.split 0 21 2 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [26, 0]) (.kid (.cut 0 .Y [0, 32]) (.kid (.split 0 1 3 7 (.kid (.cut 0 .X [0, 22]) (.kid (.cut 0 .X [23, 0]) (.kid (.split 2 3 3 0 (.kid (.cut 0 .X [28, 0, 23]) (.kid (.cut 0 .X [24, 0, 29]) (.kid (.cut 0 .Y [30, 0, 31]) (.kid (.enter 0 [.kept [4], .kept [1], .kept [2, 17], .kept [0], .kept [8], .kept [10], .kept [7, 15], .kept [16], .kept [9], .kept [13], .kept [3], .kept [14], .kept [6], .kept [12]]) (.kid (.cut 0 .Z [32, 0, 26]) (.kid (.cut 0 .Z [27, 0, 33]) .done))))))) (.kid (.cut 0 .Y [24, 0]) (.kid (.cut 0 .Z [0, 25]) (.kid (.cut 0 .Z [26, 0]) .done))))))) (.kid (.cut 0 .Z [0, 31]) (.kid (.cut 0 .Z [30, 0]) .done))))))) (.kid (.cut 0 .X [25, 0]) (.kid (.cut 0 .Y [0, 31]) (.kid (.cut 0 .Y [27, 0]) (.kid (.cut 0 .Z [0, 30]) (.kid (.cut 0 .Z [29, 0]) .done))))))) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [18, 0]) .done))))))))
    (.split 1 8 3 7 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [19, 0, 13]) (.kid (.cut 0 .Y [30, 0, 26]) (.kid (.cut 0 .Y [20, 0, 15]) (.kid (.cut 0 .Z [17, 0, 21]) (.kid (.cut 0 .Z [22, 0, 16]) .done))))))))
    (.split 0 29 3 3 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 25]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 2 3 1 (.kid (.cut 0 .X [0, 16]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 24]) (.kid (.cut 0 .Y [18, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 0 3 0 (.kid (.cut 0 .X [0, 15]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [17, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.cut 0 .Z [19, 0]) .done))))))))
    (.split 0 10 2 0 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [19, 0]) (.kid (.cut 0 .Y [0, 25]) (.kid (.cut 0 .Y [21, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 7 2 0 (.kid (.cut 0 .X [0, 19]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 24]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 5 2 0 (.kid (.cut 0 .X [0, 18]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [19, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [21, 0]) .done))))))))
    (.split 0 4 2 0 (.kid (.cut 0 .X [0, 17]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 26 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [6, 0]) (.kid (.cut 0 .Y [0, 7]) (.kid (.cut 0 .Y [22, 0]) (.kid (.cut 0 .Z [0, 8]) (.kid (.cut 0 .Z [9, 0]) .done))))))))
    (.split 0 24 1 1 (.kid (.cut 0 .X [0, 4]) (.kid (.cut 0 .X [5, 0]) (.kid (.cut 0 .Y [0, 6]) (.kid (.cut 0 .Y [21, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [8, 0]) .done))))))))
    (.split 0 16 1 0 (.kid (.cut 0 .X [0, 3]) (.kid (.cut 0 .X [4, 0]) (.kid (.cut 0 .Y [0, 5]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 6]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 2]) (.kid (.cut 0 .X [3, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 5]) (.kid (.cut 0 .Z [6, 0]) .done))))))))⟩

def c2 : Cert := ⟨[⟨2, 0, .X, 0⟩, ⟨0, 2, .X, 0⟩, ⟨0, 2, .Y, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨1, 0, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 0, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨0, 3, .X, 0⟩, ⟨0, 3, .Y, -20000⟩, ⟨3, 0, .Z, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨3, 2, .Y, 10000⟩],
  [[13], [3, 10], [16], [6], [4], [10, 13], [3], [15], [1], [2], [7], [3, 11], [0, 14], [9], [8], [5], [12, 5], [0], [12]],
  (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨1, 0, .Z, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨0, 2, .Z, 0⟩ (.turn ⟨2, 0, .Y, -10000⟩ (.turn ⟨2, 0, .Z, 0⟩ (.turn ⟨3, 0, .X, 0⟩ (.turn ⟨0, 3, .Z, 0⟩ (.turn ⟨3, 0, .Z, 0⟩ (.turn ⟨1, 2, .X, 0⟩ (.turn ⟨1, 3, .X, 0⟩ (.turn ⟨3, 2, .Y, 10000⟩ (.turn ⟨2, 0, .X, 0⟩ (.turn ⟨1, 3, .Y, -20000⟩ (.turn ⟨1, 0, .Y, 0⟩ (.turn ⟨0, 2, .Y, 0⟩ (.enter 2 [.kept [16], .kept [15], .kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 10 2 1 (.kid (.cut 0 .X [0, 18]) (.kid (.cut 0 .X [19, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 22]) (.kid (.cut 0 .X [23, 0]) (.kid (.cut 0 .Y [0, 24]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 25]) (.kid (.cut 0 .Z [26, 0]) .done))))))))
    (.split 1 5 3 6 (.kid (.cut 0 .X [22, 0, 26]) (.kid (.cut 0 .X [27, 0, 21]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [28, 0, 23]) (.kid (.cut 0 .Z [25, 0, 29]) (.kid (.cut 0 .Z [30, 0, 24]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [21, 0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.split 0 4 2 0 (.kid (.cut 0 .X [0, 16]) (.kid (.split 0 22 2 0 (.kid (.cut 0 .X [0, 17]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 32]) (.kid (.split 0 1 3 7 (.kid (.cut 0 .X [0, 28]) (.kid (.cut 0 .X [29, 0]) (.kid (.split 2 3 3 0 (.kid (.wall 0 [0, 11]) (.kid (.cut 0 .X [30, 0, 19]) (.kid (.cut 0 .Y [21, 0, 35]) (.kid (.enter 0 [.kept [4], .kept [1], .kept [2, 18], .kept [0], .kept [10], .kept [12], .kept [9, 16], .kept [17], .kept [11], .kept [3], .kept [5], .kept [15], .kept [7], .kept [14]]) (.kid (.cut 0 .Z [23, 0, 32]) (.kid (.cut 0 .Z [33, 0, 22]) .done))))))) (.kid (.cut 0 .Y [30, 0]) (.kid (.cut 0 .Z [0, 31]) (.kid (.cut 0 .Z [32, 0]) .done))))))) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))) (.kid (.cut 0 .Y [0, 31]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [20, 0]) .done))))))) (.kid (.cut 0 .Z [0, 23]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 2 3 3 2 (.kid (.cut 0 .X [15, 0, 24]) (.kid (.cut 0 .X [25, 0, 14]) (.kid (.cut 0 .Y [16, 0, 30]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [18, 0, 27]) (.kid (.cut 0 .Z [28, 0, 17]) .done))))))))
    (.split 0 9 3 1 (.kid (.split 0 22 2 0 (.kid (.cut 0 .X [0, 14]) (.kid (.wall 0 [3, 0, 1]) (.kid (.cut 0 .Y [0, 29]) (.kid (.split 1 8 3 7 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [26, 0, 20]) (.kid (.cut 0 .Y [32, 0, 33, 1]) (.kid (.cut 0 .Y [27, 0, 22]) (.kid (.cut 0 .Z [24, 0, 28]) (.kid (.cut 0 .Z [29, 0, 23]) .done))))))) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [18, 0]) .done))))))) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 29]) (.kid (.cut 0 .Y [25, 0]) (.kid (.cut 0 .Z [0, 26]) (.kid (.cut 0 .Z [27, 0]) .done))))))))
    (.split 0 2 2 0 (.kid (.split 1 2 2 4 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [14, 0, 18]) (.kid (.cut 0 .Y [30, 0, 28]) (.kid (.split 1 8 3 7 (.kid (.wall 0 [0, 6, 2]) (.kid (.cut 0 .X [25, 0, 19]) (.kid (.cut 0 .Y [31, 0, 32, 1, 21]) (.kid (.cut 0 .Y [26, 0, 21]) (.kid (.cut 0 .Z [23, 0, 27]) (.kid (.cut 0 .Z [28, 0, 22]) .done))))))) (.kid (.cut 0 .Z [22, 0, 16]) (.kid (.cut 0 .Z [17, 0, 21]) .done))))))) (.kid (.cut 0 .X [13, 0]) (.kid (.cut 0 .Y [0, 27]) (.kid (.cut 0 .Y [14, 0]) (.kid (.cut 0 .Z [0, 15]) (.kid (.cut 0 .Z [16, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 16]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.split 0 6 3 0 (.kid (.cut 0 .X [0, 22]) (.kid (.cut 0 .X [23, 0]) (.kid (.cut 0 .Y [0, 28]) (.kid (.cut 0 .Y [24, 0]) (.kid (.cut 0 .Z [0, 25]) (.kid (.split 0 9 3 1 (.kid (.split 0 29 3 3 (.kid (.cut 0 .X [0, 24]) (.kid (.cut 0 .X [25, 0]) (.kid (.split 0 22 2 0 (.kid (.cut 0 .X [0, 15]) (.kid (.split 1 2 2 4 (.kid (.split 2 3 3 2 (.kid (.cut 0 .X [18, 0, 27]) (.kid (.cut 0 .X [28, 0, 17]) (.kid (.cut 0 .Y [19, 0, 33]) (.kid (.enter 3 [.kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0], .kept [11, 16], .kept [8], .kept [9], .kept [13], .kept [10], .kept [14], .kept [15, 12]]) (.kid (.cut 0 .Z [21, 0, 30]) (.kid (.cut 0 .Z [31, 0, 20]) .done))))))) (.kid (.cut 0 .X [17, 0, 21]) (.kid (.cut 0 .Y [33, 0, 31]) (.kid (.cut 0 .Y [2, 34, 0, 23]) (.kid (.cut 0 .Z [25, 0, 19]) (.kid (.cut 0 .Z [20, 0, 24]) .done))))))) (.kid (.cut 0 .Y [0, 30]) (.kid (.cut 0 .Y [1, 33, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.cut 0 .Z [19, 0]) .done))))))) (.kid (.cut 0 .Y [26, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.wall 0 [0]) .done))))))) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 29]) (.kid (.cut 0 .Y [25, 0]) (.kid (.cut 0 .Z [0, 26]) (.kid (.cut 0 .Z [27, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 2 3 1 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [21, 0]) (.kid (.cut 0 .Y [0, 26]) (.kid (.cut 0 .Y [22, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 0 0 3 0 (.kid (.cut 0 .X [0, 19]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 25]) (.kid (.cut 0 .Y [21, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 0 10 2 0 (.kid (.cut 0 .X [0, 8]) (.kid (.cut 0 .X [9, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [10, 0]) (.kid (.cut 0 .Z [0, 11]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 7 2 0 (.kid (.cut 0 .X [0, 7]) (.kid (.cut 0 .X [8, 0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 10]) (.kid (.cut 0 .Z [11, 0]) .done))))))))
    (.split 0 5 2 0 (.kid (.cut 0 .X [0, 6]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [8, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [10, 0]) .done))))))))
    (.split 0 26 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [11, 0]) (.kid (.cut 0 .Y [0, 12]) (.kid (.cut 0 .Y [22, 0]) (.kid (.cut 0 .Z [0, 13]) (.kid (.cut 0 .Z [14, 0]) .done))))))))
    (.split 0 24 1 1 (.kid (.cut 0 .X [0, 9]) (.kid (.cut 0 .X [10, 0]) (.kid (.cut 0 .Y [0, 11]) (.kid (.cut 0 .Y [21, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [13, 0]) .done))))))))
    (.split 0 16 1 0 (.kid (.cut 0 .X [0, 8]) (.kid (.cut 0 .X [9, 0]) (.kid (.cut 0 .Y [0, 10]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 11]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 7]) (.kid (.cut 0 .X [8, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 10]) (.kid (.cut 0 .Z [11, 0]) .done))))))))⟩

def c3 : Cert := ⟨[⟨0, 1, .X, 0⟩, ⟨2, 0, .X, 0⟩, ⟨0, 2, .X, 0⟩, ⟨1, 0, .X, 0⟩, ⟨0, 1, .Y, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨0, 2, .Y, 10000⟩, ⟨1, 0, .Y, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨3, 0, .Z, -20000⟩, ⟨0, 3, .Z, 0⟩, ⟨0, 3, .X, 0⟩],
  [[10], [4], [10, 5], [5, 4], [3, 6, 7], [7, 0], [3, 6], [0], [12, 13], [13, 11], [12], [11], [9], [6, 7, 0], [3], [1], [8], [2]],
  (.turn ⟨1, 0, .Y, 0⟩ (.turn ⟨3, 0, .Z, -20000⟩ (.turn ⟨0, 3, .X, 0⟩ (.turn ⟨0, 3, .Y, 0⟩ (.turn ⟨2, 0, .X, 0⟩ (.turn ⟨1, 2, .X, 0⟩ (.turn ⟨3, 2, .Y, 10000⟩ (.turn ⟨2, 1, .Y, -10000⟩ (.turn ⟨0, 3, .Z, 0⟩ (.turn ⟨3, 0, .X, 0⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨2, 0, .Z, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨1, 2, .Z, 0⟩ (.enter 3 [.kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 1 1 2 4 (.kid (.cut 0 .X [15, 0, 16]) (.kid (.cut 0 .X [17, 0, 18]) (.kid (.cut 0 .Y [19, 0, 20]) (.kid (.cut 0 .Y [21, 0, 22]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [23, 0, 24]) .done))))))))
    (.split 0 24 1 1 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [14, 0]) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [18, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 0 10 2 0 (.kid (.cut 0 .X [0, 14]) (.kid (.cut 0 .X [15, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 26 1 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [12, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [16, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 0 3 0 (.kid (.cut 0 .X [0, 23]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 24]) (.kid (.cut 0 .Y [25, 0]) (.kid (.cut 0 .Z [0, 26]) (.kid (.cut 0 .Z [27, 0]) .done))))))))
    (.split 0 2 3 1 (.kid (.cut 0 .X [0, 22]) (.kid (.cut 0 .X [27, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [24, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [26, 0]) .done))))))))
    (.split 1 1 2 2 (.kid (.cut 0 .X [9, 0, 10]) (.kid (.cut 0 .X [11, 0, 12]) (.kid (.cut 0 .Y [13, 0, 14]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [19, 0, 20]) (.kid (.cut 0 .Z [17, 0, 18]) .done))))))))
    (.split 2 3 3 2 (.kid (.cut 0 .X [10, 0, 20]) (.kid (.cut 0 .X [25, 0, 9]) (.kid (.cut 0 .Y [14, 0, 21]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [16, 0, 23]) (.kid (.cut 0 .Z [24, 0, 19]) .done))))))))
    (.split 1 2 2 4 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [9, 0, 10]) (.kid (.cut 0 .Y [11, 0, 12]) (.kid (.cut 0 .Y [13, 0, 14]) (.kid (.cut 0 .Z [17, 0, 18]) (.kid (.cut 0 .Z [15, 0, 16]) .done))))))))
    (.split 0 22 2 0 (.kid (.cut 0 .X [0, 7]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 11]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [14, 0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 8]) (.kid (.cut 0 .X [5, 0]) (.kid (.split 0 16 1 0 (.kid (.cut 0 .X [0, 9]) (.kid (.cut 0 .X [6, 0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.cut 0 .Y [10, 0]) (.kid (.cut 0 .Z [0, 15]) (.kid (.split 0 24 1 1 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [11, 0]) (.kid (.split 0 26 1 1 (.kid (.split 0 5 2 0 (.kid (.cut 0 .X [0, 10]) (.kid (.cut 0 .X [11, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.split 0 7 2 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [12, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.split 0 10 2 0 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [13, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [17, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.split 0 10 2 1 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [14, 0]) (.kid (.split 0 22 2 0 (.kid (.cut 0 .X [0, 14]) (.kid (.split 0 0 3 0 (.kid (.cut 0 .X [0, 26]) (.kid (.split 0 1 3 7 (.kid (.cut 0 .X [0, 27]) (.kid (.cut 0 .X [32, 0]) (.kid (.split 0 2 3 1 (.kid (.cut 0 .X [0, 28]) (.kid (.cut 0 .X [33, 0]) (.kid (.cut 0 .Y [0, 29]) (.kid (.cut 0 .Y [30, 0]) (.kid (.split 0 29 3 3 (.kid (.cut 0 .X [0, 29]) (.kid (.cut 0 .X [34, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [31, 0]) (.kid (.cut 0 .Z [0, 32]) (.kid (.split 1 2 2 4 (.kid (.split 2 3 3 2 (.kid (.cut 0 .X [21, 0, 31]) (.kid (.cut 0 .X [36, 0, 20]) (.kid (.cut 0 .Y [25, 0, 32]) (.kid (.enter 2 [.kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [5], .kept [3], .kept [2], .kept [1], .kept [1, 6, 16], .kept [0], .kept [6], .kept [18, 4], .kept [18], .kept [7]]) (.kid (.cut 0 .Z [27, 0, 2]) (.kid (.cut 0 .Z [35, 0, 30]) .done))))))) (.kid (.cut 0 .X [20, 0, 21]) (.kid (.cut 0 .Y [22, 0, 23]) (.kid (.cut 0 .Y [24, 0, 25]) (.kid (.cut 0 .Z [28, 0, 29]) (.kid (.cut 0 .Z [26, 0, 27]) .done))))))) .done))))))) (.kid (.cut 0 .Z [32, 0]) .done))))))) (.kid (.cut 0 .Y [29, 0]) (.kid (.cut 0 .Z [0, 30]) (.kid (.cut 0 .Z [31, 0]) .done))))))) (.kid (.cut 0 .Y [0, 27]) (.kid (.cut 0 .Y [28, 0]) (.kid (.cut 0 .Z [0, 29]) (.kid (.cut 0 .Z [30, 0]) .done))))))) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.cut 0 .Z [21, 0]) .done))))))) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.cut 0 .Z [20, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [18, 0]) .done))))))) (.kid (.cut 0 .Z [17, 0]) .done))))))) (.kid (.cut 0 .X [8, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [18, 0]) .done))))))) (.kid (.cut 0 .Z [17, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Y [9, 0]) (.kid (.cut 0 .Z [0, 14]) (.kid (.cut 0 .Z [15, 0]) .done))))))))
    (.split 0 9 3 1 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [21, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 6 3 0 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [20, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [17, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 5]) (.kid (.cut 0 .X [2, 0]) (.kid (.cut 0 .Y [0, 9]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 11]) (.kid (.cut 0 .Z [12, 0]) .done))))))))⟩

theorem shut : closedAll parts [] rooms rooms [c0, c1, c2, c3] = true := by
  by_kernel

theorem legal : legalAll parts [] rooms [
  ([[⟨some (0, [11]), some (0, [12, 8]), some (0, [1, 3, 2]), some (0, [0]), some (0, [4, 6]), some (0, [7])⟩, ⟨some (0, [10]), some (-40000, [9]), some (0, [1, 3]), some (0, [2, 0]), some (0, [13]), some (0, [5])⟩, ⟨some (0, [11, 12]), some (0, [8]), some (-20000, [1]), some (20000, [3, 2, 0]), some (0, [4]), some (0, [6, 7])⟩], [⟨none, none, some (0, [0, 1, 3]), some (0, [2]), none, some (0, [5, 4, 6])⟩, ⟨some (0, [12]), some (0, [8, 11]), some (-20000, [0, 1]), none, some (0, [7, 4]), some (0, [6])⟩], [⟨none, some (0, [8, 10]), none, some (20000, [3]), some (0, [5, 4]), none⟩], []], []),
  ([[⟨some (0, [3]), some (0, [11, 8]), some (0, [0]), some (0, [15]), some (0, [2]), some (0, [1])⟩, ⟨some (40000, [12]), some (-40000, [4]), some (0, [0, 14, 13]), some (-10000, [6]), some (0, [5]), some (0, [7])⟩, ⟨some (0, [3, 11]), some (0, [8]), some (-20000, [0, 14]), some (10000, [13, 6]), some (0, [9]), some (0, [10])⟩], [⟨some (40000, [11, 8, 12]), some (-40000, [4, 3]), some (0, [14, 13]), some (-10000, [6, 0]), some (0, [1, 5]), some (0, [7, 2])⟩, ⟨some (0, [11]), some (0, [8, 3]), some (-20000, [14]), none, some (0, [1, 9]), some (0, [10, 2])⟩], [⟨none, some (40000, [8, 12]), none, some (20000, [13]), some (0, [7, 9]), none⟩], []], []),
  ([[⟨some (0, [3]), some (0, [10, 13]), some (0, [0]), some (0, [15]), some (0, [2]), some (0, [1])⟩, ⟨some (0, [3, 10]), some (0, [13]), some (0, [16]), some (-10000, [5]), some (0, [4]), some (0, [6])⟩, ⟨some (0, [3, 11]), some (0, [7]), some (-20000, [0, 14]), some (0, [12, 5]), some (0, [8]), some (0, [9])⟩], [⟨some (0, [10]), some (0, [13, 3]), some (0, [15, 16]), some (-10000, [5, 0]), some (0, [1, 4]), some (0, [6, 2])⟩, ⟨some (0, [11]), some (0, [7, 3]), some (-20000, [14]), none, some (0, [1, 8]), some (0, [9, 2])⟩], [⟨some (0, [13, 3, 11]), some (0, [7, 3, 10]), none, some (10000, [12]), some (0, [6, 8]), none⟩], []], []),
  ([[⟨some (0, [10]), some (0, [5, 4]), some (0, [3, 6, 7]), some (0, [0]), some (0, [12]), some (0, [13, 11])⟩, ⟨some (0, [10, 5]), some (0, [4]), some (10000, [3, 6]), some (-10000, [7, 0]), some (0, [12, 13]), some (0, [11])⟩, ⟨some (0, [2]), some (0, [9]), some (0, [3]), some (0, [6, 7, 0]), some (0, [8]), some (-20000, [1])⟩], [⟨some (0, [5]), some (0, [4, 10]), some (10000, [0, 3, 6]), some (-10000, [7]), some (0, [13]), some (0, [11, 12])⟩, ⟨none, none, some (0, [0, 3]), none, none, none⟩], [⟨some (0, [4, 2]), some (0, [9, 10, 5]), none, some (10000, [6]), some (0, [11, 8]), none⟩], []], [])] = true := by
  by_kernel

theorem join : joined parts start [[⟨1, 0, .Y, 0⟩, ⟨0, 3, .Y, -20000⟩, ⟨2, 1, .Y, 0⟩, ⟨3, 2, .Y, 20000⟩, ⟨0, 3, .Z, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨3, 1, .Z, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨3, 0, .X, 0⟩, ⟨2, 0, .X, -40000⟩, ⟨0, 2, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 3, .X, 0⟩, ⟨0, 2, .Z, 0⟩]] (rooms.drop 1) [
  (0, [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨40000, 0, 0⟩, ⟨0, -20000, 0⟩]),
  (1, [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, -20000, 0⟩]),
  (0, [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 0⟩])] = true := by
  by_kernel

/-- **The map.** A motion leads from the start to the arrangement `b` exactly when `b` lies in one of the
rooms and part 0 is where it was. -/
theorem map (b : Place Real) : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ↔
    (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b :=
  exact_map (closedAll_sound shut) (legalAll_sound legal) (by by_kernel) join b

/-- For every room the later rooms that touch it. -/
def near : List (List Nat) :=
  [[1, 2], [], [3], []]

theorem touching : touchRows parts start 0 rooms near [
  [.touch [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨40000, 0, 0⟩, ⟨0, -20000, 0⟩], .touch [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, -20000, 0⟩], .apart 0 .Y [17, 3, 2, 0]],
  [.apart 0 .X [12, 29], .apart 0 .X [12, 20]],
  [.touch [⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 0⟩]],
  []] = true := by
  by_kernel

/-- **The graph of the map.** Two rooms have an arrangement in common exactly when `near` says so. -/
theorem map_graph {m n : Nat} {r q : List Link} {nb : List Nat} (mn : m < n) (hr : rooms.get? m = some r)
    (hq : rooms.get? n = some q) (hn : near.get? m = some nb) :
    (∃ b : Place Real, (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ In r b ∧ In q b) ↔ n ∈ nb := by
  have h := graph (T := Real) rooms 0 near _ touching m n r q nb mn hr hq hn
  rwa [Nat.zero_add] at h

/-- The goal: part `i` shifted by `g` is not ahead of part `j`, for every `⟨i, j, x, g⟩`. -/
def goal : List Link := [⟨0, 1, .X, 7500⟩, ⟨1, 0, .X, -12500⟩, ⟨0, 1, .Y, -2500⟩, ⟨1, 0, .Y, -2500⟩, ⟨0, 1, .Z, -2500⟩, ⟨1, 0, .Z, -2500⟩]

theorem miss : missAll goal rooms [
  (0, .X, [0, 18, 14]), (0, .X, [0, 17, 14]), (0, .X, [0, 16, 19]), (0, .X, [0, 11, 10])] = true := by
  by_kernel

/-- **The goal can never be reached.** -/
theorem impossible : ¬ ∃ b, Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ∧ In goal b := fun ⟨_, g, h⟩ =>
  never (closedAll_sound shut) (missAll_sound miss) g ⟨_, .head _, within_marks (by by_kernel)⟩ h

#print axioms map
#print axioms map_graph
#print axioms impossible

end UniversalBox1Stuck
