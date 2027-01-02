-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxPuzzleCheck

/-!
plates_rods_1.

Plates and rods. Rules [[(0, True), (1, True)]]. Allowed positions ['01', '10', '11'].

The start can reach 4 rooms and nothing else, by continuous sliding of all parts at once. A room is a set of
arrangements given by differences of shifts.
The file also says which rooms touch, 4 pairs.
The goal can be reached.
-/

namespace PlatesRods1

open BoxPuzzle GridMotion GridMotion.Line

/-- part 0 is Box; part 1 is Plate 0; part 2 is Plate 1; part 3 is Rod 0. Sizes are in um. -/
def parts : List Part := [
  ⟨true, [
    ⟨-40000, -30000, 60000, 110000, 100000, 80000⟩,
    ⟨-40000, -30000, -30000, 110000, 100000, -10000⟩,
    ⟨-40000, 60000, 20000, 110000, 100000, 80000⟩,
    ⟨-40000, -30000, 20000, 110000, 10000, 80000⟩,
    ⟨90000, -30000, -30000, 110000, 100000, 80000⟩,
    ⟨-40000, -30000, -30000, -20000, 100000, 80000⟩,
    ⟨-40000, 80000, -30000, 110000, 100000, 80000⟩,
    ⟨-40000, -30000, -30000, 110000, -10000, 80000⟩,
    ⟨-40000, 30000, 20000, 110000, 40000, 80000⟩,
    ⟨-40000, 60000, -30000, 20000, 100000, 80000⟩,
    ⟨-40000, -30000, -30000, 20000, 10000, 80000⟩,
    ⟨-40000, 30000, 50000, 110000, 100000, 80000⟩,
    ⟨60000, 60000, -30000, 110000, 100000, 80000⟩,
    ⟨60000, -30000, -30000, 110000, 10000, 80000⟩,
    ⟨-40000, -30000, -30000, -10000, 40000, 80000⟩,
    ⟨40000, 30000, -30000, 110000, 40000, 80000⟩,
    ⟨-40000, 30000, -30000, 20000, 40000, 80000⟩,
    ⟨-40000, 60000, -30000, 110000, 100000, 0⟩,
    ⟨-40000, -30000, -30000, 110000, 10000, 0⟩,
    ⟨40000, 60000, -30000, 110000, 70000, 80000⟩,
    ⟨40000, 0, -30000, 110000, 10000, 80000⟩,
    ⟨-40000, 30000, -30000, 110000, 40000, 0⟩]⟩,
  ⟨false, [
    ⟨-10000, 10000, 20000, 90000, 20000, 60000⟩,
    ⟨-10000, 10000, -10000, 90000, 20000, 0⟩,
    ⟨60000, 10000, -10000, 90000, 20000, 60000⟩,
    ⟨-10000, 10000, -10000, 10000, 20000, 60000⟩,
    ⟨50000, 10000, 10000, 90000, 20000, 60000⟩]⟩,
  ⟨false, [
    ⟨-20000, 40000, 20000, 90000, 50000, 50000⟩,
    ⟨-20000, 40000, -10000, 90000, 50000, 0⟩,
    ⟨60000, 40000, -10000, 90000, 50000, 50000⟩,
    ⟨-20000, 40000, -10000, 0, 50000, 50000⟩,
    ⟨50000, 40000, -10000, 90000, 50000, 10000⟩]⟩,
  ⟨false, [
    ⟨20000, -10000, 0, 30000, 80000, 10000⟩,
    ⟨0, 40000, 0, 50000, 50000, 10000⟩,
    ⟨0, 10000, 0, 50000, 20000, 10000⟩,
    ⟨20000, 70000, 0, 50000, 80000, 10000⟩,
    ⟨20000, -10000, 0, 50000, 0, 10000⟩]⟩]

/-- The shift of every part at the start. -/
def start : Stop := [⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩]

/-- The rooms, each given by its walls. A wall `⟨i, j, x, g⟩` says that the shift of part `i` plus `g` is
at most the shift of part `j` along the axis. -/
def rooms : List (List Link) := [
  [⟨0, 2, .Y, 0⟩, ⟨1, 0, .Y, -10000⟩, ⟨3, 1, .Y, 10000⟩, ⟨0, 3, .Y, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨3, 0, .Z, -10000⟩, ⟨0, 3, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨3, 2, .X, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨2, 0, .X, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .X, 0⟩, ⟨1, 0, .Z, 0⟩],
  [⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .X, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨2, 0, .X, 0⟩, ⟨0, 2, .X, 0⟩, ⟨3, 0, .X, -10000⟩, ⟨3, 2, .Y, 10000⟩, ⟨0, 3, .Y, 0⟩, ⟨1, 0, .Y, -10000⟩, ⟨3, 1, .Y, 10000⟩, ⟨2, 0, .Y, -10000⟩, ⟨3, 0, .Z, -10000⟩, ⟨2, 3, .Z, 0⟩, ⟨0, 3, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨2, 0, .Z, 0⟩],
  [⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .X, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨2, 0, .X, 0⟩, ⟨0, 2, .X, 0⟩, ⟨3, 0, .X, -10000⟩, ⟨2, 3, .Z, 10000⟩, ⟨3, 0, .Z, -10000⟩, ⟨1, 0, .Y, -10000⟩, ⟨0, 2, .Y, 0⟩, ⟨0, 3, .X, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨0, 1, .X, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨3, 1, .Y, 10000⟩],
  [⟨0, 1, .Y, 0⟩, ⟨0, 1, .X, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨2, 0, .Z, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨1, 3, .X, 10000⟩, ⟨3, 1, .Z, 0⟩, ⟨3, 0, .X, -10000⟩, ⟨3, 2, .Y, 10000⟩, ⟨0, 3, .Y, 0⟩, ⟨1, 0, .Y, -10000⟩, ⟨0, 2, .X, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨2, 0, .X, 0⟩]]

def c0 : Cert := ⟨[⟨1, 0, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 0, .Y, -10000⟩, ⟨0, 1, .Y, 10000⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨2, 0, .X, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨0, 2, .Y, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨0, 2, .X, 0⟩, ⟨3, 0, .X, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨3, 0, .Z, -10000⟩, ⟨0, 3, .X, 0⟩],
  [[14], [7], [1], [3, 2], [15], [13], [12], [4], [0], [9], [11], [6, 10], [10, 12], [2, 1], [8], [3], [5], [6]],
  (.turn ⟨0, 2, .Y, 0⟩ (.turn ⟨1, 0, .Y, -10000⟩ (.turn ⟨3, 1, .Y, 10000⟩ (.turn ⟨0, 3, .Y, 0⟩ (.turn ⟨2, 0, .Y, -10000⟩ (.turn ⟨3, 0, .Z, -10000⟩ (.turn ⟨0, 3, .X, 0⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨0, 3, .Z, 0⟩ (.turn ⟨2, 0, .Z, 0⟩ (.turn ⟨3, 2, .X, 0⟩ (.turn ⟨0, 2, .Z, 0⟩ (.turn ⟨2, 0, .X, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨1, 0, .X, 0⟩ (.turn ⟨1, 0, .Z, 0⟩ (.enter 0 [.kept [15], .kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 16]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))))
    (.split 0 1 1 1 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 4 2 0 (.kid (.cut 0 .X [0, 20]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [22, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 0 1 2 1 (.kid (.cut 0 .X [0, 19]) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.cut 0 .Y [21, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [13, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 16]) (.kid (.split 0 1 1 1 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [14, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [16, 0]) (.kid (.split 0 4 1 0 (.kid (.cut 0 .X [0, 14]) (.kid (.split 0 1 2 1 (.kid (.cut 0 .X [0, 21]) (.kid (.cut 0 .X [26, 0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.cut 0 .Y [23, 0]) (.kid (.split 0 4 2 0 (.kid (.cut 0 .X [0, 22]) (.kid (.split 0 5 2 0 (.kid (.split 0 15 3 0 (.kid (.cut 0 .X [0, 30]) (.kid (.split 2 4 3 1 (.kid (.cut 0 .X [30, 0, 31]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [27, 0, 32]) (.kid (.enter 1 [.kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0], .kept [15], .kept [17], .kept [16], .kept [14], .kept [13], .kept [9, 10], .kept [12], .kept [11], .kept [9]]) (.kid (.enter 2 [.kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0], .kept [13], .kept [17], .kept [18], .kept [12], .kept [14], .kept [11], .kept [15], .kept [16]]) (.kid (.cut 0 .Z [33, 0, 28]) .done))))))) (.kid (.cut 0 .Y [0, 31]) (.kid (.cut 0 .Y [33, 0]) (.kid (.cut 0 .Z [0, 34]) (.kid (.cut 0 .Z [32, 0]) .done))))))) (.kid (.cut 0 .X [28, 0]) (.kid (.cut 0 .Y [0, 24]) (.kid (.cut 0 .Y [25, 0]) (.kid (.cut 0 .Z [0, 26]) (.kid (.cut 0 .Z [27, 0]) .done))))))) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [24, 0]) (.kid (.cut 0 .Z [0, 25]) (.kid (.cut 0 .Z [26, 0]) .done))))))) (.kid (.cut 0 .Z [25, 0]) .done))))))) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [17, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.cut 0 .Z [19, 0]) .done))))))) (.kid (.cut 0 .Z [18, 0]) .done))))))) .done))))))))
    (.split 0 11 2 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [22, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 17 3 0 (.kid (.cut 0 .X [0, 22]) (.kid (.cut 0 .X [27, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [25, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 0 14 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [10, 0]) (.kid (.cut 0 .Y [0, 11]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 13]) (.kid (.cut 0 .Z [14, 0]) .done))))))))
    (.split 0 9 3 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [25, 0]) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [23, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 2 3 0 (.kid (.cut 0 .X [0, 19]) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.cut 0 .Y [22, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 2 2 0 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 15]) (.kid (.cut 0 .Z [16, 0]) .done))))))))
    (.split 0 7 3 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [22, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [19, 0]) .done))))))))
    (.split 1 3 3 2 (.kid (.cut 0 .X [5, 0, 16]) (.kid (.cut 0 .X [21, 0, 4]) (.kid (.cut 0 .Y [7, 0, 17]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [9, 0, 20]) (.kid (.cut 0 .Z [18, 0, 8]) .done))))))))
    (.split 0 8 1 0 (.kid (.cut 0 .X [0, 3]) (.kid (.cut 0 .X [4, 0]) (.kid (.cut 0 .Y [0, 5]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 7]) (.kid (.cut 0 .Z [8, 0]) .done))))))))
    (.split 0 8 2 0 (.kid (.cut 0 .X [0, 8]) (.kid (.cut 0 .X [13, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [10, 0]) (.kid (.cut 0 .Z [0, 11]) (.kid (.cut 0 .Z [12, 0]) .done))))))))⟩

def c1 : Cert := ⟨[⟨2, 0, .X, 0⟩, ⟨0, 2, .X, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨0, 2, .Y, 10000⟩, ⟨2, 0, .Z, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 0, .Y, -10000⟩, ⟨0, 1, .Y, 10000⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨0, 3, .X, 0⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨3, 0, .Z, -10000⟩, ⟨0, 3, .Z, 0⟩, ⟨3, 0, .X, -10000⟩, ⟨0, 2, .Z, 0⟩, ⟨1, 0, .X, 0⟩],
  [[4], [5], [11], [8, 7], [16], [15], [9], [8, 10], [0], [1], [14], [7, 11], [8], [12], [3, 13], [6], [3], [2]],
  (.turn ⟨1, 0, .Z, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨1, 0, .X, 0⟩ (.turn ⟨0, 2, .Z, 0⟩ (.turn ⟨2, 0, .X, 0⟩ (.turn ⟨0, 2, .X, 0⟩ (.turn ⟨3, 0, .X, -10000⟩ (.turn ⟨3, 2, .Y, 10000⟩ (.turn ⟨0, 3, .Y, 0⟩ (.turn ⟨1, 0, .Y, -10000⟩ (.turn ⟨3, 1, .Y, 10000⟩ (.turn ⟨2, 0, .Y, -10000⟩ (.turn ⟨3, 0, .Z, -10000⟩ (.turn ⟨2, 3, .Z, 0⟩ (.turn ⟨0, 3, .X, 0⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨2, 0, .Z, 0⟩ (.enter 1 [.kept [16], .kept [15], .kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 11 2 0 (.kid (.cut 0 .X [0, 18]) (.kid (.cut 0 .X [19, 0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.cut 0 .Y [21, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 14 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [22, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [24, 0]) (.kid (.cut 0 .Z [0, 25]) (.kid (.cut 0 .Z [26, 0]) .done))))))))
    (.split 0 9 3 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [26, 0]) (.kid (.cut 0 .Y [0, 27]) (.kid (.cut 0 .Y [28, 0]) (.kid (.cut 0 .Z [0, 29]) (.kid (.cut 0 .Z [30, 0]) .done))))))))
    (.split 2 1 3 0 (.kid (.cut 0 .X [16, 0, 30]) (.kid (.cut 0 .X [25, 0, 15]) (.kid (.cut 0 .Y [18, 0, 26]) (.kid (.cut 0 .Y [27, 0, 17]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [29, 0, 19]) .done))))))))
    (.split 0 2 3 0 (.kid (.cut 0 .X [0, 29]) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 25]) (.kid (.cut 0 .Y [26, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 2 2 0 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [14, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [29, 0]) .done))))))))
    (.split 0 3 1 0 (.kid (.cut 0 .X [0, 29]) (.kid (.cut 0 .X [17, 0]) (.kid (.split 0 14 1 0 (.kid (.split 0 2 2 0 (.kid (.cut 0 .X [0, 14]) (.kid (.cut 0 .X [15, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.split 0 11 2 0 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.split 0 17 3 0 (.kid (.cut 0 .X [0, 31]) (.kid (.cut 0 .X [26, 0]) (.kid (.cut 0 .Y [0, 27]) (.kid (.cut 0 .Y [28, 0]) (.kid (.split 1 3 3 2 (.kid (.split 1 4 3 2 (.kid (.cut 0 .X [23, 0, 33]) (.kid (.cut 0 .X [23, 1, 0, 35]) (.kid (.cut 0 .Y [25, 0, 29]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [27, 0, 31]) (.kid (.enter 3 [.kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0], .kept [11], .kept [10], .kept [9], .kept [8], .kept [12], .kept [17], .kept [14], .kept [13]]) .done))))))) (.kid (.cut 0 .X [27, 0, 34]) (.kid (.cut 0 .Y [24, 0, 28]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [26, 0, 30]) (.kid (.cut 0 .Z [31, 0, 25]) .done))))))) (.kid (.cut 0 .Z [30, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Z [0, 18]) (.kid (.cut 0 .Z [30, 0]) .done))))))) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))))
    (.split 0 8 1 0 (.kid (.cut 0 .X [0, 28]) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 7 3 0 (.kid (.cut 0 .X [0, 25]) (.kid (.cut 0 .X [20, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [22, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.cut 0 .Z [24, 0]) .done))))))))
    (.split 0 8 1 0 (.kid (.cut 0 .X [0, 26]) (.kid (.cut 0 .X [14, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.split 0 14 1 0 (.kid (.split 0 2 2 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [12, 0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.split 0 8 2 0 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [13, 0]) (.kid (.split 0 11 2 0 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [14, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [16, 0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.split 0 2 3 0 (.kid (.cut 0 .X [0, 29]) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 25]) (.kid (.cut 0 .Y [26, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.split 0 7 3 0 (.kid (.cut 0 .X [0, 30]) (.kid (.cut 0 .X [25, 0]) (.kid (.split 0 9 3 0 (.kid (.split 0 17 3 0 (.kid (.cut 0 .X [0, 32]) (.kid (.cut 0 .X [27, 0]) (.kid (.cut 0 .Y [0, 28]) (.kid (.cut 0 .Y [29, 0]) (.kid (.split 1 3 3 2 (.kid (.split 2 4 3 1 (.kid (.cut 0 .X [20, 0, 34]) (.kid (.cut 0 .X [24, 1, 0, 19]) (.kid (.cut 0 .Y [22, 0, 30]) (.kid (.wall 0 [0]) (.kid (.split 1 4 3 2 (.kid (.cut 0 .X [25, 0, 35]) (.kid (.cut 0 .X [25, 2, 0, 37]) (.kid (.cut 0 .Y [27, 0, 31]) (.kid (.enter 2 [.kept [19], .kept [18], .kept [17], .kept [16], .kept [15], .kept [14], .kept [13], .kept [1], .kept [6], .kept [11], .kept [8], .kept [4], .kept [9], .kept [10], .kept [5], .kept [0]]) (.kid (.cut 0 .Z [29, 0, 33]) (.kid (.cut 0 .Z [36, 1, 0, 28]) .done))))))) (.kid (.cut 0 .Z [33, 0, 23]) .done))))))) (.kid (.cut 0 .X [28, 0, 35]) (.kid (.cut 0 .Y [25, 0, 29]) (.kid (.split 2 4 3 1 (.kid (.cut 0 .X [20, 0, 34]) (.kid (.enter 0 [.kept [7], .kept [10], .kept [1], .kept [4], .kept [8], .kept [5], .kept [3], .kept [9], .kept [2], .kept [6], .kept [0], .kept [15], .kept [14], .kept [17], .kept [16], .kept [18]]) (.kid (.cut 0 .Y [22, 0, 30]) (.kid (.wall 0 [0]) (.kid (.enter 2 [.kept [18], .kept [17], .kept [16], .kept [15], .kept [14], .kept [13], .kept [12], .kept [0], .kept [5], .kept [10], .kept [7], .kept [3], .kept [8], .kept [9], .kept [4], .kept [1]]) (.kid (.cut 0 .Z [33, 0, 23]) .done))))))) (.kid (.cut 0 .Z [27, 0, 31]) (.kid (.cut 0 .Z [32, 0, 26]) .done))))))) (.kid (.cut 0 .Z [31, 0]) .done))))))) (.kid (.cut 0 .X [26, 0]) (.kid (.cut 0 .Y [0, 27]) (.kid (.cut 0 .Y [28, 0]) (.kid (.cut 0 .Z [0, 29]) (.kid (.cut 0 .Z [30, 0]) .done))))))) (.kid (.cut 0 .Y [27, 0]) (.kid (.cut 0 .Z [0, 28]) (.kid (.cut 0 .Z [29, 0]) .done))))))) .done))))))) .done))))))) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 16]) (.kid (.cut 0 .Z [28, 0]) .done))))))) (.kid (.cut 0 .Z [0, 15]) (.kid (.cut 0 .Z [27, 0]) .done))))))) (.kid (.cut 0 .X [15, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [17, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.cut 0 .Z [19, 0]) .done))))))) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [18, 0]) .done))))))))
    (.split 0 15 3 0 (.kid (.cut 0 .X [0, 23]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 5 2 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [8, 0]) (.kid (.cut 0 .Y [0, 9]) (.kid (.cut 0 .Y [10, 0]) (.kid (.cut 0 .Z [0, 11]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 0 4 2 0 (.kid (.cut 0 .X [0, 6]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 8]) (.kid (.cut 0 .Y [9, 0]) (.kid (.cut 0 .Z [0, 10]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 1 2 1 (.kid (.cut 0 .X [0, 5]) (.kid (.cut 0 .X [6, 0]) (.kid (.cut 0 .Y [0, 7]) (.kid (.cut 0 .Y [8, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [21, 0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 21]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 10]) (.kid (.cut 0 .Y [11, 0]) (.kid (.cut 0 .Z [0, 12]) (.kid (.cut 0 .Z [13, 0]) .done))))))))
    (.split 0 1 1 1 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [8, 0]) (.kid (.cut 0 .Y [0, 9]) (.kid (.cut 0 .Y [10, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [12, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 19]) (.kid (.cut 0 .X [7, 0]) (.kid (.cut 0 .Y [0, 8]) (.kid (.cut 0 .Y [9, 0]) (.kid (.cut 0 .Z [0, 10]) (.kid (.wall 0 [0]) .done))))))))⟩

def c2 : Cert := ⟨[⟨0, 1, .X, 0⟩, ⟨3, 0, .X, -10000⟩, ⟨1, 0, .X, 0⟩, ⟨0, 1, .Y, 10000⟩, ⟨3, 0, .Y, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨3, 0, .Z, -10000⟩, ⟨0, 3, .Z, 10000⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 3, .X, 0⟩, ⟨0, 3, .Y, 0⟩, ⟨1, 0, .Y, -10000⟩, ⟨2, 0, .X, 0⟩, ⟨0, 2, .X, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨2, 0, .Z, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨0, 2, .Y, 0⟩],
  [[13], [6], [2], [14, 15], [15, 9], [1], [8], [3, 7], [0], [11], [14], [9], [4], [5], [12], [7, 8], [3], [10]],
  (.turn ⟨1, 0, .Z, 0⟩ (.turn ⟨0, 1, .Z, 0⟩ (.turn ⟨1, 0, .X, 0⟩ (.turn ⟨0, 2, .Z, 0⟩ (.turn ⟨2, 0, .X, 0⟩ (.turn ⟨0, 2, .X, 0⟩ (.turn ⟨3, 0, .X, -10000⟩ (.turn ⟨2, 3, .Z, 10000⟩ (.turn ⟨3, 0, .Z, -10000⟩ (.turn ⟨1, 0, .Y, -10000⟩ (.turn ⟨0, 2, .Y, 0⟩ (.turn ⟨0, 3, .X, 0⟩ (.turn ⟨2, 0, .Y, -10000⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨0, 3, .Y, 0⟩ (.turn ⟨3, 1, .Y, 10000⟩ (.enter 2 [.kept [15], .kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 1 3 3 2 (.kid (.split 1 4 3 2 (.kid (.cut 0 .X [18, 0, 19]) (.kid (.cut 0 .X [18, 1, 0, 20]) (.kid (.cut 0 .Y [21, 0, 22]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [23, 0, 24]) (.kid (.cut 0 .Z [25, 0, 26]) .done))))))) (.kid (.cut 0 .X [26, 0, 19]) (.kid (.cut 0 .Y [20, 0, 21]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [22, 0, 23]) (.kid (.cut 0 .Z [24, 0, 25]) .done))))))))
    (.split 0 7 3 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [25, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [26, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 0 14 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [15, 0]) (.kid (.cut 0 .Y [0, 26]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 23]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 2 2 0 (.kid (.cut 0 .X [0, 26]) (.kid (.cut 0 .X [27, 0]) (.kid (.cut 0 .Y [0, 28]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 29]) (.kid (.cut 0 .Z [30, 0]) .done))))))))
    (.split 0 9 3 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [22, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [23, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 8 2 0 (.kid (.cut 0 .X [0, 24]) (.kid (.cut 0 .X [25, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [29, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.cut 0 .Z [28, 0]) .done))))))))
    (.split 0 8 1 0 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [11, 0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [16, 0]) .done))))))))
    (.split 0 2 3 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [19, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [20, 0]) (.kid (.cut 0 .Z [0, 16]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 8 1 0 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [9, 0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.split 0 14 1 0 (.kid (.split 0 2 2 0 (.kid (.cut 0 .X [0, 23]) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 25]) (.kid (.split 0 8 2 0 (.kid (.cut 0 .X [0, 24]) (.kid (.cut 0 .X [25, 0]) (.kid (.split 0 11 2 0 (.kid (.cut 0 .X [0, 25]) (.kid (.cut 0 .X [26, 0]) (.kid (.cut 0 .Y [0, 27]) (.kid (.cut 0 .Y [30, 0]) (.kid (.cut 0 .Z [0, 28]) (.kid (.split 0 7 3 0 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [23, 0]) (.kid (.split 0 9 3 0 (.kid (.split 0 17 3 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [25, 0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.cut 0 .Y [26, 0]) (.kid (.split 1 3 3 2 (.kid (.split 1 4 3 2 (.kid (.cut 0 .X [18, 0, 19]) (.kid (.cut 0 .X [18, 1, 0, 20]) (.kid (.cut 0 .Y [21, 0, 22]) (.kid (.split 2 4 3 1 (.kid (.cut 0 .X [32, 0, 20]) (.kid (.cut 0 .X [19, 2, 0, 31]) (.kid (.cut 0 .Y [36, 0, 23]) (.kid (.enter 1 [.kept [18], .kept [17], .kept [16], .kept [15], .kept [14], .kept [13], .kept [12], .kept [0], .kept [5], .kept [10], .kept [1], .kept [8], .kept [11, 6], .kept [6, 3], .kept [4], .kept [9], .kept [6]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [26, 0, 34]) .done))))))) (.kid (.cut 0 .Z [23, 0, 24]) (.kid (.cut 0 .Z [25, 0, 26]) .done))))))) (.kid (.cut 0 .X [26, 0, 19]) (.kid (.cut 0 .Y [20, 0, 21]) (.kid (.split 2 4 3 1 (.kid (.cut 0 .X [31, 0, 19]) (.kid (.enter 0 [.kept [6], .kept [9], .kept [1], .kept [4], .kept [7], .kept [10, 5], .kept [3], .kept [8], .kept [2], .kept [5], .kept [0], .kept [14], .kept [13], .kept [16], .kept [15], .kept [17]]) (.kid (.cut 0 .Y [35, 0, 22]) (.kid (.enter 1 [.kept [17], .kept [16], .kept [15], .kept [14], .kept [13], .kept [12], .kept [11], .kept [0], .kept [4], .kept [9], .kept [1], .kept [7], .kept [10, 5], .kept [5, 2], .kept [3], .kept [8], .kept [5]]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [25, 0, 33]) .done))))))) (.kid (.cut 0 .Z [22, 0, 23]) (.kid (.cut 0 .Z [24, 0, 25]) .done))))))) (.kid (.cut 0 .Z [23, 0]) .done))))))) (.kid (.cut 0 .X [24, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [25, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))) (.kid (.cut 0 .Y [24, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))) .done))))))) (.kid (.cut 0 .Y [29, 0]) (.kid (.cut 0 .Z [0, 27]) (.kid (.cut 0 .Z [28, 0]) .done))))))) (.kid (.cut 0 .Z [0, 26]) (.kid (.cut 0 .Z [27, 0]) .done))))))) (.kid (.cut 0 .X [10, 0]) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [13, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.cut 0 .Z [15, 0]) .done))))))) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [14, 0]) .done))))))))
    (.split 0 15 3 0 (.kid (.cut 0 .X [0, 9]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 12]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 14]) (.kid (.cut 0 .Z [15, 0]) .done))))))))
    (.split 0 5 2 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [20, 0]) (.kid (.cut 0 .Y [0, 21]) (.kid (.cut 0 .Y [24, 0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 0 4 2 0 (.kid (.cut 0 .X [0, 18]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.cut 0 .Y [23, 0]) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 1 2 1 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.cut 0 .Y [22, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [21, 0]) .done))))))))
    (.split 0 4 1 0 (.kid (.cut 0 .X [0, 6]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [7, 0]) (.kid (.cut 0 .Z [0, 12]) (.kid (.cut 0 .Z [9, 0]) .done))))))))
    (.split 0 1 1 1 (.kid (.cut 0 .X [0, 5]) (.kid (.cut 0 .X [3, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [6, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [8, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 4]) (.kid (.cut 0 .X [2, 0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.cut 0 .Y [5, 0]) (.kid (.cut 0 .Z [0, 10]) (.kid (.wall 0 [0]) .done))))))))⟩

def c3 : Cert := ⟨[⟨2, 0, .X, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨0, 2, .Y, 10000⟩, ⟨2, 0, .Z, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨0, 2, .X, 0⟩, ⟨1, 0, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨1, 0, .Y, -10000⟩, ⟨0, 1, .Y, 0⟩, ⟨1, 0, .Z, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨3, 0, .X, -10000⟩, ⟨0, 3, .X, 10000⟩, ⟨0, 3, .Y, 0⟩, ⟨3, 0, .Z, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨3, 0, .Y, 0⟩],
  [[14], [2], [9, 8], [3], [13], [11], [5, 7], [1], [10], [0], [12], [4, 6], [7], [1, 5], [9], [6, 12], [4], [8, 2]],
  (.turn ⟨0, 1, .Y, 0⟩ (.turn ⟨0, 1, .X, 0⟩ (.turn ⟨2, 0, .Y, -10000⟩ (.turn ⟨2, 0, .Z, 0⟩ (.turn ⟨0, 3, .Z, 0⟩ (.turn ⟨1, 3, .X, 10000⟩ (.turn ⟨3, 1, .Z, 0⟩ (.turn ⟨3, 0, .X, -10000⟩ (.turn ⟨3, 2, .Y, 10000⟩ (.turn ⟨0, 3, .Y, 0⟩ (.turn ⟨1, 0, .Y, -10000⟩ (.turn ⟨0, 2, .X, 0⟩ (.turn ⟨1, 0, .Z, 0⟩ (.turn ⟨0, 2, .Z, 0⟩ (.turn ⟨2, 0, .X, 0⟩ (.enter 3 [.kept [14], .kept [13], .kept [12], .kept [11], .kept [10], .kept [9], .kept [8], .kept [7], .kept [6], .kept [5], .kept [4], .kept [3], .kept [2], .kept [1], .kept [0]])
    (.split 0 4 2 0 (.kid (.cut 0 .X [0, 16]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [20, 0]) .done))))))))
    (.split 0 1 2 1 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [20, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [17, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [19, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 20]) (.kid (.cut 0 .X [21, 0]) (.kid (.cut 0 .Y [0, 22]) (.kid (.cut 0 .Y [23, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 5 2 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 16]) (.kid (.cut 0 .Z [17, 0]) .done))))))))
    (.split 0 8 1 0 (.kid (.cut 0 .X [0, 18]) (.kid (.cut 0 .X [19, 0]) (.kid (.cut 0 .Y [0, 20]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 22]) (.kid (.cut 0 .Z [23, 0]) .done))))))))
    (.split 0 7 3 0 (.kid (.cut 0 .X [0, 23]) (.kid (.cut 0 .X [24, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [25, 0]) (.kid (.cut 0 .Z [0, 26]) (.kid (.cut 0 .Z [27, 0]) .done))))))))
    (.split 2 4 3 1 (.kid (.cut 0 .X [15, 0, 22]) (.kid (.cut 0 .X [23, 0, 10]) (.kid (.cut 0 .Y [12, 0, 27]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [14, 0, 25]) (.kid (.cut 0 .Z [26, 0, 13]) .done))))))))
    (.split 0 15 3 0 (.kid (.cut 0 .X [0, 21]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [0, 26]) (.kid (.cut 0 .Y [23, 0]) (.kid (.cut 0 .Z [0, 24]) (.kid (.cut 0 .Z [25, 0]) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 14]) (.kid (.cut 0 .X [15, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [17, 0]) (.kid (.cut 0 .Z [0, 18]) (.kid (.split 0 1 1 1 (.kid (.cut 0 .X [0, 15]) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.split 0 4 1 0 (.kid (.cut 0 .X [0, 16]) (.kid (.split 0 8 1 0 (.kid (.cut 0 .X [0, 17]) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 19]) (.kid (.split 0 1 2 1 (.kid (.cut 0 .X [0, 12]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 13]) (.kid (.cut 0 .Y [14, 0]) (.kid (.split 0 4 2 0 (.kid (.cut 0 .X [0, 13]) (.kid (.split 0 5 2 0 (.kid (.split 0 2 3 0 (.kid (.cut 0 .X [0, 27]) (.kid (.cut 0 .X [28, 0]) (.kid (.cut 0 .Y [0, 32]) (.kid (.cut 0 .Y [29, 0]) (.kid (.cut 0 .Z [0, 30]) (.kid (.split 0 7 3 0 (.kid (.cut 0 .X [0, 28]) (.kid (.cut 0 .X [29, 0]) (.kid (.split 0 15 3 0 (.kid (.cut 0 .X [0, 29]) (.kid (.split 1 4 3 2 (.kid (.cut 0 .X [25, 0, 30]) (.kid (.cut 0 .X [31, 0, 24]) (.kid (.cut 0 .Y [27, 0, 35]) (.kid (.split 2 4 3 1 (.kid (.cut 0 .X [24, 0, 31]) (.kid (.cut 0 .X [32, 0, 19]) (.kid (.cut 0 .Y [21, 0, 36]) (.kid (.enter 1 [.kept [11], .kept [10], .kept [9], .kept [7], .kept [6], .kept [5], .kept [2], .kept [0], .kept [3], .kept [8], .kept [1], .kept [16], .kept [4], .kept [15, 14], .kept [17, 13], .kept [17], .kept [15]]) (.kid (.cut 0 .Z [23, 0, 34]) (.kid (.cut 0 .Z [35, 0, 22]) .done))))))) (.kid (.cut 0 .Z [29, 0, 33]) (.kid (.wall 0 [0]) .done))))))) (.kid (.cut 0 .Y [0, 34]) (.kid (.cut 0 .Y [31, 0]) (.kid (.cut 0 .Z [0, 32]) (.kid (.cut 0 .Z [33, 0]) .done))))))) (.kid (.cut 0 .Y [30, 0]) (.kid (.cut 0 .Z [0, 31]) (.kid (.cut 0 .Z [32, 0]) .done))))))) .done))))))) (.kid (.cut 0 .X [19, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [16, 0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.cut 0 .Z [18, 0]) .done))))))) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 16]) (.kid (.cut 0 .Z [17, 0]) .done))))))) (.kid (.cut 0 .Z [16, 0]) .done))))))) (.kid (.cut 0 .Z [0, 21]) (.kid (.cut 0 .Z [22, 0]) .done))))))) (.kid (.cut 0 .Y [0, 18]) (.kid (.cut 0 .Y [19, 0]) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))) (.kid (.cut 0 .Z [20, 0]) .done))))))) .done))))))))
    (.split 0 0 1 0 (.kid (.cut 0 .X [0, 13]) (.kid (.cut 0 .X [14, 0]) (.kid (.cut 0 .Y [0, 15]) (.kid (.cut 0 .Y [16, 0]) (.kid (.cut 0 .Z [0, 17]) (.kid (.split 0 1 1 1 (.kid (.cut 0 .X [0, 14]) (.kid (.cut 0 .X [15, 0]) (.kid (.cut 0 .Y [0, 16]) (.kid (.cut 0 .Y [17, 0]) (.kid (.split 0 4 1 0 (.kid (.cut 0 .X [0, 15]) (.kid (.split 0 8 1 0 (.kid (.cut 0 .X [0, 16]) (.kid (.cut 0 .X [17, 0]) (.kid (.cut 0 .Y [0, 18]) (.kid (.split 0 1 2 1 (.kid (.cut 0 .X [0, 11]) (.kid (.cut 0 .X [16, 0]) (.kid (.cut 0 .Y [0, 12]) (.kid (.cut 0 .Y [13, 0]) (.kid (.split 0 4 2 0 (.kid (.cut 0 .X [0, 12]) (.kid (.split 0 5 2 0 (.kid (.split 0 2 3 0 (.kid (.cut 0 .X [0, 26]) (.kid (.cut 0 .X [27, 0]) (.kid (.cut 0 .Y [0, 31]) (.kid (.cut 0 .Y [28, 0]) (.kid (.cut 0 .Z [0, 29]) (.kid (.split 0 7 3 0 (.kid (.cut 0 .X [0, 27]) (.kid (.cut 0 .X [28, 0]) (.kid (.split 0 9 3 0 (.kid (.split 1 3 3 2 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [30, 0, 23]) (.kid (.cut 0 .Y [26, 0, 34]) (.kid (.split 2 4 3 1 (.kid (.cut 0 .X [23, 0, 30]) (.kid (.cut 0 .X [31, 0, 18]) (.kid (.cut 0 .Y [20, 0, 35]) (.kid (.enter 1 [.kept [11], .kept [10], .kept [9], .kept [7], .kept [6], .kept [5], .kept [12, 9], .kept [0], .kept [3], .kept [8], .kept [1], .kept [15], .kept [4], .kept [14, 13], .kept [2], .kept [16], .kept [14]]) (.kid (.cut 0 .Z [22, 0, 33]) (.kid (.cut 0 .Z [34, 0, 21]) .done))))))) (.kid (.cut 0 .Z [28, 0, 32]) (.kid (.cut 0 .Z [33, 0, 27]) .done))))))) (.kid (.cut 0 .X [29, 0]) (.kid (.cut 0 .Y [0, 33]) (.kid (.cut 0 .Y [30, 0]) (.kid (.cut 0 .Z [0, 31]) (.kid (.cut 0 .Z [32, 0]) .done))))))) (.kid (.cut 0 .Y [29, 0]) (.kid (.cut 0 .Z [0, 30]) (.kid (.cut 0 .Z [31, 0]) .done))))))) .done))))))) (.kid (.cut 0 .X [18, 0]) (.kid (.cut 0 .Y [0, 14]) (.kid (.cut 0 .Y [15, 0]) (.kid (.cut 0 .Z [0, 16]) (.kid (.cut 0 .Z [17, 0]) .done))))))) (.kid (.cut 0 .Y [0, 13]) (.kid (.cut 0 .Y [14, 0]) (.kid (.cut 0 .Z [0, 15]) (.kid (.cut 0 .Z [16, 0]) .done))))))) (.kid (.cut 0 .Z [15, 0]) .done))))))) (.kid (.cut 0 .Z [0, 20]) (.kid (.cut 0 .Z [21, 0]) .done))))))) (.kid (.cut 0 .Y [0, 17]) (.kid (.cut 0 .Y [18, 0]) (.kid (.cut 0 .Z [0, 19]) (.kid (.cut 0 .Z [20, 0]) .done))))))) (.kid (.cut 0 .Z [19, 0]) .done))))))) .done))))))))
    (.split 0 17 3 0 (.kid (.cut 0 .X [0, 18]) (.kid (.cut 0 .X [19, 0]) (.kid (.cut 0 .Y [0, 23]) (.kid (.cut 0 .Y [20, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [22, 0]) .done))))))))
    (.split 0 11 2 0 (.kid (.cut 0 .X [0, 5]) (.kid (.cut 0 .X [10, 0]) (.kid (.cut 0 .Y [0, 6]) (.kid (.cut 0 .Y [7, 0]) (.kid (.cut 0 .Z [0, 8]) (.kid (.wall 0 [0]) .done))))))))
    (.split 0 2 2 0 (.kid (.cut 0 .X [0, 4]) (.kid (.cut 0 .X [9, 0]) (.kid (.cut 0 .Y [0, 5]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Z [0, 7]) (.kid (.cut 0 .Z [8, 0]) .done))))))))
    (.split 0 14 1 0 (.kid (.wall 0 [0]) (.kid (.cut 0 .X [10, 0]) (.kid (.cut 0 .Y [0, 11]) (.kid (.cut 0 .Y [12, 0]) (.kid (.cut 0 .Z [0, 13]) (.kid (.cut 0 .Z [14, 0]) .done))))))))
    (.split 0 3 1 0 (.kid (.cut 0 .X [0, 8]) (.kid (.cut 0 .X [9, 0]) (.kid (.wall 0 [0]) (.kid (.cut 0 .Y [11, 0]) (.kid (.cut 0 .Z [0, 12]) (.kid (.cut 0 .Z [13, 0]) .done))))))))⟩

theorem shut : closedAll parts [] rooms rooms [c0, c1, c2, c3] = true := by
  by_kernel

theorem legal : legalAll parts [] rooms [
  ([[⟨some (0, [7]), some (0, [14]), some (10000, [3, 2]), some (-10000, [1]), some (0, [13]), some (0, [15])⟩, ⟨some (0, [6, 10]), some (0, [12]), some (0, [0]), some (-10000, [4]), some (0, [11]), some (0, [9])⟩, ⟨some (0, [6]), some (0, [10, 12]), some (0, [3]), some (0, [2, 1]), some (0, [8]), some (-10000, [5])⟩], [⟨none, none, some (-10000, [1, 0]), none, none, none⟩, ⟨some (0, [14, 6]), some (0, [10, 12, 7]), some (-10000, [1, 3]), some (10000, [2]), some (0, [15, 8]), some (-10000, [5, 13])⟩], [⟨some (0, [12, 6]), some (0, [10]), none, some (0, [2, 1, 0]), some (0, [9, 8]), some (-10000, [5, 11])⟩], []], []),
  ([[⟨some (0, [15]), some (0, [2]), some (10000, [8, 10]), some (-10000, [9]), some (0, [1]), some (0, [0])⟩, ⟨some (0, [5]), some (0, [4]), some (10000, [8, 7]), some (-10000, [11]), some (0, [3]), some (0, [16])⟩, ⟨some (0, [14]), some (-10000, [6]), some (0, [8]), some (0, [7, 11]), some (0, [3, 13]), some (-10000, [12])⟩], [⟨none, none, some (0, [9, 8, 7]), none, none, none⟩, ⟨some (0, [2, 14]), some (-10000, [6, 15]), some (-10000, [9, 8]), some (10000, [10]), some (0, [0, 3, 13]), some (-10000, [12, 1])⟩], [⟨some (0, [4, 14]), some (-10000, [6, 5]), some (-10000, [11, 8]), some (10000, [7]), some (0, [13]), some (-10000, [12, 3])⟩], []], []),
  ([[⟨some (0, [13]), some (0, [2]), some (10000, [14, 15]), some (-10000, [9]), some (0, [1]), some (0, [0])⟩, ⟨some (0, [5]), some (0, [4]), some (0, [10]), some (-10000, [12]), some (0, [3]), some (0, [7, 8])⟩, ⟨some (0, [11]), some (-10000, [6]), some (0, [14]), some (0, [15, 9]), some (10000, [3, 7]), some (-10000, [8])⟩], [⟨none, none, some (-10000, [9, 10]), none, none, none⟩, ⟨some (0, [2, 11]), some (-10000, [6, 13]), some (-10000, [9, 14]), some (10000, [15]), some (10000, [0, 3, 7]), some (-10000, [8, 1])⟩], [⟨some (0, [4, 11]), some (-10000, [6, 5]), none, some (0, [15, 9, 10]), some (10000, [7]), some (-10000, [8, 3])⟩], []], []),
  ([[⟨some (0, [1]), some (0, [5, 7]), some (0, [0]), some (-10000, [10]), some (0, [4, 6]), some (0, [12])⟩, ⟨some (0, [11]), some (0, [14]), some (10000, [9, 8]), some (-10000, [2]), some (0, [13]), some (0, [3])⟩, ⟨some (10000, [1, 5]), some (-10000, [7]), some (0, [9]), some (0, [8, 2]), some (0, [4]), some (0, [6, 12])⟩], [⟨none, none, some (0, [10, 9, 8]), none, none, none⟩, ⟨some (10000, [5]), some (-10000, [7, 1]), some (-10000, [10, 9]), none, some (0, [12, 4]), some (0, [6])⟩], [⟨some (10000, [14, 1, 5]), some (-10000, [7, 11]), some (-10000, [2, 9]), some (10000, [8]), some (0, [3, 4]), some (0, [6, 12, 13])⟩], []], [])] = true := by
  by_kernel

theorem join : joined parts start [[⟨0, 2, .Y, 0⟩, ⟨1, 0, .Y, -10000⟩, ⟨3, 1, .Y, 10000⟩, ⟨0, 3, .Y, 0⟩, ⟨2, 0, .Y, -10000⟩, ⟨3, 0, .Z, -10000⟩, ⟨0, 3, .X, 0⟩, ⟨0, 1, .X, 0⟩, ⟨0, 3, .Z, 0⟩, ⟨2, 0, .Z, 0⟩, ⟨3, 2, .X, 0⟩, ⟨0, 2, .Z, 0⟩, ⟨2, 0, .X, 0⟩, ⟨0, 1, .Z, 0⟩, ⟨1, 0, .X, 0⟩, ⟨1, 0, .Z, 0⟩]] (rooms.drop 1) [
  (0, [⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 0⟩]),
  (1, [⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 10000⟩]),
  (1, [⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 10000, 0⟩, ⟨10000, 0, 0⟩])] = true := by
  by_kernel

/-- **The map.** A motion leads from the start to the arrangement `b` exactly when `b` lies in one of the
rooms and part 0 is where it was. -/
theorem map (b : Place Real) : Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ↔
    (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ ∃ r, r ∈ rooms ∧ In r b :=
  exact_map (closedAll_sound shut) (legalAll_sound legal) (by by_kernel) join b

/-- For every room the later rooms that touch it. -/
def near : List (List Nat) :=
  [[1, 2], [2, 3], [], []]

theorem touching : touchRows parts start 0 rooms near [
  [.touch [⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 0⟩], .touch [⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 10000⟩], .apart 0 .X [7, 21, 10, 12]],
  [.touch [⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 0, 10000⟩], .touch [⟨0, 0, 0⟩, ⟨0, 10000, 0⟩, ⟨0, 10000, 0⟩, ⟨10000, 0, 0⟩]],
  [.apart 0 .Z [3, 7, 22, 0]],
  []] = true := by
  by_kernel

/-- **The graph of the map.** Two rooms have an arrangement in common exactly when `near` says so. -/
theorem map_graph {m n : Nat} {r q : List Link} {nb : List Nat} (mn : m < n) (hr : rooms.get? m = some r)
    (hq : rooms.get? n = some q) (hn : near.get? m = some nb) :
    (∃ b : Place Real, (∀ p, ¬ Loose parts p → b p = marks start.at p) ∧ In r b ∧ In q b) ↔ n ∈ nb := by
  have h := graph (T := Real) rooms 0 near _ touching m n r q nb mn hr hq hn
  rwa [Nat.zero_add] at h

/-- The goal: part `i` shifted by `g` is not ahead of part `j`, for every `⟨i, j, x, g⟩`. -/
def goal : List Link := [⟨0, 1, .X, -2500⟩, ⟨1, 0, .X, -2500⟩, ⟨0, 1, .Y, -2500⟩, ⟨1, 0, .Y, -2500⟩, ⟨0, 1, .Z, -2500⟩, ⟨1, 0, .Z, -2500⟩, ⟨0, 2, .X, -2500⟩, ⟨2, 0, .X, -2500⟩, ⟨0, 2, .Y, 7500⟩, ⟨2, 0, .Y, -12500⟩, ⟨0, 2, .Z, -2500⟩, ⟨2, 0, .Z, -2500⟩]

/-- **The goal can be reached.** -/
theorem solvable : ∃ b, Glide (rules parts []) (Loose parts) (marks start.at : Place Real) b ∧ In goal b :=
  reaches (s := [⟨0, 0, 0⟩, ⟨0, 2500, 0⟩, ⟨0, 10000, 0⟩, ⟨10000, 0, 0⟩])
    map (k := 3) rfl (by by_kernel)

#print axioms map
#print axioms map_graph
#print axioms solvable

end PlatesRods1
