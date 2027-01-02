-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Lean

/-!
Five readings that pass every test on homology groups.

A complex on four labels is a 15 bit number. Bit `f - 1` is on when the set of
labels with binary digits `f` belongs to the complex. So label `i` is bit
`2^i - 1` and the set of the labels 0 and 1 has `f = 3`.

`table` gives five limits for each of the 167 complexes. `five_monotone` says
that a larger complex never has a smaller limit. `five_extra` says when all five
limits of `K` are at most those of `L` although `K` is not inside `L`: then `K`
is a forest that contains the edge 01, the rest of `K` lies in `L`, and `L`
joins 0 and 1. The note `research/spaces/natural_meters.md` turns this into maps
of vector spaces that agree with all inclusions.
-/
namespace FiveOrders

open Lean Elab Tactic Meta in
/-- Close a goal `b = true` with `Eq.refl true`. The kernel checks the
evaluation, so nothing is assumed. -/
elab "kernel_true" : tactic => do
  (← getMainGoal).assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

/-- Is the set with digits `f` a member of `K`? -/
def has (K f : Nat) : Bool := K.testBit (f - 1)

/-- All sets one label smaller than `f`, as bits. -/
def rim (f : Nat) : Nat :=
  (List.range 4).foldl (fun n i =>
    if f.testBit i && f != 2^i then n ||| 2^(f - 2^i - 1) else n) 0

/-- All complexes on four labels. The sets are added in an order that puts
every set after its proper subsets. -/
def complexes : List Nat :=
  [1,2,4,8,3,5,6,9,10,12,7,11,13,14,15].foldl
    (fun l f => l ++ (l.filter (fun K => K &&& rim f == rim f)).map (fun K => K ||| 2^(f-1))) [0]

/-- A complex and its five limits. -/
abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat

def table : List Row :=
  [(0,0,0,0,0,0), (1,1,19,4,3,2), (2,2,1,19,2,1), (3,3,20,21,14,3), (8,4,2,2,7,19),
   (9,7,22,6,8,21), (10,5,3,22,15,20), (11,8,23,25,16,24), (128,19,5,1,1,4), (129,23,21,5,5,5),
   (130,21,6,20,4,7), (131,30,24,23,18,10), (136,20,7,3,10,23), (137,25,26,7,11,26),
   (138,22,9,24,24,29), (139,32,29,28,26,32), (7,13,52,52,52,6), (15,14,54,54,54,53),
   (135,58,53,53,53,14), (143,60,56,55,59,58), (25,9,83,9,12,28), (27,10,84,26,17,39),
   (153,28,86,10,13,34), (155,34,87,33,30,42), (31,15,108,57,61,54), (159,65,110,58,62,68),
   (42,6,4,38,83,22), (43,11,25,40,84,25), (170,27,14,39,86,30), (171,33,32,42,88,38),
   (47,16,55,66,114,55), (175,62,58,67,115,59), (59,12,85,41,85,46), (187,42,89,45,89,49),
   (63,17,109,70,117,56), (191,68,115,72,120,70), (385,83,38,11,9,8), (387,84,39,29,22,12),
   (393,86,41,12,19,27), (395,89,42,30,28,36), (391,114,66,56,55,16), (399,115,67,60,60,60),
   (409,87,88,13,20,40), (411,95,92,34,32,43), (415,124,124,61,65,69), (427,90,44,47,90,45),
   (431,117,69,68,118,61), (443,97,102,49,95,50), (447,125,131,74,122,72), (642,24,10,83,6,9),
   (643,31,28,84,21,11), (650,26,12,86,25,31), (651,35,31,88,27,35), (647,59,60,114,56,15),
   (655,63,61,115,63,62), (667,37,90,93,31,44), (671,67,113,116,64,74), (682,29,16,87,93,33),
   (683,36,34,94,97,41), (687,64,63,117,116,64), (699,49,91,95,98,51), (703,70,119,118,121,75),
   (899,85,40,85,23,13), (907,98,45,89,29,37), (903,116,71,128,57,17), (911,120,73,129,66,63),
   (923,99,99,98,33,47), (927,127,125,131,67,77), (939,103,47,99,103,48),
   (943,128,75,132,119,65), (955,107,105,100,108,52), (959,129,133,133,124,78),
   (2184,38,8,8,34,83), (2185,40,27,14,35,88), (2186,39,11,27,37,84), (2187,43,30,31,38,91),
   (2191,61,57,59,70,113), (2201,45,93,15,40,90), (2203,53,95,35,41,95), (2207,72,111,63,73,114),
   (2218,41,15,43,87,85), (2219,48,33,44,91,98), (2223,74,59,69,126,118), (2235,55,96,46,92,99),
   (2239,76,117,73,132,119), (2441,88,43,16,36,89), (2443,92,46,32,42,93),
   (2447,119,68,62,71,115), (2457,91,94,17,44,92), (2459,96,98,36,46,96),
   (2463,126,127,64,75,122), (2475,94,49,48,94,101), (2479,141,70,75,127,124),
   (2491,101,104,50,99,105), (2495,142,132,76,135,125), (2698,44,13,90,39,86),
   (2699,46,35,96,43,100), (2703,66,62,120,72,116), (2715,54,97,97,48,103),
   (2719,73,114,123,74,123), (2730,47,17,91,96,87), (2731,50,36,102,101,104),
   (2735,75,64,121,128,121), (2747,56,100,108,102,107), (2751,77,121,124,137,127),
   (2955,100,48,101,45,102), (2959,121,77,130,77,117), (2971,102,101,106,50,106),
   (2975,130,128,137,78,130), (2987,108,50,104,104,108), (2991,144,78,134,129,128),
   (3003,110,106,109,109,111), (3007,145,135,138,139,137), (127,18,112,71,147,57),
   (255,69,116,77,148,71), (511,134,137,80,153,73), (767,71,120,119,150,76),
   (1023,135,138,136,154,80), (2303,80,118,78,149,129), (2559,153,139,81,155,133),
   (2815,81,122,125,151,141), (3071,156,142,141,158,142), (1927,118,72,147,58,18),
   (1935,122,74,148,68,66), (1951,131,129,150,69,79), (1967,137,76,149,123,67),
   (1983,139,134,152,125,81), (3983,123,80,151,80,120), (3999,136,130,156,81,136),
   (4015,148,81,153,131,134), (4031,150,136,157,140,138), (2047,140,141,154,157,82),
   (4095,157,145,159,160,145), (6553,93,147,18,47,94), (6555,104,148,37,49,97),
   (6559,132,153,65,76,126), (6587,106,150,51,100,109), (6591,143,155,79,136,131),
   (7067,105,149,107,51,110), (7071,133,154,139,79,132), (7099,111,151,110,111,112),
   (7103,147,156,142,143,139), (6655,155,161,82,156,135), (7167,158,162,145,159,144),
   (8095,138,157,158,82,140), (8127,152,159,160,144,143), (8191,159,163,163,163,146),
   (10922,51,18,92,105,147), (10923,52,37,103,106,148), (10927,78,65,122,130,152),
   (10939,57,103,111,107,149), (10943,79,123,126,138,154), (11179,109,51,105,110,150),
   (11183,146,79,135,133,156), (11195,112,107,112,112,151), (11199,149,140,140,141,158),
   (11007,82,126,127,152,155), (11263,160,144,143,161,160), (12207,151,82,155,134,157),
   (12223,154,143,161,142,162), (12287,161,146,162,164,164), (15291,113,152,113,113,153),
   (15295,162,158,144,145,159), (15359,164,164,146,162,161), (16319,163,160,164,146,163),
   (16383,165,165,165,165,165), (32767,166,166,166,166,166)]

/-- Every limit of the first row is at most that of the second. -/
def below : Row → Row → Bool
  | (_,a,b,c,d,e), (_,a',b',c',d',e') =>
    Nat.ble a a' && (Nat.ble b b' && (Nat.ble c c' && (Nat.ble d d' && Nat.ble e e')))

def inside (K L : Nat) : Bool := Nat.beq (K &&& L) K

/-- Edges among the four labels. -/
def edges : List Nat := [3,5,6,9,10,12]

/-- Labels reachable from the label set `S` in one round along edges of `K`. -/
def spread (K S : Nat) : Nat :=
  edges.foldl (fun T e => if has K e && (T &&& e != 0) then T ||| e else T) S

/-- Labels connected to label 0 in `K`. Three rounds suffice on four labels. -/
def around (K : Nat) : Nat := spread K (spread K (spread K 1))

/-- Number of edges of `K` whose ends are already connected by earlier edges. -/
def cycles (K : Nat) : Nat :=
  (edges.foldl (fun (p : List Nat × Nat) e =>
    if has K e then
      let parts := p.1.filter (fun c => c &&& e != 0)
      if parts.length == 1 then (p.1, p.2 + 1)
      else (parts.foldl (· ||| ·) 0 :: p.1.filter (fun c => c &&& e == 0), p.2)
    else p) ([1,2,4,8], 0)).2

/-- No set of three or four labels and no cycle of edges. -/
def forest (K : Nat) : Bool :=
  !has K 7 && !has K 11 && !has K 13 && !has K 14 && !has K 15 && cycles K == 0

/-- The extra comparisons. Bit 2 of `K` is the edge 01. -/
def extra (K L : Nat) : Bool :=
  has K 3 && !has L 3 && forest K && inside (K - 4) L && (around L).testBit 1

theorem complexes_count : (complexes.length == 167) = true := by kernel_true

/-- The table lists all complexes. -/
theorem table_complete : (table.map (fun r => r.1) == complexes) = true := by kernel_true

/-- All five limits grow with the complex. -/
theorem five_monotone : (table.all fun r => table.all fun s =>
    !inside r.1 s.1 || below r s) = true := by kernel_true

/-- Five comparisons at once give an inclusion or an extra pair. -/
theorem five_extra : (table.all fun r => table.all fun s =>
    !below r s || (inside r.1 s.1 || extra r.1 s.1)) = true := by kernel_true

end FiveOrders

#print axioms FiveOrders.complexes_count
#print axioms FiveOrders.table_complete
#print axioms FiveOrders.five_monotone
#print axioms FiveOrders.five_extra
