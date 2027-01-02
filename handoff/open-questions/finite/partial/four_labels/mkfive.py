import json
O=json.load(open("five.json"))
import natural_meters as nm
order=[0]
for f in [1,2,4,8,3,5,6,9,10,12,7,11,13,14,15]:
    rim=sum(1<<((f^1<<i)-1) for i in nm.labels(f) if f!=1<<i)
    order+= [K|1<<(f-1) for K in order if rim&~K==0]
assert sorted(order)==sorted(O[0]) and len(order)==167
pos=[{K:i for i,K in enumerate(o)} for o in O]
rows=["(%d,%s)"%(K,",".join(str(p[K]) for p in pos)) for K in order]
lines=[];line="  ["
for i,r in enumerate(rows):
    t=r+("]" if i==len(rows)-1 else ", ")
    if len(line)+len(t)>98: lines.append(line.rstrip());line="   "
    line+=t
lines.append(line)
open("FiveOrders.lean","w").write('''import Lean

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
'''+"\n".join(lines)+'''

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
''')
