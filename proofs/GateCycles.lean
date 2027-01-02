prelude
import Init

/-!
Seven visible switches, gate held on. The six numbered switches indicate a
face of the gate link. We compute the second homology of this link over F₂,
using Bool coefficients and xor for addition. See research/spaces/face_trade.md.
-/

namespace GateCycles

def xor (x y : Bool) : Bool := x != y

structure Face where
  x1 : Bool
  x2 : Bool
  x3 : Bool
  x4 : Bool
  x5 : Bool
  x6 : Bool
  deriving DecidableEq

def size (s : Face) : Nat :=
  s.x1.toNat + s.x2.toNat + s.x3.toNat + s.x4.toNat + s.x5.toNat + s.x6.toNat

def inside (e t : Face) : Bool :=
  (!e.x1 || t.x1) && (!e.x2 || t.x2) && (!e.x3 || t.x3) &&
  (!e.x4 || t.x4) && (!e.x5 || t.x5) && (!e.x6 || t.x6)

/-- The pairs are (1,2), (3,4), (5,6). Board A uses false, B uses true.
The shared triples repeat pair 1 or 2 and take a first choice elsewhere. -/
def gateOn (odd : Bool) (s : Face) : Bool :=
  let transversal := xor s.x1 s.x2 && xor s.x3 s.x4 && xor s.x5 s.x6
  let seconds := xor (xor s.x2 s.x4) s.x6
  let shared := (s.x1 && s.x2 && (s.x3 || s.x5)) ||
                (s.x3 && s.x4 && (s.x1 || s.x5))
  decide (size s ≤ 2) ||
    (size s == 3 && ((transversal && seconds == odd) || shared))

def mask (xs : List Nat) : Face :=
  ⟨decide (1 ∈ xs), decide (2 ∈ xs), decide (3 ∈ xs),
   decide (4 ∈ xs), decide (5 ∈ xs), decide (6 ∈ xs)⟩

def edges := [
  mask [1,2], mask [1,3], mask [1,4], mask [1,5], mask [1,6],
  mask [2,3], mask [2,4], mask [2,5], mask [2,6], mask [3,4],
  mask [3,5], mask [3,6], mask [4,5], mask [4,6], mask [5,6]]

def triangles (odd : Bool) : List Face :=
  [mask [1,2,5], mask [1,2,3], mask [3,4,5], mask [1,3,4]] ++
  if odd then [mask [2,3,5], mask [1,4,5], mask [1,3,6], mask [2,4,6]]
         else [mask [1,3,5], mask [2,4,5], mask [2,3,6], mask [1,4,6]]

theorem distinct (odd : Bool) :
    edges.Nodup ∧ edges.length = 15 ∧
    (triangles odd).Nodup ∧ (triangles odd).length = 8 := by
  cases odd <;> decide

set_option maxHeartbeats 1200000 in
/-- Check all 64 settings including all 20 possible triples. -/
theorem tables (odd : Bool) (s : Face) :
    (s ∈ edges ↔ size s = 2) ∧
    (size s = 2 → gateOn odd s = true) ∧
    (s ∈ triangles odd ↔ size s = 3 ∧ gateOn odd s = true) ∧
    (gateOn odd s = true → size s ≤ 3) := by
  cases s with
  | mk a b c d e f =>
    cases odd <;> cases a <;> cases b <;> cases c <;>
      cases d <;> cases e <;> cases f <;> decide

theorem noHigher (odd : Bool) (s : Face) (large : 4 ≤ size s) :
    gateOn odd s = false := by
  have h := (tables odd s).2.2.2
  cases eq : gateOn odd s with
  | false => rfl
  | true => have := h eq; omega

abbrev Chain := Face → Bool

def Supported (odd : Bool) (vertices : Nat) (c : Chain) :=
  ∀ s, c s = true → size s = vertices ∧ gateOn odd s = true

/-- Sum coefficients of all cofaces containing e. Only consecutive
dimensions are used, so containment is exactly simplicial incidence. -/
def row (c : Chain) (e : Face) : List Face → Bool
  | [] => false
  | t :: ts =>
    if inside e t then xor (c t) (row c e ts) else row c e ts

def Cycle (odd : Bool) (c : Chain) : Prop :=
  Supported odd 3 c ∧ ∀ e ∈ edges, row c e (triangles odd) = false

def zero : Chain := fun _ => false

theorem noThreeChain (odd : Bool) (c : Chain) (h : Supported odd 4 c) : c = zero := by
  funext s
  change c s = false
  cases he : c s with
  | false => rfl
  | true =>
    obtain ⟨hs,on⟩ := h s he
    rw [noHigher odd s (by omega)] at on
    contradiction

private theorem single {x : Bool} (h : xor x false = false) : x = false := by
  cases x <;> revert h <;> decide

private theorem pair {x y : Bool} (h : xor x (xor y false) = false) : x = y := by
  cases x <;> cases y <;> revert h <;> decide

private theorem zeroSupported (odd : Bool) (n : Nat) : Supported odd n zero := by
  intro s h
  cases h

private theorem zeroCycle (odd : Bool) : Cycle odd zero := by
  have all : edges.all (fun e => decide (row zero e (triangles odd) = false)) = true := by
    cases odd <;> decide
  exact ⟨zeroSupported _ _,fun e he => of_decide_eq_true (List.all_eq_true.mp all e he)⟩

private theorem chain_ext {odd : Bool} {c z : Chain}
    (hc : Supported odd 3 c) (hz : Supported odd 3 z)
    (agree : ∀ s ∈ triangles odd, c s = z s) : c = z := by
  funext s
  by_cases h : s ∈ triangles odd
  · exact agree s h
  · have left : c s ≠ true := fun eq => h ((tables odd s).2.2.1.mpr (hc s eq))
    have right : z s ≠ true := fun eq => h ((tables odd s).2.2.1.mpr (hz s eq))
    cases a : c s <;> cases b : z s <;> first | rfl | contradiction

/-- On A three private edges force zero, then five two-term rows
propagate zero to every other legal triangle. -/
theorem evenKernel (c : Chain) : Cycle false c ↔ c = zero := by
  constructor
  · intro h
    have h146 : c (mask [1,4,6]) = false := single (h.2 (mask [1,6]) (by decide))
    have h245 : c (mask [2,4,5]) = false := single (h.2 (mask [2,4]) (by decide))
    have h236 : c (mask [2,3,6]) = false := single (h.2 (mask [2,6]) (by decide))
    have h125 : c (mask [1,2,5]) = false :=
      (pair (y := c (mask [2,4,5])) (h.2 (mask [2,5]) (by decide))).trans h245
    have h123 : c (mask [1,2,3]) = false :=
      (pair (y := c (mask [2,3,6])) (h.2 (mask [2,3]) (by decide))).trans h236
    have h345 : c (mask [3,4,5]) = false :=
      (pair (y := c (mask [2,4,5])) (h.2 (mask [4,5]) (by decide))).trans h245
    have h134 : c (mask [1,3,4]) = false :=
      (pair (y := c (mask [1,4,6])) (h.2 (mask [1,4]) (by decide))).trans h146
    have h135 : c (mask [1,3,5]) = false :=
      (pair (x := c (mask [1,2,5])) (h.2 (mask [1,5]) (by decide))).symm.trans h125
    apply chain_ext h.1 (zeroSupported _ _)
    intro s hs
    simp [triangles] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h125
    · exact h123
    · exact h345
    · exact h134
    · exact h135
    · exact h245
    · exact h236
    · exact h146
  · rintro rfl
    exact zeroCycle _

def six := [mask [1,2,5], mask [1,2,3], mask [3,4,5],
            mask [1,3,4], mask [2,3,5], mask [1,4,5]]

/-- The b multiple of the union of the two punctured tetrahedron boundaries. -/
def block (b : Bool) : Chain := fun s => if s ∈ six then b else false

/-- Check the proposed family against all 15 boundary rows. -/
theorem blockCycle (b : Bool) : Cycle true (block b) := by
  constructor
  · intro s hs
    apply (tables true s).2.2.1.mp
    change s ∈ six ++ [mask [1,3,6], mask [2,4,6]]
    apply List.mem_append.mpr
    left
    unfold block at hs
    split at hs
    · assumption
    · contradiction
  · have all : edges.all (fun e => decide (row (block b) e (triangles true) = false)) = true := by
      cases b <;> decide
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp all e he)

/-- On B two private edges force zero. Five equalities leave only
the common coefficient at 125, which can indeed be chosen freely. -/
theorem oddKernel (c : Chain) : Cycle true c ↔ c = block (c (mask [1,2,5])) := by
  constructor
  · intro h
    have h136 : c (mask [1,3,6]) = false := single (h.2 (mask [1,6]) (by decide))
    have h246 : c (mask [2,4,6]) = false := single (h.2 (mask [2,4]) (by decide))
    have h123 : c (mask [1,2,3]) = c (mask [1,2,5]) :=
      (pair (h.2 (mask [1,2]) (by decide))).symm
    have h145 : c (mask [1,4,5]) = c (mask [1,2,5]) :=
      (pair (h.2 (mask [1,5]) (by decide))).symm
    have h235 : c (mask [2,3,5]) = c (mask [1,2,5]) :=
      (pair (h.2 (mask [2,5]) (by decide))).symm
    have h345 : c (mask [3,4,5]) = c (mask [1,2,5]) :=
      (pair (y := c (mask [2,3,5])) (h.2 (mask [3,5]) (by decide))).trans h235
    have h134 : c (mask [1,3,4]) = c (mask [1,2,5]) :=
      (pair (y := c (mask [1,4,5])) (h.2 (mask [1,4]) (by decide))).trans h145
    apply chain_ext h.1 (blockCycle _).1
    intro s hs
    simp [triangles] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact h123
    · exact h345
    · exact h134
    · exact h235
    · exact h145
    · exact h136
    · exact h246
  · intro eq
    exact eq.symm ▸ blockCycle (c (mask [1,2,5]))

theorem blockZero : block false = zero := by
  funext s
  simp [block,zero]

theorem blockAdd (x y : Bool) :
    block (xor x y) = fun s => xor (block x s) (block y s) := by
  funext s
  unfold block
  split <;> rfl

theorem blockUnique {x y : Bool} (same : block x = block y) : x = y :=
  congrFun same (mask [1,2,5])

/-- Exactly one independent generator. This gives the unique F₂ coordinate
of every cycle, with no assumed rank or list of admissible chains. -/
theorem oddBasis (c : Chain) : Cycle true c ↔
    ∃ b, c = block b ∧ ∀ d, c = block d → d = b := by
  constructor
  · intro h
    have eq := (oddKernel c).mp h
    exact ⟨_,eq,fun _ other => blockUnique (other.symm.trans eq)⟩
  · rintro ⟨b,rfl,_⟩
    exact blockCycle b

def tetrahedra (_odd : Bool) : List Face := []

theorem threeTable (odd : Bool) (s : Face) :
    s ∈ tetrahedra odd ↔ size s = 4 ∧ gateOn odd s = true := by
  constructor
  · intro h
    cases h
  · rintro ⟨hs,legal⟩
    rw [noHigher odd s (by omega)] at legal
    contradiction

/-- For the 3-to-2 boundary use the verified list of legal four-sets. -/
def Bounds (odd : Bool) (c : Chain) : Prop :=
  ∃ z, Supported odd 4 z ∧ ∀ t, c t = row z t (tetrahedra odd)

theorem image (odd : Bool) (c : Chain) : Bounds odd c ↔ c = zero := by
  constructor
  · rintro ⟨z,_,eq⟩
    exact funext eq
  · rintro rfl
    exact ⟨zero,zeroSupported _ _,fun _ => rfl⟩

/-- In A every 2-cycle bounds. In B precisely one 2-cycle fails to bound. -/
theorem topHomology (c : Chain) :
    (Cycle false c ↔ Bounds false c) ∧
    (Cycle true c ∧ ¬Bounds true c ↔ c = block true) := by
  refine ⟨(evenKernel c).trans (image false c).symm,?_⟩
  rw [image]
  constructor
  · rintro ⟨h,nonzero⟩
    obtain ⟨b,eq,_⟩ := (oddBasis c).mp h
    cases b with
    | false => exact False.elim (nonzero (eq.trans blockZero))
    | true => exact eq
  · rintro rfl
    refine ⟨blockCycle true,fun eq => ?_⟩
    have := blockUnique (eq.trans blockZero.symm)
    contradiction

end GateCycles
