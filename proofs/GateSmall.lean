prelude
import Init

/-!
The k = 1 upper witness from research/spaces/face_trade.md. Five numbered keys
A,B,C,D,X plus gate G. A and C are first choices, X is the cone point.
The timing census and the F₂ boundary calculation use the same gateOn.
-/

namespace GateSmall

inductive Key where
  | A | B | C | D | X
  deriving DecidableEq
open Key

def keys := [A,B,C,D,X]

structure Face where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  x : Bool
  deriving DecidableEq

def mask (s : List Key) : Face :=
  ⟨s.contains A, s.contains B, s.contains C, s.contains D, s.contains X⟩

def atKey (s : Face) : Key → Bool
  | A => s.a
  | B => s.b
  | C => s.c
  | D => s.d
  | X => s.x

def size (s : Face) : Nat :=
  s.a.toNat + s.b.toNat + s.c.toNat + s.d.toNat + s.x.toNat

def xor (x y : Bool) : Bool := x != y

/-- Parity on full choices from AB and CD. X may be joined to either
first choice, but the cone contains no filled triangle. -/
def gateOn (odd : Bool) (s : Face) : Bool :=
  let full := xor s.a s.b && xor s.c s.d && (xor s.b s.d == odd)
  decide (size s ≤ 1) || (size s == 2 && (full || (s.x && (s.a || s.c))))

def edges (odd : Bool) : List Face :=
  [mask [A,X],mask [C,X]] ++
  if odd then [mask [A,D],mask [B,C]] else [mask [A,C],mask [B,D]]

theorem distinct (odd : Bool) : (edges odd).Nodup ∧ (edges odd).length = 4 := by
  cases odd <;> decide

/-- Every one of the 32 settings on each board. -/
theorem tables (odd : Bool) (s : Face) :
    (size s ≤ 1 → gateOn odd s = true) ∧
    (s ∈ edges odd ↔ size s = 2 ∧ gateOn odd s = true) ∧
    (gateOn odd s = true → size s ≤ 2) := by
  cases s with
  | mk a b c d x =>
    cases odd <;> cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> decide

theorem noTriangles (odd : Bool) (s : Face) (large : 3 ≤ size s) :
    gateOn odd s = false := by
  have h := (tables odd s).2.2
  cases eq : gateOn odd s with
  | false => rfl
  | true => have := h eq; omega

private theorem bitLe {a b : Bool} (h : a = true → b = true) :
    a.toNat ≤ b.toNat := by cases a <;> cases b <;> revert h <;> decide

private theorem bitEq {a b : Bool} (h : a.toNat = b.toNat) :
    a = b := by cases a <;> cases b <;> revert h <;> decide

theorem closed {odd : Bool} {s t : Face} (sub : ∀ k, atKey s k = true → atKey t k = true)
    (legal : gateOn odd t = true) : gateOn odd s = true := by
  by_cases small : size s ≤ 1
  · exact (tables odd s).1 small
  have high := (tables odd t).2.2 legal
  have a : s.a.toNat ≤ t.a.toNat := bitLe (sub A)
  have b : s.b.toNat ≤ t.b.toNat := bitLe (sub B)
  have c : s.c.toNat ≤ t.c.toNat := bitLe (sub C)
  have d : s.d.toNat ≤ t.d.toNat := bitLe (sub D)
  have x : s.x.toNat ≤ t.x.toNat := bitLe (sub X)
  unfold size at high small
  have fields : s.a = t.a ∧ s.b = t.b ∧ s.c = t.c ∧ s.d = t.d ∧ s.x = t.x :=
    ⟨bitEq (by omega),bitEq (by omega),bitEq (by omega),bitEq (by omega),bitEq (by omega)⟩
  have eq : s = t := by
    cases s
    cases t
    simp only [Face.mk.injEq]
    exact fields
  exact eq.symm ▸ legal

abbrev Chain := Face → Bool

def Supported (odd : Bool) (n : Nat) (z : Chain) :=
  ∀ s, z s = true → size s = n ∧ gateOn odd s = true

def zero : Chain := fun _ => false

/-- Every incident edge contributes its mod-two coefficient once. -/
def row (z : Chain) (k : Key) : List Face → Bool
  | [] => false
  | e :: es => if atKey e k then xor (z e) (row z k es) else row z k es

def Cycle (odd : Bool) (z : Chain) : Prop :=
  Supported odd 2 z ∧ ∀ k, row z k (edges odd) = false

theorem noTwoChain (odd : Bool) (z : Chain) (h : Supported odd 3 z) : z = zero := by
  funext s
  change z s = false
  cases eq : z s with
  | false => rfl
  | true =>
    obtain ⟨hs,on⟩ := h s eq
    rw [noTriangles odd s (by omega)] at on
    contradiction

private theorem supportZero (odd : Bool) (n : Nat) : Supported odd n zero := by
  intro s h
  cases h

private theorem chain_ext {odd : Bool} {u v : Chain}
    (hu : Supported odd 2 u) (hv : Supported odd 2 v)
    (agree : ∀ e ∈ edges odd, u e = v e) : u = v := by
  funext s
  by_cases h : s ∈ edges odd
  · exact agree s h
  · have left : u s ≠ true := fun eq => h ((tables odd s).2.1.mpr (hu s eq))
    have right : v s ≠ true := fun eq => h ((tables odd s).2.1.mpr (hv s eq))
    cases a : u s <;> cases b : v s <;> first | rfl | contradiction

def triangle (b : Bool) : Chain :=
  fun s => if s ∈ [mask [A,X],mask [C,X],mask [A,C]] then b else false

theorem triangleCycle (b : Bool) : Cycle false (triangle b) := by
  constructor
  · intro s h
    apply (tables false s).2.1.mp
    change s ∈ [mask [A,X],mask [C,X],mask [A,C]] ++ [mask [B,D]]
    apply List.mem_append.mpr
    left
    unfold triangle at h
    split at h
    · assumption
    · contradiction
  · intro k
    cases b <;> cases k <;> decide

private theorem single {x : Bool} (h : xor x false = false) : x = false := by
  cases x <;> revert h <;> decide

private theorem pair {x y : Bool} (h : xor x (xor y false) = false) : x = y := by
  cases x <;> cases y <;> revert h <;> decide

/-- A-X-C-A is a circle, B-D a separate edge. The single free
coefficient is read on A-C. -/
theorem evenKernel (z : Chain) : Cycle false z ↔ z = triangle (z (mask [A,C])) := by
  constructor
  · intro h
    have ax : z (mask [A,X]) = z (mask [A,C]) := pair (h.2 A)
    have cx : z (mask [C,X]) = z (mask [A,C]) := pair (h.2 C)
    have bd : z (mask [B,D]) = false := single (h.2 B)
    apply chain_ext h.1 (triangleCycle _).1
    intro s hs
    simp [edges] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ax
    · exact cx
    · rfl
    · exact bd
  · intro eq
    exact eq.symm ▸ triangleCycle (z (mask [A,C]))

/-- Along the path D-A-X-C-B the endpoint equations force all four
coefficients to vanish. -/
theorem oddKernel (z : Chain) : Cycle true z ↔ z = zero := by
  constructor
  · intro h
    have ad : z (mask [A,D]) = false := single (h.2 D)
    have bc : z (mask [B,C]) = false := single (h.2 B)
    have ax : z (mask [A,X]) = false := (pair (y := z (mask [A,D])) (h.2 A)).trans ad
    have cx : z (mask [C,X]) = false := (pair (y := z (mask [B,C])) (h.2 C)).trans bc
    apply chain_ext h.1 (supportZero _ _)
    intro s hs
    simp [edges] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ax
    · exact cx
    · exact ad
    · exact bc
  · rintro rfl
    refine ⟨supportZero _ _,?_⟩
    intro k
    cases k <;> decide

theorem homology (z : Chain) :
    (Cycle false z ∧ z ≠ zero ↔ z = triangle true) ∧ (Cycle true z ↔ z = zero) := by
  refine ⟨?_,oddKernel z⟩
  constructor
  · rintro ⟨h,nz⟩
    have eq := (evenKernel z).mp h
    cases hb : z (mask [A,C]) with
    | false =>
      rw [hb] at eq
      have zeroEq : triangle false = zero := by funext s; simp [triangle,zero]
      exact False.elim (nz (eq.trans zeroEq))
    | true => rw [hb] at eq; exact eq
  · rintro rfl
    refine ⟨triangleCycle true,fun eq => ?_⟩
    have bad : true = false := congrFun eq (mask [A,C])
    contradiction

/- Census of shortest words. As in GateFour.lean, a word is a numbered
permutation plus one gate slot r. The slot numbers start at zero.
The permutation recursion is specialized from GateTiming.lean so this
certificate can be checked with Init alone. -/

def permute : Nat → List Key → List (List Key)
  | 0, _ => [[]]
  | n+1, s => s.bind fun a => (permute n (s.erase a)).map (List.cons a)

theorem permuteMem (n : Nat) (s w : List Key) (len : s.length = n) :
    w ∈ permute n s ↔ w.Perm s := by
  induction n generalizing s w with
  | zero =>
    have z := List.length_eq_zero.mp len
    subst s
    simp [permute]
  | succ n ih =>
    have shorter (a) (ha : a ∈ s) : (s.erase a).length = n := by
      rw [List.length_erase_of_mem ha,len]
      omega
    rw [permute,List.mem_bind]
    constructor
    · rintro ⟨a,ha,m⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact (List.Perm.cons a ((ih _ _ (shorter a ha)).mp hx)).trans
        (List.perm_cons_erase ha).symm
    · intro h
      cases w with
      | nil =>
        have hlen := h.length_eq
        simp [len] at hlen
      | cons a w =>
        have ha : a ∈ s := h.mem_iff.mp (by simp)
        refine ⟨a,ha,List.mem_map.mpr ⟨w,?_,rfl⟩⟩
        exact (ih _ _ (shorter a ha)).mpr (List.Perm.cons_inv
          (h.trans (List.perm_cons_erase ha)))

def orders := permute 5 keys

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem ordersUnique : orders.Nodup ∧ orders.length = 120 := by decide

def byGate (odd : Bool) (r : Nat) : List (List Key) :=
  orders.filter fun w => decide (0 < r ∧ r < 6) && gateOn odd (mask (w.take r))

/-- Exactly one occurrence of each legal permutation for this gate slot. -/
theorem census (odd : Bool) (r : Nat) : (byGate odd r).Nodup ∧
    ∀ w, w ∈ byGate odd r ↔
      w.Perm keys ∧ (0 < r ∧ r < 6) ∧ gateOn odd (mask (w.take r)) = true := by
  refine ⟨List.Pairwise.filter _ ordersUnique.1,?_⟩
  intro w
  simp only [byGate,orders,List.mem_filter,permuteMem 5 keys w rfl,
    Bool.and_eq_true,decide_eq_true_eq]

private theorem earlier {k : Key} (w : List Key) {i r : Nat} (hi : i ≤ r) :
    k ∈ w.take i → k ∈ w.take r := by
  induction i generalizing w r with
  | zero => simp
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases w with
      | nil => simp
      | cons a w =>
        simp only [List.take_succ_cons,List.mem_cons]
        exact Or.imp id (ih w (Nat.le_of_succ_le_succ hi))

/-- Testing only the face at release checks all preceding prefixes. -/
theorem prefixes {odd : Bool} {r i : Nat} {w : List Key} (h : w ∈ byGate odd r)
    (hi : i ≤ r) : gateOn odd (mask (w.take i)) = true := by
  have bits (s : List Key) (k : Key) : atKey (mask s) k = true ↔ k ∈ s := by
    cases k <;> simp [atKey,mask]
  apply closed _ (((census odd r).2 w).mp h).2.2
  intro k mem
  exact (bits _ k).mpr (earlier w hi ((bits _ k).mp mem))

/-- At the gate's own slot no number is visible. Later numbered slots
are offset by one because the stored permutation omits the gate. -/
def bin (odd : Bool) (x : Key) (r j : Nat) : Nat :=
  if j = r then 0 else
  ((byGate odd r).filter fun w => w[if j < r then j else j-1]? == some x).length

def slots (odd : Bool) (x : Key) (r : Nat) : List Nat :=
  [bin odd x r 0,bin odd x r 1,bin odd x r 2,
   bin odd x r 3,bin odd x r 4,bin odd x r 5]

def degree : Key → Nat
  | A | C | X => 2
  | B | D => 1

theorem degrees (odd : Bool) (x : Key) :
    ((edges odd).filter (fun e => atKey e x)).length = degree x := by
  cases odd <;> cases x <;> decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem totals (odd : Bool) :
    (byGate odd 1).length = 120 ∧ (byGate odd 2).length = 48 ∧
    byGate odd 0 = [] ∧ byGate odd 3 = [] ∧ byGate odd 4 = [] ∧ byGate odd 5 = [] := by
  cases odd <;> decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem first (odd : Bool) (x : Key) :
    slots odd x 1 = [24,0,24,24,24,24] := by
  cases odd <;> cases x <;> decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
theorem second (odd : Bool) (x : Key) :
    let a := 6 * degree x
    let b := 4 * (4 - degree x)
    slots odd x 2 = [a,a,0,b,b,b] := by
  cases odd <;> cases x <;> decide

def gateOnly (odd : Bool) := [0,1,2,3,4,5].map (fun r => (byGate odd r).length)

theorem gateCounts (odd : Bool) :
    gateOnly odd = [0,120,48,0,0,0] ∧ (gateOnly odd).foldr Nat.add 0 = 168 := by
  obtain ⟨a,b,c,d,e,f⟩ := totals odd
  have eq : gateOnly odd = [0,120,48,0,0,0] := by
    simp only [gateOnly,List.map_cons,List.map_nil,a,b,c,d,e,f,List.length_nil]
  exact ⟨eq,by rw [eq]; rfl⟩

private theorem six {n : Nat} (hn : n < 6) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega

theorem sameRows (x : Key) (r : Nat) (hr : r < 6) :
    slots false x r = slots true x r := by
  obtain ⟨_,_,a,b,c,d⟩ := totals false
  obtain ⟨_,_,e,f,g,h⟩ := totals true
  rcases six hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [slots,bin,a,e]
  · exact (first false x).trans (first true x).symm
  · exact (second false x).trans (second true x).symm
  · simp only [slots,bin,b,f]
  · simp only [slots,bin,c,g]
  · simp only [slots,bin,d,h]

/-- Every joint count, including coincident slots (necessarily zero).
The two unobserved-number histograms are given by gateCounts. -/
theorem timing (x : Key) (r j : Nat) (hr : r < 6) (hj : j < 6) :
    bin false x r j = bin true x r j := by
  have eq := congrArg (fun v : List Nat => v[j]?) (sameRows x r hr)
  rcases six hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Option.some.inj eq

end GateSmall
