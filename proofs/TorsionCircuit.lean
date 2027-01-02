prelude
import Init

/-!
The last relation in research/spaces/third_row.md.

After the signed degree-two eliminations suppose the generators are
one free generator and order-two coordinates indexed by I. Write a
class using a representative in Z × (I → Bool). For finite I this is
the required direct sum. Multiplication by n kills a class exactly when
its multiple is an integer multiple of the relation. This test avoids
having to select coset representatives. Order four means killed by
four and not by two.

The graph reductions, existence of a single effective relation and
independence of the original boundary columns are separate hypotheses
of the application. The algebra does not require finiteness of the
quotient or a prior assumption that the free coefficient is nonzero.
-/

namespace TorsionCircuit

variable {I : Type}

structure Vector (I : Type) where
  free : Int
  bits : I → Bool

def scale (n : Int) (b : Bool) := if n % 2 = 0 then false else b

def mul (n : Int) (v : Vector I) : Vector I :=
  ⟨n * v.free, fun i => scale n (v.bits i)⟩

def Killed (r v : Vector I) (n : Int) := ∃ k : Int, mul n v = mul k r

def HasFour (r : Vector I) := ∃ v, Killed r v 4 ∧ ¬ Killed r v 2

def WeightTwo (c : Int) := c = 2 ∨ c = -2

def Active (r : Vector I) := ∃ i, r.bits i = true

def generator (I : Type) : Vector I := ⟨1,fun _ => false⟩

theorem killed_even {r v : Vector I} {n : Int} (even : n % 2 = 0) :
    Killed r v n ↔ ∃ k : Int, n * v.free = k * r.free ∧ (k % 2 = 0 ∨ ¬ Active r) := by
  constructor
  · rintro ⟨k,eq⟩
    refine ⟨k,congrArg Vector.free eq,?_⟩
    by_cases h : k % 2 = 0
    · exact .inl h
    right
    rintro ⟨i,hi⟩
    have bits := congrArg (fun x : Vector I => x.bits i) eq
    simp [mul,scale,even,h,hi] at bits
  rintro ⟨k,free,bits⟩
  refine ⟨k,?_⟩
  have same : (fun i => scale n (v.bits i)) = (fun i => scale k (r.bits i)) := by
    funext i
    rcases bits with e | empty
    · simp [scale,e,even]
    have no : r.bits i ≠ true := fun yes => empty ⟨i,yes⟩
    simp [scale,even,Bool.eq_false_iff.mpr no]
  unfold mul
  rw [free,same]

theorem odd_or_zero {z k c : Int} (bound : -3 ≤ c ∧ c ≤ 3)
    (other : ¬ WeightTwo c) (eq : 4*z = k*c) :
    ∃ t : Int, 2*z = t*c ∧ t % 2 = 0 := by
  unfold WeightTwo at other
  have cases : c = -3 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨k/2,by omega,by omega⟩
  · exact ⟨k/2,by omega,by omega⟩
  · exact ⟨0,by omega,by omega⟩
  · exact ⟨k/2,by omega,by omega⟩
  exact ⟨k/2,by omega,by omega⟩

theorem coefficient {r : Vector I} (bound : -3 ≤ r.free ∧ r.free ≤ 3)
    (four : HasFour r) : WeightTwo r.free ∧ Active r := by
  obtain ⟨v,h,no⟩ := four
  obtain ⟨k,eq,_⟩ := (killed_even (by decide : (4 : Int) % 2 = 0)).mp h
  have must : WeightTwo r.free := by
    apply Classical.byContradiction
    intro other
    obtain ⟨t,free,even⟩ := odd_or_zero bound other eq
    exact no ((killed_even (by decide)).mpr ⟨t,free,.inl even⟩)
  refine ⟨must,?_⟩
  apply Classical.byContradiction
  intro empty
  apply no
  apply (killed_even (by decide)).mpr
  rcases must with pos | neg
  · exact ⟨v.free,by rw [pos,Int.mul_comm],.inr empty⟩
  exact ⟨-v.free,by rw [neg]; omega,.inr empty⟩

theorem witness {r : Vector I} (size : WeightTwo r.free) (yes : Active r) :
    Killed r (generator I) 4 ∧ ¬ Killed r (generator I) 2 := by
  constructor
  · apply (killed_even (by decide)).mpr
    rcases size with pos | neg
    · exact ⟨2,by rw [pos]; rfl,.inl rfl⟩
    exact ⟨-2,by rw [neg]; rfl,.inl (by decide)⟩
  intro killed
  obtain ⟨k,eq,a⟩ := (killed_even (by decide : (2 : Int) % 2 = 0)).mp killed
  have even := a.resolve_right (fun no => no yes)
  change 2*1 = k*r.free at eq
  rcases size with pos | neg
  · rw [pos] at eq; omega
  rw [neg] at eq; omega

theorem four_iff {r : Vector I} (bound : -3 ≤ r.free ∧ r.free ≤ 3) :
    HasFour r ↔ WeightTwo r.free ∧ Active r :=
  ⟨coefficient bound,fun h => ⟨_,witness h.1 h.2⟩⟩

theorem no_free {r : Vector I} (zero : r.free = 0) : ¬ HasFour r := by
  intro yes
  have bad := (coefficient (r := r) (by omega) yes).1
  unfold WeightTwo at bad
  omega

/-- The signed contribution of an incident triangle. A triangle in
    an order-two component has the same contribution for either sign. -/
inductive Face (I : Type)
  | pos
  | neg
  | tag (i : I)

open Face

def charge : Face I → Int
  | pos => 1
  | neg => -1
  | tag _ => 0

structure Triple (I : Type) where
  a : Face I
  b : Face I
  c : Face I

def SameFree (a b : Face I) := (a = pos ∧ b = pos) ∨ (a = neg ∧ b = neg)

def TwoOne (t : Triple I) (i : I) :=
  (t.a = tag i ∧ SameFree t.b t.c) ∨
  (t.b = tag i ∧ SameFree t.a t.c) ∨
  (t.c = tag i ∧ SameFree t.a t.b)

def coeff (t : Triple I) := charge t.a + charge t.b + charge t.c

theorem charge_range (f : Face I) : -1 ≤ charge f ∧ charge f ≤ 1 := by
  cases f <;> simp [charge]

theorem range (t : Triple I) : -3 ≤ coeff t ∧ coeff t ≤ 3 := by
  have x := charge_range t.a
  have y := charge_range t.b
  have z := charge_range t.c
  unfold coeff
  omega

theorem shape (t : Triple I) : WeightTwo (coeff t) ↔ ∃ i, TwoOne t i := by
  obtain ⟨a,b,c⟩ := t
  cases a <;> cases b <;> cases c <;>
    simp [WeightTwo,coeff,charge,TwoOne,SameFree]

variable [DecidableEq I]

def bit : Face I → I → Bool
  | pos, _ | neg, _ => false
  | tag i, j => decide (i = j)

def relation (t : Triple I) : Vector I :=
  ⟨coeff t,fun i => xor (xor (bit t.a i) (bit t.b i)) (bit t.c i)⟩

theorem single_bit {t : Triple I} {i : I} (h : TwoOne t i) (j : I) :
    (relation t).bits j = decide (i = j) := by
  obtain ⟨a,b,c⟩ := t
  simp only [TwoOne,SameFree] at h
  rcases h with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
    ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
    simp [relation,bit]

theorem triple_iff (t : Triple I) : HasFour (relation t) ↔ ∃ i, TwoOne t i := by
  constructor
  · intro yes
    exact (shape t).mp (coefficient (r := relation t) (range t) yes).1
  rintro ⟨i,h⟩
  have active : Active (relation t) := ⟨i,by rw [single_bit h]; simp⟩
  exact ⟨_,witness ((shape t).mpr ⟨i,h⟩) active⟩

def UpToSign (r s : Vector I) :=
  (r.free = s.free ∨ r.free = -s.free) ∧ ∀ i, r.bits i = s.bits i

theorem common_tag {t u : Triple I} {i : I} (same : UpToSign (relation t) (relation u))
    (h : TwoOne t i) : TwoOne u i := by
  have old := (shape t).mpr ⟨i,h⟩
  have eq : coeff t = coeff u ∨ coeff t = -coeff u := same.1
  have new : WeightTwo (coeff u) := by unfold WeightTwo at *; omega
  obtain ⟨j,hj⟩ := (shape u).mp new
  have e := same.2 i
  rw [single_bit h,single_bit hj] at e
  have ji : j = i := of_decide_eq_true (e.symm.trans (decide_eq_true rfl))
  exact ji ▸ hj

/-- On a circuit whose reduced edge relations agree up to sign,
    order four holds exactly when all edges show the same 2+1 pattern.
    The two free signs agree locally, their orientation may change at
    other edges, and the exceptional tag is unique over the circuit. -/
theorem circuit_iff {E : Type} (faces : E → Triple I) (base : E)
    (agree : ∀ e, UpToSign (relation (faces base)) (relation (faces e))) :
    HasFour (relation (faces base)) ↔
      ∃ i, (∀ e, TwoOne (faces e) i) ∧ (∀ e j, TwoOne (faces e) j → i = j) := by
  constructor
  · intro yes
    obtain ⟨i,h⟩ := (triple_iff _).mp yes
    have all : ∀ e, TwoOne (faces e) i := fun e => common_tag (agree e) h
    refine ⟨i,all,?_⟩
    intro e j hj
    have v := (single_bit (all e) j).symm.trans (single_bit hj j)
    exact of_decide_eq_true (v.trans (decide_eq_true rfl))
  rintro ⟨i,all,_⟩
  exact (triple_iff _).mpr ⟨i,all base⟩

omit [DecidableEq I] in
/-- With no free generator even before imposing the last relation,
    every representative has zero free entry and dies upon doubling. -/
theorem elementary (r v : Vector I) (zero : v.free = 0) : Killed r v 2 := by
  apply (killed_even (by decide)).mpr
  exact ⟨0,by simp [zero],.inl rfl⟩

/-- The coefficient bound matters. A relation on four free occurrences
    already allows order four without any order-two component. -/
theorem four_occurrences :
    HasFour (⟨4,fun _ => false⟩ : Vector Empty) := by
  refine ⟨generator Empty,?_,?_⟩
  · exact (killed_even (by decide)).mpr ⟨1,rfl,.inr (by rintro ⟨i,_⟩; cases i)⟩
  intro killed
  obtain ⟨k,h,_⟩ := (killed_even (by decide : (2 : Int) % 2 = 0)).mp killed
  change 2 * 1 = k * 4 at h
  omega

end TorsionCircuit
