prelude
import Init

/- The four-number exception for the gate timing problem.
   Each shortest word inserts the gate once into a permutation of A,B,C,D.
   A face is encoded by its four membership bits. -/
namespace GateFour

inductive Key where
  | A | B | C | D
  deriving DecidableEq
open Key

abbrev Bit := Fin 2

/-- All singletons and the empty face are present. Other faces use bits. -/
structure Board where
  ab : Bit
  ac : Bit
  ad : Bit
  bc : Bit
  bd : Bit
  cd : Bit
  abc : Bit
  abd : Bit
  acd : Bit
  bcd : Bit
  full : Bit

def face (K : Board) : Bool → Bool → Bool → Bool → Bit
  | true,true,true,true => K.full
  | true,true,true,false => K.abc
  | true,true,false,true => K.abd
  | true,false,true,true => K.acd
  | false,true,true,true => K.bcd
  | true,true,false,false => K.ab
  | true,false,true,false => K.ac
  | true,false,false,true => K.ad
  | false,true,true,false => K.bc
  | false,true,false,true => K.bd
  | false,false,true,true => K.cd
  | _,_,_,_ => 1

def accepts (K : Board) (s : Key → Bool) : Bit := face K (s A) (s B) (s C) (s D)

structure Closed (K : Board) : Prop where
  abc : K.abc = 1 → K.ab = 1 ∧ K.ac = 1 ∧ K.bc = 1
  abd : K.abd = 1 → K.ab = 1 ∧ K.ad = 1 ∧ K.bd = 1
  acd : K.acd = 1 → K.ac = 1 ∧ K.ad = 1 ∧ K.cd = 1
  bcd : K.bcd = 1 → K.bc = 1 ∧ K.bd = 1 ∧ K.cd = 1
  full : K.full = 1 → K.abc = 1 ∧ K.abd = 1 ∧ K.acd = 1 ∧ K.bcd = 1

def orders : List (List Key) :=
  [[A,B,C,D],[A,B,D,C],[A,C,B,D],[A,C,D,B],[A,D,B,C],[A,D,C,B],
   [B,A,C,D],[B,A,D,C],[B,C,A,D],[B,C,D,A],[B,D,A,C],[B,D,C,A],
   [C,A,B,D],[C,A,D,B],[C,B,A,D],[C,B,D,A],[C,D,A,B],[C,D,B,A],
   [D,A,B,C],[D,A,C,B],[D,B,A,C],[D,B,C,A],[D,C,A,B],[D,C,B,A]]

theorem distinct : orders.Nodup := by decide

theorem four (a b c d : Key) :
    [a,b,c,d] ∈ orders ↔ [a,b,c,d].Perm [A,B,C,D] := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem complete (w : List Key) : w ∈ orders ↔ w.Perm [A,B,C,D] := by
  have len : w ∈ orders ∨ w.Perm [A,B,C,D] → w.length = 4 := by
    intro h
    rcases h with mem | perm
    · have ok : ∀ s ∈ orders, s.length = 4 := by
        intro s hs
        simp [orders] at hs
        rcases hs with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_ <;> subst s <;> rfl
      exact ok w mem
    · exact perm.length_eq
  by_cases h : w ∈ orders ∨ w.Perm [A,B,C,D]
  · have l := len h
    match w with
    | [a,b,c,d] => exact four a b c d
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l
  · exact ⟨fun x => False.elim (h (Or.inl x)),fun x => False.elim (h (Or.inr x))⟩

/-- Insert the gate after r numbered flips. The observed numbered slot j
    is zero based in the whole five-step word, including the gate. -/
def vote (K : Board) (x : Key) (r j : Nat) (w : List Key) : Nat :=
  if r = 0 ∨ r > 4 ∨ j = r then 0
  else if w[if j < r then j else j-1]? = some x then
    (accepts K (fun y => (w.take r).contains y)).val
  else 0

def bin (K : Board) (x : Key) (r j : Nat) : Nat :=
  orders.foldr (fun w n => vote K x r j w + n) 0

def SameTiming (K H : Board) : Prop := ∀ x r j, bin K x r j = bin H x r j

def degree (K : Board) : Key → Nat
  | A => K.ab.val + K.ac.val + K.ad.val
  | B => K.ab.val + K.bc.val + K.bd.val
  | C => K.ac.val + K.bc.val + K.cd.val
  | D => K.ad.val + K.bd.val + K.cd.val

def opposite (K : Board) : Key → Bit
  | A => K.bcd
  | B => K.acd
  | C => K.abd
  | D => K.abc

/-- Gate third, watched number first. Each incident edge allows two tails. -/
theorem pairs (K : Board) (x : Key) : bin K x 2 0 = 2 * degree K x := by
  cases x <;> simp [bin,orders,List.foldr,vote,accepts,List.contains,face,degree] <;> omega

/-- Gate fourth, watched number last. A triangle has six orders. -/
theorem triangles (K : Board) (x : Key) : bin K x 3 4 = 6 * (opposite K x).val := by
  cases x <;> simp [bin,orders,List.foldr,vote,accepts,List.contains,face,opposite] <;> omega

theorem top (K : Board) : bin K A 4 0 = 6 * K.full.val := by
  simp [bin,orders,List.foldr,vote,accepts,List.contains,face]
  omega

/-- Nine bins already suffice. -/
structure Tests (K H : Board) : Prop where
  pair : ∀ x, bin K x 2 0 = bin H x 2 0
  triangle : ∀ x, bin K x 3 4 = bin H x 3 4
  full : bin K A 4 0 = bin H A 4 0

variable {K H : Board}

theorem Tests.degrees (h : Tests K H) (x : Key) : degree K x = degree H x := by
  have eq := h.pair x
  rw [pairs,pairs] at eq
  omega

theorem Tests.triples (h : Tests K H) (x : Key) : opposite K x = opposite H x := by
  have eq := h.triangle x
  rw [triangles,triangles] at eq
  apply Fin.ext
  omega

theorem Tests.tops (h : Tests K H) : K.full = H.full := by
  have eq := h.full
  rw [top,top] at eq
  apply Fin.ext
  omega

inductive Relabel where
  | keep | bc | bd | cd

def relabel : Relabel → Key → Key
  | .bc,B => C
  | .bc,C => B
  | .bd,B => D
  | .bd,D => B
  | .cd,C => D
  | .cd,D => C
  | _,x => x

theorem inverse (p : Relabel) (x : Key) : relabel p (relabel p x) = x := by
  cases p <;> cases x <;> rfl

def rename (K : Board) : Relabel → Board
  | .keep => K
  | .bc => {K with ab := K.ac, ac := K.ab, bd := K.cd, cd := K.bd,
                    abd := K.acd, acd := K.abd}
  | .bd => {K with ab := K.ad, ad := K.ab, bc := K.cd, cd := K.bc,
                    abc := K.acd, acd := K.abc}
  | .cd => {K with ac := K.ad, ad := K.ac, bc := K.bd, bd := K.bc,
                    abc := K.abd, abd := K.abc}

theorem transport (K : Board) (p : Relabel) (s : Key → Bool) :
    accepts (rename K p) s = accepts K (s ∘ relabel p) := by
  cases p <;> simp only [accepts,Function.comp_apply,relabel]
  all_goals cases s A <;> cases s B <;> cases s C <;> cases s D <;> rfl

def Edges (K H : Board) : Prop :=
  K.ab.val = H.ab.val ∧ K.ac.val = H.ac.val ∧ K.ad.val = H.ad.val ∧
  K.bc.val = H.bc.val ∧ K.bd.val = H.bd.val ∧ K.cd.val = H.cd.val

theorem equalBoard (edges : Edges K H) (triples : ∀ x, opposite K x = opposite H x)
    (full : K.full = H.full) : K = H := by
  obtain ⟨e,f,g,h,i,j⟩ := edges
  have ab := Fin.ext e
  have ac := Fin.ext f
  have ad := Fin.ext g
  have bc := Fin.ext h
  have bd := Fin.ext i
  have cd := Fin.ext j
  have abc := triples D
  have abd := triples C
  have acd := triples B
  have bcd := triples A
  cases K
  cases H
  simp_all [opposite]

/-- If a pair of edges incident to A changes, interchanging their other
    endpoints fixes all six edge indicators simultaneously. -/
theorem edgePermutation (h : ∀ x, degree K x = degree H x) :
    ∃ p, Edges (rename K p) H := by
  have ha := h A
  have hb := h B
  have hc := h C
  have hd := h D
  simp only [degree] at ha hb hc hd
  by_cases e : K.ab.val = H.ab.val
  · by_cases f : K.ac.val = H.ac.val
    · exact ⟨.keep,by simp only [rename,Edges]; omega⟩
    · exact ⟨.cd,by simp only [rename,Edges]; omega⟩
  · by_cases f : K.ac.val = H.ac.val
    · exact ⟨.bd,by simp only [rename,Edges]; omega⟩
    · exact ⟨.bc,by simp only [rename,Edges]; omega⟩

/-- Equal degrees and any common filled triangle determine all six edges. -/
theorem noTriangle (closedK : Closed K) (closedH : Closed H) (h : Tests K H)
    (diff : ¬ Edges K H) (x : Key) : opposite K x ≠ 1 := by
  intro present
  have common := (h.triples x).symm.trans present
  have ha := h.degrees A
  have hb := h.degrees B
  have hc := h.degrees C
  have hd := h.degrees D
  simp only [degree] at ha hb hc hd
  apply diff
  unfold Edges
  cases x with
  | A =>
    have a := closedK.bcd present
    have b := closedH.bcd common
    simp [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2] at ha hb hc hd ⊢
    omega
  | B =>
    have a := closedK.acd present
    have b := closedH.acd common
    simp [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2] at ha hb hc hd ⊢
    omega
  | C =>
    have a := closedK.abd present
    have b := closedH.abd common
    simp [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2] at ha hb hc hd ⊢
    omega
  | D =>
    have a := closedK.abc present
    have b := closedH.abc common
    simp [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2] at ha hb hc hd ⊢
    omega

/-- Identity or one transposition fixing A identifies the entire complex.
    This conclusion needs only the nine histogram bins in Tests. -/
theorem nine (closedK : Closed K) (closedH : Closed H) (h : Tests K H) :
    ∃ p, rename K p = H := by
  by_cases eq : Edges K H
  · exact ⟨.keep,equalBoard eq h.triples h.tops⟩
  obtain ⟨p,hp⟩ := edgePermutation h.degrees
  have absent (x) : opposite K x = 0 := by
    have ne := noTriangle closedK closedH h eq x
    have lt : (opposite K x).val < 2 := (opposite K x).isLt
    by_cases e : (opposite K x).val = 1
    · exact False.elim (ne (Fin.ext e))
    · exact Fin.ext (show (opposite K x).val = 0 by omega)
  refine ⟨p,equalBoard hp ?_ ?_⟩
  · intro x
    rw [← h.triples x,absent]
    have a := absent A
    have b := absent B
    have c := absent C
    have d := absent D
    simp only [opposite] at a b c d
    cases p <;> cases x <;> simp [opposite,rename,a,b,c,d]
  · cases p <;> exact h.tops

/-- Exact one-key timing laws determine the complex up to isomorphism.
    The returned relabeling is its own inverse. -/
theorem isomorphic (closedK : Closed K) (closedH : Closed H) (h : SameTiming K H) :
    ∃ f : Key → Key, (∀ x, f (f x) = x) ∧ f A = A ∧
      ∀ s, accepts H s = accepts K (s ∘ f) := by
  obtain ⟨p,hp⟩ := nine closedK closedH
    ⟨fun x => h x 2 0, fun x => h x 3 4, h A 4 0⟩
  refine ⟨relabel p,inverse p,by cases p <;> rfl,?_⟩
  rw [← hp]
  exact transport K p

end GateFour
