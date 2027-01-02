-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
namespace SphereFrames

/-! ## Two screws generate the free motions of n bodies

A screw is an infinitesimal motion of one body, with turning part w and sliding part v. It stands for
the 4 by 4 matrix with upper left block the cross product with w and last column v. -/

@[ext] structure Screw where
  w1 : Int
  w2 : Int
  w3 : Int
  v1 : Int
  v2 : Int
  v3 : Int
deriving DecidableEq

namespace Screw

def plus (a b : Screw) : Screw :=
  ⟨a.w1+b.w1, a.w2+b.w2, a.w3+b.w3, a.v1+b.v1, a.v2+b.v2, a.v3+b.v3⟩

def scale (m : Int) (a : Screw) : Screw := ⟨m*a.w1, m*a.w2, m*a.w3, m*a.v1, m*a.v2, m*a.v3⟩

/-- The Lie bracket: w x w' and w x v' + v x w'. -/
def bracket (a b : Screw) : Screw :=
  ⟨a.w2*b.w3-a.w3*b.w2, a.w3*b.w1-a.w1*b.w3, a.w1*b.w2-a.w2*b.w1,
   (a.w2*b.v3-a.w3*b.v2)+(a.v2*b.w3-a.v3*b.w2),
   (a.w3*b.v1-a.w1*b.v3)+(a.v3*b.w1-a.v1*b.w3),
   (a.w1*b.v2-a.w2*b.v1)+(a.v1*b.w2-a.v2*b.w1)⟩

/-- The matrix of a screw, by rows. -/
def matrix (a : Screw) : Nat → Nat → Int
  | 0, 1 => -a.w3 | 0, 2 => a.w2 | 0, 3 => a.v1
  | 1, 0 => a.w3 | 1, 2 => -a.w1 | 1, 3 => a.v2
  | 2, 0 => -a.w2 | 2, 1 => a.w1 | 2, 3 => a.v3
  | _, _ => 0

def product (p q : Nat → Nat → Int) (i j : Nat) : Int :=
  p i 0 * q 0 j + p i 1 * q 1 j + p i 2 * q 2 j + p i 3 * q 3 j

/-- The bracket is the commutator of matrices, so it is the Lie bracket of the motion group. -/
theorem bracket_matrix (a b : Screw) (i j : Nat) (hi : i < 4) (hj : j < 4) :
    matrix (bracket a b) i j = product a.matrix b.matrix i j - product b.matrix a.matrix i j := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;>
    simp [matrix, product, bracket, Int.mul_comm] <;> omega

theorem bracket_scale (m q : Int) (a b : Screw) :
    bracket (scale m a) (scale q b) = scale (m*q) (bracket a b) := by
  have e : ∀ s t : Int, m*s*(q*t) = m*q*(s*t) := fun s t => by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm s q t]
  ext <;> simp only [bracket, scale, e, Int.mul_add, Int.mul_sub]

end Screw
open Screw

/-- A motion of n bodies gives a screw to each body. -/
abbrev Motion (n : Nat) := Fin n → Screw

/-- Everything that two motions x and y generate by sums, integer multiples and brackets. -/
inductive Made {n : Nat} (x y : Motion n) : Motion n → Prop
  | first : Made x y x
  | second : Made x y y
  | plus {a b} : Made x y a → Made x y b → Made x y fun k => (a k).plus (b k)
  | scale (m : Int) {a} : Made x y a → Made x y fun k => (a k).scale m
  | bracket {a b} : Made x y a → Made x y b → Made x y fun k => (a k).bracket (b k)

/-- Body i moves by a, every other body rests. -/
def alone {n : Nat} (i : Fin n) (a : Screw) : Motion n := fun k => if k = i then a else ⟨0,0,0,0,0,0⟩

/-- Body number k turns about the first axis at speed k+1. -/
def turns (n : Nat) : Motion n := fun k => ⟨k.val+1,0,0,0,0,0⟩

/-- Every body turns about the second axis and slides along it at the same speed. -/
def drills (n : Nat) : Motion n := fun _ => ⟨0,1,0,0,1,0⟩

section two
variable {n : Nat}

/-- Some nonzero multiple of the motion a of body i alone is generated. -/
def Has (i : Fin n) (a : Screw) : Prop :=
  ∃ m : Int, m ≠ 0 ∧ Made (turns n) (drills n) (alone i (a.scale m))

theorem Has.bracket {i : Fin n} {a b : Screw} (ha : Has i a) (hb : Has i b) : Has i (a.bracket b) := by
  obtain ⟨m, hm, ha⟩ := ha
  obtain ⟨q, hq, hb⟩ := hb
  refine ⟨m*q, Int.mul_ne_zero hm hq, ?_⟩
  have h := Made.bracket ha hb
  have e : (fun k => (alone i (a.scale m) k).bracket (alone i (b.scale q) k)) =
      alone i ((a.bracket b).scale (m*q)) := by
    funext k
    unfold alone
    by_cases h : k = i
    · simp only [if_pos h]; exact bracket_scale m q a b
    · simp only [if_neg h]; rfl
  rw [e] at h; exact h

theorem Has.sum {i : Fin n} {a b : Screw} (s t : Int) (ha : Has i a) (hb : Has i b) :
    Has i ((a.scale s).plus (b.scale t)) := by
  obtain ⟨m, hm, ha⟩ := ha
  obtain ⟨q, hq, hb⟩ := hb
  refine ⟨m*q, Int.mul_ne_zero hm hq, ?_⟩
  have h := Made.plus (Made.scale (q*s) ha) (Made.scale (m*t) hb)
  have e : (fun k => ((alone i (a.scale m) k).scale (q*s)).plus ((alone i (b.scale q) k).scale (m*t))) =
      alone i (((a.scale s).plus (b.scale t)).scale (m*q)) := by
    funext k
    unfold alone
    by_cases h : k = i
    · simp only [if_pos h]
      ext <;> simp only [Screw.plus, Screw.scale, Int.mul_add] <;>
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    · simp only [if_neg h]; ext <;> simp [Screw.plus, Screw.scale]
  rw [e] at h; exact h

theorem Has.divide {i : Fin n} {a : Screw} (s : Int) (hs : s ≠ 0) (h : Has i (a.scale s)) : Has i a := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m*s, Int.mul_ne_zero hm hs, ?_⟩
  have e : (a.scale s).scale m = a.scale (m*s) := by
    ext <;> simp only [Screw.scale, Int.mul_assoc]
  rw [e] at h; exact h

theorem Has.turn {i : Fin n} {a : Screw} (h : Has i a) : Has i (Screw.bracket ⟨1,0,0,0,0,0⟩ a) := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨((i.val:Int)+1)*m, Int.mul_ne_zero (by omega) hm, ?_⟩
  have h := Made.bracket Made.first h
  have e : (fun k => (turns n k).bracket (alone i (a.scale m) k)) =
      alone i ((Screw.bracket ⟨1,0,0,0,0,0⟩ a).scale (((i.val:Int)+1)*m)) := by
    funext k
    unfold alone
    by_cases h : k = i
    · subst h
      simp only [if_pos]
      rw [← bracket_scale]
      congr 1
      ext <;> simp [turns, Screw.scale]
    · simp only [if_neg h]; ext <;> simp [turns, Screw.bracket]
  rw [e] at h; exact h

theorem Has.as {i : Fin n} {a b : Screw} (h : Has i a) (e : a = b) : Has i b := e ▸ h

/-- The product of (j+1)^2 - (k+1)^2 over the numbers j in a list. -/
def gap : List Nat → Nat → Int
  | [], _ => 1
  | j :: l, k => (((j:Int)+1)*((j:Int)+1) - ((k:Int)+1)*((k:Int)+1)) * gap l k

theorem gap_zero {l : List Nat} {k : Nat} (h : k ∈ l) : gap l k = 0 := by
  induction l with
  | nil => cases h
  | cons j l r =>
    unfold gap
    cases h with
    | head => rw [Int.sub_self, Int.zero_mul]
    | tail _ h => rw [r h, Int.mul_zero]

theorem gap_ne {l : List Nat} {k : Nat} (h : k ∉ l) : gap l k ≠ 0 := by
  induction l with
  | nil => exact (by decide : (1:Int) ≠ 0)
  | cons j l r =>
    unfold gap
    refine Int.mul_ne_zero ?_ (r fun h' => h (List.mem_cons_of_mem _ h'))
    intro e
    have ne : j ≠ k := fun e => h (e ▸ List.mem_cons_self _ _)
    have q : ((j:Int)+1)*((j:Int)+1) = ((k:Int)+1)*((k:Int)+1) := by omega
    have q' : (j+1)*(j+1) = (k+1)*(k+1) := by exact_mod_cast q
    rcases Nat.lt_or_gt_of_ne ne with o | o
    · have := Nat.mul_lt_mul_of_lt_of_lt (show j+1 < k+1 by omega) (show j+1 < k+1 by omega)
      omega
    · have := Nat.mul_lt_mul_of_lt_of_lt (show k+1 < j+1 by omega) (show k+1 < j+1 by omega)
      omega

/-- Bracketing twice with the turns multiplies body k by -(k+1)^2, so bodies can be separated. -/
theorem separate (l : List Nat) :
    Made (turns n) (drills n) fun k => (drills n k).scale (gap l k.val) := by
  induction l with
  | nil =>
    have h : Made (turns n) (drills n) (drills n) := Made.second
    have e : (fun k : Fin n => (drills n k).scale (gap [] k.val)) = drills n := by
      funext k; ext <;> simp [drills, gap, Screw.scale]
    rw [e]; exact h
  | cons j l h =>
    have k2 := Made.bracket Made.first (Made.bracket Made.first h)
    have s := Made.plus (Made.scale (((j:Int)+1)*((j:Int)+1)) h) k2
    have e : (fun k : Fin n => (drills n k).scale (gap (j :: l) k.val)) = fun k =>
        (((drills n k).scale (gap l k.val)).scale (((j:Int)+1)*((j:Int)+1))).plus
          ((turns n k).bracket ((turns n k).bracket ((drills n k).scale (gap l k.val)))) := by
      funext k
      ext <;> simp [drills, turns, gap, Screw.scale, Screw.plus, Screw.bracket, Int.sub_mul,
        Int.mul_assoc, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.neg_add]
    rw [e]; exact s

theorem has_drill (i : Fin n) : Has i ⟨0,1,0,0,1,0⟩ := by
  let l := (List.range n).filter (· ≠ i.val)
  have hi : i.val ∉ l := by simp [l]
  refine ⟨gap l i.val, gap_ne hi, ?_⟩
  have h := separate (n := n) l
  have e : (fun k : Fin n => (drills n k).scale (gap l k.val)) =
      alone i (scale (gap l i.val) ⟨0,1,0,0,1,0⟩) := by
    funext k
    unfold alone
    by_cases h : k = i
    · rw [if_pos h, h]; rfl
    · rw [if_neg h]
      have : k.val ∈ l := by
        simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨k.isLt, fun e => h (Fin.ext e)⟩
      rw [gap_zero this]
      ext <;> simp [drills, Screw.scale]
  rw [e] at h; exact h

/-- The two motions `turns` and `drills` generate a nonzero multiple of each of the six basis motions
of each of the n bodies. So no proper subalgebra of the Lie algebra of free motions contains both. -/
theorem two_screws (i : Fin n) :
    Has i ⟨1,0,0,0,0,0⟩ ∧ Has i ⟨0,1,0,0,0,0⟩ ∧ Has i ⟨0,0,1,0,0,0⟩ ∧
    Has i ⟨0,0,0,1,0,0⟩ ∧ Has i ⟨0,0,0,0,1,0⟩ ∧ Has i ⟨0,0,0,0,0,1⟩ := by
  have s2 := has_drill i
  have s3 : Has i ⟨0,0,1,0,0,1⟩ := s2.turn
  have s1 : Has i ⟨1,0,0,2,0,0⟩ := s2.bracket s3
  have u3 : Has i ⟨0,0,1,0,0,3⟩ := s1.bracket s2
  have t3 : Has i ⟨0,0,0,0,0,1⟩ := Has.divide 2 (by decide) ((u3.sum 1 (-1) s3).as (by decide))
  have t2 : Has i ⟨0,0,0,0,1,0⟩ := Has.divide (-1) (by decide) t3.turn
  have t1 : Has i ⟨0,0,0,1,0,0⟩ := s2.bracket t3
  exact ⟨(s1.sum 1 (-2) t1).as (by decide), (s2.sum 1 (-1) t2).as (by decide),
    (s3.sum 1 (-1) t3).as (by decide), t1, t2, t3⟩

end two
end SphereFrames
