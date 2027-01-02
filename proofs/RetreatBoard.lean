/-!
The eleven chambers of research/tilt/corner_slope.md, where one call away from
the goal saves a call at every error budget. Append to CornerSlope.lean and
check with Lean 4.12 and --stdin.

The first part turns "safe against k lost calls" into a table of numbers.
The level of a cell is the least number of losses which spoils the rest of
the script from there. Levels are computed from the last call backwards.
-/
namespace RetreatBoard
open CornerSlope

section Levels
variable {S C : Type} [DecidableEq S] {step : S → C → S} {goal x : S} {w u v : List C} {K j k : Nat}

/-- Losing a call costs one. Hearing it moves the bead. -/
def pull (step : S → C → S) (d : S → Nat) (a : C) (i : S) := min (d i + 1) (d (step i a))

def follow (step : S → C → S) (d : S → Nat) : List C → S → Nat
  | [] => d
  | a::w => pull step (follow step d w) a

def seed (goal : S) (K : Nat) (i : S) := if i = goal then K else 0

omit [DecidableEq S] in
theorem follow_append (d : S → Nat) (u v : List C) :
    follow step d (u ++ v) = follow step (follow step d v) u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,follow,follow,ih]

/-- Below the cap, the level counts exactly how many losses are harmless. -/
theorem level_iff (w : List C) (j : Nat) (le : j < K) (x : S) :
    j < follow step (seed goal K) w x ↔ Safe step goal j x w := by
  induction w generalizing j x with
  | nil =>
    unfold follow seed Safe
    constructor
    · intro h v sub _
      rw [List.sublist_nil.mp sub]
      by_cases e : x = goal
      · exact e
      rw [if_neg e] at h
      omega
    intro h
    have e : x = goal := h [] .slnil (Nat.zero_le _)
    rw [if_pos e]
    exact le
  | cons a w ih =>
    have here := ih j le (step x a)
    unfold follow pull
    constructor
    · intro h
      refine prepend (here.mp (by omega)) ?_
      rintro i rfl
      exact (ih i (by omega) x).mp (by omega)
    intro h
    have one := here.mpr (keep h)
    have two : j < follow step (seed goal K) w x + 1 := by
      cases j with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ ((ih i (by omega) x).mpr (skip h))
    omega

theorem robust_level (k : Nat) (w : List C) :
    Robust step goal k w ↔ ∀ x, k < follow step (seed goal (k+1)) w x :=
  forall_congr' fun x => (level_iff w k (Nat.lt_succ_self k) x).symm
end Levels

/-! ## The board -/

inductive Cmd | X | Y | Z | x | y | z
  deriving DecidableEq

/-- The name of a chamber lists its x, y and z coordinates. -/
inductive Cell | c000 | c010 | c001 | c011 | c111 | c002 | c102 | c202 | c112 | c212 | c222
  deriving DecidableEq

open Cmd Cell

def goal : Cell := c222

/-- Where the bead stops after each of the six calls. -/
def step : Cell → Cmd → Cell
  | c000, .Y => c010 | c000, .Z => c002
  | c010, .Z => c011 | c010, .y => c000
  | c001, .Y => c011 | c001, .Z => c002 | c001, .z => c000
  | c011, .X => c111 | c011, .y => c001 | c011, .z => c010
  | c111, .Z => c112 | c111, .x => c011
  | c002, .X => c202 | c002, .z => c000
  | c102, .X => c202 | c102, .Y => c112 | c102, .x => c002
  | c202, .Y => c222 | c202, .x => c002
  | c112, .X => c212 | c112, .y => c102 | c112, .z => c111
  | c212, .Y => c222 | c212, .x => c112 | c212, .y => c202
  | c222, .y => c202
  | c, _ => c

/-! The table is the physical rule. Coordinates give the eleven open
cells, and a bead keeps taking unit steps until the next cell is solid. -/

abbrev Point := Int × Int × Int

def place : Cell → Point
  | c000 => (0,0,0) | c010 => (0,1,0) | c001 => (0,0,1) | c011 => (0,1,1) | c111 => (1,1,1)
  | c002 => (0,0,2) | c102 => (1,0,2) | c202 => (2,0,2) | c112 => (1,1,2) | c212 => (2,1,2)
  | c222 => (2,2,2)

def cells : List Cell := [c000,c010,c001,c011,c111,c002,c102,c202,c112,c212,c222]

def next (a : Cmd) (p : Point) : Point :=
  match a with
  | .X => (p.1+1,p.2.1,p.2.2) | .x => (p.1-1,p.2.1,p.2.2)
  | .Y => (p.1,p.2.1+1,p.2.2) | .y => (p.1,p.2.1-1,p.2.2)
  | .Z => (p.1,p.2.1,p.2.2+1) | .z => (p.1,p.2.1,p.2.2-1)

def openAt (p : Point) : Option Cell := cells.find? fun c => decide (place c = p)

inductive Slides (a : Cmd) : Cell → Cell → Prop
  | stop {c : Cell} : openAt (next a (place c)) = none → Slides a c c
  | move {c d e : Cell} : openAt (next a (place c)) = some d → Slides a d e → Slides a c e

theorem slides (c : Cell) (a : Cmd) : Slides a c (step c a) := by
  cases c <;> cases a <;>
    first
    | exact .stop rfl
    | exact .move rfl (.stop rfl)
    | exact .move rfl (.move rfl (.stop rfl))

theorem slides_once {a : Cmd} {c d e : Cell} (h : Slides a c d) (k : Slides a c e) : d = e := by
  induction h with
  | stop h =>
    cases k with
    | stop _ => rfl
    | move g _ => rw [h] at g; contradiction
  | move h _ ih =>
    cases k with
    | stop g => rw [h] at g; contradiction
    | move g k =>
      rw [h] at g
      cases g
      exact ih k

def A : List Cmd := [.X,.Y,.Z]

/-! ## Lower bounds -/

def corner : Corner step goal A where
  distinct := by decide
  below := fun a c => match a with
    | .X => (place c).1 < 2
    | .Y => (place c).2.1 < 2
    | .Z => (place c).2.2 < 2
    | _ => False
  witness := by
    intro a h
    refine ⟨c000,?_⟩
    cases a <;> first | decide | exact absurd h (by decide)
  persist := by
    intro a h c b ne low
    cases a <;> first | exact absurd h (by decide) | skip
    all_goals cases c <;> cases b <;> first | exact absurd rfl ne | (revert low; decide)
  idle := by
    intro a h c no
    cases a <;> first | exact absurd h (by decide) | skip
    all_goals cases c <;> first | rfl | exact absurd (by decide) no
  top := by
    intro a h
    cases a <;> first | exact absurd h (by decide) | decide

/-- Forward calls still needed from each chamber. -/
def left : Cell → Nat
  | c010 => 5 | c000 => 3 | c001 => 3 | c011 => 4 | c111 => 3
  | c002 => 2 | c102 => 2 | c112 => 2 | c202 => 1 | c212 => 1 | c222 => 0

theorem left_drop (c : Cell) {a : Cmd} (h : a ∈ A) : left c ≤ left (step c a) + 1 := by
  cases a <;> first | exact absurd h (by decide) | (cases c <;> decide)

theorem left_run {w : List Cmd} (pos : w ⊆ A) (c : Cell) :
    left c ≤ left (CornerSlope.run step c w) + w.length := by
  induction w generalizing c with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    have := left_drop c (pos (List.mem_cons_self a w))
    have := ih (fun _ h => pos (List.mem_cons_of_mem _ h)) (step c a)
    rw [List.length_cons,CornerSlope.run]
    omega

/-- Without a retreat, five calls are needed before any are lost, and
three more for every call that may be lost. -/
theorem positive_bound {k : Nat} {w : List Cmd} (pos : w ⊆ A)
    (h : Robust step goal k w) : 3*k+5 ≤ w.length := by
  have := positive_lower corner h pos (n := 5) (by
    intro u sub win
    have := left_run sub c010
    rw [win c010 u (.refl _) (Nat.le_add_right _ _)] at this
    simpa [left,goal] using this)
  have e : A.length = 3 := rfl
  rw [e] at this
  omega

theorem signed_bound {k : Nat} {w : List Cmd} (h : Robust step goal k w) :
    3*k+4 ≤ w.length := by
  have paid := bill corner h
  have e : A.length = 3 := rfl
  rw [e] at paid
  by_cases free : outside A w = 0
  · have pos : w ⊆ A := by
      intro a ha
      by_cases m : a ∈ A
      · exact m
      have : a ∈ w.filter fun c => !decide (c ∈ A) :=
        List.mem_filter.mpr ⟨ha,by simp [m]⟩
      rw [List.eq_nil_of_length_eq_zero free] at this
      cases this
    have := positive_bound pos h
    omega
  omega

/-! ## The two scripts -/

def pairs : Nat → List Cmd
  | 0 => []
  | n+1 => .Z :: .X :: pairs n

theorem pairs_length (n : Nat) : (pairs n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pairs,List.length_cons,List.length_cons,ih]; omega

/-- Levels needed for the two scripts. The right column has level r, the
three cells one pair short of it have level t, and the two left cells in
the middle row need one pair more and have level m. -/
def table (K r t m : Nat) : Cell → Nat
  | c222 => K
  | c202 | c212 => r
  | c002 | c102 | c112 | c000 | c001 | c111 => t
  | c010 | c011 => m

theorem after_Y (K n : Nat) (le : n ≤ K) :
    follow step (seed goal K) (List.replicate n .Y) = table K n 0 0 := by
  induction n with
  | zero =>
    funext c
    cases c <;> rfl
  | succ n ih =>
    rw [List.replicate_succ,follow,ih (by omega)]
    funext c
    cases c <;> simp only [pull,step,table] <;> omega

/-- The first pair repairs six cells once, every later pair repairs all. -/
theorem after_pairs (K n : Nat) (le : n ≤ K) :
    follow step (table K K 0 0) (pairs n) = table K K n (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,follow,follow,ih (by omega)]
    funext c
    cases c <;> simp only [pull,step,table] <;> omega

theorem one_more (K : Nat) :
    follow step (table K K 0 0) (pairs (K+1)) = table K K K K := by
  rw [pairs,follow,follow,after_pairs K K (Nat.le_refl _)]
  funext c
  cases c <;> simp only [pull,step,table] <;> omega

def signed (k : Nat) : List Cmd := .y :: (pairs (k+1) ++ List.replicate (k+1) .Y)
def positive (k : Nat) : List Cmd := pairs (k+2) ++ List.replicate (k+1) .Y

theorem signed_safe (k : Nat) : Robust step goal k (signed k) := by
  rw [robust_level]
  intro c
  rw [signed,follow,follow_append,after_Y _ _ (Nat.le_refl _),after_pairs _ _ (Nat.le_refl _)]
  cases c <;> simp only [pull,step,table] <;> omega

theorem positive_safe (k : Nat) : Robust step goal k (positive k) := by
  rw [robust_level]
  intro c
  rw [positive,follow_append,after_Y _ _ (Nat.le_refl _),one_more]
  cases c <;> simp only [table] <;> omega

theorem signed_length (k : Nat) : (signed k).length = 3*k+4 := by
  rw [signed,List.length_cons,List.length_append,pairs_length,List.length_replicate]
  omega

theorem positive_length (k : Nat) : (positive k).length = 3*k+5 := by
  rw [positive,List.length_append,pairs_length,List.length_replicate]
  omega

theorem positive_sub (k : Nat) : positive k ⊆ A := by
  have p : ∀ n, pairs n ⊆ A := by
    intro n
    induction n with
    | zero => exact fun _ h => by cases h
    | succ n ih =>
      intro a h
      rcases List.mem_cons.mp h with rfl|h
      · decide
      rcases List.mem_cons.mp h with rfl|h
      · decide
      exact ih h
  intro a h
  rcases List.mem_append.mp h with h|h
  · exact p _ h
  rw [List.eq_of_mem_replicate h]
  decide

/-! ## The two exact prices -/

/-- With all six calls the price is 3k+4 for every error budget k. -/
theorem price (k : Nat) : Shortest step goal k (3*k+4) :=
  ⟨⟨_,signed_safe k,signed_length k⟩,fun _ h => signed_bound h⟩

/-- With the three forward calls alone it is 3k+5. -/
theorem forward_price (k : Nat) :
    (∃ w, w ⊆ A ∧ Robust step goal k w ∧ w.length = 3*k+5) ∧
    ∀ w, w ⊆ A → Robust step goal k w → 3*k+5 ≤ w.length :=
  ⟨⟨_,positive_sub k,positive_safe k,positive_length k⟩,fun _ => positive_bound⟩

/-- Every shortest script backs away exactly once. -/
theorem one_retreat {k : Nat} {w : List Cmd} (h : Robust step goal k w)
    (len : w.length = 3*k+4) : outside A w = 1 := by
  have paid := bill corner h
  have e : A.length = 3 := rfl
  rw [e] at paid
  by_cases free : outside A w = 0
  · have pos : w ⊆ A := by
      intro a ha
      by_cases m : a ∈ A
      · exact m
      have : a ∈ w.filter fun c => !decide (c ∈ A) :=
        List.mem_filter.mpr ⟨ha,by simp [m]⟩
      rw [List.eq_nil_of_length_eq_zero free] at this
      cases this
    have := positive_bound pos h
    omega
  omega

/-- No chamber except the goal is stuck, so a forward call always helps. -/
theorem no_trap : ¬ Sink step goal A := by
  rintro ⟨c,off,all⟩
  have x := all .X (by decide)
  have y := all .Y (by decide)
  have z := all .Z (by decide)
  revert off x y z
  cases c <;> decide

end RetreatBoard
