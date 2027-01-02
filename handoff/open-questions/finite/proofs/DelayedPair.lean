-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import BoxReadings
import Lean.Elab.Tactic

/-!
Two boxes with five labelled openings, one with six sliders and one with four.
Every play of at most five crossings costs the same in both. The play
0 1 2 3 4 1 0 costs 73 in the first and 75 in the second at unit rail price.
Inside each box the openings are separate, avoid the reset and have positive
width on every slider. SixSliders.lean proves that six and four are least.

See research/spaces/delayed_sliders.md.
-/

namespace DelayedPair
open BoxReadings

abbrev Label := Fin 5

/-- Closes a true Boolean equation e = true by Eq.refl true. The kernel
    alone evaluates e. No axiom is added. -/
elab "kernel_eval" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``true))

/-- Low and high ends at the five openings. Unit price. -/
def slider (v : Label → Nat × Nat) (ord : ∀ a, (v a).1 ≤ (v a).2) (top : ∀ a, (v a).2 ≤ 6) :
    Slider Label where
  opening a := ⟨(v a).1, (v a).2, ord a⟩
  ceiling := 6
  bounded := top
  price := 1

def row (a b c d e : Nat × Nat) : Label → Nat × Nat
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

def six : List (Slider Label) := [
  slider (row (4,5) (2,4) (2,4) (2,3) (0,1)) (by decide) (by decide),
  slider (row (4,5) (2,4) (0,1) (2,4) (2,3)) (by decide) (by decide),
  slider (row (4,5) (2,4) (2,3) (0,1) (2,4)) (by decide) (by decide),
  slider (row (2,3) (0,1) (0,2) (0,2) (0,1)) (by decide) (by decide),
  slider (row (2,3) (0,1) (0,2) (0,1) (0,2)) (by decide) (by decide),
  slider (row (3,4) (0,1) (0,1) (0,2) (0,2)) (by decide) (by decide)]

def four : List (Slider Label) := [
  slider (row (5,6) (2,5) (2,4) (2,4) (0,1)) (by decide) (by decide),
  slider (row (5,6) (2,4) (0,1) (2,5) (2,4)) (by decide) (by decide),
  slider (row (5,6) (2,4) (2,4) (0,1) (2,5)) (by decide) (by decide),
  slider (row (4,5) (0,2) (0,4) (0,3) (0,3)) (by decide) (by decide)]

/-- Some slider keeps any two openings apart. -/
def Separate (ss : List (Slider Label)) : Prop :=
  ∀ a b, a ≠ b → ∃ s ∈ ss, (s.opening a).hi < (s.opening b).lo ∨ (s.opening b).hi < (s.opening a).lo

/-- No opening contains the reset, and no side has zero length. -/
def Solid (ss : List (Slider Label)) : Prop :=
  ∀ a, (∃ s ∈ ss, 0 < (s.opening a).lo) ∧ ∀ s ∈ ss, (s.opening a).lo < (s.opening a).hi

theorem six_box : six.length = 6 ∧ Separate six ∧ Solid six := by
  unfold Separate Solid; decide

theorem four_box : four.length = 4 ∧ Separate four ∧ Solid four := by
  unfold Separate Solid; decide

/-- All words of a given length. -/
def words : Nat → List (List Label)
  | 0 => [[]]
  | n+1 => [0,1,2,3,4].bind fun a => (words n).map (a :: ·)

theorem mem_words (w : List Label) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    have h : ∀ a : Label, a ∈ ([0,1,2,3,4] : List Label) := by decide
    exact List.mem_bind.mpr ⟨a, h a, List.mem_map.mpr ⟨w, ih, rfl⟩⟩

theorem table : ((List.range 6).all fun n => (words n).all fun w =>
    Nat.beq (handleCost six w) (handleCost four w)) = true := by kernel_eval

theorem early (p : Nat) (w : List Label) (h : w.length ≤ 5) : Match p six four w := by
  have t := List.all_eq_true.mp table w.length (List.mem_range.mpr (by omega))
  have e := Nat.eq_of_beq_eq_true (List.all_eq_true.mp t w (mem_words w))
  unfold Match total
  rw [e]

theorem late : total 1 six [0,1,2,3,4,1,0] = 73 ∧ total 1 four [0,1,2,3,4,1,0] = 75 := by decide

theorem differ (p : Nat) : ¬ Match p six four [0,1,2,3,4,1,0] := by
  have a : handleCost six [0,1,2,3,4,1,0] = 64 := by decide
  have b : handleCost four [0,1,2,3,4,1,0] = 66 := by decide
  unfold Match total
  rw [a, b]; omega

end DelayedPair
#print axioms DelayedPair.six_box
#print axioms DelayedPair.four_box
#print axioms DelayedPair.early
#print axioms DelayedPair.differ
