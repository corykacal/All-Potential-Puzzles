-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import C
namespace OneLever
open Motion
variable {P V I J E : Type}

/-! ### The box -/

/-- All members of `α` and the walls get different numbers, and the walls get the largest one. -/
theorem numbers (α : Type) [l : Listed α] : ∃ f : Option α → Int, (∀ m, 0 ≤ f m) ∧
    (∀ m, f m ≤ f none) ∧ ∀ m m', m ≠ m' → f m + 1 ≤ f m' ∨ f m' + 1 ≤ f m := by
  have h : ∀ a : α, ∃ n : Nat, l.all[n]? = some a := fun a =>
    List.getElem?_of_mem (l.complete a)
  have lt : ∀ a, (h a).choose < l.all.length := fun a =>
    (List.getElem?_eq_some.1 (h a).choose_spec).1
  refine ⟨fun | none => l.all.length | some a => (h a).choose, ?_, ?_, ?_⟩
  · rintro (_ | a) <;> simp only <;> omega
  · rintro (_ | a) <;> simp only
    · omega
    · have := lt a; omega
  · rintro (_ | a) (_ | b) ne
    · exact absurd rfl ne
    · have := lt b; simp only; omega
    · have := lt a; simp only; omega
    · have : (h a).choose ≠ (h b).choose := fun e => ne (by
        have x := (h a).choose_spec
        rw [e, (h b).choose_spec] at x
        exact x.symm)
      simp only; omega

/-- The numbers from `-n` to `n`. -/
def span (n : Nat) : List Int := (List.range (2 * n + 1)).map fun k : Nat => (k : Int) - n

theorem mem_span {n : Nat} {x : Int} : x ∈ span n ↔ -(n : Int) ≤ x ∧ x ≤ n := by
  simp only [span, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, h, rfl⟩; omega
  · intro h
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x + n by omega)
    exact ⟨k, by omega, by omega⟩

open Classical in
/-- All tests of a table of contacts, as a list. -/
noncomputable def allTests [l : Listed I] (bad : Option I → Option I → Int → Int → Prop) (n : Nat) :
    List (Test I) :=
  ((none :: l.all.map some).bind fun i => (none :: l.all.map some).bind fun j =>
    (span n).bind fun x => (span n).map fun z => (⟨i, j, x, z⟩ : Test I)).filter
      fun t => decide (bad t.i t.j t.dx t.dz)

theorem mem_allTests [l : Listed I] {bad : Option I → Option I → Int → Int → Prop} {n : Nat}
    {t : Test I} : t ∈ allTests bad n ↔ bad t.i t.j t.dx t.dz ∧
      (-(n : Int) ≤ t.dx ∧ t.dx ≤ n) ∧ -(n : Int) ≤ t.dz ∧ t.dz ≤ n := by
  have all : ∀ i : Option I, i ∈ none :: l.all.map some := by
    rintro (_ | i)
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem _ (l.complete i))
  simp only [allTests, List.mem_filter, decide_eq_true_eq, List.mem_bind, List.mem_map]
  constructor
  · rintro ⟨⟨i, _, j, _, x, hx, z, hz, rfl⟩, b⟩
    exact ⟨b, mem_span.1 hx, mem_span.1 hz⟩
  · rintro ⟨b, hx, hz⟩
    exact ⟨⟨t.i, all _, t.j, all _, t.dx, mem_span.2 hx, t.dz, mem_span.2 hz, rfl⟩, b⟩

namespace Sketch
variable (G : Sketch V P E)

/-- The plan of the box. -/
noncomputable def plan [Listed (Part V P E)] : Plan (Part V P E) where
  num := (numbers (Part V P E)).choose
  size := ((2 * G.top + 2 : Nat) : Int)
  tests := allTests G.Bad (2 * G.top + 2)
  low := (numbers (Part V P E)).choose_spec.1
  last := (numbers (Part V P E)).choose_spec.2.1
  apart := (numbers (Part V P E)).choose_spec.2.2
  pos := by omega
  short t h := by have := (mem_allTests.1 h).2; omega

/-- The box. All its parts are blocks made of cubes. The lever holds `lift` and `drop`. -/
noncomputable def box [Listed (Part V P E)] (lever latch : Bool) : Box (Part V P E) where
  wall := G.plan.wall
  body i := G.plan.shape (some i)
  lever := if lever then some (.lift, .drop) else none
  latch := if latch then some (.latch, .button) else none

variable {G}

theorem hit_iff [Listed (Part V P E)] {i j : Option (Part V P E)} {x z : Int} :
    G.plan.Hit i j x z ↔ G.Bad i j x z ∧ G.plan.Near x z := by
  unfold Plan.Hit Plan.Near
  show _ ∈ allTests _ _ ↔ _
  rw [mem_allTests]
  simp only [plan, and_assoc]

theorem Home.near {i : Part V P E} {x z : Int} (h : G.Home i x z) :
    0 ≤ x ∧ x ≤ 2 * G.top + 1 ∧ 0 ≤ z ∧ z ≤ 1 := by
  cases i <;> simp only [Home] at h <;> omega

/-- The blocks collide exactly when the table says so. -/
theorem clear_iff [Listed (Part V P E)] {lever latch : Bool} {a : Part V P E → Cell}
    (flat : ∀ i, (a i).y = 0) (near : ∀ i, G.plan.Near (a i).x (a i).z) :
    (G.box lever latch).Clear a ↔ G.Legal a := by
  have size : G.plan.size = 2 * G.top + 2 := by simp [plan]
  have eq : ∀ i, a i = ⟨(a i).x, 0, (a i).z⟩ := fun i => by ext <;> simp [flat i]
  have home : ∀ i, ¬ Meet (G.box lever latch).wall (((G.box lever latch).body i).at (a i)) ↔
      G.Home i (a i).x (a i).z := by
    intro i
    show ¬ Meet G.plan.wall ((G.plan.shape (some i)).at (a i)) ↔ _
    rw [eq i, Plan.wall_iff _ (near i), hit_iff, hit_iff]
    constructor
    · intro h
      exact Classical.byContradiction fun n => h (.inr ⟨.home n, near i⟩)
    · rintro h (⟨b, _⟩ | ⟨b, _⟩)
      · cases b
      · cases b with | home n => exact n h
  have pair : ∀ i j, i ≠ j →
      (Meet (((G.box lever latch).body i).at (a i)) (((G.box lever latch).body j).at (a j)) ↔
        G.plan.Hit (some i) (some j) ((a i).x - (a j).x) ((a i).z - (a j).z) ∨
        G.plan.Hit (some j) (some i) ((a j).x - (a i).x) ((a j).z - (a i).z)) := by
    intro i j ne
    have k := G.plan.meet_iff (m := some i) (m' := some j) (fun e => ne (Option.some.inj e))
      (near i) (near j)
    rw [← eq i, ← eq j] at k
    exact k
  constructor
  · intro ⟨w, p⟩
    have hm := fun i => (home i).1 (w i)
    refine ⟨hm, fun i j b => ?_⟩
    have ne : i ≠ j := by rintro rfl; cases b
    refine p i j ne ((pair i j ne).2 (.inl (hit_iff.2 ⟨b, ?_⟩)))
    have h1 := (hm i).near
    have h2 := (hm j).near
    unfold Plan.Near
    omega
  · intro ⟨h, f⟩
    refine ⟨fun i => (home i).2 (h i), fun i j ne m => ?_⟩
    rcases (pair i j ne).1 m with m | m
    · exact f _ _ (hit_iff.1 m).1
    · exact f _ _ (hit_iff.1 m).1

theorem Good.near [Listed (Part V P E)] {s : St V P E} (g : G.Good s) (i) :
    (s.pos i).y = 0 ∧ G.plan.Near (s.pos i).x (s.pos i).z := by
  have h := (g.legal.1 i).near
  refine ⟨by cases i <;> rfl, ?_⟩
  have size : G.plan.size = 2 * G.top + 2 := by simp [plan]
  unfold Plan.Near; omega

theorem Good.clear [Listed (Part V P E)] {lever latch : Bool} {s : St V P E} (g : G.Good s) :
    (G.box lever latch).Clear s.pos :=
  (clear_iff (fun i => (g.near i).1) fun i => (g.near i).2).2 g.legal

/-- A push leads from a good arrangement to a good one. -/
theorem push_good [Listed (Part V P E)] {lever latch : Bool} {s : St V P E} (g : G.Good s)
    {b w t} (h : (G.box lever latch).Push s.pos b w t) :
    ∃ s' : St V P E, b = s'.pos ∧ G.Good s' := by
  have size : G.plan.size = 2 * G.top + 2 := by simp [plan]
  have near := fun i => (g.legal.1 i).near
  have flat := fun i => (g.near i).1
  by_cases y : w = .y ∧ ∃ i, t i ≠ 0
  · obtain ⟨rfl, i, ne⟩ := y
    exfalso
    refine h.after.wall i ?_
    have e : b i = ⟨(s.pos i).x, t i, (s.pos i).z⟩ := by
      rw [h.goes i]; simp only [Axis.go]; ext <;> simp [flat i]
    rw [e]
    exact G.plan.wall_stops (g.near i).2 (by have := h.small i; omega)
  · have key : ∀ i, (b i).y = 0 ∧ G.plan.Near (b i).x (b i).z := by
      intro i
      have n := near i
      have f := flat i
      have sm := h.small i
      rw [h.goes i]
      unfold Plan.Near
      cases w <;> simp only [Axis.go]
      · omega
      · have : t i = 0 := Classical.byContradiction fun n => y ⟨rfl, i, n⟩
        omega
      · omega
    exact exists_state (fun i => (key i).1)
      ((clear_iff (fun i => (key i).1) fun i => (key i).2).1 h.after)

end Sketch
end OneLever
