-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PrintedBox

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

/-! ## Cutting every cube into smaller cubes

Cut every cube of a planned piece into `m` small cubes per side. The small cube at `c` lies in the
large cube at `c / m`. -/

theorem cube_spec {m : Int} (pos : 0 < m) (c : Int) : m * (c / m) ≤ c ∧ c < m * (c / m) + m := by
  have := Int.emod_nonneg c (by omega : m ≠ 0)
  have := Int.emod_lt_of_pos c pos
  have := Int.ediv_add_emod c m
  omega

theorem cube_eq {m c q : Int} (h : m * q ≤ c ∧ c < m * q + m) : c / m = q :=
  ((Int.ediv_emod_unique (by omega : 0 < m)).2
    ⟨(by omega : c - m * q + m * q = c), by omega, by omega⟩).1

theorem cube_up {m c q : Int} (h : m * q + m ≤ c ∧ c < m * q + m + m) : c / m = q + 1 :=
  cube_eq (by rw [Int.mul_add, Int.mul_one]; exact h)

theorem cube_down {m c q : Int} (h : m * q - m ≤ c ∧ c < m * q) : c / m = q - 1 :=
  cube_eq (by rw [Int.mul_sub, Int.mul_one]; omega)

/-- A piece without its skin. A small cube stays when every small cube within `t` steps along every
axis belongs to the planned piece. So the print keeps the distance `t` from everything outside. -/
def trim (m t : Int) (C : Cells) : Cells := fun x y z =>
  ∀ i j k, (-t ≤ i ∧ i ≤ t) → (-t ≤ j ∧ j ≤ t) → (-t ≤ k ∧ k ≤ t) →
    C ((x + i) / m) ((y + j) / m) ((z + k) / m)

theorem trim_inside {m t : Int} (low : 0 ≤ t) {C : Cells} {x y z : Int} (h : trim m t C x y z) :
    C (x / m) (y / m) (z / m) := by
  have := h 0 0 0 (by omega) (by omega) (by omega)
  rwa [Int.add_zero, Int.add_zero, Int.add_zero] at this

theorem trim_filled {m t : Int} {C : Cells} {a b c : Int} (h : C a b c) {x y z : Int}
    (hx : m * a + t ≤ x ∧ x < m * a + m - t) (hy : m * b + t ≤ y ∧ y < m * b + m - t)
    (hz : m * c + t ≤ z ∧ z < m * c + m - t) : trim m t C x y z := fun i j k hi hj hk => by
  rw [cube_eq (q := a) (by omega), cube_eq (q := b) (by omega), cube_eq (q := c) (by omega)]
  exact h

/-! ## A trimmed piece is still one piece -/

/-- Walk inside one cube towards its home point `m * q + t`. Whatever lies within the skin of the
new point lies in the same large cube as something within the skin of the old point. -/
theorem same_cube {m t x u i : Int} (low : 0 ≤ t) (thick : 2 * t < m) (hi : -t ≤ i ∧ i ≤ t)
    (mid : (x ≤ u ∧ u ≤ m * (x / m) + t) ∨ (m * (x / m) + t ≤ u ∧ u ≤ x)) :
    ∃ j, (-t ≤ j ∧ j ≤ t) ∧ (x + j) / m = (u + i) / m := by
  have s := cube_spec (by omega : 0 < m) x
  by_cases below : u + i < m * (x / m)
  · exact ⟨i, hi, (cube_down (q := x / m) (by omega)).trans (cube_down (by omega)).symm⟩
  · by_cases above : m * (x / m) + m ≤ u + i
    · exact ⟨i, hi, (cube_up (q := x / m) (by omega)).trans (cube_up (by omega)).symm⟩
    · refine ⟨0, by omega, ?_⟩
      rw [Int.add_zero]
      exact (cube_eq (by omega)).symm

/-- On the straight line between the home points of two neighbouring cubes nothing but these two
cubes lies within the skin. -/
theorem two_cubes {m t p q u i : Int} (thick : 2 * t < m) (hi : -t ≤ i ∧ i ≤ t)
    (next : q = p + 1 ∨ q = p - 1)
    (mid : (m * p + t ≤ u ∧ u ≤ m * q + t) ∨ (m * q + t ≤ u ∧ u ≤ m * p + t)) :
    (u + i) / m = p ∨ (u + i) / m = q := by
  rcases next with rfl | rfl
  · rw [Int.mul_add, Int.mul_one] at mid
    by_cases c : u + i < m * p + m
    · exact .inl (cube_eq (by omega))
    · exact .inr (cube_up (by omega))
  · rw [Int.mul_sub, Int.mul_one] at mid
    by_cases c : u + i < m * p
    · exact .inr (cube_down (by omega))
    · exact .inl (cube_eq (by omega))

/-- **A connected piece stays connected when its skin is taken off.** The skin may be almost half a
cube thick. This is needed, because pieces may be only one cube thick. -/
theorem trim_piece {m t : Int} (low : 0 ≤ t) (thick : 2 * t < m) {C : Cells} (h : OnePiece C) :
    OnePiece (trim m t C) := by
  have inner : ∀ x y z, trim m t C x y z → Path (trim m t C) ⟨x, y, z⟩
      ⟨m * (x / m) + t, m * (y / m) + t, m * (z / m) + t⟩ := by
    intro x y z hc
    have near : ∀ c, (c ≤ m * (c / m) + t ∧ m * (c / m) + t ≤ m * (c / m) + t) ∨
        (m * (c / m) + t ≤ m * (c / m) + t ∧ m * (c / m) + t ≤ c) := fun c => by omega
    refine (Path.alongX fun u hu i j k hi hj hk => ?_).trans
      ((Path.alongY fun u hu i j k hi hj hk => ?_).trans
        (Path.alongZ fun u hu i j k hi hj hk => ?_))
    · obtain ⟨i', hi', ei⟩ := same_cube low thick hi hu
      rw [← ei]
      exact hc _ _ _ hi' hj hk
    · obtain ⟨i', hi', ei⟩ := same_cube low thick hi (near x)
      obtain ⟨j', hj', ej⟩ := same_cube low thick hj hu
      rw [← ei, ← ej]
      exact hc _ _ _ hi' hj' hk
    · obtain ⟨i', hi', ei⟩ := same_cube low thick hi (near x)
      obtain ⟨j', hj', ej⟩ := same_cube low thick hj (near y)
      obtain ⟨k', hk', ek⟩ := same_cube low thick hk hu
      rw [← ei, ← ej, ← ek]
      exact hc _ _ _ hi' hj' hk'
  have still : ∀ c i, (-t ≤ i ∧ i ≤ t) → (m * c + t + i) / m = c := fun c i hi =>
    cube_eq (by omega)
  have bridge : ∀ {a b : Place}, C a.x a.y a.z → C b.x b.y b.z → Face a b →
      Path (trim m t C) ⟨m * a.x + t, m * a.y + t, m * a.z + t⟩
        ⟨m * b.x + t, m * b.y + t, m * b.z + t⟩ := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ha hb f
    simp only [Face] at f ha hb ⊢
    by_cases hx : x' = x
    · by_cases hy : y' = y
      · subst hx hy
        refine Path.alongZ fun u hu i j k hi hj hk => ?_
        rw [still _ _ hi, still _ _ hj]
        rcases two_cubes thick hk (by omega) hu with e | e <;> rw [e] <;> assumption
      · have hz : z' = z := by omega
        subst hx hz
        refine Path.alongY fun u hu i j k hi hj hk => ?_
        rw [still _ _ hi, still _ _ hk]
        rcases two_cubes thick hj (by omega) hu with e | e <;> rw [e] <;> assumption
    · have hy : y' = y := by omega
      have hz : z' = z := by omega
      subst hy hz
      refine Path.alongX fun u hu i j k hi hj hk => ?_
      rw [still _ _ hj, still _ _ hk]
      rcases two_cubes thick hi (by omega) hu with e | e <;> rw [e] <;> assumption
  have join : ∀ {a b : Place}, Path C a b →
      Path (trim m t C) ⟨m * a.x + t, m * a.y + t, m * a.z + t⟩
        ⟨m * b.x + t, m * b.y + t, m * b.z + t⟩ := by
    intro a b path
    induction path with
    | start ha => exact .start (trim_filled (x := m * a.x + t) (y := m * a.y + t) (z := m * a.z + t) ha
        (by omega) (by omega) (by omega))
    | step p f hc ih => exact ih.trans (bridge p.finish hc f)
  obtain ⟨⟨a, b, c, some⟩, all⟩ := h
  refine ⟨⟨_, _, _, trim_filled some (x := m * a + t) (y := m * b + t) (z := m * c + t)
    (by omega) (by omega) (by omega)⟩, fun p q hp hq => ?_⟩
  exact (inner _ _ _ hp).trans ((join (all ⟨_, _, _⟩ ⟨_, _, _⟩ (trim_inside low hp)
    (trim_inside low hq))).trans (inner _ _ _ hq).symm)

#print axioms trim_piece

end PrintedBox
